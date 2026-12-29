/-
Fourier multipliers on `L²(ℝ; ℂ)`, for Section 7 of "Shadow Tokens: Mathematical Proofs".

The proof of Theorem 7.6(a) begins with the sentence "A bounded operator that commutes with
translations is multiplication by its symbol on the Fourier side". Mathlib has the Fourier transform
on `L²`, but not this theorem. It is `exists_symbol` below, and `symbol_unique` says that the symbol
is determined almost everywhere.

The Fourier transform of Mathlib is `𝓕 f(ξ) = ∫ f(t) e^{-2πiξt} dt`. The paper uses `e^{-iξt}`, so a
symbol `m(ξ)` of the paper is the multiplier `m(2πξ)` here.

Proof of `exists_symbol`. Let `Ŝ = 𝓕 S 𝓕⁻¹`. It commutes with the multiplications by `e^{-2πiaξ}`,
hence by Fubini with the multiplication by every `φ = 𝓕 ψ`, `ψ` a Schwartz function. Let `G` be the
Gaussian, `w = Ŝ G` and `m = w / G`. Then `Ŝ(φ G) = φ w = m φ G`. The functions `φ G` are dense, so
`Ŝ u = m u` for every `u`, and `|m| ≤ ‖S‖` because `Ŝ` is bounded.
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

namespace ShadowTokens

open MeasureTheory Filter Topology FourierTransform SchwartzMap
open scoped InnerProductSpace BoundedContinuousFunction ENNReal

/-- The space `L²(ℝ, dt)` with complex values. -/
abbrev L2C : Type := Lp ℂ 2 (volume : Measure ℝ)

/-! ### Multiplication operators -/

lemma memLp_mul_bcf (m : ℝ →ᵇ ℂ) (f : L2C) : MemLp (fun x => m x * f x) 2 volume :=
  (Lp.memLp f).of_le_mul (c := ‖m‖)
    (m.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (m.norm_coe_le_norm x) (norm_nonneg _))

/-- Multiplication by a bounded continuous function on `L²(ℝ)`. -/
noncomputable def mulOp (m : ℝ →ᵇ ℂ) : L2C →L[ℂ] L2C :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_bcf m f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add f g] with x hx
        simp only [Pi.add_apply, hx, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp only [Pi.smul_apply, hx, smul_eq_mul, mul_left_comm] }
    ‖m‖ fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      filter_upwards [(memLp_mul_bcf m f).coeFn_toLp] with x hx
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (m.norm_coe_le_norm x) (norm_nonneg _)

lemma mulOp_ae (m : ℝ →ᵇ ℂ) (f : L2C) : mulOp m f =ᵐ[volume] fun x => m x * f x :=
  (memLp_mul_bcf m f).coeFn_toLp

lemma inner_L2C (f g : L2C) : ⟪f, g⟫_ℂ = ∫ x, starRingEnd ℂ (f x) * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x => by simp [mul_comm])

/-- The map `m ↦ (f ↦ m f)` is a homomorphism of star algebras. -/
noncomputable def mulHom : (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] (L2C →L[ℂ] L2C) where
  toFun := mulOp
  map_one' := by
    ext1 f
    refine Lp.ext ((mulOp_ae 1 f).trans (.of_forall fun x => ?_))
    simp
  map_mul' m n := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [mulOp_ae (m * n) f, mulOp_ae m (mulOp n f), mulOp_ae n f] with x h1 h2 h3
    have e : (mulOp m * mulOp n) f = mulOp m (mulOp n f) := rfl
    rw [h1, e, h2, h3, BoundedContinuousFunction.mul_apply, mul_assoc]
  map_zero' := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [mulOp_ae 0 f, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h2
    have e : (0 : L2C →L[ℂ] L2C) f = 0 := rfl
    rw [h1, e, h2]; simp
  map_add' m n := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [mulOp_ae (m + n) f, mulOp_ae m f, mulOp_ae n f,
      Lp.coeFn_add (mulOp m f) (mulOp n f)] with x h1 h2 h3 h4
    have e : (mulOp m + mulOp n) f = mulOp m f + mulOp n f := rfl
    rw [h1, e, h4, Pi.add_apply, h2, h3,
      BoundedContinuousFunction.add_apply, add_mul]
  commutes' c := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [mulOp_ae (algebraMap ℂ (ℝ →ᵇ ℂ) c) f, Lp.coeFn_smul c f] with x h1 h2
    have e : (c • (1 : L2C →L[ℂ] L2C)) f = c • f := rfl
    rw [h1, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, e, h2]
    simp
  map_star' m := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro f g
    rw [inner_L2C, inner_L2C]
    refine integral_congr_ae ?_
    filter_upwards [mulOp_ae (star m) f, mulOp_ae m g] with x h1 h2
    rw [h1, h2, BoundedContinuousFunction.star_apply]
    simp only [map_mul, RCLike.star_def, Complex.conj_conj]
    ring

/-- The Fourier transform on `L²(ℝ)`, as a unitary operator. -/
noncomputable def fourierL2 : L2C ≃ₗᵢ[ℂ] L2C := Lp.fourierTransformₗᵢ ℝ ℂ

lemma fourierL2_apply (f : L2C) : fourierL2 f = 𝓕 f := rfl

/-- The Fourier multiplier `𝓕⁻¹ m 𝓕` of a bounded continuous function `m`, as a homomorphism of star
algebras. -/
noncomputable def multiplier : (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] (L2C →L[ℂ] L2C) :=
  (StarAlgHom.ofClass fourierL2.conjStarAlgEquiv.symm).comp mulHom

lemma multiplier_apply (m : ℝ →ᵇ ℂ) (f : L2C) :
    multiplier m f = fourierL2.symm (mulOp m (fourierL2 f)) := rfl

/-- `𝓕 (𝓕⁻¹ m 𝓕 f) = m 𝓕 f`. -/
lemma fourier_multiplier (m : ℝ →ᵇ ℂ) (f : L2C) :
    fourierL2 (multiplier m f) =ᵐ[volume] fun ξ => m ξ * fourierL2 f ξ := by
  rw [multiplier_apply, LinearIsometryEquiv.apply_symm_apply]
  exact mulOp_ae m _

/-! ### The Fourier transform on `L¹ ∩ L²` -/

lemma continuous_fourier_of_integrable {g : ℝ → ℂ} (hg : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) hg

/-- `∫ (𝓕 ψ) w = ∫ ψ 𝓕 w` for a Schwartz function `ψ` and an integrable function `w`. -/
lemma integral_fourier_mul (ψ : 𝓢(ℝ, ℂ)) {w : ℝ → ℂ} (hw : Integrable w) :
    ∫ x, 𝓕 ψ x * w x = ∫ x, ψ x * 𝓕 w x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (f := ψ) (g := w)
    (μ := volume) (ν := volume) Real.continuous_fourierChar (by exact continuous_inner)
    ψ.integrable hw
  rw [flip_innerₗ] at this
  simp_rw [SchwartzMap.fourier_coe]
  exact this

/-- For `g ∈ L¹ ∩ L²` the Fourier transform in `L²` is the integral `∫ g(t) e^{-2πiξt} dt`. -/
theorem fourier_toLp_ae {g : ℝ → ℂ} (h1 : Integrable g) (h2 : MemLp g 2 volume) :
    fourierL2 (h2.toLp g) =ᵐ[volume] 𝓕 g := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (fourierL2 (h2.toLp g))).locallyIntegrable (by norm_num))
    (continuous_fourier_of_integrable h1).locallyIntegrable fun φ hφ hs => ?_
  have hs' : HasCompactSupport fun x => (φ x : ℂ) := hs.comp_left Complex.ofReal_zero
  set Φ : 𝓢(ℝ, ℂ) := hs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ) with hΦ
  have hΦa : ∀ x, Φ x = φ x := fun x => rfl
  have h3 := congrArg (fun T : 𝓢'(ℝ, ℂ) => T Φ) (Lp.fourier_toTemperedDistribution_eq (h2.toLp g))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h3
  have h4 : ∫ x, 𝓕 Φ x • (h2.toLp g) x = ∫ x, 𝓕 Φ x * g x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul]
  rw [h4, integral_fourier_mul Φ h1] at h3
  simp only [hΦa] at h3
  simp only [← Complex.coe_smul]
  exact h3.symm

/-! ### Translations -/

/-- The translation `(τ_a f)(t) = f(t - a)` on `L²(ℝ)`. -/
noncomputable def translate (a : ℝ) : L2C →L[ℂ] L2C :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => t - a)
    (measurePreserving_sub_right volume a)).toContinuousLinearMap

lemma translate_ae (a : ℝ) (f : L2C) : translate a f =ᵐ[volume] fun t => f (t - a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a)

/-- The function `e^{-2πiaξ}` of `ξ`. -/
noncomputable def character (a : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ => Complex.exp (((-2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I)) (by fun_prop) 1
    fun ξ => (Complex.norm_exp_ofReal_mul_I _).le

lemma character_apply (a ξ : ℝ) :
    character a ξ = Complex.exp (((-2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) := rfl

/-- A bounded operator commutes with translations. -/
def CommutesWithTranslations (S : L2C →L[ℂ] L2C) : Prop :=
  ∀ a f, S (translate a f) = translate a (S f)

lemma ext_of_schwartz {S T : L2C →L[ℂ] L2C} (h : ∀ f : 𝓢(ℝ, ℂ), S (f.toLp 2) = T (f.toLp 2)) :
    S = T := by
  ext1 f
  refine DenseRange.induction_on (p := fun f => S f = T f)
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure ℝ)) (p := 2)
      ENNReal.ofNat_ne_top) f (isClosed_eq S.continuous T.continuous) h

/-- On the Fourier side the translation `τ_a` is the multiplication by `e^{-2πiaξ}`. -/
theorem translate_eq_multiplier (a : ℝ) : translate a = multiplier (character a) := by
  refine ext_of_schwartz fun f => ?_
  have h1 : translate a (f.toLp 2) = (f.compSubConstCLM ℂ a).toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [translate_ae a (f.toLp 2), (f.compSubConstCLM ℂ a).coeFn_toLp 2 volume,
      (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae
        (f.coeFn_toLp 2 volume)] with t h2 h3 h4
    rw [h2, h3, h4, compSubConstCLM_apply]
  apply fourierL2.injective
  refine Lp.ext ?_
  rw [h1]
  have h5 := (𝓕 (f.compSubConstCLM ℂ a)).coeFn_toLp 2 volume
  have h6 := (𝓕 f).coeFn_toLp 2 volume
  rw [← SchwartzMap.toLp_fourier_eq] at h5 h6
  filter_upwards [h5, h6, fourier_multiplier (character a) (f.toLp 2)] with ξ h7 h8 h9
  rw [h9, fourierL2_apply, fourierL2_apply, h7, h8, SchwartzMap.fourier_coe,
    SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul, character_apply, ← integral_const_mul,
    ← integral_sub_right_eq_self (fun t : ℝ => Complex.exp (((-2 * Real.pi * a * ξ : ℝ) : ℂ) *
      Complex.I) * (Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) • f t)) a]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [compSubConstCLM_apply, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ### Operators that commute with translations -/

/-- The operator `S` has the symbol `m`, in the notation of the paper: `𝓕(S f)(ξ) = m(ξ) 𝓕f(ξ)` for
the Fourier transform `∫ f(t) e^{-iξt} dt`. For the Fourier transform of Mathlib the multiplier is
`m(2πξ)`. -/
def HasSymbol (S : L2C →L[ℂ] L2C) (m : ℝ → ℂ) : Prop :=
  ∀ f, fourierL2 (S f) =ᵐ[volume] fun ξ => m (2 * Real.pi * ξ) * fourierL2 f ξ

/-- An operator is determined by its symbol. -/
theorem HasSymbol.unique {S S' : L2C →L[ℂ] L2C} {m : ℝ → ℂ} (h : HasSymbol S m)
    (h' : HasSymbol S' m) : S = S' := by
  ext1 f
  exact fourierL2.injective (Lp.ext ((h f).trans (h' f).symm))

lemma fourierL2_translate (a : ℝ) (f : L2C) :
    fourierL2 (translate a f) =ᵐ[volume] fun ξ => character a ξ * fourierL2 f ξ := by
  rw [translate_eq_multiplier]; exact fourier_multiplier _ f

/-- An operator with a symbol commutes with translations. -/
theorem HasSymbol.commutes {S : L2C →L[ℂ] L2C} {m : ℝ → ℂ} (h : HasSymbol S m) :
    CommutesWithTranslations S := by
  intro a f
  refine fourierL2.injective (Lp.ext ?_)
  filter_upwards [h (translate a f), fourierL2_translate a f, fourierL2_translate a (S f), h f]
    with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, mul_left_comm]

/-- The bounded continuous function given by a Schwartz function. -/
noncomputable abbrev bcf (φ : 𝓢(ℝ, ℂ)) : ℝ →ᵇ ℂ := φ.toBoundedContinuousFunction

lemma mulOp_bcf_ae (φ : 𝓢(ℝ, ℂ)) (f : L2C) : mulOp (bcf φ) f =ᵐ[volume] fun x => φ x * f x :=
  mulOp_ae (bcf φ) f

lemma integrable_conj_mul (u v : L2C) : Integrable fun x => starRingEnd ℂ (v x) * u x := by
  refine (L2.integrable_inner (𝕜 := ℂ) v u).congr (.of_forall fun x => ?_)
  simp [mul_comm]

/-- The multiplication by `𝓕 ψ` is the average of the multiplications by `e^{-2πiaξ}` with the
weight `ψ(a)`. -/
lemma inner_mul_fourier (ψ : 𝓢(ℝ, ℂ)) (u v : L2C) :
    ⟪v, mulOp (bcf (𝓕 ψ)) u⟫_ℂ = ∫ a, ψ a * ⟪v, mulOp (character a) u⟫_ℂ := by
  have h1 := integral_fourier_mul ψ (integrable_conj_mul u v)
  have h2 : ⟪v, mulOp (bcf (𝓕 ψ)) u⟫_ℂ = ∫ x, 𝓕 ψ x * (starRingEnd ℂ (v x) * u x) := by
    rw [inner_L2C]
    refine integral_congr_ae ?_
    filter_upwards [mulOp_bcf_ae (𝓕 ψ) u] with x hx
    rw [hx]; ring
  rw [h2, h1]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only
  congr 1
  rw [Real.fourier_real_eq_integral_exp_smul, inner_L2C]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae (character a) u] with x hx
  rw [hx, character_apply, smul_eq_mul, show -2 * Real.pi * x * a = -2 * Real.pi * a * x by ring]
  ring

/-- An operator that commutes with the multiplications by `e^{-2πiaξ}` commutes with the
multiplication by every Schwartz function. -/
lemma commutes_bcf {R : L2C →L[ℂ] L2C}
    (hR : ∀ a u, R (mulOp (character a) u) = mulOp (character a) (R u)) (φ : 𝓢(ℝ, ℂ)) (u : L2C) :
    R (mulOp (bcf φ) u) = mulOp (bcf φ) (R u) := by
  refine ext_inner_left ℂ fun v => ?_
  have h1 : 𝓕 (𝓕⁻ φ : 𝓢(ℝ, ℂ)) = φ := FourierTransform.fourier_fourierInv_eq φ
  rw [← h1, inner_mul_fourier,
    ← ContinuousLinearMap.adjoint_inner_left, inner_mul_fourier]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only
  rw [ContinuousLinearMap.adjoint_inner_left, hR]

/-- The Gaussian `e^{-ξ²}`. -/
noncomputable def gauss (ξ : ℝ) : ℂ := (Real.exp (-1 * ξ ^ 2) : ℝ)

lemma gauss_ne_zero (ξ : ℝ) : gauss ξ ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'

lemma continuous_gauss : Continuous gauss := by unfold gauss; fun_prop

lemma memLp_gauss : MemLp gauss 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm continuous_gauss.aestronglyMeasurable]
  refine (integrable_exp_neg_mul_sq (b := 2) two_pos).congr (.of_forall fun ξ => ?_)
  simp only [gauss, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- The products `φ G` with `φ` a Schwartz function. -/
noncomputable def gaussMul : 𝓢(ℝ, ℂ) →ₗ[ℂ] L2C where
  toFun φ := mulHom (bcf φ) (memLp_gauss.toLp _)
  map_add' φ ψ := by
    have h : bcf (φ + ψ) = bcf φ + bcf ψ := by ext x; simp
    rw [h, map_add]; rfl
  map_smul' c φ := by
    have h : bcf (c • φ) = c • bcf φ := by ext x; simp
    rw [h, map_smul]; rfl

lemma gaussMul_ae (φ : 𝓢(ℝ, ℂ)) : gaussMul φ =ᵐ[volume] fun ξ => φ ξ * gauss ξ := by
  filter_upwards [mulOp_bcf_ae φ (memLp_gauss.toLp _), memLp_gauss.coeFn_toLp] with ξ h1 h2
  rw [show gaussMul φ = mulOp (bcf φ) (memLp_gauss.toLp _) from rfl, h1, h2]

/-- The products `φ G` are dense in `L²(ℝ)`. -/
lemma denseRange_gaussMul : DenseRange gaussMul := by
  have h1 : (LinearMap.range gaussMul)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hloc : LocallyIntegrable (fun ξ => gauss ξ * u ξ) volume :=
      (memLp_gauss.integrable_mul (Lp.memLp u)).locallyIntegrable
    have h2 := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hs => by
      have hs' : HasCompactSupport fun x => (φ x : ℂ) := hs.comp_left Complex.ofReal_zero
      set Φ : 𝓢(ℝ, ℂ) := hs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ) with hΦ
      have h3 := (Submodule.mem_orthogonal _ u).1 hu (gaussMul Φ) ⟨Φ, rfl⟩
      rw [inner_L2C] at h3
      rw [← h3]
      refine integral_congr_ae ?_
      filter_upwards [gaussMul_ae Φ] with x hx
      rw [hx, show Φ x = (φ x : ℂ) from rfl, map_mul, Complex.conj_ofReal, gauss,
        Complex.conj_ofReal, ← Complex.coe_smul, smul_eq_mul, mul_assoc]
    refine Lp.ext ?_
    filter_upwards [h2, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h3 h4
    rw [h4]
    exact (mul_eq_zero.1 h3).resolve_left (gauss_ne_zero ξ)
  have h2 := (Submodule.orthogonal_eq_bot_iff
    (K := (LinearMap.range gaussMul).topologicalClosure)).1 (by
      rw [Submodule.orthogonal_closure, h1])
  have h3 := Submodule.dense_iff_topologicalClosure_eq_top.2 h2
  rwa [LinearMap.coe_range] at h3

/-- If a bounded operator is the multiplication by the function `m`, then `|m| ≤ ‖R‖` almost
everywhere. -/
lemma norm_le_of_multiplication {R : L2C →L[ℂ] L2C} {m : ℝ → ℂ} (hm : StronglyMeasurable m)
    (h : ∀ u, R u =ᵐ[volume] fun ξ => m ξ * u ξ) : ∀ᵐ ξ, ‖m ξ‖ ≤ ‖R‖ := by
  have key : ∀ n : ℕ, volume ({ξ | ‖R‖ < ‖m ξ‖} ∩ Set.Icc (-n : ℝ) n) = 0 := fun n => by
    set A := {ξ | ‖R‖ < ‖m ξ‖} ∩ Set.Icc (-n : ℝ) n with hA
    have hAm : MeasurableSet A :=
      (measurableSet_lt measurable_const hm.norm.measurable).inter measurableSet_Icc
    have hAf : volume A ≠ ∞ := ne_top_of_le_ne_top
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono Set.inter_subset_right)
    set u : L2C := indicatorConstLp 2 hAm hAf (1 : ℂ) with hu
    have h1 : R u =ᵐ[volume] A.indicator m := by
      filter_upwards [h u, indicatorConstLp_coeFn (p := 2) (hs := hAm) (hμs := hAf) (c := (1 : ℂ))]
        with ξ h2 h3
      rw [h2, hu, h3]
      by_cases h4 : ξ ∈ A <;> simp [h4]
    have h2 : ∫ ξ, ‖R u ξ‖ ^ 2 = ∫ ξ in A, ‖m ξ‖ ^ 2 := by
      rw [← integral_indicator hAm]
      refine integral_congr_ae ?_
      filter_upwards [h1] with ξ h3
      rw [h3]
      by_cases h4 : ξ ∈ A <;> simp [h4]
    have h3 : ∀ f : L2C, ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := fun f => by
      have h4 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
      rw [inner_L2C] at h4
      have h5 : ∀ ξ, starRingEnd ℂ (f ξ) * f ξ = ((‖f ξ‖ ^ 2 : ℝ) : ℂ) := fun ξ => by
        rw [Complex.conj_mul']; push_cast; rfl
      simp_rw [h5, integral_complex_ofReal] at h4
      exact Complex.ofReal_injective (by rw [h4]; push_cast; rfl)
    have h4 : ‖R u‖ ^ 2 ≤ ‖R‖ ^ 2 * volume.real A := by
      have h5 := R.le_opNorm u
      have h6 : ‖u‖ ^ 2 = volume.real A := by
        rw [hu, norm_indicatorConstLp (by norm_num) (by norm_num)]
        simp only [norm_one, one_mul, ENNReal.toReal_ofNat, one_div]
        rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]; norm_num
      rw [← h6, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h5 2
    rw [h3, h2] at h4
    have hi : IntegrableOn (fun ξ => ‖m ξ‖ ^ 2) A := by
      rw [← integrable_indicator_iff hAm]
      refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (R u))).1
        (Lp.memLp (R u))).congr ?_
      filter_upwards [h1] with ξ h3
      rw [h3]
      by_cases h4 : ξ ∈ A <;> simp [h4]
    have h5 : ∫ ξ in A, (‖m ξ‖ ^ 2 - ‖R‖ ^ 2) = 0 := by
      refine le_antisymm ?_ (setIntegral_nonneg hAm fun ξ hξ => ?_)
      · rw [integral_sub hi (integrableOn_const hAf), setIntegral_const, smul_eq_mul]
        linarith [mul_comm (‖R‖ ^ 2) (volume.real A)]
      · exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hξ.1) 2)
    have h6 := (setIntegral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [ae_restrict_mem hAm] with ξ hξ
      exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hξ.1) 2))
      (hi.sub (integrableOn_const hAf))).1 h5
    have h7 : ∀ᵐ ξ ∂(volume.restrict A), False := by
      filter_upwards [h6, ae_restrict_mem hAm] with ξ h8 h9
      have h10 : ‖R‖ ^ 2 < ‖m ξ‖ ^ 2 := pow_lt_pow_left₀ h9.1 (norm_nonneg _) two_ne_zero
      simp only [Pi.sub_apply, Pi.zero_apply] at h8
      linarith
    simpa using h7
  rw [ae_iff]
  refine measure_mono_null (fun ξ hξ => ?_) (measure_iUnion_null key)
  obtain ⟨n, hn⟩ := exists_nat_ge |ξ|
  exact Set.mem_iUnion.2 ⟨n, not_le.1 hξ, abs_le.1 hn⟩

/-- **A bounded operator on `L²(ℝ)` that commutes with translations is multiplication by a bounded
function on the Fourier side**, and this function, the symbol, is bounded by the norm of the
operator. -/
theorem exists_symbol {S : L2C →L[ℂ] L2C} (hS : CommutesWithTranslations S) :
    ∃ m : ℝ → ℂ, StronglyMeasurable m ∧ (∀ᵐ ξ, ‖m ξ‖ ≤ ‖S‖) ∧ HasSymbol S m := by
  set R : L2C →L[ℂ] L2C := fourierL2.conjStarAlgEquiv S with hR
  have hRa : ∀ u, R u = fourierL2 (S (fourierL2.symm u)) := fun u => rfl
  have h1 : ∀ a u, R (mulOp (character a) u) = mulOp (character a) (R u) := fun a u => by
    have h2 := hS a (fourierL2.symm u)
    rw [translate_eq_multiplier, multiplier_apply, multiplier_apply,
      LinearIsometryEquiv.apply_symm_apply] at h2
    rw [hRa, hRa, h2, LinearIsometryEquiv.apply_symm_apply]
  set w : L2C := R (memLp_gauss.toLp _) with hw
  set m : ℝ → ℂ := fun ξ => w ξ / gauss ξ with hm
  have hms : StronglyMeasurable m :=
    (Lp.stronglyMeasurable w).div continuous_gauss.stronglyMeasurable
  have h3 : ∀ φ, R (gaussMul φ) =ᵐ[volume] fun ξ => m ξ * gaussMul φ ξ := fun φ => by
    have h4 : R (gaussMul φ) = mulOp (bcf φ) w := commutes_bcf h1 φ _
    rw [h4]
    filter_upwards [mulOp_bcf_ae φ w, gaussMul_ae φ] with ξ h5 h6
    have := gauss_ne_zero ξ
    rw [h5, h6, hm]
    field_simp
  have h4 : ∀ u, R u =ᵐ[volume] fun ξ => m ξ * u ξ := fun u => by
    obtain ⟨x, hx, hxu⟩ := mem_closure_iff_seq_limit.1 (denseRange_gaussMul u)
    choose φ hφ using hx
    have h5 := (R.continuous.tendsto u).comp hxu
    obtain ⟨ns, hns, h6⟩ := (tendstoInMeasure_of_tendsto_Lp hxu).exists_seq_tendsto_ae
    obtain ⟨ms, hms', h7⟩ := (tendstoInMeasure_of_tendsto_Lp
      (h5.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
    have h8 : ∀ᵐ ξ, ∀ n, R (x n) ξ = m ξ * x n ξ := ae_all_iff.2 fun n => by
      rw [← hφ n]; exact h3 (φ n)
    filter_upwards [h6, h7, h8] with ξ h9 h10 h11
    refine tendsto_nhds_unique h10 ?_
    simp only [Function.comp, h11]
    exact (h9.comp hms'.tendsto_atTop).const_mul (m ξ)
  have h2π : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨fun ξ => m ((2 * Real.pi)⁻¹ * ξ), hms.comp_measurable (by fun_prop), ?_, fun f => ?_⟩
  · have h5 := norm_le_of_multiplication hms h4
    have h6 : ‖R‖ ≤ ‖S‖ := by
      refine R.opNorm_le_bound (norm_nonneg _) fun u => ?_
      rw [hRa, LinearIsometryEquiv.norm_map]
      simpa using S.le_opNorm (fourierL2.symm u)
    have h7 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero h2π)).ae h5
    filter_upwards [h7] with ξ h8
    exact h8.trans h6
  · have h5 := h4 (fourierL2 f)
    rw [hRa, LinearIsometryEquiv.symm_apply_apply] at h5
    filter_upwards [h5] with ξ h6
    rw [h6, inv_mul_cancel_left₀ h2π]

/-- The symbol is determined almost everywhere. -/
theorem symbol_unique {S : L2C →L[ℂ] L2C} {m m' : ℝ → ℂ} (h : HasSymbol S m) (h' : HasSymbol S m') :
    m =ᵐ[volume] m' := by
  have h2π : 2 * Real.pi ≠ 0 := by positivity
  have h1 : ∀ᵐ ξ : ℝ, m (2 * Real.pi * ξ) = m' (2 * Real.pi * ξ) := by
    have h2 := h (fourierL2.symm (memLp_gauss.toLp _))
    have h3 := h' (fourierL2.symm (memLp_gauss.toLp _))
    rw [LinearIsometryEquiv.apply_symm_apply] at h2 h3
    filter_upwards [h2, h3, memLp_gauss.coeFn_toLp] with ξ h4 h5 h6
    rw [h4, h6] at h5
    exact mul_right_cancel₀ (gauss_ne_zero ξ) h5
  have h2 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero h2π)).ae h1
  filter_upwards [h2] with ξ h3
  rwa [smul_eq_mul, mul_inv_cancel_left₀ h2π] at h3

end ShadowTokens
