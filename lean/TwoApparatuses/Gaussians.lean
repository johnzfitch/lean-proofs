/-
"Two Apparatuses", Theorem 3.2: the Gaussians `e^{-(ia/2) τ̄ t² + wt}` in `L²(ℝ)`, `τ` in the upper
half-plane and `w` complex, and the completeness of the Hermite functions.

The file computes the inner products of these Gaussians, proves that the Gaussians with `τ = i` span
a dense subspace (a function orthogonal to all of them has a vanishing Fourier transform after
multiplication by `e^{-at²/2}`), and derives that the Hermite functions are an orthonormal basis:
the sum of the squares of the Hermite coefficients of a Gaussian is the square of its norm.
-/
import TwoApparatuses.Hermite
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

namespace TwoApparatuses

open Complex MeasureTheory Filter Topology ComplexConjugate
open scoped Real InnerProductSpace UpperHalfPlane FourierTransform

/-- The Hilbert space `L²(ℝ)`. -/
noncomputable abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

variable {a : ℝ}

/-- The inner product of `L²(ℝ)` in terms of representatives; it is conjugate linear in the first
argument. -/
lemma inner_toLp {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ t, conj (f t) * g t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

lemma inner_toLp_left {f : ℝ → ℂ} (hf : MemLp f 2) (g : L2R) :
    ⟪hf.toLp f, g⟫_ℂ = ∫ t, conj (f t) * g t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t h1
  rw [h1, RCLike.inner_apply, mul_comm]

/-! ### The Gaussians -/

/-- The Gaussian `e^{-(ia/2) τ̄ t² + wt}`. -/
noncomputable def gauss (a : ℝ) (τ : ℍ) (w : ℂ) (t : ℝ) : ℂ :=
  exp (-(I * a / 2) * conj (τ : ℂ) * t ^ 2 + w * t)

/-- The number `b = -(ia/2)(τ - τ̄')` in the exponent of `conj γ(τ,w) γ(τ',w')`. -/
noncomputable def qb (a : ℝ) (τ τ' : ℍ) : ℂ := -(I * a / 2) * (τ - conj (τ' : ℂ))

lemma qb_re_pos (ha : 0 < a) (τ τ' : ℍ) : 0 < (qb a τ τ').re := by
  have h : (qb a τ τ').re = a / 2 * (τ.im + τ'.im) := by
    have : -(I * (a : ℂ) / 2) = ((-(a / 2) : ℝ) : ℂ) * I := by push_cast; ring
    rw [qb, this, mul_assoc, re_ofReal_mul, I_mul_re, sub_im, conj_im]
    simp only [UpperHalfPlane.coe_im]; ring
  rw [h]
  have := τ.im_pos; have := τ'.im_pos
  positivity

lemma qb_ne_zero (ha : 0 < a) (τ τ' : ℍ) : qb a τ τ' ≠ 0 := fun h => by
  have := qb_re_pos ha τ τ'
  rw [h] at this; simp at this

lemma conj_gauss_mul (τ τ' : ℍ) (w w' : ℂ) (t : ℝ) :
    conj (gauss a τ w t) * gauss a τ' w' t =
      exp (-qb a τ τ' * t ^ 2 + (conj w + w') * t + 0) := by
  rw [gauss, gauss, ← exp_conj, ← exp_add]
  congr 1
  simp only [map_add, map_mul, map_neg, map_div₀, conj_I, conj_ofReal, conj_conj, map_pow,
    map_ofNat, qb]
  ring

lemma continuous_gauss (τ : ℍ) (w : ℂ) : Continuous (gauss a τ w) := by
  unfold gauss; fun_prop

lemma memLp_gauss (ha : 0 < a) (τ : ℍ) (w : ℂ) : MemLp (gauss a τ w) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_gauss τ w).aestronglyMeasurable]
  refine (integrable_cexp_quadratic (qb_re_pos ha τ τ) (conj w + w) 0).norm.congr
    (.of_forall fun t => ?_)
  simp only
  rw [← conj_gauss_mul, norm_mul, norm_conj, pow_two]

/-- The Gaussian as a vector of `L²(ℝ)`. -/
noncomputable def gvec (ha : 0 < a) (τ : ℍ) (w : ℂ) : L2R := (memLp_gauss ha τ w).toLp _

/-- The inner products of the Gaussians:
`⟨γ(τ,w), γ(τ',w')⟩ = (π/b)^{1/2} e^{(w̄+w')²/(4b)}` with `b = -(ia/2)(τ - τ̄')`. -/
theorem inner_gvec (ha : 0 < a) (τ τ' : ℍ) (w w' : ℂ) : ⟪gvec ha τ w, gvec ha τ' w'⟫_ℂ =
    (π / qb a τ τ') ^ (1 / 2 : ℂ) * exp ((conj w + w') ^ 2 / (4 * qb a τ τ')) := by
  rw [gvec, gvec, inner_toLp]
  simp only [conj_gauss_mul]
  rw [integral_cexp_quadratic (by rw [neg_re]; linarith [qb_re_pos ha τ τ']), neg_neg]
  congr 2
  have := qb_ne_zero ha τ τ'
  field_simp
  ring

lemma gauss_I (w : ℂ) (t : ℝ) : gauss a UpperHalfPlane.I w t = exp (-(a / 2) * t ^ 2 + w * t) := by
  rw [gauss, UpperHalfPlane.coe_I, conj_I]
  congr 1
  linear_combination ((a : ℂ) / 2 * t ^ 2) * I_sq

lemma qb_I : qb a UpperHalfPlane.I UpperHalfPlane.I = a := by
  rw [qb, UpperHalfPlane.coe_I, conj_I]
  linear_combination (-(a : ℂ)) * I_sq

/-! ### Density of the span -/

/-- A function `f` in `L²(ℝ)` that is orthogonal to all Gaussians `e^{-at²/2 + wt}` is zero. -/
theorem eq_zero_of_inner_gvec (ha : 0 < a) {f : L2R}
    (h : ∀ w : ℂ, ⟪gvec ha UpperHalfPlane.I w, f⟫_ℂ = 0) : f = 0 := by
  -- `F = e^{-at²/2} f` is integrable with vanishing Fourier transform
  set F : ℝ → ℂ := fun t => gauss a UpperHalfPlane.I 0 t * f t with hF
  have hFi : Integrable F := by
    have h1 := (memLp_gauss ha UpperHalfPlane.I 0).integrable_mul (Lp.memLp f)
    exact h1
  have hc : ∀ (w : ℂ) (t : ℝ), conj (gauss a UpperHalfPlane.I w t) =
      gauss a UpperHalfPlane.I 0 t * exp (conj w * t) := fun w t => by
    rw [gauss_I, gauss_I, ← exp_conj, ← exp_add]
    congr 1
    simp only [map_add, map_mul, map_neg, map_div₀, conj_ofReal, map_pow, map_ofNat]
    ring
  have hF0 : ∀ s : ℝ, 𝓕 F s = 0 := fun s => by
    have h1 := h (2 * π * s * I)
    rw [gvec, inner_toLp_left] at h1
    rw [Real.fourier_real_eq_integral_exp_smul, ← h1]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [hF, smul_eq_mul, hc]
    have h2 : conj (2 * π * s * I : ℂ) * t = ((-2 * π * t * s : ℝ) : ℂ) * I := by
      simp only [map_mul, conj_ofReal, conj_I, map_ofNat]; push_cast; ring
    rw [h2]; ring
  -- hence `F` is orthogonal to all Schwartz functions
  have hS : ∀ g : SchwartzMap ℝ ℂ, ∫ t, F t * g t = 0 := fun g => by
    have h1 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := innerₗ ℝ) (e := Real.fourierChar) (f := F) (g := (𝓕⁻ g : SchwartzMap ℝ ℂ))
      Real.continuous_fourierChar continuous_inner hFi (SchwartzMap.integrable _)
    have h2 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) F x = 0 := hF0
    have h3 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ).flip
        (𝓕⁻ g : SchwartzMap ℝ ℂ) x = g x := fun x => by
      have h4 : 𝓕 (𝓕⁻ g : SchwartzMap ℝ ℂ) = g := FourierTransform.fourier_fourierInv_eq g
      have h5 := congrArg (fun k : SchwartzMap ℝ ℂ => k x) h4
      simp only [SchwartzMap.fourier_coe] at h5
      rw [flip_innerₗ]
      exact h5
    simp only [h2, h3, smul_eq_mul, zero_mul, integral_zero] at h1
    exact h1.symm
  have hz : ∀ᵐ t, F t = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hFi.locallyIntegrable fun g hg hgc => ?_
    have h1 : HasCompactSupport (fun t => (g t : ℂ)) := hgc.comp_left ofReal_zero
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t => (g t : ℂ)) := ofRealCLM.contDiff.comp hg
    have h3 := hS (h1.toSchwartzMap h2)
    rw [← h3]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [real_smul, HasCompactSupport.toSchwartzMap_toFun]
    ring
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hz] with t ht
  exact (mul_eq_zero.1 ht).resolve_left (exp_ne_zero _)

/-! ### The Hermite functions as an orthonormal basis -/

lemma memLp_herm (ha : 0 < a) (n : ℕ) : MemLp (fun t => (herm a n t : ℂ)) 2 := by
  have hc : Continuous fun t => (herm a n t : ℂ) :=
    continuous_ofReal.comp (continuous_herm ha n)
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine (integral_herm_herm ha n n).1.norm.congr (.of_forall fun t => ?_)
  simp only
  rw [norm_mul, pow_two]

/-- The Hermite function `h_n`, taken in the variable `√a t`, as a vector of `L²(ℝ)`. -/
noncomputable def hvec (ha : 0 < a) (n : ℕ) : L2R := (memLp_herm ha n).toLp _

theorem orthonormal_hvec (ha : 0 < a) : Orthonormal ℂ (hvec ha) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [hvec, hvec, inner_toLp]
  simp only [conj_ofReal]
  exact (integral_herm_herm ha m n).2

/-- The Hermite coefficients of a Gaussian: `⟨h_n, γ(i,w)⟩ = N_n (π/a)^{1/2} (w/√(2a))^n
e^{w²/(4a)}`. -/
lemma inner_hvec_gvec (ha : 0 < a) (n : ℕ) (w : ℂ) : ⟪hvec ha n, gvec ha UpperHalfPlane.I w⟫_ℂ =
    hermConst a n * (√(π / a) : ℝ) * (w / (√(2 * a) : ℝ)) ^ n * exp (w ^ 2 / (4 * a)) := by
  rw [hvec, gvec, inner_toLp]
  simp only [conj_ofReal, gauss_I]
  exact (integral_herm_exp ha n w).2

lemma norm_sq_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : H} {r : ℝ}
    (h : ⟪v, v⟫_ℂ = r) : ‖v‖ ^ 2 = r := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, h]
  exact ofReal_re r

lemma norm_gvec_sq (ha : 0 < a) (w : ℂ) :
    ‖gvec ha UpperHalfPlane.I w‖ ^ 2 = √(π / a) * Real.exp (w.re ^ 2 / a) := by
  have h1 := inner_gvec ha UpperHalfPlane.I UpperHalfPlane.I w w
  rw [qb_I] at h1
  have h2 : (conj w + w) ^ 2 / (4 * a) = ((w.re ^ 2 / a : ℝ) : ℂ) := by
    rw [add_comm, add_conj]
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    push_cast; field_simp; ring
  have h3 : ((π : ℂ) / a) ^ (1 / 2 : ℂ) = (√(π / a) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]; push_cast; rfl
  rw [h2, h3] at h1
  exact norm_sq_of_inner (h1.trans (by push_cast; rfl))

/-- Parseval's identity for the Gaussian `γ(i,w)`. -/
lemma hasSum_inner_hvec_gvec (ha : 0 < a) (w : ℂ) :
    HasSum (fun n => ‖⟪hvec ha n, gvec ha UpperHalfPlane.I w⟫_ℂ‖ ^ 2)
      (‖gvec ha UpperHalfPlane.I w‖ ^ 2) := by
  have hπ := Real.pi_pos
  have h1 : ∀ n, ‖⟪hvec ha n, gvec ha UpperHalfPlane.I w⟫_ℂ‖ ^ 2 =
      √(π / a) * Real.exp ((w ^ 2 / (4 * a)).re * 2) *
        ((‖w‖ ^ 2 / (2 * a)) ^ n / n.factorial) := fun n => by
    rw [inner_hvec_gvec, norm_mul, norm_mul, norm_mul, norm_pow, norm_div, norm_exp, norm_real,
      norm_real, norm_real, Real.norm_of_nonneg (hermConst_pos ha n).le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, mul_pow, hermConst_sq ha, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      ← pow_mul, mul_comm n 2, pow_mul, div_pow, Real.sq_sqrt (by positivity)]
    have h2 : √a / (n.factorial * √π) * (π / a) = √(π / a) / n.factorial := by
      rw [Real.sqrt_div hπ.le]
      have h3 : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
      have h4 : √π ≠ 0 := (Real.sqrt_pos.2 hπ).ne'
      field_simp
      rw [Real.sq_sqrt ha.le, Real.sq_sqrt hπ.le]; ring
    have h3 : ((2 : ℕ) : ℝ) * (w ^ 2 / (4 * a)).re = (w ^ 2 / (4 * a)).re * 2 := by
      push_cast; ring
    rw [h2, h3]
    ring
  simp only [h1]
  rw [norm_gvec_sq]
  have h2 : Real.exp (w.re ^ 2 / a) =
      Real.exp ((w ^ 2 / (4 * a)).re * 2) * Real.exp (‖w‖ ^ 2 / (2 * a)) := by
    rw [← Real.exp_add]
    congr 1
    have h3 : (w ^ 2 / (4 * a)).re = (w.re ^ 2 - w.im ^ 2) / (4 * a) := by
      have : (w ^ 2 / (4 * a) : ℂ) = ((1 / (4 * a) : ℝ) : ℂ) * w ^ 2 := by push_cast; ring
      rw [this, re_ofReal_mul, pow_two, mul_re]; ring
    rw [h3, ← normSq_eq_norm_sq, normSq_apply]
    field_simp; ring
  rw [h2, ← mul_assoc]
  refine HasSum.mul_left _ ?_
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

/-- If the squares of the coefficients of `v` with respect to an orthonormal sequence add up to
`‖v‖²`, then `v` is orthogonal to every vector orthogonal to the sequence. -/
lemma inner_eq_zero_of_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ℕ → H} (he : Orthonormal ℂ e) {v f : H} (hv : HasSum (fun n => ‖⟪e n, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2))
    (hf : ∀ n, ⟪e n, f⟫_ℂ = 0) : ⟪v, f⟫_ℂ = 0 := by
  have h1 : ∀ N, ‖v - ∑ n ∈ Finset.range N, ⟪e n, v⟫_ℂ • e n‖ ^ 2 =
      ‖v‖ ^ 2 - ∑ n ∈ Finset.range N, ‖⟪e n, v⟫_ℂ‖ ^ 2 := fun N => by
    set S := ∑ n ∈ Finset.range N, ⟪e n, v⟫_ℂ • e n with hS
    have h2 : ⟪S, v⟫_ℂ = ((∑ n ∈ Finset.range N, ‖⟪e n, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hS, sum_inner, ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [inner_smul_left, conj_mul', ofReal_pow]
    have h3 : ‖S‖ ^ 2 = ∑ n ∈ Finset.range N, ‖⟪e n, v⟫_ℂ‖ ^ 2 := by
      have h4 : ⟪S, S⟫_ℂ = ((∑ n ∈ Finset.range N, ‖⟪e n, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hS, he.inner_sum, ofReal_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [conj_mul', ofReal_pow]
      exact norm_sq_of_inner h4
    have h5 : RCLike.re ⟪v, S⟫_ℂ = ∑ n ∈ Finset.range N, ‖⟪e n, v⟫_ℂ‖ ^ 2 := by
      rw [inner_re_symm, h2]; exact ofReal_re _
    rw [@norm_sub_sq ℂ, h5, h3]; ring
  have h2 : Tendsto (fun N => ‖v - ∑ n ∈ Finset.range N, ⟪e n, v⟫_ℂ • e n‖) atTop (𝓝 0) := by
    have h3 := (tendsto_const_nhds (x := ‖v‖ ^ 2)).sub hv.tendsto_sum_nat
    simp only [← h1, sub_self] at h3
    have h4 := h3.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using h4
  have h3 : ∀ N, ‖⟪v, f⟫_ℂ‖ ≤ ‖v - ∑ n ∈ Finset.range N, ⟪e n, v⟫_ℂ • e n‖ * ‖f‖ := fun N => by
    have h4 : ⟪v, f⟫_ℂ = ⟪v - ∑ n ∈ Finset.range N, ⟪e n, v⟫_ℂ • e n, f⟫_ℂ := by
      rw [inner_sub_left, sum_inner]
      simp [inner_smul_left, hf]
    rw [h4]; exact norm_inner_le_norm _ _
  have h4 : ‖⟪v, f⟫_ℂ‖ ≤ 0 :=
    ge_of_tendsto' (by simpa using h2.mul_const ‖f‖) h3
  exact norm_le_zero_iff.1 h4

/-- **Theorem 3.2(iii), completeness**: only the zero function is orthogonal to all Hermite
functions. -/
theorem eq_zero_of_inner_hvec (ha : 0 < a) {f : L2R} (h : ∀ n, ⟪hvec ha n, f⟫_ℂ = 0) : f = 0 :=
  eq_zero_of_inner_gvec ha fun w =>
    inner_eq_zero_of_parseval (orthonormal_hvec ha) (hasSum_inner_hvec_gvec ha w) h

/-- **Theorem 3.2(iii)**: the Hermite functions `h_n`, taken in the variable `√a t` and normalized,
are an orthonormal basis of `L²(ℝ)`. -/
noncomputable def hermiteBasis (ha : 0 < a) : HilbertBasis ℕ ℂ L2R :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hvec ha) <| by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine eq_zero_of_inner_hvec ha fun n => ?_
    exact Submodule.mem_orthogonal _ _ |>.1 hf _ (Submodule.subset_span ⟨n, rfl⟩)

@[simp] theorem hermiteBasis_apply (ha : 0 < a) (n : ℕ) : hermiteBasis ha n = hvec ha n := by
  rw [hermiteBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end TwoApparatuses
