/-
"Spectral Foundations of the Bridge Theorem" (supplement to "The Measure Deformation Bridge"),
Section 1: the Liouville unitary and the normal form of the recency operator, on the half-line.

* `lioU` is the unitary `U : L²((0,∞), y^{k-2}dy) → L²(ℝ, dt)`, `(Uf)(t) = e^{(k-1)t/2} f(e^t)`, of
  Definition 1.2, and `lioU_apply`, `lioU_symm_apply` are the formulas for `U` and for its inverse
  (Lemma 1.3).
* `liouville_identity` is the computation of Lemma 1.4: `U L_k U⁻¹ g = -g'' + V_0 g` for every twice
  differentiable `g`.
* `plane_wave` is the statement about `e^{iξt}` in Remark 1.5.

The scalars are `ℝ` or `ℂ`. The statement of Lemma 1.4 for the self-adjoint operators is in
`Friedrichs.lean`, and the spectrum of Remark 1.5 in `Spectrum.lean`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

namespace MeasureDeformation

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The Petersson measure `dμ_P = y^{k-2} dy` on `X = (0, ∞)`. -/
noncomputable def petersson (k : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun y => ENNReal.ofReal (y ^ (k - 2))

/-- The formula of Definition 1.2: `(U f)(t) = e^{(k-1)t/2} f(e^t)`. -/
noncomputable def lio (k : ℝ) (f : ℝ → 𝕜) (t : ℝ) : 𝕜 :=
  Real.exp ((k - 1) * t / 2) • f (Real.exp t)

/-- The formula for the inverse: `(U⁻¹ g)(y) = e^{-(k-1)t/2} g(t)` with `t = log y`. -/
noncomputable def lioInv (k : ℝ) (g : ℝ → 𝕜) (y : ℝ) : 𝕜 :=
  Real.exp (-((k - 1) * Real.log y / 2)) • g (Real.log y)

lemma lio_lioInv (k : ℝ) (g : ℝ → 𝕜) : lio k (lioInv k g) = g := by
  funext t
  rw [lio, lioInv, Real.log_exp, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

lemma lioInv_lio (k : ℝ) (f : ℝ → 𝕜) {y : ℝ} (hy : 0 < y) : lioInv k (lio k f) y = f y := by
  rw [lioInv, lio, Real.exp_log hy, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_smul]

lemma measurableEmbedding_exp : MeasurableEmbedding Real.exp :=
  Real.continuous_exp.measurableEmbedding Real.exp_injective

/-- In the variable `t = log y` the measure `y^{k-2} dy` is `e^{(k-1)t} dt`. -/
theorem map_exp_petersson (k : ℝ) :
    Measure.map Real.exp (volume.withDensity fun t => ENNReal.ofReal (Real.exp ((k - 1) * t))) =
      petersson k := by
  ext A hA
  have hB : MeasurableSet (Real.exp ⁻¹' A) := Real.measurable_exp hA
  have e : A ∩ Ioi 0 = Real.exp '' (Real.exp ⁻¹' A) := by
    rw [image_preimage_eq_inter_range, Real.range_exp]
  rw [petersson, Measure.map_apply Real.measurable_exp hA, withDensity_apply _ hB,
    withDensity_apply _ hA, Measure.restrict_restrict hA, e,
    lintegral_image_eq_lintegral_abs_deriv_mul hB
      (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
  refine lintegral_congr fun t => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (Real.exp_pos t), ← Real.exp_mul,
    ← Real.exp_add]
  congr 2; ring

lemma lintegral_petersson (k : ℝ) (F : ℝ → ℝ≥0∞) : ∫⁻ y, F y ∂petersson k =
    ∫⁻ t, ENNReal.ofReal (Real.exp ((k - 1) * t)) * F (Real.exp t) := by
  rw [← map_exp_petersson, measurableEmbedding_exp.lintegral_map,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (.of_forall fun t => ENNReal.ofReal_lt_top)]
  rfl

lemma ae_petersson (k : ℝ) {p : ℝ → Prop} : (∀ᵐ y ∂petersson k, p y) ↔ ∀ᵐ t, p (Real.exp t) := by
  rw [← map_exp_petersson, measurableEmbedding_exp.ae_map_iff, ae_withDensity_iff' (by fun_prop)]
  refine eventually_congr (.of_forall fun t => ?_)
  simp [Real.exp_pos]

/-- Integrals with respect to `y^{k-2} dy`. -/
lemma integral_petersson {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℝ)
    (f : ℝ → E) : ∫ y, f y ∂petersson k = ∫ t, Real.exp ((k - 1) * t) • f (Real.exp t) := by
  rw [← map_exp_petersson, measurableEmbedding_exp.integral_map,
    integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (.of_forall fun t => by simp)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma integral_petersson_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℝ)
    (f : ℝ → E) : ∫ y, f y ∂petersson k = ∫ y in Ioi 0, y ^ (k - 2) • f y := by
  rw [petersson, integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
    (.of_forall fun t => by simp)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (mem_Ioi.1 hy).le _)]

lemma aestronglyMeasurable_lio (k : ℝ) {f : ℝ → 𝕜} (hf : AEStronglyMeasurable f (petersson k)) :
    AEStronglyMeasurable (lio k f) volume := by
  rw [← map_exp_petersson, measurableEmbedding_exp.aestronglyMeasurable_map_iff] at hf
  refine (by fun_prop : Continuous fun t => Real.exp ((k - 1) * t / 2)).aestronglyMeasurable.smul
    (hf.mono_ac (withDensity_absolutelyContinuous' (by fun_prop) (.of_forall fun t => ?_)))
  simp [Real.exp_pos]

lemma aestronglyMeasurable_lioInv (k : ℝ) {g : ℝ → 𝕜} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (lioInv k g) (petersson k) := by
  rw [← map_exp_petersson, measurableEmbedding_exp.aestronglyMeasurable_map_iff]
  have h : lioInv k g ∘ Real.exp = fun t => Real.exp (-((k - 1) * t / 2)) • g t := by
    funext t; simp [lioInv]
  rw [h]
  exact ((by fun_prop : Continuous fun t => Real.exp (-((k - 1) * t / 2))).aestronglyMeasurable.smul
    hg).mono_ac (withDensity_absolutelyContinuous _ _)

/-- `U` preserves the norm (Lemma 1.3). -/
theorem eLpNorm_lio (k : ℝ) {f : ℝ → 𝕜} (hf : AEStronglyMeasurable f (petersson k)) :
    eLpNorm (lio k f) 2 volume = eLpNorm f 2 (petersson k) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_lio k hf),
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    lintegral_petersson]
  congr 1
  refine lintegral_congr fun t => ?_
  rw [lio, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    Real.enorm_eq_ofReal (Real.exp_pos _).le, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← Real.exp_mul, ENNReal.toReal_ofNat, div_mul_cancel₀ _ two_ne_zero]

lemma memLp_lio (k : ℝ) {f : ℝ → 𝕜} (hf : MemLp f 2 (petersson k)) : MemLp (lio k f) 2 volume := by
  rw [memLp_iff, eLpNorm_lio k hf.aestronglyMeasurable]
  exact hf

lemma memLp_lioInv (k : ℝ) {g : ℝ → 𝕜} (hg : MemLp g 2 volume) :
    MemLp (lioInv k g) 2 (petersson k) := by
  rw [memLp_iff, ← eLpNorm_lio k (aestronglyMeasurable_lioInv k hg.aestronglyMeasurable),
    lio_lioInv]
  exact hg

/-- **Definition 1.2 and Lemma 1.3**: the Liouville unitary
`U : L²((0,∞), y^{k-2}dy) → L²(ℝ, dt)`. It is linear, bijective and preserves the norm. -/
noncomputable def lioU (𝕜 : Type*) [RCLike 𝕜] (k : ℝ) :
    Lp 𝕜 2 (petersson k) ≃ₗᵢ[𝕜] Lp 𝕜 2 (volume : Measure ℝ) where
  toFun f := (memLp_lio k (Lp.memLp f)).toLp _
  invFun g := (memLp_lioInv k (Lp.memLp g)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(ae_petersson k).1 (Lp.coeFn_add f g)] with t ht
    simp only [lio, Pi.add_apply, ht, smul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(ae_petersson k).1 (Lp.coeFn_smul c f)] with t ht
    simp only [lio, Pi.smul_apply, ht, smul_eq_mul, mul_smul_comm]
  left_inv f := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    rw [EventuallyEq, ae_petersson]
    filter_upwards [(memLp_lio k (Lp.memLp f)).coeFn_toLp] with t ht
    rw [lioInv, Real.log_exp, ht, lio, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_smul]
  right_inv g := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    filter_upwards [(ae_petersson k).1 (memLp_lioInv k (Lp.memLp g)).coeFn_toLp] with t ht
    rw [lio, ht]
    exact congrFun (lio_lioInv k _) t
  norm_map' f := by
    change ‖(memLp_lio k (Lp.memLp f)).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_lio k (Lp.aestronglyMeasurable f), Lp.norm_def]

/-- `(U f)(t) = e^{(k-1)t/2} f(e^t)`. -/
theorem lioU_apply (k : ℝ) (f : Lp 𝕜 2 (petersson k)) :
    lioU 𝕜 k f =ᵐ[volume] fun t => Real.exp ((k - 1) * t / 2) • f (Real.exp t) :=
  (memLp_lio k (Lp.memLp f)).coeFn_toLp

/-- `(U⁻¹ g)(y) = e^{-(k-1)t/2} g(t)` with `t = log y`. -/
theorem lioU_symm_apply (k : ℝ) (g : Lp 𝕜 2 (volume : Measure ℝ)) :
    (lioU 𝕜 k).symm g =ᵐ[petersson k]
      fun y => Real.exp (-((k - 1) * Real.log y / 2)) • g (Real.log y) :=
  (memLp_lioInv k (Lp.memLp g)).coeFn_toLp

lemma lioU_toLp (k : ℝ) {f : ℝ → 𝕜} (hf : MemLp f 2 (petersson k)) :
    lioU 𝕜 k (hf.toLp f) = (memLp_lio k hf).toLp (lio k f) := by
  refine Lp.ext ((lioU_apply k _).trans ?_)
  filter_upwards [(ae_petersson k).1 hf.coeFn_toLp, (memLp_lio k hf).coeFn_toLp] with t h1 h2
  rw [h1, h2, lio]

/-! ### The differential expression -/

/-- The differential expression of Definition 1.1, `L_k f = -y^{2-k} ∂_y (y^k ∂_y f)`. -/
noncomputable def recExpr (k : ℝ) (f : ℝ → 𝕜) (y : ℝ) : 𝕜 :=
  -(y ^ (2 - k) • deriv (fun z => z ^ k • deriv f z) y)

/-- The potential `V_0(k) = (k-1)²/4`. -/
noncomputable def V0 (k : ℝ) : ℝ := (k - 1) ^ 2 / 4

/-- The derivative of `U⁻¹ g`: `y^k f'(y) = e^{(k-1)t/2} (g'(t) - (k-1)/2 g(t))`, Steps 1 and 2 of
the proof of Lemma 1.4. -/
lemma hasDerivAt_lioInv (k : ℝ) {g : ℝ → 𝕜} {g' : 𝕜} {y : ℝ} (hy : 0 < y)
    (hg : HasDerivAt g g' (Real.log y)) :
    HasDerivAt (lioInv k g) (y ^ (-k) • Real.exp ((k - 1) * Real.log y / 2) •
      (g' - ((k - 1) / 2) • g (Real.log y))) y := by
  have hl := Real.hasDerivAt_log hy.ne'
  have h1 : HasDerivAt (fun y => Real.exp (-((k - 1) * Real.log y / 2)))
      (Real.exp (-((k - 1) * Real.log y / 2)) * -((k - 1) * y⁻¹ / 2)) y :=
    ((hl.const_mul (k - 1)).div_const 2).neg.exp
  have h2 := h1.smul (hg.scomp y hl)
  refine h2.congr_deriv ?_
  have e : y ^ (-k) * Real.exp ((k - 1) * Real.log y / 2) =
      Real.exp (-((k - 1) * Real.log y / 2)) * y⁻¹ := by
    rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
    conv_rhs => rw [← Real.exp_log hy, Real.log_exp, ← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  rw [smul_smul (y ^ (-k)), e, Function.comp]
  module

/-- **Lemma 1.4 as a computation**: `U L_k U⁻¹ g = -g'' + V_0 g` at every point, for every twice
differentiable `g` and every real `k`. -/
theorem liouville_identity (k : ℝ) {g g' g'' : ℝ → 𝕜} (h1 : ∀ t, HasDerivAt g (g' t) t)
    (h2 : ∀ t, HasDerivAt g' (g'' t) t) (t : ℝ) :
    lio k (recExpr k (lioInv k g)) t = -g'' t + V0 k • g t := by
  have hd : ∀ y, 0 < y → y ^ k • deriv (lioInv k g) y = Real.exp ((k - 1) * Real.log y / 2) •
      (g' (Real.log y) - ((k - 1) / 2) • g (Real.log y)) := fun y hy => by
    rw [(hasDerivAt_lioInv k hy (h1 _)).deriv, smul_smul, ← Real.rpow_add hy, add_neg_cancel,
      Real.rpow_zero, one_smul]
  have hy := Real.exp_pos t
  have hl := Real.hasDerivAt_log hy.ne'
  have h3 : HasDerivAt (fun y => Real.exp ((k - 1) * Real.log y / 2))
      (Real.exp ((k - 1) * Real.log (Real.exp t) / 2) * ((k - 1) * (Real.exp t)⁻¹ / 2))
      (Real.exp t) := ((hl.const_mul (k - 1)).div_const 2).exp
  have h4 := h3.smul (((h2 _).scomp _ hl).sub (((h1 _).scomp _ hl).const_smul ((k - 1) / 2)))
  have h5 : deriv (fun z => z ^ k • deriv (lioInv k g) z) (Real.exp t) = _ :=
    (h4.congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds hy] with y hy
      exact hd y hy)).deriv
  rw [lio, recExpr, h5]
  simp only [Function.comp, Pi.sub_apply, Pi.smul_apply, Real.log_exp]
  have e1 : Real.exp ((k - 1) * t / 2) * Real.exp t ^ (2 - k) * Real.exp ((k - 1) * t / 2) *
      (Real.exp t)⁻¹ = 1 := by
    rw [← Real.exp_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      Real.exp_eq_one_iff]
    ring
  have e2 : ∀ x : 𝕜, Real.exp ((k - 1) * t / 2) • Real.exp t ^ (2 - k) •
      Real.exp ((k - 1) * t / 2) • (Real.exp t)⁻¹ • x = x := fun x => by
    rw [smul_smul, smul_smul, smul_smul, e1, one_smul]
  rw [smul_neg, neg_eq_iff_eq_neg]
  refine Eq.trans ?_ (e2 _)
  rw [V0]
  module

/-- The same for the solution of `L_k`: `L_k (U⁻¹ g) = U⁻¹ (-g'' + V_0 g)` on `(0, ∞)`. -/
theorem recExpr_lioInv (k : ℝ) {g g' g'' : ℝ → 𝕜} (h1 : ∀ t, HasDerivAt g (g' t) t)
    (h2 : ∀ t, HasDerivAt g' (g'' t) t) {y : ℝ} (hy : 0 < y) :
    recExpr k (lioInv k g) y = lioInv k (fun t => -g'' t + V0 k • g t) y := by
  rw [← lioInv_lio k (recExpr k (lioInv k g)) hy]
  congr 1
  funext t
  exact liouville_identity k h1 h2 t

/-- **Remark 1.5, the generalized eigenfunctions**:
`-(e^{iξt})'' + V_0 e^{iξt} = (V_0 + ξ²) e^{iξt}`, and at `k = 3/2` the floor is `V_0 = 1/16`. -/
theorem plane_wave (k ξ t : ℝ) :
    -deriv (deriv fun t : ℝ => Complex.exp (Complex.I * ξ * t)) t +
        V0 k * Complex.exp (Complex.I * ξ * t) =
      ((V0 k + ξ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * t) ∧ V0 (3 / 2) = 1 / 16 := by
  have h : ∀ c : ℂ, ∀ t : ℝ, HasDerivAt (fun t : ℝ => c * Complex.exp (Complex.I * ξ * t))
      (c * (Complex.I * ξ) * Complex.exp (Complex.I * ξ * t)) t := fun c t => by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * ξ * (t : ℂ)) (Complex.I * ξ) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * ξ)
    exact (h1.cexp.const_mul c).congr_deriv (by ring)
  have h1 : deriv (fun t : ℝ => Complex.exp (Complex.I * ξ * t)) =
      fun t : ℝ => Complex.I * ξ * Complex.exp (Complex.I * ξ * t) := by
    funext t
    have := (h 1 t).deriv
    simpa using this
  refine ⟨?_, by rw [V0]; norm_num⟩
  rw [h1, (h _ t).deriv]
  push_cast
  linear_combination (-(ξ : ℂ) ^ 2 * Complex.exp (Complex.I * ξ * t)) * Complex.I_sq

end MeasureDeformation
