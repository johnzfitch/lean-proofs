/-
"Every Context Casts a Shadow", Section 6.3, first part: the differential entropy of a Gaussian
vector.

Mathlib has the multivariate Gaussian distribution, defined as the image of the standard one, but
neither its density nor differential entropy. Here the density of the standard Gaussian is found
from its characteristic function, and the entropy of `N(m, S)` from the change of variables
`x ↦ m + S^{1/2} x`: it is `½ log det(2πe S)`.
-/
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

namespace ContextShadow

open MeasureTheory ProbabilityTheory Real Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder

/-- The differential entropy `H(μ) = -∫ p log p dx = -∫ log p dμ` in nats, where `p` is the
density of `μ` with respect to Lebesgue measure. -/
noncomputable def diffEntropy {E : Type*} [MeasureSpace E] (μ : Measure E) : ℝ :=
  -∫ x, log (μ.rnDeriv volume x).toReal ∂μ

lemma diffEntropy_withDensity {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    {p : E → ℝ} (hp : Measurable p) (h0 : ∀ x, 0 ≤ p x) :
    diffEntropy ((volume : Measure E).withDensity fun x => ENNReal.ofReal (p x)) =
      -∫ x, log (p x) ∂(volume.withDensity fun x => ENNReal.ofReal (p x)) := by
  rw [diffEntropy]
  congr 1
  refine integral_congr_ae ?_
  have h1 := Measure.rnDeriv_withDensity (volume : Measure E) (f := fun x => ENNReal.ofReal (p x))
    (by fun_prop)
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le h1] with x hx
  rw [hx, ENNReal.toReal_ofReal (h0 x)]

variable {ι : Type*} [Fintype ι]

/-- The density of the standard Gaussian distribution. -/
noncomputable def stdDensity (ι : Type*) [Fintype ι] (x : EuclideanSpace ℝ ι) : ℝ :=
  (2 * π) ^ (-(Fintype.card ι / 2 : ℝ)) * exp (-(1 / 2) * ‖x‖ ^ 2)

lemma stdDensity_pos (x : EuclideanSpace ℝ ι) : 0 < stdDensity ι x := by
  have := pi_pos
  exact mul_pos (rpow_pos_of_pos (by positivity) _) (exp_pos _)

@[fun_prop]
lemma continuous_stdDensity : Continuous (stdDensity ι) := by unfold stdDensity; fun_prop

lemma integral_cexp_stdDensity (t : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι, (stdDensity ι x : ℂ) * Complex.exp (⟪x, t⟫ * Complex.I) =
      Complex.exp (-‖t‖ ^ 2 / 2) := by
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace (ι := ι)
    (b := (1 / 2 : ℂ)) (by norm_num) Complex.I t
  have h2 : ∀ x : EuclideanSpace ℝ ι, (stdDensity ι x : ℂ) * Complex.exp (⟪x, t⟫ * Complex.I) =
      ((2 * π : ℝ) ^ (-(Fintype.card ι / 2 : ℝ)) : ℝ) *
        Complex.exp (-(1 / 2) * ‖x‖ ^ 2 + Complex.I * ⟪t, x⟫) := fun x => by
    rw [stdDensity, Complex.exp_add, real_inner_comm, mul_comm Complex.I]
    push_cast
    ring
  simp_rw [h2]
  rw [integral_const_mul, h1, ← mul_assoc]
  have h3 : ((2 * π : ℝ) ^ (-(Fintype.card ι / 2 : ℝ)) : ℝ) *
      (π / (1 / 2 : ℂ)) ^ (Fintype.card ι / 2 : ℂ) = 1 := by
    have h4 : (π / (1 / 2 : ℂ)) ^ (Fintype.card ι / 2 : ℂ) =
        (((2 * π : ℝ) ^ (Fintype.card ι / 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity)]
      congr 1 <;> push_cast <;> ring
    rw [h4, ← Complex.ofReal_mul, ← rpow_add (by positivity), neg_add_cancel, rpow_zero,
      Complex.ofReal_one]
  rw [h3, one_mul, Complex.I_sq]
  congr 1; ring

lemma integrable_stdDensity : Integrable (stdDensity ι) := by
  by_contra h
  have h1 := integral_cexp_stdDensity (ι := ι) 0
  have h2 : ∫ x : EuclideanSpace ℝ ι, (stdDensity ι x : ℂ) *
      Complex.exp (⟪x, 0⟫ * Complex.I) = 0 := by
    have h3 : (fun x : EuclideanSpace ℝ ι => (stdDensity ι x : ℂ) *
        Complex.exp (⟪x, 0⟫ * Complex.I)) = fun x => ((stdDensity ι x : ℝ) : ℂ) := by
      funext x; simp
    rw [h3, integral_complex_ofReal, integral_undef h, Complex.ofReal_zero]
  rw [h2] at h1
  exact Complex.exp_ne_zero _ h1.symm

/-- The standard Gaussian distribution on `ℝ^ι` has the density
`(2π)^{-d/2} e^{-‖x‖²/2}`. -/
theorem stdGaussian_eq_withDensity :
    stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity fun x => ENNReal.ofReal (stdDensity ι x) := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
      fun x => ENNReal.ofReal (stdDensity ι x)) :=
    isFiniteMeasure_withDensity_ofReal integrable_stdDensity.2
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_stdGaussian, charFun_apply, ← integral_cexp_stdDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (stdDensity_pos x).le, Complex.real_smul]

lemma integrable_norm_sq_stdGaussian :
    Integrable (fun x => ‖x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) :=
  IsGaussian.memLp_two_id.integrable_norm_pow two_ne_zero

/-- `∫ ‖x‖² = d` for the standard Gaussian on `ℝ^d`. -/
lemma integral_norm_sq_stdGaussian :
    ∫ x, ‖x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) = Fintype.card ι := by
  classical
  have h1 : ∀ i : ι, ∫ x : EuclideanSpace ℝ ι, x i ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) = 1 := by
    intro i
    have h2 := variance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
      (S := (1 : Matrix ι ι ℝ)) Matrix.PosSemidef.one i
    rw [multivariateGaussian_zero_one, variance_eq_integral (by fun_prop)] at h2
    have h3 : ∫ x : EuclideanSpace ℝ ι, x i ∂stdGaussian (EuclideanSpace ℝ ι) = 0 :=
      integral_strongDual_stdGaussian (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    simpa [h3] using h2
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun i _ => ?_]
  · simp [h1]
  · have h2 := IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))
    exact (h2.continuousLinearMap_comp
      (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)).integrable_sq

/-! ### The change of variables -/

/-- The image of a measure with density `p` under an invertible map `f` that multiplies Lebesgue
measure by `c` has the density `c p(f⁻¹ y)`. -/
lemma map_withDensity_of_map_volume {E : Type*} [MeasureSpace E] {f : E ≃ᵐ E} {c : ℝ} (hc : 0 ≤ c)
    (hf : (volume : Measure E).map f = ENNReal.ofReal c • volume) {p : E → ℝ} (hp : Measurable p) :
    ((volume : Measure E).withDensity fun x => ENNReal.ofReal (p x)).map f =
      volume.withDensity fun y => ENNReal.ofReal (c * p (f.symm y)) := by
  have hq : Measurable fun y => ENNReal.ofReal (p (f.symm y)) :=
    (hp.comp f.symm.measurable).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply f.measurable hs, withDensity_apply _ (f.measurable hs),
    withDensity_apply _ hs]
  have h1 : ∫⁻ x in f ⁻¹' s, ENNReal.ofReal (p x) =
      ∫⁻ x in f ⁻¹' s, ENNReal.ofReal (p (f.symm (f x))) := by simp
  rw [h1, ← setLIntegral_map hs hq f.measurable, hf, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hq]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_mul hc]

variable [DecidableEq ι]

lemma det_sqrt_sq {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    0 < (CFC.sqrt S).det ∧ (CFC.sqrt S).det ^ 2 = S.det := by
  have h1 : (CFC.sqrt S).det ^ 2 = S.det := by
    rw [sq, ← det_mul, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  have h2 : 0 ≤ (CFC.sqrt S).det :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).det_nonneg
  refine ⟨lt_of_le_of_ne h2 fun h0 => ?_, h1⟩
  rw [← h0] at h1
  have := hS.det_pos
  simp at h1
  linarith

/-- **The entropy of a Gaussian vector**, `H(N(m, S)) = ½ log det(2πe S)` for positive definite
`S`. The paper quotes this formula from Cover and Thomas. -/
theorem diffEntropy_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    diffEntropy (multivariateGaussian m S) = 1 / 2 * log ((2 * π * exp 1) • S).det := by
  obtain ⟨hd, hd2⟩ := det_sqrt_sq hS
  set D := (CFC.sqrt S).det with hD
  set A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) with hA
  have hdet : LinearMap.det (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = D := by
    rw [hA, coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.det_toLin]
  let e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    (LinearMap.equivOfDetNeZero _ (hdet ▸ hd.ne')).toContinuousLinearEquiv
  have he : ∀ x, e x = A x := fun x => rfl
  let f : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
    (e.toHomeomorph.trans (Homeomorph.addLeft m)).toMeasurableEquiv
  have hfx : ∀ x, f x = m + A x := fun x => rfl
  have hvol : (volume : Measure (EuclideanSpace ℝ ι)).map f = ENNReal.ofReal D⁻¹ • volume := by
    have h1 : (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
        (fun x => m + x) ∘ (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := funext hfx
    have hA' : Measurable (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :=
      A.continuous.measurable
    rw [h1, ← Measure.map_map (measurable_const_add m) hA',
      Measure.map_linearMap_addHaar_eq_smul_addHaar _ (hdet ▸ hd.ne'), Measure.map_smul,
      map_add_left_eq_self, hdet, abs_of_pos (inv_pos.2 hd)]
    exact (measurable_const_add m).aemeasurable
  have h1 : multivariateGaussian m S = volume.withDensity fun y =>
      ENNReal.ofReal (D⁻¹ * stdDensity ι (f.symm y)) := by
    rw [← map_withDensity_of_map_volume (inv_pos.2 hd).le hvol (by fun_prop),
      ← stdGaussian_eq_withDensity]
    rfl
  have h2 : ∀ x, 0 < D⁻¹ * stdDensity ι x := fun x => mul_pos (inv_pos.2 hd) (stdDensity_pos x)
  have hm : Measurable fun y => D⁻¹ * stdDensity ι (f.symm y) :=
    ((continuous_stdDensity.measurable.comp f.symm.measurable).const_mul _)
  have h3 : diffEntropy (multivariateGaussian m S) =
      -∫ x, log (D⁻¹ * stdDensity ι x) ∂stdGaussian (EuclideanSpace ℝ ι) := by
    rw [h1, diffEntropy_withDensity hm fun y => (h2 _).le,
      ← map_withDensity_of_map_volume (inv_pos.2 hd).le hvol (by fun_prop),
      ← stdGaussian_eq_withDensity, integral_map_equiv]
    simp
  have h4 : ∀ x, log (D⁻¹ * stdDensity ι x) =
      (-log D - Fintype.card ι / 2 * log (2 * π)) + -(1 / 2) * ‖x‖ ^ 2 := fun x => by
    have := pi_pos
    rw [log_mul (inv_pos.2 hd).ne' (stdDensity_pos x).ne', stdDensity, log_mul
      (rpow_pos_of_pos (by positivity) _).ne' (exp_pos _).ne', log_exp, log_rpow (by positivity),
      log_inv]
    ring
  rw [h3]
  simp_rw [h4]
  have hπ := pi_pos
  have hc : 0 < 2 * π * exp 1 := by positivity
  rw [integral_add (integrable_const _) (integrable_norm_sq_stdGaussian.const_mul _),
    integral_const_mul, integral_norm_sq_stdGaussian, integral_const, det_smul,
    log_mul (pow_pos hc _).ne' hS.det_pos.ne', log_pow, log_mul (by positivity) (exp_pos 1).ne',
    log_exp, ← hd2, log_pow]
  simp
  ring

end ContextShadow
