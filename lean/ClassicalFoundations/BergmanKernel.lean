/-
"Classical Foundations", step 1 of the proof of Theorem 3.5: the reproducing property of the
weighted Bergman space on the upper half-plane.

`A²_k(ℍ)` is the space of holomorphic functions `F` on the upper half-plane with
`∫ |F(τ)|² (Im τ)^{k-2} dx dy < ∞`. This file proves, for `k > 1`, that the kernel functions
`(τ + iy)^{-k}` belong to it and that `∫ conj((τ + iy)^{-k}) F(τ) (Im τ)^{k-2} dx dy = C i^k F(iy)`
with `C = 4π 2^{-k} / (k-1)`, and for `k ≤ 1` that no kernel function belongs to it.

The Cayley transform `z ↦ iy(1+z)/(1-z)` turns the integral into
`∫ (1-|z|²)^{k-2} G(z) dA` over the unit disc, where `G(z) = (1-z)^{-k} F(τ(z))` is holomorphic with
`G(0) = F(iy)`. In polar coordinates the mean value property gives `G(0)` times
`∫ (1-|z|²)^{k-2} dA = π/(k-1)`.
-/
import ContextShadow.Mock
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space

namespace ClassicalFoundations

open Complex Set Filter Topology ComplexConjugate MeasureTheory ContextShadow
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### The Cayley transform -/

/-- The Cayley transform `z ↦ i y (1 + z) / (1 - z)`, which maps the unit disc onto the upper
half-plane and `0` to `iy`. -/
noncomputable def cay (y : ℝ) (z : ℂ) : ℂ := y * I * (1 + z) / (1 - z)

variable {y : ℝ} {z : ℂ}

lemma one_sub_re_pos (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (1 - z).re := by
  have h1 : ‖z‖ < 1 := by simpa using hz
  have h2 := (le_abs_self _).trans (abs_re_le_norm z)
  simp only [sub_re, one_re]
  linarith

lemma one_sub_ne_zero (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - z ≠ 0 := fun h => by
  have := one_sub_re_pos hz
  rw [h, zero_re] at this
  exact lt_irrefl _ this

lemma cay_add (hz : z ∈ Metric.ball (0 : ℂ) 1) : cay y z + y * I = 2 * y * I / (1 - z) := by
  have h := one_sub_ne_zero hz
  rw [cay]; field_simp; ring

lemma cay_im (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (cay y z).im = y * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  have h := one_sub_ne_zero hz
  have h1 : cay y z = ((y / normSq (1 - z) : ℝ) : ℂ) * (I * (1 + z) * conj (1 - z)) := by
    rw [cay, div_eq_mul_inv, inv_def]; push_cast; ring
  rw [h1, im_ofReal_mul, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp [normSq_apply]
  ring

lemma cay_im_pos (hy : 0 < y) (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (cay y z).im := by
  have h1 : ‖z‖ < 1 := by simpa using hz
  have h2 := norm_pos_iff.2 (one_sub_ne_zero hz)
  rw [cay_im hz]
  have h3 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  positivity

lemma cay_image (hy : 0 < y) : cay y '' Metric.ball 0 1 = upperHalfPlaneSet := by
  ext τ
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact cay_im_pos hy hz
  · intro hτ
    have hτ : 0 < τ.im := hτ
    have h0 : τ + y * I ≠ 0 := fun h => by
      have := congrArg im h
      simp at this
      linarith
    refine ⟨(τ - y * I) / (τ + y * I), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 h0)]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp
      nlinarith [mul_pos hτ hy]
    · have h1 : 1 - (τ - y * I) / (τ + y * I) = 2 * y * I / (τ + y * I) := by
        field_simp; ring
      have h2 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      rw [cay, h1]
      field_simp
      ring

lemma cay_injOn (hy : 0 < y) : InjOn (cay y) (Metric.ball 0 1) := by
  intro z hz w hw h
  have h1 := cay_add (y := y) hz
  rw [h, cay_add hw] at h1
  have h2 := one_sub_ne_zero hz
  have h3 := one_sub_ne_zero hw
  have h4 : (2 * y * I : ℂ) ≠ 0 := by simp [hy.ne']
  rw [div_eq_div_iff h3 h2] at h1
  have h5 := mul_left_cancel₀ h4 h1
  linear_combination -h5

lemma cay_hasDerivAt (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (cay y) (2 * y * I / (1 - z) ^ 2) z := by
  have h := one_sub_ne_zero hz
  have h1 : HasDerivAt (fun z : ℂ => y * I * (1 + z)) (y * I) z := by
    simpa using ((hasDerivAt_id z).const_add 1).const_mul (y * I : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => 1 - z) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  refine (h1.div h2 h).congr_deriv ?_
  field_simp
  ring

/-- The derivative of the Cayley transform as a real linear map. -/
noncomputable def cayD (y : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (2 * y * I / (1 - z) ^ 2) : ℂ →L[ℂ] ℂ).restrictScalars ℝ

lemma cayD_det : |(cayD y z).det| = 4 * y ^ 2 / ‖1 - z‖ ^ 4 := by
  have h : ∀ a : ℂ, ((ContinuousLinearMap.toSpanSingleton ℂ a : ℂ →L[ℂ] ℂ).restrictScalars ℝ).det =
      normSq a := by
    intro a
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply, ContinuousLinearMap.det]
    congr 1
    ext z
    simp [mul_comm]
  rw [cayD, h, abs_of_nonneg (normSq_nonneg _), normSq_eq_norm_sq]
  simp only [norm_div, norm_mul, norm_pow, norm_I, norm_real, RCLike.norm_ofNat, Real.norm_eq_abs]
  rw [div_pow, mul_one, mul_pow, sq_abs]
  ring

lemma cay_hasFDerivWithinAt (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasFDerivWithinAt (cay y) (cayD y z) (Metric.ball 0 1) z :=
  (cay_hasDerivAt hz).hasFDerivAt.restrictScalars ℝ |>.hasFDerivWithinAt

theorem setIntegral_cay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hy : 0 < y)
    (Φ : ℂ → E) : ∫ τ in upperHalfPlaneSet, Φ τ =
      ∫ z in Metric.ball (0 : ℂ) 1, (4 * y ^ 2 / ‖1 - z‖ ^ 4) • Φ (cay y z) := by
  rw [← cay_image hy, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    (fun z hz => cay_hasFDerivWithinAt hz) (cay_injOn hy)]
  simp_rw [cayD_det]

theorem integrableOn_cay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hy : 0 < y)
    (Φ : ℂ → E) : IntegrableOn Φ upperHalfPlaneSet ↔
      IntegrableOn (fun z => (4 * y ^ 2 / ‖1 - z‖ ^ 4) • Φ (cay y z)) (Metric.ball (0 : ℂ) 1) := by
  rw [← cay_image hy, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_ball (fun z hz => cay_hasFDerivWithinAt hz) (cay_injOn hy)]
  simp_rw [cayD_det]

/-! ### The kernel functions under the Cayley transform -/

lemma cpow_cay (hy : 0 < y) (hz : z ∈ Metric.ball (0 : ℂ) 1) (k : ℝ) :
    (cay y z + y * I) ^ (-(k : ℂ)) =
      ((2 * y) ^ (-k) : ℝ) * I ^ (-(k : ℂ)) * (1 - z) ^ (k : ℂ) := by
  have h0 := one_sub_ne_zero hz
  have h1 := one_sub_re_pos hz
  have h2 : 0 < 2 * y := by positivity
  have h3 : cay y z + y * I = ((2 * y : ℝ) : ℂ) * (I * (1 - z)⁻¹) := by
    rw [cay_add hz]; push_cast; ring
  have h4 : 0 < ((1 - z)⁻¹).re := by rw [inv_re]; exact div_pos h1 (normSq_pos.2 h0)
  have h5 := abs_arg_lt_pi_div_two_iff.2 (Or.inl h4)
  have h6 : (1 - z).arg ≠ Real.pi := by
    have := abs_arg_lt_pi_div_two_iff.2 (Or.inl h1)
    intro h
    rw [h, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  have h7 : (I * (1 - z)⁻¹) ^ (-(k : ℂ)) = I ^ (-(k : ℂ)) * ((1 - z)⁻¹) ^ (-(k : ℂ)) := by
    have hI := inv_ne_zero h0
    rw [cpow_def_of_ne_zero (mul_ne_zero I_ne_zero hI), cpow_def_of_ne_zero I_ne_zero,
      cpow_def_of_ne_zero hI, ← exp_add, ← add_mul]
    congr 2
    refine log_mul_eq_add_log_iff I_ne_zero hI |>.2 ?_
    rw [arg_I]
    obtain ⟨h8, h9⟩ := abs_lt.1 h5
    constructor <;> linarith [Real.pi_pos]
  rw [h3, ofReal_mul_cpow h2 (mul_ne_zero I_ne_zero (inv_ne_zero h0)), h7, inv_cpow _ _ h6,
    cpow_neg (1 - z), inv_inv, ofReal_cpow h2.le, ofReal_neg]
  ring


/-- The density `(1 - |z|²)^{k-2}` on the unit disc. -/
noncomputable def discW (k : ℝ) (z : ℂ) : ℝ := (1 - ‖z‖ ^ 2) ^ (k - 2)

lemma one_sub_sq_pos (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  have h1 : ‖z‖ < 1 := by simpa using hz
  nlinarith [norm_nonneg z]

/-- The weight `y^{k-2} dx dy` in the disc. -/
lemma weight_cay (hy : 0 < y) (hz : z ∈ Metric.ball (0 : ℂ) 1) (k : ℝ) :
    4 * y ^ 2 / ‖1 - z‖ ^ 4 * (cay y z).im ^ (k - 2) =
      4 * y ^ k * discW k z * ‖1 - z‖ ^ (-(2 * k)) := by
  have h1 := norm_pos_iff.2 (one_sub_ne_zero hz)
  have h2 := one_sub_sq_pos hz
  have h3 : y ^ k = y ^ 2 * y ^ (k - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hy]; norm_num
  have h4 : ‖1 - z‖ ^ (-(2 * k)) = (‖1 - z‖ ^ 4)⁻¹ * ((‖1 - z‖ ^ 2) ^ (k - 2))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h1.le, ← Real.rpow_neg h1.le,
      ← Real.rpow_neg h1.le, ← Real.rpow_add h1]
    congr 1; push_cast; ring
  rw [cay_im hz, discW, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hy.le h2.le,
    h3, h4]
  ring

/-- `y^{k-2} |(τ + iy)^{-k}|²` in the disc. -/
lemma sq_kernel_cay (hy : 0 < y) (hz : z ∈ Metric.ball (0 : ℂ) 1) (k : ℝ) :
    4 * y ^ 2 / ‖1 - z‖ ^ 4 * ((cay y z).im ^ (k - 2) *
      ‖(cay y z + y * I) ^ (-(k : ℂ))‖ ^ 2) = 4 * y ^ k * (2 * y) ^ (-(2 * k)) * discW k z := by
  have h1 := norm_pos_iff.2 (one_sub_ne_zero hz)
  have h2 : ‖I ^ (-(k : ℂ))‖ = 1 := by rw [norm_cpow_of_ne_zero I_ne_zero]; simp
  have h3 : ‖(1 - z) ^ (k : ℂ)‖ = ‖1 - z‖ ^ k := by
    rw [norm_cpow_of_ne_zero (one_sub_ne_zero hz)]; simp
  have h4 : (0 : ℝ) < 2 * y := by positivity
  rw [← mul_assoc, weight_cay hy hz, cpow_cay hy hz, norm_mul, norm_mul, h2, h3, norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg h4.le _), mul_one, mul_pow, ← Real.rpow_mul_natCast h4.le,
    ← Real.rpow_mul_natCast h1.le]
  have h5 : ‖1 - z‖ ^ (-(2 * k)) * ‖1 - z‖ ^ (k * (2 : ℕ)) = 1 := by
    rw [← Real.rpow_add h1]; push_cast; ring_nf; simp
  have h6 : -k * (2 : ℕ) = -(2 * k) := by push_cast; ring
  rw [h6]
  linear_combination 4 * y ^ k * discW k z * (2 * y) ^ (-(2 * k)) * h5

lemma conj_I_cpow (k : ℝ) : conj (I ^ (-(k : ℂ))) = I ^ (k : ℂ) := by
  have h2 : ‖I ^ (-(k : ℂ))‖ = 1 := by rw [norm_cpow_of_ne_zero I_ne_zero]; simp
  have h3 : conj (I ^ (-(k : ℂ))) * I ^ (-(k : ℂ)) = 1 := by rw [conj_mul', h2]; simp
  rw [eq_inv_of_mul_eq_one_left h3, cpow_neg, inv_inv]

/-- `y^{k-2} conj((τ + iy)^{-k}) F(τ)` in the disc. -/
lemma kernel_mul_cay (hy : 0 < y) (hz : z ∈ Metric.ball (0 : ℂ) 1) (k : ℝ) (F : ℂ → ℂ) :
    ((4 * y ^ 2 / ‖1 - z‖ ^ 4 : ℝ) : ℂ) * (((cay y z).im ^ (k - 2) : ℝ) *
      (conj ((cay y z + y * I) ^ (-(k : ℂ))) * F (cay y z))) =
    ((4 * y ^ k * (2 * y) ^ (-k) : ℝ) : ℂ) * I ^ (k : ℂ) *
      ((discW k z : ℝ) * ((1 - z) ^ (-(k : ℂ)) * F (cay y z))) := by
  have h0 := one_sub_ne_zero hz
  have h1 := norm_pos_iff.2 h0
  have h2 := conj_I_cpow k
  have h3 : ‖(1 - z) ^ (k : ℂ)‖ = ‖1 - z‖ ^ k := by
    rw [norm_cpow_of_ne_zero h0]; simp
  have h4 : ((‖1 - z‖ ^ (-(2 * k)) : ℝ) : ℂ) * conj ((1 - z) ^ (k : ℂ)) = (1 - z) ^ (-(k : ℂ)) := by
    have h5 : (1 - z) ^ (k : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, h0]
    rw [cpow_neg]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc, conj_mul', h3]
    norm_cast
    rw [← Real.rpow_mul_natCast h1.le, ← Real.rpow_add h1]
    push_cast; ring_nf; simp
  have h6 := congrArg (fun x : ℝ => (x : ℂ)) (weight_cay hy hz k)
  simp only [ofReal_mul (4 * y ^ 2 / ‖1 - z‖ ^ 4)] at h6
  rw [← mul_assoc, h6, cpow_cay hy hz, map_mul, map_mul, h2, conj_ofReal, ← h4]
  push_cast
  ring


/-! ### Integrals over the disc in polar coordinates -/

theorem integrable_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    Integrable f ↔ IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p))
      polarCoord.target := by
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
    measurableEquivRealProd.symm.measurableEmbedding]
  have h1 : ∀ g : ℝ × ℝ → E, Integrable g ↔
      IntegrableOn (fun p => p.1 • g (polarCoord.symm p)) polarCoord.target := by
    intro g
    rw [← integrableOn_univ, ← integrableOn_congr_set_ae polarCoord_source_ae_eq_univ,
      ← polarCoord.symm_image_target_eq_source,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        polarCoord.open_target.measurableSet
        (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn]
    refine integrableOn_congr_fun (fun p hp => ?_) polarCoord.open_target.measurableSet
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]
  rw [h1]
  rfl

/-- The rectangle `(0, 1) × (-π, π)` of polar coordinates of the disc. -/
def rect : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-Real.pi) Real.pi

lemma polar_mem_ball {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 1 ↔ p ∈ rect := by
  have h1 : 0 < p.1 := hp.1
  rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos h1]
  exact ⟨fun h => ⟨⟨h1, h⟩, hp.2⟩, fun h => h.1.2⟩

lemma rect_subset : rect ⊆ polarCoord.target := fun _ hp => ⟨hp.1.1, hp.2⟩

lemma measurableSet_rect : MeasurableSet rect := measurableSet_Ioo.prod measurableSet_Ioo

lemma indicator_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    p.1 • (Metric.ball (0 : ℂ) 1).indicator f (Complex.polarCoord.symm p) =
      rect.indicator (fun p => p.1 • f (Complex.polarCoord.symm p)) p := by
  by_cases h : p ∈ rect
  · rw [indicator_of_mem h, indicator_of_mem ((polar_mem_ball hp).2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((polar_mem_ball hp).1 h')),
      smul_zero]

theorem integrableOn_ball_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    IntegrableOn f (Metric.ball 0 1) ↔
      IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)) rect := by
  rw [← integrable_indicator_iff measurableSet_ball, integrable_polar,
    integrableOn_congr_fun (fun p hp => indicator_polar f hp) polarCoord.open_target.measurableSet,
    IntegrableOn, integrable_indicator_iff measurableSet_rect, IntegrableOn,
    Measure.restrict_restrict measurableSet_rect, inter_eq_left.2 rect_subset]
  rfl

theorem setIntegral_ball_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ z in Metric.ball 0 1, f z =
      ∫ p in rect, p.1 • f (Complex.polarCoord.symm p) := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => indicator_polar f hp,
    setIntegral_indicator measurableSet_rect, inter_eq_right.2 rect_subset]

lemma hasDerivAt_disc {k : ℝ} (hk : 1 < k) {r : ℝ} (hr : r ^ 2 < 1) :
    HasDerivAt (fun r : ℝ => -(1 - r ^ 2) ^ (k - 1) / (2 * (k - 1))) (r * (1 - r ^ 2) ^ (k - 2))
      r := by
  have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub 1
  have h2 := (h1.rpow_const (p := k - 1) (Or.inl (by linarith : (0 : ℝ) < 1 - r ^ 2).ne'))
  refine (h2.neg.div_const (2 * (k - 1))).congr_deriv ?_
  have h3 : k - 1 ≠ 0 := by linarith
  rw [show k - 1 - 1 = k - 2 by ring]
  field_simp

/-- `∫_0^1 r (1 - r²)^{k-2} dr = 1 / (2(k-1))` for `k > 1`. -/
lemma integral_disc {k : ℝ} (hk : 1 < k) :
    IntegrableOn (fun r : ℝ => r * (1 - r ^ 2) ^ (k - 2)) (Ioc 0 1) ∧
      ∫ r in Ioc (0 : ℝ) 1, r * (1 - r ^ 2) ^ (k - 2) = 1 / (2 * (k - 1)) := by
  have hc : ContinuousOn (fun r : ℝ => -(1 - r ^ 2) ^ (k - 1) / (2 * (k - 1))) (Icc 0 1) :=
    (((continuous_const.sub (continuous_pow 2)).rpow_const
      fun r => Or.inr (by linarith)).neg.div_const _).continuousOn
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun r : ℝ => -(1 - r ^ 2) ^ (k - 1) / (2 * (k - 1))) (r * (1 - r ^ 2) ^ (k - 2)) r :=
    fun r hr => hasDerivAt_disc hk (by nlinarith [hr.1, hr.2])
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun r hr =>
    mul_nonneg hr.1.le (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)
  refine ⟨hi, ?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi)]
  have h3 : k - 1 ≠ 0 := by linarith
  simp [h3]
  field_simp

lemma not_integrable_disc {k : ℝ} (hk : k ≤ 1) :
    ¬ IntegrableOn (fun r : ℝ => r * (1 - r ^ 2) ^ (k - 2)) (Ioc 0 1) := by
  intro h
  have h1 : IntegrableOn (fun r : ℝ => (1 - r)⁻¹) (Ioo (1 / 2) 1) := by
    refine Integrable.mono' ((h.mono_set (Ioo_subset_Ioc_self.trans
      (Ioc_subset_Ioc_left (by norm_num)))).const_mul 4) (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun r hr => ?_)
    obtain ⟨h2, h3⟩ := hr
    have h4 : 0 < 1 - r := by linarith
    have h5 : 0 < 1 - r ^ 2 := by nlinarith
    rw [Real.norm_of_nonneg (inv_nonneg.2 h4.le)]
    have h6 : (1 - r ^ 2) ^ (-1 : ℝ) ≤ (1 - r ^ 2) ^ (k - 2) :=
      Real.rpow_le_rpow_of_exponent_ge h5 (by nlinarith) (by linarith)
    rw [Real.rpow_neg_one] at h6
    have h7 : (1 - r)⁻¹ ≤ 2 * (1 - r ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h4 h5]
      nlinarith
    have h8 : 0 < (1 - r ^ 2)⁻¹ := inv_pos.2 h5
    nlinarith
  have h2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)).2 h1
  have h5 := h2.comp_sub_left 1
  simp only [sub_sub_cancel] at h5
  rw [intervalIntegrable_inv_iff] at h5
  norm_num at h5


/-- **Mean value property** with a radial weight on the disc: for `k > 1` and `G` holomorphic on
the disc, `∫ (1 - |z|²)^{k-2} G(z) dA = π G(0) / (k-1)` when the integral converges. -/
theorem integral_disc_mul {k : ℝ} (hk : 1 < k) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1))
    (hi : IntegrableOn (fun z => ((1 - ‖z‖ ^ 2) ^ (k - 2) : ℝ) • G z) (Metric.ball 0 1)) :
    ∫ z in Metric.ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2) ^ (k - 2) : ℝ) • G z =
      ((Real.pi / (k - 1) : ℝ) : ℂ) * G 0 := by
  rw [integrableOn_ball_polar] at hi
  rw [setIntegral_ball_polar, rect, Measure.volume_eq_prod, setIntegral_prod _ (by
    rwa [rect, Measure.volume_eq_prod] at hi)]
  have h1 : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
      r • (((1 - ‖Complex.polarCoord.symm (r, θ)‖ ^ 2) ^ (k - 2) : ℝ) •
        G (Complex.polarCoord.symm (r, θ))) =
      ((r * (1 - r ^ 2) ^ (k - 2) : ℝ) : ℂ) * (2 * Real.pi * G 0) := by
    intro r hr
    have h2 : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
      intro θ
      rw [Complex.polarCoord_symm_apply, circleMap, exp_mul_I]
      simp
    have h3 : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball 0 1 :=
      Metric.closedBall_subset_ball (by rw [abs_of_pos hr.1]; exact hr.2)
    have h4 : Real.circleAverage G 0 r = G 0 :=
      circleAverage_of_differentiable_on_off_countable (s := ∅) countable_empty
        (hG.continuousOn.mono h3) fun z hz =>
          (hG z (h3 (Metric.ball_subset_closedBall hz.1))).differentiableAt
            (Metric.isOpen_ball.mem_nhds (h3 (Metric.ball_subset_closedBall hz.1)))
    have h5 : ∫ θ in Ioo (-Real.pi) Real.pi, G (circleMap 0 r θ) = 2 * Real.pi * G 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
        (by linarith [Real.pi_pos]), ← h4, Real.circleAverage]
      have h6 : Function.Periodic (fun θ => G (circleMap 0 r θ)) (2 * Real.pi) := by
        intro θ
        simp only
        rw [periodic_circleMap]
      have h7 := h6.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h7
      rw [h7, real_smul, ← mul_assoc]
      have h8 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      push_cast at h8 ⊢
      rw [mul_inv_cancel₀ h8, one_mul]
    simp_rw [h2, norm_circleMap_zero, sq_abs, real_smul]
    rw [integral_const_mul, integral_const_mul, h5]
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_mul_const, integral_complex_ofReal,
    ← integral_Ioc_eq_integral_Ioo, (integral_disc hk).2]
  have h2 : (k : ℂ) - 1 ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; linarith
  push_cast
  field_simp


/-- `(1 - |z|²)^{k-2}` is integrable over the disc exactly for `k > 1`. -/
lemma integrableOn_discW_iff {k : ℝ} :
    IntegrableOn (discW k) (Metric.ball 0 1) ↔ 1 < k := by
  have h0 : IntegrableOn (discW k) (Metric.ball 0 1) ↔ IntegrableOn
      (fun p : ℝ × ℝ => p.1 * (1 - p.1 ^ 2) ^ (k - 2) * 1) (Ioo 0 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    rw [integrableOn_ball_polar, rect]
    refine integrableOn_congr_fun (fun p hp => ?_) measurableSet_rect
    rw [discW, Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul, mul_one]
  rw [h0, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  constructor
  · intro h
    by_contra hk
    have h1 := (integrable_prod_iff' h.aestronglyMeasurable).1 h |>.1
    have h2 : (volume.restrict (Ioo (-Real.pi) Real.pi)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
      simp [Real.pi_pos]
    have : (ae (volume.restrict (Ioo (-Real.pi) Real.pi))).NeBot := ae_neBot.2 h2
    obtain ⟨θ, hθ⟩ := h1.exists
    refine not_integrable_disc (not_lt.1 hk) ?_
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    simp only [mul_one] at hθ
    exact hθ
  · intro hk
    exact ((integral_disc hk).1.mono_set Ioo_subset_Ioc_self).mul_prod
      (integrable_const (1 : ℝ))

/-! ### The measure of the Bergman space -/

/-- The measure `(Im τ)^{k-2} dx dy` on the upper half-plane. -/
noncomputable def bergMeasure (k : ℝ) : Measure ℂ :=
  (volume.restrict upperHalfPlaneSet).withDensity fun τ => ENNReal.ofReal (τ.im ^ (k - 2))

lemma measurable_im_rpow (p : ℝ) : Measurable fun τ : ℂ => ENNReal.ofReal (τ.im ^ p) := by
  fun_prop

lemma integrable_berg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℝ) (f : ℂ → E) :
    Integrable f (bergMeasure k) ↔
      IntegrableOn (fun τ => τ.im ^ (k - 2) • f τ) upperHalfPlaneSet := by
  rw [bergMeasure, integrable_withDensity_iff_integrable_smul' (measurable_im_rpow _)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrableOn_congr_fun (fun τ hτ => ?_) isOpen_upperHalfPlaneSet.measurableSet
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (le_of_lt hτ) _)]

lemma integral_berg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℝ) (f : ℂ → E) :
    ∫ τ, f τ ∂bergMeasure k = ∫ τ in upperHalfPlaneSet, τ.im ^ (k - 2) • f τ := by
  rw [bergMeasure, integral_withDensity_eq_integral_toReal_smul (measurable_im_rpow _)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun τ hτ => ?_
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (le_of_lt hτ) _)]

lemma aestronglyMeasurable_berg {F : ℂ → ℂ} (hF : ContinuousOn F upperHalfPlaneSet) (k : ℝ) :
    AEStronglyMeasurable F (bergMeasure k) :=
  (hF.aestronglyMeasurable isOpen_upperHalfPlaneSet.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- The kernel function `(τ + iy)^{-k}`. -/
noncomputable def kerF (k y : ℝ) (τ : ℂ) : ℂ := (τ + y * I) ^ (-(k : ℂ))

lemma differentiableOn_kerF (k : ℝ) (hy : 0 < y) :
    DifferentiableOn ℂ (kerF k y) upperHalfPlaneSet := by
  refine DifferentiableOn.cpow (by fun_prop) (by fun_prop) fun τ hτ => Or.inr ?_
  have hτ : 0 < τ.im := hτ
  have : (τ + y * I).im = τ.im + y := by simp
  rw [this]
  exact (add_pos hτ hy).ne'

/-- **Theorem 3.5, step 1.** The kernel function `(τ + iy)^{-k}` is square integrable for the
measure `(Im τ)^{k-2} dx dy` exactly if `k > 1`. So the restriction `k > 1` is needed for the
statement that the extension of the reconstruction lies in `A²_k(ℍ)`. -/
theorem memLp_kerF_iff (k : ℝ) (hy : 0 < y) : MemLp (kerF k y) 2 (bergMeasure k) ↔ 1 < k := by
  have h1 : (4 * y ^ k * (2 * y) ^ (-(2 * k)) : ℝ) ≠ 0 := by positivity
  rw [memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_berg (differentiableOn_kerF k hy).continuousOn k),
    integrable_berg, integrableOn_cay hy, ← integrableOn_discW_iff]
  have h2 : IntegrableOn (fun z => (4 * y ^ 2 / ‖1 - z‖ ^ 4) • (cay y z).im ^ (k - 2) •
      ‖kerF k y (cay y z)‖ ^ 2) (Metric.ball 0 1) ↔
      IntegrableOn (fun z => (4 * y ^ k * (2 * y) ^ (-(2 * k))) • discW k z) (Metric.ball 0 1) :=
    integrableOn_congr_fun (fun z hz => sq_kernel_cay hy hz k) measurableSet_ball
  rw [h2]
  exact integrable_smul_iff h1 (discW k)

/-- The constant `C = 4π 2^{-k} / (k-1)`. -/
noncomputable def bergC (k : ℝ) : ℝ := 4 * Real.pi * 2 ^ (-k) / (k - 1)

lemma bergC_pos {k : ℝ} (hk : 1 < k) : 0 < bergC k := by
  have h : 0 < k - 1 := by linarith
  have := Real.pi_pos
  unfold bergC; positivity

/-- **The reproducing property.** For `k > 1`, `y > 0` and a holomorphic function `F` on the upper
half-plane with `∫ |F|² (Im τ)^{k-2} dx dy < ∞`,
`∫ conj((τ + iy)^{-k}) F(τ) (Im τ)^{k-2} dx dy = C i^k F(iy)`. -/
theorem integral_kerF_mul {k : ℝ} (hk : 1 < k) (hy : 0 < y) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hF2 : MemLp F 2 (bergMeasure k)) :
    ∫ τ, conj (kerF k y τ) * F τ ∂bergMeasure k = bergC k * I ^ (k : ℂ) * F (y * I) := by
  have h0 : Integrable (fun τ => conj (kerF k y τ) * F τ) (bergMeasure k) :=
    (((memLp_kerF_iff k hy).2 hk).star).integrable_mul hF2
  set c : ℂ := ((4 * y ^ k * (2 * y) ^ (-k) : ℝ) : ℂ) * I ^ (k : ℂ) with hc
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (ofReal_ne_zero.2 (by positivity)) ?_
    simp [cpow_eq_zero_iff, I_ne_zero]
  set G : ℂ → ℂ := fun z => (1 - z) ^ (-(k : ℂ)) * F (cay y z) with hG
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 1) := by
    refine DifferentiableOn.mul ?_ (hF.comp (fun z hz =>
      (cay_hasDerivAt hz).differentiableAt.differentiableWithinAt) fun z hz => cay_im_pos hy hz)
    exact DifferentiableOn.cpow (by fun_prop) (by fun_prop) fun z hz => Or.inl (one_sub_re_pos hz)
  have key : ∀ z ∈ Metric.ball (0 : ℂ) 1, (4 * y ^ 2 / ‖1 - z‖ ^ 4) • (cay y z).im ^ (k - 2) •
      (conj (kerF k y (cay y z)) * F (cay y z)) = c * (((1 - ‖z‖ ^ 2) ^ (k - 2) : ℝ) • G z) := by
    intro z hz
    have := kernel_mul_cay hy hz k F
    simp only [real_smul, kerF]
    rw [this]
    simp only [discW, hG, hc]
  rw [integrable_berg, integrableOn_cay hy, integrableOn_congr_fun key measurableSet_ball,
    IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc0)] at h0
  rw [integral_berg, setIntegral_cay hy, setIntegral_congr_fun measurableSet_ball key,
    integral_const_mul, integral_disc_mul hk hGd h0]
  have h1 : G 0 = F (y * I) := by simp [hG, cay]
  have h2 : 4 * y ^ k * (2 * y) ^ (-k) * (Real.pi / (k - 1)) = bergC k := by
    have h3 : y ^ k * y ^ (-k) = 1 := by rw [← Real.rpow_add hy]; simp
    rw [bergC, Real.mul_rpow two_pos.le hy.le]
    linear_combination 4 * 2 ^ (-k) * (Real.pi / (k - 1)) * h3
  rw [h1, hc, ← h2]
  push_cast
  ring

end ClassicalFoundations
