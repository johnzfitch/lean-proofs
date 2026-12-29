/-
"Every Context Casts a Shadow", Corollaries 5.7 and 5.8 and the trace inequality of Proposition 6.7.

The one-dimensional Sobolev inequality is proved with explicit constants: a function on `[ε, Y]`
is at most its average plus the integral of its derivative, and both are bounded by the weighted
`L²` norms with the inequality of Cauchy and Schwarz. Applied to `R` it gives the trace
inequality, applied to `y^k R'` it bounds the boundary terms of Corollary 5.8(i). The last section
shows that the Neumann conditions of Theorem 5.6 are needed: `R(y) = y` is a counterexample.
-/
import ContextShadow.ErrorSpectrum
import Mathlib.Analysis.Normed.Module.DoubleDual

namespace ContextShadow

open Real Set MeasureTheory RecencyOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k ε Y : ℝ}

/-! ### Corollary 5.7 -/

/-- The projection of `R` on the orthogonal complement of the ground state `φ_0`. -/
noncomputable def nonHarmonic (k ε Y : ℝ) (R : ℝ → E) (y : ℝ) : E :=
  R y - phi k ε Y 0 y • coef k ε Y R 0

variable [FiniteDimensional ℝ E]

/-- `‖P^⊥ R‖² = Σ_{n ≥ 1} ‖c_n‖²`. -/
lemma hasSum_nonHarmonic (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : MemLp R 2 (muP k ε Y)) :
    HasSum (fun n => ‖coef k ε Y R (n + 1)‖ ^ 2) (normSq k ε Y (nonHarmonic k ε Y R)) := by
  have h0 : MemLp (fun y => coords E (R y)) 2 (muP k ε Y) :=
    (coords E).lipschitzWith.comp_memLp (map_zero _) h
  have h1 := hasSum_remainder hε hY h0 1
  simp only [vcoeff_coords, LinearIsometryEquiv.norm_map, remainder, Finset.sum_range_one,
    ← map_smul, ← map_sub] at h1
  exact h1

/-- **Corollary 5.7, inequality (26).** For every `R` of finite energy, without a condition at the
endpoints, `‖P^⊥ R‖² ≤ λ_1⁻¹ E(R)`, where `P^⊥` is the projection on the orthogonal complement of
`ker L_k = span {φ_0}`. -/
theorem gap_coercivity (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : FormDom k ε Y R) :
    normSq k ε Y (nonHarmonic k ε Y R) ≤ (lam k (log (Y / ε)) 1)⁻¹ * energy k ε Y R := by
  have h1 := remainder_le_energy hε hY (formDom_coords h) one_ne_zero
  rw [energy_coords] at h1
  simp only [vcoeff_coords, LinearIsometryEquiv.norm_map, remainder, Finset.sum_range_one,
    ← map_smul, ← map_sub] at h1
  rw [inv_mul_eq_div]
  exact h1

/-- Corollary 5.7: the first positive eigenvalue is above `(k-1)²/4`. -/
theorem gap_lower_bound (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    (k - 1) ^ 2 / 4 < lam k (log (Y / ε)) 1 := lt_lam k (span_pos hε hY) one_ne_zero

/-- Corollary 5.7: `ker L_k` consists of the constants, the multiples of `φ_0`. -/
theorem harmonic_iff (hε : 0 < ε) (hY : ε < Y) {u : ℝ → ℝ} :
    IsGround k ε Y u ↔ ∃ c, ∀ y ∈ Icc ε Y, u y = c * phi k ε Y 0 y := by
  rw [isGround_iff hε hY]
  have h0 : 0 < pip k ε Y (fun _ => 1) (fun _ => 1) := pip_one_pos hε hY
  have h1 := sqrt_pos.2 h0
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c * √(pip k ε Y (fun _ => 1) (fun _ => 1)), fun y hy => ?_⟩
    rw [hc y hy, phi_zero hε hY (hε.trans_le hy.1)]
    field_simp
  · rintro ⟨c, hc⟩
    refine ⟨c * (1 / √(pip k ε Y (fun _ => 1) (fun _ => 1))), fun y hy => ?_⟩
    rw [hc y hy, phi_zero hε hY (hε.trans_le hy.1)]

/-- Corollary 5.7: `E(R) = ⟨L_k R, R⟩` when `R` satisfies the Neumann conditions. -/
theorem energy_eq_inner_recOp (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R')
    (h0 : R' ε = 0) (h1 : R' Y = 0) :
    energy k ε Y R = ∫ y in ε..Y, inner ℝ (recOp k R' y) (R y) * y ^ (k - 2) := by
  let l : ∀ _ : Fin (Module.finrank ℝ E), E →L[ℝ] ℝ := fun i =>
    (EuclideanSpace.proj i).comp (coords E).toContinuousLinearEquiv.toContinuousLinearMap
  have hl : ∀ i x, l i x = coords E x i := fun _ _ => rfl
  have e : ∀ u' : ℝ → ℝ, recencyOp k u' = recOp k u' := fun u' => by
    funext y; simp [recencyOp, recOp]
  have h2 : ∀ i, RecencyDom k ε Y (fun y => coords E (R y) i) (fun y => coords E (R' y) i) :=
    fun i => by
    obtain ⟨h3, -⟩ := h.functional hε hY (l i)
    simp only [hl] at h3
    refine ⟨h3.hasDeriv, h3.ac, ?_, ?_, ?_⟩
    · rw [e]; exact h3.sq
    · rw [h0, map_zero]; rfl
    · rw [h1, map_zero]; rfl
  have h3 := (energy_eq_inner hε hY h2).2
  rw [energy_coords] at h3
  have h4 : ∀ i, pip k ε Y (recencyOp k fun y => coords E (R' y) i) (fun y => coords E (R y) i) =
      ∫ y, coords E (recOp k R' y) i * coords E (R y) i ∂muP k ε Y := fun i => by
    rw [pip_eq hε hY, e]
    refine integral_congr_ae ?_
    filter_upwards [(ae_muP_iff hε).2 (h.functional hε hY (l i)).2] with y hy
    simp only [hl] at hy
    rw [hy]
  have h5 : ∀ i, Integrable (fun y => coords E (recOp k R' y) i * coords E (R y) i)
      (muP k ε Y) := fun i =>
    MemLp.integrable_mul ((l i).comp_memLp' h.sq) ((l i).comp_memLp' (h.memLp hε hY))
  rw [h3, Finset.sum_congr rfl fun i _ => h4 i, ← integral_finsetSum _ fun i _ => h5 i,
    ← integral_muP hε hY]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change _ = inner ℝ (recOp k R' y) (R y)
  rw [← (coords E).inner_map_map, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ### A Sobolev inequality -/

/-- The inequality of Cauchy and Schwarz with a weight `y^p`. -/
lemma cs_weight (hε : 0 < ε) (hY : ε < Y) (p : ℝ) {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioc ε Y)))
    (hi : IntervalIntegrable (fun y => y ^ p * f y ^ 2) volume ε Y) :
    IntervalIntegrable f volume ε Y ∧
      ∫ y in ε..Y, f y ≤ √(∫ y in ε..Y, y ^ (-p)) * √(∫ y in ε..Y, y ^ p * f y ^ 2) := by
  have hw : IntervalIntegrable (fun y : ℝ => y ^ (-p)) volume ε Y :=
    (continuousOn_rpow_Icc' hε (-p)).intervalIntegrable_of_Icc hY.le
  have key : ∀ s : ℝ, ∀ y ∈ Ioc ε Y, 2 * s * f y ≤ s ^ 2 * y ^ (-p) + y ^ p * f y ^ 2 := by
    intro s y hy
    have h0 := hε.trans hy.1
    have h1 : 0 < y ^ p := rpow_pos_of_pos h0 p
    rw [rpow_neg h0.le]
    have h2 : 0 ≤ (y ^ p)⁻¹ * (s - y ^ p * f y) ^ 2 := by positivity
    have h3 : (y ^ p)⁻¹ * (s - y ^ p * f y) ^ 2 =
        s ^ 2 * (y ^ p)⁻¹ + y ^ p * f y ^ 2 - 2 * s * f y := by field_simp; ring
    linarith
  have hfi : IntervalIntegrable f volume ε Y := by
    have h1 := (hw.const_mul (1 ^ 2)).add hi
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le] at h1 ⊢
    refine Integrable.mono' h1 hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (hf y)]
    have := key 1 y hy
    have h2 := hf y
    linarith
  refine ⟨hfi, ?_⟩
  set A := ∫ y in ε..Y, y ^ (-p) with hA
  set B := ∫ y in ε..Y, y ^ p * f y ^ 2 with hB
  have hA0 : 0 < A := intervalIntegral.intervalIntegral_pos_of_pos_on hw
    (fun y hy => rpow_pos_of_pos (hε.trans hy.1) _) hY
  have h2 : ∀ s : ℝ, 2 * s * (∫ y in ε..Y, f y) ≤ s ^ 2 * A + B := by
    intro s
    rw [hA, hB, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hw.const_mul _) hi]
    refine intervalIntegral.integral_mono_ae_restrict hY.le (hfi.const_mul _)
      ((hw.const_mul _).add hi) ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact key s y hy
  have h3 := h2 ((∫ y in ε..Y, f y) / A)
  rw [← sqrt_mul hA0.le]
  refine le_sqrt_of_sq_le ?_
  have h4 : 2 * ((∫ y in ε..Y, f y) / A) * (∫ y in ε..Y, f y) -
      ((∫ y in ε..Y, f y) / A) ^ 2 * A = (∫ y in ε..Y, f y) ^ 2 / A := by field_simp; ring
  rw [← div_le_iff₀' hA0]
  linarith

/-- **A Sobolev inequality on an interval**: an absolutely continuous function is at most its
average plus the integral of its derivative. -/
theorem sobolev_L1 (hY : ε < Y) {P : ℝ → E} (hP : AbsolutelyContinuousOnInterval P ε Y)
    (hi : IntervalIntegrable (fun y => ‖deriv P y‖) volume ε Y) {z : ℝ} (hz : z ∈ Icc ε Y) :
    ‖P z‖ ≤ (Y - ε)⁻¹ * (∫ y in ε..Y, ‖P y‖) + ∫ y in ε..Y, ‖deriv P y‖ := by
  set D := ∫ y in ε..Y, ‖deriv P y‖ with hD
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg hY.le fun _ _ => norm_nonneg _
  -- the oscillation is at most the integral of the derivative
  have h1 : ∀ y ∈ Icc ε Y, ‖P z - P y‖ ≤ D := by
    intro y hy
    refine NormedSpace.norm_le_dual_bound ℝ _ hD0 fun l => ?_
    have hsub : uIcc y z ⊆ uIcc ε Y := by
      rw [uIcc_of_le hY.le]; exact uIcc_subset_Icc hy hz
    have h2 := ((ac_functional hP l).mono hsub).integral_deriv_eq_sub
    have hii : IntervalIntegrable (fun y => ‖l‖ * ‖deriv P y‖) volume ε Y := hi.const_mul _
    have h3 : ∀ᵐ y ∂volume.restrict (Ioc ε Y),
        ‖deriv (fun y => l (P y)) y‖ ≤ ‖l‖ * ‖deriv P y‖ := by
      filter_upwards [ae_deriv_functional hY hP l] with y hy
      rw [hy.2]; exact l.le_opNorm _
    rw [map_sub, ← h2, mul_comm, hD, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hY.le]
    have h4 : uIoc y z ⊆ Ioc ε Y := Ioc_subset_Ioc (le_min hy.1 hz.1) (max_le hy.2 hz.2)
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le] at hii
    refine (setIntegral_mono_on_ae (g := fun y => ‖l‖ * ‖deriv P y‖) ?_ (hii.mono_set h4)
      measurableSet_uIoc ?_).trans (setIntegral_mono_set hii
        (ae_of_all _ fun y => by positivity) h4.eventuallyLE)
    · refine (Integrable.mono' (hii.mono_set h4) ?_ ?_)
      · exact (aestronglyMeasurable_deriv _ _).norm
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset h4 h3] with y hy
        rwa [norm_norm]
    · exact (ae_restrict_iff' measurableSet_uIoc).1
        (ae_restrict_of_ae_restrict_of_subset h4 h3)
  have hc := hP.continuousOn
  rw [uIcc_of_le hY.le] at hc
  have h5 : ∫ _ in ε..Y, ‖P z‖ ≤ ∫ y in ε..Y, (‖P y‖ + D) := by
    refine intervalIntegral.integral_mono_on hY.le (by simp)
      ((hc.norm.add continuousOn_const).intervalIntegrable_of_Icc hY.le) fun y hy => ?_
    have := norm_le_norm_add_norm_sub' (P z) (P y)
    linarith [h1 y hy]
  have hYε : 0 < Y - ε := sub_pos.2 hY
  rw [intervalIntegral.integral_add (hc.norm.intervalIntegrable_of_Icc hY.le) (by simp),
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    at h5
  rw [← le_div_iff₀' hYε, add_div, mul_div_cancel_left₀ _ hYε.ne'] at h5
  rwa [inv_mul_eq_div]

/-! ### The trace inequality -/

/-- The Sobolev constant `C_sob = (Y - ε)⁻¹ (∫ y^{2-k} dy)^{1/2} + (∫ y^{-k} dy)^{1/2}`. -/
noncomputable def sobC (k ε Y : ℝ) : ℝ :=
  (Y - ε)⁻¹ * √(∫ y in ε..Y, y ^ (2 - k)) + √(∫ y in ε..Y, y ^ (-k))

lemma sobC_nonneg (hY : ε < Y) : 0 ≤ sobC k ε Y := by
  have : 0 < Y - ε := sub_pos.2 hY
  rw [sobC]; positivity

/-- **Proposition 6.7, the Sobolev inequality**: `|R(z)| ≤ C_sob (‖R‖² + E(R))^{1/2}` at every
point `z` of `[ε, Y]`, in particular at the boundary `z = Y`. The constant depends on `k`, `ε`,
`Y` only. -/
theorem trace_le (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : FormDom k ε Y R) {z : ℝ}
    (hz : z ∈ Icc ε Y) : ‖R z‖ ≤ sobC k ε Y * √(normSq k ε Y R + energy k ε Y R) := by
  have hc := h.ac.continuousOn
  rw [uIcc_of_le hY.le] at hc
  have h1 := cs_weight hε hY k (f := fun y => ‖deriv R y‖) (fun _ => norm_nonneg _)
    (aestronglyMeasurable_deriv R _).norm h.int
  have h2 := cs_weight hε hY (k - 2) (f := fun y => ‖R y‖) (fun _ => norm_nonneg _)
    ((hc.norm.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (((continuousOn_rpow_Icc' hε (k - 2)).mul (hc.norm.pow 2)).intervalIntegrable_of_Icc hY.le)
  have h3 := sobolev_L1 hY h.ac h1.1 hz
  have e1 : ∫ y in ε..Y, y ^ (k - 2) * ‖R y‖ ^ 2 = normSq k ε Y R := by
    simp only [normSq, mul_comm]
  have e2 : ∫ y in ε..Y, y ^ k * ‖deriv R y‖ ^ 2 = energy k ε Y R := rfl
  have hn := normSq_nonneg (k := k) hε hY R
  have he := energy_nonneg (k := k) hε hY R
  have h4 : √(normSq k ε Y R) ≤ √(normSq k ε Y R + energy k ε Y R) := sqrt_le_sqrt (by linarith)
  have h5 : √(energy k ε Y R) ≤ √(normSq k ε Y R + energy k ε Y R) := sqrt_le_sqrt (by linarith)
  have hYε : 0 < (Y - ε)⁻¹ := inv_pos.2 (sub_pos.2 hY)
  replace h1 := h1.2
  replace h2 := h2.2
  rw [e2] at h1
  rw [e1, neg_sub] at h2
  calc ‖R z‖ ≤ _ := h3
    _ ≤ (Y - ε)⁻¹ * (√(∫ y in ε..Y, y ^ (2 - k)) * √(normSq k ε Y R + energy k ε Y R)) +
        √(∫ y in ε..Y, y ^ (-k)) * √(normSq k ε Y R + energy k ε Y R) := by
      gcongr
      · exact h2.trans (by gcongr)
      · exact h1.trans (by gcongr)
    _ = _ := by rw [sobC]; ring

/-! ### Corollary 5.8 -/

/-- The value of a normalized eigenfunction `φ_n`, `n ≥ 1`, at the left end. -/
lemma phi_left (hε : 0 < ε) (hY : ε < Y) {n : ℕ} (hn : n ≠ 0) :
    phi k ε Y n ε = ε ^ (-shift k) / √(log (Y / ε) / 2 *
      (1 + shift k ^ 2 * log (Y / ε) ^ 2 / (n ^ 2 * π ^ 2))) := by
  rw [phi, linv, nmode, div_self hε.ne', log_one, integral_mode_sq _ (span_pos hε hY) hn,
    mode_eq _ _ hn]
  simp only [mul_zero, zero_div, cos_zero, sin_zero, add_zero]
  ring

/-- The value of `φ_n`, `n ≥ 1`, at the right end. -/
lemma phi_right (hε : 0 < ε) (hY : ε < Y) {n : ℕ} (hn : n ≠ 0) :
    phi k ε Y n Y = (-1) ^ n * (Y ^ (-shift k) / √(log (Y / ε) / 2 *
      (1 + shift k ^ 2 * log (Y / ε) ^ 2 / (n ^ 2 * π ^ 2)))) := by
  have hL := (span_pos hε hY).ne'
  rw [phi, linv, nmode, integral_mode_sq _ (span_pos hε hY) hn, mode_eq _ _ hn]
  rw [mul_div_cancel_right₀ _ hL, cos_nat_mul_pi, sin_nat_mul_pi]
  ring

/-- `|φ_n| ≤ √(2/L) y^{-(k-1)/2}` at the two ends of the interval, for `n ≥ 1`. -/
theorem phi_endpoint_le (hε : 0 < ε) (hY : ε < Y) {n : ℕ} (hn : n ≠ 0) :
    |phi k ε Y n ε| ≤ √(2 / log (Y / ε)) * ε ^ (-shift k) ∧
      |phi k ε Y n Y| ≤ √(2 / log (Y / ε)) * Y ^ (-shift k) := by
  have hL := span_pos hε hY
  have h1 : (√(log (Y / ε) / 2 * (1 + shift k ^ 2 * log (Y / ε) ^ 2 / (n ^ 2 * π ^ 2))))⁻¹ ≤
      √(2 / log (Y / ε)) := by
    rw [← sqrt_inv]
    refine sqrt_le_sqrt ?_
    rw [← inv_div (log (Y / ε)) 2]
    refine inv_anti₀ (by positivity) ?_
    have : 0 ≤ shift k ^ 2 * log (Y / ε) ^ 2 / (n ^ 2 * π ^ 2) := by positivity
    nlinarith
  have hε' := rpow_pos_of_pos hε (-shift k)
  have hY' := rpow_pos_of_pos (hε.trans hY) (-shift k)
  constructor
  · rw [phi_left hε hY hn, abs_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hε'.le
  · rw [phi_right hε hY hn, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hY'.le

/-- The bound of the flux `y^k R'` on `[ε, Y]` in the graph norm. -/
lemma flux_bound (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') {z : ℝ}
    (hz : z ∈ Icc ε Y) : ‖z ^ k • R' z‖ ≤
      ((Y - ε)⁻¹ * √(∫ y in ε..Y, y ^ k) + √(∫ y in ε..Y, y ^ (k - 2))) *
        √(graphNormSq k ε Y R R') := by
  obtain ⟨-, hc⟩ := h.continuousOn hε hY
  have hk := continuousOn_rpow_Icc' (Y := Y) hε k
  have hP : ContinuousOn (fun y => y ^ k • R' y) (Icc ε Y) := hk.smul hc
  have e0 : ∀ y ∈ Ioc ε Y, y ^ (-k) * ‖y ^ k • R' y‖ ^ 2 = y ^ k * ‖R' y‖ ^ 2 := fun y hy => by
    have h0 := hε.trans hy.1
    have : 0 < y ^ k := rpow_pos_of_pos h0 _
    rw [norm_smul, Real.norm_of_nonneg this.le, rpow_neg h0.le]
    field_simp
  have e0' : ∀ y ∈ Ioc ε Y, y ^ (2 - k) * ‖deriv (fun y => y ^ k • R' y) y‖ ^ 2 =
      ‖recOp k R' y‖ ^ 2 * y ^ (k - 2) := fun y hy => by
    have h0 := hε.trans hy.1
    have : 0 < y ^ (2 - k) := rpow_pos_of_pos h0 _
    rw [recOp, norm_neg, norm_smul, Real.norm_of_nonneg this.le,
      show k - 2 = -(2 - k) by ring, rpow_neg h0.le]
    field_simp
  have h1 := cs_weight hε hY (-k) (f := fun y => ‖y ^ k • R' y‖) (fun _ => norm_nonneg _)
    ((hP.norm.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (((continuousOn_rpow_Icc' hε (-k)).mul (hP.norm.pow 2)).intervalIntegrable_of_Icc hY.le)
  have hsq : IntervalIntegrable (fun y => ‖recOp k R' y‖ ^ 2 * y ^ (k - 2)) volume ε Y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le]
    refine ((integrable_muP hε).1 (h.sq.integrable_norm_pow two_ne_zero)).congr ?_
    exact ae_of_all _ fun y => mul_comm _ _
  have h2 := cs_weight hε hY (2 - k) (f := fun y => ‖deriv (fun y => y ^ k • R' y) y‖)
    (fun _ => norm_nonneg _) (aestronglyMeasurable_deriv _ _).norm (by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le] at hsq ⊢
      exact hsq.congr_fun (fun y hy => (e0' y hy).symm) measurableSet_Ioc)
  have h3 := sobolev_L1 hY h.ac h2.1 hz
  have e1 : ∫ y in ε..Y, y ^ (-k) * ‖y ^ k • R' y‖ ^ 2 = energy k ε Y R := by
    rw [(h.formDom hε hY).2, intervalIntegral.integral_of_le hY.le,
      intervalIntegral.integral_of_le hY.le]
    exact setIntegral_congr_fun measurableSet_Ioc e0
  have e2 : ∫ y in ε..Y, y ^ (2 - k) * ‖deriv (fun y => y ^ k • R' y) y‖ ^ 2 =
      normSq k ε Y (recOp k R') := by
    rw [normSq, intervalIntegral.integral_of_le hY.le, intervalIntegral.integral_of_le hY.le]
    exact setIntegral_congr_fun measurableSet_Ioc e0'
  have hn := normSq_nonneg (k := k) hε hY R
  have hn' := normSq_nonneg (k := k) hε hY (recOp k R')
  have he := energy_nonneg (k := k) hε hY R
  have h4 : √(normSq k ε Y (recOp k R')) ≤ √(graphNormSq k ε Y R R') :=
    sqrt_le_sqrt (by rw [graphNormSq]; linarith)
  have h5 : √(energy k ε Y R) ≤ √(graphNormSq k ε Y R R') :=
    sqrt_le_sqrt (by rw [graphNormSq]; linarith)
  have hYε : 0 < (Y - ε)⁻¹ := inv_pos.2 (sub_pos.2 hY)
  replace h1 := h1.2
  replace h2 := h2.2
  rw [e1, neg_neg] at h1
  rw [e2, neg_sub] at h2
  calc ‖z ^ k • R' z‖ ≤ _ := h3
    _ ≤ (Y - ε)⁻¹ * (√(∫ y in ε..Y, y ^ k) * √(graphNormSq k ε Y R R')) +
        √(∫ y in ε..Y, y ^ (k - 2)) * √(graphNormSq k ε Y R R') := by
      gcongr
      · exact h1.trans (by gcongr)
      · exact h2.trans (by gcongr)
    _ = _ := by ring

/-- The constant of Corollary 5.8(i). It depends on `k`, `ε` and `Y` only. -/
noncomputable def modeC (k ε Y : ℝ) : ℝ :=
  1 + √(2 / log (Y / ε)) * (Y ^ (-shift k) + ε ^ (-shift k)) *
    ((Y - ε)⁻¹ * √(∫ y in ε..Y, y ^ k) + √(∫ y in ε..Y, y ^ (k - 2)))

lemma norm_coef_le (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : MemLp R 2 (muP k ε Y)) (n : ℕ) :
    ‖coef k ε Y R n‖ ≤ √(normSq k ε Y R) :=
  le_sqrt_of_sq_le ((hasSum_normSq hε hY h).summable.le_tsum n (fun _ _ => sq_nonneg _) |>.trans
    (hasSum_normSq hε hY h).tsum_eq.le)

/-- **Corollary 5.8(i).** `‖c_n‖ ≤ C λ_n⁻¹ η` for `n ≥ 1`, if the graph norm of `R` is at most
`η`. The constant depends on `k`, `ε`, `Y` only, and no condition is imposed at the endpoints. -/
theorem mode_decay (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') {η : ℝ}
    (hη : √(graphNormSq k ε Y R R') ≤ η) {n : ℕ} (hn : n ≠ 0) :
    ‖coef k ε Y R n‖ ≤ modeC k ε Y * (lam k (log (Y / ε)) n)⁻¹ * η := by
  have hl := lam_pos k (span_pos hε hY) hn
  have hYε : 0 < Y - ε := sub_pos.2 hY
  set G := √(graphNormSq k ε Y R R') with hG
  have hG0 : 0 ≤ G := sqrt_nonneg _
  set c := (Y - ε)⁻¹ * √(∫ y in ε..Y, y ^ k) + √(∫ y in ε..Y, y ^ (k - 2)) with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨h1, h2⟩ := phi_endpoint_le (k := k) hε hY hn
  have h3 := flux_bound hε hY h ⟨le_rfl, hY.le⟩
  have h4 := flux_bound hε hY h ⟨hY.le, le_rfl⟩
  have h5 : ‖coef k ε Y (recOp k R') n‖ ≤ G := (norm_coef_le hε hY h.sq n).trans
    (sqrt_le_sqrt (by
      rw [graphNormSq]
      linarith [normSq_nonneg (k := k) hε hY R, energy_nonneg (k := k) hε hY R]))
  have h6 := congrArg norm (coef_recOp hε hY h n)
  rw [norm_smul, Real.norm_of_nonneg hl.le] at h6
  have hε' := rpow_pos_of_pos hε (-shift k)
  have hY' := rpow_pos_of_pos (hε.trans hY) (-shift k)
  have h7 : lam k (log (Y / ε)) n * ‖coef k ε Y R n‖ ≤ modeC k ε Y * G := by
    rw [h6]
    refine (norm_add_le _ _).trans ((add_le_add h5 (norm_sub_le _ _)).trans ?_)
    rw [norm_smul (phi k ε Y n Y), norm_smul (phi k ε Y n ε), Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ G + (√(2 / log (Y / ε)) * Y ^ (-shift k) * (c * G) +
          √(2 / log (Y / ε)) * ε ^ (-shift k) * (c * G)) := by gcongr
      _ = _ := by rw [modeC]; ring
  have hm : 0 ≤ modeC k ε Y := by rw [modeC]; positivity
  calc ‖coef k ε Y R n‖ ≤ modeC k ε Y * G / lam k (log (Y / ε)) n := by
        rwa [le_div_iff₀' hl]
    _ = modeC k ε Y * (lam k (log (Y / ε)) n)⁻¹ * G := by ring
    _ ≤ _ := by gcongr

/-- The text after Corollary 5.8: every coefficient, and so the coefficient `c_0` of the ground
state, satisfies `‖c_n‖ ≤ η`. -/
theorem mode_le_eta (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') {η : ℝ}
    (hη : √(graphNormSq k ε Y R R') ≤ η) (n : ℕ) : ‖coef k ε Y R n‖ ≤ η := by
  refine ((norm_coef_le hε hY (h.memLp hε hY) n).trans (sqrt_le_sqrt ?_)).trans hη
  rw [graphNormSq]
  linarith [energy_nonneg (k := k) hε hY R, normSq_nonneg (k := k) hε hY (recOp k R')]

/-- **Corollary 5.8(i), the Neumann case**: the constant is `1` if `R'(ε) = R'(Y) = 0`. -/
theorem mode_decay_neumann (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R')
    (h0 : R' ε = 0) (h1 : R' Y = 0) {η : ℝ} (hη : √(graphNormSq k ε Y R R') ≤ η) {n : ℕ}
    (hn : n ≠ 0) : ‖coef k ε Y R n‖ ≤ (lam k (log (Y / ε)) n)⁻¹ * η := by
  have hl := lam_pos k (span_pos hε hY) hn
  have h6 := congrArg norm (coef_recOp hε hY h n)
  rw [norm_smul, Real.norm_of_nonneg hl.le, h0, h1, smul_zero, smul_zero, smul_zero, smul_zero,
    sub_zero, add_zero] at h6
  have h5 : ‖coef k ε Y (recOp k R') n‖ ≤ η := ((norm_coef_le hε hY h.sq n).trans
    (sqrt_le_sqrt (by
      rw [graphNormSq]
      linarith [normSq_nonneg (k := k) hε hY R, energy_nonneg (k := k) hε hY R]))).trans hη
  rwa [inv_mul_eq_div, le_div_iff₀' hl, h6]

omit [FiniteDimensional ℝ E] in
lemma energy_le_sq (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} {η : ℝ}
    (hη : √(graphNormSq k ε Y R R') ≤ η) : energy k ε Y R ≤ η ^ 2 := by
  have h0 := normSq_nonneg (k := k) hε hY R
  have h1 := normSq_nonneg (k := k) hε hY (recOp k R')
  have h2 := (sqrt_le_left ((sqrt_nonneg _).trans hη)).1 hη
  rw [graphNormSq] at h2
  linarith

/-- **Corollary 5.8(ii).** `Σ_{n ≥ 1} ‖c_n‖² ≤ λ_1⁻¹ η²`. -/
theorem nonharmonic_le (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') {η : ℝ}
    (hη : √(graphNormSq k ε Y R R') ≤ η) :
    Summable (fun n => ‖coef k ε Y R (n + 1)‖ ^ 2) ∧
      ∑' n, ‖coef k ε Y R (n + 1)‖ ^ 2 ≤ (lam k (log (Y / ε)) 1)⁻¹ * η ^ 2 := by
  have h1 := hasSum_nonHarmonic hε hY (h.memLp hε hY)
  refine ⟨h1.summable, ?_⟩
  rw [h1.tsum_eq]
  refine (gap_coercivity hε hY (h.formDom hε hY).1).trans ?_
  have := lam_pos k (span_pos hε hY) one_ne_zero
  gcongr
  exact energy_le_sq hε hY hη

/-- **Corollary 5.8(iii).** `Σ_{λ_n > Λ} ‖c_n‖² ≤ Λ⁻¹ η²`. -/
theorem tail_le_eta (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') {η : ℝ}
    (hη : √(graphNormSq k ε Y R R') ≤ η) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator (fun n => ‖coef k ε Y R n‖ ^ 2) n ≤
      Λ⁻¹ * η ^ 2 := by
  refine (spectral_tail hε hY (h.formDom hε hY).1 hΛ).2.trans ?_
  gcongr
  exact energy_le_sq hε hY hη

/-! ### The Neumann conditions are needed -/

omit [FiniteDimensional ℝ E] in
/-- `R(y) = y` lies in `H²`. -/
lemma h2Dom_id (hε : 0 < ε) (hY : ε < Y) : H2Dom k ε Y (fun y : ℝ => y) (fun _ => (1 : ℝ)) ∧
    ∀ y ∈ Ioc ε Y, recOp k (fun _ => (1 : ℝ)) y = -k * y := by
  have h1 : ∀ y : ℝ, 0 < y → HasDerivAt (fun y : ℝ => y ^ k • (1 : ℝ)) (k * y ^ (k - 1)) y :=
    fun y hy => by simpa using hasDerivAt_rpow_const (p := k) (Or.inl hy.ne')
  have h2 : ∀ y ∈ Ioc ε Y, recOp k (fun _ => (1 : ℝ)) y = -k * y := fun y hy => by
    have h0 := hε.trans hy.1
    have h3 : y ^ (2 - k) * y ^ (k - 1) = y := by
      rw [← rpow_add h0, show 2 - k + (k - 1) = 1 by ring, rpow_one]
    rw [recOp, (h1 y h0).deriv, smul_eq_mul]
    linear_combination -k * h3
  refine ⟨⟨fun y _ => hasDerivWithinAt_id _ _, ?_, ?_⟩, h2⟩
  · exact ac_of_hasDerivWithinAt hY.le (fun t ht => (h1 t (hε.trans_le ht.1)).hasDerivWithinAt)
      (continuousOn_const.mul (continuousOn_rpow_Icc' hε (k - 1)))
  · have := isFiniteMeasure_muP (k := k) hε hY
    have h3 : MemLp (fun y => -k * y) 2 (muP k ε Y) := by
      refine MemLp.of_bound (C := |k| * Y) (by fun_prop) ((ae_muP_iff hε).2 ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (hε.trans hy.1).le]
      gcongr
      exact hy.2
    refine h3.ae_eq ((ae_muP_iff hε).2 ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (h2 y hy).symm

/-- The coefficients of `R(y) = y`: `(λ_n + k) c_n = Y^k φ_n(Y) - ε^k φ_n(ε)`. -/
lemma coef_id (hε : 0 < ε) (hY : ε < Y) (n : ℕ) :
    (lam k (log (Y / ε)) n + k) * coef k ε Y (fun y : ℝ => y) n =
      phi k ε Y n Y * Y ^ k - phi k ε Y n ε * ε ^ k := by
  obtain ⟨h, h1⟩ := h2Dom_id (k := k) hε hY
  have h2 := coef_recOp hε hY h n
  have h3 : coef k ε Y (recOp k fun _ => (1 : ℝ)) n = -k * coef k ε Y (fun y : ℝ => y) n := by
    rw [coef, coef, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hY.le,
      intervalIntegral.integral_of_le hY.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    simp only [h1 y hy, smul_eq_mul]
    ring
  rw [h3] at h2
  simp only [smul_eq_mul, mul_one] at h2
  linear_combination h2

/-- For odd `n` the coefficients of `R(y) = y` are at least a constant over `|λ_n + k|`. -/
lemma coef_id_odd (k : ℝ) (hε : 0 < ε) (hY : ε < Y) : ∃ A : ℝ, 0 < A ∧ ∀ n, Odd n →
    A ≤ |lam k (log (Y / ε)) n + k| * |coef k ε Y (fun y : ℝ => y) n| := by
  have hL := span_pos hε hY
  have hY0 := hε.trans hY
  have hYs := rpow_pos_of_pos hY0 (-shift k)
  have hεs := rpow_pos_of_pos hε (-shift k)
  have hYk := rpow_pos_of_pos hY0 k
  have hεk := rpow_pos_of_pos hε k
  set N : ℕ → ℝ := fun n => log (Y / ε) / 2 *
    (1 + shift k ^ 2 * log (Y / ε) ^ 2 / (n ^ 2 * π ^ 2)) with hN
  have hN0 : ∀ n : ℕ, 0 < N n := fun n => by simp only [hN]; positivity
  refine ⟨Y ^ (-shift k) / √(N 1) * Y ^ k, by have := hN0 1; positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
  rw [← abs_mul, coef_id hε hY, phi_right hε hY hn0, phi_left hε hY hn0, hn.neg_one_pow]
  have h1 : N n ≤ N 1 := by
    simp only [hN]
    gcongr
    simpa using hn1
  have h2 := sqrt_pos.2 (hN0 n)
  change _ ≤ |-1 * (Y ^ (-shift k) / √(N n)) * Y ^ k - ε ^ (-shift k) / √(N n) * ε ^ k|
  rw [show -1 * (Y ^ (-shift k) / √(N n)) * Y ^ k - ε ^ (-shift k) / √(N n) * ε ^ k =
    -(Y ^ (-shift k) / √(N n) * Y ^ k + ε ^ (-shift k) / √(N n) * ε ^ k) by ring, abs_neg,
    abs_of_nonneg (by positivity)]
  have h3 : Y ^ (-shift k) / √(N 1) * Y ^ k ≤ Y ^ (-shift k) / √(N n) * Y ^ k := by
    gcongr
  have h4 : 0 ≤ ε ^ (-shift k) / √(N n) * ε ^ k := by positivity
  linarith

/-- **The Neumann conditions of Theorem 5.6 are needed.** For `R(y) = y`, which lies in `H²` for
every `k` and every interval, the tail `Σ_{λ_n > Λ} |c_n|²` is not `O(Λ⁻²)`. -/
theorem neumann_needed (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    H2Dom k ε Y (fun y : ℝ => y) (fun _ => (1 : ℝ)) ∧
    ¬ ∃ C : ℝ, ∀ Λ : ℝ, 0 < Λ → ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator
      (fun n => ‖coef k ε Y (fun y : ℝ => y) n‖ ^ 2) n ≤ C * (Λ ^ 2)⁻¹ := by
  obtain ⟨h, -⟩ := h2Dom_id (k := k) hε hY
  refine ⟨h, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨A, hA, hodd⟩ := coef_id_odd k hε hY
  set L := log (Y / ε) with hLdef
  have hL : 0 < L := span_pos hε hY
  have hl1 := lam_pos k hL one_ne_zero
  set B := 16 + |k| / lam k L 1 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (C * B ^ 2 / A ^ 2)
  set m' := m + 1 with hm'
  have hm1 : m' ≠ 0 := Nat.succ_ne_zero m
  have hlm := lam_pos k hL hm1
  have h1m : lam k L 1 ≤ lam k L m' := (lam_strictMono k hL).monotone (by omega)
  -- the eigenvalues grow quadratically
  have h4 : lam k L (4 * m') ≤ 16 * lam k L m' := by
    rw [lam_of_ne_zero k L hm1, lam_of_ne_zero k L (by omega)]
    push_cast
    have : 0 ≤ (k - 1) ^ 2 / 4 := by positivity
    have e : (4 * (m' : ℝ)) ^ 2 * π ^ 2 / L ^ 2 = 16 * (m' ^ 2 * π ^ 2 / L ^ 2) := by ring
    rw [e]; linarith
  have h5 : ∀ j ∈ Finset.range m', A ^ 2 / (B * lam k L m') ^ 2 ≤
      {n | lam k L m' < lam k L n}.indicator
        (fun n => ‖coef k ε Y (fun y : ℝ => y) n‖ ^ 2) (2 * (m' + j) + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h6 : lam k L m' < lam k L (2 * (m' + j) + 1) := lam_strictMono k hL (by omega)
    have h7 : lam k L (2 * (m' + j) + 1) ≤ lam k L (4 * m') :=
      (lam_strictMono k hL).monotone (by omega)
    rw [indicator_of_mem (by exact h6), Real.norm_eq_abs, ← div_pow]
    have h8 := hodd (2 * (m' + j) + 1) ⟨_, rfl⟩
    have h9 : |lam k L (2 * (m' + j) + 1) + k| ≤ B * lam k L m' := by
      have h10 : |k| ≤ |k| / lam k L 1 * lam k L m' := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hl1]; gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (hlm.trans h6), hB, add_mul]
      linarith
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_iff₀' (by positivity)]
    exact h8.trans (mul_le_mul_of_nonneg_right h9 (abs_nonneg _))
  have h6 := Finset.sum_le_sum h5
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h6
  have h7 := (spectral_tail hε hY (h.formDom hε hY).1 hlm).1.sum_le_tsum
    ((Finset.range m').map ⟨fun j => 2 * (m' + j) + 1, fun a b hab => by simpa using hab⟩)
    fun n _ => indicator_nonneg (fun _ _ => sq_nonneg _) n
  rw [Finset.sum_map] at h7
  have h8 := (h6.trans h7).trans (hC _ hlm)
  have h9 : (m' : ℝ) * (A ^ 2 / (B * lam k L m') ^ 2) =
      m' * A ^ 2 / B ^ 2 * (lam k L m' ^ 2)⁻¹ := by field_simp
  rw [h9] at h8
  have h10 := le_of_mul_le_mul_right h8 (by positivity)
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ (by positivity)] at h10
  rw [hm'] at h10
  push_cast at h10
  linarith

end ContextShadow
