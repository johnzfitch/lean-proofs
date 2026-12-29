/-
"Every Context Casts a Shadow", Remark 4.10, first sentence: on a uniform mesh the rate `O(δ²)` of
the trapezoidal rule is sharp, because the endpoints contribute the term `δ²/12 (F'(Y) - F'(ε))`.

On one step of length `h` the error minus `(h²/12) ∫ F''` is
`∫ ((t-a)(b-t)/2 - h²/12) F''(t) dt`, and the factor in front of `F''` has the integral zero. So
`F''(t)` may be replaced by `F''(t) - F''(a)`, which is small because `F''` is uniformly continuous.
-/
import ContextShadow.DeltaExample

namespace ContextShadow

open MeasureTheory Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The error on one step, compared with `(h²/12) (F'(b) - F'(a))`. -/
lemma trap_step_sharp {F F₁ F₂ : ℝ → E} {a b e : ℝ} (hab : a ≤ b)
    (h1 : ∀ t ∈ Icc a b, HasDerivAt F (F₁ t) t) (h2 : ∀ t ∈ Icc a b, HasDerivAt F₁ (F₂ t) t)
    (hc : ContinuousOn F₂ (Icc a b)) (he : ∀ t ∈ Icc a b, ‖F₂ t - F₂ a‖ ≤ e) :
    ‖((b - a) / 2) • (F a + F b) - (∫ t in a..b, F t) - ((b - a) ^ 2 / 12) • (F₁ b - F₁ a)‖ ≤
      (b - a) ^ 3 / 4 * e := by
  have hci : ContinuousOn F₂ (uIcc a b) := by rwa [uIcc_of_le hab]
  set w : ℝ → ℝ := fun t => (t - a) * (b - t) / 2 - (b - a) ^ 2 / 12 with hw
  have hwc : Continuous w := by fun_prop
  have h3 : F₁ b - F₁ a = ∫ t in a..b, F₂ t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab])
      hci.intervalIntegrable).symm
  have h4 : ∫ t in a..b, w t = 0 := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
      integral_parabola, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h5 : ((b - a) / 2) • (F a + F b) - (∫ t in a..b, F t) -
      ((b - a) ^ 2 / 12) • (F₁ b - F₁ a) = ∫ t in a..b, w t • (F₂ t - F₂ a) := by
    have i1 : IntervalIntegrable (fun t => ((t - a) * (b - t)) • F₂ t) volume a b :=
      (ContinuousOn.smul (by fun_prop) hci).intervalIntegrable
    have i2 : IntervalIntegrable (fun t => w t • F₂ t) volume a b :=
      (ContinuousOn.smul (by fun_prop) hci).intervalIntegrable
    have i3 : IntervalIntegrable (fun t => w t • F₂ a) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_congr fun t _ => smul_sub (w t) (F₂ t) (F₂ a),
      intervalIntegral.integral_sub i2 i3, intervalIntegral.integral_smul_const, h4, zero_smul,
      sub_zero, trap_step_identity hab h1 h2 hc, h3, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_smul]
    refine (intervalIntegral.integral_sub (i1.smul (1 / 2 : ℝ))
      (hci.intervalIntegrable.smul ((b - a) ^ 2 / 12))).symm.trans ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hw, Pi.smul_apply]
    module
  rw [h5]
  have h6 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun t => w t • (F₂ t - F₂ a)) (C := (b - a) ^ 2 / 4 * e) fun t ht => by
      rw [uIoc_of_le hab] at ht
      have e1 : |w t| ≤ (b - a) ^ 2 / 4 := by
        have e2 : 0 ≤ (t - a) * (b - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
        have e3 : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * t - a - b)]
        rw [hw, abs_le]
        constructor <;> nlinarith [sq_nonneg (b - a)]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul e1 (he t (Ioc_subset_Icc_self ht)) (norm_nonneg _) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at h6
  exact h6.trans (le_of_eq (by ring))

/-- **Remark 4.10, the rate `O(δ²)` is sharp on a uniform mesh.** For a function `F` that is twice
continuously differentiable on `[ε, Y]` the error of the trapezoidal rule with `M` equal steps of
length `δ = (Y-ε)/M` is `δ²/12 (F'(Y) - F'(ε)) + o(δ²)`. -/
theorem trap_rate_sharp {F F₁ F₂ : ℝ → E} {ε Y : ℝ} (hY : ε < Y)
    (h1 : ∀ t ∈ Icc ε Y, HasDerivAt F (F₁ t) t) (h2 : ∀ t ∈ Icc ε Y, HasDerivAt F₁ (F₂ t) t)
    (hc : ContinuousOn F₂ (Icc ε Y)) :
    Tendsto (fun M : ℕ => (((Y - ε) / M) ^ 2)⁻¹ •
      (trapSum M (fun j => ε + j * ((Y - ε) / M)) F - ∫ t in ε..Y, F t)) atTop
        (𝓝 ((1 / 12 : ℝ) • (F₁ Y - F₁ ε))) := by
  rw [Metric.tendsto_atTop]
  intro e he
  have hD : 0 < Y - ε := sub_pos.2 hY
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨d, hd, hu⟩ := hu (e / (Y - ε)) (by positivity)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((Y - ε) / d)
  refine ⟨M₀ + 1, fun M hM => ?_⟩
  have hM0 : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hr := isMesh_uniform hY hM0
  set r : ℕ → ℝ := fun j => ε + j * ((Y - ε) / M) with hrdef
  set δ := (Y - ε) / M with hδ
  have hδ0 : 0 < δ := by positivity
  have hδd : δ < d := by
    rw [hδ, div_lt_iff₀ hM', mul_comm, ← div_lt_iff₀ hd]
    exact hM₀.trans_le (by exact_mod_cast (by omega : M₀ ≤ M))
  have hstep : ∀ j, r (j + 1) - r j = δ := fun j => by simp only [hrdef]; push_cast; ring
  have hsub : ∀ j < M, Icc (r j) (r (j + 1)) ⊆ Icc ε Y := fun j hj =>
    Icc_subset_Icc (hr.mem hj.le).1 (hr.mem hj).2
  have hF : ContinuousOn F (Icc ε Y) := fun t ht => (h1 t ht).continuousAt.continuousWithinAt
  -- the sum over the steps
  have h3 : trapSum M r F - (∫ t in ε..Y, F t) - (δ ^ 2 / 12) • (F₁ Y - F₁ ε) =
      ∑ j ∈ Finset.range M, (((r (j + 1) - r j) / 2) • (F (r j) + F (r (j + 1))) -
        (∫ t in r j..r (j + 1), F t) -
          ((r (j + 1) - r j) ^ 2 / 12) • (F₁ (r (j + 1)) - F₁ (r j))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← trapSum_eq,
      intervalIntegral.sum_integral_adjacent_intervals fun j hj =>
        (hF.mono ((uIcc_of_le (hr.mono j hj).le).trans_subset (hsub j hj))).intervalIntegrable,
      hr.left, hr.right]
    congr 1
    simp only [hstep]
    rw [← Finset.smul_sum, Finset.sum_range_sub (fun j => F₁ (r j)), hr.left, hr.right]
  have h4 : ‖trapSum M r F - (∫ t in ε..Y, F t) - (δ ^ 2 / 12) • (F₁ Y - F₁ ε)‖ ≤
      δ ^ 2 * (e / 4) := by
    rw [h3]
    have h5 : ∀ j ∈ Finset.range M, ‖((r (j + 1) - r j) / 2) • (F (r j) + F (r (j + 1))) -
        (∫ t in r j..r (j + 1), F t) - ((r (j + 1) - r j) ^ 2 / 12) •
          (F₁ (r (j + 1)) - F₁ (r j))‖ ≤ δ ^ 3 / 4 * (e / (Y - ε)) := fun j hj => by
      have hj' := Finset.mem_range.1 hj
      have h6 := trap_step_sharp (e := e / (Y - ε)) (hr.mono j hj').le
        (fun t ht => h1 t (hsub j hj' ht)) (fun t ht => h2 t (hsub j hj' ht))
        (hc.mono (hsub j hj')) fun t ht => by
          rw [← dist_eq_norm]
          refine (hu t (hsub j hj' ht) (r j) (hr.mem hj'.le) ?_).le
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
          linarith [ht.2, hstep j]
      rw [hstep j] at h6 ⊢
      exact h6
    refine (norm_sum_le_of_le _ h5).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδ]
    field_simp
  have h7 : (δ ^ 2)⁻¹ • (trapSum M r F - ∫ t in ε..Y, F t) - (1 / 12 : ℝ) • (F₁ Y - F₁ ε) =
      (δ ^ 2)⁻¹ • (trapSum M r F - (∫ t in ε..Y, F t) - (δ ^ 2 / 12) • (F₁ Y - F₁ ε)) := by
    rw [smul_sub _ _ ((δ ^ 2 / 12) • _), smul_smul]
    congr 2
    field_simp
  rw [dist_eq_norm, h7, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (δ ^ 2)⁻¹ * _ ≤ (δ ^ 2)⁻¹ * (δ ^ 2 * (e / 4)) := by gcongr
    _ = e / 4 := by field_simp
    _ < e := by linarith

end ContextShadow
