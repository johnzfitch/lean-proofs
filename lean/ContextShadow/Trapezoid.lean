/-
"Every Context Casts a Shadow", the trapezoidal rule of Theorem 4.8 and Lemma B.3: the error on a
partition with unequal steps, for functions with values in a normed space.

The paper cites the Euler-Maclaurin formula. The proof here uses the identity
`(b-a)/2 (F(a)+F(b)) = ∫_a^b F + (1/2) ∫_a^b (t-a)(b-t) F''(t) dt` on each step, and the integral of
`(t-a)(b-t)` over `[a,b]` is `(b-a)³/6`. This gives the constant `1/12` for every partition.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ContextShadow

open MeasureTheory Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The trapezoidal weight `Δy_j^{trap}`: half the length of the steps that meet at the node `y_j`,
`j = 0, …, M`. For `0 < j < M` it is `(y_{j+1} - y_{j-1})/2`. -/
noncomputable def trapWeight (M : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((if j < M then r (j + 1) - r j else 0) + (if 0 < j then r j - r (j - 1) else 0)) / 2

/-- The trapezoidal sum `Σ_{j=0}^M F(y_j) Δy_j^{trap}` over the nodes `y_0 < ⋯ < y_M`. -/
noncomputable def trapSum (M : ℕ) (r : ℕ → ℝ) (F : ℝ → E) : E :=
  ∑ j ∈ Finset.range (M + 1), trapWeight M r j • F (r j)

omit [CompleteSpace E] in
/-- The sum over the nodes is the sum over the steps. -/
lemma trapSum_eq (M : ℕ) (r : ℕ → ℝ) (F : ℝ → E) : trapSum M r F =
    ∑ j ∈ Finset.range M, ((r (j + 1) - r j) / 2) • (F (r j) + F (r (j + 1))) := by
  have h1 : trapSum M r F =
      ∑ j ∈ Finset.range (M + 1), ((if j < M then (r (j + 1) - r j) / 2 else 0) • F (r j) +
        (if 0 < j then (r j - r (j - 1)) / 2 else 0) • F (r j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul, trapWeight]
    congr 1
    split_ifs <;> ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [lt_irrefl, ite_false, zero_smul, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ite_eq_left (Finset.mem_range.1 hj), ite_eq_left (Nat.succ_pos j), Nat.add_sub_cancel,
    smul_add]

/-- The trapezoidal rule on one step, as an identity. -/
lemma trap_step_identity {F F₁ F₂ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (h1 : ∀ t ∈ Icc a b, HasDerivAt F (F₁ t) t) (h2 : ∀ t ∈ Icc a b, HasDerivAt F₁ (F₂ t) t)
    (hc : ContinuousOn F₂ (Icc a b)) :
    ((b - a) / 2) • (F a + F b) - ∫ t in a..b, F t =
      (1 / 2 : ℝ) • ∫ t in a..b, ((t - a) * (b - t)) • F₂ t := by
  have hF : ContinuousOn F (uIcc a b) := by
    rw [uIcc_of_le hab]; exact fun t ht => (h1 t ht).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (fun t => ((t - a) * (b - t)) • F₂ t) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact ContinuousOn.smul (by fun_prop) hc
  have h3 : ∀ t ∈ uIcc a b, HasDerivAt
      (fun t => (t - (a + b) / 2) • F t + ((1 / 2 : ℝ) * ((t - a) * (b - t))) • F₁ t)
      (F t + (1 / 2 : ℝ) • ((t - a) * (b - t)) • F₂ t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have e1 : HasDerivAt (fun t : ℝ => t - (a + b) / 2) 1 t := (hasDerivAt_id t).sub_const _
    have e2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ((t - a) * (b - t)))
        ((1 / 2 : ℝ) * (1 * (b - t) + (t - a) * -1)) t :=
      (((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).const_sub b)).const_mul _
    refine ((e1.smul (h1 t ht)).add (e2.smul (h2 t ht))).congr_deriv ?_
    module
  have hi : IntervalIntegrable (fun t => (1 / 2 : ℝ) • ((t - a) * (b - t)) • F₂ t) volume a b :=
    hc'.intervalIntegrable.smul (1 / 2 : ℝ)
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt h3 (hF.intervalIntegrable.add hi)
  rw [intervalIntegral.integral_add hF.intervalIntegrable hi, intervalIntegral.integral_smul] at h4
  have h5 : ((b - a) / 2) • (F a + F b) = (∫ t in a..b, F t) +
      (1 / 2 : ℝ) • ∫ t in a..b, ((t - a) * (b - t)) • F₂ t := by
    rw [h4]
    simp only [sub_self, zero_mul, mul_zero, zero_smul, add_zero]
    module
  rw [h5, add_sub_cancel_left]

lemma integral_parabola (a b : ℝ) : ∫ t in a..b, (t - a) * (b - t) = (b - a) ^ 3 / 6 := by
  have h : ∀ t ∈ uIcc a b, HasDerivAt
      (fun t : ℝ => (t - a) ^ 2 * (b - a) / 2 - (t - a) ^ 3 / 3) ((t - a) * (b - t)) t := by
    intro t _
    have e := (hasDerivAt_id t).sub_const a
    refine ((((e.pow 2).mul_const (b - a)).div_const 2).sub ((e.pow 3).div_const 3)).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The error of the trapezoidal rule on one step is at most `(b-a)³ sup‖F''‖ / 12`. -/
lemma trap_step_bound {F F₁ F₂ : ℝ → E} {a b ζ : ℝ} (hab : a ≤ b)
    (h1 : ∀ t ∈ Icc a b, HasDerivAt F (F₁ t) t) (h2 : ∀ t ∈ Icc a b, HasDerivAt F₁ (F₂ t) t)
    (hc : ContinuousOn F₂ (Icc a b)) (hζ : ∀ t ∈ Icc a b, ‖F₂ t‖ ≤ ζ) :
    ‖((b - a) / 2) • (F a + F b) - ∫ t in a..b, F t‖ ≤ (b - a) ^ 3 / 12 * ζ := by
  rw [trap_step_identity hab h1 h2 hc, norm_smul]
  have h3 : ‖∫ t in a..b, ((t - a) * (b - t)) • F₂ t‖ ≤ ∫ t in a..b, (t - a) * (b - t) * ζ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall fun t ht => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h4 : 0 ≤ (t - a) * (b - t) :=
      mul_nonneg (sub_nonneg.2 ht.1.le) (sub_nonneg.2 ht.2)
    rw [norm_smul, Real.norm_of_nonneg h4]
    exact mul_le_mul_of_nonneg_left (hζ t (Ioc_subset_Icc_self ht)) h4
  rw [intervalIntegral.integral_mul_const, integral_parabola] at h3
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- A partition `ε = y_0 < y_1 < ⋯ < y_M = Y` with steps of length at most `δ`. -/
structure IsMesh (M : ℕ) (r : ℕ → ℝ) (ε Y δ : ℝ) : Prop where
  left : r 0 = ε
  right : r M = Y
  mono : ∀ j < M, r j < r (j + 1)
  step : ∀ j < M, r (j + 1) - r j ≤ δ

lemma IsMesh.mem {M : ℕ} {r : ℕ → ℝ} {ε Y δ : ℝ} (h : IsMesh M r ε Y δ) {j : ℕ} (hj : j ≤ M) :
    r j ∈ Icc ε Y := by
  have h1 : ∀ i, i ≤ M → r 0 ≤ r i := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih => exact fun hi => (ih (by omega)).trans (h.mono i (by omega)).le
  have h2 : ∀ d, ∀ i, i + d ≤ M → r i ≤ r (i + d) := by
    intro d
    induction d with
    | zero => exact fun _ _ => le_rfl
    | succ d ih => exact fun i hi => (ih i (by omega)).trans (h.mono (i + d) (by omega)).le
  rw [← h.left, ← h.right]
  refine ⟨h1 j hj, ?_⟩
  have := h2 (M - j) j (by omega)
  rwa [Nat.add_sub_cancel' hj] at this

/-- **The trapezoidal rule on a partition with unequal steps**: if `‖F''‖ ≤ ζ` on `[ε, Y]` and every
step has length at most `δ`, the error is at most `(Y-ε)/12 ζ δ²`. -/
theorem trap_error {F F₁ F₂ : ℝ → E} {M : ℕ} {r : ℕ → ℝ} {ε Y δ ζ : ℝ} (hr : IsMesh M r ε Y δ)
    (h1 : ∀ t ∈ Icc ε Y, HasDerivAt F (F₁ t) t) (h2 : ∀ t ∈ Icc ε Y, HasDerivAt F₁ (F₂ t) t)
    (hc : ContinuousOn F₂ (Icc ε Y)) (hζ : ∀ t ∈ Icc ε Y, ‖F₂ t‖ ≤ ζ) :
    ‖trapSum M r F - ∫ t in ε..Y, F t‖ ≤ (Y - ε) / 12 * ζ * δ ^ 2 := by
  have hY : ε ≤ Y := (hr.mem (Nat.zero_le M)).1.trans (hr.mem (Nat.zero_le M)).2
  have hζ0 : 0 ≤ ζ := (norm_nonneg _).trans (hζ ε (left_mem_Icc.2 hY))
  have hsub : ∀ j < M, Icc (r j) (r (j + 1)) ⊆ Icc ε Y := fun j hj =>
    Icc_subset_Icc (hr.mem hj.le).1 (hr.mem hj).2
  have hF : ContinuousOn F (Icc ε Y) := fun t ht => (h1 t ht).continuousAt.continuousWithinAt
  have h3 : ∫ t in ε..Y, F t = ∑ j ∈ Finset.range M, ∫ t in r j..r (j + 1), F t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun j hj => ?_, hr.left, hr.right]
    refine (hF.mono ?_).intervalIntegrable
    rw [uIcc_of_le (hr.mono j hj).le]
    exact hsub j hj
  rw [trapSum_eq, h3, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j ∈ Finset.range M, (r (j + 1) - r j) ^ 3 / 12 * ζ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj := Finset.mem_range.1 hj
        exact trap_step_bound (hr.mono j hj).le (fun t ht => h1 t (hsub j hj ht))
          (fun t ht => h2 t (hsub j hj ht)) (hc.mono (hsub j hj)) fun t ht => hζ t (hsub j hj ht)
    _ ≤ ∑ j ∈ Finset.range M, (r (j + 1) - r j) * (ζ * δ ^ 2 / 12) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        have e0 : 0 ≤ r (j + 1) - r j := sub_nonneg.2 (hr.mono j hj).le
        have e1 : (r (j + 1) - r j) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ e0 (hr.step j hj) 2
        calc _ = (r (j + 1) - r j) * (ζ * (r (j + 1) - r j) ^ 2 / 12) := by ring
          _ ≤ _ := by gcongr
    _ = (Y - ε) / 12 * ζ * δ ^ 2 := by
        rw [← Finset.sum_mul, Finset.sum_range_sub, hr.left, hr.right]; ring

end ContextShadow
