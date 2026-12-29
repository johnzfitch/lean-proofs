/-
"Every Context Casts a Shadow", Sections 2.2, 4.3, 4.4 and 6.3: remarks about the sessions and their
weights.

- Section 2.2: the hyperbolic distance of two sessions is the elapsed time, times `α`.
- The text after Definition 4.5: the Petersson weights are the lengths of the session intervals in
  normalized form. If the recencies `y_0 < y_1 < ⋯ < y_N`, `y_0 > 0`, are equally spaced quantiles
  of the measure `y^{k-2} dy`, every interval `I_j = [y_{j-1}, y_j)` has the same mass. On an
  interval of length at most `δ` the density `y^{k-2}` changes by a factor of at most `e^{cδ}`, `c
  = |k-2|/y_0`, which gives `|I_j| = (y_N - y_0) w_j (1 + O(δ))`.
- Remark 4.9: for the session shadow the completion term and the session period integral agree
  before the first session, and the completion term is zero at the current session.
- The text after Theorem 6.3: the passage of time does not change the weights.
-/
import ContextShadow.Weights
import ContextShadow.Sessions
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

namespace ContextShadow

open MeasureTheory Set Real

/-- The point `iy` of the upper half-plane. -/
def onAxis (y : ℝ) (hy : 0 < y) : UpperHalfPlane := ⟨⟨0, y⟩, hy⟩

lemma onAxis_im (y : ℝ) (hy : 0 < y) : (onAxis y hy).im = y := rfl

/-- **Section 2.2.** With `y_j = e^{-α(t_N - t_j)}` the points `iy_i` and `iy_j` of the upper
half-plane have the hyperbolic distance `α |t_i - t_j|`. -/
theorem session_dist {α : ℝ} (hα : 0 < α) (T s t : ℝ) :
    dist (onAxis (exp (-α * (T - s))) (exp_pos _)) (onAxis (exp (-α * (T - t))) (exp_pos _)) =
      α * |s - t| := by
  rw [UpperHalfPlane.dist_of_re_eq (by rfl), onAxis_im, onAxis_im, log_exp, log_exp, Real.dist_eq]
  rw [show -α * (T - s) - -α * (T - t) = α * (s - t) by ring, abs_mul, abs_of_pos hα]

/-- **The text after Theorem 6.3: the passage of time alone does not move the weights.** It
multiplies every `y_j` by the same factor, which cancels. -/
theorem petWeight_scale {ι : Type*} (s : Finset ι) (k : ℝ) {y : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hy : ∀ j, 0 < y j) (j : ι) : petWeight s k (fun i => c * y i) j = petWeight s k y j := by
  simp only [petWeight, mul_rpow hc.le (hy _).le, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (rpow_pos_of_pos hc _).ne'

/-- The density `y^{k-2}` on an interval `[a, b]`, `0 < r ≤ a`, compared with its value at `b`. -/
lemma density_ratio {k r a b y δ : ℝ} (hr : 0 < r) (hra : r ≤ a) (hy : y ∈ Icc a b)
    (hδ : b - a ≤ δ) :
    b ^ (k - 2) * exp (-(|k - 2| / r * δ)) ≤ y ^ (k - 2) ∧
      y ^ (k - 2) ≤ b ^ (k - 2) * exp (|k - 2| / r * δ) := by
  have hy0 : 0 < y := by linarith [hy.1]
  have hb0 : 0 < b := by linarith [hy.1, hy.2]
  have h1 : 0 ≤ log b - log y := sub_nonneg.2 (log_le_log hy0 hy.2)
  have h2 : log b - log y ≤ δ / r := by
    rw [← log_div hb0.ne' hy0.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hy0.ne', div_le_div_iff₀ hy0 hr]
    have h3 : b - y ≤ δ := by linarith [hy.1]
    have h4 : r ≤ y := hra.trans hy.1
    nlinarith [sub_nonneg.2 hy.2]
  have h3 : |(log b - log y) * (k - 2)| ≤ |k - 2| / r * δ := by
    rw [abs_mul, abs_of_nonneg h1, div_mul_eq_mul_div, mul_div_assoc, mul_comm]
    gcongr
  have h4 := abs_le.1 h3
  rw [rpow_def_of_pos hy0, rpow_def_of_pos hb0, ← exp_add, ← exp_add]
  exact ⟨exp_le_exp.2 (by linarith), exp_le_exp.2 (by linarith)⟩

/-- **The text after Definition 4.5: the weights are the mesh in normalized form.** Let `0 < y_0 <
y_1 < ⋯ < y_N` be such that all intervals `[y_{j-1}, y_j)` have the same mass `m` for the measure
`y^{k-2} dy`, and length at most `δ`. Then the length of each interval is `(y_N - y_0) w_j`, with
the Petersson weights `w_j` at the points `y_1, …, y_N`, up to a factor between `e^{-2cδ}` and
`e^{2cδ}`, `c = |k-2|/y_0`. The points are `y 0, …, y N`, and `w_j` belongs to `y (j+1)`. -/
theorem length_eq_weight {k δ m : ℝ} {N : ℕ} {y : ℕ → ℝ} (h0 : 0 < y 0)
    (hy : ∀ j < N, y j < y (j + 1)) (hδ : ∀ j < N, y (j + 1) - y j ≤ δ)
    (hm : ∀ j < N, ∫ t in y j..y (j + 1), t ^ (k - 2) = m) {j : ℕ} (hj : j < N) :
    let w := petWeight (Finset.range N) k (fun i => y (i + 1)) j
    let c := |k - 2| / y 0
    (y N - y 0) * w * exp (-(2 * c * δ)) ≤ y (j + 1) - y j ∧
      y (j + 1) - y j ≤ (y N - y 0) * w * exp (2 * c * δ) := by
  intro w c
  have hy0 : ∀ i ≤ N, y 0 ≤ y i := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ i ih => intro hi; exact (ih (by omega)).trans (hy i (by omega)).le
  have hyp : ∀ i ≤ N, 0 < y i := fun i hi => h0.trans_le (hy0 i hi)
  -- the mass of an interval is its length times the density at the right end, up to `e^{±cδ}`
  have h1 : ∀ i < N, m * y (i + 1) ^ (2 - k) * exp (-(c * δ)) ≤ y (i + 1) - y i ∧
      y (i + 1) - y i ≤ m * y (i + 1) ^ (2 - k) * exp (c * δ) := by
    intro i hi
    have hb := hyp (i + 1) hi
    have e1 : ∀ t ∈ Icc (y i) (y (i + 1)), _ := fun t ht =>
      density_ratio (k := k) h0 (hy0 i hi.le) ht (hδ i hi)
    have e2 : IntervalIntegrable (fun t : ℝ => t ^ (k - 2)) volume (y i) (y (i + 1)) := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [uIcc_of_le (hy i hi).le] at ht
      exact (continuousAt_rpow_const _ _ (.inl (by
        linarith [ht.1, hyp i hi.le] : (0 : ℝ) < t).ne')).continuousWithinAt
    have e3 := intervalIntegral.integral_mono_on (hy i hi).le intervalIntegrable_const e2
      fun t ht => (e1 t ht).1
    have e4 := intervalIntegral.integral_mono_on (hy i hi).le e2 intervalIntegrable_const
      fun t ht => (e1 t ht).2
    rw [intervalIntegral.integral_const, smul_eq_mul, hm i hi] at e3 e4
    have e5 : y (i + 1) ^ (k - 2) * y (i + 1) ^ (2 - k) = 1 := by
      rw [← rpow_add hb]; simp
    have e6 : exp (c * δ) * exp (-(c * δ)) = 1 := by rw [← exp_add]; simp
    have hp : 0 < y (i + 1) ^ (2 - k) := rpow_pos_of_pos hb _
    constructor
    · calc m * y (i + 1) ^ (2 - k) * exp (-(c * δ)) ≤
          (y (i + 1) - y i) * (y (i + 1) ^ (k - 2) * exp (c * δ)) * y (i + 1) ^ (2 - k) *
            exp (-(c * δ)) := by gcongr
        _ = (y (i + 1) - y i) * (y (i + 1) ^ (k - 2) * y (i + 1) ^ (2 - k)) *
            (exp (c * δ) * exp (-(c * δ))) := by ring
        _ = _ := by rw [e5, e6]; ring
    · calc y (i + 1) - y i = (y (i + 1) - y i) * (y (i + 1) ^ (k - 2) * y (i + 1) ^ (2 - k)) *
            (exp (c * δ) * exp (-(c * δ))) := by rw [e5, e6]; ring
        _ = (y (i + 1) - y i) * (y (i + 1) ^ (k - 2) * exp (-(c * δ))) * y (i + 1) ^ (2 - k) *
            exp (c * δ) := by ring
        _ ≤ _ := by gcongr
  set S := ∑ i ∈ Finset.range N, y (i + 1) ^ (2 - k) with hS
  have hS0 : 0 < S := Finset.sum_pos (fun i hi => rpow_pos_of_pos
    (hyp (i + 1) (Finset.mem_range.1 hi)) _) ⟨j, Finset.mem_range.2 hj⟩
  have h2 : ∑ i ∈ Finset.range N, (y (i + 1) - y i) = y N - y 0 := Finset.sum_range_sub y N
  have h3 : m * S * exp (-(c * δ)) ≤ y N - y 0 := by
    rw [← h2, hS, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (h1 i (Finset.mem_range.1 hi)).1
  have h4 : y N - y 0 ≤ m * S * exp (c * δ) := by
    rw [← h2, hS, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (h1 i (Finset.mem_range.1 hi)).2
  have hp : 0 < y (j + 1) ^ (2 - k) := rpow_pos_of_pos (hyp (j + 1) hj) _
  have hw : w = y (j + 1) ^ (2 - k) / S := rfl
  have e6 : exp (c * δ) * exp (-(2 * c * δ)) = exp (-(c * δ)) := by rw [← exp_add]; congr 1; ring
  have e7 : exp (-(c * δ)) * exp (2 * c * δ) = exp (c * δ) := by rw [← exp_add]; congr 1; ring
  constructor
  · refine le_trans ?_ (h1 j hj).1
    calc (y N - y 0) * w * exp (-(2 * c * δ)) ≤ m * S * exp (c * δ) * w * exp (-(2 * c * δ)) := by
          have : 0 ≤ w := by rw [hw]; positivity
          gcongr
      _ = m * (S * w) * (exp (c * δ) * exp (-(2 * c * δ))) := by ring
      _ = _ := by rw [e6, hw, mul_div_cancel₀ _ hS0.ne']
  · refine (h1 j hj).2.trans ?_
    calc m * y (j + 1) ^ (2 - k) * exp (c * δ) =
          m * (S * w) * (exp (-(c * δ)) * exp (2 * c * δ)) := by
          rw [e7, hw, mul_div_cancel₀ _ hS0.ne']
      _ = m * S * exp (-(c * δ)) * w * exp (2 * c * δ) := by ring
      _ ≤ _ := by
          have : 0 ≤ w := by rw [hw]; positivity
          gcongr

section completion

open Complex in
/-- **Remark 4.9, the completion term of the session shadow.** Let `g*(iy) = c_k i^{1-k} ∫_y^∞
(t+y)^{-k} conj(g_S(it)) dt` be the completion term of the session shadow, which is supported on
`[y_0, y_N)`. For `0 < y ≤ y_0`, before the first session, it is equal to the session period
integral, and for `y ≥ y_N`, in particular at the current session, it is zero. -/
theorem session_completion {ι : Type*} [Fintype ι] {k : ℝ} {N : ℕ} {r : ℕ → ℝ}
    {h : ℕ → EuclideanSpace ℂ ι} (h0 : 0 ≤ r 0) (hr : StrictMonoOn r (Iic N)) {y : ℝ} :
    (0 < y → y ≤ r 0 → (ck k * I ^ (1 - (k : ℂ))) •
      ∫ t in Ioi y, (((t + y) ^ (-k) : ℝ) : ℂ) • conjVec (sessionShadow N r h t) =
        sessionIntegral k N r h y) ∧
      (r N ≤ y → (ck k * I ^ (1 - (k : ℂ))) •
        ∫ t in Ioi y, (((t + y) ^ (-k) : ℝ) : ℂ) • conjVec (sessionShadow N r h t) = 0) := by
  have h1 : ∀ t, (∀ j < N, t ∉ Ico (r j) (r (j + 1))) → conjVec (sessionShadow N r h t) = 0 := by
    intro t ht
    have : sessionShadow N r h t = 0 := Finset.sum_eq_zero fun j hj =>
      indicator_of_notMem (ht j (Finset.mem_range.1 hj)) _
    rw [this]; ext i; simp [conjVec]
  have h2 : ∀ j ≤ N, r 0 ≤ r j ∧ r j ≤ r N := fun j hj =>
    ⟨hr.monotoneOn (mem_Iic.2 (Nat.zero_le N)) (mem_Iic.2 hj) (Nat.zero_le j),
      hr.monotoneOn (mem_Iic.2 hj) (mem_Iic.2 le_rfl) hj⟩
  refine ⟨fun hy hy0 => ?_, fun hy => ?_⟩
  · rw [sessionIntegral_eq _ h0 hr hy]
    congr 1
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (Ioi_subset_Ioi hy.le) ?_).symm
    filter_upwards [(compl_mem_ae_iff.2 (measure_singleton y) : {y}ᶜ ∈ ae volume)] with t hty ht
    have ht' : t < y := lt_of_le_of_ne (not_lt.1 ht.2) hty
    rw [h1 t fun j hj hm => ?_, smul_zero]
    have := (h2 j hj.le).1
    linarith [hm.1]
  · have h3 : ∀ t ∈ Ioi y, (((t + y) ^ (-k) : ℝ) : ℂ) • conjVec (sessionShadow N r h t) = 0 :=
      fun t ht => by
        rw [h1 t fun j hj hm => ?_, smul_zero]
        have := (h2 (j + 1) hj).2
        have := mem_Ioi.1 ht
        linarith [hm.2]
    rw [setIntegral_congr_fun measurableSet_Ioi h3]
    simp

end completion

end ContextShadow
