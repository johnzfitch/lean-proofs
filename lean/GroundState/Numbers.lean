/-
"Ground-State Absoluteness", the numbers: the table of Remark 2.4 and the values after it, the two
percentages of Remark 2.7, and the table of Section 4 with the values of `k_min`.

All of them are for daily sessions with `α Δt = 0.1`. Every printed value is proved in the form
`|exact value - printed value| ≤ half a unit of the last printed digit`, except the values `40`,
`80` and `200` of `N_eff^∞`, for which the bound is `0.05`. The proofs use
`1 + x + x²/2 ≤ e^x ≤ 1 + x + x²/2 + (2/9) x³` for `0 ≤ x ≤ 1` and
`N_eff^∞ = 1 + 2/(e^x - 1)` with `x = (2 - k)/10`.
-/
import GroundState.Weights
import Mathlib.Analysis.Complex.ExponentialBounds

namespace GroundState

open Real

/-! ### Bounds for the exponential function -/

lemma exp_quadratic_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 + x + x ^ 2 / 2 ≤ exp x ∧ exp x ≤ 1 + x + x ^ 2 / 2 + 2 / 9 * x ^ 3 := by
  refine ⟨quadratic_le_exp_of_nonneg h0, ?_⟩
  have h2 := exp_bound' h0 h1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  linarith

section

variable {α Δt k : ℝ}

/-- For `α Δt = 0.1` the ratio is `ρ = e^{-(2-k)/10}`. -/
lemma ratio_eq_inv (h : α * Δt = 1 / 10) (k : ℝ) : ratio α Δt k = (exp ((2 - k) / 10))⁻¹ := by
  rw [ratio, ← exp_neg]
  congr 1
  linear_combination (-(2 - k)) * h

/-- `N_eff^∞ = 1 + 2/(e^x - 1)` with `x = (2 - k)/10`. -/
lemma neffLim_eq (h : α * Δt = 1 / 10) (hk : k < 2) :
    neffLim α Δt k = 1 + 2 / (exp ((2 - k) / 10) - 1) := by
  rw [neffLim, ratio_eq_inv h]
  have h1 : 1 < exp ((2 - k) / 10) := one_lt_exp_iff.2 (by linarith)
  have h2 : exp ((2 - k) / 10) - 1 ≠ 0 := by linarith
  have h3 : exp ((2 - k) / 10) ≠ 0 := by positivity
  field_simp
  ring

/-- Bounds for `ρ` and `N_eff^∞` from the bounds for `e^x`. -/
lemma table_bounds (h : α * Δt = 1 / 10) (hk : k < 2) (hk1 : 0 ≤ k) {x : ℝ}
    (hx : (2 - k) / 10 = x) :
    (1 + x + x ^ 2 / 2 + 2 / 9 * x ^ 3)⁻¹ ≤ ratio α Δt k ∧
      ratio α Δt k ≤ (1 + x + x ^ 2 / 2)⁻¹ ∧
      1 + 2 / (x + x ^ 2 / 2 + 2 / 9 * x ^ 3) ≤ neffLim α Δt k ∧
      neffLim α Δt k ≤ 1 + 2 / (x + x ^ 2 / 2) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨h1, h2⟩ := exp_quadratic_bounds hx0.le (by linarith)
  rw [ratio_eq_inv h, neffLim_eq h hk, hx]
  have h3 : 0 < x + x ^ 2 / 2 := by positivity
  refine ⟨inv_anti₀ (exp_pos x) h2, inv_anti₀ (by linarith) h1, ?_, ?_⟩
  · have := div_le_div_of_nonneg_left (zero_le_two (α := ℝ)) (by linarith : 0 < exp x - 1)
      (by linarith : exp x - 1 ≤ x + x ^ 2 / 2 + 2 / 9 * x ^ 3)
    linarith
  · have := div_le_div_of_nonneg_left (zero_le_two (α := ℝ)) h3
      (by linarith : x + x ^ 2 / 2 ≤ exp x - 1)
    linarith

/-! ### Remark 2.4 -/

/-- **The table of Remark 2.4, second column**: `ρ = 0.928`, `0.951`, `0.975`, `0.990` and `1.000`
for `k = 1.25`, `1.5`, `1.75`, `1.9` and `2`, if `α Δt = 0.1`. The value for `k = 2` is exact. -/
theorem table_ratio (h : α * Δt = 1 / 10) :
    |ratio α Δt 1.25 - 0.928| ≤ 0.0005 ∧ |ratio α Δt 1.5 - 0.951| ≤ 0.0005 ∧
      |ratio α Δt 1.75 - 0.975| ≤ 0.0005 ∧ |ratio α Δt 1.9 - 0.990| ≤ 0.0005 ∧
      ratio α Δt 2 = 1 := by
  obtain ⟨a1, a2, -, -⟩ := table_bounds (k := 1.25) (x := 3 / 40) h (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨b1, b2, -, -⟩ := table_bounds (k := 1.5) (x := 1 / 20) h (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨c1, c2, -, -⟩ := table_bounds (k := 1.75) (x := 1 / 40) h (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨d1, d2, -, -⟩ := table_bounds (k := 1.9) (x := 1 / 100) h (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at a1 a2 b1 b2 c1 c2 d1 d2
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩,
    ratio_two α Δt⟩ <;> norm_num <;> linarith

/-- **The table of Remark 2.4, third column**: `N_eff^∞ = 27`, `40`, `80` and `200` for `k = 1.25`,
`1.5`, `1.75` and `1.9`, if `α Δt = 0.1`. The exact values are near `26.68`, `40.008`, `80.004` and
`200.002`. For `k = 2` the effective sample size is the number of sessions (`neff_two`), so it has
no bound. -/
theorem table_neffLim (h : α * Δt = 1 / 10) :
    |neffLim α Δt 1.25 - 27| < 0.5 ∧ |neffLim α Δt 1.5 - 40| < 0.05 ∧
      |neffLim α Δt 1.75 - 80| < 0.05 ∧ |neffLim α Δt 1.9 - 200| < 0.05 := by
  obtain ⟨-, -, a1, a2⟩ := table_bounds (k := 1.25) (x := 3 / 40) h (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨-, -, b1, b2⟩ := table_bounds (k := 1.5) (x := 1 / 20) h (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨-, -, c1, c2⟩ := table_bounds (k := 1.75) (x := 1 / 40) h (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨-, -, d1, d2⟩ := table_bounds (k := 1.9) (x := 1 / 100) h (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at a1 a2 b1 b2 c1 c2 d1 d2
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
    norm_num <;> linarith

lemma log_nineteen : 2.9 < log 19 ∧ log 19 ≤ 2.95 := by
  have h1 := log_two_gt_d9
  have h2 := log_two_lt_d9
  have h3 : log 19 = 4 * log 2 + log (19 / 16) := by
    rw [show (19 : ℝ) = 2 ^ 4 * (19 / 16) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have h4 : 0.13 < log (19 / 16) := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    exact (exp_quadratic_bounds (by norm_num) (by norm_num)).2.trans_lt (by norm_num)
  have h5 : log (19 / 16) ≤ 0.177 := by
    rw [log_le_iff_le_exp (by norm_num)]
    exact le_trans (by norm_num) (exp_quadratic_bounds (by norm_num) (by norm_num)).1
  constructor <;> linarith

/-- **"After 59 sessions `N_eff` is within 10% of its limit"** (Remark 2.4): for `k = 1.5` and
`α Δt = 0.1` this is so from `N = 59` on, and not before. -/
theorem saturation_59 (hα : 0 < α) (hΔ : 0 < Δt) (h : α * Δt = 1 / 10) {N : ℕ} (hN : N ≠ 0) :
    9 / 10 * neffLim α Δt 1.5 ≤ neff (petersson α Δt 1.5) N ↔ 59 ≤ N := by
  rw [saturation hα hΔ (by norm_num) hN, show α * (2 - 1.5) * Δt = 1 / 20 by
    linear_combination (1 / 2 : ℝ) * h, div_le_iff₀ (by norm_num)]
  obtain ⟨h1, h2⟩ := log_nineteen
  constructor
  · intro h3
    have h4 : (58 : ℝ) < N := by linarith
    exact_mod_cast h4
  · intro h3
    have h4 : (59 : ℝ) ≤ N := by exact_mod_cast h3
    linarith

lemma abs_sqrt_sub_le {x a d : ℝ} (hd : d ≤ a) (hd0 : 0 ≤ d) (h1 : (a - d) ^ 2 ≤ x)
    (h2 : x ≤ (a + d) ^ 2) : |√x - a| ≤ d := by
  rw [abs_le]
  constructor
  · have := le_sqrt_of_sq_le h1
    linarith
  · have := (sqrt_le_left (by linarith)).2 h2
    linarith

/-- **The relative noise in Remark 2.4**, `σ_s/(‖μ_0‖ √N)`: the factor `√N` is `6.3` for `k = 1.5`,
`14` for `k = 1.9`, both in the limit, and `32` for `k = 2` after `1000` sessions. -/
theorem relative_noise_factors (h : α * Δt = 1 / 10) :
    |√(neffLim α Δt 1.5) - 6.3| ≤ 0.05 ∧ |√(neffLim α Δt 1.9) - 14| ≤ 0.5 ∧
      |√(neff (petersson α Δt 2) 1000) - 32| ≤ 0.5 := by
  obtain ⟨-, b, -, d⟩ := table_neffLim h
  rw [abs_lt] at b d
  norm_num at b d
  refine ⟨abs_sqrt_sub_le (by norm_num) (by norm_num) ?_ ?_,
    abs_sqrt_sub_le (by norm_num) (by norm_num) ?_ ?_,
    abs_sqrt_sub_le (by norm_num) (by norm_num) ?_ ?_⟩
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith
  · rw [neff_two]; norm_num
  · rw [neff_two]; norm_num

/-! ### Remark 2.7 -/

/-- **The two percentages of Remark 2.7.** For `α Δt = 0.1` and `k = 1.5` the limiting weight
`1 - ρ` of the newest session is `4.9%`, and for `k = 2` session `1001` has `0.1%` of the
weight. -/
theorem newest_weights (h : α * Δt = 1 / 10) :
    |1 - ratio α Δt 1.5 - 0.049| ≤ 0.0005 ∧
      |weight (petersson α Δt 2) 1001 0 - 0.001| ≤ 0.0005 := by
  obtain ⟨b1, b2, -, -⟩ := table_bounds (k := 1.5) (x := 1 / 20) h (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at b1 b2
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · norm_num; linarith
  · norm_num; linarith
  · have h1 := inertia_two α Δt 1000
    rw [inertia] at h1
    have h2 : weight (petersson α Δt 2) 1001 0 = 1 / 1001 := by
      norm_num at h1 ⊢; linarith
    rw [h2, abs_le]
    constructor <;> norm_num

/-! ### Section 4 -/

/-- **The table of Section 4, column `ε`**: the limiting relative noise `1/√(N_eff^∞)` for
`σ_s/‖μ_0‖ = 1` and `α Δt = 0.1` is `7%` for `k = 1.9`, `11%` for `k = 1.75` and `16%` for
`k = 1.5`. The column `N_eff^∞` is `table_neffLim`. -/
theorem table_noise (h : α * Δt = 1 / 10) :
    |1 / √(neffLim α Δt 1.9) - 0.07| ≤ 0.005 ∧ |1 / √(neffLim α Δt 1.75) - 0.11| ≤ 0.005 ∧
      |1 / √(neffLim α Δt 1.5) - 0.16| ≤ 0.005 := by
  obtain ⟨-, b, c, d⟩ := table_neffLim h
  rw [abs_lt] at b c d
  norm_num at b c d
  have key : ∀ {x a d : ℝ}, 0 < a - d → 0 ≤ d → (a - d) ^ 2 * x ≤ 1 → 1 ≤ (a + d) ^ 2 * x →
      0 < x → |1 / √x - a| ≤ d := fun {x a d} h1 h0 h2 h3 hx => by
    have hs := sqrt_pos.2 hx
    have hs2 := sq_sqrt hx.le
    rw [abs_le]
    constructor
    · have h4 : a - d ≤ 1 / √x := by
        rw [le_div_iff₀ hs]
        refine (sq_le_sq₀ (by positivity) zero_le_one).1 ?_
        rw [mul_pow, hs2, one_pow]; exact h2
      linarith
    · have h4 : 1 / √x ≤ a + d := by
        rw [div_le_iff₀ hs]
        refine (sq_le_sq₀ zero_le_one (by have : 0 < a + d := by linarith
                                          positivity)).1 ?_
        rw [mul_pow, hs2, one_pow]; exact h3
      linarith
  refine ⟨key (by norm_num) (by norm_num) ?_ ?_ (by linarith),
    key (by norm_num) (by norm_num) ?_ ?_ (by linarith),
    key (by norm_num) (by norm_num) ?_ ?_ (by linarith)⟩ <;> norm_num <;> linarith

/-- The entry `ε = 0` for `k = 2`: the relative noise `1/√(N_eff)` tends to `0`. -/
theorem table_noise_two (α Δt : ℝ) :
    Filter.Tendsto (fun N => 1 / √(neff (petersson α Δt 2) N)) Filter.atTop (nhds 0) := by
  simp_rw [neff_two]
  exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- **The values of `k_min` in Section 4**: for `α Δt = 0.1`, `k_min(40) = 1.50`,
`k_min(80) = 1.75` and `k_min(200) = 1.90`. -/
theorem table_kMin (h : α * Δt = 1 / 10) :
    |kMin α Δt 40 - 1.50| ≤ 0.005 ∧ |kMin α Δt 80 - 1.75| ≤ 0.005 ∧
      |kMin α Δt 200 - 1.90| ≤ 0.005 := by
  have key : ∀ {q x : ℝ}, 0 < q → 0.0005 ≤ x → x ≤ 0.5 →
      1 + (x - 0.0005) + (x - 0.0005) ^ 2 / 2 + 2 / 9 * (x - 0.0005) ^ 3 ≤ q →
      q ≤ 1 + (x + 0.0005) + (x + 0.0005) ^ 2 / 2 →
      |2 - 1 / (1 / 10) * log q - (2 - 10 * x)| ≤ 0.005 := fun {q x} hq h1 h2 h3 h4 => by
    have a1 : x - 0.0005 ≤ log q := (le_log_iff_exp_le hq).2
      ((exp_quadratic_bounds (by linarith) (by norm_num at h2 ⊢; linarith)).2.trans h3)
    have a2 : log q ≤ x + 0.0005 := (log_le_iff_le_exp hq).2
      (h4.trans (exp_quadratic_bounds (by linarith) (by norm_num at h2 ⊢; linarith)).1)
    rw [abs_le]
    norm_num at a1 a2 ⊢
    constructor <;> linarith
  simp only [kMin, h]
  refine ⟨?_, ?_, ?_⟩
  · have := key (q := (40 + 1) / (40 - 1)) (x := 0.05) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  · have := key (q := (80 + 1) / (80 - 1)) (x := 0.025) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  · have := key (q := (200 + 1) / (200 - 1)) (x := 0.01) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this

end

end GroundState
