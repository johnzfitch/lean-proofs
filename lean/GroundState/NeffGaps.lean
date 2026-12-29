/-
Remark 2.4 of *Ground-State Absoluteness*, last paragraph: sessions at unequal steps.

`V j` is the unnormalized weight of session `j`, counted from the oldest, so the hypothesis
`V j ≤ ρ * V (j + 1)` says that successive sessions are at least `Δt` apart, with
`ρ = exp (-α (2 - k) Δt)`.  Then the effective sample size `(∑ V)² / ∑ V²` is at most
`(1 + ρ) / (1 - ρ)`, for every number of sessions.

The program `ground-state-absoluteness/code/neff_gaps.py` tests the same bound on
random schedules.
-/
import Mathlib

open Finset

namespace GroundState

variable {V : ℕ → ℝ} {ρ : ℝ}

/-- The older sessions together weigh at most `ρ / (1 - ρ)` times session `i`. -/
theorem sum_older_le (hV : ∀ j, 0 ≤ V j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ j, V j ≤ ρ * V (j + 1)) (i : ℕ) :
    ∑ j ∈ range i, V j ≤ ρ / (1 - ρ) * V i := by
  have h1 : 0 < 1 - ρ := by linarith
  induction i with
  | zero =>
    simp only [range_zero, sum_empty]
    exact mul_nonneg (div_nonneg hρ0 h1.le) (hV 0)
  | succ i ih =>
    rw [sum_range_succ]
    have hi := h i
    have e : ρ / (1 - ρ) * V i + V i = V i / (1 - ρ) := by field_simp; ring
    have e2 : ρ / (1 - ρ) * V (i + 1) = ρ * V (i + 1) / (1 - ρ) := by ring
    calc ∑ j ∈ range i, V j + V i ≤ ρ / (1 - ρ) * V i + V i := by linarith
      _ = V i / (1 - ρ) := e
      _ ≤ ρ * V (i + 1) / (1 - ρ) := by gcongr
      _ = ρ / (1 - ρ) * V (i + 1) := e2.symm

/-- The square of the weight sum is at most `(1 + ρ) / (1 - ρ)` times the sum of the squares. -/
theorem sq_sum_le (hV : ∀ j, 0 ≤ V j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ j, V j ≤ ρ * V (j + 1)) (N : ℕ) :
    (∑ j ∈ range N, V j) ^ 2 ≤ (1 + ρ) / (1 - ρ) * ∑ j ∈ range N, V j ^ 2 := by
  have h1 : 0 < 1 - ρ := by linarith
  have c : (1 + ρ) / (1 - ρ) = 1 + 2 * (ρ / (1 - ρ)) := by field_simp; ring
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ]
    have hs := sum_older_le hV hρ0 hρ1 h N
    have hN := hV N
    have key : (∑ j ∈ range N, V j) * V N ≤ ρ / (1 - ρ) * V N * V N :=
      mul_le_mul_of_nonneg_right hs hN
    rw [c] at ih ⊢
    nlinarith [key, ih]

/-- The effective sample size is at most `(1 + ρ) / (1 - ρ)`. -/
theorem neff_le (hV : ∀ j, 0 ≤ V j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ j, V j ≤ ρ * V (j + 1)) (N : ℕ) (hQ : 0 < ∑ j ∈ range N, V j ^ 2) :
    (∑ j ∈ range N, V j) ^ 2 / ∑ j ∈ range N, V j ^ 2 ≤ (1 + ρ) / (1 - ρ) := by
  rw [div_le_iff₀ hQ]
  exact sq_sum_le hV hρ0 hρ1 h N

end GroundState
