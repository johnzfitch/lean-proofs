/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity": continued fractions and their
finite truncations.

`tail x β n k` is the finite fraction `x_n + β_n/(x_{n+1} + β_{n+1}/(… + β_{n+k-1}/x_{n+k}))`,
evaluated as written. `num` and `den` are the numerators and denominators given by the three-term
recurrence, and `approx_eq` says that a truncation is `num / den` when no inner denominator is zero.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace NAKFractions

open Finset

/-- The finite fraction `x_n + β_n/(x_{n+1} + β_{n+1}/(… + β_{n+k-1}/x_{n+k}))`, which starts at
level `n` and has `k` further levels. -/
noncomputable def tail (x β : ℕ → ℂ) : ℕ → ℕ → ℂ
  | n, 0 => x n
  | n, k + 1 => x n + β n / tail x β (n + 1) k

/-- The truncation `1/(x₀ + β₀/(x₁ + β₁/(… + β_{N-1}/x_N)))`. -/
noncomputable def approx (x β : ℕ → ℂ) (N : ℕ) : ℂ := 1 / tail x β 0 N

/-- The truncation `h/(d₀ - β₁/(d₁ - β₂/(… - β_N/d_N)))` of a Jacobi fraction, in the paper's signs
and with the paper's numbering of the `β_m`. -/
noncomputable def jfrac (h : ℂ) (d β : ℕ → ℂ) (N : ℕ) : ℂ :=
  h / tail d (fun n => -β (n + 1)) 0 N

/-- The numerators of `1/(x₀ + β₀/(x₁ + β₁/(…)))`: `A₀ = 0`, `A₁ = 1`,
`A_{n+2} = x_{n+1} A_{n+1} + β_n A_n`. -/
def num {K : Type*} [CommRing K] (x β : ℕ → K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | n + 2 => x (n + 1) * num x β (n + 1) + β n * num x β n

/-- The denominators of `1/(x₀ + β₀/(x₁ + β₁/(…)))`: `B₀ = 1`, `B₁ = x₀`,
`B_{n+2} = x_{n+1} B_{n+1} + β_n B_n`. -/
def den {K : Type*} [CommRing K] (x β : ℕ → K) : ℕ → K
  | 0 => 1
  | 1 => x 0
  | n + 2 => x (n + 1) * den x β (n + 1) + β n * den x β n

variable {x β : ℕ → ℂ}

@[simp] lemma tail_zero (n : ℕ) : tail x β n 0 = x n := rfl

lemma tail_succ (n k : ℕ) : tail x β n (k + 1) = x n + β n / tail x β (n + 1) k := rfl

section Recurrence

variable {K : Type*} [CommRing K] {x β : ℕ → K}

@[simp] lemma num_zero : num x β 0 = 0 := rfl
@[simp] lemma num_one : num x β 1 = 1 := rfl
lemma num_add_two (n : ℕ) :
    num x β (n + 2) = x (n + 1) * num x β (n + 1) + β n * num x β n := rfl
@[simp] lemma den_zero : den x β 0 = 1 := rfl
@[simp] lemma den_one : den x β 1 = x 0 := rfl
lemma den_add_two (n : ℕ) :
    den x β (n + 2) = x (n + 1) * den x β (n + 1) + β n * den x β n := rfl

/-- The determinant formula for consecutive convergents. -/
lemma num_den_det (n : ℕ) :
    num x β (n + 1) * den x β n - num x β n * den x β (n + 1) =
      (-1) ^ n * ∏ i ∈ range n, β i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [num_add_two, den_add_two, prod_range_succ, pow_succ]
    linear_combination (-β n) * ih

/-- Splitting off the first level: `A_{n+1}` is `B_n` of the fraction that starts one level later.
-/
lemma num_shift (n : ℕ) :
    num x β (n + 1) = den (fun n => x (n + 1)) (fun n => β (n + 1)) n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [num_add_two]
  | more n h1 h2 => rw [num_add_two, h1, h2, den_add_two]

/-- Splitting off the first level: `B_{n+1} = x₀ B'_n + β₀ A'_n`, where `A'`, `B'` belong to the
fraction that starts one level later. -/
lemma den_shift (n : ℕ) :
    den x β (n + 1) = x 0 * den (fun n => x (n + 1)) (fun n => β (n + 1)) n +
      β 0 * num (fun n => x (n + 1)) (fun n => β (n + 1)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [den_add_two]; ring
  | more n h1 h2 => rw [den_add_two, h1, h2, den_add_two, num_add_two]; ring

end Recurrence

lemma jfrac_eq (h : ℂ) (d β : ℕ → ℂ) (N : ℕ) :
    jfrac h d β N = h * approx d (fun n => -β (n + 1)) N := by
  rw [jfrac, approx, mul_one_div]

/-! ### Truncations as quotients of numerators and denominators -/

/-- A truncation that is cut at level `j ≥ 1` is a Möbius transform of the tail at that level. -/
lemma approx_eq_tail (n k : ℕ) (h : ∀ j ≤ n, tail x β (j + 1) (n + k - j) ≠ 0) :
    approx x β (n + 1 + k) =
      (tail x β (n + 1) k * num x β (n + 1) + β n * num x β n) /
        (tail x β (n + 1) k * den x β (n + 1) + β n * den x β n) := by
  induction n generalizing k with
  | zero =>
    have h0 : tail x β 1 k ≠ 0 := by simpa using h 0 le_rfl
    rw [approx, show 0 + 1 + k = k + 1 by ring, tail_succ, ← mul_div_mul_right _ _ h0]
    simp only [zero_add, num_one, num_zero, den_one, den_zero]
    congr 1
    · ring
    · field_simp
  | succ n ih =>
    have h0 : tail x β (n + 2) k ≠ 0 := by simpa using h (n + 1) le_rfl
    have := ih (k + 1) fun j hj => by
      have := h j (by omega)
      rwa [show n + 1 + k - j = n + (k + 1) - j by omega] at this
    rw [show n + 1 + 1 + k = n + 1 + (k + 1) by ring, this, tail_succ, ← mul_div_mul_right _ _ h0]
    congr 1
    · rw [num_add_two]; field_simp; ring
    · rw [den_add_two]; field_simp; ring

/-- A truncation is `A_{N+1} / B_{N+1}` when no inner denominator is zero. -/
theorem approx_eq (N : ℕ) (h : ∀ j < N, tail x β (j + 1) (N - 1 - j) ≠ 0) :
    approx x β N = num x β (N + 1) / den x β (N + 1) := by
  cases N with
  | zero => simp [approx]
  | succ N =>
    have := approx_eq_tail N 0 fun j hj => by
      have := h j (by omega)
      rwa [show N + 1 - 1 - j = N + 0 - j by omega] at this
    rw [add_zero, tail_zero] at this
    rw [this, num_add_two, den_add_two]

/-! ### Scaling -/

lemma tail_scale {l : ℂ} (hl : l ≠ 0) (n k : ℕ) :
    tail (fun n => l * x n) (fun n => l ^ 2 * β n) n k = l * tail x β n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [tail_succ, tail_succ, ih, mul_add]
    congr 1
    rw [pow_two, mul_assoc, mul_div_mul_left _ _ hl, mul_div_assoc]

/-- An equivalence transformation: the partial denominators times `l`, the partial numerators times
`l²`. -/
lemma approx_scale {l : ℂ} (hl : l ≠ 0) (N : ℕ) :
    approx x β N = l * approx (fun n => l * x n) (fun n => l ^ 2 * β n) N := by
  rw [approx, approx, tail_scale hl, one_div, one_div, mul_inv, mul_inv_cancel_left₀ hl]

lemma tail_conj (n k : ℕ) :
    tail (fun n => (starRingEnd ℂ) (x n)) (fun n => (starRingEnd ℂ) (β n)) n k =
      (starRingEnd ℂ) (tail x β n k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [tail_succ, tail_succ, ih, map_add, map_div₀]

end NAKFractions
