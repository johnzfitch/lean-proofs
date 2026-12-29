/-
Section 2 of "Bohr-Sommerfeld Asymptotics for Limit-Circle Jacobi Matrices"
(github.com/johnzfitch/limit-circle-jacobi-asymptotics): the definitions, with equations (2), (3), (4),
(8) and (9).

Jacobi data and the recurrence (2), the regular solution, the Wronskian (3) with its constancy and
the Green identity, the solutions `P`, `R` at `λ = 0` with their closed forms (4) and the ratio
(8), the limit-circle condition, Hypotheses 2.1 to 2.3, the shear weights (9), the canonical
increment of an angle, the partial phases `ψ_k` and the phase `ψ`.

Everything here is on the level of the explicit matrix: the statements are about sequences that
solve the three-term recurrence. No operator on `ℓ²` is defined.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace LimitCircle

open Filter Topology Finset Real

/-! ### Jacobi data, the recurrence, the Wronskian -/

/-- Jacobi data as in (2): links `a k > 0` for `k ≥ 1`, joining the sites `k - 1` and `k`, the
convention `a 0 = 0`, and a real diagonal `b`. -/
structure Jacobi where
  /-- The links `a_k`. -/
  a : ℕ → ℝ
  /-- The diagonal `b_k`. -/
  b : ℕ → ℝ
  a_zero : a 0 = 0
  a_pos : ∀ k, 1 ≤ k → 0 < a k

namespace Jacobi

variable (J : Jacobi)

lemma a_succ_pos (k : ℕ) : 0 < J.a (k + 1) := J.a_pos _ k.succ_pos

lemma a_succ_ne_zero (k : ℕ) : J.a (k + 1) ≠ 0 := (J.a_succ_pos k).ne'

/-- The matrix `J_0`: the same links and the diagonal `0`. -/
def zeroDiag : Jacobi := { J with b := fun _ => 0 }

@[simp] lemma zeroDiag_a : J.zeroDiag.a = J.a := rfl

@[simp] lemma zeroDiag_b (k : ℕ) : J.zeroDiag.b k = 0 := rfl

/-- The matrix applied to a sequence, the left side of (2):
`(J u)_k = a_k u_{k-1} + b_k u_k + a_{k+1} u_{k+1}`. At `k = 0` the first term is `0` because
`a 0 = 0`. -/
def act (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  J.a k * u (k - 1) + J.b k * u k + J.a (k + 1) * u (k + 1)

/-- `u` solves the Jacobi equation (2) with spectral parameter `lam` at the site `k`:
`a_k u_{k-1} + b_k u_k + a_{k+1} u_{k+1} = lam u_k`. The site `k = 0` is allowed; there the
equation reads `b_0 u_0 + a_1 u_1 = lam u_0`. -/
def SolvesAt (lam : ℝ) (u : ℕ → ℝ) (k : ℕ) : Prop := J.act u k = lam * u k

lemma act_zero (u : ℕ → ℝ) : J.act u 0 = J.b 0 * u 0 + J.a 1 * u 1 := by
  simp [act, J.a_zero]

lemma act_succ (u : ℕ → ℝ) (k : ℕ) :
    J.act u (k + 1) = J.a (k + 1) * u k + J.b (k + 1) * u (k + 1) + J.a (k + 2) * u (k + 2) :=
  rfl

lemma act_eq_zeroDiag_add (u : ℕ → ℝ) (k : ℕ) :
    J.act u k = J.zeroDiag.act u k + J.b k * u k := by
  simp only [act, zeroDiag_a, zeroDiag_b]; ring

lemma solvesAt_zero_iff {lam : ℝ} {u : ℕ → ℝ} :
    J.SolvesAt lam u 0 ↔ J.b 0 * u 0 + J.a 1 * u 1 = lam * u 0 := by
  rw [SolvesAt, act_zero]

lemma solvesAt_succ_iff {lam : ℝ} {u : ℕ → ℝ} {k : ℕ} :
    J.SolvesAt lam u (k + 1) ↔
      J.a (k + 1) * u k + J.b (k + 1) * u (k + 1) + J.a (k + 2) * u (k + 2) = lam * u (k + 1) :=
  Iff.rfl

variable {J} in
lemma SolvesAt.add {lam : ℝ} {u v : ℕ → ℝ} {k : ℕ} (hu : J.SolvesAt lam u k)
    (hv : J.SolvesAt lam v k) : J.SolvesAt lam (fun j => u j + v j) k := by
  unfold SolvesAt act at *
  linear_combination hu + hv

variable {J} in
lemma SolvesAt.const_mul {lam : ℝ} {u : ℕ → ℝ} {k : ℕ} (hu : J.SolvesAt lam u k) (c : ℝ) :
    J.SolvesAt lam (fun j => c * u j) k := by
  unfold SolvesAt act at *
  linear_combination c * hu

/-- A solution of (2) on the sites `k ≥ 1` is determined by its values at `0` and `1`. -/
theorem eq_of_solvesAt {lam : ℝ} {u v : ℕ → ℝ} (hu : ∀ k, J.SolvesAt lam u (k + 1))
    (hv : ∀ k, J.SolvesAt lam v (k + 1)) (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  have key : ∀ k, u k = v k ∧ u (k + 1) = v (k + 1) := fun k => by
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, mul_left_cancel₀ (J.a_succ_ne_zero (k + 1)) ?_⟩
      linear_combination J.solvesAt_succ_iff.1 (hu k) - J.solvesAt_succ_iff.1 (hv k)
        - J.a (k + 1) * ih.1 + (lam - J.b (k + 1)) * ih.2
  exact funext fun k => (key k).1

/-- The regular solution `p(λ)` of (2): `p_0 = 1` and `p_1 = (λ - b_0) / a_1` (that is,
`p_{-1} = 0`), continued by the recurrence. -/
noncomputable def reg (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => (lam - J.b 0) / J.a 1
  | k + 2 => ((lam - J.b (k + 1)) * reg lam (k + 1) - J.a (k + 1) * reg lam k) / J.a (k + 2)

@[simp] lemma reg_zero (lam : ℝ) : J.reg lam 0 = 1 := rfl

lemma reg_one (lam : ℝ) : J.reg lam 1 = (lam - J.b 0) / J.a 1 := rfl

lemma reg_succ_succ (lam : ℝ) (k : ℕ) :
    J.reg lam (k + 2) =
      ((lam - J.b (k + 1)) * J.reg lam (k + 1) - J.a (k + 1) * J.reg lam k) / J.a (k + 2) :=
  rfl

/-- The regular solution solves (2) at every site, the site `0` included. -/
theorem solvesAt_reg (lam : ℝ) (k : ℕ) : J.SolvesAt lam (J.reg lam) k := by
  cases k with
  | zero =>
    have := J.a_succ_ne_zero 0
    rw [solvesAt_zero_iff, reg_one, reg_zero]
    field_simp
    ring
  | succ k =>
    have := J.a_succ_ne_zero (k + 1)
    rw [solvesAt_succ_iff, reg_succ_succ]
    field_simp
    ring

/-- The regular solution spans the solutions of (2) on all sites: a sequence that solves (2) at
every site `k ≥ 0` is `u_0` times the regular solution. -/
theorem eq_reg_of_solvesAt {lam : ℝ} {u : ℕ → ℝ} (hu : ∀ k, J.SolvesAt lam u k) :
    u = fun k => u 0 * J.reg lam k := by
  refine J.eq_of_solvesAt (fun k => hu _) (fun k => (J.solvesAt_reg lam _).const_mul _)
    (by simp) ?_
  have := J.a_succ_ne_zero 0
  rw [reg_one]
  field_simp
  linear_combination J.solvesAt_zero_iff.1 (hu 0)

/-- The Wronskian (3): `W_k(f, g) = a_{k+1} (f_k g_{k+1} - f_{k+1} g_k)`. -/
def W (f g : ℕ → ℝ) (k : ℕ) : ℝ := J.a (k + 1) * (f k * g (k + 1) - f (k + 1) * g k)

@[simp] lemma zeroDiag_W : J.zeroDiag.W = J.W := rfl

/-- The Green identity `W_k(f, h) - W_{k-1}(f, h) = f_k (J h)_k - h_k (J f)_k` for arbitrary
sequences, at the sites `k ≥ 1`. The diagonal cancels. -/
theorem W_succ_sub (f h : ℕ → ℝ) (k : ℕ) :
    J.W f h (k + 1) - J.W f h k =
      f (k + 1) * J.act h (k + 1) - h (k + 1) * J.act f (k + 1) := by
  simp only [W, act_succ]; ring

/-- The Green identity at the site `0`: `W_0(f, h) = f_0 (J h)_0 - h_0 (J f)_0`. -/
theorem W_zero (f h : ℕ → ℝ) : J.W f h 0 = f 0 * J.act h 0 - h 0 * J.act f 0 := by
  simp only [W, act_zero]; ring

/-- Two solutions for the spectral parameters `lam` and `lam'`:
`W_k(f, g) - W_{k-1}(f, g) = (lam' - lam) f_k g_k`. -/
theorem W_succ_sub_of_solvesAt {lam lam' : ℝ} {f g : ℕ → ℝ} {k : ℕ}
    (hf : J.SolvesAt lam f (k + 1)) (hg : J.SolvesAt lam' g (k + 1)) :
    J.W f g (k + 1) - J.W f g k = (lam' - lam) * (f (k + 1) * g (k + 1)) := by
  rw [W_succ_sub, hf, hg]; ring

/-- **Equation (3), one step.** If `f` and `g` solve (2) at the site `k + 1` with the same spectral
parameter, then `W_{k+1}(f, g) = W_k(f, g)`. -/
theorem W_succ {lam : ℝ} {f g : ℕ → ℝ} {k : ℕ} (hf : J.SolvesAt lam f (k + 1))
    (hg : J.SolvesAt lam g (k + 1)) : J.W f g (k + 1) = J.W f g k := by
  linarith [J.W_succ_sub_of_solvesAt hf hg]

/-- **Equation (3), constancy of the Wronskian.** If `f` and `g` solve (2) on the sites `k ≥ 1`
with the same spectral parameter, then `W_k(f, g)` does not depend on `k`. -/
theorem W_eq_W_zero {lam : ℝ} {f g : ℕ → ℝ} (hf : ∀ k, J.SolvesAt lam f (k + 1))
    (hg : ∀ k, J.SolvesAt lam g (k + 1)) (k : ℕ) : J.W f g k = J.W f g 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [J.W_succ (hf k) (hg k), ih]

/-- A solution `f` of (2) for `J` at `lam` and a solution `g` of the zero-diagonal equation at `0`:
`W_k(f, g) - W_{k-1}(f, g) = -(lam - b_k) f_k g_k`. -/
theorem W_succ_sub_of_solvesAt_zeroDiag {lam : ℝ} {f g : ℕ → ℝ} {k : ℕ}
    (hf : J.SolvesAt lam f (k + 1)) (hg : J.zeroDiag.SolvesAt 0 g (k + 1)) :
    J.W f g (k + 1) - J.W f g k = -(lam - J.b (k + 1)) * (f (k + 1) * g (k + 1)) := by
  rw [W_succ_sub, hf, act_eq_zeroDiag_add, hg]; ring

/-- The Green identity for two regular solutions:
`W_k(p(lam), p(lam')) = (lam' - lam) ∑_{j ≤ k} p_j(lam) p_j(lam')`. -/
theorem W_reg_reg (lam lam' : ℝ) (k : ℕ) :
    J.W (J.reg lam) (J.reg lam') k =
      (lam' - lam) * ∑ j ∈ range (k + 1), J.reg lam j * J.reg lam' j := by
  induction k with
  | zero => rw [W_zero, J.solvesAt_reg lam 0, J.solvesAt_reg lam' 0]; simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ← ih]
    linarith [J.W_succ_sub_of_solvesAt (J.solvesAt_reg lam (k + 1)) (J.solvesAt_reg lam' (k + 1))]

/-! ### The solutions at `λ = 0` -/

/-- The solution `P` of the zero-diagonal recurrence at `λ = 0` with `P_0 = 1`, `P_1 = 0`:
`P_{k+2} = -(a_{k+1} / a_{k+2}) P_k`. -/
noncomputable def P : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k + 2 => -(J.a (k + 1) / J.a (k + 2)) * P k

/-- The solution `R` of the zero-diagonal recurrence at `λ = 0` with `R_0 = 0`, `R_1 = 1 / a_1`:
`R_{k+2} = -(a_{k+1} / a_{k+2}) R_k`. -/
noncomputable def R : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / J.a 1
  | k + 2 => -(J.a (k + 1) / J.a (k + 2)) * R k

@[simp] lemma P_zero : J.P 0 = 1 := rfl

@[simp] lemma P_one : J.P 1 = 0 := rfl

lemma P_succ_succ (k : ℕ) : J.P (k + 2) = -(J.a (k + 1) / J.a (k + 2)) * J.P k := rfl

@[simp] lemma R_zero : J.R 0 = 0 := rfl

lemma R_one : J.R 1 = 1 / J.a 1 := rfl

lemma R_succ_succ (k : ℕ) : J.R (k + 2) = -(J.a (k + 1) / J.a (k + 2)) * J.R k := rfl

variable {J} in
/-- `P` depends on the links only. -/
lemma P_congr {J' : Jacobi} (h : J.a = J'.a) : J.P = J'.P := by
  funext k
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih _ => rw [P_succ_succ, P_succ_succ, ih, h]

variable {J} in
/-- `R` depends on the links only. -/
lemma R_congr {J' : Jacobi} (h : J.a = J'.a) : J.R = J'.R := by
  funext k
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rw [R_one, R_one, h]
  | more k ih _ => rw [R_succ_succ, R_succ_succ, ih, h]

/-- `P` solves the zero-diagonal recurrence at `λ = 0` at every site, the site `0` included. -/
theorem solvesAt_P (k : ℕ) : J.zeroDiag.SolvesAt 0 J.P k := by
  cases k with
  | zero => simp [solvesAt_zero_iff]
  | succ k =>
    have := J.a_succ_ne_zero (k + 1)
    rw [solvesAt_succ_iff, P_succ_succ, zeroDiag_a, zeroDiag_b]
    field_simp
    ring

/-- `R` solves the zero-diagonal recurrence at `λ = 0` at the sites `k ≥ 1`. At the site `0` it
does not, since `a_1 R_1 = 1`. -/
theorem solvesAt_R (k : ℕ) : J.zeroDiag.SolvesAt 0 J.R (k + 1) := by
  have := J.a_succ_ne_zero (k + 1)
  rw [solvesAt_succ_iff, R_succ_succ, zeroDiag_a, zeroDiag_b]
  field_simp
  ring

/-- **Equation (4).** `P` vanishes on the odd sites. -/
@[simp] theorem P_odd (m : ℕ) : J.P (2 * m + 1) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, P_succ_succ, ih, mul_zero]

/-- **Equation (4).** `R` vanishes on the even sites. -/
@[simp] theorem R_even (m : ℕ) : J.R (2 * m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by ring, R_succ_succ, ih, mul_zero]

/-- `P` and `R` live on alternate sites: `P_k R_k = 0`. -/
lemma P_mul_R (k : ℕ) : J.P k * J.R k = 0 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k <;> simp

/-- **Equation (4).** `P_{2m} = (-1)^m ∏_{i=1}^{m} a_{2i-1} / a_{2i}`. The product is taken over
`i = 0, …, m - 1`, so the factors read `a_{2i+1} / a_{2i+2}`. -/
theorem P_even (m : ℕ) :
    J.P (2 * m) = (-1) ^ m * ∏ i ∈ range m, J.a (2 * i + 1) / J.a (2 * i + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, P_succ_succ, ih, prod_range_succ, pow_succ]
    ring

/-- **Equation (4).** `R_{2m+1} = ((-1)^m / a_1) ∏_{i=1}^{m} a_{2i} / a_{2i+1}`. The product is
taken over `i = 0, …, m - 1`, so the factors read `a_{2i+2} / a_{2i+3}`. -/
theorem R_odd (m : ℕ) :
    J.R (2 * m + 1) = (-1) ^ m / J.a 1 * ∏ i ∈ range m, J.a (2 * i + 2) / J.a (2 * i + 3) := by
  induction m with
  | zero => simp [R_one]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, R_succ_succ, ih, prod_range_succ, pow_succ]
    ring

/-- The sign of `P` on the even sites: `(-1)^m P_{2m} > 0`. -/
theorem P_even_pos (m : ℕ) : 0 < (-1) ^ m * J.P (2 * m) := by
  rw [P_even, ← mul_assoc, ← mul_pow]
  simp only [mul_neg, mul_one, neg_neg, one_pow, one_mul]
  exact prod_pos fun i _ => div_pos (J.a_succ_pos _) (J.a_succ_pos _)

/-- The sign of `R` on the odd sites: `(-1)^m R_{2m+1} > 0`. -/
theorem R_odd_pos (m : ℕ) : 0 < (-1) ^ m * J.R (2 * m + 1) := by
  rw [R_odd, ← mul_assoc, mul_div_assoc', ← mul_pow]
  simp only [mul_neg, mul_one, neg_neg, one_pow]
  exact mul_pos (div_pos one_pos (J.a_succ_pos 0))
    (prod_pos fun i _ => div_pos (J.a_succ_pos _) (J.a_succ_pos _))

lemma P_even_ne_zero (m : ℕ) : J.P (2 * m) ≠ 0 :=
  right_ne_zero_of_mul (J.P_even_pos m).ne'

lemma R_odd_ne_zero (m : ℕ) : J.R (2 * m + 1) ≠ 0 :=
  right_ne_zero_of_mul (J.R_odd_pos m).ne'

/-- **After equation (4).** `a_{2m+1} P_{2m} R_{2m+1} = 1` for every `m`. -/
theorem a_mul_P_mul_R (m : ℕ) : J.a (2 * m + 1) * J.P (2 * m) * J.R (2 * m + 1) = 1 := by
  induction m with
  | zero => simp [R_one, J.a_succ_ne_zero 0]
  | succ m ih =>
    have h1 := J.a_succ_ne_zero (2 * m + 1)
    have h2 := J.a_succ_ne_zero (2 * m + 2)
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, show 2 * (m + 1) = 2 * m + 2 by ring,
      P_succ_succ, R_succ_succ, ← ih]
    field_simp

/-- **After equation (4).** `W_k(P, R) = 1` for every `k`. -/
theorem W_P_R (k : ℕ) : J.W J.P J.R k = 1 := by
  rw [← zeroDiag_W, J.zeroDiag.W_eq_W_zero (fun k => J.solvesAt_P (k + 1)) J.solvesAt_R k]
  simp [W, R_one, J.a_succ_ne_zero 0]

/-- Every solution of the zero-diagonal recurrence at `λ = 0` on the sites `k ≥ 1` is a
combination of `P` and `R`: `u = u_0 P + a_1 u_1 R`. -/
theorem eq_P_R_of_solvesAt {u : ℕ → ℝ} (hu : ∀ k, J.zeroDiag.SolvesAt 0 u (k + 1)) :
    u = fun k => u 0 * J.P k + J.a 1 * u 1 * J.R k := by
  refine J.zeroDiag.eq_of_solvesAt hu (fun k =>
    ((J.solvesAt_P (k + 1)).const_mul _).add ((J.solvesAt_R k).const_mul _)) (by simp) ?_
  have := J.a_succ_ne_zero 0
  simp only [P_one, R_one]
  field_simp
  ring

/-- The second difference `ε_m = (1/2) (log a_{2m+3} - 2 log a_{2m+2} + log a_{2m+1})` of `log a`,
centred on the even link `a_{2m+2}`. -/
noncomputable def eps (m : ℕ) : ℝ :=
  (1 / 2) * (log (J.a (2 * m + 3)) - 2 * log (J.a (2 * m + 2)) + log (J.a (2 * m + 1)))

/-- **Equation (8)**, second equality: `a_{2m+3} a_{2m+1} / a_{2m+2}^2 = e^{2 ε_m}`. -/
theorem exp_two_mul_eps (m : ℕ) :
    exp (2 * J.eps m) = J.a (2 * m + 3) * J.a (2 * m + 1) / J.a (2 * m + 2) ^ 2 := by
  have h1 := J.a_succ_pos (2 * m)
  have h2 := J.a_succ_pos (2 * m + 1)
  have h3 := J.a_succ_pos (2 * m + 2)
  rw [← exp_log (show 0 < J.a (2 * m + 3) * J.a (2 * m + 1) / J.a (2 * m + 2) ^ 2 by positivity),
    log_div (by positivity) (by positivity), log_mul h3.ne' h1.ne', log_pow, eps]
  congr 1
  push_cast
  ring

/-- **Equation (8).** `A_{m+1} P_{2m+2}^2 / (A_m P_{2m}^2) = e^{2 ε_m}` with `A_m = a_{2m+1}`,
written without the division: `a_{2m+3} P_{2m+2}^2 = e^{2 ε_m} a_{2m+1} P_{2m}^2`. -/
theorem a_mul_P_sq_succ (m : ℕ) :
    J.a (2 * m + 3) * J.P (2 * m + 2) ^ 2 =
      exp (2 * J.eps m) * (J.a (2 * m + 1) * J.P (2 * m) ^ 2) := by
  have h1 := J.a_succ_ne_zero (2 * m + 1)
  rw [exp_two_mul_eps, P_succ_succ]
  field_simp

/-- The normalised solution `P̃ = P / √ϖ` for a constant `ϖ > 0`. In Proposition 2.1 the
constant is `ϖ = lim A_m P_{2m}^2 N_m^{2κ'}`; here it is a parameter. -/
noncomputable def Pt (ϖ : ℝ) (k : ℕ) : ℝ := J.P k / √ϖ

/-- The normalised solution `R̃ = R √ϖ` for a constant `ϖ > 0`. -/
noncomputable def Rt (ϖ : ℝ) (k : ℕ) : ℝ := J.R k * √ϖ

@[simp] lemma Pt_odd (ϖ : ℝ) (m : ℕ) : J.Pt ϖ (2 * m + 1) = 0 := by simp [Pt]

@[simp] lemma Rt_even (ϖ : ℝ) (m : ℕ) : J.Rt ϖ (2 * m) = 0 := by simp [Rt]

lemma Pt_sq {ϖ : ℝ} (hϖ : 0 ≤ ϖ) (k : ℕ) : J.Pt ϖ k ^ 2 = J.P k ^ 2 / ϖ := by
  rw [Pt, div_pow, sq_sqrt hϖ]

lemma Rt_sq {ϖ : ℝ} (hϖ : 0 ≤ ϖ) (k : ℕ) : J.Rt ϖ k ^ 2 = J.R k ^ 2 * ϖ := by
  rw [Rt, mul_pow, sq_sqrt hϖ]

/-- `P̃` solves the zero-diagonal recurrence at `λ = 0` at every site. -/
theorem solvesAt_Pt (ϖ : ℝ) (k : ℕ) : J.zeroDiag.SolvesAt 0 (J.Pt ϖ) k := by
  rw [show J.Pt ϖ = fun j => (√ϖ)⁻¹ * J.P j from funext fun j => div_eq_inv_mul _ _]
  exact (J.solvesAt_P k).const_mul _

/-- `R̃` solves the zero-diagonal recurrence at `λ = 0` at the sites `k ≥ 1`. -/
theorem solvesAt_Rt (ϖ : ℝ) (k : ℕ) : J.zeroDiag.SolvesAt 0 (J.Rt ϖ) (k + 1) := by
  rw [show J.Rt ϖ = fun j => √ϖ * J.R j from funext fun j => mul_comm _ _]
  exact (J.solvesAt_R k).const_mul _

/-- **Proposition 2.1(c), the Wronskian.** `W_k(P̃, R̃) = 1`: the rescaling does not change the
Wronskian. -/
theorem W_Pt_Rt {ϖ : ℝ} (hϖ : 0 < ϖ) (k : ℕ) : J.W (J.Pt ϖ) (J.Rt ϖ) k = 1 := by
  have h := J.W_P_R k
  have hs : √ϖ ≠ 0 := (sqrt_pos.2 hϖ).ne'
  simp only [W, Pt, Rt] at h ⊢
  rw [← h]
  field_simp

/-! ### The limit-circle condition and the hypotheses on the links -/

/-- The limit-circle case for `J`, as a condition on the explicit matrix: every solution of (2)
at `λ = 0` on the sites `k ≥ 1` is square-summable. By Weyl's alternative, which the paper cites,
this is equivalent to `J_min` not being self-adjoint. That equivalence is a statement on operators
and is not formalized. -/
def IsLimitCircle : Prop :=
  ∀ u : ℕ → ℝ, (∀ k, J.SolvesAt 0 u (k + 1)) → Summable fun k => u k ^ 2

/-- The limit-circle case for the zero-diagonal matrix `J_0`, as a condition on the explicit
matrix: the two solutions `P`, `R` at `λ = 0` are square-summable. This says that every solution
of `J_0` at `λ = 0` is square-summable (`isLimitCircle₀_iff`). The reading as a statement on
operators, through Weyl's alternative, is not formalized. -/
def IsLimitCircle₀ : Prop := Summable (fun k => J.P k ^ 2) ∧ Summable (fun k => J.R k ^ 2)

/-- `P` and `R` are square-summable exactly when every solution of the zero-diagonal recurrence at
`λ = 0` on the sites `k ≥ 1` is square-summable. -/
theorem isLimitCircle₀_iff : J.IsLimitCircle₀ ↔ J.zeroDiag.IsLimitCircle := by
  refine ⟨fun ⟨hP, hR⟩ u hu => ?_, fun h => ⟨h _ fun k => J.solvesAt_P (k + 1), h _ J.solvesAt_R⟩⟩
  refine ((hP.mul_left (u 0 ^ 2)).add (hR.mul_left ((J.a 1 * u 1) ^ 2))).congr fun k => ?_
  rw [congrFun (J.eq_P_R_of_solvesAt hu) k]
  linear_combination (-2 * u 0 * (J.a 1 * u 1)) * J.P_mul_R k

/-- The links of Proposition 2.1: `a_n = c n^α (1 + κ' (-1)^n / n + r_n)` for all large `n`.
Finitely many links are arbitrary positive numbers. -/
def Dimerised (c α κ' : ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, J.a n = c * (n : ℝ) ^ α * (1 + κ' * (-1) ^ n / n + r n)

/-- Hypothesis 2.3 (small diagonal) for the exponent `β`: `|b_n| ≤ C_b (1 + n)^β` for all `n`.
The paper asks for `β < α - 1 - 2|κ'|` in addition; that inequality is a separate hypothesis of
the statements that use this one. -/
def SmallDiagonal (β : ℝ) : Prop := ∃ C, ∀ n : ℕ, |J.b n| ≤ C * (1 + (n : ℝ)) ^ β

variable {J} in
/-- **Proposition 2.1, "this class contains Hypothesis 2.1".** Links of the form
`a_n = c n^α (1 + (κ + κ' (-1)^n) / n + e_n)` for large `n` are of the form of Proposition 2.1
with `r_n = κ / n + e_n`. -/
theorem dimerised_of_hypD {c α κ κ' : ℝ} {e : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, J.a n = c * (n : ℝ) ^ α * (1 + (κ + κ' * (-1) ^ n) / n + e n)) :
    J.Dimerised c α κ' fun n => κ / n + e n := by
  filter_upwards [h] with n hn
  rw [hn]
  ring

end Jacobi

export Jacobi (SolvesAt reg W Dimerised)

/-- Hypothesis 2.2 (slowly varying perturbation), the part on `r`: `0 < δ ≤ 1`, `r_n → 0`, and
`|r_{n+1} - r_n| ≤ C n^{-1-δ}` for all large `n`. The form of the links, `α > 1` and `c > 0` are
separate hypotheses of the statements that use this one. -/
structure SlowlyVarying (r : ℕ → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  le_one : δ ≤ 1
  tendsto : Tendsto r atTop (𝓝 0)
  diff : ∃ C, ∀ᶠ n : ℕ in atTop, |r (n + 1) - r n| ≤ C * (n : ℝ) ^ (-1 - δ)

/-- **Proposition 2.1, "this class contains Hypothesis 2.1".** If `|e_n| ≤ C n^{-1-δ}` for large
`n`, with `0 < δ ≤ 1`, then `r_n = κ / n + e_n` satisfies Hypothesis 2.2. -/
theorem slowlyVarying_of_bound {κ δ : ℝ} {e : ℕ → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : ∃ C, ∀ᶠ n : ℕ in atTop, |e n| ≤ C * (n : ℝ) ^ (-1 - δ)) :
    SlowlyVarying (fun n => κ / n + e n) δ := by
  obtain ⟨C, hC⟩ := he
  refine ⟨hδ, hδ1, ?_, |κ| + 2 * |C|, ?_⟩
  · have h := ((tendsto_rpow_neg_atTop (y := 1 + δ) (by linarith)).comp
      tendsto_natCast_atTop_atTop).const_mul C
    rw [mul_zero, neg_add'] at h
    simpa using (tendsto_const_div_atTop_nhds_zero_nat κ).add (squeeze_zero_norm' hC h)
  · filter_upwards [hC, (tendsto_add_atTop_nat 1).eventually hC, eventually_ge_atTop 1]
      with n hn hn1 hn0
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hpos : (0 : ℝ) < n := by linarith
    have hp := rpow_nonneg hpos.le (-1 - δ)
    have hq : ((n + 1 : ℕ) : ℝ) ^ (-1 - δ) ≤ (n : ℝ) ^ (-1 - δ) :=
      rpow_le_rpow_of_nonpos hpos (by push_cast; linarith) (by linarith)
    have hq0 := rpow_nonneg (Nat.cast_nonneg (n + 1)) (-1 - δ)
    have hκ : |κ / ((n + 1 : ℕ) : ℝ) - κ / n| ≤ |κ| * (n : ℝ) ^ (-1 - δ) := by
      have h1 : κ / ((n + 1 : ℕ) : ℝ) - κ / n = κ * -((n : ℝ) * (n + 1))⁻¹ := by
        push_cast
        field_simp
        ring
      rw [h1, abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < ((n : ℝ) * (n + 1))⁻¹ by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)
      calc ((n : ℝ) * (n + 1))⁻¹ ≤ ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
            rw [rpow_two]
            gcongr
            nlinarith
        _ = (n : ℝ) ^ (-2 : ℝ) := (rpow_neg hpos.le _).symm
        _ ≤ (n : ℝ) ^ (-1 - δ) := rpow_le_rpow_of_exponent_le hn' (by linarith)
    have h3 := abs_add_three (κ / ((n + 1 : ℕ) : ℝ) - κ / n) (e (n + 1)) (-e n)
    rw [abs_neg] at h3
    have h4 : κ / ((n + 1 : ℕ) : ℝ) + e (n + 1) - (κ / n + e n) =
        κ / ((n + 1 : ℕ) : ℝ) - κ / n + e (n + 1) + -e n := by ring
    rw [h4]
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self C)) hq0, mul_nonneg (abs_nonneg C)
      (sub_nonneg.2 hq), mul_nonneg (sub_nonneg.2 (le_abs_self C)) hp]

/-- The hypotheses can be satisfied: for `c > 0`, any `α`, `κ'`, any `r` with `r_n → 0` and any
diagonal `b` there are Jacobi data with this diagonal and with the links
`a_n = c n^α (1 + κ' (-1)^n / n + r_n)` for all large `n`. -/
theorem exists_dimerised {c : ℝ} (hc : 0 < c) (α κ' : ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (b : ℕ → ℝ) :
    ∃ J : Jacobi, J.b = b ∧ J.Dimerised c α κ' r := by
  set f : ℕ → ℝ := fun n => c * (n : ℝ) ^ α * (1 + κ' * (-1) ^ n / n + r n)
  have h1 : Tendsto (fun n : ℕ => κ' * (-1) ^ n / (n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by simp) (tendsto_const_div_atTop_nhds_zero_nat |κ'|)
  have h2 : Tendsto (fun n : ℕ => 1 + κ' * (-1) ^ n / (n : ℝ) + r n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add h1).add hr
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < f n := by
    filter_upwards [h2.eventually (lt_mem_nhds one_pos), eventually_ge_atTop 1] with n hn hn1
    exact mul_pos (mul_pos hc (rpow_pos_of_pos (by exact_mod_cast hn1) _)) hn
  refine ⟨⟨fun n => if n = 0 then 0 else if 0 < f n then f n else 1, b, by simp, fun k hk => ?_⟩,
    rfl, ?_⟩
  · rw [ite_eq_right (by omega)]
    split_ifs with h
    exacts [h, one_pos]
  · filter_upwards [hpos, eventually_ge_atTop 1] with n hn hn1
    rw [ite_eq_right (by omega), ite_eq_left hn]

/-! ### Shears and the canonical increment of an angle -/

open Matrix

/-- The lower shear `L(γ) = (1 0; γ 1)`. -/
def shearL (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; γ, 1]

/-- The upper shear `U(γ) = (1 -γ; 0 1)`. -/
def shearU (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, -γ; 0, 1]

@[simp] lemma det_shearL (γ : ℝ) : (shearL γ).det = 1 := by simp [shearL, det_fin_two_of]

@[simp] lemma det_shearU (γ : ℝ) : (shearU γ).det = 1 := by simp [shearU, det_fin_two_of]

/-- The canonical increment `δ_S(ϑ) = atan2(det[v, S v], ⟨v, S v⟩)` with `v = (cos ϑ, sin ϑ)`:
the angle in `(-π, π]` from `v` to `S v`. Here `atan2(y, x)` is the argument of `x + i y`, and
`S v = (S₀₀ cos ϑ + S₀₁ sin ϑ, S₁₀ cos ϑ + S₁₁ sin ϑ)`. -/
noncomputable def incr (S : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  Complex.arg
    ⟨cos θ * (S 0 0 * cos θ + S 0 1 * sin θ) + sin θ * (S 1 0 * cos θ + S 1 1 * sin θ),
      cos θ * (S 1 0 * cos θ + S 1 1 * sin θ) - sin θ * (S 0 0 * cos θ + S 0 1 * sin θ)⟩

private lemma lift_aux (x y θ : ℝ) :
    x = √(x ^ 2 + y ^ 2) *
        cos (θ + Complex.arg ⟨cos θ * x + sin θ * y, cos θ * y - sin θ * x⟩) ∧
      y = √(x ^ 2 + y ^ 2) *
        sin (θ + Complex.arg ⟨cos θ * x + sin θ * y, cos θ * y - sin θ * x⟩) := by
  set z : ℂ := ⟨cos θ * x + sin θ * y, cos θ * y - sin θ * x⟩
  have hcs := cos_sq_add_sin_sq θ
  have hn : ‖z‖ = √(x ^ 2 + y ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    change (cos θ * x + sin θ * y) ^ 2 + (cos θ * y - sin θ * x) ^ 2 = _
    linear_combination (x ^ 2 + y ^ 2) * hcs
  have hc : ‖z‖ * cos (Complex.arg z) = cos θ * x + sin θ * y := by
    have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
    rwa [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
  have hs : ‖z‖ * sin (Complex.arg z) = cos θ * y - sin θ * x := by
    have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
    rwa [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h
  rw [← hn, cos_add, sin_add]
  constructor
  · linear_combination (-cos θ) * hc + sin θ * hs - x * hcs
  · linear_combination (-sin θ) * hc - cos θ * hs - y * hcs

/-- The increment is the change of the angle: `S` maps the unit vector with angle `ϑ` to a
nonnegative multiple of the unit vector with angle `ϑ + δ_S(ϑ)`. The factor is the length of
the image. -/
theorem mulVec_cos_sin (S : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    S *ᵥ ![cos θ, sin θ] =
      √((S *ᵥ ![cos θ, sin θ]) 0 ^ 2 + (S *ᵥ ![cos θ, sin θ]) 1 ^ 2) •
        ![cos (θ + incr S θ), sin (θ + incr S θ)] := by
  have h := lift_aux (S 0 0 * cos θ + S 0 1 * sin θ) (S 1 0 * cos θ + S 1 1 * sin θ) θ
  have h0 : (S *ᵥ ![cos θ, sin θ]) 0 = S 0 0 * cos θ + S 0 1 * sin θ := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (S *ᵥ ![cos θ, sin θ]) 1 = S 1 0 * cos θ + S 1 1 * sin θ := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  funext i
  fin_cases i
  · simpa [h0, h1, incr] using h.1
  · simpa [h0, h1, incr] using h.2

/-- For a lower shear, `⟨v, L(γ) v⟩ = 1 + γ cos ϑ sin ϑ` and `det[v, L(γ) v] = γ cos² ϑ`. -/
lemma incr_shearL (γ θ : ℝ) :
    incr (shearL γ) θ = Complex.arg ⟨1 + γ * cos θ * sin θ, γ * cos θ ^ 2⟩ := by
  simp only [incr, shearL, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  congr 2
  · linear_combination cos_sq_add_sin_sq θ
  · ring

/-- For an upper shear, `⟨v, U(γ) v⟩ = 1 - γ cos ϑ sin ϑ` and `det[v, U(γ) v] = γ sin² ϑ`. -/
lemma incr_shearU (γ θ : ℝ) :
    incr (shearU γ) θ = Complex.arg ⟨1 - γ * cos θ * sin θ, γ * sin θ ^ 2⟩ := by
  simp only [incr, shearU, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  congr 2
  · linear_combination cos_sq_add_sin_sq θ
  · ring

/-- If `det[v, S v] = 0` for a shear `S`, then `S v = v`: the point `⟨v, S v⟩ + i det[v, S v]`
is not on the closed negative real axis. -/
private lemma slit (γ x y : ℝ) : (⟨1 + γ * x * y, γ * x ^ 2⟩ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : γ * x ^ 2 = 0
  · have h' : γ * x = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · rw [h, zero_mul]
      · rw [(pow_eq_zero_iff two_ne_zero).1 h, mul_zero]
    exact Or.inl (by simp [h'])
  · exact Or.inr h

private lemma slitL (γ θ : ℝ) :
    (⟨1 + γ * cos θ * sin θ, γ * cos θ ^ 2⟩ : ℂ) ∈ Complex.slitPlane :=
  slit γ (cos θ) (sin θ)

private lemma slitU (γ θ : ℝ) :
    (⟨1 - γ * cos θ * sin θ, γ * sin θ ^ 2⟩ : ℂ) ∈ Complex.slitPlane := by
  have h := slit γ (sin θ) (-cos θ)
  rwa [show 1 + γ * sin θ * -cos θ = 1 - γ * cos θ * sin θ by ring] at h

private lemma arg_lt_pi {z : ℂ} (hz : z ∈ Complex.slitPlane) : Complex.arg z < π :=
  Complex.arg_lt_pi_iff.2 ((Complex.mem_slitPlane_iff.1 hz).imp_left le_of_lt)

private lemma arg_pos_iff {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < Complex.arg z ↔ 0 < z.im := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, Complex.arg_nonneg_iff, ne_comm, Ne,
    Complex.arg_eq_zero_iff, ne_comm]
  refine and_congr_right fun _ => not_congr ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact ((Complex.mem_slitPlane_iff.1 hz).resolve_right (not_not.2 h)).le

private lemma continuous_arg_mk {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p, (⟨f p, g p⟩ : ℂ) ∈ Complex.slitPlane) :
    Continuous fun p => Complex.arg ⟨f p, g p⟩ := by
  have hc : Continuous fun p => (⟨f p, g p⟩ : ℂ) := by
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  exact continuous_iff_continuousAt.2 fun p => ContinuousAt.comp
    (f := fun p => (⟨f p, g p⟩ : ℂ)) (Complex.continuousAt_arg (h p)) hc.continuousAt

/-- The increment of a lower shear lies in `(-π, π)`. -/
theorem incr_shearL_mem_Ioo (γ θ : ℝ) : incr (shearL γ) θ ∈ Set.Ioo (-π) π := by
  rw [incr_shearL]
  exact ⟨Complex.neg_pi_lt_arg _, arg_lt_pi (slitL γ θ)⟩

/-- The increment of an upper shear lies in `(-π, π)`. -/
theorem incr_shearU_mem_Ioo (γ θ : ℝ) : incr (shearU γ) θ ∈ Set.Ioo (-π) π := by
  rw [incr_shearU]
  exact ⟨Complex.neg_pi_lt_arg _, arg_lt_pi (slitU γ θ)⟩

/-- The increment of a lower shear has the sign of `det[v, L(γ) v] = γ cos² ϑ`. -/
theorem incr_shearL_pos_iff (γ θ : ℝ) : 0 < incr (shearL γ) θ ↔ 0 < γ * cos θ ^ 2 := by
  rw [incr_shearL, arg_pos_iff (slitL γ θ)]

/-- The negative case of `incr_shearL_pos_iff`. -/
theorem incr_shearL_neg_iff (γ θ : ℝ) : incr (shearL γ) θ < 0 ↔ γ * cos θ ^ 2 < 0 := by
  rw [incr_shearL, Complex.arg_neg_iff]

/-- The increment of an upper shear has the sign of `det[v, U(γ) v] = γ sin² ϑ`. -/
theorem incr_shearU_pos_iff (γ θ : ℝ) : 0 < incr (shearU γ) θ ↔ 0 < γ * sin θ ^ 2 := by
  rw [incr_shearU, arg_pos_iff (slitU γ θ)]

/-- The negative case of `incr_shearU_pos_iff`. -/
theorem incr_shearU_neg_iff (γ θ : ℝ) : incr (shearU γ) θ < 0 ↔ γ * sin θ ^ 2 < 0 := by
  rw [incr_shearU, Complex.arg_neg_iff]

/-- The increment of a lower shear depends continuously on `(γ, ϑ)`. -/
theorem continuous_incr_shearL : Continuous fun p : ℝ × ℝ => incr (shearL p.1) p.2 := by
  simp_rw [incr_shearL]
  exact continuous_arg_mk (by fun_prop) (by fun_prop) fun p => slitL p.1 p.2

/-- The increment of an upper shear depends continuously on `(γ, ϑ)`. -/
theorem continuous_incr_shearU : Continuous fun p : ℝ × ℝ => incr (shearU p.1) p.2 := by
  simp_rw [incr_shearU]
  exact continuous_arg_mk (by fun_prop) (by fun_prop) fun p => slitU p.1 p.2

/-! ### The shear factorisation and the phase -/

namespace Jacobi

variable (J : Jacobi)

/-- The shear weights (9): `γ_k(λ) = (λ - b_k) P̃_k^2` for even `k` and `(λ - b_k) R̃_k^2` for
odd `k`, with the normalisation constant `ϖ` of `P̃`, `R̃` as a parameter. -/
noncomputable def gam (ϖ lam : ℝ) (k : ℕ) : ℝ :=
  if Even k then (lam - J.b k) * J.Pt ϖ k ^ 2 else (lam - J.b k) * J.Rt ϖ k ^ 2

lemma gam_even (ϖ lam : ℝ) (m : ℕ) :
    J.gam ϖ lam (2 * m) = (lam - J.b (2 * m)) * J.Pt ϖ (2 * m) ^ 2 := by simp [gam]

lemma gam_odd (ϖ lam : ℝ) (m : ℕ) :
    J.gam ϖ lam (2 * m + 1) = (lam - J.b (2 * m + 1)) * J.Rt ϖ (2 * m + 1) ^ 2 := by simp [gam]

/-- Since `P̃` and `R̃` live on alternate sites, `γ_k = (λ - b_k) (P̃_k^2 + R̃_k^2)` for every
`k`. -/
lemma gam_eq (ϖ lam : ℝ) (k : ℕ) :
    J.gam ϖ lam k = (lam - J.b k) * (J.Pt ϖ k ^ 2 + J.Rt ϖ k ^ 2) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · simp [gam_even]
  · simp [gam_odd]

/-- The shear of the site `k`: `L(γ_k)` for even `k` and `U(γ_k)` for odd `k`. -/
noncomputable def shear (ϖ lam : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if Even k then shearL (J.gam ϖ lam k) else shearU (J.gam ϖ lam k)

lemma shear_even (ϖ lam : ℝ) (m : ℕ) :
    J.shear ϖ lam (2 * m) = shearL (J.gam ϖ lam (2 * m)) := by simp [shear]

lemma shear_odd (ϖ lam : ℝ) (m : ℕ) :
    J.shear ϖ lam (2 * m + 1) = shearU (J.gam ϖ lam (2 * m + 1)) := by simp [shear]

@[simp] lemma det_shear (ϖ lam : ℝ) (k : ℕ) : (J.shear ϖ lam k).det = 1 := by
  unfold shear
  split_ifs <;> simp

/-- The vectors `v_k`: `v_{-1} = (1, 0)` and `v_k = L(γ_k) v_{k-1}` for even `k`,
`v_k = U(γ_k) v_{k-1}` for odd `k`. The index is the paper's, so `J.vec ϖ lam 0` is `v_0`. -/
noncomputable def vec (ϖ lam : ℝ) : ℕ → Fin 2 → ℝ
  | 0 => J.shear ϖ lam 0 *ᵥ ![1, 0]
  | k + 1 => J.shear ϖ lam (k + 1) *ᵥ vec ϖ lam k

lemma vec_zero (ϖ lam : ℝ) : J.vec ϖ lam 0 = J.shear ϖ lam 0 *ᵥ ![1, 0] := rfl

lemma vec_succ (ϖ lam : ℝ) (k : ℕ) :
    J.vec ϖ lam (k + 1) = J.shear ϖ lam (k + 1) *ᵥ J.vec ϖ lam k :=
  rfl

/-- The partial phase `ψ_k(λ)`: the sum of the first `k + 1` canonical increments along
`v_{-1}, v_0, …, v_k`, starting from the angle `0`. So `ψ_{-1} = 0` and
`ψ_k = ψ_{k-1} + δ_S(ψ_{k-1})` with `S` the shear of the site `k`. The index is the paper's. -/
noncomputable def psiPartial (ϖ lam : ℝ) : ℕ → ℝ
  | 0 => incr (J.shear ϖ lam 0) 0
  | k + 1 => psiPartial ϖ lam k + incr (J.shear ϖ lam (k + 1)) (psiPartial ϖ lam k)

lemma psiPartial_zero (ϖ lam : ℝ) : J.psiPartial ϖ lam 0 = incr (J.shear ϖ lam 0) 0 := rfl

lemma psiPartial_succ (ϖ lam : ℝ) (k : ℕ) :
    J.psiPartial ϖ lam (k + 1) =
      J.psiPartial ϖ lam k + incr (J.shear ϖ lam (k + 1)) (J.psiPartial ϖ lam k) :=
  rfl

/-- The phase at infinity `ψ(λ) = lim_k ψ_k(λ)`, on the level of the explicit matrix: a limit of
lifted angles of products of shears. The limit exists under the hypotheses of Theorem 2.2; where
it does not exist the value is arbitrary. -/
noncomputable def psi (ϖ lam : ℝ) : ℝ := limUnder atTop (J.psiPartial ϖ lam)

/-- The vectors `v_k` are not zero, because the shears have determinant one. -/
theorem vec_ne_zero (ϖ lam : ℝ) (k : ℕ) : J.vec ϖ lam k ≠ 0 := by
  induction k with
  | zero => exact fun h => by simpa using congrFun (eq_zero_of_mulVec_eq_zero (by simp) h) 0
  | succ k ih => exact fun h => ih (eq_zero_of_mulVec_eq_zero (by simp) h)

/-- The partial phase `ψ_k` is a lift of the angle of `v_k`:
`v_k = |v_k| (cos ψ_k, sin ψ_k)`. -/
theorem vec_eq_smul (ϖ lam : ℝ) (k : ℕ) :
    J.vec ϖ lam k = √(J.vec ϖ lam k 0 ^ 2 + J.vec ϖ lam k 1 ^ 2) •
      ![cos (J.psiPartial ϖ lam k), sin (J.psiPartial ϖ lam k)] := by
  have key : ∃ ρ : ℝ, 0 ≤ ρ ∧
      J.vec ϖ lam k = ρ • ![cos (J.psiPartial ϖ lam k), sin (J.psiPartial ϖ lam k)] := by
    induction k with
    | zero =>
      have h := mulVec_cos_sin (J.shear ϖ lam 0) 0
      rw [cos_zero, sin_zero, zero_add] at h
      exact ⟨_, sqrt_nonneg _, h⟩
    | succ k ih =>
      obtain ⟨ρ, hρ, h⟩ := ih
      have h' : J.vec ϖ lam (k + 1) = ρ • (J.shear ϖ lam (k + 1) *ᵥ
          ![cos (J.psiPartial ϖ lam k), sin (J.psiPartial ϖ lam k)]) := by
        rw [vec_succ, h, mulVec_smul]
      rw [mulVec_cos_sin, smul_smul] at h'
      exact ⟨_, mul_nonneg hρ (sqrt_nonneg _), h'⟩
  obtain ⟨ρ, hρ, h⟩ := key
  have h0 : J.vec ϖ lam k 0 = ρ * cos (J.psiPartial ϖ lam k) := by rw [h]; simp
  have h1 : J.vec ϖ lam k 1 = ρ * sin (J.psiPartial ϖ lam k) := by rw [h]; simp
  have h2 : J.vec ϖ lam k 0 ^ 2 + J.vec ϖ lam k 1 ^ 2 = ρ ^ 2 := by
    rw [h0, h1]
    linear_combination ρ ^ 2 * cos_sq_add_sin_sq (J.psiPartial ϖ lam k)
  rw [h2, sqrt_sq hρ]
  exact h

end Jacobi

export Jacobi (psiPartial psi)

end LimitCircle
