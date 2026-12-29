/-
For the root count behind Lemma 11.1 of "Eiconal Algebras in Dimension Twenty-Six": an inequality
for the fourth moments of a finite family of vectors.

For vectors `x_a` in a Euclidean space of dimension `r`, let `T` be the sum of the fourth tensor
powers of the `x_a` and `S` the symmetrization of three times the square of the metric tensor. Then
`0 ≤ |T - t S|²` for every real `t`, and the three terms of the square are `∑ ⟪x_a, x_b⟫⁴`,
`-6 t ∑ |x_a|⁴` and `t² (3 r² + 6 r)`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination

namespace F4Rigidity

open Finset

variable {ι : Type*} [Fintype ι] {r : ℕ} (x : ι → Fin r → ℝ)

/-- The entries of the metric tensor. -/
private def dl (i j : Fin r) : ℝ := if i = j then 1 else 0

/-- The scalar product of two coordinate vectors. -/
private def ip (a b : Fin r → ℝ) : ℝ := ∑ i, a i * b i

/-- The entries of the sum of the fourth tensor powers. -/
private def T4 (i j k l : Fin r) : ℝ := ∑ a, x a i * x a j * x a k * x a l

/-- The entries of the symmetrized square of the metric tensor. -/
private def S4 (i j k l : Fin r) : ℝ := dl i j * dl k l + dl i k * dl j l + dl i l * dl j k

private lemma four (f : Fin r → ℝ) :
    (∑ i, f i) ^ 4 = ∑ i, ∑ j, ∑ k, ∑ l, f i * f j * f k * f l := by
  simp only [pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => by ring

private lemma out {α : Type*} [Fintype α] (F : α → Fin r → Fin r → Fin r → Fin r → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, F a i j k l = ∑ a, ∑ i, ∑ j, ∑ k, ∑ l, F a i j k l := by
  simp_rw [sum_comm (γ := α)]

private lemma sum_T4_T4 :
    ∑ i, ∑ j, ∑ k, ∑ l, T4 x i j k l * T4 x i j k l = ∑ a, ∑ b, ip (x a) (x b) ^ 4 := by
  simp only [ip, four, T4, sum_mul_sum]
  rw [out]
  refine sum_congr rfl fun a _ => ?_
  rw [out]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

private lemma sum_T4_S4 :
    ∑ i, ∑ j, ∑ k, ∑ l, T4 x i j k l * S4 i j k l = 3 * ∑ a, ip (x a) (x a) ^ 2 := by
  simp only [T4, sum_mul, mul_sum]
  rw [out]
  refine sum_congr rfl fun a _ => ?_
  have h : ip (x a) (x a) ^ 2 = ∑ i, ∑ k, x a i * x a i * (x a k * x a k) := by
    rw [ip, pow_two, sum_mul_sum]
  simp only [S4, dl, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, ite_true, sum_ite_irrel, sum_const_zero]
  rw [h]
  have e : (3 : ℝ) * ∑ i, ∑ k, x a i * x a i * (x a k * x a k) =
      ∑ i, ∑ k, x a i * x a i * (x a k * x a k) + ∑ i, ∑ k, x a i * x a i * (x a k * x a k)
        + ∑ i, ∑ k, x a i * x a i * (x a k * x a k) := by ring
  rw [e]
  refine congr_arg₂ _ (congr_arg₂ _ ?_ ?_) ?_ <;>
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

private lemma sum_S4_S4 :
    ∑ i : Fin r, ∑ j, ∑ k, ∑ l, S4 i j k l * S4 i j k l = 3 * r ^ 2 + 6 * r := by
  simp only [S4, dl, mul_add, add_mul, sum_add_distrib]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite]
  ring

private theorem fourth_moment_aux (t : ℝ) : 0 ≤ (∑ a, ∑ b, ip (x a) (x b) ^ 4)
    - 2 * t * (3 * ∑ a, ip (x a) (x a) ^ 2) + t ^ 2 * (3 * r ^ 2 + 6 * r) := by
  rw [← sum_T4_T4, ← sum_T4_S4 x, ← sum_S4_S4]
  have : (0:ℝ) ≤ ∑ i, ∑ j, ∑ k, ∑ l, (T4 x i j k l - t * S4 i j k l) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ =>
      sq_nonneg _
  convert this using 1
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => by ring

open scoped RealInnerProductSpace in
/-- For finitely many vectors `x_a` in a Euclidean space of dimension `r` and every real `t`,
`0 ≤ ∑ ⟪x_a, x_b⟫⁴ - 6 t ∑ |x_a|⁴ + t² (3 r² + 6 r)`. -/
theorem fourth_moment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x : ι → E) (t : ℝ) :
    0 ≤ (∑ a, ∑ b, ⟪x a, x b⟫ ^ 4) - 6 * t * ∑ a, ⟪x a, x a⟫ ^ 2 +
      t ^ 2 * (3 * (Module.finrank ℝ E : ℝ) ^ 2 + 6 * Module.finrank ℝ E) := by
  have h : ∀ a b, ⟪x a, x b⟫ = ip (fun i => ⟪x a, stdOrthonormalBasis ℝ E i⟫)
      (fun i => ⟪x b, stdOrthonormalBasis ℝ E i⟫) := fun a b => by
    rw [← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner (x a) (x b), ip]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm (x b)]
  have := fourth_moment_aux (fun a i => ⟪x a, stdOrthonormalBasis ℝ E i⟫) t
  simp only [← h] at this
  linarith

end F4Rigidity
