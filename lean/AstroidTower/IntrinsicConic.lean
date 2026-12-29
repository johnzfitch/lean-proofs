/-
"The Astroid Tower", Theorem 6.2 (Cesàro trichotomy), the shape of the intrinsic curve
`ρ² = as² + bs + c` in the `(ρ, s)`-plane.

For `a < 0` and `b² > 4ac` the intrinsic curve is an ellipse. The condition is needed: for
`b² = 4ac` the equation has one real solution and for `b² < 4ac` none. For `a > 0` it is a
hyperbola, or a pair of lines if `b² = 4ac`.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace AstroidTower

open Set

lemma complete_square {a : ℝ} (ha : a ≠ 0) (b c s : ℝ) :
    a * s ^ 2 + b * s + c = a * (s + b / (2 * a)) ^ 2 + (c - b ^ 2 / (4 * a)) := by
  field_simp; ring

/-- **Theorem 6.2**, `a < 0`: with `b² > 4ac` the intrinsic curve `ρ² = as² + bs + c` is an ellipse
with centre `(0, -b/2a)`; for `b² = 4ac` it is a single point, and for `b² < 4ac` it is empty. -/
theorem intrinsic_conic {a b c : ℝ} (ha : a < 0) :
    (4 * a * c < b ^ 2 → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      {q : ℝ × ℝ | q.1 ^ 2 = a * q.2 ^ 2 + b * q.2 + c} =
        {q | (q.1 / A) ^ 2 + ((q.2 + b / (2 * a)) / B) ^ 2 = 1}) ∧
    (b ^ 2 = 4 * a * c → {q : ℝ × ℝ | q.1 ^ 2 = a * q.2 ^ 2 + b * q.2 + c} =
      {(0, -(b / (2 * a)))}) ∧
    (b ^ 2 < 4 * a * c → {q : ℝ × ℝ | q.1 ^ 2 = a * q.2 ^ 2 + b * q.2 + c} = ∅) := by
  have hD : c - b ^ 2 / (4 * a) = (b ^ 2 - 4 * a * c) / (4 * -a) := by
    have := ha.ne; field_simp; ring
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : 0 < (b ^ 2 - 4 * a * c) / (4 * -a) := div_pos (by linarith) (by linarith)
    have h2 : 0 < (b ^ 2 - 4 * a * c) / (4 * -a) / -a := div_pos h1 (by linarith)
    refine ⟨_, _, Real.sqrt_pos.2 h1, Real.sqrt_pos.2 h2, ?_⟩
    ext ⟨ρ, s⟩
    simp only [mem_ofPred_eq]
    rw [div_pow, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, complete_square ha.ne, hD]
    generalize (b ^ 2 - 4 * a * c) / (4 * -a) = d at *
    generalize s + b / (2 * a) = t
    have ha' := ha.ne
    constructor
    · intro h; field_simp; linarith
    · intro h; field_simp at h; linarith
  · ext ⟨ρ, s⟩
    simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
    rw [complete_square ha.ne, hD, h, sub_self, zero_div, add_zero]
    constructor
    · intro h1
      have h2 : 0 ≤ (s + b / (2 * a)) ^ 2 := sq_nonneg _
      have h3 : (s + b / (2 * a)) ^ 2 = 0 := by nlinarith [sq_nonneg ρ]
      have h4 := pow_eq_zero_iff two_ne_zero |>.1 h3
      rw [h3, mul_zero] at h1
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, by linarith⟩
    · rintro ⟨rfl, rfl⟩; ring
  · ext ⟨ρ, s⟩
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rw [complete_square ha.ne, hD]
    intro h1
    have h2 : (b ^ 2 - 4 * a * c) / (4 * -a) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg ρ, sq_nonneg (s + b / (2 * a))]

/-- An example without the condition `b² > 4ac`: for `a = -1`, `b = 0`, `c = -1` the equation
`ρ² = -s² - 1` has no real solution. -/
theorem intrinsic_empty : {q : ℝ × ℝ | q.1 ^ 2 = -1 * q.2 ^ 2 + 0 * q.2 + -1} = ∅ :=
  (intrinsic_conic (by norm_num)).2.2 (by norm_num)

/-- **Theorem 6.2**, `a > 0`: for `b² ≠ 4ac` the intrinsic curve is a hyperbola, with its real axis
on the `ρ`-axis for `b² < 4ac` and parallel to the `s`-axis for `b² > 4ac`. For `b² = 4ac` it is a
pair of lines. -/
theorem intrinsic_hyperbola {a b c : ℝ} (ha : 0 < a) :
    (b ^ 2 < 4 * a * c → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      {q : ℝ × ℝ | q.1 ^ 2 = a * q.2 ^ 2 + b * q.2 + c} =
        {q | (q.1 / A) ^ 2 - ((q.2 + b / (2 * a)) / B) ^ 2 = 1}) ∧
    (4 * a * c < b ^ 2 → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      {q : ℝ × ℝ | q.1 ^ 2 = a * q.2 ^ 2 + b * q.2 + c} =
        {q | ((q.2 + b / (2 * a)) / B) ^ 2 - (q.1 / A) ^ 2 = 1}) ∧
    (b ^ 2 = 4 * a * c → {q : ℝ × ℝ | q.1 ^ 2 = a * q.2 ^ 2 + b * q.2 + c} =
      {q | q.1 = √a * (q.2 + b / (2 * a)) ∨ q.1 = -(√a * (q.2 + b / (2 * a)))}) := by
  have hD : c - b ^ 2 / (4 * a) = (4 * a * c - b ^ 2) / (4 * a) := by field_simp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : 0 < (4 * a * c - b ^ 2) / (4 * a) := div_pos (by linarith) (by linarith)
    have h2 := div_pos h1 ha
    refine ⟨_, _, Real.sqrt_pos.2 h1, Real.sqrt_pos.2 h2, ?_⟩
    ext ⟨ρ, s⟩
    simp only [mem_ofPred_eq]
    rw [div_pow, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, complete_square ha.ne', hD]
    generalize (4 * a * c - b ^ 2) / (4 * a) = d at *
    generalize s + b / (2 * a) = t
    constructor
    · intro h; field_simp; linarith
    · intro h; field_simp at h; linarith
  · have h1 : 0 < (b ^ 2 - 4 * a * c) / (4 * a) := div_pos (by linarith) (by linarith)
    have h2 := div_pos h1 ha
    have hD' : (4 * a * c - b ^ 2) / (4 * a) = -((b ^ 2 - 4 * a * c) / (4 * a)) := by ring
    refine ⟨_, _, Real.sqrt_pos.2 h1, Real.sqrt_pos.2 h2, ?_⟩
    ext ⟨ρ, s⟩
    simp only [mem_ofPred_eq]
    rw [div_pow, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, complete_square ha.ne', hD, hD']
    generalize (b ^ 2 - 4 * a * c) / (4 * a) = d at *
    generalize s + b / (2 * a) = t
    constructor
    · intro h; field_simp; linarith
    · intro h; field_simp at h; linarith
  · ext ⟨ρ, s⟩
    simp only [mem_ofPred_eq]
    rw [complete_square ha.ne', hD, h, sub_self, zero_div, add_zero, ← sq_eq_sq_iff_eq_or_eq_neg,
      mul_pow, Real.sq_sqrt ha.le]

end AstroidTower
