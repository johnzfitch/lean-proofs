/-
"Albert 27", Proposition 9.1, the central charges of Theorem 10.1, and Proposition 10.4.

The Sugawara central charge of a simple Lie algebra of dimension `D` with dual Coxeter number `h` at
level `k` is `kD/(k+h)`. The pairs `(D, h)` are `(52, 9)` for `𝔣₄` and `(78, 12)` for `𝔢₆`. The
statements are about this rational function, over any field of characteristic zero. The conformal
vectors of Theorem 10.1 are in `ConformalPair.lean`.
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Set.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Albert27

variable {K : Type*} [Field K]

/-- The Sugawara central charge `c(k) = kD/(k+h)` of a simple Lie algebra of dimension `D` with dual
Coxeter number `h`, at level `k`. -/
def sugawara (D h k : K) : K := k * D / (k + h)

/-- The function `φ(k) = k/(k+h)` of Proposition 10.4. -/
def levelMap (h k : K) : K := k / (k + h)

/-- The involution `σ(k) = -hk/(2k+h)` of Proposition 10.4. -/
def levelFlip (h k : K) : K := -(h * k) / (2 * k + h)

lemma sugawara_eq (D h k : K) : sugawara D h k = D * levelMap h k := by
  rw [sugawara, levelMap, mul_comm k, mul_div_assoc]

/-- `c(k) = c` has the solution `k = ch/(D-c)` and no other, if `c`, `D-c`, `h`, `D` are not 0. -/
lemma sugawara_eq_iff {D h c : K} (hc : c ≠ 0) (hD : D - c ≠ 0) (hh : h ≠ 0) (hD' : D ≠ 0) (k : K) :
    sugawara D h k = c ↔ k = c * h / (D - c) := by
  rw [sugawara]
  constructor
  · intro H
    have h0 : k + h ≠ 0 := fun h0 => hc (by rw [← H, h0, div_zero])
    rw [div_eq_iff h0] at H
    rw [eq_div_iff hD]
    linear_combination H
  · rintro rfl
    have h0 : c * h / (D - c) + h ≠ 0 := by
      rw [show c * h / (D - c) + h = D * h / (D - c) by field_simp; ring]
      exact div_ne_zero (mul_ne_zero hD' hh) hD
    rw [div_eq_iff h0]
    field_simp
    ring

section

variable [CharZero K]

/-- **Proposition 9.1 (The three levels are forced).** For `𝔣₄` the central charge is 26 only at
level 9, for `𝔢₆` only at level 6, and it is -26 for both only at level -3. At the critical level
`k = -h` the quotient is not defined; in Lean it is 0 there, which is neither 26 nor -26. -/
theorem levels (k : K) :
    (sugawara 52 9 k = 26 ↔ k = 9) ∧ (sugawara 78 12 k = 26 ↔ k = 6) ∧
      (sugawara 52 9 k = -26 ↔ k = -3) ∧ (sugawara 78 12 k = -26 ↔ k = -3) ∧
      (sugawara 52 9 k = -26 ∧ sugawara 78 12 k = -26 ↔ k = -3) := by
  have h1 := sugawara_eq_iff (K := K) (D := 52) (h := 9) (c := 26) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) k
  have h2 := sugawara_eq_iff (K := K) (D := 78) (h := 12) (c := 26) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) k
  have h3 := sugawara_eq_iff (K := K) (D := 52) (h := 9) (c := -26) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) k
  have h4 := sugawara_eq_iff (K := K) (D := 78) (h := 12) (c := -26) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) k
  rw [show (26 : K) * 9 / (52 - 26) = 9 by norm_num] at h1
  rw [show (26 : K) * 12 / (78 - 26) = 6 by norm_num] at h2
  rw [show (-26 : K) * 9 / (52 - -26) = -3 by norm_num] at h3
  rw [show (-26 : K) * 12 / (78 - -26) = -3 by norm_num] at h4
  exact ⟨h1, h2, h3, h4, by rw [h3, h4, and_self]⟩

/-- Theorem 10.1, the central charges only: at level -3 both `𝔣₄` and `𝔢₆` have central charge -26.
That the two conformal vectors have the same image in `L₋₃(𝔢₆)` is `univ_conformal_pair`. The rest
of the theorem, the decomposition of `L₋₃(𝔢₆)`, is not formalized. -/
theorem negative_level :
    sugawara (52 : K) 9 (-3) = -26 ∧ sugawara (78 : K) 12 (-3) = -26 :=
  ⟨(levels (-3)).2.2.1.2 rfl, (levels (-3)).2.2.2.1.2 rfl⟩

/-- **Proposition 10.4 (Central-charge sign involution).** Let `h ≠ 0`. On the levels other than
`-h` and `-h/2` the map `σ(k) = -hk/(2k+h)` is an involution, `φ(σ(k)) = -φ(k)`, and
`c(σ(k)) = -c(k)` for every dimension `D`. It is `φ⁻¹ ∘ (-1) ∘ φ`: `φ` is injective away from `-h`,
and `σ(k)` is the only level with `φ = -φ(k)`. For `k = -h/2` there is no such level. In particular
`σ(9) = -3` for `𝔣₄` and `σ(6) = -3` for `𝔢₆`. -/
theorem sign_involution {h : K} (hh : h ≠ 0) :
    (∀ k, k ≠ -h → k ≠ -h / 2 →
      (levelFlip h k ≠ -h ∧ levelFlip h k ≠ -h / 2) ∧ levelFlip h (levelFlip h k) = k ∧
      levelMap h (levelFlip h k) = -levelMap h k ∧
      (∀ D, sugawara D h (levelFlip h k) = -sugawara D h k) ∧
      ∀ l, l ≠ -h → levelMap h l = -levelMap h k → l = levelFlip h k) ∧
    Set.InjOn (levelMap h) {k | k ≠ -h} ∧
    (∀ l, l ≠ -h → levelMap h l ≠ -levelMap h (-h / 2)) ∧
    levelFlip (9 : K) 9 = -3 ∧ levelFlip (12 : K) 6 = -3 := by
  have inj : Set.InjOn (levelMap h) {k | k ≠ -h} := fun a ha b hb H => by
    have h1 : a + h ≠ 0 := fun h0 => ha (eq_neg_of_add_eq_zero_left h0)
    have h2 : b + h ≠ 0 := fun h0 => hb (eq_neg_of_add_eq_zero_left h0)
    rw [levelMap, levelMap, div_eq_div_iff h1 h2] at H
    exact mul_right_cancel₀ hh (by linear_combination H)
  have two : (2 : K) ≠ 0 := by norm_num
  refine ⟨fun k h1 h2 => ?_, inj, fun l hl H => ?_, ?_, ?_⟩
  · have e1 : k + h ≠ 0 := fun h0 => h1 (eq_neg_of_add_eq_zero_left h0)
    have e2 : 2 * k + h ≠ 0 := fun h0 => h2 (by
      rw [eq_div_iff two]; linear_combination h0)
    have e3 : levelFlip h k + h = h * (k + h) / (2 * k + h) := by
      rw [levelFlip, div_add' _ _ _ e2]; congr 1; ring
    have e4 : levelFlip h k + h ≠ 0 := by
      rw [e3]; exact div_ne_zero (mul_ne_zero hh e1) e2
    have e5 : 2 * levelFlip h k + h = h * h / (2 * k + h) := by
      rw [levelFlip, eq_div_iff e2, add_mul, mul_assoc, div_mul_cancel₀ _ e2]; ring
    have e6 : 2 * levelFlip h k + h ≠ 0 := by
      rw [e5]; exact div_ne_zero (mul_ne_zero hh hh) e2
    have e7 : levelMap h (levelFlip h k) = -levelMap h k := by
      rw [levelMap, e3, levelMap, levelFlip, div_div_div_cancel_right₀ e2, neg_div,
        mul_div_mul_left _ _ hh]
    refine ⟨⟨fun H => e4 (by rw [H]; ring), fun H => e6 (by rw [H]; field_simp; ring)⟩, ?_, e7,
      fun D => by rw [sugawara_eq, sugawara_eq, e7, mul_neg], fun l hl H => ?_⟩
    · rw [levelFlip, e5, levelFlip, ← mul_div_assoc, ← neg_div, div_div_div_cancel_right₀ e2,
        div_eq_iff (mul_ne_zero hh hh)]
      ring
    · exact inj hl (fun H' => e4 (by rw [H']; ring)) (H.trans e7.symm)
  · have e1 : l + h ≠ 0 := fun h0 => hl (eq_neg_of_add_eq_zero_left h0)
    have e2 : levelMap h (-h / 2) = -1 := by
      rw [levelMap, show -h / 2 + h = h / 2 by ring]; field_simp
    rw [e2, neg_neg, levelMap, div_eq_one_iff_eq e1] at H
    exact hh (by linear_combination -H)
  · rw [levelFlip]; norm_num
  · rw [levelFlip]; norm_num

end

end Albert27
