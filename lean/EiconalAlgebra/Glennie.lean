/-
"Eiconal Algebras in Dimension Twenty-Six", Remark 6.1: Glennie's identity `G₈`, its validity in
special Jordan algebras, and its value at three elements of `H₃(𝕆)`.

With `{x,y,z} = 2((xy)z + (zy)x - (xz)y)`, `U_x z = ½ {x,z,x} = 2x(xz) - (xx)z`, `{x,y} = 2xy` and
`H(x,y,z) = {U_x U_y z, z, {x,y}} - U_x U_y U_z {x,y}` the expression is
`G₈(x,y,z) = H(x,y,z) - H(y,x,z)`. In a special algebra `{x,y,z} = xyz + zyx` and `U_x z = xzx`, and
`H(x,y,z) = xyzyxzxy + yxzxyzyx`, which is symmetric in `x` and `y`. So `G₈ = 0` there.

In `H₃(𝕆)` take `x` with `e₄` in the place `(0,1)`, `y` with `e₁` in the place `(0,1)` and `e₂` in
the place `(2,0)`, and `z` with `e₂` in the place `(1,2)` and `1` in the place `(2,0)`, all three
hermitian with diagonal zero. Then `H(y,x,z) = 0`, and `G₈(x,y,z) = H(x,y,z)` has `-2e₇` in the
place `(0,1)`. This gives a second proof that `H₃(𝕆)` is not special.
-/
import EiconalAlgebra.AlbertModel
import Mathlib.Tactic.NoncommRing

namespace EiconalAlgebra

open Module (finrank)
open Quaternion

universe u v w

/-! ### The identity -/

section Identity

variable {J : Type*} [NonUnitalNonAssocRing J]

/-- The triple product `{x,y,z} = 2((xy)z + (zy)x - (xz)y)`; in a special Jordan algebra it is
`xyz + zyx`. -/
def triple (x y z : J) : J := 2 • ((x * y) * z + (z * y) * x - (x * z) * y)

/-- The quadratic operator `U_x z = 2x(xz) - (xx)z`; in a special Jordan algebra it is `xzx`. -/
def quadU (x z : J) : J := 2 • (x * (x * z)) - (x * x) * z

/-- One half of Glennie's identity, `H(x,y,z) = {U_x U_y z, z, {x,y}} - U_x U_y U_z {x,y}` with
`{x,y} = 2xy`. -/
def glennieH (x y z : J) : J :=
  triple (quadU x (quadU y z)) z (2 • (x * y)) - quadU x (quadU y (quadU z (2 • (x * y))))

/-- Glennie's expression of degree 8, `G₈(x,y,z) = H(x,y,z) - H(y,x,z)`. -/
def glennie (x y z : J) : J := glennieH x y z - glennieH y x z

end Identity

section Special

variable {k : Type*} [Field k] [NeZero (2 : k)] {J A : Type*} [NonUnitalNonAssocRing J]
  [Module k J] [Ring A] [Algebra k A] (φ : J →ₗ[k] A)
  (h : ∀ x y, (2 : k) • φ (x * y) = φ x * φ y + φ y * φ x)

include h

omit [NeZero (2 : k)] in
lemma special_two_mul (x y : J) : φ (2 • (x * y)) = φ x * φ y + φ y * φ x := by
  rw [← h, map_nsmul, ofNat_smul_eq_nsmul k 2]

lemma special_mul (x y : J) : φ (x * y) = (2⁻¹ : k) • (φ x * φ y + φ y * φ x) := by
  rw [← h, smul_smul, inv_mul_cancel₀ (NeZero.ne _), one_smul]

omit h in
lemma four_inv_sq : (2 : k) * (2⁻¹ * 2⁻¹) * 2 = 1 := by
  have h2 : (2 : k) * 2⁻¹ = 1 := mul_inv_cancel₀ (NeZero.ne _)
  linear_combination (2 * 2⁻¹ + 1 : k) * h2

lemma special_triple (x y z : J) :
    φ (triple x y z) = φ x * φ y * φ z + φ z * φ y * φ x := by
  have key : φ (triple x y z) =
      ((2 : k) * (2⁻¹ * 2⁻¹) * 2) • (φ x * φ y * φ z + φ z * φ y * φ x) := by
    rw [triple, map_nsmul, ← ofNat_smul_eq_nsmul k 2, map_sub, map_add]
    simp only [special_mul φ h, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    module
  rw [key, four_inv_sq, one_smul]

lemma special_quadU (x z : J) : φ (quadU x z) = φ x * φ z * φ x := by
  have key : φ (quadU x z) = ((2 : k) * (2⁻¹ * 2⁻¹) * 2) • (φ x * φ z * φ x) := by
    rw [quadU, map_sub, map_nsmul, ← ofNat_smul_eq_nsmul k 2]
    simp only [special_mul φ h, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    module
  rw [key, four_inv_sq, one_smul]

/-- Glennie's identity holds in every special Jordan algebra: `G₈ = 0` in every algebra
that maps injectively to an associative algebra with the product `½(ab + ba)`. -/
theorem glennie_eq_zero_of_map (hφ : Function.Injective φ) (x y z : J) : glennie x y z = 0 := by
  apply hφ
  simp only [glennie, glennieH, map_sub, map_zero, special_triple φ h, special_quadU φ h,
    special_two_mul φ h]
  noncomm_ring

end Special

namespace Herm3

variable {k : Type u} [Field k]

/-- The octonion with the coordinates `a₀, ..., a₇`. -/
def oct (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : k) : Oct k := (⟨a₀, a₁, a₂, a₃⟩, ⟨a₄, a₅, a₆, a₇⟩)

lemma oct_zero : oct (0 : k) 0 0 0 0 0 0 0 = 0 := rfl

section

variable (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : k)

lemma oct_add : oct a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ + oct b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ =
    oct (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄) (a₅ + b₅) (a₆ + b₆) (a₇ + b₇) := rfl

lemma oct_smul (c : k) : c • oct a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ =
    oct (c * a₀) (c * a₁) (c * a₂) (c * a₃) (c * a₄) (c * a₅) (c * a₆) (c * a₇) := rfl

lemma oct_fst : (oct a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇).1 = ⟨a₀, a₁, a₂, a₃⟩ := rfl
lemma oct_snd : (oct a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇).2 = ⟨a₄, a₅, a₆, a₇⟩ := rfl

lemma oct_star : star (oct a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) =
    oct a₀ (-a₁) (-a₂) (-a₃) (-a₄) (-a₅) (-a₆) (-a₇) := by
  refine Oct.ext ?_ ?_ <;>
    simp only [Oct.star_fst, Oct.star_snd, oct_fst, oct_snd] <;> ext <;> simp

lemma oct_form : Oct.form k (oct a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) (oct b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇) =
    a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + (a₄ * b₄ + a₅ * b₅ + a₆ * b₆ + a₇ * b₇) := rfl

/-- The conjugate of a product of octonions in coordinates. -/
lemma oct_star_mul :
    star (oct a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ * oct b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇) =
    oct (a₀ * b₀ - a₁ * b₁ - a₂ * b₂ - a₃ * b₃ - a₄ * b₄ - a₅ * b₅ - a₆ * b₆ - a₇ * b₇)
      (-(a₀ * b₁ + a₁ * b₀ + a₂ * b₃ - a₃ * b₂ + a₄ * b₅ - a₅ * b₄ - a₆ * b₇ + a₇ * b₆))
      (-(a₀ * b₂ - a₁ * b₃ + a₂ * b₀ + a₃ * b₁ + a₄ * b₆ + a₅ * b₇ - a₆ * b₄ - a₇ * b₅))
      (-(a₀ * b₃ + a₁ * b₂ - a₂ * b₁ + a₃ * b₀ + a₄ * b₇ - a₅ * b₆ + a₆ * b₅ - a₇ * b₄))
      (-(a₀ * b₄ - a₁ * b₅ - a₂ * b₆ - a₃ * b₇ + a₄ * b₀ + a₅ * b₁ + a₆ * b₂ + a₇ * b₃))
      (-(a₀ * b₅ + a₁ * b₄ - a₂ * b₇ + a₃ * b₆ - a₄ * b₁ + a₅ * b₀ - a₆ * b₃ + a₇ * b₂))
      (-(a₀ * b₆ + a₁ * b₇ + a₂ * b₄ - a₃ * b₅ - a₄ * b₂ + a₅ * b₃ + a₆ * b₀ - a₇ * b₁))
      (-(a₀ * b₇ - a₁ * b₆ + a₂ * b₅ + a₃ * b₄ - a₄ * b₃ - a₅ * b₂ + a₆ * b₁ + a₇ * b₀)) := by
  refine Oct.ext ?_ ?_ <;>
    simp only [Oct.star_fst, Oct.star_snd, Oct.mul_fst, Oct.mul_snd, oct_fst, oct_snd] <;>
    ext <;> simp <;> ring

end

variable (k) in
/-- `x = e₄` in the place `(0,1)`. -/
def gx : Herm3 k := of 0 0 0 0 0 (oct 0 0 0 0 1 0 0 0)

variable (k) in
/-- `y` has `e₂` in the place `(2,0)` and `e₁` in the place `(0,1)`. -/
def gy : Herm3 k := of 0 0 0 0 (oct 0 0 1 0 0 0 0 0) (oct 0 1 0 0 0 0 0 0)

variable (k) in
/-- `z` has `e₂` in the place `(1,2)` and `1` in the place `(2,0)`. -/
def gz : Herm3 k := of 0 0 0 (oct 0 0 1 0 0 0 0 0) (oct 1 0 0 0 0 0 0 0) 0

lemma oct_sub (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : k) :
    oct a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ - oct b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ =
    oct (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) (a₄ - b₄) (a₅ - b₅) (a₆ - b₆) (a₇ - b₇) := rfl

lemma of_sub (α β γ α' β' γ' : k) (x₁ x₂ x₃ y₁ y₂ y₃ : Oct k) :
    of α β γ x₁ x₂ x₃ - of α' β' γ' y₁ y₂ y₃ =
      of (α - α') (β - β') (γ - γ') (x₁ - y₁) (x₂ - y₂) (x₃ - y₃) :=
  ext6 (sub_smul α α' (1 : Oct k)).symm (sub_smul β β' (1 : Oct k)).symm
    (sub_smul γ γ' (1 : Oct k)).symm rfl rfl rfl

lemma of_zero : of (0 : k) 0 0 0 0 0 = 0 :=
  ext6 (zero_smul k (1 : Oct k)) (zero_smul k (1 : Oct k)) (zero_smul k (1 : Oct k)) rfl
    rfl rfl

lemma of_congr {α β γ α' β' γ' : k} {x₁ x₂ x₃ y₁ y₂ y₃ : Oct k} (h1 : α = α') (h2 : β = β')
    (h3 : γ = γ') (h4 : x₁ = y₁) (h5 : x₂ = y₂) (h6 : x₃ = y₃) :
    of α β γ x₁ x₂ x₃ = of α' β' γ' y₁ y₂ y₃ := by
  subst h1 h2 h3 h4 h5 h6; rfl

lemma oct_congr {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : k} (h0 : a₀ = b₀)
    (h1 : a₁ = b₁) (h2 : a₂ = b₂) (h3 : a₃ = b₃) (h4 : a₄ = b₄) (h5 : a₅ = b₅) (h6 : a₆ = b₆)
    (h7 : a₇ = b₇) : oct a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ = oct b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ := by
  subst h0 h1 h2 h3 h4 h5 h6 h7; rfl

variable [NeZero (2 : k)]

lemma half_ne : (2 : k) ≠ 0 := NeZero.ne _

/-- Computes with hermitian matrices whose entries are given in coordinates. -/
local macro "herm" : tactic => `(tactic| (
  simp only [quadU, triple, two_nsmul, gx, gy, gz, of_mul_of, of_add, of_sub, ← oct_zero,
    oct_star_mul, oct_add, oct_sub, oct_smul, oct_form, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero, zero_sub, neg_zero, mul_one, one_mul, sub_self, mul_neg, neg_mul, neg_neg]
  refine of_congr ?_ ?_ ?_ (oct_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (oct_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (oct_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> first | rfl | (field_simp [half_ne]; ring)))

/-- `{x,y} = -e₆` in the place `(1,2)`. -/
lemma glennie_p : 2 • (gx k * gy k) =
    (of 0 0 0 (oct 0 0 0 0 0 0 (-1) 0) 0 0 : Herm3 k) := by herm

lemma glennie_p' : 2 • (gy k * gx k) =
    (of 0 0 0 (oct 0 0 0 0 0 0 (-1) 0) 0 0 : Herm3 k) := by herm

lemma glennie_1 : quadU (gy k) (gz k) =
    of 0 0 0 0 (oct (-1) 0 0 0 0 0 0 0) (oct 0 0 0 1 0 0 0 0) := by herm

lemma glennie_2 : quadU (gx k) (of 0 0 0 0 (oct (-1) 0 0 0 0 0 0 0) (oct 0 0 0 1 0 0 0 0)) =
    of 0 0 0 0 0 (oct 0 0 0 (-1) 0 0 0 0) := by herm

lemma glennie_3 : triple (of 0 0 0 0 0 (oct 0 0 0 (-1) 0 0 0 0)) (gz k)
    (of 0 0 0 (oct 0 0 0 0 0 0 (-1) 0) 0 0) = of 0 0 0 0 0 (oct 0 0 0 0 0 0 0 (-1)) := by herm

lemma glennie_4 : quadU (gz k) (of 0 0 0 (oct 0 0 0 0 0 0 (-1) 0) 0 0) =
    of 0 0 0 (oct 0 0 0 0 0 0 1 0) (oct 0 0 0 0 (-1) 0 0 0) 0 := by herm

lemma glennie_5 : quadU (gy k) (of 0 0 0 (oct 0 0 0 0 0 0 1 0) (oct 0 0 0 0 (-1) 0 0 0) 0) =
    of 0 0 0 0 (oct 0 0 0 0 1 0 0 0) (oct 0 0 0 0 0 0 0 (-1)) := by herm

lemma glennie_6 : quadU (gx k) (of 0 0 0 0 (oct 0 0 0 0 1 0 0 0) (oct 0 0 0 0 0 0 0 (-1))) =
    of 0 0 0 0 0 (oct 0 0 0 0 0 0 0 1) := by herm

lemma glennie_7 : quadU (gx k) (gz k) = 0 := by
  rw [← of_zero]; herm

lemma glennie_8 : quadU (gx k) (of 0 0 0 (oct 0 0 0 0 0 0 1 0) (oct 0 0 0 0 (-1) 0 0 0) 0) = 0 := by
  rw [← of_zero]; herm

lemma quadU_zero {J : Type*} [NonUnitalNonAssocRing J] (x : J) : quadU x 0 = 0 := by
  simp [quadU]

lemma triple_zero {J : Type*} [NonUnitalNonAssocRing J] (y z : J) : triple 0 y z = 0 := by
  simp [triple]

end Herm3

/-! ### The value -/

section Value

open Herm3

variable {k : Type u} [Field k] [NeZero (2 : k)]

/-- Remark 6.1: the value of Glennie's expression at three hermitian matrices with trace zero.
`G₈(x,y,z)` is the matrix with `-2e₇` in the place `(0,1)` and `2e₇` in the place `(1,0)`; all other
entries are zero. The sign and the index 7 belong to the product
`(a, b)(c, d) = (ac - d̄b, da + bc̄)` of the octonions used here. -/
theorem Herm3.glennie_value : glennie (gx k) (gy k) (gz k) =
    of 0 0 0 0 0 (oct 0 0 0 0 0 0 0 (-2)) := by
  rw [glennie, glennieH, glennieH, glennie_p, glennie_p', glennie_1, glennie_2, glennie_3,
    glennie_4, glennie_5, glennie_6, glennie_7, glennie_8, quadU_zero, triple_zero,
    sub_self, sub_zero, ← oct_zero, of_sub, oct_sub, oct_sub]
  norm_num

theorem Herm3.glennie_ne_zero : glennie (gx k) (gy k) (gz k) ≠ 0 := by
  rw [glennie_value]
  intro h
  have h1 := congrArg (fun X : Herm3 k => (X.1 0 1).2.imK) h
  rw [of_01] at h1
  exact half_ne (neg_eq_zero.1 (h1 : (-2 : k) = 0))

omit [NeZero (2 : k)] in
/-- The three matrices have trace zero. -/
theorem Herm3.glennie_traceless : ((gx k).1 0 0 + (gx k).1 1 1 + (gx k).1 2 2 = 0) ∧
    ((gy k).1 0 0 + (gy k).1 1 1 + (gy k).1 2 2 = 0) ∧
    ((gz k).1 0 0 + (gz k).1 1 1 + (gz k).1 2 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [gx, gy, gz, of_00, of_11, of_22]

end Value

/-! ### Consequences -/

/-- Glennie's identity holds in every special Jordan algebra: `G₈ = 0`. -/
theorem IsSpecial.glennie {k : Type u} {J : Type v} [Field k] [NeZero (2 : k)]
    [NonUnitalNonAssocRing J] [Module k J] (h : IsSpecial k J) (x y z : J) :
    glennie x y z = 0 := by
  obtain ⟨A, _, _, φ, h1, h2⟩ := h
  exact glennie_eq_zero_of_map φ h2 h1 x y z

/-- A second proof that `H₃(𝕆)` is not special, by the value of an identity; here `k` is any field
with `2 ≠ 0`. The proof of Theorem 6.1 (c) in `EiconalAlgebra.Exceptional` uses the Peirce
decomposition instead. -/
theorem herm3_isExceptional (k : Type u) [Field k] [NeZero (2 : k)] :
    IsExceptional k (Herm3 k) :=
  fun h => Herm3.glennie_ne_zero (h.glennie _ _ _)

/-- Remark 6.1: for a nondegenerate eiconal algebra with `dim V = 26`, one nonzero value of `G₈`
shows that `J = ke ⊕ V` is an Albert algebra. The converse is `isAlbert_iff_glennie`. -/
theorem isAlbert_of_glennie {k : Type u} {V : Type v} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)
    (hn : finrank k V = 26) {x y z : E.J} (h : glennie x y z ≠ 0) : IsAlbert k E.J := by
  rcases (dichotomy hB hn).or with h1 | h1
  · exact h1
  · exact absurd (h1.isSpecial.glennie x y z) h

end EiconalAlgebra
