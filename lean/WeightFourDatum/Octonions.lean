/-
"The Weight-Four Datum", Section 2.1: the octonions, as pairs of quaternions with the
Cayley-Dickson product `(a, b)(c, d) = (ac - d̄b, da + bc̄)`, and the few laws that are used later:
`x̄(xy) = |x|² y`, `(yx)x̄ = |x|² y`, and `⟨conj(xy), z⟩ = ⟨x, conj(yz)⟩`.

The inner product is the sum of the eight products of coordinates.
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module

namespace WeightFourDatum

open Quaternion

/-- Rewrites the coordinates of sums, products and conjugates of quaternions. -/
local macro "quat" : tactic => `(tactic| simp only [Quaternion.re_add, Quaternion.imI_add,
  Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub,
  Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_neg, Quaternion.imI_neg,
  Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_star, Quaternion.imI_star,
  Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_mul, Quaternion.imI_mul,
  Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
  Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul])

/-! ### The standard form on the quaternions -/

/-- `x₀y₀ + x₁y₁ + x₂y₂ + x₃y₃`. -/
def qip (x y : ℍ[ℝ]) : ℝ := x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK

lemma quat_mul_star (x y : ℍ[ℝ]) :
    x * star y + y * star x = (2 * qip x y) • (1 : ℍ[ℝ]) := by
  ext <;> rw [qip] <;> quat <;> simp <;> ring

lemma quat_star_mul (x y : ℍ[ℝ]) :
    star x * y + star y * x = (2 * qip x y) • (1 : ℍ[ℝ]) := by
  ext <;> rw [qip] <;> quat <;> simp <;> ring

lemma quat_star_self (x : ℍ[ℝ]) : star x * x = qip x x • (1 : ℍ[ℝ]) := by
  ext <;> rw [qip] <;> quat <;> simp <;> ring

lemma quat_self_star (x : ℍ[ℝ]) : x * star x = qip x x • (1 : ℍ[ℝ]) := by
  ext <;> rw [qip] <;> quat <;> simp <;> ring

lemma qip_mul_left (x y z : ℍ[ℝ]) : qip (x * y) z = qip y (star x * z) := by
  rw [qip, qip]; quat; ring

lemma qip_mul_right (x y z : ℍ[ℝ]) : qip (x * y) z = qip x (z * star y) := by
  rw [qip, qip]; quat; ring

lemma qip_star (x y : ℍ[ℝ]) : qip (star x) y = qip x (star y) := by
  rw [qip, qip]; quat; ring

lemma qip_comm (x y : ℍ[ℝ]) : qip x y = qip y x := by rw [qip, qip]; ring

lemma qip_neg_neg (x y : ℍ[ℝ]) : qip (-x) (-y) = qip x y := by rw [qip, qip]; quat; ring

lemma qip_neg_left (x y : ℍ[ℝ]) : qip (-x) y = -qip x y := by rw [qip, qip]; quat; ring

lemma qip_add_left (x y z : ℍ[ℝ]) : qip (x + y) z = qip x z + qip y z := by
  rw [qip, qip, qip]; quat; ring

lemma qip_smul_left (r : ℝ) (x y : ℍ[ℝ]) : qip (r • x) y = r * qip x y := by
  rw [qip, qip]; quat; ring

/-! ### The octonions -/

/-- The octonions: pairs of quaternions with the Cayley-Dickson product
`(a, b)(c, d) = (ac - d̄b, da + bc̄)`. -/
def Oct : Type := ℍ[ℝ] × ℍ[ℝ]

namespace Oct

noncomputable section

instance : AddCommGroup Oct := inferInstanceAs (AddCommGroup (ℍ[ℝ] × ℍ[ℝ]))
instance : Module ℝ Oct := inferInstanceAs (Module ℝ (ℍ[ℝ] × ℍ[ℝ]))
instance : Mul Oct :=
  ⟨fun x y => (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)⟩
instance : One Oct := ⟨(1, 0)⟩
instance : Star Oct := ⟨fun x => (star x.1, -x.2)⟩

@[ext] lemma ext {x y : Oct} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2

lemma add_fst (x y : Oct) : (x + y).1 = x.1 + y.1 := rfl
lemma add_snd (x y : Oct) : (x + y).2 = x.2 + y.2 := rfl
lemma smul_fst (a : ℝ) (x : Oct) : (a • x).1 = a • x.1 := rfl
lemma smul_snd (a : ℝ) (x : Oct) : (a • x).2 = a • x.2 := rfl
lemma zero_fst : (0 : Oct).1 = 0 := rfl
lemma zero_snd : (0 : Oct).2 = 0 := rfl
lemma one_fst : (1 : Oct).1 = 1 := rfl
lemma one_snd : (1 : Oct).2 = 0 := rfl
lemma mul_fst (x y : Oct) : (x * y).1 = x.1 * y.1 - star y.2 * x.2 := rfl
lemma mul_snd (x y : Oct) : (x * y).2 = y.2 * x.1 + x.2 * star y.1 := rfl
lemma star_fst (x : Oct) : (star x).1 = star x.1 := rfl
lemma star_snd (x : Oct) : (star x).2 = -x.2 := rfl

instance : NonAssocRing Oct :=
  { (inferInstance : AddCommGroup Oct), (inferInstance : Mul Oct), (inferInstance : One Oct) with
    left_distrib := fun x y z => by
      ext1 <;> simp only [mul_fst, mul_snd, add_fst, add_snd, star_add, mul_add, add_mul] <;> abel
    right_distrib := fun x y z => by
      ext1 <;> simp only [mul_fst, mul_snd, add_fst, add_snd, mul_add, add_mul] <;> abel
    zero_mul := fun x => by
      ext1 <;> simp only [mul_fst, mul_snd, zero_fst, zero_snd, mul_zero, zero_mul, sub_zero,
        add_zero]
    mul_zero := fun x => by
      ext1 <;> simp only [mul_fst, mul_snd, zero_fst, zero_snd, star_zero, mul_zero, zero_mul,
        sub_zero, add_zero]
    one_mul := fun x => by
      ext1 <;> simp only [mul_fst, mul_snd, one_fst, one_snd, one_mul, mul_one, mul_zero, zero_mul,
        sub_zero, add_zero]
    mul_one := fun x => by
      ext1 <;> simp only [mul_fst, mul_snd, one_fst, one_snd, mul_one, zero_mul, star_zero,
        star_one, sub_zero, zero_add] }

instance : IsScalarTower ℝ Oct Oct := ⟨fun a x y => by
  change (a • x) * y = a • (x * y)
  ext1 <;> simp only [mul_fst, mul_snd, smul_fst, smul_snd, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add]⟩

instance : SMulCommClass ℝ Oct Oct := ⟨fun a x y => by
  change a • (x * y) = x * (a • y)
  ext1 <;> simp only [mul_fst, mul_snd, smul_fst, smul_snd, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add, Quaternion.star_smul]⟩

instance : StarRing Oct where
  star_involutive := fun x => by
    ext1 <;> simp only [star_fst, star_snd, star_star, neg_neg]
  star_mul := fun x y => by
    ext1
    · simp only [star_fst, star_snd, mul_fst, star_sub, star_mul, star_star, star_neg, neg_mul,
        mul_neg, neg_neg]
    · simp only [star_fst, star_snd, mul_snd, star_star, neg_mul, neg_add]; abel
  star_add := fun x y => by
    ext1 <;> simp only [star_fst, star_snd, add_fst, add_snd, star_add, neg_add]

instance : StarModule ℝ Oct := ⟨fun a x => by
  ext1 <;> simp only [star_fst, star_snd, smul_fst, smul_snd, Quaternion.star_smul, smul_neg,
    star_trivial]⟩

/-- The standard form on the octonions, the sum of eight products of coordinates. -/
def ip (x y : Oct) : ℝ := qip x.1 y.1 + qip x.2 y.2

/-- The octonions as a Euclidean space of dimension 8. -/
@[instance_reducible] def core : InnerProductSpace.Core ℝ Oct where
  inner := ip
  conj_inner_symm x y := by
    change ip y x = ip x y
    rw [ip, ip, qip_comm y.1, qip_comm y.2]
  re_inner_nonneg x := by
    change 0 ≤ ip x x
    simp only [ip, qip]
    have h1 := mul_self_nonneg x.1.re
    have h2 := mul_self_nonneg x.1.imI
    have h3 := mul_self_nonneg x.1.imJ
    have h4 := mul_self_nonneg x.1.imK
    have h5 := mul_self_nonneg x.2.re
    have h6 := mul_self_nonneg x.2.imI
    have h7 := mul_self_nonneg x.2.imJ
    have h8 := mul_self_nonneg x.2.imK
    linarith
  add_left x y z := by
    change ip (x + y) z = ip x z + ip y z
    simp only [ip, add_fst, add_snd, qip_add_left]; ring
  smul_left x y r := by
    change ip (r • x) y = r * ip x y
    simp only [ip, smul_fst, smul_snd, qip_smul_left]; ring
  definite x h := by
    change ip x x = 0 at h
    simp only [ip, qip] at h
    have h1 := mul_self_nonneg x.1.re
    have h2 := mul_self_nonneg x.1.imI
    have h3 := mul_self_nonneg x.1.imJ
    have h4 := mul_self_nonneg x.1.imK
    have h5 := mul_self_nonneg x.2.re
    have h6 := mul_self_nonneg x.2.imI
    have h7 := mul_self_nonneg x.2.imJ
    have h8 := mul_self_nonneg x.2.imK
    ext <;> refine mul_self_eq_zero.1 (le_antisymm ?_ (mul_self_nonneg _)) <;> linarith

instance : NormedAddCommGroup Oct := @InnerProductSpace.Core.toNormedAddCommGroup ℝ Oct _ _ _ core
instance : InnerProductSpace ℝ Oct := InnerProductSpace.ofCore core.toCore

lemma inner_def (x y : Oct) : inner ℝ x y = ip x y := rfl

instance : FiniteDimensional ℝ Oct := inferInstanceAs (FiniteDimensional ℝ (ℍ[ℝ] × ℍ[ℝ]))

theorem finrank_eq : Module.finrank ℝ Oct = 8 := by
  change Module.finrank ℝ (ℍ[ℝ] × ℍ[ℝ]) = 8
  rw [Module.finrank_prod, Quaternion.finrank_eq_four]

/-! ### The laws -/

lemma inner_star_star (x y : Oct) : inner ℝ (star x) (star y) = (inner ℝ x y : ℝ) := by
  simp only [inner_def, ip, star_fst, star_snd, qip_neg_neg, qip_star, star_star]

lemma inner_star (x y : Oct) : inner ℝ (star x) y = (inner ℝ x (star y) : ℝ) := by
  rw [← inner_star_star x (star y), star_star]

/-- `x̄ (x y) = |x|² y`. -/
lemma star_mul_mul (x y : Oct) : star x * (x * y) = (inner ℝ x x : ℝ) • y := by
  have h1 := quat_star_self x.1
  have h2 := quat_star_self x.2
  have h3 := quat_self_star x.1
  have h4 := quat_self_star x.2
  rw [inner_def, ip, add_smul]
  ext1
  · simp only [mul_fst, mul_snd, star_fst, star_snd, add_fst, smul_fst, star_add, star_mul,
      star_star, mul_sub, mul_neg, add_mul, sub_neg_eq_add]
    rw [← mul_assoc, h1, mul_assoc y.1, h2, ← mul_assoc]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    abel
  · simp only [mul_fst, mul_snd, star_fst, star_snd, add_snd, smul_snd, star_sub, star_mul,
      star_star, add_mul, neg_mul, mul_sub]
    rw [mul_assoc y.2, h3, ← mul_assoc x.2 (star x.2), h4, mul_assoc]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    abel

/-- `(y x) x̄ = |x|² y`. -/
lemma mul_mul_star (x y : Oct) : (y * x) * star x = (inner ℝ x x : ℝ) • y := by
  have h := congrArg star (star_mul_mul (star x) (star y))
  rwa [star_mul, star_mul, star_star, star_star, StarModule.star_smul, star_star,
    inner_star_star, star_trivial (inner ℝ x x : ℝ)] at h

/-- `x ȳ + y x̄ = 2 ⟨x, y⟩`. -/
lemma mul_star_add (x y : Oct) :
    x * star y + y * star x = (2 * inner ℝ x y : ℝ) • (1 : Oct) := by
  ext1
  · simp only [add_fst, mul_fst, star_fst, star_snd, star_neg, neg_mul, sub_neg_eq_add, smul_fst,
      one_fst, inner_def, ip]
    have h1 := quat_mul_star x.1 y.1
    have h2 := quat_star_mul x.2 y.2
    linear_combination (norm := module) h1 + h2
  · simp only [add_snd, mul_snd, star_fst, star_snd, star_star, neg_mul, smul_snd, one_snd,
      smul_zero]
    abel

/-- `⟨conj(xy), z⟩ = ⟨x, conj(yz)⟩`: the form `Re((xy)z)` is cyclic. -/
lemma inner_cyc (x y z : Oct) : inner ℝ (star (x * y)) z = (inner ℝ x (star (y * z)) : ℝ) := by
  have h1 : qip (star (x.1 * y.1)) z.1 = qip x.1 (star (y.1 * z.1)) := by
    rw [qip_star, qip_mul_right, star_mul]
  have h2 : qip (star (star y.2 * x.2)) z.1 = qip x.2 (y.2 * star z.1) := by
    rw [qip_star, qip_mul_left, star_star]
  have h3 : qip (y.2 * x.1) z.2 = qip x.1 (star (star z.2 * y.2)) := by
    rw [qip_mul_left, star_mul, star_star]
  have h4 : qip (x.2 * star y.1) z.2 = qip x.2 (z.2 * y.1) := by
    rw [qip_mul_right, star_star]
  have sl : ∀ x y z : ℍ[ℝ], qip (x - y) z = qip x z - qip y z := fun x y z => by
    rw [sub_eq_add_neg, qip_add_left, qip_neg_left]; ring
  have sr : ∀ x y z : ℍ[ℝ], qip z (x - y) = qip z x - qip z y := fun x y z => by
    rw [qip_comm, sl, qip_comm x, qip_comm y]
  have ar : ∀ x y z : ℍ[ℝ], qip z (x + y) = qip z x + qip z y := fun x y z => by
    rw [qip_comm, qip_add_left, qip_comm x, qip_comm y]
  have nr : ∀ x y : ℍ[ℝ], qip x (-y) = -qip x y := fun x y => by
    rw [qip_comm, qip_neg_left, qip_comm]
  simp only [inner_def, ip, star_fst, star_snd, mul_fst, mul_snd, star_sub, sl, sr, ar, nr,
    qip_neg_left, qip_add_left, h1, h2, h3, h4]
  ring

/-- Right multiplication: `⟨yx, z⟩ = ⟨y, zx̄⟩`. -/
lemma inner_mul_right (x y z : Oct) : inner ℝ (y * x) z = (inner ℝ y (z * star x) : ℝ) := by
  have h := inner_cyc y x (star z)
  rwa [inner_star_star, star_mul, star_star] at h

/-- Left multiplication: `⟨xy, z⟩ = ⟨y, x̄z⟩`. -/
lemma inner_mul_left (x y z : Oct) : inner ℝ (x * y) z = (inner ℝ y (star x * z) : ℝ) := by
  rw [← inner_star_star, star_mul, inner_mul_right, star_star, inner_star, star_mul, star_star]

/-- `⟨xy, xz⟩ = |x|² ⟨y, z⟩`. -/
lemma inner_mul_mul_left (x y z : Oct) :
    inner ℝ (x * y) (x * z) = (inner ℝ x x * inner ℝ y z : ℝ) := by
  rw [inner_mul_left, star_mul_mul, inner_smul_right]

/-- `⟨yx, zx⟩ = |x|² ⟨y, z⟩`. -/
lemma inner_mul_mul_right (x y z : Oct) :
    inner ℝ (y * x) (z * x) = (inner ℝ x x * inner ℝ y z : ℝ) := by
  rw [inner_mul_right, mul_mul_star, inner_smul_right]

/-- The norm is multiplicative. -/
lemma inner_mul_self (x y : Oct) :
    inner ℝ (x * y) (x * y) = (inner ℝ x x * inner ℝ y y : ℝ) := inner_mul_mul_left x y y

/-- The polarized norm law `⟨xy, zw⟩ + ⟨xw, zy⟩ = 2⟨x, z⟩⟨y, w⟩`. -/
lemma inner_mul_add (x y z w : Oct) :
    inner ℝ (x * y) (z * w) + inner ℝ (x * w) (z * y) =
      (2 * inner ℝ x z * inner ℝ y w : ℝ) := by
  have h1 := inner_mul_mul_left (x + z) y w
  have h2 := inner_mul_mul_left x y w
  have h3 := inner_mul_mul_left z y w
  have h4 : inner ℝ (z * y) (x * w) = (inner ℝ (x * w) (z * y) : ℝ) := real_inner_comm _ _
  have h5 : inner ℝ z x = (inner ℝ x z : ℝ) := real_inner_comm _ _
  simp only [add_mul, inner_add_left, inner_add_right] at h1
  linear_combination h1 - h2 - h3 - h4 + inner ℝ y w * h5

lemma inner_one_one : (inner ℝ (1 : Oct) 1 : ℝ) = 1 := by
  rw [inner_def, ip, one_fst, one_snd]; simp [qip]

/-- The octonions are not associative. -/
theorem not_assoc : ∃ x y z : Oct, (x * y) * z ≠ x * (y * z) := by
  let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let x : Oct := (i, 0)
  let y : Oct := (j, 0)
  let z : Oct := (0, 1)
  refine ⟨x, y, z, fun h => ?_⟩
  have h1 : ((x * y) * z).2 = (x * (y * z)).2 := by rw [h]
  rw [mul_snd, mul_snd, mul_snd x, mul_fst, mul_fst, mul_snd y] at h1
  have h2 := congrArg (fun x : ℍ[ℝ] => x.imK) h1
  norm_num [x, y, z, i, j, Quaternion.imK_mul] at h2

end

end Oct

end WeightFourDatum
