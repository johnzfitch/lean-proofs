/-
"Eiconal Algebras in Dimension Twenty-Six", Example 5.1 and Remark 10.3: the compositions of
dimension 1, 2, 4 and 8 that go into the hermitian model, on `k`, `k[i]`, the quaternions and the
octonions of the definite norm, over any field `k`. Each is a symmetric composition with
`P(x,y) = conj(xy)`.

The octonions are pairs of quaternions with the Cayley-Dickson product.
-/
import EiconalAlgebra.HermitianModel
import Mathlib.Algebra.Quaternion

namespace EiconalAlgebra

open Module (finrank)
open MetricAlgebra
open Quaternion

universe u

variable (k : Type u) [Field k]

/-- Rewrites the coordinates of sums, products and conjugates of quaternions. -/
local macro "quat" : tactic => `(tactic| simp only [Quaternion.re_add, Quaternion.imI_add,
  Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub,
  Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_neg, Quaternion.imI_neg,
  Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_star, Quaternion.imI_star,
  Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_mul, Quaternion.imI_mul,
  Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
  Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul])

/-! ### The compositions of dimension 1, 2 and 4 -/

/-- `P(x,y) = xy` on `k`, with norm `x²`. -/
def compOne : SymComp k k where
  n := LinearMap.mul k k
  P := LinearMap.mul k k
  symm x y := by simp only [LinearMap.mul_apply']; ring
  cyc x y z := by simp only [LinearMap.mul_apply']; ring
  left x y := by simp only [LinearMap.mul_apply', smul_eq_mul]; ring
  right x y := by simp only [LinearMap.mul_apply', smul_eq_mul]; ring

/-- `P(x,y) = conj(xy)` on `k × k = k[i]`, with norm `a² + b²`. -/
def compTwo : SymComp k (k × k) where
  n := LinearMap.mk₂ k (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  P := LinearMap.mk₂ k (fun x y => (x.1 * y.1 - x.2 * y.2, -(x.1 * y.2 + x.2 * y.1)))
    (fun x x' y => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun a x y => by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
    (fun x y y' => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun a x y => by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
  symm x y := by simp only [LinearMap.mk₂_apply]; ring
  cyc x y z := by simp only [LinearMap.mk₂_apply]; ring
  left x y := by
    ext <;> simp only [LinearMap.mk₂_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  right x y := by
    ext <;> simp only [LinearMap.mk₂_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- The standard form on the quaternions, `x₀y₀ + x₁y₁ + x₂y₂ + x₃y₃`. -/
def quatForm : LinearMap.BilinForm k ℍ[k] :=
  LinearMap.mk₂ k (fun x y => x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK)
    (fun x x' y => by quat; ring) (fun a x y => by quat; ring)
    (fun x y y' => by quat; ring) (fun a x y => by quat; ring)

variable {k}

lemma quatForm_apply (x y : ℍ[k]) : quatForm k x y =
    x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK := rfl

lemma quatForm_symm (x y : ℍ[k]) : quatForm k x y = quatForm k y x := by
  rw [quatForm_apply, quatForm_apply]; ring

/-- `x ȳ + y x̄ = 2 (x,y)` for quaternions. -/
lemma quat_mul_star (x y : ℍ[k]) :
    x * star y + y * star x = (2 * quatForm k x y) • (1 : ℍ[k]) := by
  ext <;> rw [quatForm_apply] <;> quat <;> simp <;> ring

lemma quat_star_mul (x y : ℍ[k]) :
    star x * y + star y * x = (2 * quatForm k x y) • (1 : ℍ[k]) := by
  ext <;> rw [quatForm_apply] <;> quat <;> simp <;> ring

lemma quat_star_self (x : ℍ[k]) : star x * x = quatForm k x x • (1 : ℍ[k]) := by
  ext <;> rw [quatForm_apply] <;> quat <;> simp <;> ring

lemma quat_self_star (x : ℍ[k]) : x * star x = quatForm k x x • (1 : ℍ[k]) := by
  ext <;> rw [quatForm_apply] <;> quat <;> simp <;> ring

lemma quatForm_mul_left (x y z : ℍ[k]) : quatForm k (x * y) z = quatForm k y (star x * z) := by
  rw [quatForm_apply, quatForm_apply]; quat; ring

lemma quatForm_mul_right (x y z : ℍ[k]) : quatForm k (x * y) z = quatForm k x (z * star y) := by
  rw [quatForm_apply, quatForm_apply]; quat; ring

lemma quatForm_star (x y : ℍ[k]) : quatForm k (star x) y = quatForm k x (star y) := by
  rw [quatForm_apply, quatForm_apply]; quat; ring

lemma quatForm_nondegenerate : (quatForm k).Nondegenerate := by
  have key : ∀ x : ℍ[k], (∀ y, quatForm k x y = 0) → x = 0 := by
    intro x h
    ext
    · simpa [quatForm_apply] using h ⟨1, 0, 0, 0⟩
    · simpa [quatForm_apply] using h ⟨0, 1, 0, 0⟩
    · simpa [quatForm_apply] using h ⟨0, 0, 1, 0⟩
    · simpa [quatForm_apply] using h ⟨0, 0, 0, 1⟩
  exact ⟨key, fun y h => key y fun x => by rw [quatForm_symm]; exact h x⟩

variable (k) in
/-- `P(x,y) = conj(xy)` on the quaternions of the definite norm. -/
def compFour : SymComp k ℍ[k] where
  n := quatForm k
  P := LinearMap.mk₂ k (fun x y => star (x * y))
    (fun x x' y => by rw [add_mul, star_add])
    (fun a x y => by rw [smul_mul_assoc, Quaternion.star_smul])
    (fun x y y' => by rw [mul_add, star_add])
    (fun a x y => by rw [mul_smul_comm, Quaternion.star_smul])
  symm := quatForm_symm
  cyc x y z := by
    simp only [LinearMap.mk₂_apply]
    rw [quatForm_star, quatForm_mul_right, star_mul]
  left x y := by
    simp only [LinearMap.mk₂_apply]
    rw [star_mul, star_star, ← mul_assoc, quat_star_self, smul_mul_assoc, one_mul]
  right x y := by
    simp only [LinearMap.mk₂_apply]
    rw [star_mul, star_star, mul_assoc, quat_self_star, mul_smul_comm, mul_one]

/-! ### The octonions -/

variable (k) in
/-- The octonions of the definite norm over `k`: pairs of quaternions with the Cayley-Dickson
product `(a, b)(c, d) = (ac - d̄b, da + bc̄)`. -/
def Oct : Type u := ℍ[k] × ℍ[k]

namespace Oct

instance : AddCommGroup (Oct k) := inferInstanceAs (AddCommGroup (ℍ[k] × ℍ[k]))
instance : Module k (Oct k) := inferInstanceAs (Module k (ℍ[k] × ℍ[k]))
instance : Mul (Oct k) :=
  ⟨fun x y => (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)⟩
instance : One (Oct k) := ⟨(1, 0)⟩
instance : Star (Oct k) := ⟨fun x => (star x.1, -x.2)⟩

@[ext] lemma ext {x y : Oct k} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2

lemma add_fst (x y : Oct k) : (x + y).1 = x.1 + y.1 := rfl
lemma add_snd (x y : Oct k) : (x + y).2 = x.2 + y.2 := rfl
lemma smul_fst (a : k) (x : Oct k) : (a • x).1 = a • x.1 := rfl
lemma smul_snd (a : k) (x : Oct k) : (a • x).2 = a • x.2 := rfl
lemma zero_fst : (0 : Oct k).1 = 0 := rfl
lemma zero_snd : (0 : Oct k).2 = 0 := rfl
lemma one_fst : (1 : Oct k).1 = 1 := rfl
lemma one_snd : (1 : Oct k).2 = 0 := rfl
lemma mul_fst (x y : Oct k) : (x * y).1 = x.1 * y.1 - star y.2 * x.2 := rfl
lemma mul_snd (x y : Oct k) : (x * y).2 = y.2 * x.1 + x.2 * star y.1 := rfl
lemma star_fst (x : Oct k) : (star x).1 = star x.1 := rfl
lemma star_snd (x : Oct k) : (star x).2 = -x.2 := rfl

instance : NonUnitalNonAssocRing (Oct k) :=
  { (inferInstance : AddCommGroup (Oct k)), (inferInstance : Mul (Oct k)) with
    left_distrib := fun x y z => by
      ext1 <;> simp only [mul_fst, mul_snd, add_fst, add_snd, star_add, mul_add, add_mul] <;> abel
    right_distrib := fun x y z => by
      ext1 <;> simp only [mul_fst, mul_snd, add_fst, add_snd, mul_add, add_mul] <;> abel
    zero_mul := fun x => by
      ext1 <;> simp only [mul_fst, mul_snd, zero_fst, zero_snd, mul_zero, zero_mul, sub_zero,
        add_zero]
    mul_zero := fun x => by
      ext1 <;> simp only [mul_fst, mul_snd, zero_fst, zero_snd, star_zero, mul_zero, zero_mul,
        sub_zero, add_zero] }

lemma smul_mul (a : k) (x y : Oct k) : (a • x) * y = a • (x * y) := by
  ext1 <;> simp only [mul_fst, mul_snd, smul_fst, smul_snd, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add]

lemma mul_smul (a : k) (x y : Oct k) : x * (a • y) = a • (x * y) := by
  ext1 <;> simp only [mul_fst, mul_snd, smul_fst, smul_snd, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add, Quaternion.star_smul]

lemma one_mul' (x : Oct k) : 1 * x = x := by
  ext1 <;> simp only [mul_fst, mul_snd, one_fst, one_snd, one_mul, mul_one, mul_zero, zero_mul,
    sub_zero, add_zero]

lemma mul_one' (x : Oct k) : x * 1 = x := by
  ext1 <;> simp only [mul_fst, mul_snd, one_fst, one_snd, mul_one, zero_mul, star_zero, star_one,
    sub_zero, zero_add]

lemma star_star' (x : Oct k) : star (star x) = x := by
  ext1 <;> simp only [star_fst, star_snd, star_star, neg_neg]

lemma star_add' (x y : Oct k) : star (x + y) = star x + star y := by
  ext1 <;> simp only [star_fst, star_snd, add_fst, add_snd, star_add, neg_add]

lemma star_smul' (a : k) (x : Oct k) : star (a • x) = a • star x := by
  ext1 <;> simp only [star_fst, star_snd, smul_fst, smul_snd, Quaternion.star_smul, smul_neg]

lemma star_one' : star (1 : Oct k) = 1 := by
  ext1 <;> simp only [star_fst, star_snd, one_fst, one_snd, star_one, neg_zero]

lemma star_mul' (x y : Oct k) : star (x * y) = star y * star x := by
  ext1
  · simp only [star_fst, star_snd, mul_fst, star_sub, star_mul, star_star, star_neg, neg_mul,
      mul_neg, neg_neg]
  · simp only [star_fst, star_snd, mul_snd, star_star, neg_mul, neg_add]; abel

instance : StarRing (Oct k) where
  star_involutive := star_star'
  star_mul := star_mul'
  star_add := star_add'

variable (k) in
/-- The form of the norm of the octonions, the sum of eight products of coordinates. -/
def form : LinearMap.BilinForm k (Oct k) :=
  LinearMap.mk₂ k (fun x y => quatForm k x.1 y.1 + quatForm k x.2 y.2)
    (fun x x' y => by simp only [add_fst, add_snd, map_add, LinearMap.add_apply]; ring)
    (fun a x y => by
      simp only [smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [add_fst, add_snd, map_add]; ring)
    (fun a x y => by simp only [smul_fst, smul_snd, map_smul, smul_eq_mul]; ring)

lemma form_apply (x y : Oct k) : form k x y = quatForm k x.1 y.1 + quatForm k x.2 y.2 := rfl

lemma form_symm (x y : Oct k) : form k x y = form k y x := by
  rw [form_apply, form_apply, quatForm_symm x.1, quatForm_symm x.2]

/-- `x̄ (x y) = n(x) y`. -/
lemma star_mul_mul (x y : Oct k) : star x * (x * y) = form k x x • y := by
  have h1 := quat_star_self x.1
  have h2 := quat_star_self x.2
  have h3 := quat_self_star x.1
  have h4 := quat_self_star x.2
  rw [form_apply, add_smul]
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

/-- `(y x) x̄ = n(x) y`. -/
lemma mul_mul_star (x y : Oct k) : (y * x) * star x = form k x x • y := by
  have hs : form k (star x) (star x) = form k x x := by
    rw [form_apply, form_apply, star_fst, star_snd, quatForm_star, star_star, map_neg, map_neg,
      LinearMap.neg_apply, neg_neg]
  have h := congrArg star (star_mul_mul (star x) (star y))
  rwa [star_mul', star_mul', star_star', star_star', star_smul', star_star', hs] at h

/-- `x ȳ + y x̄ = 2 n(x,y)`. -/
lemma mul_star_add (x y : Oct k) : x * star y + y * star x = (2 * form k x y) • (1 : Oct k) := by
  ext1
  · simp only [add_fst, mul_fst, star_fst, star_snd, star_neg, neg_mul, sub_neg_eq_add, smul_fst,
      one_fst, form_apply]
    have h1 := quat_mul_star x.1 y.1
    have h2 := quat_star_mul x.2 y.2
    linear_combination (norm := module) h1 + h2
  · simp only [add_snd, mul_snd, star_fst, star_snd, star_star, neg_mul, smul_snd, one_snd,
      smul_zero]
    abel

/-- `x̄ y + ȳ x = 2 n(x,y)`. -/
lemma star_mul_add (x y : Oct k) : star x * y + star y * x = (2 * form k x y) • (1 : Oct k) := by
  have h := mul_star_add (star x) (star y)
  have hs : form k (star x) (star y) = form k x y := by
    rw [form_apply, form_apply, star_fst, star_snd, star_fst, star_snd, quatForm_star, star_star,
      map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  rwa [star_star', star_star', hs] at h

/-- `n(conj(xy), z) = n(x, conj(yz))`. -/
lemma form_cyc (x y z : Oct k) : form k (star (x * y)) z = form k x (star (y * z)) := by
  have h1 : quatForm k (star (x.1 * y.1)) z.1 = quatForm k x.1 (star (y.1 * z.1)) := by
    rw [quatForm_star, quatForm_mul_right, star_mul]
  have h2 : quatForm k (star (star y.2 * x.2)) z.1 = quatForm k x.2 (y.2 * star z.1) := by
    rw [quatForm_star, quatForm_mul_left, star_star]
  have h3 : quatForm k (y.2 * x.1) z.2 = quatForm k x.1 (star (star z.2 * y.2)) := by
    rw [quatForm_mul_left, star_mul, star_star]
  have h4 : quatForm k (x.2 * star y.1) z.2 = quatForm k x.2 (z.2 * y.1) := by
    rw [quatForm_mul_right, star_star]
  simp only [form_apply, star_fst, star_snd, mul_fst, mul_snd, star_sub, map_sub, map_add, map_neg,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, h1, h2, h3, h4]
  ring

lemma form_nondegenerate : (form k).Nondegenerate := by
  have key : ∀ x : Oct k, (∀ y, form k x y = 0) → x = 0 := by
    intro x h
    ext1
    · refine quatForm_nondegenerate.1 _ fun y => ?_
      have h1 := h (y, 0)
      change quatForm k x.1 y + quatForm k x.2 0 = 0 at h1
      rwa [map_zero, add_zero] at h1
    · refine quatForm_nondegenerate.1 _ fun y => ?_
      have h1 := h (0, y)
      change quatForm k x.1 0 + quatForm k x.2 y = 0 at h1
      rwa [map_zero, zero_add] at h1
  exact ⟨key, fun y h => key y fun x => by rw [form_symm]; exact h x⟩

instance : FiniteDimensional k (Oct k) := inferInstanceAs (FiniteDimensional k (ℍ[k] × ℍ[k]))

variable (k) in
theorem finrank_eq : finrank k (Oct k) = 8 := by
  change finrank k (ℍ[k] × ℍ[k]) = 8
  rw [Module.finrank_prod, Quaternion.finrank_eq_four]

instance : Nontrivial (Oct k) :=
  Module.nontrivial_of_finrank_pos (R := k) (by rw [finrank_eq]; norm_num)

end Oct

variable (k) in
/-- `P(x,y) = conj(xy)` on the octonions. -/
def compEight : SymComp k (Oct k) where
  n := Oct.form k
  P := LinearMap.mk₂ k (fun x y => star (x * y))
    (fun x x' y => by rw [add_mul, star_add])
    (fun a x y => by rw [Oct.smul_mul, Oct.star_smul'])
    (fun x y y' => by rw [mul_add, star_add])
    (fun a x y => by rw [Oct.mul_smul, Oct.star_smul'])
  symm := Oct.form_symm
  cyc := Oct.form_cyc
  left x y := by
    simp only [LinearMap.mk₂_apply]
    rw [star_mul, star_star, Oct.star_mul_mul]
  right x y := by
    simp only [LinearMap.mk₂_apply]
    rw [star_mul, star_star, Oct.mul_mul_star]

lemma compEight_P (x y : Oct k) : (compEight k).P x y = star (x * y) := rfl

end EiconalAlgebra
