/-
"How many points can a rotation separate?", the real octonions and the three algebras
`K = ℂ ⊂ ℍ ⊂ 𝕆`.

Mathlib has no octonions. They are defined here as pairs of quaternions with the Cayley–Dickson
product `(a, b)(c, d) = (a c - d̄ b, d a + b c̄)`. `Oct.normSq_mul` proves that the norm is
multiplicative, so this is the composition algebra of dimension `8`.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import RotationSeparation.Weights

namespace RotationSeparation

open Quaternion

/-- The octonions, as pairs of quaternions: `(a, b)` stands for `a + b l`. -/
def Oct : Type := ℍ[ℝ] × ℍ[ℝ]

namespace Oct

instance : AddCommGroup Oct := inferInstanceAs (AddCommGroup (ℍ[ℝ] × ℍ[ℝ]))
noncomputable instance : Module ℝ Oct := inferInstanceAs (Module ℝ (ℍ[ℝ] × ℍ[ℝ]))
noncomputable instance : TopologicalSpace Oct :=
  inferInstanceAs (TopologicalSpace (ℍ[ℝ] × ℍ[ℝ]))
instance : T2Space Oct := inferInstanceAs (T2Space (ℍ[ℝ] × ℍ[ℝ]))

/-- The pair `(a, b)` as an octonion. -/
def mk (a b : ℍ[ℝ]) : Oct := (a, b)

/-- The first quaternion. -/
def fst (x : Oct) : ℍ[ℝ] := Prod.fst x

/-- The second quaternion. -/
def snd (x : Oct) : ℍ[ℝ] := Prod.snd x

@[ext] lemma ext {x y : Oct} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := Prod.ext h1 h2

@[simp] lemma fst_mk (a b : ℍ[ℝ]) : (mk a b).fst = a := rfl
@[simp] lemma snd_mk (a b : ℍ[ℝ]) : (mk a b).snd = b := rfl
@[simp] lemma fst_zero : (0 : Oct).fst = 0 := rfl
@[simp] lemma snd_zero : (0 : Oct).snd = 0 := rfl
@[simp] lemma fst_add (x y : Oct) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma snd_add (x y : Oct) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma fst_sub (x y : Oct) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma snd_sub (x y : Oct) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma fst_neg (x : Oct) : (-x).fst = -x.fst := rfl
@[simp] lemma snd_neg (x : Oct) : (-x).snd = -x.snd := rfl
@[simp] lemma fst_smul (r : ℝ) (x : Oct) : (r • x).fst = r • x.fst := rfl
@[simp] lemma snd_smul (r : ℝ) (x : Oct) : (r • x).snd = r • x.snd := rfl

instance : One Oct := ⟨mk 1 0⟩
@[simp] lemma fst_one : (1 : Oct).fst = 1 := rfl
@[simp] lemma snd_one : (1 : Oct).snd = 0 := rfl

/-- The Cayley–Dickson product. -/
instance : Mul Oct :=
  ⟨fun x y => mk (x.fst * y.fst - star y.snd * x.snd) (y.snd * x.fst + x.snd * star y.fst)⟩

@[simp] lemma fst_mul (x y : Oct) : (x * y).fst = x.fst * y.fst - star y.snd * x.snd := rfl
@[simp] lemma snd_mul (x y : Oct) : (x * y).snd = y.snd * x.fst + x.snd * star y.fst := rfl

instance : NonUnitalNonAssocRing Oct where
  left_distrib x y z := by ext1 <;> simp [mul_add, add_mul] <;> abel
  right_distrib x y z := by ext1 <;> simp [mul_add, add_mul] <;> abel
  zero_mul x := by ext1 <;> simp
  mul_zero x := by ext1 <;> simp

/-- The conjugation `(a, b) ↦ (ā, -b)`. -/
instance : Star Oct := ⟨fun x => mk (star x.fst) (-x.snd)⟩
@[simp] lemma fst_star (x : Oct) : (star x).fst = star x.fst := rfl
@[simp] lemma snd_star (x : Oct) : (star x).snd = -x.snd := rfl

instance : StarRing Oct where
  star_involutive x := by ext1 <;> simp
  star_mul x y := by
    ext1
    · simp
    · simp only [snd_star, snd_mul, fst_star, star_star]; noncomm_ring
  star_add x y := by ext1 <;> simp [add_comm]

/-- The real part. -/
def re (x : Oct) : ℝ := x.fst.re

@[simp] lemma re_def (x : Oct) : x.re = x.fst.re := rfl

/-- The squared norm `|a|² + |b|²`. -/
noncomputable def normSq (x : Oct) : ℝ := Quaternion.normSq x.fst + Quaternion.normSq x.snd

/-- The norm of the octonions is multiplicative. -/
theorem normSq_mul (x y : Oct) : normSq (x * y) = normSq x * normSq y := by
  simp only [normSq, fst_mul, snd_mul, Quaternion.normSq_def', Quaternion.re_sub,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- `x x̄ = |x|²`. -/
lemma mul_star_self (x : Oct) : x * star x = mk (normSq x : ℝ) 0 := by
  ext1
  · simp only [fst_mul, fst_star, snd_star, star_neg, fst_mk, normSq, Quaternion.coe_add]
    rw [Quaternion.self_mul_star, neg_mul, Quaternion.star_mul_self, sub_neg_eq_add]
  · simp

end Oct

open Oct

/-- The subalgebra `K` of the octonions: `ℂ` is spanned by `1, i`, `ℍ` by the first quaternion. -/
noncomputable def Alg.sub : Alg → Submodule ℝ Oct
  | .C => { carrier := {x | x.snd = 0 ∧ x.fst.imJ = 0 ∧ x.fst.imK = 0}
            zero_mem' := by simp
            add_mem' := fun {x y} hx hy => by
              simp only [Set.mem_ofPred_eq] at hx hy ⊢
              simp [hx, hy]
            smul_mem' := fun r x hx => by
              simp only [Set.mem_ofPred_eq] at hx ⊢
              simp [hx] }
  | .H => { carrier := {x | x.snd = 0}
            zero_mem' := by simp
            add_mem' := fun {x y} hx hy => by
              simp only [Set.mem_ofPred_eq] at hx hy ⊢
              simp [hx, hy]
            smul_mem' := fun r x hx => by
              simp only [Set.mem_ofPred_eq] at hx ⊢
              simp [hx] }
  | .O => ⊤

lemma mem_sub_C {x : Oct} : x ∈ Alg.sub .C ↔ x.snd = 0 ∧ x.fst.imJ = 0 ∧ x.fst.imK = 0 := Iff.rfl
lemma mem_sub_H {x : Oct} : x ∈ Alg.sub .H ↔ x.snd = 0 := Iff.rfl
lemma mem_sub_O (x : Oct) : x ∈ Alg.sub .O := trivial

/-- `K` is closed under the product. -/
lemma Alg.mul_mem (K : Alg) {x y : Oct} (hx : x ∈ K.sub) (hy : y ∈ K.sub) : x * y ∈ K.sub := by
  cases K with
  | C =>
    rw [mem_sub_C] at *
    simp [hx, hy]
  | H =>
    rw [mem_sub_H] at *
    simp [hx, hy]
  | O => trivial

/-- `K` is closed under conjugation. -/
lemma Alg.star_mem (K : Alg) {x : Oct} (hx : x ∈ K.sub) : star x ∈ K.sub := by
  cases K with
  | C =>
    rw [mem_sub_C] at *
    simp [hx]
  | H =>
    rw [mem_sub_H] at *
    simp [hx]
  | O => trivial

lemma Alg.one_mem (K : Alg) : (1 : Oct) ∈ K.sub := by
  cases K
  · rw [mem_sub_C]; simp
  · rw [mem_sub_H]; simp
  · trivial

end RotationSeparation
