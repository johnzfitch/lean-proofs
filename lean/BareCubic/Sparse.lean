/-
Integer matrices of size 27 as lists of entries, for the computations with the root vectors of `E₆`
in `RootTables.lean`.

An entry `(j, i, c)` stands for the matrix with the coefficient `c` in column `j` and row `i`, so
for the operator `e_j ↦ c e_i`. The product and the bracket of two lists are lists, and a list is
the zero matrix if the sum of its entries at each of its own places is zero. So an identity between
brackets is a finite computation with integers. `op k l` is the operator on `k²⁷`.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace BareCubic

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A matrix of size 27 with integer entries as a list of entries `(j, i, c)`: `c` in column `j` and
row `i`. -/
abbrev Sparse := List (Fin 27 × Fin 27 × ℤ)

/-- The coefficient in row `i` and column `j`. -/
def coef (l : Sparse) (i j : Fin 27) : ℤ :=
  (l.map fun p => if p.2.1 = i ∧ p.1 = j then p.2.2 else 0).sum

/-- The multiple of a matrix. -/
def scale (c : ℤ) (l : Sparse) : Sparse := l.map fun p => (p.1, p.2.1, c * p.2.2)

/-- The product of two matrices. -/
def mulS (l m : Sparse) : Sparse :=
  l.flatMap fun p => (m.filter fun q => q.2.1 = p.1).map fun q => (q.1, p.2.1, p.2.2 * q.2.2)

/-- The commutator of two matrices. -/
def br (l m : Sparse) : Sparse := mulS l m ++ scale (-1) (mulS m l)

/-- The matrix is zero: the coefficient at the place of each entry of the list is zero. -/
def IsZeroS (l : Sparse) : Prop := ∀ p ∈ l, coef l p.2.1 p.1 = 0

instance (l : Sparse) : Decidable (IsZeroS l) := inferInstanceAs (Decidable (∀ p ∈ l, _))

lemma coef_nil (i j : Fin 27) : coef [] i j = 0 := rfl

lemma coef_cons (p : Fin 27 × Fin 27 × ℤ) (l : Sparse) (i j : Fin 27) :
    coef (p :: l) i j = (if p.2.1 = i ∧ p.1 = j then p.2.2 else 0) + coef l i j := rfl

lemma coef_append (l m : Sparse) (i j : Fin 27) : coef (l ++ m) i j = coef l i j + coef m i j := by
  simp [coef]

lemma coef_scale (c : ℤ) (l : Sparse) (i j : Fin 27) : coef (scale c l) i j = c * coef l i j := by
  induction l with
  | nil => simp [scale, coef]
  | cons p l h =>
    change coef ((p.1, p.2.1, c * p.2.2) :: scale c l) i j = _
    rw [coef_cons, coef_cons, h, mul_add]
    congr 1
    split_ifs <;> simp

lemma coef_mulS (l m : Sparse) (i j : Fin 27) :
    coef (mulS l m) i j = ∑ s, coef l i s * coef m s j := by
  have h1 : ∀ (p : Fin 27 × Fin 27 × ℤ),
      coef ((m.filter fun q => q.2.1 = p.1).map fun q => (q.1, p.2.1, p.2.2 * q.2.2)) i j =
        if p.2.1 = i then p.2.2 * coef m p.1 j else 0 := by
    intro p
    induction m with
    | nil => simp [coef]
    | cons q m h =>
      rw [coef_cons, List.filter_cons]
      by_cases h2 : q.2.1 = p.1
      · rw [ite_eq_left (by simpa using h2), List.map_cons, coef_cons, h]
        by_cases h3 : p.2.1 = i <;> by_cases h4 : q.1 = j <;> simp [h2, h3, h4, mul_add]
      · rw [ite_eq_right (by simpa using h2), h]
        simp [h2]
  induction l with
  | nil => simp [mulS, coef]
  | cons p l h =>
    change coef ((m.filter fun q => q.2.1 = p.1).map (fun q => (q.1, p.2.1, p.2.2 * q.2.2)) ++
      mulS l m) i j = _
    rw [coef_append, h1, h]
    simp only [coef_cons, add_mul, Finset.sum_add_distrib]
    congr 1
    by_cases h3 : p.2.1 = i <;> simp [h3]

lemma IsZeroS.coef_eq {l : Sparse} (h : IsZeroS l) (i j : Fin 27) : coef l i j = 0 := by
  by_cases h1 : ∃ p ∈ l, p.2.1 = i ∧ p.1 = j
  · obtain ⟨p, hp, rfl, rfl⟩ := h1
    exact h p hp
  · push Not at h1
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact ite_eq_right fun h2 => h1 p hp h2.1 h2.2

section Operators

variable (k : Type*) [Field k]

/-- The operator on `k²⁷` with the matrix `l`. -/
def op (l : Sparse) : Module.End k (Fin 27 → k) :=
  Matrix.toLin' (Matrix.of fun i j => (coef l i j : k))

variable {k}

lemma op_apply_eq (l : Sparse) (x : Fin 27 → k) (i : Fin 27) :
    op k l x i = ∑ j, (coef l i j : k) * x j := rfl

lemma op_apply (l : Sparse) (x : Fin 27 → k) (i : Fin 27) :
    op k l x i = (l.map fun p => if p.2.1 = i then (p.2.2 : k) * x p.1 else 0).sum := by
  rw [op_apply_eq]
  induction l with
  | nil => simp [coef]
  | cons p l h =>
    simp only [coef_cons, Int.cast_add, add_mul, Finset.sum_add_distrib, List.map_cons,
      List.sum_cons, h]
    congr 1
    by_cases h3 : p.2.1 = i <;> simp [h3]

lemma op_single (l : Sparse) (i j : Fin 27) : op k l (Pi.single j 1) i = (coef l i j : k) := by
  simp [op_apply_eq, Pi.single_apply]

lemma op_ext {l m : Sparse} (h : ∀ i j, coef l i j = coef m i j) : op k l = op k m := by
  rw [op, op]
  congr 1
  ext i j
  simp [h]

lemma op_append (l m : Sparse) : op k (l ++ m) = op k l + op k m := by
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [LinearMap.add_apply, Pi.add_apply, op_apply, op_apply, op_apply, List.map_append,
    List.sum_append]

lemma op_scale (c : ℤ) (l : Sparse) : op k (scale c l) = c • op k l := by
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, op_apply_eq, op_apply_eq, zsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [coef_scale, Int.cast_mul, mul_assoc]

lemma op_mulS (l m : Sparse) : op k (mulS l m) = op k l * op k m := by
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [Module.End.mul_apply, op_apply_eq, op_apply_eq]
  simp only [op_apply_eq, coef_mulS, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

lemma op_br (l m : Sparse) : op k (br l m) = ⁅op k l, op k m⁆ := by
  rw [br, op_append, op_scale, op_mulS, op_mulS, neg_smul, one_smul, ← sub_eq_add_neg, Ring.lie_def]

/-- A bracket is computed by lists. -/
lemma lie_op {A B C : Sparse} {c : ℤ} (h : IsZeroS (br A B ++ scale (-c) C)) :
    ⁅op k A, op k B⁆ = c • op k C := by
  have h1 : op k (br A B ++ scale (-c) C) = op k [] := op_ext fun i j => h.coef_eq i j
  have h2 : op k ([] : Sparse) = 0 := LinearMap.ext fun x => funext fun i => by simp [op_apply]
  rw [op_append, op_scale, op_br, h2, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h1
  exact h1

end Operators

end BareCubic
