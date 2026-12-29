/-
"The Albert-Griess Carrier", the facts on vertex algebras that the paper cites from the textbooks.

A vertex algebra over the complex numbers is given by its products `a_(n) b`, the vacuum and the
Borcherds identity. From this are derived: `∂` is a derivation of the products,
`(∂a)_(n) = -n a_(n-1)`, the commutator formula, and skew-symmetry

  `b_(n) a = -(-1)^n ∑ⱼ (-1)^j / j! ∂^j (a_(n+j) b)`.

`skew_sum` and `skew_zero` are the case `n = 0`.

A complex vertex algebra is a real one in the sense of `WeightFourDatum.VertexAlgebra` (`toReal`),
and the formulas proved there are used.
-/
import WeightFourDatum.VertexAlgebra
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace AlbertCarrier

/-- A vertex algebra over `ℂ`, given by its products `prod n a b = a_(n) b` and the vacuum. The
axioms are truncation, the vacuum and creation properties, and the Borcherds identity

`∑ⱼ C(m,j) (a_(r+j) b)_(m+n-j) c =
  ∑ⱼ (-1)^j C(r,j) (a_(m+r-j) (b_(n+j) c) - (-1)^r b_(n+r-j) (a_(m+j) c))`,

in which all sums are finite by truncation. All vectors are even. -/
class VertexAlgebra (U : Type*) [AddCommGroup U] [Module ℂ U] where
  /-- The product `a_(n) b`. -/
  prod : ℤ → U →ₗ[ℂ] U →ₗ[ℂ] U
  /-- The vacuum. -/
  vac : U
  truncation : ∀ a b : U, ∃ N : ℤ, ∀ n, N ≤ n → prod n a b = 0
  vac_prod : ∀ (n : ℤ) (a : U), prod n vac a = if n = -1 then a else 0
  prod_vac : ∀ a : U, prod (-1) a vac = a
  prod_vac_nonneg : ∀ (n : ℤ) (a : U), 0 ≤ n → prod n a vac = 0
  borcherds : ∀ (m n r : ℤ) (a b c : U),
    ∑ᶠ j : ℕ, Ring.choose m j • prod (m + n - j) (prod (r + j) a b) c =
      ∑ᶠ j : ℕ, ((-1) ^ j * Ring.choose r j) •
        (prod (m + r - j) a (prod (n + j) b c) -
          (r.negOnePow : ℤ) • prod (n + r - j) b (prod (m + j) a c))

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- A complex vertex algebra is a real vertex algebra. -/
@[instance_reducible] def VertexAlgebra.toReal [VertexAlgebra U] :
    WeightFourDatum.VertexAlgebra U where
  prod n := (LinearMap.restrictScalarsₗ ℝ ℂ U U ℝ) ∘ₗ (prod n).restrictScalars ℝ
  vac := vac
  truncation := truncation
  vac_prod := vac_prod
  prod_vac := prod_vac
  prod_vac_nonneg := prod_vac_nonneg
  borcherds := borcherds

variable [VertexAlgebra U]

/-- The operator `∂ = L_{-1}`: `∂u = u_(-2) vac`. -/
def VertexAlgebra.transl : U →ₗ[ℂ] U := (prod (-2)).flip vac

lemma VertexAlgebra.transl_apply (u : U) : transl u = prod (-2) u vac := rfl

/-- The commutator formula for `a_(0)`: it is a derivation of all the products. -/
lemma VertexAlgebra.prod_zero (n : ℤ) (a b c : U) :
    prod 0 a (prod n b c) = prod n (prod 0 a b) c + prod n b (prod 0 a c) :=
  letI := toReal (U := U)
  WeightFourDatum.VertexAlgebra.prod_zero n a b c

/-- `a_(0)` commutes with `∂`. -/
lemma VertexAlgebra.prod_zero_transl (a b : U) : prod 0 a (transl b) = transl (prod 0 a b) :=
  letI := toReal (U := U)
  WeightFourDatum.VertexAlgebra.prod_zero_transl a b

/-- `(∂a)_(n) = -n a_(n-1)`. -/
lemma VertexAlgebra.transl_prod (n : ℤ) (a c : U) : prod n (transl a) c = -(n • prod (n - 1) a c) :=
  letI := toReal (U := U)
  WeightFourDatum.VertexAlgebra.transl_prod n a c

/-- `(∂a)_(0) = 0`. -/
lemma VertexAlgebra.transl_prod_zero (a c : U) : prod 0 (transl a) c = 0 := by
  rw [transl_prod, zero_smul, neg_zero]

@[simp] lemma VertexAlgebra.transl_vac : transl (vac : U) = 0 := by rw [transl_apply, vac_prod]; rfl

/-- `a_(-1-j) vac = ∂^j a / j!`. -/
lemma VertexAlgebra.prod_vac_neg (j : ℕ) (a : U) :
    prod (-1 - (j : ℤ)) a vac = ((j.factorial : ℂ)⁻¹) • (transl ^ j) a := by
  induction j generalizing a with
  | zero => simp [prod_vac]
  | succ j ih =>
    have h := transl_prod (-1 - (j : ℤ)) a (vac : U)
    rw [ih, ← neg_smul, ← Int.cast_smul_eq_zsmul ℂ,
      show (-1 - (j : ℤ) - 1) = -1 - ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((-(-1 - (j : ℤ)) : ℤ) : ℂ) = (j : ℂ) + 1 by push_cast; ring] at h
    have hj : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    rw [pow_succ, Module.End.mul_apply, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul, h,
      smul_smul, show ((j + 1 : ℕ) : ℂ) = (j : ℂ) + 1 by push_cast; rfl, inv_mul_cancel₀ hj,
      one_smul]

/-- `∂` is a derivation of all the products. -/
lemma VertexAlgebra.transl_prod_right (n : ℤ) (a b : U) :
    transl (prod n a b) = prod n (transl a) b + prod n a (transl b) := by
  have h := borcherds 0 (-2) n a b (vac : U)
  rw [finsum_eq_single _ 0 fun j hj => by
    rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), zero_smul],
    finsum_eq_sum_of_support_subset (s := Finset.range 2) _ fun j hj => ?_] at h
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Ring.choose_zero_right, pow_zero,
      mul_one, one_smul, Nat.cast_zero, zero_add, add_zero, sub_zero, pow_one, Nat.cast_one,
      Ring.choose_one_right, show (-2 + 1 : ℤ) = -1 from rfl, prod_vac,
      prod_vac_nonneg 0 _ le_rfl, prod_vac_nonneg 1 _ zero_le_one, map_zero, smul_zero] at h
    rw [transl_apply, h, transl_prod, transl_apply, ← neg_smul]
    simp only [neg_mul, one_mul]
    abel
  · simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    refine hj ?_
    change _ • _ = _
    rw [prod_vac_nonneg _ _ (by omega : (0 : ℤ) ≤ -2 + j),
      prod_vac_nonneg _ _ (by omega : (0 : ℤ) ≤ 0 + j), map_zero, map_zero, smul_zero, sub_zero,
      smul_zero]

/-- The commutator formula
`a_(m) b_(n) c - b_(n) a_(m) c = ∑ⱼ C(m,j) (a_(j) b)_(m+n-j) c`; for `m ≥ 0` the sum ends at `m`. -/
lemma VertexAlgebra.commutator (m : ℕ) (n : ℤ) (a b c : U) :
    prod m a (prod n b c) - prod n b (prod m a c) =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) • prod (m + n - j) (prod j a b) c := by
  have h := borcherds (m : ℤ) n 0 a b c
  rw [finsum_eq_single (fun j : ℕ => ((-1) ^ j * Ring.choose (0 : ℤ) j) • _) 0 fun j hj => by
      rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul],
    finsum_eq_sum_of_support_subset (s := Finset.range (m + 1)) _ fun j hj => ?_] at h
  · simp only [Ring.choose_zero_right, pow_zero, mul_one, one_smul, Nat.cast_zero, zero_add,
      add_zero, sub_zero, Int.negOnePow_zero, Units.val_one, Ring.choose_natCast] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_natCast]
  · simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    refine hj ?_
    change _ • _ = _
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

/-- The commutator formula for any integer `m`: the sum goes over `j < N` if `a_(k) b = 0` for
`k ≥ N`. -/
lemma VertexAlgebra.commutator_int (m n : ℤ) (a b c : U) {N : ℕ}
    (hN : ∀ k : ℤ, N ≤ k → prod k a b = 0) :
    prod m a (prod n b c) - prod n b (prod m a c) =
      ∑ j ∈ Finset.range N, ((Ring.choose m j : ℤ) : ℂ) • prod (m + n - j) (prod j a b) c := by
  have h := borcherds m n 0 a b c
  rw [finsum_eq_single (fun j : ℕ => ((-1) ^ j * Ring.choose (0 : ℤ) j) • _) 0 fun j hj => by
      rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul],
    finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun j hj => ?_] at h
  · simp only [Ring.choose_zero_right, pow_zero, mul_one, one_smul, Nat.cast_zero, zero_add,
      add_zero, sub_zero, Int.negOnePow_zero, Units.val_one] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul ℂ _ _).symm
  · simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    refine hj ?_
    change _ • _ = _
    rw [zero_add, hN _ (by omega), map_zero, LinearMap.zero_apply, smul_zero]

/-- Skew-symmetry, `b_(n) a = -(-1)^n ∑ⱼ (-1)^j / j! ∂^j (a_(n+j) b)`, where the sum goes over
`j < N` if `a_(k) b = 0` for `k ≥ n + N`. -/
theorem VertexAlgebra.skew (n : ℤ) (a b : U) {N : ℕ} (hN : ∀ k : ℤ, n + N ≤ k → prod k a b = 0) :
    prod n b a = -((n.negOnePow : ℤ) • ∑ j ∈ Finset.range N,
      ((-1) ^ j / (j.factorial : ℂ)) • (transl ^ j) (prod (n + j) a b)) := by
  have h := borcherds (-1) 0 n a b (vac : U)
  rw [finsum_eq_single (fun j : ℕ => ((-1) ^ j * Ring.choose n j) • _) 0 fun j hj => by
      rw [prod_vac_nonneg _ _ (by omega : (0 : ℤ) ≤ 0 + j),
        prod_vac_nonneg _ _ (by omega : (0 : ℤ) ≤ -1 + j), map_zero, map_zero, smul_zero, sub_zero,
        smul_zero],
    finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun j hj => ?_] at h
  · simp only [Ring.choose_zero_right, pow_zero, mul_one, one_smul, Nat.cast_zero, zero_add,
      add_zero, sub_zero, prod_vac, prod_vac_nonneg 0 _ le_rfl, map_zero, zero_sub] at h
    have h1 : ∀ j ∈ Finset.range N, Ring.choose (-1 : ℤ) j •
        prod (-1 - (j : ℤ)) (prod (n + j) a b) (vac : U) =
        ((-1) ^ j / (j.factorial : ℂ)) • (transl ^ j) (prod (n + j) a b) := fun j _ => by
      have h2 : Ring.choose (-1 : ℤ) j = (-1) ^ j := by
        rw [Ring.choose_neg, show (1 + (j : ℤ) - 1) = (j : ℤ) by ring, Ring.choose_natCast,
          Nat.choose_self, Units.smul_def, Int.coe_negOnePow_natCast]
        simp
      rw [h2, prod_vac_neg, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, div_eq_mul_inv]
      push_cast
      rfl
    rw [Finset.sum_congr rfl h1] at h
    rw [h, smul_neg, neg_neg, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_smul]
  · simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    refine hj ?_
    change _ • _ = _
    rw [hN _ (by omega), map_zero, LinearMap.zero_apply, smul_zero]

section Skew

open VertexAlgebra
open scoped Nat

/-- Skew-symmetry for the product `x_(0) y`. -/
lemma skew_sum (x y : U) {N : ℕ} (hN : ∀ k : ℤ, N + 1 ≤ k → prod k y x = 0) :
    prod 0 x y + prod 0 y x =
      ∑ j ∈ Finset.range N, ((-1) ^ (j + 2) / ((j + 1)! : ℂ)) •
        (transl ^ (j + 1)) (prod ((j + 1 : ℕ) : ℤ) y x) := by
  rw [skew 0 y x (N := N + 1) fun k hk => hN k (by push_cast at hk; omega),
    Finset.sum_range_succ']
  simp only [zero_add, Int.negOnePow_zero, Units.val_one, one_smul, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, Nat.cast_zero, Module.End.one_apply]
  rw [neg_add, neg_add_cancel_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← neg_smul]
  congr 1
  ring

/-- Skew-symmetry for the product `x_(0) y`, written out, when `x_(n) y = 0` for `n ≥ 4`; this
holds for fields of weight two if there are no negative weights. -/
theorem skew_zero (x y : U) (h : ∀ n, 4 ≤ n → prod n x y = 0) :
    prod 0 x y + prod 0 y x = transl (prod 1 x y) - (1 / 2 : ℂ) • transl (transl (prod 2 x y)) +
      (1 / 6 : ℂ) • transl (transl (transl (prod 3 x y))) := by
  have h1 := skew_sum y x (N := 3) fun k hk => h k (by push_cast at hk; omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, add_comm] at h1
  rw [h1]
  simp only [pow_succ, pow_zero, Module.End.mul_apply, Module.End.one_apply, Nat.factorial]
  push_cast
  norm_num
  module

end Skew

end AlbertCarrier
