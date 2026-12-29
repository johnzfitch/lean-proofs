/-
"The Weight-Four Datum", the facts on vertex algebras used in the proof of Proposition 7.4.

A vertex algebra is defined by its products `a_(n) b`, `n ∈ ℤ`, the vacuum and the Borcherds
identity, over the real numbers. With `T u = u_(-2) vac` (the operator `L_{-1}` of the paper) it is
proved that `T` commutes with the `a_(0)`, that `(T u)_(0) = 0`, that `u_(0) v + v_(0) u` lies in
the image of `T`, and hence that the bracket `u_(0) v` satisfies the Jacobi identity modulo this
image.
-/
import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

namespace WeightFourDatum

/-- A real vertex algebra, given by its products `prod n a b = a_(n) b` and the vacuum. The axioms
are truncation, the vacuum and creation properties, and the Borcherds identity

`∑ⱼ C(m,j) (a_(r+j) b)_(m+n-j) c =
  ∑ⱼ (-1)^j C(r,j) (a_(m+r-j) (b_(n+j) c) - (-1)^r b_(n+r-j) (a_(m+j) c))`,

in which all sums are finite by truncation. -/
class VertexAlgebra (U : Type*) [AddCommGroup U] [Module ℝ U] where
  /-- The product `a_(n) b`. -/
  prod : ℤ → U →ₗ[ℝ] U →ₗ[ℝ] U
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

namespace VertexAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]

/-- The operator `L_{-1}`: `T u = u_(-2) vac`. -/
def transl : U →ₗ[ℝ] U := (prod (-2)).flip vac

lemma transl_apply (u : U) : transl u = prod (-2) u vac := rfl

/-- The commutator formula for `a_(0)`: it is a derivation of all the products. -/
lemma prod_zero (n : ℤ) (a b c : U) :
    prod 0 a (prod n b c) = prod n (prod 0 a b) c + prod n b (prod 0 a c) := by
  have h := borcherds 0 n 0 a b c
  rw [finsum_eq_single _ 0 fun j hj => by
    rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), zero_smul],
    finsum_eq_single _ 0 fun j hj => by
      rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul]] at h
  simp only [Ring.choose_zero_right, pow_zero, mul_one, one_smul, Nat.cast_zero, zero_add, add_zero,
    sub_zero, Int.negOnePow_zero, Units.val_one] at h
  rw [h, sub_add_cancel]

/-- `a_(0)` commutes with `L_{-1}`. -/
lemma prod_zero_transl (a b : U) : prod 0 a (transl b) = transl (prod 0 a b) := by
  rw [transl_apply, prod_zero, prod_vac_nonneg 0 a le_rfl, map_zero, add_zero, transl_apply]

/-- `(L_{-1} a)_(n) = -n a_(n-1)`. -/
lemma transl_prod (n : ℤ) (a c : U) : prod n (transl a) c = -(n • prod (n - 1) a c) := by
  have h := borcherds 0 n (-2) a vac c
  rw [finsum_eq_single _ 0 fun j hj => by
    rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), zero_smul]] at h
  have hc : ∀ j : ℕ, (-1 : ℤ) ^ j * Ring.choose (-2 : ℤ) j = j + 1 := fun j => by
    rw [Ring.choose_neg, show (2 + (j : ℤ) - 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      Ring.choose_natCast, Nat.choose_succ_self_right, Units.smul_def, Int.coe_negOnePow_natCast,
      smul_eq_mul, ← mul_assoc, ← mul_pow]
    simp
  have he : ((-2 : ℤ).negOnePow : ℤ) = 1 := by
    rw [Int.negOnePow_even (-2) (by decide)]; rfl
  simp only [Ring.choose_zero_right, one_smul, Nat.cast_zero, zero_add, add_zero, sub_zero, hc, he,
    vac_prod] at h
  rw [transl_apply, h]
  rcases lt_trichotomy n 0 with hn | hn | hn
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, n = -1 - j := ⟨(-1 - n).toNat, by omega⟩
    rw [finsum_eq_single _ j fun i hi => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), map_zero, sub_zero, smul_zero],
      ite_eq_left (by omega), ite_eq_right (by omega), sub_zero,
      show (-2 - (j : ℤ)) = n - 1 by omega,
      show (j : ℤ) + 1 = -n by omega, neg_smul]
  · subst hn
    rw [finsum_eq_zero_of_forall_eq_zero fun i => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), map_zero, sub_zero, smul_zero],
      zero_smul, neg_zero]
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, n = j + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [finsum_eq_single _ j fun i hi => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), map_zero, sub_zero, smul_zero],
      ite_eq_right (by omega), ite_eq_left (by omega), map_zero, zero_sub, smul_neg,
      show (j : ℤ) = n - 1 by omega, sub_add_cancel]

/-- `(L_{-1} a)_(0) = 0`. -/
lemma transl_prod_zero (a c : U) : prod 0 (transl a) c = 0 := by
  rw [transl_prod, zero_smul, neg_zero]

/-- `a_(-k-2) vac` lies in the image of `L_{-1}`. -/
lemma prod_vac_mem (k : ℕ) (a : U) :
    prod (-(k : ℤ) - 2) a vac ∈ LinearMap.range (transl : U →ₗ[ℝ] U) := by
  induction k generalizing a with
  | zero => exact ⟨a, by rw [transl_apply]; simp⟩
  | succ k ih =>
    have h := transl_prod (-(k : ℤ) - 2) a (vac : U)
    have h1 := ih (transl a)
    rw [h, ← neg_smul, show -(k : ℤ) - 2 - 1 = -((k + 1 : ℕ) : ℤ) - 2 by push_cast; ring,
      ← Int.cast_smul_eq_zsmul ℝ] at h1
    have h2 := Submodule.smul_mem _ ((-(-(k : ℤ) - 2) : ℤ) : ℝ)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (by
      rw [Int.cast_ne_zero]; omega), one_smul] at h2

/-- Skew-symmetry modulo the image of `L_{-1}`: `a_(0) b ≡ -b_(0) a`. -/
lemma skew_mod (a b : U) :
    prod 0 a b + prod 0 b a ∈ LinearMap.range (transl : U →ₗ[ℝ] U) := by
  have h := borcherds (-1) 0 0 a b (vac : U)
  rw [finsum_eq_single (fun j : ℕ => ((-1) ^ j * Ring.choose (0 : ℤ) j) • _) 0 fun j hj => by
      rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul]] at h
  simp only [Ring.choose_zero_right, pow_zero, mul_one, one_smul, Nat.cast_zero, zero_add, add_zero,
    sub_zero, Int.negOnePow_zero, Units.val_one, prod_vac, prod_vac_nonneg 0 _ le_rfl, map_zero,
    zero_sub] at h
  set S := LinearMap.range (transl : U →ₗ[ℝ] U)
  obtain ⟨N, hN⟩ := truncation a b
  have hfin : Function.HasFiniteSupport fun j : ℕ =>
      Ring.choose (-1 : ℤ) j • prod (-1 - j) (prod j a b) (vac : U) := by
    refine (Set.finite_lt_nat N.toNat).subset fun j hj => ?_
    by_contra hlt
    refine hj ?_
    change Ring.choose (-1 : ℤ) j • prod (-1 - j) (prod j a b) (vac : U) = 0
    rw [hN j (by simp only [Set.mem_ofPred_eq] at hlt; omega), map_zero, LinearMap.zero_apply,
      smul_zero]
  have h1 := congrArg (S.mkQ : U →+ U ⧸ S) h
  rw [AddMonoidHom.map_finsum _ hfin, finsum_eq_single _ 0 fun j hj => by
    refine (Submodule.Quotient.mk_eq_zero _).2 (zsmul_mem ?_ _)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have := prod_vac_mem k (prod ((k + 1 : ℕ) : ℤ) a b)
    rwa [show -(k : ℤ) - 2 = -1 - ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this] at h1
  simp only [Ring.choose_zero_right, one_smul, Nat.cast_zero, sub_zero, prod_vac] at h1
  rw [← sub_neg_eq_add]
  exact (Submodule.Quotient.eq _).1 h1

lemma prod_zero_mem (a : U) {u : U} (hu : u ∈ LinearMap.range (transl : U →ₗ[ℝ] U)) :
    prod 0 a u ∈ LinearMap.range (transl : U →ₗ[ℝ] U) := by
  obtain ⟨v, rfl⟩ := hu
  exact ⟨prod 0 a v, (prod_zero_transl a v).symm⟩

/-- The Jacobi identity for `a_(0) b` modulo the image of `L_{-1}`. -/
theorem jacobi_mod (a b c : U) : prod 0 (prod 0 a b) c + prod 0 (prod 0 b c) a +
    prod 0 (prod 0 c a) b ∈ LinearMap.range (transl : U →ₗ[ℝ] U) := by
  have h1 : prod 0 (prod 0 a b) c = prod 0 a (prod 0 b c) - prod 0 b (prod 0 a c) := by
    rw [prod_zero 0 a b c, add_sub_cancel_right]
  have h2 := skew_mod (prod 0 b c) a
  have h3 := skew_mod (prod 0 c a) b
  have h4 := prod_zero_mem b (skew_mod c a)
  rw [map_add] at h4
  have h5 := sub_mem (add_mem h2 h3) h4
  rw [h1]
  convert h5 using 1
  abel

end VertexAlgebra

end WeightFourDatum
