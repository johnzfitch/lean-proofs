/-
"The Weight-Four Datum", facts on vertex algebras used for Proposition 3.1 and Lemma 4.1. They are
in the textbooks that the paper cites; here they are derived from the Borcherds identity in the
definition of `VertexAlgebra`. With `T = L_{-1}`, that is `T u = u_(-2) vac`:

* `T` is a derivation of all the products, and `a_(-1-j) vac = T^j a / j!`;
* the commutator formula `a_(m) b_(n) c - b_(n) a_(m) c = ∑ⱼ C(m,j) (a_(j) b)_(m+n-j) c`;
* the formula for the products of `a_(-1) b`;
* skew-symmetry, `b_(n) a = -(-1)^n ∑ⱼ (-1)^j / j! T^j (a_(n+j) b)`;
* if `T u = 0`, then `u_(n) = 0` for `n ≠ -1`, and `u` is zero as soon as `w_(1) u = r u` for some
  `w` and some `r ≠ 0` (`eq_zero_of_transl_eq_zero`). For a conformal vector `w` the number `r` is
  the weight of `u`, so a vector of nonzero weight with `L_{-1} u = 0` is zero.
-/
import WeightFourDatum.VertexAlgebra
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp

namespace WeightFourDatum

namespace VertexAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]

@[simp] lemma transl_vac : transl (vac : U) = 0 := by rw [transl_apply, vac_prod]; rfl

/-- `a_(-1-j) vac = T^j a / j!`. -/
lemma prod_vac_neg (j : ℕ) (a : U) :
    prod (-1 - (j : ℤ)) a vac = ((j.factorial : ℝ)⁻¹) • (transl ^ j) a := by
  induction j generalizing a with
  | zero => simp [prod_vac]
  | succ j ih =>
    have h := transl_prod (-1 - (j : ℤ)) a (vac : U)
    rw [ih, ← neg_smul, ← Int.cast_smul_eq_zsmul ℝ,
      show (-1 - (j : ℤ) - 1) = -1 - ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((-(-1 - (j : ℤ)) : ℤ) : ℝ) = (j : ℝ) + 1 by push_cast; ring] at h
    have hj : (j : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    rw [pow_succ, Module.End.mul_apply, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul, h,
      smul_smul, show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; rfl, inv_mul_cancel₀ hj,
      one_smul]

/-- `T` is a derivation of all the products. -/
lemma transl_prod_right (n : ℤ) (a b : U) :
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

/-- The commutator formula. The sum goes over `j < N` if `a_(k) b = 0` for `k ≥ N`. -/
lemma commutator (m n : ℤ) (a b c : U) {N : ℕ} (hN : ∀ k : ℤ, N ≤ k → prod k a b = 0) :
    prod m a (prod n b c) = prod n b (prod m a c) +
      ∑ j ∈ Finset.range N, ((Ring.choose m j : ℤ) : ℝ) • prod (m + n - j) (prod j a b) c := by
  have h := borcherds m n 0 a b c
  rw [finsum_eq_single (fun j : ℕ => ((-1) ^ j * Ring.choose (0 : ℤ) j) • _) 0 fun j hj => by
      rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul],
    finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun j hj => ?_] at h
  · simp only [Ring.choose_zero_right, pow_zero, mul_one, one_smul, Nat.cast_zero, zero_add,
      add_zero, sub_zero, Int.negOnePow_zero, Units.val_one] at h
    rw [← sub_eq_iff_eq_add', ← h]
    exact Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm
  · simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    refine hj ?_
    change _ • _ = _
    rw [zero_add, hN _ (by omega), map_zero, LinearMap.zero_apply, smul_zero]

/-- The products of `a_(-1) b`:
`(a_(-1) b)_(n) c = ∑ⱼ (a_(-1-j) b_(n+j) c + b_(n-1-j) a_(j) c)`. The sum goes over `j < N` if
`b_(k) c = 0` for `k ≥ n + N` and `a_(k) c = 0` for `k ≥ N`. -/
lemma normal_prod (n : ℤ) (a b c : U) {N : ℕ} (hb : ∀ k : ℤ, n + N ≤ k → prod k b c = 0)
    (ha : ∀ k : ℤ, N ≤ k → prod k a c = 0) :
    prod n (prod (-1) a b) c = ∑ j ∈ Finset.range N,
      (prod (-1 - j) a (prod (n + j) b c) + prod (n - 1 - j) b (prod j a c)) := by
  have h := borcherds 0 n (-1) a b c
  have hc : ∀ j : ℕ, (-1 : ℤ) ^ j * Ring.choose (-1 : ℤ) j = 1 := fun j => by
    rw [Ring.choose_neg, show (1 + (j : ℤ) - 1) = (j : ℤ) by ring, Ring.choose_natCast,
      Nat.choose_self, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul, Nat.cast_one,
      mul_one, ← mul_pow]
    simp
  have he : ((-1 : ℤ).negOnePow : ℤ) = -1 := by
    rw [Int.negOnePow_odd (-1) (by decide)]; rfl
  rw [finsum_eq_single _ 0 fun j hj => by
      rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), zero_smul],
    finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun j hj => ?_] at h
  · simp only [Ring.choose_zero_right, one_smul, Nat.cast_zero, zero_add, add_zero, sub_zero, hc,
      he, neg_smul, sub_neg_eq_add] at h
    exact h
  · simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    refine hj ?_
    change _ • _ = _
    rw [hb _ (by omega), ha _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]

end VertexAlgebra

open VertexAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]

/-- Skew-symmetry, `b_(n) a = -(-1)^n ∑ⱼ (-1)^j / j! T^j (a_(n+j) b)`, where the sum goes over
`j < N` if `a_(k) b = 0` for `k ≥ n + N`. -/
theorem VertexAlgebra.skew (n : ℤ) (a b : U) {N : ℕ} (hN : ∀ k : ℤ, n + N ≤ k → prod k a b = 0) :
    prod n b a = -((n.negOnePow : ℤ) • ∑ j ∈ Finset.range N,
      ((-1) ^ j / (j.factorial : ℝ)) • (transl ^ j) (prod (n + j) a b)) := by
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
        ((-1) ^ j / (j.factorial : ℝ)) • (transl ^ j) (prod (n + j) a b) := fun j _ => by
      have h2 : Ring.choose (-1 : ℤ) j = (-1) ^ j := by
        rw [Ring.choose_neg, show (1 + (j : ℤ) - 1) = (j : ℤ) by ring, Ring.choose_natCast,
          Nat.choose_self, Units.smul_def, Int.coe_negOnePow_natCast]
        simp
      rw [h2, prod_vac_neg, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, div_eq_mul_inv]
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

/-- If `T u = 0`, then `u_(n) = 0` for all `n ≠ -1`. -/
lemma VertexAlgebra.prod_eq_zero_of_transl {u : U} (hu : transl u = 0) {n : ℤ} (hn : n ≠ -1)
    (c : U) : prod n u c = 0 := by
  have h := transl_prod (n + 1) u c
  rw [hu, map_zero, LinearMap.zero_apply, zero_eq_neg, add_sub_cancel_right,
    ← Int.cast_smul_eq_zsmul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 (by omega))

/-- If `T u = 0`, then `w_(n) u = 0` for all `w` and all `n ≥ 0`. -/
theorem VertexAlgebra.prod_eq_zero_of_transl' {u : U} (hu : transl u = 0) {n : ℤ} (hn : 0 ≤ n)
    (w : U) : prod n w u = 0 := by
  rw [skew n u w (N := 0) fun k hk => prod_eq_zero_of_transl hu (by omega) w]
  simp

/-- The reason why the **273** occurs in Lemma 4.1. Let `T u = 0` and `w_(1) u = r u` with `r ≠ 0`.
Then `u = 0`. If `w` is a conformal vector, `w_(1) = L_0`, this says that a vector of nonzero weight
with `L_{-1} u = 0` is zero. -/
theorem VertexAlgebra.eq_zero_of_transl_eq_zero {u w : U} {r : ℝ} (hr : r ≠ 0)
    (hw : prod 1 w u = r • u) (hu : transl u = 0) : u = 0 := by
  rw [prod_eq_zero_of_transl' hu zero_le_one] at hw
  exact (smul_eq_zero.1 hw.symm).resolve_left hr

end WeightFourDatum
