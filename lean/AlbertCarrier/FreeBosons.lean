/-
"The Albert-Griess Carrier", Remark 5.1: for the special Jordan algebras of symmetric matrices no
second field is needed.

Let `h_1, …, h_d` be free bosons in a vertex algebra: `h_i(1) h_j = δ_{ij} 1` and `h_i(n) h_j = 0`
for `n = 0` and `n ≥ 2` (`IsFreeBosons`). For a symmetric matrix `S` let
`Y_S = ¼ ∑ S_{ij} h_i(-1) h_j`. Then `Y_S(1) Y_T = Y_{S∘T}` (`prod_one_Y`), and the antisymmetric
part of `Y_S(0) Y_T` is `⅛ ∑ [S,T]_{ij} h_i(-2) h_j` (`antisymmetric_Y`). It depends only on
`D_{S,T} = ¼ ad_{[S,T]}` (`depends_on_D`). The proofs use the commutator formula for `h_k(m)` with
the products of `∑ M_{ij} h_i(-1) h_j`.

That free bosons exist is proved in `Heisenberg.lean`.
-/
import AlbertCarrier.VertexAlgebra
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Ineq

namespace AlbertCarrier

noncomputable section

open VertexAlgebra Matrix

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [VertexAlgebra U]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `h_i`, `i ∈ ι`, are free bosons in the vertex algebra `U`. -/
structure IsFreeBosons (h : ι → U) : Prop where
  prod_one : ∀ i j, prod 1 (h i) (h j) = if i = j then vac else 0
  prod_zero : ∀ i j, prod 0 (h i) (h j) = 0
  prod_of_two_le : ∀ (n : ℤ) (i j), 2 ≤ n → prod n (h i) (h j) = 0

/-- `∑ M_{ij} h_i(n) h_j`. -/
def pair (h : ι → U) (n : ℤ) (M : Matrix ι ι ℂ) : U := ∑ i, ∑ j, M i j • prod n (h i) (h j)

/-- `Y_S = ¼ ∑ S_{ij} h_i(-1) h_j`. -/
def Y (h : ι → U) (S : Matrix ι ι ℂ) : U := (1 / 4 : ℂ) • pair h (-1) S

/-- The Jordan product `S ∘ T = ½ (ST + TS)`. -/
def jprod (S T : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 / 2 : ℂ) • (S * T + T * S)

section Pair

variable {h : ι → U}

omit [DecidableEq ι] in
lemma pair_add (n : ℤ) (M N : Matrix ι ι ℂ) : pair h n (M + N) = pair h n M + pair h n N := by
  simp only [pair, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
lemma pair_smul (n : ℤ) (z : ℂ) (M : Matrix ι ι ℂ) : pair h n (z • M) = z • pair h n M := by
  simp only [pair, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

omit [DecidableEq ι] in
lemma pair_sub (n : ℤ) (M N : Matrix ι ι ℂ) : pair h n (M - N) = pair h n M - pair h n N := by
  simp only [pair, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
/-- `∑ N_{kl} (M_{lj} h_k(n) h_j) = ∑ (NM)_{kj} h_k(n) h_j`. -/
lemma sum_right (n : ℤ) (M N : Matrix ι ι ℂ) :
    ∑ k, ∑ l, N k l • ∑ j, M l j • prod n (h k) (h j) = pair h n (N * M) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

omit [DecidableEq ι] in
/-- `∑ N_{kl} (M_{kj} h_j(n) h_l) = ∑ (MN)_{jl} h_j(n) h_l` for symmetric `M`. -/
lemma sum_left (n : ℤ) {M : Matrix ι ι ℂ} (hM : M.IsSymm) (N : Matrix ι ι ℂ) :
    ∑ k, ∑ l, N k l • ∑ j, M k j • prod n (h j) (h l) = pair h n (M * N) := by
  simp only [pair, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
  calc ∑ k, ∑ l, ∑ j, (N k l * M k j) • prod n (h j) (h l)
      = ∑ k, ∑ j, ∑ l, (N k l * M k j) • prod n (h j) (h l) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ l, (N k l * M k j) • prod n (h j) (h l) := Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ k, (M j k * N k l) • prod n (h j) (h l) :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by
            rw [mul_comm, hM.apply]

omit [DecidableEq ι] in
/-- `∑ N_{kl} (M_{lj} h_j(n) h_k) = ∑ (MN)_{jk} h_j(n) h_k` for symmetric `M` and `N`. -/
lemma sum_swap (n : ℤ) {M N : Matrix ι ι ℂ} (hM : M.IsSymm) (hN : N.IsSymm) :
    ∑ k, ∑ l, N k l • ∑ j, M l j • prod n (h j) (h k) = pair h n (M * N) := by
  rw [← sum_left n hM, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hN.apply]

end Pair

section Products

variable {h : ι → U} (H : IsFreeBosons h)

include H

omit [Fintype ι] in
/-- `[h_i(m), h_j(n)] = m δ_{ij} δ_{m+n,0}`. -/
lemma IsFreeBosons.comm (m n : ℤ) (i j : ι) (c : U) :
    prod m (h i) (prod n (h j) c) - prod n (h j) (prod m (h i) c) =
      if i = j ∧ m + n = 0 then (m : ℂ) • c else 0 := by
  rw [commutator_int m n (h i) (h j) c (N := 2) fun k hk =>
      H.prod_of_two_le k i j (by exact_mod_cast hk),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, H.prod_zero, H.prod_one, map_zero, LinearMap.zero_apply,
    smul_zero, zero_add, Ring.choose_one_right]
  by_cases hij : i = j
  · rw [ite_eq_left hij, vac_prod]
    by_cases hmn : m + n = 0
    · rw [ite_eq_left (by omega), ite_eq_left ⟨hij, hmn⟩]
    · rw [ite_eq_right (by omega), ite_eq_right fun h => hmn h.2, smul_zero]
  · rw [ite_eq_right hij, ite_eq_right fun h => hij h.1, map_zero, LinearMap.zero_apply, smul_zero]

omit [Fintype ι] in
/-- `h_k(n) (h_i(-1) h_j)` for `n ≥ 0`. -/
lemma IsFreeBosons.lower (n : ℤ) (hn : 0 ≤ n) (k i j : ι) : prod n (h k) (prod (-1) (h i) (h j)) =
    if n = 1 then (if k = j then h i else 0) + (if k = i then h j else 0) else 0 := by
  have h1 := H.comm n (-1) k i (h j)
  rw [sub_eq_iff_eq_add'] at h1
  rw [h1]
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | h2
  · rw [H.prod_zero, map_zero, zero_add, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [H.prod_one, ite_eq_left rfl]
    congr 1
    · split_ifs
      · rw [prod_vac]
      · rw [map_zero]
    · by_cases hki : k = i
      · rw [ite_eq_left hki, ite_eq_left ⟨hki, by norm_num⟩, Int.cast_one, one_smul]
      · rw [ite_eq_right hki, ite_eq_right fun h => hki h.1]
  · rw [H.prod_of_two_le n _ _ h2, map_zero, zero_add, ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-- `h_k(1) ∑ M_{ij} h_i(-1) h_j = 2 ∑ M_{kj} h_j` for symmetric `M`, and `h_k(n)` gives zero for
`n = 0` and `n ≥ 2`. -/
lemma IsFreeBosons.lower_pair (n : ℤ) (hn : 0 ≤ n) (k : ι) {M : Matrix ι ι ℂ} (hM : M.IsSymm) :
    prod n (h k) (pair h (-1) M) = if n = 1 then (2 : ℂ) • ∑ j, M k j • h j else 0 := by
  simp only [pair, map_sum, map_smul, H.lower n hn]
  split_ifs with h1
  · simp only [smul_add, Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [two_smul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [hM.apply]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ k)]
  · simp only [smul_zero, Finset.sum_const_zero]

/-- The commutator of the products of `Q = ∑ M_{ij} h_i(-1) h_j` with `h_k(-1)`:
`Q_(n) h_k(-1) c = h_k(-1) Q_(n) c + 2 ∑ M_{kj} h_j(n-2) c`. -/
lemma IsFreeBosons.pair_prod (n : ℤ) (k : ι) {M : Matrix ι ι ℂ} (hM : M.IsSymm) (c : U) :
    prod n (pair h (-1) M) (prod (-1) (h k) c) =
      prod (-1) (h k) (prod n (pair h (-1) M) c) +
        (2 : ℂ) • ∑ j, M k j • prod (n - 2) (h j) c := by
  have h1 := commutator_int (-1) n (h k) (pair h (-1) M) c (N := 2) fun m hm => by
    have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
    rw [H.lower_pair m (by omega) k hM, ite_eq_right (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.cast_zero, Nat.cast_one, H.lower_pair 0 le_rfl k hM,
    H.lower_pair 1 zero_le_one k hM, Ring.choose_one_right, map_zero, LinearMap.zero_apply,
    smul_zero, zero_add, ite_true, zero_ne_one, ite_false, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply] at h1
  rw [show -1 + n - 1 = n - 2 by ring] at h1
  push_cast at h1
  linear_combination (norm := module) -h1

/-- `Q_(n) h_l = 2 ∑ M_{lj} h_j(n-2) 1` for `n ≥ 0`. -/
lemma IsFreeBosons.pair_h (n : ℤ) (hn : 0 ≤ n) (l : ι) {M : Matrix ι ι ℂ} (hM : M.IsSymm) :
    prod n (pair h (-1) M) (h l) = (2 : ℂ) • ∑ j, M l j • prod (n - 2) (h j) vac := by
  have h1 := H.pair_prod n l hM vac
  rwa [prod_vac, prod_vac_nonneg n _ hn, map_zero, zero_add] at h1

omit [Fintype ι] in
/-- `h_k(-1) h_j(-2) 1 = h_j(-2) h_k`. -/
lemma IsFreeBosons.swap (k j : ι) :
    prod (-1) (h k) (prod (-2) (h j) vac) = prod (-2) (h j) (h k) := by
  have h1 := H.comm (-1) (-2) k j vac
  rwa [prod_vac, ite_eq_right (by omega), sub_eq_zero] at h1

lemma IsFreeBosons.pair_one_pair {M N : Matrix ι ι ℂ} (hM : M.IsSymm) :
    prod 1 (pair h (-1) M) (pair h (-1) N) = (2 : ℂ) • pair h (-1) (N * M + M * N) := by
  rw [pair_add, ← sum_right, ← sum_left _ hM,
    show pair h (-1) N = ∑ k, ∑ l, N k l • prod (-1) (h k) (h l) from rfl]
  simp only [map_sum, map_smul, H.pair_prod 1 _ hM, H.pair_h 1 zero_le_one _ hM,
    show (1 : ℤ) - 2 = -1 by norm_num, prod_vac, smul_add, Finset.sum_add_distrib]
  congr 1 <;> simp only [Finset.smul_sum, smul_smul] <;>
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun j _ => by congr 1; ring

lemma IsFreeBosons.pair_zero_pair {M N : Matrix ι ι ℂ} (hM : M.IsSymm) (hN : N.IsSymm) :
    prod 0 (pair h (-1) M) (pair h (-1) N) = (4 : ℂ) • pair h (-2) (M * N) := by
  have h4 : (4 : ℂ) • pair h (-2) (M * N) =
      (2 : ℂ) • (∑ k, ∑ l, N k l • ∑ j, M l j • prod (-2) (h j) (h k)) +
        (2 : ℂ) • ∑ k, ∑ l, N k l • ∑ j, M k j • prod (-2) (h j) (h l) := by
    rw [sum_swap (-2) hM hN, sum_left (-2) hM]
    module
  rw [h4, show pair h (-1) N = ∑ k, ∑ l, N k l • prod (-1) (h k) (h l) from rfl]
  simp only [map_sum, map_smul, H.pair_prod 0 _ hM, H.pair_h 0 le_rfl _ hM,
    show (0 : ℤ) - 2 = -2 by norm_num, H.swap, smul_add, Finset.sum_add_distrib]
  congr 1 <;> simp only [Finset.smul_sum, smul_smul] <;>
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun j _ => by congr 1; ring

/-- Remark 5.1: `Y_S(1) Y_T = Y_{S∘T}`. -/
theorem IsFreeBosons.prod_one_Y {S T : Matrix ι ι ℂ} (hS : S.IsSymm) :
    prod 1 (Y h S) (Y h T) = Y h (jprod S T) := by
  simp only [Y, map_smul, LinearMap.smul_apply]
  rw [H.pair_one_pair hS, jprod, pair_smul, add_comm (T * S)]
  module

/-- Remark 5.1: the antisymmetric part of `Y_S(0) Y_T` is `⅛ ∑ [S,T]_{ij} h_i(-2) h_j`. -/
theorem IsFreeBosons.antisymmetric_Y {S T : Matrix ι ι ℂ} (hS : S.IsSymm) (hT : T.IsSymm) :
    (1 / 2 : ℂ) • (prod 0 (Y h S) (Y h T) - prod 0 (Y h T) (Y h S)) =
      (1 / 8 : ℂ) • ∑ i, ∑ j, (S * T - T * S) i j • prod (-2) (h i) (h j) := by
  change _ = (1 / 8 : ℂ) • pair h (-2) (S * T - T * S)
  simp only [Y, map_smul, LinearMap.smul_apply]
  rw [H.pair_zero_pair hS hT, H.pair_zero_pair hT hS, pair_sub]
  module

end Products

omit [DecidableEq ι] in
/-- Remark 5.1: `D_{S,T} = S∘(T∘·) - T∘(S∘·)` is `¼ ad_{[S,T]}`. -/
theorem jordan_D (S T R : Matrix ι ι ℂ) : jprod S (jprod T R) - jprod T (jprod S R) =
    (1 / 4 : ℂ) • ((S * T - T * S) * R - R * (S * T - T * S)) := by
  have h : ∀ A B C : Matrix ι ι ℂ, jprod A (jprod B C) =
      (1 / 4 : ℂ) • (A * (B * C) + A * (C * B) + (B * C * A + C * B * A)) := fun A B C => by
    simp only [jprod, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
    module
  rw [h, h, ← smul_sub]
  congr 1
  noncomm_ring

/-- Remark 5.1: `D_{S,T}` determines `[S,T]`, for symmetric `S` and `T`. So the antisymmetric part
of `Y_S(0) Y_T` depends only on `D_{S,T}`. -/
theorem depends_on_D {h : ι → U} (H : IsFreeBosons h) {S T S' T' : Matrix ι ι ℂ} (hS : S.IsSymm)
    (hT : T.IsSymm) (hS' : S'.IsSymm) (hT' : T'.IsSymm)
    (hD : ∀ R : Matrix ι ι ℂ, R.IsSymm →
      jprod S (jprod T R) - jprod T (jprod S R) = jprod S' (jprod T' R) - jprod T' (jprod S' R)) :
    (1 / 2 : ℂ) • (prod 0 (Y h S) (Y h T) - prod 0 (Y h T) (Y h S)) =
      (1 / 2 : ℂ) • (prod 0 (Y h S') (Y h T') - prod 0 (Y h T') (Y h S')) := by
  have key : S * T - T * S = S' * T' - T' * S' := by
    let K := S * T - T * S - (S' * T' - T' * S')
    have hK : Kᵀ = -K := by
      simp only [K, Matrix.transpose_sub, Matrix.transpose_mul, hS.eq, hT.eq, hS'.eq, hT'.eq]
      abel
    have hc : ∀ R : Matrix ι ι ℂ, R.IsSymm → K * R = R * K := fun R hR => by
      have h1 := hD R hR
      rw [jordan_D, jordan_D] at h1
      have h2 := smul_right_injective _ (by norm_num : (1 / 4 : ℂ) ≠ 0) h1
      simp only [K, sub_mul, mul_sub] at h2 ⊢
      linear_combination (norm := abel) h2
    refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
    change K i j = 0
    have hsingle : (Matrix.single j j (1 : ℂ)).IsSymm := Matrix.transpose_single _ _ _
    by_cases hij : i = j
    · subst hij
      have h1 := congrFun (congrFun hK i) i
      rw [Matrix.transpose_apply, Matrix.neg_apply] at h1
      linear_combination (1 / 2 : ℂ) * h1
    · have h1 := congrFun (congrFun (hc _ hsingle) i) j
      rwa [Matrix.mul_single_apply_same, mul_one,
        Matrix.single_mul_apply_of_ne _ _ _ _ _ hij] at h1
  rw [H.antisymmetric_Y hS hT, H.antisymmetric_Y hS' hT', key]

end

end AlbertCarrier
