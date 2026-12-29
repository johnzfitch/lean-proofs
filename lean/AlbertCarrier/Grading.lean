/-
"The Albert-Griess Carrier", weights and conformal vectors: the definitions, and the facts on them
used in Lemma 1.1, Remarks 3.1 and 3.2, Proposition 5.1 and Lemma 5.2.

A grading gives every product `u_(n) v` the weight `wt u + wt v - n - 1`. For the eigenvalues of
`ω_(1)` this formula follows from `ω_(0) = ∂` (`VertexAlgebra.weight_prod`). A vector `ω` of weight
2 is conformal if `ω_(0) = ∂`, `ω_(1)` is multiplication by the weight, and `ω_(n) ω` is `0` for
`n = 2` and `n ≥ 4` and `c/2` times the vacuum for `n = 3`. `virasoro` checks that this is the usual
definition: the operators `L_n = ω_(n+1)` satisfy the relations of the Virasoro algebra with central
charge `c`.
-/
import AlbertCarrier.VertexAlgebra
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Tactic.Ring

namespace AlbertCarrier

open VertexAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [VertexAlgebra U]

/-- A grading of a vertex algebra by integer weights. -/
structure Grading (U : Type*) [AddCommGroup U] [Module ℂ U] [VertexAlgebra U] where
  /-- The space of the vectors of weight `n`. -/
  wt : ℤ → Submodule ℂ U
  isInternal : DirectSum.IsInternal wt
  vac_mem : vac ∈ wt 0
  prod_mem : ∀ {m n : ℤ} (k : ℤ) {u v : U}, u ∈ wt m → v ∈ wt n → prod k u v ∈ wt (m + n - k - 1)

/-- `ω` is a conformal vector of central charge `c` for the given grading. -/
structure Grading.IsConformal (gr : Grading U) (ω : U) (c : ℂ) : Prop where
  mem : ω ∈ gr.wt 2
  prod_zero : ∀ u, prod 0 ω u = transl u
  prod_one : ∀ n, ∀ u ∈ gr.wt n, prod 1 ω u = (n : ℂ) • u
  prod_two : prod 2 ω ω = 0
  prod_three : prod 3 ω ω = (c / 2) • vac
  prod_ge : ∀ n, 4 ≤ n → prod n ω ω = 0

section

variable (gr : Grading U)

lemma Grading.transl_mem {n : ℤ} {u : U} (h : u ∈ gr.wt n) : transl u ∈ gr.wt (n + 1) := by
  have := gr.prod_mem (-2) h gr.vac_mem
  rwa [show n + 0 - -2 - 1 = n + 1 by ring] at this

/-- A vector that lies in two different weight spaces is zero. -/
lemma Grading.eq_zero_of_mem {m n : ℤ} (hmn : m ≠ n) {u : U} (h1 : u ∈ gr.wt m)
    (h2 : u ∈ gr.wt n) : u = 0 :=
  Submodule.disjoint_def.1 (gr.isInternal.submodule_iSupIndep.pairwiseDisjoint hmn) u h1 h2

end

/-- The formula `wt(u_(n) v) = wt(u) + wt(v) - n - 1` of Lemma 1.1, when the weights are the
eigenvalues of `ω_(1)` for a vector `ω` with `ω_(0) = ∂`. -/
theorem VertexAlgebra.weight_prod {ω u v : U} {p q : ℂ} (h0 : ∀ w, prod 0 ω w = transl w)
    (hu : prod 1 ω u = p • u) (hv : prod 1 ω v = q • v) (n : ℤ) :
    prod 1 ω (prod n u v) = (p + q - n - 1) • prod n u v := by
  have h := commutator 1 n ω u v
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  push_cast at h
  rw [hv, h0, hu, map_smul, map_smul, LinearMap.smul_apply, transl_prod,
    ← Int.cast_smul_eq_zsmul ℂ, sub_zero, add_sub_cancel_left] at h
  push_cast at h
  rw [Nat.choose_self, Nat.choose_zero_right] at h
  linear_combination (norm := (push_cast; module)) h

/-- If `∂v = 0`, then `v_(n) = 0` for all `n ≠ -1`. -/
lemma VertexAlgebra.prod_eq_zero_of_transl {v : U} (h : transl v = 0) {n : ℤ} (hn : n ≠ -1) :
    prod n v = 0 := by
  refine LinearMap.ext fun w => ?_
  have h1 := transl_prod (n + 1) v w
  rw [h, map_zero, LinearMap.zero_apply, eq_comm, neg_eq_zero, add_sub_cancel_right,
    ← Int.cast_smul_eq_zsmul ℂ] at h1
  exact (smul_eq_zero.1 h1).resolve_left (Int.cast_ne_zero.2 (by omega))

/-- If `∂v = 0`, then `u_(n) v = 0` for all `u` and all `n ≥ 0`. -/
lemma VertexAlgebra.prod_right_eq_zero_of_transl {v : U} (h : transl v = 0) {n : ℤ} (hn : 0 ≤ n)
    (u : U) : prod n u v = 0 := by
  obtain ⟨N, hN⟩ := truncation v u
  rw [skew (N := (N - n).toNat) n v u fun k hk => hN k (by omega)]
  rw [Finset.sum_eq_zero fun j _ => by
    rw [prod_eq_zero_of_transl h (by omega), LinearMap.zero_apply, map_zero, smul_zero], smul_zero,
    neg_zero]

/-- For a conformal vector `ω`: a vector `v` with `ω_(1) v = k v`, `k ≠ 0`, and `∂v = 0` is zero.
This is the last step in the proof of Proposition 5.1. -/
lemma VertexAlgebra.eq_zero_of_transl {ω v : U} {k : ℂ} (hk : k ≠ 0) (hv : prod 1 ω v = k • v)
    (h : transl v = 0) : v = 0 := by
  rw [prod_right_eq_zero_of_transl h zero_le_one, eq_comm] at hv
  exact (smul_eq_zero.1 hv).resolve_left hk

/-- `(∂^j v)_(n) = 0` for `0 ≤ n < j`. -/
lemma VertexAlgebra.prod_transl_pow {n : ℤ} (v w : U) {j : ℕ} (h0 : 0 ≤ n) (hn : n < j) :
    prod n ((transl ^ j) v) w = 0 := by
  induction j generalizing n v with
  | zero => simp only [Nat.cast_zero] at hn; omega
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, transl_prod]
    rcases eq_or_ne n 0 with rfl | h
    · rw [zero_smul, neg_zero]
    · rw [ih v (by omega) (by push_cast at hn; omega), smul_zero, neg_zero]

lemma choose_three (k : ℤ) : 6 * Ring.choose k 3 = k * (k - 1) * (k - 2) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose k 3
  have h2 : (2 : Polynomial ℤ).smeval k = 2 := by
    rw [← Nat.cast_ofNat, Polynomial.smeval_natCast]; simp
  simp only [descPochhammer_succ_right, descPochhammer_zero, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, sub_zero, pow_one, pow_zero, one_mul, one_smul, Nat.factorial, h2] at h1
  simpa using h1.symm

variable {gr : Grading U} {ω : U} {c : ℂ} (h : gr.IsConformal ω c)
include h

/-- The relations of the Virasoro algebra for `L_n = ω_(n+1)`:
`[L_m, L_n] = (m - n) L_{m+n} + c (m³ - m)/12` for `m + n = 0`, without the last term otherwise. -/
theorem Grading.IsConformal.virasoro (m n : ℤ) (u : U) : prod (m + 1) ω (prod (n + 1) ω u) -
    prod (n + 1) ω (prod (m + 1) ω u) = ((m : ℂ) - n) • prod (m + n + 1) ω u +
      (if m + n = 0 then c * ((m : ℂ) ^ 3 - m) / 12 else 0) • u := by
  have h3 : ((Ring.choose (m + 1) 3 : ℤ) : ℂ) = ((m : ℂ) ^ 3 - m) / 6 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) (choose_three (m + 1))
    push_cast at h1
    linear_combination (1 / 6 : ℂ) * h1
  rw [commutator_int (m + 1) (n + 1) ω ω u (N := 4) fun k hk => h.prod_ge k (by exact_mod_cast hk)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, h.prod_zero, h.prod_one 2 ω h.mem, h.prod_two, h.prod_three, h3, transl_prod,
    Ring.choose_zero_right, Ring.choose_one_right, map_smul, map_zero, LinearMap.smul_apply,
    LinearMap.zero_apply, smul_zero, add_zero, vac_prod]
  rw [show m + 1 + (n + 1) - 0 - 1 = m + n + 1 by ring,
    show m + 1 + (n + 1) - 1 = m + n + 1 by ring, ← Int.cast_smul_eq_zsmul ℂ]
  by_cases hmn : m + n = 0
  · rw [ite_eq_left (by omega), ite_eq_left hmn]
    push_cast
    module
  · rw [ite_eq_right (by omega), ite_eq_right hmn]
    push_cast
    module

end AlbertCarrier
