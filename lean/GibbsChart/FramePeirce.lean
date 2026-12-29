/-
"Softmax Beyond the Simplex", Section 2: the Peirce decomposition relative to a Jordan frame,
`J = ⨁ ℝ c_k ⊕ ⨁_{i<j} J_ij`, the products of the blocks, the action of `∑ λ_i c_i` on the blocks
and the dimension count of equation (5).

For `i < j` the block is `J_ij = V_{1/2}(c_i) ∩ V_{1/2}(c_j)`, `Frame.blk`. Sums over `i < j` are
sums over the type `Pair ι`.
-/
import GibbsChart.Spectral
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace GibbsChart

open scoped InnerProductSpace
open Finset

/-- The pairs `i < j`. -/
abbrev Pair (ι : Type*) [LT ι] := {p : ι × ι // p.1 < p.2}

lemma Pair.ne {ι : Type*} [LinearOrder ι] (p : Pair ι) : p.1.1 ≠ p.1.2 := p.2.ne

/-- A sum over ordered pairs of distinct indices as a sum over pairs `i < j`. -/
lemma sum_ne_eq_sum_pair {ι M : Type*} [Fintype ι] [LinearOrder ι] [AddCommMonoid M]
    (f : ι → ι → M) :
    ∑ i, ∑ j with j ≠ i, f i j = ∑ p : Pair ι, (f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
  have h1 : ∀ i j : ι, (if j ≠ i then f i j else 0) =
      (if i < j then f i j else 0) + if j < i then f i j else 0 := fun i j => by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', h.not_gt]
    · simp [h]
    · simp [h, h.ne, h.not_gt]
  have h2 : ∀ g : ι → ι → M, ∑ p : Pair ι, g p.1.1 p.1.2 = ∑ i, ∑ j, if i < j then g i j else 0 :=
    fun g => by
      rw [← Fintype.sum_prod_type', ← sum_filter]
      exact (sum_subtype _ (by simp) fun p : ι × ι => g p.1 p.2).symm
  simp only [sum_filter, h1, sum_add_distrib]
  rw [h2 f, h2 fun i j => f j i]
  congr 1
  exact sum_comm

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
variable {ι : Type*} [Fintype ι]

section

/-- The Peirce block `J_ij = {v | c_i ∘ v = c_j ∘ v = v / 2}`, for `i ≠ j`. -/
noncomputable def Frame.blk (F : Frame J ι) (i j : ι) : Submodule ℝ J :=
  V (1 / 2) (F.c i) ⊓ V (1 / 2) (F.c j)

lemma Frame.mem_blk {F : Frame J ι} {i j : ι} {v : J} :
    v ∈ F.blk i j ↔ F.c i ∘ⱼ v = (1 / 2 : ℝ) • v ∧ F.c j ∘ⱼ v = (1 / 2 : ℝ) • v := by
  rw [blk, Submodule.mem_inf, mem_V, mem_V]

lemma Frame.blk_comm (F : Frame J ι) (i j : ι) : F.blk i j = F.blk j i := inf_comm _ _

variable (F : Frame J ι)

lemma Frame.commute (i j : ι) : Commute (L (F.c i)) (L (F.c j)) := by
  by_cases h : i = j
  · rw [h]
  · exact (F.idem i).commute_of_orth (F.orth i j h)

lemma Frame.c_comm (i j : ι) (v : J) : F.c i ∘ⱼ (F.c j ∘ⱼ v) = F.c j ∘ⱼ (F.c i ∘ⱼ v) :=
  LinearMap.congr_fun (F.commute i j).eq v

lemma Frame.add_idem {i j : ι} (h : i ≠ j) : IsIdem (F.c i + F.c j) :=
  (F.idem i).add (F.idem j) (F.orth i j h)

/-- The other members of the frame annihilate `J_ij`. -/
lemma Frame.c_mul_blk_eq_zero {i j k : ι} (hij : i ≠ j) (hi : k ≠ i) (hj : k ≠ j) {v : J}
    (hv : v ∈ F.blk i j) : F.c k ∘ⱼ v = 0 := by
  rw [mem_blk] at hv
  refine (F.add_idem hij).mul_of_orth ?_ ?_
  · rw [map_add, F.orth k i hi, F.orth k j hj, add_zero]
  · rw [map_add, LinearMap.add_apply, hv.1, hv.2]; module

lemma Frame.c_mul_blk [DecidableEq ι] {i j : ι} (hij : i ≠ j) (k : ι) {v : J} (hv : v ∈ F.blk i j) :
    F.c k ∘ⱼ v = (if k = i ∨ k = j then (1 / 2 : ℝ) else 0) • v := by
  split_ifs with h
  · rcases h with rfl | rfl
    · exact (mem_blk.1 hv).1
    · exact (mem_blk.1 hv).2
  · push Not at h
    rw [F.c_mul_blk_eq_zero hij h.1 h.2 hv, zero_smul]

/-- `x = ∑ λ_i c_i` acts on `J_ij` by `(λ_i + λ_j) / 2`. -/
lemma Frame.diag_mul_blk {i j : ι} (hij : i ≠ j) (a : ι → ℝ) {v : J} (hv : v ∈ F.blk i j) :
    F.diag a ∘ⱼ v = ((a i + a j) / 2) • v := by
  classical
  have h : ∀ k, a k • (F.c k ∘ⱼ v) =
      ((if k = i then a i / 2 else 0) + if k = j then a j / 2 else 0) • v := fun k => by
    rw [F.c_mul_blk hij k hv, smul_smul]
    congr 1
    by_cases h1 : k = i
    · subst h1; simp [hij]; ring
    · by_cases h2 : k = j
      · subst h2; simp [h1]; ring
      · simp [h1, h2]
  simp only [diag, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]
  rw [← sum_smul, sum_add_distrib]
  simp; ring_nf

/-- `P(x)` acts on `J_ij` by `λ_i λ_j`. -/
lemma Frame.P_diag_blk {i j : ι} (hij : i ≠ j) (a : ι → ℝ) {v : J} (hv : v ∈ F.blk i j) :
    P (F.diag a) v = (a i * a j) • v := by
  rw [P_apply, F.diag_mul_blk hij a hv, map_smul, F.diag_mul_blk hij a hv, diag_mul,
    F.diag_mul_blk hij _ hv]
  simp only [Pi.mul_apply]
  module

/-- `P(x)` acts on `c_i` by `λ_i²`. -/
lemma Frame.P_diag_c (a : ι → ℝ) (i : ι) : P (F.diag a) (F.c i) = (a i * a i) • F.c i := by
  rw [P_apply, F.diag_mul_c, map_smul, F.diag_mul_c, diag_mul, F.diag_mul_c]
  simp only [Pi.mul_apply]
  module

lemma Frame.P_c_c_mul {i j : ι} (hij : i ≠ j) (v : J) : P (F.c i) (F.c j ∘ⱼ v) = 0 := by
  have h1 : P (F.c i) v ∈ V 1 (F.c i) := by
    rw [mem_V_one, P_apply, F.sq]
    have := (F.idem i).cubic v
    simp only [map_sub, map_smul]
    linear_combination (norm := module) this
  have h2 : P (F.c i) (F.c j ∘ⱼ v) = F.c j ∘ⱼ P (F.c i) v := by
    simp only [P_apply, F.sq, map_sub, map_smul, F.c_comm i j]
  rw [h2]
  exact (F.idem i).mul_of_orth (F.orth j i hij.symm) (mem_V_one.1 h1)

/-- The projection `Π_ij = 4 L_{c_i} L_{c_j}` onto the block `J_ij`. -/
noncomputable def Frame.proj (i j : ι) : J →ₗ[ℝ] J := (4 : ℝ) • (L (F.c i) ∘ₗ L (F.c j))

lemma Frame.proj_apply (i j : ι) (v : J) : F.proj i j v = (4 : ℝ) • (F.c i ∘ⱼ (F.c j ∘ⱼ v)) := rfl

lemma Frame.proj_comm (i j : ι) : F.proj i j = F.proj j i := by
  ext v; rw [proj_apply, proj_apply, F.c_comm]

lemma Frame.proj_mem {i j : ι} (hij : i ≠ j) (v : J) : F.proj i j v ∈ F.blk i j := by
  have h : ∀ {i j : ι}, i ≠ j → F.c i ∘ⱼ F.proj i j v = (1 / 2 : ℝ) • F.proj i j v := by
    intro i j hij
    have h1 := F.P_c_c_mul hij v
    rw [P_apply, F.sq] at h1
    rw [proj_apply, map_smul]
    linear_combination (norm := module) (2 : ℝ) • h1
  exact mem_blk.2 ⟨h hij, by rw [F.proj_comm]; exact h hij.symm⟩

lemma Frame.proj_of_mem {i j : ι} {v : J} (hv : v ∈ F.blk i j) : F.proj i j v = v := by
  rw [mem_blk] at hv
  rw [proj_apply, hv.2, map_smul, hv.1]; module

/-- The Peirce decomposition of a vector, over ordered pairs of indices. -/
lemma Frame.decomp_ne [DecidableEq ι] (v : J) :
    v = ∑ i, P (F.c i) v + ∑ i, ∑ j with j ≠ i, (1 / 2 : ℝ) • F.proj i j v := by
  have h1 : ∑ i, F.c i ∘ⱼ v = v := by
    rw [← LinearMap.sum_apply, ← map_sum, F.sum_eq, e_jmul]
  have h2 : ∑ i, ∑ j, F.c i ∘ⱼ (F.c j ∘ⱼ v) = v := by
    simp only [← map_sum, h1]
  have h3 : ∀ i, ∑ j, F.c i ∘ⱼ (F.c j ∘ⱼ v) =
      F.c i ∘ⱼ (F.c i ∘ⱼ v) + ∑ j with j ≠ i, F.c i ∘ⱼ (F.c j ∘ⱼ v) := fun i => by
    rw [filter_ne', add_sum_erase _ (fun j => F.c i ∘ⱼ (F.c j ∘ⱼ v)) (mem_univ i)]
  have h4 : ∑ i, P (F.c i) v = (2 : ℝ) • ∑ i, F.c i ∘ⱼ (F.c i ∘ⱼ v) - v := by
    conv_rhs => rw [← h1]
    simp only [P_apply, F.sq, sum_sub_distrib, smul_sum]
    congr 2
    · simp only [h1]
  have h5 : ∑ i, ∑ j with j ≠ i, (1 / 2 : ℝ) • F.proj i j v =
      (2 : ℝ) • ∑ i, ∑ j with j ≠ i, F.c i ∘ⱼ (F.c j ∘ⱼ v) := by
    simp only [proj_apply, smul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    module
  simp only [h3, sum_add_distrib] at h2
  rw [h4, h5]
  linear_combination (norm := module) (-2 : ℝ) • h2

variable {F} in
/-- Two linear maps agree if they agree on the frame and on the blocks. -/
lemma Frame.linearMap_ext {M : Type*} [AddCommGroup M] [Module ℝ M] {A B : J →ₗ[ℝ] M}
    [FiniteDimensional ℝ J]
    (hc : ∀ i, A (F.c i) = B (F.c i)) (h : ∀ i j, i ≠ j → ∀ v ∈ F.blk i j, A v = B v) : A = B := by
  classical
  ext v
  rw [F.decomp_ne v]
  simp only [map_add, map_sum, map_smul]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    have h1 : F.c i ∘ⱼ P (F.c i) v = P (F.c i) v := by
      rw [P_apply, F.sq]
      have := (F.idem i).cubic v
      simp only [map_sub, map_smul]
      linear_combination (norm := module) this
    obtain ⟨t, ht⟩ := (F.prim i).eq_smul h1
    rw [ht, map_smul, map_smul, hc]
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    rw [h i j (Ne.symm (mem_filter.1 hj).2) _ (F.proj_mem (Ne.symm (mem_filter.1 hj).2) v)]

/-! ### Orthogonality -/

lemma Frame.inner_c_blk {i j : ι} (hij : i ≠ j) (k : ι) {v : J} (hv : v ∈ F.blk i j) :
    ⟪F.c k, v⟫_ℝ = 0 := by
  have h : ∀ {i j : ι}, i ≠ j → v ∈ F.blk i j → k ≠ j → ⟪F.c k, v⟫_ℝ = 0 := by
    intro i j hij hv hk
    have h := F.orth j k (Ne.symm hk)
    refine V_orth (c := F.c j) (k := 0) (l := 1 / 2) (by norm_num) (mem_V_zero.2 h) ?_
    exact mem_V.2 (mem_blk.1 hv).2
  by_cases hk : k = j
  · exact h hij.symm (F.blk_comm i j ▸ hv) (hk ▸ hij.symm)
  · exact h hij hv hk

/-- Different blocks are orthogonal. -/
lemma Frame.inner_blk_blk {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (h : ¬ (i = k ∧ j = l))
    (h' : ¬ (i = l ∧ j = k)) {v w : J} (hv : v ∈ F.blk i j) (hw : w ∈ F.blk k l) :
    ⟪v, w⟫_ℝ = 0 := by
  classical
  have key : ∀ m, F.c m ∘ⱼ v = (1 / 2 : ℝ) • v → F.c m ∘ⱼ w = 0 → ⟪v, w⟫_ℝ = 0 :=
    fun m h1 h2 => V_orth (c := F.c m) (k := 1 / 2) (l := 0) (by norm_num) (mem_V.2 h1)
      (mem_V_zero.2 h2)
  by_cases hi : i ≠ k ∧ i ≠ l
  · exact key i (mem_blk.1 hv).1 (F.c_mul_blk_eq_zero hkl hi.1 hi.2 hw)
  · refine key j (mem_blk.1 hv).2 (F.c_mul_blk_eq_zero hkl ?_ ?_ hw) <;> grind

lemma Frame.tr_blk {i j : ι} (hij : i ≠ j) {v : J} (hv : v ∈ F.blk i j) : tr v = 0 := by
  rw [tr, ← F.sum_eq, inner_sum]
  exact sum_eq_zero fun k _ => by rw [real_inner_comm, F.inner_c_blk hij k hv]

/-! ### Products of blocks -/

/-- `J_ij ∘ J_jk ⊆ J_ik` for distinct `i, j, k`. -/
lemma Frame.blk_mul_blk {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {v w : J}
    (hv : v ∈ F.blk i j) (hw : w ∈ F.blk j k) : v ∘ⱼ w ∈ F.blk i k := by
  have key : ∀ {i j k : ι}, i ≠ j → j ≠ k → i ≠ k → ∀ {v w : J}, v ∈ F.blk i j → w ∈ F.blk j k →
      F.c i ∘ⱼ (v ∘ⱼ w) = (1 / 2 : ℝ) • (v ∘ⱼ w) := by
    intro i j k hij hjk hik v w hv hw
    have h1 := (F.idem i).mul_mem (a := w) (v := v) (k := 1 / 2)
      (.inr (mem_V_zero.2 (F.c_mul_blk_eq_zero hjk hij hik hw))) (mem_V.2 (mem_blk.1 hv).1)
    rw [jcomm] at h1
    exact mem_V.1 h1
  refine mem_blk.2 ⟨key hij hjk hik hv hw, ?_⟩
  rw [jcomm v w]
  exact key hjk.symm hij.symm hik.symm (F.blk_comm j k ▸ hw) (F.blk_comm i j ▸ hv)

/-- `J_ij ∘ J_kl = 0` for four distinct indices. -/
lemma Frame.blk_mul_blk_eq_zero {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k)
    (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) {v w : J} (hv : v ∈ F.blk i j) (hw : w ∈ F.blk k l) :
    v ∘ⱼ w = 0 := by
  rw [mem_blk] at hv hw
  refine (F.add_idem hij).mul_eq_zero (F.add_idem hkl) ?_ ?_ ?_
  · simp [F.orth i k hik, F.orth i l hil, F.orth j k hjk, F.orth j l hjl]
  · rw [map_add, LinearMap.add_apply, hv.1, hv.2]; module
  · rw [map_add, LinearMap.add_apply, hw.1, hw.2]; module

/-- `P(c) v = ⟨v, c⟩ c` for a primitive idempotent `c`. -/
lemma IsPrim.P_apply_eq [FiniteDimensional ℝ J] [TraceForm J] {c : J}
    (hc : IsPrim c) (v : J) : P c v = ⟪v, c⟫_ℝ • c := by
  have h1 : c ∘ⱼ P c v = P c v := by
    rw [P_apply, hc.sq]
    have := hc.idem.cubic v
    simp only [map_sub, map_smul]
    linear_combination (norm := module) this
  rw [hc.eq_inner_smul h1, P_symmetric c v c, P_apply, hc.sq, hc.sq]
  congr 2; module

/-- For `v, w ∈ J_ij`: `v ∘ w = ½ ⟨v, w⟩ (c_i + c_j)`. -/
lemma Frame.blk_mul_self [FiniteDimensional ℝ J] [TraceForm J] {i j : ι} (hij : i ≠ j) {v w : J}
    (hv : v ∈ F.blk i j) (hw : w ∈ F.blk i j) :
    v ∘ⱼ w = (⟪v, w⟫_ℝ / 2) • (F.c i + F.c j) := by
  have key : ∀ {i j : ι}, i ≠ j → v ∈ F.blk i j → w ∈ F.blk i j →
      F.c i ∘ⱼ (v ∘ⱼ w) = (⟪v, w⟫_ℝ / 2) • F.c i := by
    intro i j hij hv hw
    have h1 := (F.idem i).half_mul_half (mem_V.2 (mem_blk.1 hv).1) (mem_V.2 (mem_blk.1 hw).1)
    rw [(F.prim i).eq_inner_smul h1, inner_L, F.sq, inner_L, jcomm v, (mem_blk.1 hv).1,
      inner_smul_right, real_inner_comm]
    congr 1; ring
  have h1 : (F.c i + F.c j) ∘ⱼ (v ∘ⱼ w) = v ∘ⱼ w := by
    have hs := F.add_idem hij
    have hv' : (F.c i + F.c j) ∘ⱼ v = v := by
      rw [map_add, LinearMap.add_apply, (mem_blk.1 hv).1, (mem_blk.1 hv).2]; module
    have hw' : (F.c i + F.c j) ∘ⱼ w = w := by
      rw [map_add, LinearMap.add_apply, (mem_blk.1 hw).1, (mem_blk.1 hw).2]; module
    exact mem_V_one.1 (hs.mul_mem (.inl (mem_V_one.2 hv')) (mem_V_one.2 hw'))
  rw [← h1, map_add, LinearMap.add_apply, key hij hv hw,
    key hij.symm (F.blk_comm i j ▸ hv) (F.blk_comm i j ▸ hw), smul_add]

/-- For `z ∈ J_ij`: `z² = ½ ‖z‖² (c_i + c_j)`. -/
lemma Frame.blk_sq [FiniteDimensional ℝ J] [TraceForm J] {i j : ι} (hij : i ≠ j) {z : J}
    (hz : z ∈ F.blk i j) : z ∘ⱼ z = (‖z‖ ^ 2 / 2) • (F.c i + F.c j) := by
  rw [F.blk_mul_self hij hz hz, real_inner_self_eq_norm_sq]

/-! ### The decomposition over pairs `i < j` -/

section pairs
variable {ι : Type*} [Fintype ι] [LinearOrder ι] (F : Frame J ι)

/-- Equation (4): `v = ∑ ⟨v, c_i⟩ c_i + ∑_{i<j} v_ij`. -/
theorem Frame.decomp [FiniteDimensional ℝ J] [TraceForm J] (v : J) :
    v = ∑ i, ⟪v, F.c i⟫_ℝ • F.c i + ∑ p : Pair ι, F.proj p.1.1 p.1.2 v := by
  conv_lhs => rw [F.decomp_ne v]
  rw [sum_ne_eq_sum_pair]
  congr 1
  · exact sum_congr rfl fun i _ => (F.prim i).P_apply_eq v
  · refine sum_congr rfl fun p _ => ?_
    rw [F.proj_comm p.1.2 p.1.1]; module

lemma Frame.proj_c {i j : ι} (hij : i ≠ j) (k : ι) : F.proj i j (F.c k) = 0 := by
  rw [proj_apply]
  by_cases h : j = k
  · subst h; rw [F.sq, F.orth i j hij, smul_zero]
  · rw [F.orth j k h, map_zero, smul_zero]

lemma Frame.proj_blk {p q : Pair ι} (h : p ≠ q) {v : J} (hv : v ∈ F.blk q.1.1 q.1.2) :
    F.proj p.1.1 p.1.2 v = 0 := by
  have h1 : ¬ ((p.1.1 = q.1.1 ∨ p.1.1 = q.1.2) ∧ (p.1.2 = q.1.1 ∨ p.1.2 = q.1.2)) := fun h2 => by
    have hp := p.2
    have hq := q.2
    apply h
    apply Subtype.ext
    apply Prod.ext <;> grind
  rw [proj_apply]
  by_cases h2 : p.1.2 = q.1.1 ∨ p.1.2 = q.1.2
  · have h3 : ¬ (p.1.1 = q.1.1 ∨ p.1.1 = q.1.2) := fun h3 => h1 ⟨h3, h2⟩
    rw [F.c_mul_blk q.ne _ hv, map_smul, F.c_mul_blk q.ne _ hv, ite_eq_right h3]; simp
  · rw [F.c_mul_blk q.ne _ hv]; simp [h2]

end pairs

end

end GibbsChart
