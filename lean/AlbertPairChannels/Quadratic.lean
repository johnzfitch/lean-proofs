/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", the
second half of Proposition 2.3: `x## = N(x) x`, the fundamental formula `P(P(x) y) = P(x) P(y)
P(x)` and `N(P(x) y) = N(x)² N(y)`.

By `exists_diagonal` it is enough to prove them for a diagonal `x = diag(λ)`, for which `P(x)`
scales the diagonal entry `k` by `λ_k²` and the entry opposite to `k` by `λ_{k+1} λ_{k+2}`. The
Jordan identity is proved in the same way.
-/
import AlbertPairChannels.Diagonal

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-! ### Diagonal matrices -/

/-- The diagonal matrix with the entries `d`. -/
noncomputable def diag (d : Fin 3 → ℝ) : J := J.mk d 0

/-- The diagonal idempotent `E_i`. -/
noncomputable def E (i : Fin 3) : J := diag (Pi.single i 1)

@[simp] lemma dg_diag (d : Fin 3 → ℝ) (k : Fin 3) : (diag d).dg k = d k := congrFun (dg_mk _ _) k
@[simp] lemma en_diag (d : Fin 3 → ℝ) (k : Fin 3) : (diag d).en k = 0 := en_mk _ _ k

/-- Every element is moved to a diagonal matrix by an automorphism. -/
theorem exists_diag (x : J) : ∃ (g : F4) (d : Fin 3 → ℝ), g x = diag d := exists_diagonal x

lemma diag_mul_diag (d d' : Fin 3 → ℝ) : diag d * diag d' = diag (d * d') := by
  refine J.ext (fun k => ?_) fun k => ?_
  · simp [dg_mul, inn_zero_left]
  · simp [en_mul]

lemma diag_add (d d' : Fin 3 → ℝ) : diag d + diag d' = diag (d + d') :=
  J.ext (fun k => by simp) fun k => by simp
lemma diag_smul (r : ℝ) (d : Fin 3 → ℝ) : r • diag d = diag (r • d) :=
  J.ext (fun k => by simp) fun k => by simp
lemma diag_one : diag 1 = 1 := J.ext (fun k => by simp) fun k => by simp

/-- `diag` as a linear map. -/
noncomputable def diagL : (Fin 3 → ℝ) →ₗ[ℝ] J where
  toFun := diag
  map_add' d d' := (diag_add d d').symm
  map_smul' r d := (diag_smul r d).symm

lemma diag_eq_sum (d : Fin 3 → ℝ) : diag d = ∑ i, d i • E i := by
  have h : d = ∑ i, d i • (Pi.single i 1 : Fin 3 → ℝ) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  exact (map_sum diagL _ _).trans (sum_congr rfl fun i _ => map_smul diagL _ _)

lemma diag_injective : Function.Injective diag := fun d d' h => funext fun k => by
  rw [← dg_diag d, h, dg_diag]

lemma tr_diag (d : Fin 3 → ℝ) : tr (diag d) = ∑ i, d i := by
  rw [Fin.sum_univ_three, tr_eq]; simp

lemma nrm_diag (d : Fin 3 → ℝ) : nrm (diag d) = ∏ i, d i := by
  rw [Fin.prod_univ_three, nrm]; simp [Oct.normSq]

lemma dg_diag_mul (d : Fin 3 → ℝ) (y : J) (k : Fin 3) : (diag d * y).dg k = d k * y.dg k := by
  simp [dg_mul, inn_zero_left]

lemma en_diag_mul (d : Fin 3 → ℝ) (y : J) (k : Fin 3) :
    (diag d * y).en k = ((d (k + 1) + d (k + 2)) / 2) • y.en k := by
  simp only [en_mul, dg_diag, en_diag, smul_zero, zero_mul, mul_zero, star_zero, add_zero]
  module

lemma dg_P_diag (d : Fin 3 → ℝ) (y : J) (k : Fin 3) :
    (P (diag d) y).dg k = d k ^ 2 * y.dg k := by
  rw [P_apply, diag_mul_diag, J.dg_sub, J.dg_smul, dg_diag_mul, dg_diag_mul, dg_diag_mul,
    Pi.mul_apply]
  ring

lemma en_P_diag (d : Fin 3 → ℝ) (y : J) (k : Fin 3) :
    (P (diag d) y).en k = (d (k + 1) * d (k + 2)) • y.en k := by
  rw [P_apply, diag_mul_diag, J.en_sub, J.en_smul, en_diag_mul, en_diag_mul, en_diag_mul,
    Pi.mul_apply, Pi.mul_apply]
  module

lemma sharp_diag (d : Fin 3 → ℝ) : sharp (diag d) = diag fun k => d (k + 1) * d (k + 2) :=
  J.ext (fun k => by simp [dg_sharp, Oct.normSq]) fun k => by simp [en_sharp]

/-- The matrix whose only entries are `a` at the place opposite to `k`, and its conjugate. -/
noncomputable def cell (k : Fin 3) (a : Oct) : J := J.mk 0 (Pi.single k a)

@[simp] lemma dg_cell (k : Fin 3) (a : Oct) (i : Fin 3) : (cell k a).dg i = 0 :=
  congrFun (dg_mk _ _) i
lemma en_cell (k : Fin 3) (a : Oct) (i : Fin 3) :
    (cell k a).en i = if i = k then a else 0 := (en_mk _ _ i).trans (Pi.single_apply _ _ _)
@[simp] lemma en_cell_self (k : Fin 3) (a : Oct) : (cell k a).en k = a := by
  rw [en_cell, ite_eq_left rfl]

/-- `cell k` as a linear map. -/
noncomputable def cellL (k : Fin 3) : Oct →ₗ[ℝ] J where
  toFun := cell k
  map_add' a b := J.ext (fun i => by simp) fun i => by
    simp only [J.en_add, en_cell]; split_ifs <;> simp
  map_smul' r a := J.ext (fun i => by simp) fun i => by
    simp only [J.en_smul, en_cell, RingHom.id_apply]; split_ifs <;> simp

@[simp] lemma cellL_apply (k : Fin 3) (a : Oct) : cellL k a = cell k a := rfl

lemma dg_sum {ι : Type*} (s : Finset ι) (f : ι → J) (k : Fin 3) :
    (∑ i ∈ s, f i).dg k = ∑ i ∈ s, (f i).dg k := map_sum (dgL k) f s
lemma en_sum {ι : Type*} (s : Finset ι) (f : ι → J) (k : Fin 3) :
    (∑ i ∈ s, f i).en k = ∑ i ∈ s, (f i).en k := map_sum (enL k) f s

/-- The Peirce decomposition of an element with respect to the diagonal frame. -/
lemma eq_sum_cell (x : J) : x = ∑ i, x.dg i • E i + ∑ k, cell k (x.en k) := by
  rw [← diag_eq_sum]
  refine J.ext (fun i => ?_) fun i => ?_
  · rw [J.dg_add, dg_sum]; simp
  · rw [J.en_add, en_sum]; simp [en_cell]

/-! ### The Jordan identity -/

/-- The Jordan identity for the Albert algebra. -/
theorem jordan_identity (x y : J) : (x * y) * (x * x) = x * (y * (x * x)) := by
  obtain ⟨g, d, hg⟩ := exists_diag x
  refine F4.injective g ?_
  simp only [F4.map_mul, hg]
  refine J.ext (fun k => ?_) fun k => ?_
  · simp only [diag_mul_diag, mul_comm _ (diag (d * d)), dg_diag_mul]; ring
  · simp only [diag_mul_diag, mul_comm _ (diag (d * d)), en_diag_mul]; module

instance : IsCommJordan J := ⟨jordan_identity⟩

/-! ### The adjoint of the adjoint -/

/-- `x## = N(x) x`. -/
theorem sharp_sharp (x : J) : sharp (sharp x) = nrm x • x := by
  obtain ⟨g, d, hg⟩ := exists_diag x
  refine F4.injective g ?_
  rw [← F4.sharp_map, ← F4.sharp_map, F4.map_smul, ← F4.nrm_map g, hg, sharp_diag, sharp_diag,
    nrm_diag, diag_smul]
  congr 1
  funext k
  rw [Pi.smul_apply, smul_eq_mul, i11, i12, i21, i22, Fin.prod_univ_three]
  fin_cases k <;> simp <;> ring

/-! ### The fundamental formula -/

lemma dg_cross (x y : J) (k : Fin 3) : (cross x y).dg k =
    x.dg (k + 1) * y.dg (k + 2) + y.dg (k + 1) * x.dg (k + 2) - 2 * inn (x.en k) (y.en k) := by
  simp only [cross, J.dg_sub, dg_sharp, J.dg_add, J.en_add, ← inn_self, inn_add_left,
    inn_add_right, inn_comm (y.en k) (x.en k)]
  ring

lemma en_cross (x y : J) (k : Fin 3) : (cross x y).en k =
    star (x.en (k + 1) * y.en (k + 2)) + star (y.en (k + 1) * x.en (k + 2)) -
      x.dg k • y.en k - y.dg k • x.en k := by
  simp only [cross, J.en_sub, en_sharp, J.dg_add, J.en_add, mul_add, add_mul, star_add]
  module

/-- `(P(x) y)# = P(x#) y#` for a diagonal `x`. -/
lemma sharp_P_diag (d : Fin 3 → ℝ) (y : J) :
    sharp (P (diag d) y) = P (sharp (diag d)) (sharp y) := by
  rw [sharp_diag]
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [dg_sharp, dg_P_diag, dg_P_diag, dg_P_diag, en_P_diag, dg_sharp, ← inn_self, ← inn_self,
      inn_smul_left, inn_smul_right]
    ring
  · rw [en_sharp, en_P_diag, en_P_diag, en_P_diag, en_P_diag, dg_P_diag, en_sharp, i11, i12, i21,
      i22, smul_mul_oct, mul_smul_oct, oct_star_smul, oct_star_smul]
    module

lemma cross_P_diag (d : Fin 3 → ℝ) (y z : J) :
    cross (P (sharp (diag d)) y) z = P (diag d) (cross y (P (diag d) z)) := by
  rw [sharp_diag]
  refine J.ext (fun k => ?_) fun k => ?_
  · simp only [dg_cross, dg_P_diag, en_P_diag, inn_smul_left, inn_smul_right, i11, i12, i21, i22]
    ring
  · simp only [en_cross, dg_P_diag, en_P_diag, smul_mul_oct, mul_smul_oct, oct_star_smul, i11,
      i12, i21, i22]
    module

/-- `P(x)` is self-adjoint. -/
lemma inner_P (x y z : J) : inner ℝ (P x y) z = inner ℝ y (P x z) := by
  rw [P_apply, P_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, inner_mul_left, inner_mul_left, inner_mul_left]

/-- **Proposition 2.3**, the fundamental formula `P(P(x) y) = P(x) P(y) P(x)`. -/
theorem fundamental (x y : J) : P (P x y) = P x ∘ₗ P y ∘ₗ P x := by
  obtain ⟨g, d, hg⟩ := exists_diag x
  refine LinearMap.ext fun z => F4.injective g ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← F4.P_map, ← F4.P_map, ← F4.P_map, ← F4.P_map,
    ← F4.P_map, hg, P_eq (P (diag d) (g y)),
    P_eq (g y), sharp_P_diag, cross_P_diag, inner_P, map_sub, map_smul]

/-- `(P(x) y)# = P(x#) y#`. -/
theorem sharp_P (x y : J) : sharp (P x y) = P (sharp x) (sharp y) := by
  obtain ⟨g, d, hg⟩ := exists_diag x
  refine F4.injective g ?_
  rw [← F4.sharp_map, ← F4.P_map, ← F4.P_map, ← F4.sharp_map, ← F4.sharp_map, hg, sharp_P_diag]

/-- **Proposition 2.3**: `N(P(x) y) = N(x)² N(y)`. -/
theorem nrm_P (x y : J) : nrm (P x y) = nrm x ^ 2 * nrm y := by
  obtain ⟨g, d, hg⟩ := exists_diag x
  rw [← F4.nrm_map g, ← F4.P_map, ← F4.nrm_map g x, ← F4.nrm_map g y, hg, nrm_diag, nrm, nrm]
  simp only [dg_P_diag, en_P_diag, Fin.prod_univ_three, Fin.isValue, Fin.reduceAdd, zero_add,
    ← inn_self, inn_smul_left, inn_smul_right, smul_mul_oct, mul_smul_oct, re_smul_oct]
  ring

@[simp] lemma P_one : P (1 : J) = LinearMap.id := by
  refine LinearMap.ext fun y => ?_
  rw [P_apply]; simp only [one_mul, LinearMap.id_apply]; module

lemma P_apply_one (x : J) : P x 1 = x * x := by rw [P_apply, mul_one, mul_one]; module

lemma P_smul (r : ℝ) (x : J) : P (r • x) = r ^ 2 • P x := by
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.smul_apply, P_apply, P_apply]
  simp only [smul_mul_assoc, mul_smul_comm]; module

/-- `P(x) x# = N(x) x`. -/
lemma P_sharp (x : J) : P x (sharp x) = nrm x • x := by
  rw [P_eq, cross_self, sharp_sharp, real_inner_comm, inner_sharp_self]; module

end AlbertPairChannels
