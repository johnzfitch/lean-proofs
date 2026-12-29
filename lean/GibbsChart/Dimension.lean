/-
"Softmax Beyond the Simplex", Section 2: coordinates for the frame Peirce decomposition (4), the
dimension count (5), and the determinant of an operator that is scalar on every Peirce block.
-/
import GibbsChart.FrameTransitive
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis

namespace GibbsChart

open scoped InnerProductSpace
open Finset Module

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J] {ι : Type*} [Fintype ι]

/-! ### Primitive idempotents -/

/-- The primitive idempotents are the idempotents of trace one. -/
theorem isPrim_iff {c : J} : IsPrim c ↔ IsIdem c ∧ tr c = 1 := by
  refine ⟨fun h => ⟨h.idem, h.tr⟩, fun ⟨h, h1⟩ => ⟨h, ?_, fun a b ha hb _ hs => ?_⟩⟩
  · rintro rfl; rw [tr_zero] at h1; exact zero_ne_one h1
  · by_contra h2; push Not at h2
    have key : ∀ x : J, IsIdem x → x ≠ 0 → 1 ≤ tr x := fun x hx hx0 => by
      obtain ⟨n, F, s, rfl⟩ := exists_frame x
      have hs : ∀ i, s i * s i = s i := fun i => by
        have : F.diag s ∘ⱼ F.diag s = F.diag s := hx
        rw [F.diag_mul] at this
        exact congrFun (F.diag_injective this) i
      have hs' : ∀ i, s i = 0 ∨ s i = 1 := fun i => by
        have : s i * (s i - 1) = 0 := by linarith [hs i]
        exact (mul_eq_zero.1 this).imp id sub_eq_zero.1
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
        by_contra h; push Not at h
        exact hx0 (by rw [show s = fun _ => (0 : ℝ) from funext h, F.diag_const, zero_smul])
      rw [F.tr_diag, ← (hs' i).resolve_left hi]
      exact single_le_sum (f := s) (fun j _ => by rcases hs' j with h | h <;> simp [h])
        (mem_univ i)
    have e1 := key a ha h2.1
    have e2 := key b hb h2.2
    rw [← hs, tr_add] at h1; linarith

/-- Every primitive idempotent is a member of a frame. -/
theorem IsPrim.exists_frame {c : J} (hc : IsPrim c) :
    ∃ (F : Frame J (Fin (rank J))) (i : Fin (rank J)), F.c i = c := by
  obtain ⟨F, a, h⟩ := exists_frame_rank c
  have ha : ∀ i, a i * a i = a i := fun i => by
    have h1 := hc.sq
    rw [h, F.diag_mul] at h1
    exact congrFun (F.diag_injective h1) i
  have hs : ∑ i, a i = 1 := by rw [← F.tr_diag, ← h, hc.tr]
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h'; push Not at h'
    simp [h'] at hs
  have hi1 : a i = 1 := mul_left_cancel₀ hi (by rw [ha, mul_one])
  refine ⟨F, i, (F.prim i).idem.symm.trans ?_⟩
  -- `c - c_i` has trace zero and is a sum of members with nonnegative coefficients
  have hnn : ∀ j, 0 ≤ a j := fun j => by rw [← ha]; exact mul_self_nonneg _
  have h0 : ∀ j, j ≠ i → a j = 0 := fun j hj => by
    have h1 := sum_erase_add univ a (mem_univ i)
    have h2 : ∑ k ∈ univ.erase i, a k = 0 := by rw [hs, hi1] at h1; linarith
    exact (sum_eq_zero_iff_of_nonneg fun k _ => hnn k).1 h2 j (mem_erase.2 ⟨hj, mem_univ j⟩)
  rw [F.sq, h, ← F.diag_single]
  congr 1; funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same, hi1]
  · rw [Pi.single_eq_of_ne hj, h0 j hj]

/-! ### Coordinates -/

omit [InnerProductSpace ℝ J] [EuclideanJordan J] [FiniteDimensional ℝ J] [TraceForm J]
  [NormedAddCommGroup J] in
/-- The determinant of an operator with a basis of eigenvectors. -/
lemma det_of_eigenbasis {M κ : Type*} [AddCommGroup M] [Module ℝ M] [Fintype κ]
    (b : Basis κ ℝ M) (t : κ → ℝ) {A : M →ₗ[ℝ] M} (h : ∀ k, A (b k) = t k • b k) :
    LinearMap.det A = ∏ k, t k := by
  classical
  rw [← LinearMap.det_toMatrix b, ← Matrix.det_diagonal]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, h, map_smul, Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

section
variable [LinearOrder ι] (F : Frame J ι)

/-- The family of the off-diagonal blocks `J_ij`, `i < j`; an element is a frame tangent. -/
abbrev Frame.Blocks : Type _ := ∀ p : Pair ι, F.blk p.1.1 p.1.2

/-- Equation (4): the coordinates `J ≅ ℝ^r ⊕ ⨁_{i<j} J_ij`. -/
noncomputable def Frame.coord : ((ι → ℝ) × F.Blocks) ≃ₗ[ℝ] J where
  toFun q := F.diag q.1 + ∑ p, (q.2 p : J)
  map_add' q q' := by
    simp only [Prod.fst_add, Prod.snd_add, F.diag_add, Pi.add_apply, Submodule.coe_add,
      sum_add_distrib]
    abel
  map_smul' t q := by
    simp only [Prod.smul_fst, Prod.smul_snd, F.diag_smul, Pi.smul_apply, Submodule.coe_smul,
      ← smul_sum, smul_add, RingHom.id_apply]
  invFun v := (fun i => ⟪v, F.c i⟫_ℝ, fun p => ⟨F.proj p.1.1 p.1.2 v, F.proj_mem p.ne v⟩)
  left_inv q := by
    refine Prod.ext (funext fun i => ?_) (funext fun p => Subtype.ext ?_)
    · change ⟪F.diag q.1 + ∑ p, (q.2 p : J), F.c i⟫_ℝ = q.1 i
      rw [inner_add_left, F.inner_diag_c, _root_.sum_inner, sum_eq_zero fun p _ => ?_, add_zero]
      rw [real_inner_comm]; exact F.inner_c_blk p.ne i (q.2 p).2
    · change F.proj p.1.1 p.1.2 (F.diag q.1 + ∑ p, (q.2 p : J)) = q.2 p
      rw [map_add, F.diag_def, map_sum, map_sum]
      simp only [map_smul, F.proj_c p.ne, smul_zero, sum_const_zero, zero_add]
      rw [sum_eq_single p]
      · exact F.proj_of_mem (q.2 p).2
      · intro p' _ hp'; exact F.proj_blk hp'.symm (q.2 p').2
      · simp
  right_inv v := (F.decomp v).symm

lemma Frame.coord_apply (a : ι → ℝ) (z : F.Blocks) :
    F.coord (a, z) = F.diag a + ∑ p, (z p : J) := rfl

lemma Frame.coord_symm_fst (v : J) (i : ι) : (F.coord.symm v).1 i = ⟪v, F.c i⟫_ℝ := rfl

lemma Frame.coord_symm_snd (v : J) (p : Pair ι) :
    ((F.coord.symm v).2 p : J) = F.proj p.1.1 p.1.2 v := rfl

/-- Equation (5): `dim J = r + ∑_{i<j} d_ij`. -/
theorem Frame.finrank_eq :
    finrank ℝ J = Fintype.card ι + ∑ p : Pair ι, finrank ℝ (F.blk p.1.1 p.1.2) := by
  rw [← F.coord.finrank_eq, finrank_prod, finrank_pi, finrank_pi_fintype]

/-- The dimension of the frame tangent. -/
lemma Frame.finrank_blocks : finrank ℝ F.Blocks = finrank ℝ J - Fintype.card ι := by
  rw [F.finrank_eq, Nat.add_sub_cancel_left, finrank_pi_fintype]

lemma Frame.mult_coord (m : ι → ι → ℝ) (a : ι → ℝ) (z : F.Blocks) :
    F.mult m (F.coord (a, z)) =
      F.coord (fun i => m i i * a i, fun p => m p.1.1 p.1.2 • z p) := by
  rw [coord_apply, coord_apply, map_add, F.diag_def, map_sum, map_sum, F.diag_def]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [map_smul, F.mult_c, smul_smul, mul_comm]
  · exact sum_congr rfl fun p _ => by rw [F.mult_blk_pair m p (z p).2]; rfl

/-- The determinant of the operator with the multipliers `m`. -/
theorem Frame.det_mult (m : ι → ι → ℝ) : LinearMap.det (F.mult m) =
    (∏ i, m i i) * ∏ p : Pair ι, m p.1.1 p.1.2 ^ finrank ℝ (F.blk p.1.1 p.1.2) := by
  classical
  let b := ((Pi.basisFun ℝ ι).prod
    (Pi.basis fun p : Pair ι => finBasis ℝ (F.blk p.1.1 p.1.2))).map F.coord
  rw [det_of_eigenbasis b (Sum.elim (fun i => m i i) fun q => m q.1.1.1 q.1.1.2) fun k => ?_,
    Fintype.prod_sum_type]
  · congr 1
    rw [Fintype.prod_sigma]
    exact prod_congr rfl fun p _ => by simp
  · have hb : ∀ k, b k = F.coord (((Pi.basisFun ℝ ι).prod
        (Pi.basis fun p : Pair ι => finBasis ℝ (F.blk p.1.1 p.1.2))) k) := fun k => by simp [b]
    rw [hb, ← map_smul]
    rcases k with i | ⟨p, q⟩
    · rw [Basis.prod_apply, F.mult_coord]
      congr 1
      refine Prod.ext (funext fun j => ?_) (funext fun p' => ?_)
      · rcases eq_or_ne j i with rfl | h <;> simp_all
      · simp
    · rw [Basis.prod_apply, F.mult_coord]
      congr 1
      refine Prod.ext (funext fun j => ?_) (funext fun p' => ?_)
      · simp
      · rcases eq_or_ne p' p with rfl | h
        · simp
        · simp [h]

end

omit [InnerProductSpace ℝ J] [EuclideanJordan J] [FiniteDimensional ℝ J] [TraceForm J]
  [NormedAddCommGroup J] in
/-- The number of pairs `i < j`. -/
lemma card_pair [LinearOrder ι] : Fintype.card (Pair ι) = (Fintype.card ι).choose 2 := by
  have h := sum_ne_eq_sum_pair (ι := ι) fun _ _ => 1
  have h1 : ∀ i : ι, (univ.filter fun j => j ≠ i).card = Fintype.card ι - 1 := fun i => by
    rw [filter_ne' univ i, card_erase_of_mem (mem_univ i), card_univ]
  simp only [sum_const, smul_eq_mul, mul_one, h1, card_univ] at h
  rw [Nat.choose_two_right, h]; omega

/-- In a simple algebra `dim J = r + r (r - 1) / 2 · d`. -/
theorem IsSimple.finrank_eq [LinearOrder ι] (h : IsSimple J) (F : Frame J ι) {k l : ι}
    (hkl : k ≠ l) : finrank ℝ J =
      Fintype.card ι + (Fintype.card ι).choose 2 * finrank ℝ (F.blk k l) := by
  rw [F.finrank_eq]
  congr 1
  rw [sum_congr rfl fun p _ => (h.finrank_blk F p.ne hkl).1, sum_const, smul_eq_mul]
  congr 1
  exact card_pair

/-- `V_{1/2}(c_i) = ⨁_{j ≠ i} J_ij`. -/
noncomputable def Frame.halfEquiv [DecidableEq ι] (F : Frame J ι) (i : ι) :
    V (1 / 2) (F.c i) ≃ₗ[ℝ] ∀ j : {j // j ≠ i}, F.blk i j where
  toFun v j := ⟨F.proj i j v, F.proj_mem j.2.symm v⟩
  map_add' v w := by ext j; simp
  map_smul' t v := by ext j; simp
  invFun z := ⟨∑ j, (z j : J), Submodule.sum_mem _ fun j _ => (z j).2.1⟩
  left_inv v := by
    refine Subtype.ext ?_
    change ∑ j : {j // j ≠ i}, F.proj i j v = v
    have h1 : ∀ j, F.proj i j v = (2 : ℝ) • (F.c j ∘ⱼ (v : J)) := fun j => by
      rw [F.proj_comm, F.proj_apply, mem_V.1 v.2, map_smul, smul_smul]; norm_num
    have h2 : ∑ j : {j // j ≠ i}, F.c j = e - F.c i := by
      rw [← F.sum_eq, ← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left,
        ← sum_subtype (univ.erase i) (by simp) fun j => F.c j]
    simp only [h1]
    rw [← smul_sum, ← LinearMap.sum_apply, ← map_sum, h2, map_sub, LinearMap.sub_apply, e_jmul,
      mem_V.1 v.2]
    module
  right_inv z := by
    ext j
    change F.proj i j (∑ k, (z k : J)) = z j
    rw [map_sum, sum_eq_single j]
    · exact F.proj_of_mem (z j).2
    · intro k _ hk
      have hk' : (j : ι) ≠ k := fun h => hk (Subtype.ext h.symm)
      rw [F.proj_apply, F.c_mul_blk_eq_zero k.2.symm j.2 hk' (z k).2, map_zero, smul_zero]
    · simp

omit [TraceForm J] in
/-- `dim V_{1/2}(c_i) = ∑_{j ≠ i} d_ij`. -/
lemma Frame.finrank_half [DecidableEq ι] (F : Frame J ι) (i : ι) :
    finrank ℝ (V (1 / 2) (F.c i)) = ∑ j : {j // j ≠ i}, finrank ℝ (F.blk i j) := by
  rw [(F.halfEquiv i).finrank_eq, finrank_pi_fintype]

end GibbsChart
