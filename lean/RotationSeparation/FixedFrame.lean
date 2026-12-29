/-
"When is operator-valued attention more than scalar attention?"
(`operator-attention-gauge`), Example 4.9: every automorphism of the Albert algebra
`H₃(𝕆)` fixes a Jordan frame pointwise, so its fixed space has dimension at least three, and the
curvature of a triangle whose holonomy is an automorphism vanishes on a space of payloads of
dimension at least three.

The paper cites the fixed frame. Here it comes from `exists_conj_diag`: an automorphism is
conjugate to one that fixes `E₁₁`, `E₂₂`, `E₃₃`, and the conjugation moves these three to the
frame.
-/
import RotationSeparation.FixedPoint
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace RotationSeparation

open Finset

/-! ### Jordan frames -/

/-- A Jordan frame of `H₃(K)`: three primitive idempotents, orthogonal to each other, with the
sum `1`. -/
structure IsJordanFrame {K : Alg} (c : Fin 3 → H3 K) : Prop where
  prim : ∀ i, IsPrimIdem (c i)
  orth : ∀ i j, i ≠ j → Jm (c i) (c j) = 0
  sum : ∑ i, c i = oneJ K

/-- **`IsPrimIdem` means primitive.** An idempotent of trace `1` in `H₃(𝕆)` is not `0`, and it is
not the sum of two orthogonal idempotents that are both different from `0`. -/
theorem IsPrimIdem.primitive {p : H3 .O} (hp : IsPrimIdem p) : p ≠ 0 ∧
    ∀ a b : H3 .O, Jm a a = a → Jm b b = b → Jm a b = 0 → a + b = p → a = 0 ∨ b = 0 := by
  constructor
  · rintro rfl
    have h := trace_eq_one_iff.1 hp.2
    rw [tr_eq] at h
    simp [dg] at h
  intro a b ha hb hab h
  obtain ⟨g, hg⟩ := exists_move hp
  -- `g a` is a multiple of `E₁₁`
  have h1 : Jm (unitD .O 0) (g a) = (1 : ℝ) • g a := by
    rw [← hg, ← AutJ.map_Jm, ← h, Jm_comm]
    have : Jm a (a + b) = Jm a a + Jm a b := (Lop a).map_add a b
    rw [this, ha, hab, add_zero, one_smul]
  obtain ⟨h2, h3⟩ := rel_coord h1
  set r := dg (g a).1 0 with hr
  have h4 : g a = r • unitD .O 0 := by
    rw [unitD_lO, lO_smul]
    refine ext_lO ?_ fun k => ?_
    · rw [dg_lO]
      funext j
      have := h2 j
      fin_cases j
      · simp [hr]
      · simpa using this.symm
      · simpa using this.symm
    · rw [en_lO]
      have := (smul_eq_zero.1 (h3 k)).resolve_left (by fin_cases k <;> simp <;> norm_num)
      rw [this]; simp
  -- it is an idempotent, so the factor is `0` or `1`
  have h5 : (r - 1) • g a = 0 := by
    have e1 : Jm (g a) (g a) = g a := by rw [← AutJ.map_Jm, ha]
    have e2 : Jm (g a) (g a) = r • g a := by
      have e3 : Jm (g a) (r • unitD .O 0) = r • Jm (g a) (unitD .O 0) :=
        (Lop (g a)).map_smul r (unitD .O 0)
      rw [← h4, Jm_comm (g a) (unitD .O 0), h1, one_smul] at e3
      exact e3
    rw [sub_smul, one_smul, ← e2, e1, sub_self]
  rcases smul_eq_zero.1 h5 with h6 | h6
  · refine .inr ?_
    rw [sub_eq_zero.1 h6, one_smul, ← hg] at h4
    have h7 := congrArg (g⁻¹ : AutJ .O) h4
    rw [AutJ.inv_apply, AutJ.inv_apply, ← h] at h7
    exact left_eq_add.1 h7
  · refine .inl ?_
    have h7 := congrArg (g⁻¹ : AutJ .O) h6
    rw [AutJ.inv_apply] at h7
    exact h7.trans (g⁻¹ : AutJ .O).1.map_zero

/-! ### The fixed frame -/

/-- **Example 4.9**: every automorphism of the Albert algebra fixes a Jordan frame pointwise. -/
theorem exists_fixed_frame (g : AutJ .O) :
    ∃ c : Fin 3 → H3 .O, IsJordanFrame c ∧ ∀ i, g (c i) = c i := by
  obtain ⟨h, A, hA⟩ := exists_conj_diag g
  refine ⟨fun i => h⁻¹ (unitD .O i), ⟨fun i => (isPrimIdem_unitD i).map h⁻¹, fun i j hij => ?_, ?_⟩,
    fun i => ?_⟩
  · rw [← AutJ.map_Jm, unitD_rel hij, zero_smul]; exact h⁻¹.1.map_zero
  · rw [Fin.sum_univ_three, ← AutJ.map_add, ← AutJ.map_add, sum_unitD, AutJ.map_one']
  · have h1 := hA.map_unitD i
    rw [AutJ.mul_apply, AutJ.mul_apply] at h1
    have h2 := congrArg (h⁻¹ : AutJ .O) h1
    rwa [AutJ.inv_apply] at h2

/-- The fixed space of an automorphism. -/
noncomputable def fixJ {K : Alg} (g : AutJ K) : Submodule ℝ (H3 K) :=
  LinearMap.eqLocus (g.1 : H3 K →ₗ[ℝ] H3 K) LinearMap.id

lemma mem_fixJ {K : Alg} {g : AutJ K} {x : H3 K} : x ∈ fixJ g ↔ g x = x := Iff.rfl

/-- The members of a Jordan frame are linearly independent. -/
lemma IsJordanFrame.linearIndependent {c : Fin 3 → H3 .O} (hc : IsJordanFrame c) :
    LinearIndependent ℝ c := by
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  have h1 : Lop (c i) (∑ j, w j • c j) = w i • c i := by
    rw [map_sum, sum_eq_single i]
    · rw [LinearMap.map_smul]; exact congrArg _ (hc.prim i).1
    · intro j _ hj
      rw [LinearMap.map_smul]
      have : Lop (c i) (c j) = 0 := hc.orth i j hj.symm
      rw [this, smul_zero]
    · intro h; exact absurd (mem_univ i) h
  rw [hw, map_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right (hc.prim i).primitive.1

/-- **Example 4.9**: the fixed space of every automorphism of the Albert algebra has dimension at
least three. -/
theorem three_le_finrank_fixJ (g : AutJ .O) : 3 ≤ Module.finrank ℝ (fixJ g) := by
  obtain ⟨c, hc, hg⟩ := exists_fixed_frame g
  have h : LinearIndependent ℝ fun i => (⟨c i, hg i⟩ : fixJ g) :=
    .of_comp (fixJ g).subtype hc.linearIndependent
  simpa using h.fintype_card_le_finrank

/-- The curvature `F = T_ik - T_ij T_jk` of a triangle whose three edge maps are automorphisms of
the Albert algebra (Definition 4.1 of the paper). -/
noncomputable def curvature (Tij Tjk Tik : AutJ .O) : H3 .O →ₗ[ℝ] H3 .O :=
  (Tik.1 : H3 .O →ₗ[ℝ] H3 .O) - ((Tij * Tjk).1 : H3 .O →ₗ[ℝ] H3 .O)

lemma curvature_apply (Tij Tjk Tik : AutJ .O) (u : H3 .O) :
    curvature Tij Tjk Tik u = Tik u - Tij (Tjk u) := rfl

/-- **Example 4.9, the payloads.** The residual of a triangle is `F u` for a payload `u`. It
vanishes on a space of payloads of dimension at least three, whatever the three automorphisms are.
-/
theorem three_le_finrank_ker_curvature (Tij Tjk Tik : AutJ .O) :
    3 ≤ Module.finrank ℝ (LinearMap.ker (curvature Tij Tjk Tik)) := by
  have h : LinearMap.ker (curvature Tij Tjk Tik) = fixJ (Tik⁻¹ * (Tij * Tjk)) := by
    ext x
    rw [LinearMap.mem_ker, curvature_apply, sub_eq_zero, mem_fixJ, AutJ.mul_apply, AutJ.mul_apply]
    constructor <;> intro h
    · rw [← h, AutJ.inv_apply]
    · conv_lhs => rw [← h]
      exact AutJ.apply_inv Tik _
  rw [h]
  exact three_le_finrank_fixJ _

/-- **Example 4.9 with the paper's hypothesis.** Only the holonomy `H = T_ij T_jk T_ik⁻¹` has to be
an automorphism of `H₃(𝕆)`. The edge maps are any linear maps between the fibers, with `T_ik`
invertible. -/
theorem three_le_finrank_ker_of_holonomy {W W' : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup W'] [Module ℝ W'] (Tik : W ≃ₗ[ℝ] H3 .O) (Tjk : W →ₗ[ℝ] W')
    (Tij : W' →ₗ[ℝ] H3 .O) (H : AutJ .O) (hH : ∀ x, H x = Tij (Tjk (Tik.symm x))) :
    3 ≤ Module.finrank ℝ (LinearMap.ker ((Tik : W →ₗ[ℝ] H3 .O) - Tij ∘ₗ Tjk)) := by
  have h : LinearMap.ker ((Tik : W →ₗ[ℝ] H3 .O) - Tij ∘ₗ Tjk) =
      (fixJ H).map (Tik.symm : H3 .O →ₗ[ℝ] W) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Submodule.mem_map]
    constructor
    · intro h
      refine ⟨Tik x, ?_, Tik.symm_apply_apply x⟩
      rw [mem_fixJ, hH, Tik.symm_apply_apply]
      exact h.symm
    · rintro ⟨y, hy, rfl⟩
      rw [mem_fixJ, hH] at hy
      simpa using hy.symm
  rw [h, LinearEquiv.finrank_map_eq]
  exact three_le_finrank_fixJ H

/-- **Example 4.9, a generic payload.** If the curvature is not `0`, the payloads that it does not
send to `0` are an open and dense set. -/
theorem generic_payload {Tij Tjk Tik : AutJ .O} (hF : curvature Tij Tjk Tik ≠ 0) :
    IsOpen {u | curvature Tij Tjk Tik u ≠ 0} ∧ Dense {u | curvature Tij Tjk Tik u ≠ 0} := by
  have hc : IsClosed (LinearMap.ker (curvature Tij Tjk Tik) : Set (H3 .O)) :=
    Submodule.closed_of_finiteDimensional _
  refine ⟨hc.isOpen_compl, ?_⟩
  refine interior_eq_empty_iff_dense_compl.1 (Set.not_nonempty_iff_eq_empty.1 fun h => hF ?_)
  exact LinearMap.ker_eq_top.1 (Submodule.eq_top_of_nonempty_interior' _ h)

end RotationSeparation
