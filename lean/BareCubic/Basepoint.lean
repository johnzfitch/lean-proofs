/-
"Eiconal Algebras in Dimension Twenty-Six", Corollary 13.2 (From 78 to 52 dimensions), with the
types `E₆` and `F₄`.

Under the hypotheses of Theorem 13.1 let `e` be a vector with `N(e) ≠ 0`. The elements of `𝔥_N` that
kill `e` are a Lie algebra isomorphic to `f4 = Der(H₃(𝕆))`, of type `F₄` and dimension 52. The map
`X ↦ X e` has this Lie algebra as its kernel, and its image is the space of the vectors of trace
zero, which has dimension `26 = 78 - 52`.
-/
import BareCubic.Theorem

namespace BareCubic

open Module EiconalAlgebra F4Rigidity LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

-- unfolding the model in unification is slow
attribute [local irreducible] albertModel

/-- The elements of the stabilizer `𝔥_N` of the cubic form that kill the vector `e`. -/
def pointStab {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    (F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k) (e : W) : LieSubalgebra k (Module.End k W) where
  carrier := {X | X ∈ cubicStab F ∧ X e = 0}
  add_mem' h h' := ⟨(cubicStab F).add_mem h.1 h'.1, by
    rw [LinearMap.add_apply, h.2, h'.2, add_zero]⟩
  zero_mem' := ⟨(cubicStab F).zero_mem, rfl⟩
  smul_mem' a X h := ⟨(cubicStab F).smul_mem a h.1, by rw [LinearMap.smul_apply, h.2, smul_zero]⟩
  lie_mem' {X Y} h h' := ⟨(cubicStab F).lie_mem h.1 h'.1, by
    change X (Y e) - Y (X e) = 0
    rw [h.2, h'.2, map_zero, map_zero, sub_zero]⟩

section Model

variable (k : Type*) [Field k] [CharZero k]

/-- The elements of `e6 k` that kill the unit of `H₃(𝕆)` are the derivations. -/
theorem nonempty_f4_equiv :
    Nonempty (f4 k ≃ₗ⁅k⁆ pointStab (albertModel k).cubicNorm.n (1 : (albertModel k).J)) := by
  have hB := albertModel_nondegenerate k
  have h2 : 2 ≤ finrank k (Std k) := by rw [finrank_albertModel]; norm_num
  let f : f4 k →ₗ⁅k⁆ pointStab (albertModel k).cubicNorm.n (1 : (albertModel k).J) :=
    { toFun := fun A => ⟨derIncl hB h2 A, (derIncl hB h2 A).2, by
        rw [derIncl_apply, J.one_im, map_zero, map_zero]⟩
      map_add' := fun A B => by
        have h := congrArg Subtype.val (map_add (derIncl hB h2) A B)
        exact Subtype.ext h
      map_smul' := fun a A => by
        have h := congrArg Subtype.val (map_smul (derIncl hB h2) a A)
        exact Subtype.ext h
      map_lie' := fun {A B} => by
        have h := congrArg Subtype.val (LieHom.map_lie (derIncl hB h2) A B)
        exact Subtype.ext h }
  refine ⟨LieEquiv.ofBijective f ⟨fun A B h => ?_, fun X => ?_⟩⟩
  · exact Subtype.ext (LinearMap.ext fun x => J.ofV_injective
      (LinearMap.congr_fun (congrArg Subtype.val h) (J.ofV (albertModel k) x)))
  · obtain ⟨A, hA⟩ := exists_derIncl hB h2 (X := ⟨X, X.2.1⟩) X.2.2
    have h := congrArg Subtype.val hA
    exact ⟨A, Subtype.ext h⟩

end Model

/-- Corollary 13.2 (From 78 to 52 dimensions), the types. Under the hypotheses of Theorem 13.1 let
`N(e) ≠ 0`. Then `𝔥_N`, of dimension 78, is of type `E₆`, and the elements of `𝔥_N` that kill `e`
are a Lie algebra isomorphic to `f4 k`, which is of type `F₄` and has dimension 52. The vectors
`X e` with `X ∈ 𝔥_N` are the vectors `x` of trace zero, that is, with `F(e,e,x) = 0`, and they are a
space of dimension 26. -/
theorem basepoint_costs_26 {k W : Type*} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup W]
    [Module k W] {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} (hW : finrank k W = 27)
    (h12 : ∀ x y z, F x y z = F y x z) (h23 : ∀ x y z, F x y z = F x z y)
    (hd : finrank k (cubicStab F) = 78) (hirr : ActsIrr (cubicStab F)) {e : W}
    (he : F e e e ≠ 0) :
    (∃ _ : FiniteDimensional k (cubicStab F), IsTypeE6 k (cubicStab F)) ∧
      Nonempty (pointStab F e ≃ₗ⁅k⁆ f4 k) ∧ IsTypeF4 k (f4 k) ∧ finrank k (pointStab F e) = 52 ∧
      (∀ x, F e e x = 0 ↔ ∃ X ∈ cubicStab F, X e = x) ∧
      finrank k (LinearMap.ker (F e e)) = 26 := by
  have : FiniteDimensional k W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨D, h1, h2, -⟩ := exists_springer hW h12 h23 hd hirr he
  obtain ⟨hT, h3, h4, -⟩ := isAlbert_of_norm hW h12 h23 hd hirr D (a := (F e e e)⁻¹)
    fun x => by rw [h2, div_eq_inv_mul]
  have hB := D.toEiconal_nondegenerate hT
  obtain ⟨g₀, g1, g2⟩ := (recovery hB (albertModel_nondegenerate k) (by omega)).1.1
    (albert_unique_of_isAlgClosed hB (albertModel_nondegenerate k) h3 (finrank_albertModel k) h4
      (albert_branch_occurs k).2.2.1)
  let g : W ≃ₗ[k] (albertModel k).J := D.unitizationEquiv.symm.trans g₀
  have hg1 : g e = 1 := by
    change g₀ (D.unitizationEquiv.symm e) = 1
    rw [← h1, ← D.unitizationEquiv_one, LinearEquiv.symm_apply_apply, g2]
  have hg : ∀ x y z, (albertModel k).cubicNorm.n (g x) (g y) (g z) = (F e e e)⁻¹ * F x y z := by
    refine trilinear_eq h12 h23 (albertModel k).cubicNorm.n_swap (albertModel k).cubicNorm.n_swap'
      g.toLinearMap fun x => ?_
    refine ((albertModel k).cubicData_norm (g x)).trans ?_
    change (albertModel k).norm (g₀ (D.unitizationEquiv.symm x)) = _
    rw [g1, ← D.unitizationEquiv_norm, LinearEquiv.apply_symm_apply, h2, div_eq_inv_mul]
  have hmem := mem_cubicStab_conj g (inv_ne_zero he) hg
  have hpt : ∀ X, X ∈ pointStab F e ↔
      g.conj X ∈ pointStab (albertModel k).cubicNorm.n (1 : (albertModel k).J) := fun X => by
    refine and_congr (hmem X) ?_
    rw [← hg1, LinearEquiv.conj_apply_apply, g.symm_apply_apply, LinearEquiv.map_eq_zero_iff]
  obtain ⟨f₁⟩ := nonempty_lieEquiv g hpt
  obtain ⟨f₂⟩ := nonempty_f4_equiv k
  have hker : finrank k (LinearMap.ker (F e e)) = 26 := by
    have h5 := (F e e).finrank_range_add_finrank_ker
    have h6 : LinearMap.range (F e e) = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.surjective fun h => he (by rw [h]; rfl))
    rw [h6, finrank_top, finrank_self, hW] at h5
    omega
  refine ⟨(stabilizer_isTypeE6 hW h12 h23 (fun h => he (by rw [h]; rfl)) hd hirr).1,
    ⟨f₁.trans f₂.symm⟩, isTypeF4_f4, ?_, fun x => ⟨fun hx => ?_, ?_⟩, hker⟩
  · rw [(f₁.trans f₂.symm).toLinearEquiv.finrank_eq, isTypeF4_f4.finrank_eq]
  · -- multiplication by `g x`, which has trace zero
    have h5 : g x = J.ofV (albertModel k) (g x).im := by
      have h6 := hg e e x
      rw [hx, mul_zero, hg1] at h6
      have h7 : (albertModel k).tr (g x) = 3 * (albertModel k).cubicNorm.n 1 1 (g x) :=
        ((albertModel k).cubicData_tr (g x)).symm
      rw [h6, mul_zero] at h7
      have h8 : 3 * (g x).re = 0 := h7
      exact J.ext ((mul_eq_zero.1 h8).resolve_left three_ne) rfl
    refine ⟨g.conj.symm (mulV (albertModel k) (g x).im), (hmem _).2 ?_, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      exact mulV_mem_stab _
    · have h6 := LinearMap.congr_fun
        (g.conj.apply_symm_apply (mulV (albertModel k) (g x).im)) (g e)
      rw [LinearEquiv.conj_apply_apply, g.symm_apply_apply, hg1, mulV_apply, mul_one, ← h5] at h6
      exact g.injective h6
  · rintro ⟨X, hX, rfl⟩
    exact (mem_cubicStab_iff h12 h23 X).1 hX e

end BareCubic
