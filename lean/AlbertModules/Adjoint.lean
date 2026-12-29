/-
"Eiconal Algebras in Dimension Twenty-Six", equation (23): on the Albert branch the Lie algebra
`ker D_c = Der(J)` is an irreducible module over itself, and so is the summand `52` of `V ⊗ V`.

The operator `A` of `End V` acts on `ker D_c` by a projection of the commutator with `A`; for `A` in
`ker D_c` this is the commutator (`repDer`). With the maps `x, y ↦ δ(x, y)` this is a copy of the
adjoint module in the sense of `DerModule.lean`. The Casimir operator is 18, so by the scan of the
roots every stable subspace `N ≠ 0` after extension to an algebraically closed field contains the
root vector `δ(b₂, b₃)` of the highest root, for every split basis `b`. The trace form pairs the
vectors of `b` and of the opposite basis to a number that is not zero.
-/
import AlbertModules.TensorIrreducible

namespace AlbertModules

open EiconalAlgebra EiconalAlgebra.MetricAlgebra EiconalAlgebra.TwoTensor
open Module (Basis finrank End)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  [FiniteDimensional k V] (E : EiconalAlgebra k V)

/-! ### The adjoint module -/

omit [CharZero k] [FiniteDimensional k V] in
lemma exists_derProj : ∃ P : End k V →ₗ[k] E.kerDefect.toSubmodule,
    P ∘ₗ E.kerDefect.toSubmodule.subtype = LinearMap.id :=
  LinearMap.exists_leftInverse_of_injective _ (Submodule.ker_subtype _)

/-- A projection of `End V` onto `ker D_c`. -/
noncomputable def derProj : End k V →ₗ[k] E.kerDefect.toSubmodule := (exists_derProj E).choose

omit [CharZero k] [FiniteDimensional k V] in
lemma derProj_coe (X : E.kerDefect.toSubmodule) : derProj E X = X :=
  LinearMap.congr_fun (exists_derProj E).choose_spec X

/-- The action on `ker D_c`. For `A` in `ker D_c` it is the commutator with `A`, see
`repDer_coe`. -/
noncomputable def repDer : End k V →ₗ[k] End k E.kerDefect.toSubmodule where
  toFun A := derProj E ∘ₗ adL k V A ∘ₗ E.kerDefect.toSubmodule.subtype
  map_add' A A' := by rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' a A := by rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

omit [CharZero k] [FiniteDimensional k V] in
lemma repDer_coe {A : End k V} (hA : A ∈ E.kerDefect) (X : E.kerDefect.toSubmodule) :
    (repDer E A X : End k V) = A * X - X * A :=
  congrArg Subtype.val (derProj_coe E ⟨A * X - X * A, E.kerDefect.lie_mem hA X.2⟩)

variable {E} (hB : E.B.Nondegenerate)

/-- `x, y ↦ δ(x, y)` as a map to `ker D_c`. -/
noncomputable def derD : V →ₗ[k] V →ₗ[k] E.kerDefect.toSubmodule :=
  LinearMap.mk₂ k (fun x y => ⟨E.delta x y, delta_mem_kerDefect hB x y⟩)
    (fun x x' y => Subtype.ext (LinearMap.congr_fun (map_add (deltaL E) x x') y))
    (fun a x y => Subtype.ext (LinearMap.congr_fun (map_smul (deltaL E) a x) y))
    (fun x y y' => Subtype.ext (map_add (deltaL E x) y y'))
    (fun a x y => Subtype.ext (map_smul (deltaL E x) a y))

omit [FiniteDimensional k V] in
lemma derD_coe (x y : V) : (derD hB x y : End k V) = E.delta x y := rfl

include hB in
omit [FiniteDimensional k V] in
lemma isRep_repDer : IsRep E (repDer E) := fun x y z w => LinearMap.ext fun X => Subtype.ext <| by
  have h1 := delta_mem_kerDefect hB x y
  have h2 := delta_mem_kerDefect hB z w
  have h3 : E.delta x y * E.delta z w - E.delta z w * E.delta x y ∈ E.kerDefect :=
    E.kerDefect.lie_mem h1 h2
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, Submodule.coe_sub,
    repDer_coe E h3, repDer_coe E h1, repDer_coe E h2, repDer_coe E h2,
    repDer_coe E h1]
  noncomm_ring

variable (h0 : E.rho hB = 0) (hn : finrank k V = 26)

include h0 hn in
/-- `ker D_c` is a copy of the adjoint module. -/
theorem isDerModel_kerDefect :
    IsDerModel E (repDer E) (derD hB) E.kerDefect.toSubmodule.subtype where
  injective := Subtype.val_injective
  apply _ _ := rfl
  equivariant x y u v := Subtype.ext <| by
    have h1 := delta_mem_kerDefect hB x y
    rw [repDer_coe E h1, derD_coe, mul_delta hB h1]; rfl
  span := by
    have h1 := span_delta hB h0 hn
    have h2 : ∀ A ∈ E.kerDefect.toSubmodule,
        A ∈ (Submodule.map₂ (derD hB) ⊤ ⊤).map E.kerDefect.toSubmodule.subtype := fun A hA => by
      rw [← h1] at hA
      refine Submodule.span_le.2 ?_ hA
      rintro _ ⟨p, rfl⟩
      exact ⟨derD hB p.1 p.2, Submodule.apply_mem_map₂ (derD hB) trivial trivial, rfl⟩
    intro X _
    obtain ⟨Y, hY, h4⟩ := h2 X X.2
    rwa [← Subtype.ext h4]

include h0 hn in
/-- The Casimir operator is 18 on `ker D_c`. -/
theorem casimir_repDer (X : E.kerDefect.toSubmodule) :
    casimir hB (repDer E) X = (18 : k) • X := Subtype.ext <| by
  have h1 := casimir_map hB (φ := repDer E) (φ' := adL k V) E.kerDefect.toSubmodule.subtype
    (fun x y X => repDer_coe E (delta_mem_kerDefect hB x y) X) X
  refine h1.trans ?_
  exact casimir_kerDefect hB h0 hn X.2

/-! ### The trace form -/

variable (E) in
/-- The form `tr(X Y)` on `ker D_c`. -/
noncomputable def formDer : LinearMap.BilinForm k E.kerDefect.toSubmodule :=
  LinearMap.mk₂ k (fun X Y => LinearMap.trace k V ((X : End k V) * Y))
    (fun X X' Y => by rw [Submodule.coe_add, add_mul, map_add])
    (fun a X Y => by rw [Submodule.coe_smul, smul_mul_assoc, map_smul])
    (fun X Y Y' => by rw [Submodule.coe_add, mul_add, map_add])
    (fun a X Y => by rw [Submodule.coe_smul, mul_smul_comm, map_smul])

omit [CharZero k] [FiniteDimensional k V] in
lemma formDer_apply (X Y : E.kerDefect.toSubmodule) :
    formDer E X Y = LinearMap.trace k V ((X : End k V) * Y) := rfl

include hB in
omit [FiniteDimensional k V] in
lemma isInvariant_formDer : IsInvariant E (repDer E) (formDer E) := fun x y X Y => by
  have h1 := delta_mem_kerDefect hB x y
  rw [formDer_apply, formDer_apply, repDer_coe E h1, repDer_coe E h1, sub_mul, mul_sub, map_sub,
    map_sub, mul_assoc, mul_assoc, LinearMap.trace_mul_comm k (E.delta x y), mul_assoc]
  ring

include h0 hn in
/-- `tr(δ(x, y) δ(z, w)) = 3 B(δ(z, w) x, y)`. -/
lemma formDer_derD (x y z w : V) :
    formDer E (derD hB x y) (derD hB z w) = 3 * E.B (E.delta z w x) y := by
  have h1 := pair_delta hB x y (E.deltaSo z w)
  have h2 : (Rstar hB (E.deltaSo z w) : End k V) = (3 / 2 : k) • E.delta z w :=
    Rstar_eq hB h0 hn (delta_mem_kerDefect hB z w)
  rw [h2, pair_apply] at h1
  have h3 : formDer E (derD hB x y) (derD hB z w) =
    LinearMap.trace k V ((E.deltaSo x y : End k V) * (E.deltaSo z w : End k V)) := rfl
  rw [h3]
  rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  linear_combination (-2 : k) * h1

section Extension

variable {K : Type*} [Field K] [Algebra k K]

include h0 hn in
/-- The trace form after extension of scalars. -/
lemma formDer_extBil (x y z w : K ⊗[k] V) : (formDer E).baseChange K (extBil K (derD hB) x y)
    (extBil K (derD hB) z w) = 3 * (E.baseChange K).B ((E.baseChange K).delta z w x) y := by
  simp only [← deltaL_apply]
  induction x with
  | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h', mul_add]
  | tmul a x =>
  induction y with
  | add y y' h h' => simp only [map_add, LinearMap.add_apply, h, h', mul_add]
  | tmul c y =>
  induction z with
  | add z z' h h' => simp only [map_add, LinearMap.add_apply, h, h', mul_add]
  | tmul d z =>
  induction w with
  | add w w' h h' => simp only [map_add, LinearMap.add_apply, h, h', mul_add]
  | tmul e w =>
    rw [extBil_tmul, extBil_tmul, LinearMap.BilinForm.baseChange_tmul, formDer_derD hB h0 hn,
      deltaL_apply, delta_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      TensorProduct.smul_tmul', baseChange_B_tmul]
    simp only [Algebra.smul_def, map_mul, map_ofNat, Algebra.algebraMap_self_apply]
    ring

end Extension

/-! ### Irreducibility -/

lemma pairing_value : pairing (deltaC (opp 2) (opp 3) 2) 3 ≠ 0 := by decide +kernel

/-- `B(δ(b'₂, b'₃) b₂, b₃) ≠ 0` for a split basis `b` and the opposite basis `b'`. -/
lemma form_delta_oppBasis {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
    {F : EiconalAlgebra K W} {b : Basis (Fin 26) K W} (h : IsSplitBasis F.toMetricAlgebra b) :
    F.B (F.delta (oppBasis b 2) (oppBasis b 3) (b 2)) (b 3) ≠ 0 := by
  have hs : ∀ i, (sgn i : K) ≠ 0 := fun i h1 => by
    have h2 := congrArg (Int.cast (R := K)) (sgn_mul_self i)
    rw [Int.cast_mul, h1, zero_mul, Int.cast_one] at h2
    exact zero_ne_one h2
  rw [oppBasis_apply, oppBasis_apply, delta_smul_smul, LinearMap.smul_apply, ← ext_coe b 2,
    ← ext_coe b 3, map_smul, LinearMap.smul_apply]
  refine smul_ne_zero (mul_ne_zero (hs _) (hs _)) ?_
  have h1 := delta_ext h (opp 2) (opp 3) 2
  have h2 : F.B (F.delta (ext b (opp 2)) (ext b (opp 3)) (ext b 2)) (ext b 3) =
      (36 : K)⁻¹ * (pairing (deltaC (opp 2) (opp 3) 2) 3 : K) := by
    rw [h1, map_smul, LinearMap.smul_apply, h.form_eval, smul_eq_mul]
  refine ne_of_eq_of_ne h2 (mul_ne_zero (by norm_num) (Int.cast_ne_zero.2 pairing_value))

include hB h0 hn in
/-- `ker D_c` has no stable subspaces except zero and itself. -/
theorem eq_bot_or_eq_top_kerDefect (U : Submodule k E.kerDefect.toSubmodule)
    (hU : Stable E (repDer E) U) : U = ⊥ ∨ U = ⊤ := by
  let K := AlgebraicClosure k
  have hBK := baseChange_nondegenerate K hB
  have hD := isDerModel_kerDefect hB h0 hn
  have hc : ∀ X ∈ (⊤ : Submodule k E.kerDefect.toSubmodule),
      casimir hB (repDer E) X = (18 : k) • X := fun X _ => casimir_repDer hB h0 hn X
  have hcK : ∀ u, casimir hBK (extRep K (repDer E)) u = (18 : K) • u := fun u => by
    rw [casimir_extend_of_eq K hB hc u (by rw [Submodule.baseChange_top]; trivial), map_ofNat]
  obtain ⟨b, h⟩ := exists_splitBasis_closure k hB h0 hn
  refine eq_bot_or_eq_of_form K (S := ⊤) (v := extBil K (derD hB) (b 2) (b 3))
    (v' := extBil K (derD hB) (oppBasis b 2) (oppBasis b 3)) (fun _ _ _ _ => trivial)
    (isInvariant_formDer hB) (fun N _ hN hst => ⟨?_, ?_⟩) ?_ le_top hU
  · exact (hD.mem_of_stable h hBK (isRep_repDer hB) hN hst fun u _ => hcK u).1
  · exact (hD.mem_of_stable h.opp hBK (isRep_repDer hB) hN hst fun u _ => hcK u).1
  · rw [formDer_extBil hB h0 hn]
    exact mul_ne_zero (by norm_num) (form_delta_oppBasis h)

include h0 hn in
/-- The summand **52** of `Λ²V` in (23) is an irreducible module over `ker D_c`. -/
theorem isIrreducible_part52 : LieModule.IsIrreducible k E.kerDefect (part52 hB) := by
  refine isIrreducible_of_range hB (φ := repDer E)
    (opTensor hB ∘ₗ E.kerDefect.toSubmodule.subtype) (fun x y X => ?_)
    (fun h1 => ?_) ?_ (eq_bot_or_eq_top_kerDefect hB h0 hn)
  · have hX := delta_mem_kerDefect hB x y
    change opTensor hB (repDer E (E.delta x y) X : End k V) = act _ (opTensor hB (X : End k V))
    rw [act_opTensor hB hX.1, repDer_coe E hX]
  · have h2 := finrank_part52 hB h0 hn
    rw [h1] at h2
    exact absurd (h2.symm.trans (finrank_bot k _)) (by norm_num)
  · rw [LinearMap.range_comp, Submodule.range_subtype]; rfl

end AlbertModules
