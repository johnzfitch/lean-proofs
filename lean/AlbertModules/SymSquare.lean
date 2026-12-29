/-
"The Weight-Four Datum", Lemma 2.2: the summand of dimension 1053 of `Sym² 𝔣₄` is irreducible.

In `WeightFourDatum/SymChannels.lean` the space `Sym² 𝔣₄` is the space of the symmetric operators on
`𝔣₄`, and `Sy1053` is the summand of dimension 1053, on which the Casimir operator is 40. The
operators on `𝔣₄` are spanned by the operators `⟨X, ·⟩ Y`, which are an equivariant product of two
adjoint modules. By the scan in `DerModule.lean` every stable subspace `N ≠ 0` of the complexified
summand contains `⟨D, ·⟩ D` for the root vector `D = D(b₂, b₃)` of the root `ω₁`. The form
`tr(Sᵀ S')` is invariant and positive definite, so the real summand has no stable subspaces except
zero and itself (`lie_irreducible_Sy1053`). The group `F₄` acts on the operators by conjugation
(`onE`), and the summand is an irreducible representation of the group (`irreducible_Sy1053`).
-/
import AlbertModules.DerModule
import AlbertModules.RealModel
import WeightFourDatum.SymChannels

namespace AlbertModules

noncomputable section

open EiconalAlgebra WeightFourDatum
open Module (Basis finrank End)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### `𝔣₄` as a copy of the adjoint module -/

/-- The adjoint action of `𝔣₄`. -/
def repF : f4 →ₗ[ℝ] End ℝ f4 := (LieAlgebra.ad ℝ f4 : f4 →ₗ[ℝ] End ℝ f4)

lemma repF_apply (Z X : f4) : repF Z X = ⁅Z, X⁆ := rfl

lemma repF_lie (X Y : f4) : repF ⁅X, Y⁆ = repF X * repF Y - repF Y * repF X :=
  LinearMap.ext fun Z => by
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    simp only [repF_apply]
    rw [lie_lie]

/-- `D_{a,b}` for traceless `a` and `b`, as a bilinear map. -/
def ddV : V →ₗ[ℝ] V →ₗ[ℝ] f4 := (dd.domRestrict₁₂ V V)

lemma ddV_apply (a b : V) : ddV a b = dd (a : Albert) b := rfl

lemma repF_ddV (Z : f4) (a b : V) :
    repF Z (ddV a b) = ddV (actV Z a) b + ddV a (actV Z b) := by
  rw [repF_apply, ddV_apply, lie_dd, ddV_apply, ddV_apply, actV_apply, actV_apply, coe_act, coe_act]

lemma isEquivariant_ddV : IsEquivariant realE LinearMap.id LinearMap.id (ofRep repF) ddV :=
  fun x y u v => by
    rw [ofRep_delta, repF_ddV, ← delta_realE, LinearMap.id_apply]

/-- `𝔣₄` is a copy of the adjoint module. -/
theorem isDerModel_f4 : IsDerModel realE (ofRep repF) ddV actV where
  injective := actV_injective
  apply x y := by rw [delta_realE, ddV_apply]
  equivariant := isEquivariant_ddV
  span := by
    rw [← span_dd_V, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.apply_mem_map₂ ddV (m := p.1) (n := p.2) Submodule.mem_top Submodule.mem_top

/-! ### The operators on `𝔣₄` -/

/-- The action of `𝔣₄` on the operators on `𝔣₄`. -/
def repE : f4 →ₗ[ℝ] End ℝ (End ℝ f4) where
  toFun := lieE
  map_add' X Y := LinearMap.ext fun S => LinearMap.ext fun U => by
    simp only [LinearMap.add_apply, lieE_apply, add_lie, map_add]; abel
  map_smul' r X := LinearMap.ext fun S => LinearMap.ext fun U => by
    simp only [LinearMap.smul_apply, lieE_apply, smul_lie, map_smul, RingHom.id_apply, smul_sub]

lemma repE_apply (Z : f4) : repE Z = lieE Z := rfl

lemma repE_lie (X Y : f4) : repE ⁅X, Y⁆ = repE X * repE Y - repE Y * repE X :=
  LinearMap.ext fun S => LinearMap.ext fun U => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, repE_apply, lieE_apply, lie_lie, map_sub,
      lie_sub]
    abel

/-- The operator `⟨X, ·⟩ Y` of rank one. -/
def rankOne : f4 →ₗ[ℝ] f4 →ₗ[ℝ] End ℝ f4 :=
  LinearMap.mk₂ ℝ (fun X Y => (innerₗ f4 X).smulRight Y)
    (fun X X' Y => LinearMap.ext fun U => by simp [add_smul])
    (fun r X Y => LinearMap.ext fun U => by simp [mul_smul])
    (fun X Y Y' => LinearMap.ext fun U => by simp)
    (fun r X Y => LinearMap.ext fun U => smul_comm _ _ _)

lemma rankOne_apply (X Y U : f4) : rankOne X Y U = (inner ℝ X U : ℝ) • Y := rfl

lemma inner_lie_f4 (Z U W : f4) : (inner ℝ ⁅Z, U⁆ W : ℝ) = -inner ℝ U ⁅Z, W⁆ := by
  rw [← lie_skew, inner_neg_left, inner_lie]

lemma lieE_rankOne (Z X Y : f4) :
    repE Z (rankOne X Y) = rankOne (repF Z X) Y + rankOne X (repF Z Y) := LinearMap.ext fun U => by
  rw [LinearMap.add_apply, repE_apply, lieE_apply, rankOne_apply, rankOne_apply, rankOne_apply,
    rankOne_apply, repF_apply, repF_apply, inner_lie_f4, lie_smul]
  module

lemma isEquivariant_rankOne :
    IsEquivariant realE (ofRep repF) (ofRep repF) (ofRep repE) rankOne :=
  isEquivariant_ofRep lieE_rankOne

lemma top_le_rankOne : (⊤ : Submodule ℝ (End ℝ f4)) ≤ Submodule.map₂ rankOne ⊤ ⊤ := by
  intro S _
  let t := stdOrthonormalBasis ℝ f4
  have h : S = ∑ c, rankOne (t c) (S (t c)) := LinearMap.ext fun U => by
    conv_lhs => rw [← t.sum_repr' U, map_sum]
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, rankOne_apply]
  rw [h]
  exact Submodule.sum_mem _ fun c _ => Submodule.apply_mem_map₂ rankOne trivial trivial

/-- The form `∑ ⟨S T_C, S' T_C⟩` on the operators on `𝔣₄`. -/
def hsForm : LinearMap.BilinForm ℝ (End ℝ f4) :=
  ∑ c, (innerₗ f4).compl₁₂ (LinearMap.applyₗ (stdOrthonormalBasis ℝ f4 c))
    (LinearMap.applyₗ (stdOrthonormalBasis ℝ f4 c))

lemma hsForm_apply (S S' : End ℝ f4) : hsForm S S' = ∑ c,
    (inner ℝ (S (stdOrthonormalBasis ℝ f4 c)) (S' (stdOrthonormalBasis ℝ f4 c)) : ℝ) := by
  rw [hsForm, LinearMap.sum_apply, LinearMap.sum_apply]; rfl

lemma hsForm_pos {S : End ℝ f4} (hS : S ≠ 0) : 0 < hsForm S S := by
  rw [hsForm_apply]
  have h1 : ∀ c, 0 ≤ (inner ℝ (S (stdOrthonormalBasis ℝ f4 c))
      (S (stdOrthonormalBasis ℝ f4 c)) : ℝ) := fun c => real_inner_self_nonneg
  refine (Finset.sum_nonneg fun c _ => h1 c).lt_of_ne' fun h0 => hS ?_
  refine (stdOrthonormalBasis ℝ f4).toBasis.ext fun c => ?_
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => h1 c).1 h0 c (Finset.mem_univ c)
  rw [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply]
  exact inner_self_eq_zero.1 h2

lemma hsForm_invariant (Z : f4) (S S' : End ℝ f4) :
    hsForm (repE Z S) S' = -hsForm S (repE Z S') := by
  let t := stdOrthonormalBasis ℝ f4
  have h1 := sum_skew_bil t ((innerₗ f4).compl₁₂ S S') (Z := repF Z) fun x y => by
    rw [repF_apply, repF_apply, inner_lie_f4]
  simp only [LinearMap.compl₁₂_apply, innerₗ_apply_apply, repF_apply] at h1
  rw [hsForm_apply, hsForm_apply]
  simp only [repE_apply, lieE_apply, inner_sub_left, inner_sub_right, inner_lie_f4,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  linarith

/-! ### The summand of dimension 1053 -/

lemma casimir_repE (S : End ℝ f4) : casimir realE_nondegenerate (ofRep repE) S =
    (36 : ℝ) • S - (2 : ℝ) • opA S := by
  rw [casimir_ofRep repE (stdOrthonormalBasis ℝ f4)]
  exact casimir_opA S

/-- Every stable subspace `N ≠ 0` of the complexified summand of dimension 1053 of `Sym² 𝔣₄`
contains the operator `⟨D, ·⟩ D` for the root vector `D = D(b₂, b₃)` of a split basis, and this
vector is not zero. -/
theorem mem_of_stable_Sy1053 {b : Basis (Fin 26) ℂ (ℂ ⊗[ℝ] V)}
    (h : IsSplitBasis (realE.baseChange ℂ).toMetricAlgebra b)
    {N : Submodule ℂ (ℂ ⊗[ℝ] End ℝ f4)} (hNS : N ≤ Sy1053.baseChange ℂ) (hN : N ≠ ⊥)
    (hst : Stable (realE.baseChange ℂ) (extRep ℂ (ofRep repE)) N) :
    extBil ℂ rankOne (extBil ℂ ddV (b 2) (b 3)) (extBil ℂ ddV (b 2) (b 3)) ∈ N ∧
      extBil ℂ rankOne (extBil ℂ ddV (b 2) (b 3)) (extBil ℂ ddV (b 2) (b 3)) ≠ 0 :=
  isDerModel_f4.mem_of_stable_mul h isEquivariant_rankOne top_le_rankOne
    (baseChange_nondegenerate ℂ realE_nondegenerate) (isRep_ofRep repE_lie) hN hst fun u hu => by
      have h1 : ∀ S ∈ Sy1053, casimir realE_nondegenerate (ofRep repE) S = (40 : ℝ) • S :=
        fun S hS => by
          rw [casimir_repE, Module.End.mem_eigenspace_iff.1 hS.2]; module
      rw [casimir_extend_of_eq ℂ realE_nondegenerate h1 u (hNS hu)]
      simp

/-- The summand of dimension 1053 of `Sym² 𝔣₄` contains no subspace that is stable under `𝔣₄`,
except zero and itself. -/
theorem lie_irreducible_Sy1053 {U : Submodule ℝ (End ℝ f4)} (hU : U ≤ Sy1053)
    (h : ∀ Z, ∀ S ∈ U, lieE Z S ∈ U) : U = ⊥ ∨ U = Sy1053 := by
  obtain ⟨b, hb⟩ := exists_splitBasis_complex
  exact eq_bot_or_eq_of_pos ℂ ((stable_ofRep repE _).2 diag1053.2.1) (β := hsForm)
    (isInvariant_ofRep hsForm_invariant) (fun _ hS => hsForm_pos hS)
    (fun N hN h0 hst => mem_of_stable_Sy1053 hb hN h0 hst) hU ((stable_ofRep repE _).2 h)

/-! ### The group `F₄` -/

/-- The action of `F₄` on the operators on `𝔣₄`, by conjugation. -/
def onE : Representation ℝ F4 (End ℝ f4) := F4.onF.linHom F4.onF

lemma onE_apply (g : F4) (S : End ℝ f4) (X : f4) :
    onE g S X = F4.onF g (S (F4.onF g⁻¹ X)) := rfl

lemma onF_inv (g : F4) (X : f4) : F4.onF g (F4.onF g⁻¹ X) = X := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

lemma onF_inv' (g : F4) (X : f4) : F4.onF g⁻¹ (F4.onF g X) = X := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

lemma onE_rankOne (g : F4) (X Y : f4) :
    onE g (rankOne X Y) = rankOne (F4.onF g X) (F4.onF g Y) := LinearMap.ext fun U => by
  rw [onE_apply, rankOne_apply, rankOne_apply, map_smul, ← F4.inner_onF g X, onF_inv]

lemma hasDerivAt_onE (l : End ℝ f4 →ₗ[ℝ] ℝ) (Z : f4) (S : End ℝ f4) :
    HasDerivAt (fun s => l (onE (flow Z s) S)) (l (lieE Z S)) 0 := by
  let P : Submodule ℝ (End ℝ f4) :=
    { carrier := {S | HasDerivAt (fun s => l (onE (flow Z s) S)) (l (lieE Z S)) 0}
      add_mem' := fun {x y} hx hy => by
        change HasDerivAt _ _ _
        simp only [map_add]
        exact HasDerivAt.add hx hy
      zero_mem' := by
        change HasDerivAt _ _ _
        simp only [map_zero]
        exact hasDerivAt_const _ _
      smul_mem' := fun r x hx => by
        change HasDerivAt _ _ _
        simp only [map_smul]
        exact HasDerivAt.const_smul r hx }
  have hP : Submodule.map₂ rankOne ⊤ ⊤ ≤ P := Submodule.map₂_le.2 fun X _ Y _ => by
    change HasDerivAt _ _ _
    have h := hasDerivAt_bilin (rankOne.compr₂ l) (hasDerivAt_onF Z X) (hasDerivAt_onF Z Y)
    simp only [flow_zero, map_one, Module.End.one_apply, LinearMap.compr₂_apply] at h
    rw [← repE_apply, lieE_rankOne, map_add]
    simp only [onE_rankOne]
    exact h
  exact hP (top_le_rankOne trivial)

lemma onF_lie (g : F4) (X Y : f4) : F4.onF g ⁅X, Y⁆ = ⁅F4.onF g X, F4.onF g Y⁆ := by
  refine ev_injective (LinearMap.ext fun x => ?_)
  rw [ev_lie_apply, F4.ev_onF, ev_lie_apply, map_sub, F4.ev_onF, F4.ev_onF, F4.ev_onF, F4.ev_onF,
    F4.inv_apply, F4.inv_apply]

/-- The isometry of `𝔣₄` that is given by `g`. -/
def isoF (g : F4) : f4 ≃ₗᵢ[ℝ] f4 :=
  (LinearEquiv.ofLinearMap (F4.onF g) (F4.onF g⁻¹) (LinearMap.ext (onF_inv g))
    (LinearMap.ext (onF_inv' g))).isometryOfInner fun X Y => F4.inner_onF g X Y

lemma isoF_apply (g : F4) (X : f4) : isoF g X = F4.onF g X := rfl

lemma onE_opA (g : F4) (S : End ℝ f4) : onE g (opA S) = opA (onE g S) := by
  let t := stdOrthonormalBasis ℝ f4
  refine LinearMap.ext fun X => ?_
  let B : f4 →ₗ[ℝ] f4 →ₗ[ℝ] f4 := LinearMap.mk₂ ℝ (fun u v => ⁅u, onE g S ⁅v, X⁆⁆)
    (fun _ _ _ => by rw [add_lie]) (fun _ _ _ => by rw [smul_lie])
    (fun _ _ _ => by rw [add_lie, map_add, lie_add])
    (fun _ _ _ => by rw [smul_lie, map_smul, lie_smul])
  have h : ∑ c, ⁅F4.onF g (t c), onE g S ⁅F4.onF g (t c), X⁆⁆ = ∑ c, ⁅t c, onE g S ⁅t c, X⁆⁆ := by
    have h1 := sum_basis (t.map (isoF g)) t B
    simp only [OrthonormalBasis.map_apply, isoF_apply] at h1
    exact h1
  rw [onE_apply, opA_apply, opA_apply, map_neg, map_sum, ← h]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  rw [onF_lie, onE_apply, onF_lie, onF_inv']

lemma onE_mem (g : F4) {c : ℝ} {S : End ℝ f4} (hS : S ∈ Sy0 ⊓ Module.End.eigenspace opA c) :
    onE g S ∈ Sy0 ⊓ Module.End.eigenspace opA c := by
  refine ⟨⟨fun X Y => ?_, LinearMap.mem_ker.2 ?_⟩, Module.End.mem_eigenspace_iff.2 ?_⟩
  · have h1 := F4.inner_onF g (S (F4.onF g⁻¹ X)) (F4.onF g⁻¹ Y)
    have h2 := F4.inner_onF g (F4.onF g⁻¹ X) (S (F4.onF g⁻¹ Y))
    rw [onF_inv] at h1 h2
    rw [onE_apply, onE_apply, h1, h2]
    exact hS.1.1 _ _
  · have h1 : onE g S = F4.onF g * (S * F4.onF g⁻¹) := rfl
    rw [h1, LinearMap.trace_mul_comm, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    exact LinearMap.mem_ker.1 hS.1.2
  · rw [← onE_opA, Module.End.mem_eigenspace_iff.1 hS.2, map_smul]

/-- The summand of dimension 1053 of `Sym² 𝔣₄` as a subrepresentation. -/
def repSy1053 : Subrepresentation onE := ⟨Sy1053, fun g _ hS => onE_mem g hS⟩

/-- Lemma 2.2 of "The Weight-Four Datum": the summand of dimension 1053 of `Sym² 𝔣₄` is an
irreducible representation of `F₄`. -/
theorem irreducible_Sy1053 : repSy1053.toRepresentation.IsIrreducible := by
  refine irreducible_subrep _ (fun h => ?_) fun U hU hg => ?_
  · have h1 : Sy1053 = ⊥ := h
    have h2 := finrank_Sy.2.2
    rw [h1, finrank_bot] at h2
    norm_num at h2
  · exact lie_irreducible_Sy1053 hU fun Z S hS =>
      mem_of_forall_hasDerivAt (fun s => hg (flow Z s) S hS) fun l => hasDerivAt_onE l Z S

end

end AlbertModules
