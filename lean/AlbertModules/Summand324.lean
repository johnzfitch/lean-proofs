/-
"The Weight-Four Datum", Lemma 2.2 and Lemma 4.1: the summand of dimension 324 of `Sym²V` and the
summand of dimension 324 of `Sym² 𝔣₄` are irreducible, and they are isomorphic.

For `Sym²V` this is the part 324 of equation (23) of "Eiconal Algebras in Dimension Twenty-Six" for
the real eiconal algebra `V`. For `Sym² 𝔣₄` the bilinear map `a, b ↦ (X ↦ D_{a, Xb} + D_{b, Xa})`
from `V × V` to the operators on `𝔣₄` is used.
It is equivariant and its values are symmetric operators. The Casimir operator is 26 on `S324`, and
on the operators on `𝔣₄` it is `36 - 2 A`. So `S324` goes to the eigenspace of `A` for 5, which is
the summand of dimension 324. An example shows that the map is not zero on `S324`. As `S324` is
irreducible, the map is injective on it, and as the dimensions are equal, it is an isomorphism.
-/
import AlbertModules.SymSquare
import AlbertModules.TensorIrreducible
import WeightFourDatum.SymSquareV

namespace AlbertModules

noncomputable section

open EiconalAlgebra WeightFourDatum WeightFourDatum.Albert
open Module (finrank End)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The summand of `Sym²V` -/

lemma S324_eq : S324 = (part324 realE_nondegenerate).toSubmodule := by
  ext t
  exact mem_S324.trans Iff.rfl

/-- The summand of dimension 324 of `Sym²V` contains no subspace that is stable under `𝔣₄`, except
zero and itself. -/
theorem lie_irreducible_S324 {U : Submodule ℝ (V ⊗[ℝ] V)} (hU : U ≤ S324)
    (h : ∀ Z, ∀ x ∈ U, lie2 Z x ∈ U) : U = ⊥ ∨ U = S324 := by
  rw [S324_eq] at hU ⊢
  exact eq_bot_or_eq_part324 realE_nondegenerate realE_rho finrank_V hU ((stable_actV _ _).2 h)

/-! ### The map to the operators on `𝔣₄` -/

/-- The operator `X ↦ D_{a, Xb} + D_{b, Xa}` on `𝔣₄`. -/
def symAct : V →ₗ[ℝ] V →ₗ[ℝ] End ℝ f4 :=
  LinearMap.mk₂ ℝ (fun a b => ddV a ∘ₗ LinearMap.applyₗ b ∘ₗ actV +
      ddV b ∘ₗ LinearMap.applyₗ a ∘ₗ actV)
    (fun a a' b => LinearMap.ext fun X => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, map_add]
      abel)
    (fun r a b => LinearMap.ext fun X => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.applyₗ_apply_apply, map_smul, smul_add])
    (fun a b b' => LinearMap.ext fun X => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, map_add]
      abel)
    (fun r a b => LinearMap.ext fun X => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.applyₗ_apply_apply, map_smul, smul_add])

lemma symAct_apply (a b : V) (X : f4) :
    symAct a b X = ddV a (actV X b) + ddV b (actV X a) := rfl

lemma inner_symAct (a b : V) (X Y : f4) : (inner ℝ (symAct a b X) Y : ℝ) =
    -(2⁻¹ * (inner ℝ (act Y a) (act X b) + inner ℝ (act Y b) (act X a))) := by
  have h : ∀ (a : V) (b : Albert), (inner ℝ (a : Albert) (ev Y b) : ℝ) =
      -inner ℝ ((act Y a : V) : Albert) b := fun a b => by
    have h1 := ev_skew Y a b
    rw [coe_act]; linarith
  rw [symAct_apply, inner_add_left]
  have h1 : ∀ a b : V, (inner ℝ (ddV a b) Y : ℝ) = 2⁻¹ * inner ℝ (a : Albert) (ev Y b) :=
    fun a b => inner_dd _ _ _
  rw [h1, h1, h, h]
  simp only [actV_apply, Submodule.coe_inner, coe_act]
  ring

/-- The map `a ⊗ b ↦ (X ↦ D_{a, Xb} + D_{b, Xa})` from `V ⊗ V` to the operators on `𝔣₄`. -/
def symMap : V ⊗[ℝ] V →ₗ[ℝ] End ℝ f4 := TensorProduct.lift symAct

lemma symMap_tmul (a b : V) : symMap (a ⊗ₜ b) = symAct a b := TensorProduct.lift.tmul a b

lemma symAct_lie (Z : f4) (a b : V) :
    symAct (actV Z a) b + symAct a (actV Z b) = repE Z (symAct a b) := LinearMap.ext fun X => by
  have h1 : ∀ c : V, actV ⁅Z, X⁆ c = actV Z (actV X c) - actV X (actV Z c) := fun c =>
    Subtype.ext (ev_lie_apply _ _ _)
  have h2 : ∀ a b : V, ⁅Z, ddV a b⁆ = ddV (actV Z a) b + ddV a (actV Z b) := repF_ddV Z
  rw [repE_apply, lieE_apply, LinearMap.add_apply, symAct_apply, symAct_apply, symAct_apply,
    symAct_apply, lie_add, h2, h2, h1, h1, map_sub, map_sub]
  abel

lemma symMap_lie2 (Z : f4) (x : V ⊗[ℝ] V) : symMap (lie2 Z x) = repE Z (symMap x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [lie2_tmul, map_add, symMap_tmul, symMap_tmul, symMap_tmul, ← symAct_lie]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

lemma symMap_symm (x : V ⊗[ℝ] V) (X Y : f4) :
    (inner ℝ (symMap x X) Y : ℝ) = inner ℝ X (symMap x Y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [symMap_tmul, real_inner_comm (symAct a b Y) X, inner_symAct, inner_symAct,
      real_inner_comm (act X b) (act Y a), real_inner_comm (act X a) (act Y b), add_comm]
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, hx, hy]

lemma trace_repE (Z : f4) (S : End ℝ f4) : LinearMap.trace ℝ f4 (repE Z S) = 0 := by
  have h1 : repE Z S = repF Z * S - S * repF Z := rfl
  rw [h1, map_sub, LinearMap.trace_mul_comm, sub_self]

lemma casimir_symMap {x : V ⊗[ℝ] V} (hx : x ∈ S324) :
    casimir realE_nondegenerate (ofRep repE) (symMap x) = (26 : ℝ) • symMap x := by
  have h1 := casimir_map realE_nondegenerate (φ := actL ℝ V) (φ' := ofRep repE) symMap
    (fun a b w => by
      rw [delta_realE, ofRep_actV]; exact symMap_lie2 _ w) x
  rw [← h1]
  rw [S324_eq] at hx
  rw [casimir_part324 realE_nondegenerate realE_rho finrank_V x hx, map_smul]

/-- The map takes the summand of `Sym²V` to the one of `Sym² 𝔣₄`. -/
theorem symMap_mem {x : V ⊗[ℝ] V} (hx : x ∈ S324) : symMap x ∈ Sy324 := by
  have h1 := casimir_symMap hx
  refine ⟨⟨symMap_symm x, LinearMap.mem_ker.2 ?_⟩, Module.End.mem_eigenspace_iff.2 ?_⟩
  · rw [casimir_ofRep repE (stdOrthonormalBasis ℝ f4)] at h1
    have h2 := congrArg (LinearMap.trace ℝ f4) h1
    simp only [LinearMap.neg_apply, LinearMap.sum_apply, Module.End.mul_apply, map_neg, map_sum,
      trace_repE, Finset.sum_const_zero, neg_zero, map_smul, smul_eq_mul] at h2
    linarith
  · rw [casimir_repE] at h1
    linear_combination (norm := module) (-2⁻¹ : ℝ) • h1

lemma coe_actV_ddV (a b c : V) :
    (actV (ddV a b) c : Albert) = (a : Albert) * ((b : Albert) * c) - b * ((a : Albert) * c) := by
  rw [actV_apply, coe_act]; exact ev_dd_apply _ _ _

/-- Eight orthogonal elements of `V`, in the first place outside the diagonal. -/
def offV (j : Fin 8) : V := ⟨off 0 (Oct.u j), by
  change Albert.tr (off 0 (Oct.u j)) = 0
  rw [tr_apply]; simp⟩

lemma offV_mul (i j : Fin 8) :
    (offV i : Albert) * offV j = (if i = j then (1 : ℝ) else 0) • (E 1 + E 2) := by
  change off 0 (Oct.u i) * off 0 (Oct.u j) = _
  rw [off_mul_off_self, Oct.inner_u_u]; rfl

lemma offV_mul_ne {i j : Fin 8} (h : i ≠ j) : (offV i : Albert) * offV j = 0 := by
  rw [offV_mul, ite_eq_right h, zero_smul]

lemma offV_mul_unit (j : Fin 8) : (offV j : Albert) * (E 1 + E 2) = offV j := by
  change off 0 (Oct.u j) * _ = off 0 (Oct.u j)
  rw [mul_comm, add_mul, E_mul_off, E_mul_off, ite_eq_right (by decide), ite_eq_right (by decide)]
  module

lemma inner_offV {i j : Fin 8} (h : i ≠ j) : (inner ℝ (offV i) (offV j) : ℝ) = 0 := by
  change (inner ℝ (off 0 (Oct.u i)) (off 0 (Oct.u j)) : ℝ) = 0
  rw [inner_off_off, Oct.inner_u_u, ite_eq_right h]; simp

attribute [local irreducible] offV

lemma actV_offV : actV (ddV (offV 0) (offV 2)) (offV 0) = -offV 2 := Subtype.ext (by
  rw [coe_actV_ddV, offV_mul_ne (show (2 : Fin 8) ≠ 0 by decide), offV_mul, ite_eq_left rfl,
    one_smul, offV_mul_unit, mul_zero, zero_sub, Submodule.coe_neg])

/-- The map is not zero on `S324`. The example is `a ⊗ b + b ⊗ a` for two orthogonal elements `a`,
`b` in the same place outside the diagonal. -/
lemma symMap_ne_zero : ∃ x ∈ S324, symMap x ≠ 0 := by
  have hab : starV (offV 0) (offV 1) = 0 := by
    change traceless ((offV 0 : Albert) * offV 1) = 0
    rw [offV_mul_ne (by decide), map_zero]
  refine ⟨offV 0 ⊗ₜ offV 1 + offV 1 ⊗ₜ offV 0, mem_S324.2 ⟨?_, ?_, ?_⟩, fun h => ?_⟩
  · rw [map_add, swapV_tmul, swapV_tmul, add_comm]
  · rw [map_add, formV_tmul, formV_tmul, inner_offV (by decide), inner_offV (by decide), add_zero]
  · rw [map_add, mulV_tmul, mulV_tmul, starV_comm (offV 1), hab, add_zero]
  · have h5 := LinearMap.congr_fun h (ddV (offV 0) (offV 2))
    rw [map_add, symMap_tmul, symMap_tmul, LinearMap.add_apply, symAct_apply, symAct_apply] at h5
    have h6 : actV (ddV (offV 0) (offV 2)) (offV 1) = 0 := Subtype.ext (by
      rw [coe_actV_ddV, offV_mul_ne (by decide), offV_mul_ne (by decide), mul_zero, mul_zero,
        sub_zero]; rfl)
    rw [h6, actV_offV, map_zero, map_neg, LinearMap.zero_apply] at h5
    have h8 : ddV (offV 1) (offV 2) = 0 := by
      have : (2 : ℝ) • ddV (offV 1) (offV 2) = 0 := by
        linear_combination (norm := module) -h5
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have h9 := inner_dd_dd (offV 1) (offV 2) (offV 1) (offV 2)
    rw [offV_mul, offV_mul, offV_mul_ne (by decide), ← ddV_apply, h8] at h9
    simp only [ite_true, one_smul, inner_zero_left, sub_zero] at h9
    have h10 : E 1 + E 2 = 0 := by simpa using h9
    have h11 := congrArg (fun x : Albert => x.d 1) h10
    simp at h11

/-- The map is injective on the summand of `Sym²V`. -/
theorem symMap_injective {x : V ⊗[ℝ] V} (hx : x ∈ S324) (h0 : symMap x = 0) : x = 0 := by
  have h1 := lie_irreducible_S324 (U := S324 ⊓ LinearMap.ker symMap) inf_le_left fun Z y hy =>
    ⟨(casimir_S324 (stdOrthonormalBasis ℝ f4)).1 Z y hy.1, LinearMap.mem_ker.2 (by
      rw [symMap_lie2, LinearMap.mem_ker.1 hy.2, map_zero])⟩
  rcases h1 with h1 | h1
  · have h2 : x ∈ S324 ⊓ LinearMap.ker symMap := ⟨hx, h0⟩
    rwa [h1, Submodule.mem_bot] at h2
  · obtain ⟨y, hy, hy0⟩ := symMap_ne_zero
    rw [← h1] at hy
    exact (hy0 (LinearMap.mem_ker.1 hy.2)).elim

/-- The summand of `Sym²V` is mapped onto the one of `Sym² 𝔣₄`. -/
theorem map_symMap : S324.map symMap = Sy324 := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun x hx =>
    symMap_mem hx) ?_
  have h1 : S324.map symMap = LinearMap.range (symMap ∘ₗ S324.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [h1, LinearMap.finrank_range_of_inj, finrank_S324, finrank_Sy.2.1]
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun x hx => Subtype.ext (symMap_injective x.2 hx)

/-- The summand of dimension 324 of `Sym² 𝔣₄` contains no subspace that is stable under `𝔣₄`, except
zero and itself. -/
theorem lie_irreducible_Sy324 {U : Submodule ℝ (End ℝ f4)} (hU : U ≤ Sy324)
    (h : ∀ Z, ∀ S ∈ U, lieE Z S ∈ U) : U = ⊥ ∨ U = Sy324 := by
  have h1 := lie_irreducible_S324 (U := S324 ⊓ U.comap symMap) inf_le_left fun Z y hy =>
    ⟨(casimir_S324 (stdOrthonormalBasis ℝ f4)).1 Z y hy.1, by
      change symMap (lie2 Z y) ∈ U
      rw [symMap_lie2]; exact h Z _ hy.2⟩
  have h2 : U = (S324 ⊓ U.comap symMap).map symMap := by
    refine le_antisymm (fun S hS => ?_) ?_
    · have h3 := hU hS
      rw [← map_symMap] at h3
      obtain ⟨x, hx, rfl⟩ := h3
      exact ⟨x, ⟨hx, hS⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hx.2
  rcases h1 with h1 | h1
  · left; rw [h2, h1, Submodule.map_bot]
  · right; rw [h2, h1, map_symMap]

/-! ### The group `F₄` -/

lemma hasDerivAt_onVV (l : V ⊗[ℝ] V →ₗ[ℝ] ℝ) (Z : f4) (x : V ⊗[ℝ] V) :
    HasDerivAt (fun s => l (onVV (flow Z s) x)) (l (lie2 Z x)) 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have h := hasDerivAt_bilin ((TensorProduct.mk ℝ V V).compr₂ l) (hasDerivAt_onV Z a)
      (hasDerivAt_onV Z b)
    simp only [flow_zero, map_one, Module.End.one_apply, LinearMap.compr₂_apply,
      TensorProduct.mk_apply, ← map_add] at h
    exact h
  | add x y hx hy =>
    simp only [map_add]
    exact HasDerivAt.add hx hy

/-- The summand of dimension 324 of `Sym²V` as a subrepresentation. -/
def repS324 : Subrepresentation onVV := ⟨S324, fun g _ hx => onVV_S324 g hx⟩

/-- Lemma 4.1 of "The Weight-Four Datum": the summand of dimension 324 of `Sym²V` is an irreducible
representation of `F₄`. -/
theorem irreducible_S324 : repS324.toRepresentation.IsIrreducible := by
  refine irreducible_subrep _ (fun h => ?_) fun U hU hg => ?_
  · have h1 : S324 = ⊥ := h
    have h2 := finrank_S324
    rw [h1, finrank_bot] at h2
    norm_num at h2
  · exact lie_irreducible_S324 hU fun Z x hx =>
      mem_of_forall_hasDerivAt (fun s => hg (flow Z s) x hx) fun l => hasDerivAt_onVV l Z x

/-- The summand of dimension 324 of `Sym² 𝔣₄` as a subrepresentation. -/
def repSy324 : Subrepresentation onE := ⟨Sy324, fun g _ hS => onE_mem g hS⟩

/-- Lemma 2.2 of "The Weight-Four Datum": the summand of dimension 324 of `Sym² 𝔣₄` is an
irreducible representation of `F₄`. -/
theorem irreducible_Sy324 : repSy324.toRepresentation.IsIrreducible := by
  refine irreducible_subrep _ (fun h => ?_) fun U hU hg => ?_
  · have h1 : Sy324 = ⊥ := h
    have h2 := finrank_Sy.2.1
    rw [h1, finrank_bot] at h2
    norm_num at h2
  · exact lie_irreducible_Sy324 hU fun Z S hS =>
      mem_of_forall_hasDerivAt (fun s => hg (flow Z s) S hS) fun l => hasDerivAt_onE l Z S

/-- The two summands of dimension 324 are isomorphic as modules over `𝔣₄`. -/
def equiv324 : S324 ≃ₗ[ℝ] Sy324 :=
  LinearEquiv.ofBijective (symMap.restrict fun _ hx => symMap_mem hx)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx =>
      Subtype.ext (symMap_injective x.2 (congrArg Subtype.val hx)), fun S => by
        obtain ⟨x, hx, h⟩ := map_symMap.ge S.2
        exact ⟨⟨x, hx⟩, Subtype.ext h⟩⟩

lemma coe_equiv324 (x : S324) : (equiv324 x : End ℝ f4) = symMap x := rfl

/-- `equiv324` commutes with `F₄`. -/
theorem symMap_onVV (g : F4) (x : V ⊗[ℝ] V) : symMap (onVV g x) = onE g (symMap x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [onVV_tmul, symMap_tmul, symMap_tmul]
    refine LinearMap.ext fun X => ?_
    have h1 : ∀ c : V, actV X (F4.onV g c) = F4.onV g (actV (F4.onF g⁻¹ X) c) := fun c => by
      conv_lhs => rw [← onF_inv g X]
      refine Subtype.ext ?_
      rw [actV_apply, coe_act, F4.coe_onV, F4.coe_onV, actV_apply, coe_act]
      exact F4.ev_onF' g _ _
    have h2 : ∀ a b : V, ddV (F4.onV g a) (F4.onV g b) = F4.onF g (ddV a b) := fun a b =>
      (F4.onF_dd g a b).symm
    rw [onE_apply, symAct_apply, symAct_apply, h1, h1, h2, h2, map_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-! ### Lemma 2.2 -/

/-- The three summands of `Sym² 𝔣₄` are independent. -/
theorem iSupIndep_Sy : iSupIndep ![Sy1, Sy324, Sy1053] := by
  let C : End ℝ (End ℝ f4) := -∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
    lieE (stdOrthonormalBasis ℝ f4 c)
  have hinj : Function.Injective ![(0 : ℝ), 26, 40] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h)
  refine ((Module.End.eigenspaces_iSupIndep C).comp hinj).mono fun i S hS => ?_
  refine Module.End.mem_eigenspace_iff.2 ?_
  fin_cases i
  · exact (casimir_Sy.1 S hS).trans (zero_smul ℝ S).symm
  · exact casimir_Sy.2.1 S hS
  · exact casimir_Sy.2.2 S hS

/-- Lemma 2.2 of "The Weight-Four Datum", with the summands named by their dimensions: `Sym² 𝔣₄` is
the direct sum of the line of the identity, a summand of dimension 324 and a summand of dimension
1053, and the last two are irreducible representations of `F₄`. As the dimensions are different, the
decomposition is free of multiplicities. The highest weights are the subject of
`HighestWeights.lean`. -/
theorem symSq_f4 : iSupIndep ![Sy1, Sy324, Sy1053] ∧ Sy1 ⊔ Sy324 ⊔ Sy1053 = Sy ∧
    (finrank ℝ Sy1 = 1 ∧ finrank ℝ Sy324 = 324 ∧ finrank ℝ Sy1053 = 1053) ∧
    repSy324.toRepresentation.IsIrreducible ∧ repSy1053.toRepresentation.IsIrreducible :=
  ⟨iSupIndep_Sy, sup_Sy, finrank_Sy, irreducible_Sy324, irreducible_Sy1053⟩

end

end AlbertModules
