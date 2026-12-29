/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 3.9 and Appendix B: the equivariant trilinear maps on the full algebra
`J = ℝ e ⊕ V`, and the first count of Proposition 4.17.

`J ⊗ J` is equivalent to `2 R₁ ⊕ 3 R₂₆ ⊕ R₅₂ ⊕ R₂₇₃ ⊕ R₃₂₄`: the components of `x ⊗ y` are formed
with the trace and the projection of each argument. So the space of the equivariant trilinear maps
has dimension `4 + 9 + 3 = 16`. The sixteen maps of Appendix B are independent, which is seen by
taking each argument in `ℝ e` or in `V`, so they are a basis.
-/
import AlbertPairChannels.Channels

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct Representation
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-- The action of `F₄` on `J ⊗ J`. -/
noncomputable abbrev rhoJJ : Representation ℝ F4 (J ⊗[ℝ] J) := rhoJ.tprod rhoJ

lemma rhoJJ_ortho : IsOrtho rhoJJ := rhoJ_ortho.tprod rhoJ_ortho

lemma rhoJJ_tmul (g : F4) (x y : J) : rhoJJ g (x ⊗ₜ y) = g x ⊗ₜ g y := by
  rw [tprod_apply, map_tmul]; rfl

/-! ### The components of `J ⊗ J` -/

/-- `x ⊗ y ↦ (tr x)(tr y) / 9`. -/
noncomputable def cEE : IntertwiningMap rhoJJ rho1 :=
  ⟨TensorProduct.lift (LinearMap.mk₂ ℝ (fun x y => tr x * tr y / 9)
    (fun x y z => by rw [map_add]; ring)
    (fun r x y => by rw [map_smul, smul_eq_mul, smul_eq_mul]; ring)
    (fun x y z => by rw [map_add]; ring)
    fun r x y => by rw [map_smul, smul_eq_mul, smul_eq_mul]; ring),
    fun g => TensorProduct.ext' fun x y => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, rhoJJ_tmul]
      change tr (g x) * tr (g y) / 9 = tr x * tr y / 9
      rw [F4.tr_map, F4.tr_map]⟩

/-- `x ⊗ y ↦ (tr x / 3) ȳ`. -/
noncomputable def cEV : IntertwiningMap rhoJJ rhoV :=
  ⟨TensorProduct.lift (LinearMap.mk₂ ℝ (fun x y => (tr x / 3) • pi0 y)
    (fun x y z => by rw [map_add]; module) (fun r x y => by rw [map_smul, smul_eq_mul]; module)
    (fun x y z => by rw [map_add]; module) fun r x y => by rw [map_smul]; module),
    fun g => TensorProduct.ext' fun x y => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, rhoJJ_tmul]
      change (tr (g x) / 3) • pi0 (g y) = F4.onV g ((tr x / 3) • pi0 y)
      rw [F4.tr_map, F4.pi0_map, map_smul]⟩

/-- `x ⊗ y ↦ (tr y / 3) x̄`. -/
noncomputable def cVE : IntertwiningMap rhoJJ rhoV :=
  ⟨TensorProduct.lift (LinearMap.mk₂ ℝ (fun x y => (tr y / 3) • pi0 x)
    (fun x y z => by rw [map_add]; module) (fun r x y => by rw [map_smul]; module)
    (fun x y z => by rw [map_add]; module) fun r x y => by rw [map_smul, smul_eq_mul]; module),
    fun g => TensorProduct.ext' fun x y => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, rhoJJ_tmul]
      change (tr (g y) / 3) • pi0 (g x) = F4.onV g ((tr y / 3) • pi0 x)
      rw [F4.tr_map, F4.pi0_map, map_smul]⟩

/-- `x ⊗ y ↦ x̄ ⊗ ȳ`. -/
noncomputable def cVV : IntertwiningMap rhoJJ rhoVV :=
  ⟨TensorProduct.map pi0 pi0, fun g => TensorProduct.ext' fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, rhoJJ_tmul, map_tmul, map_tmul, rhoVV_tmul,
      F4.pi0_map, F4.pi0_map]⟩

lemma cEE_tmul (x y : J) : cEE (x ⊗ₜ y) = tr x * tr y / 9 := rfl
lemma cEV_tmul (x y : J) : cEV (x ⊗ₜ y) = (tr x / 3) • pi0 y := rfl
lemma cVE_tmul (x y : J) : cVE (x ⊗ₜ y) = (tr y / 3) • pi0 x := rfl
lemma cVV_tmul (x y : J) : cVV (x ⊗ₜ y) = pi0 x ⊗ₜ pi0 y := rfl

lemma split_J (x : J) : x = (tr x / 3) • (1 : J) + pi0 x := by rw [coe_pi0]; module

/-- An element of `J ⊗ J` is determined by its four components. -/
lemma JJ_reconstruct (θ : J ⊗[ℝ] J) : θ = cEE θ • ((1 : J) ⊗ₜ[ℝ] (1 : J)) +
    (1 : J) ⊗ₜ[ℝ] (cEV θ : J) + (cVE θ : J) ⊗ₜ[ℝ] (1 : J) +
      TensorProduct.map V.subtype V.subtype (cVV θ) := by
  induction θ with
  | tmul x y =>
    rw [cEE_tmul, cEV_tmul, cVE_tmul, cVV_tmul, map_tmul, Submodule.coe_smul, Submodule.coe_smul]
    conv_lhs => rw [split_J x, split_J y]
    simp only [tmul_add, add_tmul, tmul_smul, ← smul_tmul', Submodule.subtype_apply]
    module
  | add a b ha hb =>
    conv_lhs => rw [ha, hb]
    simp only [map_add, Submodule.coe_add, tmul_add, add_tmul]
    module

/-- The multiplicities `2, 3, 1, 1, 1` of the constituents of `J ⊗ J`. -/
def mJJ : Fin 5 → ℕ := ![2, 3, 1, 1, 1]

/-- The components of `J ⊗ J` in the constituents. -/
noncomputable def compJJ : ∀ i, Fin (mJJ i) → IntertwiningMap rhoJJ (rhoR i)
  | 0 => ![e1.toIntertwiningMap.comp cEE, (projR 0).comp cVV]
  | 1 => ![e26.toIntertwiningMap.comp cEV, e26.toIntertwiningMap.comp cVE, (projR 1).comp cVV]
  | 2 => ![(projR 2).comp cVV]
  | 3 => ![(projR 3).comp cVV]
  | 4 => ![(projR 4).comp cVV]

/-- The components together. -/
noncomputable def allJJ : IntertwiningMap rhoJJ (multRep rhoR mJJ) :=
  ⟨LinearMap.pi fun i => LinearMap.pi fun k => (compJJ i k).toLinearMap, fun g =>
    LinearMap.ext fun θ => funext fun i => funext fun k =>
      IntertwiningMap.isIntertwining _ _ (compJJ i k) g θ⟩

lemma allJJ_apply (θ : J ⊗[ℝ] J) (i : Fin 5) (k : Fin (mJJ i)) :
    allJJ θ i k = compJJ i k θ := rfl

lemma allJJ_injective : Function.Injective allJJ.toLinearMap := by
  refine (injective_iff_map_eq_zero _).2 fun θ hθ => ?_
  have h : ∀ i k, compJJ i k θ = 0 := fun i k => congrFun (congrFun hθ i) k
  have h1 : cEE θ = 0 := e1.injective ((h 0 (0 : Fin 2)).trans (map_zero e1).symm)
  have h2 : cEV θ = 0 := e26.injective ((h 1 (0 : Fin 3)).trans (map_zero e26).symm)
  have h3 : cVE θ = 0 := e26.injective ((h 1 (1 : Fin 3)).trans (map_zero e26).symm)
  have k0 : Pr 0 (cVV θ) = 0 := (coe_projR 0 _).symm.trans (congrArg Subtype.val (h 0 (1 : Fin 2)))
  have k1 : Pr 1 (cVV θ) = 0 := (coe_projR 1 _).symm.trans (congrArg Subtype.val (h 1 (2 : Fin 3)))
  have k2 : Pr 2 (cVV θ) = 0 := (coe_projR 2 _).symm.trans (congrArg Subtype.val (h 2 (0 : Fin 1)))
  have k3 : Pr 3 (cVV θ) = 0 := (coe_projR 3 _).symm.trans (congrArg Subtype.val (h 3 (0 : Fin 1)))
  have k4 : Pr 4 (cVV θ) = 0 := (coe_projR 4 _).symm.trans (congrArg Subtype.val (h 4 (0 : Fin 1)))
  have h4 : cVV θ = 0 := by
    rw [← sum_Pr_apply (cVV θ), k0, k1, k2, k3, k4]; simp
  rw [JJ_reconstruct θ, h1, h2, h3, h4]
  simp

/-- **Proposition 3.9**: `J ⊗ J ≅ 2 R₁ ⊕ 3 R₂₆ ⊕ R₅₂ ⊕ R₂₇₃ ⊕ R₃₂₄`. -/
noncomputable def fullEquiv : rhoJJ.Equiv (multRep rhoR mJJ) :=
  Representation.Equiv.mk (LinearEquiv.ofInjectiveOfFinrankEq allJJ.toLinearMap allJJ_injective (by
    rw [Module.finrank_tensorProduct, finrank_J, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, finrank_R, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
    decide)) allJJ.isIntertwining'

/-- **Proposition 3.9**: `dim End(J ⊗ J) = 16`. -/
theorem finrank_endJJ : Module.finrank ℝ (IntertwiningMap rhoJJ rhoJJ) = 16 := by
  rw [(endCongr fullEquiv).toLinearEquiv.finrank_eq,
    finrank_multEnd fun i j h f => ledger_hom_eq_zero h f]
  simp only [ledger_end, mul_one]
  decide

/-- **Proposition 3.9**: `dim Hom(J ⊗ J ⊗ J, J) = 16`. -/
theorem finrank_trilinear_J :
    Module.finrank ℝ (IntertwiningMap (rhoJJ.tprod rhoJ) rhoJ) = 16 := by
  rw [(homCurry rhoJJ rhoJ rhoJ rhoJ_ortho).finrank_eq, finrank_endJJ]

/-- **Proposition 3.9**: `dim Hom(R ⊗ J, J)` is `2, 3, 1, 1, 1`. -/
theorem finrank_return_J (i : Fin 5) :
    Module.finrank ℝ (IntertwiningMap ((rhoR i).tprod rhoJ) rhoJ) = mJJ i := by
  rw [(homCurry (rhoR i) rhoJ rhoJ rhoJ_ortho).finrank_eq, (interRight fullEquiv).finrank_eq,
    finrank_multFrom (fun i j h f => ledger_hom_eq_zero h f) i, ledger_end, mul_one]

/-- The equivariant endomorphisms of a constituent are the real numbers, as an algebra. -/
noncomputable def endR (i : Fin 5) : IntertwiningMap (rhoR i) (rhoR i) ≃ₐ[ℝ] ℝ := by
  refine (AlgEquiv.ofBijective (Algebra.ofId ℝ (IntertwiningMap (rhoR i) (rhoR i))) ?_).symm
  have h := ledger_end i
  have hn : Nontrivial (IntertwiningMap (rhoR i) (rhoR i)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [h]; exact one_pos)
  refine ⟨FaithfulSMul.algebraMap_injective ℝ _, fun f => ?_⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h (one_ne_zero) f
  exact ⟨c, by rw [← hc]; exact Algebra.algebraMap_eq_smul_one c⟩

/-- **Proposition 3.9**: `End(J ⊗ J) ≅ M₂(ℝ) × M₃(ℝ) × ℝ³` as algebras. The factors with `m = 1` are
written as `1 × 1` matrices. -/
noncomputable def endJJ_algebra : IntertwiningMap rhoJJ rhoJJ ≃ₐ[ℝ]
    ∀ i, Matrix (Fin (mJJ i)) (Fin (mJJ i)) ℝ :=
  ((endCongr fullEquiv).trans (multEnd fun _ _ h f => ledger_hom_eq_zero h f).symm).trans
    (AlgEquiv.piCongrRight fun i => (endR i).mapMatrix)

/-! ### The endomorphisms of `J` -/

/-- The multiplicities `1, 1, 0, 0, 0` of the constituents in `J`. -/
def mJ : Fin 5 → ℕ := ![1, 1, 0, 0, 0]

/-- The trace as an equivariant map. -/
noncomputable def trI : IntertwiningMap rhoJ rho1 :=
  ⟨tr, fun g => LinearMap.ext fun x => F4.tr_map g x⟩

/-- The projection on `V` as an equivariant map. -/
noncomputable def piI : IntertwiningMap rhoJ rhoV :=
  ⟨pi0, fun g => LinearMap.ext fun x => F4.pi0_map g x⟩

/-- The components of `J`. -/
noncomputable def compJ : ∀ i, Fin (mJ i) → IntertwiningMap rhoJ (rhoR i)
  | 0 => ![e1.toIntertwiningMap.comp trI]
  | 1 => ![e26.toIntertwiningMap.comp piI]
  | 2 => ![]
  | 3 => ![]
  | 4 => ![]

/-- `J ≅ R₁ ⊕ R₂₆`. -/
noncomputable def equivJ : rhoJ.Equiv (multRep rhoR mJ) :=
  Representation.Equiv.mk (LinearEquiv.ofInjectiveOfFinrankEq
    (LinearMap.pi fun i => LinearMap.pi fun k => (compJ i k).toLinearMap)
    ((injective_iff_map_eq_zero _).2 fun x hx => by
      have h : ∀ i k, compJ i k x = 0 := fun i k => congrFun (congrFun hx i) k
      have h1 : tr x = 0 := e1.injective ((h 0 (0 : Fin 1)).trans (map_zero e1).symm)
      have h2 : pi0 x = 0 := e26.injective ((h 1 (0 : Fin 1)).trans (map_zero e26).symm)
      rw [split_J x, h1, h2]; simp) (by
    rw [finrank_J, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, finrank_R, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
    decide)) fun g => LinearMap.ext fun x => funext fun i => funext fun k =>
      IntertwiningMap.isIntertwining _ _ (compJ i k) g x

/-- **Proposition 4.17**, first count: `dim End(J) = 2`. -/
theorem finrank_endJ : Module.finrank ℝ (IntertwiningMap rhoJ rhoJ) = 2 := by
  rw [(endCongr equivJ).toLinearEquiv.finrank_eq,
    finrank_multEnd fun i j h f => ledger_hom_eq_zero h f]
  simp only [ledger_end, mul_one]
  decide

/-! ### The sixteen maps of Appendix B -/

/-- The trilinear maps on `J` with values in `J`. -/
abbrev Tri3 : Type := J →ₗ[ℝ] J →ₗ[ℝ] J →ₗ[ℝ] J

/-- The equivariant trilinear maps `J × J × J → J`. -/
def Equi3 : Submodule ℝ Tri3 where
  carrier := {T | ∀ (g : F4) x y z, T (g x) (g y) (g z) = g (T x y z)}
  zero_mem' g x y z := (F4.map_zero g).symm
  add_mem' {S T} hS hT g x y z := by
    change S _ _ _ + T _ _ _ = g (S x y z + T x y z)
    rw [hS, hT, F4.map_add]
  smul_mem' r T hT g x y z := by
    change r • T _ _ _ = g (r • T x y z)
    rw [hT, F4.map_smul]

/-- Equivariant trilinear maps are equivariant maps of `J ⊗ J ⊗ J`. -/
noncomputable def equi3Equiv : Equi3 ≃ₗ[ℝ] IntertwiningMap (rhoJJ.tprod rhoJ) rhoJ where
  toFun T := ⟨TensorProduct.lift (TensorProduct.lift T.1), fun g => by
    refine TensorProduct.ext' fun θ z => ?_
    induction θ with
    | tmul x y => exact T.2 g x y z
    | add a b ha hb => rw [add_tmul, map_add, map_add, ha, hb]⟩
  map_add' _ _ := IntertwiningMap.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  map_smul' _ _ := IntertwiningMap.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  invFun f := ⟨TensorProduct.curry (TensorProduct.curry f.toLinearMap), fun g x y z =>
    IntertwiningMap.isIntertwining _ _ f g ((x ⊗ₜ y) ⊗ₜ z)⟩
  left_inv _ := rfl
  right_inv _ := IntertwiningMap.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)

/-- The space of the equivariant trilinear maps on `J` has dimension `16`. -/
theorem finrank_equi3 : Module.finrank ℝ Equi3 = 16 := by
  rw [equi3Equiv.finrank_eq, finrank_trilinear_J]

/-- The two copies of `R₁` in `J ⊗ J`: `θ₁(x, y) = tr x tr y / 9` and
`θ₂(x, y) = ⟨δ, x̄ ⊗ ȳ⟩`. -/
noncomputable def theta1 (a : Fin 2) : J →ₗ[ℝ] J →ₗ[ℝ] ℝ :=
  TensorProduct.curry (![cEE.toLinearMap, innerₛₗ ℝ delta ∘ₗ cVV.toLinearMap] a)

/-- The two returns `R₁ ⊗ J → J`: `z ↦ (tr z / 3) e` and `z ↦ z̄`. -/
noncomputable def ret1 (b : Fin 2) : J →ₗ[ℝ] J :=
  ![(1 / 3 : ℝ) • tr.smulRight (1 : J), V.subtype ∘ₗ pi0] b

/-- The three copies of `R₂₆` in `J ⊗ J`: `(tr x / 3) ȳ`, `(tr y / 3) x̄` and
`ι₂₆⁻¹ Π₂₆ (x̄ ⊗ ȳ)`. -/
noncomputable def theta26 (a : Fin 3) : J →ₗ[ℝ] J →ₗ[ℝ] V :=
  TensorProduct.curry (![cEV.toLinearMap, cVE.toLinearMap,
    (e26.symm.toIntertwiningMap.comp ((projR 1).comp cVV)).toLinearMap] a)

/-- The three returns `R₂₆ ⊗ J → J`: `(θ, z) ↦ ⟨θ, z̄⟩ e / 3`, `(tr z / 3) θ` and
`Π_V (θ × z̄)`. -/
noncomputable def ret26 (b : Fin 3) : V →ₗ[ℝ] J →ₗ[ℝ] J :=
  ![LinearMap.mk₂ ℝ (fun θ z => (⟪θ, pi0 z⟫ / 3) • (1 : J))
      (fun x y z => by rw [inner_add_left]; module)
      (fun r x y => by rw [real_inner_smul_left]; module)
      (fun x y z => by rw [map_add, inner_add_right]; module)
      fun r x y => by rw [map_smul, real_inner_smul_right]; module,
    LinearMap.mk₂ ℝ (fun θ z => (tr z / 3) • (θ : J))
      (fun x y z => by rw [Submodule.coe_add]; module)
      (fun r x y => by rw [Submodule.coe_smul]; module)
      (fun x y z => by rw [map_add]; module)
      fun r x y => by rw [map_smul, smul_eq_mul]; module,
    LinearMap.mk₂ ℝ (fun θ z => (crossT (θ ⊗ₜ pi0 z) : J))
      (fun x y z => by rw [add_tmul, map_add]; rfl)
      (fun r x y => by rw [← smul_tmul', map_smul]; rfl)
      (fun x y z => by rw [map_add, tmul_add, map_add]; rfl)
      fun r x y => by rw [map_smul, tmul_smul, map_smul]; rfl] b

/-- The return of a constituent `R` on `J`: `(θ, z) ↦ A_R(Π_R θ, z̄)`. -/
noncomputable def ret3 (i : Fin 5) : V ⊗[ℝ] V →ₗ[ℝ] J →ₗ[ℝ] J :=
  LinearMap.mk₂ ℝ (fun θ z => (AR i (projR i θ ⊗ₜ pi0 z) : J))
    (fun x y z => by rw [map_add, add_tmul, map_add]; rfl)
    (fun r x y => by rw [map_smul, ← smul_tmul', map_smul]; rfl)
    (fun x y z => by rw [map_add, tmul_add, map_add]; rfl)
    fun r x y => by rw [map_smul, tmul_smul, map_smul]; rfl

section values

variable (x y z : J) (θ : V)

lemma theta1_zero : theta1 0 x y = tr x * tr y / 9 := rfl
lemma theta1_one : theta1 1 x y = ⟪pi0 x, pi0 y⟫ / √26 := inner_delta_tmul _ _
lemma ret1_zero : ret1 0 z = (tr z / 3) • (1 : J) := by
  change (1 / 3 : ℝ) • (tr z • (1 : J)) = _
  rw [smul_smul]; congr 1; ring
lemma ret1_one : ret1 1 z = pi0 z := rfl
lemma theta26_zero : theta26 0 x y = (tr x / 3) • pi0 y := rfl
lemma theta26_one : theta26 1 x y = (tr y / 3) • pi0 x := rfl
lemma theta26_two : theta26 2 x y = (√(3 / 28 : ℝ) * 2) • vm (pi0 x) (pi0 y) := by
  change √(3 / 28 : ℝ) • crossT (projR 1 (pi0 x ⊗ₜ pi0 y)).1 = _
  rw [coe_projR]
  change √(3 / 28 : ℝ) • crossT (Pi26 (pi0 x ⊗ₜ pi0 y)) = _
  rw [crossT_Pi26, crossT_eq, smul_smul]
lemma ret26_zero : ret26 0 θ z = (⟪θ, pi0 z⟫ / 3) • (1 : J) := rfl
lemma ret26_one : ret26 1 θ z = (tr z / 3) • (θ : J) := rfl
lemma ret26_two : ret26 2 θ z = (2 : ℝ) • (vm θ (pi0 z) : J) := by
  change (crossT (θ ⊗ₜ pi0 z) : J) = _
  rw [crossT_eq]; rfl
/-- The third return is `Π_V (θ × z̄)`. -/
lemma ret26_two' : ret26 2 θ z = pi0 (cross (θ : J) (pi0 z : J)) := rfl
lemma ret3_apply (i : Fin 5) (η : V ⊗[ℝ] V) : ret3 i η z = AR i (projR i η ⊗ₜ pi0 z) := rfl

end values

/-- The channel `(x, y, z) ↦ A_R(Π_R (x ⊗ y), z)` on `V`. -/
noncomputable def chan (i : Fin 5) (x y z : V) : V := AR i (projR i (x ⊗ₜ y) ⊗ₜ z)

lemma chan_zero_left (i : Fin 5) (y z : V) : chan i 0 y z = 0 := by
  rw [chan, zero_tmul, map_zero, zero_tmul, map_zero]
lemma chan_zero_mid (i : Fin 5) (x z : V) : chan i x 0 z = 0 := by
  rw [chan, tmul_zero, map_zero, zero_tmul, map_zero]
lemma chan_zero_right (i : Fin 5) (x y : V) : chan i x y 0 = 0 := by
  rw [chan, tmul_zero, map_zero]

lemma chan_zero (x y z : V) : chan 0 x y z = (⟪x, y⟫ / 26) • z := return_one x y z
lemma chan_one (x y z : V) : chan 1 x y z = (3 / 7 : ℝ) • vm (vm x y) z := by
  refine Subtype.ext ((return_shape x y z).trans ?_)
  rw [← crossT_tmul, crossT_eq, Submodule.coe_smul, Submodule.coe_smul, coe_vm (vm x y) z,
    real_inner_smul_left, smul_mul_assoc]
  module

/-- The index set of the sixteen maps: a `2 × 2` block, a `3 × 3` block and three single maps. -/
abbrev Idx16 : Type := (Fin 2 × Fin 2) ⊕ (Fin 3 × Fin 3) ⊕ Fin 3

/-- **Appendix B**: the sixteen maps `θ₁ᵃ(x, y) ρᵇ(z)`, `ρᵇ(θ₂₆ᵃ(x, y), z)` and
`A_R(Π_R (x̄ ⊗ ȳ), z̄)` for `R = R₅₂, R₂₇₃, R₃₂₄`. -/
noncomputable def sixteen : Idx16 → Tri3
  | .inl (a, b) => (theta1 a).compr₂ (LinearMap.toSpanSingleton ℝ (J →ₗ[ℝ] J) (ret1 b))
  | .inr (.inl (a, b)) => (theta26 a).compr₂ (ret26 b)
  | .inr (.inr i) => (TensorProduct.curry cVV.toLinearMap).compr₂ (ret3 (![2, 3, 4] i))

lemma sixteen_one (a b : Fin 2) (x y z : J) :
    sixteen (.inl (a, b)) x y z = theta1 a x y • ret1 b z := rfl
lemma sixteen_shape (a b : Fin 3) (x y z : J) :
    sixteen (.inr (.inl (a, b))) x y z = ret26 b (theta26 a x y) z := rfl
lemma sixteen_last (i : Fin 3) (x y z : J) :
    sixteen (.inr (.inr i)) x y z = chan (![2, 3, 4] i) (pi0 x) (pi0 y) (pi0 z) := rfl

lemma sixteen_mem (k : Idx16) : sixteen k ∈ Equi3 := by
  intro g x y z
  rcases k with ⟨a, b⟩ | ⟨a, b⟩ | i
  · have h1 : theta1 a (g x) (g y) = theta1 a x y := by
      fin_cases a
      · change theta1 0 _ _ = theta1 0 _ _
        rw [theta1_zero, theta1_zero, F4.tr_map, F4.tr_map]
      · change theta1 1 _ _ = theta1 1 _ _
        rw [theta1_one, theta1_one, F4.pi0_map, F4.pi0_map, (F4.onV g).inner_map_map]
    have h2 : ret1 b (g z) = g (ret1 b z) := by
      fin_cases b
      · change ret1 0 _ = g (ret1 0 _)
        rw [ret1_zero, ret1_zero, F4.tr_map, F4.map_smul, F4.map_one]
      · change ret1 1 _ = g (ret1 1 _)
        rw [ret1_one, ret1_one, F4.pi0_map]; rfl
    rw [sixteen_one, sixteen_one, h1, h2, F4.map_smul]
  · have h1 : theta26 a (g x) (g y) = F4.onV g (theta26 a x y) := by
      fin_cases a
      · change theta26 0 _ _ = F4.onV g (theta26 0 _ _)
        rw [theta26_zero, theta26_zero, F4.tr_map, F4.pi0_map, map_smul]
      · change theta26 1 _ _ = F4.onV g (theta26 1 _ _)
        rw [theta26_one, theta26_one, F4.tr_map, F4.pi0_map, map_smul]
      · change theta26 2 _ _ = F4.onV g (theta26 2 _ _)
        rw [theta26_two, theta26_two, F4.pi0_map, F4.pi0_map, F4.vm_map, map_smul]
    have h2 : ∀ θ : V, ret26 b (F4.onV g θ) (g z) = g (ret26 b θ z) := fun θ => by
      fin_cases b
      · change ret26 0 _ _ = g (ret26 0 _ _)
        rw [ret26_zero, ret26_zero, F4.pi0_map, (F4.onV g).inner_map_map, F4.map_smul, F4.map_one]
      · change ret26 1 _ _ = g (ret26 1 _ _)
        rw [ret26_one, ret26_one, F4.tr_map, F4.map_smul]; rfl
      · change ret26 2 _ _ = g (ret26 2 _ _)
        rw [ret26_two, ret26_two, F4.pi0_map, F4.vm_map, F4.map_smul]; rfl
    rw [sixteen_shape, sixteen_shape, h1, h2]
  · rw [sixteen_last, sixteen_last, chan, F4.pi0_map, F4.pi0_map, F4.pi0_map, ← rhoVV_tmul,
      IntertwiningMap.isIntertwining _ _ (projR _)]
    exact congrArg Subtype.val (IntertwiningMap.isIntertwining _ _ (AR (![2, 3, 4] i)) g
      (projR (![2, 3, 4] i) (pi0 x ⊗ₜ pi0 y) ⊗ₜ pi0 z))

/-- The value of a combination of the sixteen maps. -/
lemma sixteen_sum (c : Idx16 → ℝ) (x y z : J) : (∑ k, c k • sixteen k) x y z =
    (∑ a, ∑ b, (c (.inl (a, b)) * theta1 a x y) • ret1 b z) +
      ((∑ a, ∑ b, c (.inr (.inl (a, b))) • ret26 b (theta26 a x y) z) +
        ∑ i, c (.inr (.inr i)) • (chan (![2, 3, 4] i) (pi0 x) (pi0 y) (pi0 z) : J)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, sixteen_one, sixteen_shape, sixteen_last, smul_smul]

lemma one_ne_zero_J : (1 : J) ≠ 0 := fun h => by
  have := tr_one
  rw [h, map_zero] at this
  norm_num at this

lemma sixteen_indep : LinearIndependent ℝ sixteen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h : ∀ x y z, (∑ k, c k • sixteen k) x y z = 0 := fun x y z => by rw [hc]; rfl
  simp only [sixteen_sum, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, theta1_zero,
    theta1_one, ret1_zero, ret1_one, theta26_zero, theta26_one, theta26_two, ret26_zero,
    ret26_one, ret26_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  obtain ⟨u, hu⟩ : ∃ u : V, u ≠ 0 := by
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_V]; norm_num)
    exact exists_ne 0
  have hu1 : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.2 hu
  have hu2 : ⟪vm u u, vm u u⟫ ≠ 0 := by
    rw [inner_vm_vm]; exact div_ne_zero (pow_ne_zero 2 hu1) (by norm_num)
  have hu3 : vm u u ≠ 0 := fun h0 => hu2 (by rw [h0, inner_zero_left])
  have hu4 : (u : J) ≠ 0 := fun h0 => hu (Subtype.ext h0)
  have hu5 : (vm u u : J) ≠ 0 := fun h0 => hu3 (Subtype.ext h0)
  have hs := sqrt26_ne
  have hk : √(3 / 28 : ℝ) * 2 ≠ 0 := mul_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne' two_ne_zero
  have z1 : ∀ a b : ℝ, ∀ w : V, a • (1 : J) + b • (w : J) = 0 → a = 0 ∧ b • (w : J) = 0 := by
    intro a b w h0
    have h1 := congrArg tr h0
    rw [map_add, map_smul, map_smul, tr_coe, tr_one, map_zero, smul_eq_mul, smul_zero,
      add_zero] at h1
    have h2 : a = 0 := by linarith
    exact ⟨h2, by rwa [h2, zero_smul, zero_add] at h0⟩
  have c1 := h 1 1 1
  have c2 := h 1 1 u
  have c3 := h 1 u 1
  have c4 := h 1 u u
  have c5 := h u 1 1
  have c6 := h u 1 u
  have c7 := h u u 1
  have c8 := fun x y z : V => h x y z
  simp only [tr_one, tr_coe, pi0_one, pi0_coe, chan_zero_left, chan_zero_mid, chan_zero_right,
    map_zero, zero_div,
    zero_mul, mul_zero, zero_smul, smul_zero, inner_zero_left, inner_zero_right, add_zero,
    zero_add, LinearMap.zero_apply, ZeroMemClass.coe_zero, map_smul, LinearMap.smul_apply,
    Submodule.coe_smul, real_inner_smul_left, smul_smul] at c1 c2 c3 c4 c5 c6 c7 c8
  have b00 : c (.inl (0, 0)) = 0 := by
    have := (smul_eq_zero.1 c1).resolve_right one_ne_zero_J; linarith
  have b01 : c (.inl (0, 1)) = 0 := by
    have := (smul_eq_zero.1 c2).resolve_right hu4; linarith
  have d01 : c (.inr (.inl (0, 1))) = 0 := by
    have := (smul_eq_zero.1 c3).resolve_right hu4; linarith
  have d11 : c (.inr (.inl (1, 1))) = 0 := by
    have := (smul_eq_zero.1 c5).resolve_right hu4; linarith
  obtain ⟨d00, d02⟩ := z1 _ _ _ c4
  obtain ⟨d10, d12⟩ := z1 _ _ _ c6
  obtain ⟨b10, d21⟩ := z1 _ _ _ c7
  have d00 : c (.inr (.inl (0, 0))) = 0 := by
    by_contra h0
    exact mul_ne_zero h0 (by simpa using hu1) d00
  have d10 : c (.inr (.inl (1, 0))) = 0 := by
    by_contra h0
    exact mul_ne_zero h0 (by simpa using hu1) d10
  have b10 : c (.inl (1, 0)) = 0 := by
    by_contra h0
    exact mul_ne_zero (mul_ne_zero h0 (div_ne_zero hu1 hs)) (by norm_num) b10
  have d02 := (smul_eq_zero.1 d02).resolve_right hu5
  have d12 := (smul_eq_zero.1 d12).resolve_right hu5
  have d21 := (smul_eq_zero.1 d21).resolve_right hu5
  have d02 : c (.inr (.inl (0, 2))) = 0 := by linarith
  have d12 : c (.inr (.inl (1, 2))) = 0 := by linarith
  have d21 : c (.inr (.inl (2, 1))) = 0 := by
    refine (mul_eq_zero.1 d21).resolve_right ?_
    rw [div_self (by norm_num), one_mul]; exact hk
  have d20 : c (.inr (.inl (2, 0))) = 0 := by
    have h1 := congrArg tr (c8 u u (vm u u))
    simp only [map_add, map_smul, tr_coe, tr_one, map_zero, smul_eq_mul, mul_zero, add_zero,
      zero_add] at h1
    by_contra h0
    exact mul_ne_zero (mul_ne_zero h0 (div_ne_zero (mul_ne_zero hk hu2) three_ne_zero))
      three_ne_zero h1
  -- what remains is a relation between the five channels on `V`
  have h5 := five_channels AR AR_ne_zero 0
  have h6 : (![c (.inl (1, 1)) * √26, c (.inr (.inl (2, 2))) * (2 * (√(3 / 28 : ℝ) * 2)) * (7 / 3),
      c (.inr (.inr 0)), c (.inr (.inr 1)), c (.inr (.inr 2))] : Fin 5 → ℝ) = 0 := by
    refine h5.unique (fun x y z => ?_) fun x y z => by simp
    rw [Fin.sum_univ_five]
    refine Subtype.ext ?_
    change (0 : J) = ((_ • chan 0 x y z + _ • chan 1 x y z + _ • chan 2 x y z + _ • chan 3 x y z +
      _ • chan 4 x y z : V) : J)
    rw [chan_zero, chan_one, ← c8 x y z, d20]
    simp only [Submodule.coe_add, Submodule.coe_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    have h7 : ⟪x, y⟫ / √26 = √26 * (⟪x, y⟫ / 26) := by
      rw [div_eq_iff hs]; linear_combination (-⟪x, y⟫ / 26) * sqrt26
    rw [h7]
    module
  have b11 : c (.inl (1, 1)) = 0 := (mul_eq_zero.1 (congrFun h6 0)).resolve_right hs
  have d22 : c (.inr (.inl (2, 2))) = 0 := by
    have h8 := (mul_eq_zero.1 (congrFun h6 1)).resolve_right (by norm_num)
    exact (mul_eq_zero.1 h8).resolve_right (mul_ne_zero two_ne_zero hk)
  have f0 : c (.inr (.inr 0)) = 0 := congrFun h6 2
  have f1 : c (.inr (.inr 1)) = 0 := congrFun h6 3
  have f2 : c (.inr (.inr 2)) = 0 := congrFun h6 4
  rintro (⟨a, b⟩ | ⟨a, b⟩ | i)
  · fin_cases a <;> fin_cases b <;> assumption
  · fin_cases a <;> fin_cases b <;> assumption
  · fin_cases i <;> assumption

/-- **Proposition 3.9 and Appendix B**: the sixteen maps are a basis of the space of the equivariant
trilinear maps `J × J × J → J`. -/
theorem sixteen_basis : ∃ b : Module.Basis Idx16 ℝ Equi3, ∀ k, (b k : Tri3) = sixteen k := by
  let v : Idx16 → Equi3 := fun k => ⟨sixteen k, sixteen_mem k⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp Equi3.subtype (sixteen_indep : LinearIndependent ℝ sixteen)
  have : FiniteDimensional ℝ Equi3 :=
    Module.finite_of_finrank_pos (by rw [finrank_equi3]; norm_num)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hv (by rw [finrank_equi3]; rfl), fun k => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

end AlbertPairChannels
