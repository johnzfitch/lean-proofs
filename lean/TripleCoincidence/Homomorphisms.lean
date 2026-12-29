/-
"The Triple Coincidence at c = 26", Theorem 2.1, Proposition 2.2 and Proposition 5.2 (i): the group
`F₄ = Aut(J₃(𝕆))` and its representations of dimension at most 26.

* `chevalley_schafer`: `F₄` is compact and connected, its Lie algebra is `Der(J₃(𝕆))`, and the
  complexification of this Lie algebra is a simple Lie algebra of type `F₄`.
* `complex_rep_unique`, `real_rep_unique`: a nontrivial continuous representation of `F₄` of
  dimension at most 26 has dimension 26 and is isomorphic to `J₀ ⊗ ℂ`, or to `J₀` over `ℝ`.
* `exists_isometry`, `homs_conjugate`: a nontrivial homomorphism `F₄ → O(26)` makes the Euclidean
  space isometric to `J₀`, and any two are conjugate.

The type `F₄` comes from the library `F4Rigidity`: a Lie algebra of dimension 52 that acts
irreducibly on a complex space of dimension 26 by skew operators is of type `F₄`. The passage from
the group to its Lie algebra is in `Exponential.lean`.
-/
import F4Rigidity.RealForm
import TripleCoincidence.Exponential
import TripleCoincidence.FixedLine
import TripleCoincidence.Frame
import TripleCoincidence.MinimalModule
import TripleCoincidence.TangentRep

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open Module (finrank)
open TensorProduct
open F4Rigidity (IsTypeF4 Irr ActsIrr complexify)
open NormedSpace (exp)
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Exponentials and invariant subspaces -/

section Exp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A closed subspace that is invariant under `A` is invariant under `e^A`. -/
lemma exp_apply_mem {A : E →L[ℝ] E} {U : Submodule ℝ E} (hU : IsClosed (U : Set E))
    (h : ∀ x ∈ U, A x ∈ U) {x : E} (hx : x ∈ U) : exp A x ∈ U := by
  have h1 := (ContinuousLinearMap.apply ℝ E x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have h2 : ∀ n : ℕ, (A ^ n) x ∈ U := fun n => by
    induction n with
    | zero => exact hx
    | succ n ih => rw [pow_succ']; exact h _ ih
  exact hU.mem_of_tendsto h1 (Filter.Eventually.of_forall fun s =>
    U.sum_mem fun n _ => U.smul_mem _ (h2 n))

/-- If a linear map `g` intertwines `A` with the action of an element `B` of a Banach algebra, then
it intertwines `e^A` with the action of `e^B`. -/
lemma exp_intertwine {F 𝔅 : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedRing 𝔅]
    [NormedAlgebra ℝ 𝔅] [CompleteSpace 𝔅] (act : 𝔅 →L[ℝ] F →L[ℝ] F) (h1 : ∀ y, act 1 y = y)
    (hm : ∀ a b y, act (a * b) y = act a (act b y)) {A : E →L[ℝ] E} {B : 𝔅} (g : E →L[ℝ] F)
    (h : ∀ x, g (A x) = act B (g x)) (x : E) : g (exp A x) = act (exp B) (g x) := by
  have h2 := (g.comp (ContinuousLinearMap.apply ℝ E x)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have h3 := ((ContinuousLinearMap.apply ℝ F (g x)).comp act).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  have h4 : ∀ n : ℕ, g ((A ^ n) x) = act (B ^ n) (g x) := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, h1]; rfl
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, hm, h, ih]
  refine h2.unique (h3.congr_fun fun n => ?_)
  change g (((n.factorial : ℝ)⁻¹ • A ^ n) x) = act ((n.factorial : ℝ)⁻¹ • B ^ n) (g x)
  rw [map_smul, _root_.smul_apply, _root_.smul_apply, map_smul, h4]

end Exp

/-! ### The Lie algebra of `F₄` -/

/-- The action of `𝔣₄ = Der(J)` on `J₀`. -/
noncomputable def derV : DerJ →ₗ⁅ℝ⁆ Module.End ℝ V where
  toFun D := (D.1 ∘ₗ V.subtype).codRestrict V fun x => DerJ.apply_mem_V D.2 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

@[simp] lemma coe_derV (D : DerJ) (x : V) : (derV D x : J) = D.1 x := rfl

lemma derV_injective : Function.Injective derV := by
  refine (injective_iff_map_eq_zero derV).2 fun D hD => Subtype.ext (LinearMap.ext fun x => ?_)
  rw [eq_tr_add x, map_add, map_smul, DerJ.map_one D.2, smul_zero, zero_add]
  exact congrArg Subtype.val (LinearMap.congr_fun hD (pi0 x))

lemma derV_ne_zero : derV ≠ 0 := fun h => by
  have h1 : Subsingleton DerJ := ⟨fun D E => derV_injective (by rw [h]; rfl)⟩
  have h2 := finrank_DerJ
  rw [Module.finrank_zero_of_subsingleton] at h2
  omega

/-- `𝔣₄` acts on `J₀` by skew operators. -/
lemma derV_skew (D : DerJ) (x y : V) : ⟪derV D x, y⟫ = -⟪x, derV D y⟫ := DerJ.inner_left D.2 x y

/-- The action of `D ∈ 𝔣₄` on `J₀` as a continuous operator. -/
noncomputable def derC' (D : DerJ) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (derV D : V →ₗ[ℝ] V)

/-- The action of `e^D` on `J₀` is the exponential of the action of `D`. -/
lemma onV_expF (D : DerJ) (x : V) : F4.onV (expF D) x = exp (derC' D) x := by
  refine Subtype.ext ?_
  have h := exp_intertwine (ContinuousLinearMap.id ℝ (J →L[ℝ] J)) (fun _ => rfl)
    (fun _ _ _ => rfl) (A := derC' D) (B := toC D.1) V.subtypeL (fun _ => rfl) x
  rw [← toCLM_expF] at h
  exact h.symm

/-- A subspace that is invariant under `𝔣₄` is invariant under `F₄`. -/
lemma onV_mem_of_der {W : Submodule ℝ V} (h : ∀ D, ∀ x ∈ W, derV D x ∈ W) (g : F4) {x : V}
    (hx : x ∈ W) : F4.onV g x ∈ W := by
  obtain ⟨D, rfl⟩ := expF_surjective g
  rw [onV_expF]
  exact exp_apply_mem (A := derC' D) W.closed_of_finiteDimensional (h D) hx

/-- **Proposition 2.2** for the Lie algebra: `𝔣₄` acts irreducibly on `J₀`. -/
theorem derV_irr : Irr derV := fun _ hW => invariant_subspace fun g _ hx => onV_mem_of_der hW g hx

private lemma range_actsIrr : ActsIrr derV.range := fun W hW =>
  derV_irr W fun D x hx => hW _ ⟨D, rfl⟩ x hx

private lemma finrank_range : finrank ℝ derV.range = 52 :=
  (LinearMap.finrank_range_of_inj (f := (derV : DerJ →ₗ[ℝ] Module.End ℝ V)) derV_injective).trans
    finrank_DerJ

private lemma range_skew : derV.range ≤
    skewAdjointLieSubalgebra (innerₗ V : LinearMap.BilinForm ℝ V) := by
  rintro _ ⟨D, rfl⟩
  refine (LinearMap.mem_skewAdjointSubmodule _).2 fun x y => ?_
  change ⟪derV D x, y⟫ = ⟪x, -derV D y⟫
  rw [derV_skew, inner_neg_right]

private lemma pos' (x : V) (hx : x ≠ 0) : 0 < innerₗ V x x :=
  real_inner_self_pos.2 hx

private lemma symm' (x y : V) :
    innerₗ V x y = innerₗ V y x := real_inner_comm (F := V) y x

lemma extC_derV_injective : Function.Injective (extC (bcRep derV)) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  rw [← F4Rigidity.re_add_im z, map_add, extC_tmul, extC_tmul, one_smul, bcRep_apply,
    bcRep_apply] at hz
  obtain ⟨h1, h2⟩ := F4Rigidity.eq_zero_of_add_eq_zero hz
  rw [← F4Rigidity.re_add_im z, derV_injective (h1.trans derV.map_zero.symm),
    derV_injective (h2.trans derV.map_zero.symm), tmul_zero, tmul_zero, add_zero]

private lemma range_extC : (extC (bcRep derV)).range = complexify derV.range := by
  ext Z
  rw [LieHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨derV (F4Rigidity.cRe z), ⟨_, rfl⟩, derV (F4Rigidity.cIm z), ⟨_, rfl⟩, ?_⟩
    conv_lhs => rw [← F4Rigidity.re_add_im z, map_add, extC_tmul, extC_tmul, one_smul]
    rfl
  · rintro ⟨_, ⟨D, rfl⟩, _, ⟨E, rfl⟩, rfl⟩
    refine ⟨1 ⊗ₜ D + Complex.I ⊗ₜ E, ?_⟩
    rw [map_add, extC_tmul, extC_tmul, one_smul]
    rfl

lemma irr_extC_derV : Irr (extC (bcRep derV)) := fun W hW => by
  refine F4Rigidity.complexify_actsIrr finrank_V pos' _ range_skew finrank_range range_actsIrr W
    fun Z hZ u hu => ?_
  rw [← range_extC] at hZ
  obtain ⟨z, rfl⟩ := hZ
  exact hW z u hu

/-- **Theorem 2.1**, the type of the Lie algebra: the complexification of `Der(J₃(𝕆))` is a simple
Lie algebra of type `F₄`. -/
theorem isTypeF4_DerJ : IsTypeF4 ℂ (ℂ ⊗[ℝ] DerJ) := by
  have h1 : IsTypeF4 ℂ (complexify derV.range) := (F4Rigidity.fiftyTwo_plane
    (by rw [Module.finrank_baseChange, finrank_V]) (F4Rigidity.baseChange_symm symm')
    (F4Rigidity.baseChange_nondegenerate symm' pos') _ (F4Rigidity.complexify_le_so range_skew)
    ((F4Rigidity.finrank_complexify _).trans finrank_range)
    (F4Rigidity.complexify_actsIrr finrank_V pos' _ range_skew finrank_range range_actsIrr)).1.1
  rw [← range_extC] at h1
  obtain ⟨_, -⟩ := h1
  have := (LieEquiv.ofInjective _ extC_derV_injective).symm.isKilling
  have := F4Rigidity.isSimple_of_finrank (extC (bcRep derV)) extC_derV_injective irr_extC_derV
    (by rw [Module.finrank_baseChange, finrank_V])
    (by rw [Module.finrank_baseChange, finrank_DerJ])
  exact F4Rigidity.isTypeF4_of_finrank (by rw [Module.finrank_baseChange, finrank_DerJ])


/-- **Theorem 2.1** (Chevalley–Schafer): `Aut(J₃(𝕆))` is compact and connected; its Lie algebra, the
operators `Y` with `e^{tY} ∈ Aut(J₃(𝕆))` for all `t`, is `Der(J₃(𝕆))`, has dimension 52, and its
complexification is a simple Lie algebra of type `F₄`. -/
theorem chevalley_schafer : CompactSpace F4 ∧ ConnectedSpace F4 ∧
    (∀ Y : Module.End ℝ J, Y ∈ DerJ ↔ ∀ t : ℝ, ∃ g : F4, F4.toCLM g = exp (t • toC Y)) ∧
    finrank ℝ DerJ = 52 ∧ IsTypeF4 ℂ (ℂ ⊗[ℝ] DerJ) := by
  refine ⟨inferInstance, inferInstance, fun Y => ⟨fun hY t => ?_, fun h => ?_⟩, finrank_DerJ,
    isTypeF4_DerJ⟩
  · obtain ⟨D, rfl⟩ : ∃ D : DerJ, D.1 = Y := ⟨⟨Y, hY⟩, rfl⟩
    exact ⟨expF (t • D), toCLM_expF_smul t D⟩
  · exact toC_mem_derC.1 (mem_DerJ_of_exp h)

/-! ### Representations of `F₄` -/

/-- A homomorphism with differential zero is trivial. -/
lemma differential_ne_zero {𝔅 : Type*} [NormedRing 𝔅] [NormedAlgebra ℝ 𝔅] {π : F4 →* 𝔅}
    {δ : DerJ →ₗ⁅ℝ⁆ 𝔅} (hδ : ∀ D, π (expF D) = exp (δ D)) (h : π ≠ 1) : δ ≠ 0 := fun h0 => h (by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨D, rfl⟩ := expF_surjective g
  rw [hδ, h0]
  exact NormedSpace.exp_zero)

/-- A homomorphism of Lie algebras to the continuous operators, without the topology. -/
noncomputable def toEnd {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (δ : DerJ →ₗ⁅ℝ⁆ (E →L[𝕜] E)) : DerJ →ₗ⁅ℝ⁆ Module.End 𝕜 E where
  toFun D := (δ D).toLinearMap
  map_add' D D' := by rw [map_add]; rfl
  map_smul' r D := by rw [map_smul]; rfl
  map_lie' {D D'} := by rw [LieHom.map_lie]; rfl

/-- **Proposition 2.2** (The **26** as `F₄`-module): a nontrivial continuous representation of `F₄`
on a complex space of dimension at most 26 has dimension 26 and is isomorphic to `J₀ ⊗ ℂ`. It is
not assumed that the representation is irreducible. -/
theorem complex_rep_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (π : F4 →* (E →L[ℂ] E)) (hπ : Continuous π) (h1 : π ≠ 1)
    (hE : finrank ℂ E ≤ 26) : finrank ℂ E = 26 ∧ ∃ f : (ℂ ⊗[ℝ] V) ≃ₗ[ℂ] E, ∀ g x,
      f ((repV g).baseChange ℂ x) = π g (f x) := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨δ, hδ⟩ := exists_differential ContinuousLinearMap.norm_id_le π hπ
  let ρ : DerJ →ₗ⁅ℝ⁆ Module.End ℂ E := toEnd δ
  have h2 : extC ρ ≠ 0 := fun h => differential_ne_zero hδ h1 (LieHom.ext fun D => by
    refine ContinuousLinearMap.ext fun x => ?_
    have h3 := LinearMap.congr_fun (LieHom.congr_fun h (1 ⊗ₜ D)) x
    rw [extC_tmul, one_smul] at h3
    exact h3)
  refine ⟨((eq_zero_or_irr isTypeF4_DerJ _ hE).resolve_left h2).2, ?_⟩
  obtain ⟨f, hf⟩ := module_unique isTypeF4_DerJ (extC (bcRep derV)) (extC ρ)
    (by rw [Module.finrank_baseChange, finrank_V]) hE (extC_bcRep_ne_zero derV_ne_zero) h2
  have hf' : ∀ D (x : V), f (1 ⊗ₜ derV D x) = δ D (f (1 ⊗ₜ x)) := fun D x => by
    have h3 := hf (1 ⊗ₜ D) (1 ⊗ₜ x)
    rw [extC_tmul, extC_tmul, one_smul, one_smul] at h3
    exact h3
  let T : V →L[ℝ] E := LinearMap.toContinuousLinearMap
    ((f.toLinearMap.restrictScalars ℝ) ∘ₗ TensorProduct.mk ℝ ℂ V 1)
  have hT : ∀ x, T x = f (1 ⊗ₜ x) := fun _ => rfl
  refine ⟨f, fun g x => ?_⟩
  induction x with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a x =>
    obtain ⟨D, rfl⟩ := expF_surjective g
    have h4 := exp_intertwine (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ) (fun _ => rfl)
      (fun _ _ _ => rfl) (A := derC' D) (B := δ D) T (fun x => hf' D x) x
    rw [← onV_expF, ← hδ, hT, hT] at h4
    have h5 : ∀ y : V, a ⊗ₜ[ℝ] y = a • ((1 : ℂ) ⊗ₜ[ℝ] y) := fun y => by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.baseChange_tmul, h5, h5 x, map_smul, map_smul, map_smul]
    exact congrArg (a • ·) h4

/-- **Propositions 2.2 and 5.2**, the real version: a nontrivial continuous representation of `F₄`
on a real space of dimension at most 26 has dimension 26 and is isomorphic to `J₀`. -/
theorem real_rep_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (π : F4 →* (E →L[ℝ] E)) (hπ : Continuous π) (h1 : π ≠ 1)
    (hE : finrank ℝ E ≤ 26) : finrank ℝ E = 26 ∧ ∃ f : V ≃ₗ[ℝ] E, ∀ g x,
      f (F4.onV g x) = π g (f x) := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨δ, hδ⟩ := exists_differential ContinuousLinearMap.norm_id_le π hπ
  let ρ : DerJ →ₗ⁅ℝ⁆ Module.End ℝ E := toEnd δ
  have h2 : ρ ≠ 0 := fun h => differential_ne_zero hδ h1 (LieHom.ext fun D =>
    ContinuousLinearMap.ext fun x => LinearMap.congr_fun (LieHom.congr_fun h D) x)
  refine ⟨((real_eq_zero_or_irr isTypeF4_DerJ _ hE).resolve_left h2).2, ?_⟩
  obtain ⟨f, hf⟩ := real_module_unique isTypeF4_DerJ derV ρ finrank_V.le hE derV_ne_zero h2
  refine ⟨f, fun g x => ?_⟩
  obtain ⟨D, rfl⟩ := expF_surjective g
  have h4 := exp_intertwine (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (fun _ => rfl)
    (fun _ _ _ => rfl) (A := derC' D) (B := δ D) (LinearMap.toContinuousLinearMap f.toLinearMap)
    (fun x => hf D x) x
  rw [← onV_expF, ← hδ] at h4
  exact h4

/-! ### Proposition 5.2 for the compact group -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `F₄` acts continuously on `J₀`. -/
lemma continuous_onV (x : V) : Continuous fun g : F4 => F4.onV g x := by
  rw [continuous_induced_rng]
  exact (continuous_F4_iff.1 continuous_id) x

/-- An action by isometries as a homomorphism to the continuous operators. -/
noncomputable def toOp (π : F4 →* (E ≃ₗᵢ[ℝ] E)) : F4 →* (E →L[ℝ] E) where
  toFun g := (π g).toContinuousLinearEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

/-- **Proposition 5.2** (i): a nontrivial continuous homomorphism `π : F₄ → O(E)`, `dim E = 26`,
makes `E` isometric to `J₀` as an `F₄`-module. -/
theorem exists_isometry (hE : finrank ℝ E = 26) (π : F4 →* (E ≃ₗᵢ[ℝ] E))
    (hπ : ∀ x, Continuous fun g => π g x) (h1 : π ≠ 1) :
    ∃ f : V ≃ₗᵢ[ℝ] E, ∀ g x, f (F4.onV g x) = π g (f x) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, f, hf⟩ := real_rep_unique (toOp π) (continuous_clm_apply.2 hπ) (fun h => h1 (by
    refine MonoidHom.ext fun g => LinearIsometryEquiv.ext fun x => ?_
    exact congrArg (fun A : E →L[ℝ] E => A x) (DFunLike.congr_fun h g))) hE.le
  obtain ⟨f', -, -, -, hf'⟩ := isometry_of_equiv (fun g => π g) f hf
  exact ⟨f', hf'⟩

/-- **Proposition 5.2** (i): any two nontrivial continuous homomorphisms `F₄ → O(E)`, `dim E = 26`,
are conjugate in `O(E)`. So their images are conjugate. -/
theorem homs_conjugate (hE : finrank ℝ E = 26) (π π' : F4 →* (E ≃ₗᵢ[ℝ] E))
    (hπ : ∀ x, Continuous fun g => π g x) (hπ' : ∀ x, Continuous fun g => π' g x) (h1 : π ≠ 1)
    (h1' : π' ≠ 1) : ∃ u : E ≃ₗᵢ[ℝ] E, ∀ g, π' g = u * π g * u⁻¹ := by
  obtain ⟨f, hf⟩ := exists_isometry hE π hπ h1
  obtain ⟨f', hf'⟩ := exists_isometry hE π' hπ' h1'
  refine ⟨f.symm.trans f', fun g => LinearIsometryEquiv.ext fun x => ?_⟩
  change π' g x = f' (f.symm (π g (f (f'.symm x))))
  rw [← hf, LinearIsometryEquiv.symm_apply_apply, hf', LinearIsometryEquiv.apply_symm_apply]

/-- **Proposition 5.2** (i), existence: there is an injective continuous homomorphism `F₄ → O(E)`
for every Euclidean space `E` of dimension 26. -/
theorem exists_hom (hE : finrank ℝ E = 26) : ∃ π : F4 →* (E ≃ₗᵢ[ℝ] E),
    (∀ x, Continuous fun g => π g x) ∧ Function.Injective π := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let f : V ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ E)
    (finCongr (finrank_V.trans hE.symm))
  refine ⟨{ toFun := fun g => f.symm.trans ((F4.onV g).trans f)
            map_one' := LinearIsometryEquiv.ext fun x => f.apply_symm_apply x
            map_mul' := fun g h => LinearIsometryEquiv.ext fun x => ?_ }, fun x => ?_,
    fun g h H => ?_⟩
  · change f (F4.onV (g * h) (f.symm x)) = f (F4.onV g (f.symm (f (F4.onV h (f.symm x)))))
    rw [LinearIsometryEquiv.symm_apply_apply]; rfl
  · exact f.continuous.comp (continuous_onV (f.symm x))
  · refine toO_injective (LinearIsometryEquiv.ext fun y => f.injective ?_)
    have h2 := congrArg (fun u : E ≃ₗᵢ[ℝ] E => u (f y)) H
    change f (F4.onV g (f.symm (f y))) = f (F4.onV h (f.symm (f y))) at h2
    rwa [LinearIsometryEquiv.symm_apply_apply] at h2

end Euclidean

/-- **Proposition 5.2** (i): the images of the nontrivial continuous homomorphisms `F₄ → O(J₀)` are
the conjugates of the standard image. With `conjugates_eq_iff` the set of the images is
`O(26) / (F₄ × {±1})`. -/
theorem image_iff (H : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    (∃ π : F4 →* (V ≃ₗᵢ[ℝ] V), (∀ x, Continuous fun g => π g x) ∧ π ≠ 1 ∧ π.range = H) ↔
      ∃ h, H = toO.range.map (MulAut.conj h).toMonoidHom := by
  have h1 : toO ≠ 1 := fun h => by
    obtain ⟨g, hg⟩ := primitive_transitive (isFrame_E.prim 0) (isFrame_E.prim 1)
    have h2 : g = 1 := toO_injective ((DFunLike.congr_fun h g).trans (map_one toO).symm)
    have h3 := congrArg (fun x : J => x.dg 0) (h2 ▸ hg : (1 : F4) (E 0) = E 1)
    simp [dg_E] at h3
  constructor
  · rintro ⟨π, hπ, hne, rfl⟩
    obtain ⟨u, hu⟩ := homs_conjugate finrank_V toO π continuous_onV hπ h1 hne
    refine ⟨u, Subgroup.ext fun T => ⟨?_, ?_⟩⟩
    · rintro ⟨g, rfl⟩
      exact ⟨toO g, ⟨g, rfl⟩, (hu g).symm⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, hu g⟩
  · rintro ⟨h, rfl⟩
    refine ⟨(MulAut.conj h).toMonoidHom.comp toO, fun x => ?_, fun h2 => h1 ?_, ?_⟩
    · exact h.continuous.comp (continuous_onV (h⁻¹ x))
    · refine MonoidHom.ext fun g => (MulAut.conj h).injective ?_
      exact (DFunLike.congr_fun h2 g).trans (map_one (MulAut.conj h)).symm
    · rw [MonoidHom.range_comp]

end TripleCoincidence
