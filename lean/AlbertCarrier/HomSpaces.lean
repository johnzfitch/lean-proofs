/-
"The Albert-Griess Carrier", Section 2: the equivariant maps (10) and the branching (11), over the
real numbers.

The paper takes these from the lists of irreducible summands by Schur's lemma. The channels `26`,
`273` and `1053` of `𝔣₄ ⊗ V` are irreducible by `WeightFourDatum.irreducible_channels`, and `V` and
`𝔣₄` are irreducible. An equivariant map from an irreducible module is zero or injective, so the
dimensions 52, 26, 273 and 1053 already show that there is no equivariant map except zero between
`𝔣₄` and `𝔣₄ ⊗ V` (`hom_T_f4`) or `V` (`hom_V_f4`).

The `273` in `Λ²V` is the kernel `W273` of `a ∧ b ↦ D_{a,b}`, and `π` is the projection to it along
the image of the adjoint map (`branching_L2`). The map `φ` of (23) is the restriction of `ℰ` to
`W273 ⊗ V`. That `φ` spans the equivariant maps `273 ⊗ V → 𝔣₄` is proved in `Hom273.lean`.
-/
import AlbertCarrier.Jac

namespace AlbertCarrier

noncomputable section

open WeightFourDatum WeightFourDatum.Albert Representation
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Adjoints of equivariant maps -/

section Adjoint

variable {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {ρ : Representation ℝ F4 W} {σ : Representation ℝ F4 W'}

/-- The representation acts by isometries. -/
def Isometric (ρ : Representation ℝ F4 W) : Prop :=
  ∀ g x y, (inner ℝ (ρ g x) (ρ g y) : ℝ) = inner ℝ x y

lemma rep_apply_inv {M : Type*} [AddCommGroup M] [Module ℝ M] (ρ : Representation ℝ F4 M)
    (g : F4) (x : M) : ρ g (ρ g⁻¹ x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- The adjoint of an equivariant map between isometric representations is equivariant. -/
def adj (hρ : Isometric ρ) (hσ : Isometric σ) (f : ρ.IntertwiningMap σ) : σ.IntertwiningMap ρ where
  toLinearMap := LinearMap.adjoint f.toLinearMap
  isIntertwining' g := LinearMap.ext fun y => ext_inner_right ℝ fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      ← rep_apply_inv ρ g x, hρ, LinearMap.adjoint_inner_left, f.toLinearMap_apply,
      f.isIntertwining, hσ]; rfl

lemma adjoint_equivariant (hρ : Isometric ρ) (hσ : Isometric σ) (f : ρ.IntertwiningMap σ) (g : F4)
    (y : W') : LinearMap.adjoint f.toLinearMap (σ g y) = ρ g (LinearMap.adjoint f.toLinearMap y) :=
  LinearMap.congr_fun ((adj hρ hσ f).isIntertwining' g) y

lemma inner_adj (hρ : Isometric ρ) (hσ : Isometric σ) (f : ρ.IntertwiningMap σ) (y : W') (x : W) :
    (inner ℝ (adj hρ hσ f y) x : ℝ) = inner ℝ y (f x) :=
  LinearMap.adjoint_inner_left _ _ _

/-- If the adjoint of an equivariant map is zero, then so is the map. -/
lemma eq_zero_of_adj (hρ : Isometric ρ) (hσ : Isometric σ) {f : ρ.IntertwiningMap σ}
    (h : adj hρ hσ f = 0) : f = 0 := by
  refine IntertwiningMap.ext (LinearMap.ext fun x => ext_inner_left ℝ fun y => ?_)
  rw [f.toLinearMap_apply, ← inner_adj hρ hσ, h]
  change (inner ℝ (0 : W) x : ℝ) = inner ℝ y (0 : W')
  rw [inner_zero_left, inner_zero_right]

end Adjoint

lemma isometric_onF : Isometric F4.onF := F4.inner_onF
lemma isometric_onV : Isometric F4.onV := inner_onV
lemma isometric_onT : Isometric F4.onT := F4.inner_onT
lemma isometric_onL2 : Isometric onL2 := F4.inner_on2

/-- `F₄` acts on `Λ²V ⊗ V` by isometries. -/
lemma isometric_onP : Isometric onP := fun g s t => by
  have h1 : LinearMap.adjoint (onP g) ∘ₗ onP g = LinearMap.id := by
    refine TensorProduct.ext' fun x c => TensorProduct.ext_iff_inner_right.2 fun y d => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, onP_tmul, onP_tmul,
      TensorProduct.inner_tmul, isometric_onL2, isometric_onV, LinearMap.id_apply,
      TensorProduct.inner_tmul]
  rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, h1, LinearMap.id_apply]

/-! ### `Hom(𝔣₄ ⊗ V, 𝔣₄) = 0` and `Hom(V, 𝔣₄) = 0` -/

/-- There is no equivariant map from `𝔣₄` to `V` except zero. -/
theorem hom_f4_V (f : F4.onF.IntertwiningMap F4.onV) : f = 0 := by
  have := irreducible_f4
  refine (IsIrreducible.injective_or_eq_zero f).resolve_left fun h => ?_
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) h
  rw [finrank_f4, finrank_V] at h1
  omega

/-- There is no equivariant map from `V` to `𝔣₄` except zero. -/
theorem hom_V_f4 (f : F4.onV.IntertwiningMap F4.onF) : f = 0 :=
  eq_zero_of_adj isometric_onV isometric_onF (hom_f4_V _)

/-- An equivariant map from an irreducible module to a channel of `𝔣₄ ⊗ V` of another dimension is
zero. -/
lemma hom_channel {W : Type*} [AddCommGroup W] [Module ℝ W] {ρ : Representation ℝ F4 W}
    [ρ.IsIrreducible] {S : Submodule ℝ T} (hS : S = Ch26 ∨ S = Ch273 ∨ S = Ch1053)
    (hd : finrank ℝ W ≠ finrank ℝ S) (f : ρ.IntertwiningMap F4.onT) (hf : ∀ x, f x ∈ S) :
    f = 0 := by
  refine (IsIrreducible.injective_or_eq_zero f).resolve_left fun h => hd ?_
  have h1 : LinearMap.range f.toLinearMap ≤ S := by rintro _ ⟨x, rfl⟩; exact hf x
  have h3 : finrank ℝ (LinearMap.range f.toLinearMap) = finrank ℝ W :=
    LinearMap.finrank_range_of_inj (f := f.toLinearMap) h
  rcases channel_sub hS h1 (by rintro g _ ⟨x, rfl⟩; exact ⟨ρ g x, f.isIntertwining _ _ g x⟩)
    with h2 | h2
  · have h4 : f.toLinearMap = 0 := LinearMap.range_eq_bot.1 h2
    have : Nontrivial (Subrepresentation ρ) := inferInstance
    exact absurd (show (⊥ : Subrepresentation ρ) = ⊤ from
      Subrepresentation.toSubmodule_injective <| by
        refine le_antisymm bot_le fun x _ => ?_
        exact (Submodule.mem_bot ℝ).2 (h (by
          change f.toLinearMap x = f.toLinearMap 0
          rw [h4]; rfl))) bot_ne_top
  · rw [← h3, h2]

/-- The three projectors as equivariant maps. -/
def PiMap (Φ : Module.End ℝ T) (h : Φ ∈ Submodule.span ℝ {Pi26, Pi273, Pi1053}) :
    F4.onT.IntertwiningMap F4.onT where
  toLinearMap := Φ
  isIntertwining' g := LinearMap.ext fun t => (commutant Φ).2 h g t

lemma mem_span26 : Pi26 ∈ Submodule.span ℝ {Pi26, Pi273, Pi1053} := Submodule.subset_span (by simp)
lemma mem_span273 : Pi273 ∈ Submodule.span ℝ {Pi26, Pi273, Pi1053} :=
  Submodule.subset_span (by simp)
lemma mem_span1053 : Pi1053 ∈ Submodule.span ℝ {Pi26, Pi273, Pi1053} :=
  Submodule.subset_span (by simp)

/-- There is no equivariant map from `𝔣₄` to `𝔣₄ ⊗ V` except zero: `𝔣₄ ⊗ V` contains no `52`. -/
theorem hom_f4_T (f : F4.onF.IntertwiningMap F4.onT) : f = 0 := by
  have := irreducible_f4
  have h1 := hom_channel (.inl rfl) (by rw [finrank_f4, finrank_channels.1]; norm_num)
    ((PiMap Pi26 mem_span26).comp f) fun x => isProj_Pi26.map_mem (f x)
  have h2 := hom_channel (.inr (.inl rfl)) (by rw [finrank_f4, finrank_channels.2.1]; norm_num)
    ((PiMap Pi273 mem_span273).comp f) fun x => isProj_Pi273.map_mem (f x)
  have h3 := hom_channel (.inr (.inr rfl)) (by rw [finrank_f4, finrank_channels.2.2]; norm_num)
    ((PiMap Pi1053 mem_span1053).comp f) fun x => isProj_Pi1053.map_mem (f x)
  refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  have e1 : Pi26 (f x) = 0 := DFunLike.congr_fun h1 x
  have e2 : Pi273 (f x) = 0 := DFunLike.congr_fun h2 x
  have e3 : Pi1053 (f x) = 0 := DFunLike.congr_fun h3 x
  change f x = 0
  rw [← Pi_sum (f x), e1, e2, e3, add_zero, add_zero]

/-- (10), first part, over `ℝ`: `Hom_{F₄}(𝔣₄ ⊗ V, 𝔣₄) = 0`. -/
theorem hom_T_f4 (f : F4.onT.IntertwiningMap F4.onF) : f = 0 :=
  eq_zero_of_adj isometric_onT isometric_onF (hom_f4_T _)

/-! ### `Λ²V = 52 ⊕ 273` and the map `φ` -/

/-- `a ∧ b ↦ D_{a,b}` as an equivariant map. -/
def D2Map : onL2.IntertwiningMap F4.onF where
  toLinearMap := D2
  isIntertwining' g := LinearMap.ext fun x => D2_on2 g x

/-- The representation of `F₄` on the `273` in `Λ²V`, the kernel of `a ∧ b ↦ D_{a,b}`. -/
def on273 : Representation ℝ F4 W273 :=
  Subrepresentation.toRepresentation (ρ := onL2) ⟨W273, fun g x hx => by
    rw [W273, LinearMap.mem_ker] at hx ⊢
    exact (D2_on2 g x).trans (by rw [hx, map_zero])⟩

@[simp] lemma coe_on273 (g : F4) (u : W273) : (on273 g u : ⋀[ℝ]^2 V) = onL2 g u := rfl

/-- `π : Λ²V → 273` as an equivariant map. -/
def piMap : onL2.IntertwiningMap on273 where
  toLinearMap := pi273
  isIntertwining' g := LinearMap.ext fun x => Subtype.ext (pi273_on2 g x)

/-- `ℰ` as an equivariant map `Λ²V ⊗ V → 𝔣₄`. -/
def JacMap : onP.IntertwiningMap F4.onF where
  toLinearMap := JacL
  isIntertwining' g := LinearMap.ext fun x => JacL_onP g x

/-- The map `φ : 273 ⊗ V → 𝔣₄` of (23): the restriction of `ℰ`. -/
def phi : (on273.tprod F4.onV).IntertwiningMap F4.onF where
  toLinearMap := JacL ∘ₗ TensorProduct.map W273.subtype LinearMap.id
  isIntertwining' g := TensorProduct.ext' fun u c => JacL_onP g ((u : ⋀[ℝ]^2 V) ⊗ₜ[ℝ] c)

lemma phi_tmul (u : W273) (c : V) : phi (u ⊗ₜ[ℝ] c) = JacL ((u : ⋀[ℝ]^2 V) ⊗ₜ[ℝ] c) := rfl

/-- `ℰ` is zero on `52 ⊗ V`. -/
lemma JacL_adjoint (X : f4) (c : V) : JacL (LinearMap.adjoint D2 X ⊗ₜ[ℝ] c) = 0 := by
  let f : F4.onT.IntertwiningMap F4.onF :=
    { toLinearMap := JacL ∘ₗ TensorProduct.map (LinearMap.adjoint D2) LinearMap.id
      isIntertwining' := fun g => TensorProduct.ext' fun Y d => by
        have h : LinearMap.adjoint D2 (F4.onF g Y) = onL2 g (LinearMap.adjoint D2 Y) :=
          adjoint_equivariant isometric_onL2 isometric_onF D2Map g Y
        change JacL (LinearMap.adjoint D2 (F4.onF g Y) ⊗ₜ[ℝ] F4.onV g d) = _
        rw [h, ← onP_tmul, JacL_onP]; rfl }
  exact DFunLike.congr_fun (hom_T_f4 f) (X ⊗ₜ[ℝ] c)

/-- (23): `ℰ(a, b, c) = φ(π(a ∧ b), c)`. -/
theorem Jac_eq_phi (a b c : V) : Jac a b c = phi (pi273 (wedge2 a b) ⊗ₜ[ℝ] c) := by
  rw [phi_tmul, coe_pi273, TensorProduct.sub_tmul, map_sub, ← TensorProduct.smul_tmul', map_smul,
    JacL_adjoint, smul_zero, sub_zero, JacL_tmul]

lemma pi273_coe (u : W273) : pi273 u = u := Subtype.ext (by
  rw [coe_pi273, LinearMap.mem_ker.1 u.2, map_zero, smul_zero, sub_zero])

lemma phi_surjective : Function.Surjective phi := fun X => by
  have h : X ∈ Submodule.span ℝ {X | ∃ a b c : V, X = Jac a b c} := by rw [span_Jac]; trivial
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨a, b, c, rfl⟩ := hx; exact ⟨_, (Jac_eq_phi a b c).symm⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, rfl⟩ := hx; obtain ⟨t, rfl⟩ := hy; exact ⟨s + t, map_add _ _ _⟩
  | smul r x _ hx => obtain ⟨s, rfl⟩ := hx; exact ⟨r • s, map_smul _ _ _⟩

theorem phi_ne_zero : phi ≠ 0 := fun h => by
  have h1 : (3 / 2 : ℝ) • dd (wb : Albert) (vmul wk wk) = 0 := by
    rw [← Jac_self, Jac_eq_phi, h]; rfl
  exact dd_witness_ne_zero ((smul_eq_zero.1 h1).resolve_left (by norm_num))

/-- (23): `φ` is the only linear map with `ℰ(a, b, c) = φ(π(a ∧ b), c)`. -/
theorem phi_unique (f : W273 ⊗[ℝ] V →ₗ[ℝ] f4)
    (h : ∀ a b c : V, Jac a b c = f (pi273 (wedge2 a b) ⊗ₜ[ℝ] c)) : f = phi.toLinearMap := by
  have h1 : f ∘ₗ TensorProduct.map pi273 LinearMap.id = JacL :=
    pair_ext fun a b c => by rw [JacL_tmul, h]; rfl
  refine TensorProduct.ext' fun u c => ?_
  have h2 := LinearMap.congr_fun h1 ((u : ⋀[ℝ]^2 V) ⊗ₜ[ℝ] c)
  rwa [LinearMap.comp_apply, TensorProduct.map_tmul, pi273_coe] at h2

/-- (11): `Λ²V` is the orthogonal direct sum of the `273`, the kernel of `a ∧ b ↦ D_{a,b}`, and of
the image of the adjoint map, which is a copy of `𝔣₄`; the dimensions are 273 and 52. Both are
invariant, and `a ∧ b ↦ D_{a,b}` is an isomorphism on the second. -/
theorem branching_L2 : IsCompl (LinearMap.range (LinearMap.adjoint D2)) W273 ∧
    finrank ℝ (LinearMap.range (LinearMap.adjoint D2)) = 52 ∧ finrank ℝ W273 = 273 ∧
    (∀ g : F4, ∀ x ∈ LinearMap.range (LinearMap.adjoint D2),
      onL2 g x ∈ LinearMap.range (LinearMap.adjoint D2)) ∧
    Set.BijOn D2 (LinearMap.range (LinearMap.adjoint D2)) Set.univ := by
  have h1 : ∀ X, D2 (LinearMap.adjoint D2 X) = (3 * 4⁻¹ : ℝ) • X :=
    fun X => LinearMap.congr_fun D2_adjoint X
  have h34 : (3 * 4⁻¹ : ℝ) ≠ 0 := by norm_num
  have hinj : Function.Injective (LinearMap.adjoint D2) := fun X Y h => by
    have h2 := congrArg D2 h
    rw [h1, h1] at h2
    exact smul_right_injective _ h34 h2
  refine ⟨⟨?_, ?_⟩, ?_, finrank_W273, ?_, fun _ _ => trivial, ?_, fun X _ => ?_⟩
  · refine Submodule.disjoint_def.2 ?_
    rintro _ ⟨X, rfl⟩ hx
    rw [W273, LinearMap.mem_ker, h1] at hx
    rw [(smul_eq_zero.1 hx).resolve_left h34, map_zero]
  · refine codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)
    rw [← sub_add_cancel x (pi273 x : ⋀[ℝ]^2 V)]
    refine Submodule.add_mem_sup ⟨(4 * 3⁻¹ : ℝ) • D2 x, ?_⟩ (pi273 x).2
    rw [coe_pi273, map_smul, sub_sub_cancel]
  · rw [LinearMap.finrank_range_of_inj hinj, finrank_f4]
  · rintro g _ ⟨X, rfl⟩
    exact ⟨F4.onF g X, adjoint_equivariant isometric_onL2 isometric_onF D2Map g X⟩
  · rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩ h
    rw [h1, h1] at h
    rw [smul_right_injective _ h34 h]
  · exact ⟨_, ⟨(3 * 4⁻¹ : ℝ)⁻¹ • X, rfl⟩, by rw [h1, smul_smul, mul_inv_cancel₀ h34, one_smul]⟩

end

end AlbertCarrier
