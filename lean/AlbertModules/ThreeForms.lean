/-
"The Weight-Four Datum", equation (2): the summand of dimension 1274 of `Λ³V` is irreducible.

`WeightFourDatum/Irreducible.lean` has the irreducibility of the summands of dimension 273 and 1053.
They embed into `𝔣₄ ⊗ V`, whose commutant is known. The summand of dimension 1274 is the kernel of
the map `𝒪` and needs another argument. The Casimir operator is 36 on it. By the scan of the weights
in `Tensors.lean` every stable subspace `N ≠ 0` of the complexified summand contains the vector
`b₂ ∧ b₁₆ ∧ b₂₅` of a split basis `b` of `ℂ ⊗ V` (`mem_of_stable_1274`), which is a top vector of
weight `ω₂`. A stable subspace `U` of the real summand and its orthogonal complement cannot both
contain it after complexification. So `U` is zero or the whole summand (`lie_irreducible_La1274`).
The statement for the group `F₄` follows by taking derivatives along `exp(s Z)`
(`irreducible_La1274`). Together with the two other summands, all three summands of (2) are
irreducible representations of `F₄` (`irreducible_summands`).
-/
import AlbertModules.RealModel
import AlbertModules.Tensors
import WeightFourDatum.Branching

namespace AlbertModules

noncomputable section

open EiconalAlgebra WeightFourDatum
open Module (Basis finrank End)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### `Λ³V` as a module -/

/-- The derivation of `Λ³V` that is given by an operator on `V`, as a linear map. -/
def der3L : End ℝ V →ₗ[ℝ] End ℝ (⋀[ℝ]^3 V) where
  toFun := der3
  map_add' X Y := wedge_ext fun a b c => by
    simp only [LinearMap.add_apply, der3_wedge, wedge_add_left, wedge_add_mid, wedge_add_right]
    abel
  map_smul' r X := wedge_ext fun a b c => by
    simp only [LinearMap.smul_apply, der3_wedge, wedge_smul_left, wedge_smul_mid,
      wedge_smul_right, smul_add, RingHom.id_apply]

lemma der3L_apply (X : End ℝ V) : der3L X = der3 X := rfl

lemma der3L_actV (Z : f4) : der3L (actV Z) = lieL Z := rfl

/-- `a ∧ b ∧ c` as a trilinear map. -/
def wedgeC : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ⋀[ℝ]^3 V :=
  LinearMap.mk₂ ℝ (fun a b =>
      { toFun := fun c => wedge a b c
        map_add' := fun c c' => wedge_add_right a b c c'
        map_smul' := fun r c => wedge_smul_right r a b c })
    (fun a a' b => LinearMap.ext fun c => wedge_add_left a a' b c)
    (fun r a b => LinearMap.ext fun c => wedge_smul_left r a b c)
    (fun a b b' => LinearMap.ext fun c => wedge_add_mid a b b' c)
    (fun r a b => LinearMap.ext fun c => wedge_smul_mid r a b c)

/-- `(a ⊗ b, c) ↦ a ∧ b ∧ c`. -/
def wedgeB : V ⊗[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ⋀[ℝ]^3 V := TensorProduct.lift wedgeC

lemma wedgeB_tmul (a b c : V) : wedgeB (a ⊗ₜ b) c = wedge a b c := rfl

lemma wedgeB_swap (a b c : V) : wedgeB (b ⊗ₜ a) c = -wedgeB (a ⊗ₜ b) c := by
  rw [wedgeB_tmul, wedgeB_tmul, wedge_swap]

lemma wedgeB_rotate (a b c : V) : wedgeB (b ⊗ₜ c) a = wedgeB (a ⊗ₜ b) c := by
  rw [wedgeB_tmul, wedgeB_tmul, wedge_rotate]

lemma wedgeB_act (X : End ℝ V) (t : V ⊗[ℝ] V) (c : V) :
    der3L X (wedgeB t c) = wedgeB (actL ℝ V X t) c + wedgeB t (X c) := by
  induction t with
  | add u u' h h' => simp only [map_add, LinearMap.add_apply, h, h']; abel
  | tmul a b =>
    rw [wedgeB_tmul, der3L_apply, der3_wedge, actL_tmul, map_add, LinearMap.add_apply, wedgeB_tmul,
      wedgeB_tmul, wedgeB_tmul]

lemma isEquivariant_wedgeB : IsEquivariant realE (actL ℝ V) LinearMap.id der3L wedgeB :=
  fun _ _ u v => wedgeB_act _ u v

lemma top_le_wedgeB : (⊤ : Submodule ℝ (⋀[ℝ]^3 V)) ≤ Submodule.map₂ wedgeB ⊤ ⊤ := by
  rw [← span_wedge, Submodule.span_le]
  rintro _ ⟨a, b, c, rfl⟩
  exact Submodule.apply_mem_map₂ wedgeB (m := a ⊗ₜ b) (n := c) trivial trivial

lemma der3L_commutator (X Y : End ℝ V) :
    der3L (X * Y - Y * X) = der3L X * der3L Y - der3L Y * der3L X := by
  have key : ∀ (t : V ⊗[ℝ] V) (c : V), der3L (X * Y - Y * X) (wedgeB t c) =
      (der3L X * der3L Y - der3L Y * der3L X) (wedgeB t c) := fun t c => by
    rw [wedgeB_act, actL_commutator]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, wedgeB_act, map_add, map_sub]
    abel
  exact wedge_ext fun a b c => key (a ⊗ₜ b) c

lemma isRep_der3L : IsRep realE der3L := isRep_of_commutator realE der3L_commutator

/-! ### The summand of dimension 1274 -/

/-- The Casimir operator is 36 on the summand of dimension 1274. -/
theorem casimir_La1274 : ∀ u ∈ La1274, casimir realE_nondegenerate der3L u = (36 : ℝ) • u :=
  fun u hu => by
    have h1 := LinearMap.congr_fun Om_eq u
    rw [mem_La1274.1 hu, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, eq_comm, smul_eq_zero] at h1
    have h2 := sub_eq_zero.1 (h1.resolve_left (by norm_num))
    rw [casimir_actV der3L (stdOrthonormalBasis ℝ f4)]
    exact h2

lemma stable_La1274 : Stable realE der3L La1274 := by
  rw [stable_actV]
  intro Z u hu
  rw [mem_La1274] at hu ⊢
  rw [der3L_actV, ← lieL_Om, hu, map_zero]

/-- Every stable subspace `N ≠ 0` of the complexified summand of dimension 1274 contains the vector
`b₂ ∧ b₁₆ ∧ b₂₅` of a split basis, and this vector is not zero. -/
theorem mem_of_stable_1274 {b : Basis (Fin 26) ℂ (ℂ ⊗[ℝ] V)}
    (h : IsSplitBasis (realE.baseChange ℂ).toMetricAlgebra b)
    {N : Submodule ℂ (ℂ ⊗[ℝ] ⋀[ℝ]^3 V)} (hNS : N ≤ La1274.baseChange ℂ) (hN : N ≠ ⊥)
    (hst : Stable (realE.baseChange ℂ) (extRep ℂ der3L) N) :
    tripleK wedgeB (b 2) (b 16) (b 25) ∈ N ∧ tripleK wedgeB (b 2) (b 16) (b 25) ≠ 0 :=
  mem_of_alternating h wedgeB_swap wedgeB_rotate isEquivariant_wedgeB top_le_wedgeB
    (baseChange_nondegenerate ℂ realE_nondegenerate) isRep_der3L hN hst fun u hu => by
      rw [casimir_extend_of_eq ℂ realE_nondegenerate casimir_La1274 u (hNS hu)]
      simp

/-- The summand of dimension 1274 of `Λ³V` contains no subspace that is stable under `𝔣₄`, except
zero and itself. -/
theorem lie_irreducible_La1274 {U : Submodule ℝ (⋀[ℝ]^3 V)} (hU : U ≤ La1274)
    (h : ∀ Z, ∀ x ∈ U, lieL Z x ∈ U) : U = ⊥ ∨ U = La1274 := by
  obtain ⟨b, hb⟩ := exists_splitBasis_complex
  refine eq_bot_or_eq_of_pos ℂ stable_La1274 (β := innerₗ (⋀[ℝ]^3 V)) (fun x y u v => ?_)
    (fun u hu => real_inner_self_pos.2 hu)
    (fun N hN h0 hst => mem_of_stable_1274 hb hN h0 hst) hU ((stable_actV _ _).2 h)
  rw [delta_realE]
  exact lieL_skew _ u v

/-! ### The group `F₄` -/

lemma hasDerivAt_onL (Z : f4) (x : ⋀[ℝ]^3 V) :
    HasDerivAt (fun s => F4.onL (flow Z s) x) (lieL Z x) 0 := by
  have h1 : x ∈ Submodule.span ℝ {x | ∃ a b c : V, x = wedge a b c} := by
    rw [span_wedge]; trivial
  induction h1 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, c, rfl⟩ := hx
    have h := hasDerivAt_bilin wedgeB
      (hasDerivAt_bilin (TensorProduct.mk ℝ V V) (hasDerivAt_onV Z a) (hasDerivAt_onV Z b))
      (hasDerivAt_onV Z c)
    simp only [flow_zero, map_one, Module.End.one_apply] at h
    rw [lieL, der3_wedge]
    simp only [F4.onL_wedge]
    rw [map_add, LinearMap.add_apply] at h
    exact h
  | zero => simpa using hasDerivAt_const (0 : ℝ) (0 : ⋀[ℝ]^3 V)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (hx.add hy).congr_of_eventuallyEq (.of_forall fun s => map_add _ _ _)
  | smul r x _ hx =>
    rw [map_smul]
    exact (hx.const_smul r).congr_of_eventuallyEq (.of_forall fun s => map_smul _ _ _)

/-- A subspace of `Λ³V` that is invariant under the group `F₄` is stable under its Lie algebra. -/
lemma lieL_mem {U : Submodule ℝ (⋀[ℝ]^3 V)} (h : ∀ g, ∀ x ∈ U, F4.onL g x ∈ U) (Z : f4) :
    ∀ x ∈ U, lieL Z x ∈ U := fun x hx =>
  mem_of_hasDerivAt (fun s => h (flow Z s) x hx) (hasDerivAt_onL Z x)

/-- The summand of dimension 1274 in (2) of "The Weight-Four Datum", the kernel of `Ω` on `Λ³V`, is
an irreducible representation of `F₄`. -/
theorem irreducible_La1274 : (repL 0).toRepresentation.IsIrreducible := by
  refine irreducible_sub _ (fun h => ?_) fun U hU hg => ?_
  · have h1 : La1274 = ⊥ := h
    have h2 := finrank_La.2.2
    rw [h1, finrank_bot] at h2
    norm_num at h2
  · exact lie_irreducible_La1274 hU (lieL_mem hg)

/-- Equation (2) of "The Weight-Four Datum", `Λ³V = 273 ⊕ 1053 ⊕ 1274`: the three eigenspaces of
`Ω` for `-6`, `-2`, `0` span `Λ³V`, have these dimensions, and are irreducible representations of
`F₄`. (Eigenspaces for different eigenvalues are independent, so the sum is direct.) -/
theorem irreducible_summands : La273 ⊔ La1053 ⊔ La1274 = ⊤ ∧
    (finrank ℝ La273 = 273 ∧ finrank ℝ La1053 = 1053 ∧ finrank ℝ La1274 = 1274) ∧
      (repL (-6)).toRepresentation.IsIrreducible ∧ (repL (-2)).toRepresentation.IsIrreducible ∧
        (repL 0).toRepresentation.IsIrreducible :=
  ⟨sup_La, finrank_La, irreducible_La.1, irreducible_La.2, irreducible_La1274⟩

end

end AlbertModules
