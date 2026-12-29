/-
"The Triple Coincidence at c = 26", Propositions 2.2 and 5.2: the modules of dimension at most 26 of
a Lie algebra of type `F₄`, over `ℂ` and for a real form.

The library `F4Rigidity` proves that a nonzero irreducible module of dimension at most 26 of a
complex Lie algebra of type `F₄` has dimension 26 and is unique. Here "irreducible" is removed: a
nonzero module of dimension at most 26 is irreducible of dimension 26 (`eq_zero_or_irr`), because an
extension of trivial modules of a simple Lie algebra is trivial. Then the result is carried over to
a real Lie algebra `L` whose complexification is of type `F₄`, that is to every real form of `F₄`,
compact or not: two nonzero real modules of dimension at most 26 are isomorphic
(`real_module_unique`). An isomorphism of the complexifications has a real and an imaginary part,
and one of them is an isomorphism of the real modules.
-/
import F4Rigidity.Complexify
import F4Rigidity.Rigidity
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.Module

namespace TripleCoincidence

open Module TensorProduct
open F4Rigidity (IsTypeF4 Irr cRe cIm cRe_tmul cIm_tmul re_add_im cRe_baseChange cIm_baseChange)
open LieAlgebra (IsSimple)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Modules of dimension at most 26 -/

section Alg

variable {k : Type*} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L]

/-- If a simple Lie algebra maps `M` to a subspace that it kills, then it acts as zero. -/
lemma eq_zero_of_flag [IsSimple k L] {M : Type*} [AddCommGroup M] [Module k M]
    (ρ : L →ₗ⁅k⁆ Module.End k M) (U : Submodule k M) (h1 : ∀ x m, ρ x m ∈ U)
    (h2 : ∀ x, ∀ u ∈ U, ρ x u = 0) : ρ = 0 := by
  rcases IsSimple.eq_bot_or_eq_top (R := k) ρ.ker with h | h
  · refine absurd ⟨fun x y => ?_⟩ (IsSimple.non_abelian (R := k) (L := L))
    refine (LieHom.ker_eq_bot ρ).1 h ?_
    rw [map_zero, LieHom.map_lie]
    refine LinearMap.ext fun m => ?_
    change ρ x (ρ y m) - ρ y (ρ x m) = 0
    rw [h2 x _ (h1 y m), h2 y _ (h1 x m), sub_self]
  · refine LieHom.ext fun x => ?_
    have h3 : x ∈ ρ.ker := by rw [h]; trivial
    exact LieHom.mem_ker.1 h3

/-- The restriction of a representation to an invariant subspace. -/
def restr {M : Type*} [AddCommGroup M] [Module k M] (ρ : L →ₗ⁅k⁆ Module.End k M)
    (U : Submodule k M) (hU : ∀ x, ∀ u ∈ U, ρ x u ∈ U) : L →ₗ⁅k⁆ Module.End k U where
  toFun x := (ρ x).restrict (hU x)
  map_add' x y := LinearMap.ext fun u => Subtype.ext (by simp)
  map_smul' a x := LinearMap.ext fun u => Subtype.ext (by simp)
  map_lie' {x y} := LinearMap.ext fun u => Subtype.ext (by
    simp [LieRing.of_associative_ring_bracket])

/-- The action on the quotient by an invariant subspace. -/
def quot {M : Type*} [AddCommGroup M] [Module k M] (ρ : L →ₗ⁅k⁆ Module.End k M)
    (U : Submodule k M) (hU : ∀ x, ∀ u ∈ U, ρ x u ∈ U) : L →ₗ⁅k⁆ Module.End k (M ⧸ U) where
  toFun x := U.mapQ U (ρ x) (hU x)
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp
  map_lie' {x y} := by ext; simp [LieRing.of_associative_ring_bracket]

variable [IsAlgClosed k] [CharZero k] [FiniteDimensional k L]

/-- **Proposition 2.2** for the Lie algebra: a representation of dimension at most 26 of a Lie
algebra of type `F₄` is zero, or it is irreducible and has dimension 26. -/
theorem eq_zero_or_irr (hL : IsTypeF4 k L) {M : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (ρ : L →ₗ⁅k⁆ Module.End k M) (hM : finrank k M ≤ 26) :
    ρ = 0 ∨ Irr ρ ∧ finrank k M = 26 := by
  obtain ⟨n, hn⟩ : ∃ n, n = finrank k M := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases hirr : Irr ρ
    · by_cases h0 : ρ = 0
      · exact Or.inl h0
      · exact Or.inr ⟨hirr, hL.finrank_module ρ hirr h0 hM⟩
    · left
      have := hL.1
      unfold Irr at hirr
      push Not at hirr
      obtain ⟨U, hU, h1, h2⟩ := hirr
      have h3 := Submodule.finrank_lt h2
      have h4 := Submodule.finrank_quotient_add_finrank U
      have h5 : 0 < finrank k U := by
        have := (Submodule.nontrivial_iff_ne_bot).2 h1
        exact Module.finrank_pos
      have h6 := (ih _ (by omega) (restr ρ U hU) (by omega) rfl).resolve_right
        fun h => by have := h.2; omega
      have h7 := (ih _ (by omega) (quot ρ U hU) (by omega) rfl).resolve_right
        fun h => by have := h.2; omega
      refine eq_zero_of_flag ρ U (fun x m => ?_) fun x u hu => ?_
      · have h8 := LinearMap.congr_fun (LieHom.congr_fun h7 x) (U.mkQ m)
        exact (Submodule.Quotient.mk_eq_zero U).1 h8
      · exact congrArg Subtype.val (LinearMap.congr_fun (LieHom.congr_fun h6 x) ⟨u, hu⟩)

/-- **Proposition 2.2** for the Lie algebra: the smallest dimension of a nonzero representation is
26, and in this dimension there is, up to isomorphism, only one. -/
theorem module_unique (hL : IsTypeF4 k L) {M M' : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] [AddCommGroup M'] [Module k M'] [FiniteDimensional k M']
    (ρ : L →ₗ⁅k⁆ Module.End k M) (ρ' : L →ₗ⁅k⁆ Module.End k M') (hM : finrank k M ≤ 26)
    (hM' : finrank k M' ≤ 26) (h : ρ ≠ 0) (h' : ρ' ≠ 0) :
    ∃ g : M ≃ₗ[k] M', ∀ x v, g (ρ x v) = ρ' x (g v) :=
  hL.exists_equiv ρ ρ' ((eq_zero_or_irr hL ρ hM).resolve_left h).1
    ((eq_zero_or_irr hL ρ' hM').resolve_left h').1 h h' hM hM'

end Alg

/-! ### The complexification of a representation -/

section Complex

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A real representation on a complex space extends to the complexified Lie algebra. -/
noncomputable def extC {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E]
    [IsScalarTower ℝ ℂ E] (ρ : L →ₗ⁅ℝ⁆ Module.End ℂ E) :
    (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ E :=
  { (ρ : L →ₗ[ℝ] Module.End ℂ E).liftBaseChange ℂ with
    map_lie' := fun {x y} => by
      change (ρ : L →ₗ[ℝ] Module.End ℂ E).liftBaseChange ℂ ⁅x, y⁆ =
        ⁅(ρ : L →ₗ[ℝ] Module.End ℂ E).liftBaseChange ℂ x,
          (ρ : L →ₗ[ℝ] Module.End ℂ E).liftBaseChange ℂ y⁆
      induction x with
      | add x x' hx hx' => rw [add_lie, map_add, map_add, add_lie, hx, hx']
      | tmul a x =>
        induction y with
        | add y y' hy hy' => rw [lie_add, map_add, map_add, lie_add, hy, hy']
        | tmul b y =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.liftBaseChange_tmul,
            LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, smul_lie, lie_smul,
            smul_smul]
          congr 1
          exact ρ.map_lie x y }

lemma extC_tmul {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
    (ρ : L →ₗ⁅ℝ⁆ Module.End ℂ E) (a : ℂ) (x : L) : extC ρ (a ⊗ₜ x) = a • ρ x := rfl

/-- The action of a real Lie algebra on `ℂ ⊗ E`. -/
noncomputable def bcRep {E : Type*} [AddCommGroup E] [Module ℝ E] (σ : L →ₗ⁅ℝ⁆ Module.End ℝ E) :
    L →ₗ⁅ℝ⁆ Module.End ℂ (ℂ ⊗[ℝ] E) where
  toFun x := (σ x).baseChange ℂ
  map_add' x y := by rw [map_add, LinearMap.baseChange_add]
  map_smul' a x := by rw [map_smul, LinearMap.baseChange_smul]; rfl
  map_lie' {x y} := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
      LinearMap.baseChange_sub, LinearMap.baseChange_mul, LinearMap.baseChange_mul]

lemma bcRep_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (σ : L →ₗ⁅ℝ⁆ Module.End ℝ E) (x : L) :
    bcRep σ x = (σ x).baseChange ℂ := rfl

/-- A vector is determined by `1 ⊗ x`. -/
lemma one_tmul_injective {E : Type*} [AddCommGroup E] [Module ℝ E] {x y : E}
    (h : (1 : ℂ) ⊗ₜ[ℝ] x = 1 ⊗ₜ y) : x = y := by
  have := congrArg cRe h
  simpa using this

lemma extC_bcRep_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {σ : L →ₗ⁅ℝ⁆ Module.End ℝ E} (h : σ ≠ 0) : extC (bcRep σ) ≠ 0 := fun h0 => h (by
  refine LieHom.ext fun x => LinearMap.ext fun v => one_tmul_injective ?_
  have h1 := LinearMap.congr_fun (LieHom.congr_fun h0 (1 ⊗ₜ x)) (1 ⊗ₜ v)
  rw [extC_tmul, one_smul, bcRep_apply, LinearMap.baseChange_tmul] at h1
  rw [h1]
  exact (tmul_zero _ _).symm)

/-- An intertwining map of the real Lie algebra is one of the complexification. -/
lemma extC_intertwine {E F : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E]
    [IsScalarTower ℝ ℂ E] [AddCommGroup F] [Module ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F]
    {ρ : L →ₗ⁅ℝ⁆ Module.End ℂ E} {ρ' : L →ₗ⁅ℝ⁆ Module.End ℂ F} {g : E →ₗ[ℂ] F}
    (h : ∀ x v, g (ρ x v) = ρ' x (g v)) (z : ℂ ⊗[ℝ] L) (v : E) :
    g (extC ρ z v) = extC ρ' z (g v) := by
  induction z with
  | add z w hz hw =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hz, hw]
  | tmul a x =>
    rw [extC_tmul, extC_tmul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h]

variable [FiniteDimensional ℝ L]

/-- **Propositions 2.2 and 5.2** for a real form of `F₄`: let `L` be a real Lie algebra whose
complexification is of type `F₄`. A real representation of dimension at most 26 is zero, or its
complexification is irreducible of dimension 26. -/
theorem real_eq_zero_or_irr (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] L)) {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (σ : L →ₗ⁅ℝ⁆ Module.End ℝ E) (hE : finrank ℝ E ≤ 26) :
    σ = 0 ∨ Irr (extC (bcRep σ)) ∧ finrank ℝ E = 26 := by
  by_cases h : σ = 0
  · exact Or.inl h
  · have h1 := (eq_zero_or_irr hL (extC (bcRep σ))
      (by rwa [Module.finrank_baseChange])).resolve_left (extC_bcRep_ne_zero h)
    rw [Module.finrank_baseChange] at h1
    exact Or.inr h1

/-- **Propositions 2.2 and 5.2** for a real form of `F₄`: two nonzero real representations of
dimension at most 26 are isomorphic. -/
theorem real_module_unique (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] L)) {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (σ : L →ₗ⁅ℝ⁆ Module.End ℝ E) (τ : L →ₗ⁅ℝ⁆ Module.End ℝ F) (hE : finrank ℝ E ≤ 26)
    (hF : finrank ℝ F ≤ 26) (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    ∃ g : E ≃ₗ[ℝ] F, ∀ x v, g (σ x v) = τ x (g v) := by
  have h1 := (real_eq_zero_or_irr hL σ hE).resolve_left hσ
  have h2 := (real_eq_zero_or_irr hL τ hF).resolve_left hτ
  obtain ⟨G, hG⟩ := module_unique hL (extC (bcRep σ)) (extC (bcRep τ))
    (by rwa [Module.finrank_baseChange]) (by rwa [Module.finrank_baseChange])
    (extC_bcRep_ne_zero hσ) (extC_bcRep_ne_zero hτ)
  have hG' : ∀ x v, G (1 ⊗ₜ σ x v) = (τ x).baseChange ℂ (G (1 ⊗ₜ v)) := fun x v => by
    have h3 := hG (1 ⊗ₜ x) (1 ⊗ₜ v)
    rwa [extC_tmul, extC_tmul, one_smul, one_smul, bcRep_apply, bcRep_apply,
      LinearMap.baseChange_tmul] at h3
  -- the real and the imaginary part
  let i : E →ₗ[ℝ] ℂ ⊗[ℝ] E := TensorProduct.mk ℝ ℂ E 1
  let G1 : E →ₗ[ℝ] F := cRe ∘ₗ (G.toLinearMap.restrictScalars ℝ) ∘ₗ i
  let G2 : E →ₗ[ℝ] F := cIm ∘ₗ (G.toLinearMap.restrictScalars ℝ) ∘ₗ i
  have e1 : ∀ x v, G1 (σ x v) = τ x (G1 v) := fun x v => by
    change cRe (G (1 ⊗ₜ σ x v)) = _
    rw [hG', cRe_baseChange]; rfl
  have e2 : ∀ x v, G2 (σ x v) = τ x (G2 v) := fun x v => by
    change cIm (G (1 ⊗ₜ σ x v)) = _
    rw [hG', cIm_baseChange]; rfl
  -- a nonzero real intertwining map is an isomorphism
  have key : ∀ T : E →ₗ[ℝ] F, (∀ x v, T (σ x v) = τ x (T v)) → T ≠ 0 →
      ∃ g : E ≃ₗ[ℝ] F, ∀ x v, g (σ x v) = τ x (g v) := fun T hT h0 => by
    have h3 : ∀ x v, T.baseChange ℂ (bcRep σ x v) = bcRep τ x (T.baseChange ℂ v) := fun x v => by
      rw [bcRep_apply, bcRep_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
      congr 2
      exact LinearMap.ext (hT x)
    have h4 := (h1.1 (LinearMap.ker (T.baseChange ℂ)) fun z u hu => by
      rw [LinearMap.mem_ker] at hu ⊢
      rw [extC_intertwine h3, hu, map_zero]).resolve_right fun h => h0 (by
        refine LinearMap.ext fun v => one_tmul_injective ?_
        rw [← LinearMap.baseChange_tmul, LinearMap.ker_eq_top.1 h]
        exact (tmul_zero _ _).symm)
    have hinj : Function.Injective T := fun v w hvw => one_tmul_injective
      (LinearMap.ker_eq_bot.1 h4 (by
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hvw]))
    exact ⟨LinearEquiv.ofBijective T ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h1.2.trans h2.2.symm)).1 hinj⟩, hT⟩
  by_cases h3 : G1 = 0
  · refine key G2 e2 fun h4 => ?_
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [h1.2]; norm_num)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have h5 : G (1 ⊗ₜ v) = 0 := by
      rw [← re_add_im (G (1 ⊗ₜ v))]
      have a1 : cRe (G (1 ⊗ₜ v)) = 0 := LinearMap.congr_fun h3 v
      have a2 : cIm (G (1 ⊗ₜ v)) = 0 := LinearMap.congr_fun h4 v
      rw [a1, a2, tmul_zero, tmul_zero, add_zero]
    exact hv (one_tmul_injective (((G.map_eq_zero_iff).1 h5).trans (tmul_zero _ _).symm))
  · exact key G1 e1 h3

end Complex

end TripleCoincidence
