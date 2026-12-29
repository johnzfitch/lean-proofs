/-
"Eiconal Algebras in Dimension Twenty-Six", Lemma 11.1 (Dimension-52 rigidity): a Lie algebra of
operators on a 26-dimensional space over an algebraically closed field of characteristic zero that
acts irreducibly, contains no nonzero scalar and has dimension 52 is of type `F₄`, and the space is
its minimal module.

`𝔣₄` is the Lie algebra `f4 k = (albertModel k).kerDefect` of the derivations of the Albert algebra
`H₃(𝕆)`, restricted to the 26-dimensional space `Std k` of the elements of trace zero. "Of type
`F₄`" is `IsTypeF4`: simple, with a base of the root system whose Cartan matrix is
`CartanMatrix.F₄`. The conclusion `𝔥 ≅ 𝔣₄`, `V ≅ V_{ω₄}` is a linear isomorphism `V → Std k` that
carries `𝔥` onto `f4 k`.

The paper uses the classification of simple Lie algebras and their small representations. The proof
here uses the root count of `RootCount.lean` in place of the first, and the weights of modules of
dimension at most 26 in place of the second.
-/
import F4Rigidity.F4Module
import F4Rigidity.Simple

namespace F4Rigidity

open Module LieAlgebra EiconalAlgebra EiconalAlgebra.MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A Lie algebra of operators on `V` acts irreducibly: `0` and `V` are the only invariant
subspaces. -/
def ActsIrr (h : LieSubalgebra k (Module.End k V)) : Prop :=
  ∀ U : Submodule k V, (∀ X ∈ h, ∀ u ∈ U, X u ∈ U) → U = ⊥ ∨ U = ⊤

lemma ActsIrr.irr {h : LieSubalgebra k (Module.End k V)} (hirr : ActsIrr h) : Irr h.incl :=
  fun U hU => hirr U fun X hX u hu => hU ⟨X, hX⟩ u hu

/-- An irreducible representation of dimension at least 2 is not zero. -/
lemma Irr.ne_zero {L : Type*} [LieRing L] [LieAlgebra k L] {ρ : L →ₗ⁅k⁆ Module.End k V}
    (hirr : Irr ρ) (h1 : 1 < finrank k V) : ρ ≠ 0 := by
  intro h
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rcases hirr (k ∙ v) fun x u _ => by rw [h]; exact Submodule.zero_mem _ with h2 | h2
  · exact hv (Submodule.span_singleton_eq_bot.1 h2)
  · have h3 := finrank_span_singleton (K := k) hv
    rw [h2, finrank_top] at h3
    omega

/-- A `B`-skew scalar operator is zero, for a form `B ≠ 0`. -/
lemma scalar_eq_zero [CharZero k] {B : LinearMap.BilinForm k V} (hB : B ≠ 0) {a : k}
    (h : ∀ x y, B ((a • (1 : Module.End k V)) x) y = -B x ((a • (1 : Module.End k V)) y)) :
    a = 0 := by
  by_contra ha
  refine hB (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
  have h1 := h x y
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul] at h1
  have h2 : 2 * a * B x y = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero ha)

variable (k) in
/-- The 26-dimensional space of the elements of trace zero in `H₃(𝕆)`. -/
abbrev Std : Type _ := k × k × Oct k × Oct k × Oct k

variable [CharZero k]

variable (k) in
/-- `𝔣₄`: the derivation algebra of the Albert algebra `H₃(𝕆)`, acting on the elements of trace
zero. It is the subalgebra of `End (Std k)` of the operators that are skew for the trace form and
kill the cubic tensor. -/
abbrev f4 : LieSubalgebra k (Module.End k (Std k)) := (albertModel k).kerDefect

lemma f4_irr : ActsIrr (f4 k) := albertModel_irreducible k

lemma albertModel_B_ne_zero : (albertModel k).B ≠ 0 := fun h => by
  have h1 := albertModel_nondegenerate k
  have h2 : ((1, 0, 0, 0, 0) : Std k) = 0 := h1.1 _ fun y => by rw [h]; rfl
  exact one_ne_zero (congrArg Prod.fst h2)

lemma f4_scalar {a : k} (h : a • (1 : Module.End k (Std k)) ∈ f4 k) : a = 0 :=
  scalar_eq_zero albertModel_B_ne_zero (mem_so.1 h.1)

variable [IsAlgClosed k] [FiniteDimensional k V]

/-- Lemma 11.1, the first conclusion: `𝔥` is simple of type `F₄`. -/
theorem isTypeF4_of_irr (hV : finrank k V = 26) (h : LieSubalgebra k (Module.End k V))
    (hirr : ActsIrr h) (hs : ∀ a : k, a • (1 : Module.End k V) ∈ h → a = 0)
    (hd : finrank k h = 52) : IsTypeF4 k h := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have := isKilling_of_irr h hirr hs
  have := isSimple_of_finrank h.incl Subtype.val_injective hirr.irr hV hd
  exact isTypeF4_of_finrank hd

/-- The derivation algebra of the Albert algebra `H₃(𝕆)` is simple of type `F₄`. -/
theorem isTypeF4_f4 : IsTypeF4 k (f4 k) :=
  isTypeF4_of_irr (finrank_albertModel k) _ f4_irr (fun _ => f4_scalar)
    finrank_albertModel_kerDefect

section Modules

variable {L : Type*} [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

/-- A Lie algebra of type `F₄` has dimension 52. -/
theorem IsTypeF4.finrank_eq (hL : IsTypeF4 k L) : finrank k L = 52 := by
  obtain ⟨φ⟩ := hL.nonempty_equiv isTypeF4_f4
  rw [φ.toLinearEquiv.finrank_eq]
  exact finrank_albertModel_kerDefect

variable {V' : Type*} [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']

omit [IsAlgClosed k] [CharZero k] [FiniteDimensional k V] [FiniteDimensional k L] in
lemma exists_apply_ne_zero {σ : L →ₗ⁅k⁆ Module.End k V} (hσ : σ ≠ 0) : ∃ x v, σ x v ≠ 0 := by
  by_contra! h
  exact hσ (LieHom.ext fun x => LinearMap.ext fun w => h x w)

/-- Two nonzero irreducible representations of dimension at most 26 of a Lie algebra of type `F₄`
are equivalent. -/
theorem IsTypeF4.exists_equiv (hL : IsTypeF4 k L) (ρ : L →ₗ⁅k⁆ Module.End k V)
    (ρ' : L →ₗ⁅k⁆ Module.End k V') (hirr : Irr ρ) (hirr' : Irr ρ') (h0 : ρ ≠ 0) (h0' : ρ' ≠ 0)
    (hV : finrank k V ≤ 26) (hV' : finrank k V' ≤ 26) :
    ∃ g : V ≃ₗ[k] V', ∀ x v, g (ρ x v) = ρ' x (g v) := by
  have hd := hL.finrank_eq
  obtain ⟨_, -⟩ := hL
  obtain ⟨x, hx⟩ := exists_isCartanSubalgebra_engel k L
  obtain ⟨X, hX⟩ := exists_coordinates hd (LieSubalgebra.engel k x)
  obtain ⟨s, hs⟩ := hX.exists_frame
  obtain ⟨y, v, hv⟩ := exists_apply_ne_zero h0
  obtain ⟨y', v', hv'⟩ := exists_apply_ne_zero h0'
  let _ : LieRingModule L V := LieRingModule.compLieHom V ρ
  let _ : LieModule k L V := LieModule.compLieHom V ρ
  let _ : LieRingModule L V' := LieRingModule.compLieHom V' ρ'
  let _ : LieModule k L V' := LieModule.compLieHom V' ρ'
  have : Nontrivial V := ⟨⟨_, _, hv⟩⟩
  have : Nontrivial V' := ⟨⟨_, _, hv'⟩⟩
  have : LieModule.IsIrreducible k L V := LieModule.IsIrreducible.mk fun N hN =>
    (LieSubmodule.toSubmodule_eq_top N).1 ((hirr N.toSubmodule fun x u hu =>
      N.lie_mem (x := x) hu).resolve_left fun h => hN ((LieSubmodule.toSubmodule_eq_bot N).1 h))
  have : LieModule.IsIrreducible k L V' := LieModule.IsIrreducible.mk fun N hN =>
    (LieSubmodule.toSubmodule_eq_top N).1 ((hirr' N.toSubmodule fun x u hu =>
      N.lie_mem (x := x) hu).resolve_left fun h => hN ((LieSubmodule.toSubmodule_eq_bot N).1 h))
  obtain ⟨g⟩ := nonempty_equiv_of_finrank_le hX hs hV ⟨y, v, hv⟩ hV' ⟨y', v', hv'⟩
  exact ⟨g.toLinearEquiv, fun x v => g.toLieModuleHom.map_lie x v⟩

variable (k L) in
/-- A Lie algebra of type `F₄` has a nonzero irreducible representation on the 26-dimensional space
`Std k`, by an isomorphism with `f4 k`. -/
theorem IsTypeF4.exists_rep (hL : IsTypeF4 k L) : ∃ ρ : L →ₗ⁅k⁆ Module.End k (Std k),
    Irr ρ ∧ ρ ≠ 0 ∧ ∀ X, X ∈ f4 k ↔ ∃ x, ρ x = X := by
  obtain ⟨φ⟩ := hL.nonempty_equiv isTypeF4_f4
  refine ⟨(f4 k).incl.comp φ.toLieHom, fun U hU => f4_irr U fun X hX u hu => ?_, fun h => ?_,
    fun X => ⟨fun hX => ⟨φ.symm ⟨X, hX⟩, ?_⟩, ?_⟩⟩
  · have h1 := hU (φ.symm ⟨X, hX⟩) u hu
    have h2 : ((f4 k).incl.comp φ.toLieHom) (φ.symm ⟨X, hX⟩) = X :=
      congrArg Subtype.val (φ.apply_symm_apply ⟨X, hX⟩)
    rwa [h2] at h1
  · have h1 : ∀ x : L, x = 0 := fun x => by
      have h2 : (φ x : Module.End k (Std k)) = 0 := LieHom.congr_fun h x
      have h3 : φ x = 0 := Subtype.ext h2
      exact φ.injective (h3.trans φ.toLieHom.map_zero.symm)
    have h2 := hL.finrank_eq
    have : Subsingleton L := ⟨fun x y => (h1 x).trans (h1 y).symm⟩
    rw [finrank_zero_of_subsingleton] at h2
    omega
  · exact congrArg Subtype.val (φ.apply_symm_apply ⟨X, hX⟩)
  · rintro ⟨x, rfl⟩
    exact (φ x).2

/-- The minimal module: a nonzero irreducible representation of dimension at most 26 of a Lie
algebra of type `F₄` has dimension 26. In particular there is none of dimension 13. -/
theorem IsTypeF4.finrank_module (hL : IsTypeF4 k L) (ρ : L →ₗ⁅k⁆ Module.End k V) (hirr : Irr ρ)
    (h0 : ρ ≠ 0) (hV : finrank k V ≤ 26) : finrank k V = 26 := by
  obtain ⟨ρ', h1, h2, -⟩ := hL.exists_rep
  obtain ⟨g, -⟩ := hL.exists_equiv ρ ρ' hirr h1 h0 h2 hV (finrank_albertModel k).le
  rw [g.finrank_eq, finrank_albertModel]

end Modules

/-- Lemma 11.1 (Dimension-52 rigidity). Let `k` be algebraically closed of characteristic zero, let
`V` have dimension 26, and let `𝔥` be a Lie subalgebra of `𝔤𝔩(V)` that acts irreducibly, contains no
nonzero scalar and has dimension 52. Then `𝔥` is of type `F₄`, it is isomorphic to `f4 k`, and `V`
is the 26-dimensional module: there is a linear isomorphism of `V` with the elements of trace zero
of the Albert algebra `H₃(𝕆)` that carries `𝔥` onto the derivation algebra. -/
theorem rigidity (hV : finrank k V = 26) (h : LieSubalgebra k (Module.End k V))
    (hirr : ActsIrr h) (hs : ∀ a : k, a • (1 : Module.End k V) ∈ h → a = 0)
    (hd : finrank k h = 52) :
    IsTypeF4 k h ∧ Nonempty (h ≃ₗ⁅k⁆ f4 k) ∧
      ∃ g : V ≃ₗ[k] Std k, ∀ X : Module.End k V, X ∈ h ↔ g.conj X ∈ f4 k := by
  have hF := isTypeF4_of_irr hV h hirr hs hd
  refine ⟨hF, hF.nonempty_equiv isTypeF4_f4, ?_⟩
  obtain ⟨ρ, h1, h2, h3⟩ := hF.exists_rep
  have h0 := hirr.irr.ne_zero (by omega)
  obtain ⟨g, hg⟩ := hF.exists_equiv h.incl ρ hirr.irr h1 h0 h2 hV.le (finrank_albertModel k).le
  have hg' : ∀ x : h, g.conj (x : Module.End k V) = ρ x := fun x => LinearMap.ext fun v => by
    rw [LinearEquiv.conj_apply_apply]
    exact (hg x (g.symm v)).trans (by rw [LinearEquiv.apply_symm_apply])
  refine ⟨g, fun X => ⟨fun hX => (h3 _).2 ⟨⟨X, hX⟩, (hg' ⟨X, hX⟩).symm⟩, fun hX => ?_⟩⟩
  obtain ⟨x, hx⟩ := (h3 _).1 hX
  rw [← hg', g.conj.injective.eq_iff] at hx
  rw [← hx]
  exact x.2

end F4Rigidity
