/-
"Eiconal Algebras in Dimension Twenty-Six", Theorem 12.1 (Bare cubic on a 26-space).

A cubic form `C` is given by its symmetric trilinear form `F`, as `C(x) = ⅓ F(x,x,x)`; then
`dC_x(y) = F(x,x,y)`. The stabilizer `𝔥_C` is the Lie algebra of all operators `X` with `X · C = 0`,
that is `F(Xx, x, x) = 0` for all `x`, or `F(Xx,y,z) + F(x,Xy,z) + F(x,y,Xz) = 0` for all `x`, `y`,
`z`. Lemma 11.1 applies to it, because a scalar `a` acts on `F` by `3a`. The normalization by a cube
root is `EiconalAlgebra.bareCubic`.
-/
import EiconalAlgebra.Dichotomy
import F4Rigidity.FiftyTwo

namespace F4Rigidity

open Module LieAlgebra EiconalAlgebra EiconalAlgebra.MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The infinitesimal stabilizer `𝔥_C` of the cubic form `C(x) = ⅓ F(x,x,x)` in `𝔤𝔩(V)`, for a
trilinear form `F`. See `mem_cubicStab_iff` for the description by `C` alone. -/
def cubicStab (F : V →ₗ[k] V →ₗ[k] V →ₗ[k] k) : LieSubalgebra k (Module.End k V) where
  carrier := {X | ∀ x y z, F (X x) y z + F x (X y) z + F x y (X z) = 0}
  add_mem' {X Y} hX hY x y z := by
    have h1 := hX x y z
    have h2 := hY x y z
    simp only [LinearMap.add_apply, map_add]
    linear_combination h1 + h2
  zero_mem' x y z := by simp
  smul_mem' a X hX x y z := by
    have h1 := hX x y z
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    linear_combination a * h1
  lie_mem' {X Y} hX hY x y z := by
    have h1 := hX (Y x) y z
    have h2 := hX x (Y y) z
    have h3 := hX x y (Y z)
    have h4 := hY (X x) y z
    have h5 := hY x (X y) z
    have h6 := hY x y (X z)
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      map_sub]
    linear_combination h1 + h2 + h3 - h4 - h5 - h6

variable [CharZero k]

/-- `X` is in the stabilizer if and only if the derivative of `C` along `X` is zero:
`dC_x(X x) = F(x, x, X x) = 0` for all `x`. -/
theorem mem_cubicStab_iff {F : V →ₗ[k] V →ₗ[k] V →ₗ[k] k} (h12 : ∀ x y z, F x y z = F y x z)
    (h23 : ∀ x y z, F x y z = F x z y) (X : Module.End k V) :
    X ∈ cubicStab F ↔ ∀ x, F x x (X x) = 0 := by
  constructor
  · intro h x
    have h1 := h x x x
    rw [h12 (X x) x x, h23 x (X x) x] at h1
    have h2 : (3 : k) * F x x (X x) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  · intro h x y z
    have e : ∀ x y z, F (X x) y z = F y z (X x) := fun x y z => by rw [h12, h23]
    have e' : ∀ x y z, F x (X y) z = F x z (X y) := fun x y z => h23 _ _ _
    rw [e, e']
    have h1 := h (x + y + z)
    have h2 := h (x + y)
    have h3 := h (y + z)
    have h4 := h (x + z)
    have h5 := h x
    have h6 := h y
    have h7 := h z
    simp only [map_add, LinearMap.add_apply] at h1 h2 h3 h4
    have s1 := h12 y x
    have s2 := h12 z x
    have s3 := h12 z y
    simp only [s1, s2, s3] at h1 h2 h3 h4
    have key : (2 : k) * (F y z (X x) + F x z (X y) + F x y (X z)) = 0 := by
      linear_combination h1 - h2 - h3 - h4 + h5 + h6 + h7
    exact (mul_eq_zero.1 key).resolve_left two_ne_zero

variable [FiniteDimensional k V]

/-- The construction of Theorem 12.1 from a form `B₀` and a cubic form `C` with the product `⋆₀`
(the metric algebra `A`): there is `r₀ ≠ 0` with `x ⋆₀ (x ⋆₀ x) = r₀ B₀(x,x) x`; there are `λ` with
`λ³ = 6 r₀`; for each of them `(V, λ B₀, λ⁻¹ ⋆₀)`, which is `EiconalAlgebra.bareCubic`, is a
nondegenerate eiconal algebra with the same cubic form `C`, and its unitization is an Albert
algebra; and for two of them, with `μ = λ'/λ`, `μ³ = 1` and `ae + x ↦ ae + μ x` is an isomorphism.
The norm (44) is in `EiconalAlgebra.bareCubic_spec`. -/
def BareConstructsAlbert (A : MetricAlgebra k V) : Prop :=
  ∃ (r₀ : k) (hr : ∀ x, A.mul x (A.mul x x) = (r₀ * A.B x x) • x) (h0 : r₀ ≠ 0),
    (∃ l : k, l ^ 3 = 6 * r₀) ∧
    (∀ (l : k) (hl : l ^ 3 = 6 * r₀), (bareCubic A hr h0 hl).B.Nondegenerate ∧
      (∀ x, (bareCubic A hr h0 hl).C x = A.C x) ∧ IsAlbert k (bareCubic A hr h0 hl).J) ∧
    ∀ (l l' : k) (hl : l ^ 3 = 6 * r₀) (hl' : l' ^ 3 = 6 * r₀), (l' / l) ^ 3 = 1 ∧
      ∃ φ : JordanEquiv k (bareCubic A hr h0 hl).J (bareCubic A hr h0 hl').J,
        ∀ z, φ.toLinearEquiv z = ⟨z.re, (l' / l) • z.im⟩

/-- Theorem 12.1 (Bare cubic on a 26-space). Let `k` be algebraically closed of characteristic zero,
let `V` have dimension 26, and let `C(x) = ⅓ F(x,x,x)` be a nonzero cubic form whose stabilizer
`𝔥_C` in `𝔤𝔩(V)` has dimension 52 and acts irreducibly on `V`. Then `𝔥_C` is of type `F₄` and `V` is
its 26-dimensional module; `(Sym² V*)^{𝔥_C}` is a line, and every nonzero `B₀` in it is
nondegenerate; and for every such `B₀` the product defined by `B₀(x ⋆₀ y, z) = F(x,y,z)` constructs,
for each cube root `λ` of `6 r₀`, an Albert algebra with the cubic form `C`; its isomorphism class
does not depend on `λ`. That it does not depend on `B₀` either is `bare_cubic_unique`. -/
theorem bare_cubic [IsAlgClosed k] (hV : finrank k V = 26) (F : V →ₗ[k] V →ₗ[k] V →ₗ[k] k)
    (h12 : ∀ x y z, F x y z = F y x z) (h23 : ∀ x y z, F x y z = F x z y) (hF : F ≠ 0)
    (hd : finrank k (cubicStab F) = 52) (hirr : ActsIrr (cubicStab F)) :
    (IsTypeF4 k (cubicStab F) ∧ Nonempty (cubicStab F ≃ₗ⁅k⁆ f4 k) ∧
      ∃ g : V ≃ₗ[k] Std k, ∀ X : Module.End k V, X ∈ cubicStab F ↔ g.conj X ∈ f4 k) ∧
    finrank k (invForms2 (cubicStab F)) = 1 ∧
    ∀ B₀ (h2 : B₀ ∈ invForms2 (cubicStab F)), B₀ ≠ 0 → ∃ hB : B₀.Nondegenerate,
      BareConstructsAlbert (MetricAlgebra.ofCubic B₀ hB h2.1 F h12 h23) := by
  have hs : ∀ a : k, a • (1 : Module.End k V) ∈ cubicStab F → a = 0 := fun a ha => by
    by_contra h0
    refine hF (LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_)
    have h1 := ha x y z
    simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul] at h1
    have h2 : 3 * a * F x y z = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero (by norm_num) h0)
  have h1 := rigidity hV _ hirr hs hd
  obtain ⟨g, hg⟩ := h1.2.2
  refine ⟨h1, finrank_invForms2 hg, fun B₀ h2 h20 => ?_⟩
  have hB : B₀.Nondegenerate :=
    nondegenerate_of_irreducible h2.1 h20 (cubicStab F : Set (Module.End k V)) h2.2
      fun U hU => hirr U hU
  refine ⟨hB, ?_⟩
  set A := MetricAlgebra.ofCubic B₀ hB h2.1 F h12 h23 with hA
  have hc : ∀ x y z, A.c x y z = F x y z := ofCubic_c B₀ hB h2.1 F h12 h23
  have h4 : A.cTri = F :=
    LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => hc x y z
  have hker : ∀ X, X ∈ LinearMap.ker A.Dc ↔ X ∈ cubicStab F := fun X => by
    rw [LinearMap.mem_ker]
    constructor
    · intro h x y z
      rw [← hc, ← hc, ← hc, ← Dc_apply, h]
      rfl
    · intro h
      refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
      rw [Dc_apply, hc, hc, hc]
      exact h x y z
  obtain ⟨r₀, h0, hr⟩ := exists_ratio hg A h2 h20
    (by rw [h4]; exact ⟨h12, h23, fun X hX => hX⟩) (by rw [h4]; exact hF)
  refine ⟨r₀, hr, h0, bareCubic_root r₀, fun l hl => ?_, fun l l' hl hl' =>
    bareCubic_independent A hr h0 hl hl'⟩
  have h5 := bareCubic_isAlbert A hr h0 hl h20 hV (fun X hX => h2.2 X ((hker X).1 hX))
    fun U hU => hirr U fun X hX => hU X ((hker X).2 hX)
  exact ⟨h5.1, (bareCubic_spec A hr h0 hl).2.2.1, h5.2⟩

/-- Theorem 12.1, the sentence "`C` determines an Albert algebra up to isomorphism": under the
hypotheses of `bare_cubic`, all nondegenerate eiconal algebras on `V` with the cubic tensor `F` have
isomorphic unitizations. This includes the choice of `B₀` on its line. -/
theorem bare_cubic_unique [IsAlgClosed k] (hV : finrank k V = 26)
    (F : V →ₗ[k] V →ₗ[k] V →ₗ[k] k) (h12 : ∀ x y z, F x y z = F y x z)
    (h23 : ∀ x y z, F x y z = F x z y) (hF : F ≠ 0) (hd : finrank k (cubicStab F) = 52)
    (hirr : ActsIrr (cubicStab F)) (E E' : EiconalAlgebra k V) (hB : E.B.Nondegenerate)
    (hB' : E'.B.Nondegenerate) (hE : ∀ x y z, E.c x y z = F x y z)
    (hE' : ∀ x y z, E'.c x y z = F x y z) : Nonempty (JordanEquiv k E.J E'.J) := by
  obtain ⟨-, h1, -⟩ := bare_cubic hV F h12 h23 hF hd hirr
  have hne : ∀ E : EiconalAlgebra k V, E.B.Nondegenerate → E.B ≠ 0 := fun E hB h => by
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact hx (hB.1 x fun y => by rw [h]; rfl)
  have key : ∀ E : EiconalAlgebra k V, E.B.Nondegenerate → (∀ x y z, E.c x y z = F x y z) →
      E.B ∈ invForms2 (cubicStab F) := fun E hB hE => by
    have h2 : E.kerDefect ≤ cubicStab F := fun X hX x y z => by
      rw [← hE, ← hE, ← hE, ← Dc_apply, hX.2]
      rfl
    have h3 : finrank k E.kerDefect ≤ 52 := hd ▸ Submodule.finrank_mono h2
    have h4 : finrank k E.kerDefect = 52 :=
      (central_constructor hB hV).2.2.resolve_right (by omega)
    have h5 : E.kerDefect.toSubmodule = (cubicStab F).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq h2 (h4.trans hd.symm)
    refine ⟨E.symm, fun X hX x y => ?_⟩
    have h6 : X ∈ E.kerDefect.toSubmodule := h5 ▸ hX
    rw [mem_so.1 h6.1 x y, neg_add_cancel]
  obtain ⟨m, hm⟩ : ∃ m : k, E'.B = m • E.B := by
    obtain ⟨m, hm⟩ := (finrank_eq_one_iff_of_nonzero' (⟨E.B, key E hB hE⟩ :
      invForms2 (cubicStab F)) fun h => hne E hB (congrArg Subtype.val h)).1 h1
      ⟨E'.B, key E' hB' hE'⟩
    exact ⟨m, (congrArg Subtype.val hm).symm⟩
  have hBm : ∀ x y, E'.B x y = m * E.B x y := fun x y => by rw [hm]; rfl
  have hm0 : m ≠ 0 := fun h => hne E' hB' (by rw [hm, h, zero_smul])
  have hmul : ∀ x y, m • E'.mul x y = E.mul x y := fun x y => eq_of_form hB fun z => by
    have h2 : E'.B (E'.mul x y) z = E.B (E.mul x y) z := (hE' x y z).trans (hE x y z).symm
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hBm, h2]
  obtain ⟨x, hx⟩ : ∃ x, E.B x x ≠ 0 := by
    by_contra! h
    refine hne E hB (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
    have h2 := h (x + y)
    simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at h2
    rw [E.symm y x] at h2
    have h3 : (2 : k) * E.B x y = 0 := by linear_combination h2
    exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
  have hx0 : x ≠ 0 := fun h => hx (by rw [h, map_zero])
  have hm3 : m ^ 3 = 1 := by
    have h2 := E.eiconal x
    rw [← hmul x (E.mul x x), ← hmul x x, map_smul, smul_smul, E'.eiconal, hBm, smul_smul] at h2
    have h3 := smul_left_injective k hx0 h2
    have h6 := six_ne (k := k)
    have h4 : (m ^ 3 - 1) * (6⁻¹ * E.B x x) = 0 := by linear_combination h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (mul_ne_zero (inv_ne_zero h6) hx))
  exact ⟨scaleEquiv E E' m hm0
    (fun x y => by rw [hBm]; linear_combination E.B x y * hm3) hmul⟩

end F4Rigidity
