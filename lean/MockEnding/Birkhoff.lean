/-
"The Mock Ending Completed", Section 12: Theorem 12.1 (Theorem H, Birkhoff completion).

The first part, the unique factorization `φ = φ₋⁻¹ ⋆ φ₊` and its recursion, is proved in the library
`CompletionMachine`. New here is the second part: if `G` acts on `A` from the right by algebra
automorphisms that commute with `R`, then `φ₊` is invariant exactly when the multiplicative defects
`χ_g = φ^g ⋆ φ⁻¹` take values in `R(A)` on `ker ε`. The proof is that of the paper. The characters
that send `ker ε` into a subspace of `A` that is closed under multiplication form a group, and `G`
acts on the characters by automorphisms that preserve the two groups `G₋` and `G₊`.

Everything holds over a commutative ring `K`.
-/
import CompletionMachine.Birkhoff
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

namespace MockEnding

open CompletionMachine MulOpposite TensorProduct Coalgebra WithConv

variable {K H A : Type*} [CommRing K] [CommRing H] [HopfAlgebra K H] [CommRing A] [Algebra K A]

/-! ### The first part -/

/-- **Theorem 12.1** (Theorem H, Birkhoff completion), first part. Let `H` be a connected graded
commutative Hopf algebra and `(A, R)` a commutative unital Rota-Baxter algebra of weight `-1`, that
is `R(a)R(b) + R(ab) = R(aR(b)) + R(R(a)b)`, with `R` idempotent. Every character `φ : H → A` has
exactly one factorization `φ = φ₋⁻¹ ⋆ φ₊` into characters with `φ₋(ker ε) ⊆ R(A)` and
`φ₊(ker ε) ⊆ ker R`. For `X ∈ ker ε` with `Δ(X) = X ⊗ 1 + 1 ⊗ X + ∑ X' ⊗ X''` it is given by
`φ₋(X) = -R(φ(X) + ∑ φ₋(X')φ(X''))` and `φ₊(X) = (1 - R)(φ(X) + ∑ φ₋(X')φ(X''))`. -/
theorem birkhoff_completion {𝒜 : ℕ → Submodule K H} [GradedAlgebra 𝒜]
    (h𝒜 : IsConnectedGraded 𝒜) {R : A →ₗ[K] A} (hR : IsRotaBaxterProj R) (φ : H →ₐ[K] A) :
    (∃! p : (H →ₐ[K] A) × (H →ₐ[K] A), IsBirkhoff R φ p) ∧
      ∀ p : (H →ₐ[K] A) × (H →ₐ[K] A), IsBirkhoff R φ p →
        ∀ (r : ℕ) (X : H) (X' X'' : Fin r → H), counit (R := K) X = 0 →
          comul (R := K) X = X ⊗ₜ[K] 1 + 1 ⊗ₜ[K] X + ∑ i, X' i ⊗ₜ[K] X'' i →
          p.1 X = -R (φ X + ∑ i, p.1 (X' i) * φ (X'' i)) ∧
            p.2 X = (φ X + ∑ i, p.1 (X' i) * φ (X'' i)) - R (φ X + ∑ i, p.1 (X' i) * φ (X'' i)) :=
  ⟨birkhoff_factorization h𝒜 hR φ, fun _ hp _ _ _ _ hX hΔ => birkhoff_recursion hR hp hX hΔ⟩

/-! ### The groups `G₋` and `G₊` -/

/-- The characters `H → A` with the convolution product form a group; the inverse of `χ` is `χ ∘ S`
with the antipode `S`. The library Mathlib has this group only if `A` is a bialgebra. -/
@[instance_reducible]
noncomputable def charGroup (K H A : Type*) [CommRing K] [CommRing H] [HopfAlgebra K H]
    [CommRing A] [Algebra K A] : Group (WithConv (H →ₐ[K] A)) where
  inv χ := toConv (charInv χ.ofConv)
  inv_mul_cancel χ := (charInv_mul χ.ofConv).1

attribute [local instance] charGroup

/-- The condition `χ(ker ε) ⊆ P` on a character `χ`. For `P = R(A)` it defines the group `G₋` of the
paper, for `P = ker R` the group `G₊`. -/
def SendsInto (P : Submodule K A) (χ : H →ₐ[K] A) : Prop :=
  ∀ x, counit (R := K) x = 0 → χ x ∈ P

section Groups

variable {P : Submodule K A} (hP : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) {χ ψ : H →ₐ[K] A}

/-- The convolution of two linear maps with values in `P` has values in `P`. -/
lemma conv_mem {f g : H →ₗ[K] A} (hP : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) (hf : ∀ x, f x ∈ P)
    (hg : ∀ x, g x ∈ P) (x : H) : conv f g x ∈ P := by
  rw [conv_apply]
  induction comul (R := K) x using TensorProduct.inductionOn with
  | tmul a b => rw [mul'_map_tmul]; exact hP _ (hf a) _ (hg b)
  | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht

lemma SendsInto.sub_unit (h : SendsInto P χ) (x : H) :
    (χ.toLinearMap - convUnit K H A) x ∈ P := by
  have h1 : (χ.toLinearMap - convUnit K H A) x = χ (x - algebraMap K H (counit x)) := by
    rw [LinearMap.sub_apply, convUnit_apply, map_sub, AlgHom.commutes, AlgHom.toLinearMap_apply]
  rw [h1]
  refine h _ ?_
  rw [map_sub, Bialgebra.counit_algebraMap, sub_self]

include hP in
/-- `χ ⋆ ψ` sends `ker ε` into `P` if `χ` and `ψ` do. -/
theorem SendsInto.mul (hχ : SendsInto P χ) (hψ : SendsInto P ψ) :
    SendsInto P (toConv χ * toConv ψ).ofConv := by
  intro x hx
  set e := convUnit K H A with he
  have h1 : (toConv χ * toConv ψ).ofConv x = conv χ.toLinearMap ψ.toLinearMap x := by
    rw [conv_toLinearMap]; rfl
  have h2 : conv χ.toLinearMap ψ.toLinearMap =
      conv (χ.toLinearMap - e) (ψ.toLinearMap - e) + (χ.toLinearMap - e) + (ψ.toLinearMap - e) +
        e := by
    have h3 : (toConv χ.toLinearMap * toConv ψ.toLinearMap : WithConv (H →ₗ[K] A)) =
        (toConv χ.toLinearMap - 1) * (toConv ψ.toLinearMap - 1) + (toConv χ.toLinearMap - 1) +
          (toConv ψ.toLinearMap - 1) + 1 := by noncomm_ring
    exact congrArg WithConv.ofConv h3
  have h4 : e x = 0 := by rw [he, convUnit_apply, hx, map_zero]
  rw [h1, h2, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, h4, add_zero]
  exact add_mem (add_mem (conv_mem hP hχ.sub_unit hψ.sub_unit x) (hχ.sub_unit x)) (hψ.sub_unit x)

/-- `χ⁻¹` sends `ker ε` into `P` if `χ` does. -/
theorem SendsInto.inv (hχ : SendsInto P χ) : SendsInto P (charInv χ) := fun x hx =>
  hχ _ ((HopfAlgebra.counit_antipode x).trans hx)

lemma toConv_charInv (χ : H →ₐ[K] A) : toConv (charInv χ) = (toConv χ)⁻¹ := rfl

end Groups

/-- `G₋ ∩ G₊ = {ε}`: a character that sends `ker ε` both into `R(A)` and into `ker R` is the unit
`η ∘ ε` of the convolution product. -/
theorem sendsInto_inter {R : A →ₗ[K] A} (hR : IsRotaBaxterProj R) {χ : H →ₐ[K] A}
    (h1 : SendsInto (LinearMap.range R) χ) (h2 : SendsInto (LinearMap.ker R) χ) :
    toConv χ = 1 := by
  refine WithConv.ext (AlgHom.ext fun x => ?_)
  have h3 := hR.eq_zero (h1.sub_unit x) (h2.sub_unit x)
  rw [LinearMap.sub_apply, sub_eq_zero] at h3
  exact h3

/-! ### The action of `G` on the characters -/

section Action

variable {G : Type*} [Group G] [MulSemiringAction Gᵐᵒᵖ A] [SMulCommClass Gᵐᵒᵖ K A]

/-- `φ^g(X) = φ(X)|g`, where `a|g = op g • a` is the right action of `G` on `A` by algebra
automorphisms. -/
def twist (g : G) (φ : H →ₐ[K] A) : H →ₐ[K] A :=
  (MulSemiringAction.toAlgHom K A (op g)).comp φ

@[simp]
lemma twist_apply (g : G) (φ : H →ₐ[K] A) (x : H) : twist g φ x = op g • φ x := rfl

/-- `(φ ⋆ ψ)^g = φ^g ⋆ ψ^g`. -/
theorem twist_mul (g : G) (φ ψ : H →ₐ[K] A) :
    twist g (toConv φ * toConv ψ).ofConv = (toConv (twist g φ) * toConv (twist g ψ)).ofConv :=
  AlgHom.comp_convMul_distrib _ _ _

lemma twist_charInv (g : G) (φ : H →ₐ[K] A) : twist g (charInv φ) = charInv (twist g φ) := rfl

/-- The multiplicative defect `χ_g = φ^g ⋆ φ⁻¹` of a character. -/
noncomputable def mulDefect (φ : H →ₐ[K] A) (g : G) : H →ₐ[K] A :=
  (toConv (twist g φ) * toConv (charInv φ)).ofConv

/-- Each `g` preserves `G₋` and `G₊`. -/
lemma SendsInto.twist {P : Submodule K A} (g : G) (hP : ∀ a ∈ P, op g • a ∈ P) {χ : H →ₐ[K] A}
    (h : SendsInto P χ) : SendsInto P (MockEnding.twist g χ) := fun x hx => hP _ (h x hx)

/-- **Theorem 12.1** (Theorem H, Birkhoff completion), second part. Let `G` act on `A` from the
right by algebra automorphisms that commute with `R`, and let `φ = φ₋⁻¹ ⋆ φ₊` be the factorization
of the first part. Then `φ₊` is `G`-invariant if and only if the multiplicative defects
`χ_g = φ^g ⋆ φ⁻¹` take values in `R(A)` on `ker ε`. -/
theorem birkhoff_invariant_iff {𝒜 : ℕ → Submodule K H} [GradedAlgebra 𝒜]
    (h𝒜 : IsConnectedGraded 𝒜) {R : A →ₗ[K] A} (hR : IsRotaBaxterProj R)
    (hcomm : ∀ (g : G) (a : A), R (op g • a) = op g • R a) {φ : H →ₐ[K] A}
    {p : (H →ₐ[K] A) × (H →ₐ[K] A)} (hp : IsBirkhoff R φ p) :
    (∀ g : G, twist g p.2 = p.2) ↔
      ∀ (g : G) (x : H), counit (R := K) x = 0 → mulDefect φ g x ∈ LinearMap.range R := by
  have hr : ∀ g : G, ∀ a ∈ LinearMap.range R, op g • a ∈ LinearMap.range R := by
    rintro g _ ⟨b, rfl⟩
    exact ⟨op g • b, hcomm g b⟩
  have hk : ∀ g : G, ∀ a ∈ LinearMap.ker R, op g • a ∈ LinearMap.ker R := by
    intro g a ha
    rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.1 ha, smul_zero]
  have hmul : ∀ a ∈ LinearMap.range R, ∀ b ∈ LinearMap.range R, a * b ∈ LinearMap.range R :=
    fun a ha b hb => hR.mul_mem_range ha hb
  have hφ : toConv φ = (toConv p.1)⁻¹ * toConv p.2 := by rw [hp.factor, toConv_charInv]
  -- the factorization of `φ^g` that comes from that of `φ`
  have hg : ∀ g : G, toConv (twist g φ) = (toConv (twist g p.1))⁻¹ * toConv (twist g p.2) := by
    intro g
    have h1 : φ = (toConv (charInv p.1) * toConv p.2).ofConv := congrArg WithConv.ofConv hp.factor
    conv_lhs => rw [h1, twist_mul, twist_charInv]
    rw [← toConv_charInv]
  have hχ : ∀ g : G, toConv (mulDefect φ g) = toConv (twist g φ) * (toConv φ)⁻¹ := fun g => by
    rw [← toConv_charInv]; rfl
  constructor
  · intro h g
    have h1 : mulDefect φ g = (toConv (charInv (twist g p.1)) * toConv p.1).ofConv := by
      refine toConv_injective ((hχ g).trans ?_)
      rw [hg, h g, hφ, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← toConv_charInv]
    rw [h1]
    exact (SendsInto.twist g (hr g) hp.minus_mem).inv.mul hmul hp.minus_mem
  · intro h g
    have h1 : IsBirkhoff R (twist g φ)
        ((toConv p.1 * toConv (charInv (mulDefect φ g))).ofConv, p.2) := by
      refine ⟨?_, SendsInto.mul hmul hp.minus_mem (SendsInto.inv (h g)), hp.plus_mem⟩
      have h2 : toConv (charInv (toConv p.1 * toConv (charInv (mulDefect φ g))).ofConv) =
          (toConv p.1 * (toConv (twist g φ) * (toConv φ)⁻¹)⁻¹)⁻¹ := by rw [← hχ]; rfl
      rw [h2, hφ]
      group
    have h2 : IsBirkhoff R (twist g φ) (twist g p.1, twist g p.2) :=
      ⟨by rw [hg, toConv_charInv], SendsInto.twist g (hr g) hp.minus_mem,
        SendsInto.twist g (hk g) hp.plus_mem⟩
    exact congrArg Prod.snd ((birkhoff_factorization h𝒜 hR (twist g φ)).unique h2 h1)

/-- The sentence after **Theorem 12.1**: if the multiplicative defects take values in `R(A)` on
`ker ε`, then every value `φ₊(X)`, the Birkhoff completion of `φ(X)`, is an invariant element of
`A`. -/
theorem birkhoffPlus_invariant {𝒜 : ℕ → Submodule K H} [GradedAlgebra 𝒜]
    (h𝒜 : IsConnectedGraded 𝒜) {R : A →ₗ[K] A} (hR : IsRotaBaxterProj R)
    (hcomm : ∀ (g : G) (a : A), R (op g • a) = op g • R a) {φ : H →ₐ[K] A}
    (h : ∀ (g : G) (x : H), counit (R := K) x = 0 → mulDefect φ g x ∈ LinearMap.range R) (g : G)
    (X : H) : op g • birkhoffPlus h𝒜 hR φ X = birkhoffPlus h𝒜 hR φ X :=
  DFunLike.congr_fun ((birkhoff_invariant_iff h𝒜 hR hcomm (birkhoff_exists h𝒜 hR φ)).2 h g) X

end Action

end MockEnding
