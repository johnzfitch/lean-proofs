/-
"The Scalar Residue Completion Theorem", Section 1: the kernel `V` of a normalized linear form `τ`
on an algebra, the scalar residue `B(x, y) = τ(x ∘ y)`, and the smallest subspace that contains
`V` and all products of elements of `V`.

The proofs of the section never use that the marked vector `1` is a unit. They are given here for a
bilinear product `μ` on a vector space over any field and a vector `e` with `τ e = 1`. The unital
algebras of the paper are the case `μ = LinearMap.mul 𝕜 A`, `e = 1`; their statements follow at the
end of the file, with the product written `x * y`. The Virasoro algebra in `Virasoro.lean` is the
case where `μ` is the bracket and `e` the central element.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module

namespace ScalarResidue

open Submodule

variable {𝕜 A : Type*} [Field 𝕜] [AddCommGroup A] [Module 𝕜 A]

/-! ### Definitions -/

/-- **Definition 1.1**: the visible sector `V = ker τ` of a linear form `τ`. -/
def visible (τ : A →ₗ[𝕜] 𝕜) : Submodule 𝕜 A := LinearMap.ker τ

/-- **Definition 1.2**: the scalar residue `B(x, y) = τ(x ∘ y)` of the product `x ∘ y = μ x y`. The
paper uses it for `x, y ∈ V`. -/
def residue (μ : A →ₗ[𝕜] A →ₗ[𝕜] A) (τ : A →ₗ[𝕜] 𝕜) (x y : A) : 𝕜 := τ (μ x y)

/-- **Definition 1.2**: the projected product `x ∗ y = x ∘ y - B(x, y) e`. In a unital algebra
`e = 1`. The paper uses it for `x, y ∈ V`. -/
def vprod (μ : A →ₗ[𝕜] A →ₗ[𝕜] A) (τ : A →ₗ[𝕜] 𝕜) (e x y : A) : A := μ x y - residue μ τ x y • e

/-- The subspace `W` is closed under the product `μ`. -/
def ClosedUnder (μ : A →ₗ[𝕜] A →ₗ[𝕜] A) (W : Submodule 𝕜 A) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, μ x y ∈ W

variable {μ : A →ₗ[𝕜] A →ₗ[𝕜] A} {τ : A →ₗ[𝕜] 𝕜} {e : A}

lemma mem_visible {x : A} : x ∈ visible τ ↔ τ x = 0 := LinearMap.mem_ker

/-! ### The statements for a bilinear product and a marked vector -/

/-- Every vector `u` with `τ u ≠ 0` spans a complement of `V`. -/
theorem any_line {u : A} (hu : τ u ≠ 0) : IsCompl (visible τ) (𝕜 ∙ u) := by
  refine ⟨disjoint_def.2 fun x hx hx' => ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx'
    rw [mem_visible, map_smul, smul_eq_mul, mul_eq_zero] at hx
    rw [hx.resolve_right hu, zero_smul]
  · refine mem_sup.2 ⟨x - (τ x / τ u) • u, ?_, (τ x / τ u) • u,
      smul_mem _ _ (mem_span_singleton_self u), sub_add_cancel _ _⟩
    rw [mem_visible, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu, sub_self]

/-- **Lemma 1.1** for a marked vector `e` with `τ e = 1`: `A = V ⊕ 𝕜 e`, and
`a = (a - τ(a) e) + τ(a) e` is the decomposition of `a`. -/
theorem splitting (he : τ e = 1) : IsCompl (visible τ) (𝕜 ∙ e) ∧
    ∀ a : A, a - τ a • e ∈ visible τ ∧ a = (a - τ a • e) + τ a • e := by
  refine ⟨any_line (by rw [he]; exact one_ne_zero), fun a => ⟨?_, (sub_add_cancel _ _).symm⟩⟩
  rw [mem_visible, map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self]

/-- **Lemma 1.2** for a marked vector: `x ∗ y ∈ V` and `x ∘ y = x ∗ y + B(x, y) e`; and these are
the only `v ∈ V` and `s ∈ 𝕜` with `x ∘ y = v + s e`. The hypotheses `x, y ∈ V` of the paper are
not needed. -/
theorem residue_projection (he : τ e = 1) (x y : A) :
    vprod μ τ e x y ∈ visible τ ∧ μ x y = vprod μ τ e x y + residue μ τ x y • e ∧
      ∀ v ∈ visible τ, ∀ s : 𝕜, μ x y = v + s • e → v = vprod μ τ e x y ∧ s = residue μ τ x y := by
  refine ⟨((splitting he).2 _).1, ((splitting he).2 _).2, fun v hv s h => ?_⟩
  have hs : s = residue μ τ x y := by
    rw [residue, h, map_add, mem_visible.1 hv, map_smul, he, smul_eq_mul, mul_one, zero_add]
  exact ⟨by rw [vprod, ← hs, h, add_sub_cancel_right], hs⟩

/-- **Lemma 1.3** for a bilinear product: `V` is closed under the product if and only if `B`
vanishes on `V`. -/
theorem closed_iff : ClosedUnder μ (visible τ) ↔
    ∀ x ∈ visible τ, ∀ y ∈ visible τ, residue μ τ x y = 0 := Iff.rfl

/-- If `B` is not zero on `V`, a subspace that contains `V` and all products of elements of `V` is
the whole space. This is the meaning of "minimal" in Proposition 1.4. -/
theorem eq_top_of_contains {x y : A} (he : τ e = 1) (hB : residue μ τ x y ≠ 0)
    {W : Submodule 𝕜 A} (hV : visible τ ≤ W) (hW : μ x y ∈ W) : W = ⊤ := by
  have h1 : residue μ τ x y • e ∈ W := by
    have h2 := W.sub_mem hW (hV (residue_projection (μ := μ) he x y).1)
    rwa [vprod, sub_sub_cancel] at h2
  have h3 : e ∈ W := (W.smul_mem_iff hB).1 h1
  rw [eq_top_iff, ← (splitting he).1.sup_eq_top]
  exact sup_le hV ((span_singleton_le_iff_mem e W).2 h3)

/-- **Proposition 1.4** for a bilinear product and a marked vector. If `B` is not zero on `V`, then
`V` is not closed, all products lie in `V ⊕ 𝕜 e`, and for `x₀, y₀ ∈ V` with `B(x₀, y₀) ≠ 0` the
product `x₀ ∘ y₀` is not in `V` and in no subspace `W` with `V ⊆ W ⊊ V ⊕ 𝕜 e`. -/
theorem minimal_completion (he : τ e = 1)
    (hB : ∃ x ∈ visible τ, ∃ y ∈ visible τ, residue μ τ x y ≠ 0) :
    ¬ ClosedUnder μ (visible τ) ∧
      (∀ x ∈ visible τ, ∀ y ∈ visible τ, μ x y ∈ visible τ ⊔ 𝕜 ∙ e) ∧
      ∀ x₀ ∈ visible τ, ∀ y₀ ∈ visible τ, residue μ τ x₀ y₀ ≠ 0 → μ x₀ y₀ ∉ visible τ ∧
        ∀ W : Submodule 𝕜 A, visible τ ≤ W → W < visible τ ⊔ 𝕜 ∙ e → μ x₀ y₀ ∉ W := by
  refine ⟨fun h => ?_, fun x _ y _ => ?_, fun x₀ _ y₀ _ h => ⟨h, fun W hV hW hxy => ?_⟩⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hB
    exact hxy (closed_iff.1 h x hx y hy)
  · rw [(splitting he).1.sup_eq_top]; exact mem_top
  · rw [(splitting he).1.sup_eq_top, eq_top_of_contains he h hV hxy] at hW
    exact lt_irrefl _ hW

/-- The least subspace that contains `V` and all products of elements of `V` is `V ⊕ 𝕜 e` when `B`
is not zero on `V`, and `V` when it is. -/
theorem least_completion (he : τ e = 1) :
    ((∃ x ∈ visible τ, ∃ y ∈ visible τ, residue μ τ x y ≠ 0) →
      IsLeast {W : Submodule 𝕜 A | visible τ ≤ W ∧ ∀ x ∈ visible τ, ∀ y ∈ visible τ, μ x y ∈ W}
        (visible τ ⊔ 𝕜 ∙ e)) ∧
    ((∀ x ∈ visible τ, ∀ y ∈ visible τ, residue μ τ x y = 0) →
      IsLeast {W : Submodule 𝕜 A | visible τ ≤ W ∧ ∀ x ∈ visible τ, ∀ y ∈ visible τ, μ x y ∈ W}
        (visible τ)) := by
  refine ⟨fun hB => ⟨⟨le_sup_left, (minimal_completion he hB).2.1⟩, fun W hW => ?_⟩,
    fun hB => ⟨⟨le_rfl, closed_iff.2 hB⟩, fun W hW => hW.1⟩⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hB
  rw [eq_top_of_contains he hxy hW.1 (hW.2 x hx y hy)]
  exact le_top

/-- Which lines can be added to `V`: if `B` is not zero on `V`, the sum `V + 𝕜 u` contains all
products of elements of `V` if and only if `τ u ≠ 0`. So one line has to be added, but the line
`𝕜 e` is one choice among the complements of `V`. -/
theorem line_iff (he : τ e = 1) (hB : ∃ x ∈ visible τ, ∃ y ∈ visible τ, residue μ τ x y ≠ 0)
    (u : A) : (∀ x ∈ visible τ, ∀ y ∈ visible τ, μ x y ∈ visible τ ⊔ 𝕜 ∙ u) ↔ τ u ≠ 0 := by
  constructor
  · intro h hu
    obtain ⟨x, hx, y, hy, hxy⟩ := hB
    have h1 := eq_top_of_contains he hxy le_sup_left (h x hx y hy)
    rw [sup_eq_left.2 ((span_singleton_le_iff_mem u _).2 (mem_visible.2 hu))] at h1
    have h2 : e ∈ visible τ := by rw [h1]; exact mem_top
    rw [mem_visible, he] at h2
    exact one_ne_zero h2
  · intro hu x _ y _
    rw [(any_line hu).sup_eq_top]; exact mem_top

/-! ### Unital algebras

`A` is an algebra with unit `1` over the field `𝕜`, not necessarily associative or commutative, and
`τ` is a linear form with `τ 1 = 1`. The paper takes `𝕜 = ℝ` or `𝕜 = ℂ`. -/

section Unital

variable {A : Type*} [NonAssocRing A] [Module 𝕜 A] {τ : A →ₗ[𝕜] 𝕜}

/-- **Lemma 1.1** (Linear splitting): `A = V ⊕ 𝕜1`, with `a = (a - τ(a) 1) + τ(a) 1`. -/
theorem linear_splitting (h1 : τ 1 = 1) : IsCompl (visible τ) (𝕜 ∙ (1 : A)) ∧
    ∀ a : A, a - τ a • (1 : A) ∈ visible τ ∧ a = (a - τ a • (1 : A)) + τ a • (1 : A) :=
  splitting h1

variable [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

lemma residue_mul (x y : A) : residue (LinearMap.mul 𝕜 A) τ x y = τ (x * y) := rfl

lemma vprod_mul (x y : A) :
    vprod (LinearMap.mul 𝕜 A) τ 1 x y = x * y - τ (x * y) • (1 : A) := rfl

/-- **Lemma 1.2** (Residue projection): for `x, y ∈ V`, `x ∗ y ∈ V` and
`x ∘ y = x ∗ y + B(x, y) 1`. -/
theorem residue_projection_one (h1 : τ 1 = 1) {x y : A} (_ : x ∈ visible τ) (_ : y ∈ visible τ) :
    vprod (LinearMap.mul 𝕜 A) τ 1 x y ∈ visible τ ∧
      x * y = vprod (LinearMap.mul 𝕜 A) τ 1 x y + residue (LinearMap.mul 𝕜 A) τ x y • (1 : A) :=
  ⟨(residue_projection h1 x y).1, (residue_projection (μ := LinearMap.mul 𝕜 A) h1 x y).2.1⟩

/-- **Lemma 1.3** (Non-closure criterion): `V` is closed under `∘` if and only if `B ≡ 0`. -/
theorem closed_iff_one : (∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ visible τ) ↔
    ∀ x ∈ visible τ, ∀ y ∈ visible τ, residue (LinearMap.mul 𝕜 A) τ x y = 0 :=
  closed_iff (μ := LinearMap.mul 𝕜 A)

/-- **Proposition 1.4** (Minimal scalar completion). Suppose `B ≢ 0` on `V`. Then `V` is not closed
under `∘`, but `V ∘ V ⊆ V ⊕ 𝕜1`; and if `B(x₀, y₀) ≠ 0`, then `x₀ ∘ y₀ ∉ V`, and no subspace `W`
with `V ⊆ W ⊊ V ⊕ 𝕜1` contains all products of elements of `V`. As `V ⊕ 𝕜1 = A` by Lemma 1.1,
the inclusion alone says nothing; the content is in the last part. -/
theorem minimal_completion_one (h1 : τ 1 = 1)
    (hB : ∃ x ∈ visible τ, ∃ y ∈ visible τ, residue (LinearMap.mul 𝕜 A) τ x y ≠ 0) :
    (¬ ∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ visible τ) ∧
      (∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ visible τ ⊔ 𝕜 ∙ (1 : A)) ∧
      (∀ x₀ ∈ visible τ, ∀ y₀ ∈ visible τ, residue (LinearMap.mul 𝕜 A) τ x₀ y₀ ≠ 0 →
        x₀ * y₀ ∉ visible τ) ∧
      ∀ W : Submodule 𝕜 A, visible τ ≤ W → W < visible τ ⊔ 𝕜 ∙ (1 : A) →
        ¬ ∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ W := by
  obtain ⟨h2, h3, h4⟩ := minimal_completion (μ := LinearMap.mul 𝕜 A) h1 hB
  refine ⟨h2, h3, fun x hx y hy h => (h4 x hx y hy h).1, fun W hV hW h => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hB
  exact (h4 x hx y hy hxy).2 W hV hW (h x hx y hy)

/-- "Minimal" in Proposition 1.4 and Theorem 6.1 (A): if `B ≢ 0`, then `V ⊕ 𝕜1` is the least
subspace that contains `V` and all products of elements of `V`. -/
theorem least_completion_one (h1 : τ 1 = 1)
    (hB : ∃ x ∈ visible τ, ∃ y ∈ visible τ, residue (LinearMap.mul 𝕜 A) τ x y ≠ 0) :
    IsLeast {W : Submodule 𝕜 A | visible τ ≤ W ∧
      ∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ W} (visible τ ⊔ 𝕜 ∙ (1 : A)) :=
  (least_completion (μ := LinearMap.mul 𝕜 A) h1).1 hB

end Unital

end ScalarResidue
