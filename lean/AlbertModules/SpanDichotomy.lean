/-
"The Weight-Four Datum", Proposition I.3, the case of the central charge `c = -6`.

`WeightFourDatum.span_324_dichotomy` shows, for every central charge, that the composites
`∑ X_c(-1) X_d` with `∑ c ⊗ d` in the summand `S324` of `Sym²V` are all zero, or that the **324**
occurs in the span `M` of Lemma 4.1. It takes the irreducibility of `S324` as a hypothesis, because
the library `WeightFourDatum` cannot import this one. Here the hypothesis is proved
(`invariant_le_S324`) and removed (`composites_324_dichotomy`).
-/
import AlbertModules.Summand324
import WeightFourDatum.SpanAllCharges

namespace AlbertModules

open EiconalAlgebra WeightFourDatum WeightFourDatum.Albert
open scoped TensorProduct

/-- A subspace of the summand `S324` of `Sym²V` that is invariant under `F₄` is zero or all of
`S324`. -/
theorem invariant_le_S324 {S : Submodule ℝ (V ⊗[ℝ] V)} (hS : S ≤ S324)
    (hg : ∀ g, ∀ x ∈ S, onVV g x ∈ S) : S = ⊥ ∨ S = S324 :=
  lie_irreducible_S324 hS fun Z x hx =>
    mem_of_forall_hasDerivAt (fun s => hg (flow Z s) x hx) fun l => hasDerivAt_onVV l Z x

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]
variable {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {w : U} {ρ : Representation ℝ F4 U}

/-- **Proposition I.3**, the **324** for every central charge. Let `F₄` act on `U` by
automorphisms, with `X` equivariant. Then the composites `∑ X_c(-1) X_d` with `∑ c ⊗ d` in `S324`
are all zero, or the map `∑ c ⊗ d ↦ ∑ X_c(-1) X_d` is injective on `S324`. -/
theorem composites_324_dichotomy (hρ : Acts ρ X A w) :
    (∀ x ∈ S324, compX X x = 0) ∨ ∀ x ∈ S324, compX X x = 0 → x = 0 :=
  span_324_dichotomy hρ fun _ hS hg => invariant_le_S324 hS hg

end AlbertModules
