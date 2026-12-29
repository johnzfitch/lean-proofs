/-
Section 6.2 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": Corollary 6.1,
invariant scalar scores do not determine the operator registers.

The corollary combines statements of "Pair Channels, Polar Transport, and the Generic Compact
Stratum on the Albert Algebra": the separation theorem with its example, and the trivial channel.
-/
import AlbertPairChannels.Separation
import AlbertPairChannels.Channels

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open LinearMap (adjoint)
open scoped RealInnerProductSpace

universe v w

/-- The trivial channel contains the bilinear score: `Π₁(u ⊗ v) = (⟨u, v⟩/√26) δ`, where `δ` is the
invariant unit tensor. -/
theorem trivial_channel (u v : V) : Pr 0 (u ⊗ₜ v) = (⟪u, v⟫ / √26) • delta := by
  change ⟪delta, u ⊗ₜ v⟫ • delta = _
  rw [inner_delta_tmul]

/-- **Corollary 6.1.** A function of a pair that is invariant under the diagonal action of `F₄`
factors through the orbits. There are pairs `(q, K)` and `(q, K')` in `Ω × Ω` that all these
functions, and all class functions of the compact factor, do not distinguish, while the compact
factors `𝒰(q, K)` and `𝒰(q, K')` are different elements of the same conjugacy class, and the pair
operators `P(q^{1/2}) P(K^{1/2})` and `P(q^{1/2}) P(K'^{1/2})` are different. -/
theorem invariants_do_not_determine :
    (∀ {α : Type v} (f : J × J → α), (∀ (h : F4) x y, f (h x, h y) = f (x, y)) →
      ∀ p p' : J × J, (∃ h : F4, p' = (h p.1, h p.2)) → f p' = f p) ∧
    ∃ q ∈ Om, ∃ K ∈ Om, ∃ K' ∈ Om,
      (∀ {α : Type v} (f : J → J → α), (∀ (h : F4) x y, f (h x) (h y) = f x y) →
        f q K' = f q K) ∧
      (∀ {α : Type w} (χ : F4 → α), (∀ h u : F4, χ (h * u * h⁻¹) = χ u) →
        χ (Uc q K') = χ (Uc q K)) ∧
      IsConj (Uc q K) (Uc q K') ∧ Uc q K' ≠ Uc q K ∧
      P (sqrtJ q) * P (sqrtJ K') ≠ P (sqrtJ q) * P (sqrtJ K) := by
  refine ⟨?_, ?_⟩
  · rintro α f hf p _ ⟨h, rfl⟩
    exact hf h p.1 p.2
  obtain ⟨q, hq, K, hK, g, hg, hc⟩ := exists_separated_pair
  have h1 := (separation_class.{0, 0} (K := K) hg).1
  have h2 : Uc q (g K) ≠ Uc q K := fun h => hc (by
    rw [h1] at h
    exact mul_inv_eq_iff_eq_mul.1 h)
  have hK' : g K ∈ Om := (mem_Om_map g).2 hK
  refine ⟨q, hq, K, hK, g K, hK', fun f hf => separation_invariants hg f hf,
    fun χ hχ => (separation_class.{w, 0} hg).2.1 χ hχ, isConj_iff.2 ⟨g, h1.symm⟩, h2,
    fun h => h2 ?_⟩
  obtain ⟨e1, -, -, e2⟩ := polar hq hK
  obtain ⟨e3, e4, -, -⟩ := polar hq hK'
  have h3 := (e2 _ _ e4 (fun y z => F4.inner_map (Uc q (g K)) y z) (h.symm.trans e3)).2
  exact F4.ext fun x => LinearMap.congr_fun h3 x

end AlbertEdgeTransport
