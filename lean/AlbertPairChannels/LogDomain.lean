/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Definition 5.24: the logarithm chart of the polar factorization, the set of the pairs of the cone
whose compact factor lies in the image of a chart of the logarithm of `F₄`.

The set is open and invariant under `F₄`, it contains every pair with a common Jordan frame, and on
it the logarithm of the compact factor is an analytic function of the pair and is equivariant.
-/
import AlbertPairChannels.LogChart
import AlbertPairChannels.AnalyticPolar
import AlbertPairChannels.FrameBundle

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open NormedSpace (exp)

variable {B : Set (J →L[ℝ] J)}

/-- **Definition 5.24**: the pairs `(q, K)` of `Ω × Ω` with `𝒰(q, K)` in the image `exp B` of a
chart `B` of the logarithm. -/
def Dlog (B : Set (J →L[ℝ] J)) : Set (J × J) :=
  {p | p.1 ∈ Om ∧ p.2 ∈ Om ∧ ∃ Z ∈ B, exp Z = F4.toCLM (Uc p.1 p.2)}

/-- The logarithm chart is open. -/
theorem isOpen_Dlog (hB : IsLogChart B) : IsOpen (Dlog B) := by
  obtain ⟨N, hN, h⟩ := hB.image
  have h1 : Dlog B = Om ×ˢ Om ∩ (fun p : J × J => F4.toCLM (Uc p.1 p.2)) ⁻¹' N := by
    ext p
    exact ⟨fun hp => ⟨⟨hp.1, hp.2.1⟩, (h _).2 hp.2.2⟩, fun hp => ⟨hp.1.1, hp.1.2, (h _).1 hp.2⟩⟩
  rw [h1]
  exact Uc_analytic.continuousOn.isOpen_inter_preimage (isOpen_Om.prod isOpen_Om) hN

/-- On the logarithm chart the logarithm is the element of `B` whose exponential is the compact
factor, and it depends analytically on the pair. -/
theorem logF_Uc (hB : IsLogChart B) {p : J × J} (hp : p ∈ Dlog B) :
    logF B (Uc p.1 p.2) ∈ B ∧ exp (logF B (Uc p.1 p.2)) = F4.toCLM (Uc p.1 p.2) ∧
    AnalyticAt ℝ (fun p : J × J => logF B (Uc p.1 p.2)) p := by
  obtain ⟨Z, hZ, h⟩ := hp.2.2
  rw [logF_eq hB hZ h.symm]
  refine ⟨hZ, h, ?_⟩
  obtain ⟨l, hl⟩ := hB.inverse
  have h1 : AnalyticAt ℝ (fun p : J × J => l (F4.toCLM (Uc p.1 p.2))) p := by
    have h2 := (hl Z hZ).2
    rw [h] at h2
    exact h2.comp (f := fun p : J × J => F4.toCLM (Uc p.1 p.2)) (Uc_analytic p ⟨hp.1, hp.2.1⟩)
  refine h1.congr ?_
  filter_upwards [(isOpen_Dlog hB).mem_nhds hp] with p' hp'
  obtain ⟨Z', hZ', h'⟩ := hp'.2.2
  rw [logF_eq hB hZ' h'.symm, ← h']
  exact (hl Z' hZ').1

/-- The logarithm chart is invariant under `F₄`, and the logarithm is equivariant. -/
theorem Dlog_map (hB : IsLogChart B) (g : F4) (q K : J) :
    ((g q, g K) ∈ Dlog B ↔ (q, K) ∈ Dlog B) ∧
    logF B (Uc (g q) (g K)) = F4.toCLM g * logF B (Uc q K) * F4.toCLM g⁻¹ := by
  have key : ∀ (g : F4) (q K : J), (q, K) ∈ Dlog B → (g q, g K) ∈ Dlog B := by
    rintro g q K ⟨h1, h2, Z, hZ, h⟩
    refine ⟨(mem_Om_map g).2 h1, (mem_Om_map g).2 h2, _, hB.conj g Z hZ, ?_⟩
    change exp _ = F4.toCLM (Uc (g q) (g K))
    rw [exp_conj, h, Uc_map]; rfl
  refine ⟨⟨fun h => ?_, key g q K⟩, by rw [Uc_map, logF_conj hB]⟩
  have := key g⁻¹ _ _ h
  rwa [F4.inv_apply, F4.inv_apply] at this

/-- The pairs with a common Jordan frame, in particular `(q, q)`, are in the logarithm chart. -/
theorem flat_mem_Dlog (hB : IsLogChart B) {q K : J} (hq : q ∈ Om) (hK : K ∈ Om)
    (h : Commute (L q) (L K)) : (q, K) ∈ Dlog B := by
  refine ⟨hq, hK, 0, hB.zero_mem, ?_⟩
  change exp 0 = F4.toCLM (Uc q K)
  rw [((flat_iff hq hK).1).2 h, NormedSpace.exp_zero]; rfl

end AlbertPairChannels
