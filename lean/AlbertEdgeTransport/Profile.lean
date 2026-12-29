/-
Section 8.2 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": the minimal
receiver-aggregate profile.

The geometric residue `R_i = (𝒰(q_i, K_i) - I) M̂_i` is the part of the routed output that the
compact factor contributes. This is Proposition 2.14, which is `effects` in `AlbertPairChannels`,
for the sources `k_j = α_ij κ_j` with the payloads `a_j e`. The residue vanishes if `q_i` and `K_i`
have a common Jordan frame, because then `𝒰(q_i, K_i) = I`.
-/
import AlbertPairChannels.Polar
import AlbertPairChannels.FrameBundle

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J

/-- **Section 8.2.** Let `K = ∑_j α_j κ_j`, `M = ∑_j α_j a_j κ_j` and `M̂ = P(K^{-1/2}) M` with
`α_j > 0` and `κ_j`, `q` in `Ω`, and let `E_j`, `Ê_j` be the receiver-normalized and the
context-normalized effects of the sources `α_j κ_j`. Then `∑ a_j E_j = 𝒰(q, K) M̂` and
`∑ a_j Ê_j = M̂`, so the residue `R = (𝒰(q, K) - I) M̂` is `∑ a_j (E_j - Ê_j)`. It is zero if `q`
and `K` have a common Jordan frame. The two moments `K` and `M` add over disjoint sets of sources
(`moments_union` in `AlbertPairChannels`). -/
theorem minimal_profile {ι : Type*} [Fintype ι] [Nonempty ι] {q : J} (hq : q ∈ Om) {κ : ι → J}
    (hκ : ∀ j, κ j ∈ Om) {α : ι → ℝ} (hα : ∀ j, 0 < α j) (a : ι → ℝ) :
    let K := ∑ j, α j • κ j
    let M := ∑ j, (α j * a j) • κ j
    let Mhat := P (invJ (sqrtJ K)) M
    let S := P (sqrtJ q) K
    let E := fun j => P (invJ (sqrtJ S)) (P (sqrtJ q) (α j • κ j))
    let Ehat := fun j => P (invJ (sqrtJ K)) (α j • κ j)
    ∑ j, a j • E j = Uc q K Mhat ∧ ∑ j, a j • Ehat j = Mhat ∧
      Uc q K Mhat - Mhat = ∑ j, a j • (E j - Ehat j) ∧
      ((∃ (e : Fin 3 → J) (l m : Fin 3 → ℝ), IsFrame e ∧ q = ∑ i, l i • e i ∧
        K = ∑ i, m i • e i) → Uc q K Mhat - Mhat = 0) := by
  intro K M Mhat S E Ehat
  have hk : ∀ j, α j • κ j ∈ Om := fun j => smul_mem_Om (hκ j) (hα j)
  have hK : K ∈ Om := sum_mem_Om univ_nonempty fun j _ => hk j
  obtain ⟨-, h1, -⟩ := effects hq hk (K := K) rfl (S := S) rfl (Ef := E) (Eh := Ehat)
    (fun _ => rfl) fun _ => rfl
  have h2 : ∑ j, a j • Ehat j = Mhat := by
    change _ = P (invJ (sqrtJ K)) (∑ j, (α j * a j) • κ j)
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← map_smul, smul_smul, mul_comm]
  have h3 : ∑ j, a j • E j = Uc q K Mhat := by
    rw [← h2, F4.map_sum]
    exact sum_congr rfl fun j _ => by rw [h1, F4.map_smul]
  refine ⟨h3, h2, ?_, fun h => ?_⟩
  · rw [← h3, ← h2, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => (smul_sub _ _ _).symm
  · rw [(flat_iff hq hK).1.2 ((flat_iff hq hK).2.2 h)]
    exact sub_self _

end AlbertEdgeTransport
