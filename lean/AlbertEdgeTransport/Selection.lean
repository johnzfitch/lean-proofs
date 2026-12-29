/-
Propositions 4.12, 6.5 and 6.6 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport":
normalized selection.

A normalization turns a vector of scores on a finite candidate set into a probability vector on
that set. `Normalization` lists what the paper asks of it: the values outside the set play no role,
the result is a probability vector on the set, and relabeling the set relabels the result.
`softmax` is the example the block uses. With these definitions Proposition 6.5 (equivariance of
the weights, positivity for softmax, and `K_i ∈ Ω`) and Proposition 6.6 (gates that depend on a
receiver summary) follow by changing the summation index.

Proposition 4.12 says that `Σ_j α_j κ_j ⊗ κ_j` (traceless parts) is symmetric, so its components in
the two skew channels vanish.
-/
import AlbertPairChannels.Ledger
import AlbertPairChannels.ConeExp

namespace AlbertEdgeTransport

open AlbertPairChannels
open Finset TensorProduct

/-! ### Normalizations and softmax -/

/-- A normalization of scores (Proposition 6.5): for every finite candidate set `S` it maps scores
on `S` to a probability vector on `S`, written as a function that vanishes outside `S`. It uses
only the scores on `S`, and it commutes with relabeling of the candidates. -/
structure Normalization (κ : Type*) where
  /-- the weights on `S` obtained from the scores -/
  N : Finset κ → (κ → ℝ) → κ → ℝ
  /-- scores outside `S` play no role -/
  congr : ∀ S s s', (∀ j ∈ S, s j = s' j) → N S s = N S s'
  /-- the weights are nonnegative -/
  nonneg : ∀ S s j, 0 ≤ N S s j
  /-- the weights vanish outside `S` -/
  outside : ∀ S s j, j ∉ S → N S s j = 0
  /-- the weights sum to one -/
  sum_one : ∀ S s, S.Nonempty → ∑ j ∈ S, N S s j = 1
  /-- relabeling the candidates relabels the weights -/
  relabel : ∀ (π : Equiv.Perm κ) S s j,
    N (S.map π.toEmbedding) (fun k => s (π.symm k)) (π j) = N S s j

variable {κ : Type*}

/-- Softmax over the candidate set `S`, zero outside `S`. -/
noncomputable def softmax (S : Finset κ) (s : κ → ℝ) (j : κ) : ℝ :=
  haveI := Classical.dec (j ∈ S)
  if j ∈ S then Real.exp (s j) / ∑ k ∈ S, Real.exp (s k) else 0

lemma softmax_of_mem {S : Finset κ} (s : κ → ℝ) {j : κ} (h : j ∈ S) :
    softmax S s j = Real.exp (s j) / ∑ k ∈ S, Real.exp (s k) := by
  rw [softmax, ite_eq_left h]

lemma softmax_of_notMem {S : Finset κ} (s : κ → ℝ) {j : κ} (h : j ∉ S) : softmax S s j = 0 := by
  rw [softmax, ite_eq_right h]

lemma sum_exp_pos {S : Finset κ} (hS : S.Nonempty) (s : κ → ℝ) :
    0 < ∑ k ∈ S, Real.exp (s k) := sum_pos (fun _ _ => Real.exp_pos _) hS

lemma softmax_pos {S : Finset κ} (s : κ → ℝ) {j : κ} (h : j ∈ S) : 0 < softmax S s j := by
  rw [softmax_of_mem s h]
  exact div_pos (Real.exp_pos _) (sum_exp_pos ⟨j, h⟩ s)

lemma softmax_sum {S : Finset κ} (hS : S.Nonempty) (s : κ → ℝ) : ∑ j ∈ S, softmax S s j = 1 := by
  rw [sum_congr rfl fun j hj => softmax_of_mem s hj, ← sum_div,
    div_self (sum_exp_pos hS s).ne']

lemma softmax_congr {S : Finset κ} {s s' : κ → ℝ} (h : ∀ j ∈ S, s j = s' j) :
    softmax S s = softmax S s' := by
  funext j
  by_cases hj : j ∈ S
  · rw [softmax_of_mem s hj, softmax_of_mem s' hj, h j hj,
      sum_congr rfl fun k hk => by rw [h k hk]]
  · rw [softmax_of_notMem s hj, softmax_of_notMem s' hj]

lemma softmax_relabel (π : Equiv.Perm κ) (S : Finset κ) (s : κ → ℝ) (j : κ) :
    softmax (S.map π.toEmbedding) (fun k => s (π.symm k)) (π j) = softmax S s j := by
  by_cases hj : j ∈ S
  · have h : π j ∈ S.map π.toEmbedding := mem_map_of_mem _ hj
    rw [softmax_of_mem _ h, softmax_of_mem s hj, sum_map]
    simp
  · have h : π j ∉ S.map π.toEmbedding := fun h => hj (by simpa using h)
    rw [softmax_of_notMem _ h, softmax_of_notMem s hj]

/-- Softmax is a normalization. -/
noncomputable def softmaxN (κ : Type*) : Normalization κ where
  N := softmax
  congr _ _ _ h := softmax_congr h
  nonneg S s j := by
    by_cases hj : j ∈ S
    · exact (softmax_pos s hj).le
    · rw [softmax_of_notMem s hj]
  outside _ s _ h := softmax_of_notMem s h
  sum_one _ s hS := softmax_sum hS s
  relabel := softmax_relabel

/-! ### Proposition 6.5 -/

/-- The key summary `K_i = Σ_j α_ij κ_j` stays in the cone: `Ω` is closed under convex combinations
with positive weights. -/
theorem aggregate_mem_Om {S : Finset κ} (hS : S.Nonempty) {α : κ → ℝ} (hα : ∀ j ∈ S, 0 < α j)
    {k : κ → J} (hk : ∀ j ∈ S, k j ∈ Om) : ∑ j ∈ S, α j • k j ∈ Om :=
  sum_mem_Om hS fun j hj => smul_mem_Om (hk j hj) (hα j hj)

/-- **Proposition 6.5.** Let `G` act on the carrier fields `X`, let permutations of the tokens act
on `X`, and let the score satisfy `s_ij (g x) = s_ij x`. For every normalization the weights
`α_i· = N (s_i·)` satisfy `α_ij (g x) = α_ij x`. If `π` is a permutation with
`s_{π i, π j} (π x) = s_ij x` and with `S_{π i} = π (S_i)` for the candidate sets, then
`α_{π i, π j} (π x) = α_ij x`; the conditions are asked of this one permutation only. For softmax
the weights on `S_i` are positive with sum one, and `K_i = Σ_j α_ij κ_j` lies in `Ω` when all `κ_j`
do. -/
theorem normalized_selection {G X ι : Type*} [Group G] [MulAction G X]
    [MulAction (Equiv.Perm ι) X] (s : X → ι → ι → ℝ) (S : ι → Finset ι)
    (hG : ∀ (g : G) x i j, s (g • x) i j = s x i j) :
    (∀ (𝒩 : Normalization ι) (g : G) x i j, 𝒩.N (S i) (s (g • x) i) j = 𝒩.N (S i) (s x i) j) ∧
      (∀ π : Equiv.Perm ι, (∀ x i j, s (π • x) (π i) (π j) = s x i j) →
        (∀ i, S (π i) = (S i).map π.toEmbedding) → ∀ (𝒩 : Normalization ι) x i j,
          𝒩.N (S (π i)) (s (π • x) (π i)) (π j) = 𝒩.N (S i) (s x i) j) ∧
      ∀ x i, (S i).Nonempty →
        (∀ j ∈ S i, 0 < softmax (S i) (s x i) j) ∧ ∑ j ∈ S i, softmax (S i) (s x i) j = 1 ∧
          ∀ k : ι → J, (∀ j ∈ S i, k j ∈ Om) → ∑ j ∈ S i, softmax (S i) (s x i) j • k j ∈ Om := by
  refine ⟨fun 𝒩 g x i j => ?_, fun π hπ hS 𝒩 x i j => ?_, fun x i hne =>
    ⟨fun j hj => softmax_pos _ hj, softmax_sum hne _,
      fun k hk => aggregate_mem_Om hne (fun j hj => softmax_pos _ hj) hk⟩⟩
  · rw [show s (g • x) i = s x i from funext (hG g x i)]
  · have h : s (π • x) (π i) = fun k => s x i (π.symm k) := by
      funext k
      have := hπ x i (π.symm k)
      rwa [Equiv.apply_symm_apply] at this
    rw [h, hS, 𝒩.relabel]

/-! ### Proposition 6.6 -/

section gates

variable {Dat M A : Type*} [AddCommMonoid A] {ρ : Type*} [Fintype ρ] [AddCommMonoid M]
  [Module ℝ M]

/-- The gated output of Proposition 6.6 at one receiver with candidate set `S`: from the pair data
`I_j`, the summary `A = Σ_k φ (I_k)`, the logits `ℓ_j = ψ (I_j, A)`, the weights
`α_j = exp ℓ_j / Σ_k exp ℓ_k` and the channel messages `m_{R,j}` it forms
`Σ_{j,R} α_j f_R (I_j, A) m_{R,j}`. -/
noncomputable def gatedOutput (φ : Dat → A) (ψ : Dat → A → ℝ) (f : ρ → Dat → A → ℝ) (S : Finset κ)
    (I : κ → Dat) (m : ρ → κ → M) : M :=
  ∑ j ∈ S, ∑ R, (softmax S (fun j => ψ (I j) (∑ k ∈ S, φ (I k))) j *
    f R (I j) (∑ k ∈ S, φ (I k))) • m R j

lemma gatedOutput_relabel (φ : Dat → A) (ψ : Dat → A → ℝ) (f : ρ → Dat → A → ℝ) (S : Finset κ)
    (I I' : κ → Dat) (m m' : ρ → κ → M) (π : Equiv.Perm κ) (hI : ∀ j, I' (π j) = I j)
    (hm : ∀ R j, m' R (π j) = m R j) :
    gatedOutput φ ψ f (S.map π.toEmbedding) I' m' = gatedOutput φ ψ f S I m := by
  have hA : ∑ k ∈ S.map π.toEmbedding, φ (I' k) = ∑ k ∈ S, φ (I k) := by
    rw [sum_map]; exact sum_congr rfl fun k _ => by rw [Equiv.coe_toEmbedding, hI]
  have hs : (fun j => ψ (I' j) (∑ k ∈ S, φ (I k))) =
      fun k => (fun j => ψ (I j) (∑ k ∈ S, φ (I k))) (π.symm k) := by
    funext k
    have := hI (π.symm k)
    rw [Equiv.apply_symm_apply] at this
    simp only [this]
  unfold gatedOutput
  rw [hA, sum_map]
  refine sum_congr rfl fun j _ => sum_congr rfl fun R _ => ?_
  rw [Equiv.coe_toEmbedding, hs,
    softmax_relabel π S (fun j => ψ (I j) (∑ k ∈ S, φ (I k))) j, hI, hm]

/-- **Proposition 6.6.** Let the pair data `I_ij` be invariant under a group `G` that acts linearly
on the message space, and let the messages be equivariant. Then the output
`Y_i = Σ_{j,R} α_ij f_R (I_ij, A_i) M_{R,ij}`, with summary `A_i = Σ_k φ (I_ik)` and softmax weights
of the logits `ψ (I_ij, A_i)`, is `G`-equivariant. It does not change when the sources of one
receiver are relabeled together with their data. If one permutation `π` of the tokens relabels
data, messages and candidate sets, then `Y_{π i} (π x) = Y_i x` for this `π`. The paper has
`G = F₄`; the group is arbitrary here. -/
theorem context_gates {G X ι : Type*} [Group G] [MulAction G X] [MulAction (Equiv.Perm ι) X]
    [DistribMulAction G M] [SMulCommClass G ℝ M] (φ : Dat → A) (ψ : Dat → A → ℝ)
    (f : ρ → Dat → A → ℝ) (S : ι → Finset ι) (I : X → ι → ι → Dat) (m : X → ρ → ι → ι → M)
    (hI : ∀ (g : G) x i j, I (g • x) i j = I x i j)
    (hm : ∀ (g : G) x R i j, m (g • x) R i j = g • m x R i j) :
    (∀ (g : G) x i, gatedOutput φ ψ f (S i) (I (g • x) i) (fun R => m (g • x) R i) =
        g • gatedOutput φ ψ f (S i) (I x i) fun R => m x R i) ∧
      (∀ (π : Equiv.Perm ι) x i, gatedOutput φ ψ f ((S i).map π.toEmbedding)
        (fun j => I x i (π.symm j)) (fun R j => m x R i (π.symm j)) =
          gatedOutput φ ψ f (S i) (I x i) fun R => m x R i) ∧
      ∀ π : Equiv.Perm ι, (∀ x i j, I (π • x) (π i) (π j) = I x i j) →
        (∀ x R i j, m (π • x) R (π i) (π j) = m x R i j) →
        (∀ i, S (π i) = (S i).map π.toEmbedding) → ∀ x i,
          gatedOutput φ ψ f (S (π i)) (I (π • x) (π i)) (fun R => m (π • x) R (π i)) =
            gatedOutput φ ψ f (S i) (I x i) fun R => m x R i := by
  refine ⟨fun g x i => ?_, fun π x i => gatedOutput_relabel _ _ _ _ _ _ _ _ π (fun j => by simp)
    fun R j => by simp, fun π h1 h2 h3 x i => ?_⟩
  · rw [show I (g • x) i = I x i from funext (hI g x i)]
    simp only [gatedOutput, smul_sum, hm, smul_comm g]
  · rw [h3]
    exact gatedOutput_relabel _ _ _ _ _ _ _ _ π (h1 x i) fun R j => h2 x R i j

end gates

/-! ### Proposition 4.12 -/

/-- **Proposition 4.12.** The second moment `M = Σ_j α_j Π_V κ_j ⊗ Π_V κ_j` is symmetric, so its
components in the skew channels `52` and `273` vanish. -/
theorem symmetric_moment (S : Finset κ) (α : κ → ℝ) (k : κ → J) :
    let M : V ⊗[ℝ] V := ∑ j ∈ S, α j • (pi0 (k j) ⊗ₜ[ℝ] pi0 (k j))
    swapT M = M ∧ Pi52 M = 0 ∧ Pi273 M = 0 := by
  intro M
  have h : swapT M = M := by simp [M]
  have h52 : Pi52 M = 0 := by
    refine eq_zero_of_eq_neg ?_
    have h1 := LinearMap.congr_fun s3' M
    rw [Module.End.mul_apply, h, LinearMap.neg_apply] at h1
    exact h1
  refine ⟨h, h52, ?_⟩
  rw [Pi273, LinearMap.sub_apply, h52, sub_zero, PiAlt, LinearMap.smul_apply, LinearMap.sub_apply,
    h, Module.End.one_apply, sub_self, smul_zero]

end AlbertEdgeTransport
