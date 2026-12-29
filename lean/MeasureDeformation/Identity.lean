/-
"The Measure Deformation Bridge", Section 5, the paragraph "Identity": the top eigenmode `ψ_0` of
`T_PT` on `[-L, 0]`.

* `identity_mode`: `ψ_0` is simple and can be chosen positive.
* `identity_fidelity`: `F_0 > F_n` for `n ≥ 1`, under every measure in the family.

That the recency-invariant mode `v_0` is a different vector is `ground_not_eigen` in
`Threshold.lean`. The overlap `0.935` and the comparison of the filter fidelities are numerical and
are not proved.
-/
import MeasureDeformation.Hierarchy

namespace MeasureDeformation

open MeasureTheory Filter Topology
open EichlerKernel (lebI)

variable {k L : ℝ}

/-- **The identity component** (Section 5): the top eigenvalue `σ_0` of `T_PT` on `[-L, 0]` is
simple, and it has a normalized eigenfunction `ψ_0` that is continuous and positive on the closed
interval. -/
theorem identity_mode (hk : 0 < k) (hL : 0 < L) :
    ∃ ψ₀ : Lp ℝ 2 (lebI (-L) 0), ‖ψ₀‖ = 1 ∧
      (∃ f : ℝ → ℝ, Continuous f ∧ (∀ t ∈ Set.Icc (-L) 0, 0 < f t) ∧ ψ₀ =ᵐ[lebI (-L) 0] f) ∧
      opImpl k (-L) 0 ψ₀ = sig k 0 L 0 • ψ₀ ∧
      ∀ u, opImpl k (-L) 0 u = sig k 0 L 0 • u → ∃ c : ℝ, u = c • ψ₀ := by
  have hab : -L < 0 := by linarith
  have he := EichlerKernel.eigenSeq_sigma hk hab 0
  have hs : ∀ u, opImpl k (-L) 0 u = sig k 0 L 0 • u →
      ∃ c : ℝ, u = c • EichlerKernel.psi k 0 (-L) 0 0 := fun u hu =>
    ⟨_, he.eq_smul_of_eigen (EichlerKernel.Top_isSymmetric k 0 (-L) 0)
      (EichlerKernel.sigma_strictAnti hk hab 0) hu⟩
  have hae := EichlerKernel.psi_ae (α := 0) hk hab 0
  have hc := EichlerKernel.continuous_psiFun (k := k) (α := 0) hab 0
  rcases EichlerKernel.psiFun_zero_sign hk hab 0 with h | h
  · exact ⟨_, he.orth.norm_eq_one 0, ⟨_, hc, h, hae⟩, he.eig 0, hs⟩
  · refine ⟨-EichlerKernel.psi k 0 (-L) 0 0, by rw [norm_neg]; exact he.orth.norm_eq_one 0,
      ⟨_, hc.neg, fun t ht => neg_pos.2 (h t ht), ?_⟩, ?_, fun u hu => ?_⟩
    · filter_upwards [Lp.coeFn_neg (EichlerKernel.psi k 0 (-L) 0 0), hae] with t h1 h2
      rw [h1, Pi.neg_apply, Pi.neg_apply, h2]
    · rw [map_neg, smul_neg]; exact congrArg _ (he.eig 0)
    · obtain ⟨c, hc⟩ := hs u hu
      exact ⟨-c, by rw [hc, neg_smul_neg]⟩

/-- **The identity component has the highest fidelity** (Section 5), under every measure in the
family: `F_0(α) > F_n(α)` for `n ≥ 1`. -/
theorem identity_fidelity (hk : 0 < k) (hL : 0 < L) (α : ℝ) {lam : ℝ} (hl : 0 < lam) {n : ℕ}
    (hn : 1 ≤ n) : fidel k α L lam n < fidel k α L lam 0 :=
  main_ii hk hL α hl hn

end MeasureDeformation
