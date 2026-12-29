/-
"Shadow Tokens: Mathematical Proofs", Theorem 8.1: the statements (i)-(vi) together. Statement
(vii), on storage, is not a mathematical statement about the objects of the paper and is not
formalized.

The combined shadow is `ĝ = ∑_j w_j g_j` with step shadows `g_j` and the Petersson weights
`w_j = y_j^{2-k} / ∑_i y_i^{2-k}`.
-/
import ShadowTokens.Bounded
import ShadowTokens.Hierarchy
import ShadowTokens.Truncation
import ShadowTokens.Weights
import ShadowTokens.WholeLine

namespace ShadowTokens

open MeasureTheory Filter Topology EichlerKernel
open RecencyOperator hiding lebI
open scoped InnerProductSpace

variable {k ε Y : ℝ} {d N : ℕ}

/-- The Petersson-weighted combined shadow `ĝ = ∑_j w_j g_j`, `w_j = y_j^{2-k} / ∑_i y_i^{2-k}`, of
`N` sessions with recencies `y_j`. Session `j` has the step shadow with the values `h_j` on the
intervals with the end points `z_j`. -/
noncomputable def combined (k : ℝ) (N : ℕ) (y : ℕ → ℝ) {M : Fin N → ℕ} (z : Fin N → ℕ → ℝ)
    (h : ∀ j, Fin (M j) → EuclideanSpace ℝ (Fin d)) : ℝ → EuclideanSpace ℝ (Fin d) :=
  combination (fun j : Fin N => nodeWeight (fun x => x ^ (2 - k)) y N j)
    fun j => stepShadow (z j) (h j)

lemma memLp_combined (hε : 0 < ε) (hY : ε < Y) (y : ℕ → ℝ) {M : Fin N → ℕ} (z : Fin N → ℕ → ℝ)
    (h : ∀ j, Fin (M j) → EuclideanSpace ℝ (Fin d)) :
    MemLp (combined k N y z h) 2 (measK k ε Y) :=
  memLp_combination _ fun j => memLp_stepShadow hε hY (z j) (h j)

/-- The coefficients of the combined shadow are computed exactly by the accumulators of the
sessions: `ĉ_n = ∑_j w_j ĉ_n^{(j)}`. -/
theorem coeff_combined (hε : 0 < ε) (hY : ε < Y) (y : ℕ → ℝ) {M : Fin N → ℕ} {z : Fin N → ℕ → ℝ}
    (hz : ∀ j, IsPartition ε Y (M j) (z j)) (h : ∀ j, Fin (M j) → EuclideanSpace ℝ (Fin d))
    {v : ℝ → ℝ} (hv : ContinuousOn v (Set.Icc ε Y)) :
    coeff k ε Y v (combined k N y z h) =
      ∑ j : Fin N, nodeWeight (fun x => x ^ (2 - k)) y N j • accumulator k v (z j) (h j) := by
  have h1 : IntegrableOn (fun x => v x * x ^ (k - 2)) (Set.Ioc ε Y) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact hv.mul (continuousOn_id.rpow_const fun x hx => Or.inl (hε.trans_le hx.1).ne')
  have h2 := fun j => accumulation_of_integrable (k := k) hY.le (hz j) (h j) h1
  have h3 : ∀ (j : Fin N) (x : ℝ), (v x * x ^ (k - 2)) •
      (nodeWeight (fun x => x ^ (2 - k)) y N j • stepShadow (z j) (h j) x) =
        nodeWeight (fun x => x ^ (2 - k)) y N j •
          ((v x * x ^ (k - 2)) • stepShadow (z j) (h j) x) := fun j x => smul_comm _ _ _
  have h4 : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
      (fun x => nodeWeight (fun x => x ^ (2 - k)) y N j •
        ((v x * x ^ (k - 2)) • stepShadow (z j) (h j) x)) volume ε Y := fun j _ => by
    simpa using! (h2 j).1.smul (nodeWeight (fun x => x ^ (2 - k)) y N j)
  rw [coeff]
  simp only [combined, combination, Finset.smul_sum, h3]
  rw [intervalIntegral.integral_finsetSum h4]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_smul, ← (h2 j).2, coeff]

/-- **Theorem 8.1 (main result)**, statements (i)-(vi), for `k > 1` and `0 < ε < Y`.

(i) The accumulator of a step shadow is equal to its coefficient, for the basis `v_n` (`phi`) and
for the basis `ψ_n` (`psiY`). (ii) For nodes `y_j` equidistributed for `μ_k`, the weights
proportional to `y^{2-k}` are the only ones for which `∑_j w_j φ(y_j)` tends to the mean of `φ` with
respect to `dy`, for all continuous `φ`. (iii) `F_0 > F_1 > ⋯` for every `λ > 0`, where
`F_n = σ_n / (σ_n + λ)` is the fidelity of `ψ_n`, the eigenfunction of `T_PT` with the eigenvalue
`σ_n`. (iv) For `ĝ` in the domain of `L_k` and `r ≥ 1`, `‖ĝ - ĝ^{(r)}‖² ≤ λ_r^{-2} ‖L_k ĝ‖²`. (v)
For `r ≥ 1` the truncation error of `ĝ` has no component along `v_0`, and `λ_1 ≥ (k-1)²/4 > 0`. (vi)
On the whole line there is one operator `T_PT`, the convolution by `(2 cosh(u/2))^{-k}`, and it is
the only bounded operator that commutes with translations and has the symbol
`|Γ(k/2 + iξ)|² / Γ(k)`; on `[ε, Y]` the operator is its compression to `[log ε, log Y]`, and the
eigenvalues are strictly ordered. -/
theorem shadow_token_guarantee (hk : 1 < k) (hε : 0 < ε) (hY : ε < Y) :
    -- (i)
    (∀ (N : ℕ) (y : ℕ → ℝ) (h : Fin N → EuclideanSpace ℝ (Fin d)), IsPartition ε Y N y → ∀ n,
      accumulator k (phi k ε Y n) y h = coeff k ε Y (phi k ε Y n) (stepShadow y h) ∧
        accumulator k (psiY k ε Y n) y h = coeff k ε Y (psiY k ε Y n) (stepShadow y h)) ∧
    -- (ii)
    (∀ (ω : ℝ → ℝ) (y : ℕ → ℕ → ℝ), ContinuousOn ω (Set.Icc ε Y) →
      (∀ x ∈ Set.Icc ε Y, 0 < ω x) →
      (∀ N, IsQuantiles (fun x => x ^ (k - 2)) ε Y N (y N)) →
      ((∀ φ, ContinuousOn φ (Set.Icc ε Y) → Tendsto (fun N => ∑ j ∈ Finset.range N,
          ω (y N j) / (∑ i ∈ Finset.range N, ω (y N i)) * φ (y N j)) atTop
            (𝓝 (1 / (Y - ε) * ∫ x in ε..Y, φ x))) ↔
        ∃ c > 0, ∀ x ∈ Set.Icc ε Y, ω x = c * x ^ (2 - k))) ∧
    -- (iii)
    ((∀ n y, 0 < y → ∫ x in ε..Y, (y * x) ^ (1 / 2 : ℝ) * (y + x) ^ (-k) * psiY k ε Y n x *
        x ^ (k - 2) = sigma k 0 (Real.log ε) (Real.log Y) n * psiY k ε Y n y) ∧
      ∀ l : ℝ, 0 < l → StrictAnti fun n => fid (sigma k 0 (Real.log ε) (Real.log Y) n) l) ∧
    -- (iv)
    (∀ (g g' : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℕ), 1 ≤ r →
      (∀ i, RecencyDom k ε Y (fun y => g y i) fun y => g' y i) →
      normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤
        (lam k (Real.log (Y / ε)) r ^ 2)⁻¹ *
          ∑ i, ∫ y in ε..Y, recencyOp k (fun y => g' y i) y ^ 2 * y ^ (k - 2)) ∧
    -- (v)
    ((∀ (N : ℕ) (y : ℕ → ℝ) (M : Fin N → ℕ) (z : Fin N → ℕ → ℝ)
        (h : ∀ j, Fin (M j) → EuclideanSpace ℝ (Fin d)) (r : ℕ), 1 ≤ r →
        robinCoeff k ε Y (fun x => combined k N y z h x -
          robinTrunc k ε Y (combined k N y z h) r x) 0 = 0) ∧
      (k - 1) ^ 2 / 4 ≤ lam k (Real.log (Y / ε)) 1 ∧ 0 < (k - 1) ^ 2 / 4) ∧
    -- (vi)
    (∃! T : L2C →L[ℂ] L2C, IsConvolution k T) ∧
    ∀ T : L2C →L[ℂ] L2C,
      (IsConvolution k T ↔ CommutesWithTranslations T ∧ HasSymbol T fun ξ =>
        ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)) ∧
      (IsConvolution k T →
        (∀ u, ∀ᵐ t ∂(lebI (Real.log ε) (Real.log Y)),
          T ((memLp_extend u).toLp _) t = (Top k 0 (Real.log ε) (Real.log Y) u t : ℂ)) ∧
        StrictAnti (sigma k 0 (Real.log ε) (Real.log Y))) := by
  have hk0 : 0 < k := one_pos.trans hk
  have hL : 0 < Real.log (Y / ε) := Real.log_pos ((one_lt_div hε).2 hY)
  have hab : Real.log ε < Real.log Y := Real.log_lt_log hε hY
  refine ⟨fun N y h hy n => ⟨(accumulation_robin hε hY hy h n).symm,
    (accumulation_kernel hε hY hy h n).symm⟩, fun ω y hω hω0 h => petersson_unique hε hY k hω hω0 h,
    ⟨fun n y hy => psiY_eigen hk0 hε hY n hy, fun l hl => (bounded_spectrum hk0 hab hl).2.2.2.1⟩,
    fun g g' r hr h => truncation_bound_one hε hY hr h,
    ⟨fun N y M z h r hr => ?_, (geometric_gap hL hk).2.1, (geometric_gap hL hk).2.2⟩,
    (whole_line hk0).1, fun T => ⟨convolution_iff hk0 T, fun hT => ⟨fun u => compression hT u,
      (bounded_spectrum hk0 hab one_pos).1⟩⟩⟩
  have hm : MemLp (combined k N y z h) 2 (muP k ε Y) := by
    rw [← measK_eq_muP]; exact memLp_combined hε hY y z h
  exact (ground_state_retained hε hY hm hm hr).1

end ShadowTokens
