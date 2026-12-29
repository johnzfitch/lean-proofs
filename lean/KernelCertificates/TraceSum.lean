/-
The sum of all eigenvalues of `T_α` on `[a, b]` is its trace, `∑_n σ_n = 2^{-k} ∫_a^b e^{-αt} dt`.
For `α = 0` this is `2^{-k} L`, `L = b - a`, which "Scoped Spectral Memory", Section 5.4, uses.

By the separable form of the kernel, `2^k σ_n = ∑_l c_l ⟨f_l, ψ_n⟩²`. All terms are nonnegative, so
the sums over `n` and `l` can be exchanged, and `∑_n ⟨f_l, ψ_n⟩² = ‖f_l‖²`.
-/
import EichlerKernel.Filter
import KernelCertificates.KernelBound

namespace KernelCertificates

open EichlerKernel MeasureTheory
open scoped InnerProductSpace

variable {k a b : ℝ}

/-- **The trace formula** `2^k ∑_n σ_n = ∫_a^b e^{-αt} dt`. -/
theorem hasSum_sigma_exp (hk : 0 < k) (hab : a < b) (α : ℝ) :
    HasSum (fun n => 2 ^ k * sigma k α a b n) (∫ t in a..b, Real.exp (-α * t)) := by
  have he := eigenSeq_sigma hk hab α
  set g : ℕ × ℕ → ℝ := fun p => cf k p.1 * ⟪psi k α a b p.2, featL hab k α p.1⟫_ℝ ^ 2 with hg
  have h0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (cf_nonneg hk _) (sq_nonneg _)
  have h1 : ∀ l, HasSum (fun n => g (l, n)) (cf k l * ‖featL hab k α l‖ ^ 2) := fun l =>
    (he.hasSum_inner_sq (Top_isCompact k α a b) (fun _ => Top_injective hk hab) _).mul_left _
  have h2 := hasSum_trace_Top hk hab α
  have h3 : Summable g := (summable_prod_of_nonneg h0).2
    ⟨fun l => (h1 l).summable, h2.summable.congr fun l => (h1 l).tsum_eq.symm⟩
  have h4 : HasSum g (∫ t in a..b, Real.exp (-α * t)) := by
    have := h3.hasSum
    rwa [(this.prod_fiberwise h1).unique h2] at this
  have h5 : ∀ n, HasSum (fun l => g (l, n)) (2 ^ k * sigma k α a b n) := fun n => by
    have h := hasSum_form_Top hk hab α (psi k α a b n)
    rw [he.eig n, real_inner_smul_left, real_inner_self_eq_norm_sq, he.orth.1 n, one_pow,
      mul_one] at h
    simpa only [hg, real_inner_comm] using h
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 h4).prod_fiberwise h5

/-- **The sum of the eigenvalues of `T_PT`** is `2^{-k} L` on an interval of length `L`. -/
theorem hasSum_sigma_zero (hk : 0 < k) {L : ℝ} (hL : 0 < L) :
    HasSum (fun n => sigma k 0 0 L n) (2 ^ (-k) * L) := by
  have h := (hasSum_sigma_exp hk hL 0).mul_left (2 ^ (-k))
  have e : (2 : ℝ) ^ (-k) * 2 ^ k = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  simpa [← mul_assoc, e] using h

end KernelCertificates
