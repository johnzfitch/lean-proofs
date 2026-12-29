/-
The bounds of `SeparableBound.lean` for the kernel `e^{-αt/2} (2cosh((t-s)/2))^{-k} e^{-αs/2}` on an
interval `[a, b]`, for every `k > 0` and every real `α`.

The kernel is a sum of products with positive coefficients (`hasSum_aKer`),
  `2^k K_α(t, s) = ∑_l c_l f_l(t) f_l(s)`,  `c_l = k(k+1)⋯(k+l-1)/l!`,
  `f_l(t) = e^{-αt/2} cosh(t/2)^{-k} tanh(t/2)^l`,
and its trace is `∫_a^b e^{-αt} dt`. Take orthonormal `e_0, …, e_{m-1}` and the first `M` terms. If
`μ` is a bound for the finite matrix on the combinations of `e_n, …, e_{m-1}`, then
`2^k σ_n ≤ μ + δ`, where `δ` is the trace of the operator minus the trace of the finite matrix. The
certificates use the same bound with nearly orthonormal vectors.
-/
import KernelCertificates.Moments
import KernelCertificates.SeparableBound

namespace KernelCertificates

open Finset EichlerKernel MeasureTheory Function
open scoped InnerProductSpace

variable {k a b : ℝ}

lemma cf_nonneg (hk : 0 < k) (l : ℕ) : 0 ≤ cf k l := (cf_pos hk l).le

/-- **The quadratic form of `T_α`** is a sum of squares with positive coefficients. -/
theorem hasSum_form_Top (hk : 0 < k) (hab : a < b) (α : ℝ) (u : Lp ℝ 2 (lebI a b)) :
    HasSum (fun l => cf k l * ⟪featL hab k α l, u⟫_ℝ ^ 2)
      (2 ^ k * ⟪EichlerKernel.Top k α a b u, u⟫_ℝ) :=
  hasSum_form (intervalMeasure_volume hab) (continuous_aKer k α) (cf_nonneg hk)
    (continuous_feat k α) (hasSum_aKer k α) u

/-- **The trace of `2^k T_α`** is `∫_a^b e^{-αt} dt`. -/
theorem hasSum_trace_Top (hk : 0 < k) (hab : a < b) (α : ℝ) :
    HasSum (fun l => cf k l * ‖featL hab k α l‖ ^ 2) (∫ t in a..b, Real.exp (-α * t)) := by
  have h : HasSum (fun l => cf k l * ‖featL hab k α l‖ ^ 2)
      (∫ t, 2 ^ k * aKer k α t t ∂(lebI a b)) :=
    hasSum_trace (intervalMeasure_volume hab) (continuous_aKer k α) (cf_nonneg hk)
      (continuous_feat k α) (hasSum_aKer k α)
  convert h using 1
  rw [intervalIntegral.integral_of_le hab.le]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h6 : Real.exp (-α * t) = Real.exp (-α * t / 2) * Real.exp (-α * t / 2) := by
    rw [← Real.exp_add, add_halves]
  simp only [aKer, ptKer, sub_self, zero_div, Real.cosh_zero, mul_one]
  rw [Real.rpow_neg two_pos.le, h6]
  field_simp

lemma norm_sum_smul_of_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} {e : Fin m → H} (he : Orthonormal ℝ e) (x : Fin m → ℝ) :
    ‖∑ i, x i • e i‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, he.inner_sum]
  exact sum_congr rfl fun i _ => by simp [sq]

/-- **The separable upper bound for `σ_n`.** Let `e_0, …, e_{m-1}` be orthonormal in `L²([a, b])`,
let `n ≤ m`, and let `μ ≥ 0` be a bound for the quadratic form of the first `M` terms on the
combinations of `e_n, …, e_{m-1}`. Then `2^k σ_n ≤ μ + δ`, where
`δ = ∫_a^b e^{-αt} dt - ∑_{i<m} ∑_{l<M} c_l ⟨f_l, e_i⟩²`. -/
theorem sigma_le_separable (hk : 0 < k) (hab : a < b) (α : ℝ) {m n : ℕ} (hn : n ≤ m)
    {e : Fin m → Lp ℝ 2 (lebI a b)} (he : Orthonormal ℝ e) (M : ℕ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hA : ∀ x : Fin m → ℝ, (∀ j : Fin m, j < n → x j = 0) →
      ∑ l ∈ range M, cf k l * ⟪featL hab k α l, ∑ i, x i • e i⟫_ℝ ^ 2 ≤ μ * ∑ i, x i ^ 2) :
    2 ^ k * sigma k α a b n ≤ μ + ((∫ t in a..b, Real.exp (-α * t)) -
      ∑ i, ∑ l ∈ range M, cf k l * ⟪featL hab k α l, e i⟫_ℝ ^ 2) := by
  have h := sigma_le_of_separable (eigenSeq_sigma hk hab α) (Real.rpow_pos_of_pos two_pos k)
    (hasSum_form_Top hk hab α) (hasSum_trace_Top hk hab α) (M := M) (d := cf k) (cf_nonneg hk)
    (fun l _ => cf_nonneg hk l) (fun _ _ => le_rfl) hn e one_pos
    (fun x => by rw [norm_sum_smul_of_orthonormal he, one_mul]) hμ fun x hx => by
      rw [norm_sum_smul_of_orthonormal he]
      exact hA x fun j hj => by rw [← he.inner_right_fintype x j]; exact hx j hj
  rw [div_one] at h
  linarith

/-- **The lower bound for `σ_n`** from the first `M` terms and `n + 1` orthonormal functions: the
terms that are left out are nonnegative. -/
theorem le_sigma_separable (hk : 0 < k) (hab : a < b) (α : ℝ) {n : ℕ}
    {e : Fin (n + 1) → Lp ℝ 2 (lebI a b)} (he : Orthonormal ℝ e) (M : ℕ) {ν : ℝ}
    (hA : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → ν * ∑ i, x i ^ 2 <
      ∑ l ∈ range M, cf k l * ⟪featL hab k α l, ∑ i, x i • e i⟫_ℝ ^ 2) :
    ν ≤ 2 ^ k * sigma k α a b n :=
  le_sigma_of_separable (eigenSeq_sigma hk hab α) (Real.rpow_pos_of_pos two_pos k)
    (hasSum_form_Top hk hab α) (cf_nonneg hk) (fun _ _ => le_rfl) (M := M) e fun x hx => by
      rw [norm_sum_smul_of_orthonormal he]; exact hA x hx

end KernelCertificates
