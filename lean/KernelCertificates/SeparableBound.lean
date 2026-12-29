/-
Bounds for the eigenvalues of an operator whose quadratic form is a sum of squares
`κ ⟨T u, u⟩ = ∑_l c_l ⟨F_l, u⟩²` with `c_l ≥ 0` and with finite trace `τ = ∑_l c_l ‖F_l‖²`. They
are used for the numerical tables of the shadow series, with the operator of the Eichler kernel.

Take finitely many vectors `e_0, …, e_{m-1}`, nearly orthonormal, and finitely many terms of the
series with coefficients `0 ≤ d_l ≤ c_l`. The min-max principle needs the form of `T` only on the
span of the `e_i` for a lower bound of `σ_n`. For an upper bound the rest of the space is needed. If
`q` is orthogonal to all `e_i`, the inequality of Bessel for `e_0, …, e_{m-1}, q` gives
  `κ ⟨T q, q⟩ ≤ δ ‖q‖²`, `δ = τ - (the trace on the span)`,
and for `u = p + q` the inequality of Cauchy and Schwarz gives `κ ⟨T u, u⟩ ≤ (μ + δ) ‖u‖²` if `μ` is
a bound for the form on the part of the span that is used. Only a finite matrix is left.
-/
import EichlerKernel.Spectral
import KernelCertificates.Separable

namespace KernelCertificates

open Filter Topology Finset EichlerKernel MeasureTheory Function
open scoped InnerProductSpace

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The inequality of Bessel for nearly orthonormal vectors, in the form `0 ≤ ‖w‖²` for the
difference `w` of `v` and a combination of the `e_i`. -/
lemma norm_sub_comb_sq_le {m : ℕ} {e : Fin m → H} {γ : ℝ} (hγ : 0 < γ)
    (hG : ∀ x : Fin m → ℝ, ‖∑ i, x i • e i‖ ^ 2 ≤ γ * ∑ i, x i ^ 2) (v : H) :
    ‖v - ∑ i, (⟪v, e i⟫_ℝ / γ) • e i‖ ^ 2 ≤ ‖v‖ ^ 2 - (∑ i, ⟪v, e i⟫_ℝ ^ 2) / γ := by
  have h1 := hG fun i => ⟪v, e i⟫_ℝ / γ
  have h2 : ⟪v, ∑ i, (⟪v, e i⟫_ℝ / γ) • e i⟫_ℝ = (∑ i, ⟪v, e i⟫_ℝ ^ 2) / γ := by
    rw [_root_.inner_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right]; ring
  have h3 : γ * ∑ i, (⟪v, e i⟫_ℝ / γ) ^ 2 = (∑ i, ⟪v, e i⟫_ℝ ^ 2) / γ := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    field_simp
  rw [norm_sub_sq_real, h2]
  linarith

/-- `∑ ⟨v, e_i⟩² ≤ γ ‖v‖²`. -/
lemma sum_inner_sq_le {m : ℕ} {e : Fin m → H} {γ : ℝ} (hγ : 0 < γ)
    (hG : ∀ x : Fin m → ℝ, ‖∑ i, x i • e i‖ ^ 2 ≤ γ * ∑ i, x i ^ 2) (v : H) :
    (∑ i, ⟪v, e i⟫_ℝ ^ 2) / γ ≤ ‖v‖ ^ 2 := by
  linarith [norm_sub_comb_sq_le hγ hG v, sq_nonneg ‖v - ∑ i, (⟪v, e i⟫_ℝ / γ) • e i‖]

/-- The inequality of Bessel with one more vector `q`, orthogonal to the `e_i`. -/
lemma inner_sq_le_of_orthogonal {m : ℕ} {e : Fin m → H} {γ : ℝ} (hγ : 0 < γ)
    (hG : ∀ x : Fin m → ℝ, ‖∑ i, x i • e i‖ ^ 2 ≤ γ * ∑ i, x i ^ 2) {q : H}
    (hq : ∀ i, ⟪e i, q⟫_ℝ = 0) (v : H) :
    ⟪v, q⟫_ℝ ^ 2 ≤ (‖v‖ ^ 2 - (∑ i, ⟪v, e i⟫_ℝ ^ 2) / γ) * ‖q‖ ^ 2 := by
  have h1 : ⟪v - ∑ i, (⟪v, e i⟫_ℝ / γ) • e i, q⟫_ℝ = ⟪v, q⟫_ℝ := by
    rw [inner_sub_left, _root_.sum_inner, sum_eq_zero, sub_zero]
    intro i _
    rw [real_inner_smul_left, hq, mul_zero]
  have h2 := abs_real_inner_le_norm (v - ∑ i, (⟪v, e i⟫_ℝ / γ) • e i) q
  rw [h1] at h2
  calc ⟪v, q⟫_ℝ ^ 2 = |⟪v, q⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖v - ∑ i, (⟪v, e i⟫_ℝ / γ) • e i‖ * ‖q‖) ^ 2 := by gcongr
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (norm_sub_comb_sq_le hγ hG v) (sq_nonneg _)

/-- The form of a sum `p + q`: if it is at most `μ P` on `p` and at most `δ Q` on `q`, it is at most
`(μ + δ) (P + Q)` on the sum. -/
lemma sum_mul_add_sq_le {ι : Type*} (s : Finset ι) {d a b : ι → ℝ} (hd : ∀ l ∈ s, 0 ≤ d l)
    {μ δ P Q : ℝ} (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h1 : ∑ l ∈ s, d l * a l ^ 2 ≤ μ * P) (h2 : ∑ l ∈ s, d l * b l ^ 2 ≤ δ * Q) :
    ∑ l ∈ s, d l * (a l + b l) ^ 2 ≤ (μ + δ) * (P + Q) := by
  have h3 : (∑ l ∈ s, d l * a l * b l) ^ 2 ≤
      (∑ l ∈ s, d l * a l ^ 2) * ∑ l ∈ s, d l * b l ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun l hl => mul_nonneg (hd l hl) (sq_nonneg _))
      (fun l hl => mul_nonneg (hd l hl) (sq_nonneg _)) fun l _ => le_of_eq (by ring)
  have h4 : (∑ l ∈ s, d l * a l ^ 2) * ∑ l ∈ s, d l * b l ^ 2 ≤ (μ * P) * (δ * Q) :=
    mul_le_mul h1 h2 (sum_nonneg fun l hl => mul_nonneg (hd l hl) (sq_nonneg _)) (by positivity)
  have h5 : 2 * ∑ l ∈ s, d l * a l * b l ≤ μ * Q + δ * P := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (μ * Q - δ * P)]
  have h6 : ∑ l ∈ s, d l * (a l + b l) ^ 2 = ∑ l ∈ s, d l * a l ^ 2 +
      2 * ∑ l ∈ s, d l * a l * b l + ∑ l ∈ s, d l * b l ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by ring
  rw [h6]
  linarith

variable {T : H →L[ℝ] H} {σ : ℕ → ℝ} {ψ : ℕ → H} {κ τ : ℝ} {c d : ℕ → ℝ} {F : ℕ → H}

/-- **Lower bound.** If the finite sum of squares is larger than `ν ‖u‖²` on the combinations of
`n + 1` vectors, then `ν ≤ κ σ_n`. -/
theorem le_sigma_of_separable (h : EigenSeq T σ ψ) (hκ : 0 < κ)
    (hform : ∀ u, HasSum (fun l => c l * ⟪F l, u⟫_ℝ ^ 2) (κ * ⟪T u, u⟫_ℝ)) {M : ℕ}
    (hc : ∀ l, 0 ≤ c l) (hd : ∀ l < M, d l ≤ c l) {n : ℕ} (e : Fin (n + 1) → H) {ν : ℝ}
    (hA : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → ν * ‖∑ i, x i • e i‖ ^ 2 <
      ∑ l ∈ range M, d l * ⟪F l, ∑ i, x i • e i⟫_ℝ ^ 2) : ν ≤ κ * σ n := by
  have h1 : ν / κ < σ n := by
    refine h.lt_of_family e fun x hx => ?_
    have h2 := hA x hx
    have h3 : ∑ l ∈ range M, d l * ⟪F l, ∑ i, x i • e i⟫_ℝ ^ 2 ≤
        κ * ⟪T (∑ i, x i • e i), ∑ i, x i • e i⟫_ℝ := by
      refine le_trans (sum_le_sum fun l hl => ?_)
        (sum_le_hasSum (range M) (fun l _ => mul_nonneg (hc l) (sq_nonneg _)) (hform _))
      exact mul_le_mul_of_nonneg_right (hd l (mem_range.1 hl)) (sq_nonneg _)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hκ]
    linarith
  rw [div_lt_iff₀ hκ] at h1
  linarith

/-- **Upper bound.** Let `κ ⟨T u, u⟩ = ∑ c_l ⟨F_l, u⟩²` with trace `τ = ∑ c_l ‖F_l‖²`. Let
`e_0, …, e_{m-1}` satisfy `‖∑ x_i e_i‖² ≤ γ ∑ x_i²`, and let `μ` bound the finite sum
`∑_{l<M} d_l ⟨F_l, p⟩²`, `0 ≤ d_l ≤ c_l`, by `μ ‖p‖²` for the combinations `p` of the `e_i` that are
orthogonal to `e_0, …, e_{n-1}`. Then
`κ σ_n ≤ μ + τ - γ⁻¹ ∑_i ∑_{l<M} d_l ⟨F_l, e_i⟩²`. -/
theorem sigma_le_of_separable (h : EigenSeq T σ ψ) (hκ : 0 < κ)
    (hform : ∀ u, HasSum (fun l => c l * ⟪F l, u⟫_ℝ ^ 2) (κ * ⟪T u, u⟫_ℝ))
    (htr : HasSum (fun l => c l * ‖F l‖ ^ 2) τ) {M : ℕ} (hc : ∀ l, 0 ≤ c l)
    (hd0 : ∀ l < M, 0 ≤ d l) (hd : ∀ l < M, d l ≤ c l) {m n : ℕ} (hn : n ≤ m) (e : Fin m → H)
    {γ μ : ℝ} (hγ : 0 < γ) (hG : ∀ x : Fin m → ℝ, ‖∑ i, x i • e i‖ ^ 2 ≤ γ * ∑ i, x i ^ 2)
    (hμ : 0 ≤ μ) (hA : ∀ x : Fin m → ℝ, (∀ j : Fin m, j < n → ⟪e j, ∑ i, x i • e i⟫_ℝ = 0) →
      ∑ l ∈ range M, d l * ⟪F l, ∑ i, x i • e i⟫_ℝ ^ 2 ≤ μ * ‖∑ i, x i • e i‖ ^ 2) :
    κ * σ n ≤ μ + τ - (∑ i, ∑ l ∈ range M, d l * ⟪F l, e i⟫_ℝ ^ 2) / γ := by
  set tr := ∑ i, ∑ l ∈ range M, d l * ⟪F l, e i⟫_ℝ ^ 2 with htrd
  have h1 : σ n ≤ (μ + τ - tr / γ) / κ := by
    refine h.le_of_conditions (fun j : Fin n => e (Fin.castLE hn j)) fun u hu => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm _ κ]
    have := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    have := FiniteDimensional.complete ℝ (Submodule.span ℝ (Set.range e))
    -- `u = p + q` with `p` in the span and `q` orthogonal to it
    obtain ⟨p, hp, q, hq, rfl⟩ :=
      (Submodule.span ℝ (Set.range e)).exists_add_mem_mem_orthogonal u
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hp
    set p := ∑ i, x i • e i with hpd
    have hq2 : ∀ i, ⟪e i, q⟫_ℝ = 0 := fun i =>
      (Submodule.mem_orthogonal _ _).1 hq _ (Submodule.subset_span ⟨i, rfl⟩)
    have hpq : ⟪p, q⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hq _ hp
    have hnorm : ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
      rw [norm_add_sq_real, hpq]; ring
    have hP : ∑ l ∈ range M, d l * ⟪F l, p⟫_ℝ ^ 2 ≤ μ * ‖p‖ ^ 2 := by
      refine hA x fun j hj => ?_
      have := hu ⟨j, hj⟩
      rw [inner_add_right] at this
      rw [← hpd]
      have h3 : Fin.castLE hn ⟨j, hj⟩ = j := rfl
      rw [h3, hq2, add_zero] at this
      exact this
    set δ := ∑ l ∈ range M, d l * ‖F l‖ ^ 2 - tr / γ with hδd
    have htr2 : tr / γ = ∑ l ∈ range M, d l * ((∑ i, ⟪F l, e i⟫_ℝ ^ 2) / γ) := by
      rw [htrd, sum_comm, sum_div]
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_sum, mul_div_assoc]
    have hδ : 0 ≤ δ := by
      rw [hδd, htr2, ← sum_sub_distrib]
      refine sum_nonneg fun l hl => ?_
      rw [← mul_sub]
      exact mul_nonneg (hd0 l (mem_range.1 hl)) (sub_nonneg.2 (sum_inner_sq_le hγ hG _))
    have hQ : ∑ l ∈ range M, d l * ⟪F l, q⟫_ℝ ^ 2 ≤ δ * ‖q‖ ^ 2 := by
      rw [hδd, htr2, ← sum_sub_distrib, sum_mul]
      refine sum_le_sum fun l hl => ?_
      rw [← mul_sub, mul_assoc]
      exact mul_le_mul_of_nonneg_left (inner_sq_le_of_orthogonal hγ hG hq2 _)
        (hd0 l (mem_range.1 hl))
    have h3 := sum_mul_add_sq_le (range M) (fun l hl => hd0 l (mem_range.1 hl)) hμ hδ
      (sq_nonneg ‖p‖) (sq_nonneg ‖q‖) hP hQ
    simp only [← inner_add_right] at h3
    rw [← hnorm] at h3
    -- the terms that are left out
    have h4 : κ * ⟪T (p + q), p + q⟫_ℝ - ∑ l ∈ range M, d l * ⟪F l, p + q⟫_ℝ ^ 2 ≤
        (τ - ∑ l ∈ range M, d l * ‖F l‖ ^ 2) * ‖p + q‖ ^ 2 := by
      have hs1 := (hform (p + q)).sub (hasSum_sum_of_ne_finset_zero (s := range M)
        (f := fun l => if l ∈ range M then d l * ⟪F l, p + q⟫_ℝ ^ 2 else 0)
        fun l hl => ite_eq_right hl)
      have hs2 := (htr.sub (hasSum_sum_of_ne_finset_zero (s := range M)
        (f := fun l => if l ∈ range M then d l * ‖F l‖ ^ 2 else 0)
        fun l hl => ite_eq_right hl)).mul_right (‖p + q‖ ^ 2)
      rw [sum_congr rfl fun l hl => ite_eq_left hl] at hs1 hs2
      refine hasSum_le (fun l => ?_) hs1 hs2
      have h5 : ⟪F l, p + q⟫_ℝ ^ 2 ≤ ‖F l‖ ^ 2 * ‖p + q‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs]
        gcongr
        exact abs_real_inner_le_norm _ _
      by_cases hl : l ∈ range M
      · simp only [ite_eq_left hl]
        rw [← sub_mul, ← sub_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 (hd l (mem_range.1 hl)))
      · simp only [ite_eq_right hl, sub_zero]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h5 (hc l)
    rw [hδd] at h3
    linarith
  rw [le_div_iff₀ hκ] at h1
  linarith

end

end KernelCertificates
