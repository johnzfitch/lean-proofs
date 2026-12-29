/-
Truncation in the eigenbasis of a kernel operator, and the variational problems that the filter
`T (T + λ)⁻¹` solves.

The truncation of `g` to the first `r` modes leaves the error `∑_{n ≥ r} ⟨ψ_n, g⟩²`, which is at
most `σ_r ‖g‖²` with the norm of the reproducing kernel space. This is the second half of
Theorem 5.1(c) of "Shadow Tokens: proofs", and for `r = 1` it is Theorem 2.8(d) of "Ground-State
Absoluteness". The reconstruction `T (T + λ)⁻¹ g` is the only minimizer of `‖f - g‖² + λ ‖f‖²`,
where the second norm is that of the reproducing kernel space ("Every Context", Theorem 5.9), and
its truncation is the Galerkin solution of Remark 5.2 of "Shadow Tokens: proofs" and Proposition 6.3
of "The Measure Deformation Bridge". The choice of `λ` in Proposition 5.1(c) of "Scoped Spectral
Memory" is a third problem of this kind.
-/
import EichlerKernel.Balanced
import EichlerKernel.Decay
import Mathlib.Probability.Moments.Variance

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H} {σ : ℕ → ℝ}
  {ψ : ℕ → H} {lam : ℝ}

/-- An operator with a positive definite form is injective. -/
lemma eq_zero_of_form_pos (hp : ∀ u, u ≠ 0 → 0 < ⟪T u, u⟫_ℝ) (u : H) (hu : T u = 0) : u = 0 := by
  by_contra h
  have := hp u h
  rw [hu, inner_zero_left] at this
  exact this.false

/-- The truncation `∑_{n < r} ⟨ψ_n, g⟩ ψ_n` to the first `r` modes. -/
noncomputable def trunc (ψ : ℕ → H) (r : ℕ) (g : H) : H := ∑ n ∈ range r, ⟪ψ n, g⟫_ℝ • ψ n

lemma EigenSeq.inner_trunc (h : EigenSeq T σ ψ) (r : ℕ) (g : H) (n : ℕ) :
    ⟪ψ n, trunc ψ r g⟫_ℝ = if n < r then ⟪ψ n, g⟫_ℝ else 0 := by
  simp only [trunc, _root_.inner_sum, real_inner_smul_right, h.inner_eq, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_range]

/-- **The truncation error in a retained mode is zero.** For `n = 0` and `r ≥ 1` this is the first
statement of Theorem 3.1(b) of "Scoped Spectral Memory". -/
theorem EigenSeq.inner_sub_trunc (h : EigenSeq T σ ψ) {n r : ℕ} (hn : n < r) (g : H) :
    ⟪ψ n, g - trunc ψ r g⟫_ℝ = 0 := by
  rw [inner_sub_right, h.inner_trunc, ite_eq_left hn, sub_self]

/-- **Parseval's identity for the truncation error**: `‖g - g^(r)‖² = ∑_{n ≥ r} ⟨ψ_n, g⟩²`. -/
theorem EigenSeq.norm_sub_trunc_sq [CompleteSpace H] (h : EigenSeq T σ ψ)
    (hc : IsCompactOperator T) (hi : ∀ u, T u = 0 → u = 0) (r : ℕ) (g : H) :
    ‖g - trunc ψ r g‖ ^ 2 = ∑' n, ⟪ψ (n + r), g⟫_ℝ ^ 2 := by
  have h1 := h.hasSum_inner_sq hc hi (g - trunc ψ r g)
  have h2 : ∀ n, ⟪ψ n, g - trunc ψ r g⟫_ℝ ^ 2 = if n < r then 0 else ⟪ψ n, g⟫_ℝ ^ 2 := by
    intro n
    rw [inner_sub_right, h.inner_trunc]
    split_ifs <;> simp
  simp only [h2] at h1
  rw [← h1.tsum_eq, ← h1.summable.sum_add_tsum_nat_add r, sum_eq_zero, zero_add]
  · exact tsum_congr fun n => ite_eq_right (by lia)
  · intro n hn
    exact ite_eq_left (mem_range.1 hn)

/-- **The truncation error of an element of the reproducing kernel space**: `‖g - g^(r)‖²` is at
most `σ_r` times the squared norm `∑ ⟨ψ_n, g⟩² / σ_n` ("Shadow Tokens: proofs",
Theorem 5.1(c)). -/
theorem EigenSeq.norm_sub_trunc_le [CompleteSpace H] (h : EigenSeq T σ ψ)
    (hc : IsCompactOperator T) (hi : ∀ u, T u = 0 → u = 0) {g : H}
    (hg : Summable fun n => ⟪ψ n, g⟫_ℝ ^ 2 / σ n) (r : ℕ) :
    ‖g - trunc ψ r g‖ ^ 2 ≤ σ r * ∑' n, ⟪ψ n, g⟫_ℝ ^ 2 / σ n := by
  rw [h.norm_sub_trunc_sq hc hi]
  exact (h.tail_le hg r).2

/-- **The bound for the kernel modes** ("Ground-State Absoluteness", Theorem 2.8(d)): if
`B = ∑ ⟨ψ_n, R⟩² / σ_n` is finite, then `⟨ψ_n, R⟩² ≤ σ_n B` for every `n`, and
`∑_{n ≥ 1} ⟨ψ_n, R⟩² ≤ σ_1 B`. -/
theorem EigenSeq.coeff_sq_le (h : EigenSeq T σ ψ) {R : H}
    (hR : Summable fun n => ⟪ψ n, R⟫_ℝ ^ 2 / σ n) :
    (∀ n, ⟪ψ n, R⟫_ℝ ^ 2 ≤ σ n * ∑' m, ⟪ψ m, R⟫_ℝ ^ 2 / σ m) ∧
      ∑' n, ⟪ψ (n + 1), R⟫_ℝ ^ 2 ≤ σ 1 * ∑' m, ⟪ψ m, R⟫_ℝ ^ 2 / σ m := by
  refine ⟨fun n => ?_, (h.tail_le hR 1).2⟩
  rw [mul_comm, ← div_le_iff₀ (h.pos n)]
  exact hR.le_tsum n fun m _ => div_nonneg (sq_nonneg _) (h.pos m).le

/-! ### The variational problem of Tikhonov -/

/-- **The reconstruction `g_λ = T (T + λ)⁻¹ g` solves the problem of Tikhonov.** For every `f` in
the reproducing kernel space, that is with `∑ ⟨ψ_n, f⟩² / σ_n < ∞`,
`‖f - g‖² + λ ‖f‖²_H = ‖g_λ - g‖² + λ ‖g_λ‖²_H + ‖f - g_λ‖² + λ ‖f - g_λ‖²_H`. -/
theorem EigenSeq.tikhonov_identity [CompleteSpace H] (h : EigenSeq T σ ψ)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam)
    (g : H) {f : H} (hf : Summable fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n) :
    Summable (fun n => ⟪ψ n, f - filterOp T lam g⟫_ℝ ^ 2 / σ n) ∧
    ‖f - g‖ ^ 2 + lam * ∑' n, ⟪ψ n, f⟫_ℝ ^ 2 / σ n =
      ‖filterOp T lam g - g‖ ^ 2 + lam * ∑' n, ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n +
      (‖f - filterOp T lam g‖ ^ 2 + lam * ∑' n, ⟪ψ n, f - filterOp T lam g⟫_ℝ ^ 2 / σ n) := by
  set p := filterOp T lam g with hp
  have h1 := (h.regular hc hs hi hl g).2.1
  rw [← hp] at h1
  have h2 : Summable fun n => ⟪ψ n, f - p⟫_ℝ ^ 2 / σ n := by
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (sq_nonneg _) (h.pos n).le) (fun n => ?_)
      ((hf.mul_left 2).add (h1.mul_left 2))
    rw [inner_sub_right, mul_div_assoc', mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg (⟪ψ n, f⟫_ℝ + ⟪ψ n, p⟫_ℝ)]) (h.pos n).le
  refine ⟨h2, ?_⟩
  have h3 := (h.hasSum_inner_sq hc hi (f - g)).add (hf.hasSum.mul_left lam)
  have h4 := ((h.hasSum_inner_sq hc hi (p - g)).add (h1.hasSum.mul_left lam)).add
    ((h.hasSum_inner_sq hc hi (f - p)).add (h2.hasSum.mul_left lam))
  refine h3.unique (h4.congr_fun fun n => ?_)
  have h5 := h.pos n
  have h6 : (σ n + lam) * ⟪ψ n, p⟫_ℝ = σ n * ⟪ψ n, g⟫_ℝ := by
    have : 0 < σ n + lam := add_pos h5 hl
    rw [hp, h.inner_filterOp hc hs hl, fid]; field_simp
  simp only [inner_sub_right]
  field_simp
  linear_combination (2 * (⟪ψ n, f⟫_ℝ - ⟪ψ n, p⟫_ℝ)) * h6

/-- **`g_λ` is the only minimizer** of `‖f - g‖² + λ ‖f‖²_H` on the reproducing kernel space. This
is the sense in which the filter is optimal in "Every Context", Theorem 5.9. -/
theorem EigenSeq.tikhonov [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) (g : H) {f : H}
    (hf : Summable fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n) (hne : f ≠ filterOp T lam g) :
    ‖filterOp T lam g - g‖ ^ 2 + lam * ∑' n, ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n <
      ‖f - g‖ ^ 2 + lam * ∑' n, ⟪ψ n, f⟫_ℝ ^ 2 / σ n := by
  rw [(h.tikhonov_identity hc hs hi hl g hf).2]
  have h1 : 0 < ‖f - filterOp T lam g‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h2 : 0 ≤ ∑' n, ⟪ψ n, f - filterOp T lam g⟫_ℝ ^ 2 / σ n :=
    tsum_nonneg fun n => div_nonneg (sq_nonneg _) (h.pos n).le
  have h3 := mul_nonneg hl.le h2
  nlinarith [sq_pos_of_pos h1]

/-! ### The Galerkin solution -/

/-- The elements of `span {ψ_0, …, ψ_{r-1}}` are the vectors that the truncation does not
change. -/
lemma EigenSeq.mem_span_iff (h : EigenSeq T σ ψ) (r : ℕ) (u : H) :
    u ∈ Submodule.span ℝ (ψ '' Set.Iio r) ↔ trunc ψ r u = u := by
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, hn, rfl⟩ := hx
      rw [trunc, sum_eq_single n, h.inner_self, one_smul]
      · intro m _ hm
        rw [h.inner_ne hm, zero_smul]
      · intro hn2
        exact absurd (mem_range.2 hn) hn2
    | zero => simp [trunc]
    | add x y _ _ hx hy =>
      nth_rw 2 [← hx, ← hy]
      simp only [trunc, inner_add_right, add_smul, sum_add_distrib]
    | smul c x _ hx =>
      nth_rw 2 [← hx]
      simp only [trunc, real_inner_smul_right, smul_sum, smul_smul]
  · intro hu
    rw [← hu]
    exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨n, mem_range.1 hn, rfl⟩)

/-- The truncated reconstruction multiplies the mode `n < r` of `g` by `σ_n / (σ_n + λ)`. -/
theorem EigenSeq.trunc_filterOp [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hl : 0 < lam) (g : H) (r : ℕ) :
    trunc ψ r (filterOp T lam g) = ∑ n ∈ range r, (fid (σ n) lam * ⟪ψ n, g⟫_ℝ) • ψ n := by
  simp only [trunc, h.inner_filterOp hc hs hl]

/-- **The truncated filter is the Galerkin solution** ("Shadow Tokens: proofs", Remark 5.2, and
"The Measure Deformation Bridge", Proposition 6.3). Over `V_r = span {ψ_0, …, ψ_{r-1}}` the
problem `⟨T u, v⟩ + λ ⟨u, v⟩ = ⟨T g, v⟩` for all `v ∈ V_r` has exactly one solution, the truncation
of `T (T + λ)⁻¹ g`. -/
theorem EigenSeq.galerkin [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hl : 0 < lam) (g : H) (r : ℕ) :
    trunc ψ r (filterOp T lam g) ∈ Submodule.span ℝ (ψ '' Set.Iio r) ∧
      ∀ u ∈ Submodule.span ℝ (ψ '' Set.Iio r),
        (∀ v ∈ Submodule.span ℝ (ψ '' Set.Iio r),
          ⟪T u, v⟫_ℝ + lam * ⟪u, v⟫_ℝ = ⟪T g, v⟫_ℝ) ↔ u = trunc ψ r (filterOp T lam g) := by
  have h0 : ∀ n, 0 < σ n + lam := fun n => add_pos (h.pos n) hl
  have h1 : ∀ n x, ⟪T x, ψ n⟫_ℝ = σ n * ⟪ψ n, x⟫_ℝ := fun n x => by
    rw [real_inner_comm, h.inner_apply hs]
  refine ⟨Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨n, mem_range.1 hn, rfl⟩), fun u hu => ⟨fun hv => ?_, fun he v hv => ?_⟩⟩
  · rw [h.trunc_filterOp hc hs hl, ← (h.mem_span_iff r u).1 hu, trunc]
    refine sum_congr rfl fun n hn => ?_
    have h2 := hv (ψ n) (Submodule.subset_span ⟨n, mem_range.1 hn, rfl⟩)
    rw [h1, h1, real_inner_comm] at h2
    congr 1
    rw [fid, div_mul_eq_mul_div, eq_div_iff (h0 n).ne', ← h2, real_inner_comm]
    ring
  · have h3 : ∀ n < r, (σ n + lam) * ⟪ψ n, u⟫_ℝ = σ n * ⟪ψ n, g⟫_ℝ := by
      intro n hn
      rw [he, h.inner_trunc, ite_eq_left hn, h.inner_filterOp hc hs hl, fid]
      have := (h0 n).ne'
      field_simp
    rw [← (h.mem_span_iff r v).1 hv]
    simp only [trunc, _root_.inner_sum, real_inner_smul_right, mul_sum, h1, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    rw [real_inner_comm (ψ n) u]
    linear_combination ⟪ψ n, v⟫_ℝ * h3 n (mem_range.1 hn)

end

/-- **The choice of `λ`** ("Scoped Spectral Memory", Proposition 5.1(c)). The coefficient `c` of a
mode with the eigenvalue `σ` has mean `0` and variance `τ² σ`, and `c + e` is observed, where the
error `e` has mean `0` and variance `ν²` and is uncorrelated with `c`. Among all multipliers `f`
the mean-square error of `f (c + e)` is smallest only for `f = σ / (σ + λ)` with `λ = ν² / τ²`. This
`λ` is the same for every mode. -/
theorem wiener_optimum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c e : Ω → ℝ} {σ τ ν : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hc : MemLp c 2 P) (he : MemLp e 2 P)
    (hc0 : ∫ x, c x ∂P = 0) (he0 : ∫ x, e x ∂P = 0)
    (hcv : ProbabilityTheory.variance c P = τ ^ 2 * σ)
    (hev : ProbabilityTheory.variance e P = ν ^ 2)
    (hce : ProbabilityTheory.covariance c e P = 0) {f : ℝ} (hf : f ≠ fid σ (ν ^ 2 / τ ^ 2)) :
    ∫ x, (fid σ (ν ^ 2 / τ ^ 2) * (c x + e x) - c x) ^ 2 ∂P <
      ∫ x, (f * (c x + e x) - c x) ^ 2 ∂P := by
  have h1 : ∫ x, c x ^ 2 ∂P = τ ^ 2 * σ := by
    rw [← hcv, ProbabilityTheory.variance_of_integral_eq_zero hc.aemeasurable hc0]
  have h2 : ∫ x, e x ^ 2 ∂P = ν ^ 2 := by
    rw [← hev, ProbabilityTheory.variance_of_integral_eq_zero he.aemeasurable he0]
  have h3 : ∫ x, c x * e x ∂P = 0 := by
    rw [ProbabilityTheory.covariance, hc0, he0] at hce
    simpa using hce
  have key : ∀ f : ℝ, ∫ x, (f * (c x + e x) - c x) ^ 2 ∂P =
      (1 - f) ^ 2 * (τ ^ 2 * σ) + f ^ 2 * ν ^ 2 := by
    intro f
    have hi1 : Integrable (fun x => (1 - f) ^ 2 * c x ^ 2) P := hc.integrable_sq.const_mul _
    have hi2 : Integrable (fun x => f ^ 2 * e x ^ 2) P := he.integrable_sq.const_mul _
    have hi3 : Integrable (fun x => 2 * f * (f - 1) * (c x * e x)) P :=
      (hc.integrable_mul he).const_mul _
    calc ∫ x, (f * (c x + e x) - c x) ^ 2 ∂P
        = ∫ x, ((1 - f) ^ 2 * c x ^ 2 + f ^ 2 * e x ^ 2 + 2 * f * (f - 1) * (c x * e x)) ∂P :=
          integral_congr_ae (Eventually.of_forall fun x => by ring)
      _ = _ := by
          have hi12 : Integrable (fun x => (1 - f) ^ 2 * c x ^ 2 + f ^ 2 * e x ^ 2) P :=
            hi1.add hi2
          rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
            integral_const_mul, integral_const_mul, h1, h2, h3, mul_zero, add_zero]
  rw [key, key]
  have h4 : 0 < τ ^ 2 * σ + ν ^ 2 := by positivity
  have h5 : fid σ (ν ^ 2 / τ ^ 2) = τ ^ 2 * σ / (τ ^ 2 * σ + ν ^ 2) := by
    rw [fid]; field_simp
  have h6 : (1 - f) ^ 2 * (τ ^ 2 * σ) + f ^ 2 * ν ^ 2 - ((1 - fid σ (ν ^ 2 / τ ^ 2)) ^ 2 *
      (τ ^ 2 * σ) + fid σ (ν ^ 2 / τ ^ 2) ^ 2 * ν ^ 2) =
      (τ ^ 2 * σ + ν ^ 2) * (f - fid σ (ν ^ 2 / τ ^ 2)) ^ 2 := by
    rw [h5]; field_simp; ring
  have h7 : 0 < (τ ^ 2 * σ + ν ^ 2) * (f - fid σ (ν ^ 2 / τ ^ 2)) ^ 2 :=
    mul_pos h4 (sq_pos_of_ne_zero (sub_ne_zero.2 hf))
  linarith

/-! ### The operators of the papers -/

variable {k a b lam ε Y : ℝ}

/-- **The reconstruction with `T_α` lies in the reproducing kernel space** ("Shadow Tokens: proofs",
Theorem 3.1(c), for `T_PT` in the variable `t = log y`): the squared norm of `g_λ` is
`∑ σ_n/(σ_n + λ)² ⟨g, ψ_n⟩²`, and it is at most `‖g‖²/(4λ)`. -/
theorem Top_regular (hk : 0 < k) (hab : a < b) (α : ℝ) (hl : 0 < lam) (g : Lp ℝ 2 (lebI a b)) :
    HasSum (fun n => ⟪psi k α a b n, filterOp (Top k α a b) lam g⟫_ℝ ^ 2 / sigma k α a b n)
        (∑' n, sigma k α a b n / (sigma k α a b n + lam) ^ 2 * ⟪psi k α a b n, g⟫_ℝ ^ 2) ∧
      ∑' n, sigma k α a b n / (sigma k α a b n + lam) ^ 2 * ⟪psi k α a b n, g⟫_ℝ ^ 2 ≤
        ‖g‖ ^ 2 / (4 * lam) := by
  obtain ⟨h1, h2, h3⟩ := (eigenSeq_sigma hk hab α).regular (Top_isCompact k α a b)
    (Top_isSymmetric k α a b) (fun _ => Top_injective hk hab) hl g
  rw [← tsum_congr h1]
  exact ⟨h2.hasSum, h3⟩

/-- **"Shadow Tokens: proofs", Theorem 3.1(c)**, for the balanced operator, which is `T_PT` on
`L²([ε,Y], y^{k-2}dy)`, and any complete list of its eigenvalues and eigenfunctions. -/
theorem opB_regular (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opB k ε Y) σ ψ) (hl : 0 < lam)
    (g : Lp ℝ 2 (measK k ε Y)) :
    HasSum (fun n => ⟪ψ n, filterOp (opB k ε Y) lam g⟫_ℝ ^ 2 / σ n)
        (∑' n, σ n / (σ n + lam) ^ 2 * ⟪ψ n, g⟫_ℝ ^ 2) ∧
      ∑' n, σ n / (σ n + lam) ^ 2 * ⟪ψ n, g⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 / (4 * lam) := by
  obtain ⟨hc, hs, hp⟩ := opB_compact hk hε hY
  obtain ⟨h1, h2, h3⟩ := he.regular hc hs (eq_zero_of_form_pos hp) hl g
  rw [← tsum_congr h1]
  exact ⟨h2.hasSum, h3⟩

/-- **The truncation error decays exponentially** ("Shadow Tokens: proofs", Theorem 5.1(c)), for
`T_α` on `L²([a,b], dt)`: if `g` has the finite squared norm `B = ∑ ⟨ψ_n, g⟩² / σ_n` in the
reproducing kernel space, then `‖g - g^(r)‖² ≤ σ_r B`, and `σ_r ≤ C q^r` with `q < 1`. -/
theorem Top_trunc_le (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ g : Lp ℝ 2 (lebI a b),
      Summable (fun n => ⟪psi k α a b n, g⟫_ℝ ^ 2 / sigma k α a b n) → ∀ r,
        ‖g - trunc (psi k α a b) r g‖ ^ 2 ≤
            sigma k α a b r * ∑' n, ⟪psi k α a b n, g⟫_ℝ ^ 2 / sigma k α a b n ∧
          sigma k α a b r ≤ C * q ^ r := by
  obtain ⟨C, q, h0, h1, h2⟩ := sigma_le_geometric hk hab α
  exact ⟨C, q, h0, h1, fun g hg r => ⟨(eigenSeq_sigma hk hab α).norm_sub_trunc_le
    (Top_isCompact k α a b) (fun _ => Top_injective hk hab) hg r, h2 r⟩⟩

/-- **"Shadow Tokens: proofs", Theorem 5.1(c), second half**, for `T_PT` on
`L²([ε,Y], y^{k-2}dy)`. The constants do not depend on the list `σ, ψ`. -/
theorem opB_trunc_le (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (measK k ε Y)},
      EigenSeq (opB k ε Y) σ ψ → ∀ g, Summable (fun n => ⟪ψ n, g⟫_ℝ ^ 2 / σ n) → ∀ r,
        ‖g - trunc ψ r g‖ ^ 2 ≤ σ r * ∑' n, ⟪ψ n, g⟫_ℝ ^ 2 / σ n ∧ σ r ≤ C * q ^ r := by
  obtain ⟨C, q, h0, h1, h2⟩ := sigma_le_geometric hk (Real.log_lt_log hε hY) 0
  obtain ⟨hc, -, hp⟩ := opB_compact hk hε hY
  refine ⟨C, q, h0, h1, fun he g hg r =>
    ⟨he.norm_sub_trunc_le hc (eq_zero_of_form_pos hp) hg r, ?_⟩⟩
  rw [(opB_hierarchy hk hε hY he).1]
  exact h2 r

/-- **"Shadow Tokens: proofs", Theorem 5.1(c), last sentence**: the same for `T_K` with its own
eigenbasis and its own reproducing kernel space. -/
theorem opK_trunc_le (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (measK k ε Y)},
      EigenSeq (opK k ε Y) σ ψ → ∀ g, Summable (fun n => ⟪ψ n, g⟫_ℝ ^ 2 / σ n) → ∀ r,
        ‖g - trunc ψ r g‖ ^ 2 ≤ σ r * ∑' n, ⟪ψ n, g⟫_ℝ ^ 2 / σ n ∧ σ r ≤ C * q ^ r := by
  obtain ⟨C, q, h0, h1, h2⟩ := sigma_le_geometric hk (Real.log_lt_log hε hY) 1
  obtain ⟨hc, -, hp⟩ := opK_compact hk hε hY
  refine ⟨C, q, h0, h1, fun he g hg r =>
    ⟨he.norm_sub_trunc_le hc (eq_zero_of_form_pos hp) hg r, ?_⟩⟩
  rw [(opK_hierarchy hk hε hY he).1]
  exact h2 r

end EichlerKernel
