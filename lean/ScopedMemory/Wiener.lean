/-
"Scoped Spectral Memory", Proposition 5.1(c) and the formula after it: the best `λ`.

The coefficient `c_n` on `ψ_n` has mean zero and variance `τ² σ_n`, and it is observed with an error
of mean zero and variance `ν²` that is uncorrelated with it. With the multiplier `f` the mean-square
error is `(1 - f)² τ² σ_n + f² ν²`, which is smallest at `f = σ_n / (σ_n + ν²/τ²)`. This is the
fidelity `F_n` for `λ* = ν²/τ²`, the same `λ` for all `n`. For a scope whose units have the noise
variance `s²` per mode the average of the units has the error variance `s² / N_eff`, and
`λ* = s² / (τ² N_eff)`. The last part of the file proves that `N_eff` increases with `k`, so the
best `λ` decreases, and that a scope with at least `M` effective units has a weight
`k > 2 - log((M+1)/(M-1)) / (α Δt)` (Section 5.2).
-/
import ScopedMemory.Tradeoff
import GroundState.Convergence

namespace ScopedMemory

open MeasureTheory EichlerKernel Finset

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The mean-square error with the multiplier `f`: `(1 - f)² E‖c‖² + f² E‖e‖²`. -/
theorem mse_eq {c e : Ω → E} (hc : MemLp c 2 P) (he : MemLp e 2 P)
    (hce : ∫ ω, inner ℝ (c ω) (e ω) ∂P = 0) (f : ℝ) :
    ∫ ω, ‖f • (c ω + e ω) - c ω‖ ^ 2 ∂P =
      (1 - f) ^ 2 * ∫ ω, ‖c ω‖ ^ 2 ∂P + f ^ 2 * ∫ ω, ‖e ω‖ ^ 2 ∂P := by
  have h1 := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).1 hc
  have h2 := (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).1 he
  have h3 := GroundState.integrable_inner hc he
  have key : ∀ ω, ‖f • (c ω + e ω) - c ω‖ ^ 2 = (1 - f) ^ 2 * ‖c ω‖ ^ 2 + f ^ 2 * ‖e ω‖ ^ 2 +
      2 * f * (f - 1) * inner ℝ (c ω) (e ω) := by
    intro ω
    have h4 : f • (c ω + e ω) - c ω = (f - 1) • c ω + f • e ω := by module
    rw [h4, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  simp_rw [key]
  have h12 : Integrable (fun ω => (1 - f) ^ 2 * ‖c ω‖ ^ 2 + f ^ 2 * ‖e ω‖ ^ 2) P :=
    (h1.const_mul _).add (h2.const_mul _)
  rw [integral_add h12 (h3.const_mul _), integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hce, mul_zero, add_zero]

/-- The best multiplier for one mode, with values in any real inner product space: if `E‖c‖² = τ² σ`
and `E‖e‖² = ν²`, the mean-square error is smallest exactly at `f = σ / (σ + ν²/τ²)`. -/
theorem mse_le {c e : Ω → E} {σ τ ν : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hc : MemLp c 2 P)
    (he : MemLp e 2 P) (hcv : ∫ ω, ‖c ω‖ ^ 2 ∂P = τ ^ 2 * σ) (hev : ∫ ω, ‖e ω‖ ^ 2 ∂P = ν ^ 2)
    (hce : ∫ ω, inner ℝ (c ω) (e ω) ∂P = 0) (f : ℝ) :
    ∫ ω, ‖fid σ (ν ^ 2 / τ ^ 2) • (c ω + e ω) - c ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖f • (c ω + e ω) - c ω‖ ^ 2 ∂P ∧
      (∫ ω, ‖f • (c ω + e ω) - c ω‖ ^ 2 ∂P =
        ∫ ω, ‖fid σ (ν ^ 2 / τ ^ 2) • (c ω + e ω) - c ω‖ ^ 2 ∂P ↔
          f = fid σ (ν ^ 2 / τ ^ 2)) := by
  rw [mse_eq hc he hce, mse_eq hc he hce, hcv, hev]
  have h4 : 0 < τ ^ 2 * σ + ν ^ 2 := by positivity
  have h5 : fid σ (ν ^ 2 / τ ^ 2) = τ ^ 2 * σ / (τ ^ 2 * σ + ν ^ 2) := by
    rw [fid]; field_simp
  have h6 : (1 - f) ^ 2 * (τ ^ 2 * σ) + f ^ 2 * ν ^ 2 - ((1 - fid σ (ν ^ 2 / τ ^ 2)) ^ 2 *
      (τ ^ 2 * σ) + fid σ (ν ^ 2 / τ ^ 2) ^ 2 * ν ^ 2) =
      (τ ^ 2 * σ + ν ^ 2) * (f - fid σ (ν ^ 2 / τ ^ 2)) ^ 2 := by
    rw [h5]; field_simp; ring
  constructor
  · have := mul_nonneg h4.le (sq_nonneg (f - fid σ (ν ^ 2 / τ ^ 2)))
    linarith
  · constructor
    · intro h
      rw [h, sub_self, eq_comm] at h6
      have h7 := (mul_eq_zero.1 h6).resolve_left h4.ne'
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7)
    · rintro rfl; rfl

variable (s : Scope)

/-- **Proposition 5.1(c), optimum.** The coefficients `c_n` on the modes of a scope have mean zero
and variance `τ² σ_n`, and they are observed with errors `e_n` of mean zero and variance `ν²`, where
`e_n` is uncorrelated with `c_n`. If `λ = ν²/τ²`, the fidelities `F_n` are, for every mode `n` at
once, the multipliers with the smallest mean-square error: any other choice `f_n` of a multiplier
for the mode `n` has a larger error. -/
theorem Scope.optimal_lam [IsProbabilityMeasure P] {τ ν : ℝ} (hτ : 0 < τ)
    (hlam : s.lam = ν ^ 2 / τ ^ 2) {c e : ℕ → Ω → ℝ} (hc : ∀ n, MemLp (c n) 2 P)
    (he : ∀ n, MemLp (e n) 2 P) (hc0 : ∀ n, ∫ ω, c n ω ∂P = 0) (he0 : ∀ n, ∫ ω, e n ω ∂P = 0)
    (hcv : ∀ n, ProbabilityTheory.variance (c n) P = τ ^ 2 * s.σ n)
    (hev : ∀ n, ProbabilityTheory.variance (e n) P = ν ^ 2)
    (hce : ∀ n, ProbabilityTheory.covariance (c n) (e n) P = 0) (f : ℕ → ℝ) (n : ℕ) :
    ∫ ω, (s.F n * (c n ω + e n ω) - c n ω) ^ 2 ∂P ≤
        ∫ ω, (f n * (c n ω + e n ω) - c n ω) ^ 2 ∂P ∧
      (f n ≠ s.F n → ∫ ω, (s.F n * (c n ω + e n ω) - c n ω) ^ 2 ∂P <
        ∫ ω, (f n * (c n ω + e n ω) - c n ω) ^ 2 ∂P) := by
  have h : f n ≠ s.F n → ∫ ω, (s.F n * (c n ω + e n ω) - c n ω) ^ 2 ∂P <
      ∫ ω, (f n * (c n ω + e n ω) - c n ω) ^ 2 ∂P := by
    intro hf
    rw [F, hlam] at hf ⊢
    exact wiener_optimum (s.eigenSeq.pos n) hτ (hc n) (he n) (hc0 n) (he0 n) (hcv n) (hev n)
      (hce n) hf
  refine ⟨?_, h⟩
  by_cases hf : f n = s.F n
  · rw [hf]
  · exact (h hf).le

/-! ### The noise of the units -/

/-- The effective sample size `N_eff = 1 / ∑ w_j²` of the weights of a scope. -/
noncomputable def Scope.neff (α : ℝ) (age : ℕ → ℝ) (N : ℕ) : ℝ :=
  1 / ∑ j ∈ range N, s.weight α age N j ^ 2

/-- **The formula after Proposition 5.1**, `λ* = s² / (τ² N_eff)`. For every mode `n` the unit `j`,
counted from the newest one, shows the coefficient `c_n + η_{n,N-1-j} ∈ ℝ^d`. The true coefficient
`c_n` has `E‖c_n‖² = τ² σ_n`. The noise has mean zero and variance `sd²`, and it is uncorrelated
between units and with `c_n`. The scope averages the units with its Petersson weights. If
`λ = sd² / (τ² N_eff)`, the multipliers `F_n` have the smallest mean-square error for every mode at
once. -/
theorem Scope.optimal_lam_units {d : ℕ} {τ sd α : ℝ} {age : ℕ → ℝ} {N : ℕ} (hN : N ≠ 0) (hτ : 0 < τ)
    (hlam : s.lam = sd ^ 2 / (τ ^ 2 * s.neff α age N)) {c : ℕ → Ω → Vec d}
    {η : ℕ → ℕ → Ω → Vec d} (hc : ∀ n, MemLp (c n) 2 P)
    (hη : ∀ n, GroundState.IsNoise P (η n) sd)
    (hcv : ∀ n, ∫ ω, ‖c n ω‖ ^ 2 ∂P = τ ^ 2 * s.σ n)
    (hce : ∀ n j, ∫ ω, inner ℝ (c n ω) (η n j ω) ∂P = 0) (f : ℕ → ℝ) (n : ℕ) :
    ∫ ω, ‖s.F n • ∑ j ∈ range N, s.weight α age N j • (c n ω + η n (N - 1 - j) ω) - c n ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖f n • ∑ j ∈ range N, s.weight α age N j • (c n ω + η n (N - 1 - j) ω) -
          c n ω‖ ^ 2 ∂P ∧
      (∫ ω, ‖f n • ∑ j ∈ range N, s.weight α age N j • (c n ω + η n (N - 1 - j) ω) -
          c n ω‖ ^ 2 ∂P =
        ∫ ω, ‖s.F n • ∑ j ∈ range N, s.weight α age N j • (c n ω + η n (N - 1 - j) ω) -
          c n ω‖ ^ 2 ∂P ↔ f n = s.F n) := by
  have hw := s.weight_spec α age hN
  set e : Ω → Vec d := fun ω => ∑ j ∈ range N, s.weight α age N j • η n (N - 1 - j) ω with he
  have h1 : ∀ ω, ∑ j ∈ range N, s.weight α age N j • (c n ω + η n (N - 1 - j) ω) = c n ω + e ω := by
    intro ω
    simp only [smul_add, sum_add_distrib, ← sum_smul, hw.2, one_smul, he]
  simp_rw [h1]
  have h2 : MemLp e 2 P := GroundState.memLp_noise (hη n) _ N
  have h3 : ∫ ω, ‖e ω‖ ^ 2 ∂P = sd ^ 2 / s.neff α age N :=
    GroundState.integral_norm_sq_noise (hη n) _ N
  have h4 : ∫ ω, inner ℝ (c n ω) (e ω) ∂P = 0 := by
    have h5 : ∀ ω, inner ℝ (c n ω) (e ω) =
        ∑ j ∈ range N, s.weight α age N j * inner ℝ (c n ω) (η n (N - 1 - j) ω) := by
      intro ω
      simp only [he, _root_.inner_sum, real_inner_smul_right]
    simp_rw [h5]
    rw [integral_finsetSum _ fun j _ =>
      (GroundState.integrable_inner (hc n) ((hη n).memLp _)).const_mul _]
    exact sum_eq_zero fun j _ => by rw [integral_const_mul, hce, mul_zero]
  have h5 : 0 < s.neff α age N := one_div_pos.2 (sum_pos (fun j _ => pow_pos (hw.1 j) 2)
    (nonempty_range_iff.2 hN))
  have h6 : √(sd ^ 2 / s.neff α age N) ^ 2 = sd ^ 2 / s.neff α age N :=
    Real.sq_sqrt (div_nonneg (sq_nonneg _) h5.le)
  have h7 := mse_le (s.eigenSeq.pos n) hτ (hc n) h2 (hcv n) (h3.trans h6.symm) h4 (f n)
  have h8 : fid (s.σ n) (√(sd ^ 2 / s.neff α age N) ^ 2 / τ ^ 2) = s.F n := by
    rw [h6, F, hlam]; congr 1; field_simp
  rwa [h8] at h7

end

/-! ### The effective sample size increases with `k` -/

/-- `N_eff = S (1 + ρ) / (2 - (1 - ρ) S)` for the weights `ρ^j`, with `S = ∑ ρ^j`. -/
lemma neff_pow_eq {ρ : ℝ} (h0 : 0 < ρ) {N : ℕ} (hN : N ≠ 0) :
    0 < 2 - (1 - ρ) * ∑ j ∈ range N, ρ ^ j ∧ GroundState.neff (fun j => ρ ^ j) N =
      (∑ j ∈ range N, ρ ^ j) * (1 + ρ) / (2 - (1 - ρ) * ∑ j ∈ range N, ρ ^ j) := by
  have key : ∀ n : ℕ, (1 + ρ) * ∑ j ∈ range n, (ρ ^ j) ^ 2 =
      (∑ j ∈ range n, ρ ^ j) * (2 - (1 - ρ) * ∑ j ∈ range n, ρ ^ j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : (∑ j ∈ range n, ρ ^ j) * (1 - ρ) = 1 - ρ ^ n := geom_sum_mul_neg ρ n
      rw [sum_range_succ, sum_range_succ, mul_add, ih]
      linear_combination (2 * ρ ^ n) * h2
  have hS : 0 < ∑ j ∈ range N, ρ ^ j := GroundState.sum_pow_pos h0 hN
  have hQ : 0 < ∑ j ∈ range N, (ρ ^ j) ^ 2 :=
    sum_pos (fun j _ => by positivity) (nonempty_range_iff.2 hN)
  have h1 : 0 < 2 - (1 - ρ) * ∑ j ∈ range N, ρ ^ j := by
    have h2 : 0 < (∑ j ∈ range N, ρ ^ j) * (2 - (1 - ρ) * ∑ j ∈ range N, ρ ^ j) := by
      rw [← key]; exact mul_pos (by linarith) hQ
    exact pos_of_mul_pos_right h2 hS.le
  refine ⟨h1, ?_⟩
  rw [GroundState.neff_eq, div_eq_div_iff hQ.ne' h1.ne']
  linear_combination (-(∑ j ∈ range N, ρ ^ j)) * key N

/-- With one more unit, `f_{N+1} = (f_N + 1) / (1 + t² f_N)` for `f_N = N_eff` and
`t = (1 - ρ) / (1 + ρ)`. -/
lemma neff_pow_succ {ρ : ℝ} (h0 : 0 < ρ) {N : ℕ} (hN : N ≠ 0) :
    GroundState.neff (fun j => ρ ^ j) (N + 1) =
      (GroundState.neff (fun j => ρ ^ j) N + 1) /
        (1 + ((1 - ρ) / (1 + ρ)) ^ 2 * GroundState.neff (fun j => ρ ^ j) N) := by
  obtain ⟨h1, h2⟩ := neff_pow_eq h0 hN
  obtain ⟨h3, h4⟩ := neff_pow_eq h0 N.succ_ne_zero
  have hS : 0 < ∑ j ∈ range N, ρ ^ j := GroundState.sum_pow_pos h0 hN
  rw [h4, h2]
  rw [geom_sum_succ] at h3 ⊢
  set S := ∑ j ∈ range N, ρ ^ j
  have h5 : 0 < 1 + ρ := by linarith
  have h6 : 1 + ((1 - ρ) / (1 + ρ)) ^ 2 * (S * (1 + ρ) / (2 - (1 - ρ) * S)) =
      2 * (2 - (1 - ρ) * (ρ * S + 1)) / ((1 + ρ) * (2 - (1 - ρ) * S)) := by
    field_simp
    ring
  have h7 : S * (1 + ρ) / (2 - (1 - ρ) * S) + 1 = 2 * (ρ * S + 1) / (2 - (1 - ρ) * S) := by
    rw [div_add_one h1.ne']
    congr 1; ring
  rw [h6, h7, div_div_div_eq, div_eq_div_iff h3.ne' (by positivity)]
  ring

/-- `N_eff` of the weights `ρ^j`, `j < N`, is strictly increasing in `ρ` on `(0, 1]` for
`N ≥ 2`. -/
theorem neff_pow_strictMono {ρ ρ' : ℝ} (h0 : 0 < ρ) (h : ρ < ρ') (h1 : ρ' ≤ 1) {N : ℕ}
    (hN : 2 ≤ N) :
    GroundState.neff (fun j => ρ ^ j) N < GroundState.neff (fun j => ρ' ^ j) N := by
  have hpos : ∀ {r : ℝ}, 0 < r → ∀ {n : ℕ}, n ≠ 0 → 0 < GroundState.neff (fun j => r ^ j) n := by
    intro r hr n hn
    rw [GroundState.neff_eq]
    exact div_pos (pow_pos (GroundState.sum_pow_pos hr hn) 2)
      (sum_pos (fun j _ => by positivity) (nonempty_range_iff.2 hn))
  have h0' := h0.trans h
  have ht : (1 - ρ') / (1 + ρ') < (1 - ρ) / (1 + ρ) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have ht0 : 0 ≤ (1 - ρ') / (1 + ρ') := div_nonneg (by linarith) (by linarith)
  have ht1 : (1 - ρ') / (1 + ρ') < 1 := by rw [div_lt_one (by linarith)]; linarith
  have step : ∀ {n : ℕ}, n ≠ 0 →
      GroundState.neff (fun j => ρ ^ j) n ≤ GroundState.neff (fun j => ρ' ^ j) n →
      GroundState.neff (fun j => ρ ^ j) (n + 1) < GroundState.neff (fun j => ρ' ^ j) (n + 1) := by
    intro n hn hle
    rw [neff_pow_succ h0 hn, neff_pow_succ h0' hn]
    have p1 := hpos h0 hn
    have p2 := hpos h0' hn
    set f := GroundState.neff (fun j => ρ ^ j) n
    set f' := GroundState.neff (fun j => ρ' ^ j) n
    set t := (1 - ρ) / (1 + ρ)
    set t' := (1 - ρ') / (1 + ρ')
    have h2 : 0 < t ^ 2 - t' ^ 2 := sub_pos.2 (pow_lt_pow_left₀ ht ht0 two_ne_zero)
    have h3 : 0 < 1 - t' ^ 2 := sub_pos.2 (pow_lt_one₀ ht0 ht1 two_ne_zero)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 : 0 ≤ (f' - f) * (1 - t' ^ 2) := mul_nonneg (sub_nonneg.2 hle) h3.le
    have h5 : 0 < (t ^ 2 - t' ^ 2) * (f * f' + f) := by positivity
    nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by lia⟩
  refine step (by lia) ?_
  induction m with
  | zero => simp [GroundState.neff_eq]
  | succ m ih => exact (step (by lia) (ih (by lia))).le

lemma Scope.neff_spaced (s : Scope) (α Δt : ℝ) (N : ℕ) : s.neff α (spaced Δt) N =
    GroundState.neff (fun j => GroundState.ratio α Δt s.k ^ j) N := by
  rw [neff, GroundState.neff]
  congr 1
  exact sum_congr rfl fun j _ => by rw [weight_spaced]; rfl

/-- **The weight that a scope needs** (Section 5.2). If any number `N` of equally spaced units has
an effective sample size of at least `M > 1`, then `k > 2 - (α Δt)⁻¹ log((M+1)/(M-1))`. -/
theorem Scope.lt_k_of_le_neff (s : Scope) {α Δt M : ℝ} {N : ℕ} (hα : 0 < α) (hΔ : 0 < Δt)
    (hM : 1 < M) (h : M ≤ s.neff α (spaced Δt) N) :
    2 - 1 / (α * Δt) * Real.log ((M + 1) / (M - 1)) < s.k := by
  rcases lt_or_ge s.k 2 with hk | hk
  · have hN : N ≠ 0 := by
      rintro rfl
      simp only [neff, range_zero, sum_empty, div_zero] at h
      linarith
    have h0 := GroundState.ratio_pos α Δt s.k
    have h1 := GroundState.ratio_lt_one hα hΔ hk
    rw [neff_spaced, GroundState.neff_pow h0 h1.ne hN] at h
    have h2 : 0 < GroundState.ratio α Δt s.k ^ N := pow_pos h0 N
    have h3 : M < GroundState.neffLim α Δt s.k := by
      refine h.trans_lt (mul_lt_of_lt_one_right (div_pos (by linarith) (by linarith)) ?_)
      rw [div_lt_one (by linarith)]; linarith
    obtain ⟨M', h4, h5⟩ := exists_between h3
    exact (GroundState.kMin_strictMonoOn hα hΔ hM (hM.trans h4) h4).trans_le
      ((GroundState.le_neffLim_iff hα hΔ hk (hM.trans h4)).1 h5.le)
  · exact (GroundState.kMin_lt_two hα hΔ hM).trans_le hk

variable {s s' : Scope}

/-- **Raising `k` raises `N_eff`, and it lowers the best `λ`** (the discussion after
Proposition 5.1). For `N ≥ 2` equally spaced units, `α, Δt > 0`, `k < k' ≤ 2` and the same `s` and
`τ`, `N_eff(k) < N_eff(k')` and `s² / (τ² N_eff(k')) < s² / (τ² N_eff(k))`. -/
theorem Scope.neff_strictMono {α Δt τ sd : ℝ} {N : ℕ} (hα : 0 < α) (hΔ : 0 < Δt) (hN : 2 ≤ N)
    (h : s.k < s'.k) (h2 : s'.k ≤ 2) (hτ : 0 < τ) (hsd : 0 < sd) :
    s.neff α (spaced Δt) N < s'.neff α (spaced Δt) N ∧
      sd ^ 2 / (τ ^ 2 * s'.neff α (spaced Δt) N) < sd ^ 2 / (τ ^ 2 * s.neff α (spaced Δt) N) := by
  have h3 : s.neff α (spaced Δt) N < s'.neff α (spaced Δt) N := by
    rw [neff_spaced, neff_spaced]
    refine neff_pow_strictMono (Real.exp_pos _) (ratio_lt (mul_pos hα hΔ) h) ?_ hN
    rw [Real.exp_le_one_iff]
    have := mul_nonneg (mul_nonneg hα.le (sub_nonneg.2 h2)) hΔ.le
    linarith
  have h4 : 0 < s.neff α (spaced Δt) N := one_div_pos.2 (sum_pos
    (fun j _ => pow_pos ((s.weight_spec α _ (by lia)).1 j) 2) (nonempty_range_iff.2 (by lia)))
  refine ⟨h3, div_lt_div_of_pos_left (by positivity) (by positivity) ?_⟩
  exact mul_lt_mul_of_pos_left h3 (by positivity)

end ScopedMemory
