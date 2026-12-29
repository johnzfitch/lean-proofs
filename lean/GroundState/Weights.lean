/-
"Ground-State Absoluteness", the deterministic part: the weights of sessions equally
spaced in time, the effective sample size, inertia, and the smallest admissible `k`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Field

namespace GroundState

open Finset Filter Topology

/-! ### Weights -/

/-- The recency `y_j = e^{-α j Δt}` of the session that is `j` steps old. -/
noncomputable def recency (α Δt : ℝ) (j : ℕ) : ℝ := Real.exp (-(α * j * Δt))

/-- The Petersson weight `W_j = y_j^{2-k}`, before normalization. -/
noncomputable def petersson (α Δt k : ℝ) (j : ℕ) : ℝ := recency α Δt j ^ (2 - k)

/-- The ratio `ρ = e^{-α(2-k)Δt}` of successive weights. -/
noncomputable def ratio (α Δt k : ℝ) : ℝ := Real.exp (-(α * (2 - k) * Δt))

lemma petersson_eq (α Δt k : ℝ) : petersson α Δt k = fun j => ratio α Δt k ^ j := by
  funext j
  rw [petersson, recency, ratio, ← Real.exp_mul, ← Real.exp_nat_mul]
  congr 1; ring

lemma ratio_two (α Δt : ℝ) : ratio α Δt 2 = 1 := by simp [ratio]

lemma ratio_pos (α Δt k : ℝ) : 0 < ratio α Δt k := Real.exp_pos _

lemma ratio_lt_one {α Δt k : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2) : ratio α Δt k < 1 := by
  rw [ratio, Real.exp_lt_one_iff]
  have : 0 < α * (2 - k) * Δt := by have := sub_pos.2 hk; positivity
  linarith

/-- The normalized weight `w_j = W_j / S_N`. -/
noncomputable def weight (W : ℕ → ℝ) (N j : ℕ) : ℝ := W j / ∑ i ∈ range N, W i

lemma sum_weight {W : ℕ → ℝ} {N : ℕ} (h : ∑ i ∈ range N, W i ≠ 0) :
    ∑ j ∈ range N, weight W N j = 1 := by
  simp only [weight]
  rw [← sum_div, div_self h]

lemma sum_pow_pos {ρ : ℝ} (h0 : 0 < ρ) {N : ℕ} (hN : N ≠ 0) : 0 < ∑ i ∈ range N, ρ ^ i :=
  sum_pos (fun _ _ => pow_pos h0 _) (nonempty_range_iff.2 hN)

/-! ### Effective sample size -/

/-- The effective sample size `N_eff = 1 / ∑ w_j²`. -/
noncomputable def neff (W : ℕ → ℝ) (N : ℕ) : ℝ := 1 / ∑ j ∈ range N, weight W N j ^ 2

lemma neff_eq (W : ℕ → ℝ) (N : ℕ) :
    neff W N = (∑ j ∈ range N, W j) ^ 2 / ∑ j ∈ range N, W j ^ 2 := by
  simp only [neff, weight, div_pow]
  rw [← sum_div, one_div_div]

/-- Effective sample size, (a): for `k = 2` it is the number of sessions. -/
theorem neff_two (α Δt : ℝ) (N : ℕ) : neff (petersson α Δt 2) N = N := by
  rw [petersson_eq, ratio_two, neff_eq]
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    field_simp

/-- The exact value for geometric weights, from the proof of (c). It holds for any ratio
other than `1`, so for `k > 2` as well. -/
theorem neff_pow {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≠ 1) {N : ℕ} (hN : N ≠ 0) :
    neff (fun j => ρ ^ j) N = (1 + ρ) / (1 - ρ) * ((1 - ρ ^ N) / (1 + ρ ^ N)) := by
  have hs : ∑ j ∈ range N, (ρ ^ j) ^ 2 = ((ρ ^ 2) ^ N - 1) / (ρ ^ 2 - 1) := by
    have h2 : ρ ^ 2 ≠ 1 := fun h => h1 ((pow_eq_one_iff_of_nonneg h0.le two_ne_zero).1 h)
    rw [← geom_sum_eq h2]
    exact sum_congr rfl fun j _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  have hN1 : ρ ^ N ≠ 1 := fun h => h1 ((pow_eq_one_iff_of_nonneg h0.le hN).1 h)
  rw [neff_eq, hs, geom_sum_eq h1, ← pow_mul, mul_comm 2 N, pow_mul]
  have ht : 0 < ρ ^ N := pow_pos h0 N
  generalize ρ ^ N = t at *
  have a1 : ρ - 1 ≠ 0 := sub_ne_zero.2 h1
  have a2 : t - 1 ≠ 0 := sub_ne_zero.2 hN1
  have a3 : 1 - ρ ≠ 0 := sub_ne_zero.2 h1.symm
  have a4 : 1 + t ≠ 0 := by positivity
  have a5 : t ^ 2 - 1 ≠ 0 := by
    have : t ^ 2 - 1 = (t - 1) * (1 + t) := by ring
    rw [this]; exact mul_ne_zero a2 a4
  have a6 : ρ ^ 2 - 1 = (ρ - 1) * (1 + ρ) := by ring
  have a7 : 1 + ρ ≠ 0 := by positivity
  rw [a6]
  field_simp
  ring

/-- The limit `N_eff^∞(k) = (1 + ρ)/(1 - ρ)`. -/
noncomputable def neffLim (α Δt k : ℝ) : ℝ := (1 + ratio α Δt k) / (1 - ratio α Δt k)

lemma tendsto_neff_pow {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Tendsto (neff fun j => ρ ^ j) atTop (𝓝 ((1 + ρ) / (1 - ρ))) := by
  have ht : Tendsto (fun N : ℕ => ρ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1
  have h2 : Tendsto (fun N : ℕ => (1 + ρ) / (1 - ρ) * ((1 - ρ ^ N) / (1 + ρ ^ N))) atTop
      (𝓝 ((1 + ρ) / (1 - ρ) * ((1 - 0) / (1 + 0)))) :=
    ((ht.const_sub 1).div (ht.const_add 1) (by norm_num)).const_mul _
  simp only [sub_zero, add_zero, div_one, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  exact (neff_pow h0 h1.ne hN).symm

/-- Effective sample size, (b): for `k < 2` it tends to `(1 + ρ)/(1 - ρ)`. -/
theorem tendsto_neff {α Δt k : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2) :
    Tendsto (neff (petersson α Δt k)) atTop (𝓝 (neffLim α Δt k)) := by
  rw [petersson_eq]
  exact tendsto_neff_pow (ratio_pos _ _ _) (ratio_lt_one hα hΔ hk)

/-- The last remark of the section on `k`: for `k > 2` the effective sample size
saturates again, at `(ρ + 1)/(ρ - 1)`. -/
theorem tendsto_neff_of_two_lt {α Δt k : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : 2 < k) :
    Tendsto (neff (petersson α Δt k)) atTop
      (𝓝 ((ratio α Δt k + 1) / (ratio α Δt k - 1))) := by
  rw [petersson_eq]
  have h0 := ratio_pos α Δt k
  have h1 : 1 < ratio α Δt k := by
    rw [ratio, Real.one_lt_exp_iff]
    have : 0 < α * (k - 2) * Δt := by have := sub_pos.2 hk; positivity
    linarith
  generalize ratio α Δt k = ρ at *
  have hi := tendsto_neff_pow (inv_pos.2 h0) (inv_lt_one_of_one_lt₀ h1)
  have e : (1 + ρ⁻¹) / (1 - ρ⁻¹) = (ρ + 1) / (ρ - 1) := by
    have : ρ - 1 ≠ 0 := by linarith
    field_simp
  rw [e] at hi
  refine hi.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [neff_pow (inv_pos.2 h0) (inv_lt_one_of_one_lt₀ h1).ne hN, neff_pow h0 h1.ne' hN, e]
  have h2 : 1 < ρ ^ N := one_lt_pow₀ h1 hN
  rw [inv_pow]
  generalize ρ ^ N = t at *
  have b1 : ρ - 1 ≠ 0 := by linarith
  have b2 : 1 - ρ ≠ 0 := by linarith
  have b3 : t + 1 ≠ 0 := by linarith
  have b4 : 1 + t ≠ 0 := by linarith
  have b5 : t ≠ 0 := by linarith
  field_simp
  ring

/-- Effective sample size, (c): 90% of the limit is reached exactly from
`log 19 / (α (2-k) Δt)` sessions on. -/
theorem saturation {α Δt k : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2) {N : ℕ} (hN : N ≠ 0) :
    9 / 10 * neffLim α Δt k ≤ neff (petersson α Δt k) N ↔
      Real.log 19 / (α * (2 - k) * Δt) ≤ N := by
  have h0 := ratio_pos α Δt k
  have h1 := ratio_lt_one hα hΔ hk
  have hc : 0 < α * (2 - k) * Δt := by have := sub_pos.2 hk; positivity
  have ht : ratio α Δt k ^ N = Real.exp (-(α * (2 - k) * Δt * N)) := by
    rw [ratio, ← Real.exp_nat_mul]; congr 1; ring
  have hL : 0 < neffLim α Δt k := div_pos (by linarith) (by linarith)
  rw [petersson_eq, neff_pow h0 h1.ne hN, ← neffLim, mul_comm (9 / 10 : ℝ),
    mul_le_mul_iff_right₀ hL, ht, div_le_iff₀ hc]
  have he := Real.exp_pos (-(α * (2 - k) * Δt * N))
  rw [le_div_iff₀ (by linarith)]
  have h19 : Real.exp (-(α * (2 - k) * Δt * N)) ≤ 1 / 19 ↔
      Real.log 19 ≤ N * (α * (2 - k) * Δt) := by
    rw [← Real.le_log_iff_exp_le (by norm_num), one_div, Real.log_inv, neg_le_neg_iff, mul_comm]
  rw [← h19]
  constructor <;> intro h <;> linarith

/-! ### Inertia -/

/-- The inertia `I_N = 1 - w_new` after `N` sessions, once the next one has arrived. -/
noncomputable def inertia (W : ℕ → ℝ) (N : ℕ) : ℝ := 1 - weight W (N + 1) 0

/-- Inertia, (a): for `k = 2` it is `N/(N+1)`. -/
theorem inertia_two (α Δt : ℝ) (N : ℕ) : inertia (petersson α Δt 2) N = N / (N + 1) := by
  rw [petersson_eq, ratio_two, inertia, weight]
  have : (N : ℝ) + 1 ≠ 0 := by positivity
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  field_simp
  ring

/-- Inertia, (b): for `k < 2` it tends to `ρ`, and the new session always keeps a weight of
at least `1 - ρ > 0`. -/
theorem inertia_lt_two {α Δt k : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2) :
    Tendsto (inertia (petersson α Δt k)) atTop (𝓝 (ratio α Δt k)) ∧ 0 < 1 - ratio α Δt k ∧
      ∀ N, 1 - ratio α Δt k ≤ weight (petersson α Δt k) (N + 1) 0 := by
  have h0 := ratio_pos α Δt k
  have h1 := ratio_lt_one hα hΔ hk
  rw [petersson_eq]
  generalize ratio α Δt k = ρ at *
  have hw : ∀ N : ℕ, weight (fun j => ρ ^ j) (N + 1) 0 = (1 - ρ) / (1 - ρ ^ (N + 1)) := by
    intro N
    rw [weight, geom_sum_eq h1.ne, pow_zero, one_div_div, ← neg_div_neg_eq, neg_sub, neg_sub]
  refine ⟨?_, by linarith, fun N => ?_⟩
  · have ht : Tendsto (fun N : ℕ => ρ ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun N : ℕ => 1 - (1 - ρ) / (1 - ρ ^ (N + 1))) atTop
        (𝓝 (1 - (1 - ρ) / (1 - 0))) :=
      (tendsto_const_nhds.div (ht.const_sub 1) (by norm_num)).const_sub 1
    have e : 1 - (1 - ρ) / (1 - 0) = ρ := by ring
    rw [e] at h2
    exact h2.congr fun N => by rw [inertia, hw]
  · rw [hw]
    have h3 : 0 < ρ ^ (N + 1) := pow_pos h0 _
    have h4 : ρ ^ (N + 1) < 1 := pow_lt_one₀ h0.le h1 N.succ_ne_zero
    rw [le_div_iff₀ (by linarith)]
    nlinarith

/-! ### The smallest admissible `k` -/

/-- `k_min(M) = 2 - log((M+1)/(M-1)) / (α Δt)`. -/
noncomputable def kMin (α Δt M : ℝ) : ℝ := 2 - 1 / (α * Δt) * Real.log ((M + 1) / (M - 1))

/-- The limit of the effective sample size is at least `M` exactly when `k ≥ k_min(M)`. For
`k = 2` the effective sample size is unbounded, and `kMin_lt_two` covers that case. -/
theorem le_neffLim_iff {α Δt k M : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2) (hM : 1 < M) :
    M ≤ neffLim α Δt k ↔ kMin α Δt M ≤ k := by
  have h0 := ratio_pos α Δt k
  have h1 := ratio_lt_one hα hΔ hk
  have hM1 : 0 < M - 1 := by linarith
  have hM2 : 0 < M + 1 := by linarith
  have hαΔ : 0 < α * Δt := by positivity
  have s1 : M ≤ neffLim α Δt k ↔ (M - 1) / (M + 1) ≤ ratio α Δt k := by
    rw [neffLim, le_div_iff₀ (by linarith), div_le_iff₀ hM2]
    constructor <;> intro h <;> nlinarith
  have s2 : (M - 1) / (M + 1) ≤ ratio α Δt k ↔
      α * (2 - k) * Δt ≤ Real.log ((M + 1) / (M - 1)) := by
    rw [ratio, ← Real.log_le_iff_le_exp (by positivity), ← inv_div (M + 1) (M - 1), Real.log_inv,
      neg_le_neg_iff]
  have s3 : kMin α Δt M ≤ k ↔ α * (2 - k) * Δt ≤ Real.log ((M + 1) / (M - 1)) := by
    rw [kMin, sub_le_comm, one_div, ← div_eq_inv_mul, le_div_iff₀ hαΔ]
    constructor <;> intro h <;> linarith
  rw [s1, s2, s3]

lemma kMin_lt_two {α Δt M : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hM : 1 < M) : kMin α Δt M < 2 := by
  have hM1 : 0 < M - 1 := by linarith
  have : 0 < Real.log ((M + 1) / (M - 1)) :=
    Real.log_pos (by rw [lt_div_iff₀ hM1]; linarith)
  have h2 : 0 < 1 / (α * Δt) * Real.log ((M + 1) / (M - 1)) := by positivity
  rw [kMin]; linarith

/-- `k_min` is strictly increasing. -/
theorem kMin_strictMonoOn {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) :
    StrictMonoOn (kMin α Δt) (Set.Ioi 1) := by
  intro M hM M' hM' h
  simp only [Set.mem_Ioi] at hM hM'
  have a1 : 0 < M - 1 := by linarith
  have a2 : 0 < M' - 1 := by linarith
  have h2 : (M' + 1) / (M' - 1) < (M + 1) / (M - 1) := by
    rw [div_lt_div_iff₀ a2 a1]; nlinarith
  have h3 := Real.log_lt_log (by positivity) h2
  have h4 : 0 < 1 / (α * Δt) := by positivity
  simp only [kMin]
  have := mul_lt_mul_of_pos_left h3 h4
  linarith

/-- `k_min` tends to `2`. -/
theorem tendsto_kMin (α Δt : ℝ) : Tendsto (kMin α Δt) atTop (𝓝 2) := by
  have h1 : Tendsto (fun M : ℝ => (M + 1) / (M - 1)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun M : ℝ => 1 + 2 * (M - 1)⁻¹) atTop (𝓝 (1 + 2 * 0)) :=
      ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).const_mul
        2).const_add 1
    rw [mul_zero, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with M hM
    have : M - 1 ≠ 0 := by linarith
    field_simp
    ring
  have h3 : Tendsto (fun M : ℝ => Real.log ((M + 1) / (M - 1))) atTop (𝓝 0) := by
    have h4 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rwa [Real.log_one] at h4
  have h5 := (h3.const_mul (1 / (α * Δt))).const_sub 2
  rwa [mul_zero, sub_zero] at h5

/-- Monotone principle, (a): a scope with signal of size `m` and noise `σ` has limiting
relative noise at most `ε` exactly when `k ≥ k_min(σ² / (m ε)²)`. -/
theorem relative_noise_le_iff {α Δt k σ m ε : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2)
    (hσ : 0 < σ) (hm : 0 < m) (hε : 0 < ε) (hM : 1 < σ ^ 2 / (m * ε) ^ 2) :
    σ / (m * √(neffLim α Δt k)) ≤ ε ↔ kMin α Δt (σ ^ 2 / (m * ε) ^ 2) ≤ k := by
  have h0 := ratio_pos α Δt k
  have h1 := ratio_lt_one hα hΔ hk
  have hL : 0 < neffLim α Δt k := div_pos (by linarith) (by linarith)
  rw [← le_neffLim_iff hα hΔ hk hM, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have e : ε * (m * √(neffLim α Δt k)) = √(neffLim α Δt k * (m * ε) ^ 2) := by
    rw [Real.sqrt_mul hL.le, Real.sqrt_sq (by positivity)]; ring
  rw [e, Real.le_sqrt hσ.le (by positivity)]

/-! ### Modal isolation, part (d), and the filter -/

/-- Modal isolation, (d): the RKHS norm `B = ∑ ‖R_n‖²/σ_n` bounds each coefficient, and the
whole error outside mode `0`. -/
theorem kernel_mode_bound {E : Type*} [NormedAddCommGroup E] {σ : ℕ → ℝ} (hσ : ∀ n, 0 < σ n)
    (hanti : Antitone σ) {r : ℕ → E} (hB : Summable fun n => ‖r n‖ ^ 2 / σ n) :
    (∀ n, ‖r n‖ ^ 2 ≤ σ n * ∑' n, ‖r n‖ ^ 2 / σ n) ∧
      ∑' n, ‖r (n + 1)‖ ^ 2 ≤ σ 1 * ∑' n, ‖r n‖ ^ 2 / σ n := by
  have hnn : ∀ n, 0 ≤ ‖r n‖ ^ 2 / σ n := fun n => div_nonneg (sq_nonneg _) (hσ n).le
  constructor
  · intro n
    have := hB.le_tsum n fun m _ => hnn m
    rwa [div_le_iff₀' (hσ n)] at this
  · have hB1 : Summable fun n => ‖r (n + 1)‖ ^ 2 / σ (n + 1) :=
      (summable_nat_add_iff (f := fun n => ‖r n‖ ^ 2 / σ n) 1).2 hB
    have hle : ∀ n, ‖r (n + 1)‖ ^ 2 ≤ σ 1 * (‖r (n + 1)‖ ^ 2 / σ (n + 1)) := by
      intro n
      have h1 : ‖r (n + 1)‖ ^ 2 = σ (n + 1) * (‖r (n + 1)‖ ^ 2 / σ (n + 1)) := by
        have := (hσ (n + 1)).ne'
        field_simp
      calc ‖r (n + 1)‖ ^ 2 = σ (n + 1) * (‖r (n + 1)‖ ^ 2 / σ (n + 1)) := h1
        _ ≤ _ := mul_le_mul_of_nonneg_right (hanti (by omega)) (hnn _)
    calc ∑' n, ‖r (n + 1)‖ ^ 2 ≤ ∑' n, σ 1 * (‖r (n + 1)‖ ^ 2 / σ (n + 1)) :=
          (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle (hB1.mul_left _)).tsum_le_tsum hle
            (hB1.mul_left _)
      _ = σ 1 * ∑' n, ‖r (n + 1)‖ ^ 2 / σ (n + 1) := tsum_mul_left
      _ ≤ σ 1 * ∑' n, ‖r n‖ ^ 2 / σ n := by
          refine mul_le_mul_of_nonneg_left ?_ (hσ 1).le
          rw [hB.tsum_eq_zero_add]
          linarith [hnn 0]

/-- The Tikhonov fidelity `F_n = σ_n / (σ_n + λ)`. -/
noncomputable def fidelity (σ l : ℝ) : ℝ := σ / (σ + l)

/-- Last mode standing, (i): the filter biases mode `0` least, and a mode is above one half
exactly while `σ_n ≥ λ`. -/
theorem fidelity_order {σ₀ σ l : ℝ} (hσ : 0 < σ) (h : σ < σ₀) (hl : 0 < l) :
    1 - fidelity σ₀ l < 1 - fidelity σ l ∧ (1 / 2 ≤ fidelity σ l ↔ l ≤ σ) := by
  constructor
  · have : fidelity σ l < fidelity σ₀ l := by
      rw [fidelity, fidelity, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  · rw [fidelity, div_le_div_iff₀ (by norm_num) (by linarith)]
    constructor <;> intro h <;> linarith

end GroundState
