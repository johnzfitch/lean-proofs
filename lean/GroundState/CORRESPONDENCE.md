# Ground-State Absoluteness: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`ground-state-absoluteness`](https://github.com/johnzfitch/ground-state-absoluteness). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Definitions

```lean
-- Weights.lean
noncomputable def recency (α Δt : ℝ) (j : ℕ) : ℝ := Real.exp (-(α * j * Δt))

noncomputable def petersson (α Δt k : ℝ) (j : ℕ) : ℝ := recency α Δt j ^ (2 - k)

noncomputable def ratio (α Δt k : ℝ) : ℝ := Real.exp (-(α * (2 - k) * Δt))

noncomputable def weight (W : ℕ → ℝ) (N j : ℕ) : ℝ := W j / ∑ i ∈ range N, W i

noncomputable def neff (W : ℕ → ℝ) (N : ℕ) : ℝ := 1 / ∑ j ∈ range N, weight W N j ^ 2

noncomputable def neffLim (α Δt k : ℝ) : ℝ := (1 + ratio α Δt k) / (1 - ratio α Δt k)

noncomputable def inertia (W : ℕ → ℝ) (N : ℕ) : ℝ := 1 - weight W (N + 1) 0

noncomputable def kMin (α Δt M : ℝ) : ℝ := 2 - 1 / (α * Δt) * Real.log ((M + 1) / (M - 1))

noncomputable def fidelity (σ l : ℝ) : ℝ := σ / (σ + l)
```

```lean
-- Convergence.lean
structure IsNoise (P : Measure Ω) (η : ℕ → Ω → E) (σ : ℝ) : Prop where
  memLp : ∀ n, MemLp (η n) 2 P
  mean : ∀ n, ∫ ω, η n ω ∂P = 0
  var : ∀ n, ∫ ω, ‖η n ω‖ ^ 2 ∂P = σ ^ 2
  uncorr : ∀ m n, m ≠ n → ∫ ω, inner ℝ (η m ω) (η n ω) ∂P = 0

noncomputable def coef (W : ℕ → ℝ) (μ : E) (η : ℕ → Ω → E) (N : ℕ) (ω : Ω) : E :=
  ∑ j ∈ range N, weight W N j • (μ + η (N - 1 - j) ω)
```

## Theorem 2.1(a) to (c)

The coefficient is unbiased, its variance is `σ² ∑ w_j²`, and for `k = 2` it tends to `μ₀` in
probability.

```lean
-- Convergence.lean
-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem integral_coef [CompleteSpace E] {η : ℕ → Ω → E} {σ : ℝ} (h : IsNoise P η σ) {W : ℕ → ℝ}
    {N : ℕ} (hW : ∑ i ∈ range N, W i ≠ 0) (μ : E) : ∫ ω, coef W μ η N ω ∂P = μ

theorem variance_coef {η : ℕ → Ω → E} {σ : ℝ} (h : IsNoise P η σ) {W : ℕ → ℝ}
    {N : ℕ} (hW : ∑ i ∈ range N, W i ≠ 0) (μ : E) :
    ∫ ω, ‖coef W μ η N ω - μ‖ ^ 2 ∂P = σ ^ 2 * ∑ j ∈ range N, weight W N j ^ 2 ∧
      ∫ ω, ‖coef W μ η N ω - μ‖ ^ 2 ∂P = σ ^ 2 / neff W N

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem consistent_two {η : ℕ → Ω → E} {σ : ℝ} (h : IsNoise P η σ) (α Δt : ℝ) (μ : E) :
    TendstoInMeasure P (coef (petersson α Δt 2) μ η) atTop fun _ => μ
```

## Theorem 2.1(d)

For `k < 2`, equally spaced sessions and `σ > 0` the variance tends to `σ²/N_eff^∞ > 0`, so the
coefficient is not consistent in mean square. If the noise has the same distribution in every
session, the coefficient does not converge to `μ₀` in probability either.
`consistent_example` shows that this assumption is needed.

```lean
-- Convergence.lean
theorem tendsto_variance {η : ℕ → Ω → E} {σ : ℝ} (h : IsNoise P η σ) {α Δt k : ℝ} (hα : 0 < α)
    (hΔ : 0 < Δt) (hk : k < 2) (μ : E) :
    Tendsto (fun N => ∫ ω, ‖coef (petersson α Δt k) μ η N ω - μ‖ ^ 2 ∂P) atTop
      (𝓝 (σ ^ 2 / neffLim α Δt k)) ∧ (σ ≠ 0 → 0 < σ ^ 2 / neffLim α Δt k)

theorem consistent_example (σ : ℝ) :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (η : ℕ → ℝ → ℝ), IsNoise P η σ ∧
      ∀ α Δt k : ℝ, 0 < α → 0 < Δt → k < 2 → ∀ μ : ℝ,
        TendstoInMeasure P (coef (petersson α Δt k) μ η) atTop fun _ => μ

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem not_consistent_of_identDistrib [MeasurableSpace E] [BorelSpace E] {η : ℕ → Ω → E} {σ : ℝ}
    (h : IsNoise P η σ) (hσ : σ ≠ 0) (hid : ∀ n, IdentDistrib (η n) (η 0) P P)
    {α Δt k : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2) (μ : E) :
    ¬ TendstoInMeasure P (coef (petersson α Δt k) μ η) atTop fun _ => μ
```

## Theorem 2.3 and Remark 2.4

`N_eff = N` for `k = 2`; `N_eff → (1+ρ)/(1-ρ)` for `k < 2`, with 90% of the limit from
`log 19 / (α(2-k)Δt)` sessions on; for `k > 2` it saturates at `(ρ+1)/(ρ-1)`.

```lean
-- Weights.lean
theorem neff_two (α Δt : ℝ) (N : ℕ) : neff (petersson α Δt 2) N = N

theorem neff_pow {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≠ 1) {N : ℕ} (hN : N ≠ 0) :
    neff (fun j => ρ ^ j) N = (1 + ρ) / (1 - ρ) * ((1 - ρ ^ N) / (1 + ρ ^ N))

theorem tendsto_neff {α Δt k : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2) :
    Tendsto (neff (petersson α Δt k)) atTop (𝓝 (neffLim α Δt k))

theorem saturation {α Δt k : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2) {N : ℕ} (hN : N ≠ 0) :
    9 / 10 * neffLim α Δt k ≤ neff (petersson α Δt k) N ↔
      Real.log 19 / (α * (2 - k) * Δt) ≤ N

theorem tendsto_neff_of_two_lt {α Δt k : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : 2 < k) :
    Tendsto (neff (petersson α Δt k)) atTop
      (𝓝 ((ratio α Δt k + 1) / (ratio α Δt k - 1)))
```

## Remark 2.4, the table and the numbers after it

For daily sessions, `α Δt = 0.1`: `ρ = 0.928`, `0.951`, `0.975`, `0.990`, `1.000` and `N_eff^∞ = 27`, `40`, `80`, `200`, `∞`
for `k = 1.25`, `1.5`, `1.75`, `1.9`, `2`. At `k = 1.5` the effective sample size is within 10% of its limit after `59`
sessions. The relative noise is `σ_s/‖μ_0‖` divided by `6.3` (`k = 1.5`), `14` (`k = 1.9`) and `32` (`k = 2`, after `1000`
sessions, where `N_eff = 1000` by `neff_two`).

```lean
-- Numbers.lean
theorem table_ratio (h : α * Δt = 1 / 10) :
    |ratio α Δt 1.25 - 0.928| ≤ 0.0005 ∧ |ratio α Δt 1.5 - 0.951| ≤ 0.0005 ∧
      |ratio α Δt 1.75 - 0.975| ≤ 0.0005 ∧ |ratio α Δt 1.9 - 0.990| ≤ 0.0005 ∧
      ratio α Δt 2 = 1

theorem table_neffLim (h : α * Δt = 1 / 10) :
    |neffLim α Δt 1.25 - 27| < 0.5 ∧ |neffLim α Δt 1.5 - 40| < 0.05 ∧
      |neffLim α Δt 1.75 - 80| < 0.05 ∧ |neffLim α Δt 1.9 - 200| < 0.05

theorem saturation_59 (hα : 0 < α) (hΔ : 0 < Δt) (h : α * Δt = 1 / 10) {N : ℕ} (hN : N ≠ 0) :
    9 / 10 * neffLim α Δt 1.5 ≤ neff (petersson α Δt 1.5) N ↔ 59 ≤ N

theorem relative_noise_factors (h : α * Δt = 1 / 10) :
    |√(neffLim α Δt 1.5) - 6.3| ≤ 0.05 ∧ |√(neffLim α Δt 1.9) - 14| ≤ 0.5 ∧
      |√(neff (petersson α Δt 2) 1000) - 32| ≤ 0.5
```

## Remark 2.4, last paragraph (sessions at unequal steps)

Let `k < 2` and let successive sessions be at least `Δt` apart. Then `N_eff = (Σ W_j)²/Σ W_j² ≤ (1+ρ)/(1-ρ)` for every number of sessions, with
`ρ = e^{-α(2-k)Δt}`. In Lean `V j` is the weight of session `j`, counted from the oldest, and the assumption on the times is `V j ≤ ρ V (j+1)`.

```lean
-- NeffGaps.lean
theorem sum_older_le (hV : ∀ j, 0 ≤ V j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ j, V j ≤ ρ * V (j + 1)) (i : ℕ) :
    ∑ j ∈ range i, V j ≤ ρ / (1 - ρ) * V i

theorem sq_sum_le (hV : ∀ j, 0 ≤ V j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ j, V j ≤ ρ * V (j + 1)) (N : ℕ) :
    (∑ j ∈ range N, V j) ^ 2 ≤ (1 + ρ) / (1 - ρ) * ∑ j ∈ range N, V j ^ 2

theorem neff_le (hV : ∀ j, 0 ≤ V j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ j, V j ≤ ρ * V (j + 1)) (N : ℕ) (hQ : 0 < ∑ j ∈ range N, V j ^ 2) :
    (∑ j ∈ range N, V j) ^ 2 / ∑ j ∈ range N, V j ^ 2 ≤ (1 + ρ) / (1 - ρ)
```

## Proposition 2.6

`I_N = N/(N+1)` for `k = 2`, and `I_N → ρ` for `k < 2`.

```lean
-- Weights.lean
theorem inertia_two (α Δt : ℝ) (N : ℕ) : inertia (petersson α Δt 2) N = N / (N + 1)

theorem inertia_lt_two {α Δt k : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2) :
    Tendsto (inertia (petersson α Δt k)) atTop (𝓝 (ratio α Δt k)) ∧ 0 < 1 - ratio α Δt k ∧
      ∀ N, 1 - ratio α Δt k ≤ weight (petersson α Δt k) (N + 1) 0
```

## Remark 2.7, the two percentages

The limiting weight of the newest session is `4.9%` at `k = 1.5` and `α Δt = 0.1`. For `k = 2` a change in session `1001`
carries `0.1%` of the weight.

```lean
-- Numbers.lean
theorem newest_weights (h : α * Δt = 1 / 10) :
    |1 - ratio α Δt 1.5 - 0.049| ≤ 0.0005 ∧
      |weight (petersson α Δt 2) 1001 0 - 0.001| ≤ 0.0005
```

## Theorem 2.8(d)

`‖R_n‖² ≤ σ_n B` and `∑_{n≥1} ‖R_n‖² ≤ σ₁ B`.

```lean
-- Weights.lean
theorem kernel_mode_bound {E : Type*} [NormedAddCommGroup E] {σ : ℕ → ℝ} (hσ : ∀ n, 0 < σ n)
    (hanti : Antitone σ) {r : ℕ → E} (hB : Summable fun n => ‖r n‖ ^ 2 / σ n) :
    (∀ n, ‖r n‖ ^ 2 ≤ σ n * ∑' n, ‖r n‖ ^ 2 / σ n) ∧
      ∑' n, ‖r (n + 1)‖ ^ 2 ≤ σ 1 * ∑' n, ‖r n‖ ^ 2 / σ n
```

## Theorem 3.1

The mean-square error of the reconstruction, for any error and for per-session errors, and
its limits.

```lean
-- Convergence.lean
theorem absoluteness_any [IsProbabilityMeasure P] {η : ℕ → Ω → E} {σ : ℝ} (hσ : 0 ≤ σ)
    (h : IsNoise P η σ) {W : ℕ → ℝ} {N : ℕ} (hW : ∑ i ∈ range N, W i ≠ 0) (μ : E) {R₀ : Ω → E}
    (hR : MemLp R₀ 2 P) :
    √(∫ ω, ‖coef W μ η N ω + R₀ ω - μ‖ ^ 2 ∂P) ≤
      σ / √(neff W N) + √(∫ ω, ‖R₀ ω‖ ^ 2 ∂P)

theorem absoluteness_per_session [IsProbabilityMeasure P] [CompleteSpace E] {η ζ : ℕ → Ω → E}
    {σ τ : ℝ} (h : IsNoise P η σ) (h' : IsNoise P ζ τ)
    (hc : ∀ m n, ∫ ω, inner ℝ (η m ω) (ζ n ω) ∂P = 0) {W : ℕ → ℝ} {N : ℕ}
    (hW : ∑ i ∈ range N, W i ≠ 0) (μ β : E) :
    ∫ ω, ‖coef W μ η N ω + coef W β ζ N ω - μ‖ ^ 2 ∂P =
      ‖β‖ ^ 2 + (σ ^ 2 + τ ^ 2) / neff W N

theorem absoluteness_limits [IsProbabilityMeasure P] [CompleteSpace E] {η ζ : ℕ → Ω → E}
    {σ τ : ℝ} (h : IsNoise P η σ) (h' : IsNoise P ζ τ)
    (hc : ∀ m n, ∫ ω, inner ℝ (η m ω) (ζ n ω) ∂P = 0) {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt)
    (μ β : E) :
    Tendsto (fun N => ∫ ω, ‖coef (petersson α Δt 2) μ η N ω + coef (petersson α Δt 2) β ζ N ω
        - (μ + β)‖ ^ 2 ∂P) atTop (𝓝 0) ∧
    ∀ k < 2, Tendsto (fun N => ∫ ω, ‖coef (petersson α Δt k) μ η N ω
        + coef (petersson α Δt k) β ζ N ω - μ‖ ^ 2 ∂P) atTop
      (𝓝 (‖β‖ ^ 2 + (σ ^ 2 + τ ^ 2) / neffLim α Δt k))
```

## Corollary 3.2

The mean square of the filtered coefficient, and the order of the fidelities.

```lean
-- Convergence.lean
theorem filter_error [IsProbabilityMeasure P] [CompleteSpace E] {η : ℕ → Ω → E} {σ : ℝ}
    (h : IsNoise P η σ) {W : ℕ → ℝ} {N : ℕ} (hW : ∑ i ∈ range N, W i ≠ 0) (μ : E) (F : ℝ) :
    ∫ ω, ‖F • coef W μ η N ω - μ‖ ^ 2 ∂P =
      (1 - F) ^ 2 * ‖μ‖ ^ 2 + F ^ 2 * (σ ^ 2 / neff W N)
```

```lean
-- Weights.lean
theorem fidelity_order {σ₀ σ l : ℝ} (hσ : 0 < σ) (h : σ < σ₀) (hl : 0 < l) :
    1 - fidelity σ₀ l < 1 - fidelity σ l ∧ (1 / 2 ≤ fidelity σ l ↔ l ≤ σ)
```

## Proposition 4.1

`N_eff^∞(k) ≥ M` exactly when `k ≥ k_min(M)`; `k_min` is strictly increasing with limit `2`.

```lean
-- Weights.lean
theorem le_neffLim_iff {α Δt k M : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2) (hM : 1 < M) :
    M ≤ neffLim α Δt k ↔ kMin α Δt M ≤ k

lemma kMin_lt_two {α Δt M : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hM : 1 < M) : kMin α Δt M < 2

theorem kMin_strictMonoOn {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) :
    StrictMonoOn (kMin α Δt) (Set.Ioi 1)

theorem tendsto_kMin (α Δt : ℝ) : Tendsto (kMin α Δt) atTop (𝓝 2)

theorem relative_noise_le_iff {α Δt k σ m ε : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2)
    (hσ : 0 < σ) (hm : 0 < m) (hε : 0 < ε) (hM : 1 < σ ^ 2 / (m * ε) ^ 2) :
    σ / (m * √(neffLim α Δt k)) ≤ ε ↔ kMin α Δt (σ ^ 2 / (m * ε) ^ 2) ≤ k
```

## Section 4, the table and the values of `k_min`

With `σ_s/‖μ_0‖ = 1` and `α Δt = 0.1` the limiting relative noise is `7%`, `11%` and `16%` for `k = 1.9`, `1.75` and `1.5`,
and `0` for `k = 2`; `k_min(40) = 1.50`, `k_min(80) = 1.75`, `k_min(200) = 1.90`. The column `N_eff^∞` is
`table_neffLim` above.

```lean
-- Numbers.lean
theorem table_noise (h : α * Δt = 1 / 10) :
    |1 / √(neffLim α Δt 1.9) - 0.07| ≤ 0.005 ∧ |1 / √(neffLim α Δt 1.75) - 0.11| ≤ 0.005 ∧
      |1 / √(neffLim α Δt 1.5) - 0.16| ≤ 0.005

theorem table_noise_two (α Δt : ℝ) :
    Filter.Tendsto (fun N => 1 / √(neff (petersson α Δt 2) N)) Filter.atTop (nhds 0)

theorem table_kMin (h : α * Δt = 1 / 10) :
    |kMin α Δt 40 - 1.50| ≤ 0.005 ∧ |kMin α Δt 80 - 1.75| ≤ 0.005 ∧
      |kMin α Δt 200 - 1.90| ≤ 0.005
```
