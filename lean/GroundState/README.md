# Ground-State Absoluteness in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Ground-State Absoluteness*
([`ground-state-absoluteness/04-ground-state-absoluteness.tex`](https://github.com/johnzfitch/ground-state-absoluteness)).

The statements about the signal model, the weights and the filter are proved. The statements about the
operator `L_k` and the eigenfunctions of the kernel are not in this library. `CORRESPONDENCE.md` prints
the Lean statements next to the paper's statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| Theorem 2.1(a), (b), the coefficient is unbiased, and its variance | `integral_coef`, `variance_coef` | `Convergence.lean` |
| Theorem 2.1(c), consistency for `k = 2` | `consistent_two` | `Convergence.lean` |
| Theorem 2.1(d), the limit of the variance for `k < 2`, and no convergence in probability for noise with the same distribution in every session; an example that shows this assumption is needed | `tendsto_variance`, `not_consistent_of_identDistrib`; `consistent_example` | `Convergence.lean` |
| Theorem 2.3, effective sample size, and Remark 2.4 on `k > 2` | `neff_two`, `neff_pow`, `tendsto_neff`, `saturation`, `tendsto_neff_of_two_lt` | `Weights.lean` |
| Remark 2.4, the table and the numbers after it, for `α Δt = 0.1` | `table_ratio`, `table_neffLim`, `saturation_59`, `relative_noise_factors` | `Numbers.lean` |
| Remark 2.4, last paragraph, sessions at unequal steps: `N_eff ≤ (1+ρ)/(1-ρ)` for every `N` if successive sessions are at least `Δt` apart; not the lower bound `N_eff ≥ w² N` | `sum_older_le`, `sq_sum_le`, `neff_le` | `NeffGaps.lean` |
| Proposition 2.6, inertia growth | `inertia_two`, `inertia_lt_two` | `Weights.lean` |
| Remark 2.7, the newest session has the weight `4.9%` at `k = 1.5`, and session `1001` has `0.1%` at `k = 2` | `newest_weights` | `Numbers.lean` |
| Theorem 2.8(d), modal isolation in the kernel's norm | `kernel_mode_bound` | `Weights.lean` |
| Theorem 3.1(a) to (d), ground-state absoluteness | `absoluteness_any`, `absoluteness_per_session`, `absoluteness_limits` | `Convergence.lean` |
| Corollary 3.2, the filter's mean square, and (i) | `filter_error`, `fidelity_order` | both |
| Remark 2.4, `N_eff^∞(k)` increases with `k`; Definitions 2.2 and 2.5, Remarks 2.9, 2.10 and 5.1 | see [`RecencyOperator`](../RecencyOperator/README.md) | |
| Proposition 4.1, the smallest admissible `k` | `le_neffLim_iff`, `kMin_strictMonoOn`, `tendsto_kMin`, `relative_noise_le_iff` | `Weights.lean` |
| Section 4, the table and the three values of `k_min`, for `α Δt = 0.1` | `table_noise`, `table_noise_two`, `table_neffLim`, `table_kMin` | `Numbers.lean` |

## Where the formal statement differs from the paper

- "Uncorrelated" is `E⟪ηₘ, ηₙ⟫ = 0`, which is weaker than the paper's `E[ηₘ ηₙᵀ] = 0`, so
  the theorems are slightly more general.
- A printed number is proved as a bound for the distance to the exact value: half a unit of its last digit. For the values
  `40`, `80` and `200` of `N_eff^∞` the bound is `0.05`; the exact values are near `40.008`, `80.004` and `200.002`. For the
  factors `6.3`, `14` and `32` of the relative noise it is the factor `√(N_eff)` that is bounded.
- Remark 2.4, last paragraph. `V j` is the weight of session `j`, counted from the oldest, and the hypothesis is `V j ≤ ρ V (j+1)`
  with `0 ≤ ρ < 1`. For the paper's weights this says that successive sessions are at least `Δt` apart, with
  `ρ = e^{-α(2-k)Δt}`. The paper counts from the newest session.
- Proposition 4.1 is proved for `k < 2`. For `k = 2` the effective sample size is the number of sessions
  (`neff_two`), so it has no bound, and `kMin_lt_two` says that `k_min(M) < 2`.

## What the formalization found in the paper

The paper was corrected on 24 December 2026; the points below describe the text before that. It was
corrected again on 25 December 2026, in Theorem 2.8(a) to (c), which is not part of this library; see
[`RecencyOperator`](../RecencyOperator/README.md).

**Theorem 2.1(d) claimed too much.** It said that for `k < 2` the identity coefficient is "not
consistent", because its variance tends to a positive limit. Part (c) uses "consistent" for
convergence in probability, and a variance that stays positive does not rule that out.
`consistent_example` gives noise that satisfies the whole signal model, with mean zero, the same
variance `σ²` in every session and no correlation, for which the coefficient does converge to
`μ₀` in probability for every `k < 2`. (The noise of session `n` is large but lives on an event
of probability `2⁻ⁿ⁻¹`.) The limit of the variance was correct (`tendsto_variance`), so the
coefficient is not consistent *in mean square*. To keep the statement for convergence in
probability it is enough to assume that the noise has the same distribution in every session:
`not_consistent_of_identDistrib`. The paper now says that, for equally spaced sessions and
`σ_s > 0`, the coefficient is not consistent in mean square, and that it does not converge in
probability either if the noise has the same distribution in every session.

## Not formalized

The last sentence of Remark 2.4, `N_eff ≥ w² N` for `N` sessions within a time `T`.

Theorem 2.8(a) to (c), which needs the spectral gap of `L_k`, and the last sentence of Theorem 3.1(a),
about errors of zero energy: both are proved in [`RecencyOperator`](../RecencyOperator/README.md). The
sign changes of the eigenfunctions in Corollary 3.2: they are proved in
[`EichlerKernel`](../EichlerKernel/README.md).
