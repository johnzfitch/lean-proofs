# Reading the Residual in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Reading the Residual: An
exact error certificate, a parity ceiling, and a hidden gauge in Kronecker-factored optimizers*
([`kl-shampoo-gindikin-bridge/reading-the-residual.tex`](https://github.com/johnzfitch/kl-shampoo-gindikin-bridge)).

Theorem 2.1, Lemma 2.2, Theorem 4.1 and Proposition 5.1 are proved in full, and so are the formulas of
Remarks 3.1 and 5.1 and all displayed equations (1) to (22). The numbers of Section 3 that belong to
exact arithmetic are proved too. Gindikin's theorem, which Section 5.4 cites, is proved in both
directions. The measurements in low precision are not formalized.
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| eq. (1), the Thompson metric, and that it is a metric | `thompson`, `isGreatest_norm_log`, `thompson_directions`, `thompson_le_iff`, `thompson_comm`, `thompson_eq_zero_iff`, `thompson_triangle` | `Thompson.lean` |
| eq. (2), congruence invariance | `thompson_congruence` | `Thompson.lean` |
| **Theorem 2.1**, first sentence, eq. (3), eq. (4), equality case | `isInvSqrt`, `thompson_backward`, `thompson_forward`, `thompson_forward_eq` | `Certificate.lean` |
| eq. (5), the gain of classical Newton-Schulz, its limit and the value `3/5` | `logGain_schulz`, `tendsto_logGain_schulz`, `logGain_schulz_half` | `Iteration.lean` |
| eq. (6), the coupled scheme | `coupled`, `iterY`, `iterZ`, `iterP`, `iterQ`, `iterW` | `Iteration.lean` |
| **Lemma 2.2** with eq. (7) | `iterY_eq`, `iterP_eq_residual`, `iterP_succ` | `Iteration.lean` |
| Text after Lemma 2.2, `P_k` is the residual; one scalar recursion for each eigenvalue | `thompson_coupled`, `posDef_iterW`, `step_mulVec`, `step_eq_cfc`, `spectrum_iterP_succ`, `spectrum_iterP`, `iterP_mulVec` | `Certificate.lean`, `Iteration.lean` |
| eq. (8), the surrogate, and how tight its two halves are | `norm_log_le_surrogate`, `norm_le_frob`, `norm_log_le_frob`, `log_le_norm_log`, `surrogate_le_factor_mul`, `surrogate_factor`, `frob_le_sqrt_card_mul_norm`, `frob_one` | `Certificate.lean` |
| Sections 3.1 and 3.2, the floors `5.89e-5` and `3.39e-5` in exact arithmetic, and `2.6e-9` and `8.61e-10` with one more step | `cans_floor`, `cans_floor_identity`, `cans_backward_error` | `Schedule.lean` |
| Sections 3.1 and 3.2, the measurements in low precision | not formalized | |
| Section 3.2, one classical step squares the error | `step_classical` | `Iteration.lean` |
| Section 3.3, fixed points of a step; which of the ten steps fix `P = I` | `step_one_iff`, `step_one_iff'`, `cans_fixed_point`, `cans_near_fixed_point` | `Iteration.lean`, `Schedule.lean` |
| eq. (9), the number `0.172` | `cans_gain` | `Schedule.lean` |
| Section 3.3, `F'(0) = ∏ a_k² = 9 317 915.9` and the value `0.6357` | `deriv_orbit_zero`, `cans_slope`, `cans_at_inverse_slope` | `Iteration.lean`, `Schedule.lean` |
| eq. (10), reach at a tolerance; the ten steps are worth `21` classical ones, and `20` at `10^-1` | `reach`, `cans_worth_21`, `cans_worth_20` | `Schedule.lean` |
| Remark 3.1, `Λ_k`, the Fréchet derivative and its multiplier, the case `i = j`, the absolute perturbation | `logGain_composite`, `hasFDerivAt_step`, `fderiv_step_mode`, `fderiv_step_eigenbasis`, `multiplier_self`, `relative_size_frob` | `Iteration.lean`, `Certificate.lean` |
| eq. (11), (12), the Cauchy decomposition, its invariance, the eigenspaces of partial transpose, orthogonality, dimensions | `cauchy_decomposition`, `sectors_invariant`, `mem_evenSpan_iff`, `mem_oddSpan_iff`, `sectors_orthogonal`, `finrank_evenSpan`, `finrank_oddSpan`, `dimensions_close` | `Parity.lean` |
| **Theorem 4.1** with eq. (13) | `parity_obstruction`, `parity_iInf`, `not_sum_kronecker`, `parity_bound_subset`, `parity_bound_constrained` | `Parity.lean` |
| Figure 2, left | `odd_share`, `tendsto_odd_share`, `oddSpan_eq_bot_iff`, `oddPart_eq_zero_of_vector` | `Parity.lean` |
| Figure 2, right, the curve `441c⁴/(24+28c²+1336c⁴)` | `odd_energy_curve`, `gradCov_generator`, `integral_four` | `Generator.lean` |
| eq. (14), the wedge terms; a single token | `oddPart_wedge`, `oddPart_single_token` | `Interference.lean` |
| eq. (15), the expectation; the formula for independent tokens with different laws | `oddPart_gradCov`, `oddPart_gradCov_indep` | `Interference.lean` |
| eq. (16), the rank criterion; independent zero-mean factors; the common law is needed | `oddPart_gradCov_eq_zero_iff`, `compound2_eq_zero_iff`, `expect_eq_zero_of_indep`, `rank_criterion_needs_identical_laws`, `rank_criterion_needs_identical_laws'` | `Interference.lean` |
| Section 4.3, `Skew ⊗ Skew` is odd | `skew_kronecker_skew` | `Parity.lean` |
| Section 4.3, a nonzero odd part rules out equality in the divergence (18) | `klDiv_pos_of_oddPart_ne_zero`, `burg_eq_zero_iff` | `Divergence.lean` |
| eq. (17), evenness is not preserved by inversion, but for a single product it is | `oddPart_inv_evenModel`, `oddPart_inv_evenModel_ne_zero`, `oddPart_inv_kronecker` | `Interference.lean`, `Parity.lean` |
| Section 4.3, the skew sandwich, why it is not a rotation, the number of odd terms, positivity of a correction | `kronecker_mulVec_vecRow`, `skew_sandwich_not_rotation`, `isSkewSum_of_mem_oddSpan`, `exists_odd_many_terms`, `posDef_correction_iff` | `Interference.lean`, `Parity.lean`, `OddTerms.lean`, `Gauge.lean` |
| eq. (18), the divergence between centered Gaussians, and its congruence invariance | `two_klDiv_gaussian`, `klDiv_gaussian`, `burg_congruence`, `congruence_similarity` | `Divergence.lean`, `Gauge.lean` |
| eq. (19), the gauge; the update is invariant; with a ridge it is not; the symmetric point | `kronecker_eq_iff`, `update_gauge`, `ridge_gauge_iff`, `ridge_factor_iff`, `ridge_gauge_scalar`, `symmetric_gauge` | `Gauge.lean` |
| Section 5.2, the EMA update equations are equivariant; `c` is conserved; without a ridge it has no effect on the updates | `emaPair_eq`, `emaPair_gauge`, `emaRun_gauge`, `emaRun_update` | `Updates.lean` |
| Section 5.2, the step with a ridge; the one-sided rule | `emaRidge_gauge_iff`, `emaRidge_kronecker_iff`, `one_sided_gauge_iff` | `Updates.lean` |
| Section 5.2, the warm start has equal normalized traces and is the point `c = 1` | `trace_warmStart`, `warmStart_gauge_iff` | `Updates.lean` |
| Remark 5.1, exponent is not gauge | `exponent_not_gauge_example`, `exponent_not_gauge`, `spectralPow_neg_half` | `Gauge.lean` |
| Section 5.3, the recursion; the rank is `min(m, nT)` almost surely; the example `m = 4`, `n = 1`, `β = 0.1`, `T = 4` | `emaRec_eq`, `rank_sum_le`, `ae_rank_sum`, `ae_posDef_sum`, `ae_rank_emaRec`, `ae_posDef_example` | `MovingAverage.lean`, `Rank.lean` |
| **Proposition 5.1**, eq. (20), its factors, and the `q`-Pochhammer form | `mgf_movingAverage_near_zero`, `mgf_movingAverage`, `mgf_movingAverage_fintype`, `mgf_term`, `mgf_stationary` | `MovingAverage.lean` |
| **Proposition 5.1**, `ν_eff` and eq. (21) | `match_two_cumulants_iff`, `cumulant_ratio`, `cumulant_eq_ratio_mul`, `cumulant_movingAverage`, `wishartCumulant_eq`, `cumulant_wishart` | `Cumulants.lean` |
| **Proposition 5.1**, eq. (22) and the limit | `cumulant_ratio_stationary`, `ratio_stationary`, `effDof_stationary`, `tendsto_stationaryRatio` | `Cumulants.lean` |
| After Proposition 5.1, the factors `1.33`, `2.00`, `5.32`; heavier from the third cumulant on; Figure 3, within `1%` | `stationaryRatio_published`, `one_le_ratio`, `one_lt_stationaryRatio`, `stationaryRatio_near_limit` | `Cumulants.lean` |
| After Proposition 5.1, the two poles and their ratio | `pole_movingAverage`, `integrable_exp_iff`, `pole_wishart`, `pole_ratio` | `Surrogate.lean` |
| Section 5.4, **Gindikin's theorem**; a singular `Σ` | `gindikin`, `gindikin_rank`, `gindikin_singular_example` | `Gindikin.lean` |
| The two halves of the proof | `isStandardWishart_gaussian`, `exists_isStandardWishart_real`; `exists_minor_formula`, `IsWishart.mem_wallachSet_one` | `Wishart.lean`, `WishartReal.lean`, `WishartMoments.lean`, `Gindikin.lean` |
| Wishart laws of real degree: uniqueness, support, the whole domain of the transform, the surrogate of Proposition 5.1 | `IsWishart.unique`, `IsWishart.ae_posSemidef`, `IsWishart.transform_of_posDef`, `IsWishart.cgf_eq` | `Wishart.lean`, `Gindikin.lean` |
| Section 5.4, the surrogate does not exist when `ν_eff < m - 1` is not an integer; the steps at which this happens for the four blocks | `surrogate_not_exists`, `surrogate_table` | `Gindikin.lean` |
| Section 5.4, the table; rank deficiency until `nT ≥ m`; the poles of `Γ_m` and the sign of `Γ₄` | `window_table`, `full_rank_table`, `det_sum_eq_zero`, `gindikinGamma_poles`, `gindikinGamma_four_neg` | `Surrogate.lean`, `Rank.lean` |
| Remark 5.2 | not formalized | |

## Where the formal statement differs from the paper

- **Matrices are real, with any finite index sets.** Square roots, logarithms and powers are taken
  in the functional calculus, that is, on the eigenvalues. `‖·‖_op` is the operator norm for the
  Euclidean norm.
- **Lemma 2.2.** The normaliser `L` is assumed positive, which `√L` needs. `S` is any square matrix.
- **Equation (8).** Only the symmetry of `R` is assumed. That `R` is positive definite follows from
  `δ < 1`.
- **Section 3.2, one classical step.** `E ↦ -¾E²` is the leading term. The exact image of `I + E` is
  `I - ¾E² + ¼E³` (`step_classical`).
- **Gains, equation (5) and Remark 3.1.** `d log f / d log p` is the derivative of `t ↦ log f(e^t)` at
  `t = log p` (`logGain`). The matrix statement is about the Fréchet derivative.
- **The coupled iteration.** `thompson_coupled` assumes that `W_k` is positive definite, which
  Theorem 2.1 needs. `posDef_iterW` proves this when `Q_0, …, Q_{k-1}` are positive definite.
- **The ten-step schedule.** The paper does not print the coefficients. They are copied from
  `float64_checks.py`, which lies next to the paper's source. The approximate numbers are proved as
  bounds: `0.1715 ≤ max ≤ 0.1725` in (9), `|F'(0) - 9317915.9| < 0.05`, `|F - 0.6357| < 0.00005`, and the
  floors to three digits. The floor is the largest `|log F(p)|` over all `p` in
  `[1/(1.01κ), 1/1.01]`, for every `κ` from `100` to `10^6`. The paper reads it off random matrices.
- **Equation (10), `21` classical steps.** `cans_worth_21` says that the reach of `n` classical steps is
  at least that of the ten steps exactly when `n ≥ 21`, at the four tolerances `10^-2`, `10^-3`, `10^-4`
  and `5·10^-5` of the paper's script.
- **Equation (11)** is stated for matrices. `sectors_invariant` says that linear maps of the two legs
  respect the splitting, so it does not depend on the bases.
- **Theorem 4.1.** `Σ` is assumed symmetric, as a covariance is. The infimum is proved as a minimum
  with a single minimizer. The last clause has two forms: for every smaller family of models, and
  separately for positive definite even models and for sums of `r` products.
- **Equation (15).** The products `u_i v_k` are assumed to have a second moment. Without that `Σ` does
  not exist. The law of a token pair is given by one pair `(U, V)`.
- **Figure 2, right.** The odd share is computed for the exact covariance `Σ` of the generator in the
  caption, for `c² ≤ 1`.
- **Equation (17).** Only `A` and `C` need to be symmetric. The error term is `O(t³)` as `t → 0`.
- **Equation (18).** The left side is Mathlib's `klDiv` of Mathlib's `multivariateGaussian`, for
  positive definite covariances. The divergence is also shown to be finite.
- **Equation (19).** The factors are positive definite. The kernel is stated as an equivalence.
- **The ridge in Section 5.2.** That the ridge breaks the gauge is proved for every positive definite
  `S_a` that is not a multiple of the identity. For `S_a = a I` and `S_b = b I` there is one other
  value, `c = b/a`, that leaves the update unchanged (`ridge_gauge_scalar`).
- **The EMA update equations in Section 5.2.** The paper names the two whitened gradients and not the constants. `emaPair` is the two-sided
  rule of its script `r5_gauge_burg.py` (in `experiments/` of the repository that the paper cites),
  `S_a ← β S_a + ((1-β)/n) A Aᵀ` with `A = G S_b^{-1/2}` and `S_b ← β S_b + ((1-β)/m) Bᵀ B` with
  `B = S_a^{-1/2} G`, both from the old pair. This is the rule of Section 5.3 with the whitened
  gradient as data. The factors are positive definite, `0 < β ≤ 1`, and the gradients are any
  sequence of matrices, the same for both runs.
- **The warm start in Section 5.2** is taken from the same script, without the ridge:
  `S_a = √(m/n) G₀G₀ᵀ/‖G₀‖_F` and `S_b = √(n/m) G₀ᵀG₀/‖G₀‖_F`. That it is the point `c = 1` needs
  `G₀ ≠ 0`.
- **Proposition 5.1, the law** is given by its transform. "Near zero" is `‖Θ‖_op < n/2`. `mgf_movingAverage` gives the larger set on
  which every factor `I - (2w_t/n)Θ` is positive definite. For positive semidefinite `Θ` that set is
  exact (`integrable_exp_iff`). The weights may be zero, and there may be finitely or countably many.
  For infinitely many weights the sum `S` converges almost surely (`ae_summable_movingAverage`).
  Such families of matrices exist (`isStdGaussian_infinitePi`).
- **Proposition 5.1, the cumulants.** The `k`-th cumulant of `S` in the direction `Θ` is the `k`-th
  derivative at `0` of `s ↦ log E exp(s tr(ΘS))`. The surrogate has a real degree `ν`, for which a
  Wishart law need not exist, so its cumulants are defined from the transform
  `det(I - 2σΘ)^{-ν/2}`. For an integer degree they are the cumulants of `AAᵀ/n` (`cumulant_wishart`).
  The quotient in (21) is taken where `tr Θ^k ≠ 0`. `cumulant_eq_ratio_mul` is the same statement
  as a product, without that condition. When a Wishart law of degree `ν` exists, the transform is the
  one of that law (`IsWishart.cgf_eq`).
- **Section 5.4, Gindikin's theorem.** `W_m(ν, Σ)` is defined by its transform: a probability law on the
  symmetric matrices with `E exp(tr(ΘS)) = det(I - 2ΘΣ)^{-ν/2}` for symmetric `Θ` near zero. So the
  mean is `νΣ`. There is at most one such law (`IsWishart.unique`). That it lives on the positive
  semidefinite matrices is proved and not assumed. The theorem is stated for `m ≥ 1` and, as in the
  paper, for positive definite `Σ`. For a singular `Σ ≠ 0` of rank `r` the set is
  `{0, 1, …, r-1} ∪ (r-1, ∞)` (`gindikin_rank`). The density of the law with respect to Lebesgue
  measure on the symmetric matrices, for `ν > m - 1`, is not computed.
- **The proof of Gindikin's theorem** does not follow the cited papers. For `m - 1 < ν ≤ m` the law is
  that of `XXᵀ`, where the `m × m` matrix `X` has a density proportional to `|det X|^{ν-m}` with respect
  to the standard Gaussian law. For larger `ν` an independent Wishart matrix of integer degree is
  added. For the converse, the expectation of a `k × k` principal minor under `W_m(ν, I)` is
  `c ν(ν-1)⋯(ν-k+1)` with `c > 0` (`exists_minor_formula`). For `k-2 < ν < k-1` this is negative.
- **Section 5.4, the table.** `ν_eff` after `T` steps is computed for the weights divided by their
  sum, `(1-β)β^t/(1-β^T)`. With this definition all eight entries of the table are correct.
- **The rank in Section 5.3** is proved for finitely many terms, as in the paper.

## What the formalization found in the paper

### Corrected on 25 December 2026

The points describe the text before the correction.

- **Section 5.2, "The EMA update equations are equivariant".** The paper does not print these equations,
  and the sentence depends on them. It is true for the two-sided rule of the script
  `r5_gauge_burg.py`, where the gradient is whitened by the other factor (`emaPair_gauge`). It is false
  for the only rule that the paper prints, `S_t = β₂S_{t-1} + ((1-β₂)/n) A_tA_tᵀ` in Section 5.3, if
  `A_t` does not depend on the other factor: then one step from `cS` is `c` times one step from `S`
  only for `c = 1`, unless `A_t = 0` or `β₂ = 1` (`one_sided_gauge_iff`). The section now says
  that `S_a` is updated with `A_t = G_t S_b^{-1/2}`, and `S_b` with `S_a^{-1/2} G_t`.
- **Section 5.4, Gindikin's theorem.** The sentence did not say that `Σ` is positive definite, which
  is the usual convention. It does now. For a singular `Σ` there are more laws (`gindikin_rank`): for
  `Σ = diag(1, 0, 0)` the law of degree `ν = 1/2` exists, for `Σ = I` it does not
  (`gindikin_singular_example`).

### Before 24 December 2026

The paper was corrected on 24 December 2026; the points below describe the text before that.

Theorem 2.1, Lemma 2.2, Theorem 4.1 and all displayed formulas were right. In two places, the abstract
and the summary, a hypothesis was missing, and five other sentences were not exact. All of them are
corrected in the paper.

- **Abstract and Section 7, "for independent tokens".** Both said that for independent tokens the odd
  sector fills up exactly when the cross-moment `E[uvᵀ]` has rank at least two. This also needs that
  the tokens have one common law and that there are at least two of them, as Section 4.2 says. For
  independent tokens with different laws `Π₋Σ = ½(Λ²(∑_t C_t) - ∑_t Λ²C_t)`
  (`oddPart_gradCov_indep`). There are two independent tokens such that `C_1` and `C_1 + C_2` have rank
  two and `Π₋Σ = 0` (`rank_criterion_needs_identical_laws`), and two such that no `C_t` has rank above
  one and `Π₋Σ ≠ 0` (`rank_criterion_needs_identical_laws'`). Both places now say "for two or more
  i.i.d. tokens".
- **Theorem 2.1, the last sentence of the proof.** It said that for commuting `W` and `S` every
  inequality of the proof is an equality on each eigenvalue. But `e^{-η} S ≤ W^{-2} ≤ e^η S` are not
  equalities on each eigenvalue: for `S = 1`, `W = 2` the right one is strict (`chain_not_equality`). The
  equality case was true. The paper now proves it from `log(WSW) = 2 log(W S^{1/2})`, as
  `thompson_forward_eq` does.
- **Section 5.4, "whose poles are that ladder".** The paper did not state a range of `ν`. For `ν ≥ 0` the
  poles of `Γ_m(ν/2)` are `0, 1, …, m-1` (`gindikinGamma_poles`). There are more poles at negative `ν`, for
  example `ν = -1` for `m ≥ 2` (`gindikinGamma_pole_neg`). The paper now speaks of the poles in
  `ν = 2s ≥ 0`.
- **Proposition 5.1 and the abstract, "a `q`-Pochhammer determinant".** The abstract said that the
  exact law is such a determinant, and the proposition said it of the transform. For the stationary weights the transform is the power `-n/2` of the `q`-Pochhammer
  determinant `∏_{t≥0} det(I - β^t X)`, with `X = (2(1-β)/n) Θ` (`mgf_stationary`), not the determinant
  itself. The proposition now says this. The abstract now says that for standard Gaussian data the
  moment generating function is a power of such a determinant.
- **Remark 3.1, the absolute perturbation.** The paper gave `u κ(P)` as the relative size, at the bottom
  of the spectrum, of a perturbation of size `u‖P‖_F`. That size is `u‖P‖_F/λ_min`. It is at least
  `u κ(P)` and at most `√d · u κ(P)` (`relative_size_frob`), and at `P = I` it is `√d · u κ(P)`
  (`frob_one`). The paper now gives `u‖P_k‖_F/λ_min(P_k)`, with `u κ(P_k)` as a lower bound.

## Not formalized

- The measurements and numerical runs: the FP32, FP16 and bfloat16 values in Sections 3.1 and 3.2,
  Figure 1, the value `2.2` of `u κ(P_k)` in Remark 3.1, the drift under the gauge and
  the ridge in Section 5.2, the share `0.31` to `0.32` and the `6.9%` in Section 4.3, the Monte Carlo
  values of Figure 3, the `2000` draws and the six condition numbers in Section 5.3.
- The Marchenko-Pastur edges in Section 5.3. The limiting spectrum of random matrices is not in
  Mathlib.
- That `Γ_m` is the normalising constant of the Wishart density, which Section 5.4 says in passing.
  Its poles and the sign of `Γ₄(ν/2)` are proved.
- Remark 5.2, which reports on another manuscript.
- The absence of a backward-stability theorem, and the advice in Section 6.
