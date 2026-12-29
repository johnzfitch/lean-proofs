# Scoped Spectral Memory in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Scoped Spectral Memory:
Inherited boundary conditions for multi-scale state preservation*
([`scoped-spectral-memory/03-scoped-spectral-memory.tex`](https://github.com/johnzfitch/scoped-spectral-memory)).

The paper has two numbered statements, Theorem 3.1 and Proposition 5.1. Both are proved in full, including the
strict order of the eigenvalues, which the paper cites. That order and the other facts about the kernel come from
the library [`EichlerKernel`](../EichlerKernel/README.md), the weights and the noise model from
[`GroundState`](../GroundState/README.md), the operator `L_k` from
[`RecencyOperator`](../RecencyOperator/README.md), and bounds for eigenvalues from
[`KernelCertificates`](../KernelCertificates/README.md). New here are signals with values in `ℝ^d`, the hierarchy of levels
with injected shadows, the statements about the units of a scope, what `λ` and `k` do to the modes (Sections 5.1
to 5.4), the allocation of a token budget (Section 5.5), and a rate for the approximation in Appendix C.
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| Section 2.1, 2.3, a scope level and its signals | `Scope`, `Profile`, `Signal` | `Level.lean` |
| Section 2.3(ii), the operator `T_PT` on scalar functions and on signals | `Scope.T`, `Scope.vT`, `Scope.vT_ae`, `lift_intOp_ae` | `Level.lean`, `Signals.lean` |
| Section 2.3(iii), the reconstruction `T_PT (T_PT + λ)⁻¹`, the fidelities, the coefficients in `ℝ^d` | `Scope.vA`, `Scope.F`, `coef`, `Scope.coef_vA`, `Scope.norm_vA` | `Level.lean`, `Signals.lean` |
| Section 2.3, last paragraph, `v_0` overlaps `ψ_0` but is a different vector | `Scope.ground_overlap`, `Scope.psi_zero_ne_ground` | `Invariant.lean` |
| **Theorem 3.1**(a), level independence | `Scope.fidelity_order`, `Scope.coef_recon`, `Scope.fidelity_unique` | `Level.lean` |
| **Theorem 3.1**(b), identity protection | `Scope.coef_zero_truncation`, `Scope.identity_best`, `Scope.identity_best_signal` | `Level.lean` |
| **Theorem 3.1**(c), linearity | `Scope.weight_spec`, `Scope.coef_combined` | `Level.lean` |
| **Theorem 3.1**(d), all levels at once | `shadow`, `every_level` | `Influence.lean` |
| **Theorem 3.1**(e), one level: the bound `κ F_0 ‖δ‖`, and that it is attained | `Scope.bounded_influence`, `Scope.influence_attained`, `Scope.exists_influence_attained` | `Influence.lean` |
| **Theorem 3.1**(e), several levels: the bound `∏ κ_i F_0^(i) ‖δ‖` | `chain_influence`, `chain_influence_trunc`, `exists_chain_attained` | `Influence.lean` |
| **Theorem 3.1**(e), `F_0 < σ̂(0)/(σ̂(0) + λ) < 1` with `σ̂(0) = Γ(k/2)²/Γ(k)` | `Scope.F_zero_lt`, `prod_factor_le` | `Influence.lean` |
| Text after Theorem 3.1, geometric decay for `κ_i ≤ 1` | `geometric_decay`, `geometric_decay_of_one_lt` | `Influence.lean` |
| Section 3.1, a change at one level does not reach the levels above it | `shadow_congr` | `Influence.lean` |
| Section 3.1, a truncated parent shadow does not change the fidelities of a level | `Scope.coef_recon`, for every injected `G` | `Level.lean` |
| Section 7.2, two projects with the same user shadow: their coefficients differ only by what comes from their own signals | `Scope.coef_recon_sub` | `Level.lean` |
| **Proposition 5.1**(a), the bound `w_j F_0 ‖e‖` for a change in unit `j` | `Scope.unit_change_le`, `Scope.unit_change_attained`, `Scope.unit_change_chain` | `Tradeoff.lean` |
| **Proposition 5.1**(a), the newest weight, its value at `k = 2`, and `w F_0` decreases in `k` and `λ` | `Scope.newest_weight`, `Scope.weight_two`, `Scope.newest_weight_strictAnti`, `Scope.newest_factor_strictAnti` | `Tradeoff.lean` |
| **Proposition 5.1**(b), `F_0` decreases and the bias `1 - F_0` increases in `k` and `λ` | `Scope.F_zero_strictAnti`, `Scope.identity_bias` | `Tradeoff.lean` |
| **Proposition 5.1**(c), the best `λ` | `Scope.optimal_lam`, `mse_eq` | `Wiener.lean` |
| The formula after Proposition 5.1, `λ* = s²/(τ² N_eff)`, and that raising `k` raises `N_eff` and lowers `λ*` | `Scope.optimal_lam_units`, `Scope.neff_strictMono` | `Wiener.lean` |
| Section 5.2, `M` effective units need `k ≥ 2 - (α Δt)⁻¹ log((M+1)/(M-1))` | `Scope.lt_k_of_le_neff` | `Wiener.lean` |
| Sections 5.1 and 5.4, `F_0/F_1` as a function of `λ` | `Scope.ratio_strictMono`, `Scope.ratio_bounds`, `fid_div_tendsto`, `ratio_lt_of_long`, `ratio_gt_of_short` | `Compression.lean` |
| Section 5.1, when only mode `0` reaches half fidelity | `Scope.resolved_iff`, `Scope.only_identity_iff`, `Scope.none_resolved` | `Compression.lean` |
| Section 5.3, `σ_1` can increase with `k` at a short span | `Scope.second_mode_increases`, `Scope.exists_second_mode_increases` | `SecondMode.lean` |
| **Section 5.5**, the token budget: for a budget that covers the resolved modes, the choices with the largest sum of retained fidelities are exactly the allocations of the rule | `optimal_iff_rule`, `exists_optimal`; `AllocationRule`, `IsOptimal` | `Allocation.lean` |
| Section 5.5, a resolved mode has a number below `resolved`; of two fidelities below `1/2` the one closer to `1/2` is the higher one | `half_le_levelF_iff`, `closest_iff` | `Allocation.lean` |
| Section 5.5, the model level gets no tokens | `no_tokens` | `Allocation.lean` |
| Section 5.5, the example: `0, 2, 2, 3, 4` modes, and the next tokens go to the role level, the session level and the user level | `example_resolved`, `example_rule`, `example_optimal` | `AllocationExample.lean` |
| Not in the paper: the derivative of `F = σ/(σ+λ)` with respect to `-log λ` is `F(1-F)`; it is largest, `1/4`, for `σ = λ`, and falls strictly as `|log(σ/λ)|` grows; so it orders the modes as the distance from the threshold does | `hasDerivAt_fid`, `fid_mul_le`, `fid_mul_lt_iff`, `closer_iff` | `Allocation.lean` |
| Sections 5.3 and 6.4, at `λ = ∞` every fidelity is zero and the shadow is trivial | `Scope.fid_tendsto_zero`, `Scope.filter_tendsto_zero` | `Tradeoff.lean` |
| Sections 3.1 and 6.1, the combined form of two projects is modular of level `lcm(N_A, N_B)`, and its actual level can be lower | `Gamma0_lcm`, `combined_invariant`, `combinedForm`, `combinedForm_apply`; `combinedForm_neg` | `CombinedLevel.lean` |
| Sections 3.1 and 6.1, "guaranteed only": for all levels there are two forms whose combined form has no smaller level than `lcm(N_A, N_B)` | `exists_exact_level`; `lcm_dvd_of_guaranteed` | `LevelExact.lean`; `CombinedLevel.lean` |
| Section 7.4, the average of the first `n` spacings `L*_{i+1} - L*_i` of the thresholds tends to `π/ξ_*`; not in the paper: if the single spacings converge, this is their limit | `Lstar_mean_spacing`; `Lstar_spacing_of_tendsto` | `Spacing.lean` |
| Appendix C, `σ_n ≈ σ̂(nπ/L)` for a fixed `n` and a large `L` | `sigma_symb_long` | `Compression.lean` |
| Appendix C, the error is `O(L⁻²)` for a fixed `n`: `σ_n` and `σ̂(nπ/L)` lie between `σ̂(0) - C ((n+1)π/L)²` and `σ̂(0)`, with `C = M₂/2` and `M₂ = ∫ u² (2cosh(u/2))^{-k} du` | `sigma_sandwich`, `symb_sandwich`, `sigma_symb_rate`, `Scope.sigma_rate`, `sigma_symb_isBigO` | `Rate.lean`, `ShiftForm.lean` |
| Not in the paper: for `n = 0` the error is at least `c/L²` for `L ≥ 1`, so the order `L⁻²` cannot be improved | `rate_sharp` | `Rate.lean` |
| Not in the paper: the term of order `L⁻²`, `L² (σ̂(nπ/L) - σ_n) → M₂/2 · (2n+1)π²`, and `L² (σ̂((n+1)π/L) - σ_n) → 0` | `sigma_second_order`, `sigma_sub_symb_limit`, `sigma_sub_symb_succ` | `RateLimit.lean` |

Statements that the paper takes from other papers of the series, and that other libraries prove:

| Paper | Lean | Library |
|---|---|---|
| Section 2.3(i) and Appendix C, the eigenvalues of `L_k`; Section 5.1 and Appendix C, the gap is at least `(k-1)²/4` for every span | `recency_eigen_iff`, `gap_every_scope` | `RecencyOperator` |
| Section 2.3(ii), `σ_0 > σ_1 > ⋯ > 0`, `ψ_n` has `n` sign changes, the symbol; Appendix C, the symbol decreases | `sigma_strictAnti`, `psiFun_hasNodes`, `integral_ptFun_exp`, `symb_lt_symb` | `EichlerKernel` |
| Section 2.3, `ψ_0` has one sign on the whole span | `psiFun_zero_sign` | `EichlerKernel` |
| Section 2.3(v), on the whole line `T_PT` is the only operator that commutes with translations and has the symbol `σ̂`; on a bounded span it is the compression of that operator | `convolution_iff`, `HasSymbol.unique`, `compression`, `whole_line` | `ShadowTokens` |
| Section 2.3(iv), the thresholds `L*_n`, for `λ < σ̂(0)`; Section 7.4, their spacing is `π/ξ_*` on average | `Lstar_spec`, `Lstar_strictMono`, `Lstar_div_tendsto` | `EichlerKernel` |
| Section 5.2, `N_eff^∞ = (1+ρ)/(1-ρ)` and the smallest `k` for `M` effective units | `tendsto_neff`, `le_neffLim_iff`, `kMin_strictMonoOn` | `GroundState` |
| Section 5.4, the fidelity of the last of `r` resolved modes lies between `1/2` and `σ_{r-1}/(σ_{r-1}+σ_r)` | `last_resolved_fid`; for `r = 4` at the session level: `last_resolved_bound_log_hundred` | `KernelCertificates` |
| Section 7.1, the variance of the identity coefficient is `σ²/N_eff` | `variance_coef` | `GroundState` |
| Section 7.3, the newest unit keeps a weight of at least `1 - ρ` for `k < 2` | `inertia_lt_two` | `GroundState` |
| Appendix B, the fidelities of `T_PT` are below those of the kernel `(y+y')^{-k}` if the newest unit has `y = 1` | `fid_pt_lt_fid_K` | `EichlerKernel` |
| Appendix B, `F_0 > F_1 > ⋯` along the deformation that connects the two operators | `fidelity_hierarchy`, for every `α` | `EichlerKernel` |
| Appendix C, the approximation when `n` grows with `L`: `σ_n(L) → σ̂(πx)` if `L → ∞` and `n/L → x` | `sigma_tendsto_of_ratio` | `EichlerKernel` |

## Where the formal statement differs from the paper

- **Parameters.** A `Scope` has `k > 0`, `0 < λ < ∞` and `L > 0`. The paper assumes `k > 1` and `0 < λ < ∞`
  in Section 2.3.
- **Signals.** The paper does not name the space of the signals. Here they are the elements of `L²([-L, 0], dt; ℝ^d)`,
  `t = log y`, for any `d`, with the interval `(-L, 0]` in the integrals. `T_PT` acts on them by its integral
  (`Scope.vT_ae`), and the coefficient on `ψ_n` is a vector in `ℝ^d`. "A multiple of `ψ_0`" then means `ψ_0(t) v` with a
  fixed `v ∈ ℝ^d`. `ψ_n` is determined up to its sign.
- **The inverse** in `T_PT (T_PT + λ)⁻¹` is taken in the ring of operators, and `Scope.isUnit_vT` says that `T_PT + λ` is
  invertible.
- **Theorem 3.1(a).** That the fidelities do not depend on the injected shadow is said in two ways. `Scope.F` is a function
  of `(k, λ, L)` and `n`, and `Scope.coef_recon` says that the reconstruction multiplies the coefficient on `ψ_n` by this
  number for all `x`, `J` and `G`. `Scope.fidelity_unique` adds that any interval of length `L` and any complete list of
  eigenfunctions give the same numbers.
- **Theorem 3.1(b).** The fidelity of a unit profile is the sum `∑ F_n ⟨ψ_n, φ⟩²` of the paper's proof, and it equals `⟨A φ, φ⟩`
  (`Scope.fidelity_eq`). `Scope.identity_best` contains the case of equality, which the paper has only in the proof.
- **Theorem 3.1(d), (e).** Levels are numbered by all natural numbers, and a hierarchy of depth `D` is the part up to `D`. `J i`
  injects the shadow of level `i` into level `i + 1`. Level `0` has no parent. A change of the shadow that is injected
  into level `ℓ` is a change of `G a` with `a = ℓ - 1`. `chain_influence` is about the full reconstructions, as in the
  paper's proof. `chain_influence_trunc` is the same bound when every level passes on only its first `r_i` modes, which is
  the shadow of Section 2.1.
- **Geometric decay** is proved with an explicit factor. If `k_i ≥ k₀ > 0` and `λ_i ≥ λ₀ > 0` at the levels that the change
  passes, the factor for each level is `σ̂(0)/(σ̂(0) + λ₀)` with `σ̂(0) = Γ(k₀/2)²/Γ(k₀)`. For the paper's weights
  `k_i > 1` it is at most `π/(π + λ₀)`. In a hierarchy with finitely many levels the smallest `λ_i` can be taken for `λ₀`.
- **Proposition 5.1(a).** The bound for a change in one unit holds for units of any age. The other statements are for equally
  spaced units, and the unit `0` is the newest one. The assumption `k ≤ 2` is not needed. The weight decreases strictly if
  `α, Δt > 0` and `N ≥ 2`. The factor `w F_0` decreases strictly for `α Δt ≥ 0` and `N ≥ 1`, because `F_0` does.
- **Proposition 5.1(c).** Only the error and the true coefficient of the same mode have to be uncorrelated. The Lean statement
  adds that `F_n` is the only best multiplier. `λ* > 0` means `ν ≠ 0`, and `τ > 0` is assumed.
- **The formula for `λ*`.** The coefficients are vectors in `ℝ^d`, and a variance is the mean of the squared norm.
  Raising `k` raises `N_eff` for `N ≥ 2` equally spaced units and `k ≤ 2`.
- **Section 5.2.** The Lean statement is for `N` units and has a strict inequality, because `N_eff` of `N` units is
  below its limit `N_eff^∞`. It assumes `M > 1`, without which the logarithm has no meaning.
- **"Survives"**, which Section 5.1 says of the modes for a small `λ`, is taken to mean a fidelity of at least `1/2`, the
  threshold of Section 2.3(iv).
- **The token budget** (Section 5.5). A level is a `Scope` or `none`, which is a level with `λ = ∞` and all fidelities `0`. A choice
  is any finite set of modes, and its cost is their number. The rule is an inductive definition, because the next mode closest
  to the threshold need not be unique. Then every way to break the tie is optimal, and every optimal choice comes from one.
  The theorem needs one level with `λ < ∞`. That a mode costs `O(d)` scalars has no counterpart in Lean.
- **The spacing of the thresholds** (Section 7.4). `Lstar_mean_spacing` is the paper's statement about the mean of the first `n`
  differences. It follows from `Lstar_div_tendsto`, which says `L*_n / n → π/ξ_*`. `Lstar_spacing_of_tendsto` is not in the
  paper. It has the convergence of the single differences `L*_{n+1} - L*_n` as a hypothesis. That they converge is not proved.
- **Appendix C.** For a fixed `n` both `σ_n` and `σ̂(nπ/L)` tend to `σ̂(0)`. `sigma_symb_long` says that their difference tends to `0`
  and their quotient to `1`. The paper says that the error is `O(L⁻²)`, and its constant `C` is `M₂/2` here. `sigma_symb_rate`
  bounds the difference by `M₂/2 · ((n+1)π/L)²` for every `L > 0`, and `sigma_symb_isBigO` adds that the quotient minus `1`
  is `O(L⁻²)` too. The bound grows with `n`, so it is of use for a fixed `n` only. `rate_sharp` bounds `σ̂(0) - σ_n` from below
  for every `n`, which is the error of the approximation only for `n = 0`. For the other `n` the limits in `RateLimit.lean`
  show that the order is exact.
- **The level `lcm(N_A, N_B)`** (Sections 3.1 and 6.1). `combinedForm` is for modular forms of integral weight in the sense of Mathlib.
  `combined_invariant` is for any additive action in the place of the slash action, so it covers completed forms of
  half-integral weight that share a weight and a multiplier. "Guaranteed only" is read as follows: for all levels
  `N_A, N_B ≥ 1` there are modular forms of weight `12` whose combined form is invariant under `Γ₀(N)` exactly if
  `lcm(N_A, N_B)` divides `N` (`exists_exact_level`). They are multiples of `Δ(N_A τ)` and `Δ(N_B τ)` with the discriminant
  `Δ`. For other weights this is not proved here, and it is not true for an odd integral weight, where the only form is
  `0`. `lcm_dvd_of_guaranteed` is the same statement for functions on `SL(2, ℤ)` in the place of modular forms.
- **Injection** is a bounded linear map. Decoding to text and reading it back is not covered, as the paper says in
  Appendix A.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

Both numbered statements were correct for `0 < λ < ∞`. Two remarks on their wording:

- **Theorem 3.1 needs `0 < λ < ∞`.** Part (a) said that the strict order "holds for every `(k_ℓ, λ_ℓ, L_ℓ)`", and no condition on
  `λ` was stated. At `λ = 0` all fidelities are `1`, so the order is not strict (`Scope.fid_lam_zero`,
  `Scope.not_order_lam_zero`). At `λ = ∞`, which Section 5.3 uses for the model level and Section 6.4 for all parents, they are
  all `0` (`Scope.fid_tendsto_zero`), as Section 5.3 says. Section 2.3 and part (a) now state the condition.
- **Proposition 5.1(a), "the factor `w_j F_0` is strictly decreasing in `k`"**, was true for the newest unit, which the sentence was
  about. It is not true for every `j`: the weight of the oldest unit increases with `k`
  (`Scope.oldest_weight_strictMono`), and for a large spacing its factor does too (`Scope.oldest_factor_increases`).
  The paper now says "for this unit".

Three statements in the text were not true in general:

- **Section 5.1, "Large `λ`: only mode `0` survives. `F_0/F_1 ≫ 1`."** The ratio `F_0/F_1` increases with `λ`, but it is always below
  `σ_0/σ_1` (`Scope.ratio_bounds`), which does not depend on `λ`. For every `C > 1` it is below `C` at all long enough spans,
  for all `λ` (`ratio_lt_of_long`). At the project level, `k = 1.5` and `L ≈ 4.6`, the bound `σ_0/σ_1` is `2.87`. The ratio is
  large only at a short span (`ratio_gt_of_short`). Mode `0` is the only mode that reaches half fidelity exactly for
  `σ_1 < λ ≤ σ_0` (`Scope.only_identity_iff`). For `λ > σ_0` it is lost too. This also concerned the end of Section 5.4,
  that identity dominance at a short span is "not a ratio": there the ratio is large as well. Section 5.1 now gives the
  range of `λ` for mode `0` alone, the formula for the ratio, and its bound. Section 5.4 now gives the values `1.58` and
  `1.89` with the bound `2.87`, and says that the ratio is large at a short span.
- **Section 2.3(iv) and Section 7.4, the thresholds `L*_n`,** exist only for `λ < σ̂(0) = Γ(k/2)²/Γ(k)`, a condition that the paper did not
  state. For a larger `λ` no mode reaches half fidelity at any span (`Scope.none_resolved`). At `k = 2` the condition is
  `λ < 1`. All values of `λ` in the paper's examples satisfy it, except `λ = ∞`. Both sections
  now state the condition.
- **Section 5.3, the kernel "is smaller at larger `k`, which lowers `σ_0` and `σ_1`".** This was right for `σ_0`. A smaller positive
  kernel does not need to have a smaller second eigenvalue, and for `k < k' < 1/log 2 = 1.44…` and a short span `σ_1` and `F_1`
  are larger at `k'` (`Scope.exists_second_mode_increases`). At `L = 1` a computation gives `σ_1 = 0.00993` for `k = 1.05`
  and `0.01026` for `k = 1.35`. At the paper's spans, `L ≈ 4.6` and `L ≈ 6.9`, the computed `σ_1` does decrease in `k` on
  `[1.2, 2]`. The paper now says that the kernel lowers `σ_0`, and that the computed `σ_1` falls too at the spans used there.

Three remarks on the last digit of numerical values. They come from a floating-point computation, not from a proof in Lean.
Since then `KernelCertificates` proves `1.89` at `L = log 100` (`lambda_ratios`), and `0.73` and `0.52` at `L = log 1000`
(`user_level_choice`, `user_level`).

- **Section 5.3** gave the factor `w_j F_0` of the newest unit at the project level as `0.050`. With `47` units, `α Δt = 0.1` and
  `L = 4.6` or `L = log 100` it is `0.04946`, which rounds to `0.049`. The paper now has `0.049`.
- **Appendix B**, second table, gave `F_0/F_1 = 1.88` for `λ = 1.0`. The ratio is `1.8885` at `L = 4.6` and `1.8865` at
  `L = log 100`, which round to `1.89`. The paper now has `1.89`.
- **`L ≈ 6.9`** in Section 5.3 and Appendix B could not be one number for all printed values. `F_0 = 0.73` (`k = 1.5`, `λ = 0.5`)
  needs `L ≥ 6.9053`, and `F_1 = 0.52` of the user level needs `L ≥ 6.9016`. The upper end `1.27` of the range of `F_0/F_1`,
  which is taken at `k = 1.2`, needs `L ≤ 6.9035`. With `L = log 1000` the range is `1.25` to `1.26`, and with `L = 6.9` the
  two fidelities round to `0.72` and `0.51`. Appendix B now says `L = log 1000 ≈ 6.9` and `L = log 100 ≈ 4.6`, and the
  range is `1.25` to `1.26`.

The other values in Sections 5.3, 5.4 and 7.4 and in Appendix B agree with the computation, with `L = log 1000` for
`L ≈ 6.9` and `L = log 100` for `L ≈ 4.6`.

The next point describes the text before 27 December 2026.

- **Section 5.4, "at small `λ`, all resolved modes have similar fidelity".** At the session level, `k = 1.5`, `L = log 100` and
  `λ = 0.01`, four modes are resolved, and their fidelities are `0.99`, `0.97`, `0.91` and `0.70`
  (`KernelCertificates.session_level`, `lambda_table_F3_F4`). Only the first modes are alike. The last resolved mode can have
  any fidelity from `1/2` up to the bound in the table above. The paper now says this, and the second table of Appendix B has a
  column for `F_3` and one for the number of resolved modes.

Two statements about large `L`. The first claimed more than was proved. The second was correct, but had no rate.

- **Section 7.4, "For large `L` the spacing is `π/ξ_*`".** The paper gave no proof that the single differences `L*_{n+1} - L*_n`
  converge. What is proved is `L*_n / n → π/ξ_*`, and with it the convergence of the mean of the differences
  (`Lstar_mean_spacing`). If the single differences converge, `π/ξ_*` is their limit (`Lstar_spacing_of_tendsto`), and a
  computation gives nothing against it. The paper now says that the average of the first `n` spacings tends to `π/ξ_*`, and
  cites Theorem 5.9 of *Every Context Casts a Shadow* for the limit. The four values `1.4`, `2.2`, `3.9` and `6.5` are right and
  did not change.
- **Appendix C, `σ_n ≈ σ̂(nπ/L)` for fixed `n` and large `L`.** The paper now adds that the error is `O(L⁻²)`, with a short proof.
  It places both numbers between the bounds of `sigma_sandwich`. More is proved here than the paper says. The error has the
  exact order `L⁻²` (`sigma_sub_symb_limit`), and `σ̂((n+1)π/L)` is closer for a fixed `n` and a large enough `L`, with an
  error of `o(L⁻²)` (`sigma_sub_symb_succ`). At the spans of the paper this is not yet so for every mode: at `k = 1.5` a
  computation for `n ≤ 11` gives that `σ̂(nπ/L)` is closer for every `n ≥ 2` if `L = log 1000`, and for every `n ≥ 1` if
  `L = log 100`, there by a small margin for `n = 1`.

## Not formalized

- Sections 3.1 and 6.1: that the combined form of two projects is a modular form at all. This is cited from
  *Mock Modular Forms and the Geometry of Forgetting: Classical Foundations for Spectral Memory*. Proved here is what it
  says about the level of a sum of two forms.
- The convergence of the single differences `L*_{n+1} - L*_n` of the thresholds, which the paper does not claim. In a
  floating-point computation for `k = 1.5` and `λ = 0.01`, `0.1`, `0.5` and `1` they tend to `π/ξ_*` quickly: for `4 ≤ n ≤ 6`
  they agree with it to four digits.
- The numerical values, except for the two tables of Appendix B (without `F_4` at the user and role levels), those in Sections 2, 3 and 5 that [`KernelCertificates`](../KernelCertificates/README.md)
  proves, and the numbers of tokens in Section 5.5, which `AllocationExample.lean` proves; and the rest of the example configuration in
  Section 5.3.
- Sections 4 and 6 to 8: the meaning of the modes, the comparison with other memory systems, the experiments that Section 7
  proposes, and the discussion. The mathematical statements that Sections 6.1 and 7 use are in the two
  tables above.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
