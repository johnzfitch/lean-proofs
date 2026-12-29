# Every Context Casts a Shadow in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Every Context Casts a
Shadow* ([`every-context-casts-a-shadow/every-context-casts-a-shadow-v18c.tex`](https://github.com/johnzfitch/every-context-casts-a-shadow)).

The library proves the statements about the non-holomorphic Eichler integral `g*`, the operators
`ξ_k` and `Δ_k`, the transformation laws, the period cocycle, the trapezoidal sum and the spectrum
of its error, the Mellin transform, the entropies, the null baseline and the appendices. The
spectral theory of the kernel `(y+y')^{-k}` is in the library
[`EichlerKernel`](../EichlerKernel/README.md), and that of the operator `L_k` in
[`RecencyOperator`](../RecencyOperator/README.md). Here these results are used, and restated in the
form in which the paper has them. `CORRESPONDENCE.md` prints the Lean statements next to the paper's
statements.

## Statements

The numbers are those of the PDF.

| Paper | Lean | File |
|---|---|---|
| Remarks 2.1 to 2.3 | not formalized | |
| Section 2.2, distance along the axis is elapsed time | `session_dist` | `SessionMesh.lean` |
| Hypothesis 2.4 | a hypothesis, not formalized | |
| Section 2.2, bounded value vectors do not meet Hypothesis 2.4 for `k > 1` | `softmax_norm_le`, `bounded_values_growth` | `CoefficientGrowth.lean` |
| Equation (5) for a cusp form, only the order of growth: the sum lies between two positive multiples of `X^k` | `coeff_growth_two_sided`, `cuspForm_coeff_not_bounded` | `CoefficientBounds.lean`, `CuspBounds.lean` |
| **Theorem 2.5**, equations (6), (7) | `period_defect`, `shift_defect` | `Mock.lean` |
| Section 2.3, `Φ_m` is a polynomial for integer `k ≤ 0` and a cusp form `g` | `cocycle_polynomial`, `period_polynomial` | `PeriodPolynomial.lean` |
| Section 2.3, `Φ_m` is not a polynomial for `k = 3/2`, proved for every `k > 0` | `period_not_polynomial` | `PeriodNotPolynomial.lean` |
| Remark 2.6, the transformation of the integrand | `form_act`, `rayInt_act` | `Cocycle.lean` |
| Remark 2.7, the period data determine the shadow | `shadow_eq_of_cocycle_eq` | `CocycleModule.lean` |
| Remark 2.7, Haberland's formula; Hypothesis 2.8, Remark 2.9 | not formalized | |
| Definition 3.1, Remark 3.2 | `IsModular`, `IsCuspForm`, `completion`, `IsMock` | `Modular.lean`, `Eichler.lean`, `Mock.lean` |
| Equations (11), (12), (13), Remark 3.3 | `laplacian`, `laplacian_eq_complex`, `xi`, `xi_zagier`, `norm_implementation_constant` | `Maass.lean` |
| Definition 3.4, Remark 3.5, first sentence, Definition 3.1 (iii) | `IsHarmonicMaass`, `IsMock.isHarmonicMaass`, `eichler_growth` | `HarmonicMaass.lean` |
| **Theorem 3.6** | `laplacian_completion`, `IsMock.laplacian_eq_zero` | `Maass.lean`, `Mock.lean` |
| Remark 3.7, equation (14) | `laplacian_eq_xi_xi`, `dbar_eichler` | `Maass.lean` |
| **Theorem 3.8** | `xi_completion`, `IsMock.xi_eq` | `Maass.lean`, `Mock.lean` |
| **Theorem 3.9** | `slash_eichler`, `isMock_iff` | `Mock.lean` |
| Remark 3.10, the cocycle relation | `cocycle_mul` | `Mock.lean` |
| **Theorem 4.1**, equation (18) | `integral_petLaw`, `petersson_weights`, `petersson_weights_unique` | `Weights.lean` |
| Remark 4.2 | `hasDerivAt_petWeight`, `covW_eq_zero_of_isLocalExtr`, `petWeight_two`, `weights_agree_iff` | `Weights.lean` |
| **Theorem 4.3**, equation (15), and the text after it | `eichler_posDef`, `eichler_quadratic_form`, `laplace_eichler`, `laplace_posDef` | `Kernel.lean` |
| The text after Theorem 4.3, completely monotone functions (Bernstein's theorem) | `bernstein`, `completelyMonotone_iff`, `laplace_unique`, `finite_support_iff`, `completelyMonotone_posSemidef`, `completelyMonotone_posDef` | `Bernstein.lean`, `CompletelyMonotone.lean` |
| **Corollary 4.4**, equation (16) | `rkhs_exists`, `rkhs_unique`, `rkhs_inclusion`, `rkhs_inclusion_compact`, `rkhs_sqrt`, `rkhs_norm_ge`, `rkhs_norm_strictly_stronger`, `rkhs_half_line_unbounded` | `ReproducingKernel.lean` |
| Definition 4.5, equation (17), and the text after it | `sessionShadow`, `length_eq_weight` | `Sessions.lean`, `SessionMesh.lean` |
| **Theorem 4.6**, equation (19) | `session_bound`, `sessionIntegral_eq` | `Sessions.lean` |
| **Propositions 4.7 and 4.15**, equation (8) | `defect_norm`, `defect_norm_indep` | `Mock.lean` |
| **Theorem 4.8** | `trapezoid_convergence`, `trapezoid_convergence_mathlib` | `Convergence.lean` |
| Remark 4.9 | `axisIntegral_eq_cocycle`, `eichler_axis`, `defect_S`, `session_completion` | `Mock.lean`, `SessionMesh.lean` |
| Remark 4.10, the rate on a mesh that is uniform in `t` | `trap_rate_sharp` | `TrapezoidSharp.lean` |
| Remark 4.10, the exponential rate on a mesh that is uniform in `log t` | `StripDecay.trap_error`, `log_mesh_convergence`, `log_mesh_truncated` | `StripTrapezoid.lean`, `LogMesh.lean` |
| **Proposition 4.11** | `axis_expansion`, `kernel_phase_const_iff`, `same_phase`, `single_second_deriv_lt_axis` | `AxisPhase.lean`, `Sessions.lean` |
| Proposition 4.11, whole cusp forms (beyond the paper): the size of `F''` on and off the axis | `second_deriv_axis_larger_eventually`, `second_deriv_axis_smaller` | `AxisConditioning.lean`, `AxisSize.lean` |
| Proposition 4.11, whole cusp forms (beyond the paper): the condition number of the integral | `axis_no_cancellation`, `axis_no_cancellation_integral`, `offaxis_cancellation`, `eta_sum_no_cancellation`, `axis_cancellation_of_sign_change` | `AxisConditioning.lean`, `AxisEta.lean` |
| Remark 4.14, `M_k` has finite dimension | `modular_finite` | `FiniteDimension.lean` |
| Remark 4.14, no nonzero forms for `Γ₀(N)` without multiplier unless `k` is an even integer | `modularForm_odd_eq_zero`, `dim_asymptotic_fails_odd`, `trivial_multiplier_eq_zero` | `DimensionRemark.lean` |
| Definition 4.12, equation (20), Remark 4.14 | `IsMock.add_modular`, `approximation_wellposed` | `Projection.lean` |
| Remark 4.13 | not formalized (for its last part see Proposition D.1) | |
| **Theorem 4.16**, equation (23) | `token_wellposed`, `tokenMin_sumTokens` | `Sessions.lean` |
| Remarks 4.17 and 4.18, equations (21), (22) | not formalized | |
| Definition 5.1, equation (24), Remarks 5.2 and 5.3 | `recency_operator`, `laplacian_of_im`, `recency_spectrum`, `lam_antitone_length` | `Recency.lean` |
| Remark 5.4, the Robin conditions and the eigenfunctions | `liouville_robin`, `robin_eigenfunctions` | `Recency.lean` |
| Remark 5.4, the crossing for every `k > 1` and `λ > 0` | `robin_long`, `robin_short`, `robin_crossing` | `Crossing.lean` |
| **Lemma 5.5**, with the constant `Q` and its bound `Q ≤ C₀ (1+Y)^{k+7} (1+1/ε)^{2k+14}` | `graph_norm_residual_polynomial`; the explicit constant `graph_norm_residual_explicit`; coefficients with `|b_n| ≤ A n^m`: `graphConst_le`, `graph_norm_residual_poly`; every real `k`, with a constant that is not specified: `graph_norm_residual` | `GraphNormConstant.lean`, `GraphNormPolynomial.lean`, `Residual.lean` |
| After Lemma 5.5, `g(τ) = η(24τ)` with `k = 3/2` and `N = 576` satisfies the hypotheses, and the exponent of `1+1/ε` is `2k+12`; not the numbers of the example | `eta_24_hypotheses`, `graph_norm_residual_eta` | `EtaGraphNorm.lean` |
| **Theorem 5.6**, equation (25), with the constant `Q` of Lemma 5.5 | `spectral_tail`, `spectral_tail_neumann`, `spectral_concentration_explicit`, `spectral_concentration_polynomial`; every real `k`: `spectral_concentration` | `ErrorSpectrum.lean`, `GraphNormConstant.lean`, `GraphNormPolynomial.lean`, `Residual.lean` |
| The text after Theorem 5.6 | `neumann_needed`, `identity_tail_order` | `ErrorHierarchy.lean`, `TailOrder.lean` |
| **Corollary 5.7**, equation (26) | `gap_coercivity`, `gap_lower_bound`, `harmonic_iff`, `energy_eq_inner_recOp` | `ErrorHierarchy.lean` |
| **Corollary 5.8**, and the text after it | `mode_decay`, `mode_decay_neumann`, `nonharmonic_le`, `tail_le_eta`, `mode_le_eta` | `ErrorHierarchy.lean` |
| **Theorem 5.9**, equations (27), (28) | `balanced_conjugate`, `tikhonov_filter`, `fidelity_formula`, `identity_preserved_best`, `full_hierarchy`, `progressive_resolution`, `resolution_thresholds`, `fidelity_gap_closes` | `Fidelity.lean` |
| Remark 5.10 | not formalized | |
| **Corollary 5.11**, equation (29) | `resolution_threshold_isLeast`, `resolved_count` | `Fidelity.lean` |
| Remark 5.12 | not formalized | |
| **Proposition 5.13** | `recencyOp_rpow`, `mellin_kernel`, `halfU_unitary`, `halfU_recencyOp`, `halfU_balanced`, `symbol_low_pass` | `Mellin.lean` |
| Remark 5.14, without the last paragraph | `fourier_kernel`, `fourier_recency`, `balancedOp_one_not_const`, `recencyOp_not_commute` | `Mellin.lean`, `Commutation.lean` |
| Remark 5.14, the last paragraph, and Section 8.8, item (iv): no commuting differential operator and no common differential equation for `0 < k ≠ 1`; the case `k = 1` | `no_commuting`, `no_common_equation`; `gaillac_gautier`, `psiFun_slOp` | in `EichlerKernel` |
| Remark 5.15 | `normalized_kernel` | `Mellin.lean` |
| Remarks 6.1 and 6.2 | not formalized | |
| **Theorem 6.3**, equation (30), and the text after it | `info_loss`, `petWeight_scale` | `InformationLoss.lean`, `SessionMesh.lean` |
| Remark 6.4, the sampling operator | `sampling_operator`, `centroid_spectral` | `SpectralValues.lean` |
| Remark 6.4, the modes in which two weight profiles disagree | `slow_modes_agree`, `mode_disagreement_sum`, `rapid_modes_agree`, `modeOne_share`, `modeOne_share_gt`, `short_session_share` | `ModeDisagreement.lean` |
| **Theorem 6.5**, equation (31) | `info_loss_correlated` | `InformationLoss.lean` |
| Remark 6.6 | `correlation_not_monotone` | `InformationLoss.lean` |
| **Proposition 6.7**, with the constant `√Q` and the paper's `C_sob` (`sobC`) | `trace_le`, `boundary_trace_explicit`, `boundary_trace_polynomial`; every real `k`: `boundary_trace` | `ErrorHierarchy.lean`, `GraphNormConstant.lean`, `GraphNormPolynomial.lean`, `Residual.lean` |
| Remark 6.8 | not formalized | |
| Definition 7.1, **Theorem 7.2**, equation (32) | `vvSlash`, `mock_packaging` | `HarmonicMaass.lean` |
| Remark 7.3 | not formalized | |
| **Proposition 7.4** | `cocycle_mem_module`, `extension_trivial_iff`, `extension_trivial_iff_polynomial`, `packaging_decomposable_iff` | `CocycleModule.lean`, `Splitting.lean` |
| Definition 7.5, **Theorem 7.6** | `bisection`, `bisection_isHarmonicMaass` | `HarmonicMaass.lean` |
| Hypothesis 8.1 | a hypothesis, not formalized | |
| **Proposition 8.2**, equation (33), and the text after it: the sum over the heads | `head_mass`, `head_sum`, `head_sum_one`, `head_sum_exp`; `head_sum_range`, for rates between two bounds, is not in the paper | `HeadSum.lean` |
| Section 8.2, the growth exponent determines the weight | `growth_exponent_unique`, `cuspForm_weight_of_growth` | `CoefficientGrowth.lean`, `CoefficientBounds.lean` |
| **Proposition 8.3**, equation (34) | `closureResidual`, `null_baseline`, `null_baseline_bound`, `closureResidual_eq_zero` | `NullBaseline.lean` |
| Hypothesis 8.4, equation (35), Conjecture 8.5 | not formalized | |
| **Lemma A.1** | `IsQSeries.bound`, `second_derivative_bound`; Hecke's bound for the `b_n` and the size of the `B_j`: `IsCuspForm.coeff_sq_le`, `IsCuspForm.coeff_le`, `qBound_le` | `Axis.lean`, `Integrand.lean`, `HeckeBound.lean` |
| **Lemmas B.1, B.2** | `differentiated_integrand_bounds`, `mixed_partial_bounds` | `Integrand.lean` |
| **Lemma B.3** | `differentiated_trapezoid`, with the bounds of Lemma B.2 `differentiated_trapezoid_explicit`; the relation `L_k R = -y² R'' - k y R'`: `recOp_eq`; the derivatives of the residual: `iteratedDeriv_shadowResidual`, `differentiated_residual` | `Integrand.lean`, `DifferentiatedResidual.lean` |
| Appendix C.1 | `kernel_det_pos`, `kernel_det_formula`, `eigenfunction_det_pos`, `counting_law` | `Fidelity.lean` |
| Appendix C.2 | `rayleighCos_formula`, `rayleighCos_one_lt_zero`, `cosine_order_reversed` | `CosineModes.lean`, `CosineOrder.lean` |
| Appendix C.3, the values of `λ_1`, `λ_2`, `λ_3` | `spectral_values` | `SpectralValues.lean` |
| Table 1, the fidelities | `table_one`, `table_one_log` in the library [`KernelCertificates`](../KernelCertificates/README.md) | |
| Appendix C.3, the overlaps | not formalized | |
| **Proposition D.1** | `eta_24_isCuspForm`, `eta_dense`, `eta_dense_L2` | `EtaCusp.lean`, `EtaDense.lean` |
| Appendix D, the text after the proof: finite combinations are cusp forms, for a subgroup that is not computed | `eta_combination_isCuspForm`, `eta_sub_isCuspForm` | `EtaCombination.lean` |

## Where the formal statement differs from the paper

- **Functions on the upper half-plane** are functions `ℂ → ℂ` of which only the values at `Im τ > 0`
  matter. The integrals from `-τ̄`, from `d/c` and from `1/m` to `i∞` run along vertical rays, and
  powers are principal branches.
- **Modular forms.** Mathlib has modular forms of integer weight. `IsModular` is the definition for
  a real weight, with a multiplier of modulus one on a subgroup of finite index, bounded at every
  cusp. A modular form of Mathlib is one in this sense (`isModular_of_mathlib`). The consistency
  condition of a multiplier system is not assumed, except in Remark 3.10. The shadow has the
  conjugate multiplier.
- **Equation (5).** The paper cites the asymptotic formula `Σ_{ℓ≤X} |a_ℓ|² ~ C X^k` from Rankin.
  `coeff_growth_two_sided` is weaker: for a nonzero cusp form of real weight `k > 0` the sum lies
  between two positive multiples of `X^k` for all large `X`. That the quotient has a limit is not
  proved. The weaker statement is enough for the text after Hypothesis 2.4 and for Section 8.2: a
  nonzero cusp form of weight `k > 1` does not have bounded coefficients, and the exponent of the
  growth is the weight.
- **Remark 2.7.** That the periods `P_γ` determine the shadow is proved for cusp forms and every
  real `k`, as a consequence of Proposition 7.4. The paper cites it for integer weights `2-k ≥ 2`.
- **Definition 3.1.** `IsMock` contains neither the condition that `g` is a cusp form if `k ≤ 1` nor
  the growth condition (iii). They are hypotheses of the theorems that need them. Theorems 2.5, 3.6,
  3.8, 3.9 and 7.6 have the hypothesis that `g` is a cusp form or `k > 1`.
- **Definition 3.1 (iii), Remark 3.5 and Theorem 7.6.** The paper asks for at most linear exponential
  growth of the completion at each cusp. `IsMock.isHarmonicMaass` and `bisection_isHarmonicMaass` ask
  for it of the holomorphic part, on vertical strips. This is the same condition, because `g*` has at
  most linear exponential growth at the cusps, on vertical strips (`eichler_growth`); the equivalence
  is not stated as a theorem. In Theorem 7.6 both forms have the same multiplier.
- **Theorem 3.9** is stated as an equivalence. Condition (ii) of Definition 3.1 contains the
  transformation law, so the content is the formula `g*|_k γ - g* = -P_γ`.
- **Theorem 4.1.** "The average of a continuous function" is the almost sure limit of the weighted
  averages for recencies that are drawn independently from the normalized measure `y^{k-2} dy`.
- **The text after Theorem 4.3.** The paper cites the theorem on completely monotone functions;
  `bernstein` proves it. "The representing measure has infinite support" is stated as a condition on
  `φ`: it is not a finite sum `Σ c_s e^{-sy}` with `s, c_s ≥ 0`. The two conditions are equivalent
  (`finite_support_iff`). `laplace_posDef` has the condition on the measure.
- **Corollary 4.4** is on `[ε, Y]`. On `(0,∞)`, for `k > 1`, the inclusion in the weighted `L²`
  space is not bounded.
- **Theorem 4.8.** The statements that use it also have its hypothesis that the multiplier of `g` is
  `1` at `(1,1;0,1)` and at `(1,0;-N,1)`. That holds without a multiplier and for powers of the theta
  multiplier. The shadow is scalar.
- **Theorem 4.8.** The mesh is a partition with unequal steps of length at most `δ`, and `‖F''‖_∞`
  is any bound of `|F''|` on `[ε, Y]`.
- **Lemma 5.5, the second inequality of (25) and Proposition 6.7.** The constant `Q` of the paper is
  `graphConst`, for `k ≥ 0`, and `C₀` is `polyConst`. The first inequality of Lemma 5.5 does not use
  that `g` is modular: it is proved for every `g` that is holomorphic on the upper half-plane and has
  the two decay bounds on the axis and the bounds `B_j`. A cusp form has them under the hypotheses of
  Theorem 4.8. The bound of `Q` uses Hecke's bound, which is proved for every real weight. For `k < 0`
  there are the same three inequalities with a constant that depends on `ε` and `Y` in a way that is
  not specified.
- **Remark 4.10.** The step is at most `1`, and the constant depends on `a`. The error of the full
  sum is bounded for every real `k`, every subgroup of finite index and every multiplier of modulus
  one. For the sum cut to `[ε, Y]` the hypotheses are those of Theorem 4.8. The theorem of Trefethen
  and Weideman is proved for functions that decay like `e^{-|Re z|}` in the strip.
- **Proposition 4.11.** The exact parts are proved: at `x = 0` the integrand is a sum of fixed
  coefficients times positive functions of `t`; for `k > 0` the phase of the kernel is constant
  exactly for `x = 0`, and for a single term `|F''(t)|` is strictly larger at `x = 0` than at any
  `x ≠ 0`. Beyond the paper, if `b_n ≥ 0`, all terms of the quadrature sum have a common phase, and
  the comparison of `|F''|` holds for the whole series (`norm_second_deriv_lt_axis`). The condition
  `b_n ≥ 0` holds for the theta series without its constant term, `Σ_{n≥1} e^{2πin²τ}`. It is known,
  and not proved here, that nonzero cusp forms for a congruence subgroup never satisfy it.
- **Proposition 4.11, whole cusp forms.** The paper makes no comparison of `|F''|` for a whole cusp
  form. Both directions occur. For every nonzero shadow, `k > 0` and a given `x ≠ 0`, `|F''(t)|` is
  larger at `x = 0` than at `x` for all large `t`; how large depends on `x`. For `g = η(24τ)`,
  `k = 3/2` and `y = 1` it is at most `45` at `x = 0` for all `t ≥ 1/25`, and at least `88` at
  `x = 1/48`, `t = 1/25`. What the axis gives is in the conditioning. If the shadow has a constant
  sign on the axis, the absolute value of the integral over `[ε, Y]` is the integral of the absolute
  value, and the same holds for quadrature sums with weights `≥ 0`. On every path with `x ≠ 0` the
  absolute value of the integral is strictly smaller (`offaxis_cancellation`, for every nonzero
  shadow and `k ≠ 0`). By how much is not stated, and for a quadrature sum the strict inequality is
  not stated. Combinations of the `η(24tτ)` with coefficients `≥ 0` have a constant sign on the
  axis. The condition on the sign is needed: for the cusp form `η(24τ) - c η(48τ)` with a suitable
  `c > 0` a quadrature sum with two nodes is zero on the axis, and not zero at `x = 1`.
- **Definition 4.12 and Remark 4.14.** The feasible set is `h₀ + M_k`, as in the text of the remark.
  That `M_k` has finite dimension is proved for every real weight and every multiplier of modulus
  one, by an elementary argument in place of the theorem of Riemann and Roch. The formula for the
  dimension in the remark is not proved. Without a multiplier it is false if `k` is not an even
  integer (see point 11 below).
- **Theorem 4.16** is for any bounded linear map between real Hilbert spaces, and then for the sum
  of the tokens.
- **Section 5.** The functions `R` have values in a finite-dimensional Euclidean space. `R ∈ H²` is
  `H2Dom`: `y^k R'` is absolutely continuous and `L_k R` is square integrable. The operator `T_PT`
  and its eigenvalues are those of `EichlerKernel`, in the variable `t = log y`;
  `balanced_conjugate` is the unitary map to the balanced kernel in the variable `y`.
- **Theorem 5.9(a).** The eigenfunction `ψ_0` is given up to sign, so "`ψ_0 > 0`" is "`ψ_0` has one
  sign".
- **Remark 6.4.** "Disagreement in the mode `φ_n`" is `W_n - W'_n`, where
  `W_n = Σ_j w_j μ_k(I_j)⁻¹ ∫_{I_j} φ_n dμ_k` is the coefficient of `c_n` in `wᵀ A c`. "Captured
  similarly" is the bound `(λ_n ∫_ε^Y y^{-k} dy)^{1/2} Σ_j |w_j - w'_j|` for two profiles with the
  same sum.
- **Theorem 6.5.** The condition `ρ_jj = 1` is not needed.
- **Theorem 7.2** is a pointwise identity at the points `τ` with `g(τ) ≠ 0`.
- **Proposition 7.4.** "The extension class is trivial" is the statement that the cocycle is a
  coboundary `P_γ = p|_k γ - p`. For integer `k = -n ≤ 0` the function `p` is a polynomial of degree
  at most `n`, and for real `k` a holomorphic function with `|p(τ)| ≤ K (|τ|^ρ + (Im τ)^{-σ})`,
  which is the module of Knopp and Mawi. The shadow is a cusp form, as in the last sentence of the
  proposition. The theorem is proved for every real `k`, not only for integers and `3/2`. It is the
  injectivity in the Eichler-Shimura isomorphism and in the theorem of Knopp and Mawi; the
  surjectivity is not part of the proposition and is not proved. That the values `P_γ` lie in the
  module is `cocycle_mem_module`.
- **Proposition 8.3.** The bound for a fixed `d` holds for all entries with a finite fourth moment.
- **Proposition D.1.** `η(24tτ)` is a cusp form for `Γ₀(24t)` with some multiplier of modulus one.
  Finite combinations are cusp forms for some subgroup of finite index of `SL(2,ℤ)`
  (`eta_combination_isCuspForm`). The multipliers and the subgroup are not computed, so it is not
  proved that the combinations lie in `S_{1/2}(Γ₁(M))`.


## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

1. **Definition 3.1 and Theorems 3.6, 3.8, 3.9 lacked the hypothesis that `g` is a cusp form or
   `k > 1`.** For a shadow with a nonzero constant term and `k ≤ 1` the integral `g*` does not
   converge (`not_integrableOn_form`). An example is the Eisenstein series `E₄`, a modular form of
   weight `2-k` for `k = -2` (`eisenstein_diverges`). Theorem 2.5 had the hypothesis, and the proof
   of Theorem 3.9 named it for the convergence at `d/c`. Condition (i) of Definition 3.1 now asks for
   a cusp form if `k ≤ 1`.
2. **Definition 3.1 did not restrict the growth of `f` at the cusps, so the completion need not have
   been a harmonic Maass form.** Remark 3.5 said that it is one, and Theorem 7.6 used it. For
   `f = exp(j)`, `g = 0`, `k = 0` all conditions of Definition 3.1 held, and condition (iii) of
   Definition 3.4 failed (`exp_jFun_not_isHarmonicMaass`). Definition 3.1 now has the condition (iii)
   that the completion has at most linear exponential growth at each cusp, and the proof of Theorem
   7.6 names the growth.
3. **Theorem 4.6 needed `k ≥ 0`.** The proof used `(t+y)^{-k} ≤ y^{-k}`. For `k = -1`, one session
   with `h = 1` on `[0,1)` and `y = 1/10` the left side is `0.6 |c_k|` and the right side
   `0.1 |c_k|` (`session_bound_fails`). The bound is now stated for `k ≥ 0`.
4. **Theorem 4.8 needed `k ≥ 0`**, for the same reason. For `g = Δ`, `k = -10`, `N = 1`, `y = 1` no
   constant `C'` works for all partitions (`trapezoid_convergence_fails`): the tail of the integral
   is of the order `Y^{10} e^{-2πY}`. Lemmas A.1, B.1 and B.2 needed it too: for `k < 0` and constants
   `B_j` that bound the derivatives of `g` the right sides can be negative
   (`integrand_bounds_fail`). Theorem 4.8 and Lemma A.1 now have the condition `k ≥ 0`, and Lemmas
   B.1 and B.2 have the hypotheses of Lemma A.1.
5. **Theorem 6.5 did not state** that `Σ` is positive definite and that `w`, `w'` are not
   proportional. Without them the entropy (31) is not defined. Theorem 6.3 stated both, and Theorem
   6.5 now does too.
6. **The comparison in the proof of Proposition 4.11 went the other way for the single terms.** The
   proof said that the oscillating factors at `x ≠ 0` add terms to `F''` that increase `‖F''‖_∞`,
   and the proposition gave this as the reason for better-conditioned quadrature on the axis. On the
   path `x + it` the factor `e^{2πinx}` does not depend on `t`. For `k > 0` and `g = e^{2πinτ}`, and
   for every series with coefficients `b_n ≥ 0` that are not all zero, `|F''(t)|` is strictly larger
   at `x = 0` than at any `x ≠ 0`, for every `t > 0` (`single_second_deriv_lt_axis`,
   `norm_second_deriv_lt_axis`). At `x = 0` the three terms of the product rule have the same phase
   and add up, and the kernel is largest there. For a cusp form the coefficients do not all have one
   sign, and both directions occur (`second_deriv_axis_larger_eventually`,
   `second_deriv_axis_smaller`). The two exact observations of the proposition, on the terms and on
   the kernel at `x = 0`, were correct. The proposition now says that the gain on the axis is in the
   phase, and that `|F''(t)|` of a single term is largest at `x = 0`. It compares nothing for a
   whole cusp form.
7. **Remark 5.4 had half of its argument.** It said that the fidelities of `v_0` and `v_1` cross for
   every `k > 1` and `λ > 0`, and argued about long intervals only. The statement was correct: that
   `v_0` is above `v_1` on short intervals is `robin_short`. The remark now has an argument for short
   intervals too, which uses the trace of the kernel operator.
8. **Lemma 5.5 did not say how its constant depends on `ε` and `Y`.** For fixed `ε` and `Y` the
   terms `e^{-2πY}` and `e^{-2π/(Nε)}` are constants, so with an arbitrary constant the bound shows
   no rate in them. The lemma now has an explicit constant `Q`, a bound of `Q` by a polynomial in `Y` and
   `1/ε`, and a proof of both (`graph_norm_residual_polynomial`).
9. **Proposition 8.3 did not name the mode of convergence** of `η` to `1/√2`. It is convergence in
   probability (`null_baseline`), and the proposition now says so.
10. **Theorem 4.8 and Definition 7.5 left out what they assume about multipliers.** The rates
    `e^{-2πY}` and `e^{-2π/(Nε)}` need a multiplier that is `1` at `(1,1;0,1)` and `(1,0;-N,1)`. For
    `g = η`, of weight `1/2` on `SL₂(ℤ)`, the tail is of the order `e^{-2πY/24}`. The sum of two mock
    modular forms with different multipliers has no transformation law of this kind. Theorem 4.8 now
    has the condition, and Definition 7.5 says what `f_A` and `f_B` are and that their multipliers
    agree.
11. **Remark 4.14 stated the formula `dim M_k(Γ₀(N)) ~ (k-1)ψ(N)/12` for `k > 1`.** It can hold
    only for even integers `k`: for odd `k` every form for `Γ₀(N)` is zero, because `-1` lies in
    `Γ₀(N)` (`modularForm_odd_eq_zero`, `dim_asymptotic_fails_odd`), and the same is true for every
    real `k` that is not an even integer, as long as no multiplier is named
    (`trivial_multiplier_eq_zero`). The remark now has the formula for even `k ≥ 2`, as `N → ∞`. It
    needs only that the dimension is finite, and that is proved for all real weights.
12. **Remark 6.4 said that rapidly varying modes are the primary source of disagreement of two
    weight profiles.** This depends on the sessions and was false in general. For fixed profiles the
    squares of the disagreements have the finite sum `Σ_j (w_j - w'_j)²/μ_k(I_j)`, so the
    disagreement tends to zero in rapidly varying modes. For two sessions of equal logarithmic
    length, `k = 3/2` and `Y/ε = 100`, the slowest nonconstant mode has more than three quarters of
    the sum, for any two different profiles with the same sum (`modeOne_share_gt`; the value is
    about `0.79`). For two sessions of which the older one is short, the sentence was right: the share
    of any finite number of modes tends to zero with the length of the older session
    (`short_session_share`). That slowly varying modes are captured similarly is true for all
    sessions (`slow_modes_agree`). The remark now says which modes carry the disagreement in these two
    cases.

The next point describes the text before 27 December 2026.

13. **Lemmas A.1 and B.3 left out two steps.** Lemma A.1 used that the coefficients of a cusp form grow at
    most polynomially and gave no reason; it is Hecke's bound (`IsCuspForm.coeff_sq_le`). Lemma B.3 said
    that its estimate gives the bound of Lemma 5.5 together with Lemmas B.1 and B.2. The parts of the
    integral outside `[ε, Y]` are needed too (`differentiated_residual`). The paper now says both.

The paper uses `k = 3/2`, and there points 3 and 4 do not matter.

Proposition 7.4 has no proof in the paper, which cites theorems of Eichler, Shimura, Knopp and Mawi.
`Splitting.lean` has a direct proof. If `P_γ = p|_k γ - p`, then `(p + g*) g` transforms with weight
two, and Green's formula gives `∫ y^{-k} |g|² = 0`.

## Not formalized

- Hypotheses 2.4, 2.8, 8.1, 8.4 and Conjecture 8.5. They are about trained models or are open.
- The theorem of Rankin and Selberg behind (5), that `Σ_{ℓ≤X} |a_ℓ|² / X^k` has a positive limit. It
  is cited in the paper. Here only the order of growth is proved.
- Remarks 2.1 to 2.3, 2.7 (Haberland's formula), 2.9, 4.13, 4.17, 4.18, 5.10, 5.12, 6.1, 6.2, 6.8
  and 7.3: interpretation, the description of the pipeline, or results that are cited.
- Remark 3.5, the comparison with Selberg's spectral parameter.
- The numbers of the example after Lemma 5.5, among them `C_g = 1` for `η(24τ)`.
- Remark 4.14: the asymptotic formula for the dimension of `M_k(Γ₀(N))`, `k ≥ 2` even, as `N → ∞`.
- Remark 6.4, the sentence that the conditional entropy measures the variance in the modes where the
  profiles disagree. It is an interpretation.
- The numerical values for `k = 3/2` in Section 5 and Appendix C.3, except for the eigenvalues `λ_1`,
  `λ_2`, `λ_3` of `L_k`, and the fidelities and thresholds that `KernelCertificates` proves.
- Appendix D, the text after the proof: that finite combinations of the `η(24tτ)` lie in
  `S_{1/2}(Γ₁(M))`. Proved is that they are cusp forms for some subgroup of finite index.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
