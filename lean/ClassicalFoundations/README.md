# Classical Foundations in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Mock Modular Forms and the
Geometry of Forgetting: Classical Foundations for Spectral Memory*
([`mock-modular-foundations/01b-classical-foundations.tex`](https://github.com/johnzfitch/mock-modular-foundations)).

Many results of the paper are also in *Every Context Casts a Shadow* or in *The Measure Deformation Bridge*, and are proved in
the libraries for these papers. This library proves what is new or formulated differently, and uses the others:
[`ContextShadow`](../ContextShadow/README.md) (CS in the table below) has the mock modular forms, the completion,
the quadrature and the error estimates; [`MeasureDeformation`](../MeasureDeformation/README.md) (MD) has the family `T_α`;
[`EichlerKernel`](../EichlerKernel/README.md) has the kernel operators and their eigenvalues;
[`RecencyOperator`](../RecencyOperator/README.md) has the operator `L_k`. The results on Section 3.2 (the extension to
`A²_k(ℍ)`) and on Theorem 5.3 are new here. `CORRESPONDENCE.md` prints the Lean statements next to the paper's
statements.

## Statements

The numbers are those of the PDF. A file name without a folder is in this library.

| Paper | Lean | File |
|---|---|---|
| Definition 2.1, equations (1), (2) | `IsMock`, `completion`, `eichler`, `IsModular`, `IsCuspForm` | CS `Modular.lean`, `Mock.lean` |
| Remark 2.2, multipliers | the hypotheses on the multiplier in the statements | |
| Remark 2.3, equations (3) to (5) | `norm_implementation_constant`, `xi_zagier`, `laplacian_eq_complex` | CS |
| Definition 2.4, Remark 2.5 | `IsHarmonicMaass`, `IsMock.isHarmonicMaass`, `exp_jFun_not_isHarmonicMaass` | CS |
| **Theorem 2.6**, equation (6) | `laplacian_completion`, `IsMock.laplacian_eq_zero` | CS |
| Remark 2.7 | `laplacian_eq_xi_xi` | CS |
| **Theorem 2.8** | `xi_completion`, `IsMock.xi_eq` | CS |
| **Theorem 2.9** | `slash_completion_iff`, `isMock_iff`, `slash_eichler` | CS |
| Remark 2.10, the shadow is determined by the cocycle | `shadow_unique_of_cocycle` | `Uniqueness.lean` |
| **Theorem 3.1**, equations (7), (8) | `period_defect`, `shift_defect`, `period_polynomial`, `period_not_polynomial` | CS |
| Equation (9), the norm of `Φ_m` | `cocycle_decay`, `period_norm_finite` | `PeriodNorm.lean` |
| Remarks 3.2, 3.3, 3.4 | not formalized | |
| **Theorem 3.5**(i), the extension | `extension_axis`, `extension_differentiableOn`, `extension_unique`, `extension_mem_bergman`, `extension_not_mem_bergman` | `Extension.lean`, `Bergman.lean` |
| Step 1 of the proof, restriction to the axis | `integral_kerF_mul`, `memLp_kerF_iff`, `isClosed_bergman`, `bergman_restriction`, `exists_rkhsC` | `BergmanKernel.lean`, `Bergman.lean` |
| Step 2 of the proof, the slash action on `A²_k(ℍ)` | `InBergman.slashR`, `InBergman.slash` | `SlashAction.lean` |
| **Theorem 3.5**(ii), the cocycle | `defect_mul`, `norm_extension_le`, `defect_mem_module`, `defect_mem_bergman` | `Extension.lean`, `SlashAction.lean` |
| **Theorem 3.5**(iii), the shadow | `shadow_of_extension_eq_zero` | `Extension.lean` |
| **Theorem 3.5**(iv), the completion | `completion_harmonic`, `completion_defect`, `completion_defect_T`, `completion_not_invariant`, `completion_not_isHarmonicMaass` | `Extension.lean` |
| **Theorem 3.5**(v), bounded interval | `progressive_resolution` | CS |
| Remarks 3.6, 3.7, 3.8 | not formalized | |
| **Theorem 3.9**, equation (10) | `info_loss` | CS |
| Remark 3.10, the sampling operator and the modes in which two weight profiles disagree | `sampling_integral` in `Mellin.lean`; `sampling_operator`, `slow_modes_agree`, `modeOne_share`, `modeOne_share_gt`, `short_session_share` | CS |
| **Theorem 3.11**, equation (11), Remark 3.12 | `info_loss_correlated`, `correlation_not_monotone` | CS |
| Remark 3.13 | not formalized | |
| **Theorem 4.1** | `petersson_weights`, `petersson_weights_unique`; the last part of the proof: `uniform_time_weights` | CS; `Construction.lean` |
| Remark 4.2 | `hasDerivAt_petWeight`, `petWeight_two`, `weights_agree_iff` | CS |
| **Theorem 4.3**, equation (12) | `laplace_eichler`, `eichler_posDef`, `eichler_quadratic_form` | CS |
| **Corollary 4.4**, equation (13) | `rkhs_exists`, `rkhs_unique`, `rkhs_inclusion`, `rkhs_sqrt`, `rkhs_half_line_unbounded`; the dilations: `dilation_form` | CS; `Construction.lean` |
| Definition 4.5, equations (14), (15) | `sessionShadow`; the weights: `storeWeight` | CS; `Construction.lean` |
| **Theorem 4.6**, equation (16) | `session_bound`, `session_bound_fails`; the same for the vectors `w_j h_j`: `session_period_integral`, `session_period_integral_fails` | CS; `Construction.lean` |
| The text after Theorem 4.6 | `eichler_axis`, `axisIntegral_eq_cocycle`, `defect_S`, `session_completion` | CS |
| **Propositions 4.7 and 4.15** | `defect_petersson`, `period_norm_finite` | `PeriodNorm.lean` |
| **Theorem 4.8** | `trapezoid_normalized`; for `k < 0`: `trapezoid_convergence_fails` | `Construction.lean`; CS |
| Remark 4.9 | not formalized | |
| Remark 4.10 | `log_mesh_convergence`, `log_mesh_truncated` | CS |
| **Proposition 4.11** | `condNumber_imaginary_axis`, `one_le_condNumber`, `axisSeries_pos_strictAnti`, `cuspForm_coeff_eq_zero` | `Construction.lean` |
| **Proposition 4.11**, the comparison with vertical lines `x ≠ 0` | `axis_expansion`, `same_phase`, `kernel_phase_const_iff`, `norm_second_deriv_axis`, `norm_second_deriv_lt_axis` | CS |
| Definition 4.12, equation (17), Remark 4.14 | `approximation_wellposed`, `modular_finite` | CS |
| Remark 4.13 | not formalized | |
| **Theorem 4.16**, equation (20) | `tikhonov_matrix`; for operators: `token_wellposed` | `Construction.lean`; CS |
| Remarks 4.17, 4.18 | not formalized | |
| Definition 5.1, equation (21) | `recency_operator`, `recency_spectrum` | CS |
| Remark 5.2, **Theorem 5.3**(a) | `restriction_identity` | `CompletionTheorem.lean` |
| **Theorem 5.3**(b) | `dilation`, `matrix_coefficient`, `symbol_of_matrix_coefficient`, `bergDil_isometry`, `matrix_coefficient_bergman` | `CompletionTheorem.lean` |
| **Theorem 5.3**(c) | `eq_zero_of_cocycle_eq_zero`, `shadow_unique`; the order of the `F_n`: `full_hierarchy` | `Uniqueness.lean`; CS |
| **Theorem 5.3**(d) | `gap_limit`, `laplacian_im_cpow`, `laplacian_threshold` | `CompletionTheorem.lean` |
| Remark 5.4 | not formalized; the statements it refers to are Theorems 3.5, 4.3 and 5.3(a) | |
| **Corollary 5.5**, the strict order of the fidelities for `dμ = y^{k-1}dy` and for the Petersson measure `y^{k-2}dy` | `full_hierarchy`; `opK_hierarchy`; for other measures and the minimizer see below | CS; `EichlerKernel` |
| **Corollary 5.6**, the first two sentences and item (1) | `shadow_only`; for arbitrary corrections: `correction_add`, `correction_not_unique` | `Uniqueness.lean`; `Correction.lean` |
| **Corollary 5.6**, item (2), `f + g*` is a harmonic Maass form | `IsMock.isHarmonicMaass` | CS |
| Remark 5.7 | not formalized | |
| Remark 5.8 | `liouville_robin`, `robin_eigenfunctions`, `robin_crossing` | CS |
| **Lemma 5.9** | `graph_norm_control`; with the constant `Q` and its bound by a polynomial in `Y` and `1/ε`: `graph_norm_residual_polynomial` | `ErrorHierarchy.lean`; CS |
| **Theorem 5.10**, equation (22) | `spectral_tail`, `spectral_concentration`, `neumann_needed`; the second bound: `spectral_tail_graph` | CS; `ErrorHierarchy.lean` |
| **Corollary 5.11**, equation (23) | `gap_stability`, `gap_stability_fails` | `ErrorHierarchy.lean` |
| **Corollary 5.12** | `mode_hierarchy`, `mode_decay_recOp` | `ErrorHierarchy.lean` |
| **Theorem 5.13**, equations (24), (25) | `rayleighCos_formula`, `rayleighCos_one_lt_zero`, `full_hierarchy`, `identity_preserved_best`, `progressive_resolution`, `resolution_thresholds`, `fidelity_formula`, `cosine_order_reversed` | CS |
| Remark 5.14 | not formalized | |
| **Corollary 5.15**, equation (26) | `resolution_threshold_isLeast`, `resolved_count` | CS |
| Table 1 | `table_one`, `table_one_log` in the library [`KernelCertificates`](../KernelCertificates/README.md) | |
| Remark 5.16 | not formalized | |
| **Proposition 5.17**(i), (ii) | `mellin_eigenvalue`, `mellin_kernel_range` | `Mellin.lean` |
| **Proposition 5.17**, the map `U` and the symbol | `halfU_unitary`, `halfU_recencyOp`, `halfU_balanced`, `symbol_low_pass` | CS |
| Remark 5.18, the whole line | `fourier_kernel`, `fourier_recency`; `line_symbol`, `line_recency` | CS; MD |
| Remark 5.18, the last paragraph, and Section 10.7, item (iv): no commuting differential operator for `0 < k ≠ 1` | `no_commuting`, `exists_commuting_iff`; for order two: `no_commuting_order_two` | `EichlerKernel` |
| Section 10.7, item (iv), `k = 1` | `gaillac_gautier`, `psiFun_slOp` | `EichlerKernel` |
| Remark 5.19 | `symbol_decay`, `plancherel_density` | MD |
| Remark 5.20 | not formalized | |
| Definition 6.1 | `opTheory`, `opImpl`, `opConj`, `three_operators`, `opConj_eq_factor`; that `Y = 1` is needed: `length_eq_iff` | MD |
| Definition 6.2 | `family`; on functions: `deformOp` | MD; `Deformation.lean` |
| **Theorem 6.3** | `hierarchy_invariance`, `main_i` to `main_iv`, `main_iii_fails` | MD |
| **Corollary 6.4** | `conservative`, `conservative_fails` | MD |
| **Proposition 6.5**, equation (27) | `reflection`; for the eigenpairs: `deformOp_reflect`, `reflection_eigenpair` | MD; `Deformation.lean` |
| **Proposition 6.6** | `rho_neg`, `rho_tendsto`, `gap_amplified` | MD |
| Remark 6.7 | `ground_below_threshold`, `lower_ground` | MD |
| Table after Remark 6.7 | `table_alpha_zero`, …, `table_alpha_one`, `gap_ratios` in `KernelCertificates` | |
| **Theorem 7.1** | `rope_inner_product`, `hardyNorm_expI_mul`, `rope_subspace` | `Rope.lean` |
| Remarks 7.2, 7.3 | not formalized | |
| Definition 8.1, **Theorem 8.2**, equation (28) | `packaging_identity` (`vvSlash` in CS) | `PeriodNorm.lean` |
| Remark 8.3 | not formalized | |
| **Proposition 8.4** | `extension_trivial_iff`, `extension_trivial_iff_polynomial`, `packaging_decomposable_iff` | CS |
| Definition 8.5, **Theorem 8.6** | `bisection`, `bisection_isHarmonicMaass` | CS |
| Remarks 9.1, 9.2 | not formalized | |
| **Proposition 9.3**, with the constants `C_sob` and `√Q` | `trace_le`, `boundary_trace_explicit`, `boundary_trace_polynomial`; every real `k`: `boundary_trace` | CS |
| Remark 9.4 | not formalized | |
| **Proposition 10.1**, equation (29) | `null_baseline`, `null_baseline_bound`, `closureResidual_eq_zero` | CS |
| Equation (30), for the packaging of Theorem 8.2 | `packaging_intertwines` | `PeriodNorm.lean` |
| Hypothesis 10.2, Remark 10.3, Conjecture 10.4 | not formalized | |
| **Lemma A.1** | `IsQSeries.bound`, `second_derivative_bound`; that the series `B_j` converge: `IsCuspForm.coeff_le`, `qBound_le` | CS |
| **Lemmas A.2, A.3** | `differentiated_integrand_bounds`, `mixed_partial_bounds` | CS |
| **Lemma A.4** | `differentiated_trapezoid`, `differentiated_trapezoid_explicit`, `differentiated_residual` | CS |

The supplement of the paper (`01b-supplement.tex`) has no new results. Its proof of Theorem 4.3 is that of
`eichler_quadratic_form` and `eichler_posDef`, its formulas for Theorem 5.13 are `rayleighCos_formula` and
`rayleighCos_one_lt_zero`, and that the order of the fidelities does not pass to the cosines is `cosine_order_reversed`, for
short intervals; all are in CS. The limit theorem of Szegő is cited there and is not formalized.

## Where the formal statement differs from the paper

For the results that are proved in another library, the README of that library has the full list.

- **Functions on the upper half-plane** are functions `ℂ → ℂ` of which only the values at `Im τ > 0` matter.
  Integrals to `i∞` run along vertical rays, and powers are principal branches. A multiplier is a function of
  modulus one on a subgroup of finite index of `SL₂(ℤ)`.
- **Definition 2.1.** `IsMock` contains neither the condition that `g` is a cusp form if `k ≤ 1` nor the growth
  condition (iii). They are hypotheses of the theorems that need them: `g` is a cusp form, or `k > 1`, in every
  statement in which `g*` or a period of `g` occurs. Theorem 3.5(iii) is about cusp forms.
- **Definition 2.1(iii), Remark 2.5 and Theorem 8.6.** The paper asks for at most linear exponential growth of the
  completion at each cusp. The theorems ask for it of the holomorphic parts, on vertical strips. This is the same
  condition, because `g*` has at most linear exponential growth at the cusps, on vertical strips
  (`ContextShadow.eichler_growth`); the equivalence is not stated as a theorem.
- **The sign of `P_γ`.** The proof of Theorem 2.9 writes `P_γ = g*|_k γ - g*` and `f|_k γ - f = -P_γ`. The function
  `cocycle k g γ` of `ContextShadow` is the integral of equation (8), so `f|_k γ - f = cocycle k g γ` and
  `g*|_k γ - g* = -cocycle k g γ`. It is the negative of the paper's `P_γ`.
- **Theorem 3.5.** The reconstruction is a finite sum with complex coefficients and `y_j > 0`. The paper has `k > 1`
  throughout. The parts (i) without the membership in `A²_k(ℍ)`, (ii), (iii) and (iv) are proved for every real
  `k > 0`.
  - (i) The proof in the paper cites the restriction to the imaginary axis from the theory of the discrete series.
    Here it is proved: the point evaluations of `A²_k(ℍ)` are inner products with `(τ+iy)^{-k}`, by the mean value
    property in the disc.
  - Step 2 of the proof says that `SL₂(ℝ)` acts on `A²_k(ℍ)` by a unitary representation. Proved is that `F|_k g` lies in
    `A²_k(ℍ)` and has the norm of `F`, for every real matrix `g` with determinant `1` and every real `k`. The relation for
    products is `slash_mul` in `ContextShadow`, for `Γ ⊆ SL₂(ℤ)` with a multiplier system. For real `k` that is not an
    integer it holds in `SL₂(ℝ)` only up to factors of modulus one.
  - (ii) The cocycle relation has the hypothesis that `ν` is a multiplier system of weight `k` (`IsMultiplier`). The
    coefficient module is the space of holomorphic functions with
    `|F(τ)| ≤ K (|τ|^ρ + (Im τ)^{-σ})`. For `k > 1` the `Φ_γ` are also elements of `A²_k(ℍ)`.
  - (iii) "The zero shadow" is the statement that a cusp form whose period cocycle is `Φ` plus a coboundary is
    zero. The paper cites the isomorphism of Knopp and Mawi, and Neururer. Only the injectivity is needed, and it is proved
    in `ContextShadow`.
  - (iv) The transformation law fails for every translation `T^h ∈ Γ`, `h ≥ 1`. A subgroup of finite index contains one, and
    `h = 1` if `T ∈ Γ`. The value of the multiplier at `T^h` may be any number of modulus one.
- **Theorem 3.11.** The condition `ρ_jj = 1` is not needed.
- **Theorem 4.6.** In `session_bound` the constant phase `i^{1-k}` stands in front of the integral. `session_period_integral`
  is the statement for the vectors `w_j h_j`, with the Petersson weights `w_j`. The embeddings are vectors with complex
  entries and enter conjugated, as in equation (16); for the real vectors of the paper the conjugation has no effect. The remark after the theorem on the Fricke involution at
  level `N` is not formalized; the inversion `S` is.
- **Propositions 4.7 and 4.15** are stated for a mock modular form with the given shadow. The equality of the norms holds
  over every measurable set in the upper half-plane; that the norm is finite is proved for the standard fundamental
  domain and `k > 0`.
- **Lemma 5.9.** `graph_norm_control` holds for every real `k`, with a constant that depends on `ε` and `Y` in a way that
  is not specified. The constant `Q` of the paper, for `k ≥ 0`, is `graphConst` in `ContextShadow`, and
  `graph_norm_residual_polynomial` there is the lemma with this constant and with the bound
  `Q ≤ C₀ (1+Y)^{k+7} (1+1/ε)^{2k+14}`.
- **Proposition 4.11.** The exact parts are proved: the constant phase of the kernel and of the integrand, and that
  the relative condition number of the trapezoidal sum has its least value `1`. The paper asks for `g(it) > 0` for all
  `t > 0`. The theorem has a convergent series `g(it) = Σ b_n e^{-2πnt}` with all `b_n ≥ 0`, not all zero, which is a
  special case. The paper's example `η(24τ)` has coefficients of both signs and is not covered; the paper has the
  short argument for it. For the other vertical lines it is proved, in `ContextShadow`, that the kernel has a constant
  phase only for `x = 0` (`k ≠ 0`), and that for `b_n ≥ 0` the bound of `|F''|` by the series of the absolute values,
  from which Lemma A.1 follows, is an equality on the axis; for `x ≠ 0`, `k > 0` and `g ≠ 0` the value is smaller.
  Both are proved for series without a constant term; the theta series of the paper have one.
- **Theorem 5.3**(b). The discrete series representation of `SL₂(ℝ)` is not constructed. The matrix coefficient is that of
  the dilations `y ↦ e^u y`, which act by unitary operators on the reproducing kernel space of `(y+y')^{-k}` on
  `(0,∞)` for `k > 0`, and by isometries on `A²_k(ℍ)` for `k > 1`.
- **Theorem 5.3**(c) is about one mock modular form: two shadows, or two completions, of the same `f` are equal. It is
  proved for cusp forms and every real `k`, by the injectivity above, and for all modular forms if `k > 1`, by a direct
  estimate of the periods.
- **Corollary 5.6.** The form `h` with modular `f + h*` is a cusp form, as is `g`, or `k > 1`; otherwise `h*` need not
  exist. Item (2) says that `f + g*` is a harmonic Maass form; that it is the only one with holomorphic part `f` and shadow
  `g` is the meaning of these words, and is not a theorem of the library.
- **Theorem 5.3**(d). The limit of the gap and the eigenvalues of `Δ_k` on powers of `y` are proved. That
  `(k-1)²/4` is the bottom of the continuous spectrum on `Γ\ℍ` is a theorem of Selberg that the paper cites; it is not
  treated.
- **Remark 5.18, the last paragraph.** The paper has complex coefficients that are smooth on `[a,b]`, and an operator that
  commutes with `T_PT` on `C^∞([a,b])`. The theorem `no_commuting` has real coefficients `c_j` of class `C^j` on `(a,b)`, and
  every set of functions that contains the test functions and is mapped into itself. Since `T_PT` is real, the real and
  the imaginary part of an operator commute separately.
- **Corollaries 5.11 and 5.12.** `R ∈ H¹([ε,Y])` is `FormDom`, and "`R` lies in the domain of `L_k`" is `H2Dom` with
  `R'(ε) = R'(Y) = 0`. In this library `R` has values in a finite-dimensional Euclidean space. The last sentence of
  Corollary 5.12(iii), that a mesh of width `δ` in `log y` resolves the modes up to `Λ* ∼ δ^{-2}`, is a rule of thumb
  and is not formalized.
- **Proposition 6.5.** The statement here is about eigenpairs of functions on `[a,b]`. The statement for the ordered
  eigenvalues `σ_n(T_α)` is `reflection` in `MeasureDeformation`.
- **Theorem 7.1.** `H²(ℍ)` is defined by the means on horizontal lines, for functions that are holomorphic on
  `ℍ`, and the norm is their supremum. It is proved that the means decrease with the height, that `θ` is inner, that
  multiplication by `θ` is an isometry, and that `θH²` is a closed invariant subspace. The theorem of Beurling and Lax and
  the factorization into an inner and an outer function are cited in the paper and are not proved.
- **Proposition 8.4** is proved for cusp forms `g`.

## What the formalization found in the paper

Lean names without a library are in this one.

The paper was corrected on 25 December 2026; the points below describe the text before that.

1. **Definition 2.1 and Theorems 2.6, 2.8, 2.9 and 3.1 lacked the hypothesis that `g` is a cusp form or `k > 1`.** For a
   shadow with a nonzero constant term and `k ≤ 1` the integral `g*` does not converge
   (`ContextShadow.not_integrableOn_form`, `ContextShadow.eisenstein_diverges`). Condition (i) of Definition 2.1 now asks for
   a cusp form if `k ≤ 1`.
2. **Definition 2.1 had no growth condition, so the completion need not have been a harmonic Maass form**, as Remark 2.5 and
   Theorem 8.6 said. For `f = exp(j)`, `g = 0`, `k = 0` the growth condition of Definition 2.4 fails
   (`ContextShadow.exp_jFun_not_isHarmonicMaass`). Definition 2.1 now has the condition (iii) that the completion has at most
   linear exponential growth at each cusp. Theorem 8.6 now says that `f_A` and `f_B` are mock modular forms with the same
   weight and multiplier, and its proof names the growth.
3. **Theorem 3.5(i) needed `k > 1`.** For `k ≤ 1` the function `(τ+iy)^{-k}` is not in `A²_k(ℍ)`
   (`extension_not_mem_bergman`, `memLp_kerF_iff`). At the paper's value `k = 3/2` the statement was correct. The theorem now
   assumes `k > 1`, and the proof of Theorem 5.3(b) names the condition.
4. **Theorems 3.9 and 3.11 did not state their hypotheses**: `Σ` is positive definite, `w` and `w'` are not proportional,
   and in 3.11 the embeddings are jointly Gaussian. For `w' = w`, which the paper mentions as the case of a pure time
   shift, `sin θ = 0` and the entropy is not defined. Both theorems now state them.
5. **Theorem 4.6 needed `k ≥ 0`.** The proof used `(t+y)^{-k} ≤ y^{-k}`. For `k = -1` the bound is false
   (`session_period_integral_fails`). The bound is now stated for `k ≥ 0`.
6. **Theorem 4.8 and Lemmas A.1 to A.3 needed `k ≥ 0`** for the same reason (`ContextShadow.trapezoid_convergence_fails`,
   `ContextShadow.integrand_bounds_fail`). Theorem 4.8 and Lemma A.1 now have the condition, and Lemma A.3 has the hypotheses
   of Lemma A.1, as Lemma A.2 had.
7. **Theorem 4.8 and Lemma 5.9 needed a multiplier that is `1` at `(1,1;0,1)` and at `(1,0;-N,1)`** for the rates `e^{-2πY}`
   and `e^{-2π/(Nε)}`. For `g = η` the tail is of the order `e^{-2πY/24}`. This example is not a theorem of the library.
   Theorem 4.8 now has the condition, and Lemma 5.9 refers to its hypotheses.
8. **Proposition 4.11 spoke of the cusp-form factor with all `b_n ≥ 0`, but no nonzero cusp form has this property**
   (`cuspForm_coeff_eq_zero`). It holds for the theta series `Σ_n e^{2πin²τ}`, for example. For a cusp form the
   integrand on the axis is real up to a constant phase if the coefficients are real, and its sign can change. The proposition
   now has the condition `g(it) > 0` for all `t > 0`. It names theta series with `b_n ≥ 0` and the cusp form `η(24τ)`, and it
   says that a nonzero cusp form never has all `b_n ≥ 0`.
9. **In Corollary 4.4, "dilating the argument by `c` multiplies its quadratic form by `c`"** held for the dilation
   `f ↦ c^{(k-1)/2} f(c·)`, which keeps the norm (`dilation_form`), and the text did not say so. Without the factor the form is
   multiplied by `c^{2-k}` and the square of the norm by `c^{1-k}`. The conclusion, that the operator is unbounded, was
   correct. The text now gives the dilation.
10. **Corollary 5.6 called the Eichler integral `g*` the unique correction that restores modularity.** If `f + g*` is a
    harmonic Maass form, so is `f + (g* + H)` for every harmonic Maass form `H` of the same weight, multiplier and group, for
    example for `H ∈ M_k(Γ)` (`correction_add`). In weight `0` one can take `H = conj(j)`, which is not holomorphic
    (`correction_not_unique`). The same example was against item (1), if every correction counted as a signal. The first
    sentence, on the modular form `g`, was correct. The second sentence and item (1) are now about the Eichler integrals of
    modular forms of weight `2-k`; among these only `g*` restores the transformation law (`shadow_only`). Item (2) called
    `f + g*` the unique harmonic extension "with the given boundary data", which the paper did not define. The item now says
    that `f + g*` is the unique harmonic Maass form with holomorphic part `f` and shadow `g`.
11. **Corollary 5.11 needed an error in `H¹`.** For a step function `∫ |R'|² y^k dy = 0`, and `P^⊥R ≠ 0`
    (`gap_stability_fails`). The quadrature residual is smooth, so the use of the corollary was correct. The same held for
    Corollary 5.12. Both now have `R ∈ H¹([ε,Y])`.
12. **Proposition 5.17(ii) gave no range of `s`.** The integral converges exactly for `-(k-1) < s < 1`
    (`mellin_kernel_range`). The proposition now has this range.
13. **Definition 6.1 worked only for `Y = 1`.** It has `L = log(Y/ε)` and `[a,b] = [log ε, 0]`, and the interval has the
    length `L` only for `Y = 1` (`MeasureDeformation.length_eq_iff`). Definition 5.1 sets `Y = 1`, but Definition 6.1 took `T_K`
    on `[ε,Y]`. On an interval `[a,b]` with `b > 0`, Theorem 6.3(iii) and Corollary 6.4 can fail
    (`MeasureDeformation.main_iii_fails`, `MeasureDeformation.conservative_fails`). Definition 6.1 now fixes `Y = 1`.
14. **Proposition 10.1 gave `1/√2` as the value of `η`** for random perturbations. It is the limit for `d → ∞`, in
    probability (`ContextShadow.null_baseline`), and the proposition now says so, with its hypotheses on `R_S` and `R_T`.
    The proof now says why the scales of `R_S` and `R_T` can be chosen, and gives the size `O(1/d)` of the cosines.
15. **Section 10.7, item (iv), expected a differential operator that commutes with `T_PT` for `k = 3/2`.** There is none: for
    `k > 0`, `k ≠ 1`, a differential operator of finite order that commutes with `T_PT` is a multiple of the identity
    (`EichlerKernel.no_commuting`). For `k = 1` the item applied the result of Gaillac and Gautier to `T_{K_k}`, which in
    Corollary 4.4 is the operator without the rescaling; it holds for `T_PT` (`EichlerKernel.gaillac_gautier`). The item is
    now marked as resolved, it names `T_PT`, and Remark 5.18 has the proof.

Six points of wording were found in the comparison with the text. They are not theorems of this library.

16. **Remark 3.7 concluded from a theorem without growth conditions that a harmonic Maass completion exists.** Theorem 5.3 of
    Bruggeman, Choie and Diamantis (numbered as in arXiv:1404.6718) gives a harmonic lift, and says nothing about its growth, which Definition 2.1(iii)
    asks for. The conclusion was correct. The remark now takes the growth from Theorem 3.7 of Bruinier and Funke, which
    is not restricted to cusp forms.
17. **The text after Remark 4.14 called the projection the nearest mock modular form with shadow `g`.** The minimum is over
    `h_0 + M_k(Γ')`, which depends on the choice of `h_0`; a mock modular form may have poles at the cusps. The text now
    names this set, and Theorem 3.5(iv) speaks of the nearest element of an affine space.
18. **Remark 3.10 defined the sampling operator with integrals over the sessions, and said that rapidly varying modes are the
    primary source of disagreement of two weight profiles.** With integrals the constant mode is not captured in the same way by
    two profiles, against the sentence on slowly varying modes. The operator now takes averages, as in paper 01
    (`ContextShadow.sampling_operator`, `ContextShadow.slow_modes_agree`). Which modes carry the disagreement depends on the
    sessions (`ContextShadow.modeOne_share_gt`, `ContextShadow.short_session_share`), and the remark now says so.
19. **Theorem 3.5(iii) prescribed a nonzero shadow for every `k > 1`.** For `k > 2` there is none, since `M_{2-k} = 0`
    (`HarmonicCompletion.modular_eq_zero_of_neg_weight`). The theorem now says that it exists only for `k ≤ 2`.
20. **Remark 4.14 gave the formula `dim M_k(Γ₀(N)) ≈ (k-1)ψ(N)/12` for all `k > 0`.** It holds for even `k ≥ 2`, and the remark
    now says so (`ContextShadow.dim_asymptotic_fails_odd`).
21. **Lemma A.1 used the coefficients `b_n` without saying what they are.** The lemma now has `g = Σ_{n ≥ 1} b_n q^n`.

Three numerical points were found by computation outside Lean.

22. **Four entries of the table after Remark 6.7 had a wrong last digit.** The table is for `k = 3/2`, `L = 4.605`. To six
    digits `σ_3 = 0.023484` at `α = 0`, `σ_1 = 1.190476` at `α = 0.5`, `σ_3 = 0.143475` at `α = 0.8` and `σ_4 = 0.050484` at
    `α = 1`. The entries were `0.024`, `1.191`, `0.144` and `0.051`, and are now `0.023`, `1.190`, `0.143` and `0.050`. The old
    digits result if one rounds first to four decimals and then to three. The value `0.024` was also in the text
    after Definition 6.1 and is corrected there. The other entries and all ratios were correct.
23. **The number in the proof of Theorem 5.10 belonged to another ratio.** For `R(y) = y` on `[0.01, 1]`, `k = 3/2` and
    `Λ = 3·10³` the ratio of the two sides of the second bound is `8.87`; the text said that it exceeds `12`. It is `12.8` if
    the right side is `Λ^{-2} ‖L_k R‖²`. The text now has `8.9`. The conclusion, that the condition at the endpoints is
    needed, was correct (`ContextShadow.neumann_needed`).
24. **In Remark 5.8 the overlap of `φ_0` with `ψ_0` at `L = 100` was given as `0.913`.** To six digits it is `0.912468`, and
    the remark now has `0.912`. The last section of the supplement had the same value and is corrected too. The other
    numbers of the remark were correct.

## Not formalized

- **Corollary 5.5** in full. Proved is the strict order of the fidelities for the two measures that the paper names,
  `y^{k-1}dy` (`full_hierarchy` in `ContextShadow`, for `T_PT`) and `y^{k-2}dy` (`opK_hierarchy` in `EichlerKernel`). Not
  formalized are the order for every measure with a positive continuous density, and the existence, the uniqueness and
  the formula of the minimizer in the RKHS.
- **Remark 5.4, the paragraph after Corollary 5.6, Remark 7.2**,
  and Remarks 3.6 to 3.8, 3.13, 4.9, 4.13, 4.17, 4.18, 5.7, 5.14, 5.16, 7.3, 8.3, 9.1, 9.4 and 10.3. They interpret the
  results, or give practical advice or references. What Remark 5.4 refers to is proved: `bergman_restriction`,
  `restriction_identity` and `completion_harmonic`.
- **Remarks 3.2 to 3.4**, the formula of Haberland and the pairing of Knopp and Neururer, which the paper cites.
- **Remark 5.20**, the c-function of Harish-Chandra and the scattering matrix.
- **Remark 9.2**, the asymptotic formula for the dimension. It is cited.
- **The theorems that the paper cites**: the isomorphism of Eichler and Shimura and of Knopp and Mawi (the injectivity is
  proved), the discrete series of `SL₂(ℝ)`, the spectral theorem of Selberg, and the theorems of Beurling and Lax.
- **Hypothesis 10.2 and Conjecture 10.4** are not proved in the paper. Only equation (30) is checked, for the packaging of
  Theorem 8.2.
- **The numbers**, except for those that `KernelCertificates` proves: Table 1, the table after Remark 6.7, the thresholds and
  the two values of `F_0 - F_1` after Theorem 5.13, `F_0 = 0.917` in Remark 5.8, and the factor `2.4` after Proposition 6.6
  for the tabulated `α`. See the points 22 to 24 above.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on `propext`, `Classical.choice` and
`Quot.sound`, the standard axioms of Lean and Mathlib. There is no `sorry`, and no check is delegated to compiled code.
