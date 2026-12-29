# Shadow Tokens and Shadow KV in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for two papers of the shadow series:

- 02p, *Shadow Tokens: Mathematical Proofs*
  ([`shadow-tokens-proofs/02p-shadow-tokens-proofs.tex`](https://github.com/johnzfitch/shadow-tokens-proofs)),
- 02, *Shadow KV* ([`shadow-kv/02-shadow-kv.tex`](https://github.com/johnzfitch/shadow-kv)), whose Appendix A states the theorems of 02p in
  shorter form, and whose Appendix B treats the weight `k = 1`.

The library uses two others. [`RecencyOperator`](../RecencyOperator/README.md) has the operator `L_k`, its eigenvalues and its
eigenbasis `v_n`. [`EichlerKernel`](../EichlerKernel/README.md) has the operators `T_PT` and `T_K` on a bounded interval, the
theorem of Gantmacher and Krein, and how the eigenvalues `σ_n` depend on the interval. This library adds the
accumulator, the weights, the reproducing kernel spaces, the relation between the kernel operators and `L_k`, the
operator on the whole line, and a lower bound for the eigenvalues `σ_n`, and it puts the statements together in the
form of the papers.
`CORRESPONDENCE.md` prints the Lean statements next to the papers' statements.

## Statements of 02p

| Paper | Lean | File |
|---|---|---|
| Section 1, formulas (1), (2), the form `-∂_t² + V_0` and the Robin conditions | `schrodinger_form`, `robin_iff_neumann` | `Modes.lean` |
| **Definition 1.1**, the eigenfunctions and the eigenvalues, and the norms after it | `robinMode`, `robinMode_eigen`, `recency_eigenvalues`, `recency_eigenfunctions`, `robinMode_norms`, `phi_eq_robinMode`, `phi_zero_const` | `Modes.lean` |
| Section 1, "Two ground states": on long histories `T_PT` keeps `v_0` with a smaller fidelity than `v_1`; the length `8.5` and the overlap `0.935` are not formalized | `ground_not_best_kept`, `long_history_limits`, `ground_best_kept_short` | `LongHistory.lean` |
| **Remark 1.2**, the overlaps with the cosines | `overlap_eq`, `overlap_bounds`, `overlap_limits` | `Modes.lean` |
| **Theorem 2.1**, exact accumulation | `accumulation_robin`, `accumulation_kernel`, `accumulation` | `Accumulate.lean` |
| **Corollary 2.2**, the update; the cost is not formalized | `accumulator_succ`, `coeff_succ` | `Accumulate.lean` |
| **Theorem 3.1**(a), quadrature | `petersson_quadrature`, `petersson_quadrature_card` | `Weights.lean`, `Quantiles.lean` |
| **Theorem 3.1**(b), uniqueness | `petersson_unique` | `Weights.lean` |
| **Theorem 3.1**(c), regularity of the reconstruction, and the end of its proof: a step shadow with a jump is not in `H` | `petersson_regularity`, `petersson_regularity_combination`, `kernelSpace_norm_sq`, `stepShadow_not_mem_kernelSpace` | `Hierarchy.lean`, `Mercer.lean` |
| **Remark 3.2**, sessions equally spaced in time | `isQuantiles_equal_spacing_iff`, `equal_spacing_quadrature`, `equal_spacing_unique`, `equal_spacing_eq_petersson_iff` | `Weights.lean` |
| **Theorem 4.1**, fidelity hierarchy, for the combined shadow | `fidelity_hierarchy_shadow`, `fidelity_hierarchy_shadow_K` | `Hierarchy.lean` |
| Theorem 4.1, Step 2, total positivity and the theorem of Gantmacher and Krein | library `EichlerKernel` | |
| **Remark 4.2**, the fidelity of a unit vector; the numerical overlaps are not formalized | `fidelity_of_unit_vector` | `Hierarchy.lean` |
| **Theorem 5.1**(a), Parseval | `truncation_parseval` | `Truncation.lean` |
| **Theorem 5.1**(b); the bound is false for `r = 0` | `truncation_bound`, `truncation_bound_one`, `truncation_bound_zero` | `Truncation.lean` |
| **Theorem 5.1**(c), the rate, and the tail in the reproducing kernel spaces | `truncation_rate`, `truncation_kernelSpace`, `truncation_kernelSpace_K` | `Truncation.lean`, `Hierarchy.lean` |
| **Remark 5.2**, the Galerkin solution | `galerkin_solution` | `Hierarchy.lean` |
| **Remark 5.3**, the domain hypothesis and the rates `O(r^{-1})`, `O(r^{-3})`, `O(r^{-4})` | `stepShadow_not_mem`, `integral_mode_piece`, `stepShadow_tail`, `smooth_tail`, `neumann_of_rate` | `Boundary.lean` |
| **Theorem 6.1**(a) to (d), ground-state protection | `ground_state_bessel`, `ground_state_gap`, `energy_eq_inner_op`, `geometric_gap`, `ground_state_retained` | `Truncation.lean` |
| Section 6, the last paragraph | `ground_state_energy_zero`, `identity_retained` | `Truncation.lean`, `Hierarchy.lean` |
| **Proposition 7.1**, `T_K` is not the Green's function of `L_k` | `eichler_ne_green` | `Bounded.lean` |
| Section 7.1, `σ_n λ_n → 0`, and the products `σ_n λ_n` and `σ̂(nπ/L) λ_n` are at most `C qⁿ` with `q < 1`; the table is not formalized | `sigma_mul_lam_tendsto_zero`, `sigma_mul_lam_decay` | `Bounded.lean` |
| **Remark 7.2**, analytic regularity: the comparison with Matérn kernels fails. The functions of the spaces are analytic: Theorem 7.6(iii) | `matern_comparison`, `symb_div_maternDensity_tendsto_zero`, `integral_maternFun_exp`, `maternDensity_isEquivalent`, `symb_mul_rpow_tendsto_zero` | `Matern.lean` |
| **Proposition 7.3**, `T_PT = h(U L_k U⁻¹)` on `ℝ` | `functional_calculus`, `functional_calculus_fourier` | `WholeLine.lean` |
| Section 7.2, the text after Proposition 7.3 | `kernel_K_translate`, `operator_K_translate`, `hfun_zero` | `WholeLine.lean` |
| **Remark 7.4**, no common eigenbasis, `T_K ≅ D T_PT D`, the order along the deformation, the lower bounds; the numerical values are not formalized | `no_common_eigenbasis`, `exists_recency_eigenbasis`, `deformation_bridge`, `hierarchy_along_deformation`, `fidelity_lower_bound` | `Bounded.lean` |
| **Lemma 7.5**, `σ̂` is strictly decreasing | `symbol_strictAnti` | `Bounded.lean` |
| The proof of Lemma 7.5, formulas (7) and (8) | `deriv_log_symbol`, `im_digamma` | `Asymptotics.lean` |
| Section 7.4, the box on the discrete series | not formalized | |
| **Theorem 7.6**(a), the whole line | `whole_line`, `convolution_iff`, `exists_symbol`, `symbol_unique` | `WholeLine.lean`, `Fourier.lean` |
| **Theorem 7.6**(b), compression, and `T_PT` and `T_K` do not commute with `L_k` | `compression`, `opB_not_commute`, `opK_not_commute`; for every `k > 0`: `opB_not_commute_all` | `WholeLine.lean`, `Bounded.lean`, `WeightOne.lean` |
| **Theorem 7.6**(i), simple eigenvalues, order, dependence on `L` | `bounded_spectrum` | `Bounded.lean` |
| **Theorem 7.6**(ii), geometric decay | `geometric_decay` | `Bounded.lean` |
| **Theorem 7.6**(iii), the spaces consist of analytic functions | `kernelSpace_analyticOnNhd`, `kernelSpace_K_holomorphic`, `kernelSpace_B_holomorphic` | `Analytic.lean` |
| Section 7.4, the text after Theorem 7.6: `σ̂(ξ) ~ 2π Γ(k)⁻¹ \|ξ\|^{k-1} e^{-π\|ξ\|}` | `symbol_isEquivalent` | `Asymptotics.lean` |
| Section 7.4, the last sentence: at fixed `L` the eigenvalues `σ_n` do not follow this law, `σ_n/σ̂(nπ/L) → ∞` as `n → ∞`; for fixed `n` the quotient tends to `1` as `L → ∞` | `sigma_div_symb_tendsto`, `symb_le_sigma`, `not_isEquivalent_symb`, `not_isBigO_symb`, `sigma_div_symb_tendsto_one` | `LowerDecay.lean` |
| Section 7.4, a lower bound for `σ_n`, which the paper does not state | `le_sigma`, `le_sigma_geometric`, `sigma_two_sided` | `LowerDecay.lean`, from `Compound.lean`, `CauchyDet.lean`, `LogTanh.lean`, `CauchyLower.lean` |
| Remark 7.7, the empirical input | not formalized | |
| **Theorem 8.1**(i) to (vi) | `shadow_token_guarantee`, `coeff_combined` | `Guarantee.lean` |
| Theorem 8.1(vii), storage | not formalized | |
| Section 9, the second row of the table: a smooth shadow with midpoint values | `accumulation_midpoint`, `accumulation_midpoint_modes` | `Midpoint.lean` |
| Section 9, the other rows | they repeat the theorems above, or are marked there as not proved or as an assumption | |

## Statements of 02

| Paper | Lean | File |
|---|---|---|
| Section 2: `ψ_0` has one sign, `ψ_n` changes its sign exactly `n` times, the zero of `ψ_1` is the midpoint; no other profile is kept as well as `ψ_0`; `v_0` is not an eigenvector of `T_PT`; on long histories `v_0` is no longer the best-kept mode of `L_k` | `kv_modes`, `fidelity_of_unit_vector`, `ground_not_eigen_opB`, `ground_not_best_kept` | `ShadowKV.lean`, `Hierarchy.lean`, `Bounded.lean`, `LongHistory.lean` |
| Section 5, item 3, the series for `Im ψ(k/2 + iξ)` | `im_digamma`, `symbol_strictAnti` | `Asymptotics.lean`, `Bounded.lean` |
| Sections 1 to 5, the rest: the design, the algorithm and the reasons for the order | not formalized, except for what Appendix A repeats; the tables of Section 3 are in `KernelCertificates` | |
| Remark 6.1, historical precedents | not formalized | |
| **Remark 6.2**, `F_n(T_PT) ≤ F_n(T_K)` | `kv_conservative` | `ShadowKV.lean` |
| Hypothesis 7.1, transfer within a session | not formalized | |
| Section 7.2, `M(ξ) ~ C ξ^{k₁-k₂}`, with `C = 1` | `layer_ratio_isEquivalent` | `Asymptotics.lean` |
| **Theorem A.1**, exact accumulation | `kv_accumulation` | `ShadowKV.lean` |
| **Theorem A.2**, the Petersson weights, and the text after it | `kv_weights`, `kv_equal_spacing` | `ShadowKV.lean` |
| **Theorem A.3**, fidelity hierarchy, for `T_PT` and for `T_K` | `kv_hierarchy` | `ShadowKV.lean` |
| **Theorem A.4**, truncation, and the text after it; the bound is false for `r = 0` | `kv_truncation`, `kv_truncation_false_at_zero`, `kv_step_shadow` | `ShadowKV.lean` |
| **Theorem A.5**, ground-state protection, and the text after it | `kv_ground_state`, `kv_subject` | `ShadowKV.lean` |
| **Theorem A.6**(a), the whole line | `kv_symbol` | `ShadowKV.lean` |
| **Theorem A.6**(b), the bounded history | `kv_bounded` | `ShadowKV.lean` |
| **Theorem A.6**(c), analytic functions | `kv_analytic` | `ShadowKV.lean` |
| **Remark A.7**, `T_K` is not an inverse of `L_k`, and `σ_n λ_n → 0`, at least geometrically; the numerical values are not formalized | `kv_not_green` | `ShadowKV.lean` |
| **Theorem B.1**(a), `k = 1`, the whole line | the case `k = 1` of `kv_symbol`; the closed form of the symbol, `\|Γ(1/2+iξ)\|² = π/cosh(πξ)`: `norm_Gamma_half_sq` | `ShadowKV.lean`, `Asymptotics.lean` |
| **Theorem B.1**(b), `k = 1`, compression, order and zeros | the case `k = 1` of `compression` and `kv_hierarchy` | `WholeLine.lean`, `ShadowKV.lean` |
| **Theorem B.1**(c), `k = 1`, the dependence on `L` and the first sum, `∑ σ_n = L/2` | the case `k = 1` of `bounded_spectrum`, of `progressive_resolution` and of `hasSum_sigma_zero`; not the second sum and not the bound with `q` | `Bounded.lean`; libraries `ContextShadow` and `KernelCertificates` |
| **Theorem B.1**(d), `k = 1`, neither `T_PT` nor `T_K` commutes with `L_1` | `ground_not_eigen_opB_one`, `opB_not_commute_one`, together with `k ≠ 1` `opB_not_commute_all`; the case `k = 1` of `opK_not_commute`, `recency_eigenvalues` and `recency_eigenfunctions`; not the two closed formulas | `WeightOne.lean`, `Bounded.lean`, `Modes.lean` |
| **Theorem B.1**(e), `k = 1`, the space and the filter | only that the functions of both spaces are analytic in the strip, the case `k = 1` of `kv_analytic` | `ShadowKV.lean` |
| **Proposition B.2**, `k = 1` | the case `k = 1` of `kv_accumulation`, `kv_weights`, `kv_hierarchy`, `kv_truncation`, `kv_ground_state` and `kv_conservative` | `ShadowKV.lean` |

## Where the formal statement differs from the paper

- **Parameters.** The interval is `[ε, Y]` with `0 < ε < Y`, and the papers have `Y = 1`. Only the comparison of the
  fidelities of `T_PT` and `T_K` needs a condition on `Y`, which is `Y ≤ 1`; the inequality is then strict. The
  statements about `L_k`, the accumulator and the weights hold for every real `k`, and those about the kernels
  for every `k > 0`. `k > 1` or `k ≠ 1` is assumed where a proof needs `k ≠ 1` or `(k-1)²/4 > 0`.
- **Theorem 5.1(a), and the tail in 5.1(c)**, are proved for `r = 0` as well.
- **Shadows** are functions with values in `ℝ^d`. The spaces `L²` on `[ε, Y]` are real. `L²(ℝ)` is complex, because of the
  Fourier transform, and Theorem 7.6(b) applies the operator on the line to the extension by zero of a real function.
- **Modes.** `phi k ε Y n` is the normalized eigenfunction `v_n` as a function of `y`, and `psiY k ε Y n` is `ψ_n`. The
  statements about `ψ_n` hold for every complete list of eigenvalues and orthonormal eigenfunctions
  (`EigenSeq`), so they do not depend on the choice of the signs.
- **Theorem 2.1.** The points satisfy `ε ≤ y_0 ≤ ⋯ ≤ y_N ≤ Y`. "Bounded function" means bounded and measurable.
- **Theorem 3.1(a).** `O(δ²)` means `≤ C δ²` with a constant `C` that depends on `φ`, `k`, `ε` and `Y`, and not on `N`. The
  largest spacing `δ` exists for `N ≥ 2` only. For `N ≥ 1` the bound `C/N²` is `petersson_quadrature_card`.
- **Theorems 3.1(c), 5.1(c) and 7.6(iii), the reproducing kernel space.** `H` is any Hilbert space of functions on the interval
  whose reproducing kernel, in the sense of Mathlib, is the kernel of the operator (`IsKernelSpace`). Such a
  space exists (`exists_kernelSpace_y`, `exists_kernelSpace_log`) and is unique (`IsKernelSpace.unique`). The formula
  `‖f‖²_H = ∑ σ_n⁻¹ ⟨f, ψ_n⟩²` is proved (`kernelSpace_norm_sq`). For a shadow with values in `ℝ^d` the norm
  is `∑_i ‖f_i‖²_H` over the components.
- **Remark 7.4, "neither shares an eigenbasis with `L_k`"**, is the statement that an orthonormal basis of eigenvectors of `L_k`
  always contains a vector that is not an eigenvector of `T_PT`, and one that is not an eigenvector of `T_K`.
- **Section 9, the accumulator for a smooth shadow.** The paper gives the bound `C_n δ²` in the table, without a proof.
  Here the shadow is of class `C²` on `[ε, Y]`, the intervals cover `[ε, Y]`, the values are taken at the midpoints in
  the variable `y`, and `δ` is a bound for the lengths of the intervals.
- **Section 1, "Two ground states", and 02, Section 2.** The fidelity of a mode `v` of `L_k` is
  `⟨T_PT (T_PT + λ)⁻¹ v, v⟩ = ∑_j F_j |⟨v, ψ_j⟩|²`. For every `k > 0` with `k ≠ 1`, every `λ > 0` and every `n ≥ 1`
  there is a length beyond which the fidelity of `v_0` is below that of `v_n` (`ground_not_best_kept`). The papers
  have `k > 1` and `n = 1`. The proof gives no value for this length, and the number `8.5` of the paper, at `k = 3/2`
  and `λ = 0.1`, is not proved. For `k = 1` the mode `v_0` is constant in `t` as well, and the statement is not
  claimed. On short histories `v_0` is the best-kept mode of `L_k`, for every `k > 0` (`ground_best_kept_short`).
  For `k > 1` and `n = 1` the library [`ContextShadow`](../ContextShadow/README.md) already has both statements
  (`robin_crossing`), for paper 01, Remark 5.4, which 02 and 02p cite.
- **Remark 7.2.** The Matérn covariance function is defined by the usual formula with the Bessel function `K_ν`.
  Mathlib does not have `K_ν`, and here it is the integral `∫_0^∞ e^{-z cosh u} cosh(νu) du`. That the Fourier
  transform is the known spectral density is proved (`integral_maternFun_exp`). "The bridge fails" is the statement
  that no positive multiple of a Matérn spectral density is a lower bound for `σ̂`, while some multiple is an upper
  bound, and that the kernel of `T_PT` is not a multiple of a Matérn covariance function, for any smoothness and
  length scale.
- **The last sentence of Section 7.4.** The paper gives no proof. The library proves that `σ_n/σ̂(nπ/L)` tends to
  infinity at fixed `L`, at least like `c rⁿ` with some `r > 1`, for every `k > 0`. This follows from a lower bound:
  with `J = ∫_0^{L/2} -log tanh(u/2) du`, which is smaller than `π²/4`, `σ_n ≥ c e^{-mn}` for every `m > 4J/L`, with
  `c > 0` independent of `n`. Together with Theorem 7.6(ii) the decay is geometric from both sides. The rates in the two
  bounds are different, and there is no asymptotic formula for `σ_n`. The constant `4J/L` is not sharp. This is
  numerical and not proved: for `L = log 100` the rate of decay is about `1.65`, `4J/L` is about `1.97`, and `π²/L` is
  about `2.14`. The bound is also proved for the operators `T_α` with the extra weight `e^{-α(t+s)/2}`, so for `T_K`, the
  case `α = 1`. For fixed `n` and `L → ∞` the quotient tends to `1` (`sigma_div_symb_tendsto_one`), with an error `O(L⁻²)`,
  which is `sigma_symb_isBigO` in [`ScopedMemory`](../ScopedMemory/README.md).
- **Theorem 5.1(b).** `ĝ ∈ dom(L_k^m)` with `L_k^m ĝ = w` is the relation `IsIter` of `RecencyOperator`.
- **Theorem 6.1(b).** The form `⟨L_k R, R⟩` on the form domain is `∫ y^k ‖R'(y)‖² dy`. It equals the inner product for `R`
  in the domain of `L_k` (`energy_eq_inner_op`).
- **Proposition 7.1.** "Not the Green's function" is the statement that `T_K` is neither a left inverse nor a right inverse
  of `L_k`. No linear map is a left inverse (`not_isLeftInverse`) and no map is a right inverse (`not_isRightInverse`).
- **Proposition 7.3 and Theorem 7.6(a), the functional calculus.** Mathlib has no functional calculus for unbounded
  operators. `U L_k U⁻¹` is the relation `IsSchrodinger k f g`: `f` and `g` are in `L²(ℝ)` and `g = -f'' + V_0 f` in the sense of
  distributions, so its domain is the largest possible one. `T_PT = h(U L_k U⁻¹)` is proved in two forms.
  First, on the Fourier side `U L_k U⁻¹` is the multiplication by `ξ² + V_0`, with its domain, and `T_PT` is the
  multiplication by `h(ξ² + V_0)`. This is the paper's own argument. Second, `R = (U L_k U⁻¹ + 1)⁻¹` is a bounded
  self-adjoint operator with spectrum in `[0, 1/(1 + V_0)]` (`spectrum_resolvent`), and `T_PT = H(R)` in the continuous
  functional calculus of Mathlib, with `H(x) = h(1/x - 1)` for `0 < x ≤ 1/(1 + V_0)` and `H(0) = 0`. As
  `U L_k U⁻¹ = 1/R - 1`, this is `h(U L_k U⁻¹)`. The sentence `T_PT = h(U L_k U⁻¹)` in a Borel functional
  calculus of the unbounded operator itself is not stated.
- **The symbol.** The papers' Fourier transform is `∫ f(t) e^{-iξt} dt`, and Mathlib has `e^{-2πiξt}`. `HasSymbol S m` says that the
  transform of `S f` is `m(2πξ)` times the transform of `f`, which is the papers' symbol `m(ξ)`.
- **The text after Proposition 7.3.** On the whole line `T_K` is not a bounded operator. The library proves that its kernel is
  multiplied by `e^{-c}` under a translation by `c`, and that the integral operator does not commute with the
  translation on the indicator function of `[0, 1]`.
- **Theorem 7.6(b).** "Commutes with `L_k`" means: for `u` in the domain of `L_k`, `T u` is in the domain and
  `L_k T u = T L_k u`. "A function of `L_k`" means `T v_n = f(λ_n) v_n` for all `n`, with some function `f`. The
  proof for `T_PT` in `Bounded.lean` uses that `v_0` is neither even nor odd about the midpoint of the history. This fails at
  `k = 1`, where `v_0` is constant. There `T_PT 1` is shown to be larger at the midpoint than at the left end
  (`ptKer_one_integral_lt`), so `v_0` is not an eigenvector. `opB_not_commute_all` joins the two cases. `kv_bounded` is stated
  for `k > 1`, as Theorem A.6 is.

Some proofs differ from the papers.

- **Theorem 3.1(a)** is proved from the error of the midpoint rule on each of the `N` cells, without the inverse function of
  `s = μ_k([ε, y])/μ_k([ε, Y])`.
- **Theorem 7.6(a).** The papers use the theorem that a bounded operator on `L²(ℝ)` that commutes with
  translations is multiplication by its symbol on the Fourier side. Mathlib does not have it, and the library proves
  it (`exists_symbol`): the operator, moved to the Fourier side, commutes with the multiplications by `e^{-2πiaξ}`, and
  by integration over `a` with all multiplications by Schwartz functions. So it is determined by its value on a
  Gaussian.
- **Theorem 7.6(iii).** The papers use the weighted Bergman space. Here a function of the space is written as the
  Laplace transform `∫ s^{k-1} e^{-ys} g(s) ds` of a square-integrable `g`, from
  `(y+y')^{-k} = Γ(k)⁻¹ ∫ s^{k-1} e^{-ys} e^{-y's} ds`, which is holomorphic for `Re y > 0`.
- **Lemma 7.5** comes from `EichlerKernel`, where Euler's product for the Gamma function replaces the digamma
  function. The formulas (7) and (8) of the paper's proof are proved separately (`deriv_log_symbol`, `im_digamma`), also
  from Euler's product, because Mathlib does not have the series for the digamma function.
- **The lower bound for `σ_n`** has no counterpart in the paper. The kernel is compared with `1/(e^t + e^s + δ)`,
  whose determinants are Cauchy's. By Andréief's identity the determinant `Ψ_n = det[ψ_i(t_j)]` is an eigenfunction of
  the kernel `det[K(t_i, s_j)]` on `n` points, with the eigenvalue `n! σ_0 ⋯ σ_{n-1}`. The Schur test for `n + 1`
  points with the test function `|Ψ_n(t_1, …, t_n)|`, and Jensen's inequality for the two remaining points, give the
  bound.
- **The asymptotic formula for `σ̂`.** The paper cites Stirling's formula, which Mathlib does not have for the complex
  Gamma function. Here `|Γ(k/2 + iξ)|²` is compared with `|Γ(1/2 + iξ)|² = π / cosh(πξ)` through Euler's product.

## What the formalization found in the papers

The papers were corrected on 25 December 2026; the first and the last point below describe the text before that.

- **02p, Theorem 5.1(b) and (c), Theorem 8.1(iv), and 02, Theorem A.4, were false for `r = 0`.** The papers did not
  exclude `r = 0`, for which `ĝ^{(0)} = 0`. A constant `ĝ` is in the domain of `L_k` and `L_k ĝ = 0`, so the right side of
  the inequality is `0` (with `λ_0` replaced by the value `(k-1)²/4` of the formula for `λ_r`) and the left side is
  `‖ĝ‖² > 0`. `truncation_bound_zero`, for every `m ≥ 1`, and `kv_truncation_false_at_zero` prove that no constant in
  place of `λ_r^{-2m}` helps. With `r ≥ 1` the statements hold (`truncation_bound`, `kv_truncation`). Theorem 6.1(d) and
  Theorem A.5(d) already said `r ≥ 1`. Now 02p says `r ≥ 1` in Theorems 5.1 and 8.1, where it introduces the
  truncation, so that the condition also covers Theorem 8.1(v), and 02 says it in Theorem A.4. Both say it in the row
  for this bound in the table of errors.
- **02p, Theorem 3.1, and 02, Theorem A.2**, wording: "the largest spacing between consecutive nodes" needs `N ≥ 2`. The
  text was not changed.
- **02p, Remark 7.2**, a constant: `|Γ(k/2 + iξ)|² ~ ξ^{k-1} e^{-πξ}` lacked the factor `2π`. The quotient of the two
  sides tends to `2π` (`norm_Gamma_sq_isEquivalent`). The formula for `σ̂` in Section 7.4 has the factor, and the
  argument of the remark does not depend on it. The remark has the factor now.

No other statement that is formalized here is false.

## Not formalized

- 02p, the box in Section 7.4 on the matrix coefficients of the discrete series, a remark on interpretation with
  citations, and the words "Gevrey order 1" in Remark 7.2.
- 02p, Section 7.4: an asymptotic formula for `σ_n` as `n → ∞` at fixed `L`. The paper does not state one. The library
  has bounds from both sides with different rates.
- 02p, Section 1: the length `8.5` at which the fidelities of `v_0` and `v_1` cross for `k = 3/2` and `λ = 0.1`, and
  the overlap `0.935` of `v_0` and `ψ_0`.
- 02p, Remark 7.7, and 02, Hypothesis 7.1: an empirical assumption.
- 02p, the cost in Corollary 2.2 and the storage in Theorem 8.1(vii).
- 02, Sections 1 to 9, except for the statements in the table above.
- 02, Theorem B.1: in (c) the sum of the squares `2 log cosh(L/2)` and the bound `σ_n ≤ (e^L-1)/2 · qⁿ`; in (d) the formulas for
  `T_PT 1` and `T_K 1`; in (e) the Hardy space, and that the filtered function is the only minimizer. The tables for `k = 1`.
- All numerical values, except for those that [`KernelCertificates`](../KernelCertificates/README.md) proves: in 02, Section 3,
  the four tables, the row computed by hand, the ratios `F_0/F_1` and the length `10.3`; in 02p, Remark 4.2, `F_0 = 0.917`.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
