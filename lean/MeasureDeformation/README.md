# The Measure Deformation Bridge in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Measure Deformation Bridge*
([`measure-deformation-bridge/05-measure-deformation-bridge.tex`](https://github.com/johnzfitch/measure-deformation-bridge)) and for its supplement *Spectral
Foundations of the Bridge Theorem* (`05-spectral-foundations-supplement.tex` in the same folder).

The paper compares two operators: `T_K` with the kernel `(y+y')^{-k}` on `L²(y^{k-2}dy)`, and `T_PT` with the kernel
`(2cosh((t-s)/2))^{-k}` on `L²(dt)`. They are the ends `α = 1` and `α = 0` of one family `T_α`. The library proves
Theorem 4.2 and the other results about this family, Proposition 6.3, and the statements of Sections 1, 3, 5 and 6
that have a proof. Section 1.2 names two spectral densities, and the library proves both: the symbol is the spectral
density of the dilations in the lowest-weight vector, and `ξ tanh πξ` is the Plancherel density, for functions that
depend only on the distance from `i`. For the supplement it constructs the recency operator `L_k` on `(0, ∞)` as a
Friedrichs extension, proves its normal form and its spectrum, and determines the weights that an intertwiner can reach.

The library uses [`EichlerKernel`](../EichlerKernel/README.md), which has the theorem of Gantmacher and Krein and the
eigenvalues of `T_α`, [`RecencyOperator`](../RecencyOperator/README.md), which has the operator `L_k` on `[ε, Y]`, and
[`ShadowTokens`](../ShadowTokens/README.md), for the logarithmic derivative of `|Γ(1/2+iξ)|²` and the function
`-log tanh(u/2)`. `CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

The main paper.

| Paper | Lean | File |
|---|---|---|
| Section 1.2, equation (1), the symbol of the convolution on the whole line | `symbol`, `line_spec`, `line_symbol` | `Threshold.lean`, `WholeLine.lean` |
| Section 1.2, the decay of the symbol; `\|c(ξ)\|^{-2} = π ξ tanh πξ`, and it increases for `ξ ≥ 0` | `symbol_decay`, `plancherel_density`, `plancherel_strictMono` | `SymbolDecay.lean` |
| Section 1.2, the symbol is the spectral density of the dilations in the lowest-weight vector | `dil_spectral_measure` for `k > 0`, `holomorphic_spectral_measure` for `k > 1`; `v` has weight `k`, the lowest one: `holVec_rotation`, `kType_iff` | `Dilation.lean`, `LowestWeight.lean`, `KTypes.lean` |
| Sections 1.1 and 1.2, `\|c(ξ)\|^{-2}` is the Plancherel density of `SL(2, ℝ)/SO(2)`, for functions of the distance from `i` | `radial_inversion`, `radial_plancherel`, `radialPlancherel`, `measurePreserving_cosh_dist`, `planchMeasure_eq`, `selberg_radLap` | `MehlerFock.lean`, `RadialPlancherel.lean`, `RadialL2.lean`, `RadialOnto.lean`, `RadialLaplacian.lean`, `Abel.lean` |
| Section 1.5, `(y+y')^{-k}` is positive definite | `eichler_posDef` | `Reproducing.lean` |
| Section 1.6, the Liouville transformation on `[a, b]`, and what the truncation breaks | `opConj_eq_conj`, `line_recency`, `impl_not_commute`; the Robin conditions are `recencyDom_iff` in the library `RecencyOperator` | `Family.lean`, `WholeLine.lean`, `Threshold.lean` |
| Section 1.1, the conical functions, and Sections 1.3 and 1.4, background | not formalized | |
| **Definition 2.1**, the three operators | `opTheory`, `opImpl`, `opConj`, `three_operators` | `Family.lean` |
| Section 3.1, `T_PT` does not commute with `L_k` on `[a, b]` | `impl_not_commute` | `Threshold.lean` |
| Section 3.1, the result of Gaillac and Gautier for `k = 1`; for `k > 1` no differential operator of positive order commutes with `T_PT` or has all its eigenfunctions | `gaillac_gautier`, `no_commuting`, `no_common_equation` in the library `EichlerKernel` | |
| Section 3.1, the kernel is strictly totally positive and the eigenvalues are simple | `stp_ptKer`, `gantmacher_krein` in the library `EichlerKernel` | |
| Section 3.2, `U T_K U⁻¹ = D T_PT D` | `opConj_eq_factor` | `Family.lean` |
| Section 3.3, no unitary equivalence | `not_equivalent`, `family_not_equivalent` | `Hierarchy.lean` |
| **Definition 4.1**, the family `T_α`; it is self-adjoint, compact and positive; `T_0 = T_PT`, `T_1 ≅ T_K` | `family`, `family_ae`, `family_compact`, `family_zero`, `family_one`, `map_exp_measA` | `Family.lean` |
| **Theorem 4.2**, hierarchy invariance | `hierarchy_invariance`; for all real `α` and `k > 0`: `main_i`, `main_ii`, `main_iii`, `main_iv` | `Hierarchy.lean` |
| **Corollary 4.3**, `F_n(T_PT) ≤ F_n(T_K)` | `conservative` | `Hierarchy.lean` |
| **Proposition 4.4**, midpoint factorization, equation (2) | `midpoint_factorization_one`, `midpoint_factorization` | `Family.lean` |
| Remark 4.5, geometric interpolation | not formalized (numerical) | |
| **Proposition 4.6**, reflection symmetry, equation (3) | `reflection`; for the operators `reflect_conj` | `Hierarchy.lean`, `Family.lean` |
| **Proposition 4.7**, the gap ratio | `rho_neg`, `rho_tendsto`, `gap_amplified` | `Hierarchy.lean` |
| Remark 4.8, higher gap ratios | `second_gap_not_monotone` in the library [`KernelCertificates`](../KernelCertificates/README.md) | |
| Corollary 4.9, the fidelity ratio at matched `F_0` | the gap ratios `2.87` and `6.92` and the printed numbers: `gap_ratios` and `conservative_ratio` in [`KernelCertificates`](../KernelCertificates/README.md). Here the arithmetic from these ratios, `matched_ratio_numbers`; for long intervals without numbers `matched_ratio_lt_iff`, `matched_ratio_eventually` | `Hierarchy.lean` |
| Section 5, the ground state and the threshold | `ground_below_threshold`, `symbol_continued`, `symbol_holomorphic`, `symbol_ground`, `symbol_ground_value`, `conv_ground` | `Threshold.lean` |
| Section 5, `T_PT = h(L_k)` on the whole line, and `h(0)` | `line_symbol`, `line_recency`, `line_commute_recency`, `hFun_zero` | `WholeLine.lean` |
| Section 5, the lowering operator annihilates the ground state | `lower_ground`, `lower_ground_eq_zero` | `Intertwiners.lean` |
| Section 5, identity: `ψ_0` is simple and positive, `F_0 > F_n` under every measure, `v_0` is a different vector | `identity_mode`, `identity_fidelity`, `ground_not_eigen` | `Identity.lean`, `Threshold.lean` |
| Section 6.1, a RoPE frequency is an inner function | `rope_inner` | `Threshold.lean` |
| Remark 6.1, and the text after it on the laws of `e^{iΩz}` | not formalized, see below | |
| Hypothesis 6.2, attention sink | not formalized. The text after it, on the solutions of `L_k u = 0`: `harmonic_iff`, `no_interior_max`, `largest_at_oldest`, `largest_at_current`, `largest_at_current_occurs` | `Threshold.lean` |
| **Proposition 6.3**, first statement, the Galerkin solution | `galerkin` | `Galerkin.lean` |
| **Proposition 6.3**, equation (4), and the rate `O(r^{-4m})` | `truncation_bound`, `truncation_isBigO`, `truncation_isBigO_two` | `Galerkin.lean` |
| **Proposition 6.3**, last statement, the tail in the reproducing kernel space | `rkhs_tail`, with `exists_rkhs` and `rkhs_norm_eichler` | `Reproducing.lean` |
| Remark 7.1, Hypothesis 9.1, Remark 10.1 | not formalized (interpretation and predictions) | |

The supplement.

| Paper | Lean | File |
|---|---|---|
| **Definition 1.1**, the recency operator as a Friedrichs extension; it is positive and self-adjoint | `recency`, `isClosable_recForm`, `recency_isSelfAdjoint`, `recency_nonneg`, `recency_test` | `Friedrichs.lean`, `FormOperator.lean` |
| **Definition 1.2, Lemma 1.3**, the Liouville unitary | `lioU`, `lioU_apply`, `lioU_symm_apply` | `Liouville.lean` |
| **Lemma 1.4**, `U L_k U⁻¹ = -∂_t² + V_0(k)`, equation (1) | `liouville_normal_form`, `liouville_normal_form_apply`; as a computation with derivatives `liouville_identity` | `Friedrichs.lean`, `Liouville.lean` |
| **Remark 1.5**, the spectrum is `[V_0, ∞)` and purely absolutely continuous | `spec_schroedinger`, `spec_recency`, `schroedinger_ac`, `recency_ac`, `recency_no_eigenvalue`, `plane_wave` | `Spectrum.lean`, `Stieltjes.lean`, `Liouville.lean` |
| **Lemma 2.1**, `V_0 + λ_0^Roelcke = 1/4`, equation (2) | `roelcke_bridge` | `Weights.lean` |
| Remark 2.2 | not formalized (interpretation) | |
| Remark 2.3, the inequality for the K-types, and the norm of the image under the lowering operator | `threshold_range`, `norm_lowering_sq`, `bargmann_threshold`; the relations of the Maass operators `maass_commutator`, `maass_casimir` | `Weights.lean`, `Casimir.lean` |
| Remark 2.3, the classification of the representations | not formalized | |
| **Remark 3.1**, the table | `raise_slashK`, `lower_slashK`, `bol_slash`, `shadow_slash`; the Eichler integral `eichler_slash`, `eichler_exists`, `eichler_unique` | `Intertwiners.lean`, `EichlerIntegral.lean` |
| **Remark 3.1**, the weights that the operators reach | `reachable_iff`, `half_shift`, `from_three_halves` | `Weights.lean` |
| **Remark 3.1**, that no intertwiner reaches another weight, and that the table is not complete | `intertwiner_iff`, `intertwiner_weight`, `no_intertwiner_three_halves_one`; `conj_slash` | `NoOther.lean` |
| Remark 3.1, an operator on modular forms that is not an intertwiner: the multiplication by a theta function takes weight `3/2` to weight `2`, and with `y^{1/2} conj θ` to weight `1` | `mul_theta_weight`, `mul_theta_not_intertwines`, `mul_slash` | `Theta.lean` |
| Remark 3.1, the last paragraph, `k = 1` on the flat measure | `flat_expr`, `flat_symmetric_iff` | `Flat.lean` |

`FormOperator.lean` has the Friedrichs extension of a closable form in general, `Schroedinger.lean` the operator
`-∂_t² + V` on `L²(ℝ)`, and `Stieltjes.lean` the uniqueness of the Stieltjes transform. Mathlib has none of them.

## Where the formal statement differs from the paper

- **Parameters.** The statements about `T_α` hold for every `k > 0`, not only for `k > 1`, and the ones that make sense
  there for every real `α`. The statements of the supplement hold for every real `k`, except where an integer `k ≥ 2` or
  `k ∈ (0, 2)` is part of the statement. `conv_ground` needs `k > 1/2`, where the integral converges.
- **The interval.** Section 4 is about `[-L, 0]`, that is `[log ε, 0]` with `Y = 1`. `family_general` says what changes
  for other `Y`: the eigenvalues are multiplied by `Y^{-α}`.
- **Eigenvalues.** `sig k α L n` is `σ_n(α)`. `sig_spec` says that this is the list of all eigenvalues of `T_α`, in
  decreasing order, for an orthonormal sequence of eigenfunctions. Functions on `[ε, Y]` are real-valued, and the
  intervals in the integrals are `(ε, Y]`.
- **Corollary 4.3** has a strict inequality.
- **Proposition 6.3.** Equation (4) is proved for functions with values in `ℝ^d`, the other two statements for
  real-valued functions, from which the case of vectors follows by adding the components. The domain of `L_k^m`
  includes the Neumann conditions `u'(ε) = u'(Y) = 0` at each step; this is the operator on `[ε, Y]` of the library
  `RecencyOperator`. `H_K` is a Hilbert space of functions with the reproducing kernel `(y+y')^{-k}`, in the sense of
  Mathlib's `RKHS`, and `‖g‖²_{H_K} = ∑ ⟨ψ_n, g⟩²/σ_n` is a theorem (`rkhs_norm_eichler`). "Exponentially small" is a
  bound `σ_r ≤ C q^r` with `q < 1`, where `C` and `q` depend on `k` and the interval.
- **Section 3.1.** "Commute" means: if `u` is in the domain of `L_k`, with the Neumann conditions, then so is `T_PT u`,
  and `L_k T_PT u = T_PT L_k u`. `impl_not_commute` says that this is false. The proof takes the constant function `v_0`:
  `L_k v_0 = 0`, but `T_PT v_0` is not constant. The percentages for the overlap of the eigenbases are not proved.
- **Section 1.2.** `symbol_decay` makes "decays like" precise: the quotient of `σ̂(ξ)` and `|ξ|^{k-1} e^{-π|ξ|}` tends to
  `2π/Γ(k)`. The paper does not print a formula for the `c`-function; here it is `c(ξ) = Γ(iξ)/(√π Γ(1/2+iξ))`.
- **Section 1.2, the dilations.** "Spectral density in the vector `v`" means: there is exactly one finite measure `μ` on
  `ℝ` with `⟨v, π(u) v⟩ = ‖v‖² ∫ e^{iuξ} dμ(ξ)` for all `u`, and `μ = (2^k/2π) σ̂(ξ) dξ`. The factor makes the total mass 1.
  The dilation `τ ↦ e^u τ` acts by `F ↦ e^{ku/2} F(e^u τ)`. There are two models. One is `L²((0,∞), s^{k-1} ds)` with
  `v = e^{-s}`, for every `k > 0`. The other is the space of holomorphic functions with `∫ |F|² y^{k-2} dx dy < ∞` and
  `v = (τ+i)^{-k}`, for `k > 1`, as for the discrete series. The Laplace transform maps the first model into the second and
  multiplies the inner products by a constant (`inner_lapT`). That it is onto is not proved, and the statements do not need
  it. "Lowest-weight vector" is `kType_iff`: on holomorphic functions the rotations have the weights
  `k, k+2, k+4, …` only, and `v` is the only function of weight `k`, up to a factor. The weight `k` is real, with the
  principal values of the powers.
- **Sections 1.1 and 1.2, the Plancherel density.** The functions are `z ↦ f(cosh d(z, i))` on the upper half-plane with
  the measure `dx dy/y²`. In place of the integral against conical functions the transform is
  `(𝒮f)(ξ) = ∫ f(cosh d(z, i)) y^{1/2+iξ} dx dy/y²`. For smooth `f` with compact support
  `f(1) = (1/4π) ∫ (𝒮f)(ξ) ξ tanh(πξ) dξ` and `∫ |f(cosh d(z, i))|² dx dy/y² = (1/4π) ∫ |(𝒮f)(ξ)|² ξ tanh(πξ) dξ`, with
  integrals over `ℝ`. For square integrable `f` the transform is the extension by density, a unitary map onto
  `L²((0,∞), (1/2π) ξ tanh(πξ) dξ)` (`radialPlancherel`). `𝒮` takes the hyperbolic Laplacian to the multiplication by
  `1/4 + ξ²` (`selberg_radLap`), for smooth `f` with compact support. The weight is `0` here.
- **The whole line.** `lineOp` is defined by its Fourier multiplier, and `line_spec` says that it is the convolution
  operator, at almost every point and for every `u ∈ L²(ℝ)`. `T_PT = h(L_k)` means: the Fourier transform takes
  `U L_k U⁻¹` to multiplication by `λ(ξ) = V_0 + (2πξ)²` and `T_PT` to multiplication by `h(λ(ξ))`. The kernel of
  Mathlib's Fourier transform is `e^{-2πi tξ}`, so the paper's `ξ` is `2πξ` there. The function `h` (`hFun`) is defined
  for complex arguments by the continued symbol, `h(V_0 + ξ²) = Γ(k/2-iξ) Γ(k/2+iξ)/Γ(k)`, and
  `h(0) = Γ(1/2) Γ(k-1/2)/Γ(k)` is a theorem (`hFun_zero`). The ground state is not in `L²(ℝ)`;
  that `T_PT` multiplies it by `h(0)` is a separate statement about the integral (`conv_ground`).
- **Unbounded operators.** `recency k` and `schroedinger V` are Mathlib's `LinearPMap`, linear maps on a subspace, and
  their equality includes the domains. In Lemma 1.4 the operator `-∂_t² + V_0` has the largest possible domain: `g` and
  `w` in `L²(ℝ)` with `-g'' + V_0 g = w` in the sense of distributions. That this operator is the Friedrichs extension
  of `∫ |g' - (k-1)/2 · g|² dt` on `C_c^∞(ℝ)` is part of the proof (`friedrichs_firstOrder`).
- **Remark 1.5.** Mathlib has no spectrum and no spectral theorem for unbounded operators. Here `z` is in the resolvent
  set when `A - z` has a bounded inverse, and the spectral measure of `u` is the finite measure `μ` with
  `⟨u, (A-z)⁻¹ u⟩ = ∫ dμ(λ)/(λ-z)` for all such `z`. There is exactly one, and it is absolutely continuous with respect to
  Lebesgue measure. That the spectrum belongs to the principal series is not part of the statement.
- **Remark 2.3.** `norm_lowering_sq` is about any three linear maps of an inner product space that satisfy the relations
  of `sl(2, ℝ)` and the condition of a unitary representation. The normalization is chosen so that the constant is 1.
  `maass_commutator` and `maass_casimir` prove the relations for the Maass operators of Remark 3.1 on `C²` functions, with
  the Laplacian of weight `k` as the Casimir operator. An inner product on automorphic forms is not constructed.
- **Remark 3.1.** The shifts are proved for every real `k`, with the principal values of the powers, and for functions
  that are differentiable in the real sense at the point. The identity for the Bol operator is Bol's identity for
  integers `k ≥ 2` and holomorphic functions. An Eichler integral of `f` is a holomorphic `F` with `D^{k-1} F = f`, for
  the same `k`. It is unique only up to polynomials of degree at most `k - 2`, and `eichler_slash` says that
  `F|_{2-k} γ` is an Eichler integral of `f|_k γ`. The three shifts themselves are the definition `Step`, and "reached"
  means reached by a finite chain.
- **Remark 3.1, that there are no other weights.** An intertwiner is a real-linear map `T`, defined on any complex vector
  space of functions on the upper half-plane, with `T(F|_k γ) = (T F)|_m γ`, for one of the two factors in the remark. It
  need not be continuous or a differential operator. `intertwiner_weight` says that `m ∈ (k+2ℤ) ∪ (-k+2ℤ)` if `T ≠ 0`.
  The proof uses only `γ = -1`. `intertwiner_iff` says that on the smooth functions every such `m` occurs. The statement
  is not about operators on modular forms that do not carry the action of the group. The multiplication by
  `θ(τ) = ∑ e^{πi n² τ}`, which has weight `1/2` for `S` and `T²`, takes forms of weight `3/2` to forms of weight `2`, and
  the multiplication by `y^{1/2} conj θ` takes them to weight `1` (`mul_theta_weight`).
- **Remark 3.1, the last paragraph.** `flat_symmetric_iff` is about symmetry on `C_c^∞(ℝ)`. For `k = 1` the operator is
  `-∂_t²`, and `schroedinger_isSelfAdjoint` says that it is self-adjoint.

Some proofs differ from the paper.

- **Theorem 4.2(iii), Corollary 4.3 and Proposition 4.7** come from the min-max principle in `EichlerKernel`, without
  square roots of operators.
- **The Friedrichs extension** is obtained by von Neumann's argument: the orthogonal projection of `(h, 0)` to the
  closed graph of the derivative solves `u + A u = h`.
- **Remark 1.5** is proved from the Fourier transform. A finite measure is determined by its Stieltjes transform,
  because the imaginary part is the convolution with a Cauchy distribution.
- **The decay of the symbol** comes from Euler's product for the Gamma function and `|Γ(1/2+iξ)|² = π/cosh(πξ)`.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

- **Definition 2.1 needed `Y = 1`.** It took `L = log(Y/ε)` and `[a, b] = [log ε, 0]`, which agree only for `Y = 1`
  (`length_eq_iff`), and it did not say so. Theorem 4.2(iii) and Corollary 4.3 depend on it: on an interval with `ε ≥ 1`
  every `σ_n(α)` is strictly decreasing in `α` (`main_iii_fails`), and `F_n(T_K) < F_n(T_PT)`
  (`conservative_fails`). With `Y = 1` both are true as stated. The definition now says `0 < ε < Y = 1`.
- **Proposition 6.3, equation (4), needed `r ≥ 1`.** For `r = 0` and `ĝ = 1` the left side is `∫_ε^Y y^{k-2} dy > 0`, but
  `L_k ĝ = 0` (`truncation_bound_fails`). The factor `λ_0^{-2m}` is not defined either, since `λ_0 = 0`. The proposition
  now has the condition `r ≥ 1`.
- **Remark 4.5, a numerical value.** The remark gave a relative deviation below `0.5%` for the modes `n ≥ 2`. A
  floating-point computation, not a proof in Lean, gives at `k = 3/2`, `L = 4.605` the largest deviations `5.7%`, `3.3%`,
  `0.39%`, `0.53%` and `0.31%` of `log σ_n(α)` from the linear interpolation for `n = 0, …, 4`, relative to
  `|log σ_n(1) - log σ_n(0)|`. So the bound held for `n = 3` only after rounding. The remark now gives the bound `0.6%`
  for `n = 2, 3, 4`, and says which modes were computed and what the deviation is relative to.
- **Section 3.1, Path A.** The path was "closed unless" the result of Gaillac and Gautier extends from `k = 1` to `k > 1`. It
  does not extend for `T_PT` (`no_commuting` and `no_common_equation` in `EichlerKernel`). The section now says so, without
  the condition.
- **Section 3.1, a number.** The overlap of `93–98%` with the Robin eigenfunctions holds for the first five modes at
  `k = 3/2`, `L = 4.605`, by the same computation. The text did not say which modes it meant. For `n = 5` the overlap
  is `91%`, and it falls further with `n`. The paper now names the modes, `k` and `L`.
- **Appendix A, rounding.** Four entries of the table were one unit too large in the last digit: `σ_3(0) = 0.02348`,
  `σ_1(0.5) = 1.19048`, `σ_3(0.8) = 0.14348` and `σ_4(1) = 0.05048` were printed as `0.024`, `1.191`, `0.144` and
  `0.051`. The first one was also in Section 2. The paper now has `0.023`, `1.190`, `0.143` and `0.050`.
- **Appendix A, `C_n`.** The text gave five values of `C_n` at `L = 30` without a definition. By the same computation
  they are the values of `σ_n(0)/σ̂(nπ/L)`, and the paper now says so. This quotient tends to 1 as `L → ∞`, by
  Theorem 4.2(iv) and because `σ̂` is continuous.

The same computation gives the other values of Section 2 and Appendix A, and the values of Remark 4.8, Corollary 4.9,
Section 5 and Appendix B, as printed.

Two points are about Remark 3.1 of the supplement.

- **"All such operators arise as natural intertwiners".** This was said of "the canonical operators" on modular and Maass
  forms, without a definition of "canonical". It is not true of all operators on modular forms. The multiplication by a
  fixed modular form is not an intertwiner, and it shifts the weight by the weight of this form (`mul_slash`). With the theta
  function, of weight `1/2`, it takes weight `3/2` to weight `2`, and with `y^{1/2} conj θ` to weight `1` (`mul_theta_weight`,
  `mul_theta_not_intertwines`). The remark now says that it is about intertwiners.
- **"The catalogue is exhaustive".** For the operators this is false, also among intertwiners. `F ↦ y^k conj F` takes the
  action of weight `k` to the action of weight `-k`, for every real `k` (`conj_slash`), and it is not in the table. As a
  statement about the weights it is true: a nonzero real-linear intertwiner from weight `k` to weight `m` exists if and
  only if `m ∈ (k+2ℤ) ∪ (-k+2ℤ)` (`intertwiner_iff`), and these are the weights that the operators of the table reach. So
  the consequence that the remark draws holds for every intertwiner and not only for chains of the five operators: there
  is none from `3/2` to `1` (`no_intertwiner_three_halves_one`). The remark now says this, with the proof.

## Not formalized

- Numerical statements: Remark 4.5, the overlaps in Sections 3.1 and 5, `C_n` in Appendix A, and the correlation `0.987` in
  Appendix D. The eigenvalues in
  Section 2 and Appendix A, the ratios in Corollary 4.9 and the ratios `0.26`, `0.061`, `0.013` in Appendix B are proved in
  `KernelCertificates`.
- Section 1.2: the Plancherel formula for functions on the hyperbolic plane that do not depend only on the distance from
  `i`, and for weights other than `0`. That the representation of weight `k` is irreducible, and that it is the one that
  the literature calls the discrete series.
- Section 1.1: the conical functions `P_{-1/2+iτ}`, and the Mehler–Fock transform written with them. Sections 1.3 and 1.4:
  results of other authors about the asymptotics of spherical functions and the resolvent kernel. Section 1.5: the companion
  statement of Schoenberg.
- Section 3.1, the theory of Slepian, Landau and Pollak for the sinc kernel and bispectrality, and Section 3.2, the Toeplitz
  asymptotics: results of other authors.
- Section 6.1, the factorization of Beurling and Lax.
- Section 6.1, the text after Remark 6.1: the inner factor `e^{iΩz}` has a transformation law of modular type only under
  translations, so it is not a modular form for a subgroup of finite index of `SL(2, ℤ)`. The paper has an elementary proof.
- That `ρ_L` is strictly increasing on `[0, 1]`. The paper says that it has no proof of it.
- Remarks 6.1, 7.1 and 10.1, Hypotheses 6.2 and 9.1, and Sections 7 to 13: identifications, predictions and history.
  Of Hypothesis 6.2 only the equation `L_k u = 0` is treated.
- Supplement, Remarks 1.5 and 2.3: that `L²(y^{k-2}dy)` carries a principal series representation, and Bargmann's
  classification. Mathlib does not have the unitary representations of `SL(2, ℝ)`.
- Supplement, Remark 2.2, interpretation.
- Supplement, Remark 3.1: a complete list of the intertwiners, and the fit of the weight to two language models.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
