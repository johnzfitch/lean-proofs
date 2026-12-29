# The spectral theory of the Eichler kernel in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Shadow Tokens: Mathematical
Proofs* ([`shadow-tokens-proofs/02p-shadow-tokens-proofs.tex`](https://github.com/johnzfitch/shadow-tokens-proofs)) and for the same
statements in other papers of the shadow series.

This library is about the integral operators with the kernels `(2cosh((t-s)/2))^{-k}` (`T_PT`),
`(y+y')^{-k}` (`T_K`) and `e^{-αt/2} (2cosh((t-s)/2))^{-k} e^{-αs/2}` (`T_α`) on a bounded interval, for every
`k > 0`. The papers cite the theorem of Gantmacher and Krein for the order of the eigenvalues and the zeros
of the eigenfunctions. Mathlib does not have it, and the library proves it. The library also proves how the
eigenvalues depend on the length of the interval, on `k` and on `α`, the formula for the symbol, the
geometric decay of the eigenvalues, and the counting law for long intervals. It answers a question that the papers
left open, whether a differential operator commutes with `T_PT`: an operator of positive finite order does so only if `k = 1`. If the
kernel is taken with a certain weight, there is one of order two for every `k > 0`. Other libraries can import it.
`CORRESPONDENCE.md` prints the Lean statements next to the papers' statements.

The papers are called by the numbers of their folders: 01 is *Every Context Casts a Shadow*, 01b is
*Mock Modular Forms and the Geometry of Forgetting: Classical Foundations for Spectral Memory*, 02 is
*Shadow KV*, 02p is *Shadow Tokens: Mathematical Proofs*, 03 is *Scoped Spectral Memory*, 04 is
*Ground-State Absoluteness*, 05 is *The Measure Deformation Bridge* and 06 is *The Substrate*. The
*Completion Machine* is *Ramanujan's Completion Machine* ([`ramanujans-completion-machine`](https://github.com/johnzfitch/ramanujans-completion-machine)).

## Main results

| Name | Statement |
|---|---|
| `Top k α a b`, `sigma k α a b n`, `psiFun k α a b n` | the operator `T_α` on `L²([a,b], dt)`, its eigenvalues and its eigenfunctions; `α = 0` is `T_PT`, and `α = 1` is `T_K` in the variable `t = log y` |
| `gantmacher_krein`, `exists_eigenSeq_of_stp` | a continuous symmetric strictly totally positive kernel has positive simple eigenvalues, and `ψ_n` has exactly `n` zeros |
| `gantmacher_krein_on` | the same for a kernel that is continuous and symmetric on the square `[a, b]²` only |
| `exists_sign_det_pos`, `psiFun_det_pos` | with suitable signs of the `ψ_i` all determinants `det[ψ_i(t_j)]` with increasing points are positive |
| `EigenSeq` with `le_of_family`, `le_of_conditions`, `unique`, `basis` | complete lists of eigenvalues, the min-max principle in both directions, uniqueness, the Hilbert basis |
| `stp_aKer` | the kernels are strictly totally positive |
| `sigma_strictAnti`, `psiFun_hasNodes`, `fidelity_hierarchy` | `σ_0 > σ_1 > ⋯ > 0`, `n` zeros, `F_0 > F_1 > ⋯` |
| `fidelity_lt_top`, `norm_filterOp_Top` | `ψ_0` has the largest fidelity among all unit vectors, and the filter has the norm `F_0` |
| `sigma_strictMonoOn`, `sigma_continuousAt`, `sigma_lt_symb`, `sigma_tendsto_symb` | `σ_n` as a function of `L` |
| `sigma_lt_sigma_of_alpha`, `sigma_reflect`, `gapRatio_tendsto` | `σ_n` as a function of `α` |
| `integral_ptFun_exp`, `symb_lt_symb` | the symbol `\|Γ(k/2+iξ)\|²/Γ(k)`, and that it decreases |
| `sigma_decay`, `sigma_geometric`, `sigma_le_geometric` | geometric decay |
| `EigenSeq.regular`, `EigenSeq.tikhonov`, `EigenSeq.galerkin`, `EigenSeq.norm_sub_trunc_le` | the reconstruction `T(T+λ)⁻¹ g`, the variational problems that it solves, and the truncation error |
| `Lstar_spec`, `Lstar_div_tendsto`, `resolved_ncard_div_tendsto` | the resolution thresholds, their spacing, and the counting law |
| `opK_hierarchy`, `opB_hierarchy`, `opA_hierarchy` | the hierarchy for the operators in their own spaces |
| `no_commuting_order_two`, `no_commuting` | for `k ≠ 1` a differential operator that commutes with `T_PT` is a multiple of the identity; order at most two, and any finite order |
| `exists_commuting_iff` | on the smooth functions there is a commuting differential operator of positive finite order if and only if `k = 1` |
| `no_common_equation`, `common_equation_iff` | there is a differential operator `L` of positive finite order with `L ψ_n = m_n ψ_n` for all eigenfunctions `ψ_n` of `T_PT` if and only if `k = 1` |
| `slOp_commute`, `slOp_eigen_on`, `weighted_modes` | a commuting operator of order two for the kernel with the weight `w = ρ^{(k-1)/2}`, for every `k > 0`, and the differential equation for its eigenfunctions |
| `gaillac_gautier`, `psiFun_slOp` | the commuting operator for `T_PT` at `k = 1`, and the differential equation for `ψ_n` |

## Statements

Paper 02p, all numbered statements.

| Paper | Lean | File |
|---|---|---|
| Section 1, `T_PT` and `T_K` in the two coordinates | `Top`, `opK`, `opB`, `opB_unitary` | `Kernel.lean`, `Spaces.lean`, `Balanced.lean` |
| Definition 1.1, Remark 1.2, the eigenfunctions of `L_k` and the cosines | not part of this library; Definition 1.1 is in `RecencyOperator` | |
| Theorem 2.1, Corollary 2.2, accumulation | not part of this library; in [`ShadowTokens`](../ShadowTokens/README.md) (`accumulation`, `accumulator_succ`) | |
| Theorem 3.1(a), (b), Petersson weights, and Remark 3.2 | not part of this library; in `ShadowTokens` (`petersson_quadrature`, `petersson_unique`, `equal_spacing_quadrature`) | |
| **Theorem 3.1**(c), `‖g_λ‖²_H = ∑ σ_n/(σ_n+λ)² c_n² ≤ ‖g‖²/4λ` | `EigenSeq.regular`, `Top_regular`, `opB_regular` | `Filter.lean`, `Truncation.lean` |
| **Theorem 4.1**, fidelity hierarchy | `fidelity_hierarchy`, `opK_hierarchy`, `opB_hierarchy` | `Kernel.lean`, `Spaces.lean`, `Balanced.lean` |
| Theorem 4.1, Step 1, the filter is diagonal | `EigenSeq.filterOp_apply` | `Filter.lean` |
| Theorem 4.1, Step 2, Andréief's identity, the formula for `det[(y_i+y'_j)^{-k}]`, the sign `(-1)^{m(m-1)/2}`, total positivity | `andreief`, `andreief_strictMono`, `det_eichler_eq`, `exp_det_sign`, `stp_eichler`, `stp_aKer` | `STP.lean`, `Determinants.lean`, `Kernel.lean` |
| Theorem 4.1, Step 2, the theorem of Gantmacher and Krein | `exists_eigenSeq_of_stp`, `gantmacher_krein` | `GantmacherKrein.lean` |
| Remark 4.2, the fidelity of a unit vector is below `F_0` | `fidelity_lt_top` | `Filter.lean` |
| Theorem 5.1(a), (b) and the first half of (c), Remark 5.3 | not part of this library; the theorem is in `RecencyOperator` | |
| **Theorem 5.1**(c), second half, the tail in the reproducing kernel space | `EigenSeq.norm_sub_trunc_le`, `opB_trunc_le`, `opK_trunc_le` | `Truncation.lean` |
| **Remark 5.2**, the first paragraph: the truncated filter is the Galerkin solution | `EigenSeq.galerkin`, `EigenSeq.trunc_filterOp` | `Truncation.lean` |
| Theorem 6.1, ground-state protection | not part of this library; the gap is in `RecencyOperator`. For the modes of `T_PT` see `EigenSeq.inner_sub_trunc` | |
| **Proposition 7.1**, the half about `T_K`: it is injective | `opK_injective`, `Top_injective` | `Spaces.lean`, `Kernel.lean` |
| Section 7.1, the products `σ_n λ_n` decay exponentially, for the eigenvalues and for the symbol values | `sigma_mul_le_geometric`, `symb_mul_le_geometric` | `Decay.lean` |
| Remark 7.2, analytic regularity | not formalized | |
| **Proposition 7.3**, the integral that gives the symbol | `integral_ptFun_exp`, `integral_ptFun_exp_eq_beta` | `Symbol.lean` |
| Proposition 7.3, the functional calculus on `ℝ` | not part of this library; in `ShadowTokens` (`functional_calculus`, `functional_calculus_fourier`) | |
| **Remark 7.4**, `T_K ≅ D T_PT D`, the hierarchy along the deformation, and the lower bounds for `Y = 1` | `Top_factor`, `opA_hierarchy`, `fid_pt_lt_fid_K` | `Spaces.lean` |
| **Lemma 7.5**, the symbol is strictly decreasing | `symb_strictAntiOn`, `symb_lt_symb` | `Symbol.lean` |
| Theorem 7.6(a), the whole line | not part of this library, except for the monotonicity of `σ̂`; in `ShadowTokens` (`whole_line`) | |
| Theorem 7.6(b), the eigenfunctions of `T_PT` are even or odd about the midpoint | `psiFun_reflect` | `Spaces.lean` |
| Theorem 7.6(b), the rest | not part of this library; in `ShadowTokens` (`compression`, `opB_not_commute`, `opK_not_commute`) | |
| **Theorem 7.6**(i), simple eigenvalues, order, dependence on `L` | `sigma_strictAnti`, `fidelity_hierarchy`, `sigma_lt_symb`, `sigma_lt_of_length`, `sigma_tendsto_symb` | `Kernel.lean`, `Limits.lean`, `Compare.lean` |
| **Theorem 7.6**(ii), geometric decay | `sigma_decay` | `Decay.lean` |
| Theorem 7.6(iii), analytic functions | not part of this library; in `ShadowTokens` (`kernelSpace_analyticOnNhd`) | |
| Remark 7.7 | not formalized | |
| Theorem 8.1, the summary | only (iii), and the eigenvalues in (vi) | |

The other papers. Only the statements about the kernel are listed.

| Paper | Lean | File |
|---|---|---|
| 01 and 01b, Theorem 4.3, `(y+y')^{-k}` is strictly positive definite | not part of this library; `stp_eichler` gives the minors | |
| 01, **Theorem 5.9**, the reconstruction with `T(T+λ)⁻¹` is optimal, and formula (27) | `EigenSeq.tikhonov`, `EigenSeq.fidelity_eq`, `EigenSeq.fidelity_mode` | `Truncation.lean`, `Filter.lean` |
| 01, **Theorem 5.9**(a) | `psiFun_zero_sign`, `fidelity_lt_top` | `Kernel.lean`, `Filter.lean` |
| 01, **Theorem 5.9**(b); 01b, **Theorem 5.13**(b) | `sigma_strictAnti`, `fidelity_hierarchy`, `psiFun_hasNodes` | `Kernel.lean` |
| 01, **Theorem 5.9**(c) without (28); 01b, **Theorem 5.13**(c) without (25) | `sigma_zero_eq`, `sigma_continuousAt`, `sigma_strictMonoOn`, `sigma_tendsto_zero_length`, `sigma_tendsto_symb`, `Lstar_spec`, `Lstar_strictMono`, `fid_sub_tendsto_zero` | `Compare.lean`, `Limits.lean`, `Thresholds.lean` |
| 01, **Theorem 5.9**(c), formula (28) | `Lstar_div_tendsto`, `exists_unique_xi` | `Counting.lean` |
| 01, **Corollary 5.11**; 01b, **Corollary 5.15** | `Lstar_isLeast`, `Lstar_spec`, `Lstar_strictMono`, `resolved_ncard_mono`, `resolved_ncard_div_tendsto` | `Thresholds.lean`, `Counting.lean` |
| 01, Proposition 5.13; 01b, Proposition 5.17: the kernel in the coordinate `t`, and the symbol | `opK_unitary`, `opB_unitary`, `integral_ptFun_exp`, `symb_lt_symb` | `Spaces.lean`, `Balanced.lean`, `Symbol.lean` |
| 01, Proposition 5.13(i), (ii); 01b, Proposition 5.17(i), (ii), Mellin powers | not part of this library | |
| 01, **Appendix C.1**, simplicity, sign changes, the determinants `det[ψ_i(t_j)]` and the counting law | `det_eichler_eq`, `gantmacher_krein`, `psiFun_det_pos`, `resolved_ncard_div_tendsto`, `sigma_tendsto_of_ratio` | `Determinants.lean`, `GantmacherKrein.lean`, `Counting.lean` |
| 01, Appendix C.2; 01b, Theorem 5.13(a) and formula (25), Rayleigh quotients of the cosines | not part of this library | |
| 01, **Section 8.8**, item (iv); 01b, **Section 10.7**, item (iv): the result of Gaillac and Gautier for `k = 1` | `gaillac_gautier`, `slOp_one`, `psiFun_slOp` | `WeightedCommuting.lean` |
| The same items, 01, **Remark 5.14**, and 01b, **Remark 5.18**, last paragraphs: no commuting operator for `k ≠ 1`; 05, **Section 3.1**, `k > 1`; Completion Machine, **Remark 16.23**, `k ≠ 1` | it does not exist for `T_PT`: `const_of_commute_two`, `no_commuting_order_two`, `no_commuting`, `exists_commuting_iff`; it exists with a weight: `slOp_commute`, `weighted_modes` | `NoCommuting.lean`, `NoCommutingOrder.lean`, `WeightedCommuting.lean` |
| 01, **Section 8.8**, item (iv), and **Remark 5.14**, last paragraph: for `k ≠ 1` no differential operator of positive order has all the `ψ_n` as eigenfunctions; 05, **Section 3.1**, the same for `k > 1`; 01b, Section 10.7, item (iv), before its correction: a differential equation for them at `k = 3/2` | it does not exist for `T_PT`: `no_common_equation`, `common_equation_iff` | `CommonEquation.lean` |
| The same items, the cost of the computation; 05, Section 3.1, bispectrality | not formalized | |
| 02, **Theorem A.3** | `fidelity_hierarchy`, `opK_hierarchy` | `Kernel.lean`, `Spaces.lean` |
| 02, Remark 6.2 | `fid_pt_lt_fid_K` | `Spaces.lean` |
| 02, Theorem A.6(a), the symbol; (b), simple eigenvalues and geometric decay | `integral_ptFun_exp`, `symb_lt_symb`, `sigma_strictAnti`, `sigma_geometric` | `Symbol.lean`, `Kernel.lean`, `Decay.lean` |
| 02, Theorem A.6, the rest | not part of this library; in `ShadowTokens` (`kv_symbol`, `kv_bounded`, `kv_analytic`) | |
| 02, Remark A.7, `σ_n λ_n → 0` | `sigma_mul_tendsto_zero` | `Decay.lean` |
| 03, Theorem 3.1(a), (b), at one level | `fidelity_hierarchy`, `sigma_zero_eq`, `EigenSeq.inner_sub_trunc`, `fidelity_lt_top` | `Kernel.lean`, `Compare.lean`, `Truncation.lean`, `Filter.lean` |
| 03, Theorem 3.1(e), the norm `F_0` and the bound for it | `norm_filterOp_Top`, `EigenSeq.filterOp_apply`, `fid_zero_lt` | `Filter.lean` |
| 03, Theorem 3.1(c), (d), and the product over levels in (e) | not part of this library | |
| 03, **Proposition 5.1**(b); (a), the norm of the filter and the monotonicity of `F_0` | `fid_zero_strictAnti`, `norm_filterOp_Top` | `Filter.lean` |
| 03, **Proposition 5.1**(c), the choice of `λ` | `wiener_optimum` | `Truncation.lean` |
| 03, Proposition 5.1(a), the weights | not part of this library | |
| 04, **Theorem 2.8**(d) | `EigenSeq.coeff_sq_le` | `Truncation.lean` |
| 04, Theorem 2.8(a), (b), (c) | not part of this library | |
| 04, **Corollary 3.2**(i) | `fidelity_hierarchy`, `half_le_fid`, `sigma_strictAnti`, `sigma_strictMonoOn`, `Lstar_spec`, `Lstar_strictMono` | `Kernel.lean`, `Thresholds.lean` |
| 04, **Corollary 3.2**(ii), `ψ_0` has one sign and no other mode has | `psiFun_zero_sign`, `eq_sigma_zero_of_constant_sign`, `HasNodes.exists_neg_pos` | `Kernel.lean`, `GantmacherKrein.lean` |
| 05, Definitions 2.1 and 4.1; 01b, Definitions 6.1 and 6.2 | `opK`, `Top`, `opA`, `opA_unitary`, `opK_unitary_opA`, `opA_compact` | `Kernel.lean`, `Spaces.lean` |
| 05, **Theorem 4.2**; 01b, **Theorem 6.3** | `opA_hierarchy`, `sigma_lt_sigma_of_alpha`, `sigma_tendsto_symb`, `sigma_tendsto_atTop` | `Spaces.lean`, `Compare.lean`, `Limits.lean` |
| 05, **Corollary 4.3**; 01b, **Corollary 6.4** | `fid_pt_lt_fid_K` | `Spaces.lean` |
| 05, **Proposition 4.4** | `Top_midpoint` | `Spaces.lean` |
| 05, **Proposition 4.6**; 01b, **Proposition 6.5** | `sigma_reflect'` | `Compare.lean` |
| 05, **Proposition 4.7**; 01b, **Proposition 6.6** | `gapRatio_neg`, `gapRatio_zero_tendsto`, `gapRatio_tendsto`, `gapRatio_zero_lt` | `Ratio.lean` |
| 05, **Proposition 6.3**, first sentence: the truncated filter is the Galerkin solution | `EigenSeq.galerkin`, `opK_compact` | `Truncation.lean`, `Spaces.lean` |
| 05, Proposition 6.3, the rest | not part of this library; the bound is in `RecencyOperator` | |
| 05, Remark 4.8 and Corollary 4.9, numerical statements | `second_gap_not_monotone`, `conservative_ratio` in the library [`KernelCertificates`](../KernelCertificates/README.md) | |
| 05, Remark 4.5, numerical statements | not formalized | |
| 06, formula (11), `σ̂` is strictly decreasing in `\|ξ\|`; the eigenvalues are strictly ordered at every scope | `symb_lt_symb`, `sigma_strictAnti` | `Symbol.lean`, `Kernel.lean` |

## Where the formal statement differs from the paper

- **Parameters.** Everything holds for every real `k > 0`, also where a paper assumes `k > 1`. The hierarchy
  holds for every real `α`, not only for `0 ≤ α ≤ 1`, and on every bounded interval.
- **Functions.** Functions are real-valued. The intervals in the integrals are `(a, b]` and `(ε, Y]`, which
  does not change the spaces `L²`. A statement about a vector-valued `g`, such as the ones in 02p,
  Theorems 3.1(c) and 5.1(c), follows by adding the components.
- **Eigenvalues.** `EigenSeq T σ ψ` says that `σ` and `ψ` are a complete list of the positive eigenvalues, with
  multiplicity, and of orthonormal eigenfunctions. `sigma` and `psi` are one chosen list. `sigma` does not
  depend on the choice (`sigma_unique`), and it contains every eigenvalue (`eigenvalue_iff`). `ψ_n` is
  determined up to its sign, so "`ψ_0` can be chosen positive" becomes "`ψ_0` is positive or negative on
  all of `[a, b]`". For `k ≤ 0` or `b ≤ a` the value of `sigma` is `0` by convention.
- **Zeros.** `HasNodes f a b n` says that the continuous function `f` has exactly `n` zeros in `[a, b]`, that they
  lie in `(a, b)`, and that the sign of `f` changes at each of them.
- **The theorem of Gantmacher and Krein** is proved for strictly totally positive kernels: all minors with
  increasing rows and columns are positive. This is the case that the papers use. The measure can be any
  finite measure without atoms that charges every subinterval of `[a, b]`. In `gantmacher_krein` the kernel is
  continuous and symmetric on the whole plane, as all the kernels here are. `gantmacher_krein_on` needs this only
  on `[a, b]²`.
- **The filter.** `T (T + λ)⁻¹` is written with the inverse in the ring of operators, which is `0` for operators
  that are not invertible. `EigenSeq.isUnit_add` says that `T + λ` is invertible.
- **The reproducing kernel space** is given by its norm `‖g‖² = ∑ σ_n⁻¹ ⟨g, ψ_n⟩²`. An element of the space is
  a `g` for which this sum is finite. That the space consists of functions and has the kernel as its
  reproducing kernel is proved in `ShadowTokens` (`kernelSpace_norm_sq`, `exists_mem_kernelSpace`).
- **02p, Theorem 5.1(c).** The Lean statement gives `‖g - g^(r)‖² ≤ σ_r ‖g‖²_H` and `σ_r ≤ C q^r` with constants
  `C` and `q < 1` that depend on `k` and the interval only. "Decays exponentially" always means such a bound.
- **02p, Section 7.1.** The bound for the symbol values uses `σ̂(ξ) ≤ 2^{k/2-|ξ|} σ̂(0)` (`symb_le_two_rpow`). The true
  rate `e^{-π|ξ|}` is not proved here; it is `symbol_isEquivalent` in `ShadowTokens`.
- **01, Theorem 5.9, "RKHS-optimal".** The paper does not define the word there. `EigenSeq.tikhonov` says that
  `T(T+λ)⁻¹ g` is the only minimizer of `‖f - g‖² + λ ‖f‖²_H`.
- **02p, Proposition 7.1.** The library proves that `T_K` is injective. That `L_k` has the eigenvalue `0` is in the
  library `RecencyOperator`, and the two are not put together here.
- **02p, Remark 7.4, and 05, Theorem 4.2(iii) and Corollary 4.3.** The Lean statements assume `b ≤ 0`, that is
  `Y ≤ 1`, and the papers have `Y = 1`. The inequality for the fidelities is strict.
- **01, Theorem 5.9(c).** `L*_n(λ)` is defined as an infimum, and `Lstar_isLeast` says that it is a minimum for
  `0 < λ < σ̂(0)`. For `λ ≥ σ̂(0)` there is no such length, and the value is `0` by convention.
  `ξ_λ` is any positive solution of `σ̂(ξ) = λ`, and `exists_unique_xi` says that there is exactly one.
- **01, Appendix C.1.** The counting law is stated for `#{n : F_n ≥ 1/2}`, which is `#{n : σ_n ≥ λ}` by
  `half_le_fid`.
- **Commuting differential operators.** `Tint k a b f` is the function `x ↦ ∫_a^b (2cosh((x-s)/2))^{-k} f(s) ds`, which is
  `T_PT f` as a function on `ℝ` (`Top_cls`). "`L` commutes with `T_PT`" is a statement about functions: `L T f = T L f` at every point of
  `(a, b)`, for all `f` in a set `D`. The theorems hold for every `D` that contains the smooth functions with compact
  support in `(a, b)` and that `T` maps into itself. A domain given by boundary conditions is allowed if `T` maps it into
  itself, which is part of the meaning of "commutes". The coefficients `c_j` are real and of class `C^j` on `(a, b)`, which
  is what the formal adjoint needs; nothing is assumed about them at the ends. An integral that does not converge counts as
  `0`; this can occur only for functions `f` whose support is not compact in `(a, b)`, and the proofs use such an `f` only
  after the coefficients are known to be constant. `no_common_equation` needs no commutation and no domain.
- **What is not excluded for `k ≠ 1`.** Operators of infinite order, integral operators, and coefficients that are less
  smooth. All statements are about `T_PT`. The question for `T_K`, or for `T_α` with `α ≠ 0`, is not treated. Complex
  coefficients are not in the Lean statements; since `T_PT` is real, the real and the imaginary part of such an operator
  commute separately.
- **The result of Gaillac and Gautier.** `gaillac_gautier` holds for all `f` of class `C²` on `[a, b]`, without boundary
  conditions, since the leading coefficient `ρ` is zero at the ends. The theorem is proved here and not cited.

Some proofs differ from the papers.

- **The theorem of Gantmacher and Krein.** The usual proof applies the theorem of Jentzsch to the compound
  kernels on the ordered simplex. Here the pattern of signs comes from the powers of the operator: iterating it
  on a suitable combination of rows of the kernel gives an eigenfunction for `σ_n` with at most `n` sign
  changes. If `f` is an eigenfunction for `λ` with the sign changes `z_1 < ⋯ < z_q`, then the kernel bordered
  by the points `z_i` is positive up to signs, and an identity of Schur shows that the quadratic form is below
  `λ ‖u‖²` for every `u` that is not a multiple of `f` and satisfies `(T u)(z_i) = 0`. Counting conditions gives
  simplicity and the number of zeros. No analyticity is used. The determinants `det[ψ_i(t_j)]` come after
  that, from the expansion of the iterated kernels.
- **Andréief's identity** is first proved over all of `ℝ^m` with the factor `m!` (`andreief`). The papers' form over the
  increasing points is `andreief_strictMono`.
- **Monotonicity in `α` and `L`, limits, reflection** are proved with the min-max principle and test functions, without
  square roots of operators. The limit `σ_n → σ̂(0)` comes with the explicit bound
  `σ̂(0) - 16(n+1)/(k²L) ≤ σ_n` (`sigma_ge`).
- **Lemma 7.5.** The proof uses Euler's product for the Gamma function instead of the series for the digamma
  function: each factor `1/|x + j + iξ|` decreases.
- **No commuting operator for `k ≠ 1`.** For order at most two this is known from the classification of Y. Grabovsky and
  N. Hovsepyan, *On the commutation properties of finite convolution and differential operators I*, Results Math. 76
  (2021), 112, arXiv:2107.03016, Theorem 1. The proof here does not use it. On test functions the commutation gives
  `L_x K = L*_y K`, and for order two three derivatives give `(k-1) p' = 0`. For any order the solutions of this identity
  form a space of finite dimension that is stable under differentiation of the coefficients, and an eigenvector of this
  differentiation contradicts the singularity of `(2cosh(z/2))^{-k}` at `z = iπ`, unless `k = 1` or all coefficients are
  constant. Operators with constant coefficients are excluded by the terms at the ends of the interval.
- **No common differential equation for `k ≠ 1`.** If `L ψ_n = m_n ψ_n` for all `n`, the expansions in the `ψ_n` show that `L`
  is symmetric on the test functions and commutes with `T_PT` there (`commute_of_eigen`).
- **The counting law and (28).** The paper uses traces of powers of the operator. Here the form on `[0, L]` is
  compared with the convolution of the even extension of period `2L`, which has the eigenfunctions
  `cos(jπt/L)` and the eigenvalues `σ̂(jπ/L)`. The difference is small on all functions that satisfy a number `r`
  of linear conditions near the ends of the interval, and `r` does not depend on `L`. This gives
  `σ̂((n+r)π/L) - ε ≤ σ_n` and `σ_{n+r} ≤ σ̂(nπ/L) + ε` (`symb_sub_le_sigma`, `sigma_le_symb_add`).

## What the formalization found in the papers

None of the theorems, propositions, lemmas and corollaries that are formalized here is false, and the theorem of
Gantmacher and Krein is applied correctly. Papers 01, 01b and 05 were corrected on 25 December 2026; the points below
describe the text before that and end with what the papers say now. One expectation in a list of open problems was not true:

- **01, Section 8.8, item (iv), and 01b, Section 10.7, item (iv)**, said that for `k = 3/2` the
  associated Legendre functions suggest "a commuting operator should exist, but a proof remains open". There is no such
  differential operator: for `k > 0`, `k ≠ 1`, a differential operator of finite order that commutes with `T_PT` is a
  multiple of the identity (`no_commuting`). The items also said that the eigenfunctions would then satisfy a known differential equation. For
  `k ≠ 1` no equation `L ψ_n = m_n ψ_n` with one operator `L` of positive finite order holds for all `n`
  (`no_common_equation`). What exists for every `k > 0` is an operator of order two that commutes with the weighted operator
  `f ↦ ∫_a^b (2cosh((t-s)/2))^{-k} w(s) f(s) ds`, `w(s) = (cosh(b-a) - cosh(2s-a-b))^{(k-1)/2}` (`slOp_commute`). Its
  eigenfunctions satisfy a differential equation of order two, but for `k ≠ 1` they belong to another operator than `T_PT`.
  The same answer applies to the *Completion Machine*, Remark 16.23, which said that the question is "not known to us"
  for `k > 1` and now gives the answer, and to 05, Section 3.1, which called Path A closed unless the result for `k = 1`
  extends to `k > 1`. It does not extend for `T_PT`, and 05 now says so, for commuting operators and for the eigenfunctions, with a
  reference to Remark 5.14 of 01. The items in 01 and 01b now say that no differential operator of positive order
  with smooth coefficients commutes with `T_PT` for `0 < k ≠ 1`. The item in 01 adds that none has all the `ψ_n` as eigenfunctions. The proofs are in
  Remark 5.14 of 01, for both statements, and in Remark 5.18 of 01b, for the first. They treat every finite order.

Three remarks on the wording:

- **01, Section 8.8, item (iv)**, gave the cost `O(N²)` for the diagonalization of a matrix. For a dense symmetric matrix of
  size `N` it is `O(N³)`. The item now says so, and only for `k = 1` it says that a tridiagonal eigenproblem can take its
  place. The cost is not formalized.
- **01b, Section 10.7, item (iv)**, said that for `k = 1` the result of Gaillac and Gautier applies to `T_{K_k}` after
  log-conjugation. In 01b, `T_{K_k}` is first defined with the kernel `(y+y')^{-k}` on `L²(y^{k-2} dy)`, and its conjugate has the
  additional factor `e^{-(t+s)/2}`. The result applies to `T_PT`, as 01 says (`gaillac_gautier`). The item now names `T_PT`.
- **05, Definition 2.1, and 01b, Definition 6.1, used `Y = 1` without saying so.** They take `L = log(Y/ε)` and
  `[a, b] = [log ε, 0]`, which agree only for `Y = 1`. Papers 02 and 02p say that `Y = 1`. Paper 05 and Definition 6.1 of
  01b now say it as well. The condition matters for Theorem 4.2(iii) and Corollary 4.3 of 05: on an
  interval with `ε ≥ 1` the eigenvalues `σ_n(α)` decrease in `α`, and `F_n(T_K) < F_n(T_PT)` (`sigma_lt_sigma_of_alpha'`).

One remark on a numerical value. It comes from a floating-point computation, not from a proof in Lean.

- **05, Remark 4.5**, gave a relative deviation of `log σ_n(α)` from the linear interpolation below `0.5%` for `n ≥ 2` and
  about `6%` for `n = 0`. Relative to `|log σ_n(1) - log σ_n(0)|`, at `k = 3/2` and `L = 4.605`, the largest deviations are
  `5.7%` for `n = 0`, `3.3%` for `n = 1`, `0.39%` for `n = 2` and `0.53%` for `n = 3`. So `0.5%` held only after rounding. The remark now gives
  the bound `0.6%` for `n = 2, 3, 4`.

## Not in this library

- 02p, Proposition 7.3 and Theorem 7.6(a), the operator on the whole line and its functional calculus; the rest of
  Theorem 7.6(b), that `T_PT` and `T_K` do not commute with `L_k`; Theorem 7.6(iii), the analytic functions of the
  reproducing kernel spaces. They need the operator `L_k` or the Fourier transform on `L²(ℝ)`, and they are proved
  in `ShadowTokens`. Remark 7.2 is not formalized.
- 02p, Sections 2, 3(a), (b) and 6, Theorem 5.1(a), (b), Theorem 8.1 as a whole, and the parts of the other papers
  that the tables mark. They are not statements about the kernel.
- All tables and numerical values, many of which are in `KernelCertificates`, remarks on interpretation, and the asymptotic formula for `σ̂` from Stirling's
  formula.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
