# The recency operator in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Ground-State Absoluteness*
([`ground-state-absoluteness/04-ground-state-absoluteness.tex`](https://github.com/johnzfitch/ground-state-absoluteness)).

This library is about the operator `L_k u = -y^{2-k} (y^k u')'` on `[ε, Y]` with the conditions
`u'(ε) = u'(Y) = 0`. It proves the statements of the paper that need this operator, which the library
[`GroundState`](../GroundState/README.md) leaves out: Theorem 2.8(a) to (c), the infinite energy in
Remark 2.9, and the last sentence of Theorem 3.1(a). It also adds some statements that do not need the
operator: Corollary 3.2(iii), parts of Corollary 3.2(i) and (ii), and claims of Section 1 and Remark 2.4.
The other papers of the series use the same operator, so the library also proves the complete list of its
eigenvalues, the eigenbasis, self-adjointness, the truncation error, and how the operators on different
intervals are related.
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| Section 1, the operator `L_k` and its ground state `v_0`; the projection on `v_0` is the mean | `recencyOp`, `RecencyDom`, `phi_zero`, `proj_const`, `isGround_iff` | `Liouville.lean`, `Domain.lean`, `Eigen.lean`, `Restriction.lean` |
| Section 1, `L_k` is the Laplacian `Δ_k` on functions of `y` alone | `hypLaplacian_eq` | `Isolation.lean` |
| Section 1, the per-session coefficient `h_{0,j}`: it is defined, and it equals constant content | `sessionMean`, `sessionMean_spec` | `Isolation.lean` |
| Section 1, the weights represent the integral against `y^{k-2} dy` only at `k = 3/2` | `weight_eq_mass_iff` | `Isolation.lean` |
| Section 1, why the per-session coefficient is normalized | `mass_interval`, `unnormalized_saturates` | `Isolation.lean` |
| Theorem 2.1, convergence | library `GroundState` | |
| Definition 2.2, effective sample size | library `GroundState`, `neff` | |
| Theorem 2.3, growth of the effective sample size | library `GroundState` | |
| Remark 2.4, `N_eff^∞(k)` increases with `k` | `neffLim_strictMonoOn` | `Isolation.lean` |
| Remark 2.4, the table and the numbers after it | library `GroundState`, `Numbers.lean` | |
| Remark 2.4, the last paragraph, `k > 2` | library `GroundState` | |
| Definition 2.5, inertia | library `GroundState`, `inertia` | |
| Proposition 2.6, inertia growth | library `GroundState` | |
| Remark 2.7, the two percentages | library `GroundState`, `newest_weights` | |
| Remark 2.7, the rest | interpretation | |
| **Theorem 2.8**, the energy, and `R = ⟨R, v_0⟩ v_0 + R_⊥` | `energy_eq_inner`, `perp_spec`, `hasSum_energy_vec` | `Isolation.lean`, `Gap.lean` |
| **Theorem 2.8**(a), (c), the bound `E/λ_1`, and `λ_1` is the smallest positive eigenvalue | `isolation`, `isLeast_lam_one`, `gap_sharp` | `Isolation.lean`, `Gap.lean` |
| **Theorem 2.8**(b), the threshold | `isolation_threshold` | `Isolation.lean` |
| Theorem 2.8, the hypothesis `R ∈ H¹` of (a) to (c), and why it is needed | `FormDom`, `isolation_step` | `Gap.lean`, `Isolation.lean` |
| Theorem 2.8(d), the kernel modes | library `GroundState`, `kernel_mode_bound` | |
| Remark 2.9, the energy does not see `v_0`. The bound from part (d) is `kernel_mode_bound` in `GroundState` | `energy_eq_zero_iff`, `no_energy_bound` | `Isolation.lean` |
| Remark 2.9, for an error that is constant on each `I_j` and jumps between sessions `R' = 0` away from the jumps, and the sum `∑ λ_n ‖a_n‖²` is infinite; the sum is finite exactly if `R` agrees almost everywhere with a function in `H¹` | `session_energy_iff`, `jump_energy_infinite`; `summable_energy_iff` | `FormSum.lean` |
| Remark 2.10, the parameter `ξ` and the threshold `(k-1)²/4` | `spectral_parameter` | `Isolation.lean` |
| **Theorem 3.1**(a), last sentence | `zero_energy`, `no_energy_bound` | `Isolation.lean` |
| Theorem 3.1, the rest | library `GroundState` | |
| Corollary 3.2, the filter's mean square, and (i), first sentence | library `GroundState` | |
| Corollary 3.2(i), second sentence, for `λ → ∞` and any strictly decreasing `σ_n` | `modes_fall` | `Isolation.lean` |
| Corollary 3.2(ii), content of the same sign contributes in the same direction, for any positive `ψ` | `sessionMean_nonneg` | `Isolation.lean` |
| Corollary 3.2(i), second sentence, for `L → 0`; and the rest of (ii) | not formalized here | |
| Corollary 3.2(iii), `N_eff` is the same for every mode | `neff_every_mode` | `Isolation.lean` |
| Proposition 4.1, the smallest admissible `k`, and the table of Section 4 | library `GroundState` | |
| Remark 5.1, interpretation | not formalized | |

The statements about the operator for the other papers of the series are in the next table.
`CORRESPONDENCE.md` gives their places in those papers, which it calls by the numbers of their folders:
01 is *Every Context Casts a Shadow*, 02 is *Shadow KV*, 02p is *Shadow Tokens: Mathematical Proofs*,
05 is *The Measure Deformation Bridge*, whose supplement is *Spectral Foundations of the Bridge
Theorem*, and 06 is *The Substrate*.

| Content | Lean | File |
|---|---|---|
| The substitution `y = a e^t`, `v = y^{(k-1)/2} u`: a unitary map, the form `-∂² + (k-1)²/4`, Neumann conditions become Robin conditions | `liouEquiv`, `liouville_normal_form`, `liouville_conjugation`, `deriv_liou_sub`, `recencyDom_iff` | `Liouville.lean`, `Domain.lean` |
| Eigenvalues of `-∂² + α²` with `v' = β v` at both ends, for all real `α`, `β`; each is simple; norms of the eigenfunctions | `eigen_iff`, `eigenspace`, `eigen_complex`, `integral_mode_sq`, `integral_mode_zero_sq` | `Spectrum.lean`, `Modes.lean` |
| Eigenvalues of `L_k` | `recency_eigen_iff`, `recency_eigenspace`, `recency_eigen_complex` | `Eigen.lean`, `Operator.lean` |
| The eigenfunctions are an orthonormal basis | `isL2Basis_nmode`, `isL2Basis_phi` | `Robin.lean`, `Eigen.lean` |
| Symmetry, self-adjointness, the domain in terms of coefficients, the equation `(L_k - λ) u = f` | `RecencyDom.symm`, `recency_selfAdjoint`, `mem_recencyDom_iff`, `recency_resolvent`, `recency_unique` | `Eigen.lean`, `Operator.lean` |
| `E(R) = ∑ λ_n c_n²`, and `‖R - mean‖² ≤ E(R)/λ_1` | `hasSum_energy_real`, `gap`, `gap_real`, `remainder_le_energy` | `Gap.lean` |
| The weighted Wirtinger inequality with the constant `λ_1` | `weighted_wirtinger` | `Dirichlet.lean` |
| Truncation error for `ĝ` in the domain of `L_k^m`, for `r ≥ 1` | `truncation`, `truncation_rate`, `truncation_zero` | `Truncation.lean` |
| Step functions: not in the domain, coefficients `O(1/n)`, truncation error `O(1/r)` | `jump_not_mem`, `integral_phi_piece`, `vcoeff_step`, `step_remainder` | `Truncation.lean` |
| The flow `e^{-s L_k}` | `exists_flow`, `IsFlow.mem_recencyDom`, `IsFlow.norm_le` | `Operator.lean` |
| Several intervals: restriction of ground states and of eigenfunctions, means over parts, dilations, the gap at every length | `restrictGround`, `isGround_forall_iff`, `restrict_excited`, `assembly`, `mean_indicator`, `dilation`, `gap_uniform`, `gap_every_scope` | `Restriction.lean` |

## Where the formal statement differs from the paper

- **Functions and derivatives.** Functions are defined on all real numbers, and only their values on
  `[ε, Y]` matter. A function `u` of the domain comes with its derivative `u'` on `[ε, Y]`, one-sided at
  the ends. `y^k u'` is absolutely continuous, and `L_k u`, which exists almost everywhere, is square
  integrable. This is the domain on which the operator is self-adjoint, and `recency_selfAdjoint`
  proves that. The interval in the integrals is `(ε, Y]`.
- **Values.** Functions are real-valued, or `ℝ^d`-valued in the statements about shadows. Complex
  eigenvalues are excluded by a separate statement about real and imaginary parts
  (`recency_eigen_complex`). `recency_resolvent` is for real `λ`.
- **Theorem 2.8.** In (a) to (c) the paper assumes `R ∈ H¹`. In Lean this is `FormDom`: `R` is
  absolutely continuous and `∫ y^k ‖R'‖² dy` is finite. The theorem holds for every real `k`, and the
  constant `λ_1` is the best possible (`gap_sharp`). The threshold in (b) is called `δ`, since `ε` is
  the left end of the interval.
- **Theorem 2.8(c)** is not a separate theorem. The statement of `isolation` contains `E`, `λ_1` and
  `R`, and no number of sessions, signal or weights.
- **Remark 2.9.** The sum `∑ λ_n ‖a_n‖²` is infinite in the sense that it is not summable and that its partial sums tend
  to infinity. `jump_energy_infinite` is for any square-integrable `R` that has one-sided limits at some inner point
  and for which they are different. `session_energy_iff` is for an error that is constant on each `I_j`: the sum is
  finite only if the constants are all the same. As in the paper's proof, a finite sum gives a function in `H¹` with
  the same coefficients (`summable_energy_iff`), which is continuous.
- **Theorem 3.1(a), last sentence.** The coefficient is taken on any function `ψ` that is continuous
  and positive on `[ε, Y]`. The identity mode `ψ_0` of the kernel is one, by the results about the
  kernel, which are not part of this library.
- **Corollary 3.2(i).** `modes_fall` assumes that the `σ_n` are positive and strictly decreasing. For
  the kernel this is a theorem of the paper *Every Context Casts a Shadow*, and it is not proved here.
- **Corollary 3.2(iii).** The signal model is assumed for each mode, with its own signal and its own
  variance.
- **Truncation.** Membership in the domain of `L_k^m` is an inductive definition, `IsIter`, in which
  functions that agree almost everywhere are not distinguished.

Some proofs differ from the papers. The papers find the eigenvalues by solving the differential
equation. Here the completeness of the functions `sin(nπt/L)` is proved first, by polynomial
approximation. It gives the completeness of the eigenfunctions of `L_k`, and the list of eigenvalues,
the formula for the energy, the gap inequality and self-adjointness are read off from the coefficients.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the first point below describes the text before that.

- **Theorem 2.8 needed a hypothesis on `R`.** The theorem was stated for "an error in the combined
  shadow (from decode noise, quantization, imprecise RAG, or any other source)", with no condition on
  `R`, and Section 1 describes the combined shadow as a step function. The error between two step
  functions is a step function. It has `R' = 0` almost everywhere, so if `E` is read as the integral
  of `y^k ‖R'‖²` over the points where `R'` exists, then `E = 0`, but `R_⊥ ≠ 0` unless the error is
  constant (`isolation_step` gives an example).
  The theorem is correct for `R ∈ H¹`, which is what Corollary 5.7 of *Every Context Casts a Shadow*,
  the source of the bound, assumes. For a function with a jump the energy has to be read as `+∞`, and
  then the theorem says nothing about it. The paper now assumes `R ∈ H¹` in parts (a) to (c), and
  Remark 2.9 says that the gap gives no bound for an error that is constant on the interval of each
  session and jumps between sessions. Section 5 states the restriction too, and the abstract says that
  the error must have no jumps between sessions. Part (d) is unchanged.

One point about other papers of the series, which use the same operator:

- **The truncation error needs `r ≥ 1`.** *Shadow KV*, Theorem A.4, *Shadow Tokens:
  Mathematical Proofs*, Theorem 5.1(b), and *The Measure Deformation Bridge*, Proposition 6.3, stated
  `‖ĝ - ĝ^{(r)}‖² ≤ λ_r^{-2m} ‖L_k^m ĝ‖²` (the first one for `m = 1`) without saying that `r ≥ 1`. For
  `r = 0` and `ĝ = 1` the left side is `μ_k([ε, Y]) > 0` and `L_k ĝ = 0` (`truncation_zero`). All three
  papers now say `r ≥ 1`.

## Not formalized

- Corollary 3.2(i), second sentence, for `L → 0`, and the first sentence of Corollary 3.2(ii): the
  eigenvalues `σ_n(L)` of the reconstruction kernel increase with `L`, and `ψ_n` has `n` sign changes.
  These are statements about the kernel, not about `L_k`. They are proved in the library
  [`EichlerKernel`](../EichlerKernel/README.md): `sigma_strictMonoOn`, `psiFun_hasNodes`,
  `psiFun_zero_sign`.
- Section 1: that `ψ_0` is a different vector from `v_0`. This is `Scope.psi_zero_ne_ground` in
  [`ScopedMemory`](../ScopedMemory/README.md), for every `k > 0` and every interval `[e^{-L}, 1]`. For any
  interval [`ShadowTokens`](../ShadowTokens/README.md) proves that `v_0` is not an eigenvector of `T_PT` for
  `k ≠ 1` (`ground_not_eigen_opB`), nor of `T_K` (`ground_not_eigen_opK`). That `ψ_0` has one sign is
  `psiFun_zero_sign` in `EichlerKernel`.
- Remark 2.7, apart from the two percentages, and Remark 5.1: interpretation.
- Remark 2.10: the comparison with Selberg's threshold and with Bargmann's classification.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
