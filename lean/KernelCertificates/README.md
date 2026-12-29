# Certified eigenvalues of the Eichler kernel in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the numerical tables of five papers of the shadow
series. They are called by the numbers of their folders:

- 01, *Every Context Casts a Shadow* ([`every-context-casts-a-shadow`](https://github.com/johnzfitch/every-context-casts-a-shadow))
- 01b, *Mock Modular Forms and the Geometry of Forgetting: Classical Foundations for Spectral Memory*
  ([`mock-modular-foundations`](https://github.com/johnzfitch/mock-modular-foundations))
- 02, *Shadow KV* ([`shadow-kv`](https://github.com/johnzfitch/shadow-kv))
- 03, *Scoped Spectral Memory* ([`scoped-spectral-memory`](https://github.com/johnzfitch/scoped-spectral-memory))
- 05, *The Measure Deformation Bridge* ([`measure-deformation-bridge`](https://github.com/johnzfitch/measure-deformation-bridge))

Two numbers of 02p, *Shadow Tokens: Mathematical Proofs* ([`shadow-tokens-proofs`](https://github.com/johnzfitch/shadow-tokens-proofs)), and 04,
*Ground-State Absoluteness* ([`ground-state-absoluteness`](https://github.com/johnzfitch/ground-state-absoluteness)), are proved too.

The tables contain the eigenvalues `σ_n` of the operator `T_α` on `L²([a, b])` with the kernel
`e^{-αt/2} (2cosh((t-s)/2))^{-k} e^{-αs/2}`, mostly for `α = 0` and `k = 3/2`, and the fidelities `F_n = σ_n/(σ_n + λ)`.
The library proves an interval for each of these eigenvalues. The entries of the tables listed below follow, to the
printed decimals. Two entries of 03, Appendix B, are not proved; the table names them.

The library uses [`EichlerKernel`](../EichlerKernel/README.md) for the operator, the list `sigma` of its eigenvalues, the
min-max principle, and the monotonicity in `n` and in the length of the interval. `CORRESPONDENCE.md` prints the Lean
statements next to the statements of the papers.

## Statements

| Paper | Lean | File |
|---|---|---|
| **01, Table 1**, also in 01b, Section 5: `F_0, …, F_3` and the number of resolved bands at `λ = 0.1` | `table_one`, `table_one_log` | `TableOne.lean` |
| the rows 1, 3 and 4 for all lengths between the printed `L` and the logarithm of the printed `e^L` | `table_one_two`, `table_one_hundred`, `table_one_thousand` | `TableOne.lean` |
| 01, text after Theorem 5.9, and 01b, text after Theorem 5.13: `L*_0, …, L*_3 ≈ 0.28, 2.36, 4.59, 6.82` | `thresholds`, `threshold_gaps` | `Thresholds.lean` |
| 01, remark on the two axes of memory quality: a single band is resolved at `L ≈ 2` | `resolved_bands` | `Thresholds.lean` |
| 01b, text after Theorem 5.13: `F_0 - F_1` is `0.12` at `L = 4.6` and `0.06` at `L = 6.9` | `fidelity_gap` | `TableOne.lean` |
| 04, before Corollary 3.2: `F_0 = 0.917` and `F_1 = 0.795` for a history that goes back to recency `1/100`; the same `F_0` in 02p, Remark 4.2, and in 01b, Remark 5.8 | `example_history` | `TableOne.lean` |
| **02, Section 3**, the four tables for `λ = 0.01, 0.1, 0.5, 1`, with three decimals, and the resolved modes | `design_light`, `design_moderate`, `design_heavy`, `design_extreme` | `DesignTables.lean` |
| 02, Section 3, the row by hand at `L = 2.66`, and the ratios `F_0/F_1` in the text | `worked_row`, `design_ratios`, `design_ratio_long` | `DesignTables.lean` |
| 02, Section 3: for `λ = 1` the mode 1 is resolved from `L ≈ 10.3` on | `threshold_direction` | `Thresholds.lean` |
| **03, Appendix B**, the table of the levels, without `F_4` at the user and role levels | `user_level`, `role_level`, `project_level`, `session_level`; the columns `F_3` and `F_4`: `lambda_table_F3_F4`; `F_3` of the user level, `F_1` and `F_3` of the role level: `role_user_columns` | `ScopedTables.lean`, `ScopedColumns.lean` |
| **03, Appendix B**, the table for `λ` | `lambda_table`, `lambda_ratios`; the column `F_3`: `lambda_table_F3_F4` | `ScopedTables.lean`, `ScopedColumns.lean` |
| 03, Section 2, the project level by hand | `project_by_hand` | `ScopedTables.lean` |
| 03, Section 3, the example with a change of the user shadow: the bounds `0.78`, `0.71`, `0.71` | `role_level`, `change_bounds` | `ScopedTables.lean` |
| 03, Section 5.4, the last resolved mode: its fidelity lies between `1/2` and `σ_{r-1}/(σ_{r-1}+σ_r)`, and the upper end is `0.82` for `r = 4` | `last_resolved_fid`, `last_resolved_bound_log_hundred` | `ScopedColumns.lean` |
| 03, Section 5.4: `σ_0/σ_1 = 2.87`; at `L = 0.7` the sum of all eigenvalues is `2^{-k} L = 0.247` and `σ_0 = 0.244` | `eigenvalue_ratio_log_hundred`, `hasSum_sigma_zero`, `short_span` | `ScopedTables.lean`, `TraceSum.lean` |
| 03, Sections 5.3 and 7.3: `F_0 = 0.48` at the user level for `λ = 1`, and `0.73` for `k = 1.5` | `user_level_choice` | `ScopedTables.lean` |
| 03, Section 5.3, `F_0/F_1` is `1.25`–`1.26` for `k` in `[1.2, 2.0]` | only for `k = 1.5` and `k = 1.9`: `ratio_two_exponents` | `ScopedTables.lean` |
| 03, Section 5.5, token budget: the next fidelities `0.47`, `0.34`, `0.33` and their order | `role_level`, `next_tokens` | `ScopedTables.lean` |
| **05, Appendix A**, and the eigenvalues in Section 2, also in 01b, Section 6: `σ_0, …, σ_4` at `L = 4.605` for `α = 0, 0.2, 0.5, 0.8, 1` | `table_alpha_zero`, `table_alpha_two`, `table_alpha_five`, `table_alpha_eight`, `table_alpha_one` | `Bridge.lean` |
| 05, Definitions 2.1 and 4.1: these numbers are the eigenvalues of `T_α` and, for `α = 1`, of `T_K` in their own spaces | `bridge_operators` | `Bridge.lean` |
| 05, Appendix A, the gap ratios `2.87, 3.06, 4.01, 5.58, 6.92` | `gap_ratios` | `Bridge.lean` |
| 05, text after Proposition 4.7, and 01b, text after Proposition 6.6: the gap ratio grows, by the factor `2.4` | only for the five values of `α` in the table: `gap_ratio_grows` | `Bridge.lean` |
| 05, Remark 4.8: `σ_1/σ_2` is not monotone in `α` | `second_gap_not_monotone` | `Bridge.lean` |
| **05, Corollary 4.9**: at `F_0 = 0.92` the ratios `1.15` and `1.47`, and the factor `1.28` | `conservative_ratio`, `exists_matched` | `Bridge.lean` |
| 05, Appendix B: the ratios `0.26, 0.061, 0.013` | `elman_ratios` | `Bridge.lean` |

The intervals for the eigenvalues are the theorems `sigma_…` in the folder `Data`. The files `Threshold….lean` contain the lengths just below
and just above the thresholds; every other file is for one length and one operator.
They are narrower than the tables need. For example, `sigma_pt4605` says that at `k = 3/2`, `L = 4.605`

| `σ_0` | `σ_1` | `σ_2` | `σ_3` | `σ_4` |
|---|---|---|---|---|
| `1.1103839`–`1.1103850` | `0.3867556`–`0.3867567` | `0.1009023`–`0.1009035` | `0.0234835`–`0.0234846` | `0.0051830`–`0.0051841` |

## How the bounds are proved

**The separable form.** By the addition theorem of the hyperbolic cosine and the binomial series,
`2^k e^{-αt/2} (2cosh((t-s)/2))^{-k} e^{-αs/2} = ∑_l c_l f_l(t) f_l(s)` with `f_l(t) = e^{-αt/2} cosh(t/2)^{-k} tanh(t/2)^l` and
`c_l = k(k+1)⋯(k+l-1)/l!` (`hasSum_aKer`). All `c_l` are positive, so `2^k ⟨T_α u, u⟩ = ∑_l c_l ⟨f_l, u⟩²`, and the trace of
`2^k T_α` is `∑_l c_l ‖f_l‖² = ∫_a^b e^{-αt} dt`.

**Two bounds.** Take `m` orthonormal functions `e_i` and the first `M` terms of the sum. They give a matrix
`A_ij = ∑_{l<M} c_l ⟨f_l, e_i⟩⟨f_l, e_j⟩`.

- *Lower bound* (`le_sigma_separable`). The terms that are left out are nonnegative. By the min-max principle `2^k σ_n` is at
  least the smallest value of the form of `A` on `n + 1` of the functions.
- *Upper bound* (`sigma_le_separable`). If `μ ≥ 0` bounds the form of `A` on the combinations of `e_n, …, e_{m-1}`, then
  `2^k σ_n ≤ μ + δ` with `δ = ∫_a^b e^{-αt} dt - tr A`. The reason is that the part of the operator that the functions do not see has at
  most the trace `δ`.

The papers do not have these bounds; they compute the numbers with floating-point arithmetic. `SeparableBound.lean` proves the
bounds also for vectors that are only nearly orthonormal, because the computation uses vectors with integer coordinates.

**The moments.** On `[-L/2, L/2]` the inner product `⟨f_l, f_m⟩` depends on `l + m` only. With `x = tanh(t/2)`, integration by
parts gives a recursion for the moments (`mom_rec`). It is used downwards from a large index, where the moment is small
(`abs_mom_le`), so the errors shrink. No integral is computed.

**The certificate.** A certificate (`Cert`, in `Program.lean`) contains the coefficients of `4` to `29` test functions in the
`f_l`, as integers, and enclosures of `tanh(L/4)`, of the boundary terms and of the trace. The coefficients were found
with floating-point numbers; nothing is assumed about them. `Cert.check` computes the moments with error bounds, the matrix `A` and the
matrix of the inner products, all with integers, and tests that some symmetric matrices are diagonally dominant. `Cert.sound` in
`Soundness.lean` proves that a positive answer gives the bounds. The enclosures of the exponentials are proved with Taylor
polynomials, or with powers if `L` is a logarithm (`Enclosure.lean`). Lean evaluates `check` in its kernel (`decide +kernel`).

**Long intervals.** For `L = 10`, `10.25` and `10.35` the matrices are larger. There the sums of products are read off from a single
product of large integers. `PackedProgram.lean` has this second program, and `Packed.lean` proves that its positive answer implies
the positive answer of `Cert.check`.

**Between the lengths.** `σ_n` increases with the length of the interval, so bounds at `L₁` and `L₂` give bounds for all `L` between
them (`isRow_of_bounds`).

## Where the formal statement differs from the papers

- **Printed decimals.** "`F_n` is `0.57`" becomes `|F_n - 0.57| ≤ 0.005`, and in general the bound is half a unit of the last printed
  decimal. `IsRow L λ r d N` says this for `F_0, …, F_3` with the bound `d`, and that `F_n ≥ 1/2` holds exactly for `n < N`. This is a
  statement about all `n`, not only about the four in the table.
- **The length.** A row of a table gives `L` and `e^L`, both rounded. The rows are proved for `L` as printed. For Table 1 of 01 the
  rows 1, 3 and 4 are proved also for `L = log 2`, `log 100`, `log 1000` and everything in between. In the row with `L = 2.66` the
  number `e^L = 14` is rounded from `14.3`. `fidelity_gap` holds for `4.595 ≤ L ≤ 4.61` and for `6.825 ≤ L ≤ 6.91`, and `example_history` for
  `4.605 ≤ L ≤ 4.61`, which contains `log 100`. In 03 the levels are computed at `L = log 100` and `L = log 1000`, as the paper says.
- **The interval.** 02 and 03 use `[-L, 0]`. For `α = 0` the eigenvalues depend only on the length (`EichlerKernel.sigma_translate`), and the
  theorems use `[0, L]`. In `Bridge.lean` the interval is `[-L, 0]`, which matters for `α ≠ 0`.
- **05, `T_K`.** The eigenvalues of `T_K` on `L²([ε, 1], y^{k-2} dy)` are those of `T_α` with `α = 1` in the variable `t = log y`. This is
  `EichlerKernel.exists_eigenSeq_opK`, with `log ε = -4.605` and `log Y = 0`; `bridge_operators` states it for these values.
- **05, Corollary 4.9.** "At matched `F_0 = 0.92`" is read as `F_0 = 0.92` exactly, for both operators. `exists_matched` says that there is exactly
  one such `λ` for each. The regularization is not the same for the two operators.
- **02, the words in the last column.** `design_…` states the number of resolved modes. Subject, direction, location and fine detail are
  the modes 0 to 3, as Section 3 says.

## What the formalization found in the papers

All entries that are proved are correct to the last decimal. One sentence was not true in the generality in which it was written:

- **02, Section 3, light compression**, said that at `λ = 0.01` the ratio `F_0/F_1` is "`1.02`–`1.06` for `L ≥ 2.66`". This holds for the rows
  `L = 2.66` and `L = 4.61` of the table (`design_ratios`). At `L = 6.91` the ratio is `1.007` (`design_ratio_long`), and it tends to `1`
  as `L` grows, because all `σ_n` have the same limit. The conclusion of the paragraph, that the two fidelities are similar on a long history, is
  not affected. The paper now gives the ratio for the rows of the table, and says that it tends to `1`.

## Not formalized

- **02, Section 3.6**, the table of the number `r` of modes. Its entries for the lengths and levels of the four tables before it
  are the numbers of resolved modes in `design_…`. The other entries, among them the columns `λ = 0.05` and `0.25`, are not proved.
- **Whole-line numbers at `k = 3/2`:** `σ̂(0) ≈ 1.69`, the limit `0.944` of the fidelities, `ξ_λ`, `π/ξ_λ ≈ 2.231`, the limits
  `1.4`, `2.2`, `3.9`, `6.5` in 03, Section 7.4, and the quotients of eigenvalues or symbol values in 03, Appendix B, and in 05, Appendices A
  and B. They need numerical values of the Gamma function, most of them at complex arguments.
- **01, text after Theorem 5.9:** the gaps `L*_{n+1} - L*_n` for `n` up to `10`. Proved are the first three, to `0.01`.
- **01b, text after Theorem 5.13:** that `F_0 - F_1` has its largest value `0.69` near `L = 0.9`.
- **Fidelities of the eigenfunctions of `L_k`** (`0.891`, `0.802`, `0.916`, `0.924`) in 01b, Remark 5.8, 02p, Remark 4.2, and 05, Section 5, and the
  lengths where they cross.
- **02p, Section 7.1**, the products of the eigenvalues of `T_PT` and of `L_k`. The fifth product needs `σ_5`, for which there is no bound here.
- **01b, text after Proposition 6.6**, the gap ratios `1.01` and `6.86` at `L = 80`.
- **Overlaps of eigenfunctions** with cosines and with the Robin eigenfunctions, in 01, Appendix C.3, and in 01b, 02, 02p and 05. The library has bounds
  for the eigenvalues only.
- **05, Remark 4.5**, the deviations of `log σ_n(α)` from a linear function of `α`.
- **05, text after Proposition 4.7**, that `ρ_L` is increasing on all of `[0, 1]`, which the paper says it cannot prove. `gap_ratio_grows` compares five values
  of `α` at one length, and answers nothing about the values in between. In Remark 4.8 the position `α ≈ 0.3` of the smallest value of `σ_1/σ_2` is
  not proved.
- **03, Appendix B:** `F_4 = 0.07` at the user level and `F_4 = 0.11` at the role level. The bounds at `L = log 1000` for `k = 1.9` and
  `k = 1.75` stop at `σ_3`.
- **03, Section 5.3, the column "Modes"**, for the spans from `2.4` to `6.6`. Proved are the thresholds of the project level (`thresholds`)
  and the two resolved modes of the user and the role level at `L = log 1000` (`user_level`, `role_level`).
- **01b, text before Corollary 5.5:** the fidelities `0.997`, `0.977` and `0.90` for the Petersson measure. Those for the measure
  `y^{k-1}dy` are in `project_level`.
- **03, Section 5.3:** the ratio `1.25`–`1.26` for all `k` in `[1.2, 2.0]`, the ratios `1.56`–`1.61` at `L ≈ 4.6`, and the numbers `0.013` to
  `0.053` for the newest unit.
- **01, Appendix C.3, "Spectral gap"**, the eigenvalues of the operator `L_k`. They are a formula for another operator, which is in the library
  `RecencyOperator`.

## Compiling

A file in `Data` takes from 4 seconds to about a minute and up to 4.6 GB of memory. For the three long intervals the data and the
computation are in one file and the bounds in a second one (`Pt1000.lean`, `Pt1000Bounds.lean`), so that the computation does not load
all of the analysis.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`. The integer computations run in the kernel of Lean, and no check is delegated to compiled code.
