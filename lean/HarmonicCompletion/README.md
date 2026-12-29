# The Transformer as Harmonic Completion Solver in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for *Research Note: The Transformer as Harmonic
Completion Solver*
([`harmonic-completion-solver/research-note-harmonic-completion.tex`](https://github.com/johnzfitch/harmonic-completion-solver)).

The note proposes an analogy and has no theorem. Its numbered statements, Hypotheses 3.1, 3.2 and 5.1, are predictions
about trained models, and they are not proved here. This library proves the mathematical facts that the note uses in
Sections 1, 2, 3.2 and 5. Many of them are in the libraries for the other papers of the series, and the table refers to
these: [`ContextShadow`](../ContextShadow/README.md) (CS), [`ClassicalFoundations`](../ClassicalFoundations/README.md)
(CF), [`EichlerKernel`](../EichlerKernel/README.md) (EK), [`MeasureDeformation`](../MeasureDeformation/README.md) (MD).
`CORRESPONDENCE.md` prints the Lean statements next to the statements of the note.

## Statements

Only the equations (1) to (4), the three hypotheses and Table 1 have numbers in the PDF. A file name without a folder is in this
library.

| Paper | Lean | File |
|---|---|---|
| Section 1, equation (1), the layer | not formalized | |
| Section 1, equation (2), a harmonic Maass form is `f + g*` | `harmonicMaass_decomposes`, `harmonicMaass_isMock`, `shadow_holomorphic`, `xi_act` | `Decomposition.lean` |
| Section 1, `F̂` determines both parts | `parts_of_completion`, `completion_unique` | `Decomposition.lean` |
| Section 1, the box "The Analogy" | not formalized (interpretation) | |
| Section 2.1, equations (3) and (4), both are kernel-weighted sums | `kernelSum`, `eichlerSum`, `eichlerSum_eq_kernelSum` | `SharedForm.lean` |
| Section 2.1, the sum (4) discretizes the integral over the whole axis | `eichlerSum_discretizes`, `integrableOn_axis`, `eichlerSum_axis`; the error bound for cusp forms: `trapezoid_convergence` | `SharedForm.lean`; CS `Convergence.lean` |
| Section 2.1, the session period integral and the path of `g*` | `axisIntegral_eq_cocycle`, `eichler_axis`, `defect_S`; `session_period_integral` | CS `Mock.lean`; CF `Construction.lean` |
| Section 2.2, `ξ_k(F̂) = -g`, and `ξ_k f = 0` | `xi_completion`, `xi_eichler`, `xi_holo` | CS `Maass.lean` |
| Section 2.3, the symbol is strictly decreasing for `k > 0` | `symb_lt_symb`, `symb_strictAntiOn` | EK `Symbol.lean` |
| Section 2.3, for `k > 1` it is, up to a factor, the dilation spectral density of the lowest-weight vector | `lowest_weight_spectral_density`, `lowest_weight`, `lowest_rotation`, `weight_shift`, `hasDerivAt_slashR`, `bergDil_eq_slashR` | `LowestWeight.lean` |
| Section 2.3, the eigenvalues are simple | `sigma_strictAnti`, `eigenspace_line` | EK `Kernel.lean` |
| Section 2.4, `e^{iωz}` is an inner function | `rope_inner`, `rope_freq_pos` | MD `Threshold.lean` |
| Section 2.4, the inner-outer factorization | not formalized | |
| Section 2.5, the Eichler kernel is the Bergman kernel on the axis | `bergKer_inBergman`, `bergKer_reproduces`, `bergKer_unique`, `bergKer_axis` | `Bergman.lean` |
| Section 2.5, `L_k` is `Δ_k` on functions of `y` | `laplacian_of_im`; `restriction_identity` | CS `Recency.lean`; CF `CompletionTheorem.lean` |
| Section 2.5, the Wiener filter and its extension | `wiener_filter`; `extension_axis`, `extension_differentiableOn`, `extension_unique` | `Reconstruction.lean`; CF `Extension.lean` |
| Section 2.5, the defect is a parabolic cocycle and a coboundary | `defect_mul`, `defect_mem_module`, `defect_mem_bergman` | CF `Extension.lean`, `SlashAction.lean` |
| Section 2.5, the zero shadow | `shadow_eq_zero_of_cocycle_eq_defect`; `shadow_of_extension_eq_zero` | `Reconstruction.lean`; CF `Extension.lean` |
| Section 2.5, the prescribed shadow `g ∈ M_{2-k}`, and `M_{2-k} = 0` for `k > 2` | `modular_eq_zero_of_neg_weight`, `shadow_eq_zero_of_two_lt`; an example for `k = 3/2`: `exists_shadow_three_halves` | `ShadowWeight.lean` |
| Section 2.5, `Δ_k F̂ = 0` | `completion_harmonic`; for the filter: `wiener_completion` | CF `Extension.lean`; `Reconstruction.lean` |
| Section 2.5, for `f̂* ≠ 0` the completion is never a harmonic Maass form | `completion_isHarmonicMaass_iff_zero`; for the filter: `wiener_completion`; the reason, the defect: `completion_isHarmonicMaass_iff`; `completion_not_isHarmonicMaass` | `Reconstruction.lean`; CF `Extension.lean` |
| Section 2.5, the lifts of weight `3/2` | not formalized | |
| **Hypothesis 3.1** (Layer-wise harmonicity) | not proved; the condition is `LayerwiseHarmonicity` | `Experiment.lean` |
| Section 3.2, the maximum principle | `harmonic_norm_le`, `harmonic_segment`, `harmonic_norm_lt` | `MaximumPrinciple.lean` |
| Section 3.2, the end with the maximum is not a consequence | `either_end`; in positions: `disc_either_end` | `MaximumPrinciple.lean`, `Positions.lean` |
| **Hypothesis 3.2** (Attention sink) | not proved; the condition is `AttentionSink` | `Experiment.lean` |
| Section 3.3, the lineage | not formalized (interpretation) | |
| Section 4, what the note does not say | not formalized | |
| Section 5, step 3, `α² L_k = -∂_j² + κ ∂_j`, `κ = (1-k)α` | `recencyOp_position_oldest`; for the other orientation: `recencyOp_position`; the sign of `k - 1`: `ratio_lt_one_iff` | `Positions.lean` |
| Section 5, step 3, `Δ_disc^κ`, and the case `κ = 0` | `discOp`, `discOp_zero`, `discOp_consistent`, `discOp_eq_zero_iff`; the step: `stencil_step` | `Positions.lean`, `Experiment.lean` |
| Section 5, step 3, the fit of `κ` by least squares | `least_squares`, `fitLoss_eq` | `Fit.lean` |
| Section 5, "Falsification" | `increase_refutes`; a small norm at position 0 does not refute harmonicity: `harmonicity_not_sink`, at the fitted `κ`: `harmonicity_not_sink_fitted`; the average with the weights `1/2 ∓ κ/4`: `discOp_eq_zero_iff_avg`; the interior maximum: `interior_max_refutes`, `disc_max_principle`, `disc_max_principle_iff`, `interior_max_bound`, `interior_max_refutes_convergence` | `Experiment.lean`, `Fit.lean`, `Positions.lean` |
| Section 5.1, steps 1, 2 and 4 | not formalized | |
| Section 5.2, the result for GPT-2 small | not formalized (measurement) | |
| Section 5.3 with **Hypothesis 5.1** (Harmonicity in trend) | not formalized (a prediction about trained models) | |

## Where the formal statement differs from the paper

- **Equation (2).** The note says when the decomposition holds in the words "when that integral converges".
  `harmonicMaass_decomposes` has the condition `‖ξ_k F(τ)‖ ≤ C (Im τ)^{-r}` for `Im τ ≥ 1`, with `k + r > 1`, which is
  the condition under which the integral `g*` is defined in `ContextShadow`. The statement also gives the transformation
  law of `g`: weight `2 - k` and the conjugate multiplier. If `g` is bounded at the cusps and `k > 1`, or if `g` tends
  to zero at the cusps, the condition holds and `f` is a mock modular form with the shadow `g` (`harmonicMaass_isMock`).
  Functions on `ℍ` are functions on `ℂ` of which only the values with `Im τ > 0` are used.
- **Section 2.1.** "Discretizes" is stated as a limit: with the nodes `i y_j` on the axis, the steps of the trapezoidal
  rule and the values `g_j = conj(g(i y_j))`, the sum (4) converges to the integral over `(0, ∞)`. Here `g` is a form of
  `M_{2-k}` and `k > 1`, or a cusp form and `k` is any real number. In (4) the `g_j` can be vectors; in the limit they
  are complex numbers, one coordinate at a time. The normalized learned kernel of (3) is any function of `ℓ` and `j`.
- **Section 2.3, the discrete series.** The representation is not defined in Lean as a representation of the group. The
  statements are about its standard model: `A²_k(ℍ)`, the holomorphic functions with `∫ |F|² (Im τ)^{k-2} dx dy < ∞`, on
  which a matrix `(a, b; c, d)` acts by `(cτ+d)^{-k} F((aτ+b)/(cτ+d))`. The action is isometric (`InBergman.slashR` in
  `ClassicalFoundations`). "Lowest-weight vector" means: `v = (τ+i)^{-k}` has the weight `k` under the rotations, the
  operator that lowers the weight by `2` annihilates `v`, and `v` is up to a factor the only holomorphic function that
  it annihilates. The condition is `k > 1`; for `k ≤ 1` the function `v` is not in the space.
- **Section 2.3, "up to a constant factor".** For `v = (τ+i)^{-k}` the density is `C σ̂(ξ)/2π` with
  `C = 4π 2^{-k}/(k-1)`, and for the unit vector `v/‖v‖` it is `2^k σ̂(ξ)/2π`. The spectral measure is stated as the
  finite measure `μ` with `⟨v, π_u v⟩ = ∫ e^{iuξ} dμ(ξ)`, and the theorem says that there is exactly one. The generator
  of the dilations is not used.
- **Section 2.5, the Bergman kernel** is defined by its formula `((k-1)/4π) ((z - w̄)/2i)^{-k}`. That this is the
  Bergman kernel is the content of three theorems: it lies in the space, it reproduces the values, and it is the only
  function that does.
- **Section 2.5, the Wiener filter.** The filter for the data `F_i` at the points `y_i` is
  `f*(t) = ∑ α_j (t+y_j)^{-k}` with `α = (K+λ)^{-1} F`. The theorems about the extension hold for every coefficient
  vector `α`. The values are complex numbers; a signal in `ℂ^d` is treated one coordinate at a time.
- **Section 2.5, "the zero shadow".** The class of the reconstruction in Eichler cohomology is zero, because its cocycle
  is a coboundary. That a class determines a shadow is a theorem of Knopp, of Knopp and Mawi and of Neururer, which is
  not in Mathlib. Two weaker statements are proved. No cusp form other than zero has the cocycle of the reconstruction
  up to a coboundary (`shadow_of_extension_eq_zero`). No form of `M_{2-k}` other than zero has exactly this cocycle
  (`shadow_eq_zero_of_cocycle_eq_defect`).
- **Section 2.5, the completion.** `g` is a cusp form or `k > 1`, so that `g*` exists; the note assumes `k > 1`. The
  theorems do not assume `k ≤ 2`: for `k > 2` they hold with `g = 0`. `Γ` is a subgroup of finite index of `SL(2, ℤ)`,
  and the multiplier has modulus one. The growth condition of a harmonic Maass form is at most linear exponential growth
  at each cusp, uniformly in `Re τ` (`IsHarmonicMaass` in `ContextShadow`).
- **Hypotheses 3.1 and 3.2** are definitions, conditions on a table `x l j` of vectors, `l` the layer and `j` the
  position. In 3.1 the operator is `Δ_disc^κ`, as in the experiment, the norm is the Euclidean norm over the interior
  positions, and "decreases monotonically" is strict. The condition is the first sentence of the hypothesis; the second
  sentence, the convergence, is a separate part of `harmonicity_not_sink`. In 3.2 "a majority" is more than half.
- **Section 3.2** is proved for functions with values in a normed space, since the note applies it to the vectors `x_j`,
  and for every real `k`. The reference to Evans is not used. The solutions of `L_k u = 0` are `A + W(y) B` with an
  explicit increasing function `W`, so `u(y)` lies on the segment between the two end values.
- **Section 5, step 3.** `recencyOp k u' y` has the derivative `u'` as its argument, as in the library
  `RecencyOperator`. `u` is differentiable near the point, and `u'` is differentiable at the point. The value
  `κ = (1-k)α` is written `-((k-1)α)`. The fit is stated for one table `x l j`. The note fits `κ` on held-out prompts
  and uses it on others. In `harmonicity_not_sink_fitted` the fit and the test use the same table.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

- **Section 5, "Falsification", was false in the second alternative.** The note said that the harmonicity prediction
  fails "if activation norms at position 0 are not maximal". Harmonicity does not say this, and Section 3.2 of the note
  itself calls it "a prediction, not a consequence". For every `|κ| < 2` and every context with at least three positions
  there are activations for which `‖Δ_disc^κ x‖` strictly decreases to zero with the layer and which converge to a
  solution of `Δ_disc^κ x = 0`, while the norm at position 0 is the smallest of all at every layer
  (`harmonicity_not_sink`). The activations can be chosen so that `κ` is also the value that the least-squares fit gives
  (`harmonicity_not_sink_fitted`). Conversely the norm at position 0 can be the largest at every layer while
  `‖Δ_disc^κ x‖` increases (`sink_not_harmonicity`). So norms at position 0 that are not maximal do not refute
  Hypothesis 3.1. They refute Hypothesis 3.2, if they occur in at least half of the layers. What the norms by position
  do refute is `Δ_disc^κ x = 0`: for `|κ| ≤ 2` this equation is impossible if the norm at an interior position is larger
  than at both ends (`interior_max_refutes`). If this excess stays above a fixed positive number at infinitely many
  layers, `‖Δ_disc^κ x‖` does not tend to zero (`interior_max_refutes_convergence`). For `|κ| > 2` the discrete maximum
  principle is false in every context with at least three positions (`disc_max_principle_iff`), so a fitted `κ` should
  be compared with this bound. The note now says that an increase of `‖Δ_disc^κ x‖` refutes harmonicity, that the norms
  at position 0 test Hypothesis 3.2 only, with a solution that is smallest there, and that for `|κ| ≤ 2` an interior
  maximum excludes `Δ_disc^κ x = 0`.
- **Section 2.5, a condition that is never met.** The note said of the completion: "it is a harmonic Maass form when its
  residual modularity defect vanishes". This is true (`completion_isHarmonicMaass_iff`), but the defect vanishes only if
  `f̂* = 0` and `g = 0` (`completion_isHarmonicMaass_iff_zero`). For the Wiener filter of data that are not all zero the
  completion is never a harmonic Maass form, whatever `g` is (`wiener_completion`). That `f̂* = 0` is necessary is said
  in part (iv) of Theorem 3.5 of *Classical Foundations*, which the note cites: "the completion is harmonic and is never
  a harmonic Maass form". The note left this clause out. The reason is that `f̂*(τ+m)` tends to zero for `m → ∞`, so
  `f̂*` is not periodic, and the Eichler integral does not change this. The note now says that for `f̂* ≠ 0` the
  completion is never a harmonic Maass form, and that such a form with the shadow `g` has another holomorphic part.
- **Section 2.5, "the shadow `g ∈ M_{2-k}` is prescribed", needs `k ≤ 2`.** The section assumed only `k > 1`. For
  `k > 2` the weight `2 - k` is negative, and `M_{2-k}` is zero for every multiplier of modulus one and every subgroup
  of finite index (`modular_eq_zero_of_neg_weight`). Then `g = 0`, and the completion is the reconstruction itself
  (`shadow_eq_zero_of_two_lt`). The case `k = 3/2`, which the note uses, is not affected: `η(Nτ)`, with its multiplier,
  is a cusp form of weight `1/2` for `Γ₀(N)` that vanishes nowhere (`exists_shadow_three_halves`). The note now has the
  condition and its reason.
- **Section 5, step 3, the orientation of the positions.** The note had `y = e^{-αj}` and `κ = (k-1)α`. This puts
  position 0 at `y = 1`, which is the newest end in the series, where `y_j = e^{-α(t_N - t_j)}`. *Measure Deformation*
  puts position 0, the attention sink, at the oldest end. With positions counted from the oldest unit the sign changes,
  `κ = -(k-1)α` (`recencyOp_position_oldest`). The formula was correct for the substitution that the note wrote. But if
  `α > 0`, a solution whose differences decrease away from position 0 has `k < 1` by this formula and `k > 1` by the
  other one (`ratio_lt_one_iff`), and the weight read off from the fitted `κ` is `2 - k` instead of `k`. The note now
  has `y = e^{-α(n-j)}`, with the last position `n` as the newest, and `κ = (1-k)α`.
- **Section 2.3 needs `k > 0`.** The symbol was called strictly decreasing without a condition on `k`. At `k = -1/2` it
  is negative and strictly increasing in `|ξ|` (`symbol_neg_weight` in `Substrate/Plancherel.lean`). The clause on the
  discrete series needs `k > 1`, and the symbol is the density up to a constant factor. The note now says all three.

A remark on step 3, which is not an error: with `κ = (1-k)α` the discrete operator does not vanish on the solution
`A + B e^{-(k-1)αj}` of `L_k u = 0`. The step for which it does is `κ = -2tanh((k-1)α/2)`, and with `κ = (1-k)α` there
is a nonzero residual for every `B ≠ 0`, `k ≠ 1` (`stencil_step`, which is written for the other orientation, with `-α`
for `α`). For a small `α` it is small, since the discrete operator approximates `α² L_k` (`discOp_consistent`).

## Not formalized

- **Hypotheses 3.1 and 3.2** as statements about trained models. They have to be measured. Only the conditions are
  defined, and no theorem of the library assumes one of them.
- Equation (1), the box "The Analogy", the sentences on transformers in Sections 2.2 to 2.4, Section 3.3 and Section 4:
  the description of an architecture, readings and disclaimers.
- **The inner-outer factorization of `H²(ℍ)`** in Section 2.4. Mathlib has no Hardy spaces of the half-plane and no
  theorem of Beurling.
- **The cited theorems of Section 2.5**: spectral Eichler cohomology (Neururer), the lifts of weight `2 - r` (Bruggeman,
  Choie and Diamantis) and the cusp forms of weight `1/2` (Bringmann and Ono). Nothing in the library depends on them.
  For the weight `1/2` Remark 3.7 of *Classical Foundations* rests on Bruinier and Funke (their Theorem 3.7 and
  Corollary 3.8) and names Bringmann and Ono in a parenthesis and says that their Theorem 1.1 is for weights above 2.
  So the two papers agree. One source was compared, the arXiv version 1404.6718v1 of Bruggeman, Choie and Diamantis. Its
  Theorem 5.3 is the statement that the note quotes, for a real weight and a unitary multiplier system, and its
  Section 5.3 names Bringmann and Ono for "cusp forms for `Γ₀(N)` weight `1/2`" and Bruinier and Funke, Corollary 3.8,
  for the existence of harmonic lifts. Theorem 1.1 of the paper of Bringmann and Ono is for the weights `k > 2` and
  does not cover the weight `1/2`.
- The protocol of Section 5 apart from step 3 and the conditions of the two hypotheses: the extraction of the
  activations, the fit of the kernel decay, the choice of the model and the cost.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on `propext`, `Classical.choice`
and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no `sorry`, and no check is delegated to compiled code.
