# Rotation Maps and Copying in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Rotation maps and copying:
what 2-simplicial attention learns in a small language model*
([`rotations-not-orientation/rotations-not-orientation.tex`](https://github.com/johnzfitch/rotations-not-orientation)).

All numbered statements of the paper are in Section 3, "What the forms can express", and all are
proved: Theorems 3.1, 3.2 and 3.4 and Propositions 3.3, 3.5 and 3.6. The paragraph on integer
positions is proved too, with both of its examples. The experiments and
measurements are not formalized. `CORRESPONDENCE.md` prints the Lean statements next to the paper's
statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| Section 2, the forms, cyclic, alternating, symmetric | `det3`, `phi`, `had`, `detForm`, `phiForm`, `hadForm`, `detForm_cyclic`, `phiForm_cyclic`, `trace_cyclic`, `det3_alternating`, `phi_alternating`, `had_symm` | `Forms.lean` |
| Section 2, `φ(x, y, z) = ⟨x × y, z⟩` for the octonion cross product | `phi_eq_cross7`, `octMul_norm` | `Forms.lean` |
| **Theorem 3.1**, invariant trilinear forms | `invariant_so3`, `invariant_g2` | `Invariant.lean` |
| **Theorem 3.1**, alternating, no symmetric or mixed invariant | `invariant_so3_alternating`, `invariant_g2_alternating` | `Invariant.lean` |
| After Theorem 3.1, the invariants have dimension `m` | `coeff_det3_unique`, `coeff_phi_unique` | `Invariant.lean` |
| After Theorem 3.1, multiplicity `m` in `Λ³V` and `0` in `Sym³V` and the mixed part | `alt_sup_sym_sup_mixed`, `multiplicity_so3`, `multiplicity_g2` | `Multiplicity.lean` |
| **Theorem 3.2**, relative position maps | `relative_iff_stab`, `OnePar.exists_generator`, `stab_iff_stabLie`, `relative_iff_stabLie`, `relative_iff_generator` | `Relative.lean` |
| **Proposition 3.3**, first sentence | `bounded_iff` | `Semisimple.lean` |
| **Proposition 3.3**, chunks are preserved; chunk swaps; one map on all slots | `relative_preservesChunks`, `swap_mem_stab`, `swap_not_relative`, `bounded_relative` | `Bounded.lean` |
| **Proposition 3.3(a)**, with the blind axis and the example `diag(2, 1, 1)` | `det_bounded_iff`, `det_blind_axis`, `bounded_not_orthogonal` | `BoundedDet.lean` |
| **Proposition 3.3(b)**, with the seventh axis; the torus is maximal | `phi_bounded_iff`, `phi_blind_axis`, `torus7_centralizer` | `BoundedG2.lean`, `TorusG2.lean`, with `FrameG2.lean` |
| **Proposition 3.3(c)** | `had_relative_iff`, `had_relative_score`, `had_bounded` | `Hadamard.lean` |
| **Proposition 3.3**, RoPE | `rope_not_relative`, `rope_not_relative_det`, `rope_not_relative_phi`, `rope_not_relative_had` | `Hadamard.lean` |
| **Theorem 3.4**, weights, phase and criterion for one term | `weight_sum_zero`, `weight_phase`, `phase_singleOffset_iff`, `term_singleOffset_iff` | `Weights.lean`, `Offsets.lean` |
| **Theorem 3.4**, the whole score | `generic_of_weights`, `singleOffset_iff_weights` | `Weights.lean` |
| **Theorem 3.4(a)** | `det_score_singleOffset` | `Separable.lean` |
| **Theorem 3.4(b)**, `φ = e⁰ ∧ ω + Re Ω` | `phi_split` | `Splitting.lean` |
| **Theorem 3.4(b)**, the terms that escape | `e0omega_singleOffset`, `reOmega_phase`, `reOmega_term_iff`, `phi_score_iff_reOmega` | `Separable.lean` |
| **Theorem 3.4(b)**, generic inputs; a zero rate | `phi_score_generic`, `phi_score_singleOffset_iff`, `phi_score_dichotomy` | `Separable.lean` |
| After Theorem 3.4, Hadamard with decays; the trace form with slot-dependent rotations | `had_decay_generic`, `trace_relative`, `trace_generic` | `Clocks.lean`, `Trace.lean` |
| After Theorem 3.4, the weights of the two forms | `det_not_hasEscapingTerm`, `phi_hasEscapingTerm_iff` | `Separable.lean` |
| After Theorem 3.4, the residuals on a grid | not formalized (measurements) | |
| Integer positions, any stabilizer element | `relativeInt_iff_stab` | `Relative.lean` |
| Integer positions, `λ_k ≡ 0 (mod 2π)`, for a phase, a term and the whole score | `phase_singleOffset_int_iff`, `term_singleOffset_int_iff`, `generic_of_weights_int`, `singleOffset_int_iff_weights` | `Offsets.lean`, `Weights.lean` |
| Integer positions, the 3-form; the rates of the language model | `phi_score_generic_int`, `phi_score_singleOffset_int_iff`, `ladder_spec`, `ladder_generic` | `Clocks.lean` |
| Integer positions, the cyclic permutation (for `d ≥ 3`) | `cyc_relative`, `cyc_norm`, `cyc_generic`, `cyc_singleOffset_iff` | `Clocks.lean` |
| Integer positions, `A^n, (-1)^n A^n, (-1)^n A^n` (angle not a multiple of `π`) | `clock_relative`, `clock_generic`, `clock_singleOffset_iff` | `Clocks.lean` |
| **Proposition 3.5**, the identity, width `6d` for `φ`, the converse | `det_eq_had`, `phi_eq_had`, `had_eq_det` | `Containment.lean` |
| **Proposition 3.5**, `det₃` has rank `5` over `ℝ`; widths `105` and `63` | `det3_rank`, `chunkSum_eq_had`, `had105_contains_det63` | `Containment.lean` |
| After Proposition 3.5, the operation counts `2.145`M and `2.146`M | `queryCost_values`, `queryCost_rounded` | `Cost.lean` |
| A correction to Theorem 5.1 of Roy et al., for `M ≥ 5` | `royTable_scores`, `royTable_answers_match`, `royTable_not_computes` | `Match3.lean` |
| The same, the false-positive rates | not formalized (measurements) | |
| **Proposition 3.6**, separation and the task, `M ≥ 4` | `match3_separates`, `computes_of_gaps`, `match3_two_determinants` | `Match3.lean` |
| **Proposition 3.6**, the margin for `M ≥ 5` and for `M = 4` | `match3_margin`, `match3_nearest`, `match3_margin_four`, `match3_margin_four_ge` | `Match3.lean` |
| **Proposition 3.6**, `d = 7` | `match3_width_seven`, `match3_two_determinants_seven` | `Match3.lean` |
| After Proposition 3.6, one chunk of `φ` | `phiTable_scores`, `match3_phi` | `Match3.lean` |
| Sections 4 to 10 | not formalized (experiments) | |

## Where the formal statement differs from the paper

- **Chunks.** Each `V_c` is `ℝ³` or `ℝ⁷` itself, and the head space is `Fin m → Fin n → ℝ`.
- **`G₂`** is defined as the stabilizer of `φ` in `GL(7)`. The paper cites Bryant for this description.
  That it is the compact group of dimension 14 is not used and not proved.
- **Theorem 3.1.** The proof uses two elements of the group on each chunk, a cyclic shift and a
  quarter turn, in place of Schur's lemma. "Mixed" means that the symmetric part and the alternating
  part vanish.
- **After Theorem 3.1.** The paper reports two computer calculations, nullspace ranks modulo `2³¹ - 1`
  and a character computation in LiE. The calculations are not repeated. What they confirm is
  proved: the spaces of the invariant alternating, symmetric and mixed forms have the dimensions
  `m`, `0` and `0`, for `SO(3)^m` and for `G₂^m`. The forms are functions of three vectors, so
  `Λ³V` stands for the alternating trilinear forms, which are the elements of its dual.
- **Theorem 3.2.** A position map is a continuous homomorphism from `ℝ` to the invertible linear maps.
  That it has a generator is proved. "Lie algebra of `Stab(T)`" is the set of `(X, Y, Z)` with
  `T(Xu, v, w) + T(u, Yv, w) + T(u, v, Zw) = 0`, and `stab_iff_stabLie` shows that these are the
  generators of the groups in `Stab(T)`.
- **Proposition 3.3, chunk swaps.** The paper says that the chunk swaps lie outside the identity
  component of the stabilizer. What is proved is that no map `A_t` of a relative continuous
  one-parameter group is a chunk swap, or any other permutation of the chunks except the identity.
- **Proposition 3.3, first sentence.** The spectrum is the set of complex roots of the characteristic
  polynomial.
- **Proposition 3.3(a), (b)** are proved as equivalences: the maps listed are exactly the bounded
  relative ones. In (b) the torus is explicit. It rotates the planes `(e₁, e₃)`, `(e₂, e₆)`, `(e₄, e₅)`
  by angles with sum zero (`torus7`), and a bounded relative map is a conjugate of a group in it by
  an element of `G₂` on every chunk. The torus is its own centralizer in `G₂`, so it is maximal. The
  proof finds the conjugating element from eigenvectors, and does not use the theorem on maximal tori.
- **Proposition 3.3(c)** is proved without Kruskal's theorem, from the equation for the generators.
- **Proposition 3.3, RoPE.** The rate of the pair that crosses a chunk boundary must not be zero, and
  there must be at least two chunks. For Hadamard any pair with a nonzero rate is enough. The maps of
  the two key slots are arbitrary.
- **Theorem 3.4.** No regularity is assumed of `f₁`, `f₂`, `f₃`. Instead of a torus that contains
  `e^{tX}`, only the invariance of `T` under all `e^{tX}` is assumed. The scores are real, and `T` is
  extended to `ℂ ⊗ V` for the weights. "For generic inputs" means off the zero set of a nonzero
  trilinear form of the inputs (`ForGenericInputs`), and that contains an open dense set
  (`ForGenericInputs.exists_open_dense`). The form is the triple difference of the score at one point,
  so the linear independence of the phases is not needed.
- **Theorem 3.4(b)** is stated for several chunks and for every bounded relative map. The score of
  generic inputs escapes as soon as one chunk has three nonzero rates. All scores are sums of
  single-offset functions if and only if every chunk has a zero rate.
- **After Theorem 3.4.** For the trace form the condition is that the three rates `g`, `h`, `k` are
  pairwise different on some chunk. For Hadamard it is that, on some coordinate, the rates of
  the two keys and their sum are not zero. The paper reports measurements for particular rates.
- **Integer positions.** For the two examples the converse is proved as well: the scores of all inputs are
  sums of single-offset functions if `d ≤ 2` in the first example, and in the second if the angle is a
  multiple of `π` on every chunk. The
  paper names a term with no weight `≡ 0 (mod 2π)`, and the Lean proofs evaluate the triple difference at
  explicit inputs. The criterion `λ_k ≡ 0 (mod 2π)` is proved for
  one phase when the weights sum to a multiple of `2π`, and for the terms and the score of a continuous
  group `e^{tX}`. That no weight of the language model is a nonzero multiple of `2π` is proved for the
  rates of the arm `phi_torus`, which the paper prints.
- **Proposition 3.5.** The rank of `det₃` over `ℝ` is proved, where the paper cites it: five terms are
  enough and four are not.
- **After Proposition 3.5.** The counts are polynomials in the window sizes and the width, written down
  from the description in the paper: `9` operations for the cross product on each chunk, one for each product in
  the Hadamard form, and one multiplication and one addition per coordinate in a dot product or a
  weighted sum.
- **Proposition 3.6.** The paper takes the regular vectors from Roy et al. and does not print them. Here
  they are those of the script `code/experiment_sources/theory/det6_construction.py` in the paper's
  folder. The signs matter for the claim that a regular first key with the blank second key scores `0`:
  it holds for these vectors (`detTable_token_blank`), and not if the second chunks of both keys change
  sign (`other_signs`). The margin is the least element of the set of all gaps between a match and the
  blank pair, and between the blank pair and any other entry (`HasMargin`). For `M = 4` its exact value is
  proved, `B - c max(|κ₁|, |κ₂|)`, where the paper gives the lower bound `B - c|κ|`. The paper cites Sanford et
  al. for the value and temperature step. Here it is written out: tokens have the value `1`, the blank has the value `0`, the
  output is the softmax average of the products, and for a large inverse temperature it is within `ε` of
  the answer, for sequences of any length (`ComputesMatch3`). All positions are visible to the head.
- **The correction to Theorem 5.1 of Roy et al.** The vectors of the printed proof are those of the
  script `code/experiment_sources/theory/match3_constructions.py`. With the two determinants alone every
  pair with a blank scores `0`, so any pair of tokens with a positive score makes the head answer
  "match". For `M ≥ 5` this happens for the tokens `0, 1` at the second position, which has no match.

## What the formalization found in the paper

The paper was corrected on 24 December 2026; the points below describe the text before that.

No numbered statement was wrong. Three remarks:

- **Integer positions, the determinant example lacked a condition.** The paper said that `A^n` on the
  queries with `(-1)^n A^n` on both keys, `A` a chunk rotation, escapes the single-offset limit. If the
  angle of `A` is a multiple of `π` on every chunk it does not: all scores are then sums of single-offset
  functions. This is the only exception (`clock_singleOffset_iff`). The paper now asks for an angle that is
  not a multiple of `π` on some chunk, and names a term that escapes.
- **Integer positions, the cyclic permutation needs `d ≥ 3`.** The paper did not state this. For `d ≤ 2`
  every score is a sum of single-offset functions (`cyc_singleOffset_iff`). The paper's check is at `d = 6`.
  The paper now states the example for a cyclic permutation of all `d` coordinates, `d ≥ 3` and generic
  inputs, and names a term that escapes.
- **Proposition 3.6, the margin at `M = 4`.** The construction said that the margin is `B - c|κ|`. The exact
  value is `B - c max(|κ₁|, |κ₂|)` (`match3_margin_four`). The two agree when `κ` lies on a coordinate axis.
  Otherwise the margin is larger, so the proposition was not affected. The paper now says that the margin is
  at least `B - c|κ|` (`match3_margin_four_ge`).

## Not formalized

- The experiments, statistics and costs of Sections 4 to 10, and the numerical checks in Section 3. Of
  the nullspace ranks and the LiE computation after Theorem 3.1 only the result is proved
  (`multiplicity_so3`, `multiplicity_g2`), not that the programs return it.
- The rates at which the head built from the proof of Roy et al. answers wrongly.
- The general theorems the paper cites: Weyl's and Schwarz's first fundamental theorems, Bryant's theorem
  on `φ`, and Kruskal's uniqueness theorem. The proofs here do not use them.

## Files

| File | Content |
|---|---|
| `Forms.lean` | the forms, the cross product on `ℝ⁷`, the octonion product, `G₂` |
| `Multiplicity.lean` | the dimensions of the spaces of invariant forms |
| `Containment.lean`, `Cost.lean` | Proposition 3.5, the operation counts |
| `Relative.lean` | Theorem 3.2, relativity at integer positions |
| `Invariant.lean` | Theorem 3.1 |
| `Semisimple.lean` | Proposition 3.3, first sentence; weight vectors |
| `Bounded.lean`, `BoundedDet.lean` | Proposition 3.3, chunks and part (a) |
| `Hadamard.lean` | Proposition 3.3(c) and RoPE |
| `Splitting.lean`, `TorusG2.lean`, `FrameG2.lean`, `BoundedG2.lean` | the splitting of `φ`, the torus, Proposition 3.3(b) |
| `Offsets.lean`, `Weights.lean`, `Separable.lean` | Theorem 3.4 |
| `Clocks.lean` | integer positions, Hadamard decays |
| `Trace.lean` | the trace form with slot-dependent rotations |
| `Match3.lean` | Proposition 3.6, the correction to Theorem 5.1 of Roy et al. |

Every main theorem depends only on the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`.
