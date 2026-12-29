# The Wobble Bound for Mayer Partitions in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Wobble Bound
for Mayer Partitions* ([`mayer-wobble/mayer-wobble.tex`](https://github.com/johnzfitch/mayer-wobble)).

All numbered results of the paper are proved, and so are the numbers and the limit in Remark 8.1 and
what Section 8 says about the QR factorization. `CORRESPONDENCE.md` prints the Lean statements next to
the paper's statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| eq. (2), the Mayer matrix as a reduction of the data | `mayer_eq_reduction` | `Basic.lean` |
| Lemma 2.1, determinant identity | `det_eq_two_signedArea` | `Basic.lean` |
| Lemma 3.1, Corollary 3.2, centroid bound and its equality case | `norm_centroid_le_one`, `norm_centroid_eq_one_iff` | `Basic.lean` |
| Remark 3.1, the centroids of Mayer's groups are inside the open disk | `norm_centroid_mayer_lt_one` | `Limit.lean` |
| Theorem 4.1, maximum-area triangle in the disk, with uniqueness up to rotation | `abs_signedArea_le`, `abs_signedArea_eq_iff`, `equilateral_iff_rotation` | `Basic.lean` |
| Corollary 4.2, the wobble bound and its equality case | `wobble_bound`, `wobble_bound_eq_iff` | `Basic.lean` |
| Theorem 5.1, Gram matrix, singular values, condition number | `gram_optimal`, `sv_optimal`, `condNumber_optimal`, `abs_det_optimal` | `Spectral.lean` |
| Remark 5.1, `√2` is the least condition number, and when it is reached | `sqrt_two_le_condNumber`, `condNumber_eq_sqrt_two_iff` | `Spectral.lean` |
| Remark 6.1, the wobble ratio | `wobbleRatio_mem`, `wobbleRatio_eq_one_iff`, `wobbleRatio_table` | `Basic.lean`, `Data.lean` |
| Proposition 6.1, Mayer's partition is strictly inside the bound | `mayer_open_neighborhood` | `Data.lean` |
| Proposition 6.2, optimal partitions consist of arcs | `arcs_of_maximizer` | `Arcs.lean`, with the combinatorics in `Cyclic.lean` |
| Corollary 6.3, Mayer's partition is the only optimal one | `mayer_optimal_table` (tabulated values), `mayer_optimal_circle` (points on the circle) | `Data.lean` |
| Section 8, `A = QR`: existence, uniqueness up to signs | `exists_isQR`, `IsQR.unique` | `QR.lean` |
| Section 8, `κ(R) = κ(A)`; the least-squares solution is `R x = Qᵀ b` | `IsQR.condN_eq`; `IsQR.isLeastSquares_iff` | `QR.lean` |
| Section 8, Mayer's operator: orthogonal rows, which do not span `col(A)`; another solution than least squares | `reduction_mul_transpose`, `mayer_rows_not_span`; `mayer_solution_ne_leastSquares` | `QR.lean` |
| Remark 8.1, `κ(M) ≈ 2.90`, the gap `1.49`, `κ(A) ≈ 2.08` | `condNumber_mayer_table`, `condNumber_mayer_circle`; `condNumber_gap`; `condN_observation_table`, `condN_observation_circle` | `Condition.lean` |
| Remark 8.1, the gap is positive for `ρ < 1` and tends to `0` | `sqrt_two_lt_condNumber_iff`; `tendsto_condNumber`, `tendsto_condNumber_of_ratio` | `Limit.lean` |
| Remark 8.1, `κ ≤ √(128/27) / ρ`; the value `4.03` | `condNumber_le_div_ratio`; `bound_table` | `Spectral.lean`; `Condition.lean` |

## Where the formal statement differs from the paper

- **Theorem 4.1** is proved by writing the gap `3√3/4 - area` as a sum of squares, where the
  paper argues from the existence of a maximizer. The statement is the same.
- **Corollary 6.3** says that any partition into three groups of nine has a smaller
  determinant unless it groups the observations the same way as Mayer's (`SamePartition`).
  The number of partitions, 37,978,905,250, and the count of 117 candidates are not
  formalized. The proof runs over all pairs of disjoint arcs, so it does not need the count.
- **Condition numbers.** The bounds for `κ(M)` of an arbitrary partition or of three arbitrary points
  assume a nonzero determinant. The paper's `κ` is infinite otherwise, and division by zero gives zero
  in Lean. The limit, the equation `κ(R) = κ(A)` and the numbers of Remark 8.1 need no such assumption.
- **Section 8, QR.** The factorization is a pair `Q`, `R` with `A = QR`, `QᵀQ = 1` and `R` upper triangular
  (`IsQR`), for matrices with three columns. "Unique (up to signs)" says
  that two factorizations differ by a sign on each column of `Q` and on the same row of `R`. The two
  sentences with "not in general" are proved for the 27 tabulated rows and Mayer's partition: there is a
  right-hand side `b` for which the only solution of `P A x = P b` is not the least-squares solution.
- **Remark 8.1, numbers.** The values are bounds that round to the paper's digits, for the table and for the
  points on the circle: `2.9009 < κ(M) < 2.9011` and `2.0792 < κ(A) < 2.0793` for the table. The squares of
  the singular values are the roots of a cubic with rational coefficients, which is evaluated at rational
  points; for the circle the change of the matrix is estimated.
- **Remark 8.1, limit.** The paper lets the centroids approach the optimal triangle. The proof shows that
  `ρ → 1` is enough.

## What the formalization found in the paper

The paper was corrected on 24 December 2026; the points below describe the text before that.

**One step in the proof of Corollary 6.3 had a gap. The corollary is
true, and it is proved here.** The proof found the maximum for the points on the circle and
passed to the tabulated values by an error estimate: rounding changes no determinant by
more than 4·10⁻⁴, and the runner-up is 1.3682 against 1.4043. But 1.3682 is the runner-up
among the 117 partitions made of arcs, not among all partitions. Exchanging one pair of
points in Mayer's own partition gives 1.3956, which is not in the list. So the margin that
the last step needed was not established by the argument given.

The repair is short. The 27 tabulated points are themselves in strictly convex position:
all 2,925 triples have the same orientation, which is a check on integers. So the argument
of Proposition 6.2 applies to the tabulated values directly, with no error estimate. That is
how `mayer_optimal_table` is proved, and the paper now gives this argument.

**Coincident points in Proposition 6.2.** The proposition allows them, "being ordered
suitably". The proof did not say what the suitable order is, and one order has to serve
all three pairs of groups at once. The formal proof supplies one
(`no_alternation_of_angles`): the points at one place `v` of the circle are ordered by the inner
product of `v` with `S₂ - S₃` for group 1, `S₃ - S₁` for group 2 and `S₁ - S₂` for group 3, where
`S_k` are the group sums, numbered so that the determinant is positive. The proof in the
paper now gives this order and the reason why it works.

**A rounding.** The paper gave `ρ ≈ 0.541` "from the group sums". From the tabulated
values `ρ = 0.54050`, just under the midpoint, which rounds to 0.540. For the points on
the circle it is 0.5405006, which rounds to 0.541. `wobbleRatio_table` proves
`0.5404 < ρ < 0.5405` for the table. The paper now gives four digits, `0.5405`, which is
right for both.

## Not formalized

- The number of partitions, `27!/(9!³ 3!)`, and the count of 117 candidates in Section 6 (see above).
- The history (Remark 8.2) and the analogies of Section 7. Remark 2.1 explains the factor 2 of Lemma 2.1.

## The table

The 27 sines and cosines in `Data.lean` are typed in as integers. The paper
does not print the table, so they come from the script
[`mayer-wobble/code/mayer_1750_table.py`](https://github.com/johnzfitch/mayer-wobble), which takes them from the
paper's source, Marek and Tuček. `group_sums` proves that they add up to the three group
sums the paper prints.
