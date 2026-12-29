# How Many Points Can a Rotation Separate? in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *How many points can a
rotation separate?*
([`rotation-separation/paper/rotation-separation.tex`](https://github.com/johnzfitch/rotation-separation)).

All numbered results are proved for `H₃(ℂ)`, `H₃(ℍ)` and `H₃(𝕆)`, except two remarks. The facts (F1)
to (F3) on the automorphism groups, which the paper cites, are proved as far as the results need them.
No statement of the paper had to be corrected.
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

The numbers are those of the PDF. In Lean, `B m φ` is the bound `B_{m+1}` at `φ = φ_L`, and
`K.d` is `d`, `K.n` is `n = 3d + 2`.

## Statements

| Paper | Lean | File |
|---|---|---|
| Definition 1.1, Gram matrix, defect, `Λ_k(L)` | `gramJ`, `lamJ`, `defectJ`, `LamJ`; over the identity component `G`: `LamJ_identityComponent`; over the unitary matrices for `ℂ`, `ℍ`: `LamU`, `LamU_eq` | `Rotation.lean`, `Main.lean`, `Automorphism.lean`, `IdentityComponent.lean`, `Unitary.lean` |
| Equation (1), conjugation | `gramJ_conj`, `defectJ_conj` | `Rotation.lean`, `Automorphism.lean` |
| Lemma 1.2 and equation (2), reference rotation | `isRot_refRot`, `refRot_fixed`, `refRot_turn_one`, `refRot_turn_two`, `trace_refRot`, `defectJ_refRot`, `strictMonoOn_Dref` | `Reference.lean`, `Weights.lean` |
| Theorem 1.3, Chebyshev bound | `chebyshev_bound`, `chebyshev_bound'`, `lamJ_le_B`; closed forms `B_one`, `B_two`, `B_three` | `Main.lean`, `HalfAngle.lean` |
| Theorem 1.4, three points | `three_points`, `three_points_min_iff`, `least_defect_three` | `Main.lean`, with the proof in `ThreePoints.lean` |
| Theorem 1.5, small defect | `small_defect` | `Main.lean` |
| Remark 1.6, where the question comes from | not formalized | |
| Definition 2.1, spectral measure | `massV`, `nu`, `nu_prob`, `nu_symm`; the printed formula `nu_xhat_C` | `Rotation.lean`, `Spectral.lean`, `Hexagon.lean` |
| Lemma 2.2, Toeplitz form | `gramJ_torAut`, `quad_toep` | `Rotation.lean`, `LamMin.lean` |
| Example 2.3 | `example_two_points` | `Constructions.lean` |
| Lemma 3.1 (and Lemma 8.1), eigen-angle bound; equation (3) | `trace_le_of_eigenAngle`, `eigenAngles_of_trace_eq`, `Dref_le_defect`, `abs_eigenAngle_le`; `defectJ_torAut_C`, `defectJ_torAut` | `EigenAngle.lean`, `Hexagon.lean`, `Rotation.lean` |
| Lemma 4.1(a), reversal | `toep_reversal`, `toep_mem_revSpace`, `lamMin_eq_min` | `HalfAngleForm.lean` |
| Lemma 4.1(b), (c) and the last sentence | `half_angle_b`, `half_angle_c`, `lamOn_A`, `lamOn_B`, `half_angle_min` | `HalfAngleForm.lean` |
| Equation (4), the bound at a small angle | `B_small`, `tendsto_B` | `HalfAngle.lean` |
| Definition 6.1, `κ_m` and `E_m(K)` | `kappa`, `exists_isMin_kappa`, `EJ` | `Extremal.lean`, `Main.lean` |
| Example 6.2, along a vertex | `ang_om`, `nu_om_xhat_C`, `integral_nu_om`, `kappa_one` | `Dichotomy.lean`, `Hexagon.lean` |
| Before Lemma 6.3, the orthogonal polynomials: existence, `κ_j = ∫ π_j² dμ`, zeros, parity | `existsUnique_isOrthPoly`, `IsOrthPoly.kappa_eq`, `IsOrthPoly.zeros`, `IsOrthPoly.parity` | `Zeros.lean` |
| Equation (5), Heine's formula, and `κ_m = D_m / D_{m-1}` | `heine`, `hankel_succ`, `kappa_eq_hankel_div` | `Hankel.lean` |
| Lemma 6.3, narrow measures | `narrow` | `Narrow.lean` |
| Lemma 6.4 (and Lemma 8.2), isotropy | `isotropy`, `defT_smul` | `Weights.lean` |
| Lemma 6.5 (and Lemma 8.3), short torus parameter | `exists_short_torus` | `EigenAngle.lean` |
| Proposition 6.6 (and Proposition 8.4), small-defect limit | `small_defect_asymp`, `small_defect_ratio` | `Main.lean`, with the proof in `Limit.lean` |
| Lemma 7.1, Chebyshev extremal measures | `kappa_le_four_zpow`, `support_of_kappa_eq` | `Extremal.lean` |
| Lemma 7.2, Chebyshev–Lobatto measures | `kappa_chi2`, `kappa_chi3` | `Dichotomy.lean` |
| Lemma 7.3, attainment | `EJ_attained` | `Main.lean` |
| Lemma 7.4 (and Proposition 8.6), two points | `EJ_one` | `Main.lean`, with the proof in `Dichotomy.lean` |
| Proposition 7.5, dichotomy | `dichotomy` | `Main.lean`, with the proof in `Dichotomy.lean` |
| Section 8.1, (F1) | `isRot_iff`, `eq_one_of_onV`; `inIdentityComponent_iff_adU`, `adU_conj_torus` for `ℂ` and `ℍ`; `isRot_O` for `𝕆` | `IdentityComponent.lean`, `Unitary.lean`, `TorusConjugate.lean`, with the proofs also in `Diagonal.lean`, `FixedPoint.lean`, `NormalForm.lean` |
| Section 8.1, (F2), (F3) | `defectJ_torAut`, `isEigenAngle_torAut`, `IsPrimIdem.normSq_entry` | `Rotation.lean`, `EigenAngle.lean` |
| Lemma 8.1, eigen-angle bound, all three algebras | the theorems for Lemma 3.1 | `EigenAngle.lean`, `Weights.lean` |
| Lemma 8.2, isotropy, all three algebras | the theorems for Lemma 6.4 | `Weights.lean` |
| Lemma 8.3, short torus parameter, all three algebras | `exists_short_torus` | `EigenAngle.lean` |
| Proposition 8.4, small-defect limit, all three algebras | `small_defect_asymp`, `small_defect_ratio` | `Main.lean` |
| Lemma 8.5, constructions | `constructions_idem`, `constructions_pair`, `constructions_star` | `Constructions.lean` |
| Proposition 8.6, two points, all three algebras | `EJ_one` | `Main.lean` |
| Proposition 9.1, four or more points at a positive defect | `four_plus` | `Main.lean`, with the proof in `Consequences.lean` |
| Proposition 9.2, monotonicity in `K` | `EJ_mono` | `Main.lean` |
| Proposition 9.3, long orbits | `atoms_nu`, `long_orbits`, `long_orbits_share` | `Hexagon.lean`, `Main.lean` |
| Proposition 9.4, four orthonormal points | `four_orthonormal_points`, `Dref_three_pi_div_eight_values` | `EigenAngle.lean`, `Consequences.lean` |
| Proposition 10.1, six points on `H₃(ℂ)` | `E_five`, `E_five_attained`, `share_six` | `SixPointsValue.lean`, with the upper bound in `SixPoints.lean` |
| Proposition 10.2, two points at every defect | `two_points`, `two_points_B`, `two_points_min_iff`, `least_defect_two`, `Ltwo_values` | `EveryDefect.lean` |
| Lemma 10.3, trace at a fixed overlap | `trace_at_overlap`, `defect_at_overlap` | `EveryDefect.lean`, with the proof in `TwoPoints.lean` for `ℂ`, `ℍ` and in `OctonionTrace.lean` for `𝕆` |
| Proposition 11.1, an arbitrary unit vector | `chebyshev_boundV`, `small_defectV`, `EV_share`, `two_pointsV`; over the identity component: `LamV_identityComponent` | `Main.lean`, `IdentityComponent.lean` |
| Remark 11.2, other groups | not formalized | |
| Proposition 11.3, the real case | `exists_conj_RSO`, `trace_RSO`, `RSO_turns`, `Dref_one_lt_iff`, `nu_massR`, `gramR_eq`, `real_chebyshev_bound`, `real_three_lt`, `real_limits` | `RealCase.lean`, `RealMeasure.lean`, `RealLimits.lean`, `RealPoints.lean` |

One statement of another paper, *When is operator-valued attention more than scalar attention?*
([`operator-attention-gauge`](https://github.com/johnzfitch/operator-attention-gauge)), is proved here because it follows from the first part of (F1):

| Paper | Lean | File |
|---|---|---|
| Example 4.9, every automorphism of the Albert algebra fixes a Jordan frame pointwise, and its fixed space has dimension at least three | `exists_fixed_frame`, `three_le_finrank_fixJ` | `FixedFrame.lean` |
| Example 4.9, the residual of a triangle vanishes on a space of payloads of dimension at least three; if the curvature is not `0`, a generic payload avoids this space | `three_le_finrank_ker_of_holonomy`, `three_le_finrank_ker_curvature`, `generic_payload` | `FixedFrame.lean` |

## Where the formal statement differs from the paper

- **Rotations.** The paper's `G` is the identity component of the automorphism group of `H₃(K)`. In
  Lean a rotation (`IsRot`) is an automorphism of the Jordan algebra that is conjugate, by an
  automorphism, to an element `exp(t)` of the torus. `isRot_iff` proves that these are the elements
  that are joined to the identity by a path of automorphisms, so that `Λ_k` is the supremum over `G`
  (`LamJ_identityComponent`). For `ℂ` and `ℍ` these are the conjugations `x ↦ U x U*` by unitary
  matrices (`inIdentityComponent_iff_adU`), that is `PU(3)` and `PSp(3)`; for `𝕆` they are all
  automorphisms (`isRot_O`). The name `F₄` is not used in Lean. The group is a closed subgroup of the
  linear maps of `H₃(K)`, so its identity component is the set of the elements joined to the identity
  by a path.
- **Octonions.** Mathlib has none. They are pairs of quaternions with the Cayley–Dickson product
  (`Octonion.lean`), and `ℂ ⊂ ℍ ⊂ 𝕆` are subspaces of them, so that the three algebras are treated
  together. The torus of `H₃(𝕆)` is written down and shown to act by automorphisms, with the weights
  and the weight spaces of (F2) and (F3).
- **The three algebras at once.** The paper proves the statements of Sections 3 to 7 for `ℂ` and
  extends them in Section 8. In Lean each is one theorem with a parameter `K`.
- **Measures on the circle** are represented by symmetric measures on `ℝ`. Only `cos (rθ)` for
  integers `r`, `|P(e^{iθ})|` and `sin² (θ/2)` are integrated against them, and all of these are
  `2π`-periodic.
- **Eigen-angles** (`IsEigenAngle`) are defined by a pair of vectors of `V` that is turned by the
  angle, which is an eigenvector `x + iy` of the complexification.
- **`φ_L`** is given by a formula (`phiL`), and `phiL_spec` says that it is the angle in `[0, π/2]`
  with `Δ_{φ_L} = L`. Most theorems are stated with the angle `φ ∈ [0, π/2]` and the defect
  `Δ_φ`.
- **Orthogonal polynomials.** `π_j` is the monic polynomial of degree `j` that is orthogonal to all
  polynomials of smaller degree (`IsOrthPoly`). "At least `m + 1` support points" is the hypothesis that
  no set of at most `m` points has the full measure, and "inside the smallest interval" is proved for
  every interval `(a, b)` for which `[a, b]` has the full measure.
- **Lemma 4.1** is stated for every finite measure. Symmetry is not needed, because `toep` is defined with the
  integrals of `cos`. In (b), (c) and the last sentence `m = n + 1`.
- **Proposition 11.3** is stated for the maps `x ↦ A x Aᵀ`, `A ∈ SO(3)`, of the real symmetric
  matrices.
- **Example 4.9 of the gauge paper.** "An element of `F₄`" is an automorphism of the Jordan algebra `H₃(𝕆)`. A primitive
  idempotent has trace `1`, as in this paper, and `IsPrimIdem.primitive` proves that it is not a sum of two orthogonal
  idempotents different from `0`. "A generic payload" is one from an open and dense set. The paper cites the fixed frame;
  here it is proved (`AlbertPairChannels` proves it too, as part of Theorem 6.22 of the cited paper). The last clause, that payloads which span the fiber determine the curvature, is linear algebra
  and is proved for all fibers in the Lean project of that paper (`determined_iff_span`).
  `three_le_finrank_ker_of_holonomy` has the paper's hypothesis, that the holonomy is in `F₄`. `three_le_finrank_ker_curvature`
  and `generic_payload` are for three edge maps that are automorphisms themselves.

Some proofs are not the paper's:

- **Lemma 6.3** is proved by moving the roots of a polynomial to the unit circle, and does not use
  orthogonal polynomials or Heine's formula. Equation (5) and the facts on the zeros and the parity of the
  orthogonal polynomials are proved, but no result here depends on them.
- **Theorem 1.4**, lower bound: `Γ_3 - B_3` is written as a sum of squares, where the paper lists the
  eigenvalues of `Γ_3`.
- **Proposition 8.6** uses only the masses `3 a_i a_j` of the three blocks, where the paper calculates
  with derivations of the Jordan algebra.
- **Proposition 10.1**: the maximum over the idempotent and the direction is bounded by the inequality
  of the arithmetic and geometric means and one polynomial inequality with an explicit certificate.
- **Lemma 10.3.** For `ℂ` and `ℍ` the proof uses matrices, where the paper uses the stabilizer of a
  point. For `𝕆` it follows the paper with two changes. The transitivity statements, which the paper
  cites, are proved with the automorphisms that act on the three entries by multiplications with
  unit octonions (`Stabilizer.lean`). That the block `Q` has determinant `1` follows from the
  Moufang identities (`det_tri` in `Triality.lean`), where the paper uses that `Spin(9)` is connected.
- **(F1) for `𝕆`**, which the paper cites. An idempotent `p` with the largest `⟨p, gp⟩` leads to three
  orthogonal idempotents that `g` fixes (`FixedPoint.lean`). Then `g` acts on the entry `(1,2)` by a
  rotation of `ℝ⁸`, which turns four planes (`NormalForm.lean`), and an automorphism moves these planes
  to the four complex coordinates (`TorusConjugate.lean`).
- **Proposition 11.3**, `Λ_3(L) < B_3(L)`: the strict inequality comes from the polynomial `T_2` and,
  in the one case where `T_2` gives equality, from a polynomial near it.

## Not formalized

- **Remark 1.6 and Remark 11.2.** The first is on the origin of the question; the second says that its
  statements are not written out.
- **Table 1 and the figures.** The rows for five and seven points are results of numerical searches.
  The other rows are in the theorems above.
