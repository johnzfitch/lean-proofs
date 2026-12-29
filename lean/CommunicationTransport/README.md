# Beyond the Communication Map in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Beyond the Communication Map*
([`communication-transport/communication-transport.tex`](https://github.com/johnzfitch/communication-transport)).

All theorems, propositions, lemmas and corollaries are proved, and with them the definitions and remarks that contain
mathematics. Theorem 4.1 and Proposition 4.4 are stated in the paper for a simple Euclidean Jordan algebra `J`. They
are proved for such a `J` and again on the carrier of the paper, the symmetric matrices `Sym(d)`. The findings of the
paper are measurements and are not formalized. `CORRESPONDENCE.md` prints the Lean statements next to the paper's
statements.

## Statements

In Lean `n` is the finite index set of the coordinates, so `Sym n` is `Sym(d)` with `d = Fintype.card n`, and the
closed and the open cone are `Matrix.PosSemidef` and `Matrix.PosDef`. `root A` is the square root of a positive
semidefinite matrix. The Jordan product `x ∘ y` is written `x * y`. A Euclidean Jordan algebra is a finite-dimensional
real `J` with `IsCommJordan J` and a linear form `tr` such that `tr((xy)z) = tr(x(yz))` and `tr(x²) > 0` for `x ≠ 0`.
Its cones are `Jordan.closedCone J`, the set of squares, and `Jordan.openCone J`, and `Jordan.jroot x` is `x^{1/2}`.

| Paper | Lean | File |
|---|---|---|
| Section 2, (1): the coupling `C`, `C ∈ [0, 1]` | `frobSq`, `coupling`, `coupling_mem_Icc` | `Grams.lean` |
| Section 2, (2): `C² = ∑ p_k q_l cos² θ_kl` | `coupling_sq_eq_sum_cos` | `Grams.lean` |
| Section 3.1: `P(x)`, the fundamental formula | `Jordan.L`, `Jordan.P`, `Jordan.P_apply_one`, `Jordan.fundamental_formula` | `Jordan.lean` |
| Section 3.1: formally real algebras and the trace | `Jordan.exists_trace_form`, `Jordan.formallyReal_of_trace_form`, `Jordan.exists_trace_of_simple`, `Jordan.tr_eq_sum_eigenvalues` | `FormallyReal.lean` |
| Section 3.1: the spectral decomposition | `Jordan.specSet`, `Jordan.specIdem`, `Jordan.spectral_theorem`, `Jordan.spectral_unique`; `Jordan.fc`, `Jordan.fc_eq_sum` | `JordanSpectral.lean` |
| Section 3.1: the cones and the square root | `Jordan.closedCone`, `Jordan.openCone`, `Jordan.openCone_eq_interior`, `Jordan.jroot`, `Jordan.jroot_spec`, `Jordan.P_mem_openCone`, `Jordan.P_mem_closedCone` | `JordanCone.lean` |
| Section 3.1: Jordan frames, `n = r + ½ r(r-1) a` | `Jordan.IsPrimIdem`, `Jordan.IsPrimIdem.exists_frame`, `Jordan.exists_frame_diag`; `Jordan.exists_normalized_trace`, `Jordan.exists_peirce_constant` | `PrimitiveFrame.lean`; `SimplePeirce.lean` |
| Sections 3.1 and 4.1: the carrier `Sym(d)`, its dimensions, `Aut(Sym(d)) = O(d)/{±I}` | `Sym`, `Sym.coe_P`, `Sym.tr`, `Sym.tr_assoc`, `Sym.tr_mul_self_pos`; `finrank_sym`, `finrank_traceless`; `Ad`, `Ad_eq_iff`; `isAut_iff`; `sym_simple`, `Sym.mem_closedCone_iff`, `Sym.mem_openCone_iff`, `Sym.jroot_eq`, `Sym.jtransporter_eq` | `Carrier.lean`; `SymNull.lean`; `PolarLift.lean`; `SymAut.lean`; `SymEuclidean.lean` |
| Section 3.2, (3): the Hessian | `hessian`; `hessian_frame`, `energies_simple` | `Energy.lean` |
| Section 3.3, (4): the transporter | `Jordan.jtransporter`, `Jordan.open_cone_lift`; on `Sym(d)` `transporter`, `transporter_spec` | `JordanCone.lean`; `PolarLift.lean` |
| Section 3.3, (5): the triple | `triple_iff` | `PairOperator.lean` |
| Section 3.3, (6): the contrast filter | `contrast`, `contrast_eq`, `contrast_eq_zero_iff` | `EdgeFilter.lean` |
| Definition 4.1 (head operators, raw Grams, normalized states) | `root`, `root_eq`; `writerGram`, `readerGram`, `state`, `interaction`, `interaction_posSemidef` | `SquareRoot.lean`; `Grams.lean` |
| Remark 4.1 (the Grams of real heads are singular), the ranks and the kernel | `rank_writerGram_le`, `rank_readerGram_le`, `writerGram_singular`; `not_injective_P_root` | `Grams.lean`; `PolarLift.lean` |
| Definition 4.2 (the two orientation registers) | `orientation`, `exists_unique_orientation`, `orientation_arbitrary`, `orientation_mem_orthogonalGroup`, `orientation_neg`, `exists_unique_reader_orientation`; `polarQ`, `root_mul_polarQ`, `eq_polarQ`, `polarQ_mem`, `polarQ_state`; `polarQ_not_function_of_trace` | `Orientation.lean`; `PolarLift.lean`; `PairOperator.lean` |
| Theorem 4.1(a), closed cone | for `J` `Jordan.closed_cone_trace`; on `Sym(d)` `trace_interaction`, `coupling_sq`, `coupling_sq_raw` | `JordanCone.lean`; `Grams.lean` |
| Theorem 4.1(b), Peirce form | for `J` `Jordan.closed_cone_peirce`, `Jordan.peirce_decomposition`; on `Sym(d)` `trace_interaction_peirce`, `trace_mul_offdiag`, `trace_interaction_congr`; `spec`, `specProj` | `JordanCone.lean`; `JordanLift.lean`; `PeirceForm.lean`; `Spectral.lean` |
| Theorem 4.1(c), open-cone polar lift | for `J` `Jordan.open_cone_lift`; on `Sym(d)` `transporter_spec`, `composite_factorization`, `frobSq_composite`, `polarQ_eq_one_iff`, `polarQ_eq_one_iff_peirce`, `polarQ_ne_neg_one`, `transporter_eq_one_iff` | `JordanCone.lean`; `PolarLift.lean` |
| Theorem 4.1(d), singular case | on `Sym(d)` `singular_polar`, `singular_extension_iff`, `singular_extension_orbit`; `ridge_polar`, `tendsto_interaction_ridge`, `tendsto_trace_ridge`, `ridge_limit_point`, `exists_ridge_limit_point`; `open_space_example`; for `J`, the ridge `Jordan.ridge_lift` | `Singular.lean`; `JordanCone.lean` |
| Remark 4.2 (the pair operator, not the pair) | `pairOp`, `pairOp_eq_iff`, `pairOp_iff_polar`, `pair_scaling`, `pair_exchange`, `pair_exchange_example`, `fiber_parametrization`, `root_mul_root_diagonalizable` | `PairOperator.lean` |
| Remark 4.3 (what the coefficient keeps) | not formalized (commentary on Definition 4.2, Theorem 4.1 and (2)) | |
| Lemma 4.2 (edge components generate the intrinsic rotation) | `edge_filter`, `trace_first_order`, `registers_split` | `EdgeFilter.lean` |
| Corollary 4.3 (Gram invariance) | `gram_invariance`, `orientation_mul`, `sign_flip`; `energy_gram_invariance` | `PairOperator.lean`; `Energy.lean` |
| Proposition 4.4 (Haar null), mean and variance | `haar_null_simple`; the irreducibility `irreducible_aut`; with weaker hypotheses `haar_null_aut`, `haar_null`, `integral_coeff_form`; the group `autGroup`, `AutComponent`, `compactSpace_autComponent`, `tr_aut_of_simple` | `SimpleNull.lean`; `Irreducible.lean`; `AutGroup.lean`; `HaarNull.lean` |
| Proposition 4.4 on `Sym(d)` | `sym_irreducible`, `sym_null`, `sym_null_haar`, `coupling_chance_level`; for `Aut(Sym(d))°`: `mem_autComponent_iff`, `sym_irreducible_aut`, `sym_null_aut` | `SymNull.lean`; `Component.lean` |
| Proposition 4.4, the Beta law | `beta_law_simple`; with a given frame `beta_law_aut`, `beta_law_jordan`; on `Sym(d)`: `beta_law`, `beta_law_haar`; `beta_law_sym_aut` | `SimpleNull.lean`; `AutGroup.lean`; `BetaGeneral.lean`; `BetaLaw.lean`; `SymAut.lean` |
| Remark 4.4 (what is universal and what is not) | `mixState`, `variance_not_universal` | `SymNull.lean` |
| Table 3 (the Beta law on the simple carriers of Hermitian matrices) | `Sym(d, ℝ)` as above; `Herm(d, ℂ)` `beta_law_complex`; `Herm(d, ℍ)` `beta_law_quaternion`; `Herm`, `beta_law_herm`, `Herm.simple`, `Herm.isPrimIdem_iff`; the spin factors of the caption not formalized | `HermCarriers.lean` |
| Table 3, the row `H₃(𝕆)`: `a = 8` and `Beta(4, 8)` | `beta_law_albert`; `Albert.matrix_model`, `Albert.simple`, `Albert.isPrimIdem_iff`, `Albert.finrank_peirceSpace` | `AlbertRow.lean` |
| Proof of Proposition 4.4: the orbit of a primitive idempotent under the compact group `Aut(J)°` consists of all primitive idempotents | `component_transitive`; for `H₃(𝕆)` `Albert.component_transitive` | `PrimitiveOrbit.lean`; `AlbertRow.lean` |
| Proposition 4.5 (Deletion is a Peirce compression) | `writerGram_deletion`, `compression_peirce`, `support`, `support_mulVec_eq_iff`, `deletion_support` | `Grams.lean` |
| Definition 5.1 (baseline Hessian-metric energy) | `gibbsCoord`, `displacement`, `spectralEnergy`, `frameEnergy`, `baselineEnergy`; `trace_gibbsCoord`, `weight_gibbsCoord` | `Energy.lean` |
| Proposition 5.1 (Vertical fiber and horizontal split), (i) | `hasDerivAt_writerGram`, `vertical`, `energy_self`, `energy_sign_flip` | `Energy.lean` |
| Proposition 5.1, (ii) | `horizontal_spectral` | `Energy.lean` |
| Proposition 5.1, (iii) | `frameEnergy_pos_iff`, `horizontal_frame`, `compression_frameEnergy` | `Energy.lean` |
| Remark 5.1 (why the criterion is commutation), the example | `commutant_example` | `Energy.lean` |
| Section 6.3, the two families of moves in the Gram fiber | `exists_svd`, `fiber_rotation`, `exists_displacement`, `fiber_rotation_readerGram`, `fiber_sign` | `FiberMoves.lean` |
| Finding 6.1 | not formalized (measurement) | |
| Remark 6.1 (what the flip is, in Jordan terms), the formulas | `sign_flip`, `flip_composite` | `PairOperator.lean` |
| Findings 7.1, 7.2, 7.3, 7.4 | not formalized (measurements) | |
| Finding 8.1 | not formalized (measurement) | |
| Lemma 8.2 (a degenerate face has no canonical two-plane) | `face_diagonal`, `frameOf_isFrame`, `IsFrame.exists_basis`, `frameEquiv`, `faceEquiv`, `faceEquiv_mul`; `plane_transitive`, `exists_two_planes`, `plane_unique`, `no_invariant_plane`, `no_equivariant_selection`, `specProj_equivariant` | `Plane.lean` |
| Remark 8.1 (a pooled matrix that is fixed by these gauges), the two identities and the invariance | `Head`, `Head.gauge`, `Head.ov_gauge`, `Head.qk_gauge`, `pooledComposite`, `pooledComposite_gauge`, `pooledComposite_rotary`; `diagonal_commute_rotary`, `factor_gram_not_invariant` | `Composites.lean` |
| Finding 8.3 | not formalized (measurement) | |
| Definition B.1 (compact angle, envelope, occupancy) | `boost`, `exists_boost`, `planeBoost`, `planeBoost_spec`, `compactAngle`, `compactAngle_spec`, `compactAngle_needs_det`; `IsDominantPlane`, `exists_dominantPlane`, `pairAngle`, `modelAngle`, `envelope`, `occupancy`, `occupancy_pair_le_one` | `Boosts.lean`; `DominantPlane.lean` |
| Definition B.2 (support regimes) | `supportInter`, `supportUnion`, `RegimeOne`, `RegimeTwo`, `RegimeThree`, `regime_trichotomy`, `regimeOne_iff`, `regimeOne_polar` | `Regimes.lean` |
| Proposition B.1 (The rank-two law) | `thomasWigner`, `polarQ_eq_rot`, `sin_compactAngle_le`, `compactAngle_reverse`, `thomasWigner_plane` | `Boosts.lean` |
| Finding B.2 | not formalized (measurement) | |
| Remark B.1 | not formalized (commentary) | |

## Where the formal statement differs from the paper

- **Euclidean Jordan algebras.** In the paper `J` is formally real, that is, `x² + y² = 0` only for `x = y = 0`, and
  `tr x` is the sum of the eigenvalues. In Lean the trace is a linear form `tr` whose form `tr(xy)` is associative and
  positive definite. A finite-dimensional formally real `J` has such a form (`Jordan.exists_trace_form`), and an
  algebra with such a form is formally real (`Jordan.formallyReal_of_trace_form`). A simple `J` has exactly one with
  `tr c = 1` for all primitive idempotents `c` (`Jordan.exists_trace_of_simple`), and this is the sum of the
  eigenvalues (`Jordan.tr_eq_sum_eigenvalues`). The rank is written `tr e`.
- **Theorem 4.1 for a general `J`.** Simplicity is not used in (a), (b) and the first sentence of (c), so it is not a
  hypothesis. The elements `E_a` in (b) are the spectral idempotents of `q`, which is the coarse decomposition of the
  paper. The polar decomposition `U S^{1/2} Q V`, the criterion `Q = I`, the partial isometry in (d) and the limits
  `ρ → 0` of the rotations are statements about matrices and are on `Sym(d)`.
- **Theorem 4.1(c), the off-diagonal components.** `polarQ_eq_one_iff_peirce` is for the components
  `E_a K E_b + E_b K E_a` with the spectral idempotents of `q`, `polarQ_eq_one_iff_blocks` for the blocks `E_a K E_b`.
- **Theorem 4.1(d).** The unique partial isometry `V'` has the final space `ran S`. The limits for `ρ → 0` are
  described as follows: `S_ρ → S`, `tr S_ρ → tr S`, the rotations `Q_ρ` have limit points, and every limit point `W`
  is orthogonal with `q^{1/2} K^{1/2} = S^{1/2} W`. Two such `W` differ by an orthogonal matrix that fixes
  `ker(q^{1/2} K^{1/2})^⊥` (`singular_extension_orbit`). That `Q_ρ` converges is not stated.
- **Lemma 4.2.** The expansion of `Q(ε)` is stated for each matrix entry, with the derivative and with the remainder
  `O(ε²)`. The formula for `tr S(ε)` holds for all small `ε` without a remainder.
- **Proposition 4.4, the hypotheses.** `haar_null_simple` and `beta_law_simple` are for a simple `J`. That `Aut(J)°`
  acts irreducibly on `J₀` is a hypothesis in the paper and a theorem here (`irreducible_aut`). The states need not lie
  in the cone, only their traces must not vanish, and `haar_null_simple` has no condition on the rank. For the Beta law
  `tr` has the normalization `tr c = 1` for primitive `c`, and `c ≠ e`, which is the condition `r ≥ 2` of the paper; the
  Peirce constant `a` exists by `Jordan.exists_peirce_constant`.
  `haar_null_aut` and `beta_law_aut` do not need that `J` is simple. The first has the irreducibility and
  `dim J₀ ≠ 1` as hypotheses, the second a Jordan frame that contains `c`.
- **Proposition 4.4, the group.** `Aut(J)` is written as a group of orthogonal matrices, in a basis of `J` that is
  orthonormal for the trace form (`exists_isOrthonormalBasis`, `exists_autGroup`). `autGroup` consists of the
  automorphisms that preserve `tr`, which are all of them if `J` is simple (`tr_aut_of_simple`), and `AutComponent` is
  its identity component. Haar measure is any left invariant probability measure on the group. On `Sym(d)` the
  statements are proved for `Aut(Sym(d))°`, which is the image of `SO(d)` (`mem_autComponent_iff`), and for Haar
  measure on `SO(d)` or on any compact group that maps onto a group between `SO(d)` and `O(d)`.
- **Table 3.** The rows `Herm(d, ℂ)` and `Herm(d, ℍ)` are proved together, for the Hermitian matrices over a real
  algebra with a positive involution whose selfadjoint elements are real numbers (`HermCoeff`). There `c = E_ii`, and
  `c'` is any primitive idempotent. In the row `H₃(𝕆)` both `c` and `c'` are any primitive idempotents. The algebra and
  its product `½(xy + yx)`, the Jordan identity and the associativity of the trace form come from the library
  [`WeightFourDatum`](../WeightFourDatum/README.md), which only `AlbertRow.lean` imports. Here it is proved that the
  algebra is simple and that its primitive idempotents are the idempotents of trace one. The Peirce constant is read
  off the dimension, `27 = 3 + 3a`.
- **Another proof of the Beta law.** The paper integrates in polar coordinates on a rank-one symmetric space. Here the
  moments are computed from the invariance of the measure under the one-parameter groups of the derivations
  `[L_x, L_y]`, which gives the recursion `(2m + ar) ∫ t^(m+1) = (2m + a) ∫ t^m` (`moment_recursion`), and a measure
  on `[0, 1]` is determined by its moments (`ext_of_moments`). This proof does not use that `Aut(J)°` acts transitively
  on the primitive idempotents. For a simple `J` that is a consequence of the law (`component_transitive`): the law
  gives values of `⟨c, k c'⟩` arbitrarily close to `1`, and the group is compact.
- **Equation (3) and Definition 5.1.** `hessian` is defined by formula (3), with the spectral idempotents of `ξ`, so
  that it makes sense for repeated eigenvalues; `hessian_frame` gives the formula in any eigenbasis. That it is the
  second derivative of `log tr exp` is Corollary 7.11 of the Gibbs chart paper and is not proved here.
- **Proposition 5.1.** (i) is stated with the derivative of `t ↦ (M + tMA)(M + tMA)ᵀ` at `0`. (iii) is stated for any
  two positive semidefinite matrices and `ρ > 0`. It also says that the ridge states commute if and only if the states
  do.
- **Remark 4.2.** The fiber is stated for `M = XΛX⁻¹` with `X` invertible and `Λ` positive and injective, and
  `root_mul_root_diagonalizable` says that every `q^{1/2} K^{1/2}` has this form, apart from the injectivity.
- **Lemma 8.2.** A subspace is given by its orthogonal projector, an orthonormal basis of `im F` by a matrix `B` with
  `BᵀB = I` and `BBᵀ = F`. The group `O(k)` that acts on the two-planes is the group of the orthogonal matrices that
  are the identity on the complement of `im F`; they commute with `x`. The last sentence of the lemma is read as: no
  rule that is equivariant under `O(d)` selects a two-plane (`no_equivariant_selection`), and `F` itself is
  equivariant (`specProj_equivariant`).
- **Remark 8.1.** The averages are taken over any measure on the rotations, and `pooledComposite_rotary` is the case
  of independent uniform angles. The head biases, which move with their factors, are not included.
- **Definition B.1.** The dominant plane is defined without the logarithm. The singular values of `log Q` are the
  rotation angles `θ ∈ [0, π]` of `Q` on its invariant two-planes, so `IsDominantPlane` asks for an invariant plane
  with the largest angle. This reading of "largest singular pair of `log Q`" is not proved from a matrix logarithm.
  The plane exists for `q`, `K` in the open cone and `d ≥ 2` (`exists_dominantPlane`); if the largest angle is
  repeated, it is not unique. The boosts are defined for any two-plane with an orthonormal basis `E`. `compactAngle`
  is the `atan2` of two combinations of the entries, and `compactAngle_spec` proves that it is the angle of the
  orthogonal polar factor if the determinant is positive, the case in which the paper defines it.
- **Definition B.2.** The supports are the ranges of `q` and `K`. `regimeOne_polar` says what "canonical" means in R1:
  there is exactly one `V` with `q^{1/2} K^{1/2} = S^{1/2} V` that is orthogonal on the common support. The remarks on
  R2 and R3 in the definition are not formalized.
- **Section 6.3.** The pairing of the coordinates is a bijection `e` of `Fin 2 × p ⊕ c` with the index set, where the
  coordinates in `c` are not paired and have singular value zero. For even `d` the set `c` can be empty.
- **Proposition B.1.** `α` is `2(θ₁ - θ₂)`, where `θ₁` and `θ₂` are the angles of the two axes. This fixes the
  orientation that the paper leaves open. The case of equality is stated for `t ≠ 0` and `s ≠ 0`; if one of them is
  zero, both sides are zero for every `α`.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

No false formula. Two hypotheses were missing, and one phrase was not precise enough.

- **Proposition 4.4 needs `r ≥ 2`.** The proposition was stated for a simple `J` of any rank `r`. The algebra `ℝ` is
  simple of rank one. There `J₀ = 0` (`traceless_eq_bot`), so `1/dim J₀` has no meaning, and neither has
  `Beta(a/2, a(r-1)/2)`, whose second parameter is zero. The paper had the condition `d ≥ 2` only in the sentence
  on `Sym(d)`. In Lean `haar_null_simple` divides by `dim J₀`, and for `dim J₀ = 0` both sides are zero;
  `beta_law_simple` has the hypothesis `c ≠ e`, which is `r ≥ 2`. The proposition now has `r ≥ 2`, and so have the
  sentence on `J₀` in Section 3.1 and the one on the null law in the introduction.
- **Definition B.1, the compact angle, needs a positive determinant.** The paper defined the compact angle of every
  2 × 2 operator as the rotation angle of its orthogonal polar factor. If the determinant is negative, this factor is a
  reflection and has no rotation angle. For `diag(2, -1)` it is `diag(1, -1)` (`compactAngle_needs_det`). For
  `A_E B_E`, whose determinant is one, the definition was in order, and so was Proposition B.1. It matters for
  `φ_model`, the angle of `Eᵀ M_r M_w E`, since nothing fixes the sign of this determinant. The definition now asks
  for a positive determinant. The run had used one `atan2` formula in every row, and for a reflection its two arguments
  are round-off. This happened in 243 of the 564 rows of Table 11, none of them a community pool. The paper now says
  this, and leaves these rows out of the medians of `|φ_model|` and of the occupancy and out of Figure 6.
- **Theorem 4.1(d), "modulo the stabilizer of the common nullspace".** The space on which the rotation is left open is
  `ker(q^{1/2} K^{1/2})`, as the first half of (d) says. It contains the common nullspace of `q` and `K` and can be
  larger. For `q = diag(1, 0)` and `K = diag(0, 1)` the common nullspace is zero, but `q^{1/2} K^{1/2} = 0` and
  `S = 0`, and every orthogonal matrix satisfies `q^{1/2} K^{1/2} = S^{1/2} W` (`open_space_example`). Part (d) now
  says "modulo the orthogonal transformations of `ker(G_r^{1/2} H_w^{1/2})`", the group of
  `singular_extension_orbit`. The proof gives the reason, and Remark 4.1 refers to this group.

Some hypotheses are not needed. In Proposition 4.4 the irreducibility of `Aut(J)°` on `J₀` holds for every simple `J`;
the paper keeps it as a hypothesis, which is not an error. The traces of `q` and `K` only have to be nonzero, and `q`,
`K` need not lie in the cone. In Theorem 4.1 unit trace is used only for `C² = tr S`, and that `J` is simple is not used.

Two sentences had exceptions.

- In Section 6.3 the paper said that the first family "changes `M_wᵀ M_w`". It does not at `θ = 0` and `θ = π`, and at no `θ` if the two
  singular values of every pair are equal (`fiber_rotation_readerGram`). The paper now names these exceptions.
- Table 3 was "across the simple carriers", but it leaves out the spin factors `ℝ ⊕ ℝ^k`, `k ≥ 2`. They are simple of
  rank two with `a = k - 1`, and only for `k = 2, 3, 5` they are in the table, as the rows with `d = 2`.
  `beta_law_simple` applies to them; they are not constructed here. The caption now speaks of the simple carriers of
  Hermitian matrices and names the spin factors as the other ones.

## Not formalized

- **Findings 6.1, 7.1 to 7.4, 8.1, 8.3 and B.2**, and the numbers in Remarks 4.1, 5.1 and 8.1 and in the tables of
  Appendix B. They are measurements on trained models.
- **Remarks 4.3 and B.1**, and the interpretation in Remark 6.1. They are commentary.
- **Table 3, the spin factors** that the caption names. `beta_law_simple` applies to them; they are not constructed in
  this library.
- **The results that Section 3 quotes from the Gibbs chart paper**, except for what Section 4 uses of them.
