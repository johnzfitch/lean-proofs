# The Shadow Line in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for *The Shadow Line*
([`shadow-line/shadow-line.tex`](https://github.com/johnzfitch/shadow-line)).

The library uses five others. [`RecencyOperator`](../RecencyOperator/README.md) and
[`ShadowTokens`](../ShadowTokens/README.md) have the operator `L_k`, its eigenvalues and the Robin conditions.
[`ContextShadow`](../ContextShadow/README.md) has the forms of real weight with a multiplier, the harmonic Maass forms and
`ξ_k`. [`AlbertPairChannels`](../AlbertPairChannels/README.md) and [`TripleCoincidence`](../TripleCoincidence/README.md) have the
algebra `H₃(𝕆)`, its automorphism group `F₄`, and the group of the linear maps that preserve the cubic norm. This library
adds the complex hyperbolic space with its horospheres and horocycles, the group `AN` with its subgroups of codimension
one, the hypersurfaces `M_r`, the holomorphic helices, the root system of `F₄`, the vanishing of the cusp forms of negative
weight, the Cartan involution, and the Cayley plane.
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| **Definition 1.1**, the operator `L_k`, the Liouville transform and the Mellin transform of the lowest-weight vector | `liouville_transform`, `mellin_lowest_weight` | `SlabSpectrum.lean` |
| **Definition 1.2**, the horospherical coordinates; the group `AN`, which acts simply transitively | `cmet_lift`, `exists_coords`, `coords_unique`, `AN`, `an_mul`, `an_simply_transitive` | `SiegelModel.lean`, `SolvableGroup.lean` |
| **Definition 1.2**, the hypersurfaces `HR` and `M_r` as orbits of a closed subgroup of codimension one; the statements on Hopf, ruled, minimal and focal are under Lemma 3.1 | `Mr`, `Mr_eq_orbit`, `Mr_orbit`, `isClosed_subgroups` | `Equidistant.lean`, `SolvableGroup.lean` |
| **Proposition 1.1**, the height `y`: `log y` is the signed distance between horospheres | `height_lift`, `horosphere_dist`, `mem_horosphere_iff` | `SlabSpectrum.lean`, `SiegelModel.lean` |
| **Proposition 1.1**, `-Δ_{k,r} f = sech²(r) L_k f`, from the induced metric of `M_r` | `pullMetric_param`, `det_metric`, `norm_grad_height`, `lap_height`, `height_operator` | `InducedMetric.lean`, `HeightOperator.lean` |
| **Proposition 1.1**, the eigenvalues on the slab and their limit | `slab_eigenvalues`, `slab_eigenvalues_tendsto` | `SlabSpectrum.lean` |
| **Proposition 1.1**, the limit horosphere, its horocycles, and the height functions on it | `limit_horosphere`, `horosphere_foliation`, `height_horosphere` | `SlabSpectrum.lean`, `ReebFlow.lean` |
| **Proposition 1.1**, the Robin condition, and `β = 1/4` at `k = 3/2` | `neumann_iff_robin`, `zero_mode` | `SlabSpectrum.lean` |
| Remark 1.1, the last sentence: no weight is needed for `k = 2 - 2n` | `height_operator_unweighted` | `HeightOperator.lean` |
| **Definition 2.1**, horosphere, Busemann function, horocycle | `horosphere`, `busemann_limit`, `IsHorocycle`, `IsHorocycle.horosphere` | `HelixHorocycle.lean` |
| **Definition 2.1**, the Heisenberg group on a horosphere | `heis_mul`, `heis_center`, `heis_simply_transitive` | `SolvableGroup.lean` |
| **Definition 2.1**, horocycles: constant curvatures, one ideal endpoint, the curvatures 1 and 2 | `IsHorocycle.homogeneous`, `IsHorocycle.tendsToIdeal`, `IsHorocycle.only_end`, `horocycle_real`, `horocycle_complex` | `Horocycle.lean` |
| **Lemma 2.1**, the proof up to the linear system, and its characteristic polynomial | `helix_torsion`, `helix_frame`, `helix_skew`, `charpoly_helix` | `Helix.lean` |
| **Lemma 2.1**, bounded, two ideal endpoints, or one | `helix_trichotomy`, `helix_iff`, `helix_disc` | `HelixTrichotomy.lean` |
| **Lemma 2.1**, the triple root, equation (4), and the horocycle; Appendix A.2 | `triple_root_iff`, `cusp_nilpotent`, `cusp_horocycle`, `cusp_values` | `HelixRoots.lean`, `HelixHorocycle.lean` |
| **Remark 2.1**, the discriminant curve and the regimes, except for its numerical example and its last sentence | `disc_eq`, `bigDelta_disc`, `regime_above_cusp`, `regimes_below_cusp`, `branches`, `exists_helix`, `remark_regimes` | `HelixRoots.lean`, `HelixExists.lean` |
| Remarks 2.2 and 3.1, framework readings | not formalized | |
| **Lemma 3.1**, the orbits of codimension one | `lieAlg`, `subalgebra_codimOne`, `closed_codimOne`, `finrank_lieAlg`, `eqd_orbit` | `LieClassification.lean` |
| **Lemma 3.1** (1), `HR` is homogeneous, ruled, minimal and not Hopf | `Mr_orbit`, `ruled_zero`, `minimal_iff`, `Mr_not_hopf` | `SolvableGroup.lean`, `LieDeformation.lean`, `LieHypersurface.lean` |
| **Lemma 3.1** (2), `M_r` has the distance `r` from `HR` and is not Hopf and not ruled | `Mr_dist`, `dist_Mr`, `Mr_not_hopf`, `Mr_ruled_iff` | `Equidistant.lean`, `LieHypersurface.lean`, `LieDeformation.lean` |
| **Lemma 3.1** (3), the horosphere is Hopf, carries the Heisenberg group, and is foliated by horocycles | `dNormal_horo`, `horo_hopf`, `heis_simply_transitive`, `horosphere_foliation` | `LieHypersurface.lean`, `SolvableGroup.lean`, `ReebFlow.lean` |
| **Lemma 3.1**, the smooth deformation, and no focal points | `contDiff_deformation`, `smooth_limit`, `normal_geodesic`, `no_focal_points` | `LieDeformation.lean` |
| Section 4.3, equation (7), and Appendix A.1, the Weyl vector of `F₄` | `root_system`, `positive_system`, `cartan_matrix`, `rhoF4`, `rho_coroot` | `WeylVector.lean` |
| Table 2 | `channels` | `WeylVector.lean` |
| **Proposition 4.1**, `ξ`-duality | `cuspForm_eq_zero`, `ker_xi`, `xi_eq_zero`, `harmonic_iff_weaklyHolomorphic`, `xi_duality` | `NegativeWeight.lean` |
| Remark 4.1: cusp forms of the weights `1/2` and `3/2` exist; the levels are not formalized | `exists_cuspForm_bottom` | `NegativeWeight.lean` |
| Section 4.4, equation (8), the gaps, and the part of `Spin(9)` | `gaps`, `gaps_from_roots`, `root_system_B4`, `rho_spin9`, `spinor_weights` | `WeylVector.lean` |
| Table 3 and **Proposition 5.1**, the two paths | `hurwitz_dims`, `two_paths` | `HurwitzTable.lean`, `WeylVector.lean` |
| Remark 5.1 | that the paths agree at `1/2` and `3/2` and differ at the last two values is in `two_paths`; the reading is not formalized | `WeylVector.lean` |
| **Definition 6.1** for `𝕂 = 𝕆`, the group, its Lie algebra and the Cartan involution | `isConnected_Str`, `theta`, `killing_theta_neg`, `derivations_maximal`, `contra_eq_self` | `CartanInvolution.lean`, `NormSlice.lean` |
| Table 4, the column of the dimensions 5, 8, 14, 26; the groups and spaces of the rows for `ℝ`, `ℂ` and `ℍ` are not formalized | `finrank_tracelessHerm`, `table_dims` | `HurwitzTable.lean` |
| **Proposition 6.1**, the decomposition `𝔤 = 𝔣₄ ⊕ J°` | `theta_eq_self`, `theta_eq_neg`, `cartan_decomposition`, `lie_rules` | `CartanInvolution.lean` |
| **Proposition 6.1**, equation (10), the symmetric space, its dimension 26 and its rank 2 | `coset_homeomorph`, `polar`, `gmet_invariant`, `geodesic_symmetry`, `finrank_tangent`, `slice_not_compact`, `rank_two` | `NormSlice.lean`, `CartanRank.lean` |
| **Proposition 6.1**, the last sentence: `F₄/Spin(9)` has dimension 16 and rank 1, and it is compact | `plane_dim`, `plane_rank_one` | `NormSlice.lean`, `CayleyPlane.lean` |
| Remark 6.1 | not formalized | |
| **Definition 7.1**, the Sasakian structure on the horosphere | `almost_contact`, `horo_sasakian`, `reeb_centre` | `SasakianHorosphere.lean` |
| **Definition 7.1**, the Reeb flow on the circle fibres | `adS`, `reeb` | `ReebFlow.lean` |
| **Proposition 7.1**, the helix is a horocycle, and (1) to (3): global, volume-preserving, periodic; "sleep-mode state" is a name for the two motions | `cusp_horocycle`, `reeb_global`, `reeb_volume`, `reeb_periodic` | `HelixHorocycle.lean`, `ReebFlow.lean` |
| Remarks 7.1 and 7.2 | not formalized | |
| **Definition 8.1** and **Lemma 8.1** | `KahlerGraph`, `KahlerGraph.IsBicolored`, `reverse_not_bicolored`, `reversePath_step` | `Bicolored.lean` |
| Definition 8.1: its two conditions are needed; an example | `reverse_false_common_edge`, `reverse_false_one_color`, `reverse_bicolored_iff`, `reverse_not_bicolored_product` | `Bicolored.lean` |
| Remark 8.1 | not formalized | |
| **Lemma 9.1**, `F₄/Spin(9)` is a symmetric space of dimension 16 and rank 1 | `plane_homeomorph`, `plane_symmetry`, `plane_rank_one`, `plane_dim`; the dimensions 52, 36 and 16 are `der_split`, and the stabilizer is `face_stabilizer`, both in `AlbertPairChannels` | `CayleyPlane.lean`, `NormSlice.lean` |
| **Lemma 9.1**, the planes over `ℝ`, `ℂ`, `ℍ` are totally geodesic | `tangent_planeK`, `totally_geodesic` | `CayleyTower.lean` |
| **Lemma 9.1**, the list of the symmetric spaces of rank one, a citation of Cartan | not formalized | |
| Remarks 9.1 to 9.3 | not formalized; the dimensions 16, 9 and 1 in Remark 9.2 are `finrank_peirce` in `AlbertPairChannels` | |

## Where the formal statement differs from the paper

- **The dimension.** The paper's condition `n ≥ 2` in Definition 1.2 and Lemma 3.1 is built in: the space is `ℂHⁿ` with `n = m + 2`.
  The statements on the Heisenberg group (Definition 2.1) and on the Sasakian structure (Definition 7.1) are also proved for
  `n ≥ 2` only; the paper does not exclude `n = 1` there.
- **`ℂHⁿ(-4)`** is described by vectors, not as a Riemannian manifold. A point is a vector `z ∈ ℂ^{1,n}` with `⟨z,z⟩ = -1`, up to
  a factor of absolute value 1. The distance is `cosh d(z,w) = |⟨z,w⟩|`, and the metric is the real part of the form on the
  horizontal parts of the tangent vectors. That the two belong together is proved for geodesics (`geodesic`).
- **`M_r`** is defined by the equation `Re ζ₁ = e^t sinh r` in horospherical coordinates. `Mr_eq_orbit` shows that it is an orbit
  of a subgroup of `AN`, and `dist_Mr` that `M_r` and `M_{-r}` together are the set of the points at the distance `|r|` from
  `HR = M_0`.
- **The Laplacian of `M_r`.** The paper uses the formula `Δ = ∑ X_i² - H` for a left-invariant metric. Here the induced metric is
  computed in `2n - 1` global coordinates, and `Δ` is `(1/√g) ∑ ∂_i(√g g^{ij} ∂_j f)`.
- **The eigenvalues on the slab.** The eigenfunctions are functions `f(y)` of class `C²` for `y > 0`. The equation holds for
  `1 < y < e^L`, and the Neumann condition `⟨∇t, ∇f⟩ = 0` at the two ends. The theorem says that a number is an
  eigenvalue if and only if it is in the list. It holds for every real `k` and `r`.
- **The limit `r → ∞`.** The sets `M_r` leave every bounded part of `ℂHⁿ` as `r → ∞`. The statement is about the congruent sets
  that pass through a fixed point, as in the paper's proof. `limit_horosphere` says that every point of the horosphere
  through this point is a limit of points of these sets, and that every limit point is on it. This is convergence of sets.
  `smooth_limit` is the convergence of all derivatives: the moved hypersurface is a graph over the horosphere that depends
  smoothly on `1/sinh r`, also at the value 0.
- **Hypersurfaces (Lemma 3.1).** A hypersurface is given by a parametrization by lifts and a unit normal field `N`. The
  covariant derivative of a field along a curve of `ℂHⁿ` is the horizontal part of its derivative, with a term that makes it
  independent of the lift (`covLift`, `covLift_smul`). "Hopf" means that `JN` is an eigenvector of the shape operator, and
  "minimal" that the trace of the shape operator is zero. Beyond the paper, this trace is computed: it is `2n tanh r` for
  `M_r`. "Ruled" means that through each point passes a totally geodesic complex hyperplane contained in the hypersurface.
  For `r ≠ 0` it is proved that `M_r` contains no segment of a geodesic (`Mr_no_geodesic`).
- **Orbits of codimension one (Lemma 3.1).** The Lie algebra of a closed subgroup `H` of `AN` is the set of the vectors `X` with
  `exp(sX) ∈ H` for all `s`. It is proved that this is a subspace closed under the bracket. If its dimension is `2n - 1`, the
  elements `exp X` form a group, which is the Heisenberg group or one of the groups `eqd ξ q`, and all of these occur. An orbit
  of the first is a horosphere centred at `p_∞`. An orbit of the second is mapped to a hypersurface `M_r`, `r ≥ 0`, by a linear
  isometry. The paper's subgroups are connected. That a connected closed subgroup `H` is the set of the elements `exp X` is
  the closed subgroup theorem, which is not proved here; with it, this is the paper's case. The orbits of a closed subgroup
  that is not connected are not treated.
- **The Sasakian structure (Definition 7.1).** The paper defines a Sasakian manifold by a metric cone that is Kähler. Proved is
  the equivalent condition on the tensors, `φ² = -1 + η ⊗ ξ` and `(∇_X φ)Y = g(X,Y)ξ - η(Y)X`, for the metric, the Reeb field
  `ξ = -JN` and the tangential part `φ` of `J`. The equivalence is a theorem of the literature and is not proved.
- **The Cayley plane (Proposition 6.1, Lemma 9.1).** The points of `F₄/Spin(9)` are the primitive idempotents `p` of `H₃(𝕆)`. "Symmetric
  space" is the statement that an automorphism of order two fixes `p`, is `-1` on the tangent space at `p`, and has the Lie
  algebra of the stabilizer as the fixed algebra of its conjugation. "Rank 1" means that a commutative subspace of the
  complement `𝔪` has dimension at most 1. A geodesic from `p` is `exp(tD)p` with `D ∈ 𝔪`. The plane over `𝕂` is the set of
  the primitive idempotents with entries in `𝕂`, for the subalgebras `ℝ ⊂ ℂ ⊂ ℍ ⊂ 𝕆`, and "totally geodesic" means that a geodesic
  that starts in this set in a tangent direction stays in it.
- **Lemma 2.1.** A helix is given by its horizontal lift to `ℂ^{1,2}` and the lift of its Frenet frame
  (`IsHolomorphicHelix`). The covariant derivative is the horizontal part of the derivative. "Holomorphic" means
  that the numbers `⟨V_i, J V_j⟩` are constant, and "proper order 3" that `κ₁, κ₂ > 0`. An ideal endpoint is a null line
  to which the lines of the curve converge. The sign `σ = ±1` in `helix_frame` replaces the paper's "after replacing `J` by
  `-J`". Beyond the paper, the converse of each of the three statements is proved (`helix_iff`), and that a
  helix exists for all `κ₁ > 0` and `κ₂` (`exists_helix`).
- **Bicolored paths (Definition 8.1).** The definitions in Lean allow common edges and `p = 0` or `q = 0`. The paper's conditions, no
  common edge and `p, q ≥ 1`, are hypotheses of the lemma.
- **Horocycles.** The one-parameter group is a continuous homomorphism from `ℝ` to the unipotent matrices of determinant 1
  that preserve the form and fix a null vector of `p_∞`. Every horocycle is proved to have `p_∞` as its ideal endpoint in both
  directions. "Constant curvatures" is the statement that the isometries of the group move the curve along itself.
- **Section 4.3.** The roots are 24 explicit vectors with rational coordinates. It is proved that with their negatives they are a
  reduced root system, that each of the 24 is a combination of the four simple roots with nonnegative integer
  coefficients, and that the Cartan matrix is Mathlib's `CartanMatrix.F₄`.
- **Proposition 4.1** is proved for subgroups of finite index of `SL(2,ℤ)`, which is the paper's "fixed level". Forms are functions
  with the transformation law, a growth condition at every cusp and, for cusp forms, decay there. The vanishing holds for
  every negative real weight. The bound `y^{w/2} |g| ≤ C` is the one of the paper; the end of the proof uses the maximum
  principle in place of the Fourier coefficients.
- **Definition 6.1 and Proposition 6.1** are about the algebra and the group of the linear maps that preserve the cubic norm, as
  the paper defines them. The group is connected, so it is its own identity component. "Cartan involution" means that
  `κ(A, θA) < 0` for `A ≠ 0`, with the Killing form `κ`. The paper quotes the decomposition from Helgason and the
  identification of `𝔭` from the theorem of Chevalley and Schafer; here both are proved, with an estimate of the Killing form
  and the elements `L_u`, `u ∈ J°`. That this Lie algebra has type `E₆` is not proved. Its dimension is 78, its Killing form
  is nondegenerate, and it is negative definite on `Der(J)` (52) and positive definite on `J°` (26).
- **Equation (10)** is a homeomorphism that commutes with the group. "Riemannian symmetric space" is the statement that the metric
  `⟨P(x⁻¹)u, v⟩` is positive definite and invariant, that the group is transitive, and that `x ↦ x⁻¹` is an isometry with
  the only fixed point `1` and the derivative `-1` there. Smooth manifolds are not used.
- **Proposition 7.1.** The volume of a subset of `H₁^{2n+1}` is measured by the Lebesgue measure of the cone over it, which is the
  volume up to the factor `2n + 2`. `reeb_global` shows in addition that the flow preserves the form, so it consists of
  isometries.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

- **Lemma 8.1 was false as stated.** Definition 8.1 asked for two graphs on the same vertices, without a condition on their edges
  and on `p` and `q`. If the two graphs have a common edge `ab`, the path `a, b, a` with `p = q = 1` is bicolored and is
  its own reverse (`reverse_false_common_edge`). If `p = 0` or `q = 0`, the path has one color, and so has its reverse
  (`reverse_false_one_color`). The lemma holds if the graphs have no common edge and `p, q ≥ 1`
  (`reverse_not_bicolored`), for all numbers of steps of the reverse path. For graphs without a common edge the reverse
  is bicolored if and only if `p = 0` or `q = 0` (`reverse_bicolored_iff`). Definition 8.1 now has both conditions, and
  Lemma 8.1 gives the reason: the first step of the reverse is an auxiliary edge.
- **Definition 8.1**, wording: the title said "of Cartesian product type", and the text did not define this. The lemma does not
  need it. For the graphs on `V × W` whose principal edges change the first coordinate and whose auxiliary edges change
  the second, the edge sets are disjoint, and the lemma holds for `p, q ≥ 1` (`reverse_not_bicolored_product`). These
  words are no longer in the title of the definition or in Table 5.
- **Definition 1.2, Proposition 1.1 and Lemma 3.1** need `n ≥ 2`, which the paper did not say. For `n = 1` the orbits are curves in
  `ℂH¹`, and every regular curve there is a Hopf hypersurface (`hopf_of_dim_one`), against the statements that `HR` and `M_r`
  are not Hopf. The proof of Proposition 1.1 takes a unit vector in the space `𝔳` of dimension `2n - 2`, which is zero for
  `n = 1`. Definition 1.2, which defines the `M_r` of Proposition 1.1, and Lemma 3.1 now state the condition.
- **Definition 1.2 and Lemma 3.1** spoke of closed subgroups. The subgroups have to be connected: the Heisenberg group together
  with the powers of one dilation is a closed subgroup of codimension one, and each of its orbits consists of infinitely many
  horospheres. And the family has one parameter only up to isometry (`eqd_orbit`). Both are now said. The example is not
  formalized.

No other statement that is formalized here is false.

## Not formalized

- Lemma 3.1: the closed subgroup theorem, by which a connected closed subgroup of `AN` is given by its Lie algebra.
- Lemma 9.1: the list of the symmetric spaces of rank one, a citation of Cartan's classification, and the relation to the Hopf
  fibrations.
- Remark 2.1, the numerical example and the last sentence, the comparison with the classes of isometries.
- Section 4.1: the exponential decay of the spectral density and its comparison with other densities. The first is
  `norm_Gamma_sq_isEquivalent` in [`ShadowTokens`](../ShadowTokens/README.md).
- Remark 4.1: the space `S_{1/2}` on `Γ₀(4)`, and on `Γ₀(576)` with the primitive character modulo 12, a citation of Serre
  and Stark; and the central charges -26 and 26.
- Proposition 5.1, the end of its proof: that `1/2` and `3/2` are the lowest weights of the two halves of the oscillator representation. The
  weights are `lowest_weights` in [`TwoApparatuses`](../TwoApparatuses/README.md).
- Definition 6.1 and Table 4 for `ℝ`, `ℂ` and `ℍ`, except for the dimensions, and the compact duals.
- Definition 7.1: that the condition on the tensors is equivalent to a Kähler cone.
- Proposition 7.1: the sentence in brackets on compact Sasakian manifolds, a citation.
- Remark 9.1, the dual space `𝕆H²`.
- The framework readings and Table 5.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
