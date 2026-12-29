# The Weight-Four Datum in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Weight-Four Datum: The cyclic Jacobi
obstruction in the traceless Albert carrier* ([`weight-four-datum/shadow-weight4.tex`](https://github.com/johnzfitch/weight-four-datum)).

The statements on the Albert algebra, on the cyclic tensor `𝒪` and on its three channels are proved, with Theorems
5.3, 5.5, 7.1, 7.2, 7.3 and H.2 and Proposition 7.4 among them. The proofs use no classification and no highest
weights: the channels are eigenspaces of explicit operators, and what the paper takes from Schur's lemma and from
tables is proved as an identity between these operators. The commutant (4) and the irreducibility of the channels
**26**, **273** and **1053** are proved too. The irreducibility of the **1274** and the highest weights are proved in
the library [`AlbertModules`](../AlbertModules/README.md). The
Heisenberg vertex algebra of Definition 3.1 is constructed, with `c = 26` and the cubic primary `W_d` of
Proposition 3.1. Lemma 4.1 is proved for given fields `X`, `A`, `B`. Both parts of (O2) are proved: over `ℝ` the sharp
lower bound is `η ≥ -2`, and over `ℂ` the intersection is not empty. The carriers with the fields `X`, `A`
and `B` are not constructed. `CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

`J = H₃(𝕆)` is `Albert`, with the Jordan product `x * y` and the trace form `inner ℝ x y`. `V` is its traceless
part, `f4` is `Der(J)` with the form `⟨D, E⟩_rt`, `T` is `𝔣₄ ⊗ V`, `dd a b` is `D_{a,b}`, `curv a b` is `𝒜(a, b)`.
All theorems are in the namespace `WeightFourDatum`.

| Paper | Lean | File |
|---|---|---|
| Section 2.1, the Albert algebra and its derivations | `Oct`; `Albert`, `Albert.cubic`; `Albert.range_toMatrix`, `Albert.toMatrix_mul`; `Albert.D_mul`; `f4`, `dd`, `inner_dd_self`, `finrank_f4`, `killing`; `norm3_onV`, `cubic_unique`; `dd_real`, `dd_ne_commutator`, `freudenthal` | `Octonions.lean`; `Albert.lean`; `MatrixModel.lean`; `InnerDer.lean`; `Derivations.lean`; `CubicForm.lean`; `Identities.lean` |
| (1) and (2), the two branchings, with the summands as eigenspaces | `projectors`, `finrank_channels`, `finrank_T`; `sup_La`, `finrank_La`; `channels_invariant`; `irreducible_channels`, `irreducible_La`, `irreducible_V`, `irreducible_f4` | `Channels.lean`; `Domain.lean`; `SchurForm.lean`; `Irreducible.lean` |
| Lemma 2.1 (The two appearances of **1053** are the same irrep); the highest weight is in `AlbertModules` | `same1053`; `Weyl.label_1053`, `Weyl.dimensions` | `Branching.lean`; `Weyl.lean` |
| Lemma 2.2 (The diagonal **1053** is not the hook **1053**); the highest weight is in `AlbertModules` | `symSq_group_hom_eq_zero`; `symSq_hom_eq_zero`; `diag1053`, `finrank_Sy`, `casimir_Sy`; `Weyl.symSq_values` | `GroupHom.lean`; `Branching.lean`; `SymChannels.lean`; `Weyl.lean` |
| (3), the absorption map | `q`, `q_adjoint_q`, `q_surjective`; `Pi26_eq` | `Target.lean`; `Channels.lean` |
| (4), the commutant is spanned by the three projectors, and `Δ` generates it | `commutant`, `projectors_independent`, `commutant_adjoin` | `Commutant.lean` |
| (5), the cross operator | `cross`, `cross_eq`; `F4.cross_onT`; `killing` | `Target.lean`; `Vanishing.lean`; `Derivations.lean` |
| Definition 3.1 (Chiral cubic carrier), the Heisenberg vertex algebra `𝒲` | `IsHeisenberg`; `exists_heisenberg`, `exists_carrier_heisenberg` | `Heisenberg.lean`; `HeisenbergFock.lean` |
| Proposition 3.1 (Settled symmetric sector) | (i) `settled`; (ii) `central_charge`, `IsHeisenberg.virasoro`; (iii) `cubic_trace`, `invariant_form_eq_zero`; `cubic_primary`, `IsHeisenberg.omega_cubicState` | `Symmetric.lean`; `Heisenberg.lean` |
| Lemma 3.2 (Casimir eigenvalues from the Weyl vector) | `Weyl.weyl_vector`, `Weyl.casimir_table`, `Weyl.cross_values`; `sum_ev_ev`, `sum_lie_lie`; `cross_eq_casimir`, `casimir_channels`; `cross_cubic`; `Om_eq`, `Om_cubic` | `Weyl.lean`; `Derivations.lean`; `Branching.lean`; `Target.lean`; `Domain.lean` |
| Remark 3.1 | not formalized (commentary) | |
| Remark 3.2 (13 = h + 1 and the alcove wall) | `Weyl.rho_values`, `Weyl.thirteen_dvd`, `Weyl.thirteen`, `Weyl.thirty_nine` | `Weyl.lean` |
| Proposition 3.3 (Channel projectors) | `projectors`, `isProj_Pi26`, `isProj_Pi273`, `isProj_Pi1053` | `Channels.lean` |
| Remark 3.3 (Restriction to `ker q`) | `projectors_ker`, `ker_q` | `Channels.lean` |
| Definition 4.1 (Weight-four datum), as a class modulo `L_{-1}U` | `classMap` | `TwoFields.lean` |
| Lemma 4.1 (Composite and descendant span), first sentence | `composite_span`, `no_other_channel`, `no_1053`, `no_273`; `composite_commutator`; `finrank_S324`, `casimir_S324` | `CompositeSpan.lean`; `SymSquareV.lean` |
| Lemma 4.1, the **273** occurs for `B ≠ 0`; without `B` the **52** does not occur | `no_52`, `span_minimal`, `transl_B_mem`, `transl_B_ne_zero`; `VertexAlgebra.eq_zero_of_transl_eq_zero` | `CompositeSpan.lean`; `VertexFormulas.lean` |
| Lemma 4.1, the exact content for the carriers of Theorem 5.3 of the companion paper, `c ≠ -6` | `span_exact`; `span_maps_equivariant`, `transl_B_equivariant`, `prod_three_S324` | `ExactSpan.lean` |
| Lemma 4.1, second sentence, and Proposition I.1 (ii), (iii): `A × X → 26 ⊕ 273 ⊕ 1053`; `A × A` has no **273** and no **1053** of `𝔣₄ ⊗ V` | `mixedAX`, `range_mixedAX`, `mixedAX_equivariant`; `diagSpan`, `diag_no_other_channel`, `diag_no_1053`, `diag_no_273`; `HasCasimir.hom_symF`, `HasCasimir.hom_altF` | `DiagonalProducts.lean` |
| Definition 5.1 (Cyclic Jacobi tensor) | `Ob` | `Cyclic.lean` |
| Lemma 5.1 (Alternation) | `ObAlt`, `ObL`, `ObL_wedge`; `F4.onT_Ob`; `ObL_lieL`; `ObL_onL` | `Cyclic.lean`; `Vanishing.lean`; `Branching.lean`; `SchurForm.lean` |
| Lemma 5.2 (The absorbed channel vanishes) | `q_Ob`; `D_cyclic` | `Cyclic.lean`; `InnerDer.lean` |
| Theorem 5.3 (Cyclic Jacobi obstruction target) | `schur_form`; `map_ObL_channels`, `norm_ObL_channels` | `SchurForm.lean`; `Domain.lean` |
| Lemma 5.4 (Channel weights from one scalar) | `weights_Ob` | `Rayleigh.lean` |
| Theorem 5.5 (Abstract obstruction is nonzero) | `range_ObL`; `ker_ObL`, `range_projected`; `witness_moments`, `witness_weights`; `witness_eta`, `projected_ne_zero` | `Cyclic.lean`; `Domain.lean`; `Witness.lean`; `SchurForm.lean` |
| Remark 5.1 | not formalized (commentary) | |
| Remark 5.2 (Domain form of `d₂₇₃`) | `domain_form` | `Domain.lean` |
| Lemma 6.1 (First moment vanishes; slaving) | `moment_tmul`, `slaving` | `Rayleigh.lean` |
| Lemma 6.2 (Rayleigh range, weights, and floor) | `rayleigh`, `ray_mean` | `Rayleigh.lean` |
| Example 6.1 (Three witnesses) | `example_ray`, `example_weights` | `Witness.lean` |
| Remark 6.1 | `weights_mean`, `second_moment` | `Rayleigh.lean` |
| Theorem 7.1 (Cyclic reduction) | `cyclic_reduction`; `cyc_eigen`; `B_cyc` | `Reduction.lean`; `TwoFields.lean` |
| Remark 7.1, the fields `X` and `A` alone are zero (with Theorem 4.2 of the companion paper *The Albert-Griess Carrier*, over `ℝ`) | `transl_A_eq_zero`, `datum_zero`, `no_carrier` | `NoCarrier.lean` |
| Theorem 7.2 (Hook concordance), and (6) | `BLambda_tmul`, `Bhook_tmul`, `range_BLambda`, `range_Bhook`; `energy_identity`, `hook_energies`; `hook_projected` | `Hook.lean`; `Witness.lean`; `SchurForm.lean` |
| Remark 7.2 | `hook_energies`; `exists_unique_factor` | `Witness.lean`; `Vanishing.lean` |
| Theorem 7.3 (Weight-four vanishing) | `weight_four_vanishing`, `exists_unique_factor`; last statement: `datum_vanishing` | `Vanishing.lean`; `TwoFields.lean` |
| Proposition 7.4 (The `A`-part and the `B`-part) | `two_fields`; `ObL'_injective`, `two_fields_1274`; `two_fields_iff` | `TwoFields.lean` |
| Problem 7.1 | open in the paper | |
| Remark 7.3 | not formalized; the formula for `D_{x,y} z` is `curvature_form` | `Identities.lean` |
| (O2), the lower bound for `η` | `eta_lower`, `eta_lower_sharp`, `eta_range` | `LowerBound.lean` |
| (O2), the intersection over `ℂ` | `complex_grassmannian`, `channels_complex` | `ComplexTriple.lean` |
| (O1), (O3) | open in the paper | |
| Appendix E, the identities for `x * y = (x ∘ y)°` and the curvature form | `star0_cube`, `star0_polar`, `curvature_form` | `Identities.lean` |
| Proposition H.1 (The norm of the cyclic tensor) | `norm_ObL_sq`, `adjoint_ObL_comp`, `norm_ObL_channels`; `D2_adjoint` (`κ₀ = ¾`); `witness_split` | `Domain.lean`; `TwoFields.lean`; `Eighth.lean` |
| Theorem H.2 (At least one eighth lies in the **273**) | `eighth`, `eighth_iff`, `eighth_sharp`, `grassmannian` | `Eighth.lean` |
| (7), and Steps 1 to 3 of the proof of Theorem H.2 | `formula_seven`, `moments_nonneg`; `exists_good_basis`; `exists_frame` | `Moments.lean`; `Eighth.lean`; `Frame.lean` |
| Appendix I, the products of weight four mode by mode, and Proposition I.1 (i), case by case | `weight_prod`, `skew_five`, `comp_w_comm`, `prod_zero_w`, `w_two_A_B`, `prod_zero_swap`, `diag_swap`, `diag_antisymm`; `composite_commutator` | `SpanModes.lean`; `CompositeSpan.lean` |
| Proposition I.2 (The datum as a double product) | `datum_eq`, `cyclic_descendant` | `SpanModes.lean` |
| Proposition I.3 (The content of the span) | `span_occur`; `prod_three_S324`, `span_exact` for `c ≠ -6`; `prod_three_S324_critical`, `comp_S324_primary`, `span_324_dichotomy` for `c = -6`, the last with the irreducibility of `S324` as a hypothesis, which `AlbertModules` removes (`composites_324_dichotomy`) | `SpanAllCharges.lean`; `ExactSpan.lean` |

The other files contain tools: `Units.lean` (matrix units and traces), `Table.lean`, `UnitOctonions.lean` and
`DiagonalIdentity.lean` (a finite computation for Lemma 3.2), `Automorphisms.lean` (a maximum over the compact
group `F₄`), `Exterior.lean` (`Λ³V`), `Quartic.lean`, `SymSquare.lean` and `SymOperators.lean` (trace identities
and the operators on `𝔣₄`, for Lemma 2.2), `Block.lean`, `Stabilizer.lean` and `AlternatingForms.lean` (invariant
bilinear forms, for (4)), `VertexAlgebra.lean` and `VertexFormulas.lean` (the definition and the usual formulas, from
the Borcherds identity), `FieldProducts.lean` and `Reconstruction.lean` (a vertex algebra from generating fields that
are local to each other, for Definition 3.1), `EquivariantMaps.lean` (equivariant maps from `V`, `𝔣₄`, `Sym²V` and
`Λ²V`, by the Casimir operator, for Lemma 4.1) and `Trilinear.lean` (for Remark 7.1).

## Where the formal statement differs from the paper

- **`F₄` and `𝔣₄`** are the group of algebra automorphisms of `J` and the Lie algebra of its derivations. That
  `dim 𝔣₄ = 52`, that the `D_{a,b}` span it and that the root form is `-1/18` of the Killing form is proved. That
  they are the compact group and the simple Lie algebra of type `F₄` is not.
- **The channels.** **26**, **273**, **1053** in `𝔣₄ ⊗ V` are the eigenspaces of `Δ` for `-9`, `-3`, `1`, and
  **273**, **1053**, **1274** in `Λ³V` are the eigenspaces of `Ω` for `-6`, `-2`, `0`. The paper starts from the
  irreducible summands. That the two spaces are the direct sums of these eigenspaces, that `F₄` and `𝔣₄` map
  every eigenspace into itself, and that the dimensions are 26, 273, 1053 and 273, 1053, 1274 is proved. So is the
  irreducibility, over `ℝ`; for the **1274** it is in `AlbertModules` (`irreducible_La1274`).
- **The commutant (4).** The paper gets it from the list of irreducible summands and Schur's lemma. Here it is
  proved first, and the irreducibility follows from it. For an endomorphism `Φ` that commutes with `F₄`, the form
  `⟨Φ(X ⊗ a), Y ⊗ b⟩` at `a = b = 1 - 3E₁₁` is invariant under the stabilizer of `E₁₁`, and the forms with
  this property are known (`stab_form`). Subtracting a combination of `1` and `q* q` leaves a form that is alternating
  in `a, b`, and such a form is a multiple of the form of `Δ` (`alternating_form`).
- **Definition 3.1 and Proposition 3.1.** A Heisenberg vertex algebra on `V` is a vertex algebra with a linear map
  `h` from `V` such that `h_a(1) h_b = T(a, b) vac`, the other products `h_a(n) h_b` for `n ≥ 0` are zero, the `h_a`
  generate, and `vac ≠ 0`. The statements on `𝒲` are proved for every such vertex algebra, and one is constructed on
  polynomials. `W_d` is the state of the polarized cubic norm in the `h_a`. That it is not zero is proved too. The
  products of `W_d` with itself are not computed. The fields `X_a`, `A_D` and `B_u` of Definition 3.1 are not
  constructed. Where they are used, their products are hypotheses.
- **Another route for Lemma 3.2.** `(Δ + 9)(Δ + 3)(Δ - 1) = 0` is proved for the operator itself, from
  `(Δ + 3)(Δ - 1) = 5 q* q` (`cross_quadratic`). An automorphism reduces this to diagonal elements of `V`, and
  there it is a computation with integers for the pairs from a basis of `𝔣₄`, which the kernel checks (`Table.lean`).
  The table of `C₂` is computed from the root system, as in the paper. The formulas
  `C₂ = |λ + ρ|² - |ρ|²` and Weyl's dimension formula are the definitions of `Weyl.cas` and `Weyl.weylDim`; that the
  second gives the dimension of an irreducible module is not proved. That the first gives the Casimir value on every module with
  highest weight `λ` is `HasHighestWeight.casimir_eq` in `AlbertModules`.
- **Lemma 2.1.** Proved is what the paper uses: `𝒪` restricts to an isomorphism of `𝔣₄`-modules between the two
  channels **1053**, which are irreducible, and `C₂ = 32` on both. That the highest weight is `ω₁ + ω₄` is `lemma21` in
  `AlbertModules`. The
  trace argument of the paper is there as arithmetic (`Weyl.label_1053`), with the decompositions taken from the
  paper.
- **Lemma 2.2.** `Hom_{F₄}(Sym² 𝔣₄, 𝔣₄ ⊗ V) = 0` is proved for symmetric bilinear maps `𝔣₄ × 𝔣₄ → 𝔣₄ ⊗ V`, for the
  group and for the Lie algebra. The paper compares lists of irreducible summands. Here `C₂` is shown to have
  the values `0, 26, 40` on `Sym² 𝔣₄` and `12, 24, 32` on `𝔣₄ ⊗ V`. `Sym² 𝔣₄` is the space of symmetric operators
  on `𝔣₄`, and its eigenspaces have the dimensions 1, 324, 1053.
- **Lemma 4.1.** The span `M` is that of the vectors in the paper's proof: `X_a(-1) X_b`, `w(-1) w`, `w(-1) X_a`,
  `L_{-1}² X_a`, `L_{-1}² w`, `L_{-1} A_D` and `L_{-1} B_u`. The case `B = 0` is included. The hypotheses are the
  products `X_a(n) X_b` for `n ≥ 0` (`XProducts`), as in Theorem 5.3 of the companion paper. Then `M` is a sum of
  images of copies of `1`, `V`, `𝔣₄`, the **273** and a space `S324` of dimension 324, and the **273** is not needed
  for `B = 0`. With an action of `F₄`, every equivariant map from `M` to a representation on which the Casimir
  operator is a scalar other than `0, 12, 18, 24, 26` is zero, and for `B = 0` other than `0, 12, 18, 26`. So there is
  no **1053** in `M`, and no **273** if `B = 0`. The irreducibility of `S324` is proved in `AlbertModules`
  (`irreducible_S324`), and that of the **273** in `Λ²V` is proved in the library `AlbertCarrier` (`irreducible_273`).
- **Lemma 4.1, exact content.** `span_exact` has more hypotheses, all from Theorem 5.3 of the companion paper: `w` is
  conformal, `X`, `A`, `B` are injective of the weights 2, 3, 3, `A_D(2) X_a = X_{Da}` and `B_u(2) X_a = 0`. With the
  central charge `c` of that theorem and `c ≠ -6`, the vector `L_{-1}² w` is not zero and the maps from `V`, `𝔣₄`, the
  **273** and `S324` into `M` are injective, so the content of `M` is exactly `{1, 26, 52, 273, 324}`. How often `1` and
  **26** occur is not determined. That such carriers exist is not proved in Lean.
- **Proposition I.3 at `c = -6`.** `span_occur` has no condition on the central charge, so `1`, **26**, **52** and
  **273** always occur. For the **324** `span_324_dichotomy` leaves two cases, as the paper does: the composites from
  `S324` are all zero, or the map from `S324` into `M` is injective.
- **Lemma 4.1, second sentence, and Proposition I.1.** The paper speaks of summands. Lean speaks of equivariant maps
  from the span of the `A_D(1) A_E` to a representation with Casimir scalar `l`: they are zero unless `l` is one of
  `0`, `18`, `26`, `36`, `40`. Which of the possible summands occur in a carrier is open, in the paper too.
- **Proposition I.1 (i)** is not one Lean statement. There is one theorem for each exchange of two factors, and the
  vanishing of the products of weight one and of negative weight, which the paper gets from the grading, is a
  hypothesis of each. In the same way the second formula of Proposition I.2 has the products `F_{a,b}(k) X_c`,
  `k ≥ 2`, as hypotheses.
- **Remark 7.1.** The paper cites Theorem 4.2 of the companion paper, which is over `ℂ`. Here the statement is proved
  over `ℝ`. In the proof a right inverse from complete reducibility is replaced by a sum over an orthonormal basis.
  `no_carrier` says that `X = 0` and `A = 0` if the `X_a` are primary of weight 2 and the `A_D` have weight 3. The paper
  uses Lemma 5.2 of the companion paper for `X = 0`, with `X_a(1) X_b = X_{a*b} + m T(a, b) ω`. Here that product is not
  assumed, and the proof uses the relation for `X_a(0) X_b` once more.
- **(O2).** The lower bound is for the real space `V`: `η ≥ -2` for linearly independent `a, b, c`, equivalently
  `w₂₇₃ ≤ ¾ M₀`, with equality for `a = diag(0, 1, -1)` and `b`, `c` with one entry `1` and `u` (an imaginary unit) in
  the same place. The paper proves the bound for orthonormal `a, b, c` from Lemma 6.2. Here the frame of Theorem H.2
  is used, with another combination of the moments (`formula_lower`). With Theorem H.2 the values of `η` are exactly
  the interval `[-2, ½]`. Over `ℂ` there are linearly independent `x, y, z` in `ℂ ⊗ V` with `x ∧ y ∧ z` in the
  **1274**, so the intersection is not empty. They are the example in the paper; that weight vectors for the three
  weights have this property in general is not formalized. The dimension of the intersection is not determined.
- **Theorem 5.3.** The scalars are `α = √(3/2)` and `β = √(1/2)`, for the identifications of the channels of the
  same name by the equivariant isometries `φ` and `ψ` of `schur_form`. The proof is a computation of the norm and
  does not use Schur's lemma.
- **Theorem 5.5.** The moments of the witness are computed with the paper's formula for `M₁`, from the products in
  `J` and not from double commutators. `im 𝒪 = ker q` does not use the witness: preimages are written down
  (`Cyclic.lean`). In the same way the image of the hook part in Theorem 7.2 comes from a formula
  (`Hook.lean`) and not from the energies, which are proved too.
- **Lemma 6.2** assumes `𝒜(a, b) ≠ 0` and `c ≠ 0`, without which `r` is not defined. The bound `r ≤ 1` is proved with
  the Cauchy-Schwarz inequality and not with the weights of `V`. The floor `1/24` is attained exactly for `r = 1`.
- **Theorem 7.1 and Theorem 7.3, last statement.** A vertex algebra is given by its products `a_(n) b`, the vacuum
  and the Borcherds identity, over `ℝ`. If `X_a(0) X_b - A_{D_{a,b}}` lies in `L_{-1}U` for all `a, b`, then the
  class of `(A_D)_(0) X_c` in `U/L_{-1}U` is zero on `273 ⊕ 1053` and equals `Y'(Dc)`. That the cyclic sum of the
  datum is zero in this quotient, which Theorem 7.1 assumes, follows here from the Jacobi identity. No grading is
  used, and the paper's `Q₄ = V₄/L_{-1}V₃` is replaced by `U/L_{-1}U`. For a vector of weight 4 in a graded `U` it
  is the same to be zero in either quotient, since `L_{-1}` raises the weight by one. In Theorem 7.1 (i) the whole
  class is zero on the image of the alternating part, and (ii) says that the cyclic sum of `Y ∘ σ` is zero if and
  only if `Y ∘ σ^Λ = 0`, for every linear `Y`. The symbol `σ` is `B` in Lean. By the paper's Remark 7.1 the datum of a graded carrier with the
  fields `X` and `A` alone is zero, so there both theorems say little; Proposition 7.4 is the statement for the
  carriers with a field `B`.
- **Proposition 7.4** does not assume an action of `F₄` on `U`, nor that `X`, `A`, `B` are equivariant. The proof
  does not use them. `𝒪'` is injective because `-9` is not an eigenvalue of `Ω`.
- **Proposition H.1** is proved as `𝒪* 𝒪 = -¼ Ω`, from the symmetries of `⟨D_{a,b}, D_{c,d}⟩`. The constant
  `κ₀ = ¾` is not needed for it and is proved separately.
- **Theorem H.2** has the paper's proof, with two changes. The frame is found by maximizing `T(p, g y)` over the
  automorphisms `g` that fix `a`, and not with the transitivity of `Spin(9)`. The quadratic form in Step 3 is
  written as a sum of three squares, where the paper uses the signs of its characteristic polynomial.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

- **Theorems 7.1 and 7.3** spoke of the primary quotient `Q₄`, which was not defined. The proofs use only that it is
  a quotient of `V₄` in which the image of `L_{-1}` is zero. Theorem 7.1 now says `Q₄ = V₄/L_{-1}V₃`, where `V_n` is
  the space of weight `n`.
- **Theorem 7.1** had an assumption that is not needed if `λ(b, c) = A_{D_{b,c}}`: the mode identity alone then implies
  that the cyclic sum of the datum is an `L_{-1}`-descendant (`cyclic_reduction`). The paper did not say so. The
  assumption is still there, because with a field `B` it does not follow in this way, and the proof now says so.
- **Lemma 4.1** said that the composites and descendants span exactly the content `{1, 26, 52, 324}`, and that `X × X`
  sources no **273**. This is false. For the fields `X` and `A` alone the mode identity forces `L_{-1} A_D = 0`, so the
  **52** does not occur (`no_52`). With a field `B ≠ 0` in the **273** of weight three the composites contain the
  vectors `L_{-1} B_u`, which are not all zero, so the **273** occurs (`transl_B_mem`, `transl_B_ne_zero`). The lemma
  now counts `B` among the generators and says that the content is contained in `{1, 26, 52, 273, 324}`, and that the
  **273** in `X × X` consists of the `L_{-1} B_u`. Its proof is changed in the same way.
- **The proof of Theorem 7.1** used Lemma 4.1 to exclude the **273** and the **1053** from the descendants. With a
  field `B` the descendants contain a **273**, and the conclusions do not need this step (`cyclic_reduction`). The proof now uses only that the
  datum depends on `D_{a,b} ⊗ c` and that its cyclic sum is a descendant. The statement is unchanged.
- **Definition 3.1** described fields `X_a` of weight two and `A_D` of weight three, where `A_{D_{a,b}}` is the
  antisymmetric part of `X_a(0) X_b`. With `X_a(1) X_b = X_{a*b} + m T(a, b) ω` such fields are zero (`no_carrier`). The
  definition now has the field `B` of Proposition 7.4: the antisymmetric part is `A_{D_{a,b}} + B_{π(a ∧ b)}`.
- **Remark 7.1** said that without `B` the datum is zero. More is true: `X` and `A` are zero (`no_carrier`). The remark
  now says this, with a proof.
- **Proposition 3.1** did not define "leading normalization `κ₂ = 1`", "consistent" and "fourth-order anomaly". It now
  says `h_a(1) h_b = κ₂ T(a, b) vac`, that `W_d` is primary, and that the anomaly is `ω_(3) W_d`.
- **Problem (O2)** asked for the sharp lower bound of `η` and for the intersection over `ℂ`. Both are answered here: the
  bound is `-2` (`eta_lower`, `eta_lower_sharp`), and the intersection is not empty (`complex_grassmannian`). The item
  is now marked as resolved and has the answers with proofs.

## Not formalized

- The theorem of the highest weight and Weyl's dimension formula, which are not in Mathlib. So it is not proved that
  there is no third irreducible module of dimension 1053 (Lemma 2.1, last sentence); that Weyl's formula gives 1053 for
  two weights only is `weylDim_eq_1053` in `AlbertModules`. The highest weights of the channels
  and the irreducibility of the **1274**, the **324** and the **1053** in `Sym² 𝔣₄` are in `AlbertModules`.
- The fields `X_a`, `A_D` and `B_u` of Definition 3.1.
- In Proposition I.3, whether the **324** occurs in `M` for `c = -6`. The paper leaves this open too. What the products
  `A_D(0) X_c` and `A_D(1) A_E` are in a carrier (Problem 7.1, (O3)) is open.
- In Remark 7.1, that the weights of `X` and `A` are forced to be 2 and 3. The paper cites the companion paper for it.
- That vertex algebras as in Proposition 7.4 and `span_exact` with nonzero fields exist (Theorem 5.3 of the companion
  paper), Problem 7.1, and the open problems (O1) and (O3).
- Remarks 3.1 and 5.1, which are commentary, Remark 7.3 except for its formula for `D_{x,y} z`, and the numerical
  residuals of Appendices C and G.
