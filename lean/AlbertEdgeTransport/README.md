# Exactly Three Channels Generate F₄-Equivariant Pair Transport in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Exactly Three Channels
Generate F₄-Equivariant Pair Transport, and Invariant Scores Cannot See Its Rotation: An Attention
Layer on the Albert Algebra* ([`albert-edge-transport/albert-edge-transport.tex`](https://github.com/johnzfitch/albert-edge-transport)).

The propositions, theorems, lemmas and corollaries that the paper proves (Sections 4 to 7 and Appendix
A.1) are proved, with the constructions of Sections 6 and 10. The forward map of the block is defined in
full, so Theorem 6.31 is a statement about the map of equation (6.1), and Proposition 7.1 one about its
version with fiber comparators (Algorithm 2 of Section 7.1). The results that the paper quotes are in
two other formalizations; the table says where. `CORRESPONDENCE.md` prints the Lean statements next to
the paper's statements.

The numbers are those of the PDF. The Albert algebra, `F₄`, the cone, the five channels and the
polar factor come from the library `AlbertPairChannels`; Proposition A.1 (1) to (3) uses the library
`GibbsChart`.

## Main results

| Result | Lean | File |
|---|---|---|
| the pair transport `Γ_c` integrates the three structure channels | `pair_transport` | `PairTransport.lean` |
| the mixed jet of an equivariant unit-normalized `Φ` with values in `Str₊(J)` has three coefficients | `jet_complete`, `jet_realized` | `JetComplete.lean` |
| the composite operator realizes all five channels, with its effective coefficients | `composite_coefficients`, `composite_complete` | `Composite.lean` |
| the canonical fixed-frame block, items (1) to (5) and the zero-gate limit | `block_spin_equivariant`, `block_permutation`, `block_jet_complete`, `block_curvature`, `block_certificates`, `block_zero_gate` | `BlockProps.lean` |
| a certificate survives a later map exactly when that map intertwines the defect map | `DefectInterface.fixed_interface`, `transported_interface` | `Defect.lean` |
| the jet edge and `Γ_c` differ at the bidegrees `(2,1)` and `(1,2)` | `jet_edge` | `JetEdge.lean` |
| the compact factor to fourth order | `quartic_compact`, `quartic_log` | `Quartic.lean` |

Tools for other files: the logarithm near the unit of a complete normed algebra, `logOne`, with
`log_exp_mul_exp` (`Calculus.lean`); two-variable jets `Jet11` (`Calculus.lean`) and `Jet3`
(`JetEdge.lean`); Taylor expansions `Tay` (`Quartic.lean`); `inStrP_exp_str`, the exponential of
`str(J)` lies in `Str₊(J)` (`StrExp.lean`); `J` as an instance of the general theory of `GibbsChart`,
`instEJ` and `frameOf` (`JordanInstance.lean`).

## Statements

*APC* stands for the library `AlbertPairChannels`, which formalizes the paper *Pair Channels, Polar
Transport, and the Generic Compact Stratum on the Albert Algebra*, and *OAG* for the separate project
[`operator-attention-gauge/lean`](https://github.com/johnzfitch/operator-attention-gauge), which formalizes *When Is Operator-Valued Attention
More Than Scalar Attention?*. The statements in these rows are quoted in the paper and are not proved
again here. Where they differ from the printed form is said in the README there.

| Paper | Lean | File |
|---|---|---|
| Definition 2.1 | APC: `J`, `tr`, `nrm`, `sharp`, `cross`, `P`, `F4`, `Om`, `StrP`, `V`, `strJ` | |
| Remark 2.2 | APC: the Gram matrix `gram`, Newton's identity `newton`; the rest not formalized | |
| Proposition 2.3 (quoted) | APC: `tr_cross`, `tr_cross_of_tr_zero` | |
| Theorem 2.4 (quoted) | APC: `ledger_isInternal`, `ledger_irreducible`, `five_channels`, `finrank_trilinear_J`, `trilinear_scalar`, `trilinear_symm`; Table 1: `table_V`, `table_J` | |
| Theorem 2.5 (quoted) | APC: `type_ledger`, `ker_moment`, `moment_adjoint`, `strEquiv`, `no_equivariant_transport` | |
| Section 2.2, the last sentence after Theorem 2.5 | `outside_structure_group` | `OffGeneric.lean` |
| Proposition 2.6 (quoted) | APC: `return_one`, `return_shape`, `return_rotation`, `return_273`, `return_324` | |
| Proposition 2.7 (quoted) | APC: `Biso1_tmul`, `Biso26_tmul`, `Biso52_tmul`, `bridge_one`, `bridge_shape`, `bridge_rotation`, `e_isometry` | |
| Proposition 2.8 (quoted) | APC: `reconstruction`, `radial_split`, `hasGradientAt_nrm`, `inner_vm_vm`, `vm_vm_self`, `contraction_one` to `contraction_four`, `peirce_triple`, `trace_L`, `trace_L_mul_L` | |
| Theorem 2.9 (quoted) | APC: `polar`, `scale_shape_rotation`, `dilation_split`, `Uc_map`, for `J` | |
| Proposition 2.10 (quoted) | APC: `symmetries`, `flat_iff` | |
| Theorem 2.11 (quoted) | APC: `parity`, for the units of a Banach algebra with an involution | |
| Theorem 2.12 (quoted) | APC: `mixed_jet`, `small_loop` | |
| Proposition 2.13 (quoted) | APC: `hol`, `basepoint`, `associator` | |
| Proposition 2.14 (quoted) | APC: `effects`, `moments_union` | |
| Definitions 2.15, 2.16 | APC: `IsLogChart`, `exists_logChart`, `logF_principal`, `Dlog`, `isOpen_Dlog` | |
| Proposition 2.17 (quoted) | APC: `cone_frame_bundle`, `transport_covariance`, `frameEquiv` | |
| Open problem 2.18 | not a theorem | |
| Proposition 3.1 (quoted) | APC: `Uc_map`, `class_functions_torus`; not the quotient by the Weyl group | |
| Theorem 3.2 (quoted) | APC: `generic_open_dense`, `generic_stabilizer`, `generic_pair_dims`, `pair_words_independent`, `pair_words_coordinates` | |
| Theorem 3.3 (quoted) | APC: `separation_invariants`, `separation_class`, `separation_kernel` | |
| Theorem 3.4 (quoted) | APC: `exists_fixed_frame`, `three_le_finrank_fixJ`, `rank_sub_le`, `exists_pair_copy`, `Uc_copy`, `Uc_commutes`, `class_of_sr`, `class_rank_le_two`, `stronglyRegular_generic`, `traces_are_coordinates`, `strong_centralizer`, `strong_fix` | |
| Remark 3.5 | not formalized | |
| Definition 4.1, Lemma 4.2, Proposition 4.3 (quoted) | OAG: `pathCurv`, `residual_eq_pathCurv`, `residual_zero_iff`, `gauge_reduction_iff` | |
| Remark 4.4 | not formalized | |
| Definition 4.5, Lemma 4.6, Theorem 4.7 (quoted) | OAG: `roleHol_biGauge`, `collapsedHol_not_covariant`, `starflat_tfae` | |
| Lemma 4.8 (quoted) | here in the form of the block: `gaugedEdge_curvature`, `gaugedEdge_holonomy`; OAG: `pathCurv_vertexGauge`, `holonomy_vertexGauge` | `Defect.lean` |
| Proposition 4.9 (quoted) | OAG: `pathCurv_leftOnly`, `pathCurv_leftOnly_flat`, `leftOnly_curved` | |
| Remark 4.10 | not formalized | |
| **Proposition 4.11** | `albert_role_leading`, `quartic_score` | `RoleLeading.lean`, with the logarithms in `Calculus.lean` |
| **Proposition 4.12** | `symmetric_moment` | `Selection.lean` |
| Remark 4.13 | not formalized | |
| **Definition 5.1** | `DefectInterface`, `DefectInterface.proj`, `DefectInterface.proj_isProj`; the two interfaces `strictInterface`, `peirceInterface` | `Defect.lean`, `Peirce.lean` |
| **Proposition 5.2** | `DefectInterface.closure` | `Defect.lean` |
| **Proposition 5.3** | `DefectInterface.fixed_interface`, `transported_certificate` | `Defect.lean` |
| **Lemma 5.4** | `transported_interface` | `Defect.lean` |
| Remark 5.5 | that an automorphism fixing the frame intertwines the interfaces: `interface_equivariant`; the two measured ratios are not formalized | `BlockProps.lean` |
| Remark 5.6 | not formalized | |
| **Proposition 5.7** | `peirce_compatibility` | `Peirce.lean` |
| Remarks 5.8, 5.9 | not formalized | |
| Equation (6.1), Algorithm 1 | `Gates`, `Fields`, `Routing`, `Fields.out`, `canonical_block` | `Block.lean`, with the parts in `BlockParts.lean` |
| **Corollary 6.1** | `trivial_channel`, `invariants_do_not_determine` | `Registers.lean` |
| Remark 6.2 | not formalized | |
| **Proposition 6.3** | `lane_diagonal`, `lane_proper`, `posSemi_iff` | `Peirce.lean` |
| Scope limitation 6.4 | not a theorem | |
| Section 6.5, the default score | `score`, `score_map` | `BlockParts.lean` |
| **Proposition 6.5** | `normalized_selection`, `aggregate_mem_Om` | `Selection.lean` |
| **Proposition 6.6** | `context_gates` | `Selection.lean` |
| Remark 6.7 | in `GibbsChart`: `softmax_is_gibbs`, `gibbs_diffeo` | |
| **Proposition 6.8** | `relative_spectrum`, `relative_spectrum_face` | `Residue.lean` |
| Remark 6.9, Design choice 6.10, Remark 6.11 | not formalized | |
| **Definition 6.12, Proposition 6.13** | `resid`, `residA`, `residX`, `resid_properties`, `resid_mixed` | `Residue.lean` |
| **Construction 6.14** | `IsLift`, `isLift_log`, `exists_lift`, `Gam` | `PairTransport.lean` |
| **Theorem 6.15** | `pair_transport`; the mixed derivative needs a continuous lift: `lift_continuity_needed` | `PairTransport.lean`, `LiftContinuity.lean` |
| **Lemma 6.16** | `mixed_two_jet`, `jet11_curves` | `Jets.lean` |
| **Corollary 6.17** | `hom_basis`, `jet_complete`, `jet_realized` | `JetComplete.lean` |
| **Lemma 6.18** | `ordering` | `Jets.lean` |
| Remark 6.19 | not formalized | |
| **Proposition 6.20** | `parity_off`, `generic_off`, `generic_off_structure` | `OffStructure.lean`, `OffGeneric.lean` |
| **Construction 6.21** | `Oo`, `Ohat`, `offStructure_action`, `Ohat_map`; the reversed order: `OoRev`, `offStructure_order` | `Composite.lean`, `BlockParts.lean` |
| **Theorem 6.22** | `composite_jet`, `composite_coefficients`, `composite_complete`, `compression_needed` | `Composite.lean` |
| Remark 6.23 | not formalized | |
| **Construction 6.24** | `GamJet`, `GamJet_mem`, `jet3_resid`, `jet3_residA`, `jet3_Gam`, `jet_edge`, `jet_edge_bidegrees`, `jet_edge_ordered` | `JetEdge.lean`, `StrExp.lean` |
| Design choice 6.25 | not a theorem | |
| **Construction 6.26** | `gaugedEdge`, `gauged_layer` | `Defect.lean` |
| Remark 6.27 | not formalized | |
| **Lemma 6.28** | `DefectInterface.gauge_interface` | `Defect.lean` |
| **Corollary 6.29** | `DefectInterface.certificate_transport` | `Defect.lean` |
| Remark 6.30 | not formalized | |
| Equation (6.3), the closure gate | `DefectInterface.gate_endpoints`, `DefectInterface.gate_eq_iff`, `DefectInterface.d_gate_eq_iff` | `Defect.lean` |
| **Theorem 6.31** | (1) `block_spin_equivariant`, `block_equivariant`; (2) `block_permutation`; (3) `block_jet`, `block_jet_complete`; (4) `block_curvature`; (5) `block_certificates`; equation (6.4) `block_zero_gate` | `BlockProps.lean` |
| Remarks 6.32 to 6.34 | not formalized | |
| **Proposition 7.1** | `associated_bundle_block`, `associated_bundle_spin` | `BlockProps.lean` |
| Remark 7.2 | not formalized | |
| Section 7.2, the two readouts of the triangle branch | `compact_readout`; `structure_readout`, for an element of `str(J)` | `Readout.lean` |
| **Lemma 7.3** | `holonomy_typing` | `Boundary.lean` |
| **Proposition 7.4** | `boundary_spectrum`, `boundary_blocks`, `boundary_cond`, `det_pair` | `Boundary.lean` |
| Remark 7.5 | not formalized | |
| **Proposition 7.6** | `common_spinor` | `Boundary.lean` |
| Remark 7.7 | not formalized | |
| Section 8.2, the residue of the minimal receiver-aggregate profile | `minimal_profile` | `Profile.lean` |
| Scope limitation 9.1 | not a theorem | |
| **Construction 10.1** | `calB_props`, `Ghat`, `blockMat`, `jet_extension` | `JetExtension.lean` |
| **Construction 10.2** | `edgeDiff`, `pathTensor`, `triangle_lift` | `Readout.lean` |
| Open problem 10.3, Design choice 10.4, Open problem 10.6 | not theorems | |
| Proposition 10.5 (quoted) | APC: `cov_free` | |
| **Proposition A.1** | (1) `gibbs_chart_jacobian`; (2) `polar_derivative_unit`, `polar_kernel_rank`, `polar_singular_vectors`, `polar_jacobian`, `polar_jacobian_discriminant`, `polar_jacobian_collision`; (3) `rank_two_exchange`; (4) APC: `effects`, `moments_union`; (5) `quartic_compact`, `quartic_log` | `Shortcuts.lean`, `Quartic.lean`, with the comparison to `GibbsChart` in `JordanInstance.lean` |
| **Lemma A.2** | `edge_convention`, `edge_convention_residual` | `Peirce.lean` |
| Remarks A.3, A.4 | not formalized | |

Theorem A of the introduction is Theorems 2.4, 2.5 and 2.12, Theorem B is Theorems 3.3 and 3.4,
Theorem C is Theorem 4.7, Lemma 4.8 and Proposition 4.9; these are quoted. Theorem D is Theorems 6.22
and 6.31, Proposition 5.3 and Lemma 6.28.

## Where the formal statement differs from the paper

**The groups, logarithms and jets.**

- `F4` is the automorphism group of `J`. `Spin(8)` is the stabilizer of the frame: the automorphisms
  `h` with `h e_i = e_i` for the three idempotents. The identification with the group `Spin(8)` is not
  formalized.
- `StrP` is the subgroup of the structure group that preserves the cone; `AlbertPairChannels` proves
  that it is the component of the unit. `InStrP A` says that the operator `A` is an element of it.
- The logarithm of `F₄` is that of a chart `B` with the properties of Definition 2.15 (`IsLogChart`);
  the theorems hold for every such chart. In Lemma 6.18 and in `Calculus.lean` the logarithm is the
  local inverse of `exp` at `0` in a complete normed real algebra.
- `mix f` is the mixed derivative `∂_s ∂_t f` at the origin. It has the value 0 where the derivative does
  not exist. The functions in these theorems are analytic at the origin (`an_Gam`, `an_Ohat`), so there it
  is the derivative. Remainders such as `O(ε⁴)` are statements
  about functions near zero (`Asymptotics.IsBigO`).

**Sections 4 and 5.**

- Proposition 4.11: `W` is the antisymmetric tensor `½ (a ⊗ b - b ⊗ a)`, and the Frobenius norm is
  `tr(A* A)` for the adjoint of the trace form.
- Propositions 5.2 and 5.3, Lemma 5.4, Construction 6.26, Lemma 6.28 and Corollary 6.29 are proved for
  modules over a commutative ring, and the closure gate over a field, not only for real vector spaces
  of finite dimension. The map `T` in Proposition 5.3(1) need not be invertible.
- Propositions 5.7, 6.3 and 7.4 and Lemma A.2 are proved for every Jordan frame, not only for the
  diagonal one.

**Section 6.**

- The block: `Fields.out` has a comparator `r_ij ∈ F₄` and moves every source datum to the fiber of the
  receiver, that is `v_j`, `κ_j`, the payload and the target, as Algorithm 2 does. For `r_ij = 1` it is
  the canonical block of equation (6.1) (`canonical_block`). For other comparators it is not the display
  (6.1) read literally, where `r_ij` stands only before the payload. The payload of the triangle branch
  is the sum of Algorithm 1, steps 9 and 11. The power `S̃^{g_s/2}` is `exp_J((g_s/2) log_J S̃)`, and
  the relative eigenvalues are the sorted list of the roots of `z ↦ N(κ - z q)`. The logarithm is
  defined to be `0` outside the chart, so the theorems on the block have no hypothesis on the context
  pairs; the map is the paper's if the context pairs of the receiver and of its sources lie in the
  chart.
- Corollary 6.1: proved are that the trivial channel is `⟨u, v⟩/√26` times the invariant tensor, that
  an invariant function is constant on the orbits, and that two pairs exist with the same invariants
  and class functions, with different compact factors and with different operators
  `P(q^{1/2}) P(K^{1/2})`.
- Proposition 6.3: `q ⪰ ε e` means that the multiplication operator of `q - ε e` is positive
  semidefinite; `posSemi_iff` identifies this with the closure of the cone. That `diag(100, 1, 1)` is
  not reached is stated for `ε ≥ 0`.
- Proposition 6.5: what the paper asks of a normalization is the structure `Normalization`; `softmaxN`
  is the example. In Propositions 6.5 and 6.6 the conditions on a permutation are asked of the one
  permutation in the conclusion. Proposition 6.6 is proved for every group that acts on the data and
  linearly on the messages.
- Proposition 6.8: the number of the scale-free logits is the dimension of `ℝ^r` modulo the multiples
  of `(1, …, 1)`, for the logarithms of the eigenvalues, and every positive triple (pair) of
  eigenvalues occurs.
- Construction 6.14: `IsLift` contains (L), (L₀), that the domain is stable under `F₄` and under the
  exchange, and that the values are derivations. `isLift_log` assumes a chart with `-B = B`.
- Lemma 6.16 is stated in charts: `M` is an open part of a normed space, and the unit of the group is
  a point of a normed space. Two continuous derivatives are enough, and the compactness of the group
  is not used. Corollary 6.17 asks the equivariance only where both pairs lie in the domain.
- Lemma 6.18 is stated for a complete normed real algebra, which covers the linear Lie groups. That
  the two products agree through degree three is the statement that the logarithms differ by `O(4)`.
- Proposition 6.20: *generic* is an explicit open dense set of pairs `(Π_V log q, Π_V log k)` in
  `V × V`. For the symmetric channel the condition is exactly `Π₃₂₄(u ⊗ v) ≠ 0`.
- Construction 6.21: the two orders of the factors are compared along `exp_J(s u)`, `exp_J(t v)` with
  the logarithm near the unit. That they are different operators for some pair in `Ω × Ω` is proved
  for nonzero gates, from one pair `u, v` with `[S₃₂₄, K₂₇₃] ≠ 0`.
- Construction 6.24: the difference of the two edges is given to total degree three, with remainder of
  degree four. The jet edge has no terms of the bidegrees `(2,1)` and `(1,2)` also for the three
  separate exponentials in any order (`jet_edge_ordered`).
- Theorem 6.31(3): the edge operator is followed along encoder fields with `h^Q_i = s u` and
  `h^K_j = t v`. Item (4) for the holonomy uses that all edges are invertible, which is proved. Item
  (1) is proved for the strict interface and for that of one Peirce view, and in `block_equivariant`
  for every interface that the group element intertwines.

**Sections 7 and 10 and Appendix A.1.**

- Proposition 7.1: no bundle is constructed. The change of the frames acts on the fields, the
  comparators and the targets, and the operators and the output are proved to change as stated. The
  laws for `B` and `E` hold for all `h_i` in `F₄`. Those for the targets and the output need that the
  reference interface is equivariant under the `h_i`, which is proved for `h_i` in `Spin(8)`.
- Section 7.2: the compact-only readout uses the logarithm of a chart of `F₄`. The splitting of the
  full readout is proved for every element `Z` of `str(J)`; the logarithm `Z` of a holonomy with
  values in `Str₊(J)` is not constructed.
- Proposition 7.4: the condition number is `‖A‖ ‖A⁻¹‖` for the operator norm of the trace form.
- Proposition 7.6: the isomorphism `J_{1/2}(p) ≅ f₄ / so(9)` is `z ↦ [L_p, L_z]`, with the complement of
  the stabilizer algebra in the place of the quotient.
- Construction 10.1: `Ĝ` is Mathlib's semidirect product, and the block matrices are operators on
  `V × V`.
- Construction 10.2: the edge maps are arbitrary linear maps of `J`. The last clause of `triangle_lift`,
  that the component in the channel `273` is not zero for some vertex field on a triangle, is not in the
  paper.
- Proposition A.1(2): the invariant operator metric is `tr(A* B)`, and the singular values are those of
  Mathlib (`LinearMap.singularValues`) for `D_q 𝒰(e, K)` on `E_off`. The logarithmic mean has the value
  `u` at `(u, u)`.
- Proposition A.1(5) is proved for the group of the units of a real Banach algebra with an involution,
  the setting of `parity`, for every local Cartan decomposition that is continuous at zero, and for
  the compact factor on `J` with the logarithm of a chart, for all `u, v ∈ J`.

**Proofs that are not the paper's.**

- Corollary 6.17: that the mixed derivative lies in `str(J)` is derived from `P(gx) = g P(x) g*` by the
  expansion to second order (`jet_mem_strJ`), without the Lie algebra of the group.
- Proposition 6.20, last claim: for the skew channel, a small skew logarithm of an automorphism is a
  derivation, and the derivations are the summand `52`.
- Proposition A.1(5): the coefficients are computed in a Banach algebra from the parity of the two
  factors, not in the free associative algebra by a script.
- `inStrP_exp_str`, that `exp` maps `str(J)` into `Str₊(J)`, is proved by a differential equation for
  `P(exp(tZ) x)`.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that. One
statement needed a hypothesis that was not printed, and two sentences needed an addition.

- **Theorem 6.15, the mixed derivative.** The paper asked only for the conditions (L) and (L₀), which
  do not say that the domain is a neighborhood of `(e, e)` or that the lift is continuous there. With
  both, the claim is proved (`pair_transport`), and the logarithm has both properties (`isLift_log`).
  Without continuity the claim is false (`lift_continuity_needed`): there are a lift `ξ` on a
  neighborhood of `(e, e)` with (L) and (L₀) and elements `u, v` of `V` such that, for
  `c = (0, 0, 3/4)` and every `s ≠ 0`, the map `t ↦ Γ_c(exp_J(s u), exp_J(t v))` is not continuous at
  `t = 0`. The lift is `Z + V(Z)` for `Z = Log 𝒰(q, k)`, where `V(Z)` is a derivation that commutes
  with `Z`, has `exp V(Z) = 1` and is chosen equivariantly and oddly in `Z`. The proof in the paper was
  right for the lift that it used, the local logarithm of Definition 2.15. Theorem 6.22 and
  Construction 6.24 use the same derivative and need the same hypothesis. The other claims of the
  theorem need only (L) and (L₀). The theorem now states both conditions. Section 6.8 assumes them for
  all jets and expansions at `(e, e)`, so also in Theorem 6.22 and Construction 6.24, and shows that
  such a lift is the local logarithm near `(e, e)`.
- **Proposition A.1(2)** said "which degenerates near a collision as
  `3¹² 4⁻²⁴ |∏ (log κ_i - log κ_j)|⁸`". The quotient of `J_pol` and this expression is
  `∏_{i<j} φ((log κ_i - log κ_j)/4)⁸` with `φ(y) = tanh y / y` (`polar_jacobian_discriminant`), and
  `0 < φ(y) < 1` for `y ≠ 0` (`tanhc_props`). So it tends to one exactly where all three eigenvalues
  collide (`polar_jacobian_collision`). Where only two collide the order of vanishing, eight, is right,
  but the constant is smaller: for `κ → (1, 1, e⁴)` the quotient tends to `(tanh 1)¹⁶ ≈ 0.013`. The
  paper now gives the expression for a collision of all three eigenvalues, and says that `J_pol` has the
  smaller constant where only two collide.
- **Section 6.8** called the domain of the lift only exchange-invariant. The third condition in (L) and
  the equivariance in Theorem 6.15 also need that it is invariant under `F₄`, as `IsLift` asks. The
  paper now says so.

## Not formalized

- **The measured values**: Remark 5.5, the figures, the tables of Sections 8, 9 and 12 and
  Appendix B, and the operation counts.
- **Remarks, design choices, scope limitations and open problems**, apart from the parts listed in the
  table.
- **Computations in the running text without a number**, apart from the rows of the table for
  Sections 2.2, 6.5, 7.2 and 8.2. Among them are the slopes of Section 7.3 and the face restriction of
  Section 8.3.
- **The variants** of Appendix A.2 and the moving-frame encoder of Open problem 2.18.
- **A logarithm chart of `Str₊(J)`** for the full structure-group readout of Section 7.2. The branch in
  the block uses the path curvature, as in Algorithm 1.
