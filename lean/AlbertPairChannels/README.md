# Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Pair Channels, Polar
Transport, and the Generic Compact Stratum on the Albert Algebra*
([`albert-pair-channels/albert-pair-channels.tex`](https://github.com/johnzfitch/albert-pair-channels)).

The propositions, theorems and corollaries of Sections 2 to 7 and Proposition D.1 are proved, except two
statements on the Weyl group of `F₄`: that the quotient `T/W` in Proposition 6.1(2) is an alcove, and the
polynomial ring in Corollary 6.2. Some results are proved in a special case or in the language of tangent
spaces; the section on the differences lists them. No statement had to be corrected. `CORRESPONDENCE.md`
prints the Lean statements next to the paper's statements.

The numbers are those of the PDF. The octonions, `H₃(𝕆)`, its torus and the conjugation of every
automorphism to the torus come from the library `RotationSeparation`. The general Euclidean Jordan
algebra of Lemma 4.2 and Section 5 is that of the library `GibbsChart`.

## Main results

| Result | Lean | File |
|---|---|---|
| `V⊗V = 1 ⊕ 26 ⊕ 52 ⊕ 273 ⊕ 324`; five pair-value channels | `ledger_isInternal`, `ledger_irreducible`, `five_channels` | `Ledger.lean`, `Channels.lean` |
| the type ledger: `273` and `324` have no transport into `str(J)` | `type_ledger` | `StructureAlgebra.lean` |
| polar factorization, for `H₃(𝕆)` and for every Euclidean Jordan algebra; small-loop expansion | `scale_shape_rotation`, `scale_shape_rotation_eja`, `small_loop` | `Polar.lean`, `GeneralPolar.lean`, `SmallLoop.lean` |
| generic pairs have the stabilizer `SU(3)`, generic triples the trivial one | `generic_stabilizer`, `generic_triple_stabilizer` | `GenericPairs.lean`, `Triples.lean` |
| invariant-matched transport separation | `separation_kernel` | `Separation.lean` |
| the ten pair words separate the orbit of a generic pair from every other orbit | `IsGeneric.pairWords_eq_iff` | `OrbitSeparation.lean` |
| the compact factor in a copy of `H₃(ℂ)` | `generic_Uc_iso`, `generic_Uc_angles`, `exists_Uc_copy`, `polar_charpoly` | `CopyIso.lean`, `CopyAngles.lean`, `PairCopy.lean`, `PolarSpectrum.lean` |
| any two copies of `H₃(ℂ)` in `H₃(𝕆)` are conjugate | `IsCopy.conj`, `copy_conj` | `CopyConj.lean` |
| ambient strong regularity is generic; centralizer of dimension ten | `stronglyRegular_open_dense`, `strong_centralizer` | `Stratum.lean`, `StrongCentralizer.lean` |

Objects for later use: `J`, `mk` (`Basic.lean`), `tr`, `nrm`, `sharp`, `cross`, `L`, `P`
(`Norm.lean`), `F4` (`Automorphisms.lean`), `Om`, `sqrtJ` (`Cone.lean`), `expJ` (`ConeExp.lean`),
`V`, `vm` (`Traceless.lean`), `DerJ`, `br` (`Derivations.lean`), `strJ` (`StructureAlgebra.lean`),
`Str`, `StrP`, `Uc` (`Polar.lean`), `chiN`, `FrameStab`, `coneFrameEquiv` (`StructureGroup.lean`),
`Uc_map` (`Separation.lean`), `phi`, `psi`, `act` (`ComplexCopy.lean`), `IsFrame`, `IsPrimitive`
(`Frames.lean`), `FrameAut` (`FrameBundle.lean`).

## Statements

| Paper | Lean | File |
|---|---|---|
| Definitions 2.1, 2.2 | `J`, `mat`, `tr`, `nrm`, `sharp`, `cross`, `L`, `P`, `F4`, `Om`, `sqrtJ`, `expJ`, `Str`, `StrP`, `StrP.nrm_eq`, `chiN`, `Str_eq`, `StrP_component`, `V`, `pi0`, `vm`, `DerJ`, `br`, `strJ` | `Basic.lean`, `Norm.lean`, `Automorphisms.lean`, `Cone.lean`, `ConeExp.lean`, `Polar.lean`, `StructureGroup.lean`, `Traceless.lean`, `Derivations.lean`, `StructureAlgebra.lean` |
| Proposition 2.3 | `sharp_mul_self`, `inner_sharp_self`, `inner_cross_self`, `newton`, `sharp_eq`, `tr_sharp`, `sharp_sharp`, `fundamental`, `nrm_P`, `jordan_identity`, `gram` | `Identities.lean`, `Quadratic.lean`, `Spectra.lean` |
| Remark 2.4 | not formalized | |
| Remark 2.5 | `d_eq`, `nrm_add_coe` | `Traceless.lean` |
| Proposition 2.6 | `shared_square` | `Frames.lean` |
| Proposition 2.7 | `tr_cross`, `tr_cross_of_tr_zero` | `Identities.lean` |
| Remark 2.8 | not formalized | |
| Proposition 2.9 | `reconstruction`, `radial_split`, `hasGradientAt_nrm`, `d_self`, `inner_vm_vm`, `vm_vm_self`, `eikonal_polarized`, `contraction_one` to `contraction_four`, `peirce_triple` | `Traceless.lean`, `Spectra.lean`, `Frames.lean` |
| Proposition 2.10 | `exists_frame`, `charpoly_L`, `charpoly_P`, `trace_L`, `trace_L_cube`, `det_P`, `charpoly_vm`, `nrm_eq_trace` | `Spectra.lean` |
| Remark 2.11 | not formalized | |
| Proposition 3.1 | `pair_constituents`, `trilinear_centralizer`, `trilinear_multiplicity_free` | `CompactPairs.lean`, with the proof in `Centralizer.lean` |
| Theorem 3.2 | `Pr`, `trace_Pr`, `finrank_R`, `ledger_isInternal`, `ledger_irreducible`, `ledger_end`, `ledger_hom_eq_zero`, `ledger_not_iso`, `sym_split`, `alt_split` | `Projectors.lean`, `Ledger.lean`, with the certificate in `Certificate.lean` and `Invariants.lean` |
| Remark 3.3 | not formalized | |
| Corollary 3.4 | `trilinear_scalar`, `finrank_hom_one`, `trilinear_symm`, `trilinear_alt` | `Channels.lean` |
| Corollary 3.5 | `five_channels`, `finrank_trilinear` | `Channels.lean` |
| Corollary 3.6 | `finrank_quartic`, `quartic_basis` | `Channels.lean` |
| Remark 3.7 | not formalized | |
| Proposition 3.8 | `invariant_ring` | `InvariantRing.lean` |
| Proposition 3.9, Appendix B | `fullEquiv`, `finrank_endJJ`, `endJJ_algebra`, `finrank_trilinear_J`, `finrank_return_J`, `sixteen`, `sixteen_basis` | `FullCarrier.lean` |
| Remark 3.10 | the choices are the maps of Appendix B | `FullCarrier.lean` |
| Remark 3.11 | the count `finrank_endJ` | `FullCarrier.lean` |
| Proposition 3.12 | `table_J`, `table_V`, `table_JJ`, `table_VV`, `finrank_table`, `frame_ladder`; for `F₄` `finrank_trilinear`, `finrank_trilinear_J` | `FrameCounts.lean`, `Channels.lean`, `FullCarrier.lean`, with the representations in `FrameTable.lean` and `FrameTypes.lean` |
| Remarks 3.13, 3.14 | not formalized | |
| Proposition 4.1 | `strJ_unique`, `finrank_strJ`, `strEquiv`, `mem_redStr`, `strJ_eq`, `finrank_redStr`, `no_equivariant_transport` | `StructureAlgebra.lean` |
| Lemma 4.2 | for every simple Euclidean Jordan algebra of rank at least two: `finrank_eq_of_isSimple`, `finrank_blk_eq_of_isSimple`, `trace_L_mul_L_eja`; the steps of the proof: `trace_mult`, `trace_L_sq_diag`; for `H₃(𝕆)`: `trace_L_mul_L`, `albert_trace_L_mul_L` | `GeneralTrace.lean`, `Derivations.lean` |
| Theorem 4.3 | `inner_moment`, `moment_unique`, `moment_eq`, `moment_adjoint`, `brT_adjoint`, `crossT_adjoint`, `ker_moment`, `ker_brT` | `Projectors.lean`, `Ledger.lean` |
| Remark 4.4 | not formalized (the values for `H₃(𝕆)` are in Theorem 4.3) | |
| Theorem 4.5 | `transport_maps`, `finrank_hom_str`, `type_ledger` | `StructureAlgebra.lean` |
| Proposition 4.6 | `finrank_homVV_str`; `finrank_triple`, `finrank_VV_to`, `alt_table`, `face_constituents`, `face_lifts`; `table_S`, `frame_lifts`, `frame_constituents` | `StructureAlgebra.lean`; `FaceTypes.lean`, `FaceProducts.lean`, `FaceCounts.lean`, `FaceLifts.lean`; `FrameCounts.lean` |
| Corollary 4.7 | `no_equivariant_transport` | `StructureAlgebra.lean` |
| Proposition 4.8 | `envelope_sym`, `envelope_so`, `envelope_sl` | `Channels.lean` |
| Remark 4.9 | not formalized | |
| Proposition 4.10 | `inner_AR`, `return_one`, `return_shape`, `return_rotation`, `return_273`, `return_324`, `coe_pi0_cross` | `Channels.lean` |
| Proposition 4.11 | `e_isometry`, `Biso1_tmul`, `Biso26_tmul`, `Biso52_tmul`, `bridge_one`, `bridge_rotation`, `bridge_shape` | `Channels.lean` |
| Remark 4.12 | not formalized | |
| Theorem 4.13 | `finrank_peirce`, `clifford`, `face_so9`, `der_split`, `spinor_module`, `frame_so8` | `Face.lean`, `FaceLadder.lean`, `FrameLadder.lean` |
| Proposition 4.14 | (1) `face_nrm`, `face_subset_frontier`; (2) `face_automorphisms`, `invariants_SO`; (3) `face_stabilizer`; (4) `relspec`, `relspec_all`, `face_relspec`, `face_relspec_all`, `face_relspec_scale`, `scale_free_count`; (5) `face_polarization` | `Face.lean`, `FaceSpin.lean`, `RotationGroup.lean`, `FaceSpectrum.lean` |
| Proposition 4.15 | `liftB_subalgebra`, `liftB_frame`, `liftB_minimal`, `liftB_positive` | `Face.lean` |
| Remark 4.16 | not formalized | |
| Proposition 4.17 | `finrank_endJ`, `frame_commutant` | `FullCarrier.lean`, `FrameCounts.lean` |
| Theorem 5.1 | for every Euclidean Jordan algebra: `coneStar`, `polar_eja`, `scaleLog`, `shape`, `scale_shape_rotation_eja`; for `H₃(𝕆)`: `polar`, `scale_shape_rotation` | `GeneralPolar.lean`, `Polar.lean` |
| Proposition 5.2 | for every Euclidean Jordan algebra: `associator_eja`; for `H₃(𝕆)`: `starJ`, `associator` | `GeneralPolar.lean`, `Polar.lean` |
| Remark 5.3 | not formalized | |
| Corollary 5.4 | for every Euclidean Jordan algebra: `dilation_split_eja`, with `jdet_P` and `jdet_coneStar`; for `H₃(𝕆)`: `dilation_split`, `albert_dilation_split` | `GeneralDeterminant.lean`, `Polar.lean`, `GeneralTrace.lean` |
| Remark 5.5 | not formalized | |
| Proposition 5.6 | for every Euclidean Jordan algebra: `symmetries_eja`, with the inverse `jinv`, `jinv_spec`, `coneInv`; for `H₃(𝕆)`: `symmetries` | `GeneralPolar.lean`, `Polar.lean` |
| Theorem 5.7 | `parity` | `Parity.lean` |
| Remarks 5.8 to 5.10 | not formalized | |
| Theorem 5.11 | `small_loop` | `SmallLoop.lean` |
| Corollary 5.12 | `three_halves` | `SmallLoop.lean` |
| Theorem 5.13 | `mixed_jet` | `SmallLoop.lean` |
| Remark 5.14 | not formalized | |
| Proposition 5.15 | `hol`, `basepoint` | `Polar.lean` |
| Remarks 5.16, 5.17 | not formalized | |
| Proposition 5.18 | `effects`, `moments_union` | `Polar.lean` |
| Remark 5.19 | not formalized | |
| Proposition 5.20 | `commute_iff_frame`, `flat_iff` | `ConeExp.lean`, `FrameBundle.lean` |
| Proposition 5.21 | `cone_homogeneous`, `coneEquiv`, `frameEquiv`, `cone_frame_bundle`, `coneFrameEquiv`, `transport`, `transport_covariance`, `finrank_derFrame`, `bundle_dimensions` | `FrameBundle.lean`, `StructureGroup.lean` |
| Remark 5.22 | not formalized (the covariance is `transport_covariance`) | |
| Definition 5.23 | `IsLogChart`, `logF`, `exists_logChart`, `logF_principal`, `exists_logChart_principal` | `LogChart.lean`, `PrincipalLog.lean` |
| Definition 5.24 | `Dlog`, `isOpen_Dlog`, `logF_Uc`, `Dlog_map`, `flat_mem_Dlog` | `LogDomain.lean` |
| Remarks 5.25, 5.26 | not formalized | |
| Proposition 6.1 | (1) `Uc_map`; (2), without the alcove: `isConj_torF_iff`, `conj_mul_torusF`, `class_functions_weyl`, `class_functions_torus`, `class_of_Uc`, `class_rank_le_four` | `Separation.lean`, `WeylConj.lean`, `ClassTorus.lean`, with the Lie algebra of the torus in `TorusGenerator.lean` (`range_torGen`) |
| Corollary 6.2, only the restriction to the torus | `exists_AdJ_eq_torGen`, `invariant_eq_of_torGen`, `trPow_AdJ`, `trPow_smul`, `trPow_torGen` | `LieTorus.lean` |
| Theorem 6.3 | pairs: `generic_open_dense`, `generic_ae`, `generic_stabilizer`, `pathConnected_SU3`, `generic_pair_dims`, `witness_two`, `pair_words_independent`, `pair_words_coordinates`; triples: `generic_triples_open_dense`, `generic_triple_stabilizer`, `witness_one`, `triple_words_independent`, `triple_dims` | `GenericPairs.lean`, `Torus.lean`, `Complement.lean`, `Witness.lean`, `Triples.lean`, with the words in `Words.lean` |
| Remark 6.4 | not formalized | |
| Remark 6.5, the separation of the orbits, for the pairs in which one element has three distinct eigenvalues | `pairWords_separate`, `pairWords_separate'`, `pairWords_eq_iff`, `IsGeneric.pairWords_eq_iff`; the normal form of the other element: `exists_normal_form` | `OrbitSeparation.lean` |
| Theorem 6.6 | `separation_invariants`, `separation_class`, `separation_kernel`, `exists_separated_pair` | `Separation.lean` |
| Remark 6.7 | not formalized | |
| Corollary 6.8 | `finrank_fix_roots`, `ker_sub_eq`, `rank_sub_le`, `rank_sub_eq_iff_roots`, `rank_sub_eq_iff_SU3` | `FixedFrame.lean` |
| Corollary 6.9 | `genPos_open_dense`, `probes_der`, `genPosS_open_dense`, `probes_str`, `strAnn_invertible`, `strAnn_conj` | `Probes.lean`, `StructureStab.lean` |
| Remarks 6.10, 6.11 | not formalized | |
| Display (6.1) | `phi`, `psi`, `sq_eq`, `actF`, `act` | `ComplexCopy.lean` |
| Proposition 6.12 | `derEquiv`, `centralizer_h`, `centralizer_H`, `generic_pair_factors`, `Uc_commutes`, `log_Uc_mem`, `cenDer_finrank` | `Decomposition.lean`, `PairFactor.lean` |
| Remark 6.13 | not formalized | |
| Proposition 6.14 | `act_phi`, `act_psi`, `HasSpec.charpoly`, `polar_charpoly`, `finrank_fix_eq_three_iff`, `charpoly_Ad`, `weights_finrank`, `weights_criteria`, `weights_torus` | `ComplexCopy.lean`, `ModelSpectrum.lean`, `PolarSpectrum.lean`, `AdjointSpectrum.lean`, `WeightSplit.lean` |
| Theorem 6.15 | (1) `exists_pair_copy`, `fixStab_generic`, `fixStab_iso`; (2) `generic_Uc_iso`, `polar_factor`, `Uc_copy`, `exists_Uc_copy`; (3) `generic_Uc_angles`, `polar_charpoly`; (4) `exists_copy_mem`, `copy_conj`, `IsCopy.conj`, `IsCopy.exists_conj`, `IsCopy.injective`, `IsCopy.range_conj`, `IsCopy.Uc_conj`, `IsCopy.polarEig`, `exists_pair_copy`, `Uc_copy`, `exists_Uc_copy`, `polar_charpoly` | `PairCopy.lean`, `PairFactor.lean`, `CopyIso.lean`, `CopyAngles.lean`, `CopyConj.lean`, `PolarSpectrum.lean`, with the copy in `ComplexCopy.lean` |
| Remark 6.16 | not formalized | |
| Corollary 6.17 | `polar_minpoly`, `polar_poly_mem`, `polar_closure_mem`, `polar_trace_recurrence`, `polar_log_mem`, `polar_logF_mem` | `PolarSpectrum.lean`, `LogPolynomial.lean` |
| Definition 6.18 | `StronglyRegular` | `AdjointSpectrum.lean` |
| Remark 6.19 | not formalized | |
| Corollary 6.20 | `class_of_sr`, `class_rank_le_two`, `trace_rank_le_two`, `trace_relations` | `ClassAngles.lean`, `ClassRank.lean`, `TraceRelations.lean` |
| Proposition 6.21 | for `F₄`: `exists_fixed_coset`; for every group, reduced to the maximal torus theorem: `exists_fixed_coset_iff`, `exists_fixed_coset_of_conj` | `ClassTorus.lean`, `MaximalRank.lean` |
| Theorem 6.22 | `exists_fixed_frame`, `fixJ_subalgebra`, `three_le_finrank_fixJ` | `FixedFrame.lean` |
| Lemma 6.23 | `mem_zDer_act`, `finrank_zDer`, `ten_le_finrank_zDer`, `stronglyRegular_iff_ten`, `stronglyRegular_iff_rank`, `stronglyRegular_iff_minors`, `zDer_split`, `minorSum_analytic`, `stronglyRegular_open_dense` | `AdjointSpectrum.lean`, `Minors.lean`, `StrongCentralizer.lean`, `Stratum.lean` |
| Remark 6.24 | not formalized | |
| Theorem 6.25 | `det_one_add_Uc`, `det_one_add_Uc_cos`, `e24_Uc`, `e24_Uc_sin`, `e24_Uc_real`, `e24_eq_esymm`, `e24_eq_deriv`, `e24_ne_zero_iff`, `stronglyRegular_iff_scalar` | `RegularityTest.lean` |
| Remark 6.26 | not formalized | |
| Corollary 6.27 | `trace_Uc_pow`, `polar_psum_rec`, `trace_Uc`, `trace_Uc_pow_poly` | `RegularityTest.lean`, `TraceAlgebra.lean` |
| Proposition 6.28 | `class_map_rank` | `ClassCeiling.lean` |
| Remark 6.29 | not formalized | |
| Theorem 6.30 | `Uc_analytic`, `regFun_witness`, `regFun_analytic`, `stronglyRegular_of_regFun`, `stronglyRegular_generic` | `AnalyticPolar.lean`, `Stratum.lean` |
| Remark 6.31 | not formalized | |
| Corollary 6.32 | `ceiling_attained`, `traces_are_coordinates` | `ClassCeiling.lean`, with the witness in `ClassCurve.lean` and `ClassWitness.lean` |
| Remark 6.33 | not formalized | |
| Corollary 6.34 | `strong_centralizer` | `StrongCentralizer.lean` |
| Corollary 6.35 | `strong_fix` | `StrongCentralizer.lean` |
| Corollary 6.36 | `combined_fiber_words`, `combined_fiber`, `same_orbit_iff`, `fiberEquiv`, `combined_kernel`, `fiber_component`, `torPair_eq`, `card_torPair_inf` | `OrbitSeparation.lean`, `CombinedFiber.lean`, `FiberTorus.lean` |
| Remarks 6.37 to 6.40 | not formalized | |
| Proposition 7.1 | `cov_free`, `generators_gradient`, `finrank_covK` | `InvariantRing.lean` |
| Scope limitation 7.2, Remark 7.3 | not formalized | |
| Proposition 7.4 | `arity_stabilizer`, `arity_counts` | `Probes.lean` |
| Open problem 7.5 | not formalized | |
| Proposition 7.6 | `wordsN`, `card_wordIdx`, `arity_rank`, `arity_independent`, `arity_separation` | `ArityRank.lean`, with the words in `ArityWords.lean` and the certificate in `ArityCertificate.lean` and `ArityWitness.lean` |
| Proposition D.1 | `satA_jacobian`, `saturated`; the sparse witness of Appendix D: `sparse_witness` | `Saturated.lean` |
| Remark D.2 | not formalized | |

Theorem A of the introduction is Corollary 3.5 with Theorems 4.3 and 4.5. Theorem B is Theorems 5.7,
5.11 and 5.13. Theorem C is Theorems 6.6, 6.15 and 6.30 with Corollaries 6.32, 6.34 and 6.35.

## Where the formal statement differs from the paper

**The groups.**

- `F4` is the automorphism group of `J`, `FrameAut` the pointwise stabilizer `H` of the diagonal frame,
  `KF` the stabilizer of the primitive idempotent `E 2`. In the paper these are the groups `F₄`,
  `Spin(8)` and `Spin(9)`. The identification of `F4` and `FrameAut` with the groups of these names is
  not formalized for these groups. For its own model of `H₃(𝕆)` the library `GibbsChart` proves that the
  stabilizer of a frame is isomorphic to the spin group in eight dimensions and that the automorphism
  group is compact and connected. For the stabilizer of a primitive idempotent `face_stabilizer` proves
  that it is a path connected double covering of `SO(9)`. The stabilizer of a generic pair is identified
  with `SU(3)`.
- `StrP`, the paper's `Str₊(J)`, is the subgroup of the structure group that preserves the cone. The
  paper takes the identity component; `StrP_component` proves that the elements of `StrP` are those
  that are joined to the unit by a path in the structure group. The name `E₆₍₋₂₆₎` is not used.
- Lie algebras are given as spaces of derivations. That they are the Lie algebras of the groups is
  used only in the form that `exp D` is an automorphism for a derivation `D`.

**Section 3 and 4.**

- Proposition 3.12 and Proposition 4.6 for `H`: the eleven irreducible representations of `H` are
  written down (the trivial one, the derivations that vanish on the frame, the three Peirce spaces,
  the traceless symmetric tensors on them, and the kernels of the Jordan product of two of them), of
  the dimensions `1, 28, 8, 35, 56`. They are proved to be irreducible, of real type and pairwise
  not isomorphic. They are not named as half-spin modules.
- Proposition 4.6 for `K`: the four representations `1, 9, 16, 36` that occur in `str(J)` are proved
  to be irreducible, of real type and pairwise not isomorphic, and their multiplicities in the five
  constituents are given as dimensions of spaces of equivariant maps. That is all the counts need.
  The other constituents `44, 84, 126, 128` of `273` and `324` are not identified.
- Lemma 4.2: `J` is a Euclidean Jordan algebra in the sense of `GibbsChart`, with the trace form as its
  inner product (`TraceForm`). Every Euclidean Jordan algebra has this inner product, so the assumption
  excludes no algebra. The rank is at least two exactly if a frame has two members `k ≠ l`, and the
  theorems take such a frame. The Peirce dimension `d` is the dimension of the block `F.blk k l`;
  `finrank_blk_eq_of_isSimple` says that it depends neither on the frame nor on the pair `k, l`.
- Theorem 4.13: the spinor module is described by the Clifford relation, the formula of the spinor
  representation and irreducibility.
- Proposition 4.14(4): the number `r - 1` is the dimension of `ℝ^r` modulo the multiples of `(1, …,
  1)`, in the logarithms of the relative eigenvalues. The determinant of the rank-two algebra is
  `((tr x)² - tr x²)/2`. Positivity in a subalgebra (`PosIn`) means that the multiplication operator
  is positive definite on it.

**Section 5.**

- Theorem 5.1, Proposition 5.2, Corollary 5.4 and Proposition 5.6 are stated twice. The theorems with
  the ending `_eja` hold for every Euclidean Jordan algebra, in the setting of Lemma 4.2. There `q` and
  `K` are elements of the subtype `ocone J`, the group of automorphisms is `JAut J`, and
  `δ = (1/r) log det S` with the Jordan determinant `jdet` and the rank `r`. The theorems in `Polar.lean`
  are those for `J = H₃(𝕆)` with `F4` and `N`, so `δ = ⅓ log N(S)`; the later sections use them.
- `GibbsChart` has its own model `Albert` of `H₃(𝕆)`. `albert_trace_L_mul_L` and `albert_dilation_split`
  are the general statements for this model. An isomorphism between it and the `J` of this library is
  not given, so the theorems for `J` are proved separately.
- The proof of Corollary 5.4 uses `det (P(x) y) = (det x)² det y`, which the paper cites. `jdet_P` proves
  it for `x, y` in the cone, and this is the case that the corollary needs.
- Theorem 5.7 is stated for the group of the units of a real Banach algebra with an involution, not
  for every symmetric Lie group.
- The error terms `O(ε⁴)` are statements about functions near zero (`Asymptotics.IsBigO`).
- Definition 5.23 is the structure `IsLogChart`; the theorems hold for every such chart, and
  `exists_logChart` says that there are charts. That the weights have their values in `(-π, π)` is
  expressed by an operator norm less than `π`, and the principal matrix logarithm of an element of
  `F₄` is the only skew operator of norm less than `π` with this exponential (`logF_principal`).
- Proposition 5.21: the bundle is a bijection of `Str₊/H` with the set of the pairs of a point and a
  frame (`coneFrameEquiv`). It is not given the structure of a smooth bundle. The statement on the
  dimensions is one on Lie algebras.

**Section 6.**

- Proposition 6.1(2): the Weyl group is not a separate object. It is the normalizer of the torus
  `torusF` modulo the torus, and `conj_mul_torusF` says that the conjugation of the torus by an element
  of the normalizer depends only on the class. Two elements of the torus are conjugate in `F₄` exactly
  if an element of the normalizer conjugates one to the other (`isConj_torF_iff`). So the continuous
  class functions on `F₄`, with values in any topological space, are the continuous functions of
  `t ∈ ℝ⁴` that are constant on the orbits of the Weyl group (`class_functions_weyl`). That the quotient
  `T/W` is an alcove is not formalized. The bound four is proved
  for continuously differentiable class functions, as a bound for the rank of their differential
  (`class_rank_le_four`).
- Corollary 6.2: only the first step is formalized. Every element of `f₄` is conjugate to an element
  `torGen τ`, `τ ∈ ℝ⁴`, of the Lie algebra of the torus, so an invariant function on `f₄` is determined
  by its values there. The power sums `tr D^k` are invariant and homogeneous of degree `k`, and
  `trPow_torGen` gives their values on the torus for even `k ≥ 2`. The four generators are not formalized.
- Remark 6.5: that two pairs with the same ten words lie in one orbit is proved if one element of one
  of the pairs has three distinct eigenvalues, that is if `e, p, p²` or `e, q, q²` are linearly
  independent. This is the first step of the proof in the paper, and it covers every generic pair. The
  second step, on two elements that both have a repeated eigenvalue, is not formalized.
- Proposition 6.21 is proved for the group `F₄` and a subgroup that contains a conjugate of the
  torus `torF t`. For any group `G`, `exists_fixed_coset_of_conj` takes the two consequences of the
  maximal torus theorem as hypotheses: every element is conjugate to an element of `T`, and `H`
  contains a conjugate of `T`. For a compact connected Lie group they are not proved here.
- A *generic pair* is a pair for which the nine words `e, q, q², K, K², qK, q²K, qK², q²K²` are
  linearly independent (`IsGeneric`); a *generic triple* is a triple whose words span `J`
  (`IsGenericTriple`). These are explicit open dense sets with a complement of measure zero.
- *Open dense* is in most places proved with full measure, also where the paper does not state it.
- The dimensions of orbits and quotients are those of the tangent spaces: of the range of `D ↦ (Dq,
  DK)`, of the normal space and of the common kernel of the differentials. The quotient manifolds
  are not constructed.
- Nonempty Zariski-open sets appear as the sets where one minor of a Jacobian matrix, a polynomial,
  is not zero.
- Proposition 6.14: the summand `𝔪` is the orthogonal complement `mDer` of `𝔥 ⊕ 𝔥'` in `f₄`, and the
  list of the weights is given by the characteristic polynomials.
- Display (6.1): in Lean the parts in `ℂ³` are the rows of `m`, and in the paper they are the columns.
  So the matrix `m` of the paper is the transpose of the one in Lean, and the factors are written in
  the other order: `act (W, h)` is the pair `(conj h, W)` of the paper.
- Theorem 6.15: an isomorphism of `H₃(ℂ)` onto a subalgebra is a real linear map of the hermitian
  matrices that preserves the unit and the Jordan product (`IsCopy`). `generic_Uc_iso` and
  `generic_Uc_angles` hold for every such map onto the fixed subalgebra. `exists_copy_mem` holds for
  every pair of elements of `J`, positive or not.
- Corollary 6.8: the short roots are the forms `±t_i ± t_j` of the torus of `RotationSeparation`,
  and the angles are normalized to `2πℤ`.
- Corollary 6.9: *general position* is `GenPos` (for one element, `e, p, p²` are independent; for
  two, the pair is generic; for more, the first three form a generic triple). For `str(J)` the first
  element is in `Ω`, and the condition is on the other elements after the conjugation with
  `P(p^{1/2})⁻¹`. Below the thresholds the maps are injective for no tuple.
- The angles `t_k` are those of the eigenvalues of the unitary factor `W` in a copy of `H₃(ℂ)`
  (`PolarEig`).
- The characteristic polynomials and the criterion for the fixed space in Proposition 6.14,
  and Lemma 6.23 except for the splitting, are proved for every pair of `Ω × Ω`. In the paper these
  two results are stated for generic pairs. The decomposition of `f₄` in Proposition 6.14 and the
  statements on the fixed subalgebra are for generic pairs, as in the paper.
- Corollary 6.17: the logarithm is a derivation `Z` with `exp Z = 𝒰` and with an operator norm less
  than `π`.
- Corollary 6.20: a continuously differentiable class function (`IsC1Class`) is the restriction of a
  continuously differentiable function on the operators of `J`. `trace_relations` gives the two
  relations of (3) without their degree and without the formulas of Corollary 6.27.
- Proposition 6.28: `class_map_rank` also says that the strongly regular pairs form an open dense
  subset of full measure. In the paper this is Theorem 6.30.
- Lemma 6.23, Theorem 6.30 and Corollary 6.32 are stated for every open subset `V` of `Ω × Ω`. The
  components of the set of the generic pairs in Lemma 6.23 are examples.
- Corollary 6.34: the dimension `42` of the orbit is the rank of `Ad 𝒰 - 1`, and the maximal torus
  is a commutative subalgebra equal to its own centralizer.
- Corollary 6.36: `combined_fiber_words` says that a pair has the same ten words and the same compact
  factor as a generic pair `(q, K)` exactly if it is `(g q, g K)` with `g` in the centralizer of `𝒰`.
  By `fiberEquiv` this fiber is the coset space `Z(𝒰)/H`. The dimension is that of the common kernel of
  the differentials of the ten words and of `𝒰`, at the generic pairs where the ten words have
  independent differentials (an open dense set of full measure). The component of the pair in the fiber
  is its orbit under `T'`, the centralizer of `𝒰` in `H'` (`fiber_component`). `T'` is conjugate to the
  diagonal matrices of the first factor of `SU(3) × SU(3)`, and `T' ∩ H` has three elements.

**Section 7 and Appendix D.**

- Proposition 7.1: the multiplicity of `V` in `Sym^k V` is the dimension of the space of the
  homogeneous equivariant polynomial maps of degree `k`. The Hilbert series is not stated.
- Proposition 7.4: the numbers of the words are the formulas `Pw` and `Qw`.
- Proposition 7.6: the *generic rank* is the rank on an open dense set of full measure, and the rank is
  at most this number at every point. "Independent" is proved in two forms: the differentials are
  linearly independent exactly at the points of generic rank, and the words are algebraically
  independent functions. "Separate nearby generic orbits" says that every point of generic rank has a
  neighbourhood in which two points have the same words if and only if they are in one orbit of `F₄`.
- Proposition D.1: the rows are independent over every field of characteristic not two.

**Proofs that are not the paper's.**

- Theorem 3.2 and the counts for `F₄` follow from the space of the invariant forms in four arguments
  (`inv4_V`, `inv4_J`). Automorphisms with rational entries give linear equations for the
  coefficients of such a form, and a finite certificate for them is checked by the kernel. The paper
  uses characters.
- Proposition 3.12, Proposition 4.6 and Proposition 4.17 use invariant forms and explicit maps, not
  branching rules.
- Theorem 6.3 and Proposition 6.12: every pair is moved into the standard copy of `H₃(ℂ)` by
  explicit automorphisms, and the stabilizer is calculated on the complement `M₃(ℂ)`. The paper goes
  through `Spin(8) ⊃ Spin(7) ⊃ G₂ ⊃ SU(3)`.
- Theorem 6.22 uses the conjugation to the torus from `RotationSeparation`.
- Corollary 6.20 and Proposition 6.28: the bound two for the rank follows from the inverse function
  theorem, not from the Hausdorff dimension of an image.
- Theorem 6.15(4): every pair is moved into the copy by explicit automorphisms (`exists_pair_copy`).
  The paper takes a limit of generic pairs. For the conjugacy, an automorphism takes the images of the
  diagonal idempotents to the diagonal frame, another one makes the units of two entries equal to `1`,
  and a third one takes the imaginary unit to the one of the standard copy. This gives the conjugacy of
  the maps at once. The paper proves it for the subalgebras first.
- Theorem 6.15(3): the angles for another isomorphism are compared by traces, not by the
  automorphisms of `H₃(ℂ)`.
- Corollary 6.36: the identity component is found with the logarithm of an automorphism near the
  unit that commutes with `𝒰`, not with the general theory of Lie subgroups.
- Theorem 6.30 and Corollary 6.32: the witness is an exact pair with entries in `ℚ(i)`, not a pair
  near `(e, e)`. The paper has this pair at the end of Appendix D.1.
- Proposition 7.6: the ranks are proved at another point with integer coordinates, twice a point of the
  lattice of the integral octonions, where they can be seen modulo two. The kernel checks this
  certificate. A twelfth input is not needed: the eleventh one is used again. At a point where the
  rank is `27n - 52` the orbit has dimension 52, because a derivation of `J` that is not zero has
  rank at least five (`five_le_finrank_range`), so the words separate the orbits near every such
  point.

## What the formalization found in the paper

No statement is false.

The proof of Proposition 7.6 ended with the rank and did not say why the words then separate nearby
orbits. It has this step since 26 December 2026.

The formalization also gave two proofs and one addition, and the paper has them since 27 December 2026.
Lemma 4.2 is a computation in one frame; the proof with Schur's lemma is not needed. That the ten words
separate the orbits (Remark 6.5) was cited from invariant theory. It now has a direct proof in two steps,
and the first step is `pairWords_separate`. Theorem 6.15(4) now says that two copies of `H₃(ℂ)` are
conjugate as maps too (`IsCopy.conj`), not only as subalgebras.

## Not formalized

- **The alcove in Proposition 6.1(2), and the polynomial ring in Corollary 6.2**: the quotient `T/W` as
  a closed Weyl alcove, and the generators of the degrees 2, 6, 8, 12 of the ring of the invariant
  polynomials on `f₄`.
- **Proposition 6.21 for every compact connected Lie group.** It needs the maximal torus theorem, which
  Mathlib does not have.
- **Remark 4.4** for a general Euclidean Jordan algebra.
- **The rest of Remark 6.5**: the pairs in which both elements have a repeated eigenvalue, and the
  statement that the ten words generate the ring of the invariants, which the paper cites. **Remark 7.3**,
  which the paper cites too.
- **Scope limitation 7.2** on smooth and real-analytic covariants. The smooth case rests on theorems
  of Schwarz and Malgrange.
- **Open problem 7.5**, generators for the relations between the words for `n ≥ 11`.
- **The other remarks** compare, interpret or report numerical values.
- **The tables and figures** of measured values in Appendix F and in the text.
