# Softmax Beyond the Simplex in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Softmax Beyond the Simplex*
([`gibbs-chart/gibbs-chart.tex`](https://github.com/johnzfitch/gibbs-chart)).

For a Euclidean Jordan algebra `J` the paper studies the Gibbs chart `Γ_J(x) = exp_J(x) / tr exp_J(x)`, which is
softmax for `J = ℝⁿ`, and the polar transporter `U(q, K) = P(S^{-1/2}) P(q^{1/2}) P(K^{1/2})`, which is trivial
exactly for `J ≅ ℝ^r`. Mathlib has no theory of Euclidean Jordan algebras. The library develops what the paper
uses, in general and without a classification: the spectral theorem, the Peirce decomposition, the quadratic
representation, the cone, the automorphism group, the canonical trace form and the transitivity on frames. With
this the numbered results of the paper are proved, apart from the parts listed at the end. `CORRESPONDENCE.md` prints
the Lean statements next to the paper's statements.

## The general theory, for use in other files

`variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J] [FiniteDimensional ℝ J]
[TraceForm J]`

| Subject | Lean | File |
|---|---|---|
| Definition, linearized identity, powers, derivations, idempotents, trace | `EuclideanJordan`, `jlin`, `jpow_add`, `Der`, `brL_mem_Der`, `IsIdem`, `IsPrim`, `TraceForm`, `tr`, `J0`, `P` | `Basic.lean` |
| Fundamental formula and other identities of the triple product | `fundamental_formula`, `T_P`, `P_apply_sq` | `Identities.lean`, `Quadratic.lean` |
| Peirce decomposition for one idempotent | `V`, and the product rules in the file | `Peirce.lean` |
| Jordan frames and the spectral theorem | `Frame`, `Frame.diag`, `exists_frame`, `IsPrim.eq_smul`, `IsIdem.exists_prim`, `exists_refinement` | `Spectral.lean` |
| Peirce decomposition for a frame | `Pair`, `Frame.blk`, `Frame.decomp`, and the products of the blocks | `FramePeirce.lean` |
| Coordinates, dimension, determinants | `Frame.coord`, `Frame.finrank_eq`, `Frame.det_mult`, `isPrim_iff`, `IsPrim.exists_frame`, `Frame.halfEquiv` | `Dimension.lean` |
| Rank, spectrum, spectral calculus | `rank`, `card_eq_rank`, `spec`, `spec_diag`, `jfun`, `jfun_diag`, `tr_eq_sum`, `frame_unique` | `Calculus.lean` |
| Cone of squares, self-duality | `cone`, `ocone`, `Frame.diag_mem_cone`, `Frame.diag_mem_ocone`, `mem_cone_iff_dual`, `cone_orthogonality` | `Cone.lean` |
| Automorphisms | `autGroup`, `JAut`, `Frame.map`, `JAut.map_jfun`, `JAut.inner_map_map` | `Automorphism.lean` |
| Exponential and logarithm, and their derivatives | `jexp`, `jlog`, `jexpEquiv`, `P_jexp`, `expDer`, `analyticAt_jexp`, `fderiv_jexp`, `analyticAt_jlog` | `Exponential.lean`, `ExpDerivative.lean` |
| Quadratic representation on the cone, square root, `Stab_G(e) = Aut(J)` | `P_mem_cone`, `jsqrt`, `jisqrt`, `coneGroup`, `mem_autGroup_iff` | `Quadratic.lean` |
| Lie algebra of the cone group, every derivation is inner | `coneLie`, `mem_coneLie_iff`, `der_eq_sum_brL` | `Curvature.lean` |
| Simple algebras, transitivity on frames, the multiplicity `d` | `exists_aut_reindex`, `IsSimple`, `IsSimple.frameTransitive`, `IsSimple.finrank_blk`, `isSimple_of_connected`, `frameTransitive_iff` | `FrameTransitive.lean` |
| Isomorphisms, ideals and central idempotents, the decomposition into simple ideals and its uniqueness | `JIso`, `IsIdeal.existsUnique_central`, `exists_simpleDecomp`, `SimpleDecomp.iso`, `JIso.exists_equiv` | `Ideals.lean` |
| Isotypic decomposition, automorphism group of a direct sum | `exists_isotypic`, `isotypic_aut` | `Isotypic.lean`, `Multisymmetric.lean` |
| Existence of the canonical trace form | `exists_canonical_form`, `Canon`, `canonical_trace`, `traceForm_of_frame` | `CanonicalTrace.lean` |
| Face algebras `V_1(s)` | `Face` | `Effects.lean` |
| Direct sums, `ℝ`, `ℝⁿ` | `instEuclideanJordanPi`, `pi_isPrim`, `Frame.sum`, `stdFrame` | `DirectSum.lean` |
| `Sym_n(ℝ)` and `Herm_n(ℂ)`; `Herm_n(ℍ)`; spin factors; `H₃(𝕆)` | `Herm`, `QHerm`, `Spin`, `Albert` | `Hermitian.lean`, `Quaternionic.lean`, `Spin.lean`, `Albert.lean` |

## Statements

| Paper | Lean | File |
|---|---|---|
| **Definition 2.1**, equations (1) to (5) | `EuclideanJordan`, `exists_frame`, `frame_unique`, `tr_eq_sum`, `tr_assoc`, `jexp`, `jexp_diag`, `Frame.decomp`, `Frame.finrank_eq` | `Basic.lean`, `Spectral.lean`, `Calculus.lean`, `Exponential.lean`, `FramePeirce.lean`, `Dimension.lean` |
| Section 2, the canonical trace form, which the paper cites | `TraceForm`, `inner_eq_tr`, `exists_canonical_form`, `canonical_trace` | `Basic.lean`, `CanonicalTrace.lean` |
| **Definition 2.2**, with the characterization of the frame-transitive carriers, which the paper cites | `FrameTransitive`, `IsSimple.frameTransitive`, `frameTransitive_iff` | `FrameTransitive.lean` |
| **Example 2.1** | see Table 1 | `Carriers.lean` |
| Remarks 2.1 to 2.3 (T-algebras, homogeneous cones, literature) | not formalized | |
| **Definition 3.1** | `stateO`, `state`, `normalize`, `gibbs`, `intrinsicInterior_state` | `Chart.lean`, `Softmax.lean` |
| **Theorem 3.2** and (7) | `gibbs_eq_comp`, `range_jexp`, `image_normalize`, `gibbs_add_smul_e`, `gibbs_diffeo`, `gibbsQuot_bijective`, `gibbs_diag` | `Chart.lean` |
| **Proposition 3.3** and (8) | `gibbs_direct_sum`, `mix_diffeo` | `Softmax.lean` |
| Remark 3.1 | not formalized | |
| **Theorem 4.1** | `softmax_is_gibbs` | `Softmax.lean` |
| **Corollary 4.2** | `softmax_add_const`, `softmax_eq_iff` | `Softmax.lean` |
| **Theorem 5.1** | `shift_invariance_forces_gibbs`, `gibbs_family_shift_invariant` | `Temperature.lean` |
| **Corollary 5.2** and (9) | `fderiv_gibbs_zero`, `fderiv_gibbs_smul_zero`, `calibration` | `Temperature.lean` |
| **Corollary 5.3** | `gibbs_smul_zero`, `gibbs_smul_surjective_iff`, `gibbs_smul_order_iff`, `weight_strictMono_iff` | `Temperature.lean` |
| Remarks 5.1, 5.2 | not formalized | |
| **Lemma 6.1** | `cone_orthogonality` | `Cone.lean` |
| **Definition 6.2**, **Lemma 6.3** and (10) | `overlap`, `overlap_doublyStochastic`, `overlap_pairing`, `overlap_perm_iff`, `overlap_continuous`; for `ℝ^r` with `frames_of_eucl` | `Variational.lean`, `Frameless.lean` |
| **Theorem 6.4** | `gibbs_variational`, `convexOn_logPart`, `strictConvexOn_logPart`, `analyticOnNhd_logPart`, `hasGradientAt_logPart`, `conjugate_logPart` | `Variational.lean` |
| **Corollary 6.5** | `relEnt_nonneg`, `logPart_sub_inner_add_eta`; the Kullback–Leibler divergence for `ℝⁿ` `relEnt_eucl`; Umegaki's form `Herm.relEnt_eq` | `Variational.lean`, `Hermitian.lean` |
| **Corollary 6.6** | `rho_argmax`, `hasDerivAt_massieu`, `hasDerivAt_energy`, `massieu_second_deriv`, `entropy_rho`, `rho_diffeo` | `Thermo.lean` |
| **Corollary 6.7** | `face_max`, `face_min`, `zero_temperature_max`, `zero_temperature_min`, `zero_temperature_boundary`, `zero_temperature_scalar`, `softmax_limit` | `Thermo.lean` |
| Remarks 6.1 to 6.4 | the Bregman form of Remark 6.4: `relEnt_bregman`; the rest not formalized | `Variational.lean` |
| **Proposition 7.1** | `gibbs_equivariant` | `Chart.lean` |
| **Corollary 7.2**, `Aut(ℝⁿ) = S_n` | `permEquivAut`, `softmax_perm` | `Frames.lean` |
| **Corollary 7.2**, the clause on `F₄`: `Aut(H₃(𝕆))` is compact and connected, its Lie algebra has dimension 52, and it is transitive on frames; not the name `F₄` and the word "simple" | `Albert.aut_structure`, `Albert.isConnected_aut`, `Albert.finrank_Der`, `IsSimple.isConnected_aut` | `AutConnected.lean` |
| **Theorem 7.3** | `frameVel_eq`, `finrank_frameVel`, `finrank_frameVel_transitive`, `simple_spectrum_bijOn`, `hasDerivAt_eval`, `simple_spectrum_analytic`, `finrank_J0` | `Frames.lean` |
| **Theorem 7.4** | `frameless_iff`, `frameless_softmax`, `frames_of_eucl` | `Frameless.lean` |
| **Proposition 7.5** | `extremePoints_state`, `prim_mem_frontier`, `primVel_eq`, `isCompact_prim`, `FrameTransitive.prim_orbit`, `FrameTransitive.finrank_half`, `eucl_prim_orbit`; the orbits of a general algebra `prim_orbits` | `Frameless.lean`, `Isotypic.lean` |
| **Proposition 7.6** | `invariant_polynomials` | `Invariants.lean` |
| **Example 7.1** | `RealSym.spectrum_not_complete`; for every carrier that is not frame-transitive `frameTransitive_iff_orbits` | `ReducibleExample.lean`, `Carriers.lean` |
| **Proposition 7.7** | `exists_isotypic`, `isotypic_aut`, `isotypic_orbit`, `isotypic_invariants` | `Isotypic.lean`, `Multisymmetric.lean` |
| **Proposition 7.8** | `eigenvalue_eq`, `spec_gibbs`, `spec_gibbs_eq_iff`, `spec_eq_iff`, `FrameTransitive.spec_eq_iff_orbit` | `Chart.lean`, `Invariants.lean` |
| **Proposition 7.9** | `tuple_invariant` | `Chart.lean` |
| **Theorem 7.10**, (14) and (15) | `fderiv_gibbs_coarse`, `gibbs_eq_eigWeight`, `coarse_decomp`, `coarse_unique`, `fderiv_gibbs_simple`, `divided_difference` | `Differential.lean` |
| **Corollary 7.11** | `gibbsForm_eq_hessian`, `gibbsForm_simple`, `gibbsForm_coarse`, `gibbsForm_nonneg`, `gibbsForm_metric` | `Differential.lean` |
| **Corollary 7.12**, (16) and (17) | `gibbs_jacobian`, `gibbs_jacobian_simple`, `gibbs_jacobian_alt`, `det_hessian_eq`, `gibbs_jacobian_dual`; for `H₃(𝕆)` `Albert.jacobian` | `Jacobian.lean`, `Carriers.lean` |
| **Corollary 7.13** and (18) | `monge_ampere`, `source_le`, `source_barycenter`, `source_simple`, `source_eq_one_iff`, `monge_ampere_free` | `MongeAmpere.lean` |
| **Proposition 7.14**, (19) and (20) | `source_factor`, `source_sup`, `source_sup_attained`, `source_sup_not_attained`, `source_trivial`; for a general carrier `source_mapIso`, `Frame.exists_sum` | `SourceSum.lean` |
| **Corollary 7.15** and (21) | `centered_softmax`, `centered_diffeo`, `interior_ehrhartBody`, `ehrhart_barycenter`, `ehrhart_lattice_point`, `covolume_rootLattice`, `ehrhart_volume`, `ehrhart_normalized_volume` | `Ehrhart.lean` |
| Remarks 7.1 to 7.5 | not formalized | |
| **Table 1**, all columns with dimensions | `table_eucl`, `table_sym`, `table_herm`, `table_quat`, `table_spin`, `table_albert` | `Carriers.lean` |
| Table 1, the column `Aut(J)` | `permEquivAut` for `ℝⁿ`, `Spin.aut_eq` for `V_m`; the other rows not formalized | `Frames.lean`, `Spin.lean` |
| **Example 8.1** | `Herm.mem_ocone_iff`, `Herm.tr_eq`, `Herm.mat_jexp`, `Herm.mat_gibbs` | `Hermitian.lean` |
| **Example 8.2** | `Spin.spectral_mk`, `Spin.jexp_mk`, `Spin.gibbs_mk`, `Spin.state_eq` | `Spin.lean` |
| **Example 8.3**, the chart and the dimensions | `Albert.gibbs_eq`, `table_albert`; the sentences on `F₄`, `Spin(8)` and `E₆` are not formalized | `Carriers.lean` |
| **Remark 8.1**, the Gram matrix of the trace form | `Albert.inner_mk` | `Albert.lean` |
| **Proposition 9.1** | `effect_normalization`, `effect_equivariant`, `effect_operator`, `effect_unique` | `Transporter.lean` |
| **Theorem 9.2**, (24) to (26) | `transport_effects`, `transporter_mul`, `polar_factorization`, `transporter_equivariant`, `kappa_cocycle`, `Ut_eq_kappa` | `Transporter.lean` |
| **Proposition 9.3**(a) | `transporter_diag`, `transporter_simplicial` | `Transporter.lean` |
| **Proposition 9.3**(b) | `Herm.transporter_eq` over `ℝ` and `ℂ`, `QHerm.transporter_eq` over `ℍ` | `Hermitian.lean`, `Quaternionic.lean` |
| **Proposition 9.3**(c), with the group `Aut(H₃(𝕆))` | `Albert.transporter_aut` | `Carriers.lean` |
| **Corollary 9.4** | `transporter_trivial_iff`, `simplicial_effects` | `PolarDerivative.lean` |
| **Proposition 9.5** and (27) | `radial_effect_diffeo`, `two_channel`; the larger locus after it: `radial_effect_bijOn` | `Effects.lean` |
| **Proposition 9.6** | `support_face_effects`, `mem_support_face`; the triple after it: `triple_reconstructs` | `Effects.lean` |
| **Proposition 9.7** | `transporter_smul`, `score_smul`, `Ut_descends`, `dilation_central`, `kappa_dilation`, `kappa_projective` | `Transporter.lean` |
| **Proposition 9.8** | `mem_coneLie_iff`, `coneLie_structure`, `der_eq_sum_brL`, `secG_jexp`, `kappa_aut`, `kappa_polar`, `kappa_two_step`, `kappa_mixed_derivative` | `Curvature.lean` |
| **Proposition 9.9** | `instrument_positive_trace`, `instrument_adjoint`, `instrumentAdj_unital`, `channel_properties`, `instrumentAdj_positive`, `instrument_equivariant`, `instrumentAdj_real`, `instrumentAdj_eucl` | `Instrument.lean` |
| **Lemma 9.10** | `polar_derivative`, `Ac_blk` | `PolarDerivative.lean` |
| **Theorem 9.11**, (33) to (36) | `polar_contrast_filter`, with the parts `contrast_filter`, `AcBlk_eq_zero`, `finrank_AcBlk`, `AcBlk_injective`, `AcBlk_c`, `Frame.iota_natural`, `contrast_expansion`; for `H₃(𝕆)` `Albert.filter_rank` | `Contrast.lean`, `Carriers.lean` |
| **Proposition 9.12** and (39) | `rep_routing` | `Representation.lean` |
| **Proposition 9.13** | `effectFrame_c`, `effectFrame_differential`, `traceless_faithful`, `traceless_differential` | `Contrast.lean` |
| **Corollary 9.14**, (40) and (41) | `spectral_code_output`, `spectral_code_rank`, `range_codeD`, `spectral_code_determines`, `codeD_injective_iff`, `visibility_generic`; for `H₃(𝕆)` `Albert.code_rank` | `Contrast.lean`, `Carriers.lean` |
| **Theorem 9.15** and (42) | `additive_moments`, `moments_union`, `output_of_moments`, `additive_moments_channels` | `Instrument.lean` |
| **Lemma 9.16** | `orbit_curvature`, `orbit_even` | `Orbit.lean` |
| **Proposition 9.17** | `orbitKernel_posSemidef`, `orbitKernel_variation` | `Representation.lean` |
| **Definition 9.18**, **Proposition 9.19** | `SpectrumOnly`, `separation`, `layerOutput_equivariant`, `separation_orbit` for (a), `eucl_exchange` for (c), `separation_path` for (d) | `Separation.lean`, `Carriers.lean` |
| **Lemma 9.20** and (13) | `exchange_derivation`, `exchange_rotation`, `exchange_swap`, `exchange_path` | `Exchange.lean` |
| **Proposition 9.21** | `overlap_variation` | `Separation.lean` |
| **Corollary 9.22**, the dimensions, the rank and the sentence on `ℝ^r` | `Albert.channels`, `Albert.code_rank`, `eucl_exchange` | `Carriers.lean` |
| **Corollary 9.22**, the stabilizer of the frame and the inequivalence of the blocks | `Frame.blocks_inequivalent`, `Albert.blk_diagFrame`, `Albert.stabilizer_iff`, `Albert.existsUnique_of_triality` | `Triality.lean` |
| **Corollary 9.22**, `α_i ∈ SO(8)` | `Albert.IsTriality.det_eq_one` | `TrialityDet.lean` |
| **Corollary 9.22**, the stabilizer as a double cover of `SO(8)`, and the permutations of the triples | `Albert.exists_triality_iff`, `Albert.IsTriality.eq_or_neg`, `Albert.stabilizer_double_cover`, `Albert.IsTriality.cyc`, `Albert.IsTriality.conj` | `TrialityCover.lean`, `Triality.lean` |
| **Corollary 9.22**, the stabilizer of every frame is path connected | `Frame.stabSet`, `Albert.isPathConnected_stabSet_diag`, `Albert.isPathConnected_stabSet`, with `Albert.IsTriality.induction` | `TrialityConnected.lean` |
| **Corollary 9.22**, the group `Spin(8)`, the vector representation and the two half-spin representations | `octQ`, `spinor`, `spinor_bijective`; `ι_spinVec`, `spinor_even`, `spin_isTriality`, `Albert.IsTriality.exists_spin`, `Albert.spinGroup_mulEquiv_stab`, `Albert.nonempty_spinGroup_mulEquiv_stab` | `SpinorModule.lean`, `SpinEight.lean`, with the facts on Clifford algebras in `CliffordCenter.lean` |
| **Proposition 9.23** and (43) | `peirce_projectors` | `Kernels.lean` |
| **Theorem 9.24** and (44) | `peirce_kernels`, with the parts `projKernel_posSemidef`, `projKernel_bounds`, `projKernel_variation`, `total_projector_degeneracy`, `projKernel_equivariant`; for `H₃(𝕆)` `Albert.kernels` | `Kernels.lean`, `Carriers.lean` |
| **Proposition 9.25** and (45) | `crossKernel_gram`, `crossKernel_diag`, `crossKernel_sum`, `crossKernel_permute` | `Kernels.lean` |
| **Proposition 9.26** | `two_prim_spectra`, `NoncontextualModel.bound`, `no_model_of_two_prim`, `no_model_aligned`, `exists_model` | `Contextual.lean` |
| Remarks 9.1 to 9.9, Tables 2 to 5 | not formalized | |
| **Proposition A.1** | `signed_lift`, `doubled_instrument` | `Instrument.lean` |
| **Proposition B.1** | `readout_contraction`, `tensorMoments_union` | `Instrument.lean` |
| The numerical checks of the appendix | not formalized | |

## Where the formal statement differs from the paper

- **The canonical inner product.** The paper takes `⟨x, y⟩ = tr (x ∘ y)` after Definition 2.1. In Lean the inner product
  is that of the type `J`, `tr x = ⟨x, e⟩`, and the class `TraceForm J` says that primitive idempotents have norm one.
  `tr_eq_sum` and `inner_eq_tr` show that this is the same. `exists_canonical_form` proves that every Euclidean Jordan
  algebra has this inner product; the copy of `J` with it is `Canon J`. So `TraceForm` is a normalization and
  excludes no algebra.
- **The zero algebra.** `EuclideanJordan` allows `J = 0`, for which `tr exp_J x = 0` and there are no states. The
  statements that need it assume `[Nontrivial J]` or `2 ≤ rank J`.
- **The closed cone** `cone J` is the set of squares, and `ocone J` its interior. `Frame.diag_mem_cone` and
  `Frame.diag_mem_ocone` describe them by the eigenvalues.
- **Real-analytic diffeomorphisms** between subsets of affine subspaces are stated with `AnalyticDiffeoOn`: two mutually
  inverse maps, each analytic in a neighbourhood of every point of its domain. For `J / ℝe` in Theorem 3.2(c) and
  Corollary 6.6 the statement is on `J₀`, with the linear isomorphism `J₀ ≅ J / ℝe` (`J0Equiv`).
- **Theorem 6.4.** `hasGradientAt_logPart` has the instance `[CompleteSpace J]`, which Mathlib's gradient asks for. It
  holds for every finite-dimensional `J`.
- **Theorem 7.3.** The space of ordered frames is not given a manifold structure. Its tangent space at a frame is the set
  of the velocities of curves of frames that are differentiable at `0`, and this set is proved to be a linear space
  isomorphic to `⨁_{i<j} J_ij`. "Diffeomorphism onto the simple-spectrum locus" is stated as a bijection, for which the
  eigenvalues and the frame are real-analytic functions of the element, with a chart that has an invertible derivative.
- **Proposition 7.5.** The tangent space at a primitive idempotent is again the set of velocities, and the dimension of
  the orbit is the dimension of this space. The last clause is stated for the simple ideals `V_1(z_a)` of `J`: every
  primitive idempotent lies in exactly one of them, and two are conjugate exactly when their ideals are isomorphic.
- **Proposition 7.6.** `ℝ[J]` is the algebra of functions on `J` that is generated by the linear functionals.
- **Example 7.1.** The Lean statement contains the paper's pair of elements. `frameTransitive_iff_orbits` adds that such a
  pair exists on every carrier that is not frame-transitive.
- **Proposition 7.7** is stated for an isomorphism `φ : J ≅ ⨁_a K_a^{⊕ m_a}`; `exists_isotypic` gives one for every `J`.
  The wreath product is written as the semidirect product of the functions `Fin (m a) → Aut(K_a)` with `S_{m_a}`. The
  tensor product of the rings of invariants is written as `multisym m K`, the algebra of the polynomials in all the component
  eigenvalues that do not change under the permutations inside a component and under the permutations of the components
  of one family. The compactness of `Aut(J)` is not used: the average runs over the finite group of these permutations.
- **Corollary 7.12** is proved at every `x`, with `ℒ(w, w) = w`, not only at simple spectrum. Then Corollary 7.13 needs no
  density argument. The Hessian determinants are taken in an orthonormal basis of `J₀`.
- **Proposition 7.14.** The maximum is found with `t ≤ e^{t-1}` in place of concavity. The statements are for the direct sum
  of simple algebras `K_a` and a union of frames of the factors. This is the general case: every `J` is isomorphic to such
  a sum (`exists_simpleDecomp`, `SimpleDecomp.iso`), every frame of the sum is such a union (`Frame.exists_sum`), and an
  isomorphism does not change the source (`source_mapIso`).
- **Corollary 7.15** has `r = m + 1` coordinates. Lattice and body are subsets of `J₀` with its trace metric.
- **Table 1.** The row of a carrier has the dimension of `J`, the rank, the dimension of all blocks of all frames, the
  dimension of the frame tangent, `dim J₀ = dim B°`, and the dimension of `V_{1/2}(c)`, the tangent space of the extreme
  points. The names `ℝP^{r-1}`, `ℂP^{r-1}`, `ℍP^{r-1}`, `𝕆P²` of the sets of extreme points are not formalized;
  for `V_m` it is the sphere (`Spin.isPrim_iff_exists`). The quaternionic row holds for `r ≥ 2`, not only `r ≥ 3`.
  `Spin V` is defined for every finite-dimensional inner product space `V ≠ 0`, so `m ≥ 1`.
- **The Albert algebra** is `Herm3 ℝ` of the library `EiconalAlgebra`, the Hermitian `3 × 3` matrices over the
  octonions with `X ∘ Y = (XY + YX)/2`. Where the paper writes `F₄` the group is `Aut(H₃(𝕆))`, the group of all linear
  automorphisms of the Jordan algebra. `Albert.aut_structure` proves that it is compact and connected, that its Lie
  algebra, in the sense of one-parameter groups, is the algebra of the derivations of `H₃(𝕆)`, that this algebra has
  dimension 52, and that the group is transitive on the frames. That it is a simple Lie group of type `F₄` is quoted,
  here as in the paper.
- **Theorem 9.2 and Proposition 9.8.** `G(Ω)` is the group of the linear bijections that map the closed cone onto itself,
  which is the same as for the open cone (`mem_coneGroup_iff_ocone`). Its Lie algebra is
  `{X | exp(tX) ∈ G(Ω) for all t}`. Proposition 9.8 is proved with `𝔭 = {L_a : a ∈ J}`; the paper states the inclusion `⊇`.
- **Proposition 9.6** does not need `S ≠ 0`: for `S = 0` the face is zero.
- **Lemma 9.10 and Theorem 9.11** are proved for the Fréchet derivative in `q` at `e`, and also along `q(t) = exp_J(th)`.
- **Proposition 9.12** defines smoothness of `ρ` as follows: near every `g ∈ Aut(J)` it is the restriction of a `C^∞` map on an
  open set of operators. For a closed subgroup this is smoothness as a map of Lie groups; Mathlib has no Lie group
  structure on `Aut(J)`.
- **Theorem 9.15.** Where the formulas do not need `K ∈ Ω`, it is not assumed.
- **Lemma 9.16** is stated for the curve `t ↦ ρ(g(t))` of orthogonal operators, `C²` at `0`. The group does not occur.
- **Proposition 9.19** is proved for two arbitrary positions `i ≠ j` of the frame with `μ_i ≠ μ_j`. The action of
  `Aut(J)` on `W` is any homomorphism to the linear maps. (b) is the case `J = H₃(𝕆)` of the equivariance.
- **Corollary 9.22.** The paper cites the stabilizer from Yokota. Here `Albert.stabilizer_iff` proves that the
  automorphisms of `H₃(𝕆)` that fix the diagonal matrix units are the maps that act on the three entries by isometries
  `α₁, α₂, α₃` of `𝕆` with `(α₁x)(α₂y) = conj (α₃ (conj (xy)))`. The `α_i` have determinant one, every element of
  `SO(8)` is an `α₁`, and exactly two triples lie over it, `(α₁, α₂, α₃)` and `(α₁, -α₂, -α₃)`. So the stabilizer is a
  double cover of `SO(8)`, and it is path connected (`Albert.isPathConnected_stabSet`). The group `Spin(8)` is
  Mathlib's `spinGroup` of the norm form `octQ` of `𝕆`, inside the Clifford algebra with `ι(x)² = |x|²`.
  `Albert.spinGroup_mulEquiv_stab` gives an isomorphism onto the stabilizer of the diagonal frame, for which `α₁`,
  `α₂`, `α₃` are `spinVec g`, `spinSnd g`, `spinFst g`. It is an isomorphism of groups. It is not stated as one of
  topological groups, because Mathlib has no topology on the Clifford algebra. The vector representation is
  `ι(α₁ y) = g ι(y) g⁻¹`. The Clifford algebra is the algebra of all linear maps of `𝕆 × 𝕆` (`spinor_bijective`), so
  this is the spinor module, and an even element preserves its two summands. "Half-spin representation" means the
  action on one summand: `α₂` is the action on the second one, and `α₃` the action on the first one after the
  conjugation with `x ↦ conj x`. The three members of a triple can be permuted: the cyclic permutation of a triple is
  a triple, and so is the exchange of two members with `x ↦ conj x` applied before and after each. That the three
  blocks are inequivalent is proved without representation theory, for the blocks of every frame of every `J`: a
  linear map between two different blocks that commutes with the stabilizer of the frame is zero.
- **Proposition 9.26.** The model is a structure (`NoncontextualModel`) with the conditions of the text before the
  proposition. In (c) the paper averages over the primitive idempotents with the invariant probability measure; here
  the average is the point of least norm in the convex hull of the operators `x ↦ ⟨x, c⟩ c`, which is a finite convex
  combination and invariant. The proof also shows that (c) does not use that the keys lie in the cone.
- **Facts that the paper cites** and that are proved here: the spectral theorem and the Peirce decomposition, the
  fundamental formula, `Stab_G(e) = Aut(J)`, the existence of the canonical trace form, the transitivity of `Aut(J)` on
  the frames of a simple algebra, `d_ij = d` in a simple algebra, and that every derivation is a sum of `[L_a, L_b]`.

## Not formalized

- **Corollary 9.22**, that the isomorphism with `Spin(8)` is one of Lie groups, and that the permutations of the
  triples give the whole outer automorphism group `S₃` of `Spin(8)`. The paper quotes both. The sentences of Theorem
  9.24 and Proposition 9.25(d) on the triality channels and the setwise stabilizer of a frame are not stated in Lean.
- **`Aut(H₃(𝕆))` as a simple Lie group of type `F₄`** (Corollary 7.2, Proposition 9.3(c), Table 1). Mathlib has no Lie
  group structure on a closed group of matrices and no classification. The other automorphism groups of Table 1 and
  the symmetric space `E₆₍₋₂₆₎/F₄` of Example 8.3 are not formalized either.
- **The remarks**, except the two that the table names, and the text on attention layers, homogeneous cones, the
  literature and the status of Ehrhart's conjecture.
- **The numerical checks** of the appendix.
