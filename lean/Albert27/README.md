# Albert 27 in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Albert 27: The Cartan–Albert cubic, two
exceptional reconstructions, and chiral realizations at c = ±26* ([`albert-27/albert-27.tex`](https://github.com/johnzfitch/albert-27)).

Proved are the statements on the Albert algebra, its trace-free part `V` and the cubic (Sections 2 to 7), on the
Heisenberg algebra (Section 8, Section 11 and Appendix B), on the cubic state in the universal affine module `V^k(𝔢₆)`
(Theorems 9.9, 10.2 and 10.3), on the invariant vectors of weight three (Theorem 9.3), on local extensions at level 9
(Theorem 9.6), and on the conformal vectors of `𝔣₄` and `𝔢₆` at level -3 (part of Theorem 10.1). The modules `V^k` and
their simple quotients are constructed. Of Theorem 9.4 and Corollary 9.5 the fusion coefficients are proved, as numbers
that the formula of Kac and Walton gives for the root system of `𝔣₄` in coordinates. The other proofs use no
classification, no characters and no theorem on representations of Lie groups: what the paper takes from Schur's lemma
or from tables is replaced by the Peirce reflections, which are explicit automorphisms, and by identities. Most
statements hold for all four algebras `H₃(𝔸)` and are stated so. Not formalized are intertwining operators and fusion
products, the decomposition of `L₋₃(𝔢₆)`, manifolds, and the Jacobi operator. `CORRESPONDENCE.md` prints the Lean
statements next to the paper's statements. The library uses `EiconalAlgebra`, where the algebras and their coordinates
are defined.

## Statements

`E : EiconalAlgebra ℝ V` with `hE : IsCarrier E` is a carrier: `E.B` is `q`, `E.mul` is `*`, `E.c` is `d`, `E.C` is `N`
on `V`, `E.J` is `J = ℝ1 ⊕ V`, `E.kerDefect` is `Der(J)` acting on `V`, and `E.delta x y` is `D_{x,y}` on `V`.
`carrierR`, `carrierC`, `carrierH`, `carrierO` are the trace-free parts of `H₃(ℝ)`, `H₃(ℂ)`, `H₃(ℍ)`, `H₃(𝕆)`, with
`n = dim V = 5, 8, 14, 26`. They are defined in coordinates; `equivR`, `equivC`, `equivH` (`Matrices.lean`) and
`EiconalAlgebra.albertModelEquiv` are the isomorphisms of `E.J` with the Hermitian matrices. An idempotent vector `w` is
`3p - 1` for a primitive idempotent `p`; `half E w` is `V_½(p)` and `neg E w` is `V₀(p) ∩ V`. All theorems are in the
namespace `Albert27`.

| Paper | Lean | File |
|---|---|---|
| **Theorem 1.1** (Reconstruction and relocation) (i), (ii), without the Jacobi operator | `synthesis`; `IsCarrier.finite_reconstruction`, `IsCarrier.complementary_motion` | `Synthesis.lean` |
| Theorem 1.1 (iii), the table of the four positions | Propositions 8.1 and 8.4, Theorems 9.9 and 10.2 below; of the line for `L₉(𝔣₄)` the numbers, the finite part and the fusion coefficient, see Theorems 9.4 and 9.6 | |
| (7), the determinant in coordinates | `tr_matJ`, `norm_matJ`, `norm_herm3` | `Models.lean` |
| **Lemma 2.1** | `norm_add`, `hasDerivAt_norm_one`, `IsCarrier.lap_cubic` | `CartanCubic.lean` |
| Definition 2.1 | `JAut`; `str0`, `strComp`; `idComp` | `Carrier.lean`; `Slice.lean`; `GroupTopology.lean` |
| **Proposition 2.2** (Automorphism, structure, and similarity groups), without the names of the Lie groups | `groups`, `similarityEquiv`; `lie_groups`; `slice_octonions` for `Aut(J) ⊆ Str₀(J)` | `Similarity.lean`; `OneParameter.lean`; `SliceTheorem.lean` |
| **Proposition 2.3** (The `F₄`-fixed line) | `IsCarrier.fixed_line`; `IsCarrier.irreducible`, `IsCarrier.fixed_eq_zero` | `Reconstruction.lean` |
| **Theorem 2.4** (The determinant-one slice), rank three | `IsCarrier.determinant_slice`, `slice_octonions`; `IsCarrier.jaut_connected` | `SliceTheorem.lean`; `AutConnected.lean` |
| Remark 2.1 | not formalized (commentary) | |
| **Theorem 3.1** (The magical family), and (9) | `magical_family`, `IsCarrier.magical_row` | `SliceTheorem.lean` |
| Definition 4.1 | `EiconalAlgebra` and `carrierO`; `IsCarrier`, `isCarrier_O` | `Carrier.lean` |
| **Lemma 4.1** (The projected square is a gradient) | `hasDerivAt_cubic`, `isGrad_cubic`, `tensor_self`, `IsCarrier.tensor_trace` | `CartanCubic.lean` |
| **Theorem 4.2** (The Cartan–Albert cubic) (i), (ii) | `IsCarrier.cartan_munzner`, `cartan_circle` | `CartanCubic.lean` |
| **Theorem 4.2** (iii) to (v), without the diffeomorphisms with `F₄/Spin(9)` and `F₄/Spin(8)` | `IsCarrier.cartan_image`, `IsCarrier.orbit_homeomorph`; `IsCarrier.level_one`, `level_neg_one`, `IsCarrier.level_one_orbit`; `IsCarrier.level_regular`; `IsCarrier.level_dims` | `Orbits.lean` |
| **Corollary 4.3** (The polarized eiconal identity) | `eiconal_cubed`, `eiconal_polarized`, `eiconal_index` | `CartanCubic.lean` |
| **Corollary 4.4** (Contractions of the cubic) | `contr_zero`, `contr_two`, `contr_three`, `contr_three'`, `contr_gram`, `contractions_26` | `Contractions.lean` |
| Remarks 4.1 and 4.2 | not formalized (commentary) | |
| **Proposition 5.1** (Frames, triality, and the Furstenberg boundary), in part | `IsCarrier.frame_transitive`; `IsCarrier.finrank_frameIso_26`; `IsCarrier.isotropy_frame`; `IsCarrier.block_irreducible`, `block_inequivalent`, `IsCarrier.block_rotation`; `triality`, `IsCarrier.block_transposition` | `Spectral.lean`; `Tangent.lean`; `PeirceAt.lean`; `Stabilizer.lean`; `Triality.lean` |
| **Proposition 5.2** (Peirce resolution of the carrier) | `IsCarrier.peirce_resolution`, `IsCarrier.isotropy_idem`; `IsCarrier.peirce_irreducible`, `peirce_inequivalent`; `spin_module` | `PeirceAt.lean`; `Stabilizer.lean`; `Triality.lean` |
| **Proposition 5.3** (Ordered Peirce projections) | `ordered_projections`, `ordered_symm`, `ordered_equivariant` | `PeirceAt.lean` |
| **Proposition 5.4** (Spinor squaring) | `IsCarrier.spinor_square`, `IsCarrier.square_mult_one`, `IsCarrier.square_mult_neg`; `IsCarrier.irreducible_spinor` | `Squaring.lean`; `SpinorKernel.lean` |
| **Corollary 5.5** (Local model at a focal point) | `IsCarrier.focal_model`; `tangent_idem` | `PeirceAt.lean`; `Tangent.lean` |
| **Proposition 5.6** (The Hopf quadratic) | `hopf_quadratic`, `hopf_surjective`; `hopf_component`, `hopf_norm`, `hopf_sphere` for `δ = 1, 2, 4, 8` | `Models.lean` |
| Remarks 5.1 to 5.4 | not formalized (commentary) | |
| **Proposition 6.1** (The adjoint and Jordan inversion), without the orbits of `E₆(ℂ)` | `adjoint_inversion`, `polarMap_involution`, `polarMap_rank_two` | `Adjoint.lean` |
| Remark 6.1 | not formalized (commentary) | |
| **Lemma 7.1** (Metric-cubic recognition) | `metric_cubic_recognition`; `IsCarrier.exists_model`, `IsCarrier.herm3` | `Recognition.lean` |
| **Theorem 7.2** (Reconstruction of the Jordan envelope) | `IsCarrier.reconstruction`, `IsCarrier.stabilizer`; `mul_unique`, `tensorStab_eq` | `Reconstruction.lean` |
| **Proposition 7.3** (Invariants of the **26**) | `IsCarrier.invariant_restriction`, `IsCarrier.invariant_generators`, `IsCarrier.finrank_autSym3`, `IsCarrier.inv_linear`; `IsCarrier.inv_bilinear`, `IsCarrier.inv_trilinear` | `InvariantRing.lean` |
| **Theorem 7.4** (The curvature envelope), for rank three, without the last sentence | `IsCarrier.span_delta`, `Env.toEnd_lie`, `Env.equivStrz`, `Env.finrank_eq`, `Env.cartan`, `Env.isKilling`, `Env.curvature` | `Envelope.lean` |
| **Proposition 7.5** (Symmetric and antisymmetric channels) | `IsCarrier.channels_symmetric`, `IsCarrier.channels_antisymmetric`, `associator`; `IsCarrier.irreducible_sym`, `IsCarrier.irreducible_ext`; `IsCarrier.irreducible_der`, `IsCarrier.schur_der`, `IsCarrier.der_simple` | `Channels.lean`; `Irreducible.lean`; `AdjointModule.lean`; `DerSimple.lean` |
| **Lemma 7.6** (Orthogonal marking lemma) | `orthogonal_marking`, `mem_stabLie`; `marking_linear` | `Markings.lean` |
| **Lemma 7.7** (Preserving the focal set preserves the cubic) | `IsCarrier.focal_set` | `Reconstruction.lean` |
| **Theorem 7.8** (The **273**), without the Jacobi operator | `IsCarrier.two_seventy_three`, `IsCarrier.crossed_sequences`; `IsCarrier.irreducible_ext`, `IsCarrier.irreducible_tangent`; `IsCarrier.normal_fields` | `Channels.lean`; `Irreducible.lean`; `NormalFields.lean` |
| **Corollary 7.9** (The ladder), without index and nullity | `IsCarrier.ladder`; `IsCarrier.normal_fields`, `IsCarrier.der_of_tangent` | `Channels.lean`; `NormalFields.lean` |
| Corollary 7.9, from its proof, the row of `𝕆`: the modules with a Casimir value of at most 24 are **1**, **26**, **52** and **273** | `F4.casimir_le`, `F4.casimir_constituents` | `CasimirF4.lean` |
| Remarks 7.1 to 7.5 | not formalized (commentary) | |
| **Proposition 8.1** (The cubic primary) | `cubic_primary`; `mode_comm`, `vir_comm`, `vir_vac`, `vir_conformalVector` | `CubicPrimary.lean`; `Fock.lean` |
| **Proposition 8.2** (Operator products recover `q` and `*`) | `operator_products` | `CubicPrimary.lean` |
| **Proposition 8.3** (Tensor stabilizer at the chiral level) | `heisenberg_automorphisms`, `cubic_stabilizer` | `CubicPrimary.lean` |
| **Proposition 8.4** (The invariant weight-three space) | `IsCarrier.invariant_weight_three` | `InvariantStates.lean` |
| Remark 8.1 | not formalized | |
| **Proposition 8.5** (The parameter space of Albert markings) | `IsCarrier.markings_orbit`; `IsCarrier.markings_components` | `Markings.lean`; `Components.lean` |
| Remark 8.2, `d` and `-d` are in the same component | `neg_mem_component` | `Components.lean` |
| **Corollary 8.6** (The full-carrier deformation space) | `IsCarrier.full_orbit`, `IsCarrier.full_orbit_decomposition` | `Markings.lean`; `FullOrbit.lean` |
| **Proposition 9.1** (The three levels are forced) | `levels` | `Levels.lean` |
| **Proposition 9.2** (The carrier alone is abelian), from the commutator formula | `carrier_abelian`, `IsCarrier.alternating_zero` | `Abelian.lean` |
| **Theorem 9.3** (No invariant weight-three vacuum primary), the isomorphism `(V₃)^𝔤 ≅ (Sym³ 𝔤)^𝔤 ⊕ ℂ∂T`, at every level | `invariants_weight_three_equiv`, from `CurrentModule.invThree_le_range` and `cubic_injective`; `IsCarrier.invariants_weight_three_equiv` for `𝔣₄` | `VacuumThreeIso.lean`, `VacuumCubic.lean` |
| **Theorem 9.3**, that `V^k(𝔣₄)` and its quotients have no such primary | `IsCarrier.invariants_weight_three_univ`, `IsCarrier.no_weight_three_primary`, `IsCarrier.no_weight_three_primary_univ`, `IsCarrier.invariants_weight_three_simple`; `CurrentModule.weight_three`; `currentUniv`, `CurrentModule.simple` | `NoWeightThree.lean`; `VacuumThree.lean`; `SimpleVacuum.lean` |
| `(Sym³ 𝔣₄)^{F₄} = 0`, used in Theorem 9.3 | `IsCarrier.no_invariant_cubic`, `IsCarrier.der_cubic_zero`; `IsCarrier.der_form_unique`, `IsCarrier.der_linear_zero` | `Conjugation.lean`; `DerSimple.lean` |
| Equation (30), `Δ₂₆(k) = 6/(k+9)` with `C₂(26) = 12` | `IsCarrier.casimir_26`; `IsCarrier.top_vector_weight`; `F4.casimir_omega4`, from the root system | `TopWeight.lean`; `LocalExtension.lean`; `CasimirF4.lean` |
| Theorem 9.4 (Uniqueness of the level-nine cubic intertwiner), that the equivariant maps `26 ⊗ 26 → 26` are the multiples of `*` | `IsCarrier.product_unique` | `Abelian.lean` |
| Theorem 9.4, the fusion coefficient `N^{(9)ω₄}_{ω₄ω₄} = T^{ω₄}_{ω₄ω₄} = 1` of the formula of Kac and Walton | `F4.fusion_omega4`, from `F4.affineWeyl_free`, `F4.kacWalton_eq`, `F4.tensorMult_26`; `F4.level_constituents`, `F4.dot_constituents` | `FusionF4.lean`, `AlcoveF4.lean` |
| Corollary 9.5 (The level-nine self-fusion is untruncated), for the fusion coefficients, at every level `k ≥ 2`; the dimensions `1, 26, 52, 273, 324` | `F4.self_fusion`; `F4.weylDim_constituents` | `FusionF4.lean` |
| **Theorem 9.6** (No ordinary local extension at level nine), from the grading | `IsCarrier.no_local_extension`, `IsCarrier.not_summand`; `top_weight` for the twist | `LocalExtension.lean`; `TopWeight.lean` |
| Remarks 9.1 to 9.5 | not formalized, except the constants `3δ/4` and `3δ/8` of Remark 9.4 (`der_constants`) | `Contractions.lean` |
| **Lemma 9.7** (The invariant form on the carrier inside `𝔢₆`) | `Env.killing_vec`; `Env.trace_mulV` | `Envelope.lean` |
| **Lemma 9.8** (`D` in terms of `q` and `*`, and three contractions) | `inner_der`, `contr_der_one`, `contr_der_two`, `contr_der_three`, `der_constants` | `Contractions.lean` |
| `V^k(𝔢₆)`, its operators `L_n` for `n ≥ -1`, its invariant form, its universal property | `univ`, `univ_virasoro`, `univ_properties`, `univ_lift`; `AffineModule.form_unique`, `AffineModule.form_symm`, `AffineModule.virasoro_unique` | `UniversalE6.lean` |
| **Theorem 9.9** (The level-six cubic primary) | (i) to (iv): `AffineModule.level_six_cubic`; (i) `univ_cubic_ne_zero`; (ii) `univ_primary`; (iv) `univ_null_levels` | `CubicE6.lean`; `UniversalE6.lean` |
| Theorem 10.1 (The negative-level pair), only the central charges and the equality of the conformal vectors | `negative_level`; `univ_conformal_pair`, `AffineModule.conformal_pair`, `AffineModule.sugawara_modes` | `Levels.lean`; `ConformalPair.lean` |
| Theorem 10.1, the top component **26** of the second summand and its conformal weight 1 | `AffineModule.top_26`, `AffineModule.top_26_weight` | `TopE6.lean` |
| **Theorem 10.2** (The norm and the null levels of the cubic) | `univ_null_levels`; `AffineModule.norm_cubic`, `AffineModule.null_levels`; `AffineModule.rad_maximal` | `UniversalE6.lean`; `CubicE6.lean`; `AffineE6.lean` |
| Remark 10.1, the norm in the four rows | `VacuumModule.norm_cubic` | `AffineForm.lean` |
| **Theorem 10.3** (The cubic is singular at level minus six) | `AffineModule.singular_minus_six`, `univ_null_levels` | `CubicE6.lean`; `UniversalE6.lean` |
| **Proposition 10.4** (Central-charge sign involution) | `sign_involution` | `Levels.lean` |
| Remarks 10.2 to 10.5 | not formalized (commentary) | |
| **Proposition 11.1** (The invariant primary plane at `c = 26`) | `IsCarrier.primary_plane`, `invStates27_eq` | `PrimaryPlane.lean` |
| Appendix B, the harmonic projection, and (39) | `laplacians`, `harmonic_projection`; `central_charge` | `PrimaryPlane.lean`; `Rank27.lean` |
| **Proposition B.1** (The rank-27 background-charge no-go) | `psi_primary_iff`; `nogo_consequences` | `Rank27.lean`; `PrimaryPlane.lean` |
| Remark B.1 | not formalized (commentary) | |

The other files contain tools: `SymTensor.lean` (`Sym²` and a criterion for irreducibility), `TraceForm.lean` (signs of
traces), `PeirceCoord.lean` and `Cone.lean` (Peirce coordinates, the operators `U_a` and the cone), `WeightThree.lean`
and `Primary.lean` (the states of weight three of the Heisenberg algebra), `DerTrace.lean` and `Affine.lean` (a trace
identity and the modes of `Ŵ_d`), `VacuumFunctional.lean`, `UniversalModule.lean` and `LoopModule.lean` (the universal
vacuum module of an affine Lie algebra).

## Where the formal statement differs from the paper

- **`F₄`, `E₆₍₋₂₆₎`, `Spin(9)`, `Spin(8)`** are the groups themselves: `Aut(J)`, `Str₀(J)`, and the stabilizers of a
  primitive idempotent and of a frame in `Aut(J)`; `𝔣₄` is `Der(J)` and `𝔢₆` is `str₀(J)`, the Lie algebra of the norm
  isometries. Proved are the dimensions 52, 78, 79, 36, 28 of the Lie algebras, that `Der(J)` is simple for `n = 26`
  (`IsCarrier.der_simple`), that `str₀(J)` is semisimple with the Cartan decomposition `Der(J) ⊕ V`, and that the last
  two Lie algebras are those of the skew operators of a space of dimension 9 and 8. That the groups are the Lie groups
  with these names is not proved.
- **Topology.** `GL(J)` has the topology of the matrix entries, and `Str₀(J)` is the connected component of 1 in the
  group of all norm isometries, as in the paper. The isomorphisms `ℳ ≅ G/K` of Theorems 2.4 and 3.1 are bijections that
  commute with `G`. A tangent space `T₁ℳ` is the set of the velocities of the curves in `ℳ`, and the tangent space of an
  orbit is the image of the Lie algebra. "Of dimension 16" and "of dimension 24" in Theorem 4.2 refer to these tangent
  spaces. No manifold structure is used.
- **Theorem 2.4** is proved for the algebras `ℝ1 ⊕ V` of rank three, not for every rank. The cone `Ω` is the set of the
  `x` with `L_x` positive definite; that it is the set of the squares of the invertible elements is
  `IsCarrier.cone_eq_squares`. That `Aut(J)` is connected for `n = 5, 14, 26` is proved (`AutConnected.lean`), where the
  paper quotes it.
- **Proposition 2.2.** The Lie algebra of a group of matrices is here the set of the `X` with `exp(sX)` in the group for
  all real `s` (`lie_groups`). That the groups are Lie groups with this Lie algebra is the theorem on closed subgroups,
  which is not in Mathlib.
- **Theorem 3.1.** The names of the groups in the table of the paper are not treated.
- **Propositions 5.1 and 5.2.** The spin modules are described by the Clifford algebra of the vector module. The
  operators `γ(y) = √8 L_y`, `y ∈ V₀(p) ∩ V`, satisfy `γ(y)² = q(y,y)` on `V_½(p)`, and for orthogonal `x`, `y` the
  derivation `D_{x,y}` is `½ x ∧ y` on the vector module and `¼ γ(x)γ(y)` on `V_½(p)` (`spin_module`). In the same way
  `V₂₃` and `V₃₁` are the two half-spin modules for the vector module `V₁₂` (`triality`). No separate definition of the
  group `Spin` is used. Nothing is proved on the Furstenberg boundary.
- **Propositions 5.4 and 7.5, Theorem 7.8.** That the modules of dimension 126, 324, 273 and 52 are irreducible is
  proved over `ℝ`, for the groups `Aut(J)` and the stabilizer of `p`, with a criterion for a linear form and its
  stabilizer (`zonal`, `tensor_irreducible`) in place of characters. The analogue of the first one is proved for
  `n = 14, 26` (for `n = 5` it is 0), of the second for every `n`, of the third for `n = 5, 14, 26`, of the last for
  `n = 26`; for `n = 8` the first and the third are not treated. The names of the modules are not used.
- **Proposition 5.6.** "The octonionic Hopf fibration" is the map `(|x|² - |y|², 2x̄y)`. Proved is that it maps the
  sphere onto the sphere and that each fibre is in bijection with a sphere in `𝔸` (`hopf_sphere`).
- **Proposition 6.1** holds over every field with `6 ≠ 0` and for every eiconal algebra; the Albert algebra over `ℂ` is
  the case `albertModel ℂ`. "Rank one" is the condition `X^# = 0`. That this locus is an orbit of `E₆(ℂ)` is not proved.
- **Lemma 7.1.** "One of Cartan's irreducible cubics" is replaced by: harmonic, and `dim V ≥ 3`. This is the weaker
  hypothesis, and Cartan's classification is not used. In dimension 2 the cubic `Re z³` satisfies both equations, and
  its unitization `ℝ³` is not simple. In dimension 27 the isomorphism with `H₃(𝕆)` is proved, with the uniqueness of the
  octonions over `ℝ`.
- **Lemma 7.7** assumes only `g(M₊) ⊆ M₊`. The proof does not use isoparametric geometry: idempotent vectors `w`, `w'`
  with `q(w,w') = -3` satisfy `w * w' = -w - w'`, so `g` maps frames to frames.
- **Theorem 7.4** is proved for the four algebras of rank three. `strz E` is defined by the equation `(dN)_z(Xz) = 0`.
  The symmetric space is not constructed, and the curvature is the operator `-[[x,z],y]`.
- **Theorem 7.8 and Corollary 7.9.** `T_d(O(26)·d)` is the image of `A ↦ A·d` on `𝔰𝔬(V)`. For a tensor `t` on any
  Euclidean space `A·t` is the velocity at `s = 0` of the curve `exp(sA)·t` (`mem_stabLie`, `hasDerivAt_orbit`). In
  Corollary 7.9 only the four algebraic columns are proved. Of the statement on Jacobi fields the algebraic part is
  proved: the normal parts of the Killing fields `x ↦ Ax` along the focal manifold form a space isomorphic to
  `𝔰𝔬(V)/Der(J)`, equivariantly, for all four algebras (`IsCarrier.normal_fields`). That they are Jacobi fields, and
  that there are no others, is not proved.
- **Section 8.** The Heisenberg algebra acts on the polynomials in the variables `a^i_{-m-1}`, which is the Fock space,
  and `L_n` is the operator `½ Σ :a^i_j a^i_{n-j}:`. Vertex operators are not used: `a_{x(n)}` is a mode. An
  automorphism in Proposition 8.3 is a linear bijection that fixes the vacuum, commutes with `L_0` and maps the modes of
  a state of weight one to the modes of its image. Proposition 8.4 is proved over every field that contains `ℝ`.
- **Proposition 8.5.** The two components are proved, for `dim V ≠ 8`. They are the two sets of the `g·d` with
  `det g = 1` and with `det g = -1`; both are compact. "Diffeomorphic" is not treated.
- **Proposition 9.2** starts from the commutator formula `[x_m, y_n] = β(x,y)_{m+n} + m F(x,y) δ_{m+n,0}` of the
  weight-one currents (`Currents`) and not from the axioms of a vertex algebra. The paper reads `Hom_{F₄}(Λ²V, V) = 0`
  from a decomposition; here it is proved with the Peirce reflections, for `n = 14` and `26`. For `n = 8` it is false,
  since there `V` is the adjoint module of `SU(3)`.
- **Theorem 9.3, the isomorphism.** `𝔤` is a real Lie algebra with an invariant form `Φ` and a basis with
  `Φ(e_a, e_b) = ε δ_{ab}`, `ε ≠ 0`, which is the compact form of the paper's complex algebra. Two conditions stand for
  "simple": an invariant linear form is 0, and an invariant bilinear form is a multiple of `Φ`. They are proved for `𝔣₄`
  (`IsCarrier.der_linear_zero`, `IsCarrier.der_form_unique`), and for another simple Lie algebra they are quoted.
  `(Sym³ 𝔤)^𝔤` is the space of the invariant symmetric trilinear forms on `𝔤` with values in `K` (`invCubic`), and the
  map sends `F` to `Σ F(e_a, e_b, e_c) J_{-1}(e_a)J_{-1}(e_b)J_{-1}(e_c)|0⟩`. It is onto in every vacuum module, so also
  in every quotient, and injective in `V^k(𝔤)`. The theorem of the paper leaves out `k = -h^∨`, where the Sugawara
  vector has no normalization, and the text after its proof covers it. With `∂T = L_{-1}T` for the vector `T` below the isomorphism holds there too.
- **Theorem 9.3 for `𝔣₄`.** Here `(Sym³ 𝔤)^𝔤 = 0`, so the isomorphism says that the
  invariant vectors of weight three in `V^k(𝔣₄)` are the line of `∂T ≠ 0`. This is proved at every level, also at
  `k = -9`. The algebra is the compact form `Der(J)` and the module is over any field `K` that contains `ℝ`; the form is
  `1/18` of the Killing form, that is `h^∨ = 9`. The theorem of Poincaré, Birkhoff and Witt is not used: in every module
  that is generated by the vacuum the vectors of weight three are the image of the tensors of degree 1, 2 and 3, and an
  invariant vector in the image is the image of an invariant tensor. That there is no invariant of degree 3 is proved
  without the degrees 2, 6, 8, 12: every derivation of `J` is conjugate to its negative by a product of Peirce
  reflections (`IsCarrier.der_conj_neg`). The descendant `∂T` is `L_{-1}T` for `T = Σ_a J_{-1}(e_a)J_{-1}(e_a)|0⟩`,
  which is the Sugawara vector without the factor `1/(2(k+h^∨))`. The operators `L_{-1}`, `L_0`, `L_1` are given by
  their brackets with the modes; that the modes of the Sugawara vector satisfy the same conditions is quoted. "A
  quotient" is a quotient by a subspace that is stable under the modes and under these three operators, and "the simple
  quotient" is the one by the largest subspace that is stable under the modes and `L_0` and does not contain `|0⟩`; that
  `L_{-1}` and `L_1` descend to it is proved. For a general Lie algebra with a positive definite invariant form
  `CurrentModule.weight_three` has the conditions on the invariants of degree 1, 2 and 3 as hypotheses.
- **Theorem 9.4 and Corollary 9.5.** The root system of `𝔣₄` is given in coordinates: a weight is the vector of its
  Dynkin labels, the simple roots are the rows of the Cartan matrix, and the 24 positive roots are a list. The tensor
  product multiplicity `T` is defined by the formula of Brauer and Klimyk, and the fusion coefficient `N` by the formula
  of Kac and Walton, as a sum over the affine Weyl group. That these numbers are multiplicities of modules of `Der(J)`
  and dimensions of spaces of intertwining operators is not proved, and the coordinates are not connected with a Cartan
  subalgebra of `Der(J)`. The alcove argument gives `N = T` at every level `k ≥ 2`, and `k = 9` is a case
  (`F4.self_fusion`).
- **Theorem 9.6.** `𝒜` is a vector space over `K` with operators `J_n(B)`, `B ∈ Der(J)`, and `L_0`. It is the sum of
  subspaces on which `L_0` is `m/2`, `m = 0, 1, 2, …`; a vertex operator algebra has only the even `m`. Of "the same
  conformal vector" the proof uses only that `L_0` is given by the formula of Sugawara on the vectors that all
  `J_n(B)` with `n > 0` kill. "Contains `M` as a direct summand" is replaced by an injective linear map `M → 𝒜` that
  commutes with the modes, and `M` is any module with a top component of type **26**. These hypotheses are weaker than
  those of the theorem; the text after the proof in the paper has them too, with eigenvalues of `L_0` in `½ℤ`. The
  module `L_9(𝔣₄; ω₄)` itself is not constructed; the hypotheses on the top component hold for the vectors
  `X_{x,-1}|0⟩` in the vacuum modules of `𝔢₆` (`AffineModule.top_26`). The sentence of the proof on commutative
  algebra objects is not formalized.
- **Lemma 9.7.** The form is `1/24` of the Killing form. That this is the form with long roots of squared length 2,
  since `h^∨ = 12`, is quoted.
- **Section 9.6 and Section 10.** `V^k(𝔢₆)` is the module with one generator `|0⟩` and the relations of the affine
  algebra at level `k` and `u_n|0⟩ = 0` for `n ≥ 0`, over any field `K` that contains `ℝ`. The theorems are proved for
  every module with these relations (`AffineModule`) and then for `V^k(𝔢₆)`. "Zero in the simple quotient" is stated as:
  contained in a submodule that is stable under the modes and `L_0` and does not contain `|0⟩`. The operators `L_n`,
  `n ≥ -1`, are defined by their brackets with the modes and by `L_n|0⟩ = 0`, and these conditions determine them
  (`AffineModule.virasoro_unique`). For `k ≠ -12` the modes of the Sugawara vector satisfy the same conditions; that is
  a standard fact which is not proved here. Proved is that the modes `u_n`, `n ≥ 1`, map this vector to `u_{-1}|0⟩` for
  `n = 1` and to 0 for `n ≥ 2` (`AffineModule.sugawara_modes`). The operators exist for `k = -12` too, so that the
  condition `k ≠ -12` does not occur.
- **Theorem 9.9 (i).** The paper gets `Ŵ_d ≠ 0` from the theorem of Poincaré, Birkhoff and Witt, which is not in
  Mathlib. Here it follows from the norm for `k ≠ 0, -3, -6`, and in general from a map `V^k → V^1 ⊗ V^{k-1}`.
- **Theorem 9.9 (ii).** The paper gets `J_{A,1}Ŵ_d = 0` because `𝔣₄ ⊗ 26` does not contain the **52**. Here it follows
  from the identity `Tr(L_z A A') = 0` for `z ∈ V` and derivations `A`, `A'`, which holds for `n = 26`
  (`IsCarrier.trace_mul_der_der`). For the other three algebras the same computation gives a trace with the factor
  `26 - n` (`IsCarrier.trace_idem_half`).
- **Theorem 10.1.** Proved are the two central charges, and that the Sugawara vectors of `𝔣₄` and of `𝔢₆` have the same
  image in `L₋₃(𝔢₆)`. So the subalgebra that is generated by the currents of `𝔣₄` contains the conformal vector of
  `L₋₃(𝔢₆)`. For `k ≠ -9, -12` this holds exactly at `k = -3` and at the trivial level `k = 0`; the paper does not state
  this converse. Both algebras have the same level `k`, since the form `1/24` of the Killing form of `𝔢₆` restricts to
  `1/18` of the Killing form of `𝔣₄`. The vectors `X_{x,-1}|0⟩`, `x ∈ V`, are a top component of type **26** for the
  currents of `𝔣₄` in every vacuum module of `𝔢₆`. Their weight is 1 for `L_0` of `𝔢₆` and `6/(k+9)` for the Sugawara
  operator of `𝔣₄`, and the two agree only for `k = -3`. The rest of the theorem is not proved, see below.
- **Theorem 10.2.** The paper proves the converse with the invariants of `𝔣₄` in weight three. Here it is proved
  directly: at `k = 0, -3, -6` the state `Ŵ_d` is in the radical of the invariant form.
- **Remark 10.1.** `VacuumModule.norm_cubic` has `ℓ = κk`. It is an identity for the modes of `Der(J) ⊕ V`, for any form
  that satisfies the rule for `X_{-1}` and `X_1`.
- **Proposition 11.1 and Proposition B.1.** The coefficient `E` of (40) is called `P` in Lean. The unit vector along `1`
  is `r·1` with `3r² = 1`.

## Not formalized

- **In Theorem 9.4:** that the dimension of the space of intertwining operators is the number that the formula of Kac
  and Walton gives, and that the leading coefficient of a nonzero intertwining operator is not zero. **In Corollary
  9.5:** the isomorphism for `M ⊠ M`. They need intertwining operators, the Verlinde formula and the fusion product of
  modules over `L₉(𝔣₄)`, which are not in Mathlib.
- **The rest of Theorem 10.1:** that the image of `V⁻³(𝔣₄)` in `L₋₃(𝔢₆)` is the simple module `L₋₃(𝔣₄)`, and the
  decomposition of `L₋₃(𝔢₆)` into two modules. The paper cites both.
- **The Jacobi operator of the focal manifold**, that is the identification of the fourth space in Theorem 7.8 and in
  Theorem 1.1 (ii) with the kernel of this operator, and the index and nullity in Corollary 7.9.
- **Manifolds:** the diffeomorphisms with the homogeneous spaces in Theorem 4.2 and Propositions 5.1 and 8.5, the
  Furstenberg boundary, the parallel tensors and the intrinsic torsion in Theorem 7.4.
- **The invariants of `V_{D₂₆}` in Section 11.3**, which the paper gets from the exterior powers of `𝔣₄`.
- Remarks 2.1, 4.1, 4.2, 5.1 to 5.4, 6.1, 7.1 to 7.5, 8.1, 9.1 to 9.3, 9.5, 10.2 to 10.5 and B.1, which are commentary
  or refer to cited results, the Tits construction in Section 7, the decomposition in Appendix A, and the record of the
  numerical checks in Appendix C.
