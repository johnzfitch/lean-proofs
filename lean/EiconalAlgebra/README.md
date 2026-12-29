# Eiconal Algebras in Dimension Twenty-Six in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Eiconal Algebras in
Dimension Twenty-Six* ([`eiconal-algebras/eiconal26.tex`](https://github.com/johnzfitch/eiconal-algebras)).

The numbered theorems, propositions, lemmas and corollaries of Sections 3 to 10 are proved, some in a
slightly different form, listed below. Of Sections 11 to 13, which rest on the classification of simple
Lie algebras, only the parts that do not use it are proved; the library `F4Rigidity`, which imports this
one, is on Sections 11 and 12. The proofs use no classification theorem.
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements. Hypotheses that stand in a
`variable` line of the source, such as `hB : E.B.Nondegenerate`, are not repeated there.

## Statements

`k` is a field of characteristic zero, in Section 3 except Corollary 3.3 any field with `6 ≠ 0`, and `n = dim V`.

| Paper | Lean | File |
|---|---|---|
| Hypothesis 2.1 | the hypotheses `[CharZero k]`, `[FiniteDimensional k V]` of the theorems | |
| Definition 2.1 (Albert algebra) | `IsAlbert`, `IsExceptional`, `IsSpecial`; `IsAlbert.central`; `isAlbert_iff_herm3`; `exists_albert_dim_54` | `Special.lean`; `Central.lean`; `Coordinates.lean`; `Remarks.lean` |
| Definition 2.2 (Cubic norm data) | `CubicData`, `CubicNorm` | `CubicNorm.lean` |
| Remark 2.1, `J_spin(W, q)` | `JSpin`, `JSpin.quadratic`, `JSpin.isSimpleRing`; `JSpin.not_isSimpleRing_line`; `JSpin.genericDegree_eq_two` | `SpinFactor.lean`; `Remarks.lean` |
| Definition 3.1 (Eiconal algebra) | `MetricAlgebra`, `EiconalAlgebra` | `Basic.lean` |
| Theorem 3.1 (Unitization) | `unitization`; `trace_zero_space`, `traceZeroEquiv`, `traceZeroEquiv_form`, `traceZeroEquiv_mul` | `CubicNorm.lean` |
| Corollary 3.2 (Polarized eiconal identity) | `polarized` | `Basic.lean` |
| Corollary 3.3 (Eiconal form) | `eiconal_equation`, `MetricAlgebra.eiconal_iff` | `Basic.lean` |
| Lemma 4.1 (Degree exactly three) | `genericDegree_eq_three`, `generic_invariants_unique` | `Degree.lean` |
| Remark 4.1 (`dim V = 1`) | `one_dim`, `line_norm`, `lineEquiv_mul` | `Degree.lean` |
| Proposition 4.2 (Separability) | `separable`, `semisimple`, `minimal_ideal_simple` | `Semisimple.lean` |
| Theorem 5.1 (Dichotomy) | `dichotomy`; `both_branches_occur` | `Dichotomy.lean`, `AlbertModel.lean` |
| Example 5.1 (Both branches are realized) | `albert_branch_occurs`; `spin_branch_occurs` | `AlbertModel.lean`, `Dichotomy.lean` |
| Remark 5.1 (What the cubic axioms cannot see) | `hostile_control`, `traceForms_isometric` | `Remarks.lean` |
| Theorem 6.1 (Six ways to recognize the Albert algebra) | `recognition`, `recognition_spin` | `Dichotomy.lean` |
| Remark 6.1 (a test by an `s`-identity) | `triple`, `quadU`, `glennieH`, `glennie`, `IsSpecial.glennie`, `Herm3.glennie_value`, `Herm3.glennie_traceless`, `isAlbert_of_glennie`, `herm3_isExceptional`; `isAlbert_iff_glennie` | `Glennie.lean`; `GlennieCriterion.lean` |
| Definition 7.1 (Cubic defect), Theorem 7.1 (Defect kernel) | `cTri`, `Dc`; `derEquiv`, `derEquiv_apply`, `finrank_Der` | `Defect.lean` |
| Remark 7.1 (A trace that is not the trace) | `trace_mulLeft`, `tr_spinEquiv`; `trace_not_proportional` | `SpinFactor.lean`; `Remarks.lean` |
| Corollary 7.2 (Central constructor) | `central_constructor` | `Dichotomy.lean` |
| Definition 8.1 (Jordan curvature) | `delta`, `Rstar`, `curvature_operator` | `Curvature.lean` |
| Theorem 8.1 (i), (ii); (iii) | `lie_mulLeft`, `curvature_operator`; `range_Rstar` | `Curvature.lean`, `Projection.lean` |
| Corollary 8.2 (Curvature rank selector) | `curvature_rank` | `Dichotomy.lean` |
| (23), the decompositions on the Albert branch | `albert_decomposition` in the library [`AlbertModules`](../AlbertModules/README.md) | |
| (24), the decompositions on the spin branch | `spin_decomposition`; `spin_vector`, `spin_symSq`, `spin_altSq`; `TwoTensor.finrank_altSq`, `TwoTensor.finrank_symSq` | `SpinModules.lean`; `SecondTensors.lean` |
| Proposition 9.1 (Invariant forms on `V`) | `invariant_forms`, `invariant_polynomials`; `invPoly_eq_adjoin`, `algebraicIndependent_form_cubic` | `Dichotomy.lean`; `InvariantPolynomials.lean` |
| Remark 9.1 | not formalized (commentary) | |
| Definition 10.1 (Metric trace vector) | `rho`, `Mop`, `normSq`, `definition_ten_one` | `Contraction.lean` |
| Lemma 10.1 (Contraction) and (27) | `contraction`, `trace_Mop` | `Contraction.lean` |
| Lemma 10.2 (Gram form) | `gram_form` | `Contraction.lean` |
| Proposition 10.3 (Curvature trace) | `trace_Rstar` | `Curvature.lean` |
| Proposition 10.4 (Defect identity and defect trace), and (32) | `defect_identity`, `trace_DstarD`; `defect_identity_general` | `DefectIdentity.lean` |
| Text after Proposition 10.4: (D) is equivalent to (26) and weaker than (E) | `defect_identity_iff_contraction`; `SymZero.defect_identity_weaker` | `Projectors.lean`; `WeakIdentity.lean` |
| Remark 10.1 (Why the coefficients are what they are) | `defect_trace_split`; `casimir`, `casimir_vector`, `casimir_harmonic`, `casimir_defect` | `Projectors.lean`; `Casimir.lean` |
| Theorem 10.5 (Spectral constants) | `spectral_albert`, `spectral_spin` | `Dichotomy.lean` |
| Corollary 10.6 (A universal defect coefficient) | `universal_defect`; `curvature_coefficient` | `Spectral.lean`, `Dichotomy.lean` |
| Remark 10.2 (Normalizing the defect) | `normalized_defect` | `Spectral.lean` |
| Theorem 10.7 (The trace vector decides) | `tracevector_zero`, `tracevector_ne`, `tracevector_exclusive` | `Dichotomy.lean` |
| Remark 10.3 (Which dimensions) | `dimensions_rho_zero`, `four_rows`; `dimensions_of_isSimpleRing`, `dimension_two`; `four_rows_occur` | `Projection.lean`, `Dimensions.lean`, `AlbertModel.lean` |
| Remark 10.4 (A second proof of the dichotomy); by another proof | `isAlbert_iff_rho`, `isSpinBranch_iff_rho` | `Dichotomy.lean` |
| Lemma 10.8 (Idempotent vectors) | `IsIdem`, `half`, `neg`; `IsIdem.form`, `IsIdem.decomp`, `IsIdem.form_half`, `IsIdem.form_neg`, `form_half_neg`; `IsIdem.neg_mul_neg`, `IsIdem.half_mul_neg`, `IsIdem.clifford`; `IsIdem.finrank_half_rho`, `IsIdem.finrank_neg_rho` | `Peirce.lean`; `Dimensions.lean` |
| Lemma 10.9 (Frames) | `exists_isIdem_of_pos`; `Frame`, `exists_frame` | `Peirce.lean` |
| Theorem 10.10 (The four dimensions) | `dimensions`; `two_pow_dvd_finrank` | `Dimensions.lean` |
| Lemma 10.11 (Components of a frame) | `Frame.mul_ab`, `Frame.form_ab`; `Frame.U`, `Frame.U_le_neg`, `Frame.decomp`, `Frame.form_U_rot`, `Frame.form_U_rot'`, `Frame.mul_mem`; `Frame.comp`; `Frame.finrank_U` | `Peirce.lean` |
| Composition algebras, (38) and (39) for `x` and `z` orthogonal to 1 | `CompAlg`; `CompAlg.comp_four`, `CompAlg.skew_left`, `CompAlg.skew_right`, `CompAlg.left_two`, `CompAlg.right_two` | `Hurwitz.lean` |
| Lemma 10.12 (Doubling) | `CompAlg.exists_oct` | `Hurwitz.lean` |
| Theorem 10.13 (Octonion coordinates) | `Frame.compAlg`; `Frame.exists_coord`, `Frame.Coord.map_form`, `Frame.Coord.map_mul`, `exists_coordinates`; `herm3_of_rho_zero` | `Coordinates.lean` |
| Text after Theorem 10.13, for `n = 26` | `isExceptional_of_rho`, `isAlbert_iff_rho`, `dichotomy`; `isAlbert_iff_herm3` | `Exceptional.lean`, `Dichotomy.lean`; `Coordinates.lean` |
| Proposition 10.14 (Converse to the defect identity) | `MetricAlgebra.defect_converse`; `MetricAlgebra.eiconal_of_contraction`; the trace identity (T): `MetricAlgebra.Uni.traceData`, `JordanTrace.TraceData` | `Converse.lean`; `JordanTrace.lean` |
| Text after Proposition 10.14, for `n = 1` and `n = 2` | `defect_converse_fails_one`, `defect_converse_fails_two`; not in the paper: `MetricAlgebra.defect_converse_two`, `MetricAlgebra.defect_converse_anisotropic` | `ConverseSmall.lean`; `ConverseTwo.lean` |
| Lemma 11.1 (Dimension-52 rigidity) | in the library [`F4Rigidity`](../F4Rigidity/README.md): `rigidity` | |
| Theorem 11.2 (The 52-plane constructor), only the normalization at the end | `fiftyTwo_spec`, `fiftyTwo_choices`, `fiftyTwo_neg`, `fiftyTwo_isAlbert` | `Constructors.lean` |
| Corollary 11.3 (Projector), only the meaning of (41) | `bracket_closed_iff` | `Projectors.lean` |
| Corollary 11.4 (Embedded 273), only the dimension of the complement | `finrank_orthogonal_273` | `Projectors.lean` |
| Corollary 11.5 (Two-level operator), only the projector | `two_level_projector` | `Projectors.lean` |
| Corollary 11.6 (Curvature), only the projector and the last sentence | `curvature_projector`; `curvature_rank` | `Projectors.lean`; `Dichotomy.lean` |
| Corollary 11.7 (Defect only), only the projector and the last sentence | `defect_projector`; `defect_scaled` | `Projectors.lean` |
| Remark 11.1, the first sentence; condition (42) over `ℝ` | `central_constructor`; `irreducible_of_symInvariants` | `Dichotomy.lean`, `Constructors.lean` |
| Corollary 11.8 | in the library `F4Rigidity`: `abstract_module`, `abstract_construct` | |
| Theorem 12.1 (Bare cubic on a 26-space), only the normalization by the cube root and two steps before it | `smul_one_mem_ker_Dc_iff`, `nondegenerate_of_irreducible`; `bareCubic_spec`, `bareCubic_root`, `bareCubic_independent`, `bareCubic_isAlbert` | `Constructors.lean` |
| Remark 12.1 (The factor in each direction) | `direction` | `Constructors.lean` |
| Remark 12.2 | not formalized (commentary) | |
| Theorem 13.1 is `bare_cubic_27` in the library [`BareCubic`](../BareCubic/README.md). Here only (iii) for the norm of an Albert algebra, and one sentence of Step 4 of the proof | `basepoint_isAlbert`, `isAlbert_of_similar`; `exists_isometry` | `AlbertIsotopes.lean` |
| Text before Theorem 13.1: over an algebraically closed field all Albert algebras are isomorphic | `albert_unique_of_isAlgClosed` | `Isotopy.lean` |
| Corollary 13.2 (From 78 to 52 dimensions); the types `E₆` and `F₄` are in `BareCubic` | `normStab_eq`, `finrank_normStab`, `basepoint`; `recovery_albert`, `recovery`, `isInvertible_iff` | `Constructors.lean`; `Isotopy.lean` |

## Where the formal statement differs from the paper

- **Another route.** The paper's first proof of Theorem 5.1 uses the classification of simple Jordan
  algebras over an algebraically closed field and descent. Here everything in Sections 5 to 10 is decided
  by the trace vector `ρ`, as in Theorem 10.7 and in the text after Theorem 10.13. If `ρ ≠ 0`, the
  isomorphism with `k ⊕ J_spin(W, q)` is written down over `k`. If `ρ = 0`, `J` is simple
  (`isSimpleRing_of_rho`), and it is exceptional by a computation with a frame (`isExceptional_of_rho`,
  for `n ≥ 17`). The paper quotes from the literature that `H₃(𝕆)` is exceptional. Weyl's theorem and the
  theorem that derivations are inner are not used either.
- **"Albert algebra"** (`IsAlbert`) means simple and exceptional. Definition 2.1 also asks that the
  algebra is central. For `J = ke ⊕ V` of dimension 27 this makes no difference: a simple exceptional
  `J` is central (`IsAlbert.central`). For these `J` it is
  proved that `J` is an Albert algebra if and only if `K ⊗ J` is isomorphic to `H₃(𝕆)`, for any
  algebraically closed extension `K` of `k` (`isAlbert_iff_herm3`). For a central simple exceptional
  Jordan algebra that is not given as `ke ⊕ V`, this is not proved.
- **Definition 2.1.** "Special" asks for an embedding in an associative algebra in the universe of `J`
  and `k`. By `IsSpecial.of_map` an embedding in an algebra in any universe gives one, and by
  `special_of_nonunital` so does an embedding in an algebra without identity.
- **Definition 2.2.** The identities of a cubic norm structure are asked over `k` and not over every
  extension. This is the same, since `6 ≠ 0`.
- **Definition 3.1.** The form need not be nondegenerate, and the theorems that need this say so.
- **Proposition 4.2.** "Semisimple" says that `J` is a finite direct sum of minimal ideals, which are
  simple algebras (`minimal_ideal_simple`), and "separable" that this holds after every extension of
  scalars. In Theorem 10.7 too, the statements over `k̄` are proved for every extension field.
- **The octonions** `Oct k` are pairs of quaternions over `k`, with the sum of eight squares as norm.
  Over an algebraically closed field this is the split algebra (`oct_split`, `SplitOctonions.lean`).
- **Example 5.1** is proved over every field of characteristic zero, with the octonions whose norm is
  the sum of eight squares and with the sum of 25 squares. The paper has `k = ℚ`.
- **Theorem 6.1 (f)** is stated over an arbitrary algebraically closed extension field of `k`, where the
  paper has a splitting field.
- **`Λ²V`** is replaced by `so(V, B)`, with which the paper identifies it. `R_* = κ Π` is stated with
  the orthogonal projection `Π` onto the derivations (`IsOrthProj`).
- **Proposition 9.1.** The paper quotes the Chevalley restriction theorem for the Jordan algebra. Here
  invariant polynomials are restricted to the plane of a frame by hand, over `k̄`, and the result
  descends to `k`. It holds for `ρ = 0` and every `n ≥ 3`. A polynomial on `V` is a polynomial in the
  coordinates of a basis, and `Der(J)` acts by derivatives along linear vector fields.
- **Remark 10.4.** The equivalence `J` Albert if and only if `ρ = 0` is proved, but not by the argument
  of this remark, which goes through `𝔣₄`.
- **Lemma 10.11.** For a frame `f` with the vectors `(w₁, w₂, w₃) = (a, b, c)`, the space `f.U` is `V₃`,
  `f.rot.U` is `V₁` and `f.rot.rot.U` is `V₂`. Each formula is stated for one of the three positions, and
  `f.rot` gives the other two. The first formula of (37) is `IsIdem.neg_mul_neg` with `Frame.U_le_neg`.
  The third, which follows from the second by (M), is not stated separately.
- **Theorem 10.13.** `Frame.compAlg` is the composition algebra of (i), for every frame and all `u₂`, `u₃`
  with `B(u,u) = 2`. For (ii), `Frame.exists_coord` gives for every frame three maps from `𝕆` to `V₁`,
  `V₂`, `V₃` that satisfy (40), and `Frame.Coord.map` is the map of (ii) on the matrices of trace zero.
  That the three maps are `x ↦ x̄`, `x ↦ 2 u₃⋆x` and `x ↦ 2 u₂⋆x`, after an isomorphism `𝕆 ≅ V₁`, is in the
  proof and not in the statement. For `J` the isomorphism with `H₃(𝕆)` is stated as an existence
  statement. The last sentence of the text after the theorem, on `n = 5, 8, 14`, is not proved.
- **Equation (24)** is proved for `Der(J) = ker D_c`, over every field of characteristic zero and, in
  `spin_vector`, `spin_symSq` and `spin_altSq`, for every `n ≥ 6`. The paper takes it from the
  representation theory of `𝔰𝔬₂₅`. Here the summands are written down with `ρ` and `W = ρ^⊥`, and they
  are irreducible because the operators `e_i ∧ e_j` for an orthogonal basis of `W` isolate single
  coefficients of a tensor (`TensorFrames.lean`). `Sym²V` and `Λ²V` are the symmetric and the
  antisymmetric tensors in `V ⊗ V`. That the two summands of `Λ²V` are not isomorphic is seen from the
  dimensions.
- **Remark 10.1.** The Casimir operator (`casimir`) is `-∑ π(X_a) π(X^a)` for a basis of `so(V, B)` and
  its dual basis for the form (20). The sign is chosen so that it is `n - 1` on `V`. It does not depend
  on the basis (`casimir_eq_sum`). "Harmonic tensors of degree `d`" are the symmetric `d`-linear forms
  on `V` whose contractions with `B` vanish (`IsHarmonic`).
- **Remark 6.1.** `glennie_value` belongs to the multiplication table of the octonions used here, which
  is the one of the paper; in another table the sign and the index of the unit in the value can differ.
  The places 1, 2, 3 of the paper are 0, 1, 2 here, and the unit `(𝐢𝐣)ℓ` of the paper is `e₇`. The
  intermediate values in the paper are the lemmas `Herm3.glennie_p` and `Herm3.glennie_1` to
  `Herm3.glennie_8`.
- **Proposition 10.14.** In `JordanTrace.lean` the trace identity (T) is a hypothesis, in polarized form,
  on a Jordan algebra with a nondegenerate associative form. The unitization satisfies it
  (`MetricAlgebra.Uni.traceData`).
- **Theorems 11.2 and 12.1.** The paper gets the identity `x ⋆₀ (x ⋆₀ x) = r₀ B(x,x) x` from `𝔣₄`. Here
  it is a hypothesis, with `r₀ ≠ 0`, and what is proved is what the paper does after it. In
  `fiftyTwo_isAlbert` the algebra `ker D_c` is assumed to act irreducibly, and in `bareCubic_isAlbert`
  the stabilizer of `C` is assumed to act irreducibly and to preserve a form `B₀ ≠ 0`.
- **Corollaries 11.3 to 11.7.** Only the linear algebra is proved: that the given data define a
  projector, with the image that the paper says. That the image is `𝔣₄` and that the data construct an
  Albert algebra is not. In Corollary 11.7 the spectrum `{0⁵², λ²⁷³}` of `D_c* D_c` is read as
  `D_c* D_c (D_c* D_c - λ) = 0` together with the dimension of the kernel.
- **Corollary 13.2.** The numbers 78 and 52 are proved as dimensions of the stabilizer of the norm and
  of the derivations. That these algebras are of type `E₆` and `F₄` is
  `basepoint_costs_26` in `BareCubic`. In the second sentence
  "unbased cubic data" is the norm `N` up to a factor, "based" is `N` with the unit, and an isotope of
  `J` is `J` with the product `x∘(u∘y) + y∘(u∘x) - u∘(x∘y)` for an invertible `u`. Two algebras are
  isomorphic if and only if a linear bijection preserves norm and unit, and isotopic if and only if one
  preserves the norm up to a factor. This holds over every field of characteristic zero and for
  `dim V ≥ 2` (`recovery`). The paper takes it from the literature and states it for the products on
  one given space. There the bijection is the identity.
- **Theorem 13.1.** That a cubic form with a stabilizer of dimension 78 is the norm of an Albert algebra,
  which is the content of (i) and (ii), is proved in `BareCubic`. Here statement (iii) is proved for the norm `N` of an
  Albert algebra, over every field of characteristic zero: each `e` with `N(e) ≠ 0` is the unit of an
  Albert algebra with the norm `N/N(e)`, and this algebra is isotopic to the given one.
  `exists_isometry` is the sentence of Step 4 that the linear bijections that preserve `N` act
  transitively on each level set `N = c`, `c ≠ 0`. That the group of these bijections has type `E₆` is
  not proved; for its Lie algebra it is `stabilizer_isTypeE6` in `BareCubic`.

## What the formalization found in the paper

The paper was changed on 25 December 2026. The points below describe the text before that and end with
what the paper says now. The points on the converse to the defect identity, on the Glennie witness, on
Remark 10.3 and on the first open point of Section 14.2 are not corrections: the paper called these
questions open or left them out, and now answers them.

**The converse to the defect identity holds for `n ≥ 3`.** Section 14.2 said that it is not settled
whether (D) together with `D_c R_* = 0` implies (E). It does, over every field of characteristic zero,
for every commutative product with a nondegenerate associative form `B`, definite or not, if `n ≥ 3`
(`MetricAlgebra.defect_converse`). For `n = 1` and `n = 2` there are counterexamples over every field of
characteristic zero (`defect_converse_fails_one`, `defect_converse_fails_two`). For `n = 2` the two
conditions give `B(ρ,ρ) = 0`, and then (E) holds if and only if `ρ = 0`
(`MetricAlgebra.defect_converse_two`). So for `n = 2` the converse holds if `B(x,x) = 0` only for
`x = 0`, for instance for a definite form over `ℝ` (`MetricAlgebra.defect_converse_anisotropic`). With
(26) in place of (D) it holds for every `n` (`MetricAlgebra.eiconal_of_contraction`). The proof:
`D_c R_* = 0` gives `δ_{x, x⋆x} = 0`, which makes `J = ke ⊕ V` a Jordan algebra. Then (26) is a formula
for the trace of `L_x L_y` on `J`. By counting traces of idempotents over the algebraic closure it gives
every element of `J` three eigenvalues, and for the elements of `V` this is (E). The paper now has this
as Proposition 10.14 with a proof, and after it the counterexample for `n = 2`. That `B(ρ,ρ) = 0` for
`n = 2` is not in the paper.

**The Glennie witness.** Section 14.2 said that the value of an `s`-identity is not computed in the
paper, and Remark 6.1 that a nonzero value would suffice. `Herm3.glennie_value` computes Glennie's `G₈`
at three hermitian matrices over the octonions with trace zero; the value is a matrix with entries
`∓2e₇` in two places. This proves again that `H₃(𝕆)` is not special (`herm3_isExceptional`). By
`isAlbert_iff_glennie` the test of Remark 6.1 always decides: `J` is an Albert algebra if and only if
`G₈` has a nonzero value on `J`. The remark now says this and computes the value.

**Isotopy and isomorphism in Section 13.** The text before Theorem 13.1 said that a cubic form on a
27-space recovers "an isotopy class rather than an algebra", and Corollary 13.2 that it recovers the
Albert algebra up to isotopy and, with the unit, up to isomorphism. In Section 13 the field is
algebraically closed. Then all Albert algebras are isomorphic (`albert_unique_of_isAlgClosed`), so an
isotopy class is one isomorphism class. What the cubic form does not give is the unit, and with it the
product on the given space. The paper now says this.

**The group in Step 4 of the proof of Theorem 13.1.** The step used the norm similarity group and gave
it the type `E₆`. The similarities contain the scalars, so their group has dimension 79. The group of
type `E₆` is the one that preserves the norm; its Lie algebra has dimension 78 (`basepoint`). It is
transitive on each level set `N = c`, `c ≠ 0` (`exists_isometry`). The paper now names this group.

**Definition 2.1 needed "central".** It said that a simple exceptional Jordan algebra over `k` has
dimension 27. This is false for algebras that are not central. `H₃(𝕆)` over `ℂ`, taken as an algebra
over `ℝ`, is simple and exceptional and has dimension 54 (`exists_albert_dim_54`), and in the same way
every Albert algebra `ke ⊕ V` of dimension 27 and every finite extension `K` of `k` give one of
dimension `27 [K : k]` (`isAlbert_restrictScalars`). In the paper `J` has dimension 27, and then it
stays simple and exceptional after every extension of scalars (`isAlbert_baseChange`), so nothing else
was affected. An Albert algebra is now defined as a central simple exceptional Jordan algebra.

**Remark 2.1 needed `dim W ≥ 2`.** It said that `J_spin(W, q)` is simple of degree 2 for every
nondegenerate `q`. For `W = k` and `q(u, v) = uv` the algebra is `k × k`, which is not simple
(`JSpin.lineEquivSq`, `JSpin.not_isSimpleRing_line`). For `dim W ≥ 2` it is simple
(`JSpin.isSimpleRing`). The paper uses `dim W = n - 1` with `n ≥ 3`, so nothing else was affected. The
remark now has the condition, and so has the list of the simple algebras of degree 2 in the proof of
Theorem 5.1.

**The other ten dimensions of Remark 10.3 can be excluded without the classification.** Theorem 10.7(i)
leaves fourteen values of `n`. The paper took 5, 8, 14, 26 from the classification of simple Jordan
algebras, and Section 14.2 listed an argument of the kind of Theorem 10.7 for this as open. `dimensions`
is such an argument. For an idempotent vector `w` over an algebraically closed field, `V_{-1}(w)` has
dimension `N = (n+1)/3` and acts on `V_½(w)`, of dimension `2N - 2`, by `N` anticommuting involutions.
So `2^⌊N/2⌋` divides `2N - 2`, which leaves `N = 2, 3, 5, 9`. This is Hurwitz's argument in the form
that uses Clifford modules. The paper now has it as Theorem 10.10.

**The first open point of Section 14.2** asked for a recognition theorem without any classification, for
instance one that builds the octonions from `ρ = 0` at `n = 26`. `isAlbert_iff_rho` is such a theorem
with "Albert algebra" as in Definition 2.1, and `exists_coordinates` builds the octonions. Over an
algebraically closed field `ρ = 0` gives a frame, three idempotent vectors `a, b, c` with sum zero. The
three common eigenspaces have dimension 8. A vector with `B(u,u) = 2` in each of two of them turns the
third into a composition algebra (`Frame.compAlg`). By Hurwitz's doubling this algebra is `𝕆`
(`CompAlg.exists_oct`), and the unitization is `H₃(𝕆)` (`herm3_of_rho_zero`). The one case of Hurwitz's
theorem that this needs is proved here. The paper now has this construction in Lemmas 10.8 to 10.12 and
Theorem 10.13, and the point is no longer in the list of Section 14.2.

**Neither argument is new in substance.** For a definite form over `ℝ` the four dimensions are Cartan's
theorem on isoparametric cubics (Math. Z. 45, 1939). V. G. Tkachev (Proc. AMS 138, 2010) has a proof
with the Hurwitz–Radon bound, and slides of a talk of 2017 have the argument with `V_{-1}(w)` and
`V_½(w)`. T. A. Springer, *On a class of Jordan algebras* (Indag. Math. 21, 1959), starts from axioms
that are those of an eiconal algebra with a unit added, and builds the composition algebra from
idempotents, with an isomorphism onto the hermitian `3 × 3` matrices over it. This is taken from the
summary by J. G. M. Mars (Bull. SMF 94, 1966); Springer's paper itself was not at hand. The paper now
credits Cartan, Tkachev (2010) and Springer in Section 1.5 and at the head of the part of Section 10 on
`ρ = 0`. It cites Cartan through Tkachev and Springer through Mars, and does not cite the slides.

**The dichotomy and Lemma 4.1 are not new.** An eiconal algebra with nondegenerate `B` is the same as a
nondegenerate pseudocomposition algebra, with `(x|x) = B(x,x)/6`. D. J. F. Fox and V. G. Tkachev
(arXiv:2612.37831, Theorem 4.22) state the classification of these algebras over every field of
characteristic not 2 or 3, and credit it to K. Meyberg and J. M. Osborn (Math. Z. 214, 1993), A. Elduque
and S. Okubo, and K. McCrimmon. It contains the correspondence of Theorem 3.1, Lemma 4.1 and Theorem 5.1.
The proof they quote uses the structure theory of Jordan algebras. Section 1.5 listed Lemma 4.1 and
Theorem 5.1 as new. It now says that they are contained in this classification.

**The proof of Lemma 11.1** listed 6 among the dimensions of the simple Lie algebras `𝔰𝔬(2n)`, from
`n(2n-1)` at `n = 2`. The algebra `𝔰𝔬(4)` is not simple. The list now begins with 15, and the conclusion
is the same. This is a remark on the text, without a Lean statement.

## Not formalized

- Lemma 11.1, the main clauses of Theorems 11.2 and 12.1 and of Corollaries 11.3 to 11.7, Corollary
  11.8, and the persistence over `ℂ` in Remark 11.1. They all start from a Lie algebra of dimension 52
  that acts irreducibly and identify it as `𝔣₄`. They are the subject of the library
  [`F4Rigidity`](../F4Rigidity/README.md), and Theorem 13.1 (i) and (ii), which identify an algebra of
  dimension 78 as `𝔢₆`, are in [`BareCubic`](../BareCubic/README.md).
- Remarks 9.1 and 12.2, which are commentary.
- The numerical checks of Appendix A.
