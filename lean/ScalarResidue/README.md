# The Scalar Residue Completion Theorem in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Scalar Residue Completion
Theorem: A modular proof with Albert, Peirce, Virasoro, and transport realizations*
([`scalar-residue-completion/scalar-residue-completion.tex`](https://github.com/johnzfitch/scalar-residue-completion)), in the version revised in December 2026.

All lemmas, propositions and the theorem of the paper are proved, together with the fact that the paper cites
in the proof of Proposition 4.1: the space `H²(Witt, ℂ)` has dimension one and is spanned by the class of the
Virasoro cocycle. The paper as printed in May 2026 lacked three conditions, which it has now: a primitive
idempotent is not zero, the number `c` in the Virasoro bracket is not zero where the paper says that `Witt` is
not closed, and the spaces in Proposition 5.1 are not zero.
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

The Albert algebra, its trace, its automorphism group and its primitive idempotents come from the library
[`AlbertPairChannels`](../AlbertPairChannels/README.md), the Peirce spaces and their dimensions from
[`TripleCoincidence`](../TripleCoincidence/README.md), and the octonions from
[`RotationSeparation`](../RotationSeparation/README.md). That `J` is exceptional is carried over from
[`EiconalAlgebra`](../EiconalAlgebra/README.md). New here are Section 1, the isomorphism of `J₀(p)`
with `H₂(𝕆)`, the statements of Section 3 as direct sums, the Witt algebra and its second cohomology, the
Virasoro algebra, and Section 5.

## Statements

| Paper | Lean | File |
|---|---|---|
| Definition 1.1 (Split unital algebra with trace) | `visible` | `Completion.lean` |
| **Lemma 1.1** (Linear splitting) | `linear_splitting`; for a marked vector `splitting` | `Completion.lean` |
| Definition 1.2 (Scalar residue form and visible projected product) | `residue`, `vprod`; `residue_mul`, `vprod_mul` | `Completion.lean` |
| **Lemma 1.2** (Residue projection) | `residue_projection_one`; for a marked vector, with uniqueness, `residue_projection` | `Completion.lean` |
| **Lemma 1.3** (Non-closure criterion) | `closed_iff_one`; for a marked vector `closed_iff` | `Completion.lean` |
| **Proposition 1.4** (Minimal scalar completion) | `minimal_completion_one`, `least_completion_one`; for a marked vector `minimal_completion`, `least_completion` | `Completion.lean` |
| Remark 1.1 | not formalized (commentary) | |
| **Remark 1.2** (Which line is added) | `any_line`, `line_iff` | `Completion.lean` |
| **Remark 1.3** (A marked vector in place of the unit) | `splitting`, `residue_projection`, `closed_iff`, `minimal_completion`, `least_completion` | `Completion.lean` |
| Definition 2.1 (Albert visible sector) and the normalization `τ(1) = 1` | `albert_model`, `tau`, `tau_one`, `visible_tau` | `Albert.lean` |
| Definition 2.1, "exceptional" | `albert_exceptional` | `Exceptional.lean` |
| **Lemma 2.1** (Albert dimension split) | `albert_split` | `Albert.lean` |
| **Lemma 2.2** (Albert scalar residue formula) | `albert_residue` | `Albert.lean` |
| **Lemma 2.3** (Non-closure of the traceless Albert sector) | `albert_not_closed`; the matrix of the proof `albert_witness` | `Albert.lean` |
| **Proposition 2.4** (Albert closure-residue) | `albert_closure`, `albert_products_span` | `Albert.lean` |
| Definition 3.1 (Peirce spaces) | `PrintedPrimitive`, `printed_iff_family`, `isPrimitive_iff_printed`; `peirceSpace` of `TripleCoincidence` | `Peirce.lean` |
| **Lemma 3.1** (Peirce decomposition of `J`) | `peirce`; `half_equiv`, `zero_equiv`, `finrank_H2O` | `Peirce.lean` |
| Proof of Lemma 3.1, the matrices for `p = E₁₁`, and the conjugacy of the primitive idempotents | `peirce_E11`, `primitive_conj` | `Peirce.lean` |
| **Lemma 3.2** (The global identity is not the local Peirce anchor) and the sentence after it | `lines_ne`; for the proof `one_sub_idem` | `Peirce.lean` |
| **Lemma 3.3** (Local refinement of the visible sector) | `refinement`, `refinement_unique` | `Peirce.lean` |
| **Remark 3.1** | `span_pair_inf` | `Peirce.lean` |
| **Remark 3.2** (The line `ℝ1` among the complements of `J°`) | `albert_line` | `Albert.lean` |
| **Proposition 4.1** (Virasoro is the scalar-line completion of Witt), the Witt algebra and the cocycle | `Witt`, `witt_bracket`, `om`, `om_L`, `om_cocycle`, `omC`; `witt_derivations` | `Witt.lean`; `WittDerivations.lean` |
| **Proposition 4.1**, the bracket and the central extension | `Vir`, `vir_bracket`, `vir_extension`; `vir_center` | `Virasoro.lean` |
| **Proposition 4.1**, proof: the class of the cocycle in `H²(Witt, ℂ)` | `cocycle_form`, `omC_class_ne_zero`, `finrank_H2`; `two_classes` | `WittCohomology.lean` |
| Text after Proposition 4.1: `J` is a unital non-associative Jordan algebra | `albert_jordan` | `Albert.lean` |
| **Proposition 4.2** (The closure-residue grammar of the Virasoro algebra), for a `ℤ`-graded Lie algebra | `vir_grammar`; `vir_deg`, `vir_graded` | `Grammar.lean` |
| **Remark 4.1** (The number `c`) | `vir_rescale`, `vir_splits_iff` | `Virasoro.lean` |
| **Proposition 4.3** (The closure defect of a projective Witt action) | `projective_defect`, `projective_action`, `projective_action_one`, `projective_of_vir` | `ProjectiveAction.lean` |
| Not in the paper: a projective Witt action with `c = 1` | `oscillator` | `Oscillator.lean` |
| **Proposition 5.1** (Projective transport residues form a scalar 2-cocycle) | `transport_cocycle`, `transport_residue_unique`; for six maps between four spaces `cocycle_four` | `Transport.lean` |
| **Remark 5.1** (Zero spaces, and removing the scalars) | `transport_zero_space`; `transport_strict`, `transport_of_strict` | `Transport.lean` |
| **Theorem 6.1** (Scalar Residue Completion), (A) to (E) | `scalar_residue_completion`; for (E) also `transport_residue_unique` | `Main.lean`; `Transport.lean` |
| Remark 6.1 (Slogan) | not formalized (commentary) | |
| Remark 6.2 (Working-log note) | not formalized (commentary) | |

## Where the formal statement differs from the paper

- **Section 1** is proved for a bilinear product `μ` on a vector space `A` over any field, a linear form `τ`,
  and a marked vector `e` with `τ(e) = 1`. The paper has `𝕜 ∈ {ℝ, ℂ}`, and `e = 1` is the unit of the algebra.
  That `1` is a unit is never used. The names that end in `_one`, and `linear_splitting`, are the statements for
  a unital algebra, which need not be associative or commutative. The general form is used for the Virasoro
  algebra.
- **Proposition 1.4.** "Minimal" is stated in two ways: no subspace `W` with `V ⊆ W ⊊ V ⊕ 𝕜1` contains all
  products, as in the paper, and `V ⊕ 𝕜1` is the least subspace that contains `V` and all products.
- **Definition 2.1.** `J` is the type of the hermitian `3 × 3` matrices of octonions from `AlbertPairChannels`;
  `albert_model` states its operations, its unit and its trace for the matrices. No result of the paper uses that
  `J` is exceptional. It is proved here (`albert_exceptional`): there is no injective linear map `φ` from `J` to an associative
  algebra with `φ(X ∘ Y) = (φ(X)φ(Y) + φ(Y)φ(X))/2`. The library `EiconalAlgebra` has this for its own type of
  these matrices (`herm3_isExceptional`), and the two types are identified entry by entry.
- **Proposition 2.4.** "`26 ∘ 26 → 26 + 1`" is read as: the products of the elements of `J°` lie in `J° ⊕ ℝ1`
  and span it.
- **Primitive idempotents** are different from zero (`IsPrimitive`). `PrintedPrimitive` is Definition 3.1 without the
  condition `p ≠ 0`, as it was printed in May 2026, and `isPrimitive_iff_printed` says that this is the only
  difference. The definition speaks of decompositions into two orthogonal idempotents; `printed_iff_family` says that
  any finite number of them gives the same notion.
- **Direct sums.** In Lemma 3.1 the decomposition is `DirectSum.IsInternal`. In Lemma 3.3 it is stated as three
  independent subspaces of `J` with the sum `J°`, and `refinement_unique` adds that every `X ∈ J°` has exactly
  one decomposition.
- **Lemma 3.1.** `H₂(𝕆)` is the space `H2` of the hermitian `2 × 2` matrices of octonions with the product
  `(xy + yx)/2`. The isomorphism `J₀(p) ≅ H₂(𝕆)` is a linear bijection that preserves the products and sends
  `1 - p` to `1`. For `p ≠ E₁₁` it is carried over by an automorphism of `J`, as in the paper.
- **The Witt algebra** is defined by its basis and its bracket, as in the paper. `witt_derivations` says that it
  is the Lie algebra of the derivations of `ℂ[T, T⁻¹]`, with `L_n = -T^{n+1} d/dT`.
- **The Virasoro algebra.** The number `c` of the bracket is a parameter, and `Vir c` is the extension of `Witt`
  by the cocycle `c ω`. The first part of Proposition 4.1 holds for every `c`. That `Witt` is not closed in
  `Vir c` holds for `c ≠ 0` only, as Proposition 4.2 says.
- **`H²(Witt, ℂ)`** is the space `H2Witt` of the 2-cocycles modulo the 2-coboundaries, for Mathlib's cochains with
  values in the trivial module `ℂ`. Mathlib does not define this quotient. All cochains are algebraic; there is no
  condition of continuity.
- **Proposition 4.3.** A projective action is a linear map `ρ : Witt → End M` such that `[ρ x, ρ y] - ρ [x, y]` is a
  multiple of the identity for all `x, y`, as in the paper, with a complex vector space `M ≠ 0`. There are exactly one
  number `c` and one linear form `f` such that `ρ + f` is the restriction of a representation of `Vir c` in which `C`
  acts by `1` (`projective_action`). That `c` can be different from zero is shown by one example, the action by
  `L_n = ½ Σ :a_j a_{n-j}:` on `ℂ[x₀, x₁, …]`. There `c = 1`, and no change by scalars makes it a representation of
  `Witt` (`oscillator`).
- **"The same closure-residue grammar"** in Theorem 6.1 (D) is made precise by applying the definitions and results
  of Section 1 to the bracket of `Vir c`, with `e = C` and with the coordinate of `C` for `τ` (`vir_grammar`). The
  grading is a `GradedLieAlgebra` of Mathlib, with `L_n` in degree `n` and `C` in degree `0`.
- **Proposition 5.1.** The map `R_{i←j}` goes from a space `V_j` to a space `V_i`, so that the spaces may differ. The
  field is arbitrary. One of the spaces has to be different from zero, and then all of them are.
- **Theorem 6.1** contains the statements of the parts, with the three conditions named at the top. "One scalar per
  pairing" in (E) is read as: the maps determine the scalars `ω_{ijk}`.

## What the formalization found in the paper

This section is about the paper as printed in May 2026
([`scalar-residue-completion/archive/scalar-residue-completion-original-2026-05-25.pdf`](https://github.com/johnzfitch/scalar-residue-completion)), and the numbers
in it are the numbers of that version. In December 2026 the source was rebuilt from the PDF, and the paper was
corrected: it has the three conditions, new proofs of Lemmas 3.1 to 3.3, and Propositions 4.2 and 4.3 in place of the
last sentence of Proposition 4.1 and the text after it.

No lemma, proposition or theorem was wrong in its main assertion. Three conditions were missing, two proofs had a
gap, one fact was used without proof, and one more sentence in a proof was false.

Missing conditions:

- **Definition 3.1 needs `p ≠ 0`.** Zero satisfies `p ∘ p = p` and has no nontrivial decomposition into orthogonal
  idempotents. For `p = 0` the space `J₀(p)` is all of `J`, the other two Peirce spaces are zero, and `h_p` is not
  in `J°` (`zero_printed_primitive`). So Lemmas 3.1 and 3.3 and Theorem 6.1 (C) fail for it. Lemma 3.2 uses the
  condition too, where it says that `1 - p` has the trace `2`.
- **Proposition 4.1 does not introduce the number `c`**, and the text after it and Theorem 6.1 (D) need `c ≠ 0`. For
  `c = 0` the span of the `L_n` is closed under the bracket (`vir_grammar`), against "in both cases the visible sector
  fails to close", and the extension is trivial (`vir_splits_iff`). For `c ≠ 0` all the algebras `Vir c` are isomorphic
  (`vir_rescale`), so nothing is lost by the usual normalization `(1/12)(m³ - m) δ_{m+n,0} C`, in which `c` is the number
  by which `C` acts in a representation.
- **Proposition 5.1 needs spaces that are not zero.** On the zero space every family of scalars satisfies the
  hypothesis, and the cocycle identity can fail (`transport_zero_space`). The proof cancels `R_{i←ℓ}`, and an invertible
  map of the zero space does not determine its scalar factor.

Proofs:

- **Lemma 3.1, the reduction to `p = E₁₁`.** The proof says that the primitive idempotents are conjugate under the
  structure group, "which preserves the eigenvalue spectrum of `L_p`". The second clause is false. The map
  `P(diag(2, 1, 1/2))` belongs to the structure group, it even preserves the cubic norm, and it sends `E₁₁` to `4E₁₁`,
  which is not an idempotent and whose multiplication operator has the eigenvalue `4` (`structure_group_spectrum`). The
  group that is needed is `F₄ = Aut J`. It is transitive on the primitive idempotents, and `L_{gp} = g L_p g⁻¹`
  (`primitive_conj`). The lemma is true.
- **Lemmas 3.2 and 3.3 and Remark 3.1 use `tr p = 1`** for every primitive idempotent `p`, as "its trace is 2" for `1 - p`
  and as `τ(p) = 1/3`. The paper does not prove this. It does not follow from the conjugacy under the structure group,
  which does not preserve the trace. It is true: an idempotent is primitive if and only if its trace is `1`
  (`isPrimitive_iff_printed`, `one_sub_idem`).
- **Lemma 3.3, "Directness".** The proof shows that the three subspaces have pairwise trivial intersection. For three
  subspaces this does not imply that the sum is direct (`pairwise_not_direct`, three lines in a plane). The last
  paragraph of the proof closes the gap: the three subspaces span `J°`, and their dimensions add up to `26`. In
  addition this step and the dimension of `J₀°(p)` are written for `p = E₁₁` only. The step to a general `p` needs a
  map that preserves the trace, so again an automorphism. The lemma is true (`refinement`).
- **Proposition 4.1, "the unique (up to coboundary) nontrivial element of `H²(Witt, ℂ)`".** This has to be "up to
  coboundary and a scalar factor". The space has dimension `1` (`finrank_H2`), and the class of `2ω` is another
  nontrivial element (`two_classes`).

Remarks on the content and the wording:

- **"The scalar line `𝕜1` is necessary"** (Propositions 1.4 and 2.4) holds in the sense that the paper explains after the
  colon: some line has to be added to `V`. It does not have to be `𝕜1`. `V` has codimension `1`, so `V ⊕ 𝕜1` is all of
  `A`, and every line `𝕜u` with `τ(u) ≠ 0` serves as well (`any_line`, `line_iff`). For the Albert algebra
  `J° ⊕ ℝE₁₁` contains all products too. What distinguishes `ℝ1` is that it is the only complement of `J°` that is
  invariant under the automorphisms of `J` (`albert_line`).
- **Section 5.** The family in Proposition 5.1 has a map for every pair of indices. Then the scalars can always be
  removed: after division of `R_{i←j}` by `ω_{ijo}`, with a fixed index `o`, the maps compose strictly
  (`transport_strict`). So the cocycle is always a coboundary here, unlike the one of the Virasoro algebra, whose class is
  not zero. An obstruction can appear only for families that are not defined for all pairs, or if the rescaling is
  restricted. The proposition itself is right.
- **"The closure defect of a projective Witt action is therefore scalar-valued"** (Proposition 4.1) follows from the usual
  definition of a projective action, and not from the extension. What the extension adds is `projective_action`.
- **Remark 3.1** says that `J°` "contains two identity-like directions", `1` and `p`. Neither is in `J°`, as the
  parentheses in the remark say (`span_pair_inf`).
- **Theorem 6.1 (D)** is said to be Proposition 4.1. That proposition has neither the grading nor the statements that
  correspond to (A): that `Witt` is not closed in `Vir`, and that `Witt ⊕ ℂC` is the smallest completion. They are
  `vir_graded` and `vir_grammar`.
- **Proof of Lemma 3.1**, the "natural basis": the matrices `E_{1k}` with `k ≠ 1` are not hermitian, so they are not in `J`.
  The eigenvectors for `1/2` are the matrices with an entry `a ∈ 𝕆` in the place `(k, 1)` and `ā` in the place `(1, k)`, as
  in the paper's next display (`peirce_E11`).
- **Proof of Lemma 2.1**, the display for the dimension: everything after `dim` is set as a subscript.

## Not formalized

- **Remarks 1.1, 6.1 and 6.2** are comments on the structure of the paper and have no mathematical statement.
- **The abstract** names a "Lie/VOA" category. The paper has no statement on vertex algebras.
- **The dependency graph** on the first page.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
