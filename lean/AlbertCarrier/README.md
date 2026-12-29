# The Albert-Griess Carrier in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Albert-Griess Carrier: Why the
Minimal Chiral Carrier for the Cyclic F₄ Obstruction Is Zero*
([`albert-griess-carrier/shadow-carrier.tex`](https://github.com/johnzfitch/albert-griess-carrier)).

Proved are Theorem 4.2 (there is no minimal carrier) for every vertex algebra and all values of the parameters,
Proposition 5.1 (the condition on the **273** field) with its graded case, Lemmas 1.1, 4.1, 5.2 and 6.1, Theorem 6.2,
Corollary 6.3 and the numbers of Section 7. Theorem 5.3 (carriers with a **273** exist) is **not** proved: it rests
on Roitman's theorem. Only the step of its proof that follows this theorem is formalized. The complete list of what is
missing is at the end of this file. `CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

The library imports `WeightFourDatum`, which contains the Albert algebra, its derivations, and the results on `𝒪`
that the paper takes from its companion.

## Statements

`J` is `Albert`, with the Jordan product `x * y` and the trace form `inner ℝ x y`. `V` is its traceless part and
`vmul a b` is the paper's `a * b`. `f4` is `Der(J)`, `T` is `𝔣₄ ⊗ V`, `dd a b` is `D_{a,b}`, `act D a` is `Da`,
`wedge2 a b` is `a ∧ b`, `W273` is the **273** in `Λ²V`, `pi273` is `π`, and `Jac a b c` is `ℰ(a, b, c)`. In a vertex
algebra `prod n u v` is `u_(n) v`, `vac` is `1` and `transl` is `∂`. All theorems are in the namespace `AlbertCarrier`.

| Paper | Lean | File |
|---|---|---|
| Vertex algebras: products, commutator formula, skew-symmetry, conformal vectors | `VertexAlgebra`, `VertexAlgebra.commutator`, `VertexAlgebra.skew`; `Grading`, `Grading.IsConformal`, `Grading.IsConformal.virasoro` | `VertexAlgebra.lean`; `Grading.lean` |
| Lemma 1.1 (Weight forcing) | `VertexAlgebra.weight_prod`; `weights_forced` | `Grading.lean`; `Modes.lean` |
| (3) to (6), and equivariance of `*` | `inner_vmul`, `act_vmul`, `lie_dd_V`, `cyclic_V`; `dd_antisymm_skew`; `onV_vmul` | `Data.lean` |
| (7), (8), (9) | `branching_T`, `branching_L3`, `branching_S2` | `Cyclic.lean` |
| (10) over `ℝ` | `hom_T_f4`; `hom_273_f4`, `hom_273_T`, `finrank_hom`, `irreducible_273` | `HomSpaces.lean`; `Hom273.lean` |
| (10) over `ℂ`, and the irreducible summands in (7), (8), (11) | `hom_complex`, `irreducible_complex` | `ComplexModules.lean` |
| (11) | `branching_L2` | `HomSpaces.lean` |
| Definition 3.1 (Universal Albert-Griess carrier presentation) | `Carrier`, `Carrier.IsUniversal`; `Carrier.twist`, `Carrier.IsUniversal.exists_action` | `Presentation.lean` |
| Remark 3.1 (The parameters) | `sigma_primary` | `Modes.lean` |
| Remark 3.2 (Skew-symmetry forces the `X × X` identity) | `skew_zero`; `skew_X`, `skew_antisymmetric`, `factor_of_no_273`, `hom_273_small`; `skew_counterexample` | `VertexAlgebra.lean`; `Modes.lean`; `Heisenberg.lean` |
| Lemma 4.1 (The **52** in three `X` fields) | `Jac_onF`, `Jac_swap`, `Jac_cyclic`, `Jac_self`, `span_Jac` | `Jac.lean` |
| Theorem 4.2 (There is no minimal carrier) | `transl_A_eq_zero`, `transl_A_eq_zero_complex`; `Carrier.subsingleton`, `exists_universal` | `NoCarrier.lean`; `Presentation.lean` |
| (22) | `nofifty_one`, `nofifty_two`, `nofifty_three`, `nofifty_four` | `NoCarrier.lean` |
| Remark 4.1 (What the proof uses) | `subsingleton_of_relations` | `NoCarrier.lean` |
| (23) | `phi`, `Jac_eq_phi`, `phi_unique`, `phi_ne_zero` | `HomSpaces.lean` |
| The component `[u]₅₂` | `p52`, `isCompl52`, `p52_unique` | `Component52.lean` |
| Proposition 5.1 (The condition on the **273** field) | `condition_B273`; graded case: `condition_iff`, `condition_B273_graded` | `Field273.lean` |
| Lemma 5.2 (The action on weight two) | `antisymmetric_part`, `action_weight_two`, `action_at_sixth` | `Modes.lean` |
| Theorem 5.3 (Carriers with a **273** exist) | **not formalized**; the step after Roitman's theorem: `carrier_of_griess` | `Griess.lean` |
| Remark 5.1 (The **273** is the exceptional part), the statements on free bosons | `IsFreeBosons.prod_one_Y`, `IsFreeBosons.antisymmetric_Y`, `jordan_D`, `depends_on_D`; `exists_freeBosons` | `FreeBosons.lean`; `Heisenberg.lean` |
| Lemma 6.1 (Alternation and cyclicity) | `Ob_properties` | `Cyclic.lean` |
| Theorem 6.2 (Finite obstruction target) | `cyclic_target` | `Cyclic.lean` |
| Corollary 6.3 (A cyclic identity leaves only the **26**) | `cyclic_leaves_26` | `Cyclic.lean` |
| Remark 6.1 (Meaning for a carrier) | `cyclic_mod_descendants`, `products_mod_descendants` | `Cyclic.lean` |
| Section 7 (Explicit triple verification) | `witness_brackets`, `witness_gram`, `witness_values`, `witness_channel_weights` | `Cyclic.lean` |
| Section 8, (O2), what is known about the exceptional part | `exceptional_part` | `Cyclic.lean` |
| Section 8, the questions (O1) and (O2) | open in the paper | |

`CompactGroup.lean` contains the complete reducibility of the representations of a compact group that is used for
`[u]₅₂`.

## Where the formal statement differs from the paper

- **Real forms.** `J`, `V`, `𝔣₄` and `F₄` are the compact real forms, as in `WeightFourDatum`, and vertex algebras are
  over `ℂ`. The maps `X : V → U` and `A : 𝔣₄ → U` are real-linear. This is the same as complex-linear maps on the
  complexified modules, and for the first statement of Theorem 4.2 the complex form is proved too
  (`transl_A_eq_zero_complex`). (10) is proved for the real modules and for their complexifications (`hom_complex`).
  In (23) `φ` is a real map, and the paper's `φ` is its complex extension.
- **Vertex algebras.** A vertex algebra is given by its products, the vacuum and the Borcherds identity. A field is
  given by its state, so `X_a(n) X_b` is a product of two vectors. All vectors are even.
- **The labels** `V_{ω₁}`, `V_{ω₃}`, `V_{ω₁+ω₄}` and so on are not proved here, but in the library
  [`AlbertModules`](../AlbertModules/README.md) (`lemma21`, `lemma22`). The modules are eigenspaces of explicit
  operators or kernels of explicit maps. In (7), (8) and (9) they have the paper's dimensions and Casimir values, and in
  (11) the paper's dimensions. The **26** and the **52**, the **26**, **273** and **1053** in `𝔣₄ ⊗ V`, the **273** and
  **1053** in `Λ³V` and the **273** in `Λ²V` are proved to be irreducible, over `ℝ` and over `ℂ`. For the **1274** and
  the summands **324** and **1053** of `Sym²𝔣₄` this is in `AlbertModules`.
- **(9).** That the **1053** in `Sym²𝔣₄` is not equivalent to the one in (7) and (8) is proved in the form that every
  `𝔣₄`-linear map from it to `𝔣₄ ⊗ V` or to `Λ³V` is zero (`branching_S2`).
- **Lemma 1.1.** The weights are integers. "The products are to lie in weight four" means that some product `A_D(0) X_c`
  is not zero and has weight four. If all these products are zero, they lie in every weight and `r` is not determined.
- **Remark 3.1.** The paper says `σ = 3/4` or `X = 0`. The Lean statement concludes `σ = 3/4` if some `X_{Da}` is not zero.
  This is the same, because `𝔣₄ V = V` (`span_act`). The equation `3X_{Da} = 4σX_{Da}` holds in any case.
- **(10).** The paper gets the spaces from (7) by Schur's lemma. The proof here is the same, but
  `Hom(273, 𝔣₄ ⊗ V)` needs that the **273** in `Λ²V` is isomorphic to the one in `𝔣₄ ⊗ V`. This is proved with the
  transpose of `φ` (`range_Phi`), and it gives the irreducibility.
- **Definition 3.1.** `Carrier μ k σ ν U` is the set of data of the definition on a given vertex algebra `U`: a grading,
  `ω` with some central charge, `X`, `A` and the relations (12) to (21). The universal vertex algebra is the one that
  has exactly one homomorphism to every other with such data (`Carrier.IsUniversal`). For `S` any symmetric bilinear map
  into weight four is allowed, not only an equivariant one with values in the **1053**, so the theorem is a little
  stronger. That the universal algebra exists is part of what is proved: the zero algebra has the universal property.
- **The last sentence of Definition 3.1.** The equivariance of the relations is `Carrier.twist`. The action of `F₄` by
  automorphisms is derived from it for every algebra with the universal property. By Theorem 4.2 that algebra is zero.
- **Remark 3.2.** That there are no negative weights is a hypothesis of `skew_X`, and that `V₃` contains only **1**, **26**
  and **52** is a hypothesis of `hom_273_small`. Neither is derived from the presentation.
- **Proposition 5.1.** "A sum of finite-dimensional `F₄`-modules" means here: every vector lies in a finite-dimensional
  invariant subspace, and `g ↦ f(g u)` is continuous for every linear function `f` on such a subspace. The topology of
  `F₄` is that of the endomorphisms of `J`. The paper does not mention continuity; it is part of what is meant by a
  module of a Lie group. Complete reducibility is proved from this by averaging a form over the compact group.
  "No **52** in weight `n`" means that every equivariant map from `𝔣₄` to `U` with values of weight `n` is zero.
- **The proof of Proposition 5.1** does not use the maps `P` and `Q`. It applies an equivariant map `U → 𝔣₄` to the
  Jacobi identity and uses that such maps determine the vectors of the **52**-isotypic part.
- **Theorem 5.3.** `carrier_of_griess` is not this theorem. It assumes a vertex algebra `U = ℂ1 ⊕ U₂ ⊕ U₃ ⊕ ⋯` with a
  conformal vector, an action of `F₄` and an equivariant linear map `Y : J → U₂` with the products of the Albert
  algebra and `ω = 2Y_1`. The paper gets all this from Roitman's theorem, and that is the hard part of the theorem. From
  it the maps `X`, `A`, `B`, their injectivity and the listed relations are derived as in the paper. The injectivity of
  `B` comes from the last relation and not from Schur's lemma.
- **Remark 5.1.** The free bosons are vectors `h_i` with the products of the Heisenberg algebra (`IsFreeBosons`). They
  exist in the complexification of the real Heisenberg vertex algebra of `WeightFourDatum` (`exists_freeBosons`). The
  references to other vertex algebras in the literature are not covered. The last sentence but one of the remark is Theorem 4.2.
- **Section 8, (O2).** `exceptional_part` is the paper's sentence that the exceptional part of `A_(0) X` is minus the
  corresponding part of `B_(0) X`. It holds modulo descendants. Whether the part is nonzero is the open question.
- **Theorem 6.2.** The scalars are `α = √(3/2)` and `β = √(1/2)`, for equivariant isometries between the channels of the
  same name. They are computed and not only shown to be nonzero, so the witness of Section 7 is not used.
- **Corollary 6.3** is for modules over `ℝ`, without a condition on the dimension.
- **Remark 6.1** speaks of products that satisfy the cyclic identity modulo descendants, "as the Jacobi identity would
  make them do". This is proved for any antisymmetric part `F` of `X_a(0) X_b` (`cyclic_mod_descendants`). The quotient
  by descendants is `U/∂U`.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

No theorem, proposition, lemma or corollary formalized here was false. Theorem 5.3 was not checked. One proof left out a
term, and two remarks claimed too much:

- **Proof of Proposition 5.1.** The Jacobi identity with (24) has one more term than the proof mentioned,
  `½ ∂B` at `π(a ∧ (b * c) - b ∧ (a * c))`, from `X_a(0) X_{b*c}`. It has no **52**-component because
  `Hom(273, 𝔣₄) = 0` (`hom_273_52`), so the result is not changed. The term is treated in `component_identity`. The proof
  now names the term and gives this reason.
- **Remark 3.2** stated `X_a(0) X_b + X_b(0) X_a = ∂(X_a(1) X_b)` for all even fields of weight two. In general, if there
  are no negative weights, the right side has the further terms `-½ ∂²(X_a(2) X_b) + ⅙ ∂³(X_a(3) X_b)` (`skew_zero`). They
  are zero in the paper's setting, by the relations (13) and (12) (`skew_X`). Without such relations the identity can fail: for one free boson `h` with
  `ω = ½ h(-1) h` take `x = ∂h` and `y = h(-1) h`. Both have weight two, `x_(1) y = 0`, and
  `x_(0) y + y_(0) x = 2 ∂²h ≠ 0` (`skew_counterexample`). The remark now states the identity for the fields `X_a` and says
  why the further terms are zero.
- **Remark 3.1** concluded `σ = 3/4` from `3X_{Da} = 4σX_{Da}`. This needs that some `X_{Da}` is not zero
  (`sigma_primary`). The remark now says that `σ = 3/4` or `X = 0`.

## Not formalized

- **Theorem 5.3.** The proof needs Roitman's theorem: the free vertex algebra with given orders of locality, its
  quotient by the relations of a commutative algebra with an invariant form, that this algebra embeds in it, and the
  structure of the part of weight zero. None of this is in Mathlib. It is not assumed anywhere in this library.
- That there is a vertex algebra as in Proposition 5.1 or `carrier_of_griess` with `X ≠ 0`. This is Theorem 5.3.
- The questions (O1) and (O2) of Section 8, which are open.
