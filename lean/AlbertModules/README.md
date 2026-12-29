# The irreducible modules of the Albert algebra in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the decompositions into irreducible modules of `𝔣₄`
in two papers: equations (1) and (2), Lemmas 2.1 and 2.2 and a step of Proposition I.3 of *The Weight-Four Datum*
([`weight-four-datum/shadow-weight4.tex`](https://github.com/johnzfitch/weight-four-datum)), and equation (23) of *Eiconal Algebras in Dimension
Twenty-Six* ([`eiconal-algebras/eiconal26.tex`](https://github.com/johnzfitch/eiconal-algebras)).

The libraries `WeightFourDatum` and `EiconalAlgebra`, which this one imports, define the summands and prove their
dimensions and Casimir values. Here it is proved that the summands of dimension 1274 in `Λ³V`, of dimension 1053 and
324 in `Sym² 𝔣₄` and of dimension 324 in `Sym²V` are irreducible, that (23) is the decomposition into irreducible
modules over every field of characteristic zero, and that the summands have the highest weights that the first paper
gives them. The decompositions are not taken from tables or from a computer algebra system. `CORRESPONDENCE.md`
prints the Lean statements next to the statements of the papers.

## Statements

`V` is the space of the traceless elements of the Albert algebra, `dim V = 26`. For the first paper it is real, and
`Ch26`, `Ch273`, `Ch1053` are the summands of `𝔣₄ ⊗ V`, `La273`, `La1053`, `La1274` those of `Λ³V`, `Sy1`, `Sy324`,
`Sy1053` those of `Sym² 𝔣₄`, and `S324` is the summand of dimension 324 of `Sym²V`. For the second paper `V` is an
eiconal algebra of dimension 26 on the Albert branch over a field `k` of characteristic zero, and the Lie algebra is
`ker D_c = Der(J)`. All theorems are in the namespace `AlbertModules`.

| Paper | Lean | File |
|---|---|---|
| Weight-Four Datum, (2), with irreducible summands | `irreducible_summands`; `irreducible_La1274`, `lie_irreducible_La1274` | `ThreeForms.lean` |
| Weight-Four Datum, Section 2.2, the label `V_λ` | `HasHighestWeight`; `HasHighestWeight.unique`, `HasHighestWeight.map`, `HasHighestWeight.hom_eq_zero` | `HighestWeight.lean` |
| Weight-Four Datum, (1) and Lemma 2.1 (The two appearances of **1053** are the same irrep), with the highest weights | `lemma21`; `highestWeight_V`, `highestWeight_f4`; `highestWeight_Ch26`, `highestWeight_Ch273`, `highestWeight_Ch1053`; `highestWeight_La273`, `highestWeight_La1053`, `highestWeight_La1274`; `weylDim_summands`; for the last sentence `weylDim_eq_1053` | `HighestWeights.lean`; `WeylDimension.lean` |
| Weight-Four Datum, Lemma 2.2 (The diagonal **1053** is not the hook **1053**), with the highest weights | `lemma22`; `highestWeight_Sy1`, `highestWeight_Sy324`, `highestWeight_Sy1053` | `HighestWeights.lean` |
| Weight-Four Datum, proof of Lemma 2.2, the irreducible summands **1**, **324**, **1053** of `Sym² 𝔣₄` | `symSq_f4`; `irreducible_Sy324`; `irreducible_Sy1053` | `Summand324.lean`; `SymSquare.lean` |
| Weight-Four Datum, Lemma 3.2 (Casimir eigenvalues from the Weyl vector), the formula `C₂(λ) = \|λ + ρ\|² - \|ρ\|²` | `HasHighestWeight.casimir_eq` | `HighestWeightCasimir.lean` |
| Weight-Four Datum, proof of Lemma 4.1, the **324** in `Sym²V` is irreducible | `irreducible_S324`; `highestWeight_S324` | `Summand324.lean`; `HighestWeights.lean` |
| Weight-Four Datum, Proposition I.3, the **324** for every central charge, also `c = -6`: the composites from it are all zero, or it occurs in the span | `invariant_le_S324`, `composites_324_dichotomy` | `SpanDichotomy.lean` |
| Eiconal Algebras, (23), the decompositions on the Albert branch | `albert_decomposition` | `TensorDecomposition.lean` |
| Eiconal Algebras, text before (23): `V` is the module `V_{ω₄}` | `isIrreducible_V`, `top_line_V` | `TensorDecomposition.lean` |

The other files contain the tools: `Comb.lean` (finite combinations with integer coefficients, for computations by the
kernel), `SplitTable.lean` and `SplitModel.lean` (the Albert algebra in split form), `WeightTable.lean`,
`Weights.lean`, `RootTable.lean` and `RootVectors.lean` (the weights of `V`, a Cartan subalgebra and the root
vectors), `TopVector.lean` (vectors that are killed by the positive roots, and the Casimir operator),
`Extension.lean` (extension of the scalars), `RealModel.lean` (the real Albert algebra over `ℂ`), `Tensors.lean`,
`DerModule.lean` and `TensorSquare.lean` (weight vectors in `Λ³V`, in modules built from `𝔣₄` and in `V ⊗ V`),
`AlbertCasimir.lean` (the Casimir operator on `V ⊗ V`), and `TensorIrreducible.lean` and `Adjoint.lean` (the summands
of `V ⊗ V`).

## How the irreducibility is proved

Over an algebraically closed field `V` has a basis in which `6 x ⋆ y` has a table of integers (`splitModel`,
`exists_splitBasis`). In this basis four commuting derivations `Hⱼ` are diagonal, and the derivations `E_α` for the 24
positive roots raise the weights. If a stable subspace `N ≠ 0` has a basis of weight vectors, a vector of the highest
weight in `N` is killed by all `E_α` (`exists_top`), and on a vector of weight `μ` that is killed by all `E_α` the
Casimir operator is `(μ + 2ρ, μ)` (`casimir_top`). On a summand the Casimir operator is one number `c`. So it is
enough to go through the finite list of the sums of weights, and to see that only one `μ` in it has `(μ + 2ρ, μ) = c`
and that it occurs once. Then every `N ≠ 0` contains the same vector `v`. Let `U ≠ 0` be a stable subspace of the
summand over `k`, and `U'` the subspace orthogonal to `U` for an invariant form. If `U' ≠ 0`, then `v` lies in `K ⊗ U`
and in `K ⊗ U'`. Over `ℝ` this is impossible for a positive definite form (`eq_bot_or_eq_of_pos`). Over a general field
the opposite split basis gives a second vector `v'` that lies in every `N ≠ 0`, and it is not orthogonal to `v`, which
is impossible too (`eq_bot_or_eq_of_form`). So `U' = 0` and `U` is the whole summand.

In the list of the sums of two roots, which is needed for the **324** in `Sym² 𝔣₄`, the weight `μ` occurs several
times. This summand is isomorphic to the **324** in `Sym²V` (`equiv324`), by the map `a ⊗ b ↦ (X ↦ D_{a,Xb} + D_{b,Xa})`
(`symMap`), and there `μ` occurs once.

## Where the formal statement differs from the paper

- **The label `V_λ`.** The paper writes `V_λ` for the irreducible representation with the highest weight `λ`.
  `HasHighestWeight φ S n` says this for a real module `S` and `λ = n₁ω₁ + … + n₄ω₄`: `S` is stable and not zero,
  `ℂ ⊗ S` is irreducible, and for every split basis of `ℂ ⊗ V` the vectors of `ℂ ⊗ S` that are killed by the 24
  operators `E_α` are the multiples of one vector `v ≠ 0`, on which the Cartan subalgebra acts by `λ`. The
  coordinates are those of Bourbaki, multiplied by 2 in the tables, and the 24 roots are the positive roots in
  `WeightFourDatum/Weyl.lean` (`posRoot_eq`). A split basis exists (`exists_splitBasis_complex`), and a module has at
  most one highest weight (`HasHighestWeight.unique`).
- **`𝔣₄`** is the Lie algebra of the derivations of the Albert algebra. That it has the basis `Hⱼ`, `E_α`, `F_α`
  with the root system `F₄` is proved over an algebraically closed field (`root_vectors`, `rootFamily_basis`). The
  relations proved are `[Hⱼ, H_l]`, `[Hⱼ, E_α]`, `[Hⱼ, F_α]` and `[E_α, F_α]`. The brackets of root vectors for two
  different roots are not listed.
- **The summands** are eigenspaces of explicit operators, as in `WeightFourDatum`. In `lemma21` the sums `𝔣₄ ⊗ V` and
  `Λ³V` are stated as sums of eigenspaces for different eigenvalues, which are always direct. `Sym² 𝔣₄` is the space
  of the symmetric operators on `𝔣₄`, and `Sym²V` is the space of the symmetric tensors in `V ⊗ V`. The paper does
  not name the highest weight of the **324**. It is `2ω₄` (`highestWeight_S324`, `highestWeight_Sy324`).
- **Group and Lie algebra.** Irreducibility for the first paper is proved for `𝔣₄` and for the group `F₄` of the
  automorphisms of the Albert algebra. The highest weights and `Hom(Sym² 𝔣₄, 𝔣₄ ⊗ V) = 0` in `lemma22` are for `𝔣₄`.
  For the group the second statement is `symSq_group_hom_eq_zero` in `WeightFourDatum`.
- **Another proof of Lemmas 2.1 and 2.2.** The paper takes the two decompositions of Lemma 2.1 from tables and checks
  the label of the **1053** with the Casimir trace. Here the highest weights are found in the lists of weights
  (`hasHighestWeight_of_scan`), directly for `V`, `𝔣₄`, the **1053** in `𝔣₄ ⊗ V`, the **1274**, and the **1053** in
  `Sym² 𝔣₄`, and for the **273** in `Λ²V` and the **324** in `Sym²V`. The others are isomorphic to one of these: the
  **26** in `𝔣₄ ⊗ V` to `V` by the absorption map `q`, the **273** in `𝔣₄ ⊗ V` to the one in `Λ²V` by
  `X ⊗ c ↦ X L_c + L_c X` (`skewOp`), the **273** and **1053** in `Λ³V` to those in `𝔣₄ ⊗ V` by the cyclic tensor
  `𝒪`, and the **324** in `Sym² 𝔣₄` to the one in `Sym²V`. As in the paper, `Hom(Sym² 𝔣₄, 𝔣₄ ⊗ V) = 0` follows from
  the two lists of highest weights, which have no common element.
- **Lemma 3.2.** The operator is `-∑_C T_C T_C` for an orthonormal basis `T_C` of `𝔣₄` (`casimir_ofRep`). The table of
  the values of `|λ + ρ|² - |ρ|²` is `Weyl.casimir_table` in `WeightFourDatum`.
- **Equation (23)** is proved for `V ⊗ V` over every field `k` of characteristic zero, for every nondegenerate eiconal
  algebra of dimension 26 for which `J` is an Albert algebra (`IsAlbert`). The summands are given, with dual bases
  `eᵢ`, `eⁱ` of `V`. **1** is the line of `∑ eᵢ ⊗ eⁱ`, **26** is the set of the tensors `∑ eᵢ ⊗ (eⁱ ⋆ x)`, **52** that
  of `∑ eᵢ ⊗ D eⁱ` with `D` in `ker D_c`, **273** that of the antisymmetric tensors `∑ x ⊗ y` with `∑ δ_{x,y} = 0`, and
  **324** that of the symmetric tensors with `∑ B(x, y) = 0` and `∑ x ⋆ y = 0`. `Sym²V` and `Λ²V` are the symmetric
  and the antisymmetric tensors. That **26** is isomorphic to `V` and **52** to the adjoint module is part of the
  statement.
- **`V = V_{ω₄}` in the second paper** (`top_line_V`) is stated over an algebraically closed extension of `k`, with
  `isIrreducible_V` for the irreducibility over every field.

## Not formalized

- The theorem of the highest weight: that for every dominant `λ` there is exactly one irreducible module with the
  highest weight `λ`. It is not used. Isomorphisms between summands with the same label are written down.
- Weyl's dimension formula. `weylDim_summands` says that for the seven modules here the dimension is the number that
  the formula gives.
- In Lemma 2.1, the word "other" in the sentence that the other 1053-dimensional irreducible module is `V_{2ω₁}`.
  Proved is that `Sym² 𝔣₄` contains `V_{2ω₁}` with dimension 1053, and that the number given by Weyl's formula is 1053
  for no dominant weight except `ω₁ + ω₄` and `2ω₁` (`weylDim_eq_1053`). That there is no third module of this
  dimension follows from this with the theorem of the highest weight and Weyl's formula, which are not proved.
- In the text before (23), that `V` is the minimal module of `𝔣₄`. The library `F4Rigidity` has the statement over an
  algebraically closed field: two irreducible modules of dimension at most 26 on which a Lie algebra of type `F₄` does
  not act by zero are isomorphic (`IsTypeF4.exists_equiv`), so none has a dimension less than 26.
- That `𝔣₄` is the compact real form and that the group is the simply connected group of type `F₄`.
