# Rigidity in dimension 52: Sections 11 and 12 of Eiconal Algebras in Dimension Twenty-Six in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for Lemma 11.1, Theorem 11.2, Corollaries
11.3 to 11.8, Remark 11.1 and Theorem 12.1 of the paper *Eiconal Algebras in Dimension Twenty-Six*
([`eiconal-algebras/eiconal26.tex`](https://github.com/johnzfitch/eiconal-algebras)). The other sections are in the library `EiconalAlgebra`, which
this library imports.

The proofs do not use the classification of simple Lie algebras or a table of their modules.
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements. Hypotheses that stand in a
`variable` line of the source are not repeated there. They are these.

- In the theorems on Lie algebras and their modules the field `k` is algebraically closed of characteristic
  zero, and the Lie algebras and modules have finite dimension. In the source an `omit` line says where less
  is needed. `albertModel_irreducible`, `finrank_albertModel_kerDefect`, `f4`, `curvature_of_eiconal`,
  `projector_orthogonal`, `mem_cubicStab_iff` and `irreducibility_needed` need only characteristic zero. In
  `Complexify.lean` and in `real_fiftyTwo` the field is `ℝ`.
- In `Constructions.lean`, `V` has dimension 26 (`hV`). In `projector`, `embedded`, `two_level` and
  `curvature`, `B` is symmetric (`hs`) and nondegenerate (`hB`).
- `exists_ratio` in `FiftyTwo.lean` has the hypothesis `hg`: `g` is a linear isomorphism of `V` with `Std k`
  that carries `𝔥` onto `f4 k`. Lemma 11.1 gives such a `g`.
- `weights_of_finrank_le` and `nonempty_equiv_of_finrank_le` in `ModuleWeights.lean` have the hypotheses `hX`
  and `hs`: `X` gives `F₄` coordinates of the roots, and `s` lists the four roots with the coordinates
  `2e_i`. For a Lie algebra of type `F₄` they are satisfied; this is in the proof of
  `IsTypeF4.exists_equiv`.

## Statements

| Paper | Lean | File |
|---|---|---|
| Lemma 11.1, the list of dimensions of simple Lie algebras, for root systems: `rank + number of roots` is not 49, 50 or 51, and it is 52 only for `F₄` | `RootSet`, `RootSet.count`; `exists_rootSet`; `RootSet.exists_coordinates`; `root_count` | `RootCount.lean`; `RootSets.lean`; `Coordinates.lean`; `TypeF4.lean` |
| the same for Lie algebras | `finrank_ne_of_isSimple`, `isTypeF4_of_finrank`, `IsTypeF4.nonempty_equiv` | `Simple.lean` |
| Lemma 11.1, "`𝔥` is semisimple" and "`𝔥` is simple" | `isKilling_of_irr`, `exists_factors`; `isSimple_of_prime`, `isSimple_of_finrank` | `TensorFactor.lean`; `Simple.lean` |
| Lemma 11.1, the module `V_{ω₄}` and its uniqueness | `albertModel_irreducible`, `finrank_albertModel_kerDefect`; `weights_of_finrank_le`, `nonempty_equiv_of_finrank_le`; `f4`, `isTypeF4_f4`, `IsTypeF4.exists_equiv` | `F4Module.lean`; `ModuleWeights.lean`; `Rigidity.lean` |
| **Lemma 11.1** (Dimension-52 rigidity) | `rigidity` | `Rigidity.lean` |
| **Theorem 11.2** (The 52-plane constructor) | `fiftyTwo_plane` | `FiftyTwo.lean` |
| Corollary 11.3 (Projector) | `projector`; for the last two sentences `projector_orthogonal` | `Constructions.lean`; `SelfAdjoint.lean` |
| Corollary 11.4 (Embedded 273) | `embedded` | `Constructions.lean` |
| Corollary 11.5 (Two-level operator) | `two_level` | `Constructions.lean` |
| Corollary 11.6 (Curvature) | `curvature`, `curvature_of_eiconal` | `Constructions.lean` |
| Corollary 11.7 (Defect only) | `defect_only`; for the last two sentences of the proof `EiconalAlgebra.defect_projector`, `EiconalAlgebra.defect_scaled` | `Constructions.lean`; `EiconalAlgebra/Projectors.lean` |
| Remark 11.1 (When irreducibility is needed), the first sentence | `EiconalAlgebra.central_constructor` | `EiconalAlgebra/Dichotomy.lean` |
| Remark 11.1, "for an arbitrary cubic tensor the irreducibility hypothesis is needed" | `irreducibility_needed` | `Reducible.lean` |
| Remark 11.1, condition (42) over `ℝ` and the irreducibility over `ℂ` | `complexify`, `finrank_complexify`; `finrank_ne_of_thirteen`, `complexify_actsIrr`, `real_fiftyTwo` | `Complexify.lean`; `RealForm.lean` |
| Corollary 11.8 (From an abstract `F₄`) | `abstract_module`, `abstract_construct` | `Constructions.lean` |
| **Theorem 12.1** (Bare cubic on a 26-space) | `bare_cubic`, `bare_cubic_unique` | `BareCubic.lean` |

## The names `𝔣₄` and "type `F₄`"

- `f4 k` is the Lie algebra of the derivations of the Albert algebra `H₃(𝕆)`, acting on the
  26-dimensional space `Std k` of the elements of trace zero. As a definition it is
  `(albertModel k).kerDefect`, the operators on `Std k` that are skew for the trace form and kill the
  cubic tensor. It has dimension 52, acts irreducibly, and is of type `F₄` (`isTypeF4_f4`).
- `IsTypeF4 k L` says that `L` is simple and that, for some Cartan subalgebra, the root system has a base
  whose Cartan matrix is Mathlib's `CartanMatrix.F₄`.
- For root systems, `HasF4Coordinates` says that the roots are, in coordinates, the 48 vectors of `F₄`,
  multiplied by 2 so that they are integral. A base with the Cartan matrix `F₄` follows
  (`HasF4Coordinates.exists_base`).

## Where the formal statement differs from the paper

- **The root count in place of the classification.** The paper takes from the list of simple Lie algebras
  that none has dimension 49 and that `𝔣₄` is the only one of dimension 52. Here this is proved for the
  root system. Let the roots have squared length 1 or 2, let `L` and `S` be the sets of the roots of
  squared length 2 and 1, and let `r` be the rank. The sums `∑_{β ∈ L} ⟨β,v⟩²` and `∑_{β ∈ S} ⟨β,v⟩²` are
  multiples of `|v|²`, with the factors `4 + 2p` and `2q` for natural numbers `p`, `q`; so
  `r (4 + 2p) = 2 |L|` and `2 r q = |S|`. Also `r ≤ 1 + p + q`, and
  `|L| (10 - r) ≤ 6 r (r + 2)`, `|S| (10 - r) ≤ 6 r (r + 2)` by the inequality between the fourth moment
  and the square of the second moment. The number `|L| + |S|` is even, because `-β` is a root if `β` is. For
  `|L| + |S| + r` equal to 49, 50 or 51 these relations have no solution, and for 52 only `r = 4`,
  `|L| = |S| = 24`. (Without the parity there are three more solutions for 50, all with `r = 5`.) The system
  `G₂` cannot be scaled in this way and is treated separately.
- **Lemma 11.1, "`𝔥` is simple".** The paper writes `𝔥` as a sum of `r` simple factors and `V` as an outer
  tensor product of `r` modules. Here `𝔥` is the sum of a minimal ideal and one other ideal, with
  irreducible modules of dimensions 2 and 13. The first ideal has dimension at most 3. The second is
  simple, because 13 is a prime, and has dimension 49, 50 or 51, which the root count excludes. That a
  simple Lie algebra with a nontrivial two-dimensional module is `𝔰𝔩₂` is not needed.
- **Lemma 11.1, the conclusion** is stated as: `𝔥` is of type `F₄`, `𝔥` is isomorphic to `f4 k`, and there
  is a linear isomorphism of `V` with `Std k` that carries `𝔥` onto `f4 k`. The highest weight `ω₄` is not
  named. What is proved in its place is that every nonzero irreducible module of dimension at most 26 of a
  Lie algebra of type `F₄` is isomorphic to `Std k` (`IsTypeF4.exists_equiv` and `IsTypeF4.exists_rep`). Its
  nonzero weights are the 24 short roots, and it is determined by a highest weight vector.
- **Irreducible** (`ActsIrr`) means that `0` and `V` are the only invariant subspaces. For a
  representation the same property is `Irr`. In Lemma 11.1 `V` is not zero, since it has dimension 26.
- **Cubic forms** are given by their symmetric trilinear form `F`, as `C(x) = ⅓ F(x,x,x)`, so that
  `dC_x(y) = F(x,x,y)`. In characteristic zero this is the same. `(Sym² V*)^𝔥` and `(Sym³ V*)^𝔥` are
  `invForms2 𝔥` and `invForms3 𝔥`, the symmetric bilinear and trilinear forms that `𝔥` annihilates. The
  stabilizer `𝔥_C` is `cubicStab F`; by `mem_cubicStab_iff` it consists of the operators `X` with
  `dC_x(Xx) = 0` for all `x`.
- **"Constructs an Albert algebra"** is spelled out in `ConstructsAlbert`, for Theorem 11.2 and its
  corollaries, and in `BareConstructsAlbert`, for Theorem 12.1. The normalized algebras are
  `EiconalAlgebra.fiftyTwo` and `EiconalAlgebra.bareCubic`; their forms, products and cubics are in
  `fiftyTwo_spec` and `bareCubic_spec`. "Albert algebra" is `EiconalAlgebra.IsAlbert`, as in the library
  `EiconalAlgebra`.
- **`Λ²V`** is replaced by `𝔰𝔬(V, B)`, with which the paper identifies it.
- **Corollary 11.3.** "It is needed only if one also wants `ker P = 𝔥^⊥`" is stated as an equivalence:
  for a projector `P` of rank 52, `ker P = 𝔥^⊥` for the form (20) if and only if `P` is self-adjoint. The
  splitting of `Λ²V` into spaces of dimension 52 and 273 holds in both cases (`projector_orthogonal`).
- **Corollaries 11.5 and 11.6** are proved without the hypotheses that `K` and `R` are self-adjoint and
  that `R` is an algebraic curvature operator. The sentence that names examples of `K` is not stated.
- **Remark 11.1, "is needed".** `irreducibility_needed` has the example of the remark, for every
  field of characteristic zero: on `k²⁶` with the form `∑ x_i y_i` the cubic form `x_0 ∑ m_i x_i²`, where
  `m_0 = 0` and `m_1, …, m_25` are the numbers `1, …, 8` with the multiplicities `9, 4, 4, 3, 2, 1, 1, 1`.
  Here `ker D_c` has dimension 52 and annihilates a nonzero vector, and no multiple of the cubic form
  satisfies (E).
- **Remark 11.1, the case of `ℝ`.** `𝔥 ⊗ ℂ` is `complexify 𝔥`, the operators `X + iY` on `V ⊗ ℂ` with `X`,
  `Y` in `𝔥`. The theorem `real_fiftyTwo` has the whole conclusion of Theorem 11.2 for `𝔥 ⊗ ℂ`. The paper
  separates the forms `U ⊕ U*` and `2U`, `U` symplectic, of `V ⊗ ℂ`. The proof here uses the conjugation `σ`: a
  proper nonzero invariant subspace `U` of `V ⊗ ℂ` satisfies `V ⊗ ℂ = U ⊕ σU`, so `dim U = 13` in both
  cases. That `𝔥 ⊗ ℂ` acts faithfully on `U` follows in the paper from `V ⊗ ℂ = U ⊕ U*`: an operator that is
  zero on `U` is zero on the dual. Here it follows from the positive definite form: if `X + iY` is zero on
  `U`, then `B(Xx, Xx) + B(Xy, Xy) = 0` for `x + iy` in `U` (`eq_zero_of_restrict`). In place of the
  decomposition of `𝔥 ⊗ ℂ` into center and semisimple part, the operators of trace zero in `𝔥 ⊗ ℂ + ℂ·1` on
  `U` are used.
- **Corollary 11.8.** The module is obtained from an isomorphism of `𝔤` with `f4 k`, and not as a highest
  weight module of a root datum. That it is the only irreducible one of dimension 26, up to isomorphism,
  is part of `abstract_module`. `abstract_construct` starts from any irreducible representation of dimension 26.
- **Theorem 12.1.** The sentence that `C` determines the Albert algebra up to isomorphism is proved for the
  choice of the cube root (`bare_cubic`) and for every choice of `B₀` on its line: all nondegenerate
  eiconal algebras on `V` with the cubic form `C` have isomorphic unitizations (`bare_cubic_unique`).

## What the formalization found in the paper

No statement of Sections 11 and 12 was found to be false, and no gap was found in their proofs. The
following can be added.

- **Section 14.1** counts "the classification and small representations of simple Lie algebras" among the
  results used as black boxes, and Section 1.5 says that they are used as stated. This is correct for the
  proofs in the paper. The proofs here show that Sections 11 and 12 do not need them: the root count
  replaces the list of dimensions, and the uniqueness of the 26-dimensional module follows from the weights
  of the modules of dimension at most 26.
- **Remark 11.1** said that irreducibility is needed for an arbitrary cubic tensor, without an example.
  `irreducibility_needed` is an example, and the paper now has it.
- **Remark 11.1**, last sentence: "`𝔣₄` has no 13-dimensional module" is meant for nontrivial modules. A
  module of dimension at most 26 on which `𝔣₄` does not act as zero has dimension at least 24
  (`weights_of_finrank_le`). The paper now says "nontrivial".
- **Theorem 12.1.** The proof treated the choice of the cube root, but did not mention the choice of `B₀` on
  its line. The isomorphism class does not depend on it either (`bare_cubic_unique`): with `s B₀` in place
  of `B₀`, `r₀` becomes `s⁻³ r₀`, and the three forms `λ B₀` are the same. The proof now says this.
- **Lemma 11.1.** The proof can stop earlier. An ideal of `𝔥` with a faithful two-dimensional module and
  trace zero has dimension at most 3, so the other one has dimension at least 49, and no simple Lie algebra
  has dimension 49, 50 or 51.

## Not formalized

- The last sentence of Corollary 11.8, that the route `𝔣₄ → 26 → (B, C) → J` is algorithmic.
- The last sentence of Corollary 11.5, which names examples of `K`.
- Remark 12.2, which is commentary. (Remark 12.1 is `EiconalAlgebra.direction`.)
- Section 13, the 27-dimensional counterpart. It is in `BareCubic`, and the linear algebra in
  `EiconalAlgebra`.
- The numerical checks in the appendix of the paper.

## Files

| File | Content |
|---|---|
| `FourthMoment.lean` | the inequality between the fourth and the second moments of a set of vectors |
| `RootCount.lean` | the count for a root system in a Euclidean space; it needs nothing on Lie algebras |
| `RootSets.lean` | every irreducible root system except `G₂` has such a realization |
| `Coordinates.lean` | in the case 52 the roots are the 48 vectors of `F₄` |
| `TypeF4.lean` | the count for Mathlib's root systems; a base with the Cartan matrix `F₄` |
| `StringSets.lean` | sets of at most 26 integral vectors that are closed under the root strings of `F₄` |
| `HighestWeight.lean` | two irreducible modules with a common highest weight are isomorphic |
| `ModuleWeights.lean` | weights of the modules of dimension at most 26 |
| `TensorFactor.lean` | semisimplicity, and irreducible modules of a sum of two ideals |
| `Simple.lean` | the first two steps of Lemma 11.1 |
| `F4Module.lean` | the derivations of `H₃(𝕆)` act irreducibly on the elements of trace zero |
| `Rigidity.lean` | Lemma 11.1 |
| `FiftyTwo.lean` | Theorem 11.2 |
| `Constructions.lean` | Corollaries 11.3 to 11.8 |
| `SelfAdjoint.lean` | Corollary 11.3, the last two sentences |
| `Reducible.lean` | Remark 11.1, an example without irreducibility |
| `BareCubic.lean` | Theorem 12.1 |
| `Complexify.lean`, `RealForm.lean` | Remark 11.1, the case of `ℝ` |
