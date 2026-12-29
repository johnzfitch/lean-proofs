# The Triple Coincidence at c = 26 in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Triple Coincidence at
c = 26: Bosonic Critical Dimension, Traceless Albert Algebra, and Exceptional Magic Supergravity*
([`triple-coincidence/triple-coincidence.tex`](https://github.com/johnzfitch/triple-coincidence)).

Proved are the theorem of Chevalley and Schafer (Theorem 2.1), the uniqueness of the **26**
(Proposition 2.2), the identification of `J₃(𝕆)₀` with the tangent space of the structure group modulo
`F₄` (Theorem 5.1), the statements on homomorphisms to `O(26)` and `O(25,1)` (Proposition 5.2, the second
one for the Lie algebras, for closed connected linear groups and for the connected groups that cover them), the Peirce decomposition of Section 6, the fixed line (Proposition 7.1), the unique
cubic invariant (Proposition 8.1) with the ring of invariants (Remark 8.1), the statement on the **26** in
Theorem 8.2, Theorems 8.3 and 8.4, and Remarks 8.3 and 8.4. The decomposition of the weight-3 space in
Theorem 8.2 is proved at the level of characters: the Weyl numerator has the stated values. The quasi-lisse
property (Theorem 9.1) is not proved.
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements. What stands in a `variable`
line of the source, such as the orthonormal basis `e` of `J₀` or the hypothesis `hb : Orthon E b`, is not
repeated there.

The library uses the Albert algebra, its trace form, its cubic norm, its automorphism group and its
derivations from `AlbertPairChannels`, the maximal torus from `RotationSeparation`, the hermitian
matrices over the four division algebras from `EiconalAlgebra`, and the Lie algebras of type `F₄` with
their 26-dimensional representation from `F4Rigidity`.

## Statements

`J` is the Albert algebra `J₃(𝕆)`, `V` is `J₀ = J₃(𝕆)₀`, `F4` is the automorphism group of `J` and `DerJ`
its Lie algebra of derivations. The Heisenberg vertex algebra `H_V` is `Fock ι ℂ`, where `ι` indexes an
orthonormal basis `e` of `J₀`.

| Paper | Lean | File |
|---|---|---|
| Proposition 1.1 (What is identified), part (i) and equation (1) | `tangent_iso`; `invariant_iff` | `StructureGroup.lean`; `FixedLine.lean` |
| Proposition 1.1, part (ii) | see Proposition 5.2 | |
| Remark 1.1 | not formalized (commentary) | |
| Theorem 2.1 (Chevalley–Schafer) | `chevalley_schafer`, `isTypeF4_DerJ` | `Homomorphisms.lean` |
| Text after Theorem 2.1: `F₄` as the stabilizer of `1`, the action on `J₀` | `Str`, `stab_one`; `toO_injective` | `StructureGroup.lean`; `TangentRep.lean` |
| Proposition 2.2 (The **26** as `F₄`-module) | `repV_irreducible`; `finrank_V`; `complex_rep_unique`, `real_rep_unique`; `weylDim_ge` | `FixedLine.lean`; `Frame.lean`; `Homomorphisms.lean`; `Numbers.lean` |
| Section 2.4, the quotient `Str / Aut` and the full structure group | `one_orbit`, `cosetEquiv`, `finrank_fullStr` | `SymmetricSpace.lean` |
| Theorem 5.1 (Albert / supergravity identification) | `tangent_iso`, `norm_algebra`, `exp_mem_Str_iff` | `StructureGroup.lean` |
| Remark 5.1 | not formalized (commentary) | |
| Proposition 5.2 (`F₄`-structures on the bosonic target), (i) | `exists_hom`, `exists_isometry`, `homs_conjugate`, `image_iff`; `conjugates_eq_iff`, `tangent_273`; `normalizer_iff` | `Homomorphisms.lean`; `TangentRep.lean`; `CubicInvariant.lean` |
| Proposition 5.2, (ii), for the Lie algebras of the real forms, and for the compact group | `no_minkowski`, `eq_zero_of_lorentz`; `no_minkowski_group` | `RealForms.lean` |
| Remark 5.2, the statement on the cubic norm | `fixes_norm_iff` | `CubicInvariant.lean` |
| Remark 5.3 | not formalized | |
| Sections 6.1 to 6.4, the Peirce decompositions | `peirce_decomposition`, `peirce_unique`, `half_mul_half_mem`; `peirce_dims`, `finrank_edge`, `frame_decomposition`, `frame_rules`, `frame_traceless`, `isPrimitive_iff_sum` | `Peirce.lean`; `Frame.lean` |
| Section 6.4, the pieces of a frame in `V_{1/2}(p)` and `V₀(p)` | `half_eq_edges`, `zero_eq_edge` | `Pieces.lean` |
| Section 6.5, the primitive idempotents, the tangent space and (7) | `primitive_transitive`, `traceless_split`, `split_invariant`; `tangent_eq_half` | `Frame.lean`; `Pieces.lean` |
| Section 6.7, the triple products `{u, v, p}` and `{u, p, v}` as the components of `u ∘ v` | `holographic`; `half_mul_half_components` | `Peirce.lean`; `Pieces.lean` |
| Proposition 7.1 (Fixed line) | `fixed_line`, `unique_invariant_line`, `fixed_iff`, `invariant_le_V`, `invariant_V` | `FixedLine.lean` |
| Sections 7.1 and 7.2, the identity and the component of `x ∘ y` along it | `one_unique`, `mul_component_one` | `Pieces.lean` |
| Section 8.1, the associator | `associator_facts`, `assoc_ne_zero` | `Pieces.lean` |
| Proposition 8.1 (Unique cubic invariant) | `cubic_eq`, `unique_cubic` | `CubicInvariant.lean` |
| Remark 8.1 (the ring of invariants) | `invariant_polynomials` | `InvariantRing.lean` |
| Section 8.3, (8) | `sugawara_F4` | `Numbers.lean` |
| Theorem 8.2 (Cubic obstruction in pure affine): the multiplicity zero of the **26** and the last sentence | `AffineVacuum`, `AffineVacuum.no_map_to`; `AffineVacuum.no_map_from`, `AffineVacuum.multiplicity_zero`; `vacuum`, `vacuum_universal`, `affine_no_26` | `AffineVacuum.lean`; `AffineField.lean`; `VacuumModule.lean` |
| Theorem 8.2, the dimensions of the constituents | `weyl_dimensions`, `dimension_count` | `Numbers.lean` |
| Theorem 8.2, the decomposition, at the level of characters: the Weyl numerator of `Sym³ 𝔣₄ ⊕ 𝔣₄ ⊗ 𝔣₄ ⊕ 𝔣₄` has the values of the theorem at every dominant weight | `weylMult`, `tableMult`, `weight_three_decomposition`, `weight_three_multiplicities`, `length_weightThree`; the orbit of `ρ`: `refl_mem_weylOrbit`, `word_mem_weylOrbit`, `exists_word`, `nodup_weylOrbit`, `length_weylOrbit`; method: `sum_count_eq_digit` | `WeylNumerator.lean`, `WeightThreeCharacter.lean`; `WeylOrbit.lean`; `WeylNumeratorDigits.lean` |
| Proposition 5.2, (ii), for closed connected linear groups and the connected groups that cover them | `no_minkowski_covering`, `no_minkowski_closed_group`, `exists_differential_covering`; `lieAlg`, `closure_exp_eq`; `no_minkowski_linear_group`, `exists_linear_group_F4` | `CoveringGroups.lean`; `ClosedLinearGroups.lean`; `RealFormGroups.lean` |
| Theorem 2.1, uniqueness: only that the weight lattice of `F₄` is the root lattice | `highestWt_mem_rootLattice` | `WeylNumerator.lean` |
| Remark 8.2 (Independent argument via invariant degrees) | `odd_invariant_eq_zero`; `AffineVacuum.invariant_iff_singlet`, `AffineVacuum.singlet_descendant` | `OddMaps.lean`; `AffineSinglet.lean` |
| Theorem 8.3 (Heisenberg cubic primary), (i) and (ii) | `heisenberg_cubic`; over `ℝ` for any form `d`: `T_conformal`, `cubic_primary` | `Chiral.lean`; `Conformal.lean` |
| Theorem 8.3 (iii) | `ope_current`, `ope_cross`, `ope_currents`, `inner_crossV` | `Chiral.lean` |
| Theorem 8.3 (iv) | `triple_from_ope`, `triple_eq` | `Chiral.lean` |
| Sentence after Theorem 8.3 | `unique_primary` | `LowStates.lean` |
| Theorem 8.4 (The cubic primary generates the invariants) | `canonical_lift`, `T_mem_fixF`, `fixed_simple`; `low_weights` | `Chiral.lean`; `LowStates.lean` |
| Theorem 8.4 over `ℝ`, and for a general cubic form | `canonical_lift_real`; `generated_eq_fixed` | `Lift.lean`; `FixedAlgebra.lean` |
| Proof of Theorem 8.4, Step 1 | `step_one`; `contraction_J`, `eiconal_J`; `nprod_difference` | `Chiral.lean`; `Lift.lean`; `Generation.lean` |
| Proof of Theorem 8.4, Step 2 | `dot_mem` | `Generation.lean` |
| Remark 8.3 (Low weights, and a comparison with `W₃`) | `graded_dims`; `strong_weight_four`, `not_strongly_generated` | `LowWeights.lean`; `LowStates.lean` |
| Remark 8.4 (The other division algebras) | `other_algebras`, `four_algebras`, `autMat_eq_jordan`, `diagonal_case`; `nprod_three_eiconal`, `nprod_difference_eiconal`, `generated_eq_fixed_eiconal` | `DivisionAlgebras.lean`; `Eiconal.lean` |
| Section 8.6, the central charge of `L₃(𝔣₄)` | `sugawara_fermions` | `Numbers.lean` |
| Theorem 9.1 (Arakawa–Kawasetsu sibling for `E₆`), only the arithmetic | `sibling_E6` | `Numbers.lean` |
| Remark 9.1, only the arithmetic | `sibling_F4` | `Numbers.lean` |
| Section 9.2, only the arithmetic | `bridge_E6` | `Numbers.lean` |
| Question 9.2 | not formalized (an open question) | |
| Remark 9.2 | not formalized (commentary) | |

## Where the formal statement differs from the paper

- **`F₄`** is the group `Aut(J₃(𝕆))`, with the topology of the linear maps, and `𝔣₄` is `Der(J₃(𝕆))`.
- **Theorem 2.1.** Mathlib has no compact group of type `F₄` that could stand on the right side of
  `Aut(J₃(𝕆)) ≅ F₄`. Proved are the properties that characterize it: `Aut(J₃(𝕆))` is compact and connected,
  its Lie algebra is `Der(J₃(𝕆))`, of dimension 52, and `ℂ ⊗ Der(J₃(𝕆))` is a simple Lie algebra whose root
  system has a base with Mathlib's Cartan matrix `CartanMatrix.F₄` (`IsTypeF4` of `F4Rigidity`). That a
  compact connected group with this Lie algebra is unique up to isomorphism is not proved.
- **`E₆₍₋₂₆₎`** is the group `Str` of the linear bijections of `J₃(𝕆)` that preserve the cubic norm, as in
  Section 2.4. Its Lie algebra is `redStr`, the sum of the multiplications by traceless elements and the
  derivations: `e^{tA}` preserves the norm for all `t` if and only if `A` is in `redStr`
  (`exp_mem_Str_iff`). The dimension is 78. That the group is the real form `E₆₍₋₂₆₎` is not proved.
- **Theorem 5.1.** The tangent space at the identity coset is the quotient of the two Lie algebras, with
  the action induced by conjugation. The isomorphism is `A ↦ A(1)`. The paper compares two irreducible
  representations of dimension 26 and uses Proposition 2.2; here the map is written down.
- **Proposition 2.2.** A representation is a continuous homomorphism from `F₄` to the operators of a
  finite-dimensional space. Proved is more than the uniqueness: a nontrivial representation of dimension at
  most 26, irreducible or not, has dimension 26 and is isomorphic to `J₀ ⊗ ℂ` over `ℂ` and to `J₀` over `ℝ`.
  The paper cites the dimension formulae for `F₄`. The proof here goes to the Lie algebra
  (`exists_differential`) and uses the weights of a representation of dimension at most 26
  (`MinimalModule.lean`). `weylDim_ge` says that Weyl's dimension formula has at a nonzero dominant weight
  at least the value 26, and the value 26 only at `(0,0,0,1)`. The formula is taken as a definition there,
  and no other proof uses it.
- **Proposition 5.2 (i).** The homomorphisms are continuous, as in the paper. By a theorem of van der Waerden a homomorphism from a compact semisimple Lie group to a compact group
  is always continuous; this is not proved here. The map from `J₀` to `E` is an isometry, because an
  isomorphism can be rescaled. The images are the conjugates of the standard image (`image_iff`), and these
  are the cosets of `F₄ × {±1}` in `O(J₀)` (`conjugates_eq_iff`). The tangent representation is
  `𝔰𝔬(J₀)/𝔣₄`, and it is isomorphic to the irreducible constituent of dimension 273 in `J₀ ⊗ J₀`. No topology
  or manifold structure is put on the set of the images.
- **Proposition 5.2 (ii).** A real form is given by its Lie algebra, a real Lie algebra `L` such that
  `ℂ ⊗ L` is of type `F₄`. Proved is that every homomorphism from `L` to `𝔰𝔬(25,1)` is zero. For groups, `no_minkowski_covering` takes a closed linear
  group whose Lie algebra is a real form of `𝔣₄` and any connected topological group that covers it. That every
  connected real form is such a group is not formalized. For the compact group
  `no_minkowski_group` is the statement for the group. The proof is not the one in the paper, which uses
  the Cartan involution and the two classes of involutions in `F₄`. Here the invariant cubic form of the
  complexified representation gives a real product with `x ⋆ (x ⋆ x) = c B(x,x) x`, `c ≠ 0`, and the trace of
  the square of the multiplication by a suitable `x` excludes the signature `(25,1)`
  (`no_lorentz_product`).
- **Section 2.4.** `one_orbit` says that the orbit of the identity under `Str` is the set of the positive
  definite elements with `N = 1`, and `cosetEquiv` is the bijection of `Str / Aut` with this set. Positive
  definite means `⟨x ∘ y, y⟩ > 0` for all `y ≠ 0`. That this is a symmetric space is not formalized. The
  dimension 79 is that of the Lie algebra of the maps that preserve `N` up to a factor.
- **Proposition 8.1.** The proof follows the paper. In Remark 8.1 it is also proved that the trace form
  and the cubic norm are algebraically independent.
- **Theorem 8.2.** `AffineVacuum M` is a complex vector space `M` with operators `J^D_n` for `D ∈ 𝔣₄` that
  satisfy the commutators of the affine algebra at some level, with a vacuum vector and with a compatible
  action of `F₄`. The space of weight 3 is the span of the vectors `J^{D₁}_{-n₁} ⋯ J^{D_r}_{-n_r} 1` with
  `∑ n_i = 3`. For every such `M`, a real linear `F₄`-equivariant map from this space to `J₀` or from `J₀` to
  this space is zero, and so is a complex linear one from `J₀ ⊗ ℂ`. `vacuum κ` is the universal vacuum module
  at the level `κ`, with its universal property (`vacuum_universal`), and `affine_no_26` is the statement for
  its quotients, among them `L₉(𝔣₄)`. In the normalization used here the level `k` is `κ = -k/6`; the
  statements hold for all `κ`. That these modules are not zero follows from the theorem of Poincaré, Birkhoff
  and Witt, which is not in Mathlib, and is not proved. Equivariance is for the group `F₄` and not for its Lie
  algebra. The paper computes with characters. Here the proof uses an automorphism of `J₃(𝕆)` that acts as
  `-1` on the Lie algebra of the maximal torus. For the other constituents
  `weight_three_decomposition` proves that the sum `∑ sgn(w) m(λ + ρ - wρ)` over the orbit of `ρ` has the values of
  the table at every dominant weight. That this sum is the multiplicity of `V_λ` (Weyl's character formula and
  complete reducibility), and that the weights are those of the space of weight 3 (Poincaré, Birkhoff and Witt),
  is not formalized. `weyl_dimensions` and `dimension_count` check the dimensions in the paper's table and their sum
  27560.
- **Remark 8.2.** `(S³𝔣₄*)^{F₄} = 0` is proved with the same automorphism, for every odd function, and not
  with the degrees 2, 6, 8, 12. The invariant vectors of weight 3 are the multiples of
  `J^a_{-2} J^a_{-1} 1`, where the indices are for an orthonormal basis of `𝔣₄`.
- **The Heisenberg vertex algebra** is the polynomial ring in the variables `X (i, n) = a^i_{-n-1} 1`. The
  field of a state is defined by the normal ordering formula, and `nprod n u v` is `u_(n) v`. That these
  products satisfy the axioms of a vertex algebra is not proved. A vertex subalgebra is a subspace that
  contains the vacuum and is closed under all products `u_(n) v`, `n ∈ ℤ`, and `generated` is the smallest one
  that contains the given states. In the code the states `x_p · x_q` are counted from 0, so `dot ι ℂ 2 0` is
  the paper's `x₁ · x₃`. The bases of `J₀` are orthonormal, so that `g_ij = δ_ij`.
- **Theorem 8.3.** Operator products are stated by the products `u_(n) v` for `n ≥ 0`. In (iii),
  `W_(1) a_y` is the quadratic state `q_y = ½ d(y, ·, ·)` and `W_(0) a_y = ∂q_y`, and `a_x (1) q_y` is
  the current of `x × y`. In (iv) the formula for the triple product is given: its traceless part comes
  from the operation `u ⋆ v = u_(1)(W_(1) v)` applied twice, and its trace from `½ a_x (1) (a_y ⋆ a_z)`.
  The currents are those of real vectors `x`, and the formulas are linear in `x`.
- **Theorem 8.4, Steps 3 and 4.** The paper uses the Galois correspondence of Dong and Mason, which is not
  in Mathlib. Here the proof goes on with polynomials. The generated algebra is closed under the product of
  polynomials (`mul_mem_of_modes`), under the Laplace operators and under taking homogeneous parts. By a
  criterion with integrals over the unit sphere and the theorem of Stone and Weierstrass
  (`mem_of_fibres`), it contains the invariant polynomials if its elements separate the orbits where
  the first `n` vectors `x_p` form a basis. They do, because the scalar products `x_p · x_q` and the values
  `d(x_p, x_q, x_r)` determine these vectors up to a matrix that preserves `d`. Weyl's first fundamental
  theorem for `O(26)`, which the paper uses in Step 2, is not needed. `generated_eq_fixed` is the result for
  a general symmetric cubic form over `ℝ`, and `BaseChange.lean` passes to `ℂ`.
- **Theorem 8.4, simplicity.** An ideal is a subspace of `H_V^{F₄}` that is stable under all `u_(n)` for `u`
  in `H_V^{F₄}`. The proof uses integrals over a sphere in place of the Hermitian form of Step 3.
- **Remark 8.3.** The `W₃` algebra is not defined. Proved is that `⟨W_d⟩` is not strongly generated by `T`
  and `W_d`, because `x₁ · x₃` is not in the strong span. The paper concludes from this that `⟨W_d⟩` is not
  a quotient of the `W₃` algebra.
- **Remark 8.4.** `J₃(𝕂)₀` is `hermModel S` of the library `EiconalAlgebra`, for a symmetric composition
  algebra `S` on `𝕂`. Theorem 8.4 is proved for every such `S` with a nondegenerate norm, in an
  orthonormal basis of `J₃(𝕂)₀` (`other_algebras`). `four_algebras` says that the norms for `ℝ`, `ℂ`, `ℍ`
  and `𝕆` are positive definite, so that there is an orthonormal basis (`exists_orthon`). The group is given
  by the automorphisms of the traceless product on `J₃(𝕂)₀`. By `autMat_eq_jordan` this is `Aut(J₃(𝕂))`.
  That the algebra of `hermModel S` is the algebra of the hermitian `3 × 3` matrices is proved in
  `EiconalAlgebra` for `𝕂 = 𝕆` (`albertModelEquiv`) and not for `ℝ`, `ℂ`, `ℍ`.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the point below describes the text before that.

- **Proposition 7.1, last clause (wording).** The paper said that `J₃(𝕆)₀` contains no `F₄`-invariant
  subspace except `{0}`. `J₃(𝕆)₀` itself is invariant (`invariant_V`), so the clause needed the word
  "proper": an invariant subspace of `J₃(𝕆)₀` is `{0}` or `J₃(𝕆)₀` (`invariant_le_V`). The proof in the
  paper was already for proper subspaces. The paper now says that `J₃(𝕆)₀` contains no proper `F₄`-invariant
  subspace except `{0}`.

The constants in the proof of Theorem 8.4 (`28/3`, `1/6`, `14/3`, `4`), the graded dimensions in Remark
8.3, the constants `ν + 4/3` and `ν/2` in Remark 8.4 and the dimensions in Theorem 8.2 are confirmed.

## Not formalized

- **Theorem 2.1**: that a compact connected group whose Lie algebra is of type `F₄` is unique.
- **Proposition 5.2 (ii)**: that every connected real form of `F₄` covers a closed linear group with the same Lie
  algebra.
- **Section 2.4**: that `Str` is the real form `E₆₍₋₂₆₎`, and the structure of a symmetric space on
  `Str / Aut`.
- **Remark 5.3** on the Casimir operators of the dual pair, which cites the literature.
- **Sections 6.5 to 6.7**: that the stabilizer of a primitive idempotent is `Spin(9)`, that the pieces of
  dimension 16 and 9 are its spinor and vector module, the manifold `𝕆ℙ²` and its spherical functions, and
  `Sym²(16) = 1 ⊕ 9 ⊕ 126`.
- **Theorem 8.2, the decomposition as an isomorphism of modules.** The multiplicities are proved as values of the
  Weyl numerator; the theorem of Poincaré, Birkhoff and Witt and Weyl's character formula are missing.
- **Remark 8.2, the degrees** 2, 6, 8, 12 of the basic invariants of `𝔣₄`.
- **Theorem 9.1 and Remark 9.1**, apart from the arithmetic. That `L_{-3}(𝔢₆)` is quasi-lisse is the theorem of
  Arakawa and Kawasetsu, which the paper cites.
- **Section 8.6**: that the 26 free fermions generate `L₃(𝔣₄)`.
- **Remarks 1.1, 5.1, 9.2 and Question 9.2** have no statement to prove. That `H_V^{F₄}` has no currents is
  in `low_weights`, and that it is simple is `fixed_simple`.
- **Sections 3, 4 and 9.2 to 9.4** (the critical dimension of the bosonic string, supergravity, the
  four-dimensional theory and the Monster) recall known results.
