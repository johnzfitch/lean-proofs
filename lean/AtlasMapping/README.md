# A Mapping Calculus for the Hyperbolic Atlas in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *A Mapping Calculus for the
Hyperbolic Atlas: Morphisms, four negatives, and the never-ending infinity*
([`hyperbolic-atlas-mapping/hyperbolic-atlas-mapping.tex`](https://github.com/johnzfitch/hyperbolic-atlas-mapping)).

Proposition 4.1, Theorem 6.1 and Remark 6.2 are proved. For Proposition 5.1 the union, the
homogeneous space and the metric completion are proved. Its first sentence, that the ladder has no colimit
in `ℋ`, and Remark 2.1, that `ℋ` has no terminal object, are proved for every category whose arrows are
nonconstant maps of symmetric pairs. The morphisms of `ℋ` in Section 2.2, the totally geodesic embeddings,
are such maps. Of the composition table in Section 8 the library proves the identities between
coordinates and between numbers. `CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| Section 2.1, Table 1, Appendix A, `ρ = ½ ∑ m_α α` is `(n-1)/2`, `n`, `2n+1` for `ℝ, ℂ, ℍ` | `eigenvalue_ad_boostF`, `finrank_rootSpaceF_one`, `finrank_rootSpaceF_two`, `halfSum_values`; `rho_eq_multiplicity` | `Roots.lean`; `Ladder.lean` |
| Table 1, `ρ = 11` for `ℍ²_𝕆`, from given multiplicities, and the steps `½, 1, 2` of the ladders | `rhoField_values` | `Ladder.lean` |
| Table 1, `dim ℍⁿ_𝔽 = n, 2n, 4n` | `finrank_pSpace` | `Roots.lean` |
| Section 2.2, pairs and their morphisms, on the level of Lie algebras | `SymPair`, `SymPair.Hom`, `SymPair.IsConst`, `hyp`, `ladder` | `Pairs.lean` |
| Remark 2.1, no terminal object | `no_cocone_of_not_isConst`, `emb_no_terminal` | `NoColimit.lean` |
| Section 3.1, M1 for `ℝ`: isometric, the image is the fixed locus of a reflection | `step_isometry`, `range_step` | `Infinity.lean` |
| Sections 3.1, 3.2, M1 for `ℝ, ℂ, ℍ` and M2 for `ℝ → ℂ → ℍ`, as maps of pairs | `M1`, `M2`, `M1_M2`, `pairMap_immersion` | `Fields.lean` |
| Section 3.4, `Δ P_s = s(2ρ-s) P_s` on `ℍⁿ_ℝ`; the fixed point; the values of `ρ` in `½+ℤ` | `lap_poisson`; `reflect_fixed_iff`, `R_fixes_three_halves_iff`; `rho_half_integer_iff` | `Laplace.lean`; `Square.lean`, `Ladder.lean` |
| Section 3.8, `binom(-2,m) = (-1)^m (m+1)` | `choose_neg_two` | `Ladder.lean` |
| Proposition 4.1, N1 and N3 commute; the quadrics of `ℍⁿ`, `S^n`, `AdS_n`, `dS_n` | `N1_mul_N3`; `quadrics` | `Square.lean` |
| Proposition 4.1, the induced metric changes sign | `Q_N1`, `Q_N1_N3` (as identities of quadratic forms) | `Square.lean` |
| Proposition 4.1, `N1²` is the geodesic symmetry and the Cartan involution, `-1` on `𝔞` | `N1_sq`, `N1_sq_conj`, `cartan_boost`; `Hyp.geodesic_symmetry` | `Square.lean`; `Hyperbolic.lean` |
| Proposition 4.1, `N1²` leaves the number `ρ` unchanged and acts as `λ ↦ -λ`, so as N2, like the nontrivial Weyl element | `rho_neg`, `cartan_param`, `cartan_reflects`, `weyl_group`, `exists_weyl_element` | `Square.lean` |
| Remark 4.2 | not formalized | |
| Proposition 5.1, `𝔰𝔬(n,1)` is simple and has dimension `n(n+1)/2` | `so1_isSimple`, `injective_of_ne_zero`, `finrank_so1` | `Lorentz.lean` |
| Section 5.1, the ladders over `ℂ` and `ℍ`, and M2 as a map of ladders | `ladderF`, `realLadder`, `M2Ladder` | `Fields.lean` |
| Proposition 5.1, no cocone and no colimit | `eventually_zero`, `cocone_eq_zero`; `no_cocone`, `no_cocone_of_not_isConst`; `ladderE_no_colimit` | `NoColimit.lean` |
| Proposition 5.1, the colimit in `Ind(ℋ)` | `indObjIsColimit`, `hypInfty`, `hypInfty_not_in_emb` | `NoColimit.lean` |
| Proposition 5.1, `ℍ^∞ = ⋃ ℍⁿ` | `HypInf`, `mem_hypInf`, `existsUnique_desc` | `Infinity.lean`, with the metric in `Hyperbolic.lean` |
| Proposition 5.1, `ℍ^∞ = O(∞,1)/(O(∞)O(1))` | `homogeneousEquiv`, `homogeneousEquiv_smul`, `stabilizer_basePt`, `smul_isometry` | `Homogeneous.lean` |
| Proposition 5.1, `O(∞) = lim O(n)` | `mem_OInf_iff`; `exists_extendHom` (the same for `O(∞,1)`) | `Homogeneous.lean` |
| Proposition 5.1, the metric completion is the unit ball of `ℓ²` with the Klein metric | `hypInfCompletion`, `Klein.dist_eq`, `hypInfCompletion_coe` | `Infinity.lean` |
| Definition 5.2, cocones are morphisms `ℍ^∞ → Y`; the inner value; `Y` is never in `ℋ` | `indHomEquiv`, `indHomEquiv'`; `interiorEquiv`; `hypInfty_not_in_emb` | `NoColimit.lean` |
| Definition 5.2, the reflections `R_n` | `R`, `R_involutive_fixed` | `Ladder.lean` |
| Section 5.2, `y^s` restricts to `y^s`, its eigenvalue is `s(2ρ_n-s)` | `height_restrict`, `lap_height` | `Laplace.lean` |
| Section 5.2, `R_{n+1} ∘ R_n = (s ↦ s+1)`; the infinite dihedral group; `k ↦ 2-k` is `R_3` | `R_succ_R`; `dihedral`, `closure_two_rungs`; `weight_reflection` | `Ladder.lean` |
| Remark 5.3 | not formalized | |
| Theorem 6.1, fusion | `existsUnique_fusion`, `fused_output` | `Fusion.lean` |
| Theorem 6.1, range | `range_fusion`, `range_fusion_isLeast` | `Fusion.lean` |
| Theorem 6.1, lowest-rank sufficient representation | `rank_le_of_factors`, `rank_le_of_factors'`, `factors_through_range`, `rank_chain` | `Fusion.lean` |
| Section 6, equivariance | `relations_invariant`, `fusion_equivariant` | `Fusion.lean` |
| Remark 6.2, a shared space | `factors_pushout`, `finrank_pushout`, `pushoutEquivColim`, `finrank_colim_span` | `Fusion.lean` |
| Section 8, M1 with M3 and M5, on coordinates: `N1 ∘ ι_n = ι_n ∘ N1`; `N3 ∘ ι_n = ι_n`, which is not `ι_n ∘ N3`; equal when the new coordinate is added before the last one | `N1_addLast`; `N3_addLast`, `N3_addLast_ne`; `N3_addBeforeLast`, `addBeforeLast_eq`, `Q_swap`, `Q_addLast` | `Composition.lean` |
| Section 8, M1 with M2, as maps of pairs | `M1_M2` | `Fields.lean` |
| Section 8, M4 with M1 and M2: the reflections `s ↦ 2ρ - s` of two spaces differ by the translation by `d`; by `n+1`, `2n+2` and `12` | `RF_succ`; `RF_field`; `RF_one` (the link with `R_n`) | `Composition.lean` |
| Section 8, the weight `(p-q)/2` of M7 before and after M1, M2, M3 and M5, and at the two ends of a Hopf map | `weight_table`, `weight_hyp` | `Composition.lean` |
| Section 8, the Hopf map `(a, b) ↦ (\|a\|² - \|b\|², 2ab̄)` of M6 for `ℝ, ℂ, ℍ`: unit vectors go to unit vectors; constant on the orbits of the unit scalars; M2 with M6; M5 with M6 | `hopf_sphere`; `hopf_mul_unit`; `hopf_map`; `hopf_wick` | `Composition.lean` |
| Section 8, Lemma 8.1, plane waves | not formalized | |
| Appendix A, sanity check | `rho_odd_sector_iff` | `Ladder.lean` |
| Appendix B, the diagram chase | `loop`, `loop_four`, `Q_loop`, `loop_base`, `loop_boost`, `loop_inverse` | `Square.lean` |

## Where the formal statement differs from the paper

- **The category `ℋ`.** Its morphisms in the paper are the maps of pairs `(G_X, K_X) → (G_Y, K_Y)` whose map
  `X → Y` is a totally geodesic isometric embedding. `ℋ` itself is not formalized. `SymPair` is the category
  of finite-dimensional real Lie algebras with an involution and all homomorphisms that map `𝔨_X` into `𝔨_Y`.
  A group `G` is replaced by its Lie algebra, there is no metric, and the data `(p,q)`, `𝔽`, `ρ` and the spin
  type are not carried along. The families M3 to M7, which are not in `ℋ`, have no arrows here. A homomorphism
  belongs to a constant map `X → Y` when it maps `𝔤_X` into `𝔨_Y` (`SymPair.IsConst`).
- **Proposition 5.1, first sentence, and Remark 2.1.** `no_cocone_of_not_isConst` is about any category `C`
  with a functor to `SymPair` and a ladder in `C` over `ℍ² → ℍ³ → …`. Its hypothesis is that the arrows out of
  the ladder are nonconstant, which holds for embeddings. `no_cocone` has the weaker hypothesis that these
  arrows induce nonzero homomorphisms. `Emb` is a category in which the hypothesis holds: its arrows are the
  homomorphisms of pairs whose map `X → Y` is an immersion. These include all maps of type (a) of
  Section 2.2, which are the morphisms of `ℋ`, and so M1 and M2. For `Emb` there is no hypothesis (`ladderE_no_colimit`,
  `emb_no_terminal`).
- **M1 and M2 over `ℂ` and `ℍ`** are homomorphisms of pairs, `X ↦ P φ(X) P*`, that are injective and commute
  with the Cartan involutions. The algebras are `𝔰𝔲(n,1)` and `𝔰𝔭(n,1)` (`mem_su1_complex`,
  `mem_su1_quaternion`). That the image is the fixed locus of a reflection is proved for M1 over `ℝ` only.
- **Proposition 5.1, simplicity.** The paper uses without proof that `𝔰𝔬(n,1)` is simple. It is proved here
  for all `n ≥ 2`, including `𝔰𝔬(3,1)`, whose complexification is not simple.
- **Proposition 5.1, the ind-object.** Mathlib's `Ind C` is used. "The system is itself an object, and that
  object is its colimit" holds there for every sequence in every category. The ind-object `hypInfty` is made
  from the ladder of pairs, and the union below from the ladder of metric spaces. Both ladders come from the
  same inclusions `ℝⁿ → ℝⁿ⁺¹` (`stepIso_eq`); no functor between the two settings is constructed.
- **Proposition 5.1, `ℍ^∞`.** `Hyp E` is the sheet `t > 0` of `t² - ‖x‖² = 1` in `ℝ × E` with
  `cosh d = t t' - ⟪x, x'⟫`, for any real inner product space `E`. The triangle inequality is proved in
  `Hyperbolic.lean`, and `Hyp ℝ²` is isometric to Mathlib's upper half plane (`upperHalfPlaneEquiv`). The
  union is taken inside `Hyp ℓ²`. It carries the metric that extends the metrics of the `ℍⁿ`, and
  `existsUnique_desc` gives its universal property for maps to a metric space. The inductive limit topology
  is not considered.
- **`O(∞,1)`** is the group of linear automorphisms of `ℝ × ℓ²` that preserve the Lorentz form and are the
  identity on all coordinates from some index on. The element `g` acts by `p ↦ ± g p`, with the sign for
  which the result is on the sheet `t > 0`. The identification with `ℍ^∞` is a bijection that respects the
  action.
- **Proposition 4.1.** The coordinates are indexed by `Fin (n+2)`, so the paper's `n` is `n+1` in Lean. The
  spectral parameter is a linear functional `ν` on `𝔞` with the coordinate `s = ρ + ν(H)`. That the
  Knapp–Stein operator of M4 realizes the reflection is not part of the statement; the paper's proof also
  stops at the Weyl element.
- **The Laplacian** is the coordinate formula on the upper half space, with derivatives in the sense of
  Mathlib's `deriv`. The formula is a definition here; it is not derived from the metric.
- **`ρ`** is the value of the half-sum of the positive restricted roots on `H`, the boost in the plane of
  `x₀` and one other coordinate. The multiplicities for the octonions are taken as given.
- **Theorem 6.1** is proved over any field. The diagram is given by its arrows, since identities and
  composites add no relations. The direct sum over the finite set of channels is the product. The spaces
  `W_c` have to be finite-dimensional only for the last chain of inequalities. `rank_le_of_factors` is for a
  finite-dimensional space `V`, and `rank_le_of_factors'` for any `V`, with cardinal numbers. In Remark 6.2
  it is enough that one of the two maps is injective.
- **Section 8.** Lean has the coordinates and the numbers behind the entries of the table, not a composite of two
  morphisms. The coordinates are complex numbers, which covers the real spaces and the substitutions N1 and N3. As in
  Proposition 4.1 the paper's `n` is `n+1` in Lean. The spaces over `ℂ` and `ℍ` enter through `d = dim_ℝ 𝔽`, in the
  translations and in the weights. The Hopf map is defined over every normed division ring that is an algebra over `ℝ`
  and has a star with `‖x* x‖ = ‖x‖²`, so over `ℝ`, `ℂ` and the quaternions. The inclusion of fields in `hopf_map`
  is a homomorphism that respects the star and the norm. That two points with the same image lie in one orbit
  is proved in the paper only.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

**The families M3 and M7 did not fit the definition of a morphism, and the proof of Proposition 5.1 did not
cover them.** Section 2.2 said that a morphism is a nonconstant map of pairs `(G_X, K_X) → (G_Y, K_Y)`. For
such maps the proposition and its proof are right (`no_cocone_of_not_isConst`). The section also said that
`ℋ` is generated by the seven families, and at least two of them do not consist of such maps (M4 to M6 were
not checked):

- M3 goes from `ℍⁿ` to `S^n`. For `n ≥ 2` every homomorphism from `𝔰𝔬(n,1)` to a compact `𝔰𝔬(N)` is zero
  (`eq_zero_of_compact`, `hom_to_sphere_eq_zero`). The Cartan dual is a relation between two real forms and
  not a homomorphism of pairs.
- M7 links `O(n,1)` with `Mp₂(ℝ)`. For `n ≥ 3` every homomorphism `𝔰𝔬(n,1) → 𝔰𝔩₂(ℝ)` is zero
  (`eq_zero_of_sl2`). The object `Mp₂(ℝ)` is linked with `ℍⁿ` for every `n`, and its dimension is 3, so the
  estimate `dim 𝔤_Y ≥ n(n+1)/2` in the proof fails for it.

So the step "hence a nontrivial homomorphism `𝔰𝔬(n,1) → 𝔤_Y`" was not justified for the category generated by
all seven families. The word "nonconstant" was needed. With constant maps the point is a terminal object and
the colimit of the ladder (`symPair_hasTerminal`, `ladderColimitPoint`). Now the morphisms of `ℋ` are the maps
of type (a), the totally geodesic embeddings, which are not constant, and Remark 2.1, Proposition 5.1 and
Definition 5.2 are about this category. The other families are still called morphisms, but not morphisms of
`ℋ`, and Section 2.2 gives M3 and M7 as examples that do not come from homomorphisms.

**The signature in N3.** The list in Section 4 said that the Wick flip N3 is `(p,q) → (p,q+1)`, "adds a
timelike direction" and gives `dS_n` and `AdS_n`. The substitution N3 of Proposition 4.1 does not add a
coordinate. It makes a spacelike coordinate timelike, so the form of signature `(n,1)` becomes one of
signature `(n-1,2)` (`Q_N3`), and the rule is `(p,q) → (p-1,q+1)`. From `ℍⁿ` the rule `(p,q) → (p,q+1)` would
give signature `(n,2)`, which belongs to `AdS_{n+1}`. The list now has the right rule. Section 3.5
spoke of Wick-rotating timelike directions and of adding `q` times. It now says that `q` of the `n = p+q`
spacelike directions are made timelike.

**"Fixes the Plancherel parameter `ρ`"** (Proposition 4.1 and Appendix B). As an element of `𝔞*`, `ρ` is
mapped to `-ρ` like every other functional (`cartan_param`). What does not change is the number `(n-1)/2`
(`rho_neg`), and the statement about `s = ρ + iλ` is right in this sense (`cartan_reflects`). Both places now
speak of the number `ρ`, and the proof gives the reason: the involution permutes the root spaces
(`cartan_mem_rootSpace`).

**`ℍⁿ_ℝ = {Q = -1}`** (Proposition 4.1). The quadric has two sheets, and `ℍⁿ_ℝ` is one of them
(`two_sheets`). The proposition now says that `ℍⁿ_ℝ` is the sheet `x₀ > 0`.

**`N1²` as the Weyl element** (Proposition 4.1). `N1²` has determinant `(-1)ⁿ` (`det_N1_sq`), so for odd `n`
it does not lie in `SO⁺(n,1)`, the group of Table 1. The nontrivial Weyl element is represented in `SO(n)` by
another matrix with the same action on `𝔞` (`exists_weyl_element`). The proof now says that `N1²` acts on `𝔞`
like the nontrivial Weyl element. In the same way the loop of Appendix B has determinant `(-1)ⁿ⁻¹`
(`det_loop`), so for `ℍ⁴` it lies in `O(4,1)` and not in `SO⁺(4,1)`. The appendix calls it an isometry of `ℍ⁴`,
which is right, and this was not changed.

**Example 5** said "descend M1 thrice" from `ℍ⁴` and arrived at `ℍ¹`. M1 is defined for `n ≥ 2`, so its lowest
source is `ℍ²`, and the third step was not in the family. The last step, from `ℍ⁻¹` to `ℍ⁻²`, had no construction.
The example now takes another route: for every `t` there is a functor `Rep(O_t) → Rep(O_{t-1})` of Deligne's
categories with `V ↦ V ⊕ 1`, and six of them lead from `t = 4` to `t = -2`. The paper takes them from Deligne's
universal property. They are not formalized.

## Not formalized

- The category `ℋ` on the level of Lie groups and with metrics (see above).
- The family `ℍ^{p,q}` of Section 3.5 for general `q`. Only the case `q = 1` is proved (`Q_N3`).
- The octonionic plane, and that the octonionic ladder ends at `n = 2`.
- That `ℍⁿ_ℂ` and `ℍⁿ_ℍ` have no totally geodesic embedding in a real hyperbolic space (Section 5.1).
- M4 as an intertwining operator, M6 as a fibration of the boundary, M7 (theta correspondence) and M8 (Deligne
  categories, with the functors of Example 5), except for the number `binom(-2,m)`. Mathlib does not have these theories.
- Remark 4.2, which is a comment in words, and Remark 5.3, which the paper calls an analogy.
- From the proofs in Section 8: Lemma 8.1 on plane waves, that restriction to a totally geodesic subspace keeps `s`,
  the Knapp–Stein operator and the average over the Hopf fibers (M4 with M6), the points that M2 identifies after M3 or
  M5, the theorem of Adams (M1 with M6), and what the paper says about the octonions. The paper proves every entry of
  the table, with three limits: M4 with M5 is proved for the real spaces, M4 with M6 is only expected for the
  octonionic plane, and M6 with M7 is an equality of two numbers.
- That `S^∞` is contractible (Table 1, Section 5.3 and Example 6), and the curvature of the spaces.
