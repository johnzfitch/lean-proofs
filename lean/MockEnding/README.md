# The Mock Ending Completed in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Mock Ending Completed*
([`mock-ending-completed/mock-ending-completed.tex`](https://github.com/johnzfitch/mock-ending-completed)).

The paper has proved statements, statements quoted from the literature, and a programme. The library proves the
numbered lemmas, theorems and corollaries that the paper proves, with the definitions they need: the formulas of Part
I, the broken-lattice data and the support functor (Definition 1.1, Theorem 2.2), the cohomology of the defect
(Sections 4 and 5), the two depths (Section 6), the enlargement theorem with its analytic part (Section 8), the
Birkhoff completion (Section 12), the projections (Section 14) and the hierarchy of Section 20. It also has some
unnumbered statements of Sections 8, 9, 13, 17, 18 and 20. Theorem 3.1 is a list of five quoted theorems. Three of them are
proved in the library `CompletionMachine`, and so is a part of the fourth. Theorem 15.1, which the paper quotes too, is not
formalized.

The library uses [`CompletionMachine`](../CompletionMachine/README.md), the formalization of the companion paper, for
the ambient shadow tower, the group `H¹` and the Birkhoff factorization. Through it, it uses
[`ContextShadow`](../ContextShadow/README.md) (the period cocycle of a cusp form),
[`EichlerKernel`](../EichlerKernel/README.md) (the theorem of Gantmacher and Krein) and
[`MeasureDeformation`](../MeasureDeformation/README.md) (the operator `L_k`). The Fourier inversion formula for the
sech kernel comes from [`RecencyTransport`](../RecencyTransport/README.md). `CORRESPONDENCE.md` prints the Lean
statements next to the paper's statements.

## Statements

The numbers are those of the PDF.

| Paper | Lean | File |
|---|---|---|
| Part I, equations (1) to (4), the shadow identity and the Eichler integral | `eichler_formula`, `shadow_identity` | `Master.lean` |
| Part I, equations (5) to (7), the cocycle and the class | see Lemma 4.1 and Theorems 5.2 and 5.3 | |
| Part I, equations (8) to (10), Schrödinger form and Roelcke–Bridge identity | `schroedinger_form`, `roelcke_bridge` | `Master.lean` |
| Part I, equations (11) and (12), half-density kernel | `halfDensity_log` | `Master.lean` |
| Part I, equations (13) and (14), dilation spectral density | `spectral_density`, `spectral_density_zero` | `Master.lean` |
| Part I, equation (15), the architectural reading | not formalized | |
| **Definition 1.1**, decorated broken-lattice datum and broken object | `Face`, `Datum`, `Datum.form`, `Datum.broken`, `Datum.broken_add`, `Datum.exp_wall`; the level on a coset: `level_coset_fails` | `Datum.lean` |
| Remark 1.2 | not formalized | |
| **Definition 2.1**, ambient and decorated shadow towers | `Datum.wallData` with `WallData.Sh` in `CompletionMachine`; `decoPl`, `decoPl_wedge`, `ShDec`, `ShDec_eq_span`, `finrank_ShDec_zero`, `ShDec_one` | `Datum.lean`, `Tower.lean` |
| **Theorem 2.2** (A), first sentence | `Datum.Hom`, `AdmWall`, `shAmb`, `support_functoriality` | `Datum.lean` |
| **Theorem 2.2** (A), last sentence, the decorated tower | `Datum.Hom.PreservesDeco`, `sorted_functoriality`; the order of the walls is needed: `decorated_ordered_fails`; for unordered words it is not: `decorated_functoriality` | `Tower.lean` |
| **Theorem 3.1** (B), the decorations `Lam`, `App` and `1/2` | `lambert_voronoi`; `appell_mordell`; `dirichlet_halfLattice_eq_eichler`, `eichler_defect`, all in [`CompletionMachine`](../CompletionMachine/README.md) | `LambertFace.lean`; `AppellMordell.lean`; `HalfLattice.lean`, `EichlerDefect.lean` |
| Theorem 3.1 (B), the decoration `sgn`: the false theta functions are Eichler integrals and have limits at the rational points | `falseTheta_eq_eichler`, `falseTheta_radial` in `CompletionMachine`; the defect under `SL₂(ℤ)` and the quantum modularity are not formalized | `FalseTheta.lean` |
| Theorem 3.1 (B), the decoration `indef` | not formalized | |
| **Lemma 4.1**, cocycle identity | `cocycle_identity` | `Completion.lean` |
| **Definition 5.1**, admissibility, and the text around it | `gSpan`, `Admissible`, `Admissible.mem_Z1`, `nontrivial_datum` | `Completion.lean` |
| **Theorem 5.2** (C), obstruction criterion | `obstruction_criterion` | `Completion.lean` |
| **Theorem 5.3** (D), completion torsor | `completionTorsor`, `completion_torsor` | `Completion.lean` |
| **Remark 5.4**, trichotomy | `trichotomy`, `trichotomy_occurs` | `Completion.lean` |
| **Definition 6.1** (E), completion depth and chain depth | `wallFilt`, `wallDeg`, `depthComp`, `depthComp_spec`, `depthAn` | `Depth.lean` |
| **Remark 6.2**, `depth_comp ≤ depth_an`, and the case `depth_an = ⊥` | `chainCochain_mem`, `depthComp_le_depthAn`, `depthComp_eq_zero_of_bot` | `Depth.lean` |
| Principle 7.1 | not formalized | |
| **Definition 8.1**, the module `𝔐_hol` | `ModGrowth`, `holMod`, `holMod_stable` | `Holomorphic.lean` |
| Definition 8.1, the other six settings | not formalized | |
| **Theorem 8.2** (G)(i) | `enlargement_one`; the first claim for any `G`-module `𝔑`: `enlargement_one_any` | `Enlargement.lean` |
| **Theorem 8.2** (G)(ii) | `extMod_spec`, `enlargement_two`, `every_class_dies` | `Enlargement.lean` |
| **Theorem 8.2** (G)(iii) | `enlargement_three` | `Holomorphic.lean` |
| Section 8, the remarks on (ii) and (iii) | `realization`, `realization_neg`; the cusp condition is needed: `cusp_condition_needed` | `Enlargement.lean`, `Eisenstein.lean` |
| Section 9, the cocycle of a pseudo-measure | `pseudoMeasure_cocycle`; change of the base point: `pseudoMeasure_base_point` | `Layers.lean` |
| Section 10 with Principle 10.1, Section 11 | not formalized | |
| **Theorem 12.1** (H), first part | `birkhoff_completion` | `Birkhoff.lean` |
| **Theorem 12.1** (H), second part, and the sentence after it | `birkhoff_invariant_iff`, `birkhoffPlus_invariant` | `Birkhoff.lean` |
| Section 13, `0 → H¹ → QH¹ → H_b² → H²` | `quasimorphism_exact` | `Layers.lean` |
| Section 13, the connecting homomorphism | `connecting_recovers` | `Layers.lean` |
| Section 13, the Meyer class and the magnetic layer; Definition 14.1 | not formalized | |
| **Theorem 14.2** (F), spherical projection extension | `projH1`, `projection_certificate`, `projection_converse_fails` | `Enlargement.lean` |
| Theorem 15.1 (I.2), anomaly visibility threshold; Remark 15.2 | not formalized | |
| Section 16, rungs D1 and D2 | `completion_torsor`, `completion_unique_iff` | `Completion.lean` |
| Section 17, rung D3 | the translates in (49) are needed: `completion_needs_translates`; the realizations of the faces are not formalized | `Enlargement.lean` |
| Section 18, the projection depth, equation (53) | `depthSigma_le` | `Depth.lean` |
| Section 18, rungs D4 and D5; Section 19 | not formalized | |
| Section 20.1 to 20.3, the kernel, its Laplace transform and its strict total positivity | `sech_laplace`, `strict_total_positivity`, `deformed_operator` | `Recency.lean` |
| Section 20.2, the function `1/𝓛φ_k` and its zeros | `inv_laplace` | `Positivity.lean` |
| Section 20.4, positivity of the operator, equation (61) | `deformed_operator`, `form_fourier` | `Recency.lean`, `Positivity.lean` |
| **Corollary 20.1** (I), real-recency hierarchy | `real_recency_hierarchy` | `Recency.lean` |
| **Remark 20.2**, the Neumann cosines | `cosines_not_diagonal` | `Recency.lean` |
| **Definition 21.1**, inverse shadow | `invShadow`, `defClass_eq_iff` | `Completion.lean` |
| Remark 21.2; Sections 22 and 23 | not formalized | |
| **Principle 24.1**, the statement on modules | `completable_one_step_up`, `completability_depends_on_module` | `Enlargement.lean` |
| Section 25 | not formalized | |

## Where the formal statement differs from the paper

- **Part I.** `shadow_identity` is stated for a mock modular form `F` of real weight for a subgroup of finite index in
  `SL₂(ℤ)` with a unitary multiplier. The shadow `g` is holomorphic at the cusps, and it is a cusp form or `k > 1`,
  which is the assumption of the paper after (4). The integral is written along `w = -τ̄ + is`. In
  `schroedinger_form` the operators `L_k` and `-∂_t² + V_0` are unbounded self-adjoint operators, and the equation is
  one between their graphs. The numerical value `1.6944` in (14) is not part of the statement.
- **Definition 1.1.** The entry `𝔟` of the datum, which records conventions on branches, contours, multipliers and
  regularization, is left out; no statement uses it. The coefficient functional `𝓑` is a function on `V`, because (18)
  evaluates it on the cosets `Λ + μ`. The broken object is a sum over `Λ + μ` where that sum converges absolutely.
  The analytic parameters of the decorations are in any type `A`. The library `CompletionMachine` has a datum of its
  own, that of the companion paper, with an integral nondegenerate lattice and five symbols.
- **Definition 2.1.** The ground field is `ℝ`; the paper also allows `ℚ` when the walls and `V₋` are rational. In the
  definitions of the decorated tower a letter is an element of any type; for a datum it is one of the pairs in (17).
  The space `𝒟^j` is spanned by all words of length `j`, not only by those of the datum; the image of `Pl_j^dec` is
  the same. In `ShDec_one` the space `⋀¹ V₋*` stands for `V₋*`.
- **Theorem 2.2.** "Compatible with `(Λ, Q)`" is read as `T(Λ) ⊆ Λ'` and `Q'(Tℓ) = Q(ℓ)` on `Λ`. In
  `sorted_functoriality` the walls are listed according to a linear order on all pairs of a symbol and parameters. That
  the statement holds for unordered words and walls in any order (`decorated_functoriality`) is not in the paper.
- **Sections 4 and 5.** The right action `F|g` is written as an action of the opposite group. The scalars can be any
  commutative ring, and `𝓕` any module with a right action of `G`. A datum enters only through its broken object `F`
  and a subspace `𝔐`.
- **Section 6.** The analytic realization `Φ_𝔇` is any family of linear maps on the `Sh_dec^j(𝔇)`, and `𝓛_𝔇` any
  family of linear maps `⋀^{j+1} E_m → ⋀^j E_m`. The cochain that a chain produces is the sum of the terms
  `Φ^j(Pl_j^dec(𝓛^{k-j} c_k))` for `j ≤ k`. The maximum is taken over `j ≤ k`.
- **Theorem 8.2(ii).** The module `𝔐 ⊕ Ke` is built inside `𝓕 ⊕ Ke`, with the same formula for the action. The
  statement is also proved for every cocycle in place of `D(F)`, which gives "every class dies". In `realization`, `K`
  is a field.
- **Theorem 8.2(iii).** `𝓕` is the space of all functions on the upper half-plane. The multiplier is a function `ν`
  with `|ν| = 1` for which `ν(γ)(cτ+d)^k` is an automorphy factor, with the principal branch of the power. The library
  has no example of a pair `F`, `g` that satisfies the hypotheses.
- **Section 9.** The group can act on any set in place of `ℙ¹(ℚ)`. That the class does not depend on the base point
  (`pseudoMeasure_base_point`) is not in the paper.
- **Theorem 12.1.** The scalars can be any commutative ring. "Connected graded" is written out: `H^0` is spanned by
  `1`, and `Δ(H^n) ⊆ ∑_{i+j=n} H^i ⊗ H^j`. The recursion over the admissible sub-arrangements of a wall arrangement, which
  Section 12 assumes for the wall data, is `wall_factorization` in the library `CompletionMachine`.
- **Section 13.** Cohomology with trivial coefficients is defined by functions on `G` and on `G × G`. In the second
  layer the integral cocycle is any one that is a coboundary over `ℚ`. That the Meyer class for `g = 1, 2` is of this
  kind is a quoted result and is not proved.
- **Theorem 14.2.** For the converse the paper takes a datum, a false theta function with the elliptic shifts.
  `projection_converse_fails` uses `F(x) = x` with the translations by `ℤ`, relative to the constant functions.
- **Corollary 20.1.** "Exactly `n` sign changes" is `HasNodes` of the library `EichlerKernel`: the continuous
  representative of the `n`-th eigenfunction has exactly `n` zeros in `[a,b]`, they are inside the interval, and the
  sign changes at each of them.
- **Section 20.4.** The formula (61) and the reduction of `S_α` to `S_0` are one statement, `form_fourier`.
- **Definition 21.1.** `invShadow` is a set of broken objects `F`, not of data, because the class depends on the datum
  only through `F`. That it is empty or a coset of `𝔐 + 𝓕^G` (`defClass_eq_iff`) is not in the paper.

Some proofs differ from the paper.

- **Theorem 8.2(iii).** The obstruction is `ContextShadow.extension_trivial_iff`. Its proof uses Stokes' theorem for
  `|g|² y^{-k}` as in the paper, but it first sums over the cosets of `G` and then integrates over the fundamental
  domain of `SL₂(ℤ)`.
- **Corollary 20.1.** The library `EichlerKernel` proves the theorem of Gantmacher and Krein with the power method and
  the Schur test. It does not use exterior powers of the operator.
- **Remark 20.2.** The paper says that truncating a convolution couples different cosines. Here the constant function
  is shown not to be an eigenfunction of `S_α`: otherwise `∫_a^b K_{k,α}(t,s) ds` would be constant in `t`, and its
  derivative would give a relation between two translates of the sech kernel and an exponential function. By
  analyticity it would hold on the whole line, where the sech kernel decays in both directions.
- **Section 13.** The homogeneous quasimorphism at bounded distance from `ψ` is the limit of `ψ(g^{2^n})/2^n`.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

- **Theorem 2.2, the second sentence needed a condition on the order of the walls.** It said that the statement for
  `Sh_amb^•` holds for `Sh_dec^•` on the decoration-preserving subcategory. The word `[δ_I]` of Definition 2.1 is the
  ordered tuple `(δ_{i_1}, …, δ_{i_j})`, and it depends on the order in which the walls are listed. Take `ℤ²` with the
  walls `x_0`, `x_1` and two different letters `a`, `b`, and the same datum with the walls listed as `x_1`, `x_0`, with
  the letters `b`, `a`. The identity is a morphism that pulls back each wall to a wall with the same letter. But the
  pullback `⋀² T₋* ⊗ id` of `(x_1 ∧ x_0) ⊗ [b, a]` is not in the span of `(x_0 ∧ x_1) ⊗ [a, b]`
  (`decorated_ordered_fails`). The statement holds if the walls of each datum are listed according to a linear order on
  the letters (`sorted_functoriality`). It also holds for walls in any order if the words are unordered, that is
  multisets of letters (`decorated_functoriality`). The paper did not say what "decoration-preserving" means. The
  theorem now defines it, as the companion paper *Ramanujan's Completion Machine* does, and asks for walls listed
  according to a linear order. The proof now has the argument for the decorated tower.
- **Remark 6.2, a case that was not covered.** The inequality `depth_comp ≤ depth_an` was stated for every completing
  chain. By the convention of Definition 6.1, `depth_an = ⊥` if every term is zero. The cochain of a completing chain
  is then `0`, so `F` is invariant and `depth_comp = 0`, and the inequality fails if `⊥` counts as smaller than `0`
  (`depthComp_eq_zero_of_bot`). In all other cases it holds (`depthComp_le_depthAn`). The remark now has the condition
  `depth_an ≠ ⊥` and says what happens without it.
- **Theorem 14.2, a gap in the proof.** For the converse the paper took `Π_j = 0`. This needs a nonzero class, and none
  was named. The proof now names a datum with a nonzero class: the sum of `sgn(ℓ) q^{ℓ²} e^{4πiℓz}` over `ℤ` with the
  elliptic shifts. The example in Lean is `F(x) = x` with the translations by `ℤ`, relative to the constant functions
  (`projection_converse_fails`). It is a function on `ℝ` and not a sum over a lattice as in (18); the Lean statement
  uses only the function `F`, the action of `G` and the coefficient module.
- **Section 17, wording.** Rung D3 wrote the cochain `A_𝔇` as an element of `Φ_𝔇(Sh_dec^•(𝔇)) = 𝔐_𝔇`. Rung D1 finds it
  in `𝔐_𝔇^G`, the span of the translates. A datum can have a completion in `𝔐^G` and none in `𝔐`
  (`completion_needs_translates`). Equation (49) now has the span of the translates.
- **Part I, a missing hypothesis.** The shadow is any holomorphic or weakly holomorphic modular form of weight `2 - k`.
  The integral (4) does not converge for all of them. For `E₄` as a form of weight `2 - k` with `k = -2` it diverges at
  every point (`ContextShadow.eisenstein_diverges`). It converges if `g` is a cusp form, or if `g` is holomorphic at
  the cusps and `k > 1` (`shadow_identity`). The paper now says this after (4) and assumes one of the two conditions
  wherever `g*` occurs.
- **Definition 1.1, wording.** The level is defined by `N L_i(Λ) ⊆ ℤ`, "so `q^{L_i(ℓ)}` is well-defined after fixing
  `q^{1/N}`". This is true for `ℓ ∈ Λ` (`Datum.exp_wall`). In (18) the vector `ℓ` runs over a coset `Λ + μ`, where
  `L_i(ℓ)` need not lie in `N⁻¹ℤ`, also for `μ` in the dual lattice (`level_coset_fails`). No theorem of the paper
  uses this. The definition of the level is unchanged. The parenthesis now says `ℓ ∈ Λ`, and that on a coset `Λ + μ`
  one fixes `q^{L_i(μ)}` as well. The companion paper asks for `N L_i(Λ^∨) ⊆ ℤ` with the dual lattice `Λ^∨`.

## Not formalized

- **Theorem 3.1** (B), the decoration `indef`, that is, the theorems of Zwegers, of Alexandrov, Banerjee, Manschot and Pioline and
  of Nazaroglu on indefinite theta series. For the decoration `sgn`, the defect of the false theta functions under `SL₂(ℤ)` and
  their quantum modularity, which are theorems of Bringmann and Nazaroglu.
- **Theorem 15.1** (I.2). It is the theorem of Amelunxen, Lotz, McCoy and Tropp. Mathlib has neither conic intrinsic
  volumes nor the kinematic formula.
- Definition 8.1 apart from `𝔐_hol`. The paper says that the arrows between the seven settings are not inclusions, and
  it has no theorem about the other six.
- Section 20.2: that `1/𝓛φ_k` is of Laguerre–Pólya type, and Schoenberg's theorem, which the paper quotes for
  `φ_k ∈ PF_∞`. The strict total positivity, which is stronger, is proved without them, as in the paper.
- Sections 10 and 11, and the Meyer class in Section 13: quoted results.
- Definition 14.1, Sections 18, 19, 22, 23 and 25, and the principles and remarks that are marked in the table:
  interpretation, programme and open questions.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on `propext`,
`Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no `sorry`, and no check is
delegated to compiled code.
