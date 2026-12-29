# Ramanujan's Completion Machine in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Ramanujan's Completion Machine*
([`ramanujans-completion-machine/ramanujans-completion-machine.tex`](https://github.com/johnzfitch/ramanujans-completion-machine)).

The paper has proved statements, statements quoted from the literature, and programme statements, which name objects
that are not constructed. The library proves the numbered lemmas, propositions, theorems and corollaries of the first
kind, with the definitions they need, and some of the remarks: the linear algebra of the shadow tower (Sections 2 to 4),
extensions of a datum and the effective rank of an extension (Definition 2.5), the exterior boundary of
Section 5.1, the cohomology of the defect (Section 7), the triangular cocycle (Section 8), direct sums and the Künneth rule
(Sections 9 and 13), the half-lattice projector with its transformation law and its radial limits (Section 11), the
results of Section 16, the two proved theorems of Section 18, among them the Birkhoff factorization of characters of
a Hopf algebra, and the answer to the representation-lift problem for the half-lattice projector (Remark 20.4).

The transformation law of the unary theta series `Θ_χ`, which the paper quotes from Shimura, is proved here too. So the
results on the half-lattice projector have no hypotheses beyond those of the paper.

Of the quoted Proposition 6.2 the library proves item (2), the transformation law of the Appell–Lerch sum with Mordell's
integral as its defect, in full. It proves the smoothed form of item (1), and of item (4) that the false theta functions
are Eichler integrals and have radial limits.

For Remark 7.9 the library uses [`ContextShadow`](../ContextShadow/README.md), which has the period cocycle of a cusp
form and the theorem that a holomorphic completion of moderate growth exists only if the shadow is zero.

For item (1) and for Mordell's integral the library uses [`TwoApparatuses`](../TwoApparatuses/README.md).

For Section 16 the library uses [`EichlerKernel`](../EichlerKernel/README.md) (the theorem of Gantmacher and Krein),
[`MeasureDeformation`](../MeasureDeformation/README.md) (the operator `L_k` on the half-line),
[`RecencyOperator`](../RecencyOperator/README.md) and [`ShadowTokens`](../ShadowTokens/README.md) (the operator `L_k` on
an interval), and [`GroundState`](../GroundState/README.md) (weighted averages). `CORRESPONDENCE.md` prints the Lean
statements next to the paper's statements.

## Further deductions

These three results were developed and formalized with ChatGPT and Codex as follow-ups to the paper.
They use an odd Dirichlet character modulo a positive integer $f$. Primitivity is unnecessary.
Write $P=P_χ$ and $D_g=P|g-P$. The original Lean declarations take
$N=4f^2$. Applying them to `reducedChar χ` gives the exact level in the
paper, since this preserves the sequence on all integers.

1. **Augmentation on $Γ_1(N)$.** [Augmentation.lean](Augmentation.lean) uses distinct translates
   as a basis (`gammaOneCoordinates`). Apply `augmentation_nonsplit` to `gammaOne_independent χ hodd`
   and `gammaOne_infinite χ hodd`. Summing coefficients gives an equivariant surjection onto $ℂ$
   with kernel the algebraic defect span $M$. There is no invariant lift of one.
   `halfProj_notMem_gammaOne_defects` gives $P ∉ M$, and `halfProj_gammaOne_obstruction` gives
   $[D] ≠ 0$ in the repository's $H^1(Γ_1(N),M)$.
2. **Compact-open density.** For $g=\left(\begin{smallmatrix}1&0\\-N&1\end{smallmatrix}\right)$
   and translation $T$, `halfProj_tail_density` in [DefectDensity.lean](DefectDensity.lean)
   approximates any function holomorphic on the upper half-plane uniformly on any compact subset
   by a finite linear combination of $D_{gT^{-n}}$ with $n ≥ m$, for any $m$.
   [ProfileMoment.lean](ProfileMoment.lean) rules out a vanishing first moment, so the argument
   also covers a vanishing zeroth moment. [FiniteJets.lean](FiniteJets.lean) proves
   `halfProj_match_jets`. A single such combination matches a given holomorphic target exactly
   at any finite list of points and derivative orders. The combination can depend on the list.
3. **Period and recency.** For $g ∈ Γ_0(N)$ with $c ≠ 0$, take $r=-d/c$.
   [PeriodProfile.lean](PeriodProfile.lean) defines $F_r(t)=Θ_χ(r+it)$ and the period
   $E_r(y)=C I_g(r-iy)$. In [PeriodRecency.lean](PeriodRecency.lean), `belowPeriod_deriv`
   identifies $-2\sqrt{2y} E_r'(y)$ with the normalized kernel integral at every $y>0$.
   `normOp_profile` identifies the same function almost everywhere with the bounded operator
   of Theorem 16.8 at $k=3/2$ applied to $F_r$ in Petersson $L^2$.

## Exact level of the unary theta series

Let $\chi$ be odd modulo $f>0$, with conductor $c$. Put

$$
q=\operatorname{lcm}\left(c,\prod_{p\mid f}p\right),
\qquad \Theta_\chi(z)=\sum_{n\in\mathbb Z} n\chi(n)e^{2\pi i n^2z}.
$$

The **least level is $4q^2$**. In fact, the admissible levels are exactly its
positive multiples, even when the Dirichlet character in the transformation
law is allowed to vary. This concerns the weight $3/2$ shadow $\Theta_\chi$.
The half-lattice projector $P_\chi$ still has a modular defect.

For the nontrivial character of conductor 3, raising its modulus to 9 leaves
the coefficients unchanged. Raising it to 6 deletes the even terms. Raising
it further to 12 deletes nothing more.

| Modulus $f$ | Conductor $c$ | Period $q$ | Least level | Bound $4f^2$ |
|---:|---:|---:|---:|---:|
| 3 | 3 | 3 | 36 | 36 |
| 9 | 3 | 3 | 36 | 324 |
| 6 | 3 | 6 | 144 | 144 |
| 12 | 3 | 6 | 144 | 576 |

**Proof.** The conductor determines the values on units. The primes dividing
$f$ determine where the character vanishes, so the entire sequence is a
character modulo $q$. Conversely, if $d$ is a period, so is $\gcd(d,f)$.
Triviality on units congruent to one modulo this gcd forces it to be a
multiple of $c$. If a prime dividing $f$ were missing from the gcd, the
Chinese remainder theorem would give an integer congruent to one modulo
the gcd and zero modulo that prime. This would force $\chi$ to take both
values 1 and 0 there. Hence $q\mid d$. Applying the existing theta
transformation at modulus $q$ proves sufficiency.

For necessity write $N=4m$, as usual for the theta multiplier. Test the
law on the matrices $U_t=\left(\begin{smallmatrix}1&0\\t&1\end{smallmatrix}\right)$
with $N\mid t$. Every Nebentypus takes the value one there. At $t=4qk$,
after removing the weight factor, the Jacobi transformation multiplies
each finite Fourier coefficient $\widehat\chi(r)$ by $e^{-2\pi i k r^2/q}$.
The phase is even in $r$, so the transformed sequence is still odd.
An odd sequence is determined by its theta series, since the coefficient
at $n^2$ is $2n\chi(n)$ for $n>0$. Thus $q\mid kr^2$ throughout the Fourier
support. If $q\nmid k$, any prime $p\mid q/\gcd(q,k)$ divides every such
$r$, and Fourier inversion gives the impossible period $q/p$.
Consequently $q\mid k$. Testing $U_{4qm}$ gives $q\mid m$, then testing
$U_{4m}$ gives $q\mid m/q$. This proves $4q^2\mid N$.

The Lean proof was developed with ChatGPT and Codex.

- [CharacterModulus.lean](CharacterModulus.lean) proves `character_period_iff` and the Fourier support criterion.
- [ThetaLaw.lean](ThetaLaw.lean) computes the phase in `thetaPoint_smul_phase`.
- [ThetaUniqueness.lean](ThetaUniqueness.lean) proves `unaryTheta_zero_iff` by isolating the first nonzero term.
- [MinimalThetaLevel.lean](MinimalThetaLevel.lean) proves `minimal_theta_level`, the stronger
  divisibility criterion `hasThetaLevel_iff` for equation (15), and `hasThetaCubeLevel_iff`
  for the cubic theta ratio in (14), with Nebentypus $\chi\chi_4$.

These predicates test the transformation law at positive levels divisible
by four. The holomorphy and cusp conditions on this fixed function are
independent of the choice of level.

## Exponential decay at all cusps

[RationalCusp.lean](RationalCusp.lean) proves the estimate in Section 11.1.
The proof uses Mathlib's Jacobi derivative transformation and absolute
shifted Gaussian bound. Codex formalized the argument and the following
strengthening.

For any periodic complex sequence $A$ on the integers and rational $x$,
write $Y=\operatorname{Im}(-1/(2(z-x)))$. As $Y$ tends to infinity,
`unaryTheta_height_decay` gives, for some $p>0$,

$$
|\Theta_A(z)|=O\left(|z-x|^{-3/2}e^{-pY}\right).
$$

In any fixed sector this gives the bound with $e^{-\delta/|z-x|}$
for some $\delta>0$ (`unaryTheta_rational_decay`). For Dirichlet characters,
`dirichletTheta_rational_decay` and `unaryTheta_rational_cusp` give the bound
and the zero limit. Neither requires oddness.

For odd $\chi$, `unaryTheta_slash_decay` covers **every** integral matrix
$g$ of determinant one, including those fixing infinity. For some $\delta>0$,
uniformly in $\operatorname{Re} w$ as $\operatorname{Im} w$ tends to infinity,

$$
\frac{|\Theta_\chi(gw)|}{|cw+d|^{3/2}} =
O\left(e^{-\delta\operatorname{Im}w}\right).
$$

This is an estimate of the norm, so it is independent of the branch of
the weight factor. The earlier `unaryTheta_cusp` is still available for
the orbit of infinity under the transformation group.

## Verification

From the `lean/` directory, build the library and inspect the axioms of the main declarations.

```sh
lake build CompletionMachine
lake env lean --stdin <<'LEAN'
import CompletionMachine
open CompletionMachine
#print axioms augmentation_exact
#print axioms orbit_fixed_zero
#print axioms augmentation_nonsplit
#print axioms gammaOneCoordinates
#print axioms halfProj_notMem_gammaOne_defects
#print axioms halfProj_gammaOne_obstruction
#print axioms halfProj_tail_density
#print axioms halfProj_defect_density
#print axioms halfProj_match_jets
#print axioms belowPeriod_deriv
#print axioms normOp_profile
#print axioms character_period_iff
#print axioms thetaLevel_dvd_of_gammaOne
#print axioms hasThetaLevel_iff
#print axioms hasThetaCubeLevel_iff
#print axioms minimal_theta_level
#print axioms thetaLevel_of_primitive
#print axioms hasSum_shiftedTheta
#print axioms norm_shiftedTheta_le
#print axioms cuspHeight_eq
#print axioms thetaMode_decay
#print axioms unaryTheta_periodic_decay
#print axioms unaryTheta_height_decay
#print axioms unaryTheta_rational_decay
#print axioms dirichletTheta_rational_decay
#print axioms unaryTheta_rational_cusp
#print axioms unaryTheta_slash_decay
LEAN
```

## Statements

The numbers are those of the PDF.

| Paper | Lean | File |
|---|---|---|
| Principles 1.1 to 1.5, Remark 1.6 | not formalized | |
| **Definition 2.1**, broken-lattice datum | `Datum`, `Decoration`, `wallFactor`, `Datum.kernel` | `Datum.lean` |
| Definition 2.1(iv), the walls of indefinite type | the kernel `∏_j (sgn L_{j,1} - sgn L_{j,2})`: `Datum.isChamberKernel_pairs`; with a product of signs in its place the series diverges on an indefinite lattice: `Datum.not_converges_of_signs`, `Datum.Extension.not_converges_of_signs` | `ChamberKernel.lean` |
| Definition 2.1(v), the level and the powers of `q` | `Datum.IsLevel`, `Datum.IsLevel.powers`, `Datum.exists_isLevel`; `N L_i(Λ) ⊆ ℤ` alone is not enough: `level_clause_insufficient` | `Level.lean` |
| **Definition 2.2**, broken object | `Datum.broken`, `Datum.broken_add` | `Datum.lean` |
| **Definition 2.3**, equation (1) | `WallData.rho`, `WallData.S`, `WallData.deff`, `WallData.deff_eq`, `Datum.wallData` | `Tower.lean`, `Datum.lean` |
| Remark 2.4 | not formalized | |
| **Definition 2.5**, auxiliary lattice extension | `Datum.Extension`, `Datum.Extension.map_proj_lat`; condition (ii): `Datum.Extension.broken_incl`; condition (iii): `Datum.Extension.SameRank` | `Extension.lean` |
| **Remark 2.6**, `d_eff` does not depend on the extension | `Datum.Extension.sameRank_iff`, `Datum.Extension.deff_eq_of_sameRank` | `Extension.lean` |
| **Remark 2.6**, (i) and (ii) do not imply (iii) | `deff_depends_on_extension`; a hyperbolic plane added to an indefinite datum: `hyperbolic_extension`; not in the paper: `deff_depends_on_extension_theta`, `Datum.withNeg_spec` | `ExtensionExamples.lean`, `HyperbolicExtension.lean`, `AppellExtension.lean`, `Extension.lean` |
| **Remark 2.6**, (iii) holds for `Ṽ₋ = V₋` | `Datum.Extension.sameRelations_of_neg_eq` | `Extension.lean` |
| **Remark 2.6**, an extension does not make a divergent series converge | `Datum.Extension.converges_of_converges` | `Extension.lean` |
| Additions to Remark 2.6: the dimensions of the shadow tower; what follows if the lifted walls have the same linear relations | `Datum.Extension.SameRank.finrank_Sh`; `Datum.Extension.SameRelations.sameRank`, `Datum.Extension.SameRelations.rhoIdeal_eq`, `Datum.Extension.SameRelations.exists_equiv` | `Extension.lean` |
| Additions to Remark 2.6: other cases in which (iii) holds | `Datum.Extension.sameRank_iff_of_subset`, `Datum.Extension.sameRelations_of_pullback`, `Datum.Extension.sameRelations_of_isotropic`; an example in which the relations change and the rank does not: `lorentz_extension` | `Extension.lean`, `HyperbolicExtension.lean` |
| Additions to Remark 2.6: what (iii) says about `Ṽ₋` | definite data: `Datum.Extension.sameRank_iff_of_posDef`; indefinite data: `Datum.deff_eq_of_converges`, `Datum.Extension.sameRank_iff_of_converges`, `Datum.Extension.not_sameRank_of_converges` | `Extension.lean`, `ChamberKernel.lean` |
| Additions to Remark 2.6: the expansion of an Appell function | `appell_expansion`, `appell_double_series`, `appellLift_spec` | `AppellExtension.lean` |
| Example 2.7 | the fourth datum for `p = 2`: `coneDatum`; the others are not formalized | `Level.lean` |
| **Definition 3.1** | `WallData.Sh`, `WallData.map_rho_wedge`, `WallData.Sh_eq`, `WallData.shEquiv`, `WallData.finrank_Sh`, `wedge_ne_zero_iff` | `Tower.lean` |
| **Proposition 3.2**, support depth | `WallData.support_depth`, `WallData.support_depth_walls` | `Tower.lean` |
| **Definition 3.3**, without condition (iv) | `Datum.Hom`, `AdmWall` | `Datum.lean` |
| **Theorem 3.4**, ambient shadow functor | `shadowFunctor`, `Datum.Hom.sh`, `Datum.Hom.sh_id`, `Datum.Hom.sh_comp` | `Datum.lean` |
| Remark 3.5, Definition 3.6, Remark 3.7 | not formalized | |
| **Non-example of Section 4**, Appendix C | `plucker_boundary`, `os_does_not_descend` | `OrlikSolomon.lean` |
| **Proposition 4.1**, correct exterior quotient | `WallData.quotientEquiv`, `WallData.quotientEquiv_mk`, `WallData.quotientEquiv_graded`, `WallData.rhoIdeal_eq_ker`, `rhoIdeal_ne_osIdeal` | `Tower.lean`, `OrlikSolomon.lean` |
| **Definition 4.2**, **Example 4.3** | `Datum.osGap`, `osGap`, `Datum.osGap_of_neg_eq_top`, `fourWalls_ambient`, `fourWalls_os`, `fourWalls_gap` | `OrlikSolomon.lean` |
| **Remark 4.4**, conditional functoriality of the Orlik–Solomon algebra | `IsAtomMap`, `osInduced`, `osInduced_gen`, `osInduced_graded`, `osInduced_id`, `osInduced_comp`, `Datum.Hom.exists_osInduced`; the zero wall that is excluded: `os_zero_wall` | `OSFunctor.lean` |
| **Section 5.1**, the dressed exterior boundary | `dressedBoundary_basisWedge`, `dressedBoundary_mem`, `dressedBoundary_sq`, `dressedBoundary_one`, `dressedBoundary_homotopy`, `dressedBoundary_acyclic` | `LoweringComplex.lean` |
| The rest of Section 5: Definition 5.1, Programme statement 5.2, Definition 5.3, Remark 5.4 | not formalized | |
| Definition 6.1 | only the two residue terms of degree zero: `lambert_residues` | `LambertFace.lean` |
| **Proposition 6.2**(1), the identity for a Schwartz function, with the formula of Section 11.2 | `lambert_voronoi`, `lambert_voronoi_schwartz` | `LambertFace.lean` |
| Proposition 6.2(1), the sharp cutoff: the kernel `J₁(4π√t)/√t`, and two smoothed forms of Ramanujan's identity | `lambert_cutoff_kernel`; `ramanujan_bessel_distribution`, `ramanujan_bessel_mean`. The identity itself is not formalized | `LambertFace.lean` |
| **Proposition 6.2**(2), the Appell–Lerch sum and Mordell's integral | `appell_mordell`, with `zwegersTheta_ne_zero`, `appellSum_add_tau`, `tendsto_mul_appellSum`, `mordell_add_one`, `mordell_add_tau`, `mordell_inv`, `quasiElliptic_eq_zero` | `AppellMordell.lean`, from `LatticeTheta.lean`, `MordellIntegral.lean`, `AppellSum.lean` |
| **Proposition 6.2**(3) | Lemma 11.1 and Lemma 11.2 | |
| Proposition 6.2(4), the false theta functions are Eichler integrals; they have a limit at every rational point | `falseTheta_eq_eichler`, from `falseTheta_eq_halfLattice`; `falseTheta_radial`. The law under `SL₂(ℤ)` and the quantum modularity are not formalized | `FalseTheta.lean` |
| Proposition 6.2(5) | not formalized | |
| **Lemma 7.1**, defect cocycle identity | `defect_mul`, `defect_isCocycle` | `Cohomology.lean` |
| **Definition 7.2** | `IsCoefficientModule`, `isCoefficientModule_span`, `span_defect_le` | `Cohomology.lean` |
| **Theorem 7.3**(1), `D(F) ∈ Z¹(G, 𝔐)`, and (2) | `defect_mem_Z1`, `mem_Comp_iff` | `Cohomology.lean` |
| **Theorem 7.3**(1), the formula for `D_γ(P_χ)` | `defect_halfProj` | `EichlerDefect.lean` |
| Theorem 7.3(3)(a), if `R` has the laws that the paper quotes | `appell_completion_of_defect`; the function `R` is not constructed | `AppellMordell.lean` |
| Theorem 7.3(3)(b) and (c), Remark 7.4 | not formalized | |
| **Theorem 7.5**, defect obstruction class, and the remark after it | `obstruction_tfae`, `nonempty_Comp_iff`, `defClass_eq_zero_of_mem`, `of_neg_one_mem` | `Cohomology.lean` |
| **Theorem 7.6**, completion torsor | `compTorsor`, `Comp_torsor` | `Cohomology.lean` |
| Remark 7.7, the three cases of the trichotomy occur | `trichotomy_cases` | `Enlargement.lean` |
| **Theorem 7.8**, and the remark on the formal enlargement | `H1map_defClass`, `defClass_eq_zero_mono`, `enlargement_converse_fails`, `formal_enlargement` | `Cohomology.lean`, `Enlargement.lean` |
| Remark 7.10, `depth_coh ≤ depth_comp ≤ depth(A)` | `defect_mem_of_completion`, `depth_le` | `Cohomology.lean` |
| **Remark 7.9**, the first row | `holModule`, `holModule_stable`, `holomorphic_obstructed` | `HolomorphicObstruction.lean` |
| Remark 7.9, the other rows, and Remark 7.11 | not formalized | |
| **Theorem 8.1**(1) and (3), triangular cocycle | `triangular_one`, `offDiag_mul`, `triM_mul`, `triangular_iff` | `Slash.lean` |
| **Theorem 8.1**(2), `φ(γ, τ)` as a period integral | `triangular_two` | `EichlerDefect.lean` |
| Remark 8.2 | not formalized | |
| **Definition 9.1**, direct sum | `Datum.sum` | `DirectSum.lean` |
| **Proposition 9.2**, equation (13) | `Datum.IsLevel.sum` (the level), `Datum.broken_sum`, `defect_product`, `slash_defect_product` | `DirectSum.lean`, `Level.lean` |
| **Corollary 9.3** | `product_invariant`, `slash_product_invariant`, `Gamma0_inf` | `DirectSum.lean` |
| **Remark 10.2**, the projection theorem | `existsUnique_norm_le`, `existsUnique_minimal_completion`, `minimal_completion_iff` | `MinimalCompletion.lean` |
| Remark 9.4; Section 10: Principle 10.1, Remarks 10.3 and 10.4 | not formalized | |
| **Lemma 11.1**, the half-lattice projector as an Eichler integral | `halfLattice_eq_eichler`, `dirichlet_halfLattice_eq_eichler` | `HalfLattice.lean` |
| Section 11, equations (14) and (15), the law of `Θ_χ` | `unaryTheta_smul_cube`, `theta_quotient_sq`, `unaryTheta_smul` | `ThetaLaw.lean` |
| Section 11.1, decay in sectors and in all cusp coordinates | `unaryTheta_height_decay`, `dirichletTheta_rational_decay`, `unaryTheta_rational_cusp`, `unaryTheta_slash_decay` | [RationalCusp.lean](RationalCusp.lean) |
| Section 11, properties (a) to (d) of `J_χ` | `jChi_cocycle`, `jChi_sq`, `jChi_eq_nu`, `norm_nuChi`, `slash_negG`, `jChi_neg_one`, `defect_neg_one`, `jChi_of_lowerRight_eq_one` | `ThetaFactor.lean` |
| Section 11, `I_γ`, equation (17), and its holomorphy | `periodInt`, `differentiableOn_periodInt`, `analyticAt_periodInt`, `periodInt_real` | `EichlerDefect.lean`, `QuantumModular.lean` |
| **Lemma 11.2**, Eichler defect, equations (18) and (19) | `eichler_defect`, `defect_halfProj_pos`, `defect_halfProj_neg`, `slash_halfProj_translation`, `slash_halfProj_neg_translation` | `EichlerDefect.lean` |
| The first remark after Lemma 11.2, the formula with the principal branch | `defect_halfProj_principal`, `principal_formula_iff`, `principalInt_of_gt` | `EichlerDefect.lean`, `PrincipalBranch.lean` |
| The second remark after Lemma 11.2, the defect is not zero | `defect_halfProj_ne_zero`, `periodInt_not_zero`, `halfProj_not_invariant` | `DefectNonzero.lean` |
| **Lemma 11.3**(1), radial limit, equation (22) | `halfLattice_radial`, `halfLattice_radial_value`, `dirichlet_radial` | `RadialLimit.lean` |
| **Lemma 11.3**(2), transformation law, equation (23) | `jRad_eq`, `jRad_mul`, `jRad_neg_one`, `radial_law` | `QuantumModular.lean` |
| **Lemma 11.3**(3), quantum modularity, equation (24) | `radSlash_mul`, `radial_defect`, `radial_defect_translation`, `quantum_modularity` | `QuantumModular.lean` |
| Remark 11.4, Section 11.5, and what Sections 11.2 to 11.4 say beyond the rows for Proposition 6.2 and Theorem 7.3(3)(a) | not formalized | |
| Remark 12.2, `d_eff = r` for `r` indefinite directions | `Datum.isChamberKernel_pairs`, `Datum.deff_eq_of_summable` | `ChamberKernel.lean` |
| The rest of Section 12: Programme statement 12.1, Remark 12.2 | not formalized | |
| Definition 13.1, Programme statements 13.2, 13.3 and 13.5 | not formalized | |
| **Theorem 13.4**, Künneth rule | `Datum.kunneth_S`, `Datum.kunneth`, `Datum.kunneth_symm_tmul` | `Kunneth.lean` |
| Section 14: Definition 14.1, Remarks 14.2 and 14.3, Problem 14.4 | not formalized | |
| Section 15: Definitions 15.1 and 15.3, Remark 15.2, Problem 15.4 | not formalized | |
| **Definition 16.1** | `recency_spec` | `Recency.lean` |
| **Definition 16.2, Lemma 16.3**, `U` is unitary | `liouville_unitary` | `Recency.lean` |
| **Theorem 16.4**, Liouville normal form | `liouville` | `Recency.lean` |
| **Theorem 16.5**, Roelcke–Bridge identity, and Remark 16.6 | `maassLaplacian_holomorphic`, `roelcke_bridge_identity` | `Recency.lean` |
| **Definition 16.7** (the normalized kernel), **Theorem 16.8** | `normKer`, `normOp_ae`, `normalized_convolution`, `normalized_diagonalization`, `specFun_strictAntiOn`, `norm_normOp` | `Recency.lean` |
| Definition 16.7 (the raw kernel), Remark 16.9 | `rawKer`, `rawKer_laplace`, `rawKer_conj`, `rawKer_conj_not_invariant` | `RawKernel.lean` |
| **Theorem 16.10**, shadow-token corollary | (1), (2) `memLp_sessionShadow`, `shadow_token`, `exists_rkhs_normKer`; (3) `normalized_diagonalization`; (4) `truncated_hierarchy` | `ShadowToken.lean`, `Recency.lean` |
| **Remark 16.11**, bounded intervals | `interval_ground_states`, `ground_not_eigen`, `truncated_not_commute` | `ShadowToken.lean` |
| **Theorem 16.12**, variance floor | (1) `integral_geomMean`; (2) `variance_geomMean`; (3) `tendsto_sum_geomWeight_sq`, `tendsto_geomNeff`, `tendsto_variance_geomMean`; (4) `geomMean_tendstoInDistribution`, `coef_tendstoInDistribution`, `geomMean_not_tendstoInMeasure` | `VarianceFloor.lean` |
| **Corollary 16.13**, absoluteness fails for `k < 2` | `session_weight`, `absoluteness_fails`, `absoluteness_two` | `VarianceFloor.lean` |
| Remark 16.15, the last statement | `nested_projectors` | `RawKernel.lean` |
| Remarks 16.14 and 16.17, Principle 16.16 | not formalized | |
| **Lemma 16.18**, Schoenberg condition for `sech^k` | `laplace_ptFun`, `recipSymbol_spec`, `isPFInfty_sech` | `TotalPositivity.lean` |
| **Lemma 16.19**, strict total positivity | `defKer_det_pos` | `TotalPositivity.lean` |
| **Lemma 16.20**, positive definiteness | `deformS_pos` | `TotalPositivity.lean` |
| **Theorem 16.21**, total-positivity hierarchy | `deformOp_hierarchy`, `deformOp_unitary` | `TotalPositivity.lean` |
| **Corollary 16.22**, fidelity hierarchy | `deformOp_fidelity`, `deformOp_eigenSeq` | `TotalPositivity.lean` |
| Remarks 16.23 and 16.24 | not formalized | |
| Section 17: Principles 17.1 and 17.3, Definition 17.2, Remarks 17.4 and 17.5 | not formalized | |
| **Theorem 18.1**, successive enlargement | `successive_enlargement`, `enlargement_kills` | `Cohomology.lean`, `Enlargement.lean` |
| Section 18.2, the cocycle of a pseudo-measure | `pseudoMeasure_isCocycle` | `PseudoMeasure.lean` |
| Remarks 18.2 to 18.4 | not formalized | |
| **Theorem 18.5**, the algebraic part | `birkhoff_factorization`, `birkhoff_recursion`, `birkhoff_exists`; the connected grading `IsConnectedGraded.exists_reduced` | `Birkhoff.lean`, `RotaBaxter.lean` |
| **Theorem 18.5**, the criterion for the invariance of `φ₊` | `birkhoff_invariant_iff` in [`MockEnding`](../MockEnding/README.md) | `MockEnding/Birkhoff.lean` |
| **Theorem 18.5**, the last paragraph: the recursion over sub-arrangements, under the hypothesis of the paper | `IsWallCoproduct`, `wall_factorization`, `wall_recursion` | `WallFactorization.lean` |
| Remark 18.6 | not formalized | |
| Appendix B, verified identities | contained in the statements for Lemma 11.1 and Theorems 16.5, 16.8 and 16.12 | |
| Problem 20.3, the criterion stated there | `representation_lift`, `representation_lift_slash`; for a subgroup `representation_lift_subgroup` | `PseudoMeasure.lean`, `RepresentationLift.lean` |
| Remark 20.4, the half-lattice face: the functions `P_χ\|γ` with different cusps are linearly independent, one for each cusp is a basis of the span, and there is no representation of finite dimension, also for subgroups of finite index | `linearIndependent_slash_halfProj`, `halfProj_basis`, `halfProj_span_infinite`, `halfProj_span_infinite_of_finiteIndex`, `halfProj_no_representation`, `halfProj_no_representation_of_finiteIndex` | `RepresentationLift.lean` |
| Remark 20.4, the formula for `P_χ\|γ` on the ray above the cusp | `slash_halfProj_ray`, from `periodInt_jump` | `PeriodJump.lean` |
| Sections 19 and 20: geometric models, Problems 20.1 and 20.5 to 20.7, Remarks 20.2 and 20.8, the literature in Remark 20.4 | not formalized | |

## Where the formal statement differs from the paper

- **Definition 2.1.** A lattice is given with its real vector space `V = Λ ⊗ ℝ`, as the `ℤ`-span of a basis, and
  `Datum.exists_unique_extension` says that a homomorphism of lattices is the same as a linear map that respects them.
  The anomaly sector `V₋` can be any subspace. The regularization `𝔟` is left out. The wall kernel is the product
  `∏ W_{δ_i}(L_i(ℓ))` that the paper gives as an example, but a wall of indefinite type has the factor `sgn(L_i(ℓ))` in
  `Datum.kernel`. The paper takes these walls in pairs, with the factor `sgn L_{j,1} - sgn L_{j,2}`. Theta series with
  this kernel are `Datum.termWith`, which takes any kernel, and the theorems on convergence and rank in
  `ChamberKernel.lean` apply to them (`Datum.isChamberKernel_pairs`, `Datum.deff_eq_of_summable`). The theorems on the
  broken object use `Datum.kernel`. The broken object is a sum of complex numbers at given `τ` and `z`, not a formal
  series. At a pole, where `q^x = 1` or `z q^x = 1`, the Lambert and Appell factors have the value `0`; the paper does
  not define them there.
- **Definition 2.1(v).** The field `level` of `Datum` asks only for `N L_i(Λ) ⊆ ℤ`. The clause of the paper,
  `N Q(Λ^∨) ⊆ ℤ` and `N L_i(Λ^∨) ⊆ ℤ`, says that `Datum.IsLevel μ N` holds for every `μ` in the dual lattice. The theorems
  about the level are stated for one coset `Λ + μ` at a time. That one `N` serves all cosets is not stated in Lean; it
  follows because there are finitely many cosets. The equality `(Λ_A ⊕ Λ_B)^∨ = Λ_A^∨ ⊕ Λ_B^∨`, which the proof of
  Proposition 9.2 uses, is not stated in Lean either.
- **Definition 2.5.** The inclusion and the projection are linear maps of `V` and `Ṽ` that respect the lattices. The
  extension has the same number of walls as the datum. `Ṽ₋` can be any subspace, as `V₋` in Definition 2.1. The structure
  `Datum.Extension` contains neither the convergence (i) nor condition (iii), `SameRank`; the theorems that need them
  have them as hypotheses. Condition (ii) is a theorem: `F_{𝔇,μ}` is the sum of the terms of the broken object of
  the extension over the vectors of `Λ` (`Datum.Extension.broken_incl`). In the examples the broken object of the
  datum is in addition the constant term of that of the extension in the new elliptic variables, or its quotient by a
  theta constant.
- **Remark 2.6.** The expansion of an Appell function is not in the paper. It is not a `Datum.Extension`: the lifted
  wall has the type `sgn`, and there is one more wall. `appell_double_series` is about the exponent `k²/2`, without the
  sign `(-1)^k` of Example 2.7.
- **Remark 12.2.** The hypothesis is that the theta series with the kernel `∏_j (sgn L_{j,1} - sgn L_{j,2})` converges
  absolutely at one point, in place of the conditions of the theorem that the paper quotes.
- **Definition 3.3 and Theorem 3.4.** Condition (iv) on the decorations is left out. So the category `AdmWall` here has
  more morphisms than that of the paper, and the functor of the paper is the restriction of `shadowFunctor`.
- **Section 4.** The Orlik–Solomon algebra is taken with real coefficients, not over `ℤ`. Its graded pieces over `ℤ` are
  free, so the dimensions are the ranks of the paper; this is not proved here. `Datum.osGap` is Definition 4.2: the
  algebra belongs to the walls on `V` and the shadow to their restrictions to `V₋`. `osGap` is the case `V₋ = V` of
  Example 4.3.
- **Remark 4.4.** The hypothesis is that of the paper (`IsAtomMap`). The paper passes through a strong map of matroids.
  Here the map of algebras is constructed from its values on the generators.
- **Section 5.1.** The factors `κ_{i,I}` are any real numbers. The coherence condition is asked for `i ≠ j` in `I`.
- **Proposition 6.2(1).** "The restriction of a Schwartz function" is `IsMellinSchwartz` of the library `TwoApparatuses`, and
  `lambert_voronoi_schwartz` is the case of a Schwartz function on `ℝ`. The double sums converge absolutely and are unordered. In the
  smoothed forms of Ramanujan's identity both sides are integrated against a smooth function of `x` with compact support, or `x` is
  fixed and each term of the double sum is replaced by its mean over a short interval around `x`.
- **Proposition 6.2(2).** `μ` is the sum (25), `ϑ` is `zwegersTheta`, and `zwegersTheta_eq` writes it with Mathlib's theta function in
  two variables. `1/√(-iτ)` is taken on the principal branch.
- **Proposition 6.2(4).** `j` can be any integer. In the integral `z = τ + it`, along the vertical ray, as in Section 11.4.
- **Theorem 7.3(3)(a).** The three laws of `R`, under the shifts by `1` and `τ` and under `τ ↦ -1/τ`, are hypotheses, at the point
  `u - v` only. The conclusion is about `u ↦ u + 1`, `u ↦ u + τ` and `τ ↦ -1/τ`. The shifts of `v` and `τ ↦ τ + 1` are not treated.
- **Section 7.** The right action `F|g` of `G` is written as an action of the opposite group. The scalars can be any
  commutative ring, not only `ℂ`. The statement on `-I` needs that `2` is invertible.
- **Remark 7.9.** Moderate growth is the bound by a power of `1 + |τ| + 1/Im τ`. The weight `k` is any real number. The
  remark compares the two modules by the inclusion; the theorem gives the classes in both of them.
- **Remark 7.10.** The filtration is any sequence of `G`-stable subspaces `W_0, W_1, …`. In the paper it is defined by the
  face map, whose values are not constructed.
- **Theorem 7.8, the last statement.** The example is `G = ℤ`, acting on functions on `ℝ` by translations, `F(x) = x`,
  `𝔐 = ℂ` and `𝔑 = ℂ ⊕ ℂ⌊x⌋`.
- **Theorem 8.1.** (1) and (3) are proved for every group, every action, every function `F` and every automorphy factor
  `J` with values in `ℂˣ`. In the paper `F = P_χ` and `J = J_χ`; these are `halfProj` and `jChi`, and `jChi_cocycle` says
  that `J_χ` is an automorphy factor.
- **Proposition 9.2.** The factorization is proved where both broken objects converge absolutely, and the direct sum
  then converges absolutely too. The product rule for the defect holds for every biadditive product that is compatible
  with the actions. `slash_defect_product` is the case of functions with two automorphy factors.
- **Remark 10.2.** The group acts by linear maps on a complex Hilbert space, and the completions in `𝔐` are assumed to form
  a nonempty closed set. That they form an affine subspace is Theorem 7.6.
- **Lemmas 11.1 and 11.3(1).** `χ` can be any odd bounded function on `ℤ`, and in 11.3(1) `x` can be any real number for
  which `χ(n) e^{2πi n² x}` is periodic. The cases of the paper, an odd Dirichlet character and `x ∈ ℚ`, are
  `dirichlet_halfLattice_eq_eichler` and `dirichlet_radial`.
- **Lemmas 11.2 and 11.3(2), (3).** `χ` is any odd Dirichlet character modulo `f ≥ 1`; it can be imprimitive. The action of
  `γ` on real numbers is written as the formula `(ax+b)/(cx+d)`, and the statements exclude `cx + d = 0`. `quantum_modularity`
  says what "quantum modular form" means here: the radial defect of every `γ` with `c ≠ 0` extends to a function that is
  real-analytic on `ℝ ∖ {-d/c}`. That `Θ_χ` vanishes at the cusps that are not of the form `-d/c` is not needed and not proved.
- **Section 16.** `L_k` is the operator `recency k` of the library `MeasureDeformation`, the Friedrichs extension from
  `C_c^∞((0,∞))`. The results that the paper states for `k > 1` are proved for `k > 0`, or for every real `k`, where the
  proof allows it. In Theorem 16.10 the assumption `k > 1` is needed, and it is kept.
- **Theorem 16.8.** Mathlib has no functional calculus for unbounded operators. `T̃_k = h(L_k)` is stated as it is proved
  in the paper: the unitary map `f ↦ (U f)^` takes `L_k`, with its domain, to the multiplication by
  `λ(ξ) = (k-1)²/4 + (2πξ)²`, and `T̃_k` to the multiplication by `h(λ(ξ))`. The kernel of Mathlib's Fourier transform is
  `e^{-2πitξ}`, so the paper's `ξ` is `2πξ` there.
- **Theorem 16.10.** Part (1) holds for values `h_j` in any normed space. Part (2) is stated for real `h_j`, from which the
  case of vectors follows by coordinates. The space `H_{K̃_k}` is a Hilbert space of functions on `(0,∞)` with the
  reproducing kernel `K̃_k`, in the sense of Mathlib's `RKHS`. "`T̃_k g_S` is in the space" means that the space has an
  element `F` with `F(y) = ∫ K̃_k(y,y') g_S(y') dμ_P(y')` for every `y > 0`.
- **Remark 16.9.** The statements about the kernel are proved. That the raw operator is not a function of `L_k` is not stated.
- **Remark 16.15.** The statement holds for any measure and any sets `A ⊆ B`. The projection is written as the mean value.
- **Remark 16.11.** "Commute" means that the bounded operator maps the domain of `L_k` into itself and
  `L_k T u = T L_k u` there. For the Neumann condition in `t` the interval `[a, b]` is moved to `[0, L]`.
- **Theorem 16.12.** `σ` is a real number and `σ²` the variance. The variables are real.
- **Corollary 16.13.** The times are `t_0, …, t_{N-1}` with equal steps, so the age of the `j`-th is `N - 1 - j`.
- **Lemma 16.18.** `IsPFInfty` is Schoenberg's definition by the signs of the minors, without the condition of
  integrability, which is part of `laplace_ptFun`.
- **Theorem 16.21.** "Exactly `n` sign changes" is `HasNodes` of the library `EichlerKernel`: the continuous representative
  of `ψ_n` has exactly `n` zeros in `[a,b]`, they are inside the interval, and the sign changes at each of them.
- **Theorem 18.1.** The chain is indexed by any ordered set with a smallest element.
- **Remark 20.4.** The character `χ` modulo `f` is odd and can be imprimitive.
- **Section 18.2 and Problem 20.3.** The group can act on any set of boundary points in place of `ℙ¹(ℚ)`, and `F` can be an
  element of any vector space with a right action.
- **Theorem 18.5.** The scalars can be any commutative ring. "Connected graded" is written out: `H^0` is spanned by `1`
  and `Δ(H^n) ⊆ ∑_{i+j=n} H^i ⊗ H^j`. That the counit vanishes in positive degrees, and the form of `Δ(X)`, are theorems.
- **Theorem 18.5, the last paragraph.** The set of arrangements is an index set `ι`, and `X/X'` is given by a function on pairs of
  indices. The library has one case in which the hypothesis holds, a primitive element without sub-arrangements
  (`isWallCoproduct_of_primitive`). The example of nested walls after the theorem is not in Lean.

Some proofs differ from the paper.

- **Theorem 13.4.** The map from the tensor product is shown to be surjective, and the dimensions agree by Vandermonde's
  identity.
- **Equation (14).** The law of the theta function in two variables `∑ q^{n²} e^{2πinv}` is checked on generators of `Γ₀(4)`.
  Its derivative at `v = r/f` gives the law of `Θ_χ`.
- **Lemma 11.2.** The substitution is that of the paper. The path from `τ` to `-d/c` is parametrized by the height `s` above
  `γτ`, and for `Re(cτ+d) > 0` all numbers under the square roots have positive real part, so the branch does not have to
  be followed along the path. The case `Re(cτ+d) < 0` follows with `-γ`. In place of Cauchy's theorem on the region between
  the paths, the integrand has a primitive on a convex set that contains the three paths.
- **The formula with the principal branch.** For `Re τ > -d/c` the paper shows by the derivative in `τ̄` that the integral on
  the principal branch is not holomorphic in `τ`. Here the integral over the part of the path below the height `y` is
  holomorphic in `τ` for each fixed `y`. If the formula held on an open set, this integral would not depend on `y`, and
  `Θ_χ` would vanish on a segment of the ray.
- **Lemma 11.3(1).** The series is summed by parts twice, as in the paper. The second differences are then bounded one by
  one, by `(8K² + 2K)/n²` in the whole sector, and the limit is taken term by term.
- **Theorem 16.12(4).** The averages converge to `μ_0 + Z` almost surely. The paper uses convergence in `L²`.
- **Lemma 16.18.** The minors are nonnegative because they are determinants of Lemma 16.19. The paper uses Schoenberg's
  characterization of Pólya frequency functions.
- **Lemma 16.20** follows from the positive eigenvalues of the operator, not from Plancherel's formula.
- **Remark 16.11.** The paper says that `∫_a^b κ_k(t-s) ds` is not constant in `t`. Here the values at `t = a` and at the
  midpoint are compared (`const_not_eigen`).
- **Theorem 18.5.** That `φ₋` and `φ₊` are multiplicative is proved by induction on the degree: for `x` and `y` of positive
  degree the differences `φ₋(xy) - φ₋(x)φ₋(y)` and `φ₊(xy) - φ₊(x)φ₊(y)` are equal, the first is in `R(A)` and the second in
  `ker R`. The paper refers to Connes and Kreimer.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

- **Definition 2.1(v), a claim that was false.** The clause asked for `N ≥ 1` with `N L_i(Λ) ⊆ ℤ` and said that this puts all
  powers of `q` in `𝓑(ℓ) q^{Q(ℓ)}` into `ℤ[q^{1/N}]`. But `ℓ` runs over a coset `Λ + μ`, and the clause said nothing about
  `Q(ℓ)`, nor about `L_i(μ)`. The fourth datum of Example 2.7 with `p = 2`, `b = 1` satisfied it with `N = 1`, and its
  exponents are `(4n+1)²/8`, that is `1/8, 9/8, 25/8, …`. None of them is an integer (`level_clause_insufficient`). The
  sentence after Proposition 9.2, that the level bounds the denominators of the exponents of `q`, and Definition 2.5(ii),
  which speaks of a formal series in `q^{1/N}`, had the same gap. No proof in the paper used the claim. The paper now asks
  for `N Q(Λ^∨) ⊆ ℤ` and `N L_i(Λ^∨) ⊆ ℤ`, where `Λ^∨` is the dual lattice, and says that only integral powers of `q^{1/N}`
  occur (`Datum.IsLevel.powers`). The proof of Proposition 9.2 shows that `lcm(N_A, N_B)` is a level in this sense
  (`Datum.IsLevel.sum`). With the new clause the two other passages are right as they stand.
- **Definition 3.3(iv), wording.** The condition said that `δ'_j` is determined by the decoration of the source side. By
  (iii) the pullback of `L'_j` is a linear combination of the `L_i⁻`, which can have different decorations, and the text
  did not say which one counts. Theorem 3.4 does not use the condition. The paper now says that for each decoration
  `δ` the pullback maps the span of the `L'_j⁻` with `δ'_j = δ` into the span of the `L_i⁻` with `δ_i = δ`.
- **Lemma 11.3(3), wording.** The slash `(g|γ)(x) = j_χ(γ,x)⁻¹ g(γx)` was introduced on functions on `ℚ`, and the proof
  called it a right action. For `c ≠ 0` it is not defined at `x = -d/c`, so it is not an action on all functions on `ℚ`.
  The paper now asks for `cx + d ≠ 0`, and says that `(g|γ₁)|γ₂ = g|γ₁γ₂` where the left side is defined (`radSlash_mul`).

The next points were found after a first correction on that day. The paper was then corrected a second time, and these
points too describe the text before that.

- **Definition 2.5, a missing condition.** The definition had the conditions (i) and (ii) only, and Remark 2.6 called it
  an open question whether `d_eff` depends on the extension. Under these two conditions it does. The datum with `Λ = ℤ`,
  `Q(x) = x²` and two equal walls `x`, `x` of type `sgn` has `d_eff = 1`. Its lift to `ℤ²` with `Q̃ = x² + y²` and the
  walls `x` and `x + y` satisfies all requirements and has `d_eff = 2` (`deff_depends_on_extension`). For an indefinite
  example take the hyperbolic plane with `Q = xy` and the walls `x`, `x`, `y`, `y` of type `1/2`, and add a second
  hyperbolic plane. With maximal negative subspaces `V₋` and `Ṽ₋`, `d_eff` goes from `1` to `2`
  (`hyperbolic_extension`). The definition now has a condition (iii): the lifted walls have the same rank on `Ṽ₋` as the
  walls have on `V₋`, that is, `d_eff(𝔇̃) = d_eff(𝔇)` (`Datum.Extension.sameRank_iff`). Remark 2.6 now says that `d_eff`
  does not depend on the extension, and gives the two examples to show that (i) and (ii) do not imply (iii). To ask for
  the same linear relations would be more than is needed: for the lift of `x²` to `x² - y²` with the walls `x + y`,
  `x - y` the relations change and `d_eff` does not (`lorentz_extension`).
- **Definition 2.5, the subspace `Ṽ₋`.** The definition called it a negative subspace. If `Q̃` is positive definite, the only
  negative subspace is `0`, and then condition (iii) holds only for `d_eff = 0`
  (`Datum.Extension.sameRank_iff_of_posDef`). The paper now says that `Ṽ₋` is an anomaly sector, chosen as in
  Definition 2.1(i): the whole space `Ṽ` if `Q̃` is definite.
- **Remark 2.6, hyperbolic planes.** The remark named hyperbolic planes among the summands that are added. Suppose that
  the walls have no poles, that the wall kernel is not identically zero, that `V₋` and `Ṽ₋` are negative definite, and
  that the broken object of the extension converges absolutely. Then condition (iii) says that `dim Ṽ₋ = dim V₋`
  (`Datum.Extension.sameRank_iff_of_converges`). So for indefinite data with maximal negative subspaces it holds exactly
  when the auxiliary directions are positive, and a hyperbolic plane always violates it. For definite data negative
  directions can be added (`lorentz_extension`, `appellLift_spec`). The paper no longer names hyperbolic planes as summands
  to add. It has the example with `xy + uv`, in which the rank changes, and it does not state the general theorem.
- **Remark 2.6 and Definitions 2.1(vi) and 2.2, convergence.** The text said that an extension is used to make the
  series converge. An extension in the sense of Definition 2.5 cannot do this: the terms of `F_𝔇` are among the terms
  of `F_𝔇̃`, so if `F_𝔇̃` converges absolutely at some point, then `F_𝔇` does too
  (`Datum.Extension.converges_of_converges`). The series over larger lattices that are used for this purpose, as in the
  expansion of an Appell function (`appell_double_series`), have new walls in the new directions, and other decorations.
  Definition 2.5 does not cover them. Remark 2.6 now says that an extension does not make a divergent series converge, and
  the two definitions no longer suggest it.
- **Remark 2.6, two statements without a reference.** The remark said that extensions are routine in the literature on BPS
  states and wall-crossing, and that the modularity of Ramanujan's mock theta functions is obtained by exactly this method.
  The first sentence was removed. The remark now says that the transformation laws of mock theta functions are obtained
  from ratios of indefinite theta series and eta products, with a reference to Chapter 4 of Zwegers' thesis, and that these
  series have walls of their own. This sentence is quoted and not formalized.
- **Definition 2.1(iv) and Example 2.7, the indefinite type.** The wall factor was `∏_j sgn(L_j)`, and the fifth row of the
  example called the broken object Zwegers' indefinite theta series. If `Q` takes a negative value and the walls are not
  zero, a series with a product of signs does not converge absolutely at any point, and neither does any extension of it
  (`Datum.not_converges_of_signs`, `Datum.Extension.not_converges_of_signs`). The kernel of Zwegers' series is a
  difference of two signs, as in Section 11.5. The paper now has the factor `∏_j (sgn L_{j,1} - sgn L_{j,2})`, and the
  fifth datum of the example has a pair of walls.
- **Remark 4.4, a case that was not excluded, and the covectors.** If a wall `L'_j` is zero on `V'`, then `OS(𝔇') = 0`, and
  there is no algebra map from it to `OS(𝔇) ≠ 0`, although the pullback sends `L'_j` to zero (`os_zero_wall`). Also, the
  algebra belongs to the walls on `V`, and Definition 3.3 controls only their restrictions to `V₋`, but the remark did not
  say which covectors are meant. The hypothesis is now about the pullback of covectors on `V'`, and a wall that is sent to
  zero must not be zero (`IsAtomMap`, `Datum.Hom.exists_osInduced`).

The next points describe the text before 26 December 2026. Nothing in them was false except the first, in the case `F = 0`.

- **Problem 20.3, the case `F = 0`.** The span of the functions `F|γ` has a basis that begins with `F` only if `F ≠ 0`. For
  `F = 0` the vector `(F)` with `ρ = 1` satisfies the condition, so the criterion holds (`representation_lift`). The paper
  now has this case.
- **Remark 20.4, a stronger statement.** The remark said that the functions `P_χ|γ` span a space of infinite dimension, and
  its proof inverted the integral that is the jump of `I_γ` on its ray. By Lemma 11.2 the jump of `C I_γ` is
  `±2 P_χ|γ`, which is not zero, and one gets that functions with different cusps are linearly independent
  (`linearIndependent_slash_halfProj`). The paper now has this statement and this proof.
- **The defect is not zero.** The second remark after Lemma 11.2 used the uniqueness theorem for the Laplace transform. The
  paper now has the shorter proof of `periodInt_not_zero`.

The next points describe the text before 27 December 2026. No statement in them was false.

- **Proposition 6.2(2) and equation (25), missing definitions.** The paper did not say which theta function `ϑ(v; τ)` is meant, and it did
  not say for which `u` and `v` the law holds. They must be off the lattice `ℤτ + ℤ`, where no denominator is zero
  (`zwegersTheta_ne_zero`). The paper now has both. It also defines the function `R` of Theorem 7.3(3)(a), which it had only named.
- **Theorem 18.5, the last paragraph.** "Admissible sub-arrangements" was used without a definition, and the coproduct did not say whether
  the empty arrangement and `X` itself are among them. The paper now writes out the hypothesis (`IsWallCoproduct`).

## Not formalized

- A definition of extensions with new walls and other decorations, which would contain the expansion of an Appell
  function; the broken object with the kernel of paired walls of indefinite type, and its extensions.
- In Remark 2.6: that a maximal negative subspace of `V` is one of `Ṽ` if `Q̃` is positive definite on the orthogonal
  complement of `V`, and the sentence on mock theta functions, which is quoted.
- Results that the paper quotes: in Proposition 6.2(1) Ramanujan's identity for the sharp cutoff, with the double sum in the order
  `mn → ∞`; in Proposition 6.2(4) the transformation law of the false theta functions under `SL₂(ℤ)` and their quantum modularity;
  Proposition 6.2(5); the function `R` of Theorem 7.3(3)(a) and its laws; Theorem 7.3(3)(b) and (c); Section 11.5.
- Programme statements 5.2, 12.1, 13.2, 13.3 and 13.5, and the definitions that belong to them. The paper does not
  construct their objects and does not prove them.
- A Hopf algebra of decorated wall data for the last paragraph of Theorem 18.5. The paper does not construct one either.
- Remark 7.11 on the spectral sequence, the rest of Remark 16.15, and Remark 17.5, which quotes
  the kinematic formula.
- Definitions 3.6, 5.1, 5.3, 6.1, 13.1, 14.1, 15.1, 15.3 and 17.2, which no proved statement of the paper needs.
- Principles, problems, and the other remarks that are marked in the table: interpretation, analogies and open questions.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
