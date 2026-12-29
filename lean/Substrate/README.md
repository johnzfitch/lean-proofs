# The Substrate in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Substrate*
([`the-substrate/06-the-substrate-draft.tex`](https://github.com/johnzfitch/the-substrate)).

The library proves Theorem 5.1, Corollary 6.1 and Proposition 3.1, the displayed formulas that the paper uses
for them, and most of the mathematical claims in the text between them. The spectral theory of the operator
`L_k` on an interval comes from the library [`RecencyOperator`](../RecencyOperator/README.md), the kernel
in Section 3.4 from [`EichlerKernel`](../EichlerKernel/README.md), and the Plancherel formula at `k = 0` from
[`MeasureDeformation`](../MeasureDeformation/README.md).
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| Equation (1), the Möbius action, and that it is transitive | `moebius`, `coe_smul_eq`, `transitive` | `Laplacian.lean`, `Homogeneous.lean` |
| Equation (2), the stabilizer of `i` is `SO(2)` | `stabilizer_I` | `Homogeneous.lean` |
| Equation (3), `ℍ ≅ SL(2, ℝ)/SO(2)`, an equivariant homeomorphism | `homogeneous` | `Homogeneous.lean` |
| Equation (4), the Iwasawa decomposition, and how `N`, `A` and `K` act | `iwasawa`, `nMat_smul`, `aMat_smul`, `rot_rotation`, `orbit_I` | `Homogeneous.lean` |
| Section 2.2, `t = log y` is the arc length on the imaginary axis | `dist_axisPoint` | `Scopes.lean` |
| Section 2.3, the modular curve | not formalized | |
| Sections 2.3 and 8.2, `SO(2)` has a character of weight `k` for integers `k` only; weight `3/2` gives no action of `SL(2, ℝ)` itself | `character_iff`, `slash_neg_one` | `Homogeneous.lean`, `Laplacian.lean` |
| Section 2.4, (F2), which subsets are invariant | `invariant_eq_univ`, `axis_invariant`, `horocyclic_invariant`, `segment_invariant` | `Homogeneous.lean` |
| Section 2.4, (F1), operators from the centre of the enveloping algebra | `center_equivariance`; for polynomials in `Δ_k` `lap_poly_equivariance`; for an element outside the centre it can fail: `lieDer_not_equivariant` | `Center.lean`, `Descent.lean` |
| Section 2.4, (F3), and Section 8.1, `Δ_k` on `X` and on `gX`, for every `g` | `equivariance_on`; for `L_k` and the dilations, `dilation` | `Laplacian.lean`, `Scopes.lean` |
| Equation (5), `H`, `E`, `F` and their commutators | `Sl2.relations` | `Casimir.lean` |
| Equation (6), the Casimir element is central, and it is the only element of degree 2 with this property, up to a scalar and an additive constant | `casimir_central`, `casimir_unique` | `Casimir.lean` |
| Section 3.2, `𝒞 = -2Δ_k + k(k-2)/2` on functions of weight `k` | `casimir_descent`, `rhoU_casimir`, with `hasDerivAt_slash_exp` | `Descent.lean` |
| Equation (7), `Δ_k`, and its form on functions of `y` alone | `lap`, `lap_of_im` | `Laplacian.lean` |
| **Proposition 3.1**, Casimir equivariance | `casimir_equivariance`; by the paper's argument, for the Lie algebra `lap_comm_lieDer`, for the group and smooth functions `lap_equivariance_of_center` | `Laplacian.lean`, `Descent.lean`, `Center.lean` |
| Equation (8), the Liouville form | `liouville_form` | `Coherence.lean` |
| Section 3.3, the spectrum of (8) on the whole axis is `[V_0, ∞)` | `axis_spectrum`, `axisOp_schwartz` | `WholeAxis.lean` |
| Section 3.3, `V_0 + λ_0^Roelcke = 1/4` | `roelcke` | `Coherence.lean` |
| Equations (9) and (10), the formula for the Plancherel density, and the cases `k = 0` and `k = 3/2` | `planch`, `planch_zero`, `planch_three_halves` | `Plancherel.lean` |
| Section 3.4, that (10) is the Plancherel density of `Δ_k` | for `k = 0` and functions of the distance from `i`: `radial_inversion_planch`, `radial_plancherel_planch`, `planchMeasure_eq_planch`; otherwise not formalized | `MehlerFock.lean` |
| Section 3.4, the symbol (11) is the spectral density of the dilations in the lowest-weight vector | `dil_spectral_measure`, `holomorphic_spectral_measure`, `kType_iff` in the library `MeasureDeformation` | |
| Equation (11), the symbol is strictly decreasing, for `k > 0` | `symbol_decreasing`; for `k < 0` it can fail: `symbol_neg_weight` | `Plancherel.lean` |
| Section 3.4, the eigenvalues of the kernel operator are strictly ordered at every scope and depend on the length | `kernel_eigenvalues`, `kernel_eigenvalues_lt`, `kernel_eigenvalues_length` | `Plancherel.lean` |
| **Definition 4.1**, equations (12) and (13), nested intervals | `Interval`, `scope`, `mem_scope_segment`, `len_scope`, `dist_ends`, `scopes_nested` | `Operator.lean`, `Scopes.lean` |
| Remark 4.2, richer identifications | not formalized (interpretation) | |
| Equation (14) and Section 4.3, covariance under `A`; equal length gives equal spectrum | `V`, `V_ae`, `dilation`, `same_length` | `Scopes.lean` |
| Equation (15), the operator `L_k` on `L²(X, dμ_k)`; it is self-adjoint with discrete spectrum | `Lk`, `Lk_isSelfAdjoint`, `existsUnique_eigenvalues`, `exists_eigenbasis`, `Lk_resolvent` | `Operator.lean` |
| Section 5.1, the Robin conditions in the variable `t`, and the lowest eigenvalue for Neumann conditions in `t` | `robin_conditions`, `neumann_in_t` | `Coherence.lean` |
| **Theorem 5.1**(1), one ground state | `one_ground_state`, `inner_Lk_self` | `Matryoshka.lean` |
| **Theorem 5.1**(2), a gap uniform in scope | `gap_uniform` | `Matryoshka.lean` |
| **Theorem 5.1**(3), coherence | `coherence`, `excited_not_mapsTo`, `excited_not_coherent` | `Matryoshka.lean` |
| **Theorem 5.1**(4), equation (16), assembly | `Division.assembly`, `Division.glue_Q`, `Division.sum_weights` | `Matryoshka.lean` |
| The remark after Theorem 5.1, (1), (3) and (4) for operators `-w⁻¹(p u')'` | `sl_const`, `sl_ground`, `sl_coherence`, `sl_assembly` | `SturmLiouville.lean` |
| The remark after Theorem 5.1, the gap for growing scopes, `k ≠ 1` and `k = 1` | `isGLB_gap`, `gap_weight_one` | `Coherence.lean` |
| Section 5.3, the projections do not commute with passing between scopes; what varies | `no_commutation`, `norm_one_sq`, `eigval_lt_eigval` | `Matryoshka.lean` |
| Sections 1 and 5.3, the top eigenmode `ψ_0` of the kernel is not constant, and it changes with the scope | `kernel_mode_overlap`, `kernel_mode_not_coherent`, `kernel_mode_restrict` | `KernelModes.lean` |
| **Corollary 6.1**, cross-scope mode-0 identity | `groundRestr`, `groundRestr_trans`, `one_function`, `one_function'`, `existsUnique_multiple` | `Matryoshka.lean`, `Coherence.lean` |
| Section 6, the eigenspaces at two scopes are isomorphic for every mode | `finrank_eigenspace` | `Operator.lean` |
| Equation (17), univalence | not formalized | |
| Section 6.3, (L2), the inequality with the gap, for `u ∈ H¹` | `gap_every_scope`; why the condition is needed: `gap_step` | `Coherence.lean` |
| Section 6.3, (L1) and (L3) | not formalized (interpretation) | |
| **Remark 6.2**, `X ↦ 𝒢(X)` is a functor isomorphic to a constant one | `groundFunctor`, `groundFunctorIso` | `Coherence.lean` |
| Section 7.1, with Dirichlet conditions the ground state depends on the interval | `dirichlet_lowest`, `dirichlet_not_coherent` | `Dirichlet.lean` |
| Section 8.1, constants under `Δ_k` and under the action of weight `k` | `constants_not_preserved` | `Laplacian.lean` |
| Sections 7 and 8, the rest | not formalized (interpretation and open questions) | |

`Wirtinger.lean` has the calculus with `∂ = ½(∂_x - i∂_y)` and `∂̄ = ½(∂_x + i∂_y)` for functions of class `C²`.

## Where the formal statement differs from the paper

- **The weight.** Theorem 5.1 and Corollary 6.1 are proved for every real `k`. The paper assumes `k ≠ 1`, and this
  is needed only for `V_0 > 0`. `gap_every_scope`, where `V_0` is in the denominator, assumes `k ≠ 1`.
- **Functions on an interval.** `L²(X, dμ_k)` consists of real-valued functions, and `Lk_resolvent` is about real `λ`.
  `Lk k X` is an operator on this Hilbert space with a domain: the classes of the functions `u` on `X = [a, b]` that
  are differentiable, one-sided at the ends, with `y^k u'` absolutely continuous, `L_k u` square integrable and
  `u'(a) = u'(b) = 0`. "Discrete spectrum" is stated in three parts: a list of all eigenvalues, an orthonormal basis
  of eigenfunctions, and a bounded inverse of `L_k - λ` for every other `λ`.
- **Definition 4.1.** The paper puts the present at `y = 1`, so a scope is `[e^{-T}, 1]`. In Lean the scope is `[1, e^T]`,
  with the smallest recency at `1`. The dilation by `e^T` carries the interval of the paper to it (Section 4.3, `dilation`),
  and `y ↦ 1/y` carries all scopes at once and keeps the inclusions. Both kinds are special cases: all statements are proved for every interval `[a, b]`,
  `0 < a < b`, as in Section 5. The four scopes are given by four numbers `T`.
- **Equation (3)** is proved as a homeomorphism. That the map is a diffeomorphism, which the paper also says, is not
  part of the statement, because the smooth structure on the quotient is not defined in Lean.
- **Theorem 5.1(3).** `X_A ⊂ X_B` is strict inclusion of intervals. This gives `T_A < T_B`, which the paper states too.
- **Theorem 5.1(4).** `⨁_i ker L_k|_{X_i}` is the space of families `f_i ∈ ker L_k|_{X_i}`, `i < m`. The vertical arrow
  of diagram (16) is the inclusion of this space in `L²(X_B)`, followed by `P_0(X_B)`.
- **Corollary 6.1.** The second sentence is proved in two forms: for functions up to sets of measure zero, and for
  functions that are in the domain of `L_k` on every interval.
- **Section 3.2.** A function on the upper half-plane is written as a function on `ℂ`, of which only the values on
  `{Im τ > 0}` are used. "Smooth function of weight `k`" means an infinitely differentiable function on the half-plane,
  on which the group acts by `f ↦ f|_k g`. `casimir_descent` and Proposition 3.1 are proved for functions with two
  continuous derivatives.
- **Proposition 3.1.** `(cτ + d)^{-k}` is the principal branch of the power, for every real `k`. The proposition is
  about one `g` at a time, and `lap_factor` shows that the choice of the branch does not matter. For an integer `k` the
  maps `f ↦ f|_k g` are an action of the group (`slash_mul`), and for `k = 3/2` they are not (`slash_neg_one`). For
  a half-integer `k` the paper reads `SL(2, ℝ)` and `SO(2)` as their double covers, which are not defined in Lean.
- **Proposition 3.1, the proof.** The paper goes from the Lie algebra to the group with `Ad(g) 𝒞 = 𝒞` and the
  connectedness of `SL(2, ℝ)`. In Lean the statement for the Lie algebra is proved in this way (`lap_comm_lieDer`), and
  for smooth functions so is the statement for the group (`lap_equivariance_of_center`); `Ad(g) 𝒞 = 𝒞` comes from the
  matrices `(1, t; 0, 1)` and their transposes, which generate the group. For functions with two continuous derivatives the
  proof is a direct computation with `Δ_k = -4y²∂∂̄ + 2iky∂̄`.
- **Uniqueness of `𝒞`.** The paper uses the symmetric square of the adjoint representation. In Lean the elements of
  degree at most two are written in the basis `F²`, `FH`, … and the commutators are computed in the representation of
  dimension three. "Element of degree 2" is an element of degree at most two in the enveloping algebra. That `𝒞` is
  not a constant is `casimir_ne_const`.
- **Section 3.3, the whole axis.** The operator is defined on complex-valued `L²(ℝ)` with the Fourier transform: `f` is in the
  domain if `(4π²ξ² + V_0) f̂` is in `L²`. For Schwartz functions it is `-f'' + V_0 f`. A number is in the spectrum if
  there is no bounded inverse.
- **Equation (10)** is proved for `ξ ≠ 0` and every real `k`. At `ξ = 0` the numerator `Γ(2s-1)` of `c(s, k)` has a pole.
- **Section 3.4 and the kernel modes.** The statements about the symbol (11) and about the kernel assume `k > 0`. The paper
  says so in Sections 1 and 3.4. The kernel operator is stated in two
  forms: `(y+y')^{-k}` on `L²(X, y^{k-2} dy)`, and `(2cosh((t-s)/2))^{-k}` on `L²([a, b], dt)`, `t = log y`. (11) is the
  symbol of the second. The eigenvalues of the second depend only on the length of the interval. For the first the library
  proves that they increase with the interval.
- **The kernel modes in Sections 1 and 5.3.** "`ψ_0` changes with the scope" means: for `X_A ⊂ X_B` the restriction to `X_A`
  of the eigenfunction on `X_B` is not a multiple of the eigenfunction on `X_A`. This is proved for every `ψ_n`. The proof
  in Section 5.3 is the one in the header of `KernelModes.lean`.
- **(F1)** is proved for every real `k` and every element `z` of the enveloping algebra of `𝔰𝔩(2, ℝ)` that commutes with
  `𝔰𝔩(2, ℝ)`. The operator of `z` acts on the smooth functions of weight `k`, and the statement is about one `g` at a time,
  as in Proposition 3.1. That the centre consists of the polynomials in `𝒞` is not used and not proved.
- **Section 3.4, the Plancherel density.** For `k = 0` and `z ↦ f(cosh d(z, i))` with `f` smooth and of compact support the
  statements are `f(1) = ¼ ∫ (𝒮f)(ξ) |c(½+iξ, 0)|^{-2} dξ` and
  `∫ |f(cosh d(z, i))|² dx dy/y² = ¼ ∫ |(𝒮f)(ξ)|² |c(½+iξ, 0)|^{-2} dξ`, with
  `(𝒮f)(ξ) = ∫ f(cosh d(z, i)) y^{1/2+iξ} dx dy/y²` and integrals over `ℝ`. `radialPlancherel` in `MeasureDeformation` is
  the extension of `𝒮` to all square integrable functions of `cosh d(z, i)`, a unitary map. The formula with the density at
  `k = 3/2`, the weight of the series, is not proved.
- **(F3) and Section 8.1** are proved for `Δ_k` on open sets and for `L_k` on intervals, not for a general equivariant
  operator.
- **The remark after Theorem 5.1.** `p` and `w` are continuous and positive on the closed interval. Part (1) says that an
  eigenvalue is nonnegative and that the eigenfunctions for `0` are the constants. In part (3) the condition that the
  eigenvalue changes is a hypothesis, `λ' ≠ λ`, as in the paper. That a sequence of eigenvalues exists is not proved for
  general `p` and `w`.
- **Section 7.1.** The Dirichlet conditions are `u(a) = u(b) = 0`. "The ground state would depend on the interval" is proved
  in this sense: the lowest eigenvalue is `V_0 + π²/T²`, which changes with the length, and for `X_A ⊂ X_B` the restriction
  of a ground state on `X_B` is not an eigenfunction on `X_A` for any eigenvalue.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

- **(L2) in Section 6.3 needs `u ∈ H¹`.** The bound `‖u - P_0 u‖² ≤ V_0⁻¹ ∫ y^k |u'|² dy` was stated without a condition on
  `u`. If the integral is taken over the points where `u'` exists, the bound is false for a function with a jump: on every
  interval there is a step function with `u' = 0` almost everywhere, so that the right side is `0`, and `u ≠ P_0 u`
  (`gap_step`). For `u ∈ H¹`, that is, `u` absolutely continuous with `∫ y^k |u'|² dy < ∞`, the bound holds with the same
  constant on every interval (`gap_every_scope`), and no boundary condition is needed. This is the same point as in
  Theorem 2.8 of *Ground-State Absoluteness*. The paper now states the bound for `u ∈ H¹`.
- **(11) in Section 3.4 needs `k > 0`.** The symbol `|Γ(k/2+iξ)|²/Γ(k)` was called strictly decreasing in `|ξ|` without a condition
  on `k`, and Section 5 allows every `k ≠ 1`. For `k = -1/2` it is negative and strictly increasing (`symbol_neg_weight`). For
  `k > 0`, which includes the weight `3/2` of the series, the statement is correct (`symbol_decreasing`). The paper now
  says `k > 0` in Section 3.4, for the symbol and for the order of the eigenvalues, in the summary there, and in Section 7.1.

Remarks on wording.

- Section 3.1 said that "the symmetric square of the adjoint representation, which is irreducible, contains the trivial
  representation exactly once". The words "which is irreducible" were about the adjoint representation. The symmetric
  square is not irreducible, since it contains the trivial representation and has dimension 6. Now the sentence says that the
  adjoint representation is irreducible and that its symmetric square contains the trivial representation exactly once.
- Section 3.2 spoke of the `SL(2, ℝ)`-action on weight-`k` functions and of the character `χ_k` of `SO(2)`, and Section 7.1
  called the parameter `k`, with `k = 3/2`, a character of the stabilizer `SO(2)`. For `k = 3/2`, the weight of the series,
  `f ↦ f|_k g` is an action of the double cover and not of `SL(2, ℝ)` (`slash_neg_one`), and `SO(2)` has no character of this
  weight (`character_iff`). Section 2.3 says so. Proposition 3.1 is correct as a statement about each `g`.
  Section 3.2 now says that for a half-integer `k` the two groups stand for their double covers, and Section 7.1 names the
  double cover of `SO(2)`.
- (F1) in Section 2.4 said that any operator that "arises from the `SL(2, ℝ)`-action, or commutes with it, inherits the
  equivariance for free". An operator that arises from the action need not commute with it. An example is `∂/∂x`, the operator
  of `E` in the Lie algebra (`lieDer_not_equivariant`). The paper uses (F1) for `Δ_k` only. This operator comes from the
  centre of the enveloping algebra, and for it the statement is Proposition 3.1. (F1) is now about the operators that arise
  from this centre, and this is correct (`center_equivariance`).

## Not formalized

- Section 3.4: that `|c(½+iξ, k)|^{-2}` is the density in the Plancherel formula of `Δ_k` on `L²(ℍ)`, for `k ≠ 0`, and for
  `k = 0` on functions that do not depend only on the distance from `i`. The paper quotes it.
- Section 2.3: the quotient `SL(2, ℤ)\ℍ`, its cusp and its orbifold points.
- Section 8.2: the double cover of `SL(2, ℝ)` itself, and that it is unique because `π_1(SL(2, ℝ)) = ℤ` has one subgroup of index
  two. Section 8.3: the quoted facts about Eichler cohomology.
- Equation (17) and the discussion of the univalence axiom. The paper says that nothing depends on it.
- Section 1, Section 4.1, Remark 4.2, (L1), (L3), and Sections 7 and 8, except for the statements in the table: interpretation
  and open questions.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
