# Three Models, One Forcing in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Three Models, One
Forcing* ([`three-models-one-forcing/three-models-one-forcing.tex`](https://github.com/johnzfitch/three-models-one-forcing)).

The library has a concrete model of the metaplectic group `Mp₂(ℝ)`, the principal series `π_{s,k}`
as a space of functions on this group, Whittaker's function, and the Hilbert spaces of the paper. It
proves the formulas for the three symbols at every weight, the statements that connect them at
`k = 3/2`, and that the representations of weight `3/2` do not descend to `SL₂(ℝ)`. The symbol
`|Γ(k/2+iξ)|²/Γ(k)` is that of the library [`EichlerKernel`](../EichlerKernel/README.md), which is
imported. `CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

The numbers are those of the PDF.

| Paper | Lean | File |
|---|---|---|
| Structural Commitment 1.1 | a choice of the framework; for the family see Section 2.3 | |
| **Theorem 1.2**, the informal form of Theorem 7.4 | `mp2_trinity`, `psRep_three_halves`, `dsRep_three_halves` | `Main.lean`, `Representations.lean` |
| Corollary 1.3, the informal form of Corollary 7.5 | see Corollary 7.5 | |
| Section 2.1, the group `Mp₂(ℝ)` and the slash action | `Mp`, `Mp.proj`, `Mp.proj_surjective`, `Mp.not_split`, `slash`, `slash_not_descend` | `Metaplectic.lean`, `SlashAction.lean` |
| Section 2.2, the Iwasawa decomposition and its lift | `Mp.iwasawa`, `Mp.iwasawa_unique`, `Mp.kUp_two_pi` | `Metaplectic.lean` |
| Section 2.3, the principal series and its `K`-types `k + 2ℤ` | `InPS`, `vec_inPS_iff`, `kFinite_inPS` | `Reducible.lean` |
| Equation (1), the model on the line, a right action, unitary for `Re s = 1/2`, induced | `line`, `line_mul`, `norm_line`, `memLp_line`, `lineRep`, `line_eq_induced` | `LineModel.lean` |
| Section 2.3, the left actions and their `K`-types | `Mp.flip`, `line_eq_induced`, `line_kUp`, `lrep`, `lrep_mul`, `lrep_kUp_lowV`, `slash_inv_kUp_lowV` | `LowestWeight.lean`, `LineModel.lean` |
| Definition 3.1, equation (2) | `poissonKernel`, `poisson` | `Poisson.lean` |
| **Proposition 3.2** | `laplacian_poissonKernel`, `laplacian_poisson`, `laplacian_poisson_boundary`, `contDiffOn_poisson` | `Poisson.lean`, `Smooth.lean` |
| Definition 3.3 | `cFn`, `tendsto_poisson`, `poisson_one` | `CFunction.lean`, `Boundary.lean` |
| Section 3, the operator `𝒥_0` on `v_{s,k}` | `jacquet_zero_left`, `eq_smul_vec`, `jacquet_zero_vec`, `integrable_vec` | `Jacquet.lean`, `Reducible.lean` |
| **Theorem 3.4**, equation (3) | `cFn_eq`, `cFn_continuation`, `normSq_cStd` | `CFunction.lean` |
| The densities after Theorem 3.4 | `density_even`, `density_odd`, `density_half`, `cStd_zero` | `CFunction.lean` |
| **Corollary 3.5**, equations (4), (5) | `cFn_three_halves`, `cStd_three_halves`, `cStd_three_halves'` | `CFunction.lean` |
| Remark 3.6 | `gamma_args`, `rightType_descends`, `rightType_half` | `Remarks.lean`, `Jacquet.lean` |
| **Theorem 3.7** | `jacquet_zero_three_halves`, `rightType_descends`, `half_integer_not_proportional` | `Reducible.lean`, `Jacquet.lean`, `CFunction.lean` |
| Remark 3.8, the pole at `ξ = 0` and the column `\|c\|` of the table | `residue_cStd`, `norm_cStd_values` | `Remarks.lean` |
| Definition 4.1 | `jacquet`, `jacquet_continuation` | `Jacquet.lean` |
| **Theorem 4.2**, (N-W), (N-U), (N-C) | `jacquet_left`, `jacquet_right`, `jacquet_nak`, `whitVec_unitary`, `jacquetConst`, `hasDerivAt_whittaker'`, `tendsto_whittaker` | `Jacquet.lean`, `Boundary.lean`, `Whittaker.lean` |
| The proof of Theorem 4.2: equation (i) there, uniqueness of the radial function, the span | `laplacian_nMode`, `nMode_iff`, `whittaker_model_unique`, `whitLine_jacquet`, `whitLine_unitary` | `WhittakerUnique.lean`, `WhittakerModel.lean` |
| **Corollary 4.3** | `whitVec_three_halves_pos`, `whitVec_three_halves_neg` | `Jacquet.lean` |
| Remark 4.4, the closed form of `W_{k/2,(k-1)/2}` | `whittaker_holomorphic` | `Whittaker.lean` |
| Definition 4.5, equation (6) | `eichler` | `EichlerSymbol.lean` |
| **Theorem 4.6**, equations (7), (8) | `eichler_eq`, `eichler_mode`, `not_integrableOn_mode` | `EichlerSymbol.lean` |
| The text after Theorem 4.6, the functions `∫_0^∞ φ(n) e^{2πinz} dn` | `eichler_synth` | `NormFormula.lean` |
| **Corollary 4.7**, equation (9) | `sigma_three_halves` | `EichlerSymbol.lean` |
| Remark 4.8, the eighth root of unity and the integral that gives `(2πn)^{-1/2}` | `sigma_phase_three_halves`, `integral_mode` | `EichlerSymbol.lean` |
| Remark 4.9, the cohomological reading | not formalized | |
| **Theorem 4.10** | `kernel_identity`, `kernel_intertwines`, `slash_not_descend`, `sigma_phase_three_halves` | `SlashAction.lean`, `EichlerSymbol.lean` |
| Remark 4.11, the table | `sigma_values` | `Remarks.lean` |
| Definition 5.1 | `recL`, `recL_divergence`, `V0` | `Recency.lean` |
| **Proposition 5.2** | `laplacian_of_im`, `recL_conj` | `Recency.lean` |
| Definition 5.3 | `Vk`, `Vk_ae` | `MellinModel.lean` |
| **Proposition 5.4** | `vk_recL`, `V0_add_V0R` | `Recency.lean` |
| Section 5.3, the spectrum of `L_k` | `recency_spectrum` | `Spectrum.lean` |
| Definition 5.5 | `phi`, `recL_phi`, `specKernel` | `Recency.lean` |
| **Theorem 5.6**, equations (10), (11) | `plancherel_phi`, `inversion_phi`, `specKernel_symb` | `MellinModel.lean`, `Recency.lean` |
| **Corollary 5.7**, equation (12) | `symb_three_halves` | `Comparison.lean` |
| Remark 5.8 | not formalized | |
| **Theorem 5.9** | `matrix_coefficient`, `cosh_eq_integral`, `spectral_density`, `symb_not_proportional`, `slash_inDH`, `slash_aUp`, `dsRep_three_halves` | `MatrixCoefficient.lean`, `DiscreteSeries.lean`, `Main.lean`, `Representations.lean` |
| Definition 6.1 | `Mk`, `mellinK`, `Mk_ae` | `MellinModel.lean` |
| **Proposition 6.2** | `casimir_eq`, `PA_selfAdjoint`, `PCore_adjoint`, `Mk_PA`, `Mk_casimir`, `casimir_core` | `Recency.lean`, `SelfAdjoint.lean` |
| **Theorem 6.3** | `beta_diagonalization`, `tKer_phi` | `MellinModel.lean`, `Recency.lean` |
| Definition 6.4 | `whitLine`, `whitLine_unitary` | `WhittakerModel.lean` |
| **Proposition 6.5** | `Mp.conj_mat`, `Mp.conj_up`, `psiN_conj`, `radial_coupling` | `Metaplectic.lean`, `Comparison.lean` |
| **Theorem 6.6** | `whittaker_mellin_bridge`, `mellin_whittaker`, `meromorphic_bridge`, `bridge_pos`, `bridge_neg` | `Whittaker.lean` |
| Definition 6.7, with the case `ξ = 0` | `zero_mode`, `zero_mode_log` | `Comparison.lean` |
| Remark 6.8 | not formalized | |
| Definition 6.9, (K-c) | `cRaw`, `cRawS`, `defect`, `defect_eq`, `cRaw_mul_cStd`, `normSq_cRaw` | `Comparison.lean` |
| **Proposition 6.10** | `symb_eq_defect_mul`, `defect_ne_one` | `Comparison.lean` |
| **Theorem 6.11** | `transfer_datum` | `Main.lean` |
| **Theorem 7.1**, equation (13) | `knapp_stein`, `defect_num` | `Comparison.lean` |
| Remark 7.2 | not formalized | |
| **Theorem 7.3** | `unified` | `Main.lean` |
| Theorem 7.3(2), the kernel of `𝒥_0` | `ker_jacquet_zero`, `kernel_eq_lowest_weight`, `HasBval.lrep`, `cFn_zero_iff` | `Reducible.lean`, `LowestWeight.lean`, `DiscreteSeries.lean` |
| Theorem 7.3(3), the `N`-side | `paley_wiener`, `norm_synth`, `eichler_synth`, `n_side` | `PaleyWiener.lean`, `NormFormula.lean`, `FourierD.lean` |
| Theorem 7.3(5), from `N` to `A` | `symbol_eq_pairing` | `Whittaker.lean` |
| **Theorem 7.4**, (K), (N), (A) | `mp2_trinity`, `inPS_eps` | `Main.lean` |
| Theorem 7.4, none of the representations descends | `psRep_descends_iff`, `dsRep_descends_iff`, `lineRep_descends_iff` | `Representations.lean` |
| **Corollary 7.5**, its mathematical content | `descends_iff`, `type_integral` | `Cocycle.lean` |
| Remark 7.6 | not formalized | |
| Section 8, the two `A`-realizations | `laplacian_of_im`, `recL_conj`, `casimir_euler`, `casimir_phi`, `mellinK` | `Recency.lean`, `Corrections.lean`, `MellinModel.lean` |
| Section 8, the two `K`-spectra | `kFinite_inPS`, `DK_eq` | `Reducible.lean`, `DiscreteSeries.lean` |
| Section 8, the cocycle `ω` and its class | `omega_eq`, `omega_cocycle`, `omega_not_coboundary` | `Cocycle.lean` |
| Section 8, the scalar of a triangle of models and the multiplier of a projective representation | `triangle_scalar`, `triangle_normalize`, `multiplier_cocycle`, `multiplier_change` | `Corrections.lean` |
| Section 8, the flattening obstruction | `lifts_iff`, `flattens_iff`, `boundary_of_image` | `Corrections.lean` |
| **Proposition 9.1** | `rope_quadrature` | `Attention.lean` |
| **Proposition 9.2** | `alibi_character` | `Attention.lean` |
| **Proposition 9.3**, both parts, and the text after its proof | `two_tokens_real`, `two_tokens_discrete`; `gap_isLeast`, `gap_bound`, `two_tokens_sharp`, `two_tokens_excluded`, `two_tokens_five`; the calculation in the angle `θ` `two_tokens` | `TwoTokens.lean`, `PhaseTest.lean` |
| **Proposition 9.4** | `energy_phase`, `energy_phase_close` | `PhaseTest.lean` |
| **Proposition 9.5** | `first_mode_one_signed`, `share_le_of_nonneg`, `share_eq_two_thirds`, `share_eq_half` | `PhaseTest.lean` |
| Tables 2 and 3 | not formalized | |
| Hypotheses 10.1, 10.6, 10.8, Remarks 10.2 to 10.5, 10.7, 10.9, 10.10 | not formalized | |

## Where the formal statement differs from the paper

- **The weight.** Statements about functions on `Mp₂(ℝ)` or about the slash action have the weight
  `k = m/2` with an integer `m`. These are all weights for which they make sense, and the paper has
  the slash action and `D_k` for these weights. The statements about integrals and Gamma functions
  are for every real `k`; in Theorem 5.9 this covers the formulas for `k > 1`.
- **The principal series** is the induced model that the paper uses in Sections 3 and 4:
  `v(ñ(x)ã(y)g) = y^s v(g)` and `v(k̃(π)g) = e^{iπk} v(g)`, with the right translations. `K`-finite
  vectors are treated algebraically, as finite sums of vectors of a `K̃`-type; there is no topology
  on this space. The Hilbert space for `Re s = 1/2` is that of equation (1).
- **Equation (1).** `j̃(γ̃,x)` at a real point `x` is the boundary value of the square root. It
  exists for `cx + d ≠ 0`, and the formulas hold at these points, that is, outside at most one
  point. The passage to the induced model is `f(x) = v(w̃ñ(x))`. It turns the right translation by
  `h = (a,b;c,d)` into (1) for an element over `(d,b;c,a)` (`line_eq_induced`). The continuity of
  `g ↦ π(g)f` in `L²` is not proved. The representation `lineRep` on `L²(ℝ)` uses the left action by
  inverses. It is the left action of the paper composed with the automorphism `Mp.flip`, which
  changes neither the unitarity nor whether the representation descends.
- **`𝒥_0` and `𝒥_n`** are integrals for `Re s > 1/2`. The value on the unitary axis is that of the
  continuation: `cStd` is the closed form of the `c`-function, meromorphic on the plane, and
  `whitVec` is the unique entire continuation of `𝒥_n v_{s,k}` for `n ≠ 0`. In Lean a divergent
  integral is `0`, and `1/Γ` is `0` at the poles of `Γ`, which is its value as an entire function.
- **Whittaker's function** is not in Mathlib. It is defined here through Tricomi's function `U`, for
  all complex `κ` and `μ`. The library proves the classical integral, Whittaker's differential
  equation, the asymptotics `W_{κ,μ}(t) = e^{-t/2} t^κ (1 + o(1))` and that it is entire in `μ`.
- **Theorem 4.2.** The paper finds the radial function from the differential equation and then
  computes the constant (N-C). Here the integral is computed directly, which gives both at once. The
  step from the differential equation is proved as well, with "moderate growth" as `O(y^N)` for
  `y → ∞`: the functions of a given `K̃`-type for `ψ_n` with the Casimir eigenvalue `s(1-s)` and
  moderate growth form a line, and `𝒥_n v_{s,k}` spans it where (N-C) is not zero. The end of the
  proof cites the uniqueness of Whittaker functionals on the whole representation, which is a
  stronger statement; it is not proved.
- **Proposition 3.2** is for `Re s > 1/2` and every bounded measurable `F`, in particular for `F`
  continuous on `ℝ ∪ {∞}`; for the kernel it holds for every `s`. That the image is in `C^∞(ℍ)` is
  proved under the same conditions.
- **Theorem 4.6** assumes that the Fourier series converges on the half-plane above `τ` and
  converges absolutely at `τ`. It holds in particular for cusp forms.
- **Theorem 4.10.** "A suitable choice of sign": for every continuous branch of `(γz-γτ)^{-1/2}`
  along the contour one of the two signs gives the identity on the whole contour.
- **Theorem 5.6.** The measure `dξ/2π` is proved to be the Plancherel measure in two forms, for the
  norm and for the inversion formula, for functions for which the coefficients are given by
  absolutely convergent integrals. The unitary map on the whole Hilbert space is `Mk`.
- **Proposition 6.2.** The domain of `P` is `{f : ξ (𝓜_k f)(ξ) ∈ L²}`. On the functions
  `y^{-(k-1)/2} g(log y)` with a Schwartz function `g` it is the differential operator, and the
  operator with this smaller domain is essentially self-adjoint.
- **Theorem 5.9 and Proposition 6.10.** The proof that different symbols are not proportional
  compares the functions `(cosh(u/2))^{-k}` and does not use Stirling's formula. `Δ_{3/2}` is
  defined as a quotient, so (13) is a cancellation; the content is the closed form of `Δ_{3/2}` and
  its value at `0`.
- **Definition 4.5.** `eichler` is the integral for every `f`; in Lean a divergent integral is `0`.
  The convergence is proved for the functions in Theorem 4.6 and, for `1 < k < 2`, for `D_k`
  (`eichler_eq`, `eichler_synth`), not for the general decay `O(t^{-a})`, where the paper has the
  elementary argument.
- **Definition 6.7** is stated as a theorem: for `ξ ≠ 0` the functions
  `C₊ y^{1/2+iξ} + C₋ y^{1/2-iξ}` are all solutions of the radial equation with `n = 0`.
- **The spectrum of `L_k`** (Section 5.3) is stated for the operator `P² + (k-1)²/4` with the domain
  that it has as a function of `P`: `(L_k - z)f = h` has exactly one solution for every `h` exactly
  when `z` is not in `[(k-1)²/4, ∞)`.
- **Theorem 6.11** is the conjunction of its eight items at `k = 3/2`. The tuple `𝔗_{3/2,ξ}` is not
  defined as an object.
- **Theorem 7.3(2).** That the kernel is `D_{3/2}` is proved by an explicit map. The boundary value
  `v(g) = lim τ^{3/2} (g·F)(τ)`, `|τ| → ∞`, is a linear bijection of the `K̃`-finite vectors of
  `D_{3/2}` onto the `K̃`-finite part of the kernel, and it commutes with the group. The paper
  argues with the classification of lowest-weight modules.
- **Theorem 7.3(3)** is proved for every `F` in `D_{3/2}`. The formula for the norm holds for every
  `k > 1`, and that for the Eichler operator for `1 < k < 2`.
- **Theorem 7.4.** A representation is a homomorphism into the linear maps of a vector space, and
  "descends" means that it factors through `SL₂(ℝ)`. This is decided for `π_{s,k}` on the space
  above, for (1) on `L²(ℝ)`, and for `D_k`, `k > 1`: they descend exactly for integers `k`.
- **Corollary 7.5.** The sentence that the three features are "one obstruction" is an
  interpretation. Proved are the facts in its proof: the kernel element is `k̃(2π)`, a
  representation descends exactly when this element acts trivially, and the `K`-type `3/2` does not
  occur in a representation of `SL₂(ℝ)`.
- **Section 8.** Schur's lemma is for a bounded operator that commutes with an irreducible unitary
  representation on a Hilbert space. That the three models are equivalent representations is
  assumed there, as in the paper. The two questions on flattening are for a short exact sequence of
  modules over any commutative ring, with Mathlib's group cohomology.
- **Proposition 9.1** is for sequences on `ℤ` with the Fourier coefficient `c ≠ 0` at `ω` and `c̄`
  at `-ω`. In **Proposition 9.2** the profile is a positive function on all of `ℕ`. Its last
  sentence, on the edge of the NAK triangle, is an interpretation.
- **Propositions 9.3 to 9.5** are for functions on `ℕ` of which only the values at `0, …, T-1` count.
  The Fourier coefficient at `ω` is `C - iS` with `C = ∑ u(n) cos ωn` and `S = ∑ u(n) sin ωn`. In
  Proposition 9.3 the phase difference is Mathlib's `angle` in `ℂ`, and `abs_angle_sub_isLeast` says that its
  distance to `π/2` counts the phases up to sign and up to `π`. In
  Proposition 9.4 the first statement is squared and has no denominators, and in Proposition 9.5 the first
  mode is a unit vector `u` with the largest `‖A u‖`.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that. All
other formulas and numbered statements that were formalized were correct.

1. **Definition 3.1 and Proposition 3.2 need `Re s > 1/2`.** The paper stated them for all
   parameters `(s,k)` and all `F ∈ C^∞(∂ℍ)`, and puts the family on the unitary axis `Re s = 1/2`.
   For `Re s ≤ 1/2` and `F = 1` the integral does not converge (`not_integrable_poissonKernel`).
   For the kernel itself the equation holds for every `s`. The paper now has the condition
   `Re s > 1/2` in both places, with the reason for the convergence, and says in the proof that the
   equation for the kernel holds for every `s ∈ ℂ`. The definition of `𝒥_0` in Section 3 had the same
   gap; it now has `Re s > 1/2`, and continuation elsewhere.
2. **Definition 4.5 needs a condition at `i∞`.** It was stated for every function of moderate
   growth. For such a function the integral need not converge: for `f = 1` it diverges for every `k`
   (`not_integrableOn_one`), and for `k ≤ 1` it diverges for `f = e^{2πinz}`
   (`not_integrableOn_mode`). The paper now assumes `k > 1` and `f(τ+it) = O(t^{-a})` for `t → ∞`
   with some `a > k-1`. This covers cusp forms and, for `1 < k < 2`, the functions in `D_k`, to
   which Theorem 7.3(3) applies the operator.
3. **The left action by inverses has the opposite `K`-types.** Section 2.3 said that replacing `γ̃`
   by `γ̃^{-1}` gives the left action, and that the `K`-types of `π_{s,k}` are `k + 2ℤ`. In (1) the
   types `k + 2ℤ` belong to the right action (`line_kUp`); the left action by inverses has the types
   `-k + 2ℤ`. For the slash action in Theorem 5.9 the lowest-weight vector `(z+i)^{-k}` then has the
   type `-k` (`slash_inv_kUp_lowV`), and for `k ∈ ½ + ℤ` the number `-k` is not in `k + 2ℤ`
   (`neg_type_not_mem`). The paper now turns (1) and the slash action into left actions by the
   anti-automorphism over `(a,b;c,d) ↦ (d,b;c,a)`, which fixes `N` and `K̃`. In Lean it is
   `g ↦ (Mp.flip g)⁻¹`, where `Mp.flip` is `g ↦ diag(1,-1) g diag(1,-1)`. It gives the right
   translations of Section 3 (`line_eq_induced`) and the action `lrep` on `D_{3/2}`, with which the
   identification in Theorem 7.3(2) is proved (`kernel_eq_lowest_weight`).
4. **The constant (N-C) can be zero.** The proof of Theorem 4.2 said that for each `n ≠ 0` the
   Jacquet integral of `v_{s,k}` spans the model for `ψ_n`. At `s = k/2` and `n < 0` it is the zero
   function (`jacquetConst_reducible`); the constant vanishes exactly at the poles of
   `Γ(s + sgn(n)k/2)` (`jacquetConst_eq_zero_iff`). On the unitary axis it is not zero for
   half-integers `k` (`jacquetConst_unitary_ne_zero`). This agrees with Remark 4.4: `D_k` has only
   positive modes. The paper now says where the integral is zero, and claims the span where it is
   not.
5. **Definition 6.7 left out `ξ = 0`.** There the two functions `y^{1/2±iξ}` coincide, and
   `y^{1/2} log y` is a second solution (`zero_mode_log`). The paper now has `ξ ≠ 0` in
   Definition 6.7 and in Theorem 6.11(7), and `s ≠ ½` for the constant term at the end of the proof
   of Theorem 4.2, and it names the second solution at `ξ = 0`.
6. **Theorem 7.3(3) used a theorem without naming it.** "Write `F ∈ D_{3/2}` as
   `∫_0^∞ φ(n) e^{2πinz} dn`" is the theorem of Paley and Wiener for the half-plane
   (`paley_wiener`), with the condition `∫_0^∞ |φ(n)|² n^{1-k} dn < ∞` that describes the
   functions `φ`. The paper now names the theorem and gives a short proof along the lines of the one
   here. The condition is part of its formula for the norm, where
   `(2i)^{-1/2} σ(3/2,n) = ½ n^{-1/2}`. After Theorem 4.6 the paper now says why the operator is
   defined on these functions `F` for `1 < k < 2` and multiplies `φ(n)` by `σ(k,n)`
   (`eichler_synth`).
7. **One digit in the table of Remark 3.8.** `|c(1/2 + iξ, 3/2)|` at `ξ = 0.25` is smaller than
   `3.701555` (`norm_cStd_values`), so to five decimals it is `3.70155`. The table had `3.70156`,
   which one gets from the rounded values `3.23651` and `1.79625` of the same row. It now has
   `3.70155`. The other three values of `|c|` were right.
8. **Proposition 9.2 had a hypothesis that is not a condition.** It assumed
   `log p(d) = α - λd + o(1)` "with high fit quality". The paper now assumes the first formula for
   `d → ∞` and states the conclusion as the limit `p(d+m)/p(d) → e^{-λm}`, which is
   `alibi_character`. It adds that for a finite sequence length the conclusion is approximate.

The next points were noticed by readers of the paper after this first correction. The paper was then
corrected a second time, on the same day, and these points too describe the text before that.

9. **Theorem 4.2, the statement.** It said for every `s` that the nonzero `N`-spectrum contains both
   signs of `n`, and that the constant `C_{n,s,k}` depends only on normalization. By point 4 the
   constant is zero for one sign at some `s` (`jacquetConst_eq_zero_iff`, `jacquetConst_reducible`).
   The statement now makes this exception and refers to (N-C).
10. **Theorem 1.2 and the opening of Theorem 7.4** put all three symbols at `s = 1/2 + iξ`. Only the
    `K`-symbol belongs there. The `N`- and `A`-symbols belong to `D_{3/2}` at `s = 3/4`, as the end of
    Theorem 7.4 says and as `unified` proves. Theorem 1.2 now says so, and Theorem 7.4 opens with "for
    real `ξ`".
11. **Corollary 5.7** spoke of a shift by `±1/4` from `1/2 + iξ`. The two arguments `3/4 ± iξ`
    (`symb_three_halves'`) are both shifted by `+1/4` from `1/2 ± iξ`. The paper now says this.
12. **Section 2.1 and Theorem 5.9, the weight.** The slash action of `Mp₂(ℝ)` was stated for real `k`.
    The power `j̃^{-2k}` of the chosen root gives an action for `k ∈ ½ℤ` (`slash`, `slash_mul`). Both
    places now have `k ∈ ½ℤ`. The last statement of Theorem 5.9 is about the symbols only, and it is
    now said for every real `k > 0` other than `3/2` (`symb_not_proportional`).
13. **Remark 4.8** called the factor `(2πn)^{-1/2}` the half-density `V_k = y^{1/4}`. The factor is the
    integral of `e^{-2πny}` against the Petersson measure `y^{-1/2} dy`, divided by `Γ(1/2)`
    (`integral_mode`). With respect to `dy/y` this measure has the density `y^{1/2} = V_k²`. The paper
    now says this. The proof of Theorem 5.6 said that the factor `(yy')^{1/2}` restores the half-density
    `V_k`; it now speaks of the degree of the kernel.
14. **Wording.** Remark 4.11 referred to (7) for the integral (6). Two equations in the proof of
    Theorem 4.2 had the numbers (1) and (2) of other equations; they are now (i) and (ii). The proof of
    Proposition 6.10 called the function `Δ_{3/2}` a scalar cocycle; it is now a scalar factor.
    Section 8.3 said that the scalar of the triangle becomes an `H²`-class, but this scalar carries no
    information (`triangle_normalize`), and the class is that of `ω`. After Definition 4.5 the
    coefficient module `D` was not explained, and Remark 4.9 cited a paper on period functions for
    regularized inner products. Both places are corrected; they are not formalized.

The next point describes the text before 26 December 2026.

15. **Proposition 9.3(ii), the proof.** It did not say that the largest product is not zero. The phase difference is
    defined only then. The proof now says so (`two_tokens_discrete`). The text after the proof is new: `π/10` cannot be
    made smaller (`two_tokens_five`), and the condition that `T` does not divide `6d` is needed (`two_tokens_excluded`).

## Not formalized

- Structural Commitment 1.1: a choice of the framework.
- Hypotheses 10.1, 10.6 and 10.8, and the measurements in Section 9: empirical statements.
- Remarks 5.8, 6.8, 7.2, 7.6, 10.2 to 10.5, 10.7, 10.9 and 10.10: comments, or pointers to other
  papers. Table 1 lists the spaces and kernels that the statements use.
- Remark 4.9: Eichler cohomology for half-integral weight, which is cited.
- Remark 3.8, the real and imaginary parts of `c`. The decimals agree with the closed form.
- The irreducibility of the lowest-weight module, which the proof of Theorem 7.3(2) cites. The proof
  here does not use it.
- The uniqueness of Whittaker functionals on the whole representation (end of the proof of
  Theorem 4.2), and the statement that `|c|^{-2}` is the density in the Plancherel formula of the
  group (text after Theorem 3.4). Both are cited.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
