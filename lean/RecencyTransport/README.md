# Identity-protected recency transport in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Identity-Protected Recency
Transport* ([`identity-protected-recency/shadow-recency.tex`](https://github.com/johnzfitch/identity-protected-recency)).

The library treats the operator `-∂² + α²` on `L²(0, L; E)`, for a finite-dimensional complex space `E`,
as an unbounded operator of a Hilbert space with a boundary condition `Γ₁ u = B Γ₀ u`. It proves that
the extensions are self-adjoint, Krein's formula for their resolvents, the spectrum and the functional
calculus of the Robin extensions, the criterion for an extension to preserve a grading of `E`, and
Theorem 5.1 on the limit of the spectral measures. The modes and their completeness are taken from the
library [`RecencyOperator`](../RecencyOperator/README.md), the Albert algebra and the channels of
`𝔣₄ ⊗ V` from [`WeightFourDatum`](../WeightFourDatum/README.md), and the Fourier transform of
`(2 cosh(u/2))^{-k}` from [`EichlerKernel`](../EichlerKernel/README.md).
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

The numbers are those of the PDF. Lemmas, propositions, theorems and corollaries share one counter there.
Definitions and remarks have counters of their own, so that Definition 3.1, Lemma 3.1 and Remark 3.1 are
three different items.

| Paper | Lean | File |
|---|---|---|
| Remark 2.1, two gauges | `roelcke_bridge` | `Liouville.lean` |
| Definition 3.1, the Liouville unitary `U_k` | `Uk`, `liouU`, `liouU_ae`, `liouU_symm_ae` | `Liouville.lean` |
| **Lemma 3.1**, `U_k` is unitary, `U_k 𝓛_k U_k⁻¹ = -d²/dt² + α²`, and the invariant mode | `liouU`, `petDom_iff`, `liouville_operator`, `liouville_neumann`, `invariant_mode` | `Liouville.lean` |
| **Lemma 3.2**, the boundary triplet | `H2.green`, `H2.traces_surjective` | `Sobolev.lean` |
| Section 3, the extensions `H_B` with `B = B*` and `H_D` are self-adjoint, and the spectrum consists of eigenvalues | `isSelfAdjoint_ext`, `spec_ext`, `exists_resolvent_ext` | `Extension.lean` |
| The resolvents of `H_B`, `B = B*`, are compact (in the paper only for `H^id`) | `isCompact_resolvent_HB` | `Discrete.lean` |
| **Proposition 3.3**, the spectrum and the modes of `H_β`; `e^{αt}` lies in the domain if and only if `β = α` | `spec_robin`, `mode_formula`, `modes_robin`, `eigenspace_robin`, `protected_iff`, `robin_values` | `Robin.lean` |
| **Lemma 3.4**, `γ(z)` and `M(z)` | `gammaFun_eq`, `weylM_eq`, `bv_gamma`, `weyl_at_sq` | `Krein.lean` |
| **Lemma 3.4**, Krein's formula | `krein` | `Krein.lean` |
| **Lemma 3.4**, the criterion `det(B - M(z)) = 0`, the determinant for `B_β`, the poles of `M` | `eigenvalue_iff_det`, `det_robin`, `det_robin'`, `spec_dirichlet`, `weyl_pole` | `Krein.lean` |
| **Theorem 3.5**, `H^id` is self-adjoint with compact resolvent, and `H^id = ∑ λ_n P_n` | `Hid_spec`, `isCompact_resolvent`, `spectral_robin`, `specProj_spec` | `Calculus.lean` |
| **Theorem 3.5**, `F(H^id) g = ∑ F(λ_n) φ_n c_n(g)` | `hasSum_fc`, `fc_eigenvector`, `fc_unique`, `fc_hom`, `fc_resolvent` | `Calculus.lean` |
| **Theorem 3.5**, `Sh_r = 1_{[0, Λ_r)}(H^id)` and the vector at the recent end | `shadow_eq`, `shadow_cusp` | `Calculus.lean` |
| Remark 3.1, the Petersson gauge | `coeff_liouU` | `Liouville.lean` |
| Remark 3.2, what is attenuated and what is not | `flow_spec`, `range_specProj_zero` | `Calculus.lean` |
| **Proposition 4.1**, `H_B` preserves the grading if and only if `B` does | `commutes_iff`, `grading_iff`, `commutes_iff_resolvent` | `Grading.lean` |
| **Proposition 4.1**, the leakage commutator `[B, I ⊗ Q]` and its place in the resolvent | `leakage`, `leakage_commutator`, `inverse_comm_iff` | `Grading.lean` |
| **Proposition 4.1**, `H^id` and `Sh_r` preserve the grading; almost every other extension does not | `protected_commutes`, `protected_invariant`, `almost_all_leak` | `Grading.lean` |
| **Proposition 4.1**, `J = ⨁ J_g`, `27 = 6 + 7 · 3`, and the proposition for this grading | `grading`, `finrank_J`, `albert_grading_iff`, `albert_protected`, `albert_almost_all_leak` | `AlbertGrading.lean`, `Selection.lean` |
| **Corollary 4.2**, the selection rule | `J_mul`, `selection_rule`, `selection_transport` | `AlbertGrading.lean`, `Selection.lean` |
| Remark 4.1, `26 = ⨁ J_g°`, the cubic form is `F₄`-invariant, and the grading is not | `carrier_grading`, `finrank_Jo`, `cub_F4`, `grading_not_invariant` | `Bridge.lean` |
| **Corollary 4.3**, the channels, and `im 𝒪` is invariant | `channels_iff`, `channels_protected`, `image_invariant` | `Channels.lean` |
| **Corollary 4.3**, a self-adjoint `B` commutes with `F₄` if and only if `B = ∑ B_R ⊗ Π_R` with `B_R = B_R*` | `invariant_boundary`, `invariant_preserves`, `commutant_complex` | `Channels.lean` |
| Section 5, the density `L/π` of the numbers `ξ_n = nπ/L` | `tower_density` | `Discrete.lean` |
| Section 5, `‖w_k‖² = ∫ y^k e^{-2y} dy/y = 2^{-k} Γ(k)` | `norm_wvec_sq`, `integral_wk_sq`, `wk_log` | `LimitSymbol.lean` |
| **Theorem 5.1**, the limit symbol | `limit_symbol`, `limit_symbol_seq`, `fourier_wk` | `LimitSymbol.lean` |
| Section 5, the share of the protected mode tends to zero | `protected_share` | `Cosine.lean` |
| Section 5, both ends have to recede: with a fixed left end the limit is different | `both_ends`, `left_end_fixed` | `LimitSymbol.lean` |
| Section 5, the table | not formalized | |
| Remark 5.1, the density decays exponentially | `density_decay` | `LimitSymbol.lean` |
| Remark 5.2, the recurrence of the gamma quotient, and the numerator at `s = 1/2 + iξ` | `cq_shift`, `gamma_shift`, `cq_critical` | `GammaQuotient.lean` |
| Appendix B, the normalization | `normalization` | `Liouville.lean` |

## Where the formal statement differs from the paper

- **Domains.** `H²(a, b; E)` consists of the functions `u` that have a derivative `u'` on `[a, b]`,
  one-sided at the ends, where `u'` is absolutely continuous and `u''` is square integrable. The
  operators are unbounded operators of the space `L²(a, b; E)` of classes of functions. The spectrum is
  the set of the `z` for which `A - z` has no bounded inverse.
- **Inner products.** The inner product of Mathlib is linear in the second argument, and that of the
  paper is linear in the first. So the paper's `⟨F(H) w, w⟩` is `inner ℂ w (F(H) w)` in Lean.
- **The fibre.** Lemma 3.2, Proposition 3.3 and Lemma 3.4 are stated in the paper for `E = ℂ`. Here `E`
  is any finite-dimensional complex space, and `B` is a linear map of `ℂ² ⊗ E`. Proposition 4.1 needs
  Krein's formula in this generality.
- **Lemma 3.1.** For `𝓛_k` the maximal domain is used: `y^k f'` is absolutely continuous, and `𝓛_k f`
  is square integrable. `liouville_operator` is the equality of the operators for every boundary
  condition, and `liouville_neumann` is the case `f'(1) = f'(e^L) = 0`, which gives `H^id`.
- **Lemma 3.4.** `sh ρ t` is `sinh(ρt)/ρ`, and `t` for `ρ = 0`. With this function the formulas hold for
  all `z` outside the Dirichlet spectrum. For `z ≠ α²` they are the formulas of the paper (`gammaFun_eq`,
  `weylM_eq`), and for `z = α²` they have the values that the paper takes as limits (`weyl_at_sq`). In
  Krein's formula `z` is a point where both resolvents exist. "Poles of `M`" means that all four entries
  of the matrix tend to infinity at `λ_n`, `n ≥ 1` (`weyl_pole`).
- **Theorem 3.5.** `F(H)` is defined by the sum over the modes, for every `F` that is bounded on the
  spectrum. That this is the functional calculus of the operator is a theorem: it is the only bounded
  operator with `F(H) u = F(λ) u` for all eigenvectors `u` (`fc_unique`), `F ↦ F(H)` is a homomorphism of
  `*`-algebras, and `F(x) = 1/(x - z)` gives the resolvent. The formula for `Sh_r` is for `r ≥ 1`, since
  there is no `λ_{-1}`. The vector at the recent end is the value at `t = L` of the continuous representative of
  `Sh_r g`.
- **Proposition 4.1.** "`H_B` commutes with `𝒬`" means that `𝒬` maps the domain of `H_B` into itself and
  that `H_B 𝒬 u = 𝒬 H_B u` there. This is equivalent to the commutation of the resolvents
  (`commutes_iff_resolvent`). The criterion holds for every operator `Q` of the fibre, and for `B` that
  are not self-adjoint. For "almost every" one of the `Q_g` must not be a multiple of the identity,
  which is true for the grading of the Albert algebra. "Almost every" refers to a Haar measure on the
  real vector space of the self-adjoint `B`.
- **Corollaries 4.2 and 4.3.** The Albert algebra and `𝔣₄ ⊗ V` are real spaces. The fibre is their
  complexification, as Section 2 of the paper says, and the product and the cubic form are extended to it (`cmul_spec`, `ccub_spec`). The
  polarization `d` has the factor `1/6`, so that `d(x, x, x) = N(x)`.
- **Remark 4.1.** The carrier is the real space `V` of the traceless elements of the Albert algebra, and
  `F₄` is the group of the automorphisms of that algebra. "Not an `F₄`-charge decomposition" means that no
  `J_g°` is mapped into itself by all of `F₄`.
- **Theorem 5.1.** `α` is an arbitrary real number and not only `(k - 1)/2`. The limit is stated with
  `ε` and `R`: the difference is less than `ε` when `L₁, L₂ ≥ R`. `protected_share` holds for all `f` in
  `L²(ℝ)`.
- **Section 5, a fixed left end.** `left_end_fixed` compares the total masses, that is, the limits for
  `F = 1`: with the left end at `-L₁` the limit is `∫ w_k²` over `(-L₁, ∞)`, which is less than
  `2^{-k} Γ(k)`. That the limit measure is the spectral measure of a problem on the half-line is not
  proved.
- **Remark 5.2.** The recurrence is for the `s` for which `s + 1/4`, `s - 1/4` and `2s` are not poles of
  `Γ`.

Some proofs differ from the paper.

- The paper cites Krein's formula. Here it is proved: `γ(z̄)* f = Γ₁ (H_D - z)⁻¹ f` follows from Green's
  identity, and then the right side of the formula satisfies the boundary condition of `H_B`.
- The paper proves Theorem 5.1 by comparing the resolvent on `(-L₁, L₂)` with the resolvent on the line.
  Here the identity `u_n(t + s) + u_n(t - s) = 2 cos(s ξ_n) u_n(t)` for the modes with `n ≥ 1` gives
  `∑ cos(s ξ_n) |c_n|² → ∫ w_k(t) w_k(t + s) dt`. The right side is the Fourier transform of the limit
  measure, and Lévy's theorem gives the weak convergence.
- In Corollary 4.3 the paper uses Schur's lemma. Here the real endomorphisms that commute with `F₄` are
  known from `WeightFourDatum`, and this is extended to complex endomorphisms and to the four blocks of
  `B`.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that. All the
formalized statements were correct. In two places the printed formulas were `0/0` at a point that the text
included; the limits are the right values. One sentence had a condition that is not needed.

- **Appendix B at `k = 1`.** The paper says that the results of Section 3 hold for every real `k`. For
  `k = 1`, that is `α = 0`, the formula `C_0^{-2} = (e^{2αL} - 1)/(2α)` is `0/0`. The value is `L`
  (`normalization`). The paper now gives this value.
- **Lemma 3.4 at `z = α²`.** This point is not in the Dirichlet spectrum, but there `ρ(z) = 0`, and the
  quotients in the formulas for `γ(z)` and `M(z)` are `0/0`. `weyl_at_sq` gives the values: `γ(z) h` is
  the linear function with the end values `h`, and `M(z) = L⁻¹ ((-1, 1), (1, -1))`. With these values
  Krein's formula, the criterion and `det(B_β - M(z)) = λ_0 - z` (`det_robin'`) hold at `z = α²` too. For
  `β = 0` this point is the eigenvalue `λ_0`. The lemma now says that limits are taken at `z = α²`, and
  its proof says that `γ(z) h` is linear in `t` there and gives `M(z)`.
- **Section 5, the sentence after Theorem 5.1.** It said that the share of the protected mode tends to
  zero for `α ≠ 0`. This is true for `α = 0` as well (`protected_share`). The paper now says it without the
  condition and gives the reason: the limit measure of Theorem 5.1 has no mass at `λ_0 = 0`. The Lean
  proof is direct and holds for all `f` in `L²(ℝ)`.

## Not formalized

- Remark 4.1: the statements about the weight-three primary and the exceptional field of the companion
  paper.
- The paragraph after Corollary 4.3, on the products `A_(0) X`. It cites Theorem 7.3 of the companion
  paper, which is proved in [`WeightFourDatum`](../WeightFourDatum/README.md) (`weight_four_vanishing`,
  `datum_vanishing`).
- Section 5: that for a fixed left end the limit is the spectral measure of a problem on the half-line.
- The table in Section 5, which the paper states as an analogy. In Remark 5.1, the comparison with the
  Plancherel density, and the interpretation, which the paper calls an analogy and does not use.
- Remark 5.2: the comparison with the Harish-Chandra `c`-function and the remarks on continued fractions,
  for which the paper claims no theorem.
- The numbers in the introduction (the overlaps 0.935 and 0.692), and Section 6.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
