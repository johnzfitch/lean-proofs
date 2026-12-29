# Two Apparatuses in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Two Apparatuses*
([`two-apparatuses/two-apparatuses.tex`](https://github.com/johnzfitch/two-apparatuses)).

The library proves the Bridge Theorem of Section 2, the theorem on the weights of the oscillator
representation in Section 3, and the lemmas and theorems of Section 6 on the Lambert divisor sum,
the Weyl-Hankel transform and the Mordell integral. Ramanujan's Entry 2.1.1 (Theorem 6.7), which the
paper cites, is proved only with smoothed terms.

The library constructs the oscillator representation of the metaplectic group on `L²(ℝ)` and proves
the Stone-von Neumann theorem. The metaplectic group is that of the library
[`ThreeModels`](../ThreeModels/README.md); cusp forms, Eichler integrals and the slash action are
those of [`ContextShadow`](../ContextShadow/README.md). `CORRESPONDENCE.md` prints the Lean
statements next to the paper's statements.

## Statements

The numbers are those of the PDF.

| Paper | Lean | File |
|---|---|---|
| Definition 2.1, the spectrum of `L_k` on a window with Neumann conditions, and on the half-line | `ContextShadow.recency_operator`, `ContextShadow.recency_spectrum`; `ThreeModels.recency_spectrum` | in those libraries |
| Definition 2.1, the top eigenfunction of `T_PT` is positive and simple | `EichlerKernel.psiFun_zero_sign`, `EichlerKernel.sigma_strictAnti` | in [`EichlerKernel`](../EichlerKernel/README.md) |
| Definition 2.1, the overlap `0.935` and the length `8.5` | not formalized | |
| Definition 2.2, the Iwasawa decomposition | `ThreeModels.Mp.iwasawa`, `ThreeModels.Mp.iwasawa_unique` | in `ThreeModels` |
| Remarks 2.3 and 2.4 | not formalized | |
| **Theorem 2.5** (Bridge Theorem) (i) | `bridge_laplacian` | `Axes.lean` |
| **Theorem 2.5** (ii) | `bridge_shadow`, `bridge_normalization` | `Axes.lean` |
| Remark 2.6, the factorization of `D_κ`, the kernel of `ℓ`, the lowest eigenvalue | `unitaryLap_eq`, `integral_ell`, `integral_unitaryLap`, `ell_eq_zero_iff`, `unitaryLap_holomorphic`, `lowest_eigenvalue`, `integrable_cusp` | `Axes.lean` |
| Remark 2.6, automorphy of `y^{κ/2} g`, and square integrability for `κ < 1` | `unitary_law_iff`, `integrableOn_translate`, `square_integrable_modular` | `SquareIntegrable.lean` |
| Remark 2.6, the decomposition of `L²_κ(Γ\ℍ)` | not formalized | |
| Remark 3.1 | not formalized | |
| Theorem 3.2, the Heisenberg group | `Heis`, `heis_mul`, `heis_commutator`, `heis_center` | `Heisenberg.lean` |
| **Theorem 3.2**(i) (Stone-von Neumann) | `schr`, `schr_P`, `schr_Q`, `schr_Z`, `schr_irreducible`, `continuous_schr'`, `stone_von_neumann`, `stone_von_neumann_unique` | `Heisenberg.lean`, `ShaleWeil.lean`, `StoneVonNeumann.lean` |
| **Theorem 3.2**(ii) (Shale-Weil) | `weil`, `weil_schr`, `weilRep`, `weilRep_schr`, `continuous_weilRep`, `intertwiner_unique`, `shale_weil_projective`, `shale_weil` | `Weil.lean`, `ShaleWeil.lean` |
| **Theorem 3.2**(iii) | `kTilde`, `orthonormal_hvec`, `hermiteBasis`, `weil_kUp_hvec`, `weil_two_pi`, `weilRep_neg_kUp` | `KTypes.lean`, `Gaussians.lean` |
| The proof of (iii): the brackets in `𝔰𝔩₂(ℝ)` and the one-parameter groups | `sl_brackets`, `exp_basis` | `Differential.lean` |
| The proof of (iii): `dω`, its brackets, skew symmetry, the oscillator | `hasDerivAt_weil_H`, `hasDerivAt_weil_E`, `hasDerivAt_weil_F`, `oscillator_brackets`, `oscillator_skew`, `dJ_herm` | `Differential.lean`, `Hermite.lean` |
| **Theorem 3.2**(iv) | `isotypic_eq`, `weight_set`, `isHilbertSum_isotypic` | `KTypes.lean` |
| **Theorem 3.2**(v) | `parity_hvec`, `weil_parity`, `evenWeights_eq`, `oddWeights_eq`, `lowest_weights` | `KTypes.lean` |
| **Corollary 3.3**, the map `ξ_k` from weight `k` to weight `2-k` | `shadow_operator`, `shadow_operator_three_halves` | `Shadow.lean` |
| **Corollary 3.3**, the pair `(3/2, 1/2)` | `shadow_pair` | `KTypes.lean` |
| Remark 3.4 | see Theorem 3.2(v) and Corollary 3.3 | |
| Section 4.1, `ω(N)`, `ω(A)` and `ω(K)` at the angle `π/2` | `weil_nUp`, `weil_aUp`, `weil_kUp_fourier` | `Schempp.lean` |
| Remark 4.1 and Proposition A.1(i), first equation, `e^{-md} = y^m` at `y = e^{-d}` | `alibi_mellin` | `Schempp.lean` |
| Remark 4.2, `e^{iωz}` is an inner function | `rope_inner` | `Schempp.lean` |
| Remark 4.2, the Beurling-Lax factorization | not formalized | |
| Hypothesis 5.1, Remarks 5.2 to 5.5 | not formalized | |
| **Lemma 6.1** | `lambertSum_eq` | `Lambert.lean` |
| Remark 6.2, with Jacobi's formula for `r₂(N)` | `sin_quarter`, `lambertSum_quarter`; `r₂_eq_divisorSum`, `lambertSum_circle` | `Lambert.lean`, `TwoSquares.lean` |
| Definition 6.3, and the equivalence of its two forms | `IsMellinSchwartz`, `weylHankel`, `weylHankel_eq_mellinBarnes` | `TestFunctions.lean`, `Bessel.lean`, `MellinBarnes.lean` |
| **Proposition 6.4** | `weylHankel_involution`, `W_mul_W` | `WeylHankel.lean`, `Bessel.lean` |
| Remark 6.5 | `weylHankel_cutoff` | `Bessel.lean` |
| **Theorem 6.6** | `voronoi`, `voronoi_exp` | `Voronoi.lean` |
| **Theorem 6.6**, the residue term | `sinZeta_one`, `sinZeta_zero'`, `voronoi_residues` | `Residues.lean` |
| The proof of Theorem 6.6, the functional equations of `P_θ` and `ζ P_θ` | `sinZeta_functional` | `Residues.lean` |
| Theorem 6.7 (Ramanujan, Entry 2.1.1), at a point `x` only with smoothed terms | `entry_mean`, `sharp_cutoff_at_integer` | `Entry.lean` |
| The text after Theorem 6.7, the integrated form of the entry, with absolute convergence | `entry_distribution` | `Entry.lean` |
| Theorem 6.7, the convergence under hyperbolic summation | not formalized | |
| **Theorem 6.8** | `broken_lattice` | `Voronoi.lean` |
| **Lemma 6.9** | `weylHankel_exp` | `Bessel.lean` |
| **Lemma 6.10** | `radialization` | `Bridge.lean` |
| **Lemma 6.11** | `fourier_wall` | `Bridge.lean` |
| **Lemma 6.12** | `mordell_structure` | `Bridge.lean` |
| **Theorem 6.13** (i), (ii) | `kernel_bridge_mordell`, `kernel_bridge_weyl` | `Bridge.lean` |
| Remarks 6.14, 6.15, 6.17, 6.18, Hypothesis 6.16 | not formalized | |
| Definition 7.1, Hypotheses 7.2, 7.4, 7.6, Remarks 7.3, 7.5 | not formalized | |
| Hypothesis 8.1, Remark 8.2 | not formalized | |
| Proposition A.1, the rest of (i), and (ii) to (iv); Remark A.2 | not formalized | |

The other files contain the tools: `TestFunctions.lean` the approximation of Schwartz functions by
sums of exponentials, `VoronoiExp.lean` the transformation formula of the Lambert series,
`Gaussians.lean` the Gaussians `e^{-(ia/2) τ̄ t² + wt}` in `L²(ℝ)`.

## Where the formal statement differs from the paper

- **Theorem 2.5(ii).** `IsMock k ν Γ F g` contains the hypotheses on one pair `(F, g)`: `F` is
  holomorphic on `ℍ`, `g` is a modular form of weight `2-k` with the conjugate multiplier, and
  `F + g*` has the transformation law of weight `k`. That `g` is a cusp form, so that `g*` converges,
  is the separate hypothesis `IsCuspForm`. "The same class in `H¹(Γ, 𝒫)`" is written out: the difference of the two
  cocycles is `γ ↦ A|γ - A` with a holomorphic `A` of moderate growth. The proof goes back to a
  theorem of `ContextShadow`, which uses Green's formula on a fundamental domain for `SL(2,ℤ)`, in
  place of the limit of integrals over horocycles.
- **Remark 2.6** is about operators on `L²_κ(Γ\ℍ)`. Proved are the statements on the operators
  themselves: the identity `D_κ = (κ/2)(1-κ/2) + ℓ*ℓ` for functions of class `C²`; that `ℓ*` is the
  formal adjoint of `ℓ`, and the resulting identity for `⟨D_κ u, u⟩`, for functions with compact
  support in `ℍ`; and that `ℓu = 0` exactly for `u = y^{κ/2} g` with `g` holomorphic. The paper does
  not write out `ℓ*`; it is `ℓ*v = -2iy^{2-κ/2} ∂_τ(y^{κ/2-1} v)`. The function `u = y^{κ/2} g`
  satisfies the transformation law of weight `κ` in the unitary normalization exactly if `g`
  satisfies the law of weight `κ`. For `κ < 1` and a holomorphic modular form `g`, `|u|²` is proved
  to be integrable for `dxdy/y²` over a set that meets every orbit of `Γ`, a finite union of
  translates of the fundamental domain of `SL(2,ℤ)`. Not proved is the converse part of the
  description of `ℬ_κ`: that a square-integrable `u` of this kind comes from a `g` that is bounded
  at the cusps.
- **Theorem 3.2.** The files use `a = 2πh`. The Heisenberg group is `ℝ³` with the product
  `exp(A)exp(B) = exp(A + B + [A,B]/2)`. `Mp` consists of the pairs of a matrix in `SL₂(ℝ)` and a
  holomorphic square root of `cτ + d`; its topology is that of a subset of `M₂(ℝ) × ℂ`, by the
  matrix and the value of the root at `i`.
- **Theorem 3.2(i).** A representation is a homomorphism to the unitary group of a Hilbert space
  that is strongly continuous, and irreducible means that the space is not zero and has no other
  closed invariant subspaces than `0` and itself. The proof is von Neumann's, with the operator
  `∫ e^{-a|p|²/4} W(p) dp`; the paper cites the theorem.
- **Theorem 3.2(ii).** The projective representation is the statement `shale_weil_projective`: for
  every `γ` in `SL₂(ℝ)` there is a unitary operator that intertwines `ρ_h` and `ρ_h ∘ γ`, and it is
  unique up to a scalar of modulus one. The lift is the statement `shale_weil`: for every `h ≠ 0`
  there is exactly one homomorphism `ω` from `Mp` to the unitary group of `L²(ℝ)` with
  `ω(g) ρ_h(u) = ρ_h(g·u) ω(g)`; it is strongly continuous. The paper obtains `ω` from the Stone-von Neumann
  theorem and the Maslov cocycle. Here `ω` is given by a formula on Gaussians, which preserves their
  inner products, and so extends to `L²(ℝ)`. That it is a homomorphism is the cocycle relation of
  the square root of `cτ + d`. The Maslov index does not occur. Uniqueness follows from Schur's
  lemma and the fact that `Mp` is its own commutator subgroup.
- **Theorem 3.2(iii).** The paper finds the weights from the eigenvalues of `dω(J)` and
  exponentiates. Here the formula for `ω(k̃_θ) h_n` is computed directly from the inner products
  with Gaussians. The differential is treated separately: the three operators are the derivatives of
  `ω` along `exp(sH₀)`, `exp(sE)`, `exp(sF)` on the Gaussians, at every point `t`; the brackets hold
  on functions of class `C³`; the skew symmetry is proved on Schwartz functions. That the closures
  of the operators are skew-adjoint is not proved.
- **Theorem 3.2(iii) to (v) and Corollary 3.3** are for `h > 0`, as in the paper. For `h < 0` the
  sign change of the weights is `weilRep_neg_kUp`. The weights in a parity sector are the numbers
  `λ` for which there is a non-zero vector of weight `λ` in the even or odd functions.
- **Corollary 3.3**, first sentence. The paper refers to Bruinier and Funke for the map `ξ_k`. Here
  a harmonic Maass form is a smooth function on `ℍ` with the transformation law, `Δ_k F = 0`, and at
  most linear exponential growth at each cusp, and `M^!_{2-k}` consists of the holomorphic functions
  with the law of weight `2-k`, the conjugate multiplier, and the same condition of growth. That
  `ξ_k F` satisfies this condition is proved with Stokes' formula on discs of radius one and not
  with the Fourier expansion. That `ξ_k` is surjective is not stated in the paper and not proved.
- **Section 4.1.** `ω(K)` is compared with the Fourier transform for `h = 1`, where the paper's
  Fourier transform is the usual one. The dilation is by `a = e^s`, for the lift in the identity
  component of `A`.
- **Lemma 6.1** holds for every real `θ`, and is proved so.
- **Remark 6.2.** Jacobi's formula `r₂(N) = 4 Σ_{d|N} χ₄(d)` is cited in the paper and is not in
  Mathlib. It is proved here by induction on `N` in the ring of Gaussian integers.
- **Definition 6.3.** The integral with `J₀` is taken as the definition. The Mellin-Barnes integral
  converges absolutely and is equal to it for every Mellin-Schwartz function and every `σ` in
  `(0,1)`. The paper refers to the Mellin transform of `2πJ₀(4π√t)`, which converges
  absolutely only for `0 < Re s < 1/4`, conditionally up to `Re s < 3/4`, and not beyond; the proof here does not use it.
- **Proposition 6.4.** For a Mellin-Schwartz `Φ` the function `𝒲Φ` need not be Mellin-Schwartz by
  definition; it is proved to be continuous and `O((1+y)^{-2})`, so that `𝒲(𝒲Φ)` is an absolutely
  convergent integral.
- **Theorem 6.6.** Both double series are proved to converge absolutely. The paper shifts the
  contour of a Mellin integral. Here the identity is proved for `Φ(t) = e^{-λt}` by Poisson
  summation, and carried over to all Schwartz functions by approximation with sums of exponentials.
  That the residue term is the sum of the residues at the two poles with `Re s > -1` is
  `voronoi_residues`. The functional equations in the paper's proof are `sinZeta_functional`; the proof
  here does not use them.
- **Theorem 6.7.** Two statements are proved that are weaker than the theorem. `entry_distribution` is
  the entry after integration against a smooth function of `x` with compact support.
  `entry_mean` is the entry at a point `x > 0`, also at an integer, with each term of the double sum
  replaced by its mean `∫ ρ(t) E_{m,r}(x+t) dt` for a smooth even function `ρ` with integral `1` and
  small support. In both the double series converges absolutely. In the paper the terms are not
  smoothed, and the double sum converges only under hyperbolic summation.
- **Theorem 6.8.** The value of a distribution on a function is the sum of the double series.
- **Lemma 6.9** is for `y ≥ 0`, **Remark 6.5** for `y > 0`, **Lemma 6.10** for `y ≥ 0`.
- **Lemma 6.12.** The pairing `⟨f, g⟩` is `∫ f g`, without complex conjugation.
- **Theorem 6.13** is proved for complex `λ` with `Re λ > 0`. The table and the sentence on "the
  same Gaussian core" are commentary.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

All numbered statements that were formalized were right, with one exception:

1. **Proposition 6.4 said that `W(s) W(1-s) = 1` "for all `s`". This is false at the integers.**
   `W(s) = 2^{1-2s} π^{1-2s} Γ(s)/Γ(1-s)` tends to `0` at `s = 1` and has the value `0` there, since
   `1/Γ(0) = 0` (`tendsto_W_one`). So it has a pole at `s = 0`. At every integer one of the two factors has a zero and the
   other a pole. The identity holds for every `s` that is not an integer (`W_mul_W`), and as an
   identity of meromorphic functions. The proof in the paper cancelled `Γ(s)Γ(1-s)`, which is allowed
   only there. Theorem 6.6 was not affected. The paper now states the identity for every `s ∉ ℤ`, and
   the proof says why the integers are left out and that Definition 6.3 does not need them.

Two points in proofs:

2. **Corollary 3.3, the last sentence of the proof** said that no other pair `(k, 2-k)` has both
   components lowest in their parity sectors. The pair `(1/2, 3/2)` has this property too
   (`shadow_pair_unordered`). The corollary itself fixes the order, `k` in the odd sector and `2-k`
   in the even one, and was right (`shadow_pair`). The proof now names the order. So do the sentence in
   Section 10 that repeated the claim, and the sentence in the introduction on the requirement that
   selects `3/2`.
3. **Theorem 6.7, the sketch of the proof** took the sharp cutoff `Φ₀ = 1_{0<t≤1}` and said that
   `S_{θ,Φ₀}(x) = A_θ(x)`. At an integer `x` this is not so: `S_{θ,Φ₀}(x)` counts the terms with
   `mn = x` fully, and `A_θ(x)` counts them with weight `1/2`. For `θ = 1/4` and `x = 1` the values are
   `1` and `1/2` (`sharp_cutoff_at_integer`). With `Φ₀(1) = 1/2` the equation holds for every `x`. The
   statement of the theorem was not affected. The sketch now sets `Φ₀(1) = 1/2`.

## Not formalized

- Theorem 6.7, Entry 2.1.1 of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part IV, as it stands: the convergence of the double
  sum at a point `x` under hyperbolic summation, to the value of the left side. The paper cites the
  entry, gives a sketch of a proof, and refers for the convergence to Berndt and Zaharescu and to
  Berndt, Kim and Zaharescu. The two statements with smoothed terms are in `Entry.lean`.
- The spectral decomposition of `L²_κ(Γ\ℍ)` in Remark 2.6 into cuspidal, residual and Eisenstein
  parts: a theorem of Roelcke that the paper cites. Mathlib has no spectral theory for these spaces.
- The Perron integral for the sharp cutoff after Lemma 6.9. Its result, the kernel of Remark 6.5, is
  proved directly.
- Zwegers' transformation formulas in Section 6.6: cited in the paper.
- The Beurling-Lax factorization in Remark 4.2: a theorem that the paper cites.
- The two numbers `0.935` and `8.5` in Definition 2.1: numerical statements.
- Definition 7.1, Hypotheses 5.1, 6.16, 7.2, 7.4, 7.6 and 8.1: definitions and hypotheses about
  transformers.
- Proposition A.1 (ii) to (iv), the Mellin transform on a lattice for ALiBi, and the rest of (i): proved in the paper, checked by
  `alibi_mellin_checks.py`.
- Remarks A.2, 2.3, 2.4, 3.1, 5.2 to 5.5, 6.14, 6.15, 6.17, 6.18, 7.3, 7.5 and 8.2: comments,
  pointers to the literature and reports of numerical checks.
