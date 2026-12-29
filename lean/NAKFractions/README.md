# Continued Fractions of the NAK Trinity in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Polynomial-Coefficient
Continued Fractions of the NAK Trinity*
([`nak-continued-fractions/nak-continued-fractions.tex`](https://github.com/johnzfitch/nak-continued-fractions)).

All theorems, lemmas, propositions and corollaries of the paper are proved: Theorems 2.3, 3.2, 4.2 and
5.1, Proposition 3.4, Lemmas 2.1, 2.2, 3.1 and 4.1, and Corollary 3.3. The formulas in Definition 2.1 and
in Remarks 2.1, 2.2, 4.1, 4.2 and 5.1 are proved too. The results that the paper cites for these proofs
are proved here as well: the convergence of the fractions, the orthogonality of the Meixner–Pollaczek
polynomials, the determinacy of the moment problem on the A-axis, Gauss's summation theorem, Gauss's
continued fraction in `ℂ∖[1, ∞)` and at `z = 1`, Ramanujan's Entry 25, the Mellin transform and the
Stieltjes transform of the Whittaker functions, and their expansion for large `z`.
What is not proved is listed at the end.
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| Section 1, the symbols (A) and (K), the raw scalar (1) | `symbolT`, `cFun`, `craw` | `Symbols.lean` |
| Section 1, the symbol (N) | not formalized (no numbered statement uses it) | |
| Equation (2) | `craw_mul_cFun` | `Scalars.lean` |
| Section 1, the simple pole of `c(s, 3/2)` at `s = 1/2`; `c^raw` has no zero | `cFun_pole`, `craw_ne_zero` | `Scalars.lean` |
| **Lemma 2.1**, equations (3) and (4) | `symbolT_eq_beta`, `symbolT_eq_integral` | `Symbols.lean` |
| Remark 2.1, the dilation spectral measure | `nuA`, `integrable_symb` | `AAxis.lean`, `Symbols.lean` |
| Remark 2.1, the density is positive, all moments are finite | `symbolT_pos`, `integrable_pow_nuA` | `Orthogonality.lean` |
| Remark 2.1, the decay of the density | `density_decay`, `symbolT_decay` | `Decay.lean` |
| Definition 2.1, the recurrence (5) | `MP`, `MP_one`, `MP_rec` | `AAxis.lean` |
| Definition 2.1, orthogonality and norms, equation (6) (cited) | `MPweight`, `MP_orthogonal` | `Orthogonality.lean` |
| **Lemma 2.2** | `monicMP`, `monicMP_monic`, `monicMP_natDegree`, `monicMP_rec` | `AAxis.lean` |
| **Theorem 2.3** | `stieltjesA`, `stieltjesA_eq_measure`, `integrable_stieltjesA`, `A_jfraction` | `AAxis.lean` |
| **Theorem 2.3**, `h₀` is the total mass; the denominators are the polynomials of Lemma 2.2 | `nuA_univ`, `den_eq_monicMP_A` | `AAxis.lean` |
| Theorem 2.3, Step 1: the polynomials of Lemma 2.2 are orthogonal for `dν` | `monicMP_orthogonal` | `Orthogonality.lean` |
| Theorem 2.3, Step 5: the moments determine `dν_{3/2}` | `nuA_determinate`, `ext_of_moments` | `Determinacy.lean` |
| Theorem 2.3, Step 5: the asymptotic formulas for `μ_{2n}` and `μ_{2n}^{-1/(2n)}`, the divergence of the series | `moment_asymptotic`, `moment_root`, `carleman_series` | `Moments.lean` |
| Remark 2.2 | `beta_pattern`, `stieltjes_jfraction` | `AAxis.lean` |
| Remark 2.3 | not formalized (numerical check) | |
| **Lemma 3.1**, equations (11) and (12) | `craw_eq_beta`, `craw_eq_hypergeometric` | `Scalars.lean`, `GaussSum.lean` |
| Gauss's summation theorem (cited) | `gauss_sum`, `gauss_sum_general` | `GaussSum.lean`, `GaussOne.lean` |
| The hypergeometric function on `ℂ∖[1, ∞)` | `cutPlane`, `hyperF`, `hyperF_spec`, `hyperF_unique`, `hyperF_eq_euler` | `HyperCut.lean` |
| Equations (13) and (14) for `z ∈ ℂ∖[1, ∞)` (cited) | `gaussCoeff`, `gauss_fraction_cut`, `gauss_fraction_cut_pole`, `gauss_fraction_finite` | `KAxis.lean`, `CutPlane.lean` |
| Equations (13) and (14) at `z = 1`, for all `a`, `b` | `gauss_fraction_one`, `gauss_fraction_one_pole`, `gauss_fraction_one_finite`, `gauss_fraction_one_finite_zero` | `GaussOne.lean`, `GaussOneFinite.lean` |
| Equations (13) and (14) at `z = 1`, for `Re a > 0`, `Re b > 0` | `gauss_fraction`, `gauss_ratio` | `KAxis.lean` |
| **Theorem 3.2**, equations (15) and (16) | `gammaK_odd`, `gammaK_even`, `K_fraction`, `K_ratio` | `KAxis.lean` |
| **Theorem 3.2**, equation (17) | `K_contiguous` | `KAxis.lean` |
| **Theorem 3.2**, the value is not the raw scalar | `craw_ne_value` | `KAxisValue.lean` |
| Theorem 3.2, the order `n^{-1/2}` of the error, with the constant | `K_fraction_rate`, `K_fraction_error` | `Rate.lean` |
| Theorem 3.2, the order `n^{-2 Re δ}`, `δ = c - a - b`, for general parameters | `gauss_fraction_theta`, `gauss_fraction_rate` | `Rate.lean` |
| **Corollary 3.3** | `craw_shift`, `cFun_shift`, `shift_recurrences` | `Scalars.lean` |
| Remark 3.1 | not formalized (a comment; the offsets are visible in `gammaK_odd` and `gammaK_even`) | |
| Equation (19), Entry 25 of Ramanujan (cited) | `entryNum`, `entryDen`, `entry25_general` | `EntryGeneral.lean` |
| Equation (19) at the poles of the left side; the case `x = 2`, `n = 3` | `entry25_pole`, `entry25_left_pole`, `entry25_counterexample` | `EntryGeneral.lean` |
| Equation (19) for `Re n = 0`, for the finite fractions | `entryFrac`, `entry25` | `Ramanujan.lean` |
| **Proposition 3.4**, equation (20) | `entryBracket`, `cFun_sq_fraction` | `CFunction.lean` |
| **Proposition 3.4**, equation (21) and the density | `plancherel_density`, `density_fraction`, `norm_craw_sq` | `CFunction.lean` |
| Section 4, the Whittaker function | `whitW`, `whitW_eq_integral`, `whitW_ode`, `tendsto_whitW`, `differentiableOn_whitW` | `Whittaker.lean` |
| **Lemma 4.1** | `gn`, `gn_eq_mellin`, `mellin_whitW` | `Mellin.lean` |
| **Theorem 4.2** for the mode `n` | `N_axis_fractions` | `NAxis.lean` |
| **Theorem 4.2**, equation (26), also at the poles | `N_fraction`, `N_fraction_pole`, `N_fraction_truncations` | `NAxis.lean` |
| **Theorem 4.2**, equation (27) | `nBeta`, `nBeta_kap` | `NAxis.lean` |
| **Theorem 4.2**, equation (28), also at the poles; the odd part | `N_sfraction`, `N_sfraction_pole`, `N_odd_part` | `NAxis.lean` |
| **Theorem 4.2**, the relation in Step 3 of the proof | `whitW_step` | `Whittaker.lean` |
| Remark 4.1, the K-types; the recurrence and its iteration | `kap_types`, `whitW_recurrence`, `N_iterate` | `NAxis.lean`, `Whittaker.lean` |
| Remark 4.2, equation (29) | `moments_eq`, `N_moments` | `Mellin.lean`, `Expansion.lean` |
| Remark 4.2, equation (30) | `gn_recurrence` | `Mellin.lean` |
| Remark 4.2, the Stieltjes transform for `n < 0` (cited) | `N_stieltjes` | `Stieltjes.lean` |
| Remark 4.2, the density takes negative values, its oscillation at `t = 0` | `density_neg`, `density_oscillates` | `Stieltjes.lean` |
| Equation (31), the companion factor and the defect | `crawSigma`, `defect`, `crawSigma_eq`, `knappStein` | `Scalars.lean` |
| **Theorem 5.1**, equations (32) and (33) | `convAt`, `convAt_eq`, `symbolT_eq_limit`, `defect_eq_limit` | `KnappStein.lean` |
| **Theorem 5.1**, for real `ξ` a convergent is a real rational function with poles at the zeros of `P̂_n` | `convAt_ofReal`, `numA_ne_zero`, `denA_eq_monicMP` | `KnappStein.lean`, `RealAxis.lean` |
| **Theorem 5.1**, no finite limit on the real axis | `convA`, `convA_not_tendsto`, `convA_zero`, `finite_convergents_iff` | `RealAxis.lean` |
| Remark 5.1 | `craw_sq_fraction` | `CFunction.lean` |
| Remark 5.2 | not formalized | |

## Where the formal statement differs from the paper

- **Continued fractions.** `jfrac h d β N` is the finite fraction `h/(d₀ - β₁/(d₁ - ⋯ - β_N/d_N))`,
  evaluated as written, with Lean's convention `x/0 = 0`. Theorem 2.3, Entry 25 for `Re n = 0`,
  Proposition 3.4 and Remark 5.1 are statements on such finite fractions. Theorems 3.2, 4.2 and 5.1,
  Gauss's fraction (13) and Entry 25 for general `n` are statements on the quotients `num/den` of the
  three-term recurrences, the convergents of the paper's proofs. Theorems 3.2 and 4.2, (13) and Entry 25
  say also that the denominators are not zero from some index on. In Theorem 5.1 the denominators
  are not zero for `Im z ≠ 0` (`convAt_eq`). The two notions agree when no inner denominator is zero
  (`approx_eq`). For Theorem 5.1 this is `convAt_succ`: the convergent with denominator `P̂_{n+1}` is the
  finite fraction with `n + 1` levels. For `Im z ≠ 0` Theorem 4.2 is proved for the finite fractions too
  (`N_fraction_truncations`).
- **Theorem 2.3.** Convergence is proved without the moment problem. The Stieltjes transform is a Laplace
  integral of `(sech φ)^{3/2}`, and the integrals with additional factors `(tanh φ)ⁿ` are a square-summable
  solution of the recurrence. Determinacy and the orthogonality of the polynomials are not used.
  The proof is written for every weight `|Γ(λ + iξ)|²` with `λ > 0` (`stieltjes_jfraction`), which also
  covers the two other cases in Remark 2.2.
- **Theorem 2.3, Step 5.** The paper derives determinacy from Carleman's criterion. The proof here uses
  the exponential decay of the density: `cosh(tξ)` is integrable for `|t| < π`, so the moments determine
  the characteristic function. The theorem `nuA_determinate` is for a measure `ν` on `ℝ` for which all
  powers are integrable and which has the moments of `dν_{3/2}`. `ext_of_moments` is the general
  statement for a finite measure with an exponential moment. The formulas that the paper puts into
  Carleman's criterion are proved in `Moments.lean`: `μ_{2n} ∼ 2Γ(2n+3/2)π^{-2n-3/2}/Γ(3/2)`,
  `μ_{2n}^{-1/(2n)} ∼ πe/(2n)` and the divergence of the series. The criterion itself is not formalized.
- **Definition 2.1, equation (6).** The paper takes it from the literature. The proof here computes
  `∫ P_n(ξ) e^{tξ} |Γ(λ+iξ)|² dξ` for `|t| < π` in closed form and sets `t = 2φ - π`.
- **Remark 2.1.** The decay is proved in the sharp form `|Γ(3/4+iξ)|² ∼ 2π |ξ|^{1/2} e^{-π|ξ|}` of Step 5,
  from Gauss's summation theorem and not from Stirling's formula.
- **Gauss's summation theorem** is proved for all complex `a`, `b`, `c` with `Re(c - a - b) > 0` and `c`
  not one of `0, -1, -2, …`. Where `c - a` or `c - b` is one of these numbers, the right side is read as
  `0`, which is Lean's value of the quotient.
- **Equation (13)** is proved for all complex `a`, `b`, all `c` that are not one of `0, -1, -2, …`, and
  all `z ∈ ℂ∖[1, ∞)`. Mathlib's `₂F₁` is the sum of the power series, so for `|z| ≥ 1` the statement uses
  its analytic continuation `hyperF`, which is constructed and shown to be unique. For
  `0 < Re b < Re c` it is Euler's integral. The paper says "converges to the ratio". In Lean there are
  three cases: when no `α_n` is zero and `₂F₁(a,b;c;z) ≠ 0`, the convergents tend to the ratio; when no
  `α_n` is zero and `₂F₁(a,b;c;z) = 0`, the numerator of the ratio is not zero and the convergents tend
  to `∞`; when some `α_n` is zero and `z ≠ 0`, the fraction is finite and its last convergent is the
  ratio, as a point of `ℂ ∪ {∞}`. (For `z = 0` the ratio and the convergents `A_n/B_n`, `n ≥ 1`, are
  `1`.) At `z = 1` the same three cases are proved for `Re(c - a - b) > 0`. There both hypergeometric
  values are `0` when `c - b` or `c - a + 1` is one of `0, -1, -2, …`, so the ratio is not defined. Then
  some `α_n` is zero, and the value of the finite fraction is `c/b` (`gauss_fraction_one_finite_zero`).
  The paper excludes this case with the words "none of the values involved vanishes".
- **Theorem 3.2, the rate.** The paper finds the order from Stirling's formula and a sum of differences.
  Here the error is written with two closed solutions of the recurrence, which gives also the constant:
  `(A_n/B_n - (7/4+iξ)) (n/2)^{1/2+2iξ}` tends to
  `-(7/4+iξ)(1/4+iξ)Γ(1+2iξ)/(Γ(3/4+iξ)Γ(7/4-iξ)) ≠ 0`. For general parameters the rate is proved for
  `Re a > 0`, `Re b > 0` and `Re(c - a - b) > 0`.
- **Corollary 3.3.** The first recurrence is proved for all complex `ξ` where no
  Gamma function in `c^raw(ξ)` has a pole, and the second for all complex `s` where no Gamma function in
  `c(s, 3/2)` has a pole, as in the paper.
  `shift_recurrences` states them on the line `s = 1/2 + iξ` with real `ξ`; the second needs `ξ ≠ 0`,
  because `c(s, 3/2)` has its pole there.
- **Entry 25** is proved for `Re x > 0` and every complex `n` for which neither `(x+n+1)/4` nor
  `(x-n+1)/4` is one of `0, -1, -2, …`. The paper states it for all complex `n`; at the excluded values
  the left side of (19) has a pole (`entry25_left_pole`) and the convergents tend to `∞`
  (`entry25_pole`). The paper uses `n = 0` and `n = 8iξ`, which are not excluded.
- **Whittaker functions.** Mathlib does not have them. `whitW κ μ z` is `e^{-z/2} z^κ` times
  `Γ(a)⁻¹ ∫₀^∞ e^{-t} t^{a-1} (1 + t/z)^{-b} dt`, `a = 1/2 + μ - κ`, `b = 1/2 - μ - κ`, the integral of the
  paper's Step 3. One integration by parts continues it from `Re a > 0` to `Re a > -1`, which contains all
  cases of the theorem. That this is the classical function is shown by Whittaker's equation
  (`whitW_ode`) and by `e^{z/2} z^{-κ} W → 1` for `|z| → ∞` in `Re z > 0` (`tendsto_whitW`).
- **Theorem 4.2** is proved for every real `κ < 3/2`, so for `κ = ±3/4`, and for all `z` with
  `|arg z| < π`. "As meromorphic functions" is stated pointwise: where `W_{κ,iξ}(z) ≠ 0` the convergents
  tend to the ratio, and at a zero of `W_{κ,iξ}` the other function is not zero and the reciprocals of the
  convergents tend to `0`. The paper takes the convergence of (28) from DLMF 13.5 and derives (26). Here
  the convergence of (26) is proved first, and (28) follows from two fractions of that kind.
- **Remark 4.1.** The recurrence is proved for `Re(1/2 + μ - κ) > 0`, where all three functions are
  covered by the definition.
- **Remark 4.2.** The expansion (29) is stated with a remainder: in `|arg z| ≤ π - δ`, `|z| ≥ 1` the
  difference to the first `N` terms is at most `C/|z|^N`. Equation (30) is stated away from the poles
  of `g_n(u)` and of its denominator. The oscillation near `t = 0` is stated as
  `t^{1/4} (ρ cos(ξ log t + θ) + r(t))` with `r(t) → 0`, and `ρ = |Γ(1+2iξ)/Γ(-1/4+iξ)|/ξ` is given.
- **Theorem 5.1.** The iterated limits say that the inner limit exists for every `ε > 0` and that it
  tends to the stated value as `ε ↓ 0`. On the real axis a convergent takes the value `∞` where its
  denominator vanishes, as in the paper. The paper says that the sequence has no finite limit, and the
  theorem here says that it has no limit in `ℝ ∪ {∞}`. This is proved with a bound from a quadratic form,
  not with the generating function.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that. Two sentences
on cited results left out exceptional values. The paper does not use these values, and names them now:

- **Equation (19), Entry 25.** The paper said that the entry holds "for `Re x > 0` and arbitrary complex
  `n`". As an equation between complex numbers it fails when `(x+n+1)/4` or `(x-n+1)/4` is one of
  `0, -1, -2, …`. There the left side has a pole and the convergents tend to `∞`, so the entry holds for
  every `n` only when `∞` is allowed as a value. For `x = 2`, `n = 3` the fraction is
  `4/(2 - 8/(4 + 0/(4 + ⋯)))`, and all denominators of its convergents from `B₂` on are `0`
  (`entry25_counterexample`).
- **Equation (13).** The paper said that the fraction "converges to the ratio for `z ∈ ℂ∖[1,∞)`". At a
  zero of `₂F₁(a,b;c;z)` the ratio has a pole, and the fraction has the value `∞` there. An example is
  `a = -1`, `b = 2`, `c = 1`, `z = 1/2`, where the fraction is `1/(1 - (1/4)/(1 - 3/4))`
  (`gauss_fraction_cut_example`). For `z = 1` the paper excludes the zeros.

One proof had a gap, and one remark left out a case:

- **Theorem 5.1, the sequence `A_n(ξ)` does not converge for real `ξ`.** The proof bounded
  `|A_{n+1}(ξ) - A_n(ξ)|` from below "away from the poles". For `ξ ≠ 0` this is enough, because among any
  three consecutive denominators at most one vanishes. At `ξ = 0` every denominator with odd index
  vanishes, and all convergents with even index are `0` (`convA_zero`). So one of any two consecutive
  convergents is a pole, and the bound says nothing there. The statement is true for every real `ξ` when a
  pole counts as the value `∞` (`convA_not_tendsto`): at `ξ = 0` the sequence alternates between `0` and
  `∞`. If the poles are left out, the remaining convergents converge exactly when `ξ = 0`, and then to `0`
  (`finite_convergents_iff`). So at `ξ = 0` the statement needs the convention on poles, which the paper
  did not state. Now the paper gives the convergents the value `∞` at the poles and says that the sequence
  has no finite limit for any real `ξ`. The proof uses this: with a finite limit, `A_n(ξ)` would be finite
  for all large `n`, and then the bound applies.
- **Remark 4.2, the density of the Stieltjes transform.** The remark said that the density is not positive
  when `ξ ≠ 0`, because it oscillates near `t = 0`. It takes negative values for `ξ = 0` too
  (`density_neg`); only the oscillation needs `ξ ≠ 0` (`density_oscillates`). Now the paper says both,
  with the value `|Γ(1/8+iξ)|²/Γ(-1/8) < 0` of the Mellin transform at `u = -3/8` as the reason.

## Not formalized

- Remark 5.2 on the truncation to finitely many points, Remark 2.3 and the other numerical checks. Remark 3.1 is
  a comment on the form of the coefficients.
- Carleman's criterion, which the paper cites in Step 5 of the proof of Theorem 2.3. The determinacy that
  it gives is proved in another way (`nuA_determinate`).
- The asymptotic formula for the differences `B_n/X_n - B_{n-1}/X_{n-1}` in the proof of Theorem 3.2. The
  convergence and the rate that it gives are proved in another way.
- The interpretation of the symbols as intertwiners of a principal series, and the bridge (22), which
  the paper takes from *Three Models, One Forcing*.

## Files

| File | Content |
|---|---|
| `Approx.lean` | finite continued fractions, numerators and denominators |
| `Convergence.lean`, `Perturbed.lean` | convergence theorems for positive and for nearly positive coefficients |
| `Integrals.lean` | the integrals `∫₀^∞ e^{-xφ} (tanh φ)^s (sech φ)^l dφ` |
| `Binomial.lean` | the binomial series |
| `Symbols.lean` | the symbols, Lemma 2.1 |
| `AAxis.lean` | Definition 2.1, Lemma 2.2, Theorem 2.3, Remark 2.2 |
| `Scalars.lean` | equation (2) and the pole of `c(s, 3/2)`, Lemma 3.1, Corollary 3.3, equation (31) |
| `GaussSum.lean` | Gauss's summation theorem, Lemma 3.1 |
| `Orthogonality.lean` | equation (6) of Definition 2.1, the moments in Remark 2.1 |
| `Decay.lean` | the decay of the density, Remark 2.1 |
| `KAxis.lean`, `KAxisValue.lean` | Theorem 3.2 |
| `Rate.lean` | Theorem 3.2, the order of the error |
| `Moments.lean` | Theorem 2.3, Step 5, the even moments |
| `Determinacy.lean` | Theorem 2.3, Step 5, the moments determine the measure |
| `Continuation.lean` | continuation of the value of a continued fraction in a parameter |
| `HyperSeries.lean`, `HyperCut.lean` | the hypergeometric series and its continuation to `ℂ∖[1, ∞)` |
| `GaussCut.lean`, `CutPlane.lean` | equation (13) for `z ∈ ℂ∖[1, ∞)` |
| `GaussOne.lean`, `GaussOneFinite.lean` | Gauss's summation theorem and equation (13) at `z = 1` for all complex `a`, `b` |
| `Ramanujan.lean` | Entry 25 for `Re n = 0` |
| `EntryGeneral.lean` | Entry 25 for complex `n` |
| `CFunction.lean` | Proposition 3.4, Remark 5.1 |
| `Tricomi.lean`, `TricomiDeriv.lean`, `Whittaker.lean` | the Whittaker functions |
| `JFraction.lean`, `JConvergence.lean`, `JCutPlane.lean` | convergence of the Jacobi fraction on the N-axis |
| `NAxis.lean` | Theorem 4.2, Remark 4.1 |
| `Mellin.lean`, `Expansion.lean`, `Stieltjes.lean` | Lemma 4.1, Remark 4.2 |
| `RealAxis.lean`, `KnappStein.lean` | Theorem 5.1 |

Every main theorem depends only on the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`.
