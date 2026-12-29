# The Astroid Tower in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Astroid Tower:
Lamé's envelope law, harmonic index composition, and the classical architecture of a four-cusped curve*
([`astroid-tower/astroid-tower.tex`](https://github.com/johnzfitch/astroid-tower)).

All theorems and lemmas of the paper are proved, and all propositions except two sentences: that almost all named
transcendental curves in a book are panalgebraic (Proposition 8.2), and the remark on Salmon's theorem
(Proposition 6.3). Of Proposition 8.2 the library proves that none of the six exceptions on its list is
panalgebraic; the sixth, the Euler curve, is the subject of Proposition 8.4. Many of these
statements are quoted in the paper from Loria, Cesàro and Wieleitner, and are proved here. The
historical and interpretive sentences of the remarks are not formalized.
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| **Theorem 2.1**, Lamé envelope law | `lame_envelope`, with `envelope_split`, `budget_iff` | `Envelope.lean` |
| After Theorem 2.1, any number of variables, Hölder's inequality | `lame_envelopeN`, `holder_budget`, `member_le_envelope`, `member_touches` | `Envelope.lean` |
| **Corollary 2.2**, the astroid as first envelope | `astroid_envelope` | `Envelope.lean` |
| **Theorem 3.1**, envelope orbit of the circle | `tower_orbit`, `p_envelope`, `p_values`, `lameQuadrant_injective` | `Envelope.lean` |
| **Proposition 3.2**, volumes | `volume_tower`, `V_eq`, `V_zero`, `V_astroid`, from `volume_lameBody` | `Volume.lean` |
| **Proposition 3.2**, the ratio and its numerators, for every `n` | `V_ratio`, `ratio_num`, `ratio_values` | `Volume.lean` |
| Remark 3.1, the recurrence; the Puiseux exponent; the cusp constant | `V_recurrence`; `cusp_puiseux`; `cusp_constant_tower` | `Volume.lean`, `Cusp.lean` |
| **Proposition 4.1**, the series and the limit | `cusp_series`, `cusp_constant` | `Cusp.lean` |
| **Proposition 4.1**, the three mechanisms | `cusp_cubic_cover`, `cusp_envelope_degeneration`, `cusp_critical_point` | `Cusp.lean` |
| After Proposition 4.1, equal ordinates, `8/(27r²)` | `cusp_equal_ordinates` | `Cusp.lean` |
| **Proposition 5.1**, the pull-back along `z ↦ zⁿ`, the Cassinoids | `sinSpiral_int`, `cassinoid_general`; `cassinoid`, `cassinoid_foci` | `TwoTowers.lean`, `Spirals.lean` |
| **Proposition 5.1**, for `n ≠ 0` algebraic exactly for rational `n`; the case `n = 0` | `sinSpiral_algebraic_iff`; `sinSpiral_zero` | `AlgebraicSpirals.lean` |
| **Proposition 5.1**, inversion and the six named members | `spiral_inversion`, `spiral_line`, `spiral_circle`, `spiral_parabola`, `spiral_hyperbola`, `spiral_cardioid`, `spiral_lemniscate` | `Spirals.lean` |
| **Proposition 5.1**, the proportional angle; the length of a loop | `hasDerivAt_spiral`; `spiral_loop`, `loopLength_eq` | `Spirals.lean` |
| **Proposition 5.2**, the map onto the hypocycloid, the astroid | `laurent_image`, `astroid_eq_hypocycloid` | `Curves.lean` |
| **Proposition 5.2**, the cusp criterion; the rose | `cusp_criterion`, `hasCusp_iff`, `ncard_cusps`, `hypocycloid_cusps`; `rose_level` | `Laurent.lean` |
| **Proposition 5.2**, the logarithmic capacity | `logCapacity_hypocycloid`, `logCapacity_astroid` | `LogCapacity.lean` |
| **Proposition 5.2**, Chebyshev's constant, the exterior map | `capacity_hypocycloid`, `capacity_astroid`, `laurent_injOn`, `laurent_div_tendsto` | `Capacity.lean` |
| Remark 5.1, the cardioid as a common member; the rest is `sinSpiral_int`, `laurent_image`, `unique_common` | `cardioid_epicycloid` | `TwoTowers.lean` |
| **Proposition 5.3**, the pedal and its polar equation, the rose | `pedal_astroid`, `pedal_center` | `Pedal.lean` |
| **Proposition 5.3**, the sextic, the quadruple point, the cusps at the cyclic points | `skarabae_order`; `skarabae_eq`, `skarab_totalDegree`, `skarab_quadruple`, `skarab_infinity`, `skarab_cyclic_cusps` | `PedalOrder.lean`, `Pedal.lean` |
| **Lemma 5.4**, the spiral on the Ribaucour curve | `spiral_rolls_on_ribaucour`, with `RibaucourArc.first_integral`, `circle_ribaucour` | `Ribaucour.lean` |
| Remark 5.2, Binet's equation, the force, the reciprocal convention | `binet_spiral`; `force_on_spiral`, `reciprocal_convention`; `central_force` | `Spirals.lean`, `TwoTowers.lean` |
| **Lemma 6.1**, intrinsic ellipse | `intrinsic_ellipse`, `astroid_rho_s`, `intrinsic_locus`, `intrinsic_cusp` | `Intrinsic.lean` |
| **Theorem 6.2**, the shape of the intrinsic curve; an example without `b² > 4ac` | `intrinsic_conic`, `intrinsic_hyperbola`; `intrinsic_empty` | `IntrinsicConic.lean` |
| **Theorem 6.2**, the classification | `cesaro_trichotomy`, from `NaturalArc.congruent` | `Trichotomy.lean`, `Cesaro.lean` |
| **Theorem 6.2**, the natural equations of the named curves | `rolling_natural`, `epicycloid_index`, `hypocycloid_index`, `cycloid_natural`, `circleInvolute_natural`, `logSpiral_natural`, `pseudoCycloid₁_natural`, `pseudoCycloid₂_natural` | `NaturalCurves.lean` |
| **Theorem 6.2**, the rolling circle of complex radius | `complexRolling_one`, `complexRolling_two` | `ComplexRolling.lean` |
| **Proposition 6.3**, the offset, no conic | `offset`, `offset_rho_s`, `offset_not_conic` | `Parallel.lean` |
| **Proposition 6.3**, oblique astroids exactly for offsets smaller than `l/2` | `offset_isAstroid_iff`, `offset_sliding`, `oblique_angle` | `Parallel.lean` |
| **Proposition 6.3**, two congruent curves of order 6, together of order 12 | `offset_congruent`, `offset_sextic`, `offset_order`, `parallel_order` | `Parallel.lean`, `ParallelOrder.lean` |
| **Proposition 6.3**, the outer and the inner branch | `offset_branches` | `Parallel.lean` |
| Remark 6.1, clothoid and circle involute in Krause's chart | `clothoid_contingency`, `circleInvolute_contingency` | `Contingency.lean` |
| Remark 6.2, even and odd harmonics, symmetry, constant width | `coeff_parts`, `symmetric_iff`, `constantWidth_iff`, `symmetric_constantWidth`, `constantWidth_parts`, `astroid_harmonics` | `Width.lean` |
| Remark 6.2, for convex curves as sets of points | `support_le`, `convex_symmetric_iff`, `convex_width` | `Width.lean` |
| **Proposition 7.1**, the unique common member | `unique_common`, `similar_iff`, `not_similar_of_neg` | `Uniqueness.lean` |
| **Proposition 7.1**, the symmetry groups `D₄` and `D_ν` | `lame_symmetryGroup`, `hypocycloid_symmetryGroup`, `circle_symmetry`, `dihedralHom_injective`; `lame_symmetryGroup_neg` | `Uniqueness.lean`, `LameSymmetry.lean` |
| **Proposition 7.2**, the order `pq`, `2pq` | `lame_order` | `LameOrder.lean`, from `LameEquation.lean`, `LameDegree.lean` |
| **Proposition 7.2**, the quadratic correspondence | `lame_reciprocal` | `LameOrder.lean` |
| **Proposition 7.2**, the number of species | `species_number`, from `species_card`, `card_coprimePairs` | `LameOrder.lean`, `Species.lean` |
| **Proposition 7.2**, the symmetry axes: four for even `p`, one for odd `p` | `lame_axes_even`; `lame_axis_odd` | `LameSymmetry.lean`; `LameAxes.lean` |
| Remark 7.1, the curves `x^m - y^m = 1` | `minus_family_odd`, `minus_family_even_den`, `minus_family_even_num` | `LameSymmetry.lean` |
| Remark 7.1, the trinomial curves: Fermat curves for integers `m ≥ 1`; the hypocycloid with three cusps for `m = -1/2` | `trinomial_fermat`; `hypocycloid_three_iff`, `hypocycloid_three_trinomial` | `Trinomial.lean` |
| Remark 7.1, an orbiform curve whose evolute is that hypocycloid | `orbiform_evolute`, `orbiSupport_width` | `Trinomial.lean` |
| **Proposition 8.1**, the Mordell integral as a sum of half-line Gaussians | `chamber_sum` | `Chamber.lean` |
| **Proposition 8.1**, the expansion and its coefficients | `Jplus_hasSum`, `chamberCoeff_algebraic`, `chamberCoeff_low`, `chamberCoeff_transcendental` | `Separation.lean` |
| **Proposition 8.1**, the cusp expansion in `ℚ⟦δ⟧`, the separation | `cuspSeries_hasSum`, `cuspSeries_coeff`, `separation` | `Separation.lean` |
| Lindemann's theorem, used in Proposition 8.1 | `transcendental_pi` | `Pi.lean` |
| **Proposition 8.2**, the class; algebraic curves and the lemniscatic sine belong to it | `Panalgebraic`, `panalgebraic_of_ne_zero`; `panalgebraic_of_algebraic`, `panalgebraic_lemniscateSin` | `Panalgebraic.lean`, `PanalgebraicExamples.lean` |
| **Proposition 8.2**, not panalgebraic: the Mercator–Sumner lines that are not straight, the equal-resistance catenary, the *Lemniskatrix* | `not_panalgebraic_sumner` (and `panalgebraic_sumner_pole`), `not_panalgebraic_catenary`, `not_panalgebraic_lemniskatrix`, from `not_panalgebraic_of_cosh_cos` | `PanalgebraicExceptions.lean` |
| **Proposition 8.2**, not panalgebraic: the addition/subtraction-logarithmic curves | `not_panalgebraic_gauss_log`, from `not_panalgebraic_of_exp_exp` | `PanalgebraicExceptions.lean` |
| **Proposition 8.2**, not panalgebraic: the clothoid | `not_panalgebraic_clothoid`, from `relation_eq_zero` and `polynomial_eq_zero` | `PanalgebraicClothoid.lean` |
| **Proposition 8.2**, "almost all named transcendental curves" | not formalized | |
| **Lemma 8.3**, clothoid kernel | `clothoid_kernel`, `Jplus_continuation` | `Clothoid.lean` |
| Remark 8.1, the natural equation and the asymptotic point | `clothoid_natural`, `tendsto_clothoid` | `Contingency.lean`, `Clothoid.lean` |
| Section 8, the Euler curve: `R = ρ²/a` and `p = a log(ρ/c)`; the arcs exist | `isEulerArc_of_curvRadius`, `IsEulerArc.curvRadius_eq`, `euler_curve_of_curvRadius`; `exists_eulerArc`, `exists_euler_curve`, `exists_euler_graph` | `EulerArcs.lean` |
| **Proposition 8.4**, the Euler curve `p = a log(ρ/c)` is not panalgebraic: arcs with a parameter, graphs, complex coefficients | `euler_curve`, `euler_curve_graph`, `not_panalgebraic_euler`, `euler_curve_complex`, from `eval₃_eq_zero` | `EulerCurve.lean`, from `EulerRelation.lean` |

## Where the formal statement differs from the paper

- **Theorem 2.1.** The envelope is the set of points at which `F` and `∂F/∂ξ` vanish for some
  parameter, as in the paper's proof. That every member of the family lies on one side of the envelope
  and touches it in exactly one point is proved in addition.
- **Theorem 3.1.** The orbit is any sequence of real numbers with `p₀ = 2` in which
  `x^{p_{k+1}} + y^{p_{k+1}} = 1` is the envelope of the `p_k`-family. The values follow, and
  `p_envelope` shows that there is such a sequence.
- **Proposition 3.2.** Dirichlet's formula is proved for all exponents `r > 0`. Mathlib has it for `r ≥ 1`
  only, and the exponents of the tower are below 1 from `k = 1` on.
- **Proposition 5.1.** The pole is left out of the spirals, so the circle, the cardioid and the
  lemniscate are stated without it. The length of the loop is the integral of the speed, which is an
  improper integral for `n > 1`. "Algebraic" means that some non-zero polynomial in `x` and `y` vanishes
  on the curve. The names of the curves of Allégret are not a statement; for a positive integer `n` the
  curves from a circle whose centre is not the origin are the Cassinoids of `cassinoid_general`, with
  the `n`-th roots of the centre as foci.
- **Proposition 5.2, capacity.** Mathlib has no logarithmic capacity. `logCapacity K` is the supremum of
  `exp ∬ log |z - w| dμ(z) dμ(w)` over the probability measures `μ` on `K`; measures for which the
  integral is `-∞` contribute `0` and are left out. The paper reads the capacity off the exterior map.
  Here the lower bound comes from the image of the uniform measure of the circle, and the upper bound
  from Vandermonde determinants and explicit polynomials. Chebyshev's constant has the same value. That
  the two agree for every compact set, the theorem of Fekete and Szegő, is not proved.
- **Proposition 5.2, cusps.** A cusp is a point at which the unit tangent has one-sided limits of
  opposite direction. The criterion holds for `ν ≥ 2`.
- **Proposition 5.3.** The pedal is the set of feet of the perpendiculars on all tangent lines. At a cusp
  of the astroid the tangent line is the limit of the tangent lines nearby. In the polar equation
  `ρ` can have either sign. The cusps at the cyclic points are read from the lowest parts of the
  homogeneous equation at `(1 : ±i : 0)`: a double tangent `z = 0`, and a cubic part that does not
  vanish on it. "Sextic" means that 6 is the smallest degree of a polynomial that vanishes on the curve.
- **Lemma 5.4.** The Ribaucour curves are defined by the relation that the paper gives after the lemma,
  with the radius of curvature positive when the centre of curvature is on the side of the directrix, and
  away from vertical tangents. The lemma asks for a suitable size and starting position of the spiral. The
  theorem says that for every arc of the curve there are a size and a position from which the spiral rolls
  with its pole on the directrix. As in the paper, the index `n = 0` is excluded.
- **Remark 5.2.** The motion is any twice differentiable motion on the spiral whose acceleration points
  along the radius. The constant areal velocity `r²ω' = h` is proved, and the force is
  `-h²(n+1) r^{-(2n+3)}`.
- **Lemma 6.1** is about one arc between two cusps. The paper's `s` runs over `|s| < 3l/4` on it.
- **Theorem 6.2.** A curve is twice continuously differentiable and parametrized by its arc length `s`
  on an open interval, with `0 < ρ < ∞`. The theorem says that in each case there is an arc of the
  named curve with this natural equation, and that every curve with this equation is an arc of it up to
  a motion or reflection. The circles have the radii `R` and `r` with `a = -(R/(R + 2r))²` outside and
  `a = -(R/(R - 2r))²` inside. The paper does not say which pseudo-cycloid is the para- and which the
  hyperzykloide. Here they are `pseudoCycloid₁`, with a cusp, for `b² > 4ac`, and `pseudoCycloid₂`,
  without, for `b² < 4ac`.
- **Theorem 6.2, complex radius.** The formula for the trace of a rolling circle is evaluated at complex
  `R`, `r` and rolling angle `θ`, in both coordinates. For the first kind `R` is real and for the second
  it is purely imaginary, and the second needs a turn by a complex angle. The trace is the
  pseudo-cycloid enlarged by the factor 2.
- **Proposition 6.3.** The curves are given by their support function. An astroid, regular or oblique, is
  the envelope of a segment of constant length whose ends slide on two different lines through a fixed
  point. The centre of that motion is assumed to be the centre of the given astroid. "Does not go to a
  conic" means that no equation of degree 2 holds for `(ρ + a, s + aφ)`, on any interval. The order of a
  set is the smallest degree of a non-zero polynomial in `x` and `y` that vanishes on it. The outer and
  the inner branch are the points of the parallel curve outside and inside the astroid. The statement
  is about each point of the astroid that is not a cusp and all sufficiently small distances.
- **Remark 6.2.** Symmetry and width are read from the tangent lines, so that the statements cover
  curves with cusps such as the astroid. For convex curves (`ρ ≥ 0`) they are also proved for the set of
  points.
- **Proposition 7.1.** The paper compares the symmetry groups. The proof here compares the points at the
  largest and at the smallest distance from the centre, which gives `p = 2/3` as well as `ν = 4`. The
  symmetry groups are proved separately. The paper does not say whether the index can be negative. For
  `p < 0` the curve is unbounded, so it is not similar to a hypocycloid, and its group is also `D₄`.
- **Proposition 7.2, order.** The order is that of the branch `x^m + y^m = 1`, `x, y > 0`: the smallest
  degree of a non-zero polynomial that vanishes on it. A species is counted by its index `m`.
- **Proposition 7.2, axes.** The curve is the set of real points at which `x^m` and `y^m` have real
  values with the sum 1. For odd `p` and `m < 0` the origin belongs to it. The algebraic curve can have
  further isolated real points, with complex values of `x^m` and `y^m`, which are left out; for even `p`
  and `m < 0` the origin is one of them. An axis is given by the reflection in it.
- **Remark 7.1.** The real points of the curves are compared, for `l = 1`, in the same sense. The
  sentence on Loria's classes is not formalized. For the Fermat curves a diagonal change of the coordinates
  over the complex numbers removes the constants and the sign. The paper does not say which evolvents are
  orbiform curves. The Lean example is the exponent `-1/2`: the trinomial curve in the barycentric
  coordinates of an equilateral triangle is the hypocycloid with three cusps, and the curves with the
  support function `c + b cos 3φ`, `b ≠ 0`, of constant width `2c`, have it, enlarged by `9b`, as their evolute.
- **Proposition 8.2.** A function `y` is panalgebraic on an interval if it is differentiable and
  `F(x, y, y') = 0` holds there for an irreducible real polynomial `F` in three variables. `F` may be free
  of `y'`, so that algebraic curves are included. For analytic functions any `F ≠ 0` is enough
  (`panalgebraic_of_ne_zero`). The lemniscatic sine is defined between its first minimum and its first
  maximum around `0`, as the inverse of `∫₀ᵗ ds/√(1 - s⁴)` on `(-1, 1)`. The curves are graphs over the
  `x`-axis, and the negative results hold for every interval and for every differentiable function that
  satisfies the equation of the curve on it. The Mercator–Sumner lines are given by the equation of a circle
  whose centre is not a pole. Around a pole the image is a line `y = const`, which is panalgebraic. A meridian
  goes to a line `x = const`, which is not a graph over the `x`-axis, so no function satisfies its equation on
  an interval and the theorem says nothing about it. The subtraction logarithms are read as `log(1 - 10^x)`
  and `log(10^x - 1)`, with any base and also with `-x` in place of `x`. The proof for the exceptions other
  than the clothoid and the Euler curve is by periods: the equation of the curve continues to a connected set
  that is invariant under a period of the exponential function. The proof for the Euler curve is that of
  Proposition 8.4. The clothoid may have any size and any position; the
  graph of `y` is an arc of it when the arc length is a continuous function of `x`. Here the proof
  shows that `P = ∫ e`, `Q = ∫ 1/e` and `e = exp(iπs²/2)` satisfy no polynomial relation whose
  coefficients are polynomials in `s`, in the manner of Ostrowski: a smallest relation gives a rational
  solution of `w' + c s w = const`, and there is none except zero.
- **Proposition 8.1.** The sum over the half-line Gaussians is the limit of its partial sums. It is proved
  for complex `t` and `u` with `Re t > 0`, and also for `Re t = 0`, `|Re u| < 1/2`. The expansion in `b` is
  for real `t > 0` and complex `b`.
- **Lemma 8.3.** The paper turns the path of integration. Here both sides satisfy the same differential
  equation in `b` for `Re t > 0`, and `t` goes to `iy`. The value `P_∞ = (1 + i)/2` is the definition of
  `clothoidInf`, and `tendsto_clothoid` proves that it is the limit of `P(v)`.
- **Proposition 8.4.** The arc is a differentiable curve on an open interval that has `γ' ≠ 0` and does not go
  through the origin, or a graph `y = y(x)`. `y'` need not be continuous. As in the paper the equation
  `F(x, y, y') = 0` is asked for where the tangent is not vertical. The distance `p` has the sign for the direction
  in which the parameter grows; the other direction changes `a` to `-a`. For the relation with the radius of
  curvature the second derivative is continuous, and `R = ρ²/|a|` follows from `p = a log(ρ/c)` where `ρ' ≠ 0`.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that.

- **Theorem 6.2, `a < 0`, lacked a condition.** The theorem said "if `a < 0` the intrinsic curve is an
  ellipse". This needs `b² > 4ac`. For `a = -1`, `b = 0`, `c = -1` the equation `ρ² = -s² - 1` has no real
  solution (`intrinsic_empty`), and for `b² = 4ac` it has exactly one (`intrinsic_conic`). As soon as there is
  a curve with the natural equation the condition holds, which is the first part of `cesaro_trichotomy`, so
  the classification of the curves was not affected. The theorem now has the condition, and the text after
  it says why it holds for every real curve.
- **Proposition 5.1, `n = 0`.** The proposition said "algebraic exactly when `n` is rational" and did not
  exclude `n = 0`, where `ρ^n = cos nω` holds at every point except the pole (`sinSpiral_zero`). It now says
  `n ≠ 0`.
- **Proposition 8.2, the Mercator–Sumner lines.** They were on the list of the curves that are not
  panalgebraic, and no exception was made. A circle around a pole has the image `y = const`, which is panalgebraic
  (`panalgebraic_sumner_pole`), and a meridian has the image `x = const`, which is algebraic as well. For all
  other circles the claim is right (`not_panalgebraic_sumner`). The list now has the lines that are not
  straight, and the text after it says which circles have a straight image.
- **Remark 7.1, orbiform curves.** The remark said that the evolvents of the trinomial curves "include the
  orbiform curves of constant width". Read as all orbiform curves, this is false: the curve with the support
  function `c + b cos 5φ`, `0 < 24|b| ≤ c`, has as its evolute a star-shaped hypocycloid with five cusps (the
  trace of a circle of radius `2/5` that rolls inside the unit circle, enlarged by `25b`), which is not a
  trinomial curve (shown by hand, not in Lean). The remark now says "include orbiform curves", and
  `orbiform_evolute` is an example.
- **Remark 7.1, Fermat curves.** The remark said "Fermat curves at integer `m`". This holds for `m ≥ 1` and over
  the complex numbers (`trinomial_fermat`). For `m = -2` the curve is a quartic with double points, while Fermat
  curves are smooth. For `m = 2` it has no real points, while `X² + Y² = Z²` has. The remark now states both
  limits.
- **Proposition 8.2, the Euler curve.** The curve is on the list, and is named again in the text after it, but
  the paper gave no equation and no definition. It now has both, and Proposition 8.4 proves that the curve is not
  panalgebraic.

The next point describes the text before 26 December 2026.

- **Proposition 8.4.** The statement did not say that the equation `F(x, y, y') = 0` is asked for only where the tangent is
  not vertical. It now says so, and the proof says why the tangent is vertical only at isolated points. The proof found the
  zeros and poles of the product of the conjugates of `e^{iω}`. The paper now has the shorter proof of `EulerRelation.lean`.

## Not formalized

- **Proposition 8.2**, the sentence that almost all named transcendental curves of Loria's second volume are
  panalgebraic, which is a statement about a book.
- **Proposition 6.3**, the remark on Salmon's theorem, and in **Remark 7.1** the evolvents of the trinomial
  curves except for the example above.
- The interpretive sentences of Remarks 3.1, 6.1 and 8.1.
- The history in Section 9 and the tangent equation in Section 10.
