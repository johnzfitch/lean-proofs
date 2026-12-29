# The Astroid Tower: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`astroid-tower`](https://github.com/johnzfitch/astroid-tower). `README.md` in this
folder says where the two differ.

## Theorem 2.1 (Lamé envelope law)

For `m, n > 0` the envelope of the curves `(x/ξ)^m + (y/η)^m = 1`, `ξ^n + η^n = 1`, `ξ, η > 0`, is, in the open first quadrant, the Lamé curve `x^μ + y^μ = 1` with `1/μ = 1/m + 1/n`. The envelope is the set of points at which `F` and `∂F/∂ξ` vanish for some parameter `ξ`.

```lean
-- Envelope.lean
def envelopeOf (G : ℝ → ℝ × ℝ → ℝ) (I : Set ℝ) : Set (ℝ × ℝ) :=
  {q | ∃ s ∈ I, G s q = 0 ∧ HasDerivAt (fun s => G s q) 0 s}

noncomputable def axis (n ξ : ℝ) : ℝ := (1 - ξ ^ n) ^ (1 / n)

noncomputable def F (m n ξ : ℝ) (q : ℝ × ℝ) : ℝ := (q.1 / ξ) ^ m + (q.2 / axis n ξ) ^ m - 1

def quadrant : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2}

def lameQuadrant (μ : ℝ) : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 ^ μ + q.2 ^ μ = 1}

noncomputable def envelope (m n : ℝ) : Set (ℝ × ℝ) :=
  envelopeOf (F m n) (Set.Ioo 0 1) ∩ quadrant

theorem budget_iff (hn : 0 < n) {ξ η : ℝ} :
    (0 < ξ ∧ 0 < η ∧ ξ ^ n + η ^ n = 1) ↔ ξ ∈ Set.Ioo (0 : ℝ) 1 ∧ η = axis n ξ

theorem envelope_split (hm : 0 < m) (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    (F m n ξ (x, y) = 0 ∧ HasDerivAt (fun s => F m n s (x, y)) 0 ξ) ↔
      (x / ξ) ^ m = ξ ^ n ∧ (y / axis n ξ) ^ m = axis n ξ ^ n

theorem lame_envelope (hm : 0 < m) (hn : 0 < n) (hμ : 1 / μ = 1 / m + 1 / n) :
    envelope m n = lameQuadrant μ
```

## After Theorem 2.1, any number of variables

The envelope of `∑ (x_i/ξ_i)^m = 1` over the budget `∑ ξ_i^n = 1` is `∑ x_i^μ = 1`. By Hölder's inequality every member of the family lies on one side of the envelope, and it touches the envelope in exactly one point.

```lean
-- Envelope.lean
def envelopeN (ι : Type*) [Fintype ι] (m n : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∃ ξ : ι → ℝ, (∀ i, 0 < ξ i) ∧ ∑ i, ξ i ^ n = 1 ∧ ∑ i, (x i / ξ i) ^ m = 1 ∧
    ∃ c : ℝ, HasFDerivAt (fun ζ : ι → ℝ => ∑ i, (x i / ζ i) ^ m - c * ∑ i, ζ i ^ n)
      (0 : (ι → ℝ) →L[ℝ] ℝ) ξ}

theorem lame_envelopeN (hm : 0 < m) (hn : 0 < n) (hμ : 1 / μ = 1 / m + 1 / n) :
    envelopeN ι m n = {x | (∀ i, 0 < x i) ∧ ∑ i, x i ^ μ = 1}

theorem holder_budget (hm : 0 < m) (hn : 0 < n) (hμ : 1 / μ = 1 / m + 1 / n) {x ξ : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hξ : ∀ i, 0 < ξ i) (hb : ∑ i, ξ i ^ n = 1) :
    (∑ i, x i ^ μ) ^ ((m + n) / n) ≤ ∑ i, (x i / ξ i) ^ m

theorem member_le_envelope (hm : 0 < m) (hn : 0 < n) (hμ : 1 / μ = 1 / m + 1 / n) {x ξ : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hξ : ∀ i, 0 < ξ i) (hb : ∑ i, ξ i ^ n = 1)
    (h : ∑ i, (x i / ξ i) ^ m = 1) : ∑ i, x i ^ μ ≤ 1

theorem member_touches (hm : 0 < m) (hn : 0 < n) (hμ : 1 / μ = 1 / m + 1 / n) {ξ : ι → ℝ}
    (hξ : ∀ i, 0 < ξ i) (hb : ∑ i, ξ i ^ n = 1) :
    {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, (x i / ξ i) ^ m = 1 ∧ ∑ i, x i ^ μ = 1} =
      {fun i => ξ i ^ (n / μ)}
```

## Corollary 2.2 (The astroid as first envelope)

The envelope of coaxial ellipses with constant sum of semi-axes (`m = 2`, `n = 1`) is the regular astroid, `μ = 2/3`.

```lean
-- Envelope.lean
theorem astroid_envelope : envelope 2 1 = lameQuadrant (2 / 3)
```

## Theorem 3.1 (Envelope orbit of the circle)

Let `p_0 = 2` and let `p_{k+1}` be the index of the envelope of the `p_k`-family over the linear budget `ξ + η = 1`. Then `1/p_{k+1} = 1/p_k + 1`, so `p_k = 2/(2k+1)`.

```lean
-- Envelope.lean
theorem lameQuadrant_injective : Function.Injective lameQuadrant

theorem tower_orbit {p : ℕ → ℝ} (h0 : p 0 = 2)
    (h : ∀ k, envelope (p k) 1 = lameQuadrant (p (k + 1))) (k : ℕ) :
    1 / p (k + 1) = 1 / p k + 1 ∧ p k = 2 / (2 * k + 1)

noncomputable def p (k : ℕ) : ℝ := 2 / (2 * k + 1)

theorem p_envelope (k : ℕ) : p 0 = 2 ∧ envelope (p k) 1 = lameQuadrant (p (k + 1))

theorem p_values : p 0 = 2 ∧ p 1 = 2 / 3 ∧ p 2 = 2 / 5 ∧ p 3 = 2 / 7 ∧ p 4 = 2 / 9
```

## Proposition 3.2 (Volume tower)

The body `|x_1|^{p_k} + ⋯ + |x_n|^{p_k} ≤ 1` has the volume `((2k+1)!!/2^k)^n π^{n/2}/((2k+1)n/2)!`, with `z! = Γ(z+1)`. For `k = 0` it is the ball, and `(k,n) = (1,2)` gives `3π/8`. The ratio `V_n^{(1)}/V_n^{(0)}` is rational for every `n`: `1, 3/8, 3/35, 9/640, 9/5005, …`, with numerators `3^⌊n/2⌋`.

```lean
-- Volume.lean
def lameBody (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) := {x | ∑ i, |x i| ^ r ≤ 1}

theorem volume_lameBody (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (lameBody n r) =
      ENNReal.ofReal ((2 * Gamma (1 + 1 / r)) ^ n / Gamma (1 + n / r))

noncomputable def V (n k : ℕ) : ℝ := volume.real (lameBody n (p k))

theorem volume_tower (n k : ℕ) :
    volume (lameBody n (p k)) = ENNReal.ofReal (((2 * k + 1)‼ / 2 ^ k : ℝ) ^ n *
      (π ^ ((n : ℝ) / 2) / Gamma ((2 * k + 1) * n / 2 + 1)))

theorem V_eq (n k : ℕ) : V n k = ((2 * k + 1)‼ / 2 ^ k : ℝ) ^ n *
    (π ^ ((n : ℝ) / 2) / Gamma ((2 * k + 1) * n / 2 + 1))

theorem V_zero (n : ℕ) : lameBody n (p 0) = {x | ∑ i, x i ^ 2 ≤ 1} ∧
    V n 0 = π ^ ((n : ℝ) / 2) / Gamma (n / 2 + 1)

theorem V_astroid : V 2 1 = 3 * π / 8

def ratio (n : ℕ) : ℚ := 3 ^ n / ∏ j ∈ Finset.range n, ((n : ℚ) + 2 * (j + 1))

theorem V_ratio (n : ℕ) : V n 1 / V n 0 = ratio n

theorem ratio_num (n : ℕ) : (ratio n).num = 3 ^ (n / 2)

theorem ratio_values : ratio 1 = 1 ∧ ratio 2 = 3 / 8 ∧ ratio 3 = 3 / 35 ∧ ratio 4 = 9 / 640 ∧
    ratio 5 = 9 / 5005
```

## Remark 3.1 (Readouts of the odd integer 2k+1)

`2k+1` counts the factors in the recurrence `V_n^{(k)}/V_{n-2}^{(k)}`, it is twice the Puiseux exponent at each cusp, and the local cusp constant is `(2/(2k+1))^{2k+1}`.

```lean
-- Volume.lean
theorem V_recurrence (n k : ℕ) : V (n + 2) k / V n k =
    ((2 * k + 1)‼ / 2 ^ k : ℝ) ^ 2 * π /
      ∏ j ∈ Finset.range (2 * k + 1), (((2 * k + 1) * n / 2 : ℝ) + j + 1)
```

```lean
-- Cusp.lean
theorem cusp_puiseux (k : ℕ) :
    Tendsto (fun z : ℂ => |z.im| / (1 - z.re) ^ ((2 * k + 1) / 2 : ℝ))
      (𝓝[lameCurve (p k) \ {1}] 1) (𝓝 (√((2 / (2 * k + 1) : ℝ) ^ (2 * k + 1))))

theorem cusp_constant_tower (k : ℕ) :
    Tendsto (fun z : ℂ => z.im ^ 2 / (1 - z.re) ^ (2 * k + 1)) (𝓝[lameCurve (p k) \ {1}] 1)
      (𝓝 ((2 / (2 * k + 1) : ℝ) ^ (2 * k + 1)))
```

## Proposition 4.1 (Cusp constant 8/27)

Near the cusp `(1,0)`, with `δ = 1 - X`, the astroid satisfies `Y² = 8/27 δ³ + 4/27 δ⁴ + O(δ⁵)` and `Y²/δ³ → 8/27`. The constant arises by three mechanisms: the cubic cover, the envelope degeneration and the boundary critical point. The remark after it: on the higher-dimensional surface with equal ordinates the limit is `8/(27 r²)`.

```lean
-- Curves.lean
def lameCurve (r : ℝ) : Set ℂ := {z | |z.re| ^ r + |z.im| ^ r = 1}

def astroid : Set ℂ := lameCurve (2 / 3)
```

```lean
-- Cusp.lean
theorem cusp_series : (fun z : ℂ => z.im ^ 2 -
    (8 / 27 * (1 - z.re) ^ 3 + 4 / 27 * (1 - z.re) ^ 4)) =O[𝓝[astroid] 1]
      fun z => (1 - z.re) ^ 5

theorem cusp_constant : Tendsto (fun z : ℂ => z.im ^ 2 / (1 - z.re) ^ 3) (𝓝[astroid \ {1}] 1)
    (𝓝 (8 / 27))

theorem cusp_cubic_cover :
    astroid = (fun z : ℂ => (⟨z.re ^ 3, z.im ^ 3⟩ : ℂ)) '' Metric.sphere 0 1 ∧
    Tendsto (fun z : ℂ => (1 - z.re ^ 3) / z.im ^ 2) (𝓝[Metric.sphere 0 1 \ {1}] 1)
      (𝓝 (3 / 2)) ∧
    Tendsto (fun z : ℂ => (z.im ^ 3) ^ 2 / (1 - z.re ^ 3) ^ 3) (𝓝[Metric.sphere 0 1 \ {1}] 1)
      (𝓝 (8 / 27))

theorem cusp_envelope_degeneration :
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y →
      ((F 2 1 (1 - ε) (x, y) = 0 ∧ HasDerivAt (fun s => F 2 1 s (x, y)) 0 (1 - ε)) ↔
        x = (1 - ε) ^ (3 / 2 : ℝ) ∧ y = ε ^ (3 / 2 : ℝ))) ∧
    Tendsto (fun ε : ℝ => ((1 - ε) ^ (3 / 2 : ℝ), ε ^ (3 / 2 : ℝ))) (𝓝[>] 0) (𝓝 (1, 0)) ∧
    Tendsto (fun ε : ℝ => ε / (1 - (1 - ε) ^ (3 / 2 : ℝ))) (𝓝[>] 0) (𝓝 (2 / 3)) ∧
    Tendsto (fun ε : ℝ => (ε ^ (3 / 2 : ℝ)) ^ 2 / (1 - (1 - ε) ^ (3 / 2 : ℝ)) ^ 3) (𝓝[>] 0)
      (𝓝 (8 / 27))

theorem cusp_critical_point :
    (∀ z, laurent 4 z = 1 / 4 * (3 * z + z ^ (-3 : ℤ))) ∧
    laurent 4 '' Metric.sphere 0 1 = astroid ∧
    (∀ z ≠ 0, deriv (laurent 4) z = 3 / 4 * (1 - z ^ (-4 : ℤ)) ∧
      (deriv (laurent 4) z = 0 ↔ z ^ 4 = 1)) ∧
    iteratedDeriv 2 (laurent 4) 1 = 3 ∧ iteratedDeriv 3 (laurent 4) 1 = -15 ∧
    (fun ω : ℝ => 1 - (laurent 4 (Complex.exp (ω * Complex.I))).re - 3 / 2 * ω ^ 2) =O[𝓝 0]
      (fun ω => ω ^ 4) ∧
    (fun ω : ℝ => (laurent 4 (Complex.exp (ω * Complex.I))).im - ω ^ 3) =O[𝓝 0]
      (fun ω => ω ^ 5) ∧
    Tendsto (fun ω : ℝ => (laurent 4 (Complex.exp (ω * Complex.I))).im ^ 2 /
      (1 - (laurent 4 (Complex.exp (ω * Complex.I))).re) ^ 3) (𝓝[≠] 0) (𝓝 (8 / 27))

theorem cusp_equal_ordinates {r : ℕ} (hr : r ≠ 0) :
    Tendsto (fun q : ℝ × (Fin r → ℝ) => (∑ j, q.2 j ^ 2) / (1 - q.1) ^ 3)
      (𝓝[{q | |q.1| ^ (2 / 3 : ℝ) + ∑ j, |q.2 j| ^ (2 / 3 : ℝ) = 1 ∧
        (∀ i j, |q.2 i| = |q.2 j|)} \ {(1, 0)}] (1, 0)) (𝓝 (8 / (27 * r ^ 2) : ℝ))

lemma neBot_cusp {r : ℝ} (hr : 0 < r) : (𝓝[lameCurve r \ {1}] 1).NeBot

lemma neBot_equal_ordinates {r : ℕ} (hr : r ≠ 0) :
    (𝓝[{q : ℝ × (Fin r → ℝ) | |q.1| ^ (2 / 3 : ℝ) + ∑ j, |q.2 j| ^ (2 / 3 : ℝ) = 1 ∧
        (∀ i j, |q.2 i| = |q.2 j|)} \ {(1, 0)}] (1, 0)).NeBot
```

## Proposition 5.1 (Monomial tower), the family

Maclaurin's construction puts `ρ' = ρ^n`, `ω' = nω` in the equation of a circle. The circle `ρ' = cos ω'` gives the sinusoidal spiral `ρ^n = cos nω` (`n ≠ 0`), algebraic exactly when `n` is rational. A circle in general position gives the Cassinoids with `n` foci for positive integers `n`.

```lean
-- Spirals.lean
def maclaurin (n : ℝ) (P : Set (ℝ × ℝ)) : Set ℂ :=
  {z | ∃ ρ ω : ℝ, 0 < ρ ∧ (ρ ^ n, n * ω) ∈ P ∧ z = ρ * exp (ω * I)}

def circlePolar : Set (ℝ × ℝ) := {q | q.1 = Real.cos q.2}

def sinSpiral (n : ℝ) : Set ℂ := maclaurin n circlePolar

theorem sinSpiral_int {n : ℤ} :
    sinSpiral n = {z : ℂ | z ≠ 0 ∧ normSq (z ^ n) = (z ^ n).re}

theorem cassinoid {n : ℕ} (hn : 0 < n) (a : ℂ) (c : ℝ) : {z : ℂ | z ^ n ∈ Metric.sphere (a ^ n) c} =
    {z : ℂ | ∏ ζ ∈ Polynomial.nthRootsFinset n (1 : ℂ), dist z (ζ * a) = c}

theorem cassinoid_foci {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0) :
    ((fun ζ : ℂ => ζ * a) '' (Polynomial.nthRootsFinset n (1 : ℂ) : Set ℂ)).ncard = n
```

```lean
-- AlgebraicSpirals.lean
def IsAlgebraicCurve (S : Set ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

theorem sinSpiral_algebraic_iff {n : ℝ} (hn : n ≠ 0) :
    IsAlgebraicCurve (sinSpiral n) ↔ ∃ q : ℚ, (q : ℝ) = n

theorem sinSpiral_zero : sinSpiral 0 = {0}ᶜ ∧ ¬ IsAlgebraicCurve (sinSpiral 0)
```

```lean
-- TwoTowers.lean
theorem cassinoid_general {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w ≠ 0) (c : ℝ) :
    ∃ F : Finset ℂ, F.card = n ∧ (∀ f, f ∈ F ↔ f ^ n = w) ∧
      {z : ℂ | z ^ n ∈ Metric.sphere w c} = {z : ℂ | ∏ f ∈ F, dist z f = c}
```

## Proposition 5.1 (Monomial tower), the members

The family is closed under inversion, `n ↔ -n`, and contains the line, circle, parabola, equilateral hyperbola, cardioid and lemniscate at `n = -1, 1, -1/2, -2, 1/2, 2`.

```lean
-- Spirals.lean
theorem spiral_inversion (n : ℝ) :
    (fun z : ℂ => (starRingEnd ℂ z)⁻¹) '' sinSpiral n = sinSpiral (-n)

theorem spiral_line : sinSpiral (-1) = {z | z.re = 1}

theorem spiral_circle : sinSpiral 1 = {z | z.re ^ 2 + z.im ^ 2 = z.re} \ {0}

theorem spiral_parabola : sinSpiral (-(1 / 2)) = {z | z.im ^ 2 = 4 * (1 - z.re)}

theorem spiral_hyperbola : sinSpiral (-2) = {z | z.re ^ 2 - z.im ^ 2 = 1}

theorem spiral_cardioid : sinSpiral (1 / 2) =
    {z | (z.re ^ 2 + z.im ^ 2 - z.re / 2) ^ 2 = (z.re ^ 2 + z.im ^ 2) / 4} \ {0}

theorem spiral_lemniscate :
    sinSpiral 2 = {z | (z.re ^ 2 + z.im ^ 2) ^ 2 = z.re ^ 2 - z.im ^ 2} \ {0}
```

## Proposition 5.1 (Monomial tower), Fagnano's angle and the length of a loop

The spiral solves Fagnano's proportional-angle problem: the angle from the radius vector to the tangent is `π/2 + nω`. For `n > 0` one loop has the length `(√π/n) Γ(1/(2n))/Γ(1/2 + 1/(2n))`.

```lean
-- Spirals.lean
noncomputable def spiral (n ω : ℝ) : ℂ :=
  ((Real.cos (n * ω) ^ (1 / n) : ℝ) : ℂ) * exp (ω * I)

theorem sinSpiral_eq_image {n : ℝ} (hn : n ≠ 0) :
    sinSpiral n = spiral n '' {ω | 0 < Real.cos (n * ω)}

theorem hasDerivAt_spiral {n ω : ℝ} (hn : n ≠ 0) (h : 0 < Real.cos (n * ω)) :
    HasDerivAt (spiral n)
      (((Real.cos (n * ω))⁻¹ : ℝ) * (I * exp ((n * ω : ℝ) * I)) * spiral n ω) ω

noncomputable def loopLength (n : ℝ) : ℝ :=
  ∫ ω in (-(π / (2 * n)))..(π / (2 * n)), ‖deriv (spiral n) ω‖

lemma spiral_loop {n : ℝ} (hn : 0 < n) :
    spiral n (-(π / (2 * n))) = 0 ∧ spiral n (π / (2 * n)) = 0

theorem loopLength_eq {n : ℝ} (hn : 0 < n) :
    IntervalIntegrable (fun ω => ‖deriv (spiral n) ω‖) volume (-(π / (2 * n))) (π / (2 * n)) ∧
      loopLength n =
        √π / n * Real.Gamma (1 / (2 * n)) / Real.Gamma (1 / 2 + 1 / (2 * n))
```

## Proposition 5.2 (Laurent two-mode tower)

`w_ν(z) = ((ν-1)z + z^{1-ν})/ν` sends `|z| = 1` onto the `ν`-cusped hypocycloid, and `ν = 4` is the astroid. For `w = az + bz^{1-ν}` with `a, b > 0` the boundary image has cusps if and only if `a = (ν-1)b`. The level `ρ = 3^{-1/4}` of the map for `ν = 4` is the four-petal rose `r = 3/(2·3^{1/4}) cos 2θ`.

```lean
-- Curves.lean
noncomputable def rolling (R r θ : ℝ) : ℂ :=
  (R - r) * exp (θ * I) + r * exp ((θ - R * θ / r : ℝ) * I)

noncomputable def hypocycloid (ν : ℕ) : Set ℂ := Set.range (rolling 1 (1 / ν))

noncomputable def laurent (ν : ℕ) (z : ℂ) : ℂ := ((ν - 1) * z + z ^ (1 - ν : ℤ)) / ν

theorem laurent_image {ν : ℕ} (hν : ν ≠ 0) :
    laurent ν '' Metric.sphere 0 1 = hypocycloid ν

theorem astroid_eq_cubes :
    astroid = (fun z : ℂ => (⟨z.re ^ 3, z.im ^ 3⟩ : ℂ)) '' Metric.sphere 0 1

theorem astroid_eq_hypocycloid : astroid = hypocycloid 4
```

```lean
-- Laurent.lean
def HasCusp (γ : ℝ → ℂ) (θ : ℝ) : Prop :=
  ∃ T : ℂ, T ≠ 0 ∧ Tendsto (fun x => deriv γ x / ‖deriv γ x‖) (𝓝[>] θ) (𝓝 T) ∧
    Tendsto (fun x => deriv γ x / ‖deriv γ x‖) (𝓝[<] θ) (𝓝 (-T))

noncomputable def twoMode (a b : ℝ) (ν : ℕ) (θ : ℝ) : ℂ :=
  a * exp (θ * I) + b * exp (θ * I) ^ (1 - ν : ℤ)

theorem hasCusp_iff {b : ℝ} (hb : 0 < b) {ν : ℕ} (hν : 2 ≤ ν) (θ : ℝ) :
    HasCusp (twoMode ((ν - 1) * b) b ν) θ ↔ exp (θ * I) ^ ν = 1

theorem cusp_criterion {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ν : ℕ} (hν : 2 ≤ ν) :
    (∃ θ, HasCusp (twoMode a b ν) θ) ↔ a = (ν - 1) * b

theorem ncard_cusps {b : ℝ} (hb : 0 < b) {ν : ℕ} (hν : 2 ≤ ν) :
    (twoMode ((ν - 1) * b) b ν '' {θ | HasCusp (twoMode ((ν - 1) * b) b ν) θ}).ncard = ν

theorem hypocycloid_cusps {ν : ℕ} (hν : 2 ≤ ν) :
    twoMode ((ν - 1) * (1 / ν)) (1 / ν) ν = rolling 1 (1 / ν) ∧
      (rolling 1 (1 / ν) '' {θ | HasCusp (rolling 1 (1 / ν)) θ}).ncard = ν

theorem rose_level : laurent 4 '' Metric.sphere 0 (3 ^ (-(1 / 4) : ℝ)) =
    Set.range fun θ : ℝ =>
      ((3 / (2 * 3 ^ (1 / 4 : ℝ)) * Real.cos (2 * θ) : ℝ) : ℂ) * exp (θ * I)
```

## Proposition 5.2, the capacity

The exterior map gives the logarithmic capacity `(ν-1)/ν`, hence `3/4` for the astroid. Chebyshev's constant has the same value.

```lean
-- LogCapacity.lean
noncomputable def logEnergy (μ : Measure ℂ) : ℝ := ∫ q : ℂ × ℂ, Real.log ‖q.1 - q.2‖ ∂μ.prod μ

structure FiniteEnergy (K : Set ℂ) (μ : Measure ℂ) : Prop where
  prob : IsProbabilityMeasure μ
  compl : μ Kᶜ = 0
  singleton : ∀ z, μ {z} = 0
  integrable : Integrable (fun q : ℂ × ℂ => Real.log ‖q.1 - q.2‖) (μ.prod μ)

noncomputable def logCapacity (K : Set ℂ) : ℝ :=
  sSup {x | ∃ μ, FiniteEnergy K μ ∧ x = Real.exp (logEnergy μ)}

theorem logCapacity_hypocycloid {ν : ℕ} (hν : 2 ≤ ν) :
    logCapacity (hypocycloid ν) = ((ν : ℝ) - 1) / ν

theorem logCapacity_astroid : logCapacity astroid = 3 / 4

theorem logCapacity_eq_chebyshevConstant {ν : ℕ} (hν : 2 ≤ ν) :
    logCapacity (hypocycloid ν) = chebyshevConstant (hypocycloid ν)
```

```lean
-- Capacity.lean
noncomputable def chebyshevConstant (K : Set ℂ) : ℝ :=
  sInf {x | ∃ p : ℂ[X], p.Monic ∧ 0 < p.natDegree ∧
    x = (⨆ z : K, ‖p.eval (z : ℂ)‖) ^ (1 / (p.natDegree : ℝ))}

theorem capacity_hypocycloid {ν : ℕ} (hν : 2 ≤ ν) :
    chebyshevConstant (hypocycloid ν) = ((ν : ℝ) - 1) / ν

theorem capacity_astroid : chebyshevConstant astroid = 3 / 4

theorem laurent_injOn {ν : ℕ} (hν : 2 ≤ ν) : InjOn (laurent ν) {z | 1 < ‖z‖}

theorem laurent_div_tendsto {ν : ℕ} (hν : 2 ≤ ν) :
    Tendsto (fun z => laurent ν z / z) (Bornology.cobounded ℂ) (𝓝 (((ν : ℂ) - 1) / ν))
```

## Remark 5.1 (The two towers)

Circles through the origin, pulled back along `z ↦ z^n`, give the sinusoidal spirals; centred circles, pushed forward by the two-mode maps, give the hypocycloids. The cardioid is a common member of the sinusoidal spirals and the epicycloids, and the astroid is the only common member of the Lamé curves and the hypocycloids. The first two statements are `sinSpiral_int` and `laurent_image` above, the last one is Proposition 7.1.

```lean
-- TwoTowers.lean
theorem cardioid_epicycloid :
    insert 0 (sinSpiral (1 / 2)) = (fun z => 1 / 4 - z) '' range (rolling (1 / 4) (-(1 / 4)))
```

## Proposition 5.3 (Skarabäe as two-harmonic pedal)

The pedal of the regular astroid of tangent length `l = 2a` with respect to a point at distance `c` on the cusp-tangent bisector has the polar equation `ρ = a cos 2ω - c cos ω`. It is a sextic with a quadruple point at the pole and cusps at the cyclic points. At `c = 0` it is the four-petal rose.

```lean
-- Pedal.lean
def IsTangentDir (γ : ℝ → ℂ) (φ : ℝ) (T : ℂ) : Prop :=
  T ≠ 0 ∧ Tendsto (fun x => (deriv γ x * starRingEnd ℂ T).im / ‖deriv γ x‖) (𝓝[≠] φ) (𝓝 0)

def pedal (γ : ℝ → ℂ) (P : ℂ) : Set ℂ :=
  {Q | ∃ (φ : ℝ) (T : ℂ), IsTangentDir γ φ T ∧ (∃ t : ℝ, Q = γ φ + t * T) ∧
    ((Q - P) * starRingEnd ℂ T).re = 0}

noncomputable def astroidCurve (l φ : ℝ) : ℂ := ⟨l * Real.cos φ ^ 3, l * Real.sin φ ^ 3⟩

theorem astroid_tangent_length {l : ℝ} (hl : 0 < l) (φ : ℝ) :
    ((l * Real.cos φ : ℝ) : ℂ) =
        astroidCurve l φ + ((l * Real.sin φ ^ 2 : ℝ) : ℂ) * exp ((-φ : ℝ) * I) ∧
      ((l * Real.sin φ : ℝ) : ℂ) * I =
        astroidCurve l φ + ((-(l * Real.cos φ ^ 2) : ℝ) : ℂ) * exp ((-φ : ℝ) * I) ∧
      dist ((l * Real.cos φ : ℝ) : ℂ) (((l * Real.sin φ : ℝ) : ℂ) * I) = l

noncomputable def bisectorPoint (c : ℝ) : ℂ := c * exp ((π / 4 : ℝ) * I)

noncomputable def skarabae (a c : ℝ) : Set ℂ :=
  Set.range fun ω : ℝ => ((a * Real.cos (2 * ω) - c * Real.cos ω : ℝ) : ℂ) * exp (ω * I)

theorem pedal_astroid {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    pedal (astroidCurve (2 * a)) (bisectorPoint c) =
      (fun z => bisectorPoint c + exp ((π / 4 : ℝ) * I) * z) '' skarabae a c

theorem pedal_center {a : ℝ} (ha : a ≠ 0) : pedal (astroidCurve (2 * a)) 0 =
    (fun z => exp ((π / 4 : ℝ) * I) * z) ''
      Set.range fun ω : ℝ => ((a * Real.cos (2 * ω) : ℝ) : ℂ) * exp (ω * I)

theorem skarabae_eq {a : ℝ} (ha : a ≠ 0) (c : ℝ) : skarabae a c =
    {z | (z.re ^ 2 + z.im ^ 2) * (z.re ^ 2 + z.im ^ 2 + c * z.re) ^ 2 =
      a ^ 2 * (z.re ^ 2 - z.im ^ 2) ^ 2}

noncomputable def skarabPoly (a c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  (X 0 ^ 2 + X 1 ^ 2) * (X 0 ^ 2 + X 1 ^ 2 + C c * X 0) ^ 2 - C (a ^ 2) * (X 0 ^ 2 - X 1 ^ 2) ^ 2

lemma skarabae_eq_zeros {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    skarabae a c = {z | MvPolynomial.eval ![z.re, z.im] (skarabPoly a c) = 0}

theorem skarab_totalDegree (a c : ℝ) : (skarabPoly a c).totalDegree = 6

theorem skarab_quadruple {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    (∀ k < 4, homogeneousComponent k (skarabPoly a c) = 0) ∧
      homogeneousComponent 4 (skarabPoly a c) ≠ 0

def skarabHom {R : Type*} [CommRing R] (a c x y z : R) : R :=
  (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2 + c * x * z) ^ 2 - a ^ 2 * z ^ 2 * (x ^ 2 - y ^ 2) ^ 2

theorem skarab_infinity (a c x y : ℂ) :
    skarabHom a c x y 0 = 0 ↔ y = I * x ∨ y = -I * x

theorem skarab_cyclic_cusps {j : ℂ} (hj : j ^ 2 = -1) (a c η z : ℂ) :
    let P : ℂ[X] := skarabHom (C a) (C c) 1 (C j + C η * X) (C z * X)
    P.coeff 0 = 0 ∧ P.coeff 1 = 0 ∧ P.coeff 2 = -(2 * a * z) ^ 2 ∧
      (z = 0 → P.coeff 3 = (2 * j * η) ^ 3)
```

```lean
-- PedalOrder.lean
theorem skarabae_order {a : ℝ} (ha : a ≠ 0) (c : ℝ) : HasOrder (skarabae a c) 6
```

## Lemma 5.4 (Cross-tower morphism)

A sinusoidal spiral of index `n ≠ 0`, of suitable size and from a suitable starting position, rolling on a Ribaucour curve of index `2n-1` keeps its pole on the straight directrix of the latter. The Ribaucour curve of index `m` is the one whose radius of curvature is `2/(m+1)` times its normal up to the directrix. Size and starting position of the spiral have to fit the curve, and the Lean statement says that there are such.

```lean
-- Ribaucour.lean
structure RibaucourArc (β : ℝ → ℂ) (τ : ℝ → ℝ) (m : ℝ) (J : Set ℝ) : Prop where
  tangent : ∀ s ∈ J, HasDerivAt β (exp (τ s * I)) s
  curvature : ∀ s ∈ J, HasDerivAt τ (-((m + 1) / 2 * (Real.cos (τ s) / (β s).im))) s
  height : ∀ s ∈ J, 0 < (β s).im
  normal : ∀ s ∈ J, 0 < Real.cos (τ s)

structure Rolls (γ β : ℝ → ℂ) (ω α : ℝ → ℝ) (p : ℝ → ℂ) (J : Set ℝ) : Prop where
  contact : ∀ s ∈ J, exp (α s * I) * γ (ω s) + p s = β s
  velocity : ∀ s ∈ J, ∃ v, HasDerivAt (fun x => γ (ω x)) v s ∧ HasDerivAt β (exp (α s * I) * v) s

lemma circle_ribaucour : RibaucourArc (fun s => exp ((π / 2 - s : ℝ) * I)) (fun s => -s) 1
    (Ioo (-(π / 2)) (π / 2))

lemma RibaucourArc.first_integral {β : ℝ → ℂ} {τ : ℝ → ℝ} {n : ℝ} {J : Set ℝ}
    (h : RibaucourArc β τ (2 * n - 1) J) (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hne : J.Nonempty) :
    ∃ k, 0 < k ∧ ∀ s ∈ J, Real.cos (τ s) = k * (β s).im ^ n

theorem spiral_rolls_on_ribaucour {β : ℝ → ℂ} {τ : ℝ → ℝ} {n : ℝ} {J : Set ℝ} (hn : n ≠ 0)
    (h : RibaucourArc β τ (2 * n - 1) J) (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hne : J.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∃ (ω α : ℝ → ℝ) (p : ℝ → ℂ), Rolls (fun x => c * spiral n x) β ω α p J ∧
      ∀ s ∈ J, 0 < Real.cos (n * ω s) ∧ (p s).im = 0 ∧ (p s).re = (β s).re
```

## Remark 5.2 (Central force)

For `r^n = cos nω` the inverse radius satisfies `u'' + u = (n+1) u^{2n+1}`, and a force toward the pole that produces the orbit is proportional to `(n+1) r^{-(2n+3)}`. The form `r^{2n-3}` belongs to the reciprocal convention `r^n cos nω = 1`, that is, to the index `-n`.

```lean
-- Spirals.lean
noncomputable def invRadius (n ω : ℝ) : ℝ := (Real.cos (n * ω) ^ (1 / n))⁻¹

theorem binet_spiral {n ω : ℝ} (hn : n ≠ 0) (h : 0 < Real.cos (n * ω)) :
    deriv (deriv (invRadius n)) ω + invRadius n ω = (n + 1) * invRadius n ω ^ (2 * n + 1)

theorem central_force {n h t : ℝ} {ω : ℝ → ℝ} (hn : n ≠ 0)
    (hpos : ∀ᶠ s in 𝓝 t, 0 < Real.cos (n * ω s))
    (hω : ∀ᶠ s in 𝓝 t, HasDerivAt ω (h / (Real.cos (n * ω s) ^ (1 / n)) ^ 2) s) :
    deriv (deriv fun s => spiral n (ω s)) t =
      -(h ^ 2 * (n + 1) * (Real.cos (n * ω t) ^ (1 / n)) ^ (-(2 * n + 3)) : ℝ) *
        exp (ω t * I)
```

```lean
-- TwoTowers.lean
theorem force_on_spiral {n : ℝ} (hn : n ≠ 0) {J : Set ℝ} (hJ : IsOpen J) (hJ' : IsPreconnected J)
    {ω ω' f : ℝ → ℝ} (hpos : ∀ t ∈ J, 0 < Real.cos (n * ω t))
    (hω : ∀ t ∈ J, HasDerivAt ω (ω' t) t) (hω' : DifferentiableOn ℝ ω' J)
    (hf : ∀ t ∈ J, deriv (deriv fun s => spiral n (ω s)) t = f t * exp (ω t * I)) :
    ∃ h : ℝ, ∀ t ∈ J, (Real.cos (n * ω t) ^ (1 / n)) ^ 2 * ω' t = h ∧
      f t = -(h ^ 2 * (n + 1) * (Real.cos (n * ω t) ^ (1 / n)) ^ (-(2 * n + 3)))

theorem reciprocal_convention (n : ℝ) :
    sinSpiral (-n) = {z | ∃ ρ ω : ℝ, 0 < ρ ∧ ρ ^ n * Real.cos (n * ω) = 1 ∧ z = ρ * exp (ω * I)} ∧
      ∀ r : ℝ, r ^ (-(2 * -n + 3)) = r ^ (2 * n - 3)
```

## Lemma 6.1 (Intrinsic ellipse)

With the arc length `s` measured from `φ = π/4`, the regular astroid of tangent length `l` satisfies `ρ² + 4s² = (3l/2)²`. At the cusp `ρ = 0` at a finite arc length.

```lean
-- Intrinsic.lean
noncomputable def curvRadius (γ : ℝ → ℂ) (φ : ℝ) : ℝ :=
  ‖deriv γ φ‖ ^ 3 / |(starRingEnd ℂ (deriv γ φ) * deriv (deriv γ) φ).im|

noncomputable def arcLength (γ : ℝ → ℂ) (φ₀ φ : ℝ) : ℝ := ∫ x in φ₀..φ, ‖deriv γ x‖

theorem astroid_rho_s {l : ℝ} (hl : 0 < l) {φ : ℝ} (hφ : φ ∈ Ioo 0 (π / 2)) :
    curvRadius (astroidCurve l) φ = 3 * l / 2 * Real.sin (2 * φ) ∧
      arcLength (astroidCurve l) (π / 4) φ = -(3 * l / 4) * Real.cos (2 * φ)

theorem intrinsic_ellipse {l : ℝ} (hl : 0 < l) {φ : ℝ} (hφ : φ ∈ Ioo 0 (π / 2)) :
    curvRadius (astroidCurve l) φ ^ 2 + 4 * arcLength (astroidCurve l) (π / 4) φ ^ 2 =
      (3 * l / 2) ^ 2

theorem intrinsic_locus {l : ℝ} (hl : 0 < l) :
    (fun φ => (curvRadius (astroidCurve l) φ, arcLength (astroidCurve l) (π / 4) φ)) ''
      Ioo 0 (π / 2) =
        {q : ℝ × ℝ | 0 < q.1 ∧ (q.1 / (3 * l / 2)) ^ 2 + (q.2 / (3 * l / 4)) ^ 2 = 1}

theorem intrinsic_cusp {l : ℝ} (hl : 0 < l) :
    Tendsto (curvRadius (astroidCurve l)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (arcLength (astroidCurve l) (π / 4)) (𝓝[>] 0) (𝓝 (-(3 * l / 4)))
```

## Theorem 6.2 (Cesàro trichotomy), the intrinsic curve

For `ρ² = as² + bs + c` with `a < 0` and `b² > 4ac` the intrinsic curve is an ellipse. For `a < 0` every real curve with this natural equation has `b² > 4ac`. For `a > 0`, `b² ≠ 4ac` it is a hyperbola.

```lean
-- IntrinsicConic.lean
theorem intrinsic_conic {a b c : ℝ} (ha : a < 0) :
    (4 * a * c < b ^ 2 → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      {q : ℝ × ℝ | q.1 ^ 2 = a * q.2 ^ 2 + b * q.2 + c} =
        {q | (q.1 / A) ^ 2 + ((q.2 + b / (2 * a)) / B) ^ 2 = 1}) ∧
    (b ^ 2 = 4 * a * c → {q : ℝ × ℝ | q.1 ^ 2 = a * q.2 ^ 2 + b * q.2 + c} =
      {(0, -(b / (2 * a)))}) ∧
    (b ^ 2 < 4 * a * c → {q : ℝ × ℝ | q.1 ^ 2 = a * q.2 ^ 2 + b * q.2 + c} = ∅)

theorem intrinsic_empty : {q : ℝ × ℝ | q.1 ^ 2 = -1 * q.2 ^ 2 + 0 * q.2 + -1} = ∅

theorem intrinsic_hyperbola {a b c : ℝ} (ha : 0 < a) :
    (b ^ 2 < 4 * a * c → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      {q : ℝ × ℝ | q.1 ^ 2 = a * q.2 ^ 2 + b * q.2 + c} =
        {q | (q.1 / A) ^ 2 - ((q.2 + b / (2 * a)) / B) ^ 2 = 1}) ∧
    (4 * a * c < b ^ 2 → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      {q : ℝ × ℝ | q.1 ^ 2 = a * q.2 ^ 2 + b * q.2 + c} =
        {q | ((q.2 + b / (2 * a)) / B) ^ 2 - (q.1 / A) ^ 2 = 1}) ∧
    (b ^ 2 = 4 * a * c → {q : ℝ × ℝ | q.1 ^ 2 = a * q.2 ^ 2 + b * q.2 + c} =
      {q | q.1 = √a * (q.2 + b / (2 * a)) ∨ q.1 = -(√a * (q.2 + b / (2 * a)))})
```

## Theorem 6.2 (Cesàro trichotomy), the curves

The curve is an epicycloid for `-1 < a < 0`, a cycloid for `a = -1`, a hypocycloid for `a < -1`, the involute of a circle for `a = 0`, `b ≠ 0`, a para- or hyperzykloide for `a > 0`, `b² ≠ 4ac`, and a logarithmic spiral for `a > 0`, `b² = 4ac`.

```lean
-- NaturalCurves.lean
noncomputable def cycloid (r x : ℝ) : ℂ := ⟨r * (x - Real.sin x), r * (1 - Real.cos x)⟩

noncomputable def circleInvolute (k x : ℝ) : ℂ := k * exp (x * I) - (k * x : ℝ) * (I * exp (x * I))

noncomputable def logSpiral (A x : ℝ) : ℂ := (Real.exp (A * x) : ℝ) * exp (x * I)

noncomputable def pseudoCycloid₁ (α β x : ℝ) : ℂ :=
  (α * Real.cosh (α * x) + β * Real.sinh (α * x) * I) * exp ((-β * x : ℝ) * I)

noncomputable def pseudoCycloid₂ (α β x : ℝ) : ℂ :=
  (α * Real.sinh (α * x) + β * Real.cosh (α * x) * I) * exp ((-β * x : ℝ) * I)
```

```lean
-- Cesaro.lean
structure NaturalArc (γ : ℝ → ℂ) (J : Set ℝ) (a b c : ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 γ J
  speed : ∀ s ∈ J, ‖deriv γ s‖ = 1
  pos : ∀ s ∈ J, 0 < curvRadius γ s
  radius : ∀ s ∈ J, curvRadius γ s ^ 2 = a * s ^ 2 + b * s + c

def IsArcOf (γ : ℝ → ℂ) (J : Set ℝ) (m : ℝ → ℂ) : Prop :=
  ∃ (e : ℂ ≃ᵢ ℂ) (θ : ℝ → ℝ), (∀ s ∈ J, DifferentiableAt ℝ θ s ∧ deriv θ s ≠ 0) ∧
    ∀ s ∈ J, γ s = e (m (θ s))
```

```lean
-- Trichotomy.lean
def Classified (m : ℝ → ℂ) (J : Set ℝ) (a b c : ℝ) : Prop :=
  (∃ θ : ℝ → ℝ, NaturalArc (fun s => m (θ s)) J a b c) ∧
    ∀ γ, NaturalArc γ J a b c → IsArcOf γ J m

theorem cesaro_trichotomy {a b c : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hne : J.Nonempty) (hq : ∀ s ∈ J, 0 < a * s ^ 2 + b * s + c) :
    (a < 0 → 4 * a * c < b ^ 2) ∧
    (-1 < a → a < 0 → ∃ R r : ℝ, 0 < R ∧ 0 < r ∧ a = -(R / (R + 2 * r)) ^ 2 ∧
      Classified (rolling R (-r)) J a b c) ∧
    (a = -1 → ∃ r : ℝ, 0 < r ∧ Classified (cycloid r) J a b c) ∧
    (a < -1 → ∃ R r : ℝ, 0 < r ∧ 2 * r < R ∧ a = -(R / (R - 2 * r)) ^ 2 ∧
      Classified (rolling R r) J a b c) ∧
    (a = 0 → b ≠ 0 → ∃ k : ℝ, 0 < k ∧ Classified (circleInvolute k) J a b c) ∧
    (0 < a → 4 * a * c < b ^ 2 → ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      Classified (pseudoCycloid₁ α β) J a b c) ∧
    (0 < a → b ^ 2 < 4 * a * c → ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      Classified (pseudoCycloid₂ α β) J a b c) ∧
    (0 < a → b ^ 2 = 4 * a * c → ∃ A : ℝ, 0 < A ∧ Classified (logSpiral A) J a b c)
```

## Theorem 6.2, natural equations of the named curves

The same equations, computed for whole arcs of each curve, with the constants.

```lean
-- NaturalCurves.lean
theorem rolling_natural {R r x : ℝ} (hR : R ≠ 0) (hr : r ≠ 0) (hRr : R ≠ r) (hR2 : R - 2 * r ≠ 0)
    (hx : R / (2 * r) * x ∈ Ioo 0 π) :
    curvRadius (rolling R r) x ^ 2 =
      -(R / (R - 2 * r)) ^ 2 * arcLength (rolling R r) (π * r / R) x ^ 2 +
        (4 * r * (R - r) / (R - 2 * r)) ^ 2

lemma epicycloid_index {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    -1 < -(R / (R - 2 * -r)) ^ 2 ∧ -(R / (R - 2 * -r)) ^ 2 < 0

lemma hypocycloid_index {R r : ℝ} (hr : 0 < r) (hrR : r < R) (h2 : R - 2 * r ≠ 0) :
    -(R / (R - 2 * r)) ^ 2 < -1

theorem cycloid_natural {r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo 0 (2 * π)) :
    curvRadius (cycloid r) x ^ 2 = -arcLength (cycloid r) π x ^ 2 + 16 * r ^ 2

theorem circleInvolute_natural {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    curvRadius (circleInvolute k) x ^ 2 = 2 * k * arcLength (circleInvolute k) 0 x

theorem logSpiral_natural {A : ℝ} (hA : 0 < A) (x₀ x : ℝ) : curvRadius (logSpiral A) x ^ 2 =
    A ^ 2 * (arcLength (logSpiral A) x₀ x + √(A ^ 2 + 1) / A * Real.exp (A * x₀)) ^ 2

theorem pseudoCycloid₁_natural {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    curvRadius (pseudoCycloid₁ α β) x ^ 2 =
      (α / β) ^ 2 * (arcLength (pseudoCycloid₁ α β) 0 x + (α ^ 2 + β ^ 2) / α) ^ 2 -
        ((α ^ 2 + β ^ 2) / β) ^ 2

theorem pseudoCycloid₂_natural {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    curvRadius (pseudoCycloid₂ α β) x ^ 2 =
      (α / β) ^ 2 * arcLength (pseudoCycloid₂ α β) 0 x ^ 2 + ((α ^ 2 + β ^ 2) / β) ^ 2
```

```lean
-- Cesaro.lean
lemma NaturalArc.arcLength_eq {γ : ℝ → ℂ} {J : Set ℝ} {a b c : ℝ} (h : NaturalArc γ J a b c)
    (hJ : J.OrdConnected) {s₀ s : ℝ} (h0 : s₀ ∈ J) (hs : s ∈ J) : arcLength γ s₀ s = s - s₀

theorem NaturalArc.congruent {γ₁ γ₂ : ℝ → ℂ} {J : Set ℝ} {a b c : ℝ} (hJ : IsOpen J)
    (hJc : J.OrdConnected) (h₁ : NaturalArc γ₁ J a b c) (h₂ : NaturalArc γ₂ J a b c) :
    ∃ e : ℂ ≃ᵢ ℂ, ∀ s ∈ J, γ₁ s = e (γ₂ s)
```

## Theorem 6.2, the rolling circle of complex radius

The para- and hyperzykloiden are generated by rolling a circle of complex radius, with the modulus of the rolling radius equal to the modulus of the centre distance.

```lean
-- ComplexRolling.lean
noncomputable def complexRolling (R r χ θ : ℂ) : ℂ × ℂ :=
  ((R - r) * cos (θ + χ) + r * cos ((1 - R / r) * θ + χ),
    (R - r) * sin (θ + χ) + r * sin ((1 - R / r) * θ + χ))

lemma complexRolling_real (R r θ : ℝ) :
    complexRolling R r 0 θ = (((rolling R r θ).re : ℂ), ((rolling R r θ).im : ℂ))

theorem complexRolling_one {α β : ℝ} (hα : 0 < α) (x : ℝ) :
    complexRolling (2 * α) (α + β * I) 0 (I * (α + β * I) * x) =
        (((2 * pseudoCycloid₁ α β x).re : ℂ), ((2 * pseudoCycloid₁ α β x).im : ℂ)) ∧
      ‖(α + β * I : ℂ)‖ = ‖(2 * α - (α + β * I) : ℂ)‖

theorem complexRolling_two {α β : ℝ} (hα : 0 < α) (x : ℝ) :
    complexRolling (2 * (I * α)) (I * (α + β * I)) (π / 2 - π * (α + β * I) / (2 * α))
        (I * (α + β * I) * x + π * (α + β * I) / (2 * α)) =
        (((2 * pseudoCycloid₂ α β x).re : ℂ), ((2 * pseudoCycloid₂ α β x).im : ℂ)) ∧
      ‖(I * (α + β * I) : ℂ)‖ = ‖(2 * (I * α) - I * (α + β * I) : ℂ)‖
```

## Proposition 6.3 (Parastroids and offset), the offset

Offsetting at distance `a` acts by `ρ ↦ ρ + a` and `s ↦ s + aφ`, so for `a ≠ 0` the intrinsic ellipse does not go to a conic.

```lean
-- Parallel.lean
def lineAt (φ d : ℝ) : Set ℂ := {z | (z * exp ((-φ : ℝ) * I)).re = d}

noncomputable def supportCurve (h : ℝ → ℝ) (φ : ℝ) : ℂ :=
  ((h φ : ℝ) + (deriv h φ : ℝ) * I) * exp (φ * I)

noncomputable def supportRadius (h : ℝ → ℝ) (φ : ℝ) : ℝ := h φ + deriv (deriv h) φ

noncomputable def supportLength (h : ℝ → ℝ) (φ₀ φ : ℝ) : ℝ := ∫ x in φ₀..φ, supportRadius h x

lemma hasDerivAt_supportCurve {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (φ : ℝ) :
    HasDerivAt (supportCurve h) (supportRadius h φ * (I * exp (φ * I))) φ

theorem offset {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (a φ₀ φ : ℝ) :
    supportCurve (fun x => h x + a) φ = supportCurve h φ + a * exp (φ * I) ∧
      supportRadius (fun x => h x + a) φ = supportRadius h φ + a ∧
      supportLength (fun x => h x + a) φ₀ φ = supportLength h φ₀ φ + a * (φ - φ₀)

noncomputable def offsetSupport (l a φ : ℝ) : ℝ := l / 2 * Real.sin (2 * φ) + a

theorem supportCurve_astroid (l φ : ℝ) :
    supportCurve (offsetSupport l 0) φ = astroidCurve l (π / 2 - φ)

theorem offset_rho_s (l a φ : ℝ) :
    supportRadius (offsetSupport l a) φ = -(3 * l / 2) * Real.sin (2 * φ) + a ∧
      supportLength (offsetSupport l a) (π / 4) φ =
        3 * l / 4 * Real.cos (2 * φ) + a * (φ - π / 4)

theorem offset_not_conic {l a : ℝ} (hl : l ≠ 0) (ha : a ≠ 0) {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) {A B C D E F : ℝ}
    (h : ∀ φ ∈ U, A * (supportRadius (offsetSupport l 0) φ + a) ^ 2 +
      B * (supportRadius (offsetSupport l 0) φ + a) *
        (supportLength (offsetSupport l 0) (π / 4) φ + a * φ) +
      C * (supportLength (offsetSupport l 0) (π / 4) φ + a * φ) ^ 2 +
      D * (supportRadius (offsetSupport l 0) φ + a) +
      E * (supportLength (offsetSupport l 0) (π / 4) φ + a * φ) + F = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0
```

## Proposition 6.3, oblique astroids

The parallel curve of a regular astroid of tangent length `l` is an oblique astroid for `0 < |a| < l/2` and otherwise a Parastroide.

```lean
-- Parallel.lean
def IsSlidingEnvelope (h : ℝ → ℝ) (ψ₁ ψ₂ L : ℝ) : Prop :=
  (∀ φ, ∃ t₁ t₂ : ℝ, (t₁ * exp (ψ₁ * I) : ℂ) ∈ lineAt φ (h φ) ∧
    (t₂ * exp (ψ₂ * I) : ℂ) ∈ lineAt φ (h φ) ∧
      dist (t₁ * exp (ψ₁ * I) : ℂ) (t₂ * exp (ψ₂ * I)) = L) ∧
  ∀ t₁ t₂ : ℝ, dist (t₁ * exp (ψ₁ * I) : ℂ) (t₂ * exp (ψ₂ * I)) = L →
    ∃ φ, (t₁ * exp (ψ₁ * I) : ℂ) ∈ lineAt φ (h φ) ∧ (t₂ * exp (ψ₂ * I) : ℂ) ∈ lineAt φ (h φ)

def IsAstroid (h : ℝ → ℝ) : Prop :=
  ∃ ψ₁ ψ₂ L : ℝ, Real.sin (ψ₁ - ψ₂) ≠ 0 ∧ 0 < L ∧ IsSlidingEnvelope h ψ₁ ψ₂ L

theorem offset_sliding {l a β : ℝ} (hl : 0 < l) (hβ : Real.cos (2 * β) = 2 * a / l)
    (hs : 0 < Real.sin (2 * β)) :
    IsSlidingEnvelope (offsetSupport l a) (π / 4 + β) (π / 4 - β) (l * Real.sin (2 * β))

theorem offset_isAstroid_iff {l : ℝ} (hl : 0 < l) (a : ℝ) :
    IsAstroid (offsetSupport l a) ↔ |a| < l / 2

theorem oblique_angle {l a ψ₁ ψ₂ L : ℝ} (hl : 0 < l) (hψ : Real.sin (ψ₁ - ψ₂) ≠ 0)
    (h : IsSlidingEnvelope (offsetSupport l a) ψ₁ ψ₂ L) : Real.cos (ψ₁ - ψ₂) = 0 ↔ a = 0
```

## Proposition 6.3, the order

The parallel curve has order 12 and consists of two congruent curves of order 6, the offsets by `a` and `-a`.

```lean
-- Parallel.lean
theorem offset_congruent (l a : ℝ) :
    range (supportCurve (offsetSupport l (-a))) =
      (fun z => I * z) '' range (supportCurve (offsetSupport l a))

def sextic {R : Type*} [CommRing R] (l a x y : R) : R :=
  (3 * l ^ 2 + 4 * a ^ 2 - 3 * (x ^ 2 + y ^ 2)) ^ 3 -
    (18 * a * l ^ 2 - 8 * a ^ 3 + 9 * a * (x ^ 2 + y ^ 2) - 27 * l * x * y) ^ 2

theorem offset_sextic (l a φ : ℝ) :
    3 * l ^ 2 + 4 * a ^ 2 - 3 * ((supportCurve (offsetSupport l a) φ).re ^ 2 +
        (supportCurve (offsetSupport l a) φ).im ^ 2) =
      supportRadius (offsetSupport l a) φ ^ 2 ∧
    18 * a * l ^ 2 - 8 * a ^ 3 + 9 * a * ((supportCurve (offsetSupport l a) φ).re ^ 2 +
        (supportCurve (offsetSupport l a) φ).im ^ 2) - 27 * l *
        (supportCurve (offsetSupport l a) φ).re * (supportCurve (offsetSupport l a) φ).im =
      supportRadius (offsetSupport l a) φ ^ 3 ∧
    sextic l a (supportCurve (offsetSupport l a) φ).re (supportCurve (offsetSupport l a) φ).im
      = 0
```

```lean
-- ParallelOrder.lean
def HasOrder (S : Set ℂ) (d : ℕ) : Prop :=
  IsLeast {k | ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree = k ∧
    ∀ z ∈ S, eval ![z.re, z.im] P = 0} d

theorem offset_order {l : ℝ} (hl : l ≠ 0) (a : ℝ) :
    HasOrder (range (supportCurve (offsetSupport l a))) 6

theorem parallel_order {l a : ℝ} (hl : l ≠ 0) (ha : a ≠ 0) :
    HasOrder (range (supportCurve (offsetSupport l a)) ∪
      range (supportCurve (offsetSupport l (-a)))) 12
```

## Proposition 6.3, the branches

Each of the two curves belongs partly to the outer and partly to the inner branch.

```lean
-- Parallel.lean
theorem offset_branches {l a φ : ℝ} (hl : 0 < l) (ha : 0 < a) (h1 : a < l * |Real.sin φ| ^ 3)
    (h2 : a < l * |Real.cos φ| ^ 3) :
    let G : ℂ → ℝ := fun z => |z.re| ^ (2 / 3 : ℝ) + |z.im| ^ (2 / 3 : ℝ)
    (0 < Real.sin (2 * φ) → l ^ (2 / 3 : ℝ) < G (supportCurve (offsetSupport l a) φ) ∧
        G (supportCurve (offsetSupport l (-a)) φ) < l ^ (2 / 3 : ℝ)) ∧
      (Real.sin (2 * φ) < 0 → G (supportCurve (offsetSupport l a) φ) < l ^ (2 / 3 : ℝ) ∧
        l ^ (2 / 3 : ℝ) < G (supportCurve (offsetSupport l (-a)) φ))
```

## Remark 6.1 (Krause's chart)

In arc length `s` and contingency angle `ε` the clothoid is `s² = 2aε` and the circle involute is `aε² = 2s`.

```lean
-- Contingency.lean
noncomputable def contingency (γ : ℝ → ℂ) (x₀ x : ℝ) : ℝ :=
  ∫ y in x₀..x, ‖deriv γ y‖ / curvRadius γ y

theorem clothoid_contingency {v : ℝ} (hv : 0 < v) :
    arcLength clothoid 0 v ^ 2 = 2 * (1 / π) * contingency clothoid 0 v

theorem circleInvolute_contingency {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    k * contingency (circleInvolute k) 0 x ^ 2 = 2 * arcLength (circleInvolute k) 0 x
```

## Remark 6.2 (Support function and constant width)

With `h = h₊ + h₋`, `h₊` holds the even harmonics and `h₋` the odd ones. The curve is centrally symmetric exactly when `h₋ = 0` and has constant width `w` exactly when `2h₊ = w`. Both together give a circle. The astroid has no odd part and no constant term.

```lean
-- Width.lean
noncomputable def evenPart (h : ℝ → ℝ) (φ : ℝ) : ℝ := (h φ + h (φ + π)) / 2

noncomputable def oddPart (h : ℝ → ℝ) (φ : ℝ) : ℝ := (h φ - h (φ + π)) / 2

noncomputable def coeff (h : ℝ → ℝ) (n : ℤ) : ℂ :=
  1 / (2 * π) * ∫ φ in (0 : ℝ)..2 * π, (h φ : ℂ) * exp (-(n * φ * I))

theorem coeff_parts {h : ℝ → ℝ} (hh : Continuous h) (hp : Function.Periodic h (2 * π)) (n : ℤ) :
    coeff (evenPart h) n = (if Even n then coeff h n else 0) ∧
      coeff (oddPart h) n = (if Even n then 0 else coeff h n)

def tangentLines (h : ℝ → ℝ) : Set (Set ℂ) := range fun φ => lineAt φ (h φ)

theorem symmetric_iff {h : ℝ → ℝ} (hp : Function.Periodic h (2 * π)) :
    (fun L => (fun z => -z) '' L) '' tangentLines h = tangentLines h ↔ ∀ φ, oddPart h φ = 0

noncomputable def widthAt (h : ℝ → ℝ) (φ : ℝ) : ℝ := h φ - -h (φ + π)

theorem constantWidth_iff (h : ℝ → ℝ) (w : ℝ) :
    (∀ φ, widthAt h φ = w) ↔ ∀ φ, 2 * evenPart h φ = w

theorem symmetric_constantWidth {h : ℝ → ℝ} {w : ℝ} (h1 : ∀ φ, oddPart h φ = 0)
    (h2 : ∀ φ, 2 * evenPart h φ = w) :
    range (supportCurve h) = {z | ‖z‖ = |w / 2|}

theorem constantWidth_parts {h : ℝ → ℝ} {w : ℝ} (h2 : ∀ φ, 2 * evenPart h φ = w) (φ : ℝ) :
    h φ = w / 2 + oddPart h φ

theorem astroid_harmonics (l : ℝ) :
    (∀ φ, oddPart (offsetSupport l 0) φ = 0) ∧ coeff (offsetSupport l 0) 0 = 0 ∧
      ∀ φ : ℝ, (offsetSupport l 0 φ : ℂ) =
        l / (4 * I) * exp (2 * φ * I) - l / (4 * I) * exp (-(2 * φ * I))

theorem support_le {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hp : Function.Periodic h (2 * π))
    (hρ : ∀ φ, 0 ≤ supportRadius h φ) (φ ψ : ℝ) :
    (supportCurve h ψ * exp ((-φ : ℝ) * I)).re ≤ h φ

theorem convex_symmetric_iff {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hp : Function.Periodic h (2 * π))
    (hρ : ∀ φ, 0 ≤ supportRadius h φ) :
    (fun z => -z) '' range (supportCurve h) = range (supportCurve h) ↔
      ∀ φ, oddPart h φ = 0

theorem convex_width {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hp : Function.Periodic h (2 * π))
    (hρ : ∀ φ, 0 ≤ supportRadius h φ) (φ : ℝ) :
    sSup ((fun z => (z * exp ((-φ : ℝ) * I)).re) '' range (supportCurve h)) -
      sInf ((fun z => (z * exp ((-φ : ℝ) * I)).re) '' range (supportCurve h)) =
        2 * evenPart h φ
```

## Proposition 7.1 (Lamé ∩ hypocycloid)

Among the curves `|x|^p + |y|^p = 1` and the regular hypocycloids, up to similarity, the regular astroid is the unique common member. The symmetry group of the Lamé curve with `p ≠ 2` is `D_4`, that of the `ν`-cusped hypocycloid is `D_ν`.

```lean
-- Uniqueness.lean
def symmetryGroup (S : Set ℂ) : Subgroup (ℂ ≃ᵢ ℂ) where
  carrier := {e | e '' S = S}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [IsometryEquiv.coe_mul, Set.image_comp, hb, ha]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    conv_lhs => rw [← ha]
    rw [← Set.image_comp, ← IsometryEquiv.coe_mul, inv_mul_cancel, IsometryEquiv.coe_one,
      Set.image_id]

noncomputable def dihedralHom (n : ℕ) [NeZero n] : DihedralGroup n →* (ℂ ≃ᵢ ℂ) :=
  MonoidHom.mk' (fun g => match g with
    | .r i => (rotation (ZMod.toCircle i)).toIsometryEquiv
    | .sr i => conjLIE.toIsometryEquiv * (rotation (ZMod.toCircle i)).toIsometryEquiv) (by
      have h1 : ∀ (i : ZMod n) (z : ℂ), (rotation (ZMod.toCircle i)).toIsometryEquiv z =
        (ZMod.toCircle i : ℂ) * z := fun i z => rfl
      have h2 : ∀ z : ℂ, conjLIE.toIsometryEquiv z = (starRingEnd ℂ) z := fun z => rfl
      have h3 : ∀ i j : ZMod n, (ZMod.toCircle (i - j) : ℂ) =
          ZMod.toCircle i * (starRingEnd ℂ) (ZMod.toCircle j) := fun i j => by
        rw [AddChar.map_sub_eq_div, Circle.coe_div, div_eq_mul_inv, ← Circle.coe_inv,
          Circle.coe_inv_eq_conj]
      have h4 : ∀ i j : ZMod n, (ZMod.toCircle (i + j) : ℂ) = ZMod.toCircle i * ZMod.toCircle j :=
        fun i j => by rw [AddChar.map_add_eq_mul, Circle.coe_mul]
      rintro (i | i) (j | j) <;> ext z
      · simp only [DihedralGroup.r_mul_r, IsometryEquiv.coe_mul, Function.comp, h1, h4]; ring
      · simp only [DihedralGroup.r_mul_sr, IsometryEquiv.coe_mul, Function.comp, h1, h2, h3,
          map_mul, conj_conj]; ring
      · simp only [DihedralGroup.sr_mul_r, IsometryEquiv.coe_mul, Function.comp, h1, h2, h4,
          map_mul]; ring
      · simp only [DihedralGroup.sr_mul_sr, IsometryEquiv.coe_mul, Function.comp, h1, h2, h3,
          map_mul, conj_conj]; ring)

theorem dihedralHom_injective (n : ℕ) [NeZero n] : Function.Injective (dihedralHom n)

theorem hypocycloid_symmetryGroup {ν : ℕ} [NeZero ν] (hν : 3 ≤ ν) :
    symmetryGroup (hypocycloid ν) = (dihedralHom ν).range

theorem lame_symmetryGroup {r : ℝ} (hr : 0 < r) (hr2 : r ≠ 2) :
    symmetryGroup (lameCurve r) = (dihedralHom 4).range

theorem circle_symmetry (a : Circle) :
    lameCurve 2 = Metric.sphere 0 1 ∧
      (rotation a).toIsometryEquiv ∈ symmetryGroup (lameCurve 2)

def Similar (S T : Set ℂ) : Prop :=
  ∃ (e : ℂ ≃ᵢ ℂ) (c : ℝ), 0 < c ∧ S = (fun z => (c : ℂ) * e z) '' T

theorem unique_common {r : ℝ} (hr : 0 < r) {ν : ℕ} (hν : 3 ≤ ν)
    (h : Similar (lameCurve r) (hypocycloid ν)) : r = 2 / 3 ∧ ν = 4

theorem similar_iff {r : ℝ} (hr : 0 < r) {ν : ℕ} (hν : 3 ≤ ν) :
    Similar (lameCurve r) (hypocycloid ν) ↔ r = 2 / 3 ∧ ν = 4

def lameCurveNeg (r : ℝ) : Set ℂ := {z | z ∈ lameCurve r ∧ z.re ≠ 0 ∧ z.im ≠ 0}

theorem not_similar_of_neg {r : ℝ} (hr : r < 0) {ν : ℕ} (hν : 3 ≤ ν) :
    ¬ Similar (lameCurveNeg r) (hypocycloid ν)
```

```lean
-- LameSymmetry.lean
theorem lame_symmetryGroup_neg {r : ℝ} (hr : r < 0) :
    symmetryGroup (lameCurveNeg r) = (dihedralHom 4).range
```

## Proposition 7.2 (Lamé arithmetic), the order and the count

For index `m = p/q` in lowest terms the order is `pq` for `m > 0` and `2pq` for `m < 0`; a quadratic transformation connects `m` and `-m`. The number of species of order `n` with `k` distinct prime factors is `2^k` for odd `n`, `3·2^{k-1}` for `n` simply even, `2^{k+1}` for `n` multiply even.

```lean
-- LameOrder.lean
def lameBranch (r : ℝ) : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re ^ r + z.im ^ r = 1}
```

```lean
-- Species.lean
def lameOrder (m : ℚ) : ℕ := if 0 < m then m.num.natAbs * m.den else 2 * (m.num.natAbs * m.den)
```

```lean
-- LameOrder.lean
theorem lame_order {m : ℚ} (hm : m ≠ 0) : HasOrder (lameBranch m) (lameOrder m)

theorem lame_reciprocal (r : ℝ) :
    (fun z : ℂ => (⟨z.re⁻¹, z.im⁻¹⟩ : ℂ)) '' lameBranch r = lameBranch (-r)
```

```lean
-- Species.lean
def species (n : ℕ) : Set ℚ := {m | m ≠ 0 ∧ lameOrder m = n}

def coprimePairs (N : ℕ) : Finset (ℕ × ℕ) := {x ∈ N.divisorsAntidiagonal | Nat.Coprime x.1 x.2}

theorem card_coprimePairs {N : ℕ} (hN : N ≠ 0) :
    (coprimePairs N).card = 2 ^ N.primeFactors.card

theorem species_card {n : ℕ} (hn : n ≠ 0) :
    (n % 2 = 1 → (species n).ncard = 2 ^ n.primeFactors.card) ∧
    (n % 4 = 2 → (species n).ncard = 3 * 2 ^ (n.primeFactors.card - 1)) ∧
    (n % 4 = 0 → (species n).ncard = 2 ^ (n.primeFactors.card + 1))

theorem lameOrder_astroid : lameOrder (2 / 3) = 6
```

```lean
-- LameOrder.lean
theorem mem_species_iff {m : ℚ} {n : ℕ} : m ∈ species n ↔ m ≠ 0 ∧ HasOrder (lameBranch m) n

theorem species_number {n : ℕ} (hn : n ≠ 0) :
    (n % 2 = 1 → {m : ℚ | m ≠ 0 ∧ HasOrder (lameBranch m) n}.ncard = 2 ^ n.primeFactors.card) ∧
    (n % 4 = 2 →
      {m : ℚ | m ≠ 0 ∧ HasOrder (lameBranch m) n}.ncard = 3 * 2 ^ (n.primeFactors.card - 1)) ∧
    (n % 4 = 0 →
      {m : ℚ | m ≠ 0 ∧ HasOrder (lameBranch m) n}.ncard = 2 ^ (n.primeFactors.card + 1))
```

## Proposition 7.2 (Lamé arithmetic), the symmetry axes

Apart from the line, the circle and the hyperbola (`m = 1, 2, -1`) the curve has four symmetry axes when `p` is even and one otherwise.

```lean
-- LameSymmetry.lean
def IsReflection (e : ℂ ≃ᵢ ℂ) : Prop :=
  ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z, e z = b + a ^ 2 * (starRingEnd ℂ) (z - b)

def axisReflections (S : Set ℂ) : Set (ℂ ≃ᵢ ℂ) := {e | e ∈ symmetryGroup S ∧ IsReflection e}

def realLame (m : ℚ) (ε : ℝ) : Set ℂ :=
  {z | (m < 0 → z.re ≠ 0 ∧ z.im ≠ 0) ∧
    ∃ A B : ℝ, A ^ m.den = z.re ^ m.num ∧ B ^ m.den = z.im ^ m.num ∧ A + ε * B = 1}

theorem realLame_even {m : ℚ} (h : Even m.num) (hm : m ≠ 0) :
    realLame m 1 = if 0 < m then lameCurve m else lameCurveNeg m

theorem lame_axes_even {m : ℚ} (h : Even m.num) (hm : m ≠ 0) (hm2 : m ≠ 2) :
    (axisReflections (realLame m 1)).ncard = 4
```

```lean
-- LameAxes.lean
def lameReal (m : ℚ) : Set ℂ := realLame m 1 ∪ {z | m < 0 ∧ z = 0}

theorem lame_axis_odd {m : ℚ} (hp : Odd m.num) (hm1 : m ≠ 1) (hm2 : m ≠ -1) :
    ∃ e, axisReflections (lameReal m) = {e} ∧ ∀ z : ℂ, e z = ⟨z.im, z.re⟩
```

## Remark 7.1 (The minus family)

The family `x^m - y^m = 1`, `m = p/q` in lowest terms, is the plus family again when `p` is odd: for odd `q` replace `y` by `-y`, for even `q` the two equations define the same curve. When `p` is even it is a different curve: `x^m, y^m ≥ 0`, and the exchange of the axes does not preserve it.

```lean
-- LameSymmetry.lean
theorem minus_family_odd {m : ℚ} (hp : Odd m.num) (hq : Odd m.den) :
    realLame m (-1) = (starRingEnd ℂ) '' realLame m 1

theorem minus_family_even_den {m : ℚ} (hq : Even m.den) : realLame m (-1) = realLame m 1

theorem minus_family_even_num {m : ℚ} (hp : Even m.num) (hm : m ≠ 0) :
    (∀ z ∈ realLame m (-1), |z.re| ^ (m : ℝ) = 1 + |z.im| ^ (m : ℝ)) ∧
      (∀ z ∈ realLame m (-1), (⟨z.im, z.re⟩ : ℂ) ∉ realLame m (-1)) ∧
        realLame m (-1) ≠ realLame m 1
```

## Remark 7.1 (The minus family), the trinomial curves

Over `ℂ` and for an integer index `m ≥ 1` a diagonal change of the coordinates carries `∑ (x_i/a_i)^m = 0` to the Fermat curve. The hypocycloid with three cusps is trinomial in the barycentric coordinates of its cusps, with the exponent `-1/2`: it is the set of the points with coordinates `X, Y, Z ≥ 0` and `X²Y² + Y²Z² + Z²X² = 2XYZ(X + Y + Z)`, and away from the cusps this is `±X^{-1/2} ± Y^{-1/2} ± Z^{-1/2} = 0` for a suitable choice of the signs.

```lean
-- Trinomial.lean
theorem trinomial_fermat {m : ℕ} (hm : 0 < m) {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ d : Fin 3 → ℂ, (∀ i, d i ≠ 0) ∧ ∀ x : Fin 3 → ℂ,
      ((x 0 / a) ^ m + (x 1 / b) ^ m + (x 2 / c) ^ m = 0 ↔
        (d 0 * x 0) ^ m + (d 1 * x 1) ^ m = (d 2 * x 2) ^ m)

noncomputable def bary (j : Fin 3) (z : ℂ) : ℝ :=
  1 / 3 + 2 / 3 * (z.re * Real.cos (2 * π * j / 3) + z.im * Real.sin (2 * π * j / 3))

theorem bary_sum (z : ℂ) : bary 0 z + bary 1 z + bary 2 z = 1

lemma bary_inj {z w : ℂ} (h : ∀ j, bary j z = bary j w) : z = w

theorem bary_cusp (i j : Fin 3) :
    bary j (exp ((2 * π * i / 3 : ℝ) * I)) = if i = j then 1 else 0

theorem hypocycloid_three_iff (z : ℂ) : z ∈ hypocycloid 3 ↔ (∀ j, 0 ≤ bary j z) ∧
    bary 0 z ^ 2 * bary 1 z ^ 2 + bary 1 z ^ 2 * bary 2 z ^ 2 + bary 2 z ^ 2 * bary 0 z ^ 2 =
      2 * bary 0 z * bary 1 z * bary 2 z * (bary 0 z + bary 1 z + bary 2 z)

theorem hypocycloid_three_trinomial {z : ℂ} (hz : ∀ j, 0 < bary j z) :
    z ∈ hypocycloid 3 ↔ ∃ ε : Fin 3 → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ε 0 * bary 0 z ^ (-(1 / 2) : ℝ) + ε 1 * bary 1 z ^ (-(1 / 2) : ℝ) +
        ε 2 * bary 2 z ^ (-(1 / 2) : ℝ) = 0
```

## Remark 7.1 (The minus family), an orbiform

The curve with the support function `c + b cos 3φ` has the constant width `2c`. It is convex exactly for `8|b| ≤ c`, and its evolute is the hypocycloid with three cusps, enlarged by `9b`.

```lean
-- Trinomial.lean
noncomputable def orbiSupport (c b φ : ℝ) : ℝ := c + b * Real.cos (3 * φ)

theorem orbiSupport_radius (c b φ : ℝ) :
    supportRadius (orbiSupport c b) φ = c - 8 * b * Real.cos (3 * φ)

theorem orbiSupport_width (c b : ℝ) : (∀ φ, widthAt (orbiSupport c b) φ = 2 * c) ∧
    ((∀ φ, 0 ≤ supportRadius (orbiSupport c b) φ) ↔ 8 * |b| ≤ c)

noncomputable def evoluteAt (h : ℝ → ℝ) (φ : ℝ) : ℂ :=
  supportCurve h φ - supportRadius h φ * exp (φ * I)

theorem hasDerivAt_evoluteAt {h : ℝ → ℝ} (hh : ContDiff ℝ 3 h) (φ : ℝ) :
    HasDerivAt (evoluteAt h) (-(deriv (supportRadius h) φ : ℝ) * exp (φ * I)) φ

theorem orbiform_evolute (c b : ℝ) :
    (∀ φ, evoluteAt (orbiSupport c b) φ = 9 * b * rolling 1 (1 / (3 : ℕ)) (-(2 * φ))) ∧
      range (evoluteAt (orbiSupport c b)) = (fun z : ℂ => 9 * b * z) '' hypocycloid 3
```

## Proposition 8.1 (Separation principle), the Mordell integral

`J₊(b,t) = ∫₀^∞ e^{-πtx²-πbx} dx`, and `∫ e^{-πtx²-2πux}/cosh πx dx = 2 ∑ (-1)^n (J₊(2n+1+2u,t) + J₊(2n+1-2u,t))`.

```lean
-- Chamber.lean
noncomputable def Jplus (b t : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), cexp (-π * t * x ^ 2 - π * b * x)

noncomputable def mordell (t u : ℂ) (x : ℝ) : ℂ :=
  cexp (-π * t * x ^ 2 - 2 * π * u * x) / Complex.cosh (π * x)

def Admissible (t u : ℂ) : Prop := 0 < t.re ∨ 0 ≤ t.re ∧ |u.re| < 1 / 2

theorem chamber_sum {t u : ℂ} (h : Admissible t u) :
    Tendsto (fun N : ℕ => 2 * ∑ n ∈ Finset.range N,
      (-1) ^ n * (Jplus (2 * n + 1 + 2 * u) t + Jplus (2 * n + 1 - 2 * u) t)) atTop
      (𝓝 (∫ x : ℝ, cexp (-π * t * x ^ 2 - 2 * π * u * x) / Complex.cosh (π * x)))
```

## Proposition 8.1 (Separation principle), the coefficients

`J₊(b,t) = 1/(2√t) ∑ (-1)^n/Γ(n/2+1) (√π/(2√t))^n b^n`. For algebraic `t` the coefficient of `b^n` is a nonzero algebraic multiple of `π^⌊n/2⌋`, algebraic for `n = 0, 1` and transcendental for `n ≥ 2`. The cusp expansion of the astroid lies in `ℚ⟦δ⟧`. So none of its coefficients equals a coefficient of the chamber expansion past the linear term.

```lean
-- Separation.lean
noncomputable def chamberCoeff (t : ℝ) (n : ℕ) : ℝ :=
  1 / (2 * √t) * ((-1) ^ n / Real.Gamma (n / 2 + 1) * (√π / (2 * √t)) ^ n)

theorem Jplus_hasSum {t : ℝ} (ht : 0 < t) (b : ℂ) :
    HasSum (fun n => (chamberCoeff t n : ℂ) * b ^ n) (Jplus b t)

theorem chamberCoeff_algebraic {t : ℝ} (ht : 0 < t) (halg : IsAlgebraic ℚ t) (n : ℕ) :
    ∃ a : ℝ, IsAlgebraic ℚ a ∧ a ≠ 0 ∧ chamberCoeff t n = a * π ^ (n / 2)

theorem chamberCoeff_low {t : ℝ} (ht : 0 < t) (halg : IsAlgebraic ℚ t) :
    IsAlgebraic ℚ (chamberCoeff t 0) ∧ IsAlgebraic ℚ (chamberCoeff t 1)

theorem chamberCoeff_transcendental {t : ℝ} (ht : 0 < t)
    (halg : IsAlgebraic ℚ t) {n : ℕ} (hn : 2 ≤ n) : Transcendental ℚ (chamberCoeff t n)

noncomputable def cuspSeries : PowerSeries ℚ :=
  (1 - PowerSeries.mk fun n => (-1) ^ n * Ring.choose (2 / 3 : ℚ) n) ^ 3

theorem cuspSeries_hasSum {δ : ℝ} (hδ : |δ| < 1) :
    HasSum (fun n => ((PowerSeries.coeff n cuspSeries : ℚ) : ℝ) * δ ^ n)
      ((1 - (1 - δ) ^ (2 / 3 : ℝ)) ^ 3)

theorem cuspSeries_coeff : PowerSeries.coeff 0 cuspSeries = 0 ∧ PowerSeries.coeff 1 cuspSeries = 0 ∧
    PowerSeries.coeff 2 cuspSeries = 0 ∧ PowerSeries.coeff 3 cuspSeries = 8 / 27 ∧
    PowerSeries.coeff 4 cuspSeries = 4 / 27

theorem separation {t : ℝ} (ht : 0 < t) (halg : IsAlgebraic ℚ t) (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    ((PowerSeries.coeff m cuspSeries : ℚ) : ℝ) ≠ chamberCoeff t n
```

```lean
-- Pi.lean
theorem transcendental_pi : Transcendental ℚ π
```

## Proposition 8.2 (Panalgebraic boundary), the class

The panalgebraic class consists of the integral curves of irreducible equations `F(x, y, y') = 0` with polynomial coefficients. Algebraic curves belong to it, and so does the graph of the lemniscatic sine, `y'² = 1 - y⁴`.

```lean
-- Panalgebraic.lean
def Panalgebraic (y : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ x ∈ Ioo a b, DifferentiableAt ℝ y x) ∧ ∃ F : MvPolynomial (Fin 3) ℝ, Irreducible F ∧
    ∀ x ∈ Ioo a b, eval ![x, y x, deriv y x] F = 0

theorem panalgebraic_of_ne_zero {y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hy : AnalyticOnNhd ℝ y (Ioo a b)) {F : MvPolynomial (Fin 3) ℝ} (hF : F ≠ 0)
    (h : ∀ x ∈ Ioo a b, eval ![x, y x, deriv y x] F = 0) : Panalgebraic y a b
```

```lean
-- PanalgebraicExamples.lean
theorem panalgebraic_of_algebraic {y : ℝ → ℝ} {a b : ℝ}
    (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x) {P : MvPolynomial (Fin 2) ℝ} (hP : Irreducible P)
    (h : ∀ x ∈ Ioo a b, eval ![x, y x] P = 0) : Panalgebraic y a b

theorem panalgebraic_of_lemniscate_eq {y : ℝ → ℝ} {a b : ℝ}
    (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x)
    (h : ∀ x ∈ Ioo a b, deriv y x ^ 2 = 1 - y x ^ 4) : Panalgebraic y a b

noncomputable def lemniscateArc (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (√(1 - s ^ 4))⁻¹

noncomputable def lemniscateSin : ℝ → ℝ := Function.invFunOn lemniscateArc (Ioo (-1) 1)

theorem hasDerivAt_lemniscateSin {x : ℝ} (hx : x ∈ lemniscateArc '' Ioo (-1) 1) :
    HasDerivAt lemniscateSin √(1 - lemniscateSin x ^ 4) x

theorem panalgebraic_lemniscateSin {a b : ℝ} (h : Ioo a b ⊆ lemniscateArc '' Ioo (-1) 1) :
    Panalgebraic lemniscateSin a b
```

## Proposition 8.2 (Panalgebraic boundary), four of the exceptions

The Mercator–Sumner lines that are not straight, the equal-resistance catenary, the hypertrigonometric *Lemniskatrix* `sinh y = cos x` and the addition/subtraction-logarithmic curves are not panalgebraic, on any interval. The Mercator–Sumner lines are the images of the circles of the sphere on Mercator's map. A circle around a pole has the image `y = const`, which is panalgebraic. A meridian has the image `x = const`, which is not a graph over the `x`-axis.

```lean
-- PanalgebraicExceptions.lean
theorem not_panalgebraic_of_cosh_cos {α β γ x₀ s a b : ℝ} {y : ℝ → ℝ} (hab : a < b) (hγ : γ ≠ 0)
    (hs : 0 < s) (h : ∀ x ∈ Ioo a b,
      α * Real.exp (y x / s) + β * Real.exp (-(y x / s)) = γ * Real.cos ((x - x₀) / s)) :
    ¬ Panalgebraic y a b

theorem not_panalgebraic_lemniskatrix {a b : ℝ} {y : ℝ → ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioo a b, Real.sinh (y x) = Real.cos x) : ¬ Panalgebraic y a b

theorem not_panalgebraic_catenary {a b s : ℝ} (hab : a < b) (hs : 0 < s)
    (h : ∀ x ∈ Ioo a b, 0 < Real.cos (x / s)) :
    ¬ Panalgebraic (fun x => -s * Real.log (Real.cos (x / s))) a b

noncomputable def mercator (φ : ℝ) : ℝ := Real.log (Real.tan (Real.pi / 4 + φ / 2))

theorem not_panalgebraic_sumner {δ ζ x₀ a b : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    (hδ : Real.cos δ ≠ 0) (hφ : ∀ x ∈ Ioo a b, φ x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (h : ∀ x ∈ Ioo a b, Real.cos ζ =
      Real.sin δ * Real.sin (φ x) + Real.cos δ * Real.cos (φ x) * Real.cos (x - x₀)) :
    ¬ Panalgebraic (fun x => mercator (φ x)) a b

theorem panalgebraic_sumner_pole {δ ζ x₀ a b : ℝ} {φ : ℝ → ℝ} (hδ : Real.cos δ = 0)
    (hφ : ∀ x ∈ Ioo a b, φ x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (h : ∀ x ∈ Ioo a b, Real.cos ζ =
      Real.sin δ * Real.sin (φ x) + Real.cos δ * Real.cos (φ x) * Real.cos (x - x₀)) :
    Panalgebraic (fun x => mercator (φ x)) a b

theorem not_panalgebraic_of_exp_exp {p q r l k a b : ℝ} {y : ℝ → ℝ} (hab : a < b) (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (hl : l ≠ 0) (hk : k ≠ 0)
    (h : ∀ x ∈ Ioo a b, p * Real.exp (l * x) + q * Real.exp (k * y x) = r) :
    ¬ Panalgebraic y a b

theorem not_panalgebraic_gauss_log {B u v m a b : ℝ} (hab : a < b) (hB : 0 < B) (hB1 : B ≠ 1)
    (hu : u ≠ 0) (hv : v ≠ 0) (hm : m ≠ 0) (h : ∀ x ∈ Ioo a b, 0 < u + v * B ^ (m * x)) :
    ¬ Panalgebraic (fun x => Real.logb B (u + v * B ^ (m * x))) a b
```

```lean
-- Panalgebraic.lean
lemma eval_coeff_eqOn {n : ℕ} {U V : Set ℂ} (hU : IsPreconnected U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hVn : V.Nonempty) {c : ℂ} (hc : c ≠ 0) (hVc : ∀ z ∈ V, z + c ∈ V) {s : ℂ → Fin n → ℂ}
    (hs : ∀ i, AnalyticOnNhd ℂ (fun z => s z i) U) (hsc : ∀ z ∈ V, s (z + c) = s z)
    {F : MvPolynomial (Fin (n + 1)) ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (h : ∃ᶠ z in 𝓝[≠] z₀, eval (Fin.cons z (s z) : Fin (n + 1) → ℂ) F = 0) (i : ℕ) :
    ∀ z ∈ U, eval (s z) ((finSuccEquiv ℂ n F).coeff i) = 0

lemma eq_zero_of_periodic {U : Set ℂ} (hU : IsPreconnected U) (hUo : IsOpen U) {c : ℂ}
    (hc : c ≠ 0) (hUc : ∀ z ∈ U, z + c ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hfc : ∀ z ∈ U, f (z + c) = f z) (hinf : (f '' U).Infinite) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {H : MvPolynomial (Fin 2) ℂ} (h : ∃ᶠ z in 𝓝[≠] z₀, eval ![z, f z] H = 0) : H = 0
```

## Proposition 8.2 (Panalgebraic boundary), the clothoid

The clothoid `P(v) = ∫₀^v e^{iπs²/2} ds` (`clothoid`, printed under Lemma 8.3) is not panalgebraic, in any position and of any size, on any interval. It follows from the statement that `∫ e`, `∫ e⁻¹` and `e = exp(iπs²/2)` satisfy no polynomial relation, even with coefficients that are polynomials in `s`. `relVal P Q e s G` is the value of the relation with the coefficients `G` at the parameter `s`. In the last two statements `P Q e : ℝ → ℂ` and `c l : ℂ` are arbitrary.

```lean
-- PanalgebraicClothoid.lean
theorem not_panalgebraic_clothoid {y σ : ℝ → ℝ} {a b : ℝ} {z₀ κ : ℂ} (hab : a < b) (hκ : κ ≠ 0)
    (hσ : ContinuousOn σ (Ioo a b))
    (h : ∀ x ∈ Ioo a b, z₀ + κ * clothoid (σ x) = x + y x * Complex.I) : ¬ Panalgebraic y a b

abbrev Expo : Type := ℕ × ℕ × ℤ

noncomputable def relVal (P Q e : ℝ → ℂ) (s : ℝ) : (Expo →₀ ℂ[X]) →+ ℂ :=
  Finsupp.liftAddHom fun m =>
    { toFun := fun p => p.eval (s : ℂ) * P s ^ m.1 * Q s ^ m.2.1 * e s ^ m.2.2
      map_zero' := by simp
      map_add' := fun p q => by rw [eval_add]; ring }

lemma relVal_single (P Q e : ℝ → ℂ) (s : ℝ) (m : Expo) (p : ℂ[X]) :
    relVal P Q e s (Finsupp.single m p) =
      p.eval (s : ℂ) * P s ^ m.1 * Q s ^ m.2.1 * e s ^ m.2.2

theorem relation_eq_zero (hc : c ≠ 0) (hl : l ≠ 0) (hP : ∀ s, HasDerivAt P (l * e s) s)
    (hQ : ∀ s, HasDerivAt Q (l * (e s)⁻¹) s) (he : ∀ s, HasDerivAt e (c * s * e s) s)
    (he0 : ∀ s, e s ≠ 0) {a b : ℝ} (hab : a < b) (G : Expo →₀ ℂ[X])
    (hG : ∀ s ∈ Ioo a b, relVal P Q e s G = 0) : G = 0

theorem polynomial_eq_zero (hc : c ≠ 0) (hl : l ≠ 0) (hP : ∀ s, HasDerivAt P (l * e s) s)
    (hQ : ∀ s, HasDerivAt Q (l * (e s)⁻¹) s) (he : ∀ s, HasDerivAt e (c * s * e s) s)
    (he0 : ∀ s, e s ≠ 0) {a b : ℝ} (hab : a < b) {H : MvPolynomial (Fin 3) ℂ}
    (hH : ∀ s ∈ Ioo a b, MvPolynomial.eval ![P s, Q s, e s] H = 0) : H = 0
```

## Lemma 8.3 (Clothoid kernel)

Let `P(v) = ∫₀^v e^{iπσ²/2} dσ` and `P_∞ = (1+i)/2`. For `b, y > 0` and `v = b/√(2y)`, the continuation of `J₊` to the imaginary axis is `J₊(b, iy) = (-i/√(2y)) e^{-iπv²/2} (P_∞ - P(v))`.

```lean
-- Clothoid.lean
noncomputable def clothoid (v : ℝ) : ℂ := ∫ σ in (0 : ℝ)..v, cexp (I * π * σ ^ 2 / 2)

noncomputable def clothoidInf : ℂ := (1 + I) / 2

def halfPlane : Set ℂ := {t | 0 < t.re}

theorem Jplus_continuation {b : ℝ} (hb : 0 < b) (y : ℝ) :
    IntegrableOn (fun x : ℝ => cexp (-π * (I * y) * x ^ 2 - π * b * x)) (Ioi 0) ∧
      Tendsto (Jplus b) (𝓝[halfPlane] (I * y)) (𝓝 (Jplus b (I * y)))

theorem clothoid_kernel {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    Jplus b (I * y) = -I / √(2 * y) * cexp (-I * π * (b / √(2 * y)) ^ 2 / 2) *
      (clothoidInf - clothoid (b / √(2 * y)))

theorem tendsto_clothoid : Tendsto clothoid atTop (𝓝 clothoidInf)

theorem hasDerivAt_clothoid (v : ℝ) :
    HasDerivAt clothoid (cexp (I * π * v ^ 2 / 2)) v ∧ ‖cexp (I * π * (v : ℂ) ^ 2 / 2)‖ = 1
```

## Before Proposition 8.4, the Euler curve by its radius of curvature, and the existence of its arcs

The Euler curve is the curve whose radius of curvature `R` is proportional to `ρ²`. From `R = ρ²/k` with `k > 0` we get the equation `p = a log(ρ/c)` with `a = k` or `a = -k` (`isEulerArc_of_curvRadius`, for a curve with a continuous second derivative). The equation gives `R = ρ²/|a|` at the points where `ρ' ≠ 0` and the second derivative exists (`IsEulerArc.curvRadius_eq`). `curvRadius` is printed under Lemma 6.1. So Proposition 8.4 holds for the curve in this form (`euler_curve_of_curvRadius`). Arcs with `ρ` not constant exist for all `a` and `c > 0`, with a parameter and as graphs: with the parameter `t = log(ρ/c)` the equation says `sin μ = a t e^{-t}/c`, and the polar angle is an integral of `tan μ`.

```lean
-- EulerArcs.lean
theorem isEulerArc_of_curvRadius {γ : ℝ → ℂ} {α β k : ℝ} (hk : 0 < k)
    (hγ : ContDiffOn ℝ 2 γ (Ioo α β)) (hd : ∀ s ∈ Ioo α β, deriv γ s ≠ 0)
    (h0 : ∀ s ∈ Ioo α β, γ s ≠ 0) (hR : ∀ s ∈ Ioo α β, curvRadius γ s = ‖γ s‖ ^ 2 / k) :
    ∃ a c : ℝ, (a = k ∨ a = -k) ∧ 0 < c ∧ IsEulerArc a c γ α β

theorem IsEulerArc.curvRadius_eq {γ : ℝ → ℂ} {a c α β s : ℝ} (hc : 0 < c)
    (h : IsEulerArc a c γ α β) (hs : s ∈ Ioo α β) (h2 : DifferentiableAt ℝ (deriv γ) s)
    (hρ : (starRingEnd ℂ (γ s) * deriv γ s).re ≠ 0) : curvRadius γ s = ‖γ s‖ ^ 2 / |a|

theorem euler_curve_of_curvRadius {γ : ℝ → ℂ} {α β k : ℝ} (hk : 0 < k)
    (hγ : ContDiffOn ℝ 2 γ (Ioo α β)) (hd : ∀ s ∈ Ioo α β, deriv γ s ≠ 0)
    (h0 : ∀ s ∈ Ioo α β, γ s ≠ 0) (hR : ∀ s ∈ Ioo α β, curvRadius γ s = ‖γ s‖ ^ 2 / k)
    (hρ : ¬ ∃ r, ∀ s ∈ Ioo α β, ‖γ s‖ = r) :
    ¬ ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ ∀ s ∈ Ioo α β, (deriv γ s).re ≠ 0 →
      MvPolynomial.eval ![(γ s).re, (γ s).im, (deriv γ s).im / (deriv γ s).re] F = 0

noncomputable def eulerSin (a c t : ℝ) : ℝ := a * t * Real.exp (-t) / c

theorem exists_eulerArc {a c α β t₀ : ℝ} (hc : 0 < c)
    (h : ∀ t ∈ Ioo α β, |eulerSin a c t| < 1) (ht₀ : t₀ ∈ Ioo α β) (ω₀ : ℝ) :
    ∃ γ : ℝ → ℂ, IsEulerArc a c γ α β ∧
      γ t₀ = c * Real.exp t₀ * Complex.exp (ω₀ * Complex.I) ∧ ∀ t ∈ Ioo α β,
        ‖γ t‖ = c * Real.exp t ∧ HasDerivAt γ
          (γ t * (1 + ((eulerSin a c t / √(1 - eulerSin a c t ^ 2) : ℝ) : ℂ) * Complex.I)) t

theorem exists_euler_curve (a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ (γ : ℝ → ℂ) (α β : ℝ), α < β ∧
    IsEulerArc a c γ α β ∧ ¬ ∃ r, ∀ s ∈ Ioo α β, ‖γ s‖ = r

theorem exists_euler_graph (a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ (y : ℝ → ℝ) (α β : ℝ), α < β ∧
    (∀ x ∈ Ioo α β, DifferentiableAt ℝ y x) ∧
    (∀ x ∈ Ioo α β, (x * deriv y x - y x) / √(1 + deriv y x ^ 2) =
      a * Real.log (√(x ^ 2 + y x ^ 2) / c)) ∧
    ¬ ∃ r, ∀ x ∈ Ioo α β, √(x ^ 2 + y x ^ 2) = r
```

## Proposition 8.4 (The Euler curve is not panalgebraic)

Let `a ≠ 0` and `c > 0`, and take an arc of the curve `p = a log(ρ/c)` on which `ρ` is not constant. No polynomial `F ≠ 0` in three variables satisfies `F(x, y, y') = 0` along this arc. Here `ρ` is the distance from the origin, and `p = ρ sin μ` is the signed distance of the tangent, with the angle `μ` from the radius to the tangent (`tangentDist_eq`). In `euler_curve` the arc is a curve `γ : ℝ → ℂ` with any parameter, `γ' ≠ 0`, and `y' = dy/dx` is used where the tangent is not vertical. In `euler_curve_graph` and `not_panalgebraic_euler` it is a graph `y = y(x)`, and `p = (x y' - y)/√(1 + y'²)`. Only differentiability is assumed, not that `y'` is continuous. `euler_curve_complex` allows complex coefficients.

```lean
-- EulerCurve.lean
noncomputable def tangentDist (γ : ℝ → ℂ) (s : ℝ) : ℝ :=
  (starRingEnd ℂ (γ s) * deriv γ s).im / ‖deriv γ s‖

structure IsEulerArc (a c : ℝ) (γ : ℝ → ℂ) (α β : ℝ) : Prop where
  differentiableAt : ∀ s ∈ Ioo α β, DifferentiableAt ℝ γ s
  deriv_ne_zero : ∀ s ∈ Ioo α β, deriv γ s ≠ 0
  ne_zero : ∀ s ∈ Ioo α β, γ s ≠ 0
  equation : ∀ s ∈ Ioo α β, tangentDist γ s = a * Real.log (‖γ s‖ / c)

theorem tangentDist_eq {γ : ℝ → ℂ} {s : ℝ} (h : γ s ≠ 0) :
    tangentDist γ s = ‖γ s‖ * Real.sin (Complex.arg (deriv γ s / γ s))

theorem euler_curve {a c α β : ℝ} {γ : ℝ → ℂ} (ha : a ≠ 0) (hc : 0 < c)
    (h : IsEulerArc a c γ α β) (hρ : ¬ ∃ r, ∀ s ∈ Ioo α β, ‖γ s‖ = r) :
    ¬ ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ ∀ s ∈ Ioo α β, (deriv γ s).re ≠ 0 →
      MvPolynomial.eval ![(γ s).re, (γ s).im, (deriv γ s).im / (deriv γ s).re] F = 0

theorem euler_curve_complex {a c α β : ℝ} {γ : ℝ → ℂ} (ha : a ≠ 0) (hc : 0 < c)
    (h : IsEulerArc a c γ α β) (hρ : ¬ ∃ r, ∀ s ∈ Ioo α β, ‖γ s‖ = r) :
    ¬ ∃ F : MvPolynomial (Fin 3) ℂ, F ≠ 0 ∧ ∀ s ∈ Ioo α β, (deriv γ s).re ≠ 0 →
      MvPolynomial.eval ![((γ s).re : ℂ), ((γ s).im : ℂ),
        (((deriv γ s).im / (deriv γ s).re : ℝ) : ℂ)] F = 0

theorem euler_curve_graph {a c α β : ℝ} {y : ℝ → ℝ} (ha : a ≠ 0) (hc : 0 < c)
    (hy : ∀ x ∈ Ioo α β, DifferentiableAt ℝ y x)
    (h : ∀ x ∈ Ioo α β, (x * deriv y x - y x) / √(1 + deriv y x ^ 2) =
      a * Real.log (√(x ^ 2 + y x ^ 2) / c))
    (hρ : ¬ ∃ r, ∀ x ∈ Ioo α β, √(x ^ 2 + y x ^ 2) = r) :
    ¬ ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧
      ∀ x ∈ Ioo α β, MvPolynomial.eval ![x, y x, deriv y x] F = 0

theorem not_panalgebraic_euler {a c α β : ℝ} {y : ℝ → ℝ} (ha : a ≠ 0) (hc : 0 < c)
    (h : ∀ x ∈ Ioo α β, (x * deriv y x - y x) / √(1 + deriv y x ^ 2) =
      a * Real.log (√(x ^ 2 + y x ^ 2) / c))
    (hρ : ¬ ∃ r, ∀ x ∈ Ioo α β, √(x ^ 2 + y x ^ 2) = r) : ¬ Panalgebraic y α β
```

## Proposition 8.4 (The Euler curve is not panalgebraic), the algebra of the proof

Let `t = log(ρ/c)`, `z = e^{iμ}` and `e = e^{iω}` with the polar angle `ω`, and let `'` be `d/dt`. Then `z' = (1/t - 1) z f` and `e' = f e` with `f = (z² - 1)/(z² + 1)`, and `z - 1/z = k t e^{-t}` with `k = 2ia/c`. So `t`, `z` and `e` are algebraically independent on every interval on which `t` and `z² + 1` have no zeros (`eval₃_eq_zero`; there the parameter `x` is arbitrary and `δ = dt/dx ≠ 0`). The main step is that `g' = n f g` has no solution `g = A/B ≠ 0` in `ℂ(t, z)` for `n ≠ 0` (`eq_zero_of_eulerDer`). `eulerDer` is the derivation `A ↦ t (z² + 1) A'` of `ℂ[z][t]`, and `eval₃ t z e` is the value of a polynomial in `ℂ[z][t][e]`.

```lean
-- EulerRelation.lean
noncomputable def eulerDer : Derivation ℂ ℂ[X][X] ℂ[X][X] :=
  (X * C (X ^ 2 + 1) : ℂ[X][X]) • derivative'.restrictScalars ℂ +
    ((1 - X) * C (X * (X ^ 2 - 1)) : ℂ[X][X]) • coeffDer derivative'

noncomputable def eval₃ (t z e : ℂ) : ℂ[X][X][X] →+* ℂ := eval₂RingHom (evalEvalRingHom z t) e

lemma eq_zero_of_eulerDer {A B : ℂ[X][X]} {n : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : B * eulerDer A - A * eulerDer B = C (C n * (X ^ 2 - 1)) * X * (A * B)) : n = 0

lemma eq_zero_of_evalEval {k : ℂ} (hk : k ≠ 0) {τ : ℝ → ℝ} {z : ℝ → ℂ} {τ' x₁ : ℝ}
    (hτ : HasDerivAt τ τ' x₁) (hτ' : τ' ≠ 0)
    (hz : ∀ᶠ x in 𝓝 x₁, z x ^ 2 = k * τ x * Complex.exp (-τ x) * z x + 1) {A : ℂ[X][X]}
    (hA : ∀ᶠ x in 𝓝 x₁, A.evalEval (z x) (τ x) = 0) : A = 0

theorem eval₃_eq_zero {k : ℂ} (hk : k ≠ 0) {τ δ : ℝ → ℝ} {z e : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hδ : ∀ x ∈ Ioo a b, δ x ≠ 0) (hτ0 : ∀ x ∈ Ioo a b, τ x ≠ 0) (he0 : ∀ x ∈ Ioo a b, e x ≠ 0)
    (hz0 : ∀ x ∈ Ioo a b, z x ^ 2 + 1 ≠ 0) (hτ : ∀ x ∈ Ioo a b, HasDerivAt τ (δ x) x)
    (hz : ∀ x ∈ Ioo a b, HasDerivAt z
      (δ x * ((1 - τ x) * (z x * (z x ^ 2 - 1))) / (τ x * (z x ^ 2 + 1))) x)
    (he : ∀ x ∈ Ioo a b, HasDerivAt e (δ x * ((z x ^ 2 - 1) * e x) / (z x ^ 2 + 1)) x)
    (hk' : ∀ x ∈ Ioo a b, z x ^ 2 = k * τ x * Complex.exp (-τ x) * z x + 1) (H : ℂ[X][X][X])
    (hH : ∀ x ∈ Ioo a b, eval₃ (τ x) (z x) (e x) H = 0) : H = 0
```

## Remark 8.1 (The clothoid)

The clothoid has the natural equation `Rs = a²`, and its asymptotic point has the coordinates `1/2` (`tendsto_clothoid` above).

```lean
-- Contingency.lean
theorem clothoid_natural {v : ℝ} (hv : 0 < v) :
    arcLength clothoid 0 v = v ∧ curvRadius clothoid v * arcLength clothoid 0 v = 1 / π
```
