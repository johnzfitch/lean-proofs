# Polynomial-Coefficient Continued Fractions of the NAK Trinity: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`nak-continued-fractions`](https://github.com/johnzfitch/nak-continued-fractions). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## The fractions and their convergents

The truncations of a continued fraction, evaluated as written, and the numerators and denominators from the three-term recurrence. The two agree when no inner denominator is zero.

```lean
-- Approx.lean
noncomputable def tail (x β : ℕ → ℂ) : ℕ → ℕ → ℂ
  | n, 0 => x n
  | n, k + 1 => x n + β n / tail x β (n + 1) k

noncomputable def approx (x β : ℕ → ℂ) (N : ℕ) : ℂ := 1 / tail x β 0 N

noncomputable def jfrac (h : ℂ) (d β : ℕ → ℂ) (N : ℕ) : ℂ :=
  h / tail d (fun n => -β (n + 1)) 0 N

def num {K : Type*} [CommRing K] (x β : ℕ → K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | n + 2 => x (n + 1) * num x β (n + 1) + β n * num x β n

def den {K : Type*} [CommRing K] (x β : ℕ → K) : ℕ → K
  | 0 => 1
  | 1 => x 0
  | n + 2 => x (n + 1) * den x β (n + 1) + β n * den x β n

lemma jfrac_eq (h : ℂ) (d β : ℕ → ℂ) (N : ℕ) :
    jfrac h d β N = h * approx d (fun n => -β (n + 1)) N

theorem approx_eq (N : ℕ) (h : ∀ j < N, tail x β (j + 1) (N - 1 - j) ≠ 0) :
    approx x β N = num x β (N + 1) / den x β (N + 1)
```

## Equations (A), (K), (N) and (1): the symbols

`T̃_{3/2}(ξ) = |Γ(3/4+iξ)|²/Γ(3/2)`, `c(s,k) = π 2^{2-2s} Γ(2s-1)/(Γ(s+k/2)Γ(s-k/2))` and `c^raw_{3/2}(ξ) = Γ(3/4+iξ)Γ(1/4+iξ)/Γ(1+2iξ)`. The symbol (N) does not occur in a numbered statement; its Gamma quotient is `gn` under Lemma 4.1.

```lean
-- Symbols.lean
noncomputable def symbolT (ξ : ℝ) : ℝ := ‖Gamma (3 / 4 + I * ξ)‖ ^ 2 / Real.Gamma (3 / 2)

noncomputable def cFun (s k : ℂ) : ℂ :=
  π * 2 ^ (2 - 2 * s) * Gamma (2 * s - 1) / (Gamma (s + k / 2) * Gamma (s - k / 2))

noncomputable def craw (ξ : ℂ) : ℂ :=
  Gamma (3 / 4 + I * ξ) * Gamma (1 / 4 + I * ξ) / Gamma (1 + 2 * I * ξ)
```

## Equation (2) and the pole of the c-function

`c^raw(ξ) c(1/2+iξ, 3/2) = (iξ-1/4)/(iξ+1/4) · π 4^{-iξ}/(iξ)`. `c(s, 3/2)` has a simple pole at `s = 1/2`, and `c^raw` has no zero for real `ξ`.

```lean
-- Scalars.lean
theorem craw_mul_cFun {ξ : ℝ} (hξ : ξ ≠ 0) :
    craw ξ * cFun (1 / 2 + I * ξ) (3 / 2) =
      (I * ξ - 1 / 4) / (I * ξ + 1 / 4) * (π * 4 ^ (-(I * ξ)) / (I * ξ))

theorem cFun_pole : Tendsto (fun s : ℂ => (s - 1 / 2) * cFun s (3 / 2)) (𝓝[≠] (1 / 2))
    (𝓝 (-(1 / √2)))

lemma craw_ne_zero (ξ : ℝ) : craw ξ ≠ 0
```

## Lemma 2.1

`T̃_{3/2}(ξ) = B(3/4+iξ, 3/4-iξ)` and `T̃_{3/2}(ξ) = (1/√2) ∫_ℝ (sech φ)^{3/2} e^{2iξφ} dφ`.

```lean
-- Symbols.lean
theorem symbolT_eq_beta (ξ : ℝ) :
    (symbolT ξ : ℂ) = betaIntegral (3 / 4 + I * ξ) (3 / 4 - I * ξ)

theorem symbolT_eq_integral (ξ : ℝ) :
    (symbolT ξ : ℂ) =
      1 / √2 * ∫ φ : ℝ, (((1 / Real.cosh φ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * cexp (2 * I * ξ * φ)
```

## Remark 2.1

The dilation spectral measure `dν_{3/2} = T̃_{3/2}(ξ) dξ/(2π)`. The density is positive and decays like `|ξ|^{1/2} e^{-π|ξ|}`, and all moments are finite.

```lean
-- AAxis.lean
noncomputable def nuA : Measure ℝ :=
  volume.withDensity fun ξ => ENNReal.ofReal (symbolT ξ / (2 * π))
```

```lean
-- Orthogonality.lean
theorem symbolT_pos (ξ : ℝ) : 0 < symbolT ξ

theorem integrable_pow_nuA (n : ℕ) : Integrable (fun ξ => ξ ^ n) nuA
```

```lean
-- Decay.lean
theorem density_decay : Asymptotics.IsEquivalent (cocompact ℝ)
    (fun ξ : ℝ => ‖Gamma (3 / 4 + I * ξ)‖ ^ 2)
    (fun ξ : ℝ => 2 * π * |ξ| ^ (1 / 2 : ℝ) * Real.exp (-(π * |ξ|)))

theorem symbolT_decay : Asymptotics.IsEquivalent (cocompact ℝ) symbolT
    (fun ξ : ℝ => 4 * √π * (|ξ| ^ (1 / 2 : ℝ) * Real.exp (-(π * |ξ|))))
```

## Definition 2.1

The Meixner–Pollaczek polynomials, by the recurrence `(n+1)P_{n+1} = 2(ξ sin φ + (n+λ) cos φ)P_n - (n+2λ-1)P_{n-1}`, `P_{-1} = 0`, `P_0 = 1`. For `λ > 0` and `0 < φ < π` they are orthogonal for the weight `(1/2π)|Γ(λ+iξ)|² e^{(2φ-π)ξ}`, with `∫ P_n² w dξ = Γ(n+2λ)/((2 sin φ)^{2λ} n!)`.

```lean
-- AAxis.lean
noncomputable def MP (lam φ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2 * (X * C (Real.sin φ) + C (lam * Real.cos φ))
  | n + 2 => C ((n + 2 : ℝ)⁻¹) *
      (2 * (X * C (Real.sin φ) + C ((n + 1 + lam) * Real.cos φ)) * MP lam φ (n + 1) -
        C (n + 1 + 2 * lam - 1) * MP lam φ n)

theorem MP_one (lam φ : ℝ) :
    MP lam φ 1 = 2 * (X * C (Real.sin φ) + C ((0 + lam) * Real.cos φ)) * MP lam φ 0

theorem MP_rec (lam φ : ℝ) (n : ℕ) :
    C ((n : ℝ) + 2) * MP lam φ (n + 2) =
      2 * (X * C (Real.sin φ) + C ((n + 1 + lam) * Real.cos φ)) * MP lam φ (n + 1) -
        C (n + 1 + 2 * lam - 1) * MP lam φ n
```

```lean
-- Orthogonality.lean
noncomputable def gammaMeasure (lam : ℝ) : Measure ℝ :=
  volume.withDensity fun ξ => ENNReal.ofReal (symb lam ξ / (2 * π))

noncomputable def mpC (lam : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (2 * lam + i) / (i + 1)

lemma integral_exp_gammaMeasure {lam : ℝ} (h : 0 < lam) {t : ℝ} (ht : |t| < π) :
    ∫ ξ, Real.exp (t * ξ) ∂gammaMeasure lam = (2 * Real.cos (t / 2)) ^ (-(2 * lam))

lemma integral_MP_exp {lam : ℝ} (h : 0 < lam) (φ : ℝ) (n : ℕ) : ∀ t : ℝ, |t| < π →
    ∫ ξ, (MP lam φ n).eval ξ * Real.exp (t * ξ) ∂gammaMeasure lam =
      mpC lam n * (Real.sin φ * Real.tan (t / 2) + Real.cos φ) ^ n *
        (2 * Real.cos (t / 2)) ^ (-(2 * lam))

noncomputable def MPweight (lam φ ξ : ℝ) : ℝ :=
  1 / (2 * π) * ‖Gamma (lam + I * ξ)‖ ^ 2 * Real.exp ((2 * φ - π) * ξ)

theorem MP_orthogonal {lam φ : ℝ} (h : 0 < lam) (hφ : 0 < φ) (hφ' : φ < π) (m n : ℕ) :
    Integrable (fun ξ => (MP lam φ m).eval ξ * (MP lam φ n).eval ξ * MPweight lam φ ξ) ∧
      ∫ ξ, (MP lam φ m).eval ξ * (MP lam φ n).eval ξ * MPweight lam φ ξ =
        if m = n then Real.Gamma (n + 2 * lam) / ((2 * Real.sin φ) ^ (2 * lam) * n.factorial)
          else 0
```

## Lemma 2.2

`P̂_n = (n!/2^n) P_n^{(λ)}(ξ;π/2)` is monic and `P̂_{n+1} = ξP̂_n - (n(n+2λ-1)/4)P̂_{n-1}`.

```lean
-- AAxis.lean
noncomputable def monicMP (lam : ℝ) (n : ℕ) : ℝ[X] :=
  C ((n.factorial : ℝ) / 2 ^ n) * MP lam (π / 2) n

theorem monicMP_monic (lam : ℝ) (n : ℕ) : (monicMP lam n).Monic

theorem monicMP_natDegree (lam : ℝ) (n : ℕ) : (monicMP lam n).natDegree = n

theorem monicMP_rec (lam : ℝ) (n : ℕ) :
    monicMP lam (n + 2) =
      X * monicMP lam (n + 1) - C ((n + 1) * (n + 1 + 2 * lam - 1) / 4) * monicMP lam n
```

## Theorem 2.3

For `z ∈ ℂ∖ℝ`, `S_A(z) = ∫ dν_{3/2}(ξ)/(z-ξ)` is the convergent fraction `h₀/(z - β₁/(z - β₂/(z - ⋯)))` with `β_n = n(2n+1)/8` and `h₀ = 1/(2√2)`. The integral converges absolutely. The denominators of the convergents are the polynomials `P̂_n^{(3/4)}`, which are orthogonal for `dν_{3/2}`, and `h₀` is the total mass. The moments determine `dν_{3/2}`, and the even moments satisfy `μ_{2n} ∼ 2Γ(2n+3/2)π^{-2n-3/2}/Γ(3/2)`, `μ_{2n}^{-1/(2n)} ∼ πe/(2n)` and `∑ μ_{2n}^{-1/(2n)} = ∞` (Step 5 of the proof).

```lean
-- AAxis.lean
noncomputable def stieltjesA (z : ℂ) : ℂ :=
  1 / (2 * π * Real.Gamma (3 / 2)) * ∫ ξ : ℝ, ((‖Gamma (3 / 4 + I * ξ)‖ ^ 2 : ℝ) : ℂ) / (z - ξ)

theorem stieltjesA_eq_measure (z : ℂ) : stieltjesA z = ∫ ξ, 1 / (z - ξ) ∂nuA

theorem A_jfraction {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (jfrac (1 / (2 * √2)) (fun _ => z) fun n => ((n * (2 * n + 1) / 8 : ℝ) : ℂ)) atTop
      (𝓝 (stieltjesA z))

theorem nuA_univ : nuA univ = ENNReal.ofReal (1 / (2 * √2))

theorem den_eq_monicMP_A (z : ℂ) (n : ℕ) :
    den (fun _ => z) (fun n => -(((n + 1 : ℕ) * (2 * (n + 1 : ℕ) + 1) / 8 : ℝ) : ℂ)) n =
      (monicMP (3 / 4) n).aeval z

theorem integrable_stieltjesA {z : ℂ} (hz : z.im ≠ 0) :
    Integrable fun ξ : ℝ => ((‖Gamma (3 / 4 + I * ξ)‖ ^ 2 : ℝ) : ℂ) / (z - ξ)
```

```lean
-- Orthogonality.lean
theorem monicMP_orthogonal (m n : ℕ) :
    Integrable (fun ξ => (monicMP (3 / 4) m).eval ξ * (monicMP (3 / 4) n).eval ξ) nuA ∧
      ∫ ξ, (monicMP (3 / 4) m).eval ξ * (monicMP (3 / 4) n).eval ξ ∂nuA =
        if m = n then 1 / (2 * √2) * ∏ k ∈ Finset.range n, ((k + 1) * (2 * (k + 1) + 1) / 8 : ℝ)
          else 0
```

```lean
-- Determinacy.lean
theorem ext_of_moments [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t)
    (hμ : Integrable (fun x => Real.cosh (t * x)) μ)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) ν)
    (h : ∀ n : ℕ, ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ) : ν = μ

theorem nuA_determinate {ν : Measure ℝ} (hν : ∀ n : ℕ, Integrable (fun ξ : ℝ => ξ ^ n) ν)
    (h : ∀ n : ℕ, ∫ ξ, ξ ^ n ∂ν = ∫ ξ, ξ ^ n ∂nuA) : ν = nuA
```

```lean
-- Moments.lean
theorem moment_asymptotic : (fun n : ℕ => ∫ ξ, ξ ^ (2 * n) ∂nuA) ~[atTop]
    fun n : ℕ => 2 * Real.Gamma (2 * n + 3 / 2) * π ^ (-(2 * n : ℝ) - 3 / 2) /
      Real.Gamma (3 / 2)

theorem moment_root : (fun n : ℕ => (∫ ξ, ξ ^ (2 * n) ∂nuA) ^ (-(1 / (2 * n)) : ℝ)) ~[atTop]
    fun n : ℕ => π * Real.exp 1 / (2 * n)

theorem carleman_series : ¬ Summable fun n : ℕ =>
    (∫ ξ, ξ ^ (2 * n) ∂nuA) ^ (-(1 / (2 * n)) : ℝ)
```

## Remark 2.2

`β_n = n(n+2λ-1)/4` at `λ = 3/4`, and its values at `λ = 1` and `λ = 1/4`. The Lean theorem gives the fraction for every `λ > 0`.

```lean
-- AAxis.lean
noncomputable def stieltjes (lam : ℝ) (z : ℂ) : ℂ :=
  ∫ ξ : ℝ, ((symb lam ξ / (2 * π) : ℝ) : ℂ) / (z - ξ)

theorem beta_pattern (n : ℝ) :
    n * (2 * n + 1) / 8 = n * (n + 2 * (3 / 4) - 1) / 4 ∧
      n * (n + 2 * 1 - 1) / 4 = n * (n + 1) / 4 ∧
        n * (n + 2 * (1 / 4) - 1) / 4 = n * (2 * n - 1) / 8

theorem stieltjes_jfraction {lam : ℝ} (h : 0 < lam) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (jfrac (2 ^ (-(2 * lam) : ℂ)) (fun _ => z)
      fun n => ((n * (n + 2 * lam - 1) / 4 : ℝ) : ℂ)) atTop (𝓝 (stieltjes lam z))
```

## Lemma 3.1

`c^raw(ξ) = B(3/4+iξ, 1/4+iξ) = (1/(3/4+iξ)) ₂F₁(3/4+iξ, 3/4-iξ; 7/4+iξ; 1)`.

```lean
-- Scalars.lean
theorem craw_eq_beta (ξ : ℝ) : craw ξ = betaIntegral (3 / 4 + I * ξ) (1 / 4 + I * ξ)
```

```lean
-- GaussSum.lean
theorem craw_eq_hypergeometric (ξ : ℝ) :
    craw ξ = 1 / (3 / 4 + I * ξ) *
      ₂F₁ (3 / 4 + I * ξ : ℂ) (3 / 4 - I * ξ) (7 / 4 + I * ξ) (1 : ℂ)
```

## Gauss's summation theorem (cited)

`₂F₁(a,b;c;1) = Γ(c)Γ(c-a-b)/(Γ(c-a)Γ(c-b))` for `Re(c-a-b) > 0`. The first Lean theorem assumes `Re a > 0` and `Re b > 0`; the second holds for all complex `a`, `b`.

```lean
-- GaussSum.lean
theorem gauss_sum {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) :
    ₂F₁ a b c (1 : ℂ) = Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))
```

```lean
-- GaussOne.lean
theorem gauss_sum_general (hc : ∀ k : ℕ, c ≠ -k) (h : a.re + b.re < c.re) :
    ₂F₁ a b c (1 : ℂ) = Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))
```

## Equations (13) and (14) for z in ℂ∖[1,∞)

`₂F₁(a,b+1;c+1;z)/₂F₁(a,b;c;z) = 1/(1 - α₁z/(1 - α₂z/(1 - ⋯)))` for `z ∈ ℂ∖[1,∞)`, all complex `a`, `b` and `c ∉ {0,-1,-2,…}`. `hyperF a b c` is the analytic continuation of the hypergeometric series to this domain. Where `₂F₁(a,b;c;z) = 0` the convergents tend to `∞`; when some `α_n` is zero the fraction is finite.

```lean
-- HyperCut.lean
def cutPlane : Set ℂ := {z | 1 - z ∈ slitPlane}

lemma mem_cutPlane {z : ℂ} : z ∈ cutPlane ↔ ∀ x : ℝ, 1 ≤ x → z ≠ x

def IsContinuation (a b c : ℂ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F cutPlane ∧ ∀ z, ‖z‖ < 1 → F z = ₂F₁ a b c z

theorem exists_continuation (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) : ∃ F, IsContinuation a b c F

noncomputable def hyperF (a b c : ℂ) : ℂ → ℂ :=
  if h : ∃ F, IsContinuation a b c F then h.choose else 0

theorem hyperF_spec (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) : IsContinuation a b c (hyperF a b c)

theorem hyperF_unique (hc : ∀ k : ℕ, c ≠ -k) {F : ℂ → ℂ} (hF : IsContinuation a b c F) :
    EqOn F (hyperF a b c) cutPlane

noncomputable def eulerI (a b c z : ℂ) : ℂ :=
  ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - z * t) ^ (-a)

theorem hyperF_eq_euler (hb : 0 < b.re) (hbc : b.re < c.re) {z : ℂ} (hz : z ∈ cutPlane) :
    hyperF a b c z = Gamma c / (Gamma b * Gamma (c - b)) * eulerI a b c z

theorem hyperF_rec (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) {z : ℂ} (hz : z ∈ cutPlane) :
    hyperF a b c z = hyperF a (b + 1) (c + 1) z -
      a * (c - b) / (c * (c + 1)) * z * hyperF (a + 1) (b + 1) (c + 2) z

theorem hyperF_ne (hc : ∀ k : ℕ, c ≠ -k) {z : ℂ} (hz : z ∈ cutPlane) (h : hyperF a b c z = 0) :
    hyperF a (b + 1) (c + 1) z ≠ 0
```

```lean
-- GaussCut.lean
noncomputable def gaussNum (a b c z : ℂ) (n : ℕ) : ℂ :=
  num (fun _ => 1) (fun n => -(gaussCoeff a b c (n + 1) * z)) n

noncomputable def gaussDen (a b c z : ℂ) (n : ℕ) : ℂ :=
  den (fun _ => 1) (fun n => -(gaussCoeff a b c (n + 1) * z)) n

lemma gaussCoeff_ne (hc : ∀ k : ℕ, c ≠ -k) (ha : ∀ k : ℕ, a ≠ -k) (hcb : ∀ k : ℕ, c - b ≠ -k)
    (hb : ∀ k : ℕ, b + 1 ≠ -k) (hca : ∀ k : ℕ, c - a + 1 ≠ -k) (n : ℕ) :
    gaussCoeff a b c (n + 1) ≠ 0

theorem worpitzky (hq0 : 0 ≤ q) (hq : q < 1) (hc : ∀ n, ‖c n‖ ≤ q / 4) {m N M : ℕ} (hN : m ≤ N)
    (hM : m ≤ M) :
    ‖num (fun _ => 1) (fun n => -c n) N / den (fun _ => 1) (fun n => -c n) N -
      num (fun _ => 1) (fun n => -c n) M / den (fun _ => 1) (fun n => -c n) M‖ ≤
        4 * q ^ m / (1 - q)
```

```lean
-- CutPlane.lean
theorem gauss_fraction_cut (hc : ∀ k : ℕ, c ≠ -k) (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0) {z : ℂ}
    (hz : z ∈ cutPlane) (h : hyperF a b c z ≠ 0) :
    (∀ᶠ n in atTop, gaussDen a b c z n ≠ 0) ∧
      Tendsto (fun n => gaussNum a b c z n / gaussDen a b c z n) atTop
        (𝓝 (hyperF a (b + 1) (c + 1) z / hyperF a b c z))

theorem gauss_fraction_cut_pole (hc : ∀ k : ℕ, c ≠ -k) (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0)
    {z : ℂ} (hz : z ∈ cutPlane) (h : hyperF a b c z = 0) :
    hyperF a (b + 1) (c + 1) z ≠ 0 ∧ (∀ᶠ n in atTop, gaussNum a b c z n ≠ 0) ∧
      Tendsto (fun n => gaussDen a b c z n / gaussNum a b c z n) atTop (𝓝 0)

theorem gauss_fraction_finite (hc : ∀ k : ℕ, c ≠ -k) {n : ℕ} (h0 : gaussCoeff a b c (n + 1) = 0)
    (hα : ∀ i < n, gaussCoeff a b c (i + 1) ≠ 0) {z : ℂ} (hz : z ∈ cutPlane) (hz0 : z ≠ 0) :
    hyperF a b c z * gaussNum a b c z (n + 1) =
        hyperF a (b + 1) (c + 1) z * gaussDen a b c z (n + 1) ∧
      (gaussNum a b c z (n + 1) ≠ 0 ∨ gaussDen a b c z (n + 1) ≠ 0)

theorem gauss_fraction_cut_example : (1 / 2 : ℂ) ∈ cutPlane ∧
    hyperF (-1) 2 1 (1 / 2) = 0 ∧ hyperF (-1) (2 + 1) (1 + 1) (1 / 2) ≠ 0 ∧
      gaussNum (-1) 2 1 (1 / 2) 3 ≠ 0 ∧ ∀ n, gaussDen (-1) 2 1 (1 / 2) (n + 3) = 0
```

## Equations (13) and (14) at z = 1

`₂F₁(a,b+1;c+1;1)/₂F₁(a,b;c;1) = 1/(1 - α₁/(1 - α₂/(1 - ⋯)))` for `Re(c-a-b) > 0`. The theorems in `KAxis.lean` assume `Re a > 0` and `Re b > 0`. The theorems in `GaussOne.lean` hold for all complex `a`, `b` and `c ∉ {0,-1,-2,…}`; they treat the cases with `₂F₁(a,b;c;1) = 0` or some `α_n = 0` separately. In the last theorem both hypergeometric values are `0` and the value of the finite fraction is `c/b`.

```lean
-- KAxis.lean
noncomputable def gaussCoeff (a b c : ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 1 then
    (a + (n / 2 : ℕ)) * (c - b + (n / 2 : ℕ)) /
      ((c + 2 * (n / 2 : ℕ)) * (c + 2 * (n / 2 : ℕ) + 1))
  else
    (b + (n / 2 : ℕ)) * (c - a + (n / 2 : ℕ)) /
      ((c + 2 * (n / 2 : ℕ) - 1) * (c + 2 * (n / 2 : ℕ)))

theorem gauss_fraction {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : a.re + b.re < c.re) :
    (∀ᶠ n in atTop, den (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n ≠ 0) ∧
      Tendsto (fun n => num (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n /
        den (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n) atTop
        (𝓝 (₂F₁ a (b + 1) (c + 1) (1 : ℂ) / ₂F₁ a b c (1 : ℂ)))

theorem gauss_ratio {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : a.re + b.re < c.re) :
    ₂F₁ a (b + 1) (c + 1) (1 : ℂ) / ₂F₁ a b c (1 : ℂ) = c / (c - a)
```

```lean
-- GaussOne.lean
theorem gauss_fraction_one (hc : ∀ k : ℕ, c ≠ -k) (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0)
    (h : a.re + b.re < c.re) (h0 : ₂F₁ a b c (1 : ℂ) ≠ 0) :
    (∀ᶠ n in atTop, gaussDen a b c 1 n ≠ 0) ∧
      Tendsto (fun n => gaussNum a b c 1 n / gaussDen a b c 1 n) atTop
        (𝓝 (₂F₁ a (b + 1) (c + 1) (1 : ℂ) / ₂F₁ a b c (1 : ℂ)))

theorem gauss_fraction_one_pole (hc : ∀ k : ℕ, c ≠ -k) (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0)
    (h : a.re + b.re < c.re) :
    (₂F₁ a b c (1 : ℂ) = 0 ↔ c = a) ∧ ₂F₁ a (b + 1) (c + 1) (1 : ℂ) ≠ 0 ∧
      (c = a → (∀ᶠ n in atTop, gaussNum a b c 1 n ≠ 0) ∧
        Tendsto (fun n => gaussDen a b c 1 n / gaussNum a b c 1 n) atTop (𝓝 0))

theorem gauss_fraction_one_finite (hc : ∀ k : ℕ, c ≠ -k) (h : a.re + b.re < c.re) {n : ℕ}
    (h0 : gaussCoeff a b c (n + 1) = 0) (hα : ∀ i < n, gaussCoeff a b c (i + 1) ≠ 0) :
    ₂F₁ a b c (1 : ℂ) * gaussNum a b c 1 (n + 1) =
        ₂F₁ a (b + 1) (c + 1) (1 : ℂ) * gaussDen a b c 1 (n + 1) ∧
      (gaussNum a b c 1 (n + 1) ≠ 0 ∨ gaussDen a b c 1 (n + 1) ≠ 0)
```

```lean
-- GaussOneFinite.lean
theorem gauss_fraction_one_finite_zero (hc : ∀ k : ℕ, c ≠ -k) (h : a.re + b.re < c.re) {n : ℕ}
    (h0 : gaussCoeff a b c (n + 1) = 0) (hα : ∀ i < n, gaussCoeff a b c (i + 1) ≠ 0)
    (h1 : ₂F₁ a (b + 1) (c + 1) (1 : ℂ) = 0) :
    ₂F₁ a b c (1 : ℂ) = 0 ∧ gaussDen a b c 1 (n + 1) ≠ 0 ∧
      gaussNum a b c 1 (n + 1) / gaussDen a b c 1 (n + 1) = c / b
```

## Theorem 3.2

With `a = 3/4+iξ`, `b = 3/4-iξ`, `c = 7/4+iξ`: the Gauss fraction with the coefficients `γ_n(ξ)` of (16) converges at `z = 1`, its value is the ratio of the two hypergeometric values and equals `7/4+iξ`; `₂F₁(a,b+1;c+1;1) = (7/4+iξ)(3/4+iξ)c^raw(ξ)`; the value is not `c^raw(ξ)`. The error of the convergents is of the exact order `n^{-1/2}` (end of the convergence proof).

```lean
-- KAxis.lean
noncomputable def gammaK (ξ : ℝ) (n : ℕ) : ℂ :=
  gaussCoeff (3 / 4 + I * ξ) (3 / 4 - I * ξ) (7 / 4 + I * ξ) n

theorem gammaK_odd (ξ : ℝ) (m : ℕ) : gammaK ξ (2 * m + 1) =
    (3 / 4 + I * ξ + m) * (1 + 2 * I * ξ + m) /
      ((7 / 4 + I * ξ + 2 * m) * (11 / 4 + I * ξ + 2 * m))

theorem gammaK_even (ξ : ℝ) (m : ℕ) : gammaK ξ (2 * m + 2) =
    (7 / 4 - I * ξ + m) * (2 + m) /
      ((11 / 4 + I * ξ + 2 * m) * (15 / 4 + I * ξ + 2 * m))

theorem K_fraction (ξ : ℝ) :
    (∀ᶠ n in atTop, den (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n ≠ 0) ∧
      Tendsto (fun n => num (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n /
        den (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n) atTop (𝓝 (7 / 4 + I * ξ))

theorem K_ratio (ξ : ℝ) :
    ₂F₁ (3 / 4 + I * ξ : ℂ) (3 / 4 - I * ξ + 1) (7 / 4 + I * ξ + 1) (1 : ℂ) /
      ₂F₁ (3 / 4 + I * ξ : ℂ) (3 / 4 - I * ξ) (7 / 4 + I * ξ) (1 : ℂ) = 7 / 4 + I * ξ

theorem K_contiguous (ξ : ℝ) :
    ₂F₁ (3 / 4 + I * ξ : ℂ) (3 / 4 - I * ξ + 1) (7 / 4 + I * ξ + 1) (1 : ℂ) =
      (7 / 4 + I * ξ) * (3 / 4 + I * ξ) * craw ξ
```

```lean
-- KAxisValue.lean
theorem craw_ne_value (ξ : ℝ) : craw ξ ≠ 7 / 4 + I * ξ
```

```lean
-- Rate.lean
noncomputable def gaussRate (a b c : ℂ) : ℂ :=
  -(c * (c - a - b) * Gamma (c - a) * Gamma (c - b) / ((c - a) * Gamma a * Gamma (b + 1)))

theorem gauss_fraction_rate (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) :
    Tendsto (fun n : ℕ => (num (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n /
      den (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n - c / (c - a)) *
        ((n : ℂ) / 2) ^ (2 * (c - a - b))) atTop (𝓝 (gaussRate a b c))

theorem gauss_fraction_theta (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) :
    (fun n : ℕ => ‖num (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n /
      den (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n - c / (c - a)‖) =Θ[atTop]
        fun n : ℕ => (n : ℝ) ^ (-(2 * (c - a - b).re))

theorem K_fraction_error (ξ : ℝ) :
    -((7 / 4 + I * ξ) * (1 / 4 + I * ξ) * Gamma (1 + 2 * I * ξ) /
        (Gamma (3 / 4 + I * ξ) * Gamma (7 / 4 - I * ξ))) ≠ 0 ∧
      Tendsto (fun n : ℕ => (num (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n /
        den (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n - (7 / 4 + I * ξ)) *
          ((n : ℂ) / 2) ^ (1 / 2 + 2 * I * ξ)) atTop
        (𝓝 (-((7 / 4 + I * ξ) * (1 / 4 + I * ξ) * Gamma (1 + 2 * I * ξ) /
          (Gamma (3 / 4 + I * ξ) * Gamma (7 / 4 - I * ξ)))))

theorem K_fraction_rate (ξ : ℝ) :
    (fun n : ℕ => ‖num (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n /
      den (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n - (7 / 4 + I * ξ)‖) =Θ[atTop]
        fun n : ℕ => (n : ℝ) ^ (-(1 / 2) : ℝ)
```

## Corollary 3.3

`c^raw(ξ-i)/c^raw(ξ) = (s²-1/16)/(2s(2s+1))` and `c(s+1,3/2)/c(s,3/2) = s(2s-1)/(2(s²-9/16))`, `s = 1/2+iξ`, where no Gamma function in the denominators on the left has a pole (for real `ξ` this excludes only `ξ = 0` in the second formula).

```lean
-- Scalars.lean
theorem craw_shift {ξ : ℂ} (h1 : ∀ m : ℕ, 3 / 4 + I * ξ ≠ -m)
    (h2 : ∀ m : ℕ, 1 / 4 + I * ξ ≠ -m) (h3 : ∀ m : ℕ, 1 + 2 * I * ξ ≠ -m) :
    craw (ξ - I) / craw ξ =
      ((1 / 2 + I * ξ) ^ 2 - 1 / 16) / (2 * (1 / 2 + I * ξ) * (2 * (1 / 2 + I * ξ) + 1))

theorem cFun_shift {s : ℂ} (h1 : ∀ m : ℕ, 2 * s - 1 ≠ -m) (h2 : ∀ m : ℕ, s + 3 / 4 ≠ -m)
    (h3 : ∀ m : ℕ, s - 3 / 4 ≠ -m) :
    cFun (s + 1) (3 / 2) / cFun s (3 / 2) = s * (2 * s - 1) / (2 * (s ^ 2 - 9 / 16))

theorem shift_recurrences (ξ : ℝ) :
    (craw (ξ - I) / craw ξ =
      ((1 / 2 + I * ξ) ^ 2 - 1 / 16) / (2 * (1 / 2 + I * ξ) * (2 * (1 / 2 + I * ξ) + 1))) ∧
    (ξ ≠ 0 → cFun (1 / 2 + I * ξ + 1) (3 / 2) / cFun (1 / 2 + I * ξ) (3 / 2) =
      (1 / 2 + I * ξ) * (2 * (1 / 2 + I * ξ) - 1) / (2 * ((1 / 2 + I * ξ) ^ 2 - 9 / 16)))
```

## Equation (19), Entry 25 of Ramanujan (cited)

`4/(x + (1²-n²)/(2x + (3²-n²)/(2x + ⋯))) = Γ((x+n+1)/4)Γ((x-n+1)/4)/(Γ((x+n+3)/4)Γ((x-n+3)/4))` for `Re x > 0`. `entry25` assumes `Re n = 0` and is a statement on finite fractions. `entry25_general` holds for every complex `n` for which neither `(x+n+1)/4` nor `(x-n+1)/4` is one of `0, -1, -2, …`. At these excluded values the left side has a pole and the convergents tend to `∞`; `x = 2`, `n = 3` is an example.

```lean
-- Ramanujan.lean
noncomputable def entryFrac (x n : ℂ) (N : ℕ) : ℂ :=
  4 / tail (fun k => if k = 0 then x else 2 * x) (fun k => (2 * k + 1) ^ 2 - n ^ 2) 0 N

theorem entry25 {x n : ℂ} (hx : 0 < x.re) (hn : n.re = 0) :
    Tendsto (entryFrac x n) atTop (𝓝 (Gamma ((x + n + 1) / 4) * Gamma ((x - n + 1) / 4) /
      (Gamma ((x + n + 3) / 4) * Gamma ((x - n + 3) / 4))))
```

```lean
-- EntryGeneral.lean
noncomputable def entryX (x : ℂ) (k : ℕ) : ℂ := if k = 0 then x else 2 * x

noncomputable def entryB (n : ℂ) (k : ℕ) : ℂ := (2 * k + 1) ^ 2 - n ^ 2

noncomputable def entryNum (x n : ℂ) (N : ℕ) : ℂ := 4 * num (entryX x) (entryB n) N

noncomputable def entryDen (x n : ℂ) (N : ℕ) : ℂ := den (entryX x) (entryB n) N

theorem entry25_general {x n : ℂ} (hx : 0 < x.re) (h1 : ∀ m : ℕ, (x + n + 1) / 4 ≠ -m)
    (h2 : ∀ m : ℕ, (x - n + 1) / 4 ≠ -m) :
    (∀ᶠ N in atTop, entryDen x n N ≠ 0) ∧
      Tendsto (fun N => entryNum x n N / entryDen x n N) atTop
        (𝓝 (Gamma ((x + n + 1) / 4) * Gamma ((x - n + 1) / 4) /
          (Gamma ((x + n + 3) / 4) * Gamma ((x - n + 3) / 4))))

theorem entry25_pole {x n : ℂ} (hx : 0 < x.re)
    (h : ∃ m : ℕ, (x + n + 1) / 4 = -m ∨ (x - n + 1) / 4 = -m) :
    (∀ᶠ N in atTop, entryNum x n N ≠ 0) ∧
      Tendsto (fun N => entryDen x n N / entryNum x n N) atTop (𝓝 0)

theorem entry25_left_pole {x n : ℂ} (hx : 0 < x.re)
    (h : ∃ m : ℕ, (x + n + 1) / 4 = -m ∨ (x - n + 1) / 4 = -m) :
    Tendsto (fun w : ℂ => ‖Gamma ((x + w + 1) / 4) * Gamma ((x - w + 1) / 4) /
      (Gamma ((x + w + 3) / 4) * Gamma ((x - w + 3) / 4))‖) (𝓝[≠] n) atTop

theorem entry25_counterexample :
    (∀ N, entryDen 2 3 (N + 2) = 0) ∧ (∀ N, entryNum 2 3 (N + 1) ≠ 0) ∧
      Tendsto (fun n : ℂ => ‖Gamma ((2 + n + 1) / 4) * Gamma ((2 - n + 1) / 4) /
        (Gamma ((2 + n + 3) / 4) * Gamma ((2 - n + 3) / 4))‖) (𝓝[≠] 3) atTop
```

## Proposition 3.4

For real `ξ ≠ 0`: `c(1/2+iξ,3/2)² = -π/(8ξ²)((4iξ-1)/(4iξ+1))²(x + 1²/(2x + 3²/(2x + ⋯)))` with `x = 1+8iξ`, and `π|c(1/2+iξ,3/2)|^{-2} = ξ tanh 2πξ = 8ξ²/(1 + (1²+64ξ²)/(2 + (3²+64ξ²)/(2 + ⋯)))`.

```lean
-- CFunction.lean
noncomputable def entryBracket (x n : ℂ) (N : ℕ) : ℂ :=
  tail (fun k => if k = 0 then x else 2 * x) (fun k => (2 * k + 1) ^ 2 - n ^ 2) 0 N

lemma entryBracket_eq (x n : ℂ) (N : ℕ) : entryBracket x n N = 4 * (entryFrac x n N)⁻¹

theorem cFun_sq_fraction {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun N => -(π / (8 * ξ ^ 2)) * ((4 * I * ξ - 1) / (4 * I * ξ + 1)) ^ 2 *
      entryBracket (1 + 8 * I * ξ) 0 N) atTop (𝓝 (cFun (1 / 2 + I * ξ) (3 / 2) ^ 2))

theorem plancherel_density {ξ : ℝ} (hξ : ξ ≠ 0) :
    π * (‖cFun (1 / 2 + I * ξ) (3 / 2)‖ ^ 2)⁻¹ = ξ * Real.tanh (2 * π * ξ)

theorem density_fraction {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun N => 8 * (ξ : ℂ) ^ 2 / tail (fun k => if k = 0 then 1 else 2)
      (fun k => (2 * k + 1) ^ 2 + 64 * ξ ^ 2) 0 N) atTop
      (𝓝 ((ξ * Real.tanh (2 * π * ξ) : ℝ) : ℂ))

theorem norm_craw_sq {ξ : ℝ} (hξ : ξ ≠ 0) : ‖craw ξ‖ ^ 2 = π * Real.tanh (2 * π * ξ) / ξ
```

## The Whittaker function

`W_{κ,μ}(z)` for `|arg z| < π`. The Lean definition is an integral and its continuation; the theorems show Whittaker's equation and the behaviour for large `z`.

```lean
-- Tricomi.lean
noncomputable def ker (a b z : ℂ) (t : ℝ) : ℂ :=
  cexp (-t) * (t : ℂ) ^ (a - 1) * (1 + t / z) ^ (-b)

noncomputable def kerI (a b z : ℂ) : ℂ := (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), ker a b z t

noncomputable def kerV (a b z : ℂ) : ℂ := kerI (a + 1) b z + b / z * kerI (a + 1) (b + 1) z

theorem kerV_eq {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    kerV a b z = kerI a b z
```

```lean
-- Whittaker.lean
noncomputable def whitW (κ μ z : ℂ) : ℂ :=
  cexp (-z / 2) * z ^ κ * kerV (1 / 2 + μ - κ) (1 / 2 - μ - κ) z

theorem whitW_eq_integral {κ μ z : ℂ} (h : 0 < (1 / 2 + μ - κ).re) (hz : z ∈ slitPlane) :
    whitW κ μ z = cexp (-z / 2) * z ^ κ * ((Gamma (1 / 2 + μ - κ))⁻¹ *
      ∫ t in Ioi (0 : ℝ), cexp (-t) * (t : ℂ) ^ (1 / 2 + μ - κ - 1) *
        (1 + t / z) ^ (-(1 / 2 - μ - κ)))

noncomputable def whitW' (κ μ z : ℂ) : ℂ :=
  (-1 / 2 + κ / z) * whitW κ μ z + cexp (-z / 2) * z ^ κ *
    ((1 / 2 + μ - κ) * (1 / 2 - μ - κ) / z ^ 2 *
      kerV (1 / 2 + μ - κ + 1) (1 / 2 - μ - κ + 1) z)

theorem hasDerivAt_whitW {κ μ z : ℂ} (h : -1 < (1 / 2 + μ - κ).re) (hz : z ∈ slitPlane) :
    HasDerivAt (whitW κ μ) (whitW' κ μ z) z

theorem whitW_ode {κ μ z : ℂ} (h : -1 < (1 / 2 + μ - κ).re) (hz : z ∈ slitPlane) :
    HasDerivAt (whitW' κ μ) ((1 / 4 - κ / z + (μ ^ 2 - 1 / 4) / z ^ 2) * whitW κ μ z) z

theorem tendsto_whitW {κ μ : ℂ} (h : -1 < (1 / 2 + μ - κ).re) :
    Tendsto (fun z => cexp (z / 2) * z ^ (-κ) * whitW κ μ z)
      (Bornology.cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}) (𝓝 1)

theorem differentiableOn_whitW {κ μ : ℂ} (h : -1 < (1 / 2 + μ - κ).re) :
    DifferentiableOn ℂ (whitW κ μ) slitPlane
```

## Lemma 4.1

For `Re u > -1/2`, `g_n(u) = Γ(u+1/2+iξ)Γ(u+1/2-iξ)/Γ(u+1-sgn(n)·3/4) = ∫₀^∞ e^{-t/2} W_{sgn(n)·3/4,iξ}(t) t^{u-1} dt`.

```lean
-- NAxis.lean
noncomputable def kap (n : ℤ) : ℝ := (n.sign : ℝ) * (3 / 4)
```

```lean
-- Mellin.lean
noncomputable def gn (n : ℤ) (ξ : ℝ) (u : ℂ) : ℂ :=
  Gamma (u + 1 / 2 + I * ξ) * Gamma (u + 1 / 2 - I * ξ) / Gamma (u + 1 - kap n)

theorem gn_eq_mellin (n : ℤ) (ξ : ℝ) {u : ℂ} (hu : -1 / 2 < u.re) :
    IntegrableOn (fun t : ℝ => cexp (-t / 2) * whitW (kap n) (I * ξ) t * (t : ℂ) ^ (u - 1))
      (Ioi 0) ∧
      gn n ξ u = ∫ t in Ioi (0 : ℝ), cexp (-t / 2) * whitW (kap n) (I * ξ) t *
        (t : ℂ) ^ (u - 1)

theorem mellin_whitW {κ μ u : ℂ} (h : -1 < (1 / 2 + μ - κ).re) (h1 : 0 < (u + 1 / 2 + μ).re)
    (h2 : 0 < (u + 1 / 2 - μ).re) :
    IntegrableOn (fun t : ℝ => cexp (-t / 2) * whitW κ μ t * (t : ℂ) ^ (u - 1)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), cexp (-t / 2) * whitW κ μ t * (t : ℂ) ^ (u - 1) =
        Gamma (u + 1 / 2 + μ) * Gamma (u + 1 / 2 - μ) / Gamma (u + 1 - κ)
```

## Theorem 4.2

For `κ = sgn(n)·3/4`, `ξ ∈ ℝ` and `|arg z| < π`, as meromorphic functions, `W_{κ-1,iξ}(z)/W_{κ,iξ}(z) = 1/(z+2-2κ - β₁/(z+4-2κ - β₂/(z+6-2κ - ⋯)))` with `β_m = (m+1/2-κ)²+ξ²`. It is the odd part of the fraction with coefficients `a/z, (b+1)/z, (a+1)/z, (b+2)/z, …` for `z^{1/2}W_{κ-1/2,iξ-1/2}(z)/W_{κ,iξ}(z)`, where `a = 1/2-κ+iξ`, `b = 1/2-κ-iξ`.

```lean
-- NAxis.lean
noncomputable def nD (κ : ℝ) (z : ℂ) (m : ℕ) : ℂ := z + 2 * (m + 1) - 2 * κ

noncomputable def nBeta (κ ξ : ℝ) (m : ℕ) : ℂ := (((m + 1 / 2 - κ) ^ 2 + ξ ^ 2 : ℝ) : ℂ)

theorem nBeta_kap {n : ℤ} (hn : n ≠ 0) (ξ : ℝ) (m : ℕ) : nBeta (kap n) ξ m =
    if 0 < n then (((m - 1 / 4) ^ 2 + ξ ^ 2 : ℝ) : ℂ) else (((m + 5 / 4) ^ 2 + ξ ^ 2 : ℝ) : ℂ)

noncomputable def nA (κ ξ : ℝ) : ℂ := 1 / 2 - κ + I * ξ

noncomputable def nB (κ ξ : ℝ) : ℂ := 1 / 2 - κ - I * ξ

noncomputable def sc (a b z : ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 0 then (a + (n / 2 : ℕ)) / z else (b + (n / 2 : ℕ) + 1) / z

theorem N_axis_fractions (n : ℤ) (ξ : ℝ) {z : ℂ} (hz : z ≠ 0) (hz' : arg z ≠ Real.pi)
    (hW : whitW (kap n) (I * ξ) z ≠ 0) :
    ((∀ᶠ N in atTop, den (nD (kap n) z) (fun m => -nBeta (kap n) ξ (m + 1)) N ≠ 0) ∧
      Tendsto (fun N => num (nD (kap n) z) (fun m => -nBeta (kap n) ξ (m + 1)) N /
        den (nD (kap n) z) (fun m => -nBeta (kap n) ξ (m + 1)) N) atTop
        (𝓝 (whitW (kap n - 1) (I * ξ) z / whitW (kap n) (I * ξ) z))) ∧
    (∀ᶠ N in atTop, den (fun _ => 1) (sc (nA (kap n) ξ) (nB (kap n) ξ) z) N ≠ 0) ∧
      Tendsto (fun N => num (fun _ => 1) (sc (nA (kap n) ξ) (nB (kap n) ξ) z) N /
        den (fun _ => 1) (sc (nA (kap n) ξ) (nB (kap n) ξ) z) N) atTop
        (𝓝 (z ^ (1 / 2 : ℂ) * whitW (kap n - 1 / 2) (I * ξ - 1 / 2) z /
          whitW (kap n) (I * ξ) z))

theorem N_fraction {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane)
    (hW : whitW κ (I * ξ) z ≠ 0) :
    (∀ᶠ N in atTop, den (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N ≠ 0) ∧
      Tendsto (fun N => num (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N /
        den (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N) atTop
        (𝓝 (whitW (κ - 1) (I * ξ) z / whitW κ (I * ξ) z))

theorem N_fraction_pole {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane)
    (hW : whitW κ (I * ξ) z = 0) :
    whitW (κ - 1) (I * ξ) z ≠ 0 ∧
      (∀ᶠ N in atTop, num (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N ≠ 0) ∧
      Tendsto (fun N => den (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N /
        num (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N) atTop (𝓝 0)

theorem N_sfraction {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane)
    (hW : whitW κ (I * ξ) z ≠ 0) :
    (∀ᶠ N in atTop, den (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) N ≠ 0) ∧
      Tendsto (fun N => num (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) N /
        den (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) N) atTop
        (𝓝 (z ^ (1 / 2 : ℂ) * whitW (κ - 1 / 2) (I * ξ - 1 / 2) z / whitW κ (I * ξ) z))

theorem N_sfraction_pole {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane)
    (hW : whitW κ (I * ξ) z = 0) :
    z ^ (1 / 2 : ℂ) * whitW (κ - 1 / 2) (I * ξ - 1 / 2) z ≠ 0 ∧
      (∀ᶠ N in atTop, num (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) N ≠ 0) ∧
      Tendsto (fun N => den (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) N /
        num (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) N) atTop (𝓝 0)

theorem N_fraction_truncations {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    whitW κ (I * ξ) z ≠ 0 ∧ Tendsto (jfrac 1 (nD κ z) (nBeta κ ξ)) atTop
      (𝓝 (whitW (κ - 1) (I * ξ) z / whitW κ (I * ξ) z))

theorem N_odd_part (κ ξ : ℝ) {z : ℂ} (hz : z ≠ 0) {N : ℕ}
    (hB : den (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N ≠ 0) :
    num (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) (2 * N + 1) /
        den (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) (2 * N + 1) =
      1 - nA κ ξ * (num (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N /
        den (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N)
```

```lean
-- Whittaker.lean
theorem whitW_step {κ μ z : ℂ} (h : -1 < (1 / 2 + μ - κ).re) (hz : z ∈ slitPlane) :
    whitW κ μ z - z ^ (1 / 2 : ℂ) * whitW (κ - 1 / 2) (μ - 1 / 2) z =
      (1 / 2 + μ - κ) * whitW (κ - 1) μ z

theorem whitW_ne {κ μ z : ℂ} (h : -1 < (1 / 2 + μ - κ).re) (hz : z ∈ slitPlane) :
    whitW κ μ z ≠ 0 ∨ whitW (κ - 1) μ z ≠ 0
```

## Remark 4.1

The K-types of the two functions, and the recurrence `W_{κ+1,μ} + (2κ-z)W_{κ,μ} + ((κ-1/2)²-μ²)W_{κ-1,μ} = 0`, whose iteration gives the same coefficients.

```lean
-- Whittaker.lean
theorem whitW_recurrence {κ μ z : ℂ} (h : 0 < (1 / 2 + μ - κ).re) (hz : z ∈ slitPlane) :
    whitW (κ + 1) μ z + (2 * κ - z) * whitW κ μ z +
      ((κ - 1 / 2) ^ 2 - μ ^ 2) * whitW (κ - 1) μ z = 0
```

```lean
-- NAxis.lean
theorem kap_types (n : ℤ) :
    (0 < n → kap n = n.sign * (3 / 2) / 2 ∧ kap n - 1 = n.sign * (-1 / 2) / 2) ∧
      (n < 0 → kap n = n.sign * (3 / 2) / 2 ∧ kap n - 1 = n.sign * (7 / 2) / 2)

theorem N_iterate {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane) (m : ℕ) :
    whitW (κ - m) (I * ξ) z = nD κ z m * whitW (κ - m - 1) (I * ξ) z -
      nBeta κ ξ (m + 1) * whitW (κ - m - 2) (I * ξ) z
```

## Remark 4.2

`e^{z/2}z^{-κ}W_{κ,iξ}(z) ∼ ∑_k ((a)_k(b)_k/k!) (-1)^k/z^k` with `(a)_k(b)_k/k! = g_{-n}(k-κ)/g_{-n}(-κ)`, and `g_n(u+1)/g_n(u) = ((u+1/2)²+ξ²)/(u+1-sgn(n)·3/4)`. The Stieltjes transform `e^{z/2}z^{3/4}W_{-3/4,iξ}(z) = (z/|Γ(5/4+iξ)|²) ∫₀^∞ e^{-t/2}W_{3/4,iξ}(t)t^{-1/4}/(z+t) dt`. The density takes negative values for every real `ξ`, and for `ξ ≠ 0` it oscillates near `t = 0` like `t^{1/4}cos(ξ log t + const)`.

```lean
-- Mellin.lean
theorem moments_eq {n : ℤ} (hn : n ≠ 0) (ξ : ℝ) (k : ℕ) :
    (ascPochhammer ℂ k).eval (nA (kap n) ξ) * (ascPochhammer ℂ k).eval (nB (kap n) ξ) /
        k.factorial = gn (-n) ξ (k - kap n) / gn (-n) ξ (-kap n)

theorem gn_recurrence (n : ℤ) (ξ : ℝ) {u : ℂ} (h1 : ∀ m : ℕ, u + 1 / 2 + I * ξ ≠ -m)
    (h2 : ∀ m : ℕ, u + 1 / 2 - I * ξ ≠ -m) (h3 : ∀ m : ℕ, u + 1 - kap n ≠ -m) :
    gn n ξ (u + 1) / gn n ξ u = ((u + 1 / 2) ^ 2 + ξ ^ 2) / (u + 1 - kap n)
```

```lean
-- Expansion.lean
theorem N_moments {n : ℤ} (hn : n ≠ 0) (ξ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ Real.pi) (N : ℕ) :
    ∃ C : ℝ, ∀ z : ℂ, |arg z| ≤ Real.pi - δ → 1 ≤ ‖z‖ →
      ‖cexp (z / 2) * z ^ (-(kap n : ℂ)) * whitW (kap n) (I * ξ) z -
        ∑ k ∈ Finset.range N, gn (-n) ξ (k - kap n) / gn (-n) ξ (-kap n) * ((-1) ^ k / z ^ k)‖ ≤
          C / ‖z‖ ^ N
```

```lean
-- Stieltjes.lean
theorem stieltjes_kerV {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hb1 : b.re < 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => cexp (-t) * (t : ℂ) ^ (a + b) * kerV (-b) (-a) t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), cexp (-t) * (t : ℂ) ^ (a + b) * kerV (-b) (-a) t * (z + t)⁻¹ =
      Gamma (a + 1) * Gamma (b + 1) * (z⁻¹ * kerI (a + 1) (b + 1) z)

theorem N_stieltjes (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => cexp (-t / 2) * whitW (3 / 4) (I * ξ) t *
      (t : ℂ) ^ (-1 / 4 : ℂ) / (z + t)) (Ioi 0) ∧
    cexp (z / 2) * z ^ (3 / 4 : ℂ) * whitW (-3 / 4) (I * ξ) z =
      z / (‖Gamma (5 / 4 + I * ξ)‖ ^ 2 : ℝ) * ∫ t in Ioi (0 : ℝ),
        cexp (-t / 2) * whitW (3 / 4) (I * ξ) t * (t : ℂ) ^ (-1 / 4 : ℂ) / (z + t)

theorem conj_whitW {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    (starRingEnd ℂ) (whitW κ (I * ξ) t) = whitW κ (I * ξ) t

theorem density_neg (ξ : ℝ) : ∃ t r : ℝ, 0 < t ∧ r < 0 ∧
    cexp (-t / 2) * whitW (3 / 4) (I * ξ) t * (t : ℂ) ^ (-1 / 4 : ℂ) = r

theorem density_oscillates {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖Gamma (1 + 2 * I * ξ) / Gamma (-1 / 4 + I * ξ)‖ / ξ ≠ 0 ∧
    ∃ (θ : ℝ) (r : ℝ → ℝ), Tendsto r (𝓝[>] 0) (𝓝 0) ∧ ∀ t : ℝ, 0 < t →
      cexp (-t / 2) * whitW (3 / 4) (I * ξ) t * (t : ℂ) ^ (-1 / 4 : ℂ) =
        ((t ^ (1 / 4 : ℝ) * (‖Gamma (1 + 2 * I * ξ) / Gamma (-1 / 4 + I * ξ)‖ / ξ *
          Real.cos (ξ * Real.log t + θ) + r t) : ℝ) : ℂ)
```

## Equation (31), the `K/A` comparison

`T̃_{3/2}(ξ) = Δ_{3/2}(ξ) c^raw(ξ) c^{raw,σ}(ξ)`, and `c^{raw,σ}(ξ) = (1/4-iξ) conj(c^raw(ξ))`.

```lean
-- Scalars.lean
noncomputable def crawSigma (ξ : ℂ) : ℂ :=
  Gamma (3 / 4 - I * ξ) * Gamma (5 / 4 - I * ξ) / Gamma (1 - 2 * I * ξ)

noncomputable def defect (ξ : ℂ) : ℂ :=
  Gamma (1 + 2 * I * ξ) * Gamma (1 - 2 * I * ξ) /
    (Gamma (3 / 2) * Gamma (1 / 4 + I * ξ) * Gamma (5 / 4 - I * ξ))

theorem crawSigma_eq (ξ : ℝ) :
    crawSigma ξ = (1 / 4 - I * ξ) * (starRingEnd ℂ) (craw ξ)

theorem knappStein (ξ : ℝ) : (symbolT ξ : ℂ) = defect ξ * craw ξ * crawSigma ξ
```

## Theorem 5.1

`T̃_{3/2}(ξ) = -2 lim_{ε↓0} lim_{n→∞} Im A_n(ξ+iε)`; divided by `c^raw(ξ)c^{raw,σ}(ξ)` the limit is `Δ_{3/2}(ξ)`; for real `ξ` the convergent `A_n(ξ)` is a real rational function with poles at the zeros of `P̂_n`, and the sequence `A_n(ξ)`, with the value `∞` at the poles, has no finite limit. In Lean it has no limit in `ℝ ∪ {∞}`. Without the poles the sequence still has no finite limit for `ξ ≠ 0`, and it tends to `0` for `ξ = 0`.

```lean
-- KnappStein.lean
noncomputable def convAt (z : ℂ) (n : ℕ) : ℂ :=
  1 / (2 * √2) *
    (num (fun _ => z) (fun n => -(((n + 1 : ℕ) * (2 * (n + 1 : ℕ) + 1) / 8 : ℝ) : ℂ)) n /
      den (fun _ => z) (fun n => -(((n + 1 : ℕ) * (2 * (n + 1 : ℕ) + 1) / 8 : ℝ) : ℂ)) n)

theorem convAt_eq (z : ℂ) (n : ℕ) :
    convAt z n = 1 / (2 * √2) *
      (num (fun _ => z) (fun n => -(((n + 1 : ℕ) * (2 * (n + 1 : ℕ) + 1) / 8 : ℝ) : ℂ)) n /
        (monicMP (3 / 4) n).aeval z) ∧ (z.im ≠ 0 → (monicMP (3 / 4) n).aeval z ≠ 0)

theorem symbolT_eq_limit (ξ : ℝ) :
    ∃ g : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → Tendsto (fun n => (convAt (ξ + ε * I) n).im) atTop (𝓝 (g ε))) ∧
      Tendsto (fun ε => -2 * g ε) (𝓝[>] 0) (𝓝 (symbolT ξ))

theorem defect_eq_limit (ξ : ℝ) :
    ∃ g : ℝ → ℂ, (∀ ε : ℝ, 0 < ε → Tendsto
        (fun n => ((-2 * (convAt (ξ + ε * I) n).im : ℝ) : ℂ) / (craw ξ * crawSigma ξ)) atTop
        (𝓝 (g ε))) ∧
      Tendsto g (𝓝[>] 0) (𝓝 (defect ξ))

theorem denA_eq_monicMP (ξ : ℝ) (n : ℕ) : denA ξ n = (monicMP (3 / 4) n).eval ξ

theorem convAt_succ {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    convAt z (n + 1) =
      jfrac (1 / (2 * √2)) (fun _ => z) (fun n => ((n * (2 * n + 1) / 8 : ℝ) : ℂ)) n

theorem convAt_ofReal {ξ : ℝ} {n : ℕ} (h : denA ξ n ≠ 0) :
    ∃ x : ℝ, convAt ξ n = x ∧ convA ξ n = x
```

```lean
-- RealAxis.lean
noncomputable def betaA (n : ℕ) : ℝ := n * (2 * n + 1) / 8

noncomputable def numA (ξ : ℝ) (n : ℕ) : ℝ := num (fun _ => ξ) (fun i => -betaA (i + 1)) n

noncomputable def denA (ξ : ℝ) (n : ℕ) : ℝ := den (fun _ => ξ) (fun i => -betaA (i + 1)) n

noncomputable def convA (ξ : ℝ) (n : ℕ) : OnePoint ℝ :=
  if denA ξ n = 0 then OnePoint.infty else ((1 / (2 * √2) * (numA ξ n / denA ξ n) : ℝ) : OnePoint ℝ)

theorem convA_not_tendsto (ξ : ℝ) : ¬ ∃ L : OnePoint ℝ, Tendsto (convA ξ) atTop (𝓝 L)

theorem convA_zero (m : ℕ) :
    denA 0 (2 * m + 1) = 0 ∧ convA 0 (2 * m + 1) = OnePoint.infty ∧
      denA 0 (2 * m) ≠ 0 ∧ convA 0 (2 * m) = ((0 : ℝ) : OnePoint ℝ)

lemma numA_ne_zero {ξ : ℝ} {n : ℕ} (h : denA ξ n = 0) : numA ξ n ≠ 0

theorem finite_convergents_iff (ξ : ℝ) :
    (∃ L : ℝ, Tendsto (fun n => 1 / (2 * √2) * (numA ξ n / denA ξ n))
      (atTop ⊓ 𝓟 {n | denA ξ n ≠ 0}) (𝓝 L)) ↔ ξ = 0
```

## Remark 5.1

`c^raw(ξ)² = 2π 16^{-iξ} · 4/(x + 1²/(2x + 3²/(2x + ⋯)))` with `x = 1+8iξ`.

```lean
-- CFunction.lean
theorem craw_sq_fraction (ξ : ℝ) :
    Tendsto (fun N => 2 * π * 16 ^ (-(I * ξ)) * entryFrac (1 + 8 * I * ξ) 0 N) atTop
      (𝓝 (craw ξ ^ 2))
```

## Convergence theorems used in the proofs

These replace the results that the paper cites: the moment problem for Theorem 2.3 and DLMF 13.5 for Theorem 4.2.

```lean
-- Convergence.lean
theorem tendsto_approx_of_rec {P Q J : ℕ → ℂ} (hβ : ∀ n, 0 < β n)
    (hdiv : ¬ Summable fun n => 1 / √(β n)) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re)
    (hPQ : ∀ n, P n * Q n = β n)
    (hJ : ∀ n, P n * J n = x (n + 1) * J (n + 1) + Q (n + 1) * J (n + 2))
    (hs : Summable fun n => (∏ i ∈ range n, ‖Q i‖ / ‖P i‖) * ‖J n‖ ^ 2)
    (h0 : x 0 * J 0 + Q 0 * J 1 ≠ 0) :
    Tendsto (approx x fun n => (β n : ℂ)) atTop (𝓝 (J 0 / (x 0 * J 0 + Q 0 * J 1)))
```

```lean
-- Perturbed.lean
def NearPos (r : ℝ) (β : ℕ → ℂ) : Prop := ∀ n, ‖β n - (‖β n‖ : ℂ)‖ ≤ r / 4 * √‖β n‖

-- assumes hβ0 : ∀ (n : ℕ), 0 < ‖β n‖
theorem norm_approx_sub_le_near (hβ : NearPos r β) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re)
    {n N M : ℕ} (hN : n + 1 ≤ N) (hM : n + 1 ≤ M) :
    ‖approx x β N - approx x β M‖ ≤ 2 / lower (fun n => ‖β n‖) (r / 2) n

theorem dominated (hb : ∀ n, 0 < b n) (hβ : ∀ n, ‖β n‖ = b n ^ 2) {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ᶠ n in atTop, b n + b (n + 1) + δ ≤ ‖x (n + 1)‖)
    (hdiv : ¬ Summable fun n => 1 / b n)
    (hS : ∀ n, S (n + 2) = x (n + 1) * S (n + 1) + β n * S n)
    (hB : ∀ n, B (n + 2) = x (n + 1) * B (n + 1) + β n * B n)
    (hw : S 1 * B 0 - S 0 * B 1 ≠ 0)
    (hs : Tendsto (fun n => ‖S n‖ / bprod b n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, B n ≠ 0) ∧ Tendsto (fun n => S n / B n) atTop (𝓝 0)
```

```lean
-- KAxis.lean
theorem tendsto_of_minimal {α F H : ℕ → ℂ} (hF : ∀ n, F n = F (n + 1) - α (n + 1) * F (n + 2))
    (hH : ∀ n, H n = H (n + 1) - α (n + 1) * H (n + 2)) (hα : ∀ n, α (n + 1) ≠ 0)
    (hH0 : ∀ n, H n ≠ 0) (hF0 : F 0 ≠ 0) (hr : Tendsto (fun n => F n / H n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, den (fun _ => 1) (fun n => -α (n + 1)) n ≠ 0) ∧
      Tendsto (fun n => num (fun _ => 1) (fun n => -α (n + 1)) n /
        den (fun _ => 1) (fun n => -α (n + 1)) n) atTop (𝓝 (F 1 / F 0))
```

```lean
-- JFraction.lean
noncomputable def jd (a b z : ℂ) (n : ℕ) : ℂ := z + a + b + 2 * n + 1

noncomputable def jg (a b : ℂ) (n : ℕ) : ℂ := -((a + n + 1) * (b + n + 1))

noncomputable def jA (a b z : ℂ) (n : ℕ) : ℂ := num (jd a b z) (jg a b) n

noncomputable def jB (a b z : ℂ) (n : ℕ) : ℂ := den (jd a b z) (jg a b) n

def Proj (a b z : ℂ) : Prop :=
  ∃ c : ℕ → ℂ, (∀ᶠ n in atTop, c n ≠ 0) ∧
    Tendsto (fun n => jA a b z n / c n) atTop (𝓝 (kerV (a + 1) (b + 1) z)) ∧
      Tendsto (fun n => jB a b z n / c n) atTop (𝓝 (z * kerV a b z))

structure Adm (a b : ℂ) : Prop where
  re : -1 < a.re
  im : (a + b).im = 0
  ne : ∀ n : ℕ, b + n + 1 ≠ 0
  growth : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ∏ i ∈ range n, ‖b + i + 1‖ ≤ C * (n + 1) * ∏ i ∈ range n, ‖a + i + 1‖
```

```lean
-- JCutPlane.lean
theorem proj_slitPlane {a b z : ℂ} (h : Adm a b) (hz : z ∈ slitPlane)
    (hV : kerV a b z ≠ 0 ∨ kerV (a + 1) (b + 1) z ≠ 0) : Proj a b z
```

```lean
-- Continuation.lean
noncomputable def cutQuot (x β : ℕ → ℂ) (k M : ℕ) : ℂ :=
  num (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M /
    den (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M

noncomputable def limA (x β : ℕ → ℂ) (k : ℕ) (θ : ℂ) : ℂ := num x β (k + 1) + β k * num x β k * θ

noncomputable def limB (x β : ℕ → ℂ) (k : ℕ) (θ : ℂ) : ℂ := den x β (k + 1) + β k * den x β k * θ

theorem tendsto_of_limits
    (hP : ∀ᶠ M in atTop, den (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M ≠ 0)
    (hθ : Tendsto (cutQuot x β k) atTop (𝓝 θ))
    (hne : limA x β k θ ≠ 0 ∨ limB x β k θ ≠ 0)
    (hg : g0 * limA x β k θ = g1 * limB x β k θ) :
    (g0 ≠ 0 → (∀ᶠ N in atTop, den x β N ≠ 0) ∧
      Tendsto (fun N => num x β N / den x β N) atTop (𝓝 (g1 / g0))) ∧
    (g0 = 0 → g1 ≠ 0 → (∀ᶠ N in atTop, num x β N ≠ 0) ∧
      Tendsto (fun N => den x β N / num x β N) atTop (𝓝 0))

theorem continuation (hV : IsOpen V) (hVc : IsPreconnected V)
    (hX : ∀ n, DifferentiableOn ℂ (X n) V) (hB : ∀ n, DifferentiableOn ℂ (B n) V)
    (hP : ∀ M, ∀ w ∈ V, den (fun i => X (k + 1 + i) w) (fun i => B (k + 1 + i) w) M ≠ 0)
    (hθ : TendstoLocallyUniformlyOn
      (fun M w => cutQuot (fun n => X n w) (fun n => B n w) k M) θ atTop V)
    (h0 : DifferentiableOn ℂ g0 V) (h1 : DifferentiableOn ℂ g1 V) {w1 : ℂ} (hw1 : w1 ∈ V)
    (h : ∃ᶠ w in 𝓝[≠] w1, g0 w * limA (fun n => X n w) (fun n => B n w) k (θ w) =
      g1 w * limB (fun n => X n w) (fun n => B n w) k (θ w)) :
    ∀ w ∈ V, g0 w * limA (fun n => X n w) (fun n => B n w) k (θ w) =
      g1 w * limB (fun n => X n w) (fun n => B n w) k (θ w)
```
