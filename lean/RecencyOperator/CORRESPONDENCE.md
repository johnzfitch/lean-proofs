# Ground-State Absoluteness, the recency operator: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`ground-state-absoluteness`](https://github.com/johnzfitch/ground-state-absoluteness). `README.md` in this
folder says where the two differ.

## Section 1, the recency operator

`L_k u = -y^{2-k} (y^k u')'` on `[ε, Y]`, `0 < ε < Y`, with `u'(ε) = u'(Y) = 0`, in `L²(dμ_k)`, `dμ_k = y^{k-2} dy`. Here `L = log(Y/ε)`, `λ_0 = 0` and `λ_n = (k-1)²/4 + n²π²/L²`.

```lean
-- Liouville.lean
noncomputable def muOn (k : ℝ) (S : Set ℝ) : Measure ℝ :=
  (volume.restrict S).withDensity fun y => ENNReal.ofReal (y ^ (k - 2))

noncomputable def recencyOp (k : ℝ) (u' : ℝ → ℝ) (y : ℝ) : ℝ :=
  -y ^ (2 - k) * deriv (fun z => z ^ k * u' z) y
```

```lean
-- Domain.lean
noncomputable abbrev muP (k ε Y : ℝ) : Measure ℝ := muOn k (Ioc ε Y)

noncomputable def pip (k ε Y : ℝ) (f g : ℝ → ℝ) : ℝ := ∫ y in ε..Y, f y * g y * y ^ (k - 2)

structure RecencyDom (k ε Y : ℝ) (u u' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ y ∈ Icc ε Y, HasDerivWithinAt u (u' y) (Icc ε Y) y
  ac : AbsolutelyContinuousOnInterval (fun y => y ^ k * u' y) ε Y
  sq : MemLp (recencyOp k u') 2 (muP k ε Y)
  left : u' ε = 0
  right : u' Y = 0
```

```lean
-- Modes.lean
noncomputable def shift (k : ℝ) : ℝ := (k - 1) / 2

noncomputable def freq (L : ℝ) (n : ℕ) : ℝ := n * π / L

noncomputable def eig (α β L : ℝ) : ℕ → ℝ
  | 0 => α ^ 2 - β ^ 2
  | n + 1 => α ^ 2 + freq L (n + 1) ^ 2

noncomputable def lam (k L : ℝ) (n : ℕ) : ℝ := eig (shift k) (shift k) L n

@[simp] lemma lam_zero (k L : ℝ) : lam k L 0 = 0

lemma lam_of_ne_zero (k L : ℝ) {n : ℕ} (hn : n ≠ 0) :
    lam k L n = (k - 1) ^ 2 / 4 + n ^ 2 * π ^ 2 / L ^ 2
```

## Section 1, `L_k` and the Laplacian

`L_k` is the automorphic Laplacian `Δ_k = -y²(∂_x² + ∂_y²) + iky ∂_x - ky ∂_y` acting on functions of `y` alone. (The formula for `Δ_k` is equation (11) of paper 01.)

```lean
-- Isolation.lean
noncomputable def hypLaplacian (k : ℝ) (F : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -(y : ℂ) ^ 2 * (deriv (fun s => deriv (fun r => F r y) s) x +
      deriv (fun s => deriv (fun r => F x r) s) y) +
    Complex.I * k * y * deriv (fun r => F r y) x - k * y * deriv (fun r => F x r) y

theorem hypLaplacian_eq {k y : ℝ} (hy : 0 < y) {u u' : ℝ → ℝ} {u'' : ℝ}
    (hu : ∀ᶠ z in nhds y, HasDerivAt u (u' z) z) (hu' : HasDerivAt u' u'' y) (x : ℝ) :
    recencyOp k u' y = -y ^ 2 * u'' - k * y * u' y ∧
      hypLaplacian k (fun _ y => (u y : ℂ)) x y = recencyOp k u' y
```

## Section 1, the ground state `v_0` of `L_k`

`v_0` is the recency-invariant mode with eigenvalue `λ_0 = 0`. It is the normalized constant, and the projection on it is the mean with respect to `μ_k`.

```lean
-- Eigen.lean
noncomputable def phi (k ε Y : ℝ) (n : ℕ) : ℝ → ℝ :=
  linv k ε (nmode (shift k) (log (Y / ε)) n)

lemma phi_zero (hε : 0 < ε) (hY : ε < Y) {y : ℝ} (hy : 0 < y) :
    phi k ε Y 0 y = 1 / √(pip k ε Y (fun _ => 1) (fun _ => 1))
```

```lean
-- Domain.lean
noncomputable def mean (k ε Y : ℝ) (f : ℝ → ℝ) : ℝ :=
  pip k ε Y f (fun _ => 1) / pip k ε Y (fun _ => 1) (fun _ => 1)
```

```lean
-- Eigen.lean
theorem proj_const (hε : 0 < ε) (hY : ε < Y) (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    pip k ε Y f (phi k ε Y 0) * phi k ε Y 0 y = mean k ε Y f
```

```lean
-- Gap.lean
noncomputable def vcoeff (k ε Y : ℝ) (R : ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    EuclideanSpace ℝ (Fin d) := ∫ y in ε..Y, y ^ (k - 2) • phi k ε Y n y • R y

noncomputable def vmean (k ε Y : ℝ) (R : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (∫ y in ε..Y, y ^ (k - 2))⁻¹ • ∫ y in ε..Y, y ^ (k - 2) • R y

theorem vproj_const (hε : 0 < ε) (hY : ε < Y) (R : ℝ → EuclideanSpace ℝ (Fin d)) {y : ℝ}
    (hy : 0 < y) : phi k ε Y 0 y • vcoeff k ε Y R 0 = vmean k ε Y R
```

```lean
-- Restriction.lean
def IsGround (k a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ u', RecencyDom k a b u u' ∧ ∀ᵐ y ∂volume.restrict (Ioc a b), recencyOp k u' y = 0

theorem isGround_iff (ha : 0 < a) (hab : a < b) {u : ℝ → ℝ} :
    IsGround k a b u ↔ ∃ c, ∀ y ∈ Icc a b, u y = c
```

## Section 1, the weights and the measure

For sessions equally spaced in time the weights `W_j = y_j^{2-k}` represent the integral against `y^{k-2} dy` only at `k = 3/2`.

```lean
-- Isolation.lean
theorem weight_eq_mass_iff {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (k : ℝ) :
    (∃ C, ∀ j, petersson α Δt k j =
      C * ∫ y in recency α Δt (j + 1)..recency α Δt j, y ^ (k - 2)) ↔ k = 3 / 2
```

## Section 1, the coefficient `h_{0,j}`

`h_{0,j}` is the `ψ_0`-weighted mean of the content over `I_j`. It is defined because `ψ_0 > 0`, and it equals `𝐡_j` when the content is constant on `I_j`. In Lean `ψ` is any continuous positive function.

```lean
-- Isolation.lean
lemma integral_weight_pos (hε : 0 < ε) (hY : ε < Y) {ψ : ℝ → ℝ} (hc : ContinuousOn ψ (Icc ε Y))
    (hpos : ∀ y ∈ Icc ε Y, 0 < ψ y) : 0 < ∫ y in ε..Y, y ^ (k - 2) * ψ y

noncomputable def sessionMean {d : ℕ} (k a b : ℝ) (ψ : ℝ → ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∫ y in a..b, y ^ (k - 2) * ψ y)⁻¹ • ∫ y in a..b, (y ^ (k - 2) * ψ y) • h y

theorem sessionMean_spec {d : ℕ} {k a b : ℝ} (ha : 0 < a) (hab : a < b) {ψ : ℝ → ℝ}
    (hc : ContinuousOn ψ (Icc a b)) (hpos : ∀ y ∈ Icc a b, 0 < ψ y) :
    0 < ∫ y in a..b, y ^ (k - 2) * ψ y ∧
      ∀ (c : EuclideanSpace ℝ (Fin d)) (h : ℝ → EuclideanSpace ℝ (Fin d)),
        (∀ y ∈ Ico a b, h y = c) → sessionMean k a b ψ h = c
```

## Section 1, the normalization of `h_{0,j}`

For sessions equally spaced in time `μ_k(I_j)` is proportional to `y_j^{k-1}`. Without the normalization the effective weights would be proportional to `y_j` for every `k`, and the effective sample size would saturate even at `k = 2`. (`recency`, `petersson` and `neff` are the definitions of the library `GroundState`.)

```lean
-- Isolation.lean
theorem mass_interval (α Δt k : ℝ) (j : ℕ) :
    ∫ y in recency α Δt (j + 1)..recency α Δt j, y ^ (k - 2) =
      (∫ x in exp (-(α * Δt))..1, x ^ (k - 2)) * recency α Δt j ^ (k - 1)

theorem unnormalized_saturates {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (k : ℝ) :
    (∀ j, petersson α Δt k j * ∫ y in recency α Δt (j + 1)..recency α Δt j, y ^ (k - 2) =
      (∫ x in exp (-(α * Δt))..1, x ^ (k - 2)) * recency α Δt j) ∧
      Filter.Tendsto (neff fun j => petersson α Δt k j *
        ∫ y in recency α Δt (j + 1)..recency α Δt j, y ^ (k - 2)) Filter.atTop
        (nhds ((1 + exp (-(α * Δt))) / (1 - exp (-(α * Δt)))))
```

## Remark 2.4, first sentence

`N_eff^∞(k) = (1+ρ)/(1-ρ)` is an increasing function of `k`. (`neffLim` is defined in the library `GroundState`.)

```lean
-- Isolation.lean
theorem neffLim_strictMonoOn {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) :
    StrictMonoOn (neffLim α Δt) (Iio 2)
```

## Theorem 2.8, the energy and the decomposition

`E = ∫ y^k ‖R'‖² dy`, which equals `⟨L_k R, R⟩` when `R` satisfies the Neumann conditions, and `R = ⟨R, v_0⟩ v_0 + R_⊥` with `R_⊥ ⟂ v_0`. In (a) to (c) `R ∈ H¹`: it is absolutely continuous on `[ε, Y]` and `R'` is square integrable (`FormDom`).

```lean
-- Gap.lean
noncomputable def energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k ε Y : ℝ)
    (R : ℝ → E) : ℝ := ∫ y in ε..Y, y ^ k * ‖deriv R y‖ ^ 2

structure FormDom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k ε Y : ℝ) (R : ℝ → E) :
    Prop where
  ac : AbsolutelyContinuousOnInterval R ε Y
  int : IntervalIntegrable (fun y => y ^ k * ‖deriv R y‖ ^ 2) volume ε Y
```

```lean
-- Isolation.lean
theorem energy_eq_inner (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, RecencyDom k ε Y (fun y => R y i) (fun y => R' y i)) :
    FormDom k ε Y R ∧ energy k ε Y R =
      ∑ i, pip k ε Y (recencyOp k fun y => R' y i) (fun y => R y i)

noncomputable def perp (k ε Y : ℝ) (R : ℝ → EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    EuclideanSpace ℝ (Fin d) := R y - phi k ε Y 0 y • vcoeff k ε Y R 0

theorem perp_spec (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : FormDom k ε Y R) :
    (∀ y, 0 < y → phi k ε Y 0 y = phi k ε Y 0 ε) ∧
      (∀ y, R y = phi k ε Y 0 y • vcoeff k ε Y R 0 + perp k ε Y R y) ∧
      (∀ y, 0 < y → perp k ε Y R y = R y - vmean k ε Y R) ∧
      vcoeff k ε Y (perp k ε Y R) 0 = 0
```

## Theorem 2.8 (a) and (c)

`‖R_⊥‖² ≤ E / λ_1`, where `λ_1 > (k-1)²/4`. The bound depends on `E` and `λ_1` only, not on the number of sessions, the signal, or the combination weights. The proof uses `E = ∑_{n ≥ 1} λ_n ‖a_n‖²`. `λ_1` is the smallest positive eigenvalue of `L_k`.

```lean
-- Isolation.lean
theorem isolation (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : FormDom k ε Y R) :
    ∫ y in ε..Y, ‖perp k ε Y R y‖ ^ 2 * y ^ (k - 2) ≤
        energy k ε Y R / lam k (log (Y / ε)) 1 ∧
      (k - 1) ^ 2 / 4 < lam k (log (Y / ε)) 1

theorem isLeast_lam_one (hε : 0 < ε) (hY : ε < Y) :
    IsLeast {l : ℝ | 0 < l ∧ ∃ u u', RecencyDom k ε Y u u' ∧ (∃ y ∈ Icc ε Y, u y ≠ 0) ∧
      ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y = l * u y}
      (lam k (log (Y / ε)) 1)
```

```lean
-- Gap.lean
theorem hasSum_energy_vec (hε : 0 < ε) (hY : ε < Y)
    {R : ℝ → EuclideanSpace ℝ (Fin d)} (h : FormDom k ε Y R) :
    HasSum (fun n => lam k (log (Y / ε)) n * ‖vcoeff k ε Y R n‖ ^ 2) (energy k ε Y R)

theorem gap_sharp (hε : 0 < ε) (hY : ε < Y) :
    FormDom k ε Y (phi k ε Y 1) ∧ mean k ε Y (phi k ε Y 1) = 0 ∧
    pip k ε Y (phi k ε Y 1) (phi k ε Y 1) = 1 ∧
      energy k ε Y (phi k ε Y 1) = lam k (log (Y / ε)) 1
```

## Theorem 2.8 (b)

If `E < λ_1 δ²`, then `‖R_⊥‖ < δ`.

```lean
-- Isolation.lean
theorem isolation_threshold (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : FormDom k ε Y R) {δ : ℝ} (hδ : 0 < δ)
    (hE : energy k ε Y R < lam k (log (Y / ε)) 1 * δ ^ 2) :
    √(∫ y in ε..Y, ‖perp k ε Y R y‖ ^ 2 * y ^ (k - 2)) < δ
```

## Theorem 2.8, why (a) to (c) need `R ∈ H¹`

An error that is constant on the interval of each session and jumps between sessions has `R' = 0` away from the jumps, and the gap gives no bound for it (Remark 2.9). In Lean: there is a step function with `R' = 0` almost everywhere, so that the integral `E` is `0`, but `R_⊥ ≠ 0`.

```lean
-- Isolation.lean
theorem isolation_step (hε : 0 < ε) (hY : ε < Y) (k : ℝ) : ∃ R : ℝ → ℝ,
    (∀ᵐ y, HasDerivAt R 0 y) ∧ energy k ε Y R = 0 ∧
      0 < ∫ y in ε..Y, (R y - mean k ε Y R) ^ 2 * y ^ (k - 2)
```

## Text before Theorem 2.8, and Remark 2.9

The energy of `L_k` sees everything except `v_0`.

```lean
-- Isolation.lean
theorem energy_eq_zero_iff (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : FormDom k ε Y R) : energy k ε Y R = 0 ↔ ∃ b, ∀ y ∈ Icc ε Y, R y = b
```

## Remark 2.9, last part, an error with a jump

An error that is constant on each `I_j` and jumps between sessions has `R' = 0` away from the jumps, but its
energy as a quadratic form, the sum `∑ λ_n ‖a_n‖²`, is infinite: if the sum were finite, `R` would be in `H¹` and
would have no jumps. In Lean `a_n` is `vcoeff k ε Y R n`, and `λ_n` is `lam k (log (Y / ε)) n`.

```lean
-- FormSum.lean
theorem session_energy_iff {N : ℕ} (hN : N ≠ 0) {y : ℕ → ℝ} (h0 : 0 < y 0)
    (hy : ∀ i < N, y i < y (i + 1)) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℕ → EuclideanSpace ℝ (Fin d)} (hR : ∀ i < N, ∀ t ∈ Ioo (y i) (y (i + 1)), R t = h i) :
    (∀ i < N, ∀ t ∈ Ioo (y i) (y (i + 1)), HasDerivAt R 0 t) ∧
      ((Summable fun n => lam k (log (y N / y 0)) n * ‖vcoeff k (y 0) (y N) R n‖ ^ 2) ↔
        ∀ i < N, h i = h 0)

theorem jump_energy_infinite (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : MemLp R 2 (muP k ε Y)) {c : ℝ} (hc : c ∈ Ioo ε Y) {l₁ l₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : Tendsto R (𝓝[<] c) (𝓝 l₁)) (h2 : Tendsto R (𝓝[>] c) (𝓝 l₂)) (hne : l₁ ≠ l₂) :
    (¬ Summable fun n => lam k (log (Y / ε)) n * ‖vcoeff k ε Y R n‖ ^ 2) ∧
      Tendsto (fun N => ∑ n ∈ Finset.range N, lam k (log (Y / ε)) n * ‖vcoeff k ε Y R n‖ ^ 2)
        atTop atTop

theorem summable_energy_iff (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : MemLp R 2 (muP k ε Y)) :
    (Summable fun n => lam k (log (Y / ε)) n * ‖vcoeff k ε Y R n‖ ^ 2) ↔
      ∃ R', FormDom k ε Y R' ∧ R =ᵐ[volume.restrict (Ioc ε Y)] R'
```

## Remark 2.10, the parameter `ξ`

In `λ = (k-1)²/4 + ξ²` the modes `n ≥ 1` have real `ξ`, and mode `0` has `ξ = i(k-1)/2` and lies below the threshold `(k-1)²/4` (for `k ≠ 1`). For `k = 2`, `(k-1)²/4 = 1/4`.

```lean
-- Isolation.lean
theorem spectral_parameter (k L : ℝ) :
    (∀ n : ℕ, n ≠ 0 → lam k L n = (k - 1) ^ 2 / 4 + (n * π / L) ^ 2) ∧
      (lam k L 0 : ℂ) = (k - 1) ^ 2 / 4 + (Complex.I * (k - 1) / 2) ^ 2 ∧
      (k ≠ 1 → lam k L 0 < (k - 1) ^ 2 / 4) ∧ ((2 : ℝ) - 1) ^ 2 / 4 = 1 / 4
```

## Theorem 3.1 (a), last sentence

The second term cannot be replaced by a bound in the energy `E` of `R`: there are errors with `E = 0` and `R_0` of any size.

```lean
-- Isolation.lean
theorem zero_energy (hε : 0 < ε) (hY : ε < Y) {ψ : ℝ → ℝ} (hc : ContinuousOn ψ (Icc ε Y))
    (hpos : ∀ y ∈ Icc ε Y, 0 < ψ y) (r : EuclideanSpace ℝ (Fin d)) :
    ∃ b : EuclideanSpace ℝ (Fin d), FormDom k ε Y (fun _ => b) ∧
      energy k ε Y (fun _ => b) = 0 ∧ ∫ y in ε..Y, y ^ (k - 2) • ψ y • b = r

theorem no_energy_bound (hε : 0 < ε) (hY : ε < Y) (hd : d ≠ 0) {ψ : ℝ → ℝ}
    (hc : ContinuousOn ψ (Icc ε Y)) (hpos : ∀ y ∈ Icc ε Y, 0 < ψ y) :
    ¬ ∃ B : ℝ → ℝ, ∀ R : ℝ → EuclideanSpace ℝ (Fin d), FormDom k ε Y R →
      ‖∫ y in ε..Y, y ^ (k - 2) • ψ y • R y‖ ≤ B (energy k ε Y R)
```

## Corollary 3.2 (i), second sentence, for growing `λ`

Under increasing compression modes fall below `F_n = 1/2` one at a time and identity falls last. Here for any positive, strictly decreasing `σ_n`. (`fidelity` is `F_n`, defined in the library `GroundState`.)

```lean
-- Isolation.lean
theorem modes_fall {σ : ℕ → ℝ} (hσ : ∀ n, 0 < σ n) (h : StrictAnti σ) {l : ℝ} (hl : 0 < l) :
    (∀ m, 1 / 2 ≤ fidelity (σ m) l ↔ l ≤ σ m) ∧
      (∀ n, σ (n + 1) < l → l ≤ σ n → ∀ m, 1 / 2 ≤ fidelity (σ m) l ↔ m ≤ n) ∧
      (σ 0 < l → ∀ m, fidelity (σ m) l < 1 / 2)
```

## Corollary 3.2 (ii), second half

Sessions with content of the same sign all contribute to the coefficient of mode `0` in the same direction. In Lean this is proved for any positive `ψ`. That `ψ_0` is positive, and is the only mode without a sign change, is proved in the library `EichlerKernel` (`psiFun_zero_sign`, `psiFun_hasNodes`).

```lean
-- Isolation.lean
theorem sessionMean_nonneg {d : ℕ} {k a b : ℝ} (ha : 0 < a) (hab : a < b) {ψ : ℝ → ℝ}
    (hpos : ∀ y ∈ Icc a b, 0 < ψ y) {h : ℝ → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hh : ∀ y ∈ Ico a b, 0 ≤ h y i) : 0 ≤ sessionMean k a b ψ h i
```

## Corollary 3.2 (iii)

`N_eff` depends only on the weights and is the same for every mode. (`IsNoise`, `coef` and `neff` are the signal model, the coefficient and `N_eff` of the library `GroundState`.)

```lean
-- Isolation.lean
theorem neff_every_mode {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {η : ℕ → ℕ → Ω → E} {s : ℕ → ℝ} (h : ∀ n, IsNoise P (η n) (s n))
    {W : ℕ → ℝ} {N : ℕ} (hW : ∑ i ∈ Finset.range N, W i ≠ 0) (μ : ℕ → E) (n : ℕ) :
    ∫ ω, ‖coef W (μ n) (η n) N ω - μ n‖ ^ 2 ∂P = s n ^ 2 / neff W N
```

## The operator: the Liouville substitution

`(U f)(t) = y^{(k-1)/2} f(y)`, `y = a e^t`, is a unitary map onto `L²(dt)`, `U L_k U⁻¹ = -∂² + (k-1)²/4`, and the Neumann conditions become `v' = ((k-1)/2) v`. (Paper 01, Remark 5.4; supplement to paper 05, Definition 1.2, Lemmas 1.3 and 1.4; *Identity-Protected Recency Transport*, Lemma 3.1.)

```lean
-- Liouville.lean
noncomputable def dil (a t : ℝ) : ℝ := a * exp t

noncomputable def liou (k a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := dil a t ^ shift k * f (dil a t)

lemma liou_eq (k : ℝ) {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (t : ℝ) :
    liou k a f t = exp ((k - 1) * (t + log a) / 2) * f (exp (t + log a))

noncomputable def linv (k a : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ := y ^ (-shift k) * g (log (y / a))

noncomputable def liouEquiv (k : ℝ) {a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s) :
    Lp ℝ 2 (muOn k (dil a '' s)) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict s) :=
  LinearIsometryEquiv.ofSurjective (liouIsometry k ha hs) (liouIsometry_surjective k ha hs)

lemma liouEquiv_apply (k : ℝ) {a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s)
    (f : Lp ℝ 2 (muOn k (dil a '' s))) :
    liouEquiv k ha hs f =ᵐ[volume.restrict s] liou k a f

lemma image_dil_univ : dil 1 '' univ = Ioi 0

lemma image_dil_Ioc {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    dil ε '' Ioc 0 (log (Y / ε)) = Ioc ε Y

theorem liouville_normal_form {k a : ℝ} (ha : 0 < a) {f f' : ℝ → ℝ} {t : ℝ}
    (hf : ∀ᶠ y in nhds (dil a t), HasDerivAt f (f' y) y)
    (hf' : DifferentiableAt ℝ f' (dil a t)) :
    liou k a (recencyOp k f') t =
      -deriv (deriv (liou k a f)) t + (k - 1) ^ 2 / 4 * liou k a f t

theorem liouville_conjugation (k : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ) :
    liou k 1 (recencyOp k (deriv (linv k 1 g))) t =
      -deriv (deriv g) t + (k - 1) ^ 2 / 4 * g t

theorem deriv_liou_sub {k a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' (dil a t)) :
    deriv (liou k a f) t - shift k * liou k a f t = dil a t ^ shift k * (dil a t * f')
```

```lean
-- Domain.lean
noncomputable def dliou (k a : ℝ) (u u' : ℝ → ℝ) (t : ℝ) : ℝ :=
  dil a t ^ shift k * (shift k * u (dil a t) + dil a t * u' (dil a t))

theorem recencyDom_iff (hε : 0 < ε) (hY : ε < Y) {u u' : ℝ → ℝ} : RecencyDom k ε Y u u' ↔
    RobinDom (shift k) (log (Y / ε)) (liou k ε u) (dliou k ε u u')
```

## The operator: eigenvalues and eigenfunctions

`-∂² + α²` on `[0, L]` with `v' = β v` at both ends has the eigenvalues `α² - β²` and `α² + n²π²/L²`, `n ≥ 1`, all simple, with eigenfunctions `e^{βt}` and `cos(nπt/L) + (βL/nπ) sin(nπt/L)`. For `L_k`, `α = β = (k-1)/2`. (Paper 01, Section 5; paper 02p, Definition 1.1; paper 06, Theorem 5.1 (1), (2); *Identity-Protected Recency Transport*, Proposition 3.3 and Appendix B.)

```lean
-- Robin.lean
structure RobinDom (β L : ℝ) (v v' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ t ∈ Icc 0 L, HasDerivWithinAt v (v' t) (Icc 0 L) t
  ac : AbsolutelyContinuousOnInterval v' 0 L
  sq : MemLp (deriv v') 2 (lebI L)
  left : v' 0 = β * v 0
  right : v' L = β * v L

noncomputable def schrod (α : ℝ) (v v' : ℝ → ℝ) (t : ℝ) : ℝ := -deriv v' t + α ^ 2 * v t
```

```lean
-- Modes.lean
noncomputable def mode (β L : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => exp (β * t)
  | n + 1 => fun t => cos (freq L (n + 1) * t) + β / freq L (n + 1) * sin (freq L (n + 1) * t)

lemma mode_eq (β L : ℝ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    mode β L n t = cos (n * π * t / L) + β * L / (n * π) * sin (n * π * t / L)

theorem integral_mode_sq (β : ℝ) {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) :
    ∫ t in 0..L, mode β L n t ^ 2 = L / 2 * (1 + β ^ 2 * L ^ 2 / (n ^ 2 * π ^ 2))

theorem integral_mode_zero_sq {β : ℝ} (hβ : β ≠ 0) (L : ℝ) :
    ∫ t in 0..L, mode β L 0 t ^ 2 = (exp (2 * β * L) - 1) / (2 * β)

theorem integral_mode_zero_sq_zero (L : ℝ) : ∫ t in 0..L, mode 0 L 0 t ^ 2 = L

theorem eig_strictMono (α β : ℝ) {L : ℝ} (hL : 0 < L) : StrictMono (eig α β L)

theorem tendsto_eig (α β : ℝ) {L : ℝ} (hL : 0 < L) :
    Filter.Tendsto (eig α β L) Filter.atTop Filter.atTop
```

```lean
-- Spectrum.lean
theorem eigen_iff (hL : 0 < L) (α β l : ℝ) :
    (∃ v v', RobinDom β L v v' ∧ (∃ t ∈ Icc 0 L, v t ≠ 0) ∧
      ∀ᵐ t ∂lebI L, schrod α v v' t = l * v t) ↔ ∃ n, l = eig α β L n

theorem eigenspace (hL : 0 < L) (h : RobinDom β L v v') {n : ℕ}
    (he : ∀ᵐ t ∂lebI L, schrod α v v' t = eig α β L n * v t) :
    ∃ a : ℝ, ∀ t ∈ Icc 0 L, v t = a * mode β L n t

theorem eigen_complex (hL : 0 < L) (α β : ℝ) {p q : ℝ} {w w' : ℝ → ℝ} (hv : RobinDom β L v v')
    (hw : RobinDom β L w w') (hne : ∃ t ∈ Icc 0 L, v t ≠ 0 ∨ w t ≠ 0)
    (h1 : ∀ᵐ t ∂lebI L, schrod α v v' t = p * v t - q * w t)
    (h2 : ∀ᵐ t ∂lebI L, schrod α w w' t = q * v t + p * w t) :
    q = 0 ∧ ∃ n, p = eig α β L n
```

```lean
-- Eigen.lean
noncomputable def ymode (k ε Y : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (y / ε) ^ (-shift k) * mode (shift k) (log (Y / ε)) n (log (y / ε))

lemma phi_eq (hε : 0 < ε) (hY : ε < Y) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    phi k ε Y n y = ymode k ε Y n y / √(pip k ε Y (ymode k ε Y n) (ymode k ε Y n))

theorem recency_eigen_iff (hε : 0 < ε) (hY : ε < Y) (l : ℝ) :
    (∃ u u', RecencyDom k ε Y u u' ∧ (∃ y ∈ Icc ε Y, u y ≠ 0) ∧
      ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y = l * u y) ↔
      ∃ n, l = lam k (log (Y / ε)) n

theorem recency_eigenspace (hε : 0 < ε) (hY : ε < Y)
    {u u' : ℝ → ℝ} (h : RecencyDom k ε Y u u') {n : ℕ}
    (he : ∀ᵐ y ∂volume.restrict (Ioc ε Y),
      recencyOp k u' y = lam k (log (Y / ε)) n * u y) :
    ∃ a : ℝ, ∀ y ∈ Icc ε Y, u y = a * ymode k ε Y n y

theorem recencyDom_phi (hε : 0 < ε) (hY : ε < Y) (n : ℕ) : ∃ u', RecencyDom k ε Y (phi k ε Y n) u' ∧
    ∀ᵐ y ∂volume.restrict (Ioc ε Y),
      recencyOp k u' y = lam k (log (Y / ε)) n * phi k ε Y n y
```

```lean
-- Operator.lean
theorem recency_eigen_complex (hε : 0 < ε) (hY : ε < Y) {p q : ℝ} {u u' w w' : ℝ → ℝ}
    (hu : RecencyDom k ε Y u u') (hw : RecencyDom k ε Y w w')
    (hne : ∃ y ∈ Icc ε Y, u y ≠ 0 ∨ w y ≠ 0)
    (h1 : ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y = p * u y - q * w y)
    (h2 : ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k w' y = q * u y + p * w y) :
    q = 0 ∧ ∃ n, p = lam k (log (Y / ε)) n
```

## The operator: the eigenbasis

The normalized eigenfunctions are an orthonormal basis.

```lean
-- Parseval.lean
structure IsL2Basis (μ : Measure α) (φ : ℕ → α → ℝ) : Prop where
  memLp : ∀ n, MemLp (φ n) 2 μ
  ortho : ∀ m n, ∫ t, φ m t * φ n t ∂μ = if m = n then 1 else 0
  complete : ∀ f, MemLp f 2 μ → (∀ n, ∫ t, f t * φ n t ∂μ = 0) → f =ᵐ[μ] 0
```

```lean
-- Sines.lean
noncomputable abbrev lebI (L : ℝ) : Measure ℝ := volume.restrict (Ioc 0 L)

theorem ae_eq_zero_of_integral_sin {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hg : Integrable g (lebI L))
    (h : ∀ n, ∫ t, g t * sin (freq L (n + 1) * t) ∂lebI L = 0) : g =ᵐ[lebI L] 0
```

```lean
-- Modes.lean
noncomputable def nmode (β L : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  mode β L n t / √(∫ s in 0..L, mode β L n s ^ 2)
```

```lean
-- Robin.lean
theorem isL2Basis_nmode (β : ℝ) {L : ℝ} (hL : 0 < L) : IsL2Basis (lebI L) (nmode β L)
```

```lean
-- Eigen.lean
theorem isL2Basis_phi (hε : 0 < ε) (hY : ε < Y) : IsL2Basis (muP k ε Y) (phi k ε Y)
```

## The operator: domain, self-adjointness, spectrum

`L_k` is self-adjoint, and its spectrum is the list of eigenvalues.

```lean
-- Spectrum.lean
noncomputable def rcoeff (β L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ := ∫ t, f t * nmode β L n t ∂lebI L

theorem mem_dom_iff (hL : 0 < L) (α β : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (lebI L)) :
    (∃ v v', RobinDom β L v v' ∧ f =ᵐ[lebI L] v) ↔
      Summable fun n => (eig α β L n * rcoeff β L f n) ^ 2

theorem selfAdjoint (hL : 0 < L) (α β : ℝ) {w u : ℝ → ℝ} (hw : MemLp w 2 (lebI L))
    (hu : MemLp u 2 (lebI L)) (h : ∀ v v', RobinDom β L v v' →
      ∫ t, schrod α v v' t * w t ∂lebI L = ∫ t, v t * u t ∂lebI L) :
    ∃ v v', RobinDom β L v v' ∧ w =ᵐ[lebI L] v ∧ schrod α v v' =ᵐ[lebI L] u

theorem resolvent (hL : 0 < L) (α β : ℝ) {l δ : ℝ} (hδ : 0 < δ) (hl : ∀ n, δ ≤ |eig α β L n - l|)
    {f : ℝ → ℝ} (hf : MemLp f 2 (lebI L)) :
    (∃ v v', RobinDom β L v v' ∧ ∀ᵐ t ∂lebI L, schrod α v v' t - l * v t = f t) ∧
    ∀ v v', RobinDom β L v v' → (∀ᵐ t ∂lebI L, schrod α v v' t - l * v t = f t) →
      ∫ t, v t ^ 2 ∂lebI L ≤ (∫ t, f t ^ 2 ∂lebI L) / δ ^ 2

lemma exists_dist (hL : 0 < L) (α β : ℝ) {l : ℝ} (hl : ∀ n, eig α β L n ≠ l) :
    ∃ δ > 0, ∀ n, δ ≤ |eig α β L n - l|
```

```lean
-- Eigen.lean
theorem RecencyDom.symm (hε : 0 < ε) (hY : ε < Y) {u u' w w' : ℝ → ℝ} (h : RecencyDom k ε Y u u')
    (h2 : RecencyDom k ε Y w w') :
    pip k ε Y (recencyOp k u') w = pip k ε Y u (recencyOp k w')

theorem RecencyDom.pip_op_phi (hε : 0 < ε) (hY : ε < Y)
    {u u' : ℝ → ℝ} (h : RecencyDom k ε Y u u') (n : ℕ) :
    pip k ε Y (recencyOp k u') (phi k ε Y n) =
      lam k (log (Y / ε)) n * pip k ε Y u (phi k ε Y n)
```

```lean
-- Operator.lean
theorem mem_recencyDom_iff (hε : 0 < ε) (hY : ε < Y) {f : ℝ → ℝ} (hf : MemLp f 2 (muP k ε Y)) :
    (∃ u u', RecencyDom k ε Y u u' ∧ f =ᵐ[volume.restrict (Ioc ε Y)] u) ↔
      Summable fun n => (lam k (log (Y / ε)) n * pip k ε Y f (phi k ε Y n)) ^ 2

theorem recency_selfAdjoint (hε : 0 < ε) (hY : ε < Y) {w g : ℝ → ℝ} (hw : MemLp w 2 (muP k ε Y))
    (hg : MemLp g 2 (muP k ε Y))
    (h : ∀ u u', RecencyDom k ε Y u u' → pip k ε Y (recencyOp k u') w = pip k ε Y u g) :
    ∃ u u', RecencyDom k ε Y u u' ∧ w =ᵐ[volume.restrict (Ioc ε Y)] u ∧
      recencyOp k u' =ᵐ[volume.restrict (Ioc ε Y)] g

theorem recency_resolvent (hε : 0 < ε) (hY : ε < Y) {l δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ n, δ ≤ |lam k (log (Y / ε)) n - l|) {f : ℝ → ℝ} (hf : MemLp f 2 (muP k ε Y)) :
    (∃ u u', RecencyDom k ε Y u u' ∧
      ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y - l * u y = f y) ∧
    ∀ u u', RecencyDom k ε Y u u' →
      (∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y - l * u y = f y) →
      pip k ε Y u u ≤ pip k ε Y f f / δ ^ 2

lemma recency_exists_dist (hε : 0 < ε) (hY : ε < Y) {l : ℝ}
    (hl : ∀ n, lam k (log (Y / ε)) n ≠ l) : ∃ δ > 0, ∀ n, δ ≤ |lam k (log (Y / ε)) n - l|

theorem recency_unique (hε : 0 < ε) (hY : ε < Y) {l : ℝ}
    (hl : ∀ n, lam k (log (Y / ε)) n ≠ l) {f u u' w w' : ℝ → ℝ}
    (hu : RecencyDom k ε Y u u') (hw : RecencyDom k ε Y w w')
    (h1 : ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y - l * u y = f y)
    (h2 : ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k w' y - l * w y = f y) :
    ∀ y ∈ Icc ε Y, u y = w y
```

## The operator: energy and gap

`∑ λ_n c_n² = E(R)` and `‖R - mean‖² ≤ E(R)/λ_1` for every `R ∈ H¹`, without boundary conditions. (Paper 01, Corollary 5.7; paper 02, Theorem A.5 (b), (c).)

```lean
-- Gap.lean
theorem hasSum_energy_real (hε : 0 < ε) (hY : ε < Y) {R : ℝ → ℝ} (h : FormDom k ε Y R) :
    HasSum (fun n => lam k (log (Y / ε)) n * pip k ε Y R (phi k ε Y n) ^ 2) (energy k ε Y R)

theorem gap (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)} (h : FormDom k ε Y R) :
    ∫ y in ε..Y, ‖R y - vmean k ε Y R‖ ^ 2 * y ^ (k - 2) ≤
      energy k ε Y R / lam k (log (Y / ε)) 1

theorem gap_real (hε : 0 < ε) (hY : ε < Y) {R : ℝ → ℝ} (h : FormDom k ε Y R) :
    ∫ y in ε..Y, (R y - mean k ε Y R) ^ 2 * y ^ (k - 2) ≤
      energy k ε Y R / lam k (log (Y / ε)) 1

theorem RecencyDom.energy_eq_pip (hε : 0 < ε) (hY : ε < Y)
    {u u' : ℝ → ℝ} (h : RecencyDom k ε Y u u') :
    energy k ε Y u = pip k ε Y (recencyOp k u') u

theorem remainder_le_energy (hε : 0 < ε) (hY : ε < Y)
    {R : ℝ → EuclideanSpace ℝ (Fin d)} (h : FormDom k ε Y R) {r : ℕ}
    (hr : r ≠ 0) : ∫ y in ε..Y, ‖remainder k ε Y R r y‖ ^ 2 * y ^ (k - 2) ≤
      energy k ε Y R / lam k (log (Y / ε)) r
```

```lean
-- Dirichlet.lean
theorem weighted_wirtinger {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {G : ℝ → ℝ}
    (hG : AbsolutelyContinuousOnInterval G ε Y)
    (hi : IntervalIntegrable (fun y => y ^ (2 - k) * deriv G y ^ 2) volume ε Y) (h0 : G ε = 0)
    (h1 : G Y = 0) : lam k (log (Y / ε)) 1 * ∫ y in ε..Y, y ^ (-k) * G y ^ 2 ≤
      ∫ y in ε..Y, y ^ (2 - k) * deriv G y ^ 2
```

## The operator: truncation error

For `ĝ` in the domain of `L_k^m`, `‖ĝ - ĝ^{(r)}‖² = ∑_{n ≥ r} ‖c_n‖² ≤ λ_r^{-2m} ‖L_k^m ĝ‖² = O(r^{-4m})`. (Paper 02, Theorem A.4; paper 02p, Theorem 5.1 (a) to (c); paper 05, Proposition 6.3.) The bound needs `r ≥ 1`.

```lean
-- Gap.lean
noncomputable def remainder (k ε Y : ℝ) (R : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℕ) (y : ℝ) :
    EuclideanSpace ℝ (Fin d) := R y - ∑ n ∈ Finset.range r, phi k ε Y n y • vcoeff k ε Y R n

theorem hasSum_remainder (hε : 0 < ε) (hY : ε < Y)
    {R : ℝ → EuclideanSpace ℝ (Fin d)} (h : MemLp R 2 (muP k ε Y)) (r : ℕ) :
    HasSum (fun n => ‖vcoeff k ε Y R (n + r)‖ ^ 2)
      (∫ y in ε..Y, ‖remainder k ε Y R r y‖ ^ 2 * y ^ (k - 2))
```

```lean
-- Truncation.lean
inductive IsIter (k ε Y : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | zero {u w : ℝ → ℝ} : MemLp u 2 (muP k ε Y) → u =ᵐ[volume.restrict (Ioc ε Y)] w →
      IsIter k ε Y 0 u w
  | succ {m : ℕ} {u v v' w : ℝ → ℝ} : u =ᵐ[volume.restrict (Ioc ε Y)] v → RecencyDom k ε Y v v' →
      IsIter k ε Y m (recencyOp k v') w → IsIter k ε Y (m + 1) u w

theorem truncation (hε : 0 < ε) (hY : ε < Y) {m r : ℕ} (hr : 1 ≤ r)
    {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) :
    (∫ y in ε..Y, ‖remainder k ε Y g r y‖ ^ 2 * y ^ (k - 2) =
        ∑' n, ‖vcoeff k ε Y g (n + r)‖ ^ 2) ∧
      ∫ y in ε..Y, ‖remainder k ε Y g r y‖ ^ 2 * y ^ (k - 2) ≤
        (∫ y in ε..Y, ‖w y‖ ^ 2 * y ^ (k - 2)) / lam k (log (Y / ε)) r ^ (2 * m)

theorem truncation_rate (hε : 0 < ε) (hY : ε < Y) {m r : ℕ} (hr : 1 ≤ r)
    {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) :
    ∫ y in ε..Y, ‖remainder k ε Y g r y‖ ^ 2 * y ^ (k - 2) ≤
      (log (Y / ε) / (r * π)) ^ (4 * m) * ∫ y in ε..Y, ‖w y‖ ^ 2 * y ^ (k - 2)

theorem truncation_zero (hε : 0 < ε) (hY : ε < Y) :
    IsIter k ε Y 1 (fun _ => 1) (fun _ => 0) ∧
      0 < ∫ y in ε..Y, (1 : ℝ) ^ 2 * y ^ (k - 2) ∧
      ¬ ∃ C : ℝ, ∫ y in ε..Y, (1 : ℝ) ^ 2 * y ^ (k - 2) ≤
        C * ∫ y in ε..Y, (0 : ℝ) ^ 2 * y ^ (k - 2)
```

## The operator: step functions

A step shadow is not in the domain. Its coefficients are `O(1/n)` and its truncation error is `O(1/r)`. (Paper 02p, Remark 5.3.)

```lean
-- Truncation.lean
noncomputable def step {N : ℕ} (a b : Fin N → ℝ) (h : Fin N → EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    EuclideanSpace ℝ (Fin d) := ∑ j, (Ico (a j) (b j)).indicator (fun _ => h j) y

theorem jump_not_mem {f : ℝ → ℝ} {p m q c₁ c₂ : ℝ} (hp : ε ≤ p) (hpm : p < m) (hmq : m < q)
    (hq : q ≤ Y) (h1 : ∀ y ∈ Ioo p m, f y = c₁) (h2 : ∀ y ∈ Ioo m q, f y = c₂) (hc : c₁ ≠ c₂) :
    ¬ ∃ u u', RecencyDom k ε Y u u' ∧ f =ᵐ[volume.restrict (Ioc ε Y)] u

theorem integral_phi_piece (hε : 0 < ε) (hY : ε < Y) {n : ℕ} (hn : n ≠ 0) {u' : ℝ → ℝ}
    (h : RecencyDom k ε Y (phi k ε Y n) u') {p q : ℝ} (hp : ε ≤ p) (hpq : p ≤ q) (hq : q ≤ Y) :
    ∫ y in p..q, phi k ε Y n y * y ^ (k - 2) =
      -(lam k (log (Y / ε)) n)⁻¹ * (q ^ k * u' q - p ^ k * u' p)

theorem vcoeff_step (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {a b : Fin N → ℝ}
    (hab : ∀ j, ε ≤ a j ∧ a j ≤ b j ∧ b j ≤ Y) (h : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    vcoeff k ε Y (step a b h) n =
      ∑ j, (∫ y in a j..b j, phi k ε Y n y * y ^ (k - 2)) • h j

theorem step_remainder (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {a b : Fin N → ℝ}
    (hab : ∀ j, ε ≤ a j ∧ a j ≤ b j ∧ b j ≤ Y) (h : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, (∀ n : ℕ, n ≠ 0 → ‖vcoeff k ε Y (step a b h) n‖ ≤ C / n) ∧
      ∀ r : ℕ, 1 ≤ r → ∫ y in ε..Y, ‖remainder k ε Y (step a b h) r y‖ ^ 2 * y ^ (k - 2) ≤
        2 * C ^ 2 / r
```

## The operator: the flow `e^{-s L_k}`

The component in mode `n` is multiplied by `e^{-s λ_n}`. Only the ground state is unattenuated, and every other component decays at least as fast as `e^{-s λ_1}`. (*Identity-Protected Recency Transport*, Remark 3.2.)

```lean
-- Operator.lean
structure IsFlow (k ε Y s : ℝ) (f g : ℝ → EuclideanSpace ℝ (Fin d)) : Prop where
  memLp : MemLp g 2 (muP k ε Y)
  coeff : ∀ n, vcoeff k ε Y g n = exp (-s * lam k (log (Y / ε)) n) • vcoeff k ε Y f n

theorem exists_flow (hε : 0 < ε) (hY : ε < Y) {s : ℝ} (hs : 0 ≤ s)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 (muP k ε Y)) :
    ∃ g, IsFlow k ε Y s f g

theorem IsFlow.mem_recencyDom (hε : 0 < ε) (hY : ε < Y) {s : ℝ} (hs : 0 < s)
    {f g : ℝ → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 (muP k ε Y)) (h : IsFlow k ε Y s f g)
    (i : Fin d) : ∃ u u', RecencyDom k ε Y u u' ∧
      (fun y => g y i) =ᵐ[volume.restrict (Ioc ε Y)] u

theorem IsFlow.norm_le (hε : 0 < ε) (hY : ε < Y) {s : ℝ} (hs : 0 ≤ s)
    {f g : ℝ → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 (muP k ε Y)) (h : IsFlow k ε Y s f g) :
    vcoeff k ε Y g 0 = vcoeff k ε Y f 0 ∧ ∀ r, (∀ n < r, vcoeff k ε Y f n = 0) →
      ∫ y in ε..Y, ‖g y‖ ^ 2 * y ^ (k - 2) ≤ exp (-s * lam k (log (Y / ε)) r) ^ 2 *
        ∫ y in ε..Y, ‖f y‖ ^ 2 * y ^ (k - 2)
```

## Several intervals: the gap

`λ_1 - λ_0 = V_0 + π²/T² > V_0 = (k-1)²/4` on every interval of hyperbolic length `T`. For `k = 1` the gap closes. (Paper 06, Theorem 5.1 (2) and Sections 5.2 and 6.3.)

```lean
-- Restriction.lean
theorem gap_uniform (k : ℝ) {L : ℝ} (hL : 0 < L) :
    lam k L 1 - lam k L 0 = (k - 1) ^ 2 / 4 + π ^ 2 / L ^ 2 ∧
      (k - 1) ^ 2 / 4 < lam k L 1 - lam k L 0

theorem tendsto_gap_one :
    Filter.Tendsto (fun L => lam 1 L 1 - lam 1 L 0) Filter.atTop (nhds 0)

theorem gap_every_scope (ha : 0 < a) (hab : a < b) (hk : k ≠ 1) {u : ℝ → ℝ}
    (h : FormDom k a b u) : ∫ y in a..b, (u y - mean k a b u) ^ 2 * y ^ (k - 2) ≤
      ((k - 1) ^ 2 / 4)⁻¹ * energy k a b u
```

## Several intervals: restriction

Restriction maps ground states isomorphically onto ground states, compatibly with composition, and it does not map eigenfunctions of index `n ≥ 1` to eigenfunctions of index `n`. The constants are the only functions on `{y > 0}` that are ground states on every interval. (Paper 06, Theorem 5.1 (3), Corollary 6.1.)

```lean
-- Restriction.lean
def ground (k : ℝ) (ha : 0 < a) (hab : a < b) : Submodule ℝ (Icc a b → ℝ) where
  carrier := {f | ∃ u, IsGround k a b u ∧ ∀ y, f y = u y}
  zero_mem' := ⟨fun _ => 0, isGround_const ha hab 0, fun _ => rfl⟩
  add_mem' := fun ⟨_, hu, hf⟩ ⟨_, hw, hg⟩ =>
    ⟨_, hu.add ha hab hw, fun y => congrArg₂ (· + ·) (hf y) (hg y)⟩
  smul_mem' := fun r _ ⟨_, hu, hf⟩ => ⟨_, hu.smul ha hab r, fun y => congrArg (r * ·) (hf y)⟩

lemma mem_ground_iff (ha : 0 < a) (hab : a < b) {f : Icc a b → ℝ} :
    f ∈ ground k ha hab ↔ ∃ c, ∀ y, f y = c

def restrictLin (k : ℝ) (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (hab' : a' < b')
    (h : Icc a b ⊆ Icc a' b') : ground k ha' hab' →ₗ[ℝ] ground k ha hab :=
  (LinearMap.funLeft ℝ ℝ (Set.inclusion h)).restrict fun f hf => by
    obtain ⟨c, hc⟩ := (mem_ground_iff ha' hab').1 hf
    exact (mem_ground_iff ha hab).2 ⟨c, fun y => hc _⟩

noncomputable def restrictGround (k : ℝ) (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (hab' : a' < b')
    (h : Icc a b ⊆ Icc a' b') : ground k ha' hab' ≃ₗ[ℝ] ground k ha hab :=
  LinearEquiv.ofBijective (restrictLin k ha hab ha' hab' h)
    (restrictLin_bijective ha hab ha' hab' h)

theorem restrictGround_apply (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (hab' : a' < b')
    (h : Icc a b ⊆ Icc a' b') (f : ground k ha' hab') (y : Icc a b) :
    (restrictGround k ha hab ha' hab' h f : Icc a b → ℝ) y = f.1 ⟨y, h y.2⟩

theorem restrictGround_trans {a'' b'' : ℝ} (ha : 0 < a) (hab : a < b) (ha' : 0 < a')
    (hab' : a' < b') (ha'' : 0 < a'') (hab'' : a'' < b'') (h : Icc a b ⊆ Icc a' b')
    (h' : Icc a' b' ⊆ Icc a'' b'') :
    (restrictGround k ha' hab' ha'' hab'' h').trans (restrictGround k ha hab ha' hab' h) =
      restrictGround k ha hab ha'' hab'' (h.trans h')

theorem isGround_forall_iff {u : ℝ → ℝ} :
    ((∀ a b, 0 < a → a < b → IsGround k a b u) ↔ ∃ c, ∀ y, 0 < y → u y = c) ∧
      ∀ a b, 0 < a → a < b → IsGround k a b u → ∃! c, ∀ y ∈ Icc a b, u y = c

theorem restrict_excited (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (h1 : a' ≤ a) (h2 : b ≤ b')
    (hlt : a' < a ∨ b < b') {n : ℕ} (hn : n ≠ 0) {u u' : ℝ → ℝ} (h : RecencyDom k a' b' u u')
    (hne : ∃ y ∈ Icc a' b', u y ≠ 0)
    (he : ∀ᵐ y ∂volume.restrict (Ioc a' b'),
      recencyOp k u' y = lam k (log (b' / a')) n * u y) :
    (∃ y ∈ Icc a b, u y ≠ 0) ∧ ¬ ∃ w', RecencyDom k a b u w' ∧
      ∀ᵐ y ∂volume.restrict (Ioc a b), recencyOp k w' y = lam k (log (b / a)) n * u y
```

## Several intervals: means

The mean over an interval is the weighted mean of the means over its parts. The mean of `1_{X_A}` over `X_B` is `μ_k(X_A)/μ_k(X_B) < 1`. (Paper 06, Theorem 5.1 (4) and Section 5.3.)

```lean
-- Restriction.lean
noncomputable def mass (k a b : ℝ) : ℝ := ∫ y in a..b, y ^ (k - 2)

theorem assembly {t : ℕ → ℝ} {m : ℕ} (h0 : 0 < t 0) (ht : ∀ i < m, t i < t (i + 1)) {u : ℝ → ℝ}
    (hu : ∀ i < m, IntervalIntegrable (fun y => u y * y ^ (k - 2)) volume (t i) (t (i + 1))) :
    mean k (t 0) (t m) u = ∑ i ∈ Finset.range m,
      mass k (t i) (t (i + 1)) / mass k (t 0) (t m) * mean k (t i) (t (i + 1)) u

theorem assembly_projection {t : ℕ → ℝ} {m : ℕ} (h0 : 0 < t 0) (ht : ∀ i < m, t i < t (i + 1))
    {u q : ℝ → ℝ}
    (hu : ∀ i < m, IntervalIntegrable (fun y => u y * y ^ (k - 2)) volume (t i) (t (i + 1)))
    (hq : ∀ i < m, ∀ y ∈ Ioo (t i) (t (i + 1)), q y = mean k (t i) (t (i + 1)) u) :
    mean k (t 0) (t m) q = mean k (t 0) (t m) u

theorem mean_indicator (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (h1 : a' ≤ a) (h2 : b ≤ b')
    (hlt : a' < a ∨ b < b') :
    mean k a b ((Ioc a b).indicator fun _ => 1) = 1 ∧
      mean k a' b' ((Ioc a b).indicator fun _ => 1) = mass k a b / mass k a' b' ∧
      mass k a b / mass k a' b' < 1
```

## Several intervals: dilations

`(V_c u)(y) = c^{-(k-1)/2} u(y/c)` is unitary, preserves the Neumann conditions and intertwines the operators on `X` and `cX`. (Paper 06, equation (14).)

```lean
-- Restriction.lean
noncomputable def dilate (k c : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ := c ^ (-shift k) * u (y / c)

lemma dilate_inv {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ) : dilate k c (dilate k c⁻¹ u) = u

lemma memLp_dilate {c : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a < b) {u : ℝ → ℝ} :
    MemLp (dilate k c u) 2 (muP k (c * a) (c * b)) ↔ MemLp u 2 (muP k a b)

theorem dilation {c : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a < b) :
    (∀ u w, pip k (c * a) (c * b) (dilate k c u) (dilate k c w) = pip k a b u w) ∧
      (∀ u u', RecencyDom k (c * a) (c * b) (dilate k c u) (fun y => dilate k c u' y / c) ↔
        RecencyDom k a b u u') ∧
      (∀ u u', RecencyDom k a b u u' →
        recencyOp k (fun y => dilate k c u' y / c) =ᵐ[volume.restrict (Ioc (c * a) (c * b))]
          dilate k c (recencyOp k u')) ∧
      ∀ n, lam k (log (c * b / (c * a))) n = lam k (log (b / a)) n
```
