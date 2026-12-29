# Scoped Spectral Memory: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`scoped-spectral-memory`](https://github.com/johnzfitch/scoped-spectral-memory). `README.md` in this
folder says where the two differ.

## Section 2, scopes and signals

A level of the hierarchy has the parameters `(k, λ)` and the log-recency span `L = log(Y/ε)`. Signals are
functions of `t = log y` on `[-L, 0]` with values in `ℝ^d`. `lebI a b` is Lebesgue measure on `(a, b]`.

```lean
-- Level.lean
structure Scope where
  /-- the weight -/
  k : ℝ
  /-- the regularization -/
  lam : ℝ
  /-- the log-recency span `L = log(Y/ε)` -/
  L : ℝ
  k_pos : 0 < k
  lam_pos : 0 < lam
  L_pos : 0 < L

abbrev Profile (s : Scope) : Type := Lp ℝ 2 (lebI (-s.L) 0)

abbrev Signal (d : ℕ) (s : Scope) : Type := Lp (Vec d) 2 (lebI (-s.L) 0)
```

```lean
-- Signals.lean
abbrev Vec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

noncomputable def comp (i : Fin d) : Lp (Vec d) 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).compLpL 2 μ

noncomputable def tensor (v : Vec d) : Lp ℝ 2 μ →L[ℝ] Lp (Vec d) 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).compLpL 2 μ

lemma tensor_ae (v : Vec d) (φ : Lp ℝ 2 μ) : tensor v φ =ᵐ[μ] fun t => φ t • v
```

## Section 2.3(ii), the operator `T_PT`

Convolution by `(2 cosh(u/2))^{-k}` on an interval of length `L` in `t = log y`, with the eigenvalues
`σ_0 > σ_1 > ⋯ > 0` and the orthonormal eigenfunctions `ψ_n`. `Top`, `sigma` and `psi` are the
definitions of the library `EichlerKernel`, which also proves the order of the `σ_n`, that `ψ_n` has
exactly `n` sign changes, and the formula for the symbol. On signals `T_PT` acts by the same integral.

```lean
-- Level.lean
noncomputable def Scope.T : Profile s →L[ℝ] Profile s := Top s.k 0 (-s.L) 0

noncomputable def Scope.σ (n : ℕ) : ℝ := sigma s.k 0 (-s.L) 0 n

noncomputable def Scope.ψ (n : ℕ) : Profile s := psi s.k 0 (-s.L) 0 n
```

```lean
-- Signals.lean
noncomputable def lift (B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Lp (Vec d) 2 μ →L[ℝ] Lp (Vec d) 2 μ :=
  ∑ i, tensor (EuclideanSpace.single i 1) ∘L B ∘L comp i

theorem lift_intOp_ae [SFinite μ] {K : ℝ → ℝ → ℝ} (hK : SqKer μ K) (g : Lp (Vec d) 2 μ) :
    lift (intOp μ K) g =ᵐ[μ] fun t => ∫ s, K t s • g s ∂μ
```

```lean
-- Level.lean
noncomputable def Scope.vT (d : ℕ) : Signal d s →L[ℝ] Signal d s := lift s.T

theorem Scope.vT_ae (g : Signal d s) : s.vT d g =ᵐ[lebI (-s.L) 0] fun t =>
    ∫ r in Set.Ioc (-s.L) 0, (2 * Real.cosh ((t - r) / 2)) ^ (-s.k) • g r
```

## Section 2.3(iii), the reconstruction and the fidelities

`A = T_PT (T_PT + λ)⁻¹` and `F_n = σ_n/(σ_n + λ)`. `filterOp T λ` is `T (T + λ)⁻¹` and `fid σ λ` is `σ/(σ
+ λ)`, both from `EichlerKernel`. The coefficient of a signal `g` on `ψ_n` is `∫ ψ_n(t) g(t) dt ∈ ℝ^d`.
`A` multiplies it by `F_n`, and the norm of `A` is `F_0`.

```lean
-- Level.lean
noncomputable def Scope.A : Profile s →L[ℝ] Profile s := filterOp s.T s.lam

noncomputable def Scope.vA (d : ℕ) : Signal d s →L[ℝ] Signal d s := filterOp (s.vT d) s.lam

theorem Scope.isUnit_vT : IsUnit (s.vT d + s.lam • (1 : Signal d s →L[ℝ] Signal d s))

noncomputable def Scope.F (n : ℕ) : ℝ := fid (s.σ n) s.lam
```

```lean
-- Signals.lean
noncomputable def coef (φ : Lp ℝ 2 μ) (g : Lp (Vec d) 2 μ) : Vec d := ∫ t, φ t • g t ∂μ
```

```lean
-- Level.lean
theorem Scope.coef_vA (n : ℕ) (g : Signal d s) :
    coef (s.ψ n) (s.vA d g) = s.F n • coef (s.ψ n) g

theorem Scope.vA_mode (n : ℕ) (v : Vec d) :
    s.vA d (tensor v (s.ψ n)) = s.F n • tensor v (s.ψ n)

theorem Scope.norm_vA (hd : d ≠ 0) : ‖s.vA d‖ = s.F 0
```

## Section 2.3, last paragraph, `v_0` and `ψ_0`

The ground state `v_0` of `L_k`, constant in `y`, overlaps `ψ_0` but is a different vector. `IsGround`
(from `RecencyOperator`) says that `u` is a ground state of `L_k`, and `liou` is the unitary map
`L²(y^{k-2} dy) → L²(dt)`.

```lean
-- Invariant.lean
theorem Scope.ground_overlap {u : ℝ → ℝ} (hu : IsGround s.k (Real.exp (-s.L)) 1 u)
    (h0 : ∃ y ∈ Set.Icc (Real.exp (-s.L)) 1, u y ≠ 0) :
    ∫ t in Set.Ioc (-s.L) 0, s.ψ 0 t * liou s.k 1 u t ≠ 0

theorem Scope.psi_zero_ne_ground {u : ℝ → ℝ} (hu : IsGround s.k (Real.exp (-s.L)) 1 u) :
    ¬ s.ψ 0 =ᵐ[lebI (-s.L) 0] liou s.k 1 u
```

## Theorem 3.1(a), level independence

`F_0 > F_1 > F_2 > ⋯` holds for every `(k, λ, L)` with `0 < λ < ∞`, and the values depend only on these
three parameters: they are independent of the injected shadow `G`. In Lean `Scope.F` is a function of the parameters. Every
mode of the input `x + J G` is multiplied by the same `F_n`, whatever `x`, `J` and `G` are, and the
numbers do not depend on the place of the interval or on the choice of the eigenfunctions.

```lean
-- Level.lean
noncomputable def Scope.recon {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : P →L[ℝ] Signal d s) (x : Signal d s) (G : P) : Signal d s := s.vA d (x + J G)

theorem Scope.fidelity_order : StrictAnti s.F

theorem Scope.coef_recon {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : P →L[ℝ] Signal d s) (x : Signal d s) (G : P) (n : ℕ) :
    coef (s.ψ n) (s.recon J x G) = s.F n • coef (s.ψ n) (x + J G)

theorem Scope.fidelity_unique {a b : ℝ} (hab : b - a = s.L) {σ' : ℕ → ℝ}
    {ψ' : ℕ → Lp ℝ 2 (lebI a b)} (h : EigenSeq (Top s.k 0 a b) σ' ψ') (n : ℕ) :
    fid (σ' n) s.lam = s.F n
```

## Theorem 3.1(a), the range of `λ`

At `λ = 0` all fidelities are `1`, and for `λ → ∞` they and the reconstruction operator tend to `0`
(Sections 5.3 and 6.4 use `λ = ∞`). The strict order needs `0 < λ < ∞`.

```lean
-- Tradeoff.lean
theorem Scope.fid_lam_zero {σ : ℝ} (h : σ ≠ 0) : fid σ 0 = 1

theorem Scope.not_order_lam_zero (s : Scope) : ¬ StrictAnti fun n => fid (s.σ n) 0

theorem Scope.fid_tendsto_zero {σ : ℝ} : Tendsto (fun lam => fid σ lam) atTop (𝓝 0)

theorem Scope.filter_tendsto_zero (s : Scope) :
    Tendsto (fun lam => filterOp (s.vT d) lam) atTop (𝓝 0)
```

## Theorem 3.1(b), identity protection

With `r ≥ 1` retained modes the truncation error in the coefficient on `ψ_0` is zero, and among all unit
profiles `ψ_0` is reconstructed with the largest fidelity `F_0`. A unit vector `φ` has the fidelity `∑
F_n |⟨φ, ψ_n⟩|²`, and equality holds only for `φ = ±ψ_0` (Appendix A). The last theorem is the version
for signals with values in `ℝ^d`.

```lean
-- Signals.lean
noncomputable def vtrunc (ψ : ℕ → Lp ℝ 2 μ) (r : ℕ) (g : Lp (Vec d) 2 μ) : Lp (Vec d) 2 μ :=
  ∑ n ∈ range r, tensor (coef (ψ n) g) (ψ n)
```

```lean
-- Level.lean
theorem Scope.coef_zero_truncation {r : ℕ} (hr : 1 ≤ r) (g : Signal d s) :
    coef (s.ψ 0) (g - vtrunc s.ψ r g) = 0

noncomputable def Scope.fidelity (φ : Profile s) : ℝ := ∑' n, s.F n * ⟪s.ψ n, φ⟫_ℝ ^ 2

theorem Scope.fidelity_eq (φ : Profile s) : s.fidelity φ = ⟪s.A φ, φ⟫_ℝ

theorem Scope.fidelity_mode (n : ℕ) : s.fidelity (s.ψ n) = s.F n

theorem Scope.identity_best {φ : Profile s} (hφ : ‖φ‖ = 1) :
    s.fidelity φ ≤ s.F 0 ∧ (s.fidelity φ = s.F 0 ↔ φ = s.ψ 0 ∨ φ = -s.ψ 0)

theorem Scope.identity_best_signal {g : Signal d s} (hg : ‖g‖ = 1) :
    ⟪s.vA d g, g⟫_ℝ ≤ s.F 0 ∧
      (⟪s.vA d g, g⟫_ℝ = s.F 0 ↔ ∃ v : Vec d, ‖v‖ = 1 ∧ g = tensor v (s.ψ 0))
```

## Theorem 3.1(c), linearity

`c_n^combined = ∑_j w_j c_n^(j)`, with the normalized Petersson weights `w_j = y_j^{2-k} / ∑_i
y_i^{2-k}`, `y_j = e^{-α(t_now - t_j)}`.

```lean
-- Level.lean
noncomputable def Scope.weight (α : ℝ) (age : ℕ → ℝ) (N j : ℕ) : ℝ :=
  GroundState.weight (fun i => Real.exp (-(α * age i)) ^ (2 - s.k)) N j

noncomputable def Scope.combined (α : ℝ) (age : ℕ → ℝ) (N : ℕ) (g : ℕ → Signal d s) : Signal d s :=
  ∑ j ∈ range N, s.weight α age N j • g j

theorem Scope.weight_spec (α : ℝ) (age : ℕ → ℝ) {N : ℕ} (hN : N ≠ 0) :
    (∀ j, 0 < s.weight α age N j) ∧ ∑ j ∈ range N, s.weight α age N j = 1

theorem Scope.coef_combined (α : ℝ) (age : ℕ → ℝ) (N : ℕ) (g : ℕ → Signal d s) (n : ℕ) :
    coef (s.ψ n) (s.combined α age N g) =
      ∑ j ∈ range N, s.weight α age N j • coef (s.ψ n) (g j)
```

## Theorem 3.1(d), recursive application

The theorem applies at every level independently. A hierarchy preserves the fidelity ordering at all
levels simultaneously.

```lean
-- Influence.lean
noncomputable def shadow (s : ℕ → Scope) (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)))
    (x : ∀ i, Signal d (s i)) : ∀ i, Signal d (s i)
  | 0 => (s 0).vA d (x 0)
  | i + 1 => (s (i + 1)).recon (J i) (x (i + 1)) (shadow s J x i)

noncomputable def injected {s : ℕ → Scope}
    (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1))) (G : ∀ i, Signal d (s i)) :
    ∀ i, Signal d (s i)
  | 0 => 0
  | i + 1 => J i (G i)

theorem every_level (s : ℕ → Scope) (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)))
    (α : ℕ → ℝ) (age : ℕ → ℕ → ℝ) (N : ℕ → ℕ) (g : ∀ i, ℕ → Signal d (s i))
    {G : ∀ i, Signal d (s i)}
    (hG : G = shadow s J fun i => (s i).combined (α i) (age i) (N i) (g i)) (i : ℕ) :
    StrictAnti (s i).F ∧
      (∀ n, coef ((s i).ψ n) (G i) = (s i).F n •
        (∑ j ∈ range (N i), (s i).weight (α i) (age i) (N i) j • coef ((s i).ψ n) (g i j) +
          coef ((s i).ψ n) (injected J G i))) ∧
      (∀ r, 1 ≤ r → coef ((s i).ψ 0) (vtrunc (s i).ψ r (G i)) = coef ((s i).ψ 0) (G i)) ∧
      ∀ φ : Profile (s i), ‖φ‖ = 1 → φ ≠ (s i).ψ 0 → φ ≠ -(s i).ψ 0 →
        (s i).fidelity φ < (s i).fidelity ((s i).ψ 0)
```

## Theorem 3.1(e), bounded influence at one level

The signal is `x + J G` with `J` linear of norm at most `κ`. If `G` changes by `δ`, the reconstruction
changes by at most `κ F_0 ‖δ‖`, and this is attained when `J δ` is a multiple of `ψ_0` of norm `κ ‖δ‖`.

```lean
-- Influence.lean
theorem Scope.bounded_influence (J : P →L[ℝ] Signal d s) {κ : ℝ} (hJ : ‖J‖ ≤ κ) (x : Signal d s)
    (G δ : P) : ‖s.recon J x (G + δ) - s.recon J x G‖ ≤ κ * s.F 0 * ‖δ‖

theorem Scope.influence_attained (J : P →L[ℝ] Signal d s) {κ : ℝ} (x : Signal d s) (G δ : P)
    {v : Vec d} (hv : J δ = tensor v (s.ψ 0)) (hn : ‖J δ‖ = κ * ‖δ‖) :
    ‖s.recon J x (G + δ) - s.recon J x G‖ = κ * s.F 0 * ‖δ‖

theorem Scope.exists_influence_attained {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (hd : d ≠ 0) {κ : ℝ} (hκ : 0 ≤ κ) {δ : P} (hδ : δ ≠ 0) :
    ∃ J : P →L[ℝ] Signal d s, ‖J‖ = κ ∧ ∀ (x : Signal d s) (G : P),
      ‖s.recon J x (G + δ) - s.recon J x G‖ = κ * s.F 0 * ‖δ‖
```

## Theorem 3.1(e), several levels

Passed on through the levels `ℓ, …, m`, the change is at most `∏_{i=ℓ}^m κ_i F_0^(i) ‖δ‖`. In Lean `ℓ = a
+ 1`, and `G a` is the shadow injected into level `ℓ`. The bound also holds for shadows that keep only
some modes, and the factor cannot be improved.

```lean
-- Influence.lean
def IsRun (s : ℕ → Scope) (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)))
    (x : ∀ i, Signal d (s i)) (a m : ℕ) (G : ∀ i, Signal d (s i)) : Prop :=
  ∀ i, a ≤ i → i < m → G (i + 1) = (s (i + 1)).recon (J i) (x (i + 1)) (G i)

theorem chain_influence (hJ : ∀ i, a ≤ i → i < m → ‖J i‖ ≤ κ (i + 1)) (ham : a ≤ m)
    (hG : IsRun s J x a m G) (hG' : IsRun s J x a m G') {δ : Signal d (s a)}
    (hδ : G' a = G a + δ) :
    ‖G' m - G m‖ ≤ (∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0) * ‖δ‖

def IsTruncRun (s : ℕ → Scope) (r : ℕ → ℕ) (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)))
    (x : ∀ i, Signal d (s i)) (a m : ℕ) (G : ∀ i, Signal d (s i)) : Prop :=
  ∀ i, a ≤ i → i < m → G (i + 1) =
    vtrunc (s (i + 1)).ψ (r (i + 1)) ((s (i + 1)).recon (J i) (x (i + 1)) (G i))

theorem chain_influence_trunc {r : ℕ → ℕ} (hJ : ∀ i, a ≤ i → i < m → ‖J i‖ ≤ κ (i + 1))
    (ham : a ≤ m) (hG : IsTruncRun s r J x a m G) (hG' : IsTruncRun s r J x a m G')
    {δ : Signal d (s a)} (hδ : G' a = G a + δ) :
    ‖G' m - G m‖ ≤ (∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0) * ‖δ‖

theorem chain_attained {v : Vec d} (hκ : ∀ i, 0 ≤ κ i)
    (hJ : ∀ i, a ≤ i → i < m → J i (tensor v ((s i).ψ 0)) = κ (i + 1) • tensor v ((s (i + 1)).ψ 0))
    (ham : a ≤ m) (hG : IsRun s J x a m G) (hG' : IsRun s J x a m G')
    (hδ : G' a = G a + tensor v ((s a).ψ 0)) :
    ‖G' m - G m‖ =
      (∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0) * ‖(tensor v ((s a).ψ 0) : Signal d (s a))‖

theorem exists_chain_attained (hd : d ≠ 0) (s : ℕ → Scope) (hκ : ∀ i, 0 ≤ κ i) (a : ℕ) :
    ∃ J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)), (∀ i, ‖J i‖ ≤ κ (i + 1)) ∧
      ∃ δ : Signal d (s a), δ ≠ 0 ∧ ∀ (x G G' : ∀ i, Signal d (s i)) (m : ℕ), a ≤ m →
        IsRun s J x a m G → IsRun s J x a m G' → G' a = G a + δ →
          ‖G' m - G m‖ = (∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0) * ‖δ‖
```

## Theorem 3.1(e), the bound for `F_0`

`F_0 < σ̂(0)/(σ̂(0) + λ) < 1` whatever the span, with `σ̂(0) = Γ(k/2)²/Γ(k)`.

```lean
-- Influence.lean
theorem Scope.F_zero_lt : s.F 0 < fid (Real.Gamma (s.k / 2) ^ 2 / Real.Gamma s.k) s.lam ∧
    fid (Real.Gamma (s.k / 2) ^ 2 / Real.Gamma s.k) s.lam < 1

theorem prod_factor_le (hκ : ∀ i ∈ Icc (a + 1) m, 0 ≤ κ i) :
    ∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0 ≤ ∏ i ∈ Icc (a + 1) m,
      κ i * fid (Real.Gamma ((s i).k / 2) ^ 2 / Real.Gamma (s i).k) (s i).lam
```

## Text after Theorem 3.1, geometric decay

With injections that do not amplify, `κ_i ≤ 1`, the effect of a change far up the hierarchy decays
geometrically on the way down. For the paper's weights `k_i > 1` the factor for each level is at most
`π/(π + λ₀)` with a lower bound `λ₀` of the `λ_i`.

```lean
-- Influence.lean
theorem geometric_decay {k₀ lam₀ : ℝ} (hk₀ : 0 < k₀) (hl₀ : 0 < lam₀)
    (hk : ∀ i ∈ Icc (a + 1) m, k₀ ≤ (s i).k) (hl : ∀ i ∈ Icc (a + 1) m, lam₀ ≤ (s i).lam)
    (hJ : ∀ i, a ≤ i → i < m → ‖J i‖ ≤ 1) (ham : a ≤ m)
    (hG : IsRun s J x a m G) (hG' : IsRun s J x a m G') {δ : Signal d (s a)}
    (hδ : G' a = G a + δ) :
    ‖G' m - G m‖ ≤ fid (Real.Gamma (k₀ / 2) ^ 2 / Real.Gamma k₀) lam₀ ^ (m - a) * ‖δ‖ ∧
      fid (Real.Gamma (k₀ / 2) ^ 2 / Real.Gamma k₀) lam₀ < 1

theorem geometric_decay_of_one_lt {lam₀ : ℝ} (hl₀ : 0 < lam₀)
    (hk : ∀ i ∈ Icc (a + 1) m, 1 < (s i).k) (hl : ∀ i ∈ Icc (a + 1) m, lam₀ ≤ (s i).lam)
    (hJ : ∀ i, a ≤ i → i < m → ‖J i‖ ≤ 1) (ham : a ≤ m)
    (hG : IsRun s J x a m G) (hG' : IsRun s J x a m G') {δ : Signal d (s a)}
    (hδ : G' a = G a + δ) :
    ‖G' m - G m‖ ≤ (Real.pi / (Real.pi + lam₀)) ^ (m - a) * ‖δ‖
```

## Section 3.1, levels do not interfere

Corrupting the project-level shadow does not change the user-level shadow that was injected above it.

```lean
-- Influence.lean
theorem shadow_congr (s : ℕ → Scope) (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)))
    {x x' : ∀ i, Signal d (s i)} {i : ℕ} (h : ∀ j ≤ i, x j = x' j) :
    shadow s J x i = shadow s J x' i
```

## Sections 3.1 and 6.1, the level of the combined form

Two projects of levels `N_A` and `N_B` that do not share each other's shadows have a combined form that is
guaranteed to be modular only of level `lcm(N_A, N_B)`. The actual level can be lower. In Lean, for "guaranteed only":
for all levels `A, B ≥ 1` there are modular forms of weight `12` whose combined form is invariant under `Γ₀(N)`
exactly if `lcm(A, B) ∣ N`. `deltaForm A` is the form `A^11 Δ(Aτ)`, with the discriminant `Δ`.

```lean
-- CombinedLevel.lean
theorem Gamma0_le_iff {M N : ℕ} : Gamma0 M ≤ Gamma0 N ↔ N ∣ M

theorem Gamma0_lcm (A B : ℕ) : Gamma0 (Nat.lcm A B) = Gamma0 A ⊓ Gamma0 B

theorem combined_invariant {V : Type*} [AddCommGroup V] (S : SL(2, ℤ) → V →+ V) {A B : ℕ} {f g : V}
    (hf : ∀ γ ∈ Gamma0 A, S γ f = f) (hg : ∀ γ ∈ Gamma0 B, S γ g = g) :
    ∀ γ ∈ Gamma0 (Nat.lcm A B), S γ (f + g) = f + g

theorem lcm_dvd_of_guaranteed {A B N : ℕ}
    (h : ∀ (S : SL(2, ℤ) → (SL(2, ℤ) → ℤ) →+ (SL(2, ℤ) → ℤ)), (∀ f, S 1 f = f) →
      (∀ γ γ' f, S (γ * γ') f = S γ' (S γ f)) → ∀ f g : SL(2, ℤ) → ℤ,
      (∀ γ ∈ Gamma0 A, S γ f = f) → (∀ γ ∈ Gamma0 B, S γ g = g) →
      ∀ γ ∈ Gamma0 N, S γ (f + g) = f + g) : Nat.lcm A B ∣ N

def raiseLevel {M N : ℕ} (h : N ∣ M) {k : ℤ} (f : ModularForm (Gamma0 N) k) :
    ModularForm (Gamma0 M) k where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (mapGL_Gamma0_le h hγ)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono (mapGL_Gamma0_le h))

def combinedForm {A B : ℕ} {k : ℤ} (f : ModularForm (Gamma0 A) k) (g : ModularForm (Gamma0 B) k) :
    ModularForm (Gamma0 (Nat.lcm A B)) k :=
  raiseLevel (Nat.dvd_lcm_left A B) f + raiseLevel (Nat.dvd_lcm_right A B) g

theorem combinedForm_apply {A B : ℕ} {k : ℤ} (f : ModularForm (Gamma0 A) k)
    (g : ModularForm (Gamma0 B) k) (τ : ℍ) : combinedForm f g τ = f τ + g τ

theorem combinedForm_neg {A : ℕ} {k : ℤ} (f : ModularForm (Gamma0 A) k) :
    combinedForm f (-f) = 0
```

```lean
-- LevelExact.lean
theorem deltaForm_apply {A : ℕ} (hA : A ≠ 0) {τ z : ℍ} (h : (z : ℂ) = A * τ) :
    deltaForm A hA τ = A ^ 11 * Δ z

theorem dvd_of_deltaForm {A N : ℕ} (hA : A ≠ 0)
    (h : ∀ γ ∈ Gamma0 N, (deltaForm A hA : ℍ → ℂ) ∣[(12 : ℤ)] γ = deltaForm A hA) : A ∣ N

theorem exists_exact_level {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ (f : ModularForm (Gamma0 A) 12) (g : ModularForm (Gamma0 B) 12), ∀ N : ℕ,
      (∀ γ ∈ Gamma0 N, (combinedForm f g : ℍ → ℂ) ∣[(12 : ℤ)] γ = combinedForm f g) ↔
        Nat.lcm A B ∣ N
```

## Section 7.2, two projects under one user

With the same user shadow, the coefficients of the two projects agree up to the contribution of each
project's own sessions.

```lean
-- Level.lean
theorem Scope.coef_recon_sub {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : P →L[ℝ] Signal d s) (x x' : Signal d s) (G : P) (n : ℕ) :
    coef (s.ψ n) (s.recon J x G) - coef (s.ψ n) (s.recon J x' G) =
      s.F n • (coef (s.ψ n) x - coef (s.ψ n) x')
```

## Proposition 5.1(a), stability

The scope holds `N` units equally spaced in time by `Δt`, with `ρ = e^{-α(2-k)Δt}`. Changing unit `j` by
`e` changes the reconstruction by at most `w_j F_0 ‖e‖`. For the newest unit `w_j = (1 + ρ + ⋯ +
ρ^{N-1})⁻¹`, which is `1/N` at `k = 2`, and the factor `w_j F_0` is strictly decreasing in `k` and in
`λ`. The unit `0` is the newest one.

```lean
-- Tradeoff.lean
def Scope.spaced (Δt : ℝ) (j : ℕ) : ℝ := j * Δt

theorem Scope.weight_spaced (α Δt : ℝ) (N j : ℕ) : s.weight α (spaced Δt) N j =
    Real.exp (-(α * (2 - s.k) * Δt)) ^ j /
      ∑ i ∈ range N, Real.exp (-(α * (2 - s.k) * Δt)) ^ i

theorem Scope.newest_weight (α Δt : ℝ) (N : ℕ) : s.weight α (spaced Δt) N 0 =
    (∑ i ∈ range N, Real.exp (-(α * (2 - s.k) * Δt)) ^ i)⁻¹

theorem Scope.weight_two (hk : s.k = 2) (α Δt : ℝ) (N j : ℕ) :
    s.weight α (spaced Δt) N j = 1 / N

theorem Scope.unit_change_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : P →L[ℝ] Signal d s) (G : P) (α : ℝ) (age : ℕ → ℝ) {j : ℕ} (hj : j < N)
    (g : ℕ → Signal d s) (e : Signal d s) :
    ‖s.recon J (s.combined α age N (Function.update g j (g j + e))) G -
      s.recon J (s.combined α age N g) G‖ ≤ s.weight α age N j * s.F 0 * ‖e‖

theorem Scope.unit_change_attained {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : P →L[ℝ] Signal d s) (G : P) (α : ℝ) (age : ℕ → ℝ) {j : ℕ} (hj : j < N)
    (g : ℕ → Signal d s) (v : Vec d) :
    ‖s.recon J (s.combined α age N (Function.update g j (g j + tensor v (s.ψ 0)))) G -
      s.recon J (s.combined α age N g) G‖ =
        s.weight α age N j * s.F 0 * ‖(tensor v (s.ψ 0) : Signal d s)‖

theorem Scope.newest_weight_strictAnti (hα : 0 < α) (hΔ : 0 < Δt) (hN : 2 ≤ N) (h : s.k < s'.k) :
    s'.weight α (spaced Δt) N 0 < s.weight α (spaced Δt) N 0

theorem Scope.newest_factor_strictAnti (hα : 0 ≤ α * Δt) (hN : N ≠ 0) (hL : s.L = s'.L)
    (hk : s.k ≤ s'.k) (hl : s.lam ≤ s'.lam) (hne : s.k < s'.k ∨ s.lam < s'.lam) :
    s'.weight α (spaced Δt) N 0 * s'.F 0 < s.weight α (spaced Δt) N 0 * s.F 0
```

## Proposition 5.1(a), the oldest unit

For the oldest unit the weight increases with `k`, and the factor `w_j F_0` can increase, so the
monotonicity in (a) is a statement about the newest unit.

```lean
-- Tradeoff.lean
theorem Scope.oldest_weight_strictMono (hα : 0 < α) (hΔ : 0 < Δt) (hN : 2 ≤ N) (h : s.k < s'.k) :
    s.weight α (spaced Δt) N (N - 1) < s'.weight α (spaced Δt) N (N - 1)

theorem Scope.oldest_factor_increases (hN : 2 ≤ N) (hk : s.k < 2) (hk' : s'.k = 2) :
    ∃ Δt : ℝ, 0 < Δt ∧ s.weight 1 (spaced Δt) N (N - 1) * s.F 0 <
      s'.weight 1 (spaced Δt) N (N - 1) * s'.F 0
```

## Proposition 5.1(a) and Theorem 3.1(e) together

A change in one unit of level `a`, followed down to level `m`.

```lean
-- Tradeoff.lean
theorem Scope.unit_change_chain {s : ℕ → Scope} {J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1))}
    {x : ∀ i, Signal d (s i)} {κ : ℕ → ℝ} {a m : ℕ} (ham : a ≤ m)
    (hJ : ∀ i, a ≤ i → i < m → ‖J i‖ ≤ κ (i + 1)) (α : ℝ) (age : ℕ → ℝ) {j : ℕ} (hj : j < N)
    (g : ℕ → Signal d (s a)) (e : Signal d (s a)) :
    ‖shadow s J (Function.update x a
        ((s a).combined α age N (Function.update g j (g j + e)))) m -
      shadow s J (Function.update x a ((s a).combined α age N g)) m‖ ≤
      (∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0) *
        ((s a).weight α age N j * (s a).F 0 * ‖e‖)
```

## Proposition 5.1(b), cost

`F_0` is strictly decreasing in `k` and in `λ`, so the relative bias `1 - F_0` of the identity
coefficient increases with both.

```lean
-- Tradeoff.lean
theorem Scope.F_zero_strictAnti (hL : s.L = s'.L) (hk : s.k ≤ s'.k) (hl : s.lam ≤ s'.lam)
    (hne : s.k < s'.k ∨ s.lam < s'.lam) : s'.F 0 < s.F 0 ∧ 1 - s.F 0 < 1 - s'.F 0

theorem Scope.identity_bias (g : Signal d s) :
    coef (s.ψ 0) g - coef (s.ψ 0) (s.vA d g) = (1 - s.F 0) • coef (s.ψ 0) g
```

## Proposition 5.1(c), optimum

The true coefficients on the `ψ_n` have mean zero and variance `τ² σ_n`, and they are observed with
uncorrelated errors of mean zero and variance `ν²`. Then `λ* = ν²/τ²` minimizes the mean-square error of
every mode at once, among all choices of a multiplier for each mode.

```lean
-- Wiener.lean
theorem Scope.optimal_lam [IsProbabilityMeasure P] {τ ν : ℝ} (hτ : 0 < τ)
    (hlam : s.lam = ν ^ 2 / τ ^ 2) {c e : ℕ → Ω → ℝ} (hc : ∀ n, MemLp (c n) 2 P)
    (he : ∀ n, MemLp (e n) 2 P) (hc0 : ∀ n, ∫ ω, c n ω ∂P = 0) (he0 : ∀ n, ∫ ω, e n ω ∂P = 0)
    (hcv : ∀ n, ProbabilityTheory.variance (c n) P = τ ^ 2 * s.σ n)
    (hev : ∀ n, ProbabilityTheory.variance (e n) P = ν ^ 2)
    (hce : ∀ n, ProbabilityTheory.covariance (c n) (e n) P = 0) (f : ℕ → ℝ) (n : ℕ) :
    ∫ ω, (s.F n * (c n ω + e n ω) - c n ω) ^ 2 ∂P ≤
        ∫ ω, (f n * (c n ω + e n ω) - c n ω) ^ 2 ∂P ∧
      (f n ≠ s.F n → ∫ ω, (s.F n * (c n ω + e n ω) - c n ω) ^ 2 ∂P <
        ∫ ω, (f n * (c n ω + e n ω) - c n ω) ^ 2 ∂P)

theorem mse_eq {c e : Ω → E} (hc : MemLp c 2 P) (he : MemLp e 2 P)
    (hce : ∫ ω, inner ℝ (c ω) (e ω) ∂P = 0) (f : ℝ) :
    ∫ ω, ‖f • (c ω + e ω) - c ω‖ ^ 2 ∂P =
      (1 - f) ^ 2 * ∫ ω, ‖c ω‖ ^ 2 ∂P + f ^ 2 * ∫ ω, ‖e ω‖ ^ 2 ∂P

theorem mse_le {c e : Ω → E} {σ τ ν : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hc : MemLp c 2 P)
    (he : MemLp e 2 P) (hcv : ∫ ω, ‖c ω‖ ^ 2 ∂P = τ ^ 2 * σ) (hev : ∫ ω, ‖e ω‖ ^ 2 ∂P = ν ^ 2)
    (hce : ∫ ω, inner ℝ (c ω) (e ω) ∂P = 0) (f : ℝ) :
    ∫ ω, ‖fid σ (ν ^ 2 / τ ^ 2) • (c ω + e ω) - c ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖f • (c ω + e ω) - c ω‖ ^ 2 ∂P ∧
      (∫ ω, ‖f • (c ω + e ω) - c ω‖ ^ 2 ∂P =
        ∫ ω, ‖fid σ (ν ^ 2 / τ ^ 2) • (c ω + e ω) - c ω‖ ^ 2 ∂P ↔
          f = fid σ (ν ^ 2 / τ ^ 2))
```

## The formula after Proposition 5.1

For a scope whose units have the noise variance `s²` per mode, `ν² = s²/N_eff` and `λ* = s²/(τ² N_eff)`.
Raising `k` raises `N_eff` and by itself calls for a smaller `λ`. `IsNoise` (from `GroundState`) says
that the noise of the units has mean zero and variance `s²` and is uncorrelated from one unit to another.

```lean
-- Wiener.lean
noncomputable def Scope.neff (α : ℝ) (age : ℕ → ℝ) (N : ℕ) : ℝ :=
  1 / ∑ j ∈ range N, s.weight α age N j ^ 2

theorem Scope.optimal_lam_units {d : ℕ} {τ sd α : ℝ} {age : ℕ → ℝ} {N : ℕ} (hN : N ≠ 0) (hτ : 0 < τ)
    (hlam : s.lam = sd ^ 2 / (τ ^ 2 * s.neff α age N)) {c : ℕ → Ω → Vec d}
    {η : ℕ → ℕ → Ω → Vec d} (hc : ∀ n, MemLp (c n) 2 P)
    (hη : ∀ n, GroundState.IsNoise P (η n) sd)
    (hcv : ∀ n, ∫ ω, ‖c n ω‖ ^ 2 ∂P = τ ^ 2 * s.σ n)
    (hce : ∀ n j, ∫ ω, inner ℝ (c n ω) (η n j ω) ∂P = 0) (f : ℕ → ℝ) (n : ℕ) :
    ∫ ω, ‖s.F n • ∑ j ∈ range N, s.weight α age N j • (c n ω + η n (N - 1 - j) ω) - c n ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖f n • ∑ j ∈ range N, s.weight α age N j • (c n ω + η n (N - 1 - j) ω) -
          c n ω‖ ^ 2 ∂P ∧
      (∫ ω, ‖f n • ∑ j ∈ range N, s.weight α age N j • (c n ω + η n (N - 1 - j) ω) -
          c n ω‖ ^ 2 ∂P =
        ∫ ω, ‖s.F n • ∑ j ∈ range N, s.weight α age N j • (c n ω + η n (N - 1 - j) ω) -
          c n ω‖ ^ 2 ∂P ↔ f n = s.F n)

theorem neff_pow_strictMono {ρ ρ' : ℝ} (h0 : 0 < ρ) (h : ρ < ρ') (h1 : ρ' ≤ 1) {N : ℕ}
    (hN : 2 ≤ N) :
    GroundState.neff (fun j => ρ ^ j) N < GroundState.neff (fun j => ρ' ^ j) N

theorem Scope.neff_strictMono {α Δt τ sd : ℝ} {N : ℕ} (hα : 0 < α) (hΔ : 0 < Δt) (hN : 2 ≤ N)
    (h : s.k < s'.k) (h2 : s'.k ≤ 2) (hτ : 0 < τ) (hsd : 0 < sd) :
    s.neff α (spaced Δt) N < s'.neff α (spaced Δt) N ∧
      sd ^ 2 / (τ ^ 2 * s'.neff α (spaced Δt) N) < sd ^ 2 / (τ ^ 2 * s.neff α (spaced Δt) N)
```

## Section 5.2, the weight that a scope needs

A scope that needs at least `M` effective units needs `k ≥ 2 - (α Δt)⁻¹ log((M+1)/(M-1))`. The Lean
statement is for any finite number of units, and the inequality is strict.

```lean
-- Wiener.lean
theorem Scope.lt_k_of_le_neff (s : Scope) {α Δt M : ℝ} {N : ℕ} (hα : 0 < α) (hΔ : 0 < Δt)
    (hM : 1 < M) (h : M ≤ s.neff α (spaced Δt) N) :
    2 - 1 / (α * Δt) * Real.log ((M + 1) / (M - 1)) < s.k
```

## Sections 5.1 and 5.4, what `λ` does

Mode 0 is the only one that reaches half fidelity exactly for `σ_1 < λ ≤ σ_0`. For `λ > σ_0` no mode does,
and for `λ ≥ σ̂(0)` this is so at every span. `F_0/F_1` increases with `λ` from `1` and stays below its
limit `σ_0/σ_1`, which is close to `1` for a long span. For a small `λ` many modes survive and `F_0/F_1`
is close to `1`. At a short span the ratio is large.

```lean
-- Compression.lean
theorem fid_div_tendsto {σ σ' : ℝ} (h' : 0 < σ') (h : 0 < σ) :
    Tendsto (fun l => fid σ l / fid σ' l) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun l => fid σ l / fid σ' l) atTop (𝓝 (σ / σ'))

theorem Scope.ratio_bounds {m n : ℕ} (h : m < n) :
    1 < s.F m / s.F n ∧ s.F m / s.F n < s.σ m / s.σ n

theorem Scope.ratio_strictMono {s s' : Scope} (hk : s.k = s'.k) (hL : s.L = s'.L)
    (hl : s.lam < s'.lam) {m n : ℕ} (h : m < n) : s.F m / s.F n < s'.F m / s'.F n

theorem ratio_lt_of_long {k C : ℝ} (hk : 0 < k) (hC : 1 < C) :
    ∃ L₀ : ℝ, ∀ s : Scope, s.k = k → L₀ ≤ s.L → s.F 0 / s.F 1 < C

theorem ratio_gt_of_short {k lam₀ : ℝ} (hk : 0 < k) (hl₀ : 0 < lam₀) (C : ℝ) :
    ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ s : Scope, s.k = k → lam₀ ≤ s.lam → s.L ≤ L₁ → C < s.F 0 / s.F 1

theorem Scope.resolved_iff (n : ℕ) : 1 / 2 ≤ s.F n ↔ s.lam ≤ s.σ n

theorem Scope.only_identity_iff :
    (1 / 2 ≤ s.F 0 ∧ ∀ n, n ≠ 0 → s.F n < 1 / 2) ↔ s.σ 1 < s.lam ∧ s.lam ≤ s.σ 0

theorem Scope.none_resolved (h : Real.Gamma (s.k / 2) ^ 2 / Real.Gamma s.k ≤ s.lam) (n : ℕ) :
    s.F n < 1 / 2
```

## Section 5.4, the last resolved mode

If `r` modes are resolved, then `σ_r < λ ≤ σ_{r-1}`, and the fidelity of the last one lies between `1/2` and `σ_{r-1}/(σ_{r-1}+σ_r)`. At the session level (`k = 1.5`, `λ = 0.01`, `L = log 100`) four modes are resolved, with the fidelities `0.99`, `0.97`, `0.91` and `0.70`, and the upper end is `0.82`. In [`KernelCertificates`](../KernelCertificates/CORRESPONDENCE.md): `last_resolved_fid`, `session_level`, `lambda_table_F3_F4`, `last_resolved_bound_log_hundred`.

## Section 5.3, `σ_1` as a function of `k`

The kernel is smaller at larger `k`, which lowers `σ_0` (Proposition 5.1(b)). The paper says of `σ_1` only
that its computed value falls at the spans used there. At short spans it can increase with `k`.

```lean
-- SecondMode.lean
theorem sigma_one_lt_of_weight_symm {k k' R : ℝ} (hk : 0 < k) (h : k < k') (hR : 0 < R)
    (hRk : 2 * Real.cosh R ≤ Real.exp (1 / k')) :
    sigma k 0 (-R) R 1 < sigma k' 0 (-R) R 1

theorem Scope.second_mode_increases {s s' : Scope} (hk : s.k < s'.k) (hL : s.L = s'.L)
    (hl : s.lam = s'.lam) (h : 2 * Real.cosh (s.L / 2) ≤ Real.exp (1 / s'.k)) :
    s.σ 1 < s'.σ 1 ∧ s.F 1 < s'.F 1

theorem Scope.exists_second_mode_increases {k k' lam : ℝ} (hk : 0 < k) (h : k < k')
    (hk' : k' < 1 / Real.log 2) (hl : 0 < lam) :
    ∃ s s' : Scope, s.k = k ∧ s'.k = k' ∧ s.L = s'.L ∧ s.lam = lam ∧ s'.lam = lam ∧
      s.σ 1 < s'.σ 1 ∧ s.F 1 < s'.F 1
```

## Section 5.5, the allocation of a token budget

First the resolved modes are kept. Then each token goes to the level whose next mode is closest to the threshold `1/2`.
For a budget that covers the resolved modes, and with the same cost for every mode, this makes the sum of the retained
fidelities largest. `none` stands for a level with `λ = ∞`. The Lean statement adds that every optimal choice comes
from the rule.

```lean
-- Allocation.lean
noncomputable def levelF : Option Scope → ℕ → ℝ
  | none, _ => 0
  | some s, n => s.F n

noncomputable def resolved (l : Option Scope) : ℕ := {n | 1 / 2 ≤ levelF l n}.ncard

def modes (m : ι → ℕ) : Finset (Σ _ : ι, ℕ) := univ.sigma fun i => range (m i)

noncomputable def retained (F : ι → ℕ → ℝ) (S : Finset (Σ _ : ι, ℕ)) : ℝ := ∑ p ∈ S, F p.1 p.2

def IsOptimal (F : ι → ℕ → ℝ) (B : ℕ) (S : Finset (Σ _ : ι, ℕ)) : Prop :=
  #S ≤ B ∧ ∀ S', #S' ≤ B → retained F S' ≤ retained F S

inductive Rule (F : ι → ℕ → ℝ) (r : ι → ℕ) : (ι → ℕ) → Prop
  | start : Rule F r r
  | next {m : ι → ℕ} (i : ι) (h : Rule F r m)
      (hi : ∀ j, |F i (m i) - 1 / 2| ≤ |F j (m j) - 1 / 2|) :
      Rule F r (Function.update m i (m i + 1))

def AllocationRule (l : ι → Option Scope) : (ι → ℕ) → Prop :=
  Rule (fun i => levelF (l i)) fun i => resolved (l i)

theorem half_le_levelF_iff (l : Option Scope) (n : ℕ) : 1 / 2 ≤ levelF l n ↔ n < resolved l

theorem closest_iff {F F' : ℝ} (h : F < 1 / 2) (h' : F' < 1 / 2) :
    |F - 1 / 2| ≤ |F' - 1 / 2| ↔ F' ≤ F

theorem optimal_iff_rule (l : ι → Option Scope) (hl : ∃ i, l i ≠ none) {B : ℕ}
    (hB : ∑ i, resolved (l i) ≤ B) (S : Finset (Σ _ : ι, ℕ)) :
    IsOptimal (fun i => levelF (l i)) B S ↔
      ∃ m, AllocationRule l m ∧ ∑ i, m i = B ∧ S = modes m

theorem exists_optimal [Nonempty ι] (l : ι → Option Scope) {B : ℕ}
    (hB : ∑ i, resolved (l i) ≤ B) :
    ∃ m, AllocationRule l m ∧ ∑ i, m i = B ∧
      IsOptimal (fun i => levelF (l i)) B (modes m)

theorem no_tokens (l : ι → Option Scope) (hl : ∃ i, l i ≠ none) {m : ι → ℕ}
    (hm : AllocationRule l m) {i : ι} (hi : l i = none) : m i = 0
```

## Section 5.5, the example

The model level gets no tokens. The user and role levels keep two modes each, the project level three and the session
level four. The next tokens go to the role level, then to the session level and the user level. The levels in
`exampleLevels` are in the order model, user, role, project, session.

```lean
-- AllocationExample.lean
noncomputable def userScope : Scope where
  k := 19 / 10
  lam := 0.5
  L := Real.log 1000
  k_pos := by norm_num
  lam_pos := by norm_num
  L_pos := Real.log_pos (by norm_num)

noncomputable def roleScope : Scope where
  k := 7 / 4
  lam := 0.3
  L := Real.log 1000
  k_pos := by norm_num
  lam_pos := by norm_num
  L_pos := Real.log_pos (by norm_num)

noncomputable def projectScope : Scope where
  k := 3 / 2
  lam := 0.1
  L := Real.log 100
  k_pos := by norm_num
  lam_pos := by norm_num
  L_pos := Real.log_pos (by norm_num)

noncomputable def sessionScope : Scope where
  k := 3 / 2
  lam := 0.01
  L := Real.log 100
  k_pos := by norm_num
  lam_pos := by norm_num
  L_pos := Real.log_pos (by norm_num)

noncomputable def exampleLevels : Fin 5 → Option Scope :=
  ![none, some userScope, some roleScope, some projectScope, some sessionScope]

theorem example_resolved : (fun i => resolved (exampleLevels i)) = ![0, 2, 2, 3, 4]

theorem example_rule (m : Fin 5 → ℕ) :
    (AllocationRule exampleLevels m ∧ ∑ i, m i = 11 ↔ m = ![0, 2, 2, 3, 4]) ∧
    (AllocationRule exampleLevels m ∧ ∑ i, m i = 12 ↔ m = ![0, 2, 3, 3, 4]) ∧
    (AllocationRule exampleLevels m ∧ ∑ i, m i = 13 ↔ m = ![0, 2, 3, 3, 5]) ∧
    (AllocationRule exampleLevels m ∧ ∑ i, m i = 14 ↔ m = ![0, 3, 3, 3, 5])

theorem example_optimal (S : Finset (Σ _ : Fin 5, ℕ)) :
    (IsOptimal (fun i => levelF (exampleLevels i)) 11 S ↔ S = modes ![0, 2, 2, 3, 4]) ∧
    (IsOptimal (fun i => levelF (exampleLevels i)) 12 S ↔ S = modes ![0, 2, 3, 3, 4]) ∧
    (IsOptimal (fun i => levelF (exampleLevels i)) 13 S ↔ S = modes ![0, 2, 3, 3, 5]) ∧
    (IsOptimal (fun i => levelF (exampleLevels i)) 14 S ↔ S = modes ![0, 3, 3, 3, 5])
```

## Section 5.5, the derivative of the fidelity

Not in the paper. The derivative of `F = σ/(σ + λ)` with respect to `-log λ` is `F (1 - F)`. It is largest, `1/4`, for
`σ = λ`, and falls strictly as `|log (σ/λ)|` grows. So the mode closest to the threshold is the one with the largest
derivative.

```lean
-- Allocation.lean
theorem hasDerivAt_fid {σ l : ℝ} (hσ : 0 < σ) (hl : 0 < l) :
    HasDerivAt (fun x => fid σ (Real.exp (-x))) (fid σ l * (1 - fid σ l)) (-Real.log l)

theorem fid_mul_le {σ l : ℝ} (hσ : 0 < σ) (hl : 0 < l) :
    fid σ l * (1 - fid σ l) ≤ 1 / 4 ∧ (fid σ l * (1 - fid σ l) = 1 / 4 ↔ σ = l)

theorem fid_mul_lt_iff {σ l σ' l' : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hσ' : 0 < σ') (hl' : 0 < l') :
    fid σ' l' * (1 - fid σ' l') < fid σ l * (1 - fid σ l) ↔
      |Real.log (σ / l)| < |Real.log (σ' / l')|

theorem closer_iff (F F' : ℝ) : |F - 1 / 2| < |F' - 1 / 2| ↔ F' * (1 - F') < F * (1 - F)
```

## Section 7.4, the average spacing of the thresholds

The average of the first `n` threshold spacings `L*_{i+1} - L*_i` tends to `π/ξ_*` as `n → ∞`, where `σ̂(ξ_*) = λ`.
Not in the paper: if the single spacings converge, this is their limit.

```lean
-- Spacing.lean
theorem Lstar_mean_spacing {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {ξ : ℝ} (hξ : 0 < ξ)
    (h : symb k ξ = lam) :
    Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n, (Lstar k lam (i + 1) - Lstar k lam i)) atTop
      (𝓝 (Real.pi / ξ))

theorem Lstar_spacing_of_tendsto {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {ξ : ℝ} (hξ : 0 < ξ)
    (h : symb k ξ = lam) {d : ℝ}
    (hd : Tendsto (fun n => Lstar k lam (n + 1) - Lstar k lam n) atTop (𝓝 d)) :
    d = Real.pi / ξ
```

## Appendix C, the approximation of `σ_n`

`σ_n ≈ σ̂(nπ/L)` for fixed `n` and large `L`. `symb k ξ` is `σ̂(ξ) = |Γ(k/2 + iξ)|²/Γ(k)`.

```lean
-- Compression.lean
theorem sigma_symb_long {k : ℝ} (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => sigma k 0 (-L) 0 n - symb k (n * Real.pi / L)) atTop (𝓝 0) ∧
      Tendsto (fun L => sigma k 0 (-L) 0 n / symb k (n * Real.pi / L)) atTop (𝓝 1)
```

## Appendix C, the error of the approximation

For a fixed `n` the error is `O(L⁻²)`: `σ_n` and `σ̂(nπ/L)` lie between `σ̂(0) - C ((n+1)π/L)²` and `σ̂(0)`, with
`C = ½ ∫ u² (2cosh(u/2))^{-k} du`. `moment2 k` is `M₂ = 2C`, and `sigma k 0 0 L n` is `σ_n` for the span `L`.
The quotient and `rate_sharp` are not in the paper.

```lean
-- ShiftForm.lean
noncomputable def moment2 (k : ℝ) : ℝ := ∫ u, u ^ 2 * ptFun k u

theorem symb_sandwich (hk : 0 < k) (ξ : ℝ) :
    symb k 0 - moment2 k / 2 * ξ ^ 2 ≤ symb k ξ ∧ symb k ξ ≤ symb k 0

noncomputable def shiftSq (F : ℝ → ℝ) (u : ℝ) : ℝ := ∫ t, (F (t + u) - F t) ^ 2

noncomputable def defect (k : ℝ) (F : ℝ → ℝ) : ℝ := (∫ u, ptFun k u * shiftSq F u) / 2

theorem qform_eq (hk : 0 < k) (hF : Nice F) :
    qform volume (ptKer k) F = symb k 0 * (∫ t, F t ^ 2) - defect k F
```

```lean
-- Rate.lean
theorem sigma_sandwich (hk : 0 < k) (hL : 0 < L) (n : ℕ) :
    symb k 0 - moment2 k / 2 * ((n + 1) * Real.pi / L) ^ 2 ≤ sigma k 0 0 L n ∧
      sigma k 0 0 L n < symb k 0

theorem sigma_symb_rate (hk : 0 < k) (hL : 0 < L) (n : ℕ) :
    |sigma k 0 0 L n - symb k (n * Real.pi / L)| ≤
      moment2 k / 2 * ((n + 1) * Real.pi / L) ^ 2

theorem sigma_symb_rate_div (hk : 0 < k) (hL : 0 < L) (n : ℕ)
    (h : moment2 k * ((n + 1) * Real.pi / L) ^ 2 ≤ symb k 0) :
    |sigma k 0 0 L n / symb k (n * Real.pi / L) - 1| ≤
      moment2 k / symb k 0 * ((n + 1) * Real.pi / L) ^ 2

theorem sigma_symb_isBigO (hk : 0 < k) (n : ℕ) :
    (∃ C, ∀ L > 0, |sigma k 0 0 L n - symb k (n * Real.pi / L)| ≤ C / L ^ 2) ∧
      ∃ C, ∃ L₀ > 0, ∀ L ≥ L₀, |sigma k 0 0 L n / symb k (n * Real.pi / L) - 1| ≤ C / L ^ 2

theorem Scope.sigma_rate (s : Scope) (n : ℕ) :
    |s.σ n - symb s.k (n * Real.pi / s.L)| ≤
      moment2 s.k / 2 * ((n + 1) * Real.pi / s.L) ^ 2

theorem rate_sharp (hk : 0 < k) : ∃ c > 0, ∀ L ≥ 1, ∀ n,
    c / L ^ 2 ≤ symb k 0 - sigma k 0 0 L n
```

## Appendix C, the term of order `L⁻²`

Not in the paper. For a fixed `n` the error of `σ̂(nπ/L)` is of exact order `L⁻²`, and `σ̂((n+1)π/L)` is closer for a large
enough `L`.

```lean
-- RateLimit.lean
noncomputable def shortC (k : ℝ) : ℝ := 8 / ptFun k 2

noncomputable def longC (k : ℝ) : ℝ := (∫ u, u ^ 2 * (|u| + 1) ^ 2 * ptFun k u) * shortC k

theorem one_le_sqrt_gap (hk : 0 < k) (hL : 0 < L) (hR : 0 < R) (n : ℕ) :
    1 ≤ √(symb k 0 - sigma k 0 0 L n) * ((R + 1) * √(shortC k) +
      (L + R) / ((n + 1) * Real.pi) * (√((1 + R) * (2 * R + longC k) / moment2 k) / R))

theorem sigma_second_order (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => L ^ 2 * (symb k 0 - sigma k 0 0 L n)) atTop
      (𝓝 (moment2 k / 2 * ((n + 1) * Real.pi) ^ 2))

theorem symb_second_order (hk : 0 < k) (c : ℝ) :
    Tendsto (fun L => L ^ 2 * (symb k 0 - symb k (c / L))) atTop (𝓝 (moment2 k / 2 * c ^ 2))

theorem sigma_sub_symb_limit (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => L ^ 2 * (symb k (n * Real.pi / L) - sigma k 0 0 L n)) atTop
      (𝓝 (moment2 k / 2 * ((2 * n + 1) * Real.pi ^ 2)))

theorem sigma_sub_symb_succ (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => L ^ 2 * (symb k ((n + 1) * Real.pi / L) - sigma k 0 0 L n)) atTop (𝓝 0)
```
