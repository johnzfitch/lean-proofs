# Two Apparatuses: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`two-apparatuses`](https://github.com/johnzfitch/two-apparatuses). `README.md` in this
folder says where the two differ.

## Theorem 2.5(i) (Bridge Theorem)

On functions of `y` alone, `Δ_k = -y²(∂_x² + ∂_y²) + iky(∂_x + i∂_y)` is the recency operator `L_k = -y²∂_y² - ky∂_y`. `laplacian` is defined in the library `ContextShadow`.

```lean
-- Axes.lean
theorem bridge_laplacian (k : ℝ) {u u' : ℝ → ℂ} {u'' : ℂ} {τ : ℂ}
    (hu : ∀ᶠ y in 𝓝 τ.im, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' τ.im) :
    laplacian k (fun z => u z.im) τ = -(τ.im : ℂ) ^ 2 * u'' - k * τ.im * u' τ.im
```

## Theorem 2.5(ii) (Bridge Theorem)

Let `Γ ⊆ SL(2,ℤ)` have finite index, `k` real, with a unitary multiplier, and let `F₁`, `F₂` be holomorphic on `ℍ` with completions `F_j + g_j^*` modular of weight `k`, where `g_j` is a cusp form of weight `2-k` with the conjugate multiplier and `ξ_k g_j^* = -g_j`. If the cocycles `F_j|γ - F_j` have the same class in `H¹(Γ, 𝒫)`, then `g₁ = g₂`. `IsMock`, `IsCuspForm`, `PolyGrowth`, `slash`, `eichler` and `dbar` are defined in `ContextShadow`.

```lean
-- Axes.lean
theorem bridge_shadow [Γ.FiniteIndex] {F₁ F₂ g₁ g₂ : ℂ → ℂ} (h₁ : IsMock k ν Γ F₁ g₁)
    (h₂ : IsMock k ν Γ F₂ g₂) (hc₁ : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₁)
    (hc₂ : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₂)
    (h : ∃ A : ℂ → ℂ, DifferentiableOn ℂ A upperHalfPlaneSet ∧ PolyGrowth A ∧
      ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → (slash k ν F₁ γ τ - F₁ τ) - (slash k ν F₂ γ τ - F₂ τ) =
        slash k ν A γ τ - A τ) :
    ∀ τ : ℂ, 0 < τ.im → g₁ τ = g₂ τ

theorem bridge_normalization [Γ.FiniteIndex] {g : ℂ → ℂ}
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) {τ : ℂ} (hτ : 0 < τ.im) :
    2 * I * ((τ.im ^ k : ℝ) : ℂ) * conj (dbar (eichler k g) τ) = -g τ
```

## Remark 2.6 (The three operator regimes)

`D_κ = -y²(∂_x² + ∂_y²) + iκy∂_x` and `ℓu = -2iy^{κ/2+1} ∂_τ̄(y^{-κ/2}u)`; `D_κ = (κ/2)(1-κ/2) + ℓ*ℓ`, so the spectrum starts at `(κ/2)(1-κ/2)` or above it, and the eigenfunctions of this value are `y^{κ/2} g` with `g` holomorphic. At `κ = 2-k` the value is `k(2-k)/4`, which is `3/16` at `k = 3/2`. For `κ = 1/2` every holomorphic modular form `g` gives a square-integrable `y^{κ/2} g`, because `∫^∞ y^{κ-2} dy` is finite. `IsModular` and `act` are defined in `ContextShadow`; `𝒟` is the standard fundamental domain of `SL(2,ℤ)` in Mathlib.

```lean
-- Axes.lean
noncomputable def yPow (a : ℝ) (w : ℂ) : ℂ := ((w.im ^ a : ℝ) : ℂ)

noncomputable def unitaryLap (κ : ℝ) (u : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -(τ.im : ℂ) ^ 2 * (dx (dx u) τ + dy (dy u) τ) + I * κ * τ.im * dx u τ

noncomputable def ell (κ : ℝ) (u : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -2 * I * yPow (κ / 2 + 1) τ * dbar (fun w => yPow (-(κ / 2)) w * u w) τ

noncomputable def ellStar (κ : ℝ) (v : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -2 * I * yPow (2 - κ / 2) τ * dtau (fun w => yPow (κ / 2 - 1) w * v w) τ

theorem unitaryLap_eq (κ : ℝ) {u : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im) (hu : ContDiffAt ℝ 2 u τ) :
    unitaryLap κ u τ = κ / 2 * (1 - κ / 2) * u τ + ellStar κ (ell κ u) τ

theorem integral_ell (κ : ℝ) {u v : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u upperHalfPlaneSet)
    (hv : ContDiffOn ℝ 1 v upperHalfPlaneSet) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ upperHalfPlaneSet) :
    ∫ τ : ℂ, ell κ u τ * conj (v τ) * yPow (-2) τ =
      ∫ τ : ℂ, u τ * conj (ellStar κ v τ) * yPow (-2) τ

theorem integral_unitaryLap (κ : ℝ) {u : ℂ → ℂ} (hu : ContDiffOn ℝ 2 u upperHalfPlaneSet)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ upperHalfPlaneSet) :
    ∫ τ : ℂ, unitaryLap κ u τ * conj (u τ) * yPow (-2) τ =
      κ / 2 * (1 - κ / 2) * (∫ τ : ℂ, ((‖u τ‖ ^ 2 : ℝ) : ℂ) * yPow (-2) τ) +
        ∫ τ : ℂ, ((‖ell κ u τ‖ ^ 2 : ℝ) : ℂ) * yPow (-2) τ

theorem ell_eq_zero_iff (κ : ℝ) {u : ℂ → ℂ} (hu : DifferentiableOn ℝ u upperHalfPlaneSet) :
    (∀ τ : ℂ, 0 < τ.im → ell κ u τ = 0) ↔ ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g upperHalfPlaneSet ∧ ∀ τ : ℂ, 0 < τ.im → u τ = yPow (κ / 2) τ * g τ

theorem unitaryLap_holomorphic (κ : ℝ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    {τ : ℂ} (hτ : 0 < τ.im) : unitaryLap κ (fun w => yPow (κ / 2) w * g w) τ =
      κ / 2 * (1 - κ / 2) * (yPow (κ / 2) τ * g τ)

theorem lowest_eigenvalue (k : ℝ) : (2 - k) / 2 * (1 - (2 - k) / 2) = k * (2 - k) / 4 ∧
    (3 / 2 : ℝ) * (2 - 3 / 2) / 4 = 3 / 16

theorem integrable_cusp {κ : ℝ} (hκ : κ < 1) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => y ^ (κ - 2)) (Ioi a)
```

```lean
-- SquareIntegrable.lean
theorem unitary_law_iff (κ : ℝ) (g : ℂ → ℂ) (γ : SL(2, ℤ)) (n : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    yPow (κ / 2) (act γ τ) * g (act γ τ) =
        n * (den γ τ ^ (κ : ℂ) / ((‖den γ τ‖ ^ κ : ℝ) : ℂ)) * (yPow (κ / 2) τ * g τ) ↔
      g (act γ τ) = n * den γ τ ^ (κ : ℂ) * g τ

theorem integrableOn_translate [Γ.FiniteIndex] (hκ : κ < 1) (hg : IsModular κ ν Γ g)
    (A : SL(2, ℤ)) :
    IntegrableOn (fun τ : ℍ => ‖yPow (κ / 2) τ * g τ‖ ^ 2) (A • 𝒟) volume

theorem square_integrable_modular [Γ.FiniteIndex] (hκ : κ < 1) (hg : IsModular κ ν Γ g) :
    ∃ D : Set ℍ, (∀ τ : ℍ, ∃ γ ∈ Γ, γ • τ ∈ D) ∧
      IntegrableOn (fun τ : ℍ => ‖yPow (κ / 2) τ * g τ‖ ^ 2) D volume
```

## Theorem 3.2, the Heisenberg group

`H₃(ℝ)` has the Lie algebra `ℝ⟨P,Q,Z⟩` with `[P,Q] = Z` and `Z` central. The element `⟨x, y, z⟩` is `exp(xP + yQ + zZ)`.

```lean
-- Heisenberg.lean
@[ext]
structure Heis where
  /-- The coefficient of `P`. -/
  x : ℝ
  /-- The coefficient of `Q`. -/
  y : ℝ
  /-- The coefficient of `Z`. -/
  z : ℝ

theorem heis_mul (u v : Heis) : u * v =
    ⟨u.x + v.x, u.y + v.y, u.z + v.z + (u.x * v.y - u.y * v.x) / 2⟩

theorem heis_commutator (x y : ℝ) :
    (⟨x, 0, 0⟩ : Heis) * ⟨0, y, 0⟩ * (⟨x, 0, 0⟩ : Heis)⁻¹ * (⟨0, y, 0⟩ : Heis)⁻¹ =
      ⟨0, 0, x * y⟩

theorem heis_center (z : ℝ) (u : Heis) : (⟨0, 0, z⟩ : Heis) * u = u * ⟨0, 0, z⟩
```

## Theorem 3.2(i) (Stone-von Neumann)

The irreducible unitary representations of `H₃(ℝ)` with central character `χ_h(exp(zZ)) = e^{2πihz}` are equivalent to the Schrödinger representation `(ρ_h(exp(xP))f)(t) = f(t+x)`, `(ρ_h(exp(yQ))f)(t) = e^{2πihyt} f(t)`; the equivalence is unique up to a unitary scalar.

```lean
-- Heisenberg.lean
noncomputable def schr (a : ℝ) : Heis →* (L2R ≃ₗᵢ[ℂ] L2R) := unitaryOfHom (schrHom a)

theorem schr_P (a x : ℝ) (f : L2R) : schr a ⟨x, 0, 0⟩ f =ᵐ[volume] fun t => f (t + x)

theorem schr_Q (h y : ℝ) (f : L2R) : schr (2 * π * h) ⟨0, y, 0⟩ f =ᵐ[volume]
    fun t => exp (2 * π * I * h * y * t) * f t

theorem schr_Z (h z : ℝ) (f : L2R) :
    schr (2 * π * h) ⟨0, 0, z⟩ f = exp (2 * π * I * h * z) • f

def IsIrred (R : G →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  Nontrivial H ∧ ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ g, ∀ f ∈ K, R g f ∈ K) →
    K = ⊥ ∨ K = ⊤
```

```lean
-- ShaleWeil.lean
theorem schr_irreducible {h : ℝ} (hh : h ≠ 0) : IsIrred (schr (2 * π * h))

theorem continuous_schr' (ha : a ≠ 0) (f : L2R) : Continuous fun u => schr a u f
```

```lean
-- StoneVonNeumann.lean
theorem stone_von_neumann [CompleteSpace H] {h : ℝ} (hh : h ≠ 0) (R : Heis →* (H ≃ₗᵢ[ℂ] H))
    (hcont : ∀ f, Continuous fun u => R u f)
    (hcenter : ∀ z f, R ⟨0, 0, z⟩ f = exp (2 * π * I * h * z) • f) (hR : IsIrred R) :
    ∃ U : L2R ≃ₗᵢ[ℂ] H, ∀ u f, U (schr (2 * π * h) u f) = R u (U f)

theorem stone_von_neumann_unique {h : ℝ} (hh : h ≠ 0) {R : Heis →* (H ≃ₗᵢ[ℂ] H)}
    {U V : L2R ≃ₗᵢ[ℂ] H} (hU : ∀ u f, U (schr (2 * π * h) u f) = R u (U f))
    (hV : ∀ u f, V (schr (2 * π * h) u f) = R u (V f)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f, V f = c • U f
```

## Theorem 3.2(ii) (Shale-Weil)

The action of `SL₂(ℝ)` on `H₃(ℝ)`, `Q ↦ aQ + cP`, `P ↦ bQ + dP`, `Z ↦ Z`, gives a projective representation on `L²(ℝ)` that lifts uniquely to a unitary representation `ω` of `Mp₂(ℝ)`. `Mp` is defined in the library `ThreeModels`.

```lean
-- Weil.lean
noncomputable def weil (ha : 0 < a) : Mp →* (L2R ≃ₗᵢ[ℂ] L2R) := unitaryOfHom (weilHom ha)

theorem weil_gvec (ha : 0 < a) (g : Mp) (τ : ℍ) (w : ℂ) : weil ha g (gvec ha τ w) =
    ((conj (g.root τ))⁻¹ *
      exp (-(I * (g.mat 1 0 : ℝ) / (2 * a)) * w ^ 2 / conj (jac g.mat τ))) •
      gvec ha (g.mat • τ) (w / conj (jac g.mat τ))

lemma smul_x (γ : SL(2, ℝ)) (u : Heis) : (γ • u).x = γ 1 1 * u.x + γ 1 0 * u.y

lemma smul_y (γ : SL(2, ℝ)) (u : Heis) : (γ • u).y = γ 0 1 * u.x + γ 0 0 * u.y

lemma smul_z (γ : SL(2, ℝ)) (u : Heis) : (γ • u).z = u.z

theorem weil_schr (ha : 0 < a) (g : Mp) (u : Heis) (f : L2R) :
    weil ha g (schr a u f) = schr a (g.mat • u) (weil ha g f)
```

```lean
-- ShaleWeil.lean
theorem intertwiner_unique (ha : a ≠ 0) {γ : SL(2, ℝ)} {T S : L2R ≃ₗᵢ[ℂ] L2R}
    (hT : ∀ u f, T (schr a u f) = schr a (γ • u) (T f))
    (hS : ∀ u f, S (schr a u f) = schr a (γ • u) (S f)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f, S f = c • T f

noncomputable def weilRep (a : ℝ) (ha : a ≠ 0) : Mp →* (L2R ≃ₗᵢ[ℂ] L2R) :=
  if h : 0 < a then weil h
  else unitaryOfHom (starOp.comp (weilHom (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) ha))))

theorem weilRep_schr (ha : a ≠ 0) (g : Mp) (u : Heis) (f : L2R) :
    weilRep a ha g (schr a u f) = schr a (g.mat • u) (weilRep a ha g f)

theorem continuous_weilRep (ha : a ≠ 0) (f : L2R) : Continuous fun g => weilRep a ha g f

theorem shale_weil_projective {h : ℝ} (hh : h ≠ 0) (γ : SL(2, ℝ)) : ∃ T : L2R ≃ₗᵢ[ℂ] L2R,
    (∀ u f, T (schr (2 * π * h) u f) = schr (2 * π * h) (γ • u) (T f)) ∧
      ∀ S : L2R ≃ₗᵢ[ℂ] L2R, (∀ u f, S (schr (2 * π * h) u f) = schr (2 * π * h) (γ • u) (S f)) →
        ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f, S f = c • T f

theorem shale_weil {h : ℝ} (hh : h ≠ 0) : ∃ ω : Mp →* (L2R ≃ₗᵢ[ℂ] L2R),
    (∀ f, Continuous fun g => ω g f) ∧
      (∀ g u f, ω g (schr (2 * π * h) u f) = schr (2 * π * h) (g.mat • u) (ω g f)) ∧
      ∀ ω' : Mp →* (L2R ≃ₗᵢ[ℂ] L2R), (∀ g u f, ω' g (schr (2 * π * h) u f) =
        schr (2 * π * h) (g.mat • u) (ω' g f)) → ω' = ω
```

## Theorem 3.2(iii), the group K̃

`K̃`, the preimage of `SO(2)`, is the connected double cover of `SO(2)`, parameterized by `θ ∈ ℝ/4πℤ`.

```lean
-- KTypes.lean
theorem kTilde : (∀ g : Mp, g.mat ∈ Set.range Mp.kMat ↔ g ∈ Set.range Mp.kUp) ∧
    IsConnected (Set.range Mp.kUp) ∧
    (∀ θ φ : ℝ, Mp.kUp θ = Mp.kUp φ ↔ ∃ n : ℤ, θ = φ + n * (4 * π)) ∧
    ∀ θ φ : ℝ, Mp.kMat θ = Mp.kMat φ ↔ ∃ n : ℤ, θ = φ + n * (2 * π)
```

## Theorem 3.2(iii), the Hermite functions

The Hermite functions `h_n`, in the variable `√(2πh) t` and normalized, form an orthonormal basis of `L²(ℝ)`; `a = 2πh`.

```lean
-- Hermite.lean
noncomputable def physHermite (n : ℕ) (s : ℝ) : ℝ := √2 ^ n * (He n).eval (√2 * s)

theorem physHermite_succ (n : ℕ) (s : ℝ) : physHermite 0 s = 1 ∧
    ∃ d, HasDerivAt (physHermite n) d s ∧ physHermite (n + 1) s = 2 * s * physHermite n s - d

noncomputable def hermiteFn (n : ℕ) (s : ℝ) : ℝ :=
  (√(2 ^ n * n.factorial * √π))⁻¹ * physHermite n s * Real.exp (-s ^ 2 / 2)

noncomputable def herm (a : ℝ) (n : ℕ) (t : ℝ) : ℝ := a ^ (1 / 4 : ℝ) * hermiteFn n (√a * t)

theorem herm_neg (ha : 0 < a) (n : ℕ) (t : ℝ) : herm a n (-t) = (-1) ^ n * herm a n t

theorem integral_herm_herm (ha : 0 < a) (m n : ℕ) :
    Integrable (fun t : ℝ => (herm a m t : ℂ) * herm a n t) ∧
    ∫ t : ℝ, (herm a m t : ℂ) * herm a n t = if m = n then 1 else 0
```

```lean
-- Gaussians.lean
noncomputable def hvec (ha : 0 < a) (n : ℕ) : L2R := (memLp_herm ha n).toLp _

theorem orthonormal_hvec (ha : 0 < a) : Orthonormal ℂ (hvec ha)

theorem eq_zero_of_inner_hvec (ha : 0 < a) {f : L2R} (h : ∀ n, ⟪hvec ha n, f⟫_ℂ = 0) : f = 0

noncomputable def hermiteBasis (ha : 0 < a) : HilbertBasis ℕ ℂ L2R :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hvec ha) <| by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine eq_zero_of_inner_hvec ha fun n => ?_
    exact Submodule.mem_orthogonal _ _ |>.1 hf _ (Submodule.subset_span ⟨n, rfl⟩)

@[simp] theorem hermiteBasis_apply (ha : 0 < a) (n : ℕ) : hermiteBasis ha n = hvec ha n
```

## Theorem 3.2(iii), the weights

For `h > 0`, `ω(k̃_θ) h_n = e^{-iθ(n+1/2)} h_n`; `ω(k̃_{2π}) = -1`, so `ω` does not descend to `SO(2)`. For `h < 0` the representation is the complex conjugate of the one for `|h|`, and every weight changes sign.

```lean
-- KTypes.lean
theorem weil_kUp_hvec (ha : 0 < a) (θ : ℝ) (n : ℕ) :
    weil ha (Mp.kUp θ) (hvec ha n) = exp (-I * θ * (n + 1 / 2)) • hvec ha n

theorem weil_two_pi (ha : 0 < a) (f : L2R) : weil ha (Mp.kUp (2 * π)) f = -f

theorem weilRep_neg_kUp (ha : a < 0) (θ : ℝ) (n : ℕ) :
    weilRep a ha.ne (Mp.kUp θ) (hvec (neg_pos.2 ha) n) =
      exp (I * θ * (n + 1 / 2)) • hvec (neg_pos.2 ha) n
```

## Theorem 3.2, the differential in the proof of (iii)

`dω(H₀) = t∂_t + 1/2`, `dω(E) = -(i/2) 2πh t²`, `dω(F) = -(i/2) (2πh)^{-1} ∂_t²`; these are skew-adjoint and satisfy `[H₀,E] = 2E`, `[H₀,F] = -2F`, `[E,F] = H₀`; `(-∂_t² + t²) h_n = (2n+1) h_n` and `dω(J) h_n = -i(n+1/2) h_n`, `J = E - F`.

```lean
-- Differential.lean
def matH : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

def matE : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

def matF : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

def matJ : Matrix (Fin 2) (Fin 2) ℝ := matE - matF

theorem sl_brackets : matH * matE - matE * matH = 2 • matE ∧
    matH * matF - matF * matH = -(2 • matF) ∧ matE * matF - matF * matE = matH

theorem exp_basis (s : ℝ) :
    NormedSpace.exp (s • matH) = (Mp.aUp (Real.exp (2 * s)) (Real.exp_pos _)).mat ∧
    NormedSpace.exp (s • matE) = (Mp.nUp s).mat ∧ NormedSpace.exp (s • matF) = (lUp s).mat ∧
    NormedSpace.exp (s • matJ) = (Mp.kUp s).mat
```

```lean
-- Hermite.lean
noncomputable def dH (f : ℝ → ℂ) (t : ℝ) : ℂ := t * deriv f t + f t / 2

noncomputable def dE (a : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ := -(I / 2) * a * t ^ 2 * f t

noncomputable def dF (a : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ := -(I / 2) * (1 / a) * deriv (deriv f) t

noncomputable def dJ (a : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ := dE a f t - dF a f t

theorem oscillator_brackets (ha : a ≠ 0) {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) (t : ℝ) :
    dH (dE a f) t - dE a (dH f) t = 2 * dE a f t ∧
    dH (dF a f) t - dF a (dH f) t = -2 * dF a f t ∧
    dE a (dF a f) t - dF a (dE a f) t = dH f t

theorem dJ_herm (ha : 0 < a) (n : ℕ) (t : ℝ) :
    -(1 / a) * deriv (deriv (herm a n)) t + a * t ^ 2 * herm a n t = (2 * n + 1) * herm a n t ∧
      dJ a (fun t => (herm a n t : ℂ)) t = -I * (n + 1 / 2) * herm a n t
```

```lean
-- Differential.lean
noncomputable def weilGauss (a : ℝ) (g : Mp) (τ : ℍ) (w : ℂ) (t : ℝ) : ℂ :=
  wsc a g τ w * gauss a (g.mat • τ) (w / conj (jac g.mat τ)) t

lemma weil_ae (ha : 0 < a) (g : Mp) (τ : ℍ) (w : ℂ) :
    weil ha g (gvec ha τ w) =ᵐ[volume] weilGauss a g τ w

noncomputable def lUp (s : ℝ) : Mp :=
  ⟨lMat s, fun τ => (s * τ + 1 : ℂ) ^ (1 / 2 : ℂ), by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h : MDiff (fun τ : ℍ => (s * τ + 1 : ℂ)) := by
      rw [← funext (jac_lMat s)]; exact mdiff_jac _
    exact (UpperHalfPlane.mdifferentiable_iff.1 h).cpow (differentiableOn_const _)
      fun z _ => lMat_mem s _, fun τ => by
    rw [jac_lMat, sq_cpow_half]⟩

theorem lUp_add (s r : ℝ) : lUp (s + r) = lUp s * lUp r

theorem hasDerivAt_weil_H (τ : ℍ) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s => weilGauss a (Mp.aUp (Real.exp (2 * s)) (Real.exp_pos _)) τ w t)
      (dH (gauss a τ w) t) 0

theorem hasDerivAt_weil_E (τ : ℍ) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s => weilGauss a (Mp.nUp s) τ w t) (dE a (gauss a τ w) t) 0

theorem hasDerivAt_weil_F (ha : a ≠ 0) (τ : ℍ) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s => weilGauss a (lUp s) τ w t) (dF a (gauss a τ w) t) 0

theorem oscillator_skew (a : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ∫ t, conj (dH f t) * g t = -∫ t, conj (f t) * dH g t ∧
    ∫ t, conj (dE a f t) * g t = -∫ t, conj (f t) * dE a g t ∧
    ∫ t, conj (dF a f t) * g t = -∫ t, conj (f t) * dF a g t
```

## Theorem 3.2(iv)

`L²(ℝ)` is the Hilbert sum of the `K̃`-isotypic components `V_{n+1/2} = ℂ h_n`, and the weight set is `{1/2, 3/2, 5/2, …}`.

```lean
-- KTypes.lean
noncomputable def isotypic (ha : 0 < a) (l : ℝ) : Submodule ℂ L2R where
  carrier := {f | ∀ θ : ℝ, weil ha (Mp.kUp θ) f = exp (-I * θ * l) • f}
  add_mem' hf hg θ := by rw [map_add, hf θ, hg θ, smul_add]
  zero_mem' θ := by simp
  smul_mem' c f hf θ := by rw [map_smul, hf θ, smul_comm]

theorem isotypic_eq (ha : 0 < a) (n : ℕ) :
    isotypic ha (n + 1 / 2) = Submodule.span ℂ {hvec ha n}

theorem weight_set (ha : 0 < a) :
    {l : ℝ | isotypic ha l ≠ ⊥} = {l : ℝ | ∃ n : ℕ, l = n + 1 / 2}

theorem isHilbertSum_isotypic (ha : 0 < a) :
    IsHilbertSum ℂ (fun n : ℕ => isotypic ha (n + 1 / 2))
      fun n : ℕ => (isotypic ha (n + 1 / 2)).subtypeₗᵢ
```

## Theorem 3.2(v)

The weights for even `n` are `1/2, 5/2, 9/2, …`, and for odd `n` `3/2, 7/2, 11/2, …`. The lowest weight is `1/2` in the even sector and `3/2` in the odd sector.

```lean
-- KTypes.lean
noncomputable def parity : L2R →ₗᵢ[ℂ] L2R :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => -t) (Measure.measurePreserving_neg volume)

lemma parity_hvec (ha : 0 < a) (n : ℕ) : parity (hvec ha n) = (-1 : ℂ) ^ n • hvec ha n

theorem weil_parity (ha : 0 < a) (g : Mp) (f : L2R) :
    weil ha g (parity f) = parity (weil ha g f)

def evenWeights (ha : 0 < a) : Set ℝ := {l | ∃ f ∈ isotypic ha l, f ≠ 0 ∧ parity f = f}

def oddWeights (ha : 0 < a) : Set ℝ := {l | ∃ f ∈ isotypic ha l, f ≠ 0 ∧ parity f = -f}

theorem evenWeights_eq (ha : 0 < a) :
    evenWeights ha = {l : ℝ | ∃ n : ℕ, Even n ∧ l = n + 1 / 2}

theorem oddWeights_eq (ha : 0 < a) :
    oddWeights ha = {l : ℝ | ∃ n : ℕ, Odd n ∧ l = n + 1 / 2}

theorem lowest_weights (ha : 0 < a) :
    IsLeast (evenWeights ha) (1 / 2) ∧ IsLeast (oddWeights ha) (3 / 2)
```

## Corollary 3.3 (Shadow-operator pairing), the operator

The operator `ξ_k F = 2iy^k conj(∂F/∂τ̄)` maps harmonic Maass forms of weight `k` to weakly holomorphic modular forms of weight `2-k`, with the conjugate multiplier; at `k = 3/2` the target has weight `1/2`. `IsHarmonicMaass`, `atCusp` and `xi` are defined in `ContextShadow`.

```lean
-- Shadow.lean
theorem xi_atCusp (A : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) (hF : DifferentiableAt ℝ F (act A τ)) :
    xi k (atCusp k F A) τ = atCusp (2 - k) (xi k F) A τ

theorem xi_law {γ : SL(2, ℤ)} {n : ℂ} (hF : DifferentiableOn ℝ F upperHalfPlaneSet)
    (h : ∀ τ : ℂ, 0 < τ.im → F (act γ τ) = n * den γ τ ^ (k : ℂ) * F τ) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k F (act γ τ) = conj n * den γ τ ^ ((2 - k : ℝ) : ℂ) * xi k F τ

theorem differentiableOn_xi (hF : ContDiffOn ℝ 2 F upperHalfPlaneSet)
    (h : ∀ τ : ℂ, 0 < τ.im → laplacian k F τ = 0) :
    DifferentiableOn ℂ (xi k F) upperHalfPlaneSet

theorem xi_growth {H : ℂ → ℂ} (hH : ContDiffOn ℝ 1 H upperHalfPlaneSet)
    (hx : DifferentiableOn ℂ (xi k H) upperHalfPlaneSet) {C c Y : ℝ}
    (hb : ∀ τ : ℂ, Y ≤ τ.im → ‖H τ‖ ≤ C * Real.exp (c * τ.im)) :
    ∃ C' c' Y' : ℝ, ∀ τ : ℂ, Y' ≤ τ.im → ‖xi k H τ‖ ≤ C' * Real.exp (c' * τ.im)

structure IsWeaklyHolomorphic (w : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (g : ℂ → ℂ) :
    Prop where
  holo : DifferentiableOn ℂ g upperHalfPlaneSet
  law : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → g (act γ τ) = ν γ * den γ τ ^ (w : ℂ) * g τ
  growth : ∀ A : SL(2, ℤ), ∃ C c Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
    ‖atCusp w g A τ‖ ≤ C * Real.exp (c * τ.im)

theorem shadow_operator (h : IsHarmonicMaass k ν Γ F) :
    IsWeaklyHolomorphic (2 - k) (fun γ => conj (ν γ)) Γ (xi k F)

theorem shadow_operator_three_halves (h : IsHarmonicMaass (3 / 2) ν Γ F) :
    IsWeaklyHolomorphic (1 / 2) (fun γ => conj (ν γ)) Γ (xi (3 / 2) F)
```

## Corollary 3.3 (Shadow-operator pairing), the weights

`(3/2, 1/2)` is the only weight pair `(k, 2-k)` such that `k` is the lowest weight in the odd sector and `2-k` is the lowest weight in the even sector. Without the order there are two pairs.

```lean
-- KTypes.lean
theorem shadow_pair (ha : 0 < a) (k : ℝ) :
    (IsLeast (oddWeights ha) k ∧ IsLeast (evenWeights ha) (2 - k)) ↔ k = 3 / 2

theorem shadow_pair_unordered (ha : 0 < a) (k : ℝ) :
    ((IsLeast (oddWeights ha) k ∨ IsLeast (evenWeights ha) k) ∧
      (IsLeast (oddWeights ha) (2 - k) ∨ IsLeast (evenWeights ha) (2 - k))) ↔
        k = 3 / 2 ∨ k = 1 / 2
```

## Section 4.1, the Iwasawa factors in the oscillator representation

`ω(N)` is the multiplication `f(x) ↦ e^{-iπhbx²} f(x)`, `ω(A)` is the dilation `f(x) ↦ a^{1/2} f(ax)`, and `ω(K)` at `θ = π/2` is the Fourier transform up to the phase `e^{-iπ/4}`.

```lean
-- Schempp.lean
theorem weil_nUp {h : ℝ} (hh : 0 < h) (b : ℝ) (f : L2R) :
    weil (a := 2 * π * h) (by positivity) (Mp.nUp b) f =ᵐ[volume]
      fun t => exp (-(I * π * h * b * t ^ 2)) * f t

theorem weil_aUp (ha : 0 < a) (s : ℝ) (f : L2R) :
    weil ha (Mp.aUp (Real.exp (2 * s)) (Real.exp_pos _)) f =ᵐ[volume]
      fun t => (√(Real.exp s) : ℂ) * f (Real.exp s * t)

theorem weil_kUp_fourier (f : L2R) :
    weil (a := 2 * π) (by positivity) (Mp.kUp (π / 2)) f = exp (-(π / 4) * I) • 𝓕 f
```

## Remark 4.1 (The Mellin discretization of ALiBi) and Proposition A.1(i), first equation

The weight `e^{-md}` is `y^m` at `y = e^{-d}`.

```lean
-- Schempp.lean
theorem alibi_mellin (m d : ℝ) : Real.exp (-(m * d)) = Real.exp (-d) ^ m
```

## Remark 4.2 (RoPE as inner function)

For `ω > 0` the function `e^{iωz}` is bounded and analytic on `ℍ`, with modulus `1` on `ℝ`.

```lean
-- Schempp.lean
theorem rope_inner {l : ℝ} (hl : 0 < l) : (Differentiable ℂ fun z : ℂ => exp (I * l * z)) ∧
    (∀ z : ℂ, 0 < z.im → ‖exp (I * l * z)‖ < 1) ∧ ∀ x : ℝ, ‖exp (I * l * x)‖ = 1
```

## Lemma 6.1 (Lambert coefficient identity)

`F(y) = ⌊y⌋` for `y ∉ ℤ` and `F(y) = y - 1/2` for `y ∈ ℤ`. For `x > 0` and `0 < θ < 1`, `Σ_{n≥1} F(x/n) sin(2πnθ) = Σ*_{N≤x} Σ_{d|N} sin(2πdθ)`, with half weight at `N = x`.

```lean
-- Lambert.lean
noncomputable def hfloor (y : ℝ) : ℝ := if (⌊y⌋ : ℝ) = y then y - 1 / 2 else ⌊y⌋

noncomputable def divisorSin (θ : ℝ) (N : ℕ) : ℝ := ∑ d ∈ N.divisors, sin (2 * π * d * θ)

noncomputable def lambertSum (θ x : ℝ) : ℝ := ∑' n : ℕ+, hfloor (x / n) * sin (2 * π * n * θ)

theorem lambertSum_eq {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    lambertSum θ x =
      ∑ N ∈ Icc 1 ⌊x⌋₊, (if (N : ℝ) = x then 1 / 2 else 1) * divisorSin θ N
```

## Remark 6.2 (Specialization to the circle problem)

At `θ = 1/4`, `sin(πd/2) = χ₄(d)`. Jacobi's formula `r₂(N) = 4 Σ_{d|N} χ₄(d)` then gives `4A_{1/4}(x) = Σ*_{1≤N≤x} r₂(N)`.

```lean
-- Lambert.lean
theorem sin_quarter (d : ℕ) : sin (2 * π * d * (1 / 4)) = ((ZMod.χ₄ d : ℤ) : ℝ)

theorem lambertSum_quarter {x : ℝ} (hx : 0 < x) :
    4 * lambertSum (1 / 4) x = ∑ N ∈ Icc 1 ⌊x⌋₊, (if (N : ℝ) = x then 1 / 2 else 1) *
      ((4 * ∑ d ∈ N.divisors, ZMod.χ₄ d : ℤ) : ℝ)
```

```lean
-- TwoSquares.lean
noncomputable def r₂ (N : ℕ) : ℕ := {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = N}.ncard

theorem r₂_eq_divisorSum {N : ℕ} (hN : N ≠ 0) : (r₂ N : ℤ) = 4 * ∑ d ∈ N.divisors, χ₄ d

theorem lambertSum_circle {x : ℝ} (hx : 0 < x) :
    4 * lambertSum (1 / 4) x =
      ∑ N ∈ Icc 1 ⌊x⌋₊, (if (N : ℝ) = x then 1 / 2 else 1) * (r₂ N : ℝ)
```

## Definition 6.3 (Weyl-Hankel operator)

A Mellin-Schwartz function on `(0,∞)` is the restriction of a Schwartz function on `ℝ`. `(𝒲Φ)(t) = (1/2πi) ∫_{(σ)} 2^{1-2s} π^{1-2s} Γ(s)/Γ(1-s) Φ̂(1-s) t^{-s} ds`, `0 < σ < 1`; equivalently `(𝒲Φ)(y) = 2π ∫_0^∞ Φ(t) J₀(4π√(ty)) dt`.

```lean
-- TestFunctions.lean
def IsMellinSchwartz (f : ℝ → ℂ) : Prop := ∃ φ : 𝓢(ℝ, ℂ), ∀ t, 0 < t → f t = φ t
```

```lean
-- Bessel.lean
noncomputable def J0 (x : ℝ) : ℝ := (besselJ 0 x).re

noncomputable def J1 (x : ℝ) : ℝ := (besselJ 1 x).re

noncomputable def weylHankel (Φ : ℝ → ℂ) (y : ℝ) : ℂ :=
  2 * π * ∫ t in Ioi (0 : ℝ), Φ t * J0 (4 * π * √(t * y))

noncomputable def W (s : ℂ) : ℂ := 2 ^ (1 - 2 * s) * π ^ (1 - 2 * s) * Gamma s / Gamma (1 - s)
```

```lean
-- MellinBarnes.lean
theorem weylHankel_eq_mellinBarnes {f : ℝ → ℂ} (hf : IsMellinSchwartz f) {σ : ℝ} (h0 : 0 < σ)
    (h1 : σ < 1) : VerticalIntegrable (fun s => W s * mellin f (1 - s)) σ ∧
      ∀ t : ℝ, 0 < t → mellinInv σ (fun s => W s * mellin f (1 - s)) t = weylHankel f t
```

## Proposition 6.4 (Involution)

`𝒲² = id`. Equivalently `W(s) W(1-s) = 1` for every `s ∉ ℤ`, where `W(s) = 2^{1-2s} π^{1-2s} Γ(s)/Γ(1-s)`. At an integer one of the two factors is zero and the other has a pole; the last theorem proves the zero at `s = 1`.

```lean
-- WeylHankel.lean
theorem weylHankel_involution {f : ℝ → ℂ} (hf : IsMellinSchwartz f) :
    Continuous (weylHankel f) ∧ (∃ K : ℝ, ∀ y, 0 ≤ y → ‖weylHankel f y‖ ≤ K / (1 + y) ^ 2) ∧
      ∀ y, 0 < y → weylHankel (weylHankel f) y = f y
```

```lean
-- Bessel.lean
theorem W_mul_W {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) : W s * W (1 - s) = 1

theorem tendsto_W_one : Tendsto W (𝓝 1) (𝓝 0) ∧ W 1 = 0 ∧ W 0 * W 1 = 0
```

## Remark 6.5 (Sharp-cutoff kernel)

For `Φ₀ = 1_{0<t≤1}`, `(𝒲Φ₀)(t) = J₁(4π√t)/√t`.

```lean
-- Bessel.lean
theorem weylHankel_cutoff {y : ℝ} (hy : 0 < y) :
    weylHankel ((Ioc 0 1).indicator 1) y = J1 (4 * π * √y) / √y
```

## Theorem 6.6 (Smoothed Voronoi identity for the Lambert distribution)

For `0 < θ < 1`, `X > 0` and a Mellin-Schwartz function `Φ`, `Σ_{m,n≥1} sin(2πnθ) Φ(mn/X) = 𝓡 + (X/2) Σ_{m≥1} Σ_{r≥0} [(𝒲Φ)(Xm(r+θ)) - (𝒲Φ)(Xm(r+1-θ))]` with `𝓡 = πX(1/2-θ) Φ̂(1) - (1/4) cot(πθ) Φ(0)`.

```lean
-- Voronoi.lean
theorem voronoi (h0 : 0 < θ) (h1 : θ < 1) (hX : 0 < X) {f : ℝ → ℂ} (hf : IsMellinSchwartz f)
    {c : ℂ} (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    Summable (fun p : ℕ+ × ℕ+ => (Real.sin (2 * π * p.2 * θ) : ℂ) * f (p.1 * p.2 / X)) ∧
    Summable (fun p : ℕ+ × ℕ => weylHankel f (X * (p.1 * (p.2 + θ))) -
      weylHankel f (X * (p.1 * (p.2 + 1 - θ)))) ∧
    ∑' p : ℕ+ × ℕ+, (Real.sin (2 * π * p.2 * θ) : ℂ) * f (p.1 * p.2 / X) =
      π * X * (1 / 2 - θ) * mellin f 1 - 1 / 4 * Real.cot (π * θ) * c +
        X / 2 * ∑' p : ℕ+ × ℕ, (weylHankel f (X * (p.1 * (p.2 + θ))) -
          weylHankel f (X * (p.1 * (p.2 + 1 - θ))))
```

## Theorem 6.6, the residue term

`𝓡` is the contribution of the poles of `Φ̂(s) X^s ζ(s) P_θ(s)` at `s = 1` and `s = 0`, where `P_θ(s) = Σ sin(2πnθ) n^{-s}`.

```lean
-- Residues.lean
theorem sinZeta_one (h0 : 0 < θ) (h1 : θ < 1) : sinZeta θ 1 = π * (1 / 2 - θ)

theorem sinZeta_zero' (h0 : 0 < θ) (h1 : θ < 1) : sinZeta θ 0 = 1 / 2 * Real.cot (π * θ)

theorem voronoi_residues (h0 : 0 < θ) (h1 : θ < 1) {X : ℝ} (hX : 0 < X) {f : ℝ → ℂ}
    (hf : IsMellinSchwartz f) {c : ℂ} (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) : ∃ M : ℂ → ℂ,
    (∀ s : ℂ, 0 < s.re → M s = mellin f s) ∧
    (∀ s : ℂ, -1 < s.re → s ≠ 0 → DifferentiableAt ℂ M s) ∧
    (∀ s : ℂ, 1 < s.re →
      HasSum (fun n : ℕ => Real.sin (2 * π * θ * n) / (n : ℂ) ^ s) (sinZeta θ s)) ∧
    (∀ s : ℂ, -1 < s.re → s ≠ 0 → s ≠ 1 →
      DifferentiableAt ℂ (fun s => M s * (X : ℂ) ^ s * riemannZeta s * sinZeta θ s) s) ∧
    Tendsto (fun s => (s - 1) * (M s * (X : ℂ) ^ s * riemannZeta s * sinZeta θ s)) (𝓝[≠] 1)
      (𝓝 (π * X * (1 / 2 - θ) * mellin f 1)) ∧
    Tendsto (fun s => (s - 0) * (M s * (X : ℂ) ^ s * riemannZeta s * sinZeta θ s)) (𝓝[≠] 0)
      (𝓝 (-(1 / 4 * Real.cot (π * θ) * c)))
```

## The functional equations in the proof of Theorem 6.6

`P_θ(s) = (2π)^s/(4Γ(s) sin(πs/2)) [ζ(1-s,θ) - ζ(1-s,1-θ)]`, and `ζ(s)P_θ(s) = (1/2) W(1-s) ζ(1-s) [ζ(1-s,θ) - ζ(1-s,1-θ)]`.

```lean
-- Residues.lean
theorem sinZeta_functional (θ : ℝ) {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    sinZeta θ s = (2 * π) ^ s / (4 * Gamma s * sin (π * s / 2)) *
      (hurwitzZeta θ (1 - s) - hurwitzZeta (1 - θ : ℝ) (1 - s)) ∧
    riemannZeta s * sinZeta θ s = 1 / 2 * W (1 - s) * riemannZeta (1 - s) *
      (hurwitzZeta θ (1 - s) - hurwitzZeta (1 - θ : ℝ) (1 - s))
```

## Theorem 6.7 (Ramanujan, Entry 2.1.1), with smoothed terms

For `0 < θ < 1` and `x > 0`, `Σ_{n≥1} F(x/n) sin(2πnθ) = πx(1/2-θ) - (1/4) cot(πθ) + (√x/2) Σ_{m≥1} Σ_{r≥0} [J₁(4π√(m(r+θ)x))/√(m(r+θ)) - J₁(4π√(m(r+1-θ)x))/√(m(r+1-θ))]`, with the double sum under hyperbolic summation. Proved is the identity after integration against a smooth function of `x` with compact support, and the identity at a point `x` with each term replaced by its mean over a short interval around `x`. The convergence of the double sum of the terms themselves is not proved. The sketch of the proof sets `Φ₀(1) = 1/2` for the sharp cutoff `Φ₀ = 1_{0<t≤1}`, so that `S_{θ,Φ₀}(x)` is the left side; the last theorem shows that this is needed at an integer `x`.

```lean
-- Entry.lean
noncomputable def entryTerm (θ : ℝ) (p : ℕ+ × ℕ) (x : ℝ) : ℝ :=
  √x / 2 * (J1 (4 * π * √(p.1 * (p.2 + θ) * x)) / √(p.1 * (p.2 + θ)) -
    J1 (4 * π * √(p.1 * (p.2 + 1 - θ) * x)) / √(p.1 * (p.2 + 1 - θ)))

theorem entry_distribution {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Summable (fun p : ℕ+ × ℕ => ∫ x in Ioi (0 : ℝ), φ x * entryTerm θ p x) ∧
    ∫ x in Ioi (0 : ℝ), φ x * lambertSum θ x =
      (∫ x in Ioi (0 : ℝ), φ x * (π * x * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ) : ℝ)) +
        ∑' p : ℕ+ × ℕ, ∫ x in Ioi (0 : ℝ), φ x * entryTerm θ p x

theorem entry_mean {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {x : ℝ} (hx : 0 < x) : ∃ δ : ℝ, 0 < δ ∧
    ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → (∀ t, δ ≤ |t| → ρ t = 0) → (∀ t, ρ (-t) = ρ t) →
      ∫ t, ρ t = 1 →
        Summable (fun p : ℕ+ × ℕ => ∫ t, ρ t * entryTerm θ p (x + t)) ∧
        lambertSum θ x = π * x * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ) +
          ∑' p : ℕ+ × ℕ, ∫ t, ρ t * entryTerm θ p (x + t)

theorem sharp_cutoff_at_integer :
    ∑' p : ℕ+ × ℕ+, Real.sin (2 * π * p.2 * (1 / 4)) *
        (if (p.1 * p.2 / 1 : ℝ) ≤ 1 then 1 else 0) = 1 ∧
      lambertSum (1 / 4) 1 = 1 / 2
```

## Theorem 6.8 (Broken-Lattice Completion Principle)

`𝔇_θ = Σ_{m,n≥1} sin(2πnθ) δ_{mn}` and `𝔇_θ^∨ = Σ_{m≥1} Σ_{r≥0} (δ_{m(r+θ)} - δ_{m(r+1-θ)})` satisfy `⟨𝔇_θ, Φ(·/X)⟩ = 𝓡_{θ,Φ}(X) + (X/2) ⟨𝔇_θ^∨, (𝒲Φ)(X·)⟩` for every Mellin-Schwartz function `Φ`.

```lean
-- Voronoi.lean
noncomputable def lambertDist (θ : ℝ) (u : ℝ → ℂ) : ℂ :=
  ∑' p : ℕ+ × ℕ+, (Real.sin (2 * π * p.2 * θ) : ℂ) * u (p.1 * p.2)

noncomputable def hurwitzDual (θ : ℝ) (u : ℝ → ℂ) : ℂ :=
  ∑' p : ℕ+ × ℕ, (u (p.1 * (p.2 + θ)) - u (p.1 * (p.2 + 1 - θ)))

theorem broken_lattice (h0 : 0 < θ) (h1 : θ < 1) (hX : 0 < X) {f : ℝ → ℂ}
    (hf : IsMellinSchwartz f) {c : ℂ} (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    lambertDist θ (fun t => f (t / X)) =
      (π * X * (1 / 2 - θ) * mellin f 1 - 1 / 4 * Real.cot (π * θ) * c) +
        X / 2 * hurwitzDual θ (fun t => weylHankel f (X * t))
```

## Lemma 6.9 (Gaussian-Laplace Weyl kernel)

For `G_λ(t) = e^{-λt}` with `Re λ > 0`, `(𝒲G_λ)(y) = (2π/λ) e^{-4π²y/λ}`.

```lean
-- Bessel.lean
theorem weylHankel_exp {l : ℂ} (hl : 0 < l.re) {y : ℝ} (hy : 0 ≤ y) :
    weylHankel (fun t => exp (-l * t)) y = 2 * π / l * exp (-4 * π ^ 2 * y / l)
```

## Lemma 6.10 (Radialization)

`RΦ(x) = Φ(|x|²)` on `ℝ²` and `EG(y) = 2G(ξ)` at `|ξ| = 2√y`; then `𝒲Φ = E ∘ 𝓕₂ ∘ R Φ` for every Mellin-Schwartz function `Φ`.

```lean
-- Bridge.lean
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

noncomputable def radialLift (f : ℝ → ℂ) (x : Plane) : ℂ := f (‖x‖ ^ 2)

theorem radialization {f : ℝ → ℂ} (hf : IsMellinSchwartz f) {y : ℝ} (hy : 0 ≤ y) {ξ : Plane}
    (hξ : ‖ξ‖ = 2 * √y) : weylHankel f y = 2 * 𝓕 (radialLift f) ξ
```

## Lemma 6.11 (Self-duality of the hyperbolic wall)

`σ(x) = sech(πx)` is its own Fourier transform.

```lean
-- Bridge.lean
noncomputable def wall (x : ℝ) : ℂ := (1 / Real.cosh (π * x) : ℝ)

theorem fourier_wall : 𝓕 wall = wall
```

## Lemma 6.12 (Mordell kernel)

`h(w;τ) = ∫ e^{πiτx² - 2πwx}/cosh(πx) dx` converges absolutely for `τ ∈ ℍ` and `w ∈ ℂ`, and is the pairing of `e^{πiτx² - 2πwx}` with `σ`.

```lean
-- Bridge.lean
noncomputable def mordellIntegrand (w τ : ℂ) (x : ℝ) : ℂ :=
  exp (π * I * τ * x ^ 2 - 2 * π * w * x) / cosh (π * x)

noncomputable def mordell (w τ : ℂ) : ℂ := ∫ x : ℝ, mordellIntegrand w τ x

theorem mordell_structure (w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (∃ C : ℝ, ∀ x : ℝ, ‖mordellIntegrand w τ x‖ ≤ C * Real.exp (-(π * τ.im / 2) * x ^ 2)) ∧
      Integrable (mordellIntegrand w τ) ∧
      mordell w τ = ∫ x : ℝ, exp (π * I * τ * x ^ 2 - 2 * π * w * x) * wall x
```

## Theorem 6.13 (Kernel-level bridge with scaling map)

Under `τ = iλ/π`, `w = iρ`, `y = ρ²/4`: (i) `h(iρ; iλ/π) = 𝓕₁[e^{-λx²} sech(πx)](ρ)`; (ii) `(𝒲G_λ)(ρ²/4) = (2π/λ) e^{-π²ρ²/λ} = 2 𝓕₂[e^{-λ|x|²}](ξ)` at `|ξ| = ρ`.

```lean
-- Bridge.lean
theorem kernel_bridge_mordell {l : ℂ} (hl : 0 < l.re) (ρ : ℝ) :
    0 < (I * l / π).im ∧
      mordell (I * ρ) (I * l / π) = 𝓕 (fun x : ℝ => exp (-l * x ^ 2) * wall x) ρ

theorem kernel_bridge_weyl {l : ℂ} (hl : 0 < l.re) {ρ : ℝ} {ξ : Plane} (hξ : ‖ξ‖ = ρ) :
    weylHankel (fun t => exp (-l * t)) (ρ ^ 2 / 4) = 2 * π / l * exp (-π ^ 2 * ρ ^ 2 / l) ∧
      2 * π / l * exp (-π ^ 2 * ρ ^ 2 / l) =
        2 * 𝓕 (fun x : Plane => exp (-l * ‖x‖ ^ 2)) ξ
```
