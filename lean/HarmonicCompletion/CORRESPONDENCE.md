# Research Note: The Transformer as Harmonic Completion Solver: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`harmonic-completion-solver`](https://github.com/johnzfitch/harmonic-completion-solver). `README.md` in this
folder says where the two differ.

## Section 1, equation (2), the decomposition

A harmonic Maass form of weight `k` decomposes as `F̂ = f + g*` with `f` holomorphic and `g*(τ) = c_k ∫_{-τ̄}^{i∞} conj(g(-z̄)) (z+τ)^{-k} dz`, `c_k = (2i)^{k-1}`. The integral is `eichler` and the sum is `completion` in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md), where a harmonic Maass form is `IsHarmonicMaass`. The theorem takes a harmonic Maass form as the starting point and finds the two parts. The last theorem adds that `f` is a mock modular form of weight `k` with the shadow `g` if `g` is bounded at the cusps and `k > 1`.

```lean
-- Decomposition.lean
theorem shadow_holomorphic (h : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F upperHalfPlaneSet)
    (hh : ∀ τ : ℂ, 0 < τ.im → laplacian k F τ = 0) :
    DifferentiableOn ℂ (fun τ => -xi k F τ) upperHalfPlaneSet

theorem xi_act (γ : SL(2, ℤ)) {c : ℂ} (hF : DifferentiableOn ℝ F upperHalfPlaneSet)
    (h : ∀ τ : ℂ, 0 < τ.im → F (act γ τ) = c * den γ τ ^ (k : ℂ) * F τ) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k F (act γ τ) = conj c * den γ τ ^ ((2 - k : ℝ) : ℂ) * xi k F τ

theorem harmonicMaass_decomposes (hF : IsHarmonicMaass k ν Γ F) :
    DifferentiableOn ℂ (fun τ => -xi k F τ) upperHalfPlaneSet ∧
    (∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
      -xi k F (act γ τ) = conj (ν γ) * den γ τ ^ ((2 - k : ℝ) : ℂ) * -xi k F τ) ∧
    ((∃ C r : ℝ, 1 < k + r ∧ ∀ τ : ℂ, 1 ≤ τ.im → ‖xi k F τ‖ ≤ C * τ.im ^ (-r)) →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
        ∀ τ : ℂ, 0 < τ.im → F τ = completion k f (fun τ => -xi k F τ) τ)

theorem harmonicMaass_isMock [Γ.FiniteIndex] (hF : IsHarmonicMaass k ν Γ F)
    (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1)
    (hb : ∀ A : SL(2, ℤ), ∃ C Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
      ‖atCusp (2 - k) (fun τ => -xi k F τ) A τ‖ ≤ C)
    (hc : 1 < k ∨ ∀ A : SL(2, ℤ), ∀ ε > 0, ∃ Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
      ‖atCusp (2 - k) (fun τ => -xi k F τ) A τ‖ ≤ ε) :
    IsModular (2 - k) (fun γ => conj (ν γ)) Γ (fun τ => -xi k F τ) ∧
      ∃ f : ℂ → ℂ, IsMock k ν Γ f (fun τ => -xi k F τ) ∧
        ∀ τ : ℂ, 0 < τ.im → F τ = completion k f (fun τ => -xi k F τ) τ
```

## Section 1, the text after equation (2)

When that integral converges, `F̂` determines both parts: `g = -ξ_k F̂`, and then `f = F̂ - g*`.

```lean
-- Decomposition.lean
theorem parts_of_completion (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hg : ShadowDecay k g)
    {τ : ℂ} (hτ : 0 < τ.im) :
    g τ = -xi k (completion k f g) τ ∧
      f τ = completion k f g τ - eichler k (fun w => -xi k (completion k f g) w) τ

theorem completion_unique {f' g' : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hf' : DifferentiableOn ℂ f' upperHalfPlaneSet) (hg : ShadowDecay k g)
    (hg' : ShadowDecay k g')
    (h : ∀ τ : ℂ, 0 < τ.im → completion k f g τ = completion k f' g' τ) :
    (∀ τ : ℂ, 0 < τ.im → g τ = g' τ) ∧ ∀ τ : ℂ, 0 < τ.im → f τ = f' τ
```

## Section 2.1, equations (3) and (4)

Attention is `out(ℓ) = ∑_j K_attn(ℓ,j) v_j`, and the discretized Eichler integral is `𝒢(τ) = c_k ∑_j (τ_j+τ)^{-k} g_j Δτ_j`. Both are kernel-weighted sums. Summed over all sessions, (4) discretizes the integral over the whole axis, the session period integral, while the path of `g*` starts at the evaluation point. The integral over the whole axis is `axisIntegral k g 0 y` in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md), where the error bound for cusp forms is `trapezoid_convergence`, and the path is the subject of `axisIntegral_eq_cocycle`, `eichler_axis` and `defect_S`. In [`ClassicalFoundations`](../ClassicalFoundations/CORRESPONDENCE.md): `session_period_integral`.

```lean
-- SharedForm.lean
def kernelSum {L : Type*} (K : L → ι → ℂ) (v : ι → V) (l : L) : V := ∑ j, K l j • v j

noncomputable def eichlerSum (k : ℝ) (t dt : ι → ℂ) (g : ι → V) (τ : ℂ) : V :=
  ck k • ∑ j, ((t j + τ) ^ (-(k : ℂ)) * dt j) • g j

theorem eichlerSum_eq_kernelSum (k : ℝ) (t dt : ι → ℂ) (g : ι → V) :
    eichlerSum k t dt g =
      kernelSum (fun τ j => ck k * ((t j + τ) ^ (-(k : ℂ)) * dt j)) g

theorem eichlerSum_axis (k : ℝ) (g : ℂ → ℂ) {M : ℕ} {r : ℕ → ℝ} (hr : ∀ j ≤ M, 0 < r j) {y : ℝ}
    (hy : 0 < y) :
    eichlerSum k (fun j : Fin (M + 1) => r j * I) (fun j => trapWeight M r j * I)
      (fun j => conj (g (r j * I))) (y * I) = ck k * trapSum M r (eF k k g y)

theorem integrableOn_axis {k : ℝ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {ν : SL(2, ℤ) → ℂ}
    {g : ℂ → ℂ} (h : IsModular (2 - k) ν Γ g) (hc : IsCuspForm (2 - k) ν Γ g ∨ 1 < k) {y : ℝ}
    (hy : 0 < y) : IntegrableOn (eF k k g y) (Ioi 0)

theorem eichlerSum_discretizes {k : ℝ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {ν : SL(2, ℤ) → ℂ}
    {g : ℂ → ℂ} (h : IsModular (2 - k) ν Γ g) (hc : IsCuspForm (2 - k) ν Γ g ∨ 1 < k) {y : ℝ}
    (hy : 0 < y) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∃ Y₀ : ℝ, ∀ ε ∈ Ioc 0 ε₀, ∀ Y ≥ Y₀, ∃ δ > 0, ∀ (M : ℕ) (r : ℕ → ℝ),
      IsMesh M r ε Y δ →
        ‖eichlerSum k (fun j : Fin (M + 1) => r j * I) (fun j => trapWeight M r j * I)
          (fun j => conj (g (r j * I))) (y * I) - axisIntegral k g 0 y‖ ≤ η
```

## Section 2.2

`ξ_k(F̂) = -g`. The operator annihilates `f`, and it gives `ξ_k(g*) = -g`. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `xi_completion`, `xi_holo`, `xi_eichler`.

## Section 2.3, the symbol and the eigenvalues

For `k > 0` the symbol `σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)` is strictly decreasing in `|ξ|`, and the eigenvalues of the compression to a bounded interval are simple, `σ_0 > σ_1 > ⋯`. In [`EichlerKernel`](../EichlerKernel/CORRESPONDENCE.md): `symb_lt_symb`, `symb_strictAntiOn`, `sigma_strictAnti`, `eigenspace_line`.

## Section 2.3, the lowest-weight vector

The model of the weight-`k` discrete series is `A²_k(ℍ)`, `k > 1`, with the action `(cτ+d)^{-k} F((aτ+b)/(cτ+d))`. Its lowest-weight vector is `v = (τ+i)^{-k}`, the function `kerF k 1` of [`ClassicalFoundations`](../ClassicalFoundations/CORRESPONDENCE.md). It has weight `k` under the rotations, it is annihilated by the operator that lowers the weight by `2`, and up to a factor it is the only holomorphic function with this property.

```lean
-- LowestWeight.lean
noncomputable def derAct (k : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (X 0 1 + (X 0 0 - X 1 1) * τ - X 1 0 * τ ^ 2) * deriv F τ - k * (X 1 0 * τ + X 1 1) * F τ

theorem hasDerivAt_slashR (k : ℝ) (hF : DifferentiableAt ℂ F τ) {a b c d : ℝ → ℝ}
    {a' b' c' d' : ℝ} (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) (hc : HasDerivAt c c' 0)
    (hd : HasDerivAt d d' 0) (a0 : a 0 = 1) (b0 : b 0 = 0) (c0 : c 0 = 0) (d0 : d 0 = 1) :
    HasDerivAt (fun t => slashR k (a t) (b t) (c t) (d t) F τ)
      (derAct k !![(a' : ℂ), b'; c', d'] F τ) 0

def rotGen : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

noncomputable def lowerGen : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, I / 2; I / 2, -1 / 2]

noncomputable def raiseGen : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, -I / 2; -I / 2, -1 / 2]

theorem derAct_comm (k : ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hτ : 0 < τ.im) :
    derAct k X (derAct k Y F) τ - derAct k Y (derAct k X F) τ = derAct k (Y * X - X * Y) F τ

theorem weight_shift {m : ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (h : ∀ τ : ℂ, 0 < τ.im → derAct k rotGen F τ = m * F τ) (hτ : 0 < τ.im) :
    derAct k rotGen (derAct k lowerGen F) τ = (m - 2) * derAct k lowerGen F τ ∧
      derAct k rotGen (derAct k raiseGen F) τ = (m + 2) * derAct k raiseGen F τ

theorem lowest_weight (k : ℝ) :
    (∀ τ : ℂ, 0 < τ.im → derAct k rotGen (kerF k 1) τ = k * kerF k 1 τ) ∧
    (∀ τ : ℂ, 0 < τ.im → derAct k lowerGen (kerF k 1) τ = 0) ∧
    ∀ F : ℂ → ℂ, DifferentiableOn ℂ F upperHalfPlaneSet →
      (∀ τ : ℂ, 0 < τ.im → derAct k lowerGen F τ = 0) →
      ∃ c : ℂ, ∀ τ : ℂ, 0 < τ.im → F τ = c * kerF k 1 τ

theorem lowest_rotation (k : ℝ) {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ < Real.pi) (hτ : 0 < τ.im) :
    slashR k (Real.cos θ) (-Real.sin θ) (Real.sin θ) (Real.cos θ) (kerF k 1) τ =
      exp (-(k * θ) * I) * kerF k 1 τ
```

## Section 2.3, the dilation spectral density

For `k > 1` the symbol is, up to a constant factor, the dilation spectral density of the lowest-weight vector of the weight-`k` discrete series of `SL(2,ℝ)`. The dilations are `(π_u F)(τ) = e^{ku/2} F(e^u τ)`, `bergDil` in [`ClassicalFoundations`](../ClassicalFoundations/CORRESPONDENCE.md), where it is proved that they are isometries of `A²_k(ℍ)`. `⟨v, π_u v⟩` is the Fourier transform of the measure `C σ̂(ξ) dξ/2π`, `C = 4π 2^{-k}/(k-1)`, and of no other finite measure.

```lean
-- LowestWeight.lean
theorem bergDil_eq_slashR (k u : ℝ) (F : ℂ → ℂ) (τ : ℂ) :
    bergDil k u F τ = slashR k (Real.exp (u / 2)) 0 0 (Real.exp (-(u / 2))) F τ

theorem bergDil_add (k u u' : ℝ) (F : ℂ → ℂ) :
    bergDil k (u + u') F = bergDil k u (bergDil k u' F)

noncomputable def lowestCoeff (k u : ℝ) : ℂ :=
  ∫ τ, conj (kerF k 1 τ) * bergDil k u (kerF k 1) τ ∂bergMeasure k

noncomputable def spectralMeasure (k : ℝ) : Measure ℝ :=
  volume.withDensity fun ξ => ENNReal.ofReal (bergC k * symb k ξ / (2 * Real.pi))

theorem lowest_weight_spectral_density (hk : 1 < k) :
    (∀ μ : Measure ℝ, IsFiniteMeasure μ →
      ((∀ u : ℝ, lowestCoeff k u = ∫ ξ : ℝ, exp (u * ξ * I) ∂μ) ↔ μ = spectralMeasure k)) ∧
    bergNormSq k (kerF k 1) = bergC k * 2 ^ (-k) ∧
    ∀ ξ, symb k ξ = ‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k ∧ 0 < symb k ξ
```

## Section 2.4

`|e^{iωx}| = 1` on `ℝ`, and for `ω > 0` the function `e^{iωz}` is bounded on the upper half-plane. In [`MeasureDeformation`](../MeasureDeformation/CORRESPONDENCE.md): `rope_inner`, `rope_freq_pos`. The inner-outer factorization is not formalized.

## Section 2.5, the Bergman kernel

For `k > 1` the Eichler kernel `(y+y')^{-k}` is, up to a constant, the weight-`k` Bergman kernel on `ℍ` restricted to the imaginary axis. `InBergman k F` (from [`ClassicalFoundations`](../ClassicalFoundations/CORRESPONDENCE.md)) says that `F` is holomorphic on the upper half-plane and `∫ |F|² (Im z)^{k-2} dx dy < ∞`.

```lean
-- Bergman.lean
noncomputable def bergKer (k : ℝ) (z w : ℂ) : ℂ :=
  (((k - 1) / (4 * Real.pi) : ℝ) : ℂ) * ((z - conj w) / (2 * I)) ^ (-(k : ℂ))

theorem bergKer_inBergman (hk : 1 < k) (hw : 0 < w.im) : InBergman k fun z => bergKer k z w

theorem bergKer_reproduces (hk : 1 < k) (hF : InBergman k F) (hw : 0 < w.im) :
    ∫ z, conj (bergKer k z w) * F z ∂bergMeasure k = F w

theorem bergKer_unique (hk : 1 < k) {K' : ℂ → ℂ → ℂ}
    (h1 : ∀ w : ℂ, 0 < w.im → InBergman k fun z => K' z w)
    (h2 : ∀ F, InBergman k F → ∀ w : ℂ, 0 < w.im →
      ∫ z, conj (K' z w) * F z ∂bergMeasure k = F w) (hz : 0 < z.im) (hw : 0 < w.im) :
    K' z w = bergKer k z w

theorem bergKer_conj (hz : 0 < z.im) (hw : 0 < w.im) (k : ℝ) :
    conj (bergKer k z w) = bergKer k w z

theorem bergKer_axis (k : ℝ) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    bergKer k (y * I) (y' * I) =
      (((k - 1) / (4 * Real.pi) * 2 ^ k * (y + y') ^ (-k) : ℝ) : ℂ)
```

## Section 2.5, `L_k` and `Δ_k`

`L_k` is `Δ_k` acting on functions of `y` alone. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `laplacian_of_im`. In [`ClassicalFoundations`](../ClassicalFoundations/CORRESPONDENCE.md): `restriction_identity`.

## Section 2.5, the extension and its cocycle

The Wiener filter extends to a holomorphic function on `ℍ`, and its modularity defect is a parabolic cocycle. That cocycle is a coboundary, so the reconstruction has the zero shadow. In [`ClassicalFoundations`](../ClassicalFoundations/CORRESPONDENCE.md): `extension_axis`, `extension_differentiableOn`, `extension_unique`, `defect_mul`, `defect_mem_module`, `defect_mem_bergman`, `shadow_of_extension_eq_zero`. New here are the filter itself, whose reconstruction has the form used there, and the zero shadow for forms that are not cusp forms.

```lean
-- Reconstruction.lean
noncomputable def wienerCoeff [DecidableEq ι] (k l : ℝ) (y : ι → ℝ) (F : ι → ℂ) : ι → ℂ :=
  Matrix.mulVec
    ((Matrix.of fun i j => (((y i + y j) ^ (-k) : ℝ) : ℂ)) + (l : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ F

theorem wiener_filter [DecidableEq ι] (hk : 0 < k) {l : ℝ} (hl : 0 ≤ l) (hy : ∀ j, 0 < y j)
    (hinj : Function.Injective y) (F : ι → ℂ) (i : ι) :
    reconstruction k (wienerCoeff k l y F) y (y i) + l * wienerCoeff k l y F i = F i

theorem shadow_eq_zero_of_cocycle_eq_defect [Γ.FiniteIndex] (hk : 0 < k) (hy : ∀ j, 0 < y j)
    (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k)
    (h : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = defect k ν α y γ τ) :
    (∀ τ : ℂ, 0 < τ.im → g τ = 0) ∧ ∀ τ : ℂ, 0 < τ.im → extension k α y τ = 0
```

## Section 2.5, the prescribed shadow

The shadow `g ∈ M_{2-k}` is prescribed, with `k ≤ 2`, since `M_{2-k} = 0` for `k > 2`. For `k = 3/2` there is a form in it that vanishes nowhere, for every level `N`.

```lean
-- ShadowWeight.lean
theorem modular_eq_zero_of_neg_weight [Γ.FiniteIndex] (hw : w < 0) (h : IsModular w ν Γ g) :
    ∀ τ : ℂ, 0 < τ.im → g τ = 0

theorem shadow_eq_zero_of_two_lt [Γ.FiniteIndex] (hk : 2 < k)
    (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g) :
    (∀ τ : ℂ, 0 < τ.im → g τ = 0) ∧
      ∀ f : ℂ → ℂ, ∀ τ : ℂ, 0 < τ.im → completion k f g τ = f τ

theorem exists_shadow_three_halves {N : ℕ} (hN : 0 < N) : ∃ (ν : SL(2, ℤ) → ℂ) (g : ℂ → ℂ),
    IsCuspForm (2 - 3 / 2) (fun γ => conj (ν γ)) (CongruenceSubgroup.Gamma0 N) g ∧
      ∀ τ : ℂ, 0 < τ.im → g τ ≠ 0
```

## Section 2.5, the completion

For every `g ∈ M_{2-k}` the completion `F̂ = f̂* + g*` is harmonic. For `f̂* ≠ 0` it is never a harmonic Maass form, because its residual modularity defect does not vanish. In [`ClassicalFoundations`](../ClassicalFoundations/CORRESPONDENCE.md): `completion_harmonic`, `completion_defect_T`, `completion_not_isHarmonicMaass`. The first theorem below says that `F̂` is a harmonic Maass form exactly when the residual defect vanishes, and the second that this happens only if `f̂* = 0` and `g = 0`. The last one is the statement for the Wiener filter.

```lean
-- Reconstruction.lean
lemma stripGrowth_of_polyGrowth (hp : PolyGrowth p) (k : ℝ) : StripGrowth k p

theorem completion_isHarmonicMaass_iff [Γ.FiniteIndex] (hk : 0 ≤ k) (hy : ∀ j, 0 < y j)
    (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) :
    IsHarmonicMaass k ν Γ (completion k (extension k α y) g) ↔ ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
      slash k ν (completion k (extension k α y) g) γ τ -
        completion k (extension k α y) g τ = 0

theorem completion_isHarmonicMaass_iff_zero [Γ.FiniteIndex] (hk : 0 < k) (hy : ∀ j, 0 < y j)
    (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) :
    IsHarmonicMaass k ν Γ (completion k (extension k α y) g) ↔
      (∀ τ : ℂ, 0 < τ.im → extension k α y τ = 0) ∧ ∀ τ : ℂ, 0 < τ.im → g τ = 0

theorem wiener_completion [DecidableEq ι] [Γ.FiniteIndex] (hk : 1 < k) {l : ℝ} (hl : 0 ≤ l)
    (hy : ∀ j, 0 < y j) (hinj : Function.Injective y) {F : ι → ℂ} (hF : F ≠ 0)
    (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g) :
    (∀ τ : ℂ, 0 < τ.im →
      laplacian k (completion k (extension k (wienerCoeff k l y F) y) g) τ = 0) ∧
    ¬ IsHarmonicMaass k ν Γ (completion k (extension k (wienerCoeff k l y F) y) g)
```

## Hypothesis 3.1 (Layer-wise harmonicity)

The norm `‖Δ_k x^{(l)}‖` decreases monotonically with the layer `l`. The residual stream converges toward `Δ_k F̂ = 0`. This is an empirical statement about trained models and is not proved. The definition is the condition on a table of activations that the experiment of Section 5 checks, with `Δ_disc^κ` in place of `Δ_k`.

```lean
-- Experiment.lean
noncomputable def discNorm (κ : ℝ) (n : ℕ) (x : ℤ → E) : ℝ :=
  √(∑ j ∈ Finset.Ioo (0 : ℤ) n, ‖discOp κ x j‖ ^ 2)

theorem discNorm_eq_zero_iff (κ : ℝ) (n : ℕ) (x : ℤ → E) :
    discNorm κ n x = 0 ↔ ∀ j : ℤ, 0 < j → j < n → discOp κ x j = 0

def LayerwiseHarmonicity (κ : ℝ) (n N : ℕ) (x : ℕ → ℤ → E) : Prop :=
  StrictAntiOn (fun l => discNorm κ n (x l)) (Iic N)
```

## Section 3.2, the maximum principle

If a function `u` of `y` alone satisfies `L_k u = 0` on an interval, then `max |u|` occurs at an endpoint. Position 0 is one of the two endpoints; that it is the one that carries the maximum is a prediction, not a consequence.

```lean
-- MaximumPrinciple.lean
noncomputable def recencyOpV (k : ℝ) (u' : ℝ → E) (y : ℝ) : E :=
  -y ^ (2 - k) • deriv (fun z => z ^ k • u' z) y

theorem recencyOpV_eq (k : ℝ) (u' : ℝ → ℝ) (y : ℝ) : recencyOpV k u' y = recencyOp k u' y

theorem recencyOpV_eq_zero_iff {k y : ℝ} (hy : 0 < y) (u' : ℝ → E) :
    recencyOpV k u' y = 0 ↔ deriv (fun z => z ^ k • u' z) y = 0

structure IsRecencyHarmonic (k ε Y : ℝ) (u u' : ℝ → E) : Prop where
  cont : ContinuousOn u (Icc ε Y)
  deriv : ∀ y ∈ Ioo ε Y, HasDerivAt u (u' y) y
  diff : ∀ y ∈ Ioo ε Y, DifferentiableAt ℝ u' y
  eq_zero : ∀ y ∈ Ioo ε Y, recencyOpV k u' y = 0

theorem harmonic_segment (hε : 0 < ε) (hY : ε < Y) {u u' : ℝ → E}
    (h : IsRecencyHarmonic k ε Y u u') {y : ℝ} (hy : y ∈ Icc ε Y) :
    u y = (1 - frac k ε Y y) • u ε + frac k ε Y y • u Y

theorem harmonic_norm_le (hε : 0 < ε) (hY : ε < Y) {u u' : ℝ → E}
    (h : IsRecencyHarmonic k ε Y u u') {y : ℝ} (hy : y ∈ Icc ε Y) :
    ‖u y‖ ≤ max ‖u ε‖ ‖u Y‖

theorem harmonic_norm_lt [StrictConvexSpace ℝ E] (hε : 0 < ε) (hY : ε < Y) {u u' : ℝ → E}
    (h : IsRecencyHarmonic k ε Y u u') (hne : u ε ≠ u Y) {y : ℝ} (hy : y ∈ Ioo ε Y) :
    ‖u y‖ < max ‖u ε‖ ‖u Y‖

theorem either_end (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    (∃ u u' : ℝ → ℝ, IsRecencyHarmonic k ε Y u u' ∧ (∀ y ∈ Icc ε Y, 0 < u y) ∧
      ∀ y ∈ Ioc ε Y, u y < u ε) ∧
    ∃ u u' : ℝ → ℝ, IsRecencyHarmonic k ε Y u u' ∧ (∀ y ∈ Icc ε Y, 0 < u y) ∧
      ∀ y ∈ Ico ε Y, u y < u Y
```

## Hypothesis 3.2 (Attention sink)

`‖x_0^{(l)}‖ > max_{j>0} ‖x_j^{(l)}‖` for a majority of layers `l`. This is an empirical statement about trained models and is not proved. The definition is the condition on a table of activations.

```lean
-- Experiment.lean
def AttentionSink (n N : ℕ) (x : ℕ → ℤ → E) : Prop :=
  N + 1 < 2 * ((Finset.range (N + 1)).filter
    fun l => ∀ j : ℤ, 0 < j → j ≤ n → ‖x l j‖ < ‖x l 0‖).card
```

## Section 5, step 3, the operator in positions

With `y = e^{-α(n-j)}`, so that the last position `n` is the newest, `α² L_k` acts on functions of `j` as `-∂_j² + κ ∂_j` with `κ = (1-k)α`. The second theorem is for the positions counted from the newest unit, `y = e^{-αj}`, where the sign of `κ` is the opposite.

```lean
-- Positions.lean
theorem recencyOp_position_oldest {u u' : ℝ → ℝ} {u'' : ℝ} (k α N j : ℝ)
    (h1 : ∀ᶠ y in 𝓝 (Real.exp (-α * (N - j))), HasDerivAt u (u' y) y)
    (h2 : HasDerivAt u' u'' (Real.exp (-α * (N - j)))) :
    α ^ 2 * recencyOp k u' (Real.exp (-α * (N - j))) =
      -deriv (deriv fun j => u (Real.exp (-α * (N - j)))) j +
        -((k - 1) * α) * deriv (fun j => u (Real.exp (-α * (N - j)))) j

theorem recencyOp_position {u u' : ℝ → ℝ} {u'' : ℝ} (k α j : ℝ)
    (h1 : ∀ᶠ y in 𝓝 (Real.exp (-α * j)), HasDerivAt u (u' y) y)
    (h2 : HasDerivAt u' u'' (Real.exp (-α * j))) :
    α ^ 2 * recencyOp k u' (Real.exp (-α * j)) =
      -deriv (deriv fun j => u (Real.exp (-α * j))) j +
        (k - 1) * α * deriv (fun j => u (Real.exp (-α * j))) j
```

## Section 5, step 3, the discrete operator

`Δ_disc^κ x_j = -(x_{j+1} - 2x_j + x_{j-1}) + (κ/2)(x_{j+1} - x_{j-1})`. Second differences alone are the case `κ = 0`, that is `k = 1`. The other theorems are not in the note: the discrete operator approximates `α² L_k` for `α → 0`, the solutions of the discrete equation, the sign of `k-1` that belongs to a profile decaying from position 0, and the residual that the discrete operator leaves on an exact solution. In `discOp_consistent` and `stencil_step` the orientation of the note is the case of a negative `α`.

```lean
-- Positions.lean
noncomputable def discOp (κ : ℝ) (x : ℤ → E) (j : ℤ) : E :=
  -(x (j + 1) - (2 : ℝ) • x j + x (j - 1)) + (κ / 2) • (x (j + 1) - x (j - 1))

theorem discOp_zero (x : ℤ → E) (j : ℤ) {k α : ℝ} (hα : α ≠ 0) :
    discOp 0 x j = -(x (j + 1) - (2 : ℝ) • x j + x (j - 1)) ∧ ((k - 1) * α = 0 ↔ k = 1)

theorem discOp_consistent {u u' : ℝ → ℝ} {u'' y : ℝ} (k : ℝ) (hy : 0 < y)
    (h1 : ∀ᶠ z in 𝓝 y, HasDerivAt u (u' z) z) (h2 : HasDerivAt u' u'' y) :
    Tendsto (fun α : ℝ =>
      discOp ((k - 1) * α) (fun j : ℤ => u (y * Real.exp (-α * j))) 0 / α ^ 2)
      (𝓝[≠] 0) (𝓝 (recencyOp k u' y))

noncomputable def ratio (κ : ℝ) : ℝ := (2 + κ) / (2 - κ)

theorem discOp_eq_zero_iff {κ : ℝ} (h0 : κ ≠ 0) (h2 : κ ≠ 2) (h2' : κ ≠ -2) (n : ℕ) (x : ℤ → E) :
    (∀ j : ℤ, 0 < j → j < n → discOp κ x j = 0) ↔
      ∃ A B : E, ∀ j : ℕ, j ≤ n → x j = A + ratio κ ^ j • B

theorem ratio_lt_one_iff {k α : ℝ} (hα : 0 < α) (h : |(k - 1) * α| < 2) :
    (ratio ((k - 1) * α) < 1 ↔ k < 1) ∧ (ratio (-((k - 1) * α)) < 1 ↔ 1 < k)
```

```lean
-- Experiment.lean
theorem stencil_step {k α : ℝ} (hμ : (k - 1) * α ≠ 0) (A B : ℝ) :
    (∀ j : ℤ, A + B * Real.exp (-α * j) ^ (1 - k) = A + B * Real.exp ((k - 1) * α * j)) ∧
    (∀ j : ℤ, discOp (2 * Real.tanh ((k - 1) * α / 2))
      (fun j : ℤ => A + B * Real.exp ((k - 1) * α * j)) j = 0) ∧
    (∀ j : ℤ, discOp ((k - 1) * α) (fun j : ℤ => A + B * Real.exp ((k - 1) * α * j)) j =
      B * ((k - 1) * α * Real.sinh ((k - 1) * α) - 2 * (Real.cosh ((k - 1) * α) - 1)) *
        Real.exp ((k - 1) * α * j)) ∧
    0 < (k - 1) * α * Real.sinh ((k - 1) * α) - 2 * (Real.cosh ((k - 1) * α) - 1)
```

## Section 5, step 3, the fit

Fit one `κ` per model by least squares over all layers. The sum of the squares has exactly one minimum, unless `x_{j+1} = x_{j-1}` for all layers and all interior positions.

```lean
-- Fit.lean
noncomputable def fitLoss (κ : ℝ) (n N : ℕ) (x : ℕ → ℤ → E) : ℝ :=
  ∑ l ∈ Finset.range (N + 1), discNorm κ n (x l) ^ 2

noncomputable def fitS (n N : ℕ) (x : ℕ → ℤ → E) : ℝ :=
  ∑ l ∈ Finset.range (N + 1), ∑ j ∈ Finset.Ioo (0 : ℤ) n, ‖x l (j + 1) - x l (j - 1)‖ ^ 2

noncomputable def fitP (n N : ℕ) (x : ℕ → ℤ → E) : ℝ :=
  ∑ l ∈ Finset.range (N + 1), ∑ j ∈ Finset.Ioo (0 : ℤ) n,
    ⟪x l (j + 1) - (2 : ℝ) • x l j + x l (j - 1), x l (j + 1) - x l (j - 1)⟫_ℝ

lemma fitLoss_eq (κ : ℝ) (n N : ℕ) (x : ℕ → ℤ → E) :
    fitLoss κ n N x = fitLoss 0 n N x - κ * fitP n N x + κ ^ 2 / 4 * fitS n N x

theorem least_squares {n N : ℕ} {x : ℕ → ℤ → E}
    (h : ∃ l ≤ N, ∃ j : ℤ, 0 < j ∧ j < n ∧ x l (j + 1) ≠ x l (j - 1)) (κ : ℝ) :
    (∀ κ', fitLoss κ n N x ≤ fitLoss κ' n N x) ↔ κ = 2 * fitP n N x / fitS n N x
```

## Section 5, "Falsification"

If `‖Δ_disc^κ x^{(ℓ)}‖`, at the fitted `κ`, increases with the layer, the harmonicity prediction fails (`increase_refutes`). If in at least half of the layers the norm at position 0 is not the largest, Hypothesis 3.2 fails. This does not refute harmonicity (`harmonicity_not_sink`, and at the fitted `κ` `harmonicity_not_sink_fitted`): for `|κ| < 2` the solution `x_j = (1 + ∑_{i<j} ρ^i) v`, `ρ = (2+κ)/(2-κ)`, has its smallest norm at position 0. That there is a positive solution that increases from position 0 is `disc_either_end`; the formula is in its proof (`discOp_geo`). For `|κ| ≤ 2` the equation `Δ_disc^κ x = 0` does exclude a norm that is larger at an interior position than at both ends (`interior_max_refutes`), since it makes `x_j` the average of `x_{j±1}` with the weights `1/2 ∓ κ/4` (`discOp_eq_zero_iff_avg`). The other theorems are not in the note: the condition `|κ| ≤ 2` is necessary, and an interior maximum bounds `‖Δ_disc^κ x‖` from below.

```lean
-- Experiment.lean
theorem increase_refutes {κ : ℝ} {n N : ℕ} {x : ℕ → ℤ → E} {l l' : ℕ} (hl : l < l') (hl' : l' ≤ N)
    (h : discNorm κ n (x l) ≤ discNorm κ n (x l')) : ¬ LayerwiseHarmonicity κ n N x

theorem harmonicity_not_sink {κ : ℝ} (h : |κ| < 2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : ℕ → ℤ → ℝ, Tendsto (fun l => discNorm κ n (x l)) atTop (𝓝 0) ∧
      (∃ x' : ℤ → ℝ, (∀ j, discOp κ x' j = 0) ∧
        ∀ j, Tendsto (fun l => x l j) atTop (𝓝 (x' j))) ∧
      (∀ l, ∀ j : ℤ, 0 < j → |x l 0| < |x l j|) ∧
      ∀ N, LayerwiseHarmonicity κ n N x ∧ ¬ AttentionSink n N x

theorem sink_not_harmonicity {κ : ℝ} (h : |κ| < 2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : ℕ → ℤ → ℝ, StrictMono (fun l => discNorm κ n (x l)) ∧
      ∀ N, AttentionSink n N x ∧ (1 ≤ N → ¬ LayerwiseHarmonicity κ n N x)

theorem interior_max_refutes {κ : ℝ} (h : |κ| ≤ 2) {n : ℕ} {x : ℤ → E} {j : ℤ} (h0 : 0 < j)
    (hj : j < n) (hmax : max ‖x 0‖ ‖x n‖ < ‖x j‖) : 0 < discNorm κ n x

theorem interior_max_bound {κ : ℝ} (h : |κ| ≤ 2) {n : ℕ} {x : ℤ → E} {j : ℤ} (h0 : 0 ≤ j)
    (hj : j ≤ n) : ‖x j‖ ≤ max ‖x 0‖ ‖x n‖ + (n : ℝ) ^ 2 / 2 * discNorm κ n x

theorem interior_max_refutes_convergence {κ : ℝ} (h : |κ| ≤ 2) {n : ℕ} {x : ℕ → ℤ → E} {δ : ℝ}
    (hδ : 0 < δ) (hmax : ∃ᶠ l in atTop, ∃ j : ℤ, 0 ≤ j ∧ j ≤ n ∧
      max ‖x l 0‖ ‖x l n‖ + δ ≤ ‖x l j‖) :
    ¬ Tendsto (fun l => discNorm κ n (x l)) atTop (𝓝 0)
```

```lean
-- Fit.lean
theorem harmonicity_not_sink_fitted {κ : ℝ} (h : |κ| < 2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : ℕ → ℤ → EuclideanSpace ℝ (Fin 2),
      (∀ N κ', (∀ κ'', fitLoss κ' n N x ≤ fitLoss κ'' n N x) ↔ κ' = κ) ∧
      Tendsto (fun l => discNorm κ n (x l)) atTop (𝓝 0) ∧
      (∃ x' : ℤ → EuclideanSpace ℝ (Fin 2), (∀ j, discOp κ x' j = 0) ∧
        ∀ j, Tendsto (fun l => x l j) atTop (𝓝 (x' j))) ∧
      (∀ l, ∀ j : ℤ, 0 < j → ‖x l 0‖ < ‖x l j‖) ∧
      ∀ N, LayerwiseHarmonicity κ n N x ∧ ¬ AttentionSink n N x
```

```lean
-- Positions.lean
lemma discOp_eq_zero_iff_avg (κ : ℝ) (x : ℤ → E) (j : ℤ) :
    discOp κ x j = 0 ↔ x j = (1 / 2 - κ / 4) • x (j + 1) + (1 / 2 + κ / 4) • x (j - 1)

theorem disc_max_principle {κ : ℝ} (h : |κ| ≤ 2) {n : ℕ} {x : ℤ → E}
    (hx : ∀ j : ℤ, 0 < j → j < n → discOp κ x j = 0) {j : ℤ} (h0 : 0 ≤ j) (hj : j ≤ n) :
    ‖x j‖ ≤ max ‖x 0‖ ‖x n‖

theorem disc_max_principle_error {κ : ℝ} (h : |κ| ≤ 2) {n : ℕ} {x : ℤ → E} {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ j : ℤ, 0 < j → j < n → ‖discOp κ x j‖ ≤ r) {j : ℤ} (h0 : 0 ≤ j) (hj : j ≤ n) :
    ‖x j‖ ≤ max ‖x 0‖ ‖x n‖ + (n : ℝ) ^ 2 / 2 * r

theorem disc_max_principle_iff (κ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∀ x : ℤ → ℝ, (∀ j : ℤ, 0 < j → j < n → discOp κ x j = 0) →
      ∀ j : ℤ, 0 ≤ j → j ≤ n → |x j| ≤ max |x 0| |x n|) ↔ |κ| ≤ 2

theorem disc_either_end {κ : ℝ} (h : |κ| < 2) (n : ℕ) :
    (∃ x : ℤ → ℝ, (∀ j, discOp κ x j = 0) ∧ (∀ j, 0 ≤ j → 0 < x j) ∧ StrictMono x) ∧
    ∃ x : ℤ → ℝ, (∀ j, discOp κ x j = 0) ∧ (∀ j : ℤ, j ≤ n → 0 < x j) ∧ StrictAnti x
```
