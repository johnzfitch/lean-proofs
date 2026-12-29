# The Measure Deformation Bridge: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`measure-deformation-bridge`](https://github.com/johnzfitch/measure-deformation-bridge). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Main paper, Section 1.2, equation (1)

On the whole line, convolution by `(2cosh(u/2))^{-k}` is multiplication by `σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)`, which is the beta integral `B(k/2-iξ, k/2+iξ)`. (`ptFun k u` is `(2cosh(u/2))^{-k}`, `symb k ξ` is `σ̂(ξ)`, both from `EichlerKernel`. The parameter of Mathlib's Fourier transform is `ξ/2π`.) The symbol decays like `|ξ|^{k-1}e^{-π|ξ|}`. The Plancherel density of `SL(2,ℝ)/SO(2)` is a different function, `|c(ξ)|^{-2} ∝ ξ tanh πξ`, and increases. The entry on Sections 1.1 and 1.2 is about this density.

```lean
-- Threshold.lean
theorem symbol {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    ∫ u : ℝ, (ptFun k u : ℂ) * exp (-(ξ * u) * I) =
        (‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k : ℝ) ∧
      ∫ u : ℝ, (ptFun k u : ℂ) * exp (-(ξ * u) * I) =
        betaIntegral (k / 2 - ξ * I) (k / 2 + ξ * I)
```

```lean
-- WholeLine.lean
noncomputable def convPT (k : ℝ) (u : ℝ → ℂ) (t : ℝ) : ℂ := ∫ s, (ptFun k (t - s) : ℂ) * u s

noncomputable def lineMul (k ξ : ℝ) : ℂ := (symb k (2 * Real.pi * ξ) : ℂ)

noncomputable def lineOp (hk : 0 < k) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (ft.symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
    mulB (lineMul k) (continuous_lineMul hk).measurable (symb k 0) (lineMul_bound hk) ∘L
      (ft : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))

theorem line_spec (hk : 0 < k) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    lineOp hk u =ᵐ[volume] convPT k u
```

```lean
-- SymbolDecay.lean
theorem symbol_decay {k : ℝ} (hk : 0 < k) :
    Tendsto (fun ξ : ℝ => symb k ξ / (|ξ| ^ (k - 1) * Real.exp (-(Real.pi * |ξ|))))
      (cocompact ℝ) (𝓝 (2 * Real.pi / Real.Gamma k))

noncomputable def cFun (ξ : ℝ) : ℂ :=
  Gamma (ξ * I) / ((√Real.pi : ℝ) * Gamma ((1 / 2 : ℝ) + ξ * I))

theorem plancherel_density {ξ : ℝ} (hξ : ξ ≠ 0) :
    (‖cFun ξ‖ ^ 2)⁻¹ = Real.pi * (ξ * Real.tanh (Real.pi * ξ))

theorem plancherel_strictMono :
    StrictMonoOn (fun ξ : ℝ => ξ * Real.tanh (Real.pi * ξ)) (Set.Ici 0)
```

## Main paper, Section 1.2, the spectral density of the dilations

`σ̂` is the spectral density of the dilation subgroup in the lowest-weight vector of the weight-`k` discrete series. In Lean there are two models. In `L²((0,∞), s^{k-1} ds)`, for `k > 0`, the vector is `e^{-s}`. On the holomorphic functions with `∫ |F|² y^{k-2} dx dy < ∞`, for `k > 1`, it is `(τ+i)^{-k}`, and the Laplace transform is an isometry, up to a constant, from the first model into the second. In both there is exactly one finite measure `μ` with `⟨v, π(u)v⟩ = ‖v‖² ∫ e^{iuξ} dμ(ξ)` for all `u`, and it is `(2^k/2π) σ̂(ξ) dξ`. `kType_iff` says that `k` is the lowest weight and that `v` is the only vector of this weight, up to a factor.

```lean
-- Dilation.lean
abbrev LapSpace (k : ℝ) : Type := Lp ℂ 2 (petersson (k + 1))

noncomputable def dil (k u : ℝ) : LapSpace k ≃ₗᵢ[ℂ] LapSpace k :=
  (lioU ℂ (k + 1)).trans ((shiftU u).trans (lioU ℂ (k + 1)).symm)

theorem dil_apply (k u : ℝ) (f : LapSpace k) :
    dil k u f =ᵐ[petersson (k + 1)] fun s => (Real.exp (k * u / 2) : ℂ) * f (Real.exp u * s)

theorem dil_add (k u u' : ℝ) (f : LapSpace k) : dil k (u + u') f = dil k u (dil k u' f)

theorem dil_continuous (k : ℝ) (f : LapSpace k) : Continuous fun u => dil k u f

noncomputable def lapVec {k : ℝ} (hk : 0 < k) : LapSpace k := (memLp_lapVec hk).toLp _

noncomputable def lapH (k : ℝ) (f : ℝ → ℂ) (s : ℝ) : ℂ := -(2 * s * deriv f s + k * f s)

noncomputable def lapE (f : ℝ → ℂ) (s : ℝ) : ℂ := Complex.I * s * f s

noncomputable def lapF (k : ℝ) (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  Complex.I * (s * deriv (deriv f) s + k * deriv f s)

theorem lap_relations (k : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) (s : ℝ) :
    lapH k (lapE f) s - lapE (lapH k f) s = -(2 * lapE f s) ∧
    lapH k (lapF k f) s - lapF k (lapH k f) s = 2 * lapF k f s ∧
    lapE (lapF k f) s - lapF k (lapE f) s = -lapH k f s

theorem lapVec_weight (k s : ℝ) :
    (lapE (fun s => (Real.exp (-s) : ℂ)) s - lapF k (fun s => (Real.exp (-s) : ℂ)) s =
      Complex.I * k * Real.exp (-s)) ∧
    (lapH k (fun s => (Real.exp (-s) : ℂ)) s + Complex.I *
      (lapE (fun s => (Real.exp (-s) : ℂ)) s + lapF k (fun s => (Real.exp (-s) : ℂ)) s) = 0) ∧
    ∀ {f : ℝ → ℂ}, DifferentiableAt ℝ f s →
      HasDerivAt (fun u : ℝ => (Real.exp (k * u / 2) : ℂ) * f (Real.exp u * s))
        (-(lapH k f s) / 2) 0

theorem inner_dil_lapVec {k : ℝ} (hk : 0 < k) (u : ℝ) :
    ⟪lapVec hk, dil k u (lapVec hk)⟫_ℂ =
      ((Real.Gamma k * (2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ)

noncomputable def dilMeasure (k : ℝ) : Measure ℝ :=
  volume.withDensity fun ξ => ENNReal.ofReal (2 ^ k / (2 * Real.pi) * symb k ξ)

theorem dilation_spectral_measure {k : ℝ} (hk : 0 < k) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∀ u : ℝ, ∫ ξ, Complex.exp (u * ξ * Complex.I) ∂μ = ((Real.cosh (u / 2) ^ (-k) : ℝ) : ℂ)) ↔
      μ = dilMeasure k

theorem dil_spectral_measure {k : ℝ} (hk : 0 < k) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∀ u : ℝ, ⟪lapVec hk, dil k u (lapVec hk)⟫_ℂ =
      ((‖lapVec hk‖ ^ 2 : ℝ) : ℂ) * ∫ ξ, Complex.exp (u * ξ * Complex.I) ∂μ) ↔
      μ = dilMeasure k
```

```lean
-- KTypes.lean
noncomputable def SL2.rot (θ : ℝ) : SL2 :=
  ⟨Real.cos θ, Real.sin θ, -Real.sin θ, Real.cos θ, by
    linear_combination Real.sin_sq_add_cos_sq θ⟩

noncomputable def holVec (k : ℝ) (τ : ℂ) : ℂ := (τ + I) ^ (-k : ℂ)

theorem holVec_rotation (k : ℝ) {θ : ℝ} (hθ : |θ| < Real.pi) {τ : ℂ} (hτ : 0 < τ.im) :
    slash k (SL2.rot θ) (holVec k) τ = exp (k * θ * I) * holVec k τ

theorem kType_iff (k : ℝ) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {τ | 0 < τ.im})
    (h0 : ∃ τ : ℂ, 0 < τ.im ∧ F τ ≠ 0) (m : ℂ) :
    (∀ τ : ℂ, 0 < τ.im → ∀ᶠ θ : ℝ in 𝓝 0, slash k (SL2.rot θ) F τ = exp (m * θ * I) * F τ) ↔
      ∃ n : ℕ, m = k + 2 * n ∧ ∃ c : ℂ, c ≠ 0 ∧
        ∀ τ : ℂ, 0 < τ.im → F τ = c * ((τ - I) / (τ + I)) ^ n * holVec k τ
```

```lean
-- LowestWeight.lean
noncomputable def halfMeasure (k : ℝ) : Measure ℂ :=
  (volume.restrict {τ : ℂ | 0 < τ.im}).withDensity fun τ => ENNReal.ofReal (τ.im ^ (k - 2))

noncomputable def lapT (k : ℝ) (f : ℝ → ℂ) (τ : ℂ) : ℂ :=
  ∫ s, exp (I * τ * s) * f s ∂petersson (k + 1)

theorem lapT_differentiableOn (hk : 0 < k) {f : ℝ → ℂ} (hf : MemLp f 2 (petersson (k + 1))) :
    DifferentiableOn ℂ (lapT k f) {τ | 0 < τ.im}

noncomputable def lapC (k : ℝ) : ℝ := 2 * Real.pi * (Real.Gamma (k - 1) * 2 ^ (1 - k))

theorem inner_lapT (hk : 1 < k) (f g : LapSpace k) :
    ∫ τ, conj (lapT k f τ) * lapT k g τ ∂halfMeasure k = (lapC k : ℂ) * ⟪f, g⟫_ℂ

noncomputable def SL2.dia (u : ℝ) : SL2 :=
  ⟨Real.exp (u / 2), 0, 0, Real.exp (-(u / 2)), by rw [← Real.exp_add]; simp⟩

lemma slash_dia (k u : ℝ) (F : ℂ → ℂ) (τ : ℂ) :
    slash k (SL2.dia u) F τ = (Real.exp (k * u / 2) : ℂ) * F ((Real.exp u : ℂ) * τ)

theorem lapT_dil (k u : ℝ) (f : LapSpace k) (τ : ℂ) :
    lapT k (dil k u f) τ = slash k (SL2.dia (-u)) (lapT k f) τ

theorem lapT_lapVec (hk : 0 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    lapT k (lapVec hk) τ = (Real.Gamma k : ℂ) * exp (Real.pi / 2 * k * I) * holVec k τ

theorem holVec_coefficient (hk : 1 < k) (u : ℝ) :
    ∫ τ, conj (holVec k τ) * slash k (SL2.dia u) (holVec k) τ ∂halfMeasure k =
      ((4 * Real.pi / ((k - 1) * 4 ^ k) * Real.cosh (u / 2) ^ (-k) : ℝ) : ℂ)

theorem holomorphic_spectral_measure (hk : 1 < k) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∀ u : ℝ, ∫ τ, conj (holVec k τ) * slash k (SL2.dia u) (holVec k) τ ∂halfMeasure k =
      ((∫ τ, ‖holVec k τ‖ ^ 2 ∂halfMeasure k : ℝ) : ℂ) * ∫ ξ, exp (u * ξ * I) ∂μ) ↔
      μ = dilMeasure k
```

## Main paper, Sections 1.1 and 1.2, the Plancherel density

`|c(ξ)|^{-2} ∝ ξ tanh πξ` is the Plancherel density of `SL(2,ℝ)/SO(2)`. In Lean this is proved for the functions `z ↦ f(cosh d(z, i))` on the upper half-plane, which depend only on the distance from `i`, with the measure `dx dy/y²`. The transform is `(𝒮f)(ξ) = ∫ f(cosh d(z, i)) y^{1/2+iξ} dx dy/y²` (`selberg`). For a smooth `f` with compact support there are the inversion formula at the point `i` and the Plancherel formula, and `𝒮` takes the Laplacian to the multiplication by `1/4 + ξ²`. On all square integrable functions of `cosh d(z, i)` the extension of `𝒮` by density is a unitary map (`radialPlancherel`).

```lean
-- Abel.lean
noncomputable def abelTr (f : ℝ → ℂ) (c : ℝ) : ℂ := ∫ x : ℝ, f (c + x ^ 2 / 2)

theorem abel_inversion (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (c : ℝ) :
    ∫ x : ℝ, abelTr (deriv f) (c + x ^ 2 / 2) = -(2 * Real.pi) * f c

theorem integral_half_abel (hφ : Continuous φ) (hc : HasCompactSupport φ) {ψ : ℝ → ℂ}
    (hψ : ContinuousOn ψ (Ioi 0)) :
    ∫ z : ℍ, φ (Real.cosh (dist z UpperHalfPlane.I)) * ψ z.im =
      ∫ t : ℝ, abelTr φ (Real.cosh t) * ((Real.exp (-(t / 2)) : ℂ) * ψ (Real.exp t))

theorem integral_half_radial (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∫ z : ℍ, φ (Real.cosh (dist z UpperHalfPlane.I)) = 2 * Real.pi * ∫ c in Ioi (1 : ℝ), φ c

noncomputable def selberg (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ z : ℍ, f (Real.cosh (dist z UpperHalfPlane.I)) * (z.im : ℂ) ^ (1 / 2 + ξ * Complex.I)

theorem selberg_eq (hf : Continuous f) (hc : HasCompactSupport f) (ξ : ℝ) :
    selberg f ξ = ∫ t : ℝ, abelTr f (Real.cosh t) * Complex.exp (ξ * t * Complex.I)
```

```lean
-- MehlerFock.lean
theorem integral_sin_div_sinh (ξ : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.sin (ξ * t) / Real.sinh (t / 2) =
      Real.pi * Real.tanh (Real.pi * ξ)

theorem radial_inversion (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    f 1 = (1 / (4 * Real.pi) : ℝ) *
      ∫ ξ : ℝ, selberg f ξ * ((ξ * Real.tanh (Real.pi * ξ) : ℝ) : ℂ)

theorem radial_inversion_cFun (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    f 1 = (1 / (4 * Real.pi ^ 2) : ℝ) *
      ∫ ξ : ℝ, selberg f ξ * (((‖cFun ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)
```

```lean
-- RadialPlancherel.lean
theorem radial_parseval (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g)
    (hd : HasCompactSupport g) :
    ∫ z : ℍ, f (Real.cosh (dist z UpperHalfPlane.I)) * g (Real.cosh (dist z UpperHalfPlane.I)) =
      (1 / (4 * Real.pi) : ℝ) * ∫ ξ : ℝ, selberg f ξ * selberg g ξ *
        ((ξ * Real.tanh (Real.pi * ξ) : ℝ) : ℂ)

theorem radial_plancherel (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ z : ℍ, ‖f (Real.cosh (dist z UpperHalfPlane.I))‖ ^ 2 =
      1 / (4 * Real.pi) * ∫ ξ : ℝ, ‖selberg f ξ‖ ^ 2 * (ξ * Real.tanh (Real.pi * ξ))

theorem radial_plancherel_cFun (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ z : ℍ, ‖f (Real.cosh (dist z UpperHalfPlane.I))‖ ^ 2 =
      1 / (4 * Real.pi ^ 2) * ∫ ξ : ℝ, ‖selberg f ξ‖ ^ 2 * (‖cFun ξ‖ ^ 2)⁻¹
```

```lean
-- RadialLaplacian.lean
noncomputable def radLap (f : ℝ → ℂ) (c : ℝ) : ℂ :=
  -((c ^ 2 - 1 : ℝ) * deriv (deriv f) c + (2 * c : ℝ) * deriv f c)

theorem hypLaplacian_radial (hf : ContDiff ℝ 2 f) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    hypLaplacian 0 (fun x y => f ((x ^ 2 + y ^ 2 + 1) / (2 * y))) x y =
      radLap f ((x ^ 2 + y ^ 2 + 1) / (2 * y))

theorem hypLaplacian_cpow (ξ x : ℝ) {y : ℝ} (hy : 0 < y) :
    hypLaplacian 0 (fun _ y => (y : ℂ) ^ (1 / 2 + ξ * Complex.I)) x y =
      (1 / 4 + ξ ^ 2 : ℂ) * (y : ℂ) ^ (1 / 2 + ξ * Complex.I)

theorem selberg_radLap (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : ℝ) :
    selberg (radLap f) ξ = (1 / 4 + ξ ^ 2 : ℂ) * selberg f ξ
```

```lean
-- RadialL2.lean
noncomputable def radMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi) • volume.restrict (Ioi 1)

noncomputable def planchMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun ξ =>
    ENNReal.ofReal (1 / (2 * Real.pi) * (ξ * Real.tanh (Real.pi * ξ)))

theorem planchMeasure_eq : planchMeasure = (volume.restrict (Ioi 0)).withDensity fun ξ =>
    ENNReal.ofReal (1 / (2 * Real.pi ^ 2) * (‖cFun ξ‖ ^ 2)⁻¹)

theorem measurePreserving_cosh_dist : MeasurePreserving
    (fun z : ℍ => Real.cosh (dist z UpperHalfPlane.I)) volume radMeasure

noncomputable def radialTransform : Lp ℂ 2 radMeasure →ₗᵢ[ℂ] Lp ℂ 2 planchMeasure :=
  radSel.extendOfIsometry radEmb_dense norm_radSel

theorem radialTransform_test (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hm : MemLp f 2 radMeasure) : radialTransform (hm.toLp f) =ᵐ[planchMeasure] selberg f

theorem norm_radialTransform (h : Lp ℂ 2 radMeasure) : ‖radialTransform h‖ =
    ‖Lp.compMeasurePreserving (fun z : ℍ => Real.cosh (dist z UpperHalfPlane.I))
      measurePreserving_cosh_dist h‖
```

```lean
-- RadialOnto.lean
theorem ae_zero_of_moments {u : ℝ → ℂ} (hu : AEStronglyMeasurable u)
    (hi : ∀ m : ℕ, Integrable fun ξ : ℝ => ‖u ξ‖ * (|ξ| ^ m * Real.exp |ξ|))
    (h0 : ∀ m : ℕ, ∫ ξ : ℝ, u ξ * ξ ^ m = 0) : u =ᵐ[volume] 0

theorem radialTransform_surjective : Function.Surjective radialTransform

noncomputable def radialPlancherel : Lp ℂ 2 radMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 planchMeasure :=
  LinearIsometryEquiv.ofSurjective radialTransform radialTransform_surjective

theorem radialPlancherel_test {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hm : MemLp f 2 radMeasure) : radialPlancherel (hm.toLp f) =ᵐ[planchMeasure] selberg f
```

## Main paper, Section 1.5

`(y+y')^{-k}` is positive definite on `(0, ∞)`.

```lean
-- Reproducing.lean
theorem eichler_posDef {k : ℝ} (hk : 0 < k) {ι : Type*} (s : Finset ι) (y c : ι → ℝ)
    (hy : ∀ i ∈ s, 0 < y i) : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (y i + y j) ^ (-k)
```

## Main paper, Definition 2.1 (Three operators)

Op. 1 is `T_K` on `L²([ε,Y], y^{k-2}dy)` with the kernel `(y+y')^{-k}`. Op. 2 is `T_PT` on `L²([a,b], dt)` with the kernel `(2cosh((t-s)/2))^{-k}`. Op. 3 is `U T_K U⁻¹` on `L²([a,b], dt)` with the kernel `e^{-(t+s)/2}(2cosh((t-s)/2))^{-k}`, unitarily equivalent to Op. 1. The paper takes `0 < ε < Y = 1`, `L = log(Y/ε)` and `[a,b] = [log ε, 0]`.

```lean
-- Family.lean
noncomputable abbrev opTheory (k ε Y : ℝ) : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y) :=
  opK k ε Y

noncomputable abbrev opImpl (k a b : ℝ) : Lp ℝ 2 (lebI a b) →L[ℝ] Lp ℝ 2 (lebI a b) :=
  Top k 0 a b

noncomputable abbrev opConj (k a b : ℝ) : Lp ℝ 2 (lebI a b) →L[ℝ] Lp ℝ 2 (lebI a b) :=
  Top k 1 a b

theorem opTheory_ae (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) (f : Lp ℝ 2 (measK k ε Y)) :
    opTheory k ε Y f =ᵐ[measK k ε Y] fun y => ∫ y' in Set.Ioc ε Y,
      (y + y') ^ (-k) * f y' * y' ^ (k - 2)

theorem opImpl_ae (f : Lp ℝ 2 (lebI a b)) : opImpl k a b f =ᵐ[lebI a b] fun t =>
    ∫ s in Set.Ioc a b, (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s

theorem opConj_ae (f : Lp ℝ 2 (lebI a b)) : opConj k a b f =ᵐ[lebI a b] fun t =>
    ∫ s in Set.Ioc a b,
      Real.exp (-(t + s) / 2) * (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s

theorem three_operators (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ U : Lp ℝ 2 (measK k ε 1) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (Real.log ε) 0),
      (∀ f, U f =ᵐ[lebI (Real.log ε) 0]
        fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) ∧
      ∀ g, opConj k (Real.log ε) 0 g = U (opTheory k ε 1 (U.symm g))

theorem opConj_eq_conj (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[lebI (Real.log ε) (Real.log Y)]
        fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) ∧
      ∀ g, opConj k (Real.log ε) (Real.log Y) g = U (opTheory k ε Y (U.symm g))

theorem length_eq_iff (hε : 0 < ε) (hY : 0 < Y) :
    Real.log (Y / ε) = 0 - Real.log ε ↔ Y = 1
```

## Main paper, Section 3.1

`T_PT` does not commute with `L_k` on `[a,b]`. (`IsIter k ε Y 1 u w` from `RecencyOperator` says that `u` is in the domain of `L_k` on `[ε,Y]` with the Neumann conditions, and `L_k u = w`.)

```lean
-- Threshold.lean
noncomputable def implY (k ε Y : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ y' in ε..Y, (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) * f y' * y' ^ (k - 2)

theorem implY_eq {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) (f : ℝ → ℝ) (t : ℝ) :
    Real.exp ((k - 1) * t / 2) * implY k ε Y f (Real.exp t) =
      ∫ s in Real.log ε..Real.log Y,
        ptKer k t s * (Real.exp ((k - 1) * s / 2) * f (Real.exp s))

theorem exp_not_eigen {k : ℝ} (hk : 0 < k) {a b : ℝ} (hab : a < b) (c : ℝ) :
    ¬ ∃ r : ℝ, ∀ t ∈ Set.Icc a b, ∫ s in a..b, ptKer k t s * Real.exp (c * s) =
      r * Real.exp (c * t)

theorem impl_not_commute {k ε Y : ℝ} (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ¬ ∀ u w, RecencyOperator.IsIter k ε Y 1 u w →
      RecencyOperator.IsIter k ε Y 1 (implY k ε Y u) (implY k ε Y w)
```

## Main paper, Section 3.2

`U T_K U⁻¹ = D T_PT D` with `D = e^{-t/2}`.

```lean
-- Family.lean
theorem opConj_eq_factor (k a b : ℝ) :
    opConj k a b = mulD 1 a b ∘L opImpl k a b ∘L mulD 1 a b
```

## Main paper, Section 3.3

The spectra are different, so there is no unitary equivalence.

```lean
-- Hierarchy.lean
theorem family_not_equivalent (hk : 0 < k) (hL : 0 < L) {α β : ℝ} (h : α ≠ β) :
    ¬ ∃ U : Lp ℝ 2 (measA α (-L) 0) ≃ₗᵢ[ℝ] Lp ℝ 2 (measA β (-L) 0),
      ∀ f, U (family k α (-L) 0 f) = family k β (-L) 0 (U f)

theorem not_equivalent (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ¬ ∃ U : Lp ℝ 2 (lebI (Real.log ε) 0) ≃ₗᵢ[ℝ] Lp ℝ 2 (measK k ε 1),
      ∀ f, U (opImpl k (Real.log ε) 0 f) = opTheory k ε 1 (U f)
```

## Main paper, Definition 4.1 (Deformation family)

`(T_α f)(t) = ∫ (2cosh((t-s)/2))^{-k} f(s) e^{-αs} ds` on `L²([a,b], e^{-αt}dt)`. Each `T_α` is self-adjoint, compact and positive; `T_0 = T_PT` and `T_1 ≅ T_K`. In `y`-coordinates the measure is `y^{-α-1}dy`.

```lean
-- Family.lean
noncomputable abbrev family (k α a b : ℝ) : Lp ℝ 2 (measA α a b) →L[ℝ] Lp ℝ 2 (measA α a b) :=
  opA k α a b

theorem family_ae (hab : a < b) (f : Lp ℝ 2 (measA α a b)) :
    family k α a b f =ᵐ[measA α a b] fun t => ∫ s in Set.Ioc a b,
      (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s * Real.exp (-α * s)

theorem family_compact (hk : 0 < k) (α : ℝ) (hab : a < b) :
    IsCompactOperator (family k α a b) ∧ IsSelfAdjoint (family k α a b) ∧
      ∀ u, u ≠ 0 → 0 < ⟪family k α a b u, u⟫_ℝ

theorem family_factor (k α : ℝ) (hab : a < b) :
    ∃ U : Lp ℝ 2 (measA α a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      (∀ f, U f =ᵐ[lebI a b] fun t => Real.exp (-α * t / 2) * f t) ∧
      ∀ f, U (family k α a b f) = (mulD α a b ∘L opImpl k a b ∘L mulD α a b) (U f)

theorem measA_zero (a b : ℝ) : measA 0 a b = lebI a b

theorem family_zero (k : ℝ) (hab : a < b) :
    ∃ U : Lp ℝ 2 (measA 0 a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      (∀ f, U f =ᵐ[lebI a b] f) ∧ ∀ f, U (family k 0 a b f) = opImpl k a b (U f)

theorem family_one (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (measA 1 (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[measA 1 (Real.log ε) (Real.log Y)]
        fun t => Real.exp (k * t / 2) * f (Real.exp t)) ∧
      ∀ f, U (opTheory k ε Y f) = family k 1 (Real.log ε) (Real.log Y) (U f)

theorem map_exp_measA (α : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    Measure.map Real.exp (measA α (Real.log ε) (Real.log Y)) =
      (volume.restrict (Set.Ioc ε Y)).withDensity
        fun y => ENNReal.ofReal (y ^ (-(α + 1)))
```

## Main paper, Theorem 4.2 (Main result: hierarchy invariance)

For every `α ∈ [0,1]`, `λ > 0`, `k > 1`: (i) `σ_0(α) > σ_1(α) > ⋯ > 0`; (ii) `F_0(α) > F_1(α) > ⋯`; (iii) `σ_n(α)` is strictly increasing in `α`; (iv) as `L → ∞` with `n` fixed, `σ_n(0) → σ̂(0)`, and `σ_n(α) → ∞` for `α > 0`.

```lean
-- Hierarchy.lean
noncomputable def sig (k α L : ℝ) (n : ℕ) : ℝ := sigma k α (-L) 0 n

noncomputable def fidel (k α L lam : ℝ) (n : ℕ) : ℝ := sig k α L n / (sig k α L n + lam)

theorem sig_spec (hk : 0 < k) (hL : 0 < L) (α : ℝ) :
    (∃ ψ, EigenSeq (family k α (-L) 0) (sig k α L) ψ) ∧
    (∀ {σ : ℕ → ℝ} {ψ}, EigenSeq (family k α (-L) 0) σ ψ → σ = sig k α L) ∧
    ∀ l : ℝ, (∃ u ≠ 0, family k α (-L) 0 u = l • u) ↔ ∃ n, l = sig k α L n

theorem opImpl_sig (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (lebI (Real.log ε) 0)} (h : EigenSeq (opImpl k (Real.log ε) 0) σ ψ) :
    σ = sig k 0 (Real.log (1 / ε))

theorem opTheory_sig (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε 1)} (h : EigenSeq (opTheory k ε 1) σ ψ) :
    σ = sig k 1 (Real.log (1 / ε))

theorem hierarchy_invariance (hk : 1 < k) (hl : 0 < lam) :
    (∀ L, 0 < L → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ n, sig k α L (n + 1) < sig k α L n ∧ 0 < sig k α L n) ∧
      ∀ n, sig k α L (n + 1) / (sig k α L (n + 1) + lam) <
        sig k α L n / (sig k α L n + lam)) ∧
    (∀ L, 0 < L → ∀ n, StrictMonoOn (fun α => sig k α L n) (Set.Icc 0 1)) ∧
    ∀ n, Tendsto (fun L => sig k 0 L n) atTop (𝓝 (Real.Gamma (k / 2) ^ 2 / Real.Gamma k)) ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun L => sig k α L n) atTop atTop

theorem main_i (hk : 0 < k) (hL : 0 < L) (α : ℝ) :
    StrictAnti (sig k α L) ∧ ∀ n, 0 < sig k α L n

theorem main_ii (hk : 0 < k) (hL : 0 < L) (α : ℝ) (hl : 0 < lam) :
    StrictAnti (fidel k α L lam)

theorem main_iii (hk : 0 < k) (hL : 0 < L) (n : ℕ) : StrictMono fun α => sig k α L n

theorem main_iv (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => sig k 0 L n) atTop (𝓝 (symb k 0)) ∧
      symb k 0 = Real.Gamma (k / 2) ^ 2 / Real.Gamma k ∧
      ∀ α, 0 < α → Tendsto (fun L => sig k α L n) atTop atTop

theorem sig_mono_length (hk : 0 < k) (α : ℝ) (n : ℕ) {L' : ℝ} (hL : 0 < L) (h : L ≤ L') :
    sig k α L n ≤ sig k α L' n

theorem main_iii_fails (hk : 0 < k) {ε Y : ℝ} (hε : 1 ≤ ε) (hY : ε < Y) {α β : ℝ} (h : α < β)
    {σ σ' : ℕ → ℝ} {ψ ψ'} (h1 : EigenSeq (family k α (Real.log ε) (Real.log Y)) σ ψ)
    (h2 : EigenSeq (family k β (Real.log ε) (Real.log Y)) σ' ψ') (n : ℕ) : σ' n < σ n

theorem family_general (hk : 0 < k) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ} {ψ}
    (h : EigenSeq (family k α (Real.log ε) (Real.log Y)) σ ψ) (n : ℕ) :
    σ n = Y ^ (-α) * sig k α (Real.log (Y / ε)) n
```

## Main paper, Corollary 4.3

`F_n(T_PT) ≤ F_n(T_K)`.

```lean
-- Hierarchy.lean
theorem conservative (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hl : 0 < lam)
    {σ σ' : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (lebI (Real.log ε) 0)} {ψ' : ℕ → Lp ℝ 2 (measK k ε 1)}
    (h : EigenSeq (opImpl k (Real.log ε) 0) σ ψ) (h' : EigenSeq (opTheory k ε 1) σ' ψ') (n : ℕ) :
    σ n / (σ n + lam) < σ' n / (σ' n + lam)

theorem conservative_fails (hk : 0 < k) {ε Y : ℝ} (hε : 1 ≤ ε) (hY : ε < Y) (hl : 0 < lam)
    {σ σ' : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (lebI (Real.log ε) (Real.log Y))}
    {ψ' : ℕ → Lp ℝ 2 (measK k ε Y)} (h : EigenSeq (opImpl k (Real.log ε) (Real.log Y)) σ ψ)
    (h' : EigenSeq (opTheory k ε Y) σ' ψ') (n : ℕ) :
    σ' n / (σ' n + lam) < σ n / (σ n + lam)
```

## Main paper, Proposition 4.4 (Midpoint factorization)

`T_1 ≅ D_{1/2}(D_{1/2} T_0 D_{1/2})D_{1/2}` with `D_{1/2} = e^{-t/4}`, equation (2), and `T_α ≅ D_{α/2} T_{α/2} D_{α/2}`.

```lean
-- Family.lean
theorem midpoint_factorization_one (k : ℝ) (hab : a < b) :
    (∀ f, mulD (1 / 2) a b f =ᵐ[lebI a b] fun t => Real.exp (-t / 4) * f t) ∧
    ∃ U : Lp ℝ 2 (measA 1 a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b), ∀ f, U (family k 1 a b f) =
      (mulD (1 / 2) a b ∘L (mulD (1 / 2) a b ∘L opImpl k a b ∘L mulD (1 / 2) a b) ∘L
        mulD (1 / 2) a b) (U f)

theorem midpoint_factorization (k α : ℝ) (hab : a < b) :
    (∃ U : Lp ℝ 2 (measA α a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      (∀ f, U f =ᵐ[lebI a b] fun t => Real.exp (-α * t / 2) * f t) ∧
      ∀ f, U (family k α a b f) =
        (mulD (α / 2) a b ∘L (mulD (α / 2) a b ∘L opImpl k a b ∘L mulD (α / 2) a b) ∘L
          mulD (α / 2) a b) (U f)) ∧
    ∃ V : Lp ℝ 2 (measA (α / 2) a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      ∀ f, V (family k (α / 2) a b f) =
        (mulD (α / 2) a b ∘L opImpl k a b ∘L mulD (α / 2) a b) (V f)
```

## Main paper, Proposition 4.6 (Reflection symmetry)

`R : t ↦ -(t+L)` maps `[a,b]` to itself and preserves the convolution kernel, and `σ_n(T_α) = e^{αL} σ_n(T_{-α})` for all `n` and all `k > 0`, equation (3).

```lean
-- Family.lean
noncomputable def reflect (L : ℝ) : Lp ℝ 2 (lebI (-L) 0) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (-L) 0) :=
  (isSubst_reflect L).equiv

theorem reflect_ae (L : ℝ) (f : Lp ℝ 2 (lebI (-L) 0)) :
    reflect L f =ᵐ[lebI (-L) 0] fun t => f (-(t + L))

theorem reflect_image (L : ℝ) : (fun t : ℝ => -(t + L)) '' Set.Icc (-L) 0 = Set.Icc (-L) 0

theorem ptKer_reflect (k L t s : ℝ) : ptKer k (-(t + L)) (-(s + L)) = ptKer k t s

theorem reflect_reflect (L : ℝ) (f : Lp ℝ 2 (lebI (-L) 0)) : reflect L (reflect L f) = f

theorem reflect_conj (k α L : ℝ) (f : Lp ℝ 2 (lebI (-L) 0)) :
    reflect L (Top k α (-L) 0 (reflect L f)) = Real.exp (α * L) • Top k (-α) (-L) 0 f
```

```lean
-- Hierarchy.lean
theorem reflection (hk : 0 < k) (hL : 0 < L) (α : ℝ) (n : ℕ) :
    sig k α L n = Real.exp (α * L) * sig k (-α) L n
```

## Main paper, Proposition 4.7 (Ground-state gap amplification)

Let `ρ_L(α) = σ_0(α)/σ_1(α)`. (i) `ρ_L(-α) = ρ_L(α)`. (ii) `ρ_L(0) → 1` as `L → ∞`, and for every `α ≠ 0` the limit of `ρ_L(α)` exists and exceeds 1. So `ρ_L(α) > ρ_L(0)` once `L` is large enough.

```lean
-- Hierarchy.lean
noncomputable def rho (k α L : ℝ) : ℝ := sig k α L 0 / sig k α L 1

theorem rho_neg (hk : 0 < k) (hL : 0 < L) (α : ℝ) : rho k (-α) L = rho k α L

theorem rho_tendsto (hk : 0 < k) : Tendsto (fun L => rho k 0 L) atTop (𝓝 1) ∧
    ∀ α, α ≠ 0 → ∃ ρ, 1 < ρ ∧ Tendsto (fun L => rho k α L) atTop (𝓝 ρ)

theorem gap_amplified (hk : 0 < k) (hα : α ≠ 0) : ∃ L₀, ∀ L ≥ L₀, rho k 0 L < rho k α L

theorem one_lt_rho (hk : 0 < k) (hL : 0 < L) (α : ℝ) : 1 < rho k α L
```

## Main paper, Corollary 4.9 (Conservative fidelity ratio), the part that is not a computation

At matched `F_0 = 0.92`, `F_0/F_1 = 1.15` for `α = 0` and `1.47` for `α = 1`, a factor of `1.28`. The Lean statements take the two gap ratios of the paper's table as given.

```lean
-- Hierarchy.lean
theorem fidelity_ratio {σ₀ σ₁ F : ℝ} (h0 : 0 < σ₀) (h1 : 0 < σ₁) (hl : 0 < lam)
    (hF : σ₀ / (σ₀ + lam) = F) :
    σ₀ / (σ₀ + lam) / (σ₁ / (σ₁ + lam)) = F + (1 - F) * (σ₀ / σ₁)

theorem exists_matched {σ₀ F : ℝ} (h0 : 0 < σ₀) (hF : F ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! l : ℝ, 0 < l ∧ σ₀ / (σ₀ + l) = F

theorem matched_ratio_lt_iff (hk : 0 < k) (hL : 0 < L) (α : ℝ) {lam' : ℝ} (hl : 0 < lam)
    (hl' : 0 < lam') (h : fidel k 0 L lam 0 = fidel k α L lam' 0) :
    fidel k 0 L lam 0 / fidel k 0 L lam 1 < fidel k α L lam' 0 / fidel k α L lam' 1 ↔
      rho k 0 L < rho k α L

theorem matched_ratio_eventually (hk : 0 < k) (hα : α ≠ 0) :
    ∃ L₀, ∀ L ≥ L₀, ∀ lam lam', 0 < lam → 0 < lam' → fidel k 0 L lam 0 = fidel k α L lam' 0 →
      fidel k 0 L lam 0 / fidel k 0 L lam 1 < fidel k α L lam' 0 / fidel k α L lam' 1

theorem matched_ratio_numbers {ρ ρ' : ℝ} (h : |ρ - 2.87| ≤ 0.005) (h' : |ρ' - 6.92| ≤ 0.005) :
    |(0.92 + (1 - 0.92) * ρ) - 1.15| ≤ 0.005 ∧ |(0.92 + (1 - 0.92) * ρ') - 1.47| ≤ 0.005 ∧
      |(0.92 + (1 - 0.92) * ρ') / (0.92 + (1 - 0.92) * ρ) - 1.28| ≤ 0.005
```

## Main paper, Section 5 (Below the continuous threshold)

`λ_0 = 0 < V_0 = (k-1)²/4`, so `ξ_0 = i(k-1)/2`. On the whole line `T_PT = h(L_k)`, and the symbol continues to `h(0) = Γ(1/2)Γ(k-1/2)/Γ(k)`, which is 2 at `k = 3/2`. The Casimir eigenvalue at `ξ_0` is `(k/2)(1-k/2)`, and `V_0 = 1/4 - (k/2)(1-k/2)`. The lowering operator annihilates the ground state.

```lean
-- WholeLine.lean
noncomputable def hFun (k : ℝ) (l : ℂ) : ℂ := symbC k ((l - V0 k) ^ ((2 : ℕ) : ℂ)⁻¹)

theorem hFun_add_sq (k : ℝ) (ξ : ℂ) : hFun k (V0 k + ξ ^ 2) = symbC k ξ

theorem hFun_zero (k : ℝ) :
    hFun k 0 = (Real.Gamma (1 / 2) * Real.Gamma (k - 1 / 2) / Real.Gamma k : ℝ)

theorem line_symbol (hk : 0 < k) :
    (∀ u w, (u, w) ∈ (schroedinger (V0 k)).graph ↔
      ft w =ᵐ[volume] fun ξ => (fmul (V0 k) ξ : ℂ) * ft u ξ) ∧
    (∀ u, ft (lineOp hk u) =ᵐ[volume] fun ξ => hFun k (fmul (V0 k) ξ : ℝ) * ft u ξ) ∧
    ∀ ξ : ℝ, hFun k (V0 k + ξ ^ 2) = symb k ξ

theorem line_commute (hk : 0 < k) {u w : Lp ℂ 2 (volume : Measure ℝ)}
    (h : (u, w) ∈ (schroedinger (V0 k)).graph) :
    (lineOp hk u, lineOp hk w) ∈ (schroedinger (V0 k)).graph

noncomputable def linePet (hk : 0 < k) (u : Lp ℂ 2 (petersson k)) : Lp ℂ 2 (petersson k) :=
  (lioU ℂ k).symm (lineOp hk (lioU ℂ k u))

theorem line_recency (hk : 0 < k) :
    (∀ u w, (u, w) ∈ (recency k).graph ↔
      ft (lioU ℂ k w) =ᵐ[volume] fun ξ => (fmul (V0 k) ξ : ℂ) * ft (lioU ℂ k u) ξ) ∧
    ∀ u, ft (lioU ℂ k (linePet hk u)) =ᵐ[volume]
      fun ξ => hFun k (fmul (V0 k) ξ : ℝ) * ft (lioU ℂ k u) ξ

theorem line_commute_recency (hk : 0 < k) {u w : Lp ℂ 2 (petersson k)}
    (h : (u, w) ∈ (recency k).graph) : (linePet hk u, linePet hk w) ∈ (recency k).graph
```

```lean
-- Threshold.lean
noncomputable def symbC (k : ℝ) (ξ : ℂ) : ℂ :=
  Gamma (k / 2 - ξ * I) * Gamma (k / 2 + ξ * I) / Gamma k

lemma symbC_ofReal (k ξ : ℝ) : symbC k ξ = (symb k ξ : ℂ)

theorem symbol_continued {k : ℝ} {ξ : ℂ} (hξ : |ξ.im| < k / 2) :
    ∫ u : ℝ, (ptFun k u : ℂ) * exp (-(ξ * u) * I) = symbC k ξ

theorem symbol_holomorphic (k : ℝ) :
    DifferentiableOn ℂ (symbC k) {ξ | |ξ.im| < k / 2}

theorem symbol_ground (k : ℝ) :
    symbC k (I * (k - 1) / 2) =
      (Real.Gamma (1 / 2) * Real.Gamma (k - 1 / 2) / Real.Gamma k : ℝ)

theorem symbol_ground_value :
    Real.Gamma (1 / 2) * Real.Gamma (3 / 2 - 1 / 2) / Real.Gamma (3 / 2) = 2

theorem conv_ground {k : ℝ} (hk : 1 / 2 < k) (t : ℝ) :
    ∫ s : ℝ, ptKer k t s * Real.exp ((k - 1) * s / 2) =
      Real.Gamma (1 / 2) * Real.Gamma (k - 1 / 2) / Real.Gamma k * Real.exp ((k - 1) * t / 2)

theorem ground_below_threshold (k L : ℝ) :
    ((k - 1) ^ 2 / 4 + (I * (k - 1) / 2) ^ 2 : ℂ) = RecencyOperator.lam k L 0 ∧
    (k ≠ 1 → RecencyOperator.lam k L 0 < (k - 1) ^ 2 / 4) ∧
    (1 / 4 + (I * (k - 1) / 2) ^ 2 : ℂ) = k / 2 * (1 - k / 2) ∧
    (∀ ξ : ℂ, (1 / 2 + I * ξ) * (1 - (1 / 2 + I * ξ)) = 1 / 4 + ξ ^ 2) ∧
    ((3 / 2 : ℝ) / 2 * (1 - 3 / 2 / 2) = 3 / 16 ∧ (3 / 16 : ℝ) < 1 / 4) ∧
    (k - 1) ^ 2 / 4 = 1 / 4 - k / 2 * (1 - k / 2) ∧ ((2 : ℝ) - 1) ^ 2 / 4 = 1 / 4 ∧
    ∀ n : ℕ, n ≠ 0 → RecencyOperator.lam k L n = (k - 1) ^ 2 / 4 + (n * Real.pi / L) ^ 2
```

```lean
-- Intertwiners.lean
theorem lower_ground (k : ℝ) {f : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im) (hf : DifferentiableAt ℝ f τ) :
    lower k (fun z => ((z.im ^ (k / 2) : ℝ) : ℂ) * f z) τ =
      -(2 * I * ((τ.im ^ (k / 2 + 1) : ℝ) : ℂ)) * dbar f τ

theorem lower_ground_eq_zero (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ {f : ℂ → ℂ}, DifferentiableAt ℝ f τ →
      (lower k (fun z => ((z.im ^ (k / 2) : ℝ) : ℂ) * f z) τ = 0 ↔ dbar f τ = 0)) ∧
    ∀ c : ℂ, lower k (fun z => ((z.im ^ (k / 2) : ℝ) : ℂ) * c) τ = 0
```

## Main paper, Section 5, the paragraph on identity

The top eigenmode `ψ_0` of `T_PT` on the interval is simple and can be chosen positive. It is preserved with the highest fidelity, `F_0 > F_n` for `n ≥ 1`, under every measure in the family. The recency-invariant mode `v_0` is a different vector.

```lean
-- Identity.lean
theorem identity_mode (hk : 0 < k) (hL : 0 < L) :
    ∃ ψ₀ : Lp ℝ 2 (lebI (-L) 0), ‖ψ₀‖ = 1 ∧
      (∃ f : ℝ → ℝ, Continuous f ∧ (∀ t ∈ Set.Icc (-L) 0, 0 < f t) ∧ ψ₀ =ᵐ[lebI (-L) 0] f) ∧
      opImpl k (-L) 0 ψ₀ = sig k 0 L 0 • ψ₀ ∧
      ∀ u, opImpl k (-L) 0 u = sig k 0 L 0 • u → ∃ c : ℝ, u = c • ψ₀

theorem identity_fidelity (hk : 0 < k) (hL : 0 < L) (α : ℝ) {lam : ℝ} (hl : 0 < lam) {n : ℕ}
    (hn : 1 ≤ n) : fidel k α L lam n < fidel k α L lam 0
```

```lean
-- Threshold.lean
theorem ground_not_eigen {k : ℝ} (hk : 0 < k) {a b : ℝ} (hab : a < b)
    {u : Lp ℝ 2 (EichlerKernel.lebI a b)}
    (hu : u =ᵐ[EichlerKernel.lebI a b] fun t => Real.exp ((k - 1) * t / 2)) (r : ℝ) :
    EichlerKernel.Top k 0 a b u ≠ r • u
```

## Main paper, Section 6.1

The factor `e^{iωz}` with a RoPE frequency `ω > 0` is an inner function on the upper half-plane.

```lean
-- Threshold.lean
theorem rope_inner {ω : ℝ} (hω : 0 < ω) :
    Differentiable ℂ (fun z : ℂ => exp (I * ω * z)) ∧
      (∀ x : ℝ, ‖exp (I * ω * x)‖ = 1) ∧ ∀ z : ℂ, 0 < z.im → ‖exp (I * ω * z)‖ < 1

theorem rope_freq_pos {base : ℝ} (hb : 0 < base) (l d : ℝ) : 0 < base ^ (-(2 * l) / d)
```

## Main paper, Section 6.2, the text after Hypothesis 6.2

`(y^k u')' = 0` has the solutions `u = A + B y^{1-k}`. `|u|` has no interior maximum. It is largest at `y = ε` when `AB ≥ 0`, `B ≠ 0`, and it can be largest at the current token only when `A` and `B` have opposite signs.

```lean
-- Threshold.lean
theorem harmonic_iff (hk : k ≠ 1) (hε : 0 < ε) (hY : ε < Y) {u u' : ℝ → ℝ}
    (hu : ∀ y ∈ Set.Icc ε Y, HasDerivWithinAt u (u' y) (Set.Icc ε Y) y) :
    (∀ y ∈ Set.Icc ε Y, HasDerivWithinAt (fun z => z ^ k * u' z) 0 (Set.Icc ε Y) y) ↔
      ∃ A B, ∀ y ∈ Set.Icc ε Y, u y = A + B * y ^ (1 - k)

theorem no_interior_max (hk : 1 < k) (hε : 0 < ε) (hB : B ≠ 0) {y : ℝ} (hy : y ∈ Set.Ioo ε Y) :
    |A + B * y ^ (1 - k)| < max |A + B * ε ^ (1 - k)| |A + B * Y ^ (1 - k)|

theorem largest_at_oldest (hk : 1 < k) (hε : 0 < ε) (hB : B ≠ 0) (hAB : 0 ≤ A * B) {y : ℝ}
    (hy : y ∈ Set.Ioc ε Y) : |A + B * y ^ (1 - k)| < |A + B * ε ^ (1 - k)|

theorem largest_at_current (hk : 1 < k) (hε : 0 < ε) (hY : ε < Y) (hB : B ≠ 0)
    (h : ∀ y ∈ Set.Icc ε Y, |A + B * y ^ (1 - k)| ≤ |A + B * Y ^ (1 - k)|) : A * B < 0

theorem largest_at_current_occurs (hk : 1 < k) (hε : 0 < ε) {y : ℝ}
    (hy : y ∈ Set.Ico ε Y) :
    |-ε ^ (1 - k) + 1 * y ^ (1 - k)| < |-ε ^ (1 - k) + 1 * Y ^ (1 - k)|
```

## Main paper, Proposition 6.3 (General regularity)

The truncated filter is the Galerkin solution for `a(u,v) = ⟨T_K u, v⟩ + λ⟨u, v⟩` on the span of the first `r` eigenfunctions of `T_K`. For `ĝ` in the domain of `L_k^m` and `r ≥ 1` the truncation in the eigenbasis of `L_k` satisfies `‖ĝ - ĝ^{(r)}‖² ≤ λ_r^{-2m} ‖L_k^m ĝ‖² = O(r^{-4m})`, equation (4). For `ĝ` in the reproducing kernel space `H_K` the tail in the eigenbasis of `T_K` is at most `σ_r ‖ĝ‖²_{H_K}`.

```lean
-- Galerkin.lean
noncomputable def tikhonovForm (k ε Y lam : ℝ) (u v : Lp ℝ 2 (measK k ε Y)) : ℝ :=
  ⟪opK k ε Y u, v⟫_ℝ + lam * ⟪u, v⟫_ℝ

theorem galerkin (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opK k ε Y) σ ψ) {l : ℝ} (hl : 0 < l)
    (g : Lp ℝ 2 (measK k ε Y)) (r : ℕ) :
    (∀ u ∈ Submodule.span ℝ (ψ '' Set.Iio r),
      (∀ v ∈ Submodule.span ℝ (ψ '' Set.Iio r), tikhonovForm k ε Y l u v = ⟪opK k ε Y g, v⟫_ℝ) ↔
        u = trunc ψ r (filterOp (opK k ε Y) l g)) ∧
    trunc ψ r (filterOp (opK k ε Y) l g) ∈ Submodule.span ℝ (ψ '' Set.Iio r) ∧
    trunc ψ r (filterOp (opK k ε Y) l g) =
      ∑ n ∈ range r, (σ n / (σ n + l) * ⟪ψ n, g⟫_ℝ) • ψ n

theorem truncation_bound (hε : 0 < ε) (hY : ε < Y) {m r : ℕ} (hr : 1 ≤ r)
    {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) :
    ∫ y in ε..Y, ‖g y - ∑ n ∈ range r, phi k ε Y n y • vcoeff k ε Y g n‖ ^ 2 * y ^ (k - 2) ≤
      lam k (Real.log (Y / ε)) r ^ (-(2 * m : ℤ)) * ∫ y in ε..Y, ‖w y‖ ^ 2 * y ^ (k - 2)

theorem truncation_isBigO (hε : 0 < ε) (hY : ε < Y) {m : ℕ}
    {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) :
    (fun r : ℕ => ∫ y in ε..Y, ‖g y - ∑ n ∈ range r, phi k ε Y n y • vcoeff k ε Y g n‖ ^ 2 *
      y ^ (k - 2)) =O[atTop] fun r : ℕ => (r : ℝ) ^ (-(4 * m : ℤ))

theorem truncation_isBigO_two (hε : 0 < ε) (hY : ε < Y) {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y 2 (fun y => g y i) (fun y => w y i)) :
    (fun r : ℕ => ∫ y in ε..Y, ‖g y - ∑ n ∈ range r, phi k ε Y n y • vcoeff k ε Y g n‖ ^ 2 *
      y ^ (k - 2)) =O[atTop] fun r : ℕ => (r : ℝ) ^ (-8 : ℤ)

theorem truncation_bound_fails (hε : 0 < ε) (hY : ε < Y) :
    lam k (Real.log (Y / ε)) 0 = 0 ∧ IsIter k ε Y 1 (fun _ => 1) (fun _ => 0) ∧
      ∀ C : ℝ, C * ∫ y in ε..Y, (0 : ℝ) ^ 2 * y ^ (k - 2) <
        ∫ y in ε..Y, (1 : ℝ) ^ 2 * y ^ (k - 2)
```

```lean
-- Reproducing.lean
theorem exists_rkhs {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) (Y : ℝ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Set.Icc ε Y) ℝ),
      ∀ y y' : Set.Icc ε Y, RKHS.kernel H y y' 1 = ((y : ℝ) + y') ^ (-k)

-- assumes [CompleteSpace H]
theorem rkhs_norm_sq [SFinite μ] (hμ : IntervalMeasure μ a b) (hsq : SqKer μ K)
    (hKc : ContinuousOn (uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
    (hK : ∀ x y : Set.Icc a b, RKHS.kernel H x y 1 = K x y) (he : EigenSeq (intOp μ K) σ ψ)
    (hT : IsCompactOperator (intOp μ K)) (hi : ∀ u, intOp μ K u = 0 → u = 0) :
    (∀ (g : H) (f : Lp ℝ 2 μ), f =ᵐ[μ] Set.IccExtend hμ.lt.le g →
      HasSum (fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n) (‖g‖ ^ 2)) ∧
    ∀ f : Lp ℝ 2 μ, Summable (fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n) →
      ∃ g : H, f =ᵐ[μ] Set.IccExtend hμ.lt.le g

-- assumes [CompleteSpace H]
theorem rkhs_norm_eichler (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hK : ∀ y y' : Set.Icc ε Y, RKHS.kernel H y y' 1 = ((y : ℝ) + y') ^ (-k))
    {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opK k ε Y) σ ψ) :
    (∀ (g : H) (f : Lp ℝ 2 (measK k ε Y)), f =ᵐ[measK k ε Y] Set.IccExtend hY.le g →
      HasSum (fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n) (‖g‖ ^ 2)) ∧
    ∀ f : Lp ℝ 2 (measK k ε Y), Summable (fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n) →
      ∃ g : H, f =ᵐ[measK k ε Y] Set.IccExtend hY.le g

theorem rkhs_tail (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (measK k ε Y)},
      EigenSeq (opK k ε Y) σ ψ → (∀ r, σ r ≤ C * q ^ r) ∧
        ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
          [RKHS ℝ E (Set.Icc ε Y) ℝ],
          (∀ y y' : Set.Icc ε Y, RKHS.kernel E y y' 1 = ((y : ℝ) + y') ^ (-k)) →
          ∀ (g : E) (f : Lp ℝ 2 (measK k ε Y)), f =ᵐ[measK k ε Y] Set.IccExtend hY.le g → ∀ r,
            ‖f - ∑ n ∈ range r, ⟪ψ n, f⟫_ℝ • ψ n‖ ^ 2 ≤ σ r * ‖g‖ ^ 2
```

## Supplement, Definition 1.1 (Recency operator)

`L_k f = -y^{2-k} ∂_y(y^k ∂_y f)` on `(0,∞)`, as the Friedrichs extension of the closable form `∫_0^∞ |f'(y)|² y^k dy` on `C_c^∞((0,∞))`. The extension is positive and self-adjoint on `L²(y^{k-2}dy)`.

```lean
-- Liouville.lean
noncomputable def petersson (k : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun y => ENNReal.ofReal (y ^ (k - 2))

noncomputable def recExpr (k : ℝ) (f : ℝ → 𝕜) (y : ℝ) : 𝕜 :=
  -(y ^ (2 - k) • deriv (fun z => z ^ k • deriv f z) y)
```

```lean
-- Schroedinger.lean
def TestFun (s : Set ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ s}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ =>
    ⟨h1.add h1', h2.add h2', (tsupport_add _ _).trans (union_subset h3 h3')⟩
  smul_mem' := fun c f ⟨h1, h2, h3⟩ =>
    ⟨contDiff_const.smul h1, h2.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) f).trans h3⟩

noncomputable def testD (s : Set ℝ) : TestFun s →ₗ[ℂ] TestFun s where
  toFun f := ⟨deriv f, (contDiff_infty_iff_deriv.1 (test_contDiff f)).2, (test_compact f).deriv,
    tsupport_deriv_subset.trans (test_tsupport_subset f)⟩
  map_add' f g := by
    ext t
    exact deriv_add ((test_differentiable f) t) ((test_differentiable g) t)
  map_smul' c f := by
    ext t
    exact deriv_const_smul c ((test_differentiable f) t)

noncomputable def opOf (ι : T →ₗ[ℂ] H) (δ : T →ₗ[ℂ] K) : H →ₗ.[ℂ] K :=
  (LinearMap.range (ι.prod δ)).toLinearPMap
```

```lean
-- Friedrichs.lean
noncomputable def toPet (k : ℝ) : TestFun (Ioi 0) →ₗ[ℂ] Lp ℂ 2 (petersson k) where
  toFun f := (memLp_petersson k f).toLp _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def recForm (k : ℝ) : Lp ℂ 2 (petersson k) →ₗ.[ℂ] Lp ℂ 2 (petersson (k + 2)) :=
  opOf (toPet k) (toPet (k + 2) ∘ₗ testD (Ioi 0))

theorem recForm_norm_sq (k : ℝ) (f : TestFun (Ioi 0)) :
    ‖toPet (k + 2) (testD (Ioi 0) f)‖ ^ 2 =
      ∫ y in Ioi (0 : ℝ), ‖deriv (f : ℝ → ℂ) y‖ ^ 2 * y ^ k

theorem isClosable_recForm (k : ℝ) : (recForm k).IsClosable
```

```lean
-- FormOperator.lean
def friedrichsGraph (d : H →ₗ.[𝕜] K) : Submodule 𝕜 (H × H) where
  carrier := {p | ∃ g, (p.1, g) ∈ d.graph.topologicalClosure ∧
    ∀ v : d.domain, ⟪d v, g⟫_𝕜 = ⟪(v : H), p.2⟫_𝕜}
  zero_mem' := ⟨0, Submodule.zero_mem _, fun v => by simp⟩
  add_mem' := by
    rintro p q ⟨g, h1, h2⟩ ⟨g', h1', h2'⟩
    exact ⟨g + g', Submodule.add_mem _ h1 h1', fun v => by
      rw [inner_add_right, h2, h2', Prod.snd_add, inner_add_right]⟩
  smul_mem' := by
    rintro c p ⟨g, h1, h2⟩
    exact ⟨c • g, Submodule.smul_mem _ c h1, fun v => by
      rw [inner_smul_right, h2, Prod.smul_snd, inner_smul_right]⟩

noncomputable def friedrichs (d : H →ₗ.[𝕜] K) : H →ₗ.[𝕜] H := (friedrichsGraph d).toLinearPMap

theorem mem_friedrichs_graph {d : H →ₗ.[𝕜] K} (hd : Dense (d.domain : Set H)) (hc : d.IsClosable)
    {u w : H} : (u, w) ∈ (friedrichs d).graph ↔ ∃ g, (u, g) ∈ d.graph.topologicalClosure ∧
      ∀ v : d.domain, ⟪d v, g⟫_𝕜 = ⟪(v : H), w⟫_𝕜

-- assumes [CompleteSpace H]; [CompleteSpace K]
theorem friedrichs_isSelfAdjoint (hd : Dense (d.domain : Set H)) (hc : d.IsClosable) :
    IsSelfAdjoint (friedrichs d)

theorem friedrichs_nonneg (hd : Dense (d.domain : Set H)) (hc : d.IsClosable)
    (u : (friedrichs d).domain) :
    ⟪(u : H), friedrichs d u⟫_𝕜 = (RCLike.re ⟪(u : H), friedrichs d u⟫_𝕜 : 𝕜) ∧
      0 ≤ RCLike.re ⟪(u : H), friedrichs d u⟫_𝕜
```

```lean
-- Friedrichs.lean
noncomputable def recency (k : ℝ) : Lp ℂ 2 (petersson k) →ₗ.[ℂ] Lp ℂ 2 (petersson k) :=
  friedrichs (recForm k)

theorem recency_isSelfAdjoint (k : ℝ) : IsSelfAdjoint (recency k)

theorem recency_nonneg (k : ℝ) (u : (recency k).domain) :
    ⟪(u : Lp ℂ 2 (petersson k)), recency k u⟫_ℂ =
        ((⟪(u : Lp ℂ 2 (petersson k)), recency k u⟫_ℂ).re : ℂ) ∧
      0 ≤ (⟪(u : Lp ℂ 2 (petersson k)), recency k u⟫_ℂ).re

theorem recency_test (k : ℝ) (f : TestFun (Ioi 0)) :
    ∃ h : MemLp (recExpr k (f : ℝ → ℂ)) 2 (petersson k),
      (toPet k f, h.toLp _) ∈ (recency k).graph
```

## Supplement, Definition 1.2 and Lemma 1.3 (Liouville unitary)

`(U f)(t) = e^{(k-1)t/2} f(e^t)` is a unitary isomorphism of `L²((0,∞), y^{k-2}dy)` onto `L²(ℝ, dt)`, with the inverse `g ↦ e^{-(k-1)t/2} g(log y)`.

```lean
-- Liouville.lean
noncomputable def lio (k : ℝ) (f : ℝ → 𝕜) (t : ℝ) : 𝕜 :=
  Real.exp ((k - 1) * t / 2) • f (Real.exp t)

noncomputable def lioInv (k : ℝ) (g : ℝ → 𝕜) (y : ℝ) : 𝕜 :=
  Real.exp (-((k - 1) * Real.log y / 2)) • g (Real.log y)

theorem map_exp_petersson (k : ℝ) :
    Measure.map Real.exp (volume.withDensity fun t => ENNReal.ofReal (Real.exp ((k - 1) * t))) =
      petersson k

theorem eLpNorm_lio (k : ℝ) {f : ℝ → 𝕜} (hf : AEStronglyMeasurable f (petersson k)) :
    eLpNorm (lio k f) 2 volume = eLpNorm f 2 (petersson k)

noncomputable def lioU (𝕜 : Type*) [RCLike 𝕜] (k : ℝ) :
    Lp 𝕜 2 (petersson k) ≃ₗᵢ[𝕜] Lp 𝕜 2 (volume : Measure ℝ) where
  toFun f := (memLp_lio k (Lp.memLp f)).toLp _
  invFun g := (memLp_lioInv k (Lp.memLp g)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(ae_petersson k).1 (Lp.coeFn_add f g)] with t ht
    simp only [lio, Pi.add_apply, ht, smul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(ae_petersson k).1 (Lp.coeFn_smul c f)] with t ht
    simp only [lio, Pi.smul_apply, ht, smul_eq_mul, mul_smul_comm]
  left_inv f := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    rw [EventuallyEq, ae_petersson]
    filter_upwards [(memLp_lio k (Lp.memLp f)).coeFn_toLp] with t ht
    rw [lioInv, Real.log_exp, ht, lio, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_smul]
  right_inv g := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    filter_upwards [(ae_petersson k).1 (memLp_lioInv k (Lp.memLp g)).coeFn_toLp] with t ht
    rw [lio, ht]
    exact congrFun (lio_lioInv k _) t
  norm_map' f := by
    change ‖(memLp_lio k (Lp.memLp f)).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_lio k (Lp.aestronglyMeasurable f), Lp.norm_def]

theorem lioU_apply (k : ℝ) (f : Lp 𝕜 2 (petersson k)) :
    lioU 𝕜 k f =ᵐ[volume] fun t => Real.exp ((k - 1) * t / 2) • f (Real.exp t)

theorem lioU_symm_apply (k : ℝ) (g : Lp 𝕜 2 (volume : Measure ℝ)) :
    (lioU 𝕜 k).symm g =ᵐ[petersson k]
      fun y => Real.exp (-((k - 1) * Real.log y / 2)) • g (Real.log y)
```

## Supplement, Lemma 1.4 (Liouville normal form)

`U L_k U⁻¹ = -∂_t² + V_0(k)` with `V_0(k) = (k-1)²/4`, equation (1).

```lean
-- Liouville.lean
noncomputable def V0 (k : ℝ) : ℝ := (k - 1) ^ 2 / 4

theorem liouville_identity (k : ℝ) {g g' g'' : ℝ → 𝕜} (h1 : ∀ t, HasDerivAt g (g' t) t)
    (h2 : ∀ t, HasDerivAt g' (g'' t) t) (t : ℝ) :
    lio k (recExpr k (lioInv k g)) t = -g'' t + V0 k • g t
```

```lean
-- Schroedinger.lean
noncomputable def toL2 : TestFun univ →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (test_memLp f).toLp _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def schroedingerTest (V : ℝ) : TestFun univ →ₗ[ℂ] TestFun univ :=
  -(testD univ ∘ₗ testD univ) + (V : ℂ) • LinearMap.id

noncomputable def schroedingerMin (V : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  opOf toL2 (toL2 ∘ₗ schroedingerTest V)

noncomputable def schroedinger (V : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) := (schroedingerMin V)†

theorem mem_schroedinger_graph {V : ℝ} {g w : Lp ℂ 2 (volume : Measure ℝ)} :
    (g, w) ∈ (schroedinger V).graph ↔
      ∀ φ : TestFun univ, ⟪w, toL2 φ⟫_ℂ = ⟪g, toL2 (schroedingerTest V φ)⟫_ℂ

theorem schroedinger_isSelfAdjoint (c : ℝ) : IsSelfAdjoint (schroedinger (c ^ 2))

noncomputable def firstOrder (c : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  opOf toL2 (toL2 ∘ₗ firstTest c)

theorem friedrichs_firstOrder (c : ℝ) : friedrichs (firstOrder c) = schroedinger (c ^ 2)
```

```lean
-- Friedrichs.lean
theorem liouville_normal_form (k : ℝ) (u w : Lp ℂ 2 (petersson k)) :
    (u, w) ∈ (recency k).graph ↔ (lioU ℂ k u, lioU ℂ k w) ∈ (schroedinger (V0 k)).graph

theorem liouville_normal_form_apply (k : ℝ) :
    (∀ u, u ∈ (recency k).domain ↔ lioU ℂ k u ∈ (schroedinger (V0 k)).domain) ∧
      ∀ (u : (recency k).domain) (h : lioU ℂ k u ∈ (schroedinger (V0 k)).domain),
        lioU ℂ k (recency k u) = schroedinger (V0 k) ⟨lioU ℂ k u, h⟩
```

## Supplement, Remark 1.5 (Spectrum)

`-∂_t² + V_0` on `L²(ℝ, dt)` has purely absolutely continuous spectrum `[V_0, ∞)`, with the generalized eigenfunctions `e^{iξt}` at the eigenvalue `V_0 + ξ²`. The same holds for `L_k`. At `k = 3/2`, `V_0 = 1/16`.

```lean
-- Liouville.lean
theorem plane_wave (k ξ t : ℝ) :
    -deriv (deriv fun t : ℝ => Complex.exp (Complex.I * ξ * t)) t +
        V0 k * Complex.exp (Complex.I * ξ * t) =
      ((V0 k + ξ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * t) ∧ V0 (3 / 2) = 1 / 16
```

```lean
-- Spectrum.lean
def IsResolvent (A : H →ₗ.[ℂ] H) (z : ℂ) (R : H →L[ℂ] H) : Prop :=
  (∀ h, (R h, h + z • R h) ∈ A.graph) ∧ ∀ u w, (u, w) ∈ A.graph → R (w - z • u) = u

def InResolvent (A : H →ₗ.[ℂ] H) (z : ℂ) : Prop := ∃ R, IsResolvent A z R

def spec (A : H →ₗ.[ℂ] H) : Set ℂ := {z | ¬ InResolvent A z}

def IsSpecMeasure (A : H →ₗ.[ℂ] H) (u : H) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧
    ∀ (z : ℂ) (R), IsResolvent A z R → ⟪u, R u⟫_ℂ = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ

noncomputable abbrev ft : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierTransformₗᵢ ℝ ℂ

noncomputable def fmul (V ξ : ℝ) : ℝ := V + (2 * Real.pi * ξ) ^ 2

theorem fourier_schroedinger {V : ℝ} (hV : 0 ≤ V) (u w : Lp ℂ 2 (volume : Measure ℝ)) :
    (u, w) ∈ (schroedinger V).graph ↔
      ft w =ᵐ[volume] fun ξ => (fmul V ξ : ℂ) * ft u ξ

theorem spec_schroedinger {V : ℝ} (hV : 0 ≤ V) :
    spec (schroedinger V) = Complex.ofReal '' Ici V

theorem spec_recency (k : ℝ) : spec (recency k) = Complex.ofReal '' Ici (V0 k)

theorem no_eigenvalue {V : ℝ} (hV : 0 ≤ V) {z : ℂ} {u : Lp ℂ 2 (volume : Measure ℝ)}
    (h : (u, z • u) ∈ (schroedinger V).graph) : u = 0

theorem recency_no_eigenvalue (k : ℝ) {z : ℂ} {u : Lp ℂ 2 (petersson k)}
    (h : (u, z • u) ∈ (recency k).graph) : u = 0

theorem schroedinger_ac {V : ℝ} (hV : 0 ≤ V) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃ μ, IsSpecMeasure (schroedinger V) u μ ∧ (∀ ν, IsSpecMeasure (schroedinger V) u ν → ν = μ) ∧
      μ ≪ volume ∧ μ (Iio V) = 0 ∧ μ univ = ENNReal.ofReal (‖u‖ ^ 2)

theorem recency_ac (k : ℝ) (u : Lp ℂ 2 (petersson k)) :
    ∃ μ, IsSpecMeasure (recency k) u μ ∧ (∀ ν, IsSpecMeasure (recency k) u ν → ν = μ) ∧
      μ ≪ volume ∧ μ (Iio (V0 k)) = 0 ∧ μ univ = ENNReal.ofReal (‖u‖ ^ 2)
```

```lean
-- Stieltjes.lean
theorem stieltjes_unique {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂ν) :
    μ = ν
```

## Supplement, Lemma 2.1 (Roelcke/Bridge identity)

`V_0(k) + λ_0^Roelcke(k) = 1/4` with `λ_0^Roelcke(k) = (k/2)(1-k/2)`, equation (2). At `k = 3/2` the two numbers are `1/16` and `3/16`.

```lean
-- Weights.lean
noncomputable def roelcke (k : ℝ) : ℝ := k / 2 * (1 - k / 2)

theorem roelcke_bridge : (∀ k, V0 k + roelcke k = 1 / 4) ∧ V0 (3 / 2) = 1 / 16 ∧
    roelcke (3 / 2) = 3 / 16 ∧ roelcke (3 / 2) = 3 * V0 (3 / 2)
```

## Supplement, Remark 2.3 (Bargmann threshold), the computations

For `k ∈ (0,2)`: the squared norm of the image of a unit vector of K-type `m` under the lowering operator is `λ + m(m-2)/4` up to a constant (the Maass operators satisfy the relations that this uses); these numbers are positive for all `m ∈ k + 2ℤ` exactly when `λ > λ_0^Roelcke(k)`, and at equality the one for `m = k` is zero.

```lean
-- Weights.lean
theorem threshold_range (k : ℝ) :
    (k ∈ Set.Ioo (0 : ℝ) 2 ↔ V0 k < 1 / 4) ∧ (V0 k < 1 / 4 ↔ 0 < roelcke k)

theorem norm_lowering_sq {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {R L H : V →ₗ[𝕜] V} (hRL : ∀ v, R (L v) - L (R v) = H v)
    (hun : ∀ u v, inner 𝕜 (R u) v = -inner 𝕜 u (L v)) {m l : ℝ} {v : V}
    (hm : H v = (m : 𝕜) • v)
    (hl : -((4 : 𝕜)⁻¹ • (H (H v) + (2 : 𝕜) • R (L v) + (2 : 𝕜) • L (R v))) = (l : 𝕜) • v) :
    ‖L v‖ ^ 2 = (l + m * (m - 2) / 4) * ‖v‖ ^ 2

theorem bargmann_threshold {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 2) :
    (∀ n : ℤ, (k + 2 * n) * (k + 2 * n - 2) < 0 ↔ n = 0) ∧
    (∀ l : ℝ, (∀ n : ℤ, 0 < l + (k + 2 * n) * (k + 2 * n - 2) / 4) ↔ roelcke k < l) ∧
    (∀ l m : ℝ, l - m / 2 * (1 - m / 2) = l + m * (m - 2) / 4) ∧
    roelcke k + k * (k - 2) / 4 = 0 ∧ (roelcke k = 1 / 4 ↔ k = 1) ∧ roelcke k ≤ 1 / 4
```

```lean
-- Casimir.lean
-- assumes hF : ContDiffAt ℝ 2 F τ
theorem maass_commutator (k : ℝ) :
    raise (k - 2) (lower k F) τ - lower (k + 2) (raise k F) τ = k * F τ

-- assumes hF : ContDiffAt ℝ 2 F τ
theorem maass_casimir (k : ℝ) :
    -((k ^ 2 * F τ + 2 * raise (k - 2) (lower k F) τ + 2 * lower (k + 2) (raise k F) τ) / 4) =
      -τ.im ^ 2 * (fderiv ℝ (fderiv ℝ F) τ 1 1 + fderiv ℝ (fderiv ℝ F) τ I I) +
        I * k * τ.im * fderiv ℝ F τ 1
```

## Supplement, Remark 3.1 (Catalogue of K-type intertwiners)

The Maass operators shift the weight by `±2`, the shadow operator and the Eichler integral take `k` to `2-k`, and the Bol operator takes `2-k` to `k`. The weights reached from `k` are `(k+2ℤ) ∪ (-k+2ℤ)`; `k - 1/2` is among them only when `k ∈ 1/4 + ℤ`; from `3/2` one reaches `1/2 + ℤ`, and not 1.

```lean
-- Intertwiners.lean
noncomputable def dtau (F : ℂ → ℂ) (τ : ℂ) : ℂ := (fderiv ℝ F τ 1 - I * fderiv ℝ F τ I) / 2

noncomputable def dbar (F : ℂ → ℂ) (τ : ℂ) : ℂ := (fderiv ℝ F τ 1 + I * fderiv ℝ F τ I) / 2

noncomputable def raise (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ := (τ - conj τ) * dtau F τ + k / 2 * F τ

noncomputable def lower (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -(τ - conj τ) * dbar F τ - k / 2 * F τ

noncomputable def shadow (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  2 * I * ((τ.im ^ k : ℝ) : ℂ) * conj (dbar F τ)

noncomputable def bol (n : ℕ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ ^ (n + 1) * iteratedDeriv (n + 1) F τ

structure SL2 where
  /-- upper left entry -/
  a : ℝ
  /-- upper right entry -/
  b : ℝ
  /-- lower left entry -/
  c : ℝ
  /-- lower right entry -/
  d : ℝ
  det : a * d - b * c = 1

noncomputable def SL2.den (γ : SL2) (τ : ℂ) : ℂ := γ.c * τ + γ.d

noncomputable def SL2.act (γ : SL2) (τ : ℂ) : ℂ := (γ.a * τ + γ.b) / γ.den τ

noncomputable def slash (k : ℝ) (γ : SL2) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  γ.den τ ^ (-k : ℂ) * F (γ.act τ)

noncomputable def slashK (k : ℝ) (γ : SL2) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (γ.den τ / ‖γ.den τ‖) ^ (-k : ℂ) * F (γ.act τ)

theorem raise_slashK (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) (hF : DifferentiableAt ℝ F (γ.act τ)) :
    raise k (slashK k γ F) τ = slashK (k + 2) γ (raise k F) τ

theorem lower_slashK (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) (hF : DifferentiableAt ℝ F (γ.act τ)) :
    lower k (slashK k γ F) τ = slashK (k - 2) γ (lower k F) τ

theorem shadow_slash (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) (hF : DifferentiableAt ℝ F (γ.act τ)) :
    shadow k (slash k γ F) τ = slash (2 - k) γ (shadow k F) τ

theorem bol_identity (hF : DifferentiableOn ℂ F {z | 0 < z.im}) (n : ℕ) :
    ∀ τ : ℂ, 0 < τ.im → iteratedDeriv (n + 1) (fun z => γ.den z ^ n * F (γ.act z)) τ =
      (γ.den τ)⁻¹ ^ (n + 2) * iteratedDeriv (n + 1) F (γ.act τ)

theorem bol_slash (hF : DifferentiableOn ℂ F {z | 0 < z.im}) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    bol n (slash (2 - (n + 2 : ℕ)) γ F) τ = slash (n + 2 : ℕ) γ (bol n F) τ
```

```lean
-- EichlerIntegral.lean
def upper : Set ℂ := {z | 0 < z.im}

def IsEichler (n : ℕ) (f F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F upper ∧ ∀ τ ∈ upper, bol n F τ = f τ

theorem eichler_slash {n : ℕ} {f F : ℂ → ℂ} (γ : SL2) (h : IsEichler n f F) :
    IsEichler n (slash (n + 2 : ℕ) γ f) (slash (2 - (n + 2 : ℕ)) γ F)

theorem eichler_exists (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f upper) :
    ∃ F, IsEichler n f F

theorem eichler_unique {n : ℕ} {f F : ℂ → ℂ} (h : IsEichler n f F) (G : ℂ → ℂ) :
    IsEichler n f G ↔
      ∃ a : ℕ → ℂ, ∀ τ ∈ upper, G τ = F τ + ∑ i ∈ range (n + 1), a i * τ ^ i

theorem eichler_period {n : ℕ} {f F : ℂ → ℂ} (γ : SL2) (h : IsEichler n f F)
    (hf : ∀ τ ∈ upper, slash (n + 2 : ℕ) γ f τ = f τ) :
    ∃ a : ℕ → ℂ, ∀ τ ∈ upper,
      slash (2 - (n + 2 : ℕ)) γ F τ = F τ + ∑ i ∈ range (n + 1), a i * τ ^ i
```

```lean
-- Weights.lean
inductive Step : ℝ → ℝ → Prop
  | up (k : ℝ) : Step k (k + 2)
  | down (k : ℝ) : Step k (k - 2)
  | dual (k : ℝ) : Step k (2 - k)

theorem reachable_iff (k m : ℝ) :
    ReflTransGen Step k m ↔ (∃ n : ℤ, m = k + 2 * n) ∨ ∃ n : ℤ, m = -k + 2 * n

theorem half_shift (k : ℝ) : ReflTransGen Step k (k - 1 / 2) ↔ ∃ n : ℤ, k = 1 / 4 + n

theorem from_three_halves (m : ℝ) :
    (ReflTransGen Step (3 / 2) m ↔ ∃ n : ℤ, m = 1 / 2 + n) ∧ ¬ ReflTransGen Step (3 / 2) 1
```

## Supplement, Remark 3.1, the weights that an intertwiner can reach

The table does not have every intertwiner, but no intertwiner reaches a weight that its operators do not reach: a nonzero real-linear map that carries the action of weight `k` to the action of weight `m` exists exactly when `m ∈ (k+2ℤ) ∪ (-k+2ℤ)`, and there is none from `3/2` to `1`. `F ↦ y^k conj F` takes weight `k` to weight `-k` and is not in the table.

```lean
-- NoOther.lean
def SL2.negOne : SL2 := ⟨-1, 0, 0, -1, by norm_num⟩

def Intertwines (A : ℝ → SL2 → (ℂ → ℂ) → ℂ → ℂ) (k m : ℝ) (V : Submodule ℂ (ℂ → ℂ))
    (T : V →ₗ[ℝ] (ℂ → ℂ)) : Prop :=
  ∀ (γ : SL2) (F G : V), (∀ τ : ℂ, 0 < τ.im → (G : ℂ → ℂ) τ = A k γ F τ) →
    ∀ τ : ℂ, 0 < τ.im → T G τ = A m γ (T F) τ

def NonzeroOn (V : Submodule ℂ (ℂ → ℂ)) (T : V →ₗ[ℝ] (ℂ → ℂ)) : Prop :=
  ∃ (F : V) (τ : ℂ), 0 < τ.im ∧ T F τ ≠ 0

theorem intertwiner_weight {k m : ℝ} {V : Submodule ℂ (ℂ → ℂ)} {T : V →ₗ[ℝ] (ℂ → ℂ)}
    (h : Intertwines slash k m V T ∨ Intertwines slashK k m V T) (h0 : NonzeroOn V T) :
    ReflTransGen Step k m

theorem no_intertwiner_three_halves_one {V : Submodule ℂ (ℂ → ℂ)} {T : V →ₗ[ℝ] (ℂ → ℂ)}
    (h : Intertwines slash (3 / 2) 1 V T ∨ Intertwines slashK (3 / 2) 1 V T) (F : V) {τ : ℂ}
    (hτ : 0 < τ.im) : T F τ = 0

def smoothFn : Submodule ℂ (ℂ → ℂ) where
  carrier := {F | ContDiffOn ℝ ∞ F {τ | 0 < τ.im}}
  add_mem' := ContDiffOn.add
  zero_mem' := contDiffOn_const
  smul_mem' _ _ h := contDiffOn_const.mul h

theorem intertwiner_iff (k m : ℝ) :
    ((∃ T, Intertwines slash k m smoothFn T ∧ NonzeroOn smoothFn T) ↔ ReflTransGen Step k m) ∧
    ((∃ T, Intertwines slashK k m smoothFn T ∧ NonzeroOn smoothFn T) ↔
      ReflTransGen Step k m)

theorem conj_slash (k : ℝ) (γ : SL2) (F : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ((τ.im ^ k : ℝ) : ℂ) * conj (slash k γ F τ) =
      slash (-k) γ (fun z => ((z.im ^ k : ℝ) : ℂ) * conj (F z)) τ

theorem conj_slashK (k : ℝ) (γ : SL2) (F : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    conj (slashK k γ F τ) = slashK (-k) γ (fun z => conj (F z)) τ
```

## Supplement, Remark 3.1, an operator on modular forms that is not an intertwiner

The remark is about intertwiners only. Before the correction of 25 December 2026 it said that all "canonical" operators on modular and Maass forms arise as intertwiners. The multiplication by a fixed modular form does not: it shifts the weight by the weight of this form. With `θ(τ) = ∑ e^{πi n² τ}`, of weight `1/2` for `S = (0, -1; 1, 0)` and `T² = (1, 2; 0, 1)`, it takes weight `3/2` to weight `2`, and with `y^{1/2} conj θ` to weight `1`. (`jacobiTheta` is Mathlib's `θ`.)

```lean
-- Theta.lean
theorem mul_slash (j k : ℝ) (γ : SL2) (G F : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    slash (j + k) γ (fun z => G z * F z) τ = slash j γ G τ * slash k γ F τ

def SL2.S : SL2 := ⟨0, -1, 1, 0, by norm_num⟩

def SL2.Tsq : SL2 := ⟨1, 2, 0, 1, by norm_num⟩

theorem theta_S {τ : ℂ} (hτ : 0 < τ.im) :
    slash (1 / 2) SL2.S jacobiTheta τ = exp (-(Real.pi / 4 * I)) * jacobiTheta τ

theorem theta_T_sq (τ : ℂ) : slash (1 / 2) SL2.Tsq jacobiTheta τ = jacobiTheta τ

theorem theta_cube {τ : ℂ} (hτ : 0 < τ.im) :
    slash (3 / 2) SL2.S (fun z => jacobiTheta z ^ 3) τ =
        exp (-(3 * Real.pi / 4 * I)) * jacobiTheta τ ^ 3 ∧
      slash (3 / 2) SL2.Tsq (fun z => jacobiTheta z ^ 3) τ = jacobiTheta τ ^ 3

theorem mul_theta_weight {F : ℂ → ℂ} {a b : ℂ}
    (hS : ∀ τ : ℂ, 0 < τ.im → slash (3 / 2) SL2.S F τ = a * F τ)
    (hT : ∀ τ : ℂ, 0 < τ.im → slash (3 / 2) SL2.Tsq F τ = b * F τ) {τ : ℂ} (hτ : 0 < τ.im) :
    (slash 2 SL2.S (fun z => jacobiTheta z * F z) τ =
        exp (-(Real.pi / 4 * I)) * a * (jacobiTheta τ * F τ) ∧
      slash 2 SL2.Tsq (fun z => jacobiTheta z * F z) τ = b * (jacobiTheta τ * F τ)) ∧
    slash 1 SL2.S (fun z => ((z.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * conj (jacobiTheta z) * F z) τ =
        exp (Real.pi / 4 * I) * a *
          (((τ.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * conj (jacobiTheta τ) * F τ) ∧
      slash 1 SL2.Tsq (fun z => ((z.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * conj (jacobiTheta z) * F z) τ =
        b * (((τ.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * conj (jacobiTheta τ) * F τ)

def mulBy (V : Submodule ℂ (ℂ → ℂ)) (H : ℂ → ℂ) : V →ₗ[ℝ] (ℂ → ℂ) where
  toFun F := H * F
  map_add' F G := by simp [mul_add]
  map_smul' c F := by ext z; simp; ring

theorem mul_theta_not_intertwines {V : Submodule ℂ (ℂ → ℂ)}
    (hV : (fun z => jacobiTheta z ^ 3) ∈ V) :
    ¬ Intertwines slash (3 / 2) 2 V (mulBy V jacobiTheta) ∧
      ¬ Intertwines slash (3 / 2) 1 V
        (mulBy V fun z => ((z.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * conj (jacobiTheta z))
```

## Supplement, Remark 3.1, the last paragraph

`-∂_t² + (1-k)∂_t` is `L_k` in the coordinate `t = log y`, and on the flat measure the self-adjointness condition gives `k = 1`.

```lean
-- Flat.lean
theorem flat_expr (k : ℝ) {g g' g'' : ℝ → ℂ} (h1 : ∀ t, HasDerivAt g (g' t) t)
    (h2 : ∀ t, HasDerivAt g' (g'' t) t) (t : ℝ) :
    recExpr k (fun y => g (Real.log y)) (Real.exp t) = -g'' t + (1 - k) • g' t

noncomputable def flatTest (k : ℝ) : TestFun univ →ₗ[ℂ] TestFun univ :=
  -(testD univ ∘ₗ testD univ) + ((1 - k : ℝ) : ℂ) • testD univ

theorem flat_symmetric_iff (k : ℝ) :
    (∀ φ ψ : TestFun univ, ⟪toL2 (flatTest k φ), toL2 ψ⟫_ℂ = ⟪toL2 φ, toL2 (flatTest k ψ)⟫_ℂ) ↔
      k = 1
```
