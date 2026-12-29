# Mock Modular Forms and the Geometry of Forgetting: Classical Foundations for Spectral Memory: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`mock-modular-foundations`](https://github.com/johnzfitch/mock-modular-foundations). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Definitions 2.1 and 2.4, Theorems 2.6, 2.8 and 2.9, Remarks 2.2, 2.3, 2.5, 2.7 and 2.10

A mock modular form `f` of weight `k` with shadow `g`, its completion `F̂ = f + g*`, `Δ_k F̂ = 0`, `ξ_k F̂ = -g`, and the transformation law. By Definition 2.1 `g` is a cusp form if `k ≤ 1`, and `F̂` has at most linear exponential growth at each cusp; in the library these are hypotheses of the theorems that need them. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `IsMock`, `completion`, `IsHarmonicMaass`, `laplacian_completion`, `xi_completion`, `slash_completion_iff`. The proof of Theorem 2.9 writes `P_γ` for `g*|_k γ - g*`; the function `cocycle k g γ` of the library is the integral of equation (8) and has the opposite sign. The last sentence of Remark 2.10, that `g` is the only form whose cocycle cancels the defect of `f`, is `shadow_unique_of_cocycle` below.

## Theorem 3.1, equations (7) and (8)

`f|_k γ_m - f = Φ_m` with `Φ_m(τ) = c_k ∫_{1/m}^{i∞} conj(g(-z̄)) (z+τ)^{-k} dz`. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `period_defect`, `shift_defect`.

## Equation (9), the norm of `Φ_m`

`⟨Φ_m, Φ_m⟩ = ∫ |Φ_m(τ)|² y^{k-2} dx dy` over the standard fundamental domain. The integral is finite, which the paper uses without saying so: `|Φ_m(τ)| ≤ C (Im τ)^{-a}` for `Im τ ≥ 1/2` and some `a > (k-1)/2`.

```lean
-- PeriodNorm.lean
def stdDomain : Set ℂ := {τ | 0 < τ.im ∧ |τ.re| ≤ 1 / 2 ∧ 1 ≤ ‖τ‖}

noncomputable def petNormSq (k : ℝ) (D : Set ℂ) (F : ℂ → ℂ) : ℝ :=
  ∫ τ in D, ‖F τ‖ ^ 2 * τ.im ^ (k - 2)

theorem cocycle_decay [Γ.FiniteIndex] (hk : 0 < k)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    ∃ a C : ℝ, (k - 1) / 2 < a ∧ 0 ≤ C ∧
      ∀ τ : ℂ, 1 / 2 ≤ τ.im → ‖cocycle k g γ τ‖ ≤ C * τ.im ^ (-a)

theorem period_norm_finite [Γ.FiniteIndex] (hk : 0 < k) (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {m : ℕ} (hm : 1 ≤ m)
    (hγ : shift m ∈ Γ) :
    IntegrableOn (fun τ => ‖periodFun k g m τ‖ ^ 2 * τ.im ^ (k - 2)) stdDomain
```

## Theorem 3.5(i) (Bergman extension)

The reconstruction `f*(y) = Σ α_j (y+y_j)^{-k}` extends uniquely to `f̂* ∈ A²_k(ℍ)`, holomorphic on the upper half-plane. The membership needs `k > 1`, the condition of the theorem; for `k ≤ 1` no kernel function lies in `A²_k(ℍ)`.

```lean
-- Extension.lean
noncomputable def reconstruction (k : ℝ) (α : ι → ℂ) (y : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ j, α j * ((t + y j) ^ (-k) : ℝ)

noncomputable def extension (k : ℝ) (α : ι → ℂ) (y : ι → ℝ) (τ : ℂ) : ℂ :=
  I ^ (k : ℂ) * ∑ j, α j * (τ + y j * I) ^ (-(k : ℂ))

theorem extension_axis (hy : ∀ j, 0 < y j) {t : ℝ} (ht : 0 < t) :
    extension k α y (t * I) = reconstruction k α y t

theorem extension_differentiableOn (hy : ∀ j, 0 < y j) :
    DifferentiableOn ℂ (extension k α y) upperHalfPlaneSet

theorem extension_unique (hy : ∀ j, 0 < y j) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (h : ∀ t : ℝ, 0 < t → F (t * I) = reconstruction k α y t) :
    EqOn F (extension k α y) upperHalfPlaneSet
```

```lean
-- BergmanKernel.lean
noncomputable def bergMeasure (k : ℝ) : Measure ℂ :=
  (volume.restrict upperHalfPlaneSet).withDensity fun τ => ENNReal.ofReal (τ.im ^ (k - 2))

noncomputable def kerF (k y : ℝ) (τ : ℂ) : ℂ := (τ + y * I) ^ (-(k : ℂ))

noncomputable def bergC (k : ℝ) : ℝ := 4 * Real.pi * 2 ^ (-k) / (k - 1)
```

```lean
-- Bergman.lean
structure InBergman (k : ℝ) (F : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ F upperHalfPlaneSet
  memLp : MemLp F 2 (bergMeasure k)

noncomputable def bergNormSq (k : ℝ) (F : ℂ → ℂ) : ℝ := ∫ τ, ‖F τ‖ ^ 2 ∂bergMeasure k

theorem extension_mem_bergman (hk : 1 < k) (hy : ∀ j, 0 < y j) :
    InBergman k (extension k α y) ∧ ((bergNormSq k (extension k α y) : ℝ) : ℂ) =
      bergC k * ∑ i, ∑ j, conj (α i) * α j * (((y i + y j) ^ (-k) : ℝ) : ℂ)

theorem extension_not_mem_bergman (hk : k ≤ 1) {s : ℝ} (hs : 0 < s) :
    ¬ InBergman k (extension k (fun _ : Fin 1 => 1) fun _ => s)
```

## Theorem 3.5, step 1 of the proof

Restriction to the imaginary axis maps `A²_k(ℍ)` isometrically, up to a constant, onto the reproducing kernel Hilbert space of `(y+y')^{-k}` on `(0,∞)`. The paper cites this. The constant is `4π 2^{-k}/(k-1)` for the square of the norm.

```lean
-- BergmanKernel.lean
theorem memLp_kerF_iff (k : ℝ) (hy : 0 < y) : MemLp (kerF k y) 2 (bergMeasure k) ↔ 1 < k

theorem integral_kerF_mul {k : ℝ} (hk : 1 < k) (hy : 0 < y) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hF2 : MemLp F 2 (bergMeasure k)) :
    ∫ τ, conj (kerF k y τ) * F τ ∂bergMeasure k = bergC k * I ^ (k : ℂ) * F (y * I)
```

```lean
-- Bergman.lean
theorem integral_kerF_kerF (hk : 1 < k) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    ∫ τ, conj (kerF k y τ) * kerF k y' τ ∂bergMeasure k =
      ((bergC k * (y + y') ^ (-k) : ℝ) : ℂ)

theorem InBergman.norm_sq_le (hk : 1 < k) (hF : InBergman k F) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖F τ‖ ^ 2 ≤ (bergC k)⁻¹ * (2 * τ.im) ^ (-k) * bergNormSq k F

noncomputable def bergman (k : ℝ) : Submodule ℂ (Lp ℂ 2 (bergMeasure k)) where
  carrier := {f | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F upperHalfPlaneSet ∧ f =ᵐ[bergMeasure k] F}
  zero_mem' := ⟨fun _ => 0, differentiableOn_const _, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro f g ⟨F, h1, h2⟩ ⟨G, h3, h4⟩
    exact ⟨fun τ => F τ + G τ, h1.add h3, (Lp.coeFn_add f g).trans (h2.add h4)⟩
  smul_mem' := by
    rintro c f ⟨F, h1, h2⟩
    exact ⟨fun τ => c * F τ, h1.const_mul c, (Lp.coeFn_smul c f).trans (h2.const_smul c)⟩

theorem isClosed_bergman (hk : 1 < k) : IsClosed (bergman k : Set (Lp ℂ 2 (bergMeasure k)))

noncomputable def eichlerMatC (k : ℝ) : Matrix (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun y y' => (((y : ℝ) + y') ^ (-k) : ℝ) • ContinuousLinearMap.id ℂ ℂ

theorem bergman_restriction (hk : 1 < k) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H (Ioi (0 : ℝ)) ℂ]
    (hker : RKHS.kernel H = eichlerMatC k) :
    (∀ F : ℂ → ℂ, InBergman k F → ∃ f : H, (∀ y : Ioi (0 : ℝ), f y = F ((y : ℝ) * I)) ∧
      bergNormSq k F = bergC k * ‖f‖ ^ 2) ∧
    ∀ f : H, ∃ F : ℂ → ℂ, InBergman k F ∧ (∀ y : Ioi (0 : ℝ), F ((y : ℝ) * I) = f y) ∧
      bergNormSq k F = bergC k * ‖f‖ ^ 2 ∧
      ∀ G : ℂ → ℂ, DifferentiableOn ℂ G upperHalfPlaneSet →
        (∀ y : Ioi (0 : ℝ), G ((y : ℝ) * I) = f y) → EqOn G F upperHalfPlaneSet

theorem exists_rkhsC (hk : 1 < k) : ∃ (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (_ : RKHS ℂ H (Ioi (0 : ℝ)) ℂ),
      RKHS.kernel H = eichlerMatC k
```

## Theorem 3.5, step 2 of the proof

The slash action of weight `k` maps `A²_k(ℍ)` isometrically to itself. Proved for every real matrix with determinant `1` and every real `k`, by the change of variables `w = (aτ+b)/(cτ+d)`. (`slashR` is `(cτ+d)^{-k} F((aτ+b)/(cτ+d))`, `slash` in `ContextShadow` the same for `SL(2,ℤ)` with a multiplier.)

```lean
-- SlashAction.lean
noncomputable def moebDen (c d : ℝ) (τ : ℂ) : ℂ := c * τ + d

noncomputable def moeb (a b c d : ℝ) (τ : ℂ) : ℂ := (a * τ + b) / moebDen c d τ

noncomputable def slashR (k a b c d : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  moebDen c d τ ^ (-(k : ℂ)) * F (moeb a b c d τ)

theorem InBergman.slashR (hF : InBergman k F) (h : a * d - b * c = 1) :
    InBergman k (slashR k a b c d F) ∧ bergNormSq k (ClassicalFoundations.slashR k a b c d F) =
      bergNormSq k F

theorem InBergman.slash {ν : SL(2, ℤ) → ℂ} {γ : SL(2, ℤ)} (hF : InBergman k F) (hν : ‖ν γ‖ = 1) :
    InBergman k (slash k ν F γ) ∧ bergNormSq k (ContextShadow.slash k ν F γ) = bergNormSq k F
```

## Theorem 3.5(ii) (Cocycle)

`Φ_γ = f̂*|_k γ - f̂*` is a parabolic cocycle with values in the coefficient module `P_k`, and a coboundary there, since `f̂*` lies in `P_k`. For `k > 1` the `Φ_γ` lie in `A²_k(ℍ)`. (`PolyGrowth F` says that `|F(τ)| ≤ K (|τ|^ρ + (Im τ)^{-σ})` with constants `K, ρ, σ ≥ 0`.)

```lean
-- Extension.lean
noncomputable def defect (k : ℝ) (ν : SL(2, ℤ) → ℂ) (α : ι → ℂ) (y : ι → ℝ) (γ : SL(2, ℤ))
    (τ : ℂ) : ℂ :=
  slash k ν (extension k α y) γ τ - extension k α y τ

theorem defect_mul (hm : IsMultiplier k ν Γ) (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) {A B : SL(2, ℤ)}
    (hA : A ∈ Γ) (hB : B ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) :
    defect k ν α y (A * B) τ = slash k ν (defect k ν α y A) B τ + defect k ν α y B τ

theorem norm_extension_le (hk : 0 ≤ k) (hy : ∀ j, 0 < y j) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖extension k α y τ‖ ≤ ∑ j, ‖α j‖ * y j ^ (-k)

theorem defect_mem_module (hk : 0 ≤ k) (hy : ∀ j, 0 < y j) (γ : SL(2, ℤ)) :
    (DifferentiableOn ℂ (extension k α y) upperHalfPlaneSet ∧ PolyGrowth (extension k α y)) ∧
      DifferentiableOn ℂ (defect k ν α y γ) upperHalfPlaneSet ∧ PolyGrowth (defect k ν α y γ)
```

```lean
-- SlashAction.lean
theorem defect_mem_bergman {ι : Type*} [Fintype ι] {α : ι → ℂ} {y : ι → ℝ} (hk : 1 < k)
    (hy : ∀ j, 0 < y j) {ν : SL(2, ℤ) → ℂ} {γ : SL(2, ℤ)} (hν : ‖ν γ‖ = 1) :
    InBergman k (defect k ν α y γ)
```

## Theorem 3.5(iii) (Shadow)

The class of `Φ` is zero, so Eichler cohomology assigns `f̂*` the zero shadow. The paper cites the theorem of Knopp, Mawi and Neururer. Here the part that is needed is proved: a cusp form whose periods have the class of `Φ` is zero.

```lean
-- Extension.lean
theorem shadow_of_extension_eq_zero [Γ.FiniteIndex] (hk : 0 ≤ k) (hy : ∀ j, 0 < y j)
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g)
    (h : ∃ p : ℂ → ℂ, DifferentiableOn ℂ p upperHalfPlaneSet ∧ PolyGrowth p ∧ ∀ γ ∈ Γ, ∀ τ : ℂ,
      0 < τ.im → cocycle k g γ τ - defect k ν α y γ τ = slash k ν p γ τ - p τ) :
    ∀ τ : ℂ, 0 < τ.im → g τ = 0
```

## Theorem 3.5(iv) (Completion)

For every prescribed shadow `g`, `F̂ = f̂* + g*` is harmonic, and `F̂|_k γ - F̂ = Φ_γ + (g*|_k γ - g*)`. If `f̂* ≠ 0`, this is not zero already for `γ = T`, so the completion is never a harmonic Maass form. (`cocycle k g γ` is `-(g*|_k γ - g*)`.)

```lean
-- Extension.lean
theorem completion_harmonic (hy : ∀ j, 0 < y j) (hg : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    laplacian k (completion k (extension k α y) g) τ = 0

theorem completion_defect [Γ.FiniteIndex] (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    slash k ν (completion k (extension k α y) g) γ τ - completion k (extension k α y) g τ =
      defect k ν α y γ τ + (slash k ν (eichler k g) γ τ - eichler k g τ) ∧
    slash k ν (completion k (extension k α y) g) γ τ - completion k (extension k α y) g τ =
      defect k ν α y γ τ - cocycle k g γ τ

theorem completion_defect_T [Γ.FiniteIndex] (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {h' : ℕ}
    (hγ : ModularGroup.T ^ h' ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) :
    slash k ν (eichler k g) (ModularGroup.T ^ h') τ = eichler k g τ ∧
    slash k ν (completion k (extension k α y) g) (ModularGroup.T ^ h') τ -
      completion k (extension k α y) g τ =
      (ν (ModularGroup.T ^ h'))⁻¹ * extension k α y (τ + h') - extension k α y τ

theorem extension_tendsto (hk : 0 < k) (hy : ∀ j, 0 < y j) {τ : ℂ} (hτ : 0 < τ.im) :
    Tendsto (fun x : ℝ => extension k α y (τ + x)) atTop (𝓝 0)

theorem extension_eq_zero_of_periodic (hk : 0 < k) (hy : ∀ j, 0 < y j) {h : ℝ} (hh : 0 < h)
    (hp : ∀ τ : ℂ, 0 < τ.im → ‖extension k α y (τ + h)‖ = ‖extension k α y τ‖) {τ : ℂ}
    (hτ : 0 < τ.im) : extension k α y τ = 0

theorem completion_not_invariant [Γ.FiniteIndex] (hk : 0 < k) (hy : ∀ j, 0 < y j)
    (hne : ∃ t : ℝ, 0 < t ∧ reconstruction k α y t ≠ 0)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {h' : ℕ} (hh : 0 < h')
    (hγ : ModularGroup.T ^ h' ∈ Γ) :
    ∃ τ : ℂ, 0 < τ.im ∧ slash k ν (completion k (extension k α y) g) (ModularGroup.T ^ h') τ ≠
      completion k (extension k α y) g τ

theorem completion_not_isHarmonicMaass [Γ.FiniteIndex] (hk : 0 < k) (hy : ∀ j, 0 < y j)
    (hne : ∃ t : ℝ, 0 < t ∧ reconstruction k α y t ≠ 0)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) :
    ¬ IsHarmonicMaass k ν Γ (completion k (extension k α y) g)

theorem reconstruction_ne_zero (hk : 0 < k) (hy : ∀ j, 0 < y j) (hinj : Function.Injective y)
    (hα : α ≠ 0) : ∃ t : ℝ, 0 < t ∧ reconstruction k α y t ≠ 0
```

## Theorem 3.5(v) (Bounded interval)

Each `σ_n` increases with `L` and tends to `σ̂(0)`. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `progressive_resolution`.

## Theorem 3.9, equation (10), and Theorem 3.11, equation (11); Remark 3.12

The conditional entropies of the shifted shadow, for independent and for correlated sessions. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `info_loss`, `info_loss_correlated`, `correlation_not_monotone`. `Σ` is positive definite, `w` and `w'` are not proportional, and the embeddings are jointly Gaussian with mean zero.

## Remark 3.10 (the sampling operator)

`(Ac)_j = Σ_n c_n μ_k(I_j)^{-1} ∫_{I_j} φ_n dμ_k`. The statement for the averages is `sampling_operator` in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md), and the last sentences of the remark, on the modes in which two weight profiles disagree, are `slow_modes_agree`, `modeOne_share`, `modeOne_share_gt` and `short_session_share` there. The theorem here is the same statement for the integrals.

```lean
-- Mellin.lean
theorem sampling_integral {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {f : ℝ → ℝ}
    (hf : MemLp f 2 (muP k ε Y)) {a b : ℝ} (ha : ε ≤ a) (hab : a ≤ b) (hb : b ≤ Y) :
    HasSum (fun n => coef k ε Y f n * ∫ y in a..b, phi k ε Y n y * y ^ (k - 2))
      (∫ y in a..b, f y * y ^ (k - 2))
```

## Theorem 4.1 and Remark 4.2

For recencies with the density `y^{k-2} dy` the weights `y_j^{2-k}/Σ y_i^{2-k}` approximate the flat integral. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `petersson_weights`, `petersson_weights_unique`, `hasDerivAt_petWeight`. The last part of the proof is about sessions uniform in time, with density `dy/y`: the same sum approximates a multiple of `∫ φ y^{1-k} dy`, and the weights `y_j^{k-1}` represent `∫ φ y^{k-2} dy`.

```lean
-- Construction.lean
theorem uniform_time_weights {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ε Y : ℝ}
    (hε : 0 < ε) (hY : ε < Y)
    {y : ℕ → Ω → ℝ} (hmeas : ∀ j, Measurable (y j))
    (hindep : Pairwise fun i j => IndepFun (y i) (y j) P)
    (hlaw : ∀ j, P.map (y j) = petLaw 1 ε Y) (p : ℝ) {φ : ℝ → E} (hφ : Continuous φ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      (y j ω ^ p / ∑ i ∈ Finset.range n, y i ω ^ p) • φ (y j ω)) atTop
      (𝓝 ((∫ t in Ioc ε Y, t ^ (p - 1))⁻¹ • ∫ t in Ioc ε Y, t ^ (p - 1) • φ t))
```

## Theorem 4.3, equation (12), and Corollary 4.4, equation (13)

The kernel `(y+y')^{-k}` is strictly positive definite, and its reproducing kernel space on `[ε,Y]`. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `laplace_eichler`, `eichler_posDef`, `eichler_quadratic_form`, `rkhs_exists`, `rkhs_unique`, `rkhs_inclusion`, `rkhs_half_line_unbounded`. On `(0,∞)` the dilation `f(y) ↦ c^{(k-1)/2} f(cy)` keeps the norm and multiplies the quadratic form by `c`, so the operator is unbounded.

```lean
-- Construction.lean
theorem dilation_form (k : ℝ) (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ y in Ioi (0 : ℝ), (c ^ ((k - 1) / 2) * f (c * y)) ^ 2 * y ^ (k - 2)) =
      ∫ y in Ioi (0 : ℝ), f y ^ 2 * y ^ (k - 2) ∧
    (∫ y in Ioi (0 : ℝ), (∫ y' in Ioi (0 : ℝ), (y + y') ^ (-k) *
        (c ^ ((k - 1) / 2) * f (c * y')) * y' ^ (k - 2)) *
          (c ^ ((k - 1) / 2) * f (c * y)) * y ^ (k - 2)) =
      c * ∫ y in Ioi (0 : ℝ), (∫ y' in Ioi (0 : ℝ), (y + y') ^ (-k) * f y' * y' ^ (k - 2)) *
        f y * y ^ (k - 2)
```

## Theorem 4.6, equations (15) and (16)

The session period integral is `𝒢_sess(y) = c_k Σ_j conj(h_j) ∫_{y_{j-1}}^{y_j} [i(t+y)]^{-k} i dt`, and for `k ≥ 0` `|𝒢_sess(y)| ≤ |c_k| ‖h‖_max y^{-k}`. This is `session_bound` in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md), where the phase `i^{1-k}` stands in front of the integral. The statements below are for the vectors `w_j h_j`, with the Petersson weights `w_j`; the bound then holds with the additional factor `max_j w_j`. For `k = -1` the bound is false. The text after the theorem, on `g*(iy)` and on the inversion `S`, is `eichler_axis`, `axisIntegral_eq_cocycle` and `defect_S` in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md).

```lean
-- Construction.lean
noncomputable def storeWeight (k : ℝ) (N : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  petWeight (Finset.Icc 1 N) k r j

noncomputable def storeIntegral (k : ℝ) (N : ℕ) (r : ℕ → ℝ) (h : ℕ → EuclideanSpace ℂ ι) (y : ℝ) :
    EuclideanSpace ℂ ι :=
  ck k • ∑ j ∈ Finset.range N, ((storeWeight k N r (j + 1) : ℂ) *
    ∫ t in r j..r (j + 1), (I * ((t + y : ℝ) : ℂ)) ^ (-(k : ℂ)) * I) • conjVec (h (j + 1))

theorem session_period_integral {k : ℝ} (hk : 0 ≤ k) {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} (h0 : r 0 = 0)
    (hr : StrictMonoOn r (Iic N)) (h1 : r N = 1) (h : ℕ → EuclideanSpace ℂ ι) {y : ℝ}
    (hy : 0 < y) :
    (∀ j < N, IntervalIntegrable (fun t : ℝ => (I * ((t + y : ℝ) : ℂ)) ^ (-(k : ℂ)) * I) volume
      (r j) (r (j + 1))) ∧
    ‖storeIntegral k N r h y‖ ≤ ‖ck k‖ *
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.2 hN) (fun j => ‖h j‖) * y ^ (-k) ∧
    ‖storeIntegral k N r h y‖ ≤ ‖ck k‖ *
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.2 hN) (fun j => ‖h j‖) *
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.2 hN) (fun j => storeWeight k N r j) *
        y ^ (-k)

theorem session_period_integral_fails : ∃ (r : ℕ → ℝ) (h : ℕ → EuclideanSpace ℂ (Fin 1)),
    r 0 = 0 ∧ StrictMonoOn r (Iic 1) ∧ r 1 = 1 ∧ ‖h 1‖ = 1 ∧
      ‖storeIntegral (-1) 1 r h (1 / 10)‖ = 3 / 5 * ‖ck (-1)‖ ∧
      ‖ck (-1)‖ * ‖h 1‖ * (1 / 10 : ℝ) ^ (-(-1) : ℝ) < ‖storeIntegral (-1) 1 r h (1 / 10)‖
```

## Propositions 4.7 and 4.15

The norm (9) of the defect of a mock modular form is that of `Φ_m`, and depends on the shadow alone.

```lean
-- PeriodNorm.lean
theorem defect_petersson [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {m : ℕ} (hm : 1 ≤ m)
    (hγ : shift m ∈ Γ) {D : Set ℂ} (hD : MeasurableSet D) (hD0 : ∀ τ ∈ D, 0 < τ.im) :
    petNormSq k D (fun τ => slash k ν f (shift m) τ - f τ) = petNormSq k D (periodFun k g m) ∧
    ∀ f' : ℂ → ℂ, IsMock k ν Γ f' g →
      petNormSq k D (fun τ => slash k ν f' (shift m) τ - f' τ) =
        petNormSq k D (fun τ => slash k ν f (shift m) τ - f τ)
```

## Theorem 4.8

`|c_k|^{-1} |𝒢_M(y) - 𝒢(y)| ≤ (Y-ε)/12 ‖F''‖_∞ δ² + C' (e^{-2πY} + e^{-2π/(Nε)})`. Here `k ≥ 0`, and the multiplier of `g` is `1` at `T` and at `(1,0;-N,1)`. (`IsMesh M r ε Y δ` is a partition of `[ε,Y]` with steps at most `δ`, `trapSum` the trapezoidal sum, `axisIntegral k g 0 y` is `𝒢(y)`.) That `k ≥ 0` is needed is `trapezoid_convergence_fails` in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md).

```lean
-- Construction.lean
theorem trapezoid_normalized {k : ℝ} (hk : 0 ≤ k) {N : ℕ} (hN : 0 < N)
    {ν : Matrix.SpecialLinearGroup (Fin 2) ℤ → ℂ} {g : ℂ → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) {y : ℝ} (hy : 0 < y) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (ε Y δ ζ : ℝ) (M : ℕ) (r : ℕ → ℝ), 0 < ε → IsMesh M r ε Y δ →
      (∀ t ∈ Icc ε Y, ‖iteratedDeriv 2 (eF k k g y) t‖ ≤ ζ) →
      ‖ck k‖⁻¹ * ‖ck k * trapSum M r (eF k k g y) - axisIntegral k g 0 y‖ ≤
        (Y - ε) / 12 * ζ * δ ^ 2 + C' * (Real.exp (-(2 * Real.pi * Y)) +
          Real.exp (-(2 * Real.pi / (N * ε))))
```

## Remark 4.10

In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `log_mesh_convergence`, `log_mesh_truncated`.

## Proposition 4.11

On the imaginary axis the kernel has a constant phase. If `g(it) > 0` for all `t > 0`, the integrand has a constant phase, and the relative condition number `Σ|F(y_j)|Δy_j / |ΣF(y_j)Δy_j|` of the trapezoidal sum is `1`, the least possible value. The Lean statement is for `g(it) = Σ b_n e^{-2πnt}` with all `b_n ≥ 0`; the quotient needs a sum that is not zero. A nonzero cusp form never has all `b_n ≥ 0`. For the comparison with the lines `x ≠ 0` see `kernel_phase_const_iff`, `norm_second_deriv_axis` and `norm_second_deriv_lt_axis` in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md).

```lean
-- Construction.lean
noncomputable def condNumber (M : ℕ) (r : ℕ → ℝ) (F : ℝ → ℂ) : ℝ :=
  (∑ j ∈ Finset.range (M + 1), trapWeight M r j * ‖F (r j)‖) / ‖trapSum M r F‖

noncomputable def axisSeries (b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n, b n * Real.exp (-(2 * Real.pi * n * t))

theorem one_le_condNumber {M : ℕ} {r : ℕ → ℝ} (hr : ∀ j < M, r j < r (j + 1)) {F : ℝ → ℂ}
    (h : trapSum M r F ≠ 0) : 1 ≤ condNumber M r F

theorem axisSeries_pos_strictAnti {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ t : ℝ, 0 < t → Summable fun n : ℕ => b n * Real.exp (-(2 * Real.pi * n * t)))
    {m : ℕ} (hm : 1 ≤ m) (hbm : 0 < b m) :
    (∀ t, 0 < t → 0 < axisSeries b t) ∧ StrictAntiOn (axisSeries b) (Ioi 0)

theorem condNumber_imaginary_axis (k : ℝ) {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ t : ℝ, 0 < t → Summable fun n : ℕ => b n * Real.exp (-(2 * Real.pi * n * t)))
    {g : ℂ → ℂ} (hg : ∀ t : ℝ, 0 < t → g (t * Complex.I) = axisSeries b t) {y : ℝ} (hy : 0 ≤ y)
    {M : ℕ} {r : ℕ → ℝ} (h0 : 0 < r 0) (hr : ∀ j < M, r j < r (j + 1)) :
    (∀ t : ℝ, 0 < t → ∃ x : ℝ, 0 ≤ x ∧ eF k k g y t = x * Complex.I ^ (1 - (k : ℂ))) ∧
    (trapSum M r (eF k k g y) ≠ 0 → condNumber M r (eF k k g y) = 1) ∧
    ((∃ m, 0 < b m) → 0 < M → trapSum M r (eF k k g y) ≠ 0)

theorem cuspForm_coeff_eq_zero {w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {g : ℂ → ℂ} (h : IsCuspForm w ν Γ g) {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ t : ℝ, 0 < t → Summable fun n : ℕ => b n * Real.exp (-(2 * Real.pi * n * t)))
    (hg : ∀ t : ℝ, 0 < t → g (t * Complex.I) = axisSeries b t) (n : ℕ) : b n = 0
```

## Definition 4.12, equation (17), and Remark 4.14

The nearest element of `h_0 + M_k(Γ')`, where `h_0` is a mock modular form with the given shadow. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `approximation_wellposed`, `modular_finite`.

## Theorem 4.16

For `λ > 0` the objective `‖A s - b‖² + λ‖s‖²` is strictly convex, with the unique minimizer `s* = (AᵀA + λI)^{-1}Aᵀb`. For bounded operators between Hilbert spaces and for the sum of the tokens this is `token_wellposed`, `tokenMin_sumTokens` in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md).

```lean
-- Construction.lean
theorem tikhonov_matrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) {l : ℝ} (hl : 0 < l) :
    StrictConvexOn ℝ univ (fun s : n → ℝ =>
      (A *ᵥ s - b) ⬝ᵥ (A *ᵥ s - b) + l * (s ⬝ᵥ s)) ∧
    IsUnit (Aᵀ * A + l • (1 : Matrix n n ℝ)) ∧
    ∀ s : n → ℝ, (∀ t : n → ℝ, (A *ᵥ s - b) ⬝ᵥ (A *ᵥ s - b) + l * (s ⬝ᵥ s) ≤
        (A *ᵥ t - b) ⬝ᵥ (A *ᵥ t - b) + l * (t ⬝ᵥ t)) ↔
      s = (Aᵀ * A + l • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Aᵀ *ᵥ b)
```

## Definition 5.1, equation (21)

The recency operator `L_k`. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `recency_operator`, `recency_spectrum`; the operator is constructed in [`RecencyOperator`](../RecencyOperator/CORRESPONDENCE.md).

## Theorem 5.3(a) (Restriction identity)

`L_k` is the restriction of `Δ_k` to functions that depend on `y` alone.

```lean
-- CompletionTheorem.lean
theorem restriction_identity (k : ℝ) {u u' u'' : ℝ → ℝ} (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu' : ∀ y, 0 < y → HasDerivAt u' (u'' y) y) {τ : ℂ} (hτ : 0 < τ.im) :
    laplacian k (fun z => (u z.im : ℂ)) τ = recencyOp k u' τ.im ∧
      recencyOp k u' τ.im = -τ.im ^ 2 * u'' τ.im - k * τ.im * u' τ.im
```

## Theorem 5.3(b) (Spectral measure)

`σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)` is the spectral density of the dilations `y ↦ e^u y` in the lowest-weight vector: the Fourier transform of the matrix coefficient `(2cosh(u/2))^{-k}`. The dilations act on the reproducing kernel space of `(y+y')^{-k}` on `(0,∞)`, and for `k > 1` on `A²_k(ℍ)`.

```lean
-- CompletionTheorem.lean
def IsEichlerSpace (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H (Ioi (0 : ℝ)) 𝕜] (k : ℝ) : Prop :=
  ∀ (y y' : Ioi (0 : ℝ)) (v : 𝕜),
    RKHS.kernel H y y' v = (((y : ℝ) + y') ^ (-k) : ℝ) • v

-- assumes [CompleteSpace H]
noncomputable def dilation (hH : IsEichlerSpace 𝕜 H k) (u : ℝ) : H ≃ₗᵢ[𝕜] H :=
  (@RKHS.equiv 𝕜 _ _ 𝕜 _ _ H _ _ (dilRKHS k u) _ _ H _ _ _ _ (kernel_dilRKHS hH u))

-- assumes [CompleteSpace H]
theorem dilation_apply (hH : IsEichlerSpace 𝕜 H k) (u : ℝ) (f : H) (y : Ioi (0 : ℝ)) :
    dilation hH u f y = ((Real.exp (k * u / 2) : ℝ) : 𝕜) * f (dilP u y)

-- assumes [CompleteSpace H]
theorem dilation_add (hH : IsEichlerSpace 𝕜 H k) (u u' : ℝ) (f : H) :
    dilation hH (u + u') f = dilation hH u (dilation hH u' f)

noncomputable def vac (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H (Ioi (0 : ℝ)) 𝕜] : H :=
  RKHS.kerFun H one1 (1 : 𝕜)

-- assumes [CompleteSpace H]
theorem vac_apply (hH : IsEichlerSpace 𝕜 H k) (y : Ioi (0 : ℝ)) :
    vac 𝕜 H y = (((y : ℝ) + 1) ^ (-k) : ℝ)

-- assumes [CompleteSpace H]
theorem matrix_coefficient (hH : IsEichlerSpace 𝕜 H k) (u : ℝ) :
    ⟪vac 𝕜 H, dilation hH u (vac 𝕜 H)⟫_𝕜 = dilation hH u (vac 𝕜 H) one1 ∧
    dilation hH u (vac 𝕜 H) one1 =
      ((Real.exp (k * u / 2) * (Real.exp u + 1) ^ (-k) : ℝ) : 𝕜) ∧
    Real.exp (k * u / 2) * (Real.exp u + 1) ^ (-k) = (2 * Real.cosh (u / 2)) ^ (-k)

theorem symbol_of_matrix_coefficient {k : ℝ} (hk : 0 < k) :
    (∀ ξ : ℝ, ∫ u : ℝ, (((2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ) *
        Complex.exp (-(ξ * u) * Complex.I)
      = ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)) ∧
    (∀ ξ, 0 < symb k ξ) ∧ Integrable (symb k) ∧
    ∀ u : ℝ, (((2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ) =
      ∫ ξ : ℝ, Complex.exp (((u * ξ : ℝ) : ℂ) * Complex.I) *
        ((symb k ξ / (2 * Real.pi) : ℝ) : ℂ)

noncomputable def bergDil (k u : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  ((Real.exp (k * u / 2) : ℝ) : ℂ) * F (Real.exp u • τ)

theorem bergDil_isometry {k : ℝ} {F : ℂ → ℂ} (hF : InBergman k F) (u : ℝ) :
    InBergman k (bergDil k u F) ∧ bergNormSq k (bergDil k u F) = bergNormSq k F

theorem matrix_coefficient_bergman {k : ℝ} (hk : 1 < k) (u : ℝ) :
    ∫ τ, conj (kerF k 1 τ) * bergDil k u (kerF k 1) τ ∂bergMeasure k =
      ((bergC k * (2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ)
```

## Theorem 5.3(c) (Cohomological uniqueness)

A mock modular form determines its shadow `g ∈ M_{2-k}` and its completion. The paper cites the Eichler cohomology theorem, which is about cusp forms. Here it is proved for cusp forms and every real `k`, and for all modular forms if `k > 1`. The order `F_0 > F_1 > …` is `full_hierarchy` in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md).

```lean
-- Uniqueness.lean
theorem eq_zero_of_cocycle_eq_zero [Γ.FiniteIndex] (hk : 1 < k)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (h0 : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = 0) : ∀ τ : ℂ, 0 < τ.im → g τ = 0

theorem shadow_unique_of_cocycle [Γ.FiniteIndex] {g₁ g₂ : ℂ → ℂ}
    (h₁ : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g₁)
    (h₂ : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g₂)
    (hc : (IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₁ ∧
      IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₂) ∨ 1 < k)
    (h : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → cocycle k g₁ γ τ = cocycle k g₂ γ τ) {τ : ℂ}
    (hτ : 0 < τ.im) : g₁ τ = g₂ τ

theorem shadow_unique [Γ.FiniteIndex] {g₁ g₂ : ℂ → ℂ} (h₁ : IsMock k ν Γ f g₁)
    (h₂ : IsMock k ν Γ f g₂)
    (hc : (IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₁ ∧
      IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₂) ∨ 1 < k) :
    (∀ τ : ℂ, 0 < τ.im → g₁ τ = g₂ τ) ∧
      ∀ τ : ℂ, 0 < τ.im → completion k f g₁ τ = completion k f g₂ τ
```

## Theorem 5.3(d) (The spectral gap and the continuous threshold)

`λ_1 - λ_0 > (k-1)²/4` for every `L`, and it tends to `(k-1)²/4` as `L → ∞`. This is the threshold of `Δ_k`: `Δ_k y^s = -s(s+k-1) y^s`, and at `s = (1-k)/2 + ir` the eigenvalue is `(k-1)²/4 + r²`.

```lean
-- CompletionTheorem.lean
theorem gap_limit (k : ℝ) :
    (∀ L, 0 < L → (k - 1) ^ 2 / 4 < lam k L 1 - lam k L 0) ∧
    (∀ L L', 0 < L → L < L' → lam k L' 1 - lam k L' 0 < lam k L 1 - lam k L 0) ∧
    Tendsto (fun L => lam k L 1 - lam k L 0) atTop (𝓝 ((k - 1) ^ 2 / 4))

theorem laplacian_im_cpow (k : ℝ) (s : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    laplacian k (fun z => (z.im : ℂ) ^ s) τ = -(s * (s + k - 1)) * (τ.im : ℂ) ^ s

theorem laplacian_threshold (k r : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    laplacian k (fun z => (z.im : ℂ) ^ ((1 - k) / 2 + r * Complex.I : ℂ)) τ =
      (((k - 1) ^ 2 / 4 + r ^ 2 : ℝ) : ℂ) * (τ.im : ℂ) ^ ((1 - k) / 2 + r * Complex.I : ℂ)
```

## Corollary 5.5 (The order of the fidelities), for two measures

`F_0 > F_1 > F_2 > … > 0` for `F_n = σ_n/(σ_n+λ)`, where the `σ_n` are the eigenvalues of the operator with the Eichler kernel on `L²(μ)`. For `dμ = y^{k-1}dy`, which gives `T_PT`, this is `full_hierarchy` in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md), and for the Petersson measure `dμ = y^{k-2}dy` it is `opK_hierarchy` in [`EichlerKernel`](../EichlerKernel/CORRESPONDENCE.md). The corollary is about every measure with a positive continuous density, and it also says that the regularized problem has exactly one solution, with the coefficients `F_n ⟨u, ψ_n⟩`. These two parts are not formalized.

## Corollary 5.6

The first two sentences and item (1): the shadow is the only modular form of weight `2-k` whose Eichler integral restores the transformation law of `f`; if `f + h*` is modular too, `h = g`. For corrections that are not Eichler integrals of modular forms this is false: for every harmonic Maass form `H` of the same weight, multiplier and group `f + (g* + H)` is a harmonic Maass form too. In weight `0` the function `H = conj(j)` is an example that is not holomorphic. Item (2): `f + g*` is a harmonic Maass form, which is `IsMock.isHarmonicMaass` in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md).

```lean
-- Uniqueness.lean
theorem shadow_only [Γ.FiniteIndex] {g' : ℂ → ℂ} (hf : IsMock k ν Γ f g)
    (h' : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g')
    (hc : (IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∧
      IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g') ∨ 1 < k) :
    (∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
      completion k f g' (act γ τ) = ν γ * den γ τ ^ (k : ℂ) * completion k f g' τ) ↔
      ∀ τ : ℂ, 0 < τ.im → g' τ = g τ
```

```lean
-- Correction.lean
lemma isHarmonicMaass_add (hF : IsHarmonicMaass k ν Γ F) (hG : IsHarmonicMaass k ν Γ G) :
    IsHarmonicMaass k ν Γ fun τ => F τ + G τ

lemma isHarmonicMaass_of_isModular (h : IsModular k ν Γ F) : IsHarmonicMaass k ν Γ F

theorem correction_add (hF : IsHarmonicMaass k ν Γ (completion k f g))
    (hH : IsHarmonicMaass k ν Γ G) :
    IsHarmonicMaass k ν Γ fun τ => f τ + (eichler k g τ + G τ)

theorem conj_jFun_isHarmonicMaass (Γ : Subgroup SL(2, ℤ)) :
    IsHarmonicMaass 0 (fun _ => 1) Γ fun τ => conj (jFun τ)

theorem conj_jFun_not_holomorphic :
    ¬ DifferentiableOn ℂ (fun τ => conj (jFun τ)) upperHalfPlaneSet

theorem correction_not_unique (hF : IsHarmonicMaass 0 (fun _ => 1) Γ (completion 0 f g)) :
    IsHarmonicMaass 0 (fun _ => 1) Γ (fun τ => f τ + (eichler 0 g τ + conj (jFun τ))) ∧
      ¬ DifferentiableOn ℂ (fun τ => conj (jFun τ)) upperHalfPlaneSet
```

## Remark 5.8

The Liouville normal form, the Robin conditions and the eigenfunctions. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `liouville_robin`, `robin_eigenfunctions`, `robin_crossing`.

## Lemma 5.9

`‖R‖² + E(R) + ‖L_k R‖² ≤ Q (δ² + e^{-2πY} + e^{-2π/(Nε)})²` for the quadrature residual `R = 𝒢_M - 𝒢`, with `E(R) = ∫ |R'|² y^k dy`. The theorem below bounds `‖R‖² + ‖L_k R‖²` and `E(R)`, for every real `k`, with a constant that is not specified. (`errScale N ε Y δ` is the expression in brackets, `normSq` the squared norm of `L²(y^{k-2}dy)`.) The constant `Q` of the paper, for `k ≥ 0`, and its bound `Q ≤ C₀ (1+Y)^{k+7} (1+1/ε)^{2k+14}` are `graphConst` and `graph_norm_residual_polynomial` in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md).

```lean
-- ErrorHierarchy.lean
theorem graph_norm_control {g : ℂ → ℂ} {N : ℕ} (hN : 0 < N)
    {ν : Matrix.SpecialLinearGroup (Fin 2) ℤ → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) (hε : 0 < ε) (hY : ε < Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ →
      H2Dom k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ∧
      normSq k ε Y (shadowResidual k g M r) +
          normSq k ε Y (recOp k (deriv (shadowResidual k g M r))) ≤ K * errScale N ε Y δ ^ 2 ∧
      energy k ε Y (shadowResidual k g M r) ≤ K * errScale N ε Y δ ^ 2
```

## Theorem 5.10, equation (22)

`Σ_{λ_n>Λ} |c_n|² ≤ Λ^{-1} E(R)`, and if `R'(ε) = R'(Y) = 0`, `Σ_{λ_n>Λ} |c_n|² ≤ Λ^{-2} (‖R‖² + ‖L_k R‖²)`. The first bound is `spectral_tail`, with Lemma 5.9 `spectral_concentration`, and that the Neumann conditions are needed is `neumann_needed`, all in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md).

```lean
-- ErrorHierarchy.lean
-- assumes [FiniteDimensional ℝ E]
theorem spectral_tail_graph (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R')
    (h0 : R' ε = 0) (h1 : R' Y = 0) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator (fun n => ‖coef k ε Y R n‖ ^ 2) n ≤
      (Λ ^ 2)⁻¹ * (normSq k ε Y R + normSq k ε Y (recOp k R'))
```

## Corollary 5.11, equation (23)

For every `R ∈ H¹([ε,Y])` (`FormDom`) `‖P^⊥ R‖² ≤ λ_1^{-1} E(R)`, and `E(R) = ⟨L_k R, R⟩` if `R` lies in the domain of `L_k`, that is, under the Neumann conditions. For a step function the inequality fails, since `∫ |R'|² y^k dy = 0`.

```lean
-- ErrorHierarchy.lean
-- assumes [FiniteDimensional ℝ E]
theorem gap_stability (hε : 0 < ε) (hY : ε < Y) :
    0 < lam k (log (Y / ε)) 1 ∧
    (∀ R : ℝ → E, FormDom k ε Y R →
      normSq k ε Y (nonHarmonic k ε Y R) ≤ (lam k (log (Y / ε)) 1)⁻¹ * energy k ε Y R) ∧
    ∀ R R' : ℝ → E, H2Dom k ε Y R R' → R' ε = 0 → R' Y = 0 →
      energy k ε Y R = ∫ y in ε..Y, inner ℝ (recOp k R' y) (R y) * y ^ (k - 2)

theorem gap_stability_fails (hε : 0 < ε) (hY : ε < Y) (k : ℝ) : ∃ R : ℝ → ℝ,
    (∀ᵐ y, HasDerivAt R 0 y) ∧ energy k ε Y R = 0 ∧
      IntervalIntegrable (fun y => ‖nonHarmonic k ε Y R y‖ ^ 2 * y ^ (k - 2)) volume ε Y ∧
      ¬ normSq k ε Y (nonHarmonic k ε Y R) ≤ (lam k (log (Y / ε)) 1)⁻¹ * energy k ε Y R
```

## Corollary 5.12

If `R ∈ H¹([ε,Y])`, `‖R‖ ≤ η` and `E(R) ≤ η²`: (i) `|c_n| ≤ λ_n^{-1/2} η` for `n ≥ 1`, and `|c_n| ≤ λ_n^{-1} ‖L_k R‖` if `R` lies in the domain of `L_k`; (ii) `Σ_{n≥1} |c_n|² ≤ λ_1^{-1} η²`; (iii) `Σ_{λ_n>Λ} |c_n|² ≤ η²/Λ`. The text after it: `|c_0| ≤ η`. The last sentence of (iii), on the mesh width, is a rule of thumb and is not formalized.

```lean
-- ErrorHierarchy.lean
-- assumes [FiniteDimensional ℝ E]
theorem mode_hierarchy (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : FormDom k ε Y R) {η : ℝ}
    (hη : 0 ≤ η) (h1 : √(normSq k ε Y R) ≤ η) (h2 : energy k ε Y R ≤ η ^ 2) :
    (∀ n, n ≠ 0 → ‖coef k ε Y R n‖ ≤ lam k (log (Y / ε)) n ^ (-(1 / 2) : ℝ) * η) ∧
    ∑' n, ‖coef k ε Y R (n + 1)‖ ^ 2 ≤ (lam k (log (Y / ε)) 1)⁻¹ * η ^ 2 ∧
    (∀ Λ : ℝ, 0 < Λ → ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator
      (fun n => ‖coef k ε Y R n‖ ^ 2) n ≤ η ^ 2 / Λ) ∧
    ∀ n, ‖coef k ε Y R n‖ ≤ η

-- assumes [FiniteDimensional ℝ E]
theorem mode_decay_recOp (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R')
    (h0 : R' ε = 0) (h1 : R' Y = 0) {n : ℕ} (hn : n ≠ 0) :
    ‖coef k ε Y R n‖ ≤ (lam k (log (Y / ε)) n)⁻¹ * √(normSq k ε Y (recOp k R'))
```

## Theorem 5.13, equations (24), (25), and Corollary 5.15, equation (26)

The fidelity hierarchy, the Fejér formula and the resolution thresholds. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `rayleighCos_formula`, `rayleighCos_one_lt_zero`, `full_hierarchy`, `identity_preserved_best`, `progressive_resolution`, `resolution_thresholds`, `cosine_order_reversed`, `resolution_threshold_isLeast`, `resolved_count`.

## Proposition 5.17

(i) `L_k(y^s) = -s(s+k-1) y^s`, and the eigenvalue is positive for `-(k-1) < s < 0`. (ii) `∫_0^∞ (y+y')^{-k} y'^{s+k-2} dy' = B(s+k-1, 1-s) y^{s-1}` for `-(k-1) < s < 1`. The integral converges exactly for these `s`. (`realBeta a b` is `Γ(a)Γ(b)/Γ(a+b)`.) The other statements, on the map `U`, the balanced kernel and the symbol, are in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `halfU_unitary`, `halfU_recencyOp`, `halfU_kernel`, `halfU_balanced`, `symbol_low_pass`; Remark 5.18 is `fourier_kernel`, `fourier_recency`. Its last paragraph, that for `0 < k ≠ 1` no differential operator of positive order commutes with the kernel operator on an interval, is `no_commuting`, `exists_commuting_iff` in [`EichlerKernel`](../EichlerKernel/CORRESPONDENCE.md).

```lean
-- Mellin.lean
theorem mellin_eigenvalue {k : ℝ} (hk : 1 < k) (s : ℝ) :
    (∀ y : ℝ, 0 < y → HasDerivAt (fun y : ℝ => y ^ s) (s * y ^ (s - 1)) y ∧
      recencyOp k (fun y => s * y ^ (s - 1)) y = -(s * (s + k - 1)) * y ^ s) ∧
    (0 < -(s * (s + k - 1)) ↔ -(k - 1) < s ∧ s < 0)

theorem mellin_kernel_range {k : ℝ} (hk : 0 < k) (s : ℝ) {y : ℝ} (hy : 0 < y) :
    (IntegrableOn (fun y' => (y + y') ^ (-k) * y' ^ (s + k - 2)) (Ioi 0) ↔
      -(k - 1) < s ∧ s < 1) ∧
    (-(k - 1) < s → s < 1 → ∫ y' in Ioi 0, (y + y') ^ (-k) * y' ^ (s + k - 2) =
      realBeta (s + k - 1) (1 - s) * y ^ (s - 1))
```

## Definition 6.1

The three operators. In [`MeasureDeformation`](../MeasureDeformation/CORRESPONDENCE.md): `opTheory`, `opImpl`, `opConj`, `three_operators`, `opConj_eq_factor`. The definition takes `Y = 1`, `L = log(Y/ε)` and `[a,b] = [log ε, 0]`; for other `Y` the interval does not have the length `L` (`length_eq_iff`).

## Definition 6.2, Theorem 6.3 and Corollary 6.4

The family `T_α` and its eigenvalues. In [`MeasureDeformation`](../MeasureDeformation/CORRESPONDENCE.md): `family`, `sig`, `sig_spec`, `hierarchy_invariance`, `main_i` to `main_iv`, `conservative`. For an interval with `Y ≠ 1`: `main_iii_fails`, `conservative_fails`. Here the operator on functions.

```lean
-- Deformation.lean
noncomputable def deformOp (k α a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in a..b, ptKer k t s * f s * Real.exp (-α * s)

def IsEigenpair (k α a b σ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧ (∃ t ∈ Icc a b, f t ≠ 0) ∧
    ∀ t ∈ Icc a b, deformOp k α a b f t = σ * f t
```

## Proposition 6.5, equation (27)

`σ_n(T_α) = e^{αL} σ_n(T_{-α})` for all real `α`, all `n` and `k > 0`. For the ordered eigenvalues this is `reflection` in [`MeasureDeformation`](../MeasureDeformation/CORRESPONDENCE.md). Here is the identity behind it for functions, and the bijection between the eigenpairs.

```lean
-- Deformation.lean
theorem deformOp_reflect (k α L : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deformOp k (-α) (-L) 0 (fun s => f (-(s + L))) t =
      Real.exp (-(α * L)) * deformOp k α (-L) 0 f (-(t + L))

theorem reflection_eigenpair (k α L σ : ℝ) (f : ℝ → ℝ) :
    IsEigenpair k α (-L) 0 σ f ↔
      IsEigenpair k (-α) (-L) 0 (Real.exp (-(α * L)) * σ) fun t => f (-(t + L))
```

## Proposition 6.6

The gap ratio `ρ_L(α)`. In [`MeasureDeformation`](../MeasureDeformation/CORRESPONDENCE.md): `rho_neg`, `rho_tendsto`, `gap_amplified`.

## Theorem 7.1

`θ = ∏ θ_ℓ` with `θ_ℓ(z) = e^{iω_ℓz}`, `ω_ℓ = base^{-2ℓ/d} > 0`, is an inner function on `ℍ`, and `θH²` is a closed subspace of the Hardy space, invariant under multiplication by `e^{isz}`, `s ≥ 0`; multiplication by `θ` is an isometry. That every such subspace has this form (Beurling and Lax), and the factorization into an inner and an outer function, are cited in the paper and are not proved here.

```lean
-- Rope.lean
noncomputable def lineNorm (F : ℂ → ℂ) (y : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x : ℝ => F (x + y * I)) 2 volume

noncomputable def hardyNorm (F : ℂ → ℂ) : ℝ≥0∞ := ⨆ y : Ioi (0 : ℝ), lineNorm F y

def InHardy (F : ℂ → ℂ) : Prop := DifferentiableOn ℂ F upperHalfPlaneSet ∧ hardyNorm F < ⊤

noncomputable def rope (ω : ι → ℝ) (z : ℂ) : ℂ := ∏ l, exp (I * ω l * z)

theorem rope_inner_product {ω : ι → ℝ} (hω : ∀ l, 0 < ω l) :
    Differentiable ℂ (rope ω) ∧ (∀ x : ℝ, ‖rope ω x‖ = 1) ∧
      (∀ z : ℂ, 0 < z.im → ‖rope ω z‖ ≤ 1) ∧
      (∀ z : ℂ, ‖rope ω z‖ = Real.exp (-((∑ l, ω l) * z.im))) ∧
      ∀ (F : ℂ → ℂ) (x : ℝ), ‖rope ω x * F x‖ = ‖F x‖

theorem InHardy.lineNorm_anti {F : ℂ → ℂ} (hF : InHardy F) {y₁ y₂ : ℝ} (h1 : 0 < y₁)
    (h12 : y₁ ≤ y₂) : lineNorm F y₂ ≤ lineNorm F y₁

theorem hardyNorm_expI_mul {F : ℂ → ℂ} (hF : InHardy F) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    hardyNorm (fun z => exp (I * Ω * z) * F z) = hardyNorm F

theorem rope_subspace {ω : ι → ℝ} (hω : ∀ l, 0 < ω l) :
    (∀ F, InHardy F → InHardy (fun z => rope ω z * F z) ∧
      hardyNorm (fun z => rope ω z * F z) = hardyNorm F) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ F, InHardy F → ∃ F₁, InHardy F₁ ∧
      ∀ z, exp (I * s * z) * (rope ω z * F z) = rope ω z * F₁ z) ∧
    ∀ (Fn : ℕ → ℂ → ℂ) (G : ℂ → ℂ), (∀ n, InHardy (Fn n)) → InHardy G →
      Tendsto (fun n => hardyNorm fun z => G z - rope ω z * Fn n z) atTop (𝓝 0) →
      ∃ F, InHardy F ∧ ∀ z, 0 < z.im → G z = rope ω z * F z
```

## Definition 8.1 and Theorem 8.2, equation (28)

`D(γ,τ)^{-1} M_g(γ,τ)^{-1} F(γτ) = F(τ)` for `F = (f*, g)`, at every `τ` with `g(γτ) ≠ 0`. (`vvSlash` and `packPhi`, the function `φ_g`, are defined in [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md).)

```lean
-- PeriodNorm.lean
theorem packaging_identity (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) (h0 : g (act γ τ) ≠ 0) :
    vvSlash ![k, 2 - k] ![ν, fun γ => conj (ν γ)] (fun γ => !![1, packPhi k ν f g γ τ; 0, 1])
      (fun τ => ![f τ, g τ]) γ τ = ![f τ, g τ]
```

## Proposition 8.4

The extension class is trivial if and only if `g = 0`. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `extension_trivial_iff`, `extension_trivial_iff_polynomial`, `packaging_decomposable_iff`, for cusp forms.

## Definition 8.5 and Theorem 8.6

The sum of two completions. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `bisection_isHarmonicMaass`. The two mock modular forms have the same weight and multiplier. The growth condition of Definition 2.1(iii) is a hypothesis there, on the holomorphic parts.

## Proposition 9.3

`|R(Y)| ≤ C_sob ‖R‖_{H¹} ≤ C_sob √Q (δ² + e^{-2πY} + e^{-2π/(Nε)})`, with the constant `C_sob` that the paper writes out (`sobC`) and the constant `Q` of Lemma 5.9. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `trace_le`, `boundary_trace_explicit`, `boundary_trace_polynomial`, and for every real `k` `boundary_trace`.

## Proposition 10.1, equation (29)

The closure residual of independent `d × d` matrices with independent centered Gaussian entries. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `null_baseline`, `null_baseline_bound`, `closureResidual_eq_zero`. `η → 1/√2` in probability as `d → ∞`.

## Equation (30)

`P_γ f(τ) = (cτ+d)^{-k} f(γτ) - (cτ+d)^{2-2k} Φ_γ g(τ)` for the packaging of Theorem 8.2, with `P_γ = 1` and `Φ_γ = φ_g(γ,τ)`, as the paper says after Hypothesis 10.2. The hypothesis itself is not treated.

```lean
-- PeriodNorm.lean
theorem packaging_intertwines (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) (h0 : g (act γ τ) ≠ 0) :
    f τ = slash k ν f γ τ -
      (ν γ)⁻¹ * conj (ν γ) * den γ τ ^ (2 - 2 * (k : ℂ)) * packPhi k ν f g γ τ * g τ
```

## Lemmas A.1 to A.4

The derivatives of the integrand and the trapezoidal rule for them. In [`ContextShadow`](../ContextShadow/CORRESPONDENCE.md): `second_derivative_bound`, `differentiated_integrand_bounds`, `mixed_partial_bounds`, `differentiated_trapezoid`. The first three have the condition `k ≥ 0` of Lemma A.1, which is needed (`integrand_bounds_fail`). That the series `B_j` of Lemma A.1 converge and satisfy the lemma is `IsCuspForm.coeff_le`, `qBound_le` and `IsQSeries.bound`. The parts of the integral outside `[ε, Y]` are in `differentiated_residual`.
