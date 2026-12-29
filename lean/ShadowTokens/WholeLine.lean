/-
"Shadow Tokens: Mathematical Proofs", Proposition 7.3, Theorem 7.6(a), and the first sentence of
Theorem 7.6(b): the kernel operator `T_PT` on the whole line.

`T_PT` is the convolution by `(2 cosh(u/2))^{-k}` on `L²(ℝ, dt)`. On the Fourier side it is the
multiplication by the symbol `σ̂(ξ) = |Γ(k/2 + iξ)|² / Γ(k)`. The operator
`U L_k U⁻¹ = -∂_t² + V_0`, with the domain of all `f ∈ L²` for which `-f'' + V_0 f`, taken in the
sense of distributions, is in `L²`, is the multiplication by `ξ² + V_0`.

Mathlib has no functional calculus for unbounded operators. Two forms of `T_PT = h(U L_k U⁻¹)` are
proved. On the Fourier side the two operators are the multiplications by `h(ξ² + V_0)` and by
`ξ² + V_0`. And with the bounded self-adjoint operator `R = (U L_k U⁻¹ + 1)⁻¹` the operator `T_PT`
is `H(R)` in the continuous functional calculus of Mathlib, where `H(x) = h(1/x - 1)`; since
`U L_k U⁻¹ = 1/R - 1`, this is `h(U L_k U⁻¹)`.
-/
import EichlerKernel.Counting
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import ShadowTokens.Fourier
import ShadowTokens.Modes

namespace ShadowTokens

open MeasureTheory Filter Topology FourierTransform SchwartzMap EichlerKernel Laplacian
open scoped InnerProductSpace BoundedContinuousFunction ENNReal

variable {k : ℝ}

/-! ### The function `h` -/

/-- The function `h` of formula (6), in the reading of the text after Proposition 7.3, which also
covers `λ < V_0`: `h(λ) = Γ(k/2 + iz) Γ(k/2 - iz) / Γ(k)` with `z = √(λ - V_0)`. -/
noncomputable def hfun (k l : ℝ) : ℂ :=
  Complex.Gamma (k / 2 + ((l - V0 k : ℝ) : ℂ) ^ (1 / 2 : ℂ) * Complex.I) *
    Complex.Gamma (k / 2 - ((l - V0 k : ℝ) : ℂ) ^ (1 / 2 : ℂ) * Complex.I) / Complex.Gamma k

lemma symb_eq_mul (k ξ : ℝ) : (symb k ξ : ℂ) =
    Complex.Gamma (k / 2 + ξ * Complex.I) * Complex.Gamma (k / 2 - ξ * Complex.I) /
      Complex.Gamma k := by
  have h1 : Complex.Gamma (k / 2 - ξ * Complex.I) =
      starRingEnd ℂ (Complex.Gamma (k / 2 + ξ * Complex.I)) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [map_ofNat, sub_eq_add_neg]
  rw [h1, Complex.mul_conj', symb, Complex.Gamma_ofReal]
  push_cast; rfl

/-- **Formula (6)**: for `λ ≥ V_0`, `h(λ) = |Γ(k/2 + i√(λ - V_0))|² / Γ(k)`. -/
theorem hfun_of_le {l : ℝ} (hl : V0 k ≤ l) :
    hfun k l =
      ((‖Complex.Gamma (k / 2 + √(l - V0 k) * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ) := by
  have h1 : ((l - V0 k : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (√(l - V0 k) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (sub_nonneg.2 hl)]; simp
  rw [hfun, h1, ← symb_eq_mul]; rfl

/-- `σ̂(ξ) = h(ξ² + V_0)`. -/
theorem hfun_sq_add (k ξ : ℝ) : hfun k (ξ ^ 2 + V0 k) = (symb k ξ : ℂ) := by
  rw [hfun_of_le (by nlinarith [sq_nonneg ξ]), add_sub_cancel_right, Real.sqrt_sq_eq_abs]
  rcases abs_choice ξ with h | h <;> rw [h]
  · rfl
  · rw [← symb_neg]; rfl

/-- **The value at the ground state**: `h(0) = Γ(1/2) Γ(k - 1/2) / Γ(k)`, for `k ≥ 1`. -/
theorem hfun_zero (hk : 1 ≤ k) :
    hfun k 0 = ((Real.Gamma (1 / 2) * Real.Gamma (k - 1 / 2) / Real.Gamma k : ℝ) : ℂ) := by
  have h0 : (0 - V0 k : ℝ) = -((k - 1) / 2) ^ 2 := by rw [V0]; ring
  have h1 : ((0 - V0 k : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((k - 1) / 2 : ℝ) * Complex.I := by
    rw [Complex.ofReal_cpow_of_nonpos (by rw [h0]; nlinarith [sq_nonneg ((k - 1) / 2)]), h0]
    have h2 : (-((-((k - 1) / 2) ^ 2 : ℝ) : ℂ)) = ((((k - 1) / 2) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have h3 : Complex.exp (Real.pi * Complex.I * (1 / 2)) = Complex.I := by
      rw [show (Real.pi * Complex.I * (1 / 2) : ℂ) = Real.pi / 2 * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I]
    rw [h2, h3, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
  have h4 : (k / 2 + ((k - 1) / 2 : ℝ) * Complex.I * Complex.I : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.I_mul_I]; push_cast; ring
  have h5 : (k / 2 - ((k - 1) / 2 : ℝ) * Complex.I * Complex.I : ℂ) = ((k - 1 / 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.I_mul_I]; push_cast; ring
  rw [hfun, h1, h4, h5, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast; rfl

/-! ### `T_PT` as a convolution -/

/-- `T` is the convolution by `(2 cosh(u/2))^{-k}` on `L²(ℝ, dt)`. This is the paper's `T_PT` on the
whole line. -/
def IsConvolution (k : ℝ) (T : L2C →L[ℂ] L2C) : Prop :=
  ∀ f, T f =ᵐ[volume] fun t => ∫ s, (((2 * Real.cosh ((t - s) / 2)) ^ (-k) : ℝ) : ℂ) * f s

lemma norm_symb_le (hk : 0 < k) (ξ : ℝ) : ‖(symb k ξ : ℂ)‖ ≤ symb k 0 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (symb_pos hk ξ).le]
  exact symb_le_zero hk ξ

/-- The multiplier `σ̂(2πξ)`. -/
noncomputable def symbBcf (hk : 0 < k) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun ξ => (symb k (2 * Real.pi * ξ) : ℂ))
    (Complex.continuous_ofReal.comp ((continuous_symb hk).comp (by fun_prop))) (symb k 0)
    fun _ => norm_symb_le hk _

lemma symbBcf_apply (hk : 0 < k) (ξ : ℝ) : symbBcf hk ξ = (symb k (2 * Real.pi * ξ) : ℂ) := rfl

/-- The operator `T_PT` on `L²(ℝ)`, defined here by its symbol; `isConvolution_lineOp` says that it
is the convolution. -/
noncomputable def lineOp (hk : 0 < k) : L2C →L[ℂ] L2C := multiplier (symbBcf hk)

lemma ptFun_le_one (hk : 0 ≤ k) (u : ℝ) : ptFun k u ≤ 1 := by
  refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
  linarith [Real.one_le_cosh (u / 2)]

lemma continuous_ptFunC (k : ℝ) : Continuous fun u => (ptFun k u : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_ptFun k)

lemma norm_ptFunC_le (hk : 0 ≤ k) (u : ℝ) : ‖(ptFun k u : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (ptFun_pos k u).le]; exact ptFun_le_one hk u

/-- A bounded integrable function is square integrable. -/
lemma memLp_two_of_bound {f : ℝ → ℂ} (hf : Integrable f) {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C) :
    MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hf.1]
  refine (hf.norm.const_mul C).mono' (hf.1.norm.pow 2) (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)

lemma fourier_ptFun (hk : 0 < k) (ξ : ℝ) :
    𝓕 (fun u => (ptFun k u : ℂ)) ξ = (symb k (2 * Real.pi * ξ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_ptFun_exp hk]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast; ring

/-- The function `s ↦ (2 cosh((t-s)/2))^{-k}` as an element of `L²(ℝ)`. -/
lemma memLp_ptFun_sub (hk : 0 < k) (t : ℝ) : MemLp (fun s => (ptFun k (t - s) : ℂ)) 2 volume :=
  memLp_two_of_bound ((integrable_ptFun hk).comp_sub_left t).ofReal fun _ => norm_ptFunC_le hk.le _

lemma integral_ptFun_eq_inner (hk : 0 < k) (t : ℝ) (f : L2C) :
    ∫ s, (ptFun k (t - s) : ℂ) * f s = ⟪(memLp_ptFun_sub hk t).toLp _, f⟫_ℂ := by
  rw [inner_L2C]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_ptFun_sub hk t).coeFn_toLp] with s hs
  rw [hs, Complex.conj_ofReal]

lemma lineOp_schwartz (hk : 0 < k) (f : 𝓢(ℝ, ℂ)) :
    lineOp hk (f.toLp 2) =ᵐ[volume] fun t => ∫ s, (ptFun k (t - s) : ℂ) * f s := by
  set K : ℝ → ℂ := fun u => (ptFun k u : ℂ) with hK
  have hKi : Integrable K := (integrable_ptFun hk).ofReal
  set h : ℝ → ℂ := convolution K f (ContinuousLinearMap.mul ℂ ℂ) volume with hh
  have h1 : Integrable h := hKi.integrable_convolution _ f.integrable
  have h2 : ∀ t, h t = ∫ s, K (t - s) * f s := fun t => by
    rw [hh, convolution_def, ← integral_sub_left_eq_self (fun s => K (t - s) * f s) _ t]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp
  have h3 : ∀ t, ‖h t‖ ≤ ∫ s, ‖f s‖ := fun t => by
    rw [h2]
    refine norm_integral_le_of_norm_le f.integrable.norm (.of_forall fun s => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_ptFunC_le hk.le _)
  have h4 : MemLp h 2 volume := memLp_two_of_bound h1 h3
  have h5 : lineOp hk (f.toLp 2) = h4.toLp h := by
    refine fourierL2.injective (Lp.ext ?_)
    have h6 := (𝓕 f).coeFn_toLp 2 volume
    rw [← SchwartzMap.toLp_fourier_eq] at h6
    filter_upwards [fourier_multiplier (symbBcf hk) (f.toLp 2), fourier_toLp_ae h1 h4, h6]
      with ξ h7 h8 h9
    rw [lineOp, h7, h8, fourierL2_apply, h9, hh, Real.fourier_mul_convolution_eq hKi f.integrable,
      SchwartzMap.fourier_coe, fourier_ptFun hk, symbBcf_apply]
  rw [h5]
  filter_upwards [h4.coeFn_toLp] with t ht
  rw [ht, h2]

/-- **`T_PT` with the symbol `σ̂` is the convolution**
`(T_PT f)(t) = ∫ (2 cosh((t-s)/2))^{-k} f(s) ds`, for every `f ∈ L²(ℝ)`. -/
theorem isConvolution_lineOp (hk : 0 < k) : IsConvolution k (lineOp hk) := by
  intro f
  obtain ⟨x, hx, hxf⟩ := mem_closure_iff_seq_limit.1 (SchwartzMap.denseRange_toLpCLM (F := ℂ)
    (μ := (volume : Measure ℝ)) (p := 2) ENNReal.ofNat_ne_top f)
  choose φ hφ using hx
  have h1 := ((lineOp hk).continuous.tendsto f).comp hxf
  obtain ⟨ns, hns, h2⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h3 : ∀ᵐ t, ∀ n, lineOp hk (x n) t = ⟪(memLp_ptFun_sub hk t).toLp _, x n⟫_ℂ :=
    ae_all_iff.2 fun n => by
      have h4 := lineOp_schwartz hk (φ n)
      have h5 : (φ n).toLp 2 = x n := hφ n
      rw [h5] at h4
      filter_upwards [h4] with t ht
      rw [ht, ← integral_ptFun_eq_inner hk]
      refine integral_congr_ae ?_
      rw [← h5]
      filter_upwards [(φ n).coeFn_toLp 2 volume] with s hs
      rw [hs]
  filter_upwards [h2, h3] with t h4 h5
  refine tendsto_nhds_unique h4 ?_
  simp only [Function.comp, h5]
  have h6 : ∫ s, (((2 * Real.cosh ((t - s) / 2)) ^ (-k) : ℝ) : ℂ) * f s =
      ⟪(memLp_ptFun_sub hk t).toLp _, f⟫_ℂ := integral_ptFun_eq_inner hk t f
  rw [h6]
  exact ((innerSL ℂ ((memLp_ptFun_sub hk t).toLp _)).continuous.tendsto f).comp
    (hxf.comp hns.tendsto_atTop)

/-- The convolution formula determines the operator. -/
theorem IsConvolution.eq_lineOp (hk : 0 < k) {T : L2C →L[ℂ] L2C} (h : IsConvolution k T) :
    T = lineOp hk := by
  ext1 f
  exact Lp.ext ((h f).trans (isConvolution_lineOp hk f).symm)

/-- `T_PT` has the symbol `σ̂(ξ) = |Γ(k/2 + iξ)|² / Γ(k)`. -/
theorem hasSymbol_lineOp (hk : 0 < k) :
    HasSymbol (lineOp hk) fun ξ => (symb k ξ : ℂ) := fun f => fourier_multiplier (symbBcf hk) f

/-- **Theorem 7.6(a), first sentence.** `T_PT`, the convolution by `(2 cosh(u/2))^{-k}`, is the
unique bounded operator on `L²(ℝ, dt)` that commutes with translations and has the symbol
`σ̂(ξ) = |Γ(k/2 + iξ)|² / Γ(k)`: an operator has these two properties if and only if it is the
convolution. That every bounded operator that commutes with translations has a symbol is
`exists_symbol`. -/
theorem convolution_iff (hk : 0 < k) (T : L2C →L[ℂ] L2C) :
    IsConvolution k T ↔ CommutesWithTranslations T ∧ HasSymbol T fun ξ =>
      ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ) := by
  constructor
  · intro h
    rw [h.eq_lineOp hk]
    exact ⟨(hasSymbol_lineOp hk).commutes, hasSymbol_lineOp hk⟩
  · rintro ⟨-, h⟩
    rw [h.unique (hasSymbol_lineOp hk)]
    exact isConvolution_lineOp hk

/-! ### The operator `-∂² + V_0` -/

/-- `f` lies in the domain of `U L_k U⁻¹ = -∂_t² + V_0` on `L²(ℝ, dt)`, and `g = -f'' + V_0 f`. The
derivative is taken in the sense of tempered distributions, and `Δ` is the second derivative on `ℝ`.
-/
def IsSchrodinger (k : ℝ) (f g : L2C) : Prop :=
  -Δ (f : 𝓢'(ℝ, ℂ)) + (V0 k : ℂ) • (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))

/-- For a Schwartz function `f` the operator is `-f'' + V_0 f` with the usual derivatives. -/
theorem isSchrodinger_schwartz (k : ℝ) (f g : 𝓢(ℝ, ℂ))
    (hg : ∀ t, g t = -deriv (deriv f) t + V0 k * f t) :
    IsSchrodinger k (f.toLp 2) (g.toLp 2) := by
  have h1 : g = -Δ f + (V0 k : ℂ) • f := by
    ext t
    rw [hg, add_apply, neg_apply, smul_apply, SchwartzMap.laplacian_apply,
      InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
      smul_eq_mul]
  rw [IsSchrodinger, Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
    TemperedDistribution.laplacian_toTemperedDistributionCLM_eq, h1, map_add, map_neg, map_smul]

/-- **On the Fourier side `U L_k U⁻¹ = -∂_t² + V_0` is the multiplication by `ξ² + V_0`** (`ξ`
replaced by `2πξ` for the Fourier transform of Mathlib), including the domain. -/
theorem isSchrodinger_iff (k : ℝ) (f g : L2C) :
    IsSchrodinger k f g ↔ fourierL2 g =ᵐ[volume]
      fun ξ => (((2 * Real.pi * ξ) ^ 2 + V0 k : ℝ) : ℂ) * fourierL2 f ξ := by
  have hq : (fun x : ℝ => Complex.ofReal (‖x‖ ^ 2)).HasTemperateGrowth := by fun_prop
  have hF : ∀ u : L2C, 𝓕 (u : 𝓢'(ℝ, ℂ)) = (fourierL2 u : 𝓢'(ℝ, ℂ)) :=
    Lp.fourier_toTemperedDistribution_eq
  have hinj : ∀ T S : 𝓢'(ℝ, ℂ), T = S ↔ (𝓕 T : 𝓢'(ℝ, ℂ)) = 𝓕 S := fun T S => by
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    have h1 : (𝓕⁻ (𝓕 T : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) = T := FourierTransform.fourierInv_fourier_eq T
    have h2 : (𝓕⁻ (𝓕 S : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) = S := FourierTransform.fourierInv_fourier_eq S
    rw [← h1, h, h2]
  have hi : ∀ (φ : 𝓢(ℝ, ℂ)) (u : L2C), Integrable fun x => φ x * u x := fun φ u =>
    (φ.memLp 2 volume).integrable_mul (Lp.memLp u)
  -- the equation after a Fourier transform, tested with a Schwartz function
  have h1 : IsSchrodinger k f g ↔ ∀ φ : 𝓢(ℝ, ℂ),
      ∫ x, φ x * ((((2 * Real.pi * x) ^ 2 + V0 k : ℝ) : ℂ) * fourierL2 f x) =
        ∫ x, φ x * fourierL2 g x := by
    have h2 : (𝓕 (-Δ (f : 𝓢'(ℝ, ℂ)) + (V0 k : ℂ) • (f : 𝓢'(ℝ, ℂ))) : 𝓢'(ℝ, ℂ)) =
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ) • TemperedDistribution.smulLeftCLM ℂ
          (fun x : ℝ => Complex.ofReal (‖x‖ ^ 2)) (fourierL2 f : 𝓢'(ℝ, ℂ)) +
        (V0 k : ℂ) • (fourierL2 f : 𝓢'(ℝ, ℂ)) := by
      have h3 : -Δ (f : 𝓢'(ℝ, ℂ)) = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) • (𝓕⁻
          (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => Complex.ofReal (‖x‖ ^ 2))
            (fourierL2 f : 𝓢'(ℝ, ℂ))) : 𝓢'(ℝ, ℂ)) := by
        rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
          TemperedDistribution.fourierMultiplierCLM_apply, hF, neg_smul, neg_neg]
        rfl
      rw [h3, FourierTransform.fourier_add, FourierTransform.fourier_smul,
        FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq, hF]
    rw [IsSchrodinger, hinj, h2, hF, DFunLike.ext_iff]
    refine forall_congr' fun φ => ?_
    have h4 : ∫ x, φ x * ((((2 * Real.pi * x) ^ 2 + V0 k : ℝ) : ℂ) * fourierL2 f x) =
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * (∫ x, SchwartzMap.smulLeftCLM ℂ
          (fun x : ℝ => Complex.ofReal (‖x‖ ^ 2)) φ x * fourierL2 f x) +
        (V0 k : ℂ) * ∫ x, φ x * fourierL2 f x := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only
      rw [SchwartzMap.smulLeftCLM_apply_apply hq, Real.norm_eq_abs, sq_abs, smul_eq_mul]
      push_cast; ring
    rw [h4]
    simp only [add_apply, smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply, smul_eq_mul]
  rw [h1]
  constructor
  · intro h
    have hloc : LocallyIntegrable
        (fun x => (((2 * Real.pi * x) ^ 2 + V0 k : ℝ) : ℂ) * fourierL2 f x) volume := by
      rw [locallyIntegrable_iff]
      intro s hs
      exact (((Lp.memLp (fourierL2 f)).locallyIntegrable (by norm_num)).integrableOn_isCompact
        hs).continuousOn_mul (by fun_prop) hs
    have h5 := ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp (fourierL2 g)).locallyIntegrable (by norm_num)) hloc fun φ hφ hs => by
        have hs' : HasCompactSupport fun x => (φ x : ℂ) := hs.comp_left Complex.ofReal_zero
        have h6 := h (hs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ))
        simp only [← Complex.coe_smul]
        exact h6.symm
    exact h5
  · intro h φ
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]

/-- `-∂² + V_0` is symmetric. -/
theorem IsSchrodinger.symm {f g f' g' : L2C} (h : IsSchrodinger k f g)
    (h' : IsSchrodinger k f' g') : ⟪g, f'⟫_ℂ = ⟪f, g'⟫_ℂ := by
  rw [← fourierL2.inner_map_map, ← fourierL2.inner_map_map f, inner_L2C, inner_L2C]
  refine integral_congr_ae ?_
  filter_upwards [(isSchrodinger_iff k f g).1 h, (isSchrodinger_iff k f' g').1 h'] with ξ h1 h2
  rw [h1, h2, map_mul, Complex.conj_ofReal]
  ring

/-! ### The resolvent and the functional calculus -/

/-- `R = (U L_k U⁻¹ + 1)⁻¹`: for every `g`, `u = R g` lies in the domain and
`(-∂² + V_0) u + u = g`; and `R ((-∂² + V_0) f + f) = f` for every `f` in the domain. -/
def IsResolvent (k : ℝ) (R : L2C →L[ℂ] L2C) : Prop :=
  (∀ g, IsSchrodinger k (R g) (g - R g)) ∧ ∀ f g, IsSchrodinger k f g → R (g + f) = f

lemma V0_nonneg (k : ℝ) : 0 ≤ V0 k := by rw [V0]; positivity

lemma quad_pos (k ξ : ℝ) : 0 < (2 * Real.pi * ξ) ^ 2 + V0 k + 1 := by
  have := V0_nonneg k; positivity

/-- The multiplier `1 / ((2πξ)² + V_0 + 1)`. -/
noncomputable def resBcf (k : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ => ((((2 * Real.pi * ξ) ^ 2 + V0 k + 1)⁻¹ : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp ((by fun_prop :
      Continuous fun ξ : ℝ => (2 * Real.pi * ξ) ^ 2 + V0 k + 1).inv₀ fun ξ => (quad_pos k ξ).ne')) 1
    fun ξ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (quad_pos k ξ).le)]
      refine inv_le_one_of_one_le₀ ?_
      have := V0_nonneg k
      nlinarith [sq_nonneg (2 * Real.pi * ξ)]

lemma resBcf_apply (k ξ : ℝ) :
    resBcf k ξ = ((((2 * Real.pi * ξ) ^ 2 + V0 k + 1)⁻¹ : ℝ) : ℂ) := rfl

/-- The operator `(U L_k U⁻¹ + 1)⁻¹` exists. -/
theorem isResolvent_multiplier (k : ℝ) : IsResolvent k (multiplier (resBcf k)) := by
  constructor
  · intro g
    rw [isSchrodinger_iff, map_sub]
    filter_upwards [fourier_multiplier (resBcf k) g,
      Lp.coeFn_sub (fourierL2 g) (fourierL2 (multiplier (resBcf k) g))] with ξ h1 h2
    have h3 : (((2 * Real.pi * ξ) ^ 2 + V0 k + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (quad_pos k ξ).ne'
    rw [h2, Pi.sub_apply, h1, resBcf_apply, Complex.ofReal_inv]
    set c : ℂ := (((2 * Real.pi * ξ) ^ 2 + V0 k + 1 : ℝ) : ℂ) with hc
    have h4 : (((2 * Real.pi * ξ) ^ 2 + V0 k : ℝ) : ℂ) = c - 1 := by rw [hc]; push_cast; ring
    rw [h4]
    field_simp
  · intro f g h
    rw [isSchrodinger_iff] at h
    refine fourierL2.injective (Lp.ext ?_)
    filter_upwards [fourier_multiplier (resBcf k) (g + f), h,
      Lp.coeFn_add (fourierL2 g) (fourierL2 f)] with ξ h1 h2 h4
    have h3 : (((2 * Real.pi * ξ) ^ 2 + V0 k + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (quad_pos k ξ).ne'
    rw [h1, map_add, h4, Pi.add_apply, h2, resBcf_apply, Complex.ofReal_inv,
      inv_mul_eq_iff_eq_mul₀ h3]
    push_cast; ring

/-- There is only one such operator. -/
theorem IsResolvent.unique {R R' : L2C →L[ℂ] L2C} (h : IsResolvent k R) (h' : IsResolvent k R') :
    R = R' := by
  ext1 g
  have h1 := h'.2 _ _ (h.1 g)
  rw [sub_add_cancel] at h1
  exact h1.symm

/-- The function `H(x) = h(1/x - 1)` for `x > 0`, and `H(x) = 0` for `x ≤ 0`. -/
noncomputable def hres (k x : ℝ) : ℝ := if x ≤ 0 then 0 else symb k √(x⁻¹ - 1 - V0 k)

/-- `H(x) = h(1/x - 1)` for `0 < x ≤ 1/(1 + V_0)`, which is where the spectrum of `R` lies. -/
theorem hres_eq {x : ℝ} (hx : 0 < x) (hx1 : x ≤ (1 + V0 k)⁻¹) :
    (hres k x : ℂ) = hfun k (1 / x - 1) := by
  have h1 : 1 + V0 k ≤ x⁻¹ := (le_inv_comm₀ (by have := V0_nonneg k; positivity) hx).2 hx1
  rw [hres, ite_eq_right hx.not_ge, one_div, hfun_of_le (by linarith)]; rfl

lemma tendsto_symb_atTop (hk : 0 < k) : Tendsto (symb k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun ξ : ℝ => (2 : ℝ) ^ (k / 2 - ξ) * symb k 0) atTop (𝓝 (0 * symb k 0)) := by
    refine Tendsto.mul_const _ ?_
    refine (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp ?_
    exact tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot
  rw [zero_mul] at h1
  refine squeeze_zero' (.of_forall fun ξ => (symb_pos hk ξ).le) ?_ h1
  filter_upwards [eventually_ge_atTop 0] with ξ hξ
  have := symb_le_two_rpow hk ξ
  rwa [abs_of_nonneg hξ] at this

lemma continuous_hres (hk : 0 < k) : Continuous (hres k) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [hres, ite_eq_left (le_of_lt hy)]
  · have h0 : hres k 0 = 0 := by rw [hres, ite_eq_left le_rfl]
    have h1 : Tendsto (fun x : ℝ => symb k √(x⁻¹ - 1 - V0 k)) (𝓝[>] 0) (𝓝 0) := by
      refine (tendsto_symb_atTop hk).comp (Real.tendsto_sqrt_atTop.comp ?_)
      simp only [sub_eq_add_neg]
      refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ ?_)
      exact tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (hres k) (𝓝[≤] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hres, ite_eq_left (Set.mem_Iic.1 hy)]
    have h3 : Tendsto (hres k) (𝓝[>] 0) (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hres, ite_eq_right (not_le.2 hy)]
    have h4 := h2.sup h3
    rw [nhdsLE_sup_nhdsGT] at h4
    rwa [ContinuousAt, h0]
  · have h1 : ContinuousAt (fun x : ℝ => symb k √(x⁻¹ - 1 - V0 k)) x :=
      (continuous_symb hk).continuousAt.comp (Real.continuous_sqrt.continuousAt.comp
        (((continuousAt_inv₀ hx.ne').sub continuousAt_const).sub continuousAt_const))
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [hres, ite_eq_right (not_le.2 hy)]

/-- Evaluation at a point, as a homomorphism of star algebras. -/
noncomputable def evalHom (ξ : ℝ) : (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] ℂ where
  toFun m := m ξ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' _ := rfl

lemma isSelfAdjoint_resBcf (k : ℝ) : IsSelfAdjoint (resBcf k) := by
  ext ξ
  rw [BoundedContinuousFunction.star_apply, resBcf_apply]
  exact Complex.conj_ofReal _

/-- The function `z ↦ H(Re z)` on `ℂ`. For a self-adjoint operator, whose spectrum is real, it gives
the same operator as `H`. -/
noncomputable def hresC (k : ℝ) (z : ℂ) : ℂ := (hres k z.re : ℂ)

lemma continuous_hresC (hk : 0 < k) : Continuous (hresC k) :=
  Complex.continuous_ofReal.comp ((continuous_hres hk).comp Complex.continuous_re)

/-- `H(((2πξ)² + V_0 + 1)⁻¹) = σ̂(2πξ)`, in the functional calculus of bounded continuous
functions. -/
lemma cfc_resBcf (hk : 0 < k) : cfc (hresC k) (resBcf k) = symbBcf hk := by
  ext ξ
  have h0 : IsStarNormal (resBcf k) := (isSelfAdjoint_resBcf k).isStarNormal
  have h1 := (evalHom ξ).map_cfc (hresC k) (resBcf k) (continuous_hresC hk).continuousOn
    (continuous_eval_const ξ) h0 (h0.map (evalHom ξ))
  have h2 : evalHom ξ (resBcf k) =
      algebraMap ℂ ℂ (((((2 * Real.pi * ξ) ^ 2 + V0 k + 1)⁻¹ : ℝ) : ℂ)) := rfl
  rw [h2, cfc_algebraMap] at h1
  refine h1.trans ?_
  rw [hresC, Complex.ofReal_re, hres, ite_eq_right (inv_pos.2 (quad_pos k ξ)).not_ge, inv_inv,
    symbBcf_apply, show (2 * Real.pi * ξ) ^ 2 + V0 k + 1 - 1 - V0 k = (2 * Real.pi * ξ) ^ 2 by ring,
    Real.sqrt_sq_eq_abs]
  rcases abs_choice (2 * Real.pi * ξ) with h | h <;> rw [h]
  · rfl
  · rw [symb_neg]; rfl

/-- **Proposition 7.3 (functional calculus on `ℝ`).** Let `T_PT` be the convolution by
`(2 cosh(u/2))^{-k}` on `L²(ℝ, dt)`, and let `R = (U L_k U⁻¹ + 1)⁻¹`, where
`U L_k U⁻¹ = -∂_t² + V_0`. Then `R` is self-adjoint and `T_PT = H(R)` in the continuous functional
calculus, with `H(x) = h(1/x - 1)`, `H(0) = 0`. As `U L_k U⁻¹ = 1/R - 1`, this is
`T_PT = h(U L_k U⁻¹)`. -/
theorem functional_calculus (hk : 0 < k) {T R : L2C →L[ℂ] L2C} (hT : IsConvolution k T)
    (hR : IsResolvent k R) : IsSelfAdjoint R ∧ T = cfc (hresC k) R := by
  have h1 : IsSelfAdjoint (multiplier (resBcf k)) := (isSelfAdjoint_resBcf k).map multiplier
  rw [hT.eq_lineOp hk, hR.unique (isResolvent_multiplier k)]
  refine ⟨h1, ?_⟩
  rw [lineOp, ← cfc_resBcf hk]
  exact multiplier.map_cfc (hresC k) (resBcf k) (continuous_hresC hk).continuousOn
    (AddMonoidHomClass.continuous_of_bound multiplier 1 fun m => by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le multiplier m)
    (isSelfAdjoint_resBcf k).isStarNormal h1.isStarNormal

/-- The spectrum of `R = (U L_k U⁻¹ + 1)⁻¹` lies in `[0, 1/(1 + V_0)]`. There `H(x) = h(1/x - 1)`
for `x > 0`, by `hres_eq`. -/
theorem spectrum_resolvent {R : L2C →L[ℂ] L2C} (hR : IsResolvent k R) :
    spectrum ℂ R ⊆ (fun x : ℝ => (x : ℂ)) '' Set.Icc 0 (1 + V0 k)⁻¹ := by
  have hV := V0_nonneg k
  rw [hR.unique (isResolvent_multiplier k)]
  refine (AlgHom.spectrum_apply_subset multiplier (resBcf k)).trans fun z hz => ?_
  by_contra hzK
  have hK : IsClosed ((fun x : ℝ => (x : ℂ)) '' Set.Icc 0 (1 + V0 k)⁻¹) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hne : ((fun x : ℝ => (x : ℂ)) '' Set.Icc 0 (1 + V0 k)⁻¹).Nonempty :=
    ⟨_, 0, ⟨le_rfl, inv_nonneg.2 (by linarith)⟩, rfl⟩
  have hδ := (hK.notMem_iff_infDist_pos hne).1 hzK
  set δ := Metric.infDist z ((fun x : ℝ => (x : ℂ)) '' Set.Icc 0 (1 + V0 k)⁻¹)
  have h1 : ∀ ξ, δ ≤ ‖z - resBcf k ξ‖ := fun ξ => by
    rw [← dist_eq_norm]
    refine Metric.infDist_le_dist_of_mem ⟨((2 * Real.pi * ξ) ^ 2 + V0 k + 1)⁻¹,
      ⟨inv_nonneg.2 (quad_pos k ξ).le, inv_anti₀ (by linarith) ?_⟩, rfl⟩
    linarith [sq_nonneg (2 * Real.pi * ξ)]
  have h2 : ∀ ξ, z - resBcf k ξ ≠ 0 := fun ξ => norm_pos_iff.1 (hδ.trans_le (h1 ξ))
  have hc : Continuous fun ξ => (z - resBcf k ξ)⁻¹ :=
    (continuous_const.sub (resBcf k).continuous).inv₀ h2
  refine hz (IsUnit.of_mul_eq_one (BoundedContinuousFunction.ofNormedAddCommGroup _ hc δ⁻¹
    fun ξ => by rw [norm_inv]; exact inv_anti₀ hδ (h1 ξ)) ?_)
  ext ξ
  have h3 : (algebraMap ℂ (ℝ →ᵇ ℂ) z - resBcf k) ξ = z - resBcf k ξ := by
    simp [Algebra.algebraMap_eq_smul_one]
  exact (congrArg (· * (z - resBcf k ξ)⁻¹) h3).trans (mul_inv_cancel₀ (h2 ξ))

/-- **Euler's beta integral**: `B(k/2 - iξ, k/2 + iξ) = |Γ(k/2 + iξ)|² / Γ(k)`. -/
theorem betaIntegral_eq_symb (hk : 0 < k) (ξ : ℝ) :
    Complex.betaIntegral (k / 2 - ξ * Complex.I) (k / 2 + ξ * Complex.I) =
      ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ) := by
  have h1 : 0 < (k / 2 - ξ * Complex.I : ℂ).re := by simp [hk]
  have h2 : 0 < (k / 2 + ξ * Complex.I : ℂ).re := by simp [hk]
  have h3 := Complex.Gamma_mul_Gamma_eq_betaIntegral h1 h2
  rw [show (k / 2 - ξ * Complex.I + (k / 2 + ξ * Complex.I) : ℂ) = k by ring] at h3
  have h4 : Complex.Gamma k ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hk)
  have h5 := symb_eq_mul k ξ
  rw [mul_comm (Complex.Gamma _), h3, mul_div_cancel_left₀ _ h4] at h5
  exact h5.symm

/-- **Proposition 7.3 on the Fourier side.** `U L_k U⁻¹` is the multiplication by `ξ² + V_0`, with
its domain, and `T_PT` is the multiplication by `h(ξ² + V_0) = σ̂(ξ)`, where `σ̂(ξ) = ∫ (2
cosh(u/2))^{-k} e^{-iξu} du = |Γ(k/2 + iξ)|² / Γ(k)`. -/
theorem functional_calculus_fourier (hk : 0 < k) {T : L2C →L[ℂ] L2C} (hT : IsConvolution k T) :
    (∀ f g, IsSchrodinger k f g ↔ fourierL2 g =ᵐ[volume]
      fun ξ => (((2 * Real.pi * ξ) ^ 2 + V0 k : ℝ) : ℂ) * fourierL2 f ξ) ∧
    HasSymbol T (fun ξ => hfun k (ξ ^ 2 + V0 k)) ∧
    ∀ ξ : ℝ, hfun k (ξ ^ 2 + V0 k) =
        ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ) ∧
      ∫ u : ℝ, (((2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ) * Complex.exp (-(ξ * u) * Complex.I) =
        hfun k (ξ ^ 2 + V0 k) := by
  refine ⟨isSchrodinger_iff k, ?_, fun ξ => ⟨hfun_sq_add k ξ, ?_⟩⟩
  · rw [hT.eq_lineOp hk]
    simp_rw [hfun_sq_add]
    exact hasSymbol_lineOp hk
  · rw [hfun_sq_add]; exact integral_ptFun_exp hk ξ

/-! ### The compression to a bounded interval, and `T_K` -/

/-- The extension of `u ∈ L²([a, b])` by zero to `L²(ℝ)`. -/
lemma memLp_extend {a b : ℝ} (u : Lp ℝ 2 (lebI a b)) :
    MemLp ((Set.Ioc a b).indicator fun t => (u t : ℂ)) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
  exact (Lp.memLp u).ofReal

/-- **Theorem 7.6(b), first sentence.** On `[a, b]` the operator `T_PT` is the compression of the
operator in (a): for `u ∈ L²([a, b], dt)` it is the restriction to `[a, b]` of `T_PT` on the whole
line, applied to the extension of `u` by zero. -/
theorem compression {T : L2C →L[ℂ] L2C} (hT : IsConvolution k T) {a b : ℝ}
    (u : Lp ℝ 2 (lebI a b)) :
    ∀ᵐ t ∂(lebI a b), T ((memLp_extend u).toLp _) t = (Top k 0 a b u t : ℂ) := by
  filter_upwards [ae_restrict_of_ae (hT ((memLp_extend u).toLp _)), Top_ae (k := k) (α := 0) u]
    with t h1 h2
  rw [h1, h2, ← integral_complex_ofReal, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_extend u).coeFn_toLp] with s hs
  rw [hs]
  by_cases h3 : s ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem h3, Set.indicator_of_mem h3, aKer_zero]
    push_cast; rfl
  · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem h3, mul_zero]

/-- **The text after Proposition 7.3**: the kernel `e^{-(t+s)/2} (2 cosh((t-s)/2))^{-k}` of `T_K` in
the coordinate `t` is not translation invariant. A translation by `c` multiplies it by `e^{-c}`. -/
theorem kernel_K_translate (k t s c : ℝ) :
    aKer k 1 (t + c) (s + c) = Real.exp (-c) * aKer k 1 t s ∧
      (c ≠ 0 → aKer k 1 (t + c) (s + c) ≠ aKer k 1 t s) := by
  have h1 : aKer k 1 (t + c) (s + c) = Real.exp (-c) * aKer k 1 t s := by
    simp only [aKer, ptKer_eq_ptFun, add_sub_add_right_eq_sub]
    rw [show -1 * (t + c) / 2 = -1 * t / 2 + -c / 2 by ring,
      show -1 * (s + c) / 2 = -1 * s / 2 + -c / 2 by ring, Real.exp_add, Real.exp_add,
      show Real.exp (-c) = Real.exp (-c / 2) * Real.exp (-c / 2) by rw [← Real.exp_add]; ring_nf]
    ring
  refine ⟨h1, fun hc h => ?_⟩
  have h2 : 0 < aKer k 1 t s := by
    rw [aKer, ptKer_eq_ptFun]
    exact mul_pos (mul_pos (Real.exp_pos _) (ptFun_pos _ _)) (Real.exp_pos _)
  rw [h1] at h
  have h3 : Real.exp (-c) = 1 := by
    rw [← mul_left_inj' h2.ne', one_mul]; exact h
  exact hc (by simpa using h3)

/-- **`T_K` on the whole line does not commute with translations.** For every function `f` and every
`c`, `(T_K f(· - c))(t) = e^{-c} (T_K f)(t - c)`; and for the indicator function of `[0, 1]` and
`c ≠ 0` the two functions `T_K f(· - c)` and `(T_K f)(· - c)` are different at every point `t`. -/
theorem operator_K_translate (k : ℝ) :
    (∀ (f : ℝ → ℝ) (t c : ℝ),
      ∫ s, aKer k 1 t s * f (s - c) = Real.exp (-c) * ∫ s, aKer k 1 (t - c) s * f s) ∧
    ∀ t c : ℝ, c ≠ 0 →
      ∫ s, aKer k 1 t s * (Set.Icc (0 : ℝ) 1).indicator 1 (s - c) ≠
        ∫ s, aKer k 1 (t - c) s * (Set.Icc (0 : ℝ) 1).indicator 1 s := by
  have h1 : ∀ (f : ℝ → ℝ) (t c : ℝ),
      ∫ s, aKer k 1 t s * f (s - c) = Real.exp (-c) * ∫ s, aKer k 1 (t - c) s * f s := by
    intro f t c
    rw [← integral_const_mul, ← integral_add_right_eq_self _ c]
    refine integral_congr_ae (.of_forall fun s => ?_)
    have h2 := (kernel_K_translate k (t - c) s c).1
    rw [sub_add_cancel] at h2
    simp only
    rw [h2, add_sub_cancel_right, mul_assoc]
  refine ⟨h1, fun t c hc h => ?_⟩
  rw [h1] at h
  have hc1 : Continuous fun s => aKer k 1 (t - c) s := by
    simp only [aKer, ptKer_eq_ptFun]
    have := continuous_ptFun k
    fun_prop
  have h2 : ∫ s, aKer k 1 (t - c) s * (Set.Icc (0 : ℝ) 1).indicator 1 s =
      ∫ s in (0 : ℝ)..1, aKer k 1 (t - c) s := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [hs]
  have h3 : 0 < ∫ s in (0 : ℝ)..1, aKer k 1 (t - c) s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos (hc1.intervalIntegrable _ _) (fun s => ?_)
      one_pos
    rw [aKer, ptKer_eq_ptFun]
    exact mul_pos (mul_pos (Real.exp_pos _) (ptFun_pos _ _)) (Real.exp_pos _)
  rw [h2] at h
  have h4 : Real.exp (-c) = 1 := by
    rw [← mul_left_inj' h3.ne', one_mul]; exact h
  exact hc (by simpa using h4)

/-- **Theorem 7.6(a).** For `k > 0`: a bounded operator `T_PT` with the convolution formula exists
and is unique; it is the only bounded operator that commutes with translations and has the symbol
`σ̂`; it equals `h(U L_k U⁻¹)`; and `σ̂` is strictly decreasing in `|ξ|`. -/
theorem whole_line (hk : 0 < k) :
    (∃! T : L2C →L[ℂ] L2C, IsConvolution k T) ∧ (∃! R : L2C →L[ℂ] L2C, IsResolvent k R) ∧
      (∀ T : L2C →L[ℂ] L2C, IsConvolution k T ↔ CommutesWithTranslations T ∧ HasSymbol T fun ξ =>
        ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)) ∧
      (∀ T R : L2C →L[ℂ] L2C, IsConvolution k T → IsResolvent k R → T = cfc (hresC k) R) ∧
      ∀ ξ η : ℝ, |ξ| < |η| → ‖Complex.Gamma (k / 2 + η * Complex.I)‖ ^ 2 / Real.Gamma k <
        ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k :=
  ⟨⟨_, isConvolution_lineOp hk, fun _ h => h.eq_lineOp hk⟩,
    ⟨_, isResolvent_multiplier k, fun _ h => h.unique (isResolvent_multiplier k)⟩,
    convolution_iff hk, fun _ _ hT hR => (functional_calculus hk hT hR).2,
    fun _ _ => symb_lt_symb hk⟩

end ShadowTokens
