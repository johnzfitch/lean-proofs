/-
"Every Context Casts a Shadow", Proposition 5.13 and Remarks 5.14 and 5.15: the recency operator and
the Eichler kernel on the half-line.

The two operators on the powers `y^s`, the unitary map `(U f)(t) = e^{(k-1)t/2} f(e^t)` from
`L²(y^{k-2} dy)` to `L²(dt)`, the operators in the variable `t`, and the symbol. The unitary map
and the normal form of `L_k` come from the library `RecencyOperator`, the symbol and its
monotonicity from `EichlerKernel`. The integral of the kernel against a power is Euler's beta
integral, here after the substitution `x = e^t / (1 + e^t)` and with a complex exponent.
-/
import EichlerKernel.Cosines
import EichlerKernel.Spaces
import RecencyOperator.Liouville
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv

namespace ContextShadow

open MeasureTheory Set Function EichlerKernel RecencyOperator

variable {k : ℝ}

/-! ### The powers -/

/-- **Proposition 5.13(i).** `L_k(y^s) = -s(s+k-1) y^s` on `(0,∞)`, where `L_k` is applied to the
derivative `s y^{s-1}`. -/
theorem recencyOp_rpow (k s : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => y ^ s) (s * y ^ (s - 1)) y ∧
      recencyOp k (fun y => s * y ^ (s - 1)) y = -(s * (s + k - 1)) * y ^ s := by
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl hy.ne'), ?_⟩
  have h1 : (fun z : ℝ => z ^ k * (s * z ^ (s - 1))) =ᶠ[nhds y] fun z => s * z ^ (s + k - 1) := by
    filter_upwards [lt_mem_nhds hy] with z hz
    rw [mul_left_comm, ← Real.rpow_add hz]
    congr 2; ring
  have h2 := (Real.hasDerivAt_rpow_const (p := s + k - 1) (Or.inl hy.ne')).const_mul s
  have h3 : y ^ (2 - k) * y ^ (s + k - 1 - 1) = y ^ s := by
    rw [← Real.rpow_add hy]; congr 1; ring
  rw [recencyOp, h1.deriv_eq, h2.deriv]
  linear_combination (-(s * (s + k - 1))) * h3

/-- The eigenvalue `-s(s+k-1)` is positive for `-(k-1) < s < 0`. -/
theorem mellin_eigenvalue_pos {s : ℝ} (h1 : -(k - 1) < s) (h2 : s < 0) :
    0 < -(s * (s + k - 1)) := by
  nlinarith [mul_pos (neg_pos.2 h2) (by linarith : 0 < s + k - 1)]

/-- The substitution `x = e^t / (1 + e^t)` in the integrand of the beta function. -/
lemma sigmoid_cpow_general (k t : ℝ) (s : ℂ) :
    (Real.sigmoid t : ℂ) ^ (k / 2 + s : ℂ) * (1 - Real.sigmoid t : ℂ) ^ (k / 2 - s : ℂ) =
      (ptFun k t : ℂ) * Complex.exp (s * t) := by
  have h1 : (1 - Real.sigmoid t : ℂ) = (Real.sigmoid (-t) : ℂ) := by
    rw [Real.sigmoid_neg]; push_cast; ring
  have hc := two_cosh_pos (t / 2)
  rw [h1, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.sigmoid_pos t).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.sigmoid_pos (-t)).ne'),
    ← Complex.ofReal_log (Real.sigmoid_pos t).le, ← Complex.ofReal_log (Real.sigmoid_pos (-t)).le,
    log_sigmoid, log_sigmoid, neg_div, Real.cosh_neg, ptFun, Real.rpow_def_of_pos hc,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Euler's beta integral on the line**:
`∫ (2cosh(t/2))^{-k} e^{st} dt = B(k/2 + s, k/2 - s)` for every complex `s`. -/
theorem integral_ptFun_cexp (k : ℝ) (s : ℂ) :
    ∫ t : ℝ, (ptFun k t : ℂ) * Complex.exp (s * t) =
      Complex.betaIntegral (k / 2 + s) (k / 2 - s) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt) Real.sigmoid_injective.injOn
    (fun x : ℝ => (x : ℂ) ^ (k / 2 + s - 1 : ℂ) * (1 - x : ℂ) ^ (k / 2 - s - 1 : ℂ))
  rw [Set.image_univ, Real.range_sigmoid, setIntegral_univ] at h
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, h]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h0 := Real.sigmoid_pos t
  have h1 : 0 < 1 - Real.sigmoid t := sub_pos.2 (Real.sigmoid_lt_one t)
  have h2 : (1 - Real.sigmoid t : ℂ) ≠ 0 := by
    have := Complex.ofReal_ne_zero.2 h1.ne'; push_cast at this; exact this
  simp only
  rw [abs_of_pos (mul_pos h0 h1), Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 h0.ne'),
    Complex.cpow_sub _ _ h2, Complex.cpow_one, Complex.cpow_one, ← sigmoid_cpow_general,
    Complex.real_smul]
  have := Complex.ofReal_ne_zero.2 h0.ne'
  push_cast
  field_simp

/-- Euler's beta function of two real numbers, `B(a, b) = Γ(a) Γ(b) / Γ(a + b)`. -/
noncomputable def realBeta (a b : ℝ) : ℝ := Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)

/-- The definition agrees with the beta integral `∫_0^1 x^{a-1} (1-x)^{b-1} dx`. -/
lemma realBeta_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (realBeta a b : ℂ) = Complex.betaIntegral a b := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := a) (t := b) (by simpa) (by simpa)
  have h1 : (Real.Gamma (a + b) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add, Complex.Gamma_ofReal] at h
  rw [realBeta]
  push_cast
  rw [h, mul_div_cancel_left₀ _ h1]

/-- The integral on the line with a real exponent. -/
theorem integral_ptFun_rexp {σ : ℝ} (h1 : -(k / 2) < σ) (h2 : σ < k / 2) :
    ∫ t : ℝ, ptFun k t * Real.exp (σ * t) = realBeta (k / 2 + σ) (k / 2 - σ) := by
  have h := integral_ptFun_cexp k σ
  have h3 := realBeta_eq (a := k / 2 + σ) (b := k / 2 - σ) (by linarith) (by linarith)
  push_cast at h3
  rw [← h3] at h
  rw [← Complex.ofReal_inj, ← h, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun t => ?_)
  push_cast
  rfl

/-- `(e^t + e^s)^{-k} = e^{-k(t+s)/2} (2cosh((t-s)/2))^{-k}`. -/
lemma exp_add_exp_rpow (k t s : ℝ) : (Real.exp t + Real.exp s) ^ (-k) =
    Real.exp (-k * (t + s) / 2) * ptFun k (t - s) := by
  have h1 : Real.exp t + Real.exp s = Real.exp ((t + s) / 2) * (2 * Real.cosh ((t - s) / 2)) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [h1, Real.mul_rpow (Real.exp_pos _).le (two_cosh_pos _).le, ← Real.exp_mul, ptFun]
  congr 2; ring

/-- The measure `μ_k = y^{k-2} dy` on the half-line. -/
noncomputable def halfM (k : ℝ) : Measure ℝ := muOn k (Ioi 0)

lemma halfM_eq (k : ℝ) : halfM k = muOn k (dil 1 '' univ) := by rw [image_dil_univ, halfM]

/-- Integrals over the half-line in the variable `t = log y`. -/
lemma integral_halfM (f : ℝ → ℝ) :
    ∫ y, f y ∂halfM k = ∫ t, Real.exp ((k - 1) * t) * f (Real.exp t) := by
  rw [halfM_eq, integral_muOn one_pos MeasurableSet.univ, setIntegral_univ]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [dil, one_mul]
  rw [← Real.exp_mul, mul_comm t]

/-- **Proposition 5.13(ii).** `∫_0^∞ (y+y')^{-k} y'^s dμ_k(y') = B(s+k-1, 1-s) y^{s-1}` for
`-(k-1) < s < 1`: the kernel lowers the exponent by one. -/
theorem mellin_kernel {s : ℝ} (h1 : -(k - 1) < s) (h2 : s < 1) {y : ℝ} (hy : 0 < y) :
    ∫ y' in Ioi 0, (y + y') ^ (-k) * y' ^ (s + k - 2) =
      realBeta (s + k - 1) (1 - s) * y ^ (s - 1) := by
  set x := Real.log y with hx
  have hy' : y = Real.exp x := (Real.exp_log hy).symm
  have e1 : ∫ y' in Ioi 0, (y + y') ^ (-k) * y' ^ (s + k - 2) =
      ∫ y', (y + y') ^ (-k) * y' ^ s ∂halfM k := by
    rw [halfM, muOn, integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
      (.of_forall fun t => by simp)]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hz : 0 < z := hz
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hz.le _), smul_eq_mul,
      show s + k - 2 = (k - 2) + s by ring, Real.rpow_add hz]
    ring
  have e2 : ∀ t : ℝ, Real.exp ((k - 1) * t) * ((y + Real.exp t) ^ (-k) * Real.exp t ^ s) =
      Real.exp ((s - 1) * x) * (fun u => ptFun k u * Real.exp ((1 - s - k / 2) * u)) (x - t) := by
    intro t
    simp only
    rw [hy', exp_add_exp_rpow, ← Real.exp_mul,
      show Real.exp ((k - 1) * t) * (Real.exp (-k * (x + t) / 2) * ptFun k (x - t) *
        Real.exp (t * s)) = (Real.exp ((k - 1) * t) * Real.exp (-k * (x + t) / 2) *
          Real.exp (t * s)) * ptFun k (x - t) by ring,
      show Real.exp ((s - 1) * x) * (ptFun k (x - t) * Real.exp ((1 - s - k / 2) * (x - t))) =
        (Real.exp ((s - 1) * x) * Real.exp ((1 - s - k / 2) * (x - t))) * ptFun k (x - t) by ring,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [e1, integral_halfM, integral_congr_ae (.of_forall e2), integral_const_mul,
    integral_sub_left_eq_self (fun u => ptFun k u * Real.exp ((1 - s - k / 2) * u)),
    integral_ptFun_rexp (by linarith) (by linarith), hy', ← Real.exp_mul, mul_comm x,
    realBeta, realBeta, mul_comm]
  congr 2
  · rw [mul_comm]; congr 2 <;> ring
  · congr 1; ring

/-! ### The variable `t = log y` -/

/-- `(U f)(t) = e^{(k-1)t/2} f(e^t)`. -/
noncomputable def halfU (k : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp ((k - 1) * t / 2) * f (Real.exp t)

lemma halfU_eq (k : ℝ) (f : ℝ → ℝ) : halfU k f = liou k 1 f := by
  funext t
  rw [halfU, liou_eq k one_pos, Real.log_one, add_zero]

/-- **Proposition 5.13, the unitary map**: `U` is a unitary map from `L²((0,∞), y^{k-2} dy)` onto
`L²(ℝ, dt)`. -/
theorem halfU_unitary (k : ℝ) : ∃ U : Lp ℝ 2 (halfM k) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ),
    ∀ f : Lp ℝ 2 (halfM k), U f =ᵐ[volume] halfU k f := by
  have key : ∀ μ ν : Measure ℝ, μ = muOn k (dil 1 '' univ) → ν = volume.restrict univ →
      ∃ U : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 ν, ∀ f : Lp ℝ 2 μ, U f =ᵐ[ν] halfU k f := by
    rintro μ ν rfl rfl
    exact ⟨liouEquiv k one_pos MeasurableSet.univ, fun f => by
      rw [halfU_eq]; exact liouEquiv_apply k one_pos MeasurableSet.univ f⟩
  exact key _ _ (halfM_eq k) Measure.restrict_univ.symm

/-- **Proposition 5.13, `L_k` in the variable `t`**: `U L_k f = (-∂_t² + (k-1)²/4) U f` for `f`
twice differentiable on `(0,∞)`. -/
theorem halfU_recencyOp (k : ℝ) {f f' : ℝ → ℝ} (hf : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    (hf' : ∀ y, 0 < y → DifferentiableAt ℝ f' y) (t : ℝ) :
    halfU k (recencyOp k f') t =
      -deriv (deriv (halfU k f)) t + (k - 1) ^ 2 / 4 * halfU k f t := by
  have h0 := dil_pos one_pos t
  rw [halfU_eq, halfU_eq]
  exact liouville_normal_form one_pos (by
    filter_upwards [lt_mem_nhds h0] with y hy using hf y hy) (hf' _ h0)

/-- **Proposition 5.13, the Eichler kernel in the variable `t`**: `U T_{K_k} U⁻¹` has the kernel
`e^{-(t+s)/2} (2cosh((t-s)/2))^{-k}`. The identity holds at every point and for every function
`f`. -/
theorem halfU_kernel (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    halfU k (fun y => ∫ y', (y + y') ^ (-k) * f y' ∂halfM k) t =
      ∫ s, Real.exp (-(t + s) / 2) * (2 * Real.cosh ((t - s) / 2)) ^ (-k) * halfU k f s := by
  rw [halfU, integral_halfM, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [halfU]
  rw [exp_add_exp_rpow, ← ptFun]
  have h1 : Real.exp ((k - 1) * t / 2) * Real.exp ((k - 1) * s) * Real.exp (-k * (t + s) / 2) =
      Real.exp (-(t + s) / 2) * Real.exp ((k - 1) * s / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination ptFun k (t - s) * f (Real.exp s) * h1

/-- **Proposition 5.13, the balanced kernel**: `(yy')^{1/2} (y+y')^{-k}` on `L²(dμ_k)` becomes the
convolution with `(2cosh(t/2))^{-k}`. -/
theorem halfU_balanced (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    halfU k (fun y => ∫ y', (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) * f y' ∂halfM k) t =
      ∫ s, (2 * Real.cosh ((t - s) / 2)) ^ (-k) * halfU k f s := by
  rw [halfU, integral_halfM, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [halfU]
  rw [exp_add_exp_rpow, ← ptFun, ← Real.exp_add, ← Real.exp_mul]
  have h1 : Real.exp ((k - 1) * t / 2) * Real.exp ((k - 1) * s) * (Real.exp ((t + s) * (1 / 2)) *
      Real.exp (-k * (t + s) / 2)) = Real.exp ((k - 1) * s / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination ptFun k (t - s) * f (Real.exp s) * h1

/-- The equivalent form of the balanced kernel in Proposition 5.13: `(y+y')^{-k}` on `L²(y^{k-1}
dy)`, with the unitary map `f ↦ e^{kt/2} f(e^t)`. -/
theorem halfU_balanced' (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    Real.exp (k * t / 2) * (∫ y' in Ioi 0, (Real.exp t + y') ^ (-k) * f y' * y' ^ (k - 1)) =
      ∫ s, (2 * Real.cosh ((t - s) / 2)) ^ (-k) * (Real.exp (k * s / 2) * f (Real.exp s)) := by
  have e1 : ∫ y' in Ioi 0, (Real.exp t + y') ^ (-k) * f y' * y' ^ (k - 1) =
      ∫ y', y' * ((Real.exp t + y') ^ (-k) * f y') ∂halfM k := by
    rw [halfM, muOn, integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
      (.of_forall fun t => by simp)]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hz : 0 < z := hz
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hz.le _), smul_eq_mul,
      show k - 1 = (k - 2) + 1 by ring, Real.rpow_add hz, Real.rpow_one]
    ring
  rw [e1, integral_halfM, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only
  rw [exp_add_exp_rpow, ← ptFun]
  have h1 : Real.exp (k * t / 2) * (Real.exp ((k - 1) * s) * (Real.exp s *
      Real.exp (-k * (t + s) / 2))) = Real.exp (k * s / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination ptFun k (t - s) * f (Real.exp s) * h1

/-! ### The symbol -/

/-- **Proposition 5.13, the symbol**: `∫ (2cosh(u/2))^{-k} e^{-iξu} du = |Γ(k/2+iξ)|²/Γ(k)`, which
is positive, even, and strictly decreasing in `|ξ|`. -/
theorem symbol_low_pass (hk : 0 < k) :
    (∀ ξ : ℝ, ∫ u : ℝ, (((2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ) *
        Complex.exp (-(ξ * u) * Complex.I) =
      ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)) ∧
    (∀ ξ, 0 < symb k ξ) ∧ (∀ ξ, symb k (-ξ) = symb k ξ) ∧
    ∀ ξ η : ℝ, |ξ| < |η| → symb k η < symb k ξ :=
  ⟨integral_ptFun_exp hk, symb_pos hk, symb_neg k, fun _ _ => symb_lt_symb hk⟩

open scoped FourierTransform Convolution

/-- **Remark 5.14, the kernel operator on the line**: the Fourier transform of the convolution with
`(2cosh(u/2))^{-k}` is multiplied by `σ̂`. The Fourier transform is that of Mathlib, with
`e^{-2πixξ}`, so the frequency of the paper is `2πξ`. -/
theorem fourier_kernel (hk : 0 < k) {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    𝓕 (fun t => ∫ s, (((2 * Real.cosh ((t - s) / 2)) ^ (-k) : ℝ) : ℂ) * f s) ξ =
      (symb k (2 * Real.pi * ξ) : ℂ) * 𝓕 f ξ := by
  have h1 := Real.fourier_mul_convolution_eq (integrable_ptFun hk).ofReal hf ξ
  have h2 : (fun t => ∫ s, (((2 * Real.cosh ((t - s) / 2)) ^ (-k) : ℝ) : ℂ) * f s) =
      ((fun u => (ptFun k u : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) := by
    funext t
    rw [convolution_def, ← integral_sub_left_eq_self _ volume t]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp [ptFun]
  have h3 : 𝓕 (fun u => (ptFun k u : ℂ)) ξ = (symb k (2 * Real.pi * ξ) : ℂ) := by
    rw [← integral_ptFun_exp hk, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  rw [h2, ← h3]
  exact h1

/-- **Remark 5.14, the recency operator on the line**: `-∂_t² + (k-1)²/4` is the multiplier
`ξ² + (k-1)²/4` under the Fourier transform. With `fourier_kernel` both operators are functions of
the frequency, and the kernel operator is `σ̂((L_k - (k-1)²/4)^{1/2})`. -/
theorem fourier_recency (k : ℝ) {f f' f'' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t) (h0 : Integrable f) (h1 : Integrable f')
    (h2 : Integrable f'') (ξ : ℝ) :
    𝓕 (fun t => -f'' t + ((k - 1) ^ 2 / 4 : ℝ) * f t) ξ =
      (((2 * Real.pi * ξ) ^ 2 + (k - 1) ^ 2 / 4 : ℝ) : ℂ) * 𝓕 f ξ := by
  have e1 : deriv f = f' := funext fun t => (hf t).deriv
  have e2 : deriv f' = f'' := funext fun t => (hf' t).deriv
  have h3 := congrFun (Real.fourier_deriv h0 (fun t => (hf t).differentiableAt)
    (by rwa [e1])) ξ
  have h4 := congrFun (Real.fourier_deriv h1 (fun t => (hf' t).differentiableAt)
    (by rwa [e2])) ξ
  rw [e1] at h3
  rw [e2, h3] at h4
  have h5 : 𝓕 (fun t => -f'' t + ((k - 1) ^ 2 / 4 : ℝ) * f t) ξ =
      -𝓕 f'' ξ + ((k - 1) ^ 2 / 4 : ℝ) * 𝓕 f ξ := by
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
    have hb : ∀ g : ℝ → ℂ, Integrable g → Integrable fun v : ℝ =>
        Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) * g v := fun g hg =>
      hg.bdd_mul (c := 1) (by fun_prop) (.of_forall fun v => by rw [Complex.norm_exp_ofReal_mul_I])
    rw [← integral_neg, ← integral_const_mul]
    refine Eq.trans ?_ (integral_add (hb f'' h2).neg ((hb f h0).const_mul _))
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only
    ring
  rw [h5, h4]
  simp only [smul_eq_mul]
  push_cast
  linear_combination -(2 * Real.pi * ξ : ℂ) ^ 2 * 𝓕 f ξ * Complex.I_sq

/-- **Remark 5.15**: the reproducing kernel of weight `k` on the upper half-plane, normalized at
`iy` and `iy'`, is `(yy')^{k/2} ((y+y')/2)^{-k} = (cosh(u/2))^{-k}` with `u = log(y/y')`. -/
theorem normalized_kernel (k : ℝ) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    (y * y') ^ (k / 2) * ((y + y') / 2) ^ (-k) = Real.cosh (Real.log (y / y') / 2) ^ (-k) := by
  have h1 : Real.cosh (Real.log (y / y') / 2) = (y + y') / 2 * (y * y') ^ (-(1 / 2) : ℝ) := by
    rw [Real.log_div hy.ne' hy'.ne', Real.cosh_eq, Real.mul_rpow hy.le hy'.le,
      Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hy']
    have a1 : y = Real.exp (Real.log y) := (Real.exp_log hy).symm
    have a2 : y' = Real.exp (Real.log y') := (Real.exp_log hy').symm
    have b1 : Real.exp ((Real.log y - Real.log y') / 2) =
        Real.exp (Real.log y) * (Real.exp (Real.log y * -(1 / 2)) *
          Real.exp (Real.log y' * -(1 / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have b2 : Real.exp (-((Real.log y - Real.log y') / 2)) =
        Real.exp (Real.log y') * (Real.exp (Real.log y * -(1 / 2)) *
          Real.exp (Real.log y' * -(1 / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [b1, b2, ← a1, ← a2]; ring
  have h2 : 0 < y * y' := by positivity
  rw [h1, Real.mul_rpow (x := (y + y') / 2) (by positivity) (by positivity), ← Real.rpow_mul h2.le,
    mul_comm]
  congr 2; ring

end ContextShadow
