/-
"The Measure Deformation Bridge", Sections 1.1 and 1.2: `ξ tanh(πξ)`, which is `π⁻¹ |c(ξ)|^{-2}`, is
the Plancherel density of `SL(2,ℝ)/SO(2)`. This file proves the inversion formula at the point `i`
for functions that depend only on the distance from `i` (the Mehler–Fock formula),

  `f(1) = (1/4π) ∫ (𝒮f)(ξ) ξ tanh(πξ) dξ`,

where `(𝒮f)(ξ) = ∫ f(cosh d(z, i)) y^{1/2+iξ} dμ(z)` and `μ = dx dy/y²`. The Plancherel formula is
in `RadialPlancherel.lean`.

Proof. Let `F(t) = (𝒜f)(cosh t)`. By the inversion of the Abel transform
`f(1) = -(1/4π) ∫ F'(t)/sinh(t/2) dt`, and `F'(t) = -(1/2π) ∫ ξ (𝒮f)(ξ) sin(ξt) dξ` by Fourier
inversion. The function `tanh` comes from `∫_0^∞ sin(ξt)/sinh(t/2) dt = π tanh(πξ)`. This is
`2 ∑ ξ/((n+½)²+ξ²)`, by the expansion of `1/sinh`, and the sum is the logarithmic derivative of
`|Γ(½+iξ)|² = π/cosh(πξ)`.
-/
import MeasureDeformation.Abel
import MeasureDeformation.SymbolDecay
import ShadowTokens.Asymptotics
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace MeasureDeformation

open MeasureTheory Filter Topology Set
open scoped ContDiff UpperHalfPlane FourierTransform

variable {f : ℝ → ℂ}

/-! ### The integral of `sin(ξt)/sinh(t/2)` -/

/-- `∑ ξ/((n+½)²+ξ²) = (π/2) tanh(πξ)`. -/
lemma hasSum_tanh (ξ : ℝ) : HasSum (fun n : ℕ => ξ / (((n : ℝ) + 1 / 2) ^ 2 + ξ ^ 2))
    (Real.pi / 2 * Real.tanh (Real.pi * ξ)) := by
  have h1 := (ShadowTokens.im_digamma one_pos ξ).1
  have h2 := ShadowTokens.deriv_log_symbol one_pos ξ
  have h3 : HasDerivAt
      (fun ξ : ℝ => Real.log (‖Complex.Gamma ((1 : ℝ) / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma 1))
      (-(Real.pi * Real.tanh (Real.pi * ξ))) ξ := by
    have h4 : ∀ ξ : ℝ, Real.log (‖Complex.Gamma ((1 : ℝ) / 2 + ξ * Complex.I)‖ ^ 2 /
        Real.Gamma 1) = Real.log Real.pi - Real.log (Real.cosh (Real.pi * ξ)) := fun ξ => by
      have h5 := norm_Gamma_half ξ
      rw [show (((1 / 2 : ℝ) : ℂ) + ξ * Complex.I) = ((1 : ℝ) : ℂ) / 2 + ξ * Complex.I by
        push_cast; rfl] at h5
      rw [h5, Real.Gamma_one, div_one, Real.log_div Real.pi_ne_zero (Real.cosh_pos _).ne']
    simp_rw [h4]
    have h5 : HasDerivAt (fun ξ : ℝ => Real.pi * ξ) Real.pi ξ := by
      simpa using (hasDerivAt_id ξ).const_mul Real.pi
    refine ((h5.cosh.log (Real.cosh_pos _).ne').const_sub _).congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]; ring
  have h6 := h2.unique h3
  rw [show Real.pi / 2 * Real.tanh (Real.pi * ξ) =
    (Complex.digamma ((1 : ℝ) / 2 + ξ * Complex.I)).im by linarith]
  exact h1

/-- `∫_0^∞ e^{-at} cos(ξt) dt = a/(a²+ξ²)` and `∫_0^∞ e^{-at} sin(ξt) dt = ξ/(a²+ξ²)`. -/
lemma integral_exp_cos_sin {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * Real.cos (ξ * t) = a / (a ^ 2 + ξ ^ 2) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * Real.sin (ξ * t) = ξ / (a ^ 2 + ξ ^ 2) := by
  have hr : (-a + ξ * Complex.I : ℂ).re < 0 := by simpa using ha
  have h1 := integral_exp_mul_complex_Ioi hr 0
  have hi := integrableOn_exp_mul_complex_Ioi hr 0
  have h2 : ∀ t : ℝ, Complex.exp ((-a + ξ * Complex.I) * t) =
      ((Real.exp (-(a * t)) * Real.cos (ξ * t) : ℝ) : ℂ) +
        ((Real.exp (-(a * t)) * Real.sin (ξ * t) : ℝ) : ℂ) * Complex.I := fun t => by
    rw [show (-a + ξ * Complex.I : ℂ) * t = ((-(a * t) : ℝ) : ℂ) + ((ξ * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_mul_I]
    push_cast; ring
  have h3 : -Complex.exp ((-a + ξ * Complex.I) * (0 : ℝ)) / (-a + ξ * Complex.I) =
      ((a / (a ^ 2 + ξ ^ 2) : ℝ) : ℂ) + ((ξ / (a ^ 2 + ξ ^ 2) : ℝ) : ℂ) * Complex.I := by
    have h4 : (-a + ξ * Complex.I : ℂ) ≠ 0 := fun h => by rw [h] at hr; simp at hr
    have h5 : (a ^ 2 + ξ ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : a ^ 2 + ξ ^ 2 ≠ 0)
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_iff h4]
    push_cast
    field_simp
    linear_combination -(ξ ^ 2 : ℂ) * Complex.I_sq
  rw [h3] at h1
  constructor
  · have h4 := congrArg Complex.re h1
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi] at h4
    simp only [Complex.reCLM_apply, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero] at h4
    exact h4
  · have h4 := congrArg Complex.im h1
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi] at h4
    simp only [Complex.imCLM_apply, h2, Complex.add_im, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, add_zero, zero_add] at h4
    exact h4

lemma integrableOn_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a * t))) (Ioi 0) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) 0

/-- `∑ 1/(n+½)²` converges. -/
lemma summable_half_sq : Summable fun n : ℕ => 1 / ((n : ℝ) + 1 / 2) ^ 2 := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).2 one_lt_two
  have h1 : Summable fun n : ℕ => 4 * (1 / ((n : ℝ) + 1) ^ 2) := by
    refine ((summable_nat_add_iff 1).2 h).mul_left 4 |>.congr fun n => ?_
    push_cast; rfl
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `∫_0^∞ sin(ξt)/sinh(t/2) dt = π tanh(πξ)`. -/
theorem integral_sin_div_sinh (ξ : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.sin (ξ * t) / Real.sinh (t / 2) =
      Real.pi * Real.tanh (Real.pi * ξ) := by
  have ha : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 / 2 := fun n => by positivity
  set F : ℕ → ℝ → ℝ := fun n t => 2 * (Real.exp (-(((n : ℝ) + 1 / 2) * t)) * Real.sin (ξ * t))
    with hF
  have hi : ∀ n, IntegrableOn (F n) (Ioi 0) := fun n => by
    refine Integrable.const_mul ?_ 2
    refine (integrableOn_exp_neg (ha n)).mono' (by fun_prop) (.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have hs : Summable fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (summable_half_sq.mul_left (2 * |ξ|))
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos (ha n)
    have h2 : ∫ t in Ioi (0 : ℝ), t * Real.exp (-(((n : ℝ) + 1 / 2) * t)) =
        1 / ((n : ℝ) + 1 / 2) ^ 2 := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num] at h1
      simp only [Real.rpow_one, Real.rpow_two, Real.Gamma_two, mul_one] at h1
      rw [h1, one_div_pow]
    have h3 : IntegrableOn (fun t : ℝ => t * Real.exp (-(((n : ℝ) + 1 / 2) * t))) (Ioi 0) := by
      by_contra h
      rw [integral_undef h] at h2
      exact (by have := ha n; positivity : 1 / ((n : ℝ) + 1 / 2) ^ 2 ≠ 0) h2.symm
    rw [← h2, ← integral_const_mul]
    refine setIntegral_mono_on (hi n).norm (h3.const_mul _) measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    rw [hF, norm_mul, norm_mul, Real.norm_of_nonneg two_pos.le,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    have h4 : |Real.sin (ξ * t)| ≤ |ξ| * t := by
      have := Real.abs_sin_le_abs (x := ξ * t)
      rwa [abs_mul, abs_of_pos ht] at this
    nlinarith [mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(((n : ℝ) + 1 / 2) * t))).le]
  have h1 := hasSum_integral_of_summable_integral_norm hi hs
  have h2 : ∀ n, ∫ t in Ioi (0 : ℝ), F n t = 2 * (ξ / (((n : ℝ) + 1 / 2) ^ 2 + ξ ^ 2)) :=
    fun n => by rw [hF, integral_const_mul, (integral_exp_cos_sin (ha n) ξ).2]
  simp_rw [h2] at h1
  have h3 := h1.unique ((hasSum_tanh ξ).mul_left 2)
  rw [show Real.pi * Real.tanh (Real.pi * ξ) = 2 * (Real.pi / 2 * Real.tanh (Real.pi * ξ)) by ring,
    ← h3]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  have h4 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h5 := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le h4).mul_left
    (2 * Real.exp (-(t / 2)) * Real.sin (ξ * t))
  have h6 : ∀ n : ℕ, 2 * Real.exp (-(t / 2)) * Real.sin (ξ * t) * Real.exp (-t) ^ n = F n t :=
    fun n => by
      rw [hF, ← Real.exp_nat_mul]
      have : Real.exp (-(((n : ℝ) + 1 / 2) * t)) = Real.exp (-(t / 2)) * Real.exp (n * -t) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only
      rw [this]; ring
  simp_rw [h6] at h5
  rw [h5.tsum_eq]
  have h7 : Real.sinh (t / 2) = (1 - Real.exp (-t)) / (2 * Real.exp (-(t / 2))) := by
    have h8 : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h9 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    have h10 := Real.exp_pos (-(t / 2))
    rw [Real.sinh_eq, h8]
    field_simp
    linear_combination h9
  have h8 : 1 - Real.exp (-t) ≠ 0 := by linarith
  have h9 := (Real.exp_pos (-(t / 2))).ne'
  rw [h7]
  field_simp

/-- The integral over the whole line. -/
lemma integral_sin_div_sinh_line (ξ : ℝ) :
    ∫ t : ℝ, Real.sin (ξ * t) / Real.sinh (t / 2) =
      2 * Real.pi * Real.tanh (Real.pi * ξ) := by
  have h := integral_comp_abs (f := fun t => Real.sin (ξ * t) / Real.sinh (t / 2))
  rw [integral_sin_div_sinh] at h
  rw [mul_assoc, ← h]
  refine integral_congr_ae (.of_forall fun t => ?_)
  rcases abs_choice t with h1 | h1
  · simp only [h1]
  · simp only [h1, mul_neg, Real.sin_neg, neg_div, Real.sinh_neg, div_neg, neg_neg]

/-- `t/sinh(t/2)` is integrable. -/
lemma integrable_div_sinh : Integrable fun t : ℝ => t / Real.sinh (t / 2) := by
  have h1 := ((EichlerKernel.integrable_ptFun one_pos).comp_div
    (two_ne_zero' ℝ)).const_mul 4
  refine h1.mono' (by fun_prop : Measurable fun t : ℝ =>
    t / Real.sinh (t / 2)).aestronglyMeasurable (.of_forall fun t => ?_)
  have key : ∀ x : ℝ, 0 < x → x / Real.sinh (x / 2) ≤ 4 * EichlerKernel.ptFun 1 (x / 2) :=
    fun x hx => by
      have h2 := Real.sinh_two_mul (x / 4)
      have h3 : x / 4 ≤ Real.sinh (x / 4) := Real.self_le_sinh_iff.2 (by positivity)
      have h4 := Real.cosh_pos (x / 4)
      rw [show 2 * (x / 4) = x / 2 by ring] at h2
      rw [EichlerKernel.ptFun, Real.rpow_neg_one, show x / 2 / 2 = x / 4 by ring, h2,
        div_le_iff₀ (by have : 0 < Real.sinh (x / 4) := by linarith
                        positivity)]
      field_simp
      linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h2 := key (-t) (by linarith)
    rw [neg_div 2 t, Real.sinh_neg, neg_div_neg_eq, EichlerKernel.ptFun, neg_div, Real.cosh_neg]
      at h2
    rw [Real.norm_of_nonneg (div_nonneg_of_nonpos ht.le
      (Real.sinh_nonpos_iff.2 (by linarith)))]
    exact h2
  · have h2 : 0 ≤ EichlerKernel.ptFun 1 (0 / 2) :=
      Real.rpow_nonneg (EichlerKernel.two_cosh_pos _).le _
    rw [zero_div, norm_zero]
    positivity
  · rw [Real.norm_of_nonneg (div_nonneg ht.le (Real.sinh_nonneg_iff.2 (by linarith)))]
    exact key t ht

/-! ### The Fourier transform of a smooth function with compact support -/

/-- The Fourier transform without the factor `2π`, `∫ F(t) e^{iξt} dt`. -/
noncomputable def fhat (F : ℝ → ℂ) (ξ : ℝ) : ℂ := ∫ t : ℝ, F t * Complex.exp (ξ * t * Complex.I)

section fourier

variable {F : ℝ → ℂ}

lemma fhat_eq (F : ℝ → ℂ) (ξ : ℝ) : fhat F ξ = 𝓕 F (-(2 * Real.pi)⁻¹ * ξ) := by
  rw [fhat, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h : -2 * Real.pi * t * (-(2 * Real.pi)⁻¹ * ξ) = ξ * t := by field_simp
  simp only
  rw [h, smul_eq_mul, mul_comm]; push_cast; rfl

/-- `ξ^n F̂(ξ)` is integrable. -/
lemma integrable_pow_fhat (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (n : ℕ) :
    Integrable fun ξ : ℝ => (ξ : ℂ) ^ n * fhat F ξ := by
  set S := hc.toSchwartzMap hF
  have h1 : 𝓕 F = ⇑(𝓕 S : SchwartzMap ℝ ℂ) := (SchwartzMap.fourier_coe S).symm
  have h2 := (𝓕 S).integrable_pow_mul volume n
  have h3 : Integrable fun v : ℝ => (v : ℂ) ^ n * (𝓕 S) v := by
    refine h2.mono' (by fun_prop) (.of_forall fun v => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real]
  have h4 := (h3.comp_mul_left' (R := -(2 * Real.pi)⁻¹) (by simp [Real.pi_ne_zero])).const_mul
    ((-(2 * Real.pi) : ℂ) ^ n)
  refine h4.congr (.of_forall fun ξ => ?_)
  simp only
  rw [fhat_eq, h1, ← mul_assoc, ← mul_pow]
  congr 2
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

/-- The inversion formula `F(t) = (1/2π) ∫ F̂(ξ) e^{-iξt} dξ`. -/
lemma fhat_inversion (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (t : ℝ) :
    (2 * Real.pi : ℂ) * F t = ∫ ξ : ℝ, fhat F ξ * Complex.exp (-(ξ * t * Complex.I)) := by
  set S := hc.toSchwartzMap hF
  have h1 : 𝓕 F = ⇑(𝓕 S : SchwartzMap ℝ ℂ) := (SchwartzMap.fourier_coe S).symm
  have h2 := (hF.continuous.integrable_of_hasCompactSupport hc).fourierInv_fourier_eq
    (by rw [h1]; exact (𝓕 S).integrable) (v := t) hF.continuous.continuousAt
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h2
  have h3 := Measure.integral_comp_mul_left (fun v : ℝ =>
    Complex.exp ((-2 * Real.pi * v * -t : ℝ) * Complex.I) • 𝓕 F v) (-(2 * Real.pi)⁻¹)
  rw [h2, abs_of_nonpos (by simp [Real.pi_pos.le]), inv_neg, neg_neg, inv_inv,
    Complex.real_smul] at h3
  push_cast at h3 ⊢
  rw [← h3]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only
  rw [fhat_eq, smul_eq_mul, mul_comm]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

/-- `(F')^(ξ) = -iξ F̂(ξ)`. -/
lemma fhat_deriv (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (ξ : ℝ) :
    fhat (deriv F) ξ = -(ξ * Complex.I) * fhat F ξ := by
  have h1 : Integrable F := hF.continuous.integrable_of_hasCompactSupport hc
  have h2 : Integrable (deriv F) :=
    (hF.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc.deriv
  rw [fhat_eq, fhat_eq, Real.fourier_deriv h1 (hF.differentiable (by simp)) h2]
  simp only [smul_eq_mul]
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

end fourier

/-! ### The inversion formula -/

/-- `F(t) = (𝒜f)(cosh t)`. -/
noncomputable def abelF (f : ℝ → ℂ) (t : ℝ) : ℂ := abelTr f (Real.cosh t)

lemma contDiff_abelF (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ContDiff ℝ ∞ (abelF f) :=
  (contDiff_abelTr hf hc).comp Real.contDiff_cosh

lemma deriv_abelF (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (t : ℝ) :
    deriv (abelF f) t = abelTr (deriv f) (Real.cosh t) * Real.sinh t := by
  have h := (hasDerivAt_abelTr (hf.of_le (by simp)) hc (Real.cosh t)).scomp t
    (Real.hasDerivAt_cosh t)
  rw [show abelF f = abelTr f ∘ Real.cosh from rfl, h.deriv, Complex.real_smul, mul_comm]

lemma abelF_neg (f : ℝ → ℂ) (t : ℝ) : abelF f (-t) = abelF f t := by
  rw [abelF, Real.cosh_neg, abelF]

lemma selberg_eq_fhat (hf : Continuous f) (hc : HasCompactSupport f) :
    selberg f = fhat (abelF f) := funext fun ξ => selberg_eq hf hc ξ

/-- The transform is an even function. -/
lemma selberg_neg (hf : Continuous f) (hc : HasCompactSupport f) (ξ : ℝ) :
    selberg f (-ξ) = selberg f ξ := by
  rw [selberg_eq_fhat hf hc, fhat, fhat, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [abelF_neg]; push_cast; congr 2; ring

/-- `ξ^n (𝒮f)(ξ)` is integrable. -/
lemma integrable_pow_selberg (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    Integrable fun ξ : ℝ => (ξ : ℂ) ^ n * selberg f ξ := by
  rw [selberg_eq_fhat hf.continuous hc]
  exact integrable_pow_fhat (contDiff_abelF hf hc) (hasCompactSupport_abelTr_cosh hc) n

/-- `F'(t) = -(1/2π) ∫ ξ (𝒮f)(ξ) sin(ξt) dξ`. -/
lemma deriv_abelF_eq (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (t : ℝ) :
    (2 * Real.pi : ℂ) * deriv (abelF f) t =
      -∫ ξ : ℝ, ξ * selberg f ξ * (Real.sin (ξ * t) : ℂ) := by
  have h1 := contDiff_abelF hf hc
  have h2 : HasCompactSupport (abelF f) := hasCompactSupport_abelTr_cosh hc
  have h3 := fhat_inversion (contDiff_infty_iff_deriv.1 h1).2 h2.deriv t
  simp_rw [fhat_deriv h1 h2, ← selberg_eq_fhat hf.continuous hc] at h3
  have hi : ∀ s : ℝ, Integrable fun ξ : ℝ =>
      -(ξ * Complex.I) * selberg f ξ * Complex.exp (-(ξ * s * Complex.I)) := fun s => by
    refine ((integrable_pow_selberg hf hc 1).norm).mono' ?_ (.of_forall fun ξ => ?_)
    · refine AEStronglyMeasurable.mul ?_ (by fun_prop)
      refine ((integrable_pow_selberg hf hc 1).aestronglyMeasurable.const_mul (-Complex.I)).congr
        (.of_forall fun ξ => ?_)
      simp only; ring
    · have : ‖Complex.exp (-(ξ * s * Complex.I))‖ = 1 := by
        rw [show -(ξ * s * Complex.I : ℂ) = ((-(ξ * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, this, mul_one, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, mul_one,
        pow_one]
  have h4 : ∫ ξ : ℝ, -(ξ * Complex.I) * selberg f ξ * Complex.exp (-(ξ * t * Complex.I)) =
      ∫ ξ : ℝ, (ξ * Complex.I) * selberg f ξ * Complex.exp (ξ * t * Complex.I) := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only
    rw [selberg_neg hf.continuous hc]; push_cast; congr 1
    · ring
    · congr 1; ring
  have h5 : Integrable fun ξ : ℝ =>
      (ξ * Complex.I) * selberg f ξ * Complex.exp (ξ * t * Complex.I) := by
    refine (hi (-t)).neg.congr (.of_forall fun ξ => ?_)
    simp only [Pi.neg_apply]
    rw [show -(ξ * ((-t : ℝ) : ℂ) * Complex.I) = ξ * t * Complex.I by push_cast; ring]
    ring
  have h6 : ∫ ξ : ℝ, ξ * selberg f ξ * (Real.sin (ξ * t) : ℂ) = -((1 / 2 : ℂ) *
      ((∫ ξ : ℝ, -(ξ * Complex.I) * selberg f ξ * Complex.exp (-(ξ * t * Complex.I))) +
        ∫ ξ : ℝ, (ξ * Complex.I) * selberg f ξ * Complex.exp (ξ * t * Complex.I))) := by
    rw [← integral_add (hi t) h5, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only
    rw [Complex.ofReal_sin, Complex.sin]
    push_cast
    rw [neg_mul]; ring
  rw [h3, h6, ← h4]; ring

/-- `f(1) = -(1/4π) ∫ F'(t)/sinh(t/2) dt`. -/
lemma abel_inversion_one (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    -(4 * Real.pi : ℂ) * f 1 = ∫ t : ℝ, deriv (abelF f) t / (Real.sinh (t / 2) : ℂ) := by
  have h1 := abel_inversion (hf.of_le (by simp)) hc 1
  rw [integral_two_sinh] at h1
  have h2 : ∫ t : ℝ, deriv (abelF f) t / (Real.sinh (t / 2) : ℂ) = 2 * ∫ t : ℝ,
      (Real.cosh (t / 2) : ℂ) *
        abelTr (deriv f) (1 + (2 * Real.sinh (t / 2)) ^ 2 / 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
    have h3 : (Real.sinh (t / 2) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.2 fun h => ht ?_
      have := Real.sinh_eq_zero.1 h
      exact mem_singleton_iff.2 (by linarith)
    have h4 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
      rw [← Real.sinh_two_mul]; congr 1; ring
    rw [deriv_abelF hf hc, one_add_two_sinh, h4]
    push_cast
    push_cast at h3
    field_simp
  rw [h2, h1]; ring

/-- **The inversion formula with the density `ξ tanh(πξ)`** (Section 1.2). For a smooth function `f`
with compact support, the value at `i` of the function `z ↦ f(cosh d(z, i))` on the hyperbolic plane
is `(1/4π) ∫ (𝒮f)(ξ) ξ tanh(πξ) dξ`, where `(𝒮f)(ξ) = ∫ f(cosh d(z, i)) y^{1/2+iξ} dx dy/y²`. -/
theorem radial_inversion (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    f 1 = (1 / (4 * Real.pi) : ℝ) *
      ∫ ξ : ℝ, selberg f ξ * ((ξ * Real.tanh (Real.pi * ξ) : ℝ) : ℂ) := by
  set g : ℝ × ℝ → ℂ := fun p =>
    p.1 * selberg f p.1 * ((Real.sin (p.1 * p.2) / Real.sinh (p.2 / 2) : ℝ) : ℂ) with hg
  have h1 := abel_inversion_one hf hc
  have h2 : (2 * Real.pi : ℂ) * ∫ t : ℝ, deriv (abelF f) t / (Real.sinh (t / 2) : ℂ) =
      -∫ t : ℝ, ∫ ξ : ℝ, g (ξ, t) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [hg]
    rw [← mul_div_assoc, deriv_abelF_eq hf hc, neg_div, ← integral_div]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only
    push_cast; ring
  have hi : Integrable g ((volume : Measure ℝ).prod volume) := by
    have h3 := ((integrable_pow_selberg hf hc 2).norm).mul_prod integrable_div_sinh.norm
    refine h3.mono' ?_ (.of_forall fun p => ?_)
    · have h4 := (integrable_pow_selberg hf hc 1).aestronglyMeasurable
      simp only [pow_one] at h4
      refine h4.comp_fst.mul ?_
      exact (by fun_prop : Measurable fun p : ℝ × ℝ =>
        ((Real.sin (p.1 * p.2) / Real.sinh (p.2 / 2) : ℝ) : ℂ)).aestronglyMeasurable
    · simp only [hg]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_div, norm_mul, norm_pow,
        Complex.norm_real, norm_div]
      have h5 : ‖Real.sin (p.1 * p.2)‖ ≤ ‖p.1‖ * ‖p.2‖ := by
        rw [← norm_mul]; exact Real.abs_sin_le_abs
      calc ‖p.1‖ * ‖selberg f p.1‖ * (‖Real.sin (p.1 * p.2)‖ / ‖Real.sinh (p.2 / 2)‖)
          ≤ ‖p.1‖ * ‖selberg f p.1‖ * (‖p.1‖ * ‖p.2‖ / ‖Real.sinh (p.2 / 2)‖) := by gcongr
        _ = _ := by ring
  rw [← integral_integral_swap (f := fun ξ t => g (ξ, t)) hi] at h2
  have h3 : ∫ ξ : ℝ, ∫ t : ℝ, g (ξ, t) = (2 * Real.pi : ℂ) *
      ∫ ξ : ℝ, selberg f ξ * ((ξ * Real.tanh (Real.pi * ξ) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [hg]
    rw [integral_const_mul, integral_complex_ofReal, integral_sin_div_sinh_line]
    push_cast; ring
  set J : ℂ := ∫ ξ : ℝ, selberg f ξ * ((ξ * Real.tanh (Real.pi * ξ) : ℝ) : ℂ) with hJ
  rw [h3, ← h1] at h2
  have h4 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  have h5 : (2 * Real.pi : ℂ) * (4 * Real.pi * f 1 - J) = 0 := by linear_combination -h2
  have h6 := (mul_eq_zero.1 h5).resolve_left (by simp [h4])
  linear_combination h6

/-- The inversion formula with the `c`-function: `f(1) = (1/4π²) ∫ (𝒮f)(ξ) |c(ξ)|^{-2} dξ`. -/
theorem radial_inversion_cFun (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    f 1 = (1 / (4 * Real.pi ^ 2) : ℝ) *
      ∫ ξ : ℝ, selberg f ξ * (((‖cFun ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [radial_inversion hf hc]
  have h1 : ∫ ξ : ℝ, selberg f ξ * (((‖cFun ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) = (Real.pi : ℂ) *
      ∫ ξ : ℝ, selberg f ξ * ((ξ * Real.tanh (Real.pi * ξ) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with ξ hξ
    rw [plancherel_density hξ]; push_cast; ring
  rw [h1, ← mul_assoc]
  congr 1
  have h4 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast; field_simp

end MeasureDeformation
