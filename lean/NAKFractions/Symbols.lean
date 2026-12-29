/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity": the symbols of the paper, and
Lemma 2.1, the Beta form and the Fourier form of the symbol on the A-axis.

The results on the A-axis are proved for `|Γ(λ + iξ)|²/Γ(2λ)` with any `λ > 0` (`symb`). The paper's
symbol is the case `λ = 3/4`. `integral_symb_mul_exp` is the inverse of the Fourier form, which the
proof of Theorem 2.3 uses.
-/
import NAKFractions.Integrals
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace NAKFractions

open Filter Topology MeasureTheory Set Complex
open scoped Real FourierTransform

/-! ### The paper's objects -/

/-- `|Γ(λ + iξ)|² / Γ(2λ)`. -/
noncomputable def symb (lam ξ : ℝ) : ℝ := ‖Gamma (lam + I * ξ)‖ ^ 2 / Real.Gamma (2 * lam)

/-- The A-axis symbol `T̃_{3/2}(ξ) = |Γ(3/4 + iξ)|² / Γ(3/2)`, equation (A). -/
noncomputable def symbolT (ξ : ℝ) : ℝ := ‖Gamma (3 / 4 + I * ξ)‖ ^ 2 / Real.Gamma (3 / 2)

/-- The Harish-Chandra c-function
`c(s, k) = π 2^{2-2s} Γ(2s - 1) / (Γ(s + k/2) Γ(s - k/2))`, equation (K). -/
noncomputable def cFun (s k : ℂ) : ℂ :=
  π * 2 ^ (2 - 2 * s) * Gamma (2 * s - 1) / (Gamma (s + k / 2) * Gamma (s - k / 2))

/-- The raw K-side scalar `Γ(3/4 + iξ) Γ(1/4 + iξ) / Γ(1 + 2iξ)`, for complex `ξ`. -/
noncomputable def craw (ξ : ℂ) : ℂ :=
  Gamma (3 / 4 + I * ξ) * Gamma (1 / 4 + I * ξ) / Gamma (1 + 2 * I * ξ)

lemma symbolT_eq (ξ : ℝ) : symbolT ξ = symb (3 / 4) ξ := by
  rw [symbolT, symb]; norm_num

/-! ### The Beta function as an integral over the line -/

lemma half_add_tanh (φ : ℝ) :
    (1 + Real.tanh φ) / 2 = Real.exp (φ - Real.log 2 - Real.log (Real.cosh φ)) := by
  have hc := Real.cosh_pos φ
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log two_pos, Real.exp_log hc,
    Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
  field_simp

lemma half_sub_tanh (φ : ℝ) :
    1 - (1 + Real.tanh φ) / 2 = Real.exp (-φ - Real.log 2 - Real.log (Real.cosh φ)) := by
  have := half_add_tanh (-φ)
  rw [Real.tanh_neg, Real.cosh_neg] at this
  rw [← this]; ring

lemma ofReal_exp_cpow (t : ℝ) (s : ℂ) : ((Real.exp t : ℝ) : ℂ) ^ s = cexp (t * s) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos t).ne'),
    ← ofReal_log (Real.exp_pos t).le, Real.log_exp]

lemma image_half_tanh : (fun φ => (1 + Real.tanh φ) / 2) '' univ = Ioo (0 : ℝ) 1 := by
  ext t
  constructor
  · rintro ⟨φ, -, rfl⟩
    exact ⟨by linarith [Real.neg_one_lt_tanh φ], by linarith [Real.tanh_lt_one φ]⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Real.artanh (2 * t - 1), mem_univ _, ?_⟩
    simp only
    rw [Real.tanh_artanh ⟨by linarith, by linarith⟩]; ring

/-- The substitution `t = (1 + tanh φ)/2` in the Beta integral:
`B(p, q) = 2^{1-p-q} ∫_ℝ (cosh φ)^{-(p+q)} e^{(p-q)φ} dφ`. -/
theorem betaIntegral_eq_integral_cosh (p q : ℂ) :
    betaIntegral p q =
      2 ^ (1 - (p + q)) * ∫ φ : ℝ, (Real.cosh φ : ℂ) ^ (-(p + q)) * cexp ((p - q) * φ) := by
  have hd : ∀ φ ∈ (univ : Set ℝ), HasDerivWithinAt (fun φ => (1 + Real.tanh φ) / 2)
      ((1 - Real.tanh φ ^ 2) / 2) univ φ := fun φ _ =>
    (((hasDerivAt_tanh φ).const_add 1).div_const 2).hasDerivWithinAt
  have hinj : InjOn (fun φ => (1 + Real.tanh φ) / 2) univ := fun a _ b _ h => by
    have : Real.tanh a = Real.tanh b := by simp only at h; linarith
    exact Real.tanh_injective this
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj
    fun t : ℝ => (t : ℂ) ^ (p - 1) * (1 - (t : ℂ)) ^ (q - 1)
  rw [image_half_tanh] at h
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h,
    setIntegral_univ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  simp only
  have hc := Real.cosh_pos φ
  have h1 : |(1 - Real.tanh φ ^ 2) / 2| = Real.exp (-Real.log 2 - 2 * Real.log (Real.cosh φ)) := by
    rw [one_sub_tanh_sq, abs_of_pos (by positivity), Real.exp_sub, Real.exp_neg,
      Real.exp_log two_pos, two_mul, Real.exp_add, Real.exp_log hc]
    field_simp
  have h2 : (1 : ℂ) - (((1 + Real.tanh φ) / 2 : ℝ) : ℂ) =
      ((Real.exp (-φ - Real.log 2 - Real.log (Real.cosh φ)) : ℝ) : ℂ) := by
    rw [← half_sub_tanh]; push_cast; ring
  have h3 : (Real.cosh φ : ℂ) = ((Real.exp (Real.log (Real.cosh φ)) : ℝ) : ℂ) := by
    rw [Real.exp_log hc]
  have h4 : (2 : ℂ) = ((Real.exp (Real.log 2) : ℝ) : ℂ) := by rw [Real.exp_log two_pos]; simp
  rw [h1, h2, half_add_tanh, h3, ofReal_exp_cpow, ofReal_exp_cpow, ofReal_exp_cpow, h4,
    ofReal_exp_cpow, real_smul, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

/-! ### Lemma 2.1 -/

lemma conj_Gamma_line (lam ξ : ℝ) :
    (starRingEnd ℂ) (Gamma (lam + I * ξ)) = Gamma (lam - I * ξ) := by
  rw [← Gamma_conj]
  congr 1
  simp [sub_eq_add_neg]

/-- `|Γ(λ + iξ)|²/Γ(2λ) = B(λ + iξ, λ - iξ)`. -/
theorem symb_eq_beta {lam : ℝ} (h : 0 < lam) (ξ : ℝ) :
    (symb lam ξ : ℂ) = betaIntegral (lam + I * ξ) (lam - I * ξ) := by
  rw [betaIntegral_eq_Gamma_mul_div _ _ (by simp [h]) (by simp [h]), ← conj_Gamma_line, mul_conj,
    normSq_eq_norm_sq, symb, ofReal_div, ← Gamma_ofReal]
  congr 2
  push_cast; ring

/-- `|Γ(λ + iξ)|²/Γ(2λ) = 2^{1-2λ} ∫_ℝ (sech φ)^{2λ} e^{2iξφ} dφ`. -/
theorem symb_eq_integral {lam : ℝ} (h : 0 < lam) (ξ : ℝ) :
    (symb lam ξ : ℂ) =
      2 ^ (1 - 2 * lam : ℂ) *
        ∫ φ : ℝ, (Real.cosh φ : ℂ) ^ (-(2 * lam : ℂ)) * cexp (2 * I * ξ * φ) := by
  rw [symb_eq_beta h, betaIntegral_eq_integral_cosh]
  have h1 : (lam + I * ξ + (lam - I * ξ) : ℂ) = 2 * lam := by ring
  have h2 : (lam + I * ξ - (lam - I * ξ) : ℂ) = 2 * I * ξ := by ring
  rw [h1, h2]

/-- **Lemma 2.1**, equation (3), the Beta form: `T̃_{3/2}(ξ) = B(3/4 + iξ, 3/4 - iξ)`. -/
theorem symbolT_eq_beta (ξ : ℝ) :
    (symbolT ξ : ℂ) = betaIntegral (3 / 4 + I * ξ) (3 / 4 - I * ξ) := by
  rw [symbolT_eq, symb_eq_beta (by norm_num)]; norm_num

/-- **Lemma 2.1**, equation (4), the Fourier form:
`T̃_{3/2}(ξ) = (1/√2) ∫_ℝ (sech φ)^{3/2} e^{2iξφ} dφ`. -/
theorem symbolT_eq_integral (ξ : ℝ) :
    (symbolT ξ : ℂ) =
      1 / √2 * ∫ φ : ℝ, (((1 / Real.cosh φ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * cexp (2 * I * ξ * φ) := by
  rw [symbolT_eq, symb_eq_integral (by norm_num)]
  congr 1
  · rw [Real.sqrt_eq_rpow, one_div, ← ofReal_inv, ← Real.rpow_neg two_pos.le,
      ofReal_cpow two_pos.le]
    push_cast; norm_num
  · refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    have hc := Real.cosh_pos φ
    simp only
    rw [one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, ofReal_cpow hc.le]
    push_cast; norm_num

/-! ### Integrability -/

/-- `|Γ(s)| ≤ Γ(Re s)` for `Re s > 0`. -/
lemma norm_Gamma_le {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs, GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  simp

lemma symb_nonneg {lam : ℝ} (h : 0 < lam) (ξ : ℝ) : 0 ≤ symb lam ξ :=
  div_nonneg (sq_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le

lemma continuous_symb {lam : ℝ} (h : 0 < lam) : Continuous (symb lam) := by
  have h1 : Continuous fun ξ : ℝ => Gamma (lam + I * ξ) := by
    refine continuous_iff_continuousAt.2 fun ξ => ContinuousAt.comp (g := Gamma) ?_ (by fun_prop)
    refine (differentiableAt_Gamma _ fun m hm => ?_).continuousAt
    have := congr_arg re hm
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  exact (h1.norm.pow 2).div_const _

lemma integrable_symb {lam : ℝ} (h : 0 < lam) : Integrable (symb lam) := by
  set m := min 1 (lam ^ 2) with hm
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  have hG : 0 < Real.Gamma (2 * lam) := Real.Gamma_pos_of_pos (by linarith)
  set C := Real.Gamma (lam + 1) ^ 2 / Real.Gamma (2 * lam) / m with hC
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_symb h).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  have hne : (lam + I * ξ : ℂ) ≠ 0 := fun h0 => by
    have := congr_arg re h0
    simp at this; linarith
  have h1 := norm_Gamma_le (s := lam + I * ξ + 1) (by simp; linarith)
  rw [Gamma_add_one _ hne, norm_mul] at h1
  have h2 : ‖(lam + I * ξ : ℂ)‖ ^ 2 = lam ^ 2 + ξ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
  have h3 : m * (1 + ξ ^ 2) ≤ lam ^ 2 + ξ ^ 2 := by
    have := min_le_left 1 (lam ^ 2)
    have := min_le_right 1 (lam ^ 2)
    nlinarith [sq_nonneg ξ]
  have h4 : (lam ^ 2 + ξ ^ 2) * ‖Gamma (lam + I * ξ)‖ ^ 2 ≤ Real.Gamma (lam + 1) ^ 2 := by
    rw [← h2, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (h1.trans (le_of_eq ?_)) 2
    simp
  have h5 : m * (1 + ξ ^ 2) * ‖Gamma (lam + I * ξ)‖ ^ 2 ≤ Real.Gamma (lam + 1) ^ 2 :=
    (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans h4
  rw [Real.norm_of_nonneg (symb_nonneg h ξ), symb, hC, ← div_eq_mul_inv, div_div, div_div,
    div_le_div_iff₀ hG (by positivity)]
  calc _ = m * (1 + ξ ^ 2) * ‖Gamma (lam + I * ξ)‖ ^ 2 * Real.Gamma (2 * lam) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 hG.le

lemma integrable_cosh_rpow {l : ℝ} (hl : 0 < l) :
    Integrable fun φ : ℝ => Real.cosh φ ^ (-l) := by
  have h1 : ∀ φ : ℝ, ‖Real.cosh φ ^ (-l)‖ ≤ 2 ^ l * Real.exp (-l * |φ|) := by
    intro φ
    have hc := Real.cosh_pos φ
    have h2 : Real.exp |φ| / 2 ≤ Real.cosh φ := by
      have := Real.exp_abs_le φ
      rw [Real.cosh_eq]; linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)).trans (le_of_eq ?_)
    rw [Real.div_rpow (Real.exp_nonneg _) two_pos.le, ← Real.exp_mul, Real.rpow_neg two_pos.le,
      div_inv_eq_mul, mul_comm, mul_comm |φ|]
  have h3 : Continuous fun φ : ℝ => Real.cosh φ ^ (-l) :=
    Real.continuous_cosh.rpow_const fun φ => Or.inl (Real.cosh_pos φ).ne'
  have h4 : Integrable fun φ : ℝ => Real.exp (-l * |φ|) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_exp_mul_Iic hl 0).congr_fun (fun φ hφ => ?_) measurableSet_Iic
      simp only
      rw [abs_of_nonpos hφ]; ring_nf
    · refine (integrableOn_exp_mul_Ioi (a := -l) (by linarith) 0).congr_fun (fun φ hφ => ?_)
        measurableSet_Ioi
      simp only
      rw [abs_of_pos hφ]
  exact (h4.const_mul _).mono' h3.aestronglyMeasurable (Eventually.of_forall h1)

lemma continuous_cosh_cpow (l : ℂ) : Continuous fun φ : ℝ => (Real.cosh φ : ℂ) ^ (-l) :=
  continuous_iff_continuousAt.2 fun φ =>
    (continuousAt_ofReal_cpow_const _ (-l) (Or.inr (Real.cosh_pos φ).ne')).comp
      Real.continuous_cosh.continuousAt

lemma integrable_cosh_cpow {l : ℂ} (hl : 0 < l.re) :
    Integrable fun φ : ℝ => (Real.cosh φ : ℂ) ^ (-l) := by
  refine (integrable_cosh_rpow hl).mono' (continuous_cosh_cpow l).aestronglyMeasurable
    (Eventually.of_forall fun φ => le_of_eq ?_)
  rw [norm_cpow_eq_rpow_re_of_pos (Real.cosh_pos φ), neg_re]

/-! ### The inverse of the Fourier form -/

/-- `∫_ℝ |Γ(λ + iξ)|²/Γ(2λ) · e^{2iξφ} dξ = π 2^{1-2λ} (sech φ)^{2λ}`. -/
theorem integral_symb_mul_exp {lam : ℝ} (h : 0 < lam) (φ : ℝ) :
    ∫ ξ : ℝ, (symb lam ξ : ℂ) * cexp (2 * I * ξ * φ) =
      π * 2 ^ (1 - 2 * lam : ℂ) * (Real.cosh φ : ℂ) ^ (-(2 * lam : ℂ)) := by
  have hπ := Real.pi_pos
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have h2 : (2 : ℂ) ^ (1 - 2 * lam : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff]
  set f : ℝ → ℂ := fun v => (Real.cosh (π * v) : ℂ) ^ (-(2 * lam : ℂ)) with hf
  have hl : 0 < (2 * lam : ℂ).re := by simp [h]
  have hfc : Continuous f := (continuous_cosh_cpow (2 * lam)).comp (continuous_const_mul π)
  have hfi : Integrable f := (integrable_cosh_cpow hl).comp_mul_left' hπ.ne'
  have hF : 𝓕 f = fun w : ℝ => (π * 2 ^ (1 - 2 * lam : ℂ) : ℂ)⁻¹ * (symb lam (-w) : ℂ) := by
    ext w
    have h3 := Measure.integral_comp_mul_left
      (fun φ : ℝ => cexp (2 * I * ((-w : ℝ) : ℂ) * φ) * (Real.cosh φ : ℂ) ^ (-(2 * lam : ℂ))) π
    rw [Real.fourier_real_eq_integral_exp_smul, symb_eq_integral h]
    have h4 : ∀ v : ℝ, cexp (((-2 * π * v * w : ℝ) : ℂ) * I) • f v =
        cexp (2 * I * ((-w : ℝ) : ℂ) * ((π * v : ℝ) : ℂ)) *
          (Real.cosh (π * v) : ℂ) ^ (-(2 * lam : ℂ)) := by
      intro v
      rw [smul_eq_mul, hf]
      congr 2
      push_cast; ring
    simp_rw [h4]
    rw [h3, abs_of_pos (inv_pos.2 hπ), real_smul]
    simp_rw [mul_comm (cexp _)]
    push_cast
    field_simp
  have hsym : ∀ ξ, symb lam (-ξ) = symb lam ξ := fun ξ => by
    rw [symb, symb]
    congr 2
    rw [← norm_conj, conj_Gamma_line]
    push_cast; congr 2; ring
  have hFi : Integrable (𝓕 f) := by
    rw [hF]
    simp_rw [hsym]
    exact (integrable_symb h).ofReal.const_mul _
  have key := congr_fun (hfc.fourierInv_fourier_eq hfi hFi) (φ / π)
  rw [Real.fourierInv_eq', hF] at key
  have h5 : ∀ w : ℝ, cexp (((2 * π * inner ℝ w (φ / π) : ℝ) : ℂ) * I) •
      ((π * 2 ^ (1 - 2 * lam : ℂ) : ℂ)⁻¹ * (symb lam (-w) : ℂ)) =
      (π * 2 ^ (1 - 2 * lam : ℂ) : ℂ)⁻¹ * ((symb lam w : ℂ) * cexp (2 * I * w * φ)) := by
    intro w
    rw [hsym, smul_eq_mul]
    have : ((2 * π * inner ℝ w (φ / π) : ℝ) : ℂ) * I = 2 * I * w * φ := by
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast; field_simp
    rw [this]; ring
  simp_rw [h5] at key
  rw [integral_const_mul, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hπ' h2)] at key
  rw [key, hf]
  simp only
  rw [mul_div_cancel₀ _ hπ.ne']

end NAKFractions
