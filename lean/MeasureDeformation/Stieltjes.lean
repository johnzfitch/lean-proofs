/-
A finite measure `μ` on the real line is determined by the function `z ↦ ∫ dμ(x)/(x - z)` on the
upper half-plane (uniqueness of the Stieltjes transform). It is used for Remark 1.5 of "Spectral
Foundations of the Bridge Theorem", where the spectral measure of a vector is the measure with a
given transform.

Proof: `π⁻¹ Im 1/(x - t - iε)` is the density of the Cauchy distribution with scale `ε`. So the
transform determines the convolution of `μ` with this distribution, and with it the product of the
two characteristic functions. The characteristic function of the Cauchy distribution at `s` is not
zero for small `ε`, because it depends on `εs` only and is 1 at 0.
-/
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

namespace MeasureDeformation

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-- The characteristic function of the Cauchy distribution with scale `ε` at `s` depends only on
`εs`. -/
lemma charFun_cauchy {ε : ℝ≥0} (hε : ε ≠ 0) (s : ℝ) :
    charFun (cauchyMeasure 0 ε) s = charFun (cauchyMeasure 0 1) (ε * s) := by
  have h0 : (0 : ℝ) < ε := by positivity
  have h : ∀ {δ : ℝ≥0}, δ ≠ 0 → ∀ s : ℝ, charFun (cauchyMeasure 0 δ) s =
      ∫ x : ℝ, cauchyPDFReal 0 δ x • Complex.exp (s * x * Complex.I) := fun {δ} hδ s => by
    rw [charFun_apply_real, cauchyMeasure_of_scale_ne_zero _ hδ,
      integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF _ _)
        (.of_forall fun x => by rw [cauchyPDF_def]; exact ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [cauchyPDF_def]
    rw [ENNReal.toReal_ofReal (cauchyPDF_pos 0 hδ x).le]
  rw [h hε, h one_ne_zero]
  have h1 := Measure.integral_comp_mul_left
    (fun x : ℝ => cauchyPDFReal 0 ε x • Complex.exp (s * x * Complex.I)) (ε : ℝ)
  rw [abs_of_pos (inv_pos.2 h0), eq_inv_smul_iff₀ h0.ne', ← integral_smul] at h1
  rw [← h1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [smul_smul, cauchyPDFReal_def, cauchyPDFReal_def]
  congr 1
  · push_cast
    field_simp
    ring
  · push_cast; ring_nf

lemma integrable_resolvent_im {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun x : ℝ => ((x : ℂ) - z)⁻¹) μ := by
  refine Integrable.mono' (integrable_const |z.im|⁻¹)
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => ?_)
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.2 hz) ?_
  have := Complex.abs_im_le_norm ((x : ℂ) - z)
  simpa using this

/-- The density of the convolution of `μ` with the Cauchy distribution. -/
lemma conv_cauchy {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ≥0} (hε : ε ≠ 0) :
    μ ∗ cauchyMeasure 0 ε = volume.withDensity fun t : ℝ =>
      ENNReal.ofReal (Real.pi⁻¹ * (∫ x : ℝ, ((x : ℂ) - (t + ε * Complex.I))⁻¹ ∂μ).im) := by
  have h0 : (0 : ℝ) < ε := by positivity
  have h1 : ∀ t : ℝ, ENNReal.ofReal
      (Real.pi⁻¹ * (∫ x : ℝ, ((x : ℂ) - (t + ε * Complex.I))⁻¹ ∂μ).im) =
        ∫⁻ x, cauchyPDF 0 ε (t - x) ∂μ := fun t => by
    have hz : ((t : ℂ) + ε * Complex.I).im ≠ 0 := by simpa using h0.ne'
    have hi := integrable_resolvent_im (μ := μ) hz
    have h2 : (∫ x : ℝ, ((x : ℂ) - (t + ε * Complex.I))⁻¹ ∂μ).im =
        ∫ x : ℝ, (((x : ℂ) - (t + ε * Complex.I))⁻¹).im ∂μ :=
      (integral_im (𝕜 := ℂ) hi).symm
    have h3 : ∀ x : ℝ, Real.pi⁻¹ * (((x : ℂ) - (t + ε * Complex.I))⁻¹).im =
        cauchyPDFReal 0 ε (t - x) := fun x => by
      rw [Complex.inv_im, cauchyPDFReal_def, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      simp only [mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_sub, neg_neg]
      rw [show (x - t) * (x - t) + -(ε : ℝ) * -ε = (t - x) ^ 2 + (ε : ℝ) ^ 2 by ring]
      ring
    rw [h2, ← integral_const_mul, integral_congr_ae (.of_forall h3),
      ofReal_integral_eq_lintegral_ofReal]
    · rfl
    · exact ((hi.im).const_mul Real.pi⁻¹).congr (.of_forall h3)
    · exact .of_forall fun x => (cauchyPDF_pos 0 hε _).le
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable fun p : ℝ × ℝ => cauchyPDF 0 ε (p.2 - p.1) :=
    (measurable_cauchyPDF 0 ε).comp (by fun_prop)
  rw [Measure.lintegral_conv hf, cauchyMeasure_of_scale_ne_zero _ hε]
  simp_rw [h1]
  rw [lintegral_withDensity_eq_lintegral_mul _ hm.lintegral_prod_left' hf]
  have h2 : ∀ x, ∫⁻ y, f (x + y) ∂(volume.withDensity (cauchyPDF 0 ε)) =
      ∫⁻ t, cauchyPDF 0 ε (t - x) * f t := fun x => by
    have hx : Measurable fun y => f (x + y) := hf.comp (measurable_const_add x)
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_cauchyPDF 0 ε) hx,
      ← lintegral_add_right_eq_self (fun t => cauchyPDF 0 ε (t - x) * f t) x]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [add_sub_cancel_right, add_comm x y]
  simp_rw [h2]
  rw [lintegral_lintegral_swap (hm.mul (hf.comp measurable_snd)).aemeasurable]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply]
  have hx : Measurable fun x => cauchyPDF 0 ε (t - x) :=
    (measurable_cauchyPDF 0 ε).comp (measurable_const_sub t)
  rw [lintegral_mul_const _ hx]

/-- **Uniqueness of the Stieltjes transform**: two finite measures on the line with the same
`∫ dμ(x)/(x - z)` for all `z` in the upper half-plane are equal. -/
theorem stieltjes_unique {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂ν) :
    μ = ν := by
  refine Measure.ext_of_charFun (funext fun s => ?_)
  have h1 : ∀ ε : ℝ≥0, ε ≠ 0 → charFun μ s * charFun (cauchyMeasure 0 1) (ε * s) =
      charFun ν s * charFun (cauchyMeasure 0 1) (ε * s) := fun ε hε => by
    have h2 : μ ∗ cauchyMeasure 0 ε = ν ∗ cauchyMeasure 0 ε := by
      rw [conv_cauchy hε, conv_cauchy hε]
      congr 1
      funext t
      rw [h]
      simpa using pos_iff_ne_zero.2 hε
    rw [← charFun_cauchy hε, ← charFun_conv, ← charFun_conv, h2]
  have h3 : Tendsto (fun ε : ℝ≥0 => charFun (cauchyMeasure 0 1) ((ε : ℝ) * s)) (𝓝[≠] 0)
      (𝓝 1) := by
    have hc : Continuous (charFun (cauchyMeasure 0 1)) := continuous_charFun
    have h4 : Continuous fun ε : ℝ≥0 => charFun (cauchyMeasure 0 1) ((ε : ℝ) * s) := by fun_prop
    have h5 := h4.tendsto 0
    simp only [NNReal.coe_zero, zero_mul, charFun_zero, probReal_univ, Complex.ofReal_one] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h4, h5⟩ := ((h3.eventually_ne one_ne_zero).and self_mem_nhdsWithin).exists
  exact mul_right_cancel₀ h4 (h1 ε h5)

end MeasureDeformation
