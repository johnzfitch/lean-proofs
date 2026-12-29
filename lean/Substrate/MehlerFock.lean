/-
"The Substrate", Section 3.4: "The continuous spectrum of `Δ_k` on `L²(ℍ)` is parameterized by a
real variable `ξ`, with Plancherel density `|c(½+iξ, k)|^{-2}`." Here this is proved for `k = 0` and
the functions that depend only on the distance from `i`, with the density (10) of the paper at
`k = 0`, that is `π⁻¹ ξ tanh(πξ)` (`planch_zero`).

The formulas themselves are in the library `MeasureDeformation`. There `selberg f` is the transform
`(𝒮f)(ξ) = ∫ f(cosh d(z, i)) y^{1/2+iξ} dx dy/y²`.
-/
import MeasureDeformation.RadialOnto
import Substrate.Plancherel

namespace Substrate

open MeasureTheory Set MeasureDeformation
open scoped ContDiff UpperHalfPlane

variable {f : ℝ → ℂ}

/-- **The inversion formula with the density (10) at `k = 0`**:
`f(1) = ¼ ∫ (𝒮f)(ξ) |c(½+iξ, 0)|^{-2} dξ`. The number `f(1)` is the value at `i` of the function
`z ↦ f(cosh d(z, i))`. -/
theorem radial_inversion_planch (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    f 1 = (1 / 4 : ℝ) * ∫ ξ : ℝ, selberg f ξ *
      ((1 / ‖cFun (1 / 2 + ξ * Complex.I) 0‖ ^ 2 : ℝ) : ℂ) := by
  rw [radial_inversion hf hc]
  have h1 : ∫ ξ : ℝ, selberg f ξ * ((1 / ‖cFun (1 / 2 + ξ * Complex.I) 0‖ ^ 2 : ℝ) : ℂ) =
      ((1 / Real.pi : ℝ) : ℂ) *
        ∫ ξ : ℝ, selberg f ξ * ((ξ * Real.tanh (Real.pi * ξ) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with ξ hξ
    rw [planch_zero.1 ξ hξ]; push_cast; ring
  rw [h1, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have := Real.pi_ne_zero
  field_simp

/-- **The Plancherel formula with the density (10) at `k = 0`**: for a smooth function `f` with
compact support, `∫ |f(cosh d(z, i))|² dx dy/y² = ¼ ∫ |(𝒮f)(ξ)|² |c(½+iξ, 0)|^{-2} dξ`. -/
theorem radial_plancherel_planch (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ z : ℍ, ‖f (Real.cosh (dist z UpperHalfPlane.I))‖ ^ 2 =
      1 / 4 * ∫ ξ : ℝ, ‖selberg f ξ‖ ^ 2 * (1 / ‖cFun (1 / 2 + ξ * Complex.I) 0‖ ^ 2) := by
  rw [radial_plancherel hf hc]
  have h1 : ∫ ξ : ℝ, ‖selberg f ξ‖ ^ 2 * (1 / ‖cFun (1 / 2 + ξ * Complex.I) 0‖ ^ 2) =
      1 / Real.pi * ∫ ξ : ℝ, ‖selberg f ξ‖ ^ 2 * (ξ * Real.tanh (Real.pi * ξ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with ξ hξ
    rw [planch_zero.1 ξ hξ]; ring
  rw [h1, ← mul_assoc]
  congr 1
  have := Real.pi_ne_zero
  field_simp

/-- The Plancherel measure of `MeasureDeformation.radialPlancherel`, the unitary extension of the
transform to `L²`, is `½ |c(½+iξ, 0)|^{-2} dξ` on `(0, ∞)`. -/
theorem planchMeasure_eq_planch :
    planchMeasure = (volume.restrict (Ioi 0)).withDensity fun ξ : ℝ =>
      ENNReal.ofReal (1 / 2 * (1 / ‖cFun (1 / 2 + ξ * Complex.I) 0‖ ^ 2)) := by
  rw [planchMeasure]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  have := Real.pi_ne_zero
  rw [planch_zero.1 ξ (ne_of_gt hξ)]
  congr 1
  field_simp

end Substrate
