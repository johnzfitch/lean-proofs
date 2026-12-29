/-
"Ramanujan's Completion Machine", Section 11.3 (Appell / Mordell face), preparations for
Proposition 6.2(2): the Mordell integral `h(z; τ) = ∫ e^{πiτx² - 2πzx}/cosh(πx) dx`.

For `Im τ > 0` the file proves
* `mordell_add_one`: `h(z) + h(z + 1) = (2/√(-iτ)) e^{πi(z + 1/2)²/τ}`, a Gaussian integral;
* `mordell_inv`: `h(z; τ) = (1/√(-iτ)) e^{πiz²/τ} h(z/τ; -1/τ)`, from the self-duality of
  `sech(πx)` under the Fourier transform and Fubini's theorem;
* `mordell_add_tau`: `h(z) + e^{-2πiz - πiτ} h(z + τ) = 2 e^{-πiz - πiτ/4}`, from the first two;
* `differentiable_mordell`: `h(z; τ)` is an entire function of `z`.

The integral `mordell` and the self-duality `fourier_wall` are those of the library
`TwoApparatuses`.
-/
import TwoApparatuses.Bridge
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace CompletionMachine

open Complex MeasureTheory Filter Topology Set Function TwoApparatuses FourierTransform
open scoped Real

lemma im_neg_inv_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have h : (-1 / τ).im = τ.im / normSq τ := by
    rw [neg_div, neg_im, one_div, inv_im]
    ring
  rw [h]
  exact div_pos hτ (normSq_pos.2 fun h0 => by simp [h0] at hτ)

/-- `1/√w = √(1/w)` for `w = -iτ`, `Im τ > 0`. -/
lemma inv_sqrt {τ : ℂ} (hτ : 0 < τ.im) :
    ((-I * τ)⁻¹) ^ (1 / 2 : ℂ) = ((-I * τ) ^ (1 / 2 : ℂ))⁻¹ := by
  refine inv_cpow _ _ fun h => ?_
  have h1 := (arg_eq_pi_iff.1 h).1
  have h2 : (-I * τ).re = τ.im := by simp
  linarith

lemma sqrt_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  rw [Ne, cpow_eq_zero_iff]
  simp [hτ0]

lemma neg_I_mul_neg_inv {τ : ℂ} (hτ : 0 < τ.im) : -I * (-1 / τ) = (-I * τ)⁻¹ := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  refine eq_inv_of_mul_eq_one_left ?_
  rw [show -I * (-1 / τ) * (-I * τ) = -(I ^ 2) * (τ / τ) by ring, I_sq, div_self hτ0]
  norm_num

lemma re_quadratic_neg {τ : ℂ} (hτ : 0 < τ.im) : (π * I * τ : ℂ).re < 0 := by
  have h : (π * I * τ : ℂ).re = -(π * τ.im) := by
    rw [mul_assoc, re_ofReal_mul, I_mul_re]
    ring
  rw [h]
  exact neg_neg_of_pos (mul_pos Real.pi_pos hτ)

/-- The exponent of the Gaussian integral `∫ e^{πiτx² - 2πax} dx`. -/
lemma quadratic_exponent (a : ℂ) {τ : ℂ} (hτ0 : τ ≠ 0) :
    (0 : ℂ) - (-(2 * π * a)) ^ 2 / (4 * (π * I * τ)) = π * I * a ^ 2 / τ := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hD : (4 * (π * I * τ) : ℂ) ≠ 0 := by simp [hτ0, hπ]
  rw [zero_sub, neg_eq_iff_eq_neg, div_eq_iff hD, ← neg_div, div_mul_eq_mul_div, eq_div_iff hτ0]
  linear_combination (4 * π ^ 2 * a ^ 2 * τ : ℂ) * I_sq

/-- `∫ e^{πiτx² - 2πax} dx = (1/√(-iτ)) e^{πia²/τ}`. -/
lemma integral_gaussian (a : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∫ x : ℝ, cexp (π * I * τ * x ^ 2 + -(2 * π * a) * x + 0) =
      ((-I * τ) ^ (1 / 2 : ℂ))⁻¹ * cexp (π * I * a ^ 2 / τ) := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [integral_cexp_quadratic (re_quadratic_neg hτ), quadratic_exponent a hτ0,
    show -(π * I * τ) = π * (-I * τ) by ring, div_mul_cancel_left₀ hπ, inv_sqrt hτ]

/-- `h(z) + h(z + 1) = (2/√(-iτ)) e^{πi(z + 1/2)²/τ}`. -/
theorem mordell_add_one (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    mordell z τ + mordell (z + 1) τ =
      2 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (z + 1 / 2) ^ 2 / τ) := by
  rw [mordell, mordell,
    ← integral_add (mordell_structure z hτ).2.1 (mordell_structure (z + 1) hτ).2.1]
  have h1 : ∀ x : ℝ, mordellIntegrand z τ x + mordellIntegrand (z + 1) τ x =
      2 * cexp (π * I * τ * x ^ 2 + -(2 * π * (z + 1 / 2)) * x + 0) := by
    intro x
    have hc : Complex.cosh (π * x) ≠ 0 := by
      rw [← ofReal_mul, ← ofReal_cosh]
      exact ofReal_ne_zero.2 (Real.cosh_pos _).ne'
    have e1 : cexp (π * I * τ * x ^ 2 - 2 * π * z * x) =
        cexp (π * I * τ * x ^ 2 + -(2 * π * (z + 1 / 2)) * x + 0) * cexp (π * x) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have e2 : cexp (π * I * τ * x ^ 2 - 2 * π * (z + 1) * x) =
        cexp (π * I * τ * x ^ 2 + -(2 * π * (z + 1 / 2)) * x + 0) * cexp (-(π * x)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [mordellIntegrand, mordellIntegrand, e1, e2, ← add_div, div_eq_iff hc,
      Complex.cosh]
    ring
  simp only [h1]
  rw [integral_const_mul, integral_gaussian _ hτ]
  ring

lemma integrable_wall : Integrable wall := by
  refine Integrable.of_integral_ne_zero ?_
  have h := integral_wall_mul_exp (s := 0) (by simp) (by simp)
  simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul, add_zero] at h
  rw [h, mul_one_div, Complex.sin_pi_div_two]
  norm_num

/-- `sech(πx) = ∫ e^{-2πixy} sech(πy) dy`. -/
lemma wall_eq_integral (x : ℝ) : wall x = ∫ y : ℝ, cexp (-(2 * π * I * x * y)) * wall y := by
  have h := congrFun fourier_wall x
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

/-- `h(z; τ) = (1/√(-iτ)) e^{πiz²/τ} h(z/τ; -1/τ)`. -/
theorem mordell_inv (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    mordell z τ =
      1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * mordell (z / τ) (-1 / τ) := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hgi : Integrable fun x : ℝ => cexp (π * I * τ * x ^ 2 - 2 * π * z * x) := by
    refine (integrable_cexp_quadratic' (re_quadratic_neg hτ) (-(2 * π * z)) 0).congr
      (.of_forall fun x => ?_)
    simp only
    congr 1
    ring
  set K : ℝ → ℝ → ℂ := fun x y =>
    cexp (π * I * τ * x ^ 2 - 2 * π * z * x) * (cexp (-(2 * π * I * x * y)) * wall y) with hK
  have hint : Integrable (uncurry K) (volume.prod volume) := by
    refine (hgi.mul_prod integrable_wall).norm.mono' ?_ (.of_forall fun p => ?_)
    · have hw := continuous_wall
      exact (by fun_prop : Continuous fun p : ℝ × ℝ => cexp (π * I * τ * p.1 ^ 2 -
        2 * π * z * p.1) * (cexp (-(2 * π * I * p.1 * p.2)) * wall p.2)).aestronglyMeasurable
    · have h1 : ‖cexp (-(2 * π * I * p.1 * p.2))‖ = 1 := by
        rw [show -(2 * π * I * (p.1 : ℂ) * p.2) = ((-(2 * π * p.1 * p.2) : ℝ) : ℂ) * I by
          push_cast; ring]
        exact norm_exp_ofReal_mul_I _
      simp only [uncurry, hK]
      rw [norm_mul, norm_mul, norm_mul, h1, one_mul]
  have hinner : ∀ y : ℝ, ∫ x : ℝ, K x y = ((-I * τ) ^ (1 / 2 : ℂ))⁻¹ * cexp (π * I * z ^ 2 / τ) *
      (cexp (π * I * (-1 / τ) * y ^ 2 - 2 * π * (z / τ) * y) * wall y) := by
    intro y
    have h1 : ∀ x : ℝ, K x y =
        cexp (π * I * τ * x ^ 2 + -(2 * π * (z + I * y)) * x + 0) * wall y := by
      intro x
      simp only [hK]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    have e : π * I * (z + I * y) ^ 2 / τ =
        π * I * z ^ 2 / τ + (π * I * (-1 / τ) * y ^ 2 - 2 * π * (z / τ) * y) := by
      rw [show π * I * z ^ 2 / τ + (π * I * (-1 / τ) * y ^ 2 - 2 * π * (z / τ) * y) =
        (π * I * z ^ 2 - π * I * y ^ 2 - 2 * π * z * y) / τ by ring]
      congr 1
      linear_combination (2 * π * z * y + π * I * y ^ 2 : ℂ) * I_sq
    simp only [h1]
    rw [integral_mul_const, integral_gaussian _ hτ, e, Complex.exp_add]
    ring
  calc mordell z τ
      = ∫ x : ℝ, cexp (π * I * τ * x ^ 2 - 2 * π * z * x) * wall x :=
        (mordell_structure z hτ).2.2
    _ = ∫ x : ℝ, ∫ y : ℝ, K x y := integral_congr_ae (.of_forall fun x => by
        simp only [hK]
        rw [integral_const_mul, ← wall_eq_integral])
    _ = ∫ y : ℝ, ∫ x : ℝ, K x y := integral_integral_swap hint
    _ = ∫ y : ℝ, ((-I * τ) ^ (1 / 2 : ℂ))⁻¹ * cexp (π * I * z ^ 2 / τ) *
          (cexp (π * I * (-1 / τ) * y ^ 2 - 2 * π * (z / τ) * y) * wall y) :=
        integral_congr_ae (.of_forall hinner)
    _ = 1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * mordell (z / τ) (-1 / τ) := by
        rw [integral_const_mul, (mordell_structure (z / τ) (im_neg_inv_pos hτ)).2.2]
        ring

/-- `h(z) + e^{-2πiz - πiτ} h(z + τ) = 2 e^{-πiz - πiτ/4}`. -/
theorem mordell_add_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    mordell z τ + cexp (-(2 * π * I * z) - π * I * τ) * mordell (z + τ) τ =
      2 * cexp (-(π * I * z) - π * I * τ / 4) := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hr0 := sqrt_ne_zero hτ
  have h1 := mordell_add_one (z / τ) (im_neg_inv_pos hτ)
  rw [neg_I_mul_neg_inv hτ, inv_sqrt hτ, div_inv_eq_mul] at h1
  have h2 : (-I * τ) ^ (1 / 2 : ℂ) * mordell z τ =
      cexp (π * I * z ^ 2 / τ) * mordell (z / τ) (-1 / τ) := by
    rw [mordell_inv z hτ]
    field_simp
  have h3 : (-I * τ) ^ (1 / 2 : ℂ) * mordell (z + τ) τ =
      cexp (π * I * (z + τ) ^ 2 / τ) * mordell (z / τ + 1) (-1 / τ) := by
    rw [mordell_inv (z + τ) hτ, show (z + τ) / τ = z / τ + 1 by field_simp]
    field_simp
  have e1 : cexp (-(2 * π * I * z) - π * I * τ) * cexp (π * I * (z + τ) ^ 2 / τ) =
      cexp (π * I * z ^ 2 / τ) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  have e2 : cexp (π * I * z ^ 2 / τ) * cexp (π * I * (z / τ + 1 / 2) ^ 2 / (-1 / τ)) =
      cexp (-(π * I * z) - π * I * τ / 4) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  refine mul_left_cancel₀ hr0 ?_
  linear_combination h2 + cexp (-(2 * π * I * z) - π * I * τ) * h3 +
    mordell (z / τ + 1) (-1 / τ) * e1 + cexp (π * I * z ^ 2 / τ) * h1 +
    2 * (-I * τ) ^ (1 / 2 : ℂ) * e2

lemma norm_mordellIntegrand_le (w τ : ℂ) (x : ℝ) :
    ‖mordellIntegrand w τ x‖ ≤ Real.exp (-(π * τ.im) * x ^ 2 - 2 * π * w.re * x) := by
  rw [mordellIntegrand_eq, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_wall_le x)).trans ?_
  rw [Complex.norm_exp]
  have h2 : (π * I * τ * x ^ 2 - 2 * π * w * x : ℂ) =
      ((π * x ^ 2 : ℝ) : ℂ) * (I * τ) - ((2 * π * x : ℝ) : ℂ) * w := by push_cast; ring
  rw [h2, sub_re, re_ofReal_mul, re_ofReal_mul, I_mul_re]
  apply le_of_eq
  ring_nf

/-- The Mordell integral `h(z; τ)` is an entire function of `z`. -/
theorem differentiable_mordell {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ fun z => mordell z τ := by
  intro z₀
  have hπ := Real.pi_pos
  have hb0 : 0 < π * τ.im / 2 := by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
    (F := fun z x => mordellIntegrand z τ x)
    (F' := fun z x => -(2 * π * x) * mordellIntegrand z τ x) (x₀ := z₀)
    (s := Metric.ball z₀ 1)
    (bound := fun x => 2 * π * Real.exp (2 * π * (|z₀.re| + 1) ^ 2 / τ.im) *
      ‖x * Real.exp (-(π * τ.im / 2) * x ^ 2)‖)
    (Metric.ball_mem_nhds z₀ one_pos)
    (.of_forall fun z => (mordell_structure z hτ).2.1.aestronglyMeasurable)
    (mordell_structure z₀ hτ).2.1
    ((by fun_prop : Continuous fun x : ℝ => -(2 * π * x : ℂ)).aestronglyMeasurable.mul
      (mordell_structure z₀ hτ).2.1.aestronglyMeasurable)
    (.of_forall fun x z hz => ?_) ((integrable_mul_exp_neg_mul_sq hb0).norm.const_mul _)
    (.of_forall fun x z _ => ?_)).2.differentiableAt
  · have h1 : ‖-(2 * π * x : ℂ)‖ = 2 * π * |x| := by
      rw [norm_neg, show (2 * π * x : ℂ) = ((2 * π * x : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have h3 : |z.re| ≤ |z₀.re| + 1 := by
      have h4 : |(z - z₀).re| < 1 := (abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hz)
      have h5 : z.re = z₀.re + (z - z₀).re := by simp
      rw [h5]
      exact (abs_add_le _ _).trans (by linarith)
    have h6 : -(z.re * x) ≤ (|z₀.re| + 1) * |x| := by
      have h7 := neg_le_abs (z.re * x)
      rw [abs_mul] at h7
      exact h7.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg x))
    have h8 : 0 ≤ π / (2 * τ.im) * (τ.im * |x| - 2 * (|z₀.re| + 1)) ^ 2 := by positivity
    have h9 : π / (2 * τ.im) * (τ.im * |x| - 2 * (|z₀.re| + 1)) ^ 2 =
        π * τ.im / 2 * |x| ^ 2 - 2 * π * (|z₀.re| + 1) * |x| +
          2 * π * (|z₀.re| + 1) ^ 2 / τ.im := by
      field_simp
      ring
    rw [sq_abs] at h9
    have h11 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 * π)
    have h12 : ‖mordellIntegrand z τ x‖ ≤ Real.exp (2 * π * (|z₀.re| + 1) ^ 2 / τ.im) *
        Real.exp (-(π * τ.im / 2) * x ^ 2) := by
      rw [← Real.exp_add]
      refine (norm_mordellIntegrand_le z τ x).trans (Real.exp_le_exp.2 ?_)
      linarith
    rw [norm_mul, h1, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc 2 * π * |x| * ‖mordellIntegrand z τ x‖
        ≤ 2 * π * |x| * (Real.exp (2 * π * (|z₀.re| + 1) ^ 2 / τ.im) *
          Real.exp (-(π * τ.im / 2) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left h12 (by positivity)
      _ = _ := by ring
  · have h := ((hasDerivAt_mul_const (2 * π * x : ℂ) (x := z)).const_sub
      (π * I * τ * x ^ 2)).cexp.div_const (Complex.cosh (π * x))
    convert h using 1
    · funext y
      simp only [mordellIntegrand]
      congr 2
      ring
    · simp only [mordellIntegrand]
      rw [show (π * I * τ * x ^ 2 - z * (2 * π * x) : ℂ) = π * I * τ * x ^ 2 - 2 * π * z * x by
        ring]
      ring

end CompletionMachine
