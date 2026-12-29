/-
"Three Models, One Forcing", Section 4: for fixed `κ` and `t > 0` Whittaker's function `W_{κ,μ}(t)`
is an entire function of `μ`. This gives the analytic continuation of the Jacquet integral in `s`
from `Re s > 1/2` to the unitary axis `s = 1/2 + iξ`, which Definition 4.1 and equation (N-U) use.

The integral for Tricomi's function is differentiated under the integral sign in `μ`, and the
integrations by parts that define the function for all parameters keep this property.
-/
import ThreeModels.Whittaker
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology

/-- `|log x| ≤ (x^ε + x^{-ε}) / ε` for `x > 0`. -/
lemma abs_log_le {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    |Real.log x| ≤ (x ^ ε + x ^ (-ε)) / ε := by
  have h1 := Real.add_one_le_exp (ε * Real.log x)
  have h2 := Real.add_one_le_exp (-(ε * Real.log x))
  have e1 : x ^ ε = Real.exp (ε * Real.log x) := by rw [Real.rpow_def_of_pos hx, mul_comm]
  have e2 : x ^ (-ε) = Real.exp (-(ε * Real.log x)) := by
    rw [Real.rpow_def_of_pos hx]; congr 1; ring
  rw [le_div_iff₀ hε, e1, e2]
  have h3 := Real.exp_pos (ε * Real.log x)
  have h4 := Real.exp_pos (-(ε * Real.log x))
  rcases abs_cases (Real.log x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith

lemma uInt_shift (p c : ℂ) (t : ℝ) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    uInt (p + z) (c + z) t s = uInt p c t s * ((s * (1 + s) : ℝ) : ℂ) ^ z := by
  have h1 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have h2 : ((1 + s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [uInt, uInt, show p + z - 1 = (p - 1) + z by ring, cpow_add _ _ h1, cpow_add _ _ h2,
    ofReal_mul, mul_cpow_ofReal_nonneg hs.le (by positivity)]
  ring

/-- The integral for `Re p > 0` is differentiable along `(p,c) + z(1,1)`. -/
lemma differentiableAt_integral_uInt {p : ℂ} (c : ℂ) {t : ℝ} (hp : 0 < p.re) (ht : 0 < t) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ s in Ioi (0 : ℝ), uInt (p + z) (c + z) t s) 0 := by
  set ε : ℝ := p.re / 4 with hε
  have hε0 : 0 < ε := by positivity
  have i1 : IntegrableOn (uInt (p + (2 * ε : ℝ)) (c + (2 * ε : ℝ)) t) (Ioi 0) :=
    integrableOn_uInt _ (by rw [add_re, ofReal_re]; positivity) ht
  have i2 : IntegrableOn (uInt (p + (-(2 * ε) : ℝ)) (c + (-(2 * ε) : ℝ)) t) (Ioi 0) :=
    integrableOn_uInt _ (by rw [add_re, ofReal_re, hε]; linarith) ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun z s => uInt (p + z) (c + z) t s)
    (F' := fun z s => uInt (p + z) (c + z) t s * (Real.log (s * (1 + s)) : ℂ))
    (bound := fun s => 2 / ε * (‖uInt (p + (2 * ε : ℝ)) (c + (2 * ε : ℝ)) t s‖ +
      ‖uInt (p + (-(2 * ε) : ℝ)) (c + (-(2 * ε) : ℝ)) t s‖))
    (Metric.ball_mem_nhds 0 hε0) (Eventually.of_forall fun z => aesm_uInt _ _ t) ?_ ?_ ?_ ?_
    ?_).2.differentiableAt
  · simp only [add_zero]; exact integrableOn_uInt c hp ht
  · refine (aesm_uInt _ _ t).mul ?_
    refine (ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi)
    have hs : 0 < s := hs
    have h1 : ContinuousAt (fun s : ℝ => Real.log (s * (1 + s))) s :=
      ContinuousAt.log (by fun_prop) (by positivity)
    exact (continuous_ofReal.continuousAt.comp h1).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
    have hs : 0 < s := hs
    set x : ℝ := s * (1 + s) with hx
    have hx0 : 0 < x := by positivity
    have hz' : |z.re| ≤ ε := (abs_re_le_norm z).trans (mem_ball_zero_iff.1 hz).le
    have hz1 := (abs_le.1 hz').1
    have hz2 := (abs_le.1 hz').2
    have hn : ∀ r : ℝ, ‖uInt (p + r) (c + r) t s‖ = ‖uInt p c t s‖ * x ^ r := by
      intro r
      rw [uInt_shift _ _ _ hs, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, ofReal_re]
    rw [hn, hn, uInt_shift _ _ _ hs, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0,
      norm_real, Real.norm_eq_abs, mul_assoc]
    have key : ∀ r : ℝ, |r| ≤ 2 * ε → x ^ r ≤ x ^ (2 * ε) + x ^ (-(2 * ε)) := by
      intro r hr
      have a1 := (abs_le.1 hr).1
      have a2 := (abs_le.1 hr).2
      rcases le_total 1 x with h | h
      · exact (Real.rpow_le_rpow_of_exponent_le h a2).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hx0.le _))
      · exact (Real.rpow_le_rpow_of_exponent_ge hx0 h a1).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg hx0.le _))
    have h1 := abs_log_le hx0 hε0
    have h2 := key (z.re + ε) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h3 := key (z.re - ε) (abs_le.2 ⟨by linarith, by linarith⟩)
    calc ‖uInt p c t s‖ * (x ^ z.re * |Real.log x|)
        ≤ ‖uInt p c t s‖ * (x ^ z.re * ((x ^ ε + x ^ (-ε)) / ε)) := by gcongr
      _ = ‖uInt p c t s‖ * ((x ^ (z.re + ε) + x ^ (z.re - ε)) / ε) := by
          rw [Real.rpow_add hx0, sub_eq_add_neg, Real.rpow_add hx0]; ring
      _ ≤ ‖uInt p c t s‖ * ((x ^ (2 * ε) + x ^ (-(2 * ε)) + (x ^ (2 * ε) + x ^ (-(2 * ε)))) /
          ε) := by gcongr
      _ = _ := by ring
  · exact (i1.norm.add i2.norm).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z _
    have hs : 0 < s := hs
    have hx0 : (0 : ℝ) < s * (1 + s) := by positivity
    have hx1 : ((s * (1 + s) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
    have h1 : HasDerivAt (fun z : ℂ => ((s * (1 + s) : ℝ) : ℂ) ^ z)
        (((s * (1 + s) : ℝ) : ℂ) ^ z * log ((s * (1 + s) : ℝ) : ℂ) * 1) z :=
      (hasDerivAt_id z).const_cpow (Or.inl hx1)
    have h2 := (h1.const_mul (uInt p c t s)).congr_deriv (g' := uInt (p + z) (c + z) t s *
      (Real.log (s * (1 + s)) : ℂ)) (by
        rw [uInt_shift _ _ _ hs, ← ofReal_log hx0.le]; ring)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact uInt_shift _ _ _ hs w

lemma differentiableAt_level : ∀ (m : ℕ) (p c : ℂ) {t : ℝ}, 0 < t → 0 < p.re + m →
    DifferentiableAt ℂ (fun z : ℂ => level m (p + z) (c + z) t) 0
  | 0, p, c, t, ht, hp => by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (Gamma (p + z))⁻¹) 0 :=
      (differentiable_one_div_Gamma (p + 0)).comp (0 : ℂ) (by fun_prop)
    exact h1.fun_mul (differentiableAt_integral_uInt c (by simpa using hp) ht)
  | m + 1, p, c, t, ht, hp => by
    have h1 := differentiableAt_level m (p + 1) c ht (by push_cast at hp; simp; linarith)
    have h2 := differentiableAt_level m (p + 1) (c - 1) ht (by push_cast at hp; simp; linarith)
    have h3 : DifferentiableAt ℂ (fun z : ℂ => t * level m (p + 1 + z) (c + z) t -
        (c + z) * level m (p + 1 + z) (c - 1 + z) t) 0 :=
      (h1.const_mul _).fun_sub (DifferentiableAt.fun_mul (by fun_prop) h2)
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [level]
    rw [show p + z + 1 = p + 1 + z by ring, show c + z - 1 = c - 1 + z by ring]

/-- `z ↦ U(p+z, p+c+2z+1, t)` is entire. -/
theorem differentiable_tricomi (p c : ℂ) {t : ℝ} (ht : 0 < t) :
    Differentiable ℂ fun z : ℂ => tricomi (p + z) (c + z) t := by
  intro z₀
  obtain ⟨m, hm⟩ := exists_nat_gt (-(p + z₀).re)
  have h1 := differentiableAt_level m (p + z₀) (c + z₀) ht (by linarith)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => level m (p + z) (c + z) t) z₀ := by
    have h3 : DifferentiableAt ℂ (fun z : ℂ => z - z₀) z₀ := by fun_prop
    have h4 := DifferentiableAt.comp z₀ (f := fun z : ℂ => z - z₀) (by simpa using h1) h3
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply]
    rw [show p + z₀ + (z - z₀) = p + z by ring, show c + z₀ + (z - z₀) = c + z by ring]
  refine h2.congr_of_eventuallyEq ?_
  have h5 : ∀ᶠ z : ℂ in 𝓝 z₀, 0 < (p + z).re + m := by
    have : ContinuousAt (fun z : ℂ => (p + z).re + m) z₀ := by fun_prop
    exact this.eventually_const_lt (by linarith)
  filter_upwards [h5] with z hz
  exact tricomi_eq_level m _ ht hz

/-- For `t > 0` the function `μ ↦ W_{κ,μ}(t)` is entire. -/
theorem differentiable_whittaker (κ : ℂ) {t : ℝ} (ht : 0 < t) :
    Differentiable ℂ fun μ : ℂ => whittaker κ μ t := by
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h1 : Differentiable ℂ fun μ : ℂ => exp (-t / 2) * (t : ℂ) ^ (μ + 1 / 2) :=
    (Differentiable.const_cpow (by fun_prop) (Or.inl h0)).const_mul _
  have h2 := h1.fun_mul (differentiable_tricomi (-κ + 1 / 2) (κ - 1 / 2) ht)
  convert h2 using 2
  rw [whittaker]
  congr 2 <;> ring

end ThreeModels
