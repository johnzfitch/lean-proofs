/-
"Three Models, One Forcing": the integrals behind the three symbols.

The Laplace integral `∫_0^∞ t^{a-1} e^{-rt} dt = r^{-a} Γ(a)` for complex `r` with `Re r > 0`, and
Euler's beta integral on the half-line, `∫_0^∞ s^{p-1} (1+s)^{-(p+q)} ds = Γ(p)Γ(q)/Γ(p+q)`.
Mathlib has the first for real `r` and the second on `(0,1)`. Both sides of the Laplace integral are
holomorphic in `r` and agree for real `r`.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology

/-! ### The Laplace integral -/

lemma integrableOn_rpow_exp {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (x - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := x - 1) (b := r)
    (by linarith) one_pos hr
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

lemma norm_cpow_exp {a r : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (a - 1) * exp (-(r * t))‖ = t ^ (a.re - 1) * Real.exp (-(r.re * t)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp]
  simp

lemma continuousOn_cpow_exp (a r : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * exp (-(r * t))) (Ioi 0) := by
  refine ContinuousOn.mul (fun t ht => ?_) (by fun_prop)
  exact ((continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht)))).continuousWithinAt

lemma integrableOn_cpow_exp {a r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * exp (-(r * t))) (Ioi 0) := by
  refine (integrableOn_rpow_exp ha hr).mono'
    ((continuousOn_cpow_exp a r).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (norm_cpow_exp ht).le

lemma differentiableAt_laplace {a r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) :
    DifferentiableAt ℂ (fun r : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * exp (-(r * t))) r := by
  have hs : {z : ℂ | r.re / 2 < z.re} ∈ 𝓝 r :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (r : ℂ) (t : ℝ) => (t : ℂ) ^ (a - 1) * exp (-(r * t)))
    (F' := fun (r : ℂ) (t : ℝ) => (t : ℂ) ^ (a - 1) * (exp (-(r * t)) * -t))
    (bound := fun t => t ^ (a.re + 1 - 1) * Real.exp (-(r.re / 2 * t)))
    hs (Eventually.of_forall fun z =>
      (continuousOn_cpow_exp a z).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_cpow_exp ha hr) ?_ ?_
    (integrableOn_rpow_exp (by linarith) (by linarith)) ?_).2.differentiableAt
  · have h : ContinuousOn (fun t : ℝ => ((t : ℂ) ^ (a - 1) * exp (-(r * t))) * -t) (Ioi 0) :=
      (continuousOn_cpow_exp a r).mul (by fun_prop)
    refine (h.congr fun t _ => ?_).aestronglyMeasurable measurableSet_Ioi
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht : 0 < t := ht
    have hz : r.re / 2 < z.re := hz
    rw [← mul_assoc, norm_mul, norm_cpow_exp ht, norm_neg, norm_real, Real.norm_of_nonneg ht.le,
      show a.re + 1 - 1 = (a.re - 1) + 1 by ring, Real.rpow_add_one ht.ne']
    have h1 : Real.exp (-(z.re * t)) ≤ Real.exp (-(r.re / 2 * t)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 : 0 ≤ t ^ (a.re - 1) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  · refine Eventually.of_forall fun t z _ => ?_
    have h1 : HasDerivAt (fun z : ℂ => -(z * t)) (-t) z := by
      simpa using ((hasDerivAt_id' z).mul_const (t : ℂ)).fun_neg
    exact h1.cexp.const_mul _

lemma isOpen_right : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re

/-- **The Laplace integral** `∫_0^∞ t^{a-1} e^{-rt} dt = r^{-a} Γ(a)` for `Re a > 0`, `Re r > 0`. -/
theorem laplace_cpow {a r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * exp (-(r * t)) = r ^ (-a) * Gamma a := by
  set S : Set ℂ := {z : ℂ | 0 < z.re} with hS
  have h1 : AnalyticOnNhd ℂ
      (fun r : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * exp (-(r * t))) S :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_laplace ha hz).differentiableWithinAt) isOpen_right
  have h2 : AnalyticOnNhd ℂ (fun r : ℂ => r ^ (-a) * Gamma a) S := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_right
    exact (((differentiableAt_id).cpow_const (Or.inl hz)).mul_const _).differentiableWithinAt
  have h3 : IsPreconnected S := (convex_halfSpace_re_gt 0).isPreconnected
  have h4 : ∀ x : ℝ, 0 < x →
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * exp (-((x : ℂ) * t)) = (x : ℂ) ^ (-a) * Gamma a := by
    intro x hx
    rw [integral_cpow_mul_exp_neg_mul_Ioi ha hx, one_div, inv_cpow, cpow_neg]
    rw [arg_ofReal_of_nonneg hx.le]
    exact Real.pi_pos.ne
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 h3 (z₀ := 1) (by simp [hS]) ?_ hr
  rw [Filter.Frequently, Metric.nhdsWithin_basis_ball.eventually_iff]
  rintro ⟨ε, hε, h⟩
  refine h (x := ((1 + ε / 2 : ℝ) : ℂ)) ⟨?_, ?_⟩ (h4 _ (by positivity))
  · rw [Metric.mem_ball, dist_eq, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      show 1 + ε / 2 - 1 = ε / 2 by ring, abs_of_pos (by positivity)]
    linarith
  · simp only [mem_compl_iff, mem_singleton_iff, ← ofReal_one, ofReal_inj]
    linarith

/-! ### Euler's beta integral on the half-line -/

lemma image_beta : (fun x : ℝ => x / (1 - x)) '' Ioo 0 1 = Ioi 0 := by
  ext s
  constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    exact div_pos h0 (by linarith)
  · intro hs
    have hs : 0 < s := hs
    refine ⟨s / (1 + s), ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, ?_⟩
    simp only
    field_simp
    ring

lemma hasDerivAt_beta {x : ℝ} (h1 : x < 1) :
    HasDerivAt (fun x : ℝ => x / (1 - x)) ((1 - x) ^ (-2 : ℤ)) x := by
  have h2 : 1 - x ≠ 0 := by linarith
  convert (hasDerivAt_id' x).fun_div ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)) h2
    using 1
  rw [zpow_neg, zpow_ofNat]
  field_simp
  ring

lemma injOn_beta : InjOn (fun x : ℝ => x / (1 - x)) (Ioo 0 1) := by
  intro x hx y hy h
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  have h2 : 1 - y ≠ 0 := by linarith [hy.2]
  simp only at h
  rw [div_eq_div_iff h1 h2] at h
  linarith

lemma beta_integrand (p q : ℂ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |(1 - x) ^ (-2 : ℤ)| • (((x / (1 - x) : ℝ) : ℂ) ^ (p - 1) *
      ((1 + x / (1 - x) : ℝ) : ℂ) ^ (-(p + q))) =
      (x : ℂ) ^ (p - 1) * (1 - x : ℂ) ^ (q - 1) := by
  have h0 : 0 < x := hx.1
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have e1 : 1 + x / (1 - x) = (1 - x)⁻¹ := by field_simp; ring
  have h2 : (1 - x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
  have h3 : ((1 - x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
  rw [e1, abs_of_pos (zpow_pos h1 _), real_smul, h2, div_eq_mul_inv, ofReal_mul,
    mul_cpow_ofReal_nonneg h0.le (inv_pos.2 h1).le, ofReal_inv, inv_cpow _ _
      (by rw [arg_ofReal_of_nonneg h1.le]; exact Real.pi_pos.ne), inv_cpow _ _
      (by rw [arg_ofReal_of_nonneg h1.le]; exact Real.pi_pos.ne), ofReal_zpow,
    ← cpow_neg, ← cpow_neg, ← cpow_intCast]
  have e2 : ((1 - x : ℝ) : ℂ) ^ (q - 1) = ((1 - x : ℝ) : ℂ) ^ (((-2 : ℤ) : ℂ)) *
      (((1 - x : ℝ) : ℂ) ^ (-(p - 1)) * ((1 - x : ℝ) : ℂ) ^ (- -(p + q))) := by
    rw [← cpow_add _ _ h3, ← cpow_add _ _ h3]
    congr 1; push_cast; ring
  rw [e2]
  ring

/-- **Euler's beta integral on the half-line.** -/
theorem integral_beta {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (p - 1) * ((1 + s : ℝ) : ℂ) ^ (-(p + q)) =
      Gamma p * Gamma q / Gamma (p + q) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun x hx => (hasDerivAt_beta hx.2).hasDerivWithinAt) injOn_beta
    (fun s : ℝ => (s : ℂ) ^ (p - 1) * ((1 + s : ℝ) : ℂ) ^ (-(p + q)))
  rw [image_beta] at h
  rw [h, setIntegral_congr_fun measurableSet_Ioo fun x hx => beta_integrand p q hx,
    ← betaIntegral_eq_Gamma_mul_div p q hp hq, betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

lemma integrableOn_beta {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ (p - 1) * ((1 + s : ℝ) : ℂ) ^ (-(p + q))) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo (fun x hx => (hasDerivAt_beta hx.2).hasDerivWithinAt) injOn_beta
    (fun s : ℝ => (s : ℂ) ^ (p - 1) * ((1 + s : ℝ) : ℂ) ^ (-(p + q)))
  rw [image_beta] at h
  rw [h]
  have h1 := betaIntegral_convergent hp hq
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1
  exact h1.congr_fun (fun x hx => (beta_integrand p q hx).symm) measurableSet_Ioo

end ThreeModels
