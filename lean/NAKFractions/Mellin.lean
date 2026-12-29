/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Lemma 4.1 (Whittaker–Mellin
representation of `g_n(u)`) and Remark 4.2.

The paper cites the Mellin transform
`∫₀^∞ e^{-t/2} W_{κ,μ}(t) t^{u-1} dt = Γ(u+1/2+μ) Γ(u+1/2-μ)/Γ(u+1-κ)` from DLMF 13.23.4. Here it is
proved: for `V` given by the integral it is Fubini's theorem and the Beta integral, and the
relation `V(a,b) = V(a+1,b) + (b/z) V(a+1,b+1)` extends it to `Re a > -1`.
-/
import NAKFractions.GaussSum
import NAKFractions.NAxis
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace NAKFractions

open MeasureTheory Set Filter Topology Complex

/-! ### The Beta integral on the half line -/

lemma image_div_one_add : (fun y : ℝ => y / (1 + y)) '' Ioi 0 = Ioo (0 : ℝ) 1 := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy0 : (0 : ℝ) < y := hy
    have : 0 < 1 + y := by linarith
    exact ⟨by positivity, by rw [div_lt_one this]; linarith⟩
  · rintro ⟨h0, h1⟩
    have h2 : 0 < 1 - t := by linarith
    refine ⟨t / (1 - t), div_pos h0 h2, ?_⟩
    simp only
    field_simp
    ring

lemma beta_subst (u v : ℂ) {y : ℝ} (hy : 0 < y) :
    |1 / (1 + y) ^ 2| • (((y / (1 + y) : ℝ) : ℂ) ^ (u - 1) *
      (1 - ((y / (1 + y) : ℝ) : ℂ)) ^ (v - 1)) =
      (y : ℂ) ^ (u - 1) * (1 + (y : ℂ)) ^ (-(u + v)) := by
  have hy1 : 0 < 1 + y := by linarith
  have h0 : ((1 + y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy1.ne'
  have h2 : 1 - ((y / (1 + y) : ℝ) : ℂ) = ((1 + y : ℝ) : ℂ)⁻¹ := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv]; congr 1; field_simp; ring
  have h3 : ((y / (1 + y) : ℝ) : ℂ) ^ (u - 1) =
      (y : ℂ) ^ (u - 1) * (((1 + y : ℝ) : ℂ) ^ (u - 1))⁻¹ := by
    rw [div_eq_mul_inv y, ofReal_mul, mul_cpow_ofReal_nonneg hy.le (inv_nonneg.2 hy1.le),
      ofReal_inv, inv_cpow_ofReal_nonneg hy1.le]
  have h4 : ((1 + y : ℝ) : ℂ) ^ (u + v) =
      ((1 + y : ℝ) : ℂ) ^ (u - 1) * ((1 + y : ℝ) : ℂ) ^ (v - 1) * ((1 + y : ℝ) : ℂ) ^ 2 := by
    rw [← cpow_add _ _ h0, ← cpow_natCast, ← cpow_add _ _ h0]
    congr 1; push_cast; ring
  have h5 : ((1 / (1 + y) ^ 2 : ℝ) : ℂ) = (((1 + y : ℝ) : ℂ) ^ 2)⁻¹ := by
    rw [one_div, ofReal_inv, ofReal_pow]
  rw [h2, h3, inv_cpow_ofReal_nonneg hy1.le, abs_of_pos (by positivity), real_smul, h5,
    show (1 + (y : ℂ)) = ((1 + y : ℝ) : ℂ) by push_cast; ring, cpow_neg, h4, mul_inv, mul_inv]
  generalize ((1 + y : ℝ) : ℂ) = w
  ring

lemma hasDeriv_subst {y : ℝ} (hy : y ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun y : ℝ => y / (1 + y)) (1 / (1 + y) ^ 2) (Ioi 0) y := by
  have hy0 : (0 : ℝ) < y := hy
  have h : 1 + y ≠ 0 := by linarith
  refine (((hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) h).congr_deriv ?_).hasDerivWithinAt
  simp

lemma injOn_subst : InjOn (fun y : ℝ => y / (1 + y)) (Ioi 0) := by
  intro x hx y hy h
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := hy
  simp only at h
  rw [div_eq_div_iff (by linarith) (by linarith)] at h
  linarith

/-- `∫₀^∞ y^{u-1} (1+y)^{-(u+v)} dy = B(u,v)`. -/
lemma betaIntegral_eq_Ioi (u v : ℂ) :
    betaIntegral u v = ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (u - 1) * (1 + (y : ℂ)) ^ (-(u + v)) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y hy => hasDeriv_subst hy) injOn_subst
    fun t : ℝ => (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)
  rw [image_div_one_add] at h
  rw [betaIntegral_eq_Ioo, h]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => beta_subst u v hy

lemma integrableOn_beta_Ioi {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (u - 1) * (1 + (y : ℂ)) ^ (-(u + v))) (Ioi 0) := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun y hy => hasDeriv_subst hy) injOn_subst
    fun t : ℝ => (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)).1
    (by rw [image_div_one_add]; exact integrableOn_beta hu hv)
  exact h.congr_fun (fun y hy => beta_subst u v hy) measurableSet_Ioi

/-! ### The Mellin transform of the integral -/

/-- The double integrand `e^{-t(1+y)} t^{p-1} y^{a-1} (1+y)^{-b}`. -/
noncomputable def dbl (a b p : ℂ) (t y : ℝ) : ℂ :=
  (t : ℂ) ^ (p - 1) * cexp (-((1 + y : ℝ) * t)) * ((y : ℂ) ^ (a - 1) * (1 + (y : ℂ)) ^ (-b))

lemma integral_dbl {a b p : ℂ} (hp : 0 < p.re) {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), dbl a b p t y =
      Gamma p * ((y : ℂ) ^ (a - 1) * (1 + (y : ℂ)) ^ (-(b + p))) := by
  have hy1 : 0 < 1 + y := by linarith
  have h0 : ((1 + y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy1.ne'
  simp only [dbl]
  rw [integral_mul_const, integral_cpow_mul_exp_neg_mul_Ioi hp hy1, one_div,
    inv_cpow_ofReal_nonneg hy1.le, show (1 + (y : ℂ)) = ((1 + y : ℝ) : ℂ) by push_cast; ring,
    show -(b + p) = -b + -p by ring, cpow_add _ _ h0, cpow_neg _ p]
  ring

lemma norm_dbl {a b p : ℂ} {t y : ℝ} (ht : 0 < t) :
    ‖dbl a b p t y‖ = t ^ (p.re - 1) * Real.exp (-((1 + y) * t)) *
      ‖(y : ℂ) ^ (a - 1) * (1 + (y : ℂ)) ^ (-b)‖ := by
  rw [dbl, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp]
  simp

lemma integrable_dbl {a b p : ℂ} (hp : 0 < p.re) (ha : 0 < a.re) (hb : 0 < (b + p - a).re) :
    Integrable (Function.uncurry (dbl a b p))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm : AEStronglyMeasurable (Function.uncurry (dbl a b p))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    have h1 : ContinuousOn (fun q : ℝ × ℝ => (q.1 : ℂ) ^ (p - 1)) (Ioi 0 ×ˢ Ioi 0) :=
      ContinuousOn.cpow_const (by fun_prop) fun q hq => ofReal_mem_slitPlane.2 hq.1
    have h2 : ContinuousOn (fun q : ℝ × ℝ => (q.2 : ℂ) ^ (a - 1)) (Ioi 0 ×ˢ Ioi 0) :=
      ContinuousOn.cpow_const (by fun_prop) fun q hq => ofReal_mem_slitPlane.2 hq.2
    have h3 : ContinuousOn (fun q : ℝ × ℝ => (1 + (q.2 : ℂ)) ^ (-b)) (Ioi 0 ×ˢ Ioi 0) := by
      refine ContinuousOn.cpow_const (by fun_prop) fun q hq => Or.inl ?_
      have : (0 : ℝ) < q.2 := hq.2
      rw [add_re, one_re, ofReal_re]
      linarith
    have h4 : ContinuousOn (fun q : ℝ × ℝ => cexp (-((1 + q.2 : ℝ) * q.1)))
        (Ioi 0 ×ˢ Ioi 0) := by fun_prop
    exact (h1.mul h4).mul (h2.mul h3)
  rw [integrable_prod_iff' hm]
  constructor
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    refine Integrable.mono' (g := fun t => ‖dbl a b p t y‖) ?_ ?_ (Eventually.of_forall
      fun t => le_rfl)
    · have h1 := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := p.re - 1) (p := 1)
        (b := 1 + y) (by linarith) one_pos (by linarith)).mul_const
        ‖(y : ℂ) ^ (a - 1) * (1 + (y : ℂ)) ^ (-b)‖
      refine IntegrableOn.congr_fun h1 (fun t ht => ?_) measurableSet_Ioi
      rw [norm_dbl ht, Real.rpow_one, neg_mul]
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have h1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (p - 1)) (Ioi 0) :=
        ContinuousOn.cpow_const (by fun_prop) fun q hq => ofReal_mem_slitPlane.2 hq
      have h2 : ContinuousOn (fun t : ℝ => cexp (-((1 + y : ℝ) * t))) (Ioi 0) := by fun_prop
      exact (h1.mul h2).mul
        (continuousOn_const (c := (y : ℂ) ^ (a - 1) * (1 + (y : ℂ)) ^ (-b)))
  · have h1 := ((integrableOn_beta_Ioi (u := a) (v := b + p - a) ha hb).norm).const_mul
      (Real.Gamma p.re)
    refine IntegrableOn.congr_fun h1 (fun y hy => ?_) measurableSet_Ioi
    have hy1 : 0 < 1 + y := by have : (0 : ℝ) < y := hy; linarith
    have h2 : ∫ t in Ioi (0 : ℝ), ‖dbl a b p t y‖ = ∫ t in Ioi (0 : ℝ),
        t ^ (p.re - 1) * Real.exp (-((1 + y) * t)) *
          ‖(y : ℂ) ^ (a - 1) * (1 + (y : ℂ)) ^ (-b)‖ :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => norm_dbl ht
    simp only [Function.uncurry_apply_pair]
    rw [h2, integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi hp hy1, norm_mul, norm_mul,
      show (1 + (y : ℂ)) = ((1 + y : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos hy1, norm_cpow_eq_rpow_re_of_pos hy1, one_div,
      Real.inv_rpow hy1.le, ← Real.rpow_neg hy1.le]
    have h3 : (-(a + (b + p - a))).re = -p.re + (-b).re := by
      simp only [neg_re, add_re, sub_re]; ring
    rw [h3, Real.rpow_add hy1]
    ring

/-- The integral `V(a,b,t)` for `t > 0` after the substitution `r = t y`. -/
lemma exp_mul_kerI {a b s : ℂ} {t : ℝ} (ht : 0 < t) :
    cexp (-t) * (t : ℂ) ^ (s - 1) * kerI a b t =
      (Gamma a)⁻¹ * ∫ y in Ioi (0 : ℝ), dbl a b (s + a) t y := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h1 := integral_comp_mul_left_Ioi' (ker a b t) 0 ht
  rw [mul_zero] at h1
  rw [kerI, ← h1, real_smul, mul_left_comm, ← integral_const_mul, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : (0 : ℝ) < y := hy
  have h2 : ((t * y : ℝ) : ℂ) / t = y := by push_cast; field_simp
  simp only [ker, dbl]
  rw [h2, ofReal_mul, mul_cpow_ofReal_nonneg ht.le hy0.le,
    show s + a - 1 = (s - 1) + (a - 1) + 1 by ring, cpow_add _ _ ht0, cpow_add _ _ ht0, cpow_one,
    show -(((1 + y : ℝ) : ℂ) * t) = -(t : ℂ) + -(t * y) by push_cast; ring, Complex.exp_add]
  ring

/-- `∫₀^∞ e^{-t} t^{s-1} V(a,b,t) dt = Γ(s+a) Γ(s+b)/Γ(s+a+b)` for `Re a > 0`. -/
lemma mellin_kerI {a b s : ℂ} (ha : 0 < a.re) (hsa : 0 < (s + a).re) (hsb : 0 < (s + b).re) :
    IntegrableOn (fun t : ℝ => cexp (-t) * (t : ℂ) ^ (s - 1) * kerI a b t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), cexp (-t) * (t : ℂ) ^ (s - 1) * kerI a b t =
        Gamma (s + a) * Gamma (s + b) / Gamma (s + a + b) := by
  have hG : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hb : 0 < (b + (s + a) - a).re := by rwa [show b + (s + a) - a = s + b by ring]
  have hi := integrable_dbl hsa ha hb
  constructor
  · refine IntegrableOn.congr_fun (hi.integral_prod_left.const_mul (Gamma a)⁻¹) (fun t ht => ?_)
      measurableSet_Ioi
    simp only [Function.uncurry_apply_pair]
    exact (exp_mul_kerI ht).symm
  · rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => exp_mul_kerI (a := a) (b := b) (s := s)
      ht, integral_const_mul, integral_integral_swap hi,
      setIntegral_congr_fun measurableSet_Ioi fun y hy => integral_dbl (a := a) (b := b) hsa hy,
      integral_const_mul, show b + (s + a) = a + (s + b) by ring, ← betaIntegral_eq_Ioi,
      betaIntegral_eq_Gamma_mul_div _ _ ha hsb, show a + (s + b) = s + a + b by ring]
    field_simp

/-- `∫₀^∞ e^{-t} t^{s-1} V(a,b,t) dt = Γ(s+a) Γ(s+b)/Γ(s+a+b)` for `Re a > -1`. -/
theorem mellin_kerV {a b s : ℂ} (ha : -1 < a.re) (hsa : 0 < (s + a).re) (hsb : 0 < (s + b).re) :
    IntegrableOn (fun t : ℝ => cexp (-t) * (t : ℂ) ^ (s - 1) * kerV a b t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), cexp (-t) * (t : ℂ) ^ (s - 1) * kerV a b t =
        Gamma (s + a) * Gamma (s + b) / Gamma (s + a + b) := by
  have ha1 : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have h1 := mellin_kerI (a := a + 1) (b := b) (s := s) ha1
    (by rw [← add_assoc, add_re, one_re]; linarith) hsb
  have h2 := mellin_kerI (a := a + 1) (b := b + 1) (s := s - 1) ha1
    (by rwa [show s - 1 + (a + 1) = s + a by ring]) (by rwa [show s - 1 + (b + 1) = s + b by ring])
  have h3 : EqOn (fun t : ℝ => cexp (-t) * (t : ℂ) ^ (s - 1) * kerI (a + 1) b t +
      b * (cexp (-t) * (t : ℂ) ^ (s - 1 - 1) * kerI (a + 1) (b + 1) t))
      (fun t : ℝ => cexp (-t) * (t : ℂ) ^ (s - 1) * kerV a b t) (Ioi 0) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
    simp only [kerV]
    rw [cpow_sub (s - 1) 1 ht0, cpow_one]
    ring
  refine ⟨(h1.1.add (h2.1.const_mul b)).congr_fun h3 measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi h3, integral_add h1.1 (h2.1.const_mul b),
    integral_const_mul, h1.2, h2.2, show s - 1 + (a + 1) = s + a by ring,
    show s - 1 + (b + 1) = s + b by ring, show s + a + (b + 1) = s + a + b + 1 by ring,
    show s + (a + 1) = s + a + 1 by ring, show s + a + 1 + b = s + a + b + 1 by ring,
    Gamma_add_one _ (fun h => by simp [h] at hsa), div_eq_mul_inv _ (Gamma (s + a + b)),
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + a + b)]
  ring

/-! ### Lemma 4.1 -/

/-- The Mellin transform of a Whittaker function (DLMF 13.23.4 at `z = 1/2`):
`∫₀^∞ e^{-t/2} W_{κ,μ}(t) t^{u-1} dt = Γ(u+1/2+μ) Γ(u+1/2-μ)/Γ(u+1-κ)` for `Re u + 1/2 > |Re μ|`. -/
theorem mellin_whitW {κ μ u : ℂ} (h : -1 < (1 / 2 + μ - κ).re) (h1 : 0 < (u + 1 / 2 + μ).re)
    (h2 : 0 < (u + 1 / 2 - μ).re) :
    IntegrableOn (fun t : ℝ => cexp (-t / 2) * whitW κ μ t * (t : ℂ) ^ (u - 1)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), cexp (-t / 2) * whitW κ μ t * (t : ℂ) ^ (u - 1) =
        Gamma (u + 1 / 2 + μ) * Gamma (u + 1 / 2 - μ) / Gamma (u + 1 - κ) := by
  have h3 := mellin_kerV (a := 1 / 2 + μ - κ) (b := 1 / 2 - μ - κ) (s := κ + u) h
    (by rwa [show κ + u + (1 / 2 + μ - κ) = u + 1 / 2 + μ by ring])
    (by rwa [show κ + u + (1 / 2 - μ - κ) = u + 1 / 2 - μ by ring])
  rw [show κ + u + (1 / 2 + μ - κ) = u + 1 / 2 + μ by ring,
    show κ + u + (1 / 2 - μ - κ) = u + 1 / 2 - μ by ring,
    show u + 1 / 2 + μ + (1 / 2 - μ - κ) = u + 1 - κ by ring] at h3
  have h4 : EqOn (fun t : ℝ => cexp (-t) * (t : ℂ) ^ (κ + u - 1) *
      kerV (1 / 2 + μ - κ) (1 / 2 - μ - κ) t)
      (fun t : ℝ => cexp (-t / 2) * whitW κ μ t * (t : ℂ) ^ (u - 1)) (Ioi 0) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
    simp only [whitW]
    rw [show κ + u - 1 = κ + (u - 1) by ring, cpow_add _ _ ht0,
      show -(t : ℂ) = -t / 2 + -t / 2 by ring, Complex.exp_add]
    ring_nf
  exact ⟨h3.1.congr_fun h4 measurableSet_Ioi, by
    rw [← setIntegral_congr_fun measurableSet_Ioi h4]; exact h3.2⟩

/-- `g_n(u) = Γ(u+1/2+iξ) Γ(u+1/2-iξ)/Γ(u+1-sgn(n)·3/4)`, equation (23). -/
noncomputable def gn (n : ℤ) (ξ : ℝ) (u : ℂ) : ℂ :=
  Gamma (u + 1 / 2 + I * ξ) * Gamma (u + 1 / 2 - I * ξ) / Gamma (u + 1 - kap n)

/-- **Lemma 4.1** (Whittaker–Mellin representation of `g_n(u)`), equation (24): for `Re u > -1/2`
the integral converges absolutely and `g_n(u) = ∫₀^∞ e^{-t/2} W_{sgn(n)·3/4,iξ}(t) t^{u-1} dt`. -/
theorem gn_eq_mellin (n : ℤ) (ξ : ℝ) {u : ℂ} (hu : -1 / 2 < u.re) :
    IntegrableOn (fun t : ℝ => cexp (-t / 2) * whitW (kap n) (I * ξ) t * (t : ℂ) ^ (u - 1))
      (Ioi 0) ∧
      gn n ξ u = ∫ t in Ioi (0 : ℝ), cexp (-t / 2) * whitW (kap n) (I * ξ) t *
        (t : ℂ) ^ (u - 1) := by
  have h : -1 < (1 / 2 + I * (ξ : ℂ) - kap n).re := by
    have h1 : (1 / 2 + I * (ξ : ℂ) - kap n).re = 1 / 2 - kap n := by simp
    rw [h1]; linarith [kap_lt n]
  have h1 : (u + 1 / 2 + I * (ξ : ℂ)).re = u.re + 1 / 2 := by simp
  have h2 : (u + 1 / 2 - I * (ξ : ℂ)).re = u.re + 1 / 2 := by simp
  have h3 := mellin_whitW h (u := u) (by rw [h1]; linarith) (by rw [h2]; linarith)
  exact ⟨h3.1, h3.2.symm⟩

/-! ### Remark 4.2 -/

/-- **Remark 4.2**, equation (30), the recurrence of the bridge:
`g_n(u+1)/g_n(u) = ((u+1/2)² + ξ²)/(u+1-sgn(n)·3/4)` for every `u` that is neither a pole nor a zero
of `g_n`. -/
theorem gn_recurrence (n : ℤ) (ξ : ℝ) {u : ℂ} (h1 : ∀ m : ℕ, u + 1 / 2 + I * ξ ≠ -m)
    (h2 : ∀ m : ℕ, u + 1 / 2 - I * ξ ≠ -m) (h3 : ∀ m : ℕ, u + 1 - kap n ≠ -m) :
    gn n ξ (u + 1) / gn n ξ u = ((u + 1 / 2) ^ 2 + ξ ^ 2) / (u + 1 - kap n) := by
  have g1 := Gamma_ne_zero h1
  have g2 := Gamma_ne_zero h2
  have g3 := Gamma_ne_zero h3
  have n1 : u + 1 / 2 + I * (ξ : ℂ) ≠ 0 := by simpa using h1 0
  have n2 : u + 1 / 2 - I * (ξ : ℂ) ≠ 0 := by simpa using h2 0
  have n3 : u + 1 - kap n ≠ 0 := by simpa using h3 0
  have h4 : ((u + 1 / 2) ^ 2 + (ξ : ℂ) ^ 2) =
      (u + 1 / 2 + I * ξ) * (u + 1 / 2 - I * ξ) := by
    linear_combination (ξ : ℂ) ^ 2 * I_sq
  rw [gn, gn, show u + 1 + 1 / 2 + I * (ξ : ℂ) = u + 1 / 2 + I * ξ + 1 by ring,
    show u + 1 + 1 / 2 - I * (ξ : ℂ) = u + 1 / 2 - I * ξ + 1 by ring,
    show u + 1 + 1 - (kap n : ℂ) = u + 1 - kap n + 1 by ring, Gamma_add_one _ n1,
    Gamma_add_one _ n2, Gamma_add_one _ n3, h4]
  generalize Gamma (u + 1 / 2 + I * ξ) = A at *
  generalize Gamma (u + 1 / 2 - I * ξ) = B at *
  generalize Gamma (u + 1 - kap n) = C at *
  generalize u + 1 / 2 + I * (ξ : ℂ) = p at *
  generalize u + 1 / 2 - I * (ξ : ℂ) = q at *
  generalize u + 1 - (kap n : ℂ) = w at *
  field_simp

lemma kap_neg_int (n : ℤ) : kap (-n) = -kap n := by
  rw [kap, kap, Int.sign_neg]; push_cast; ring

/-- **Remark 4.2**, equation (29): the coefficients `(a)_k (b)_k/k!` of the large-`z`
expansion of `e^{z/2} z^{-κ} W_{κ,iξ}(z)` are the bridge values `g_{-n}(k-κ)/g_{-n}(-κ)` of the
opposite mode. -/
theorem moments_eq {n : ℤ} (hn : n ≠ 0) (ξ : ℝ) (k : ℕ) :
    (ascPochhammer ℂ k).eval (nA (kap n) ξ) * (ascPochhammer ℂ k).eval (nB (kap n) ξ) /
        k.factorial = gn (-n) ξ (k - kap n) / gn (-n) ξ (-kap n) := by
  have hre : ∀ m : ℕ, (1 / 2 - kap n : ℝ) ≠ -m := by
    intro m hm
    rcases lt_or_gt_of_ne hn with h | h
    · rw [kap_neg h] at hm
      linarith [m.cast_nonneg (α := ℝ)]
    · rw [kap_pos h] at hm
      have h1 : (4 * m : ℝ) = 1 := by linarith
      have h2 : 4 * m = 1 := by exact_mod_cast h1
      omega
  have ha : ∀ m : ℕ, nA (kap n) ξ ≠ -m := fun m h => hre m (by
    have := congr_arg re h
    simpa [nA] using this)
  have hb : ∀ m : ℕ, nB (kap n) ξ ≠ -m := fun m h => hre m (by
    have := congr_arg re h
    simpa [nB] using this)
  have ga := Gamma_ne_zero ha
  have gb := Gamma_ne_zero hb
  have e1 := Gamma_add_nat_div_Gamma_eq (n := k) _ ha
  have e2 := Gamma_add_nat_div_Gamma_eq (n := k) _ hb
  have e3 : ∀ x : ℂ, x - kap n + 1 / 2 + I * ξ = nA (kap n) ξ + x := fun x => by rw [nA]; ring
  have e4 : ∀ x : ℂ, x - kap n + 1 / 2 - I * ξ = nB (kap n) ξ + x := fun x => by rw [nB]; ring
  have e5 : gn (-n) ξ (k - kap n) =
      Gamma (nA (kap n) ξ + k) * Gamma (nB (kap n) ξ + k) / k.factorial := by
    rw [gn, e3, e4, kap_neg_int, ← Gamma_nat_eq_factorial]
    congr 2; push_cast; ring
  have e6 : gn (-n) ξ (-kap n) = Gamma (nA (kap n) ξ) * Gamma (nB (kap n) ξ) := by
    have h3 := e3 0
    have h4 := e4 0
    rw [zero_sub, add_zero] at h3 h4
    rw [gn, h3, h4, kap_neg_int, show -(kap n : ℂ) + 1 - (-kap n : ℝ) = 1 by push_cast; ring,
      Gamma_one, div_one]
  rw [e5, e6, ← e1, ← e2]
  field_simp

end NAKFractions
