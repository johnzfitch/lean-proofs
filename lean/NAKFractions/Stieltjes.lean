/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Remark 4.2: the Stieltjes transform
for the negative modes, the sign of its density and the oscillation of the density at `t = 0`.

The paper cites the formula from DLMF 13.16.6. Here it is proved for the integral `V(a,b,z)` of
`Tricomi.lean`. For `z > 0` two applications of Fubini's theorem and the Beta integral give
`∫₀^∞ e^{-t} t^{a+b-2} V(1-b,1-a,t)/(z+t) dt = Γ(a) Γ(b) z⁻¹ V(a,b,z)` for `Re a > 0`,
`0 < Re b < 1`. The relation `V(a,b) = V(a+1,b) + (b/z) V(a+1,b+1)` moves the formula to `a+1` and
`b+1`, which contains the case of the paper. Both sides are analytic in `|arg z| < π`.

The density is real, because `V(a,b,t) = V(b,a,t)` for `t > 0`. It takes negative values, because
its Mellin transform (Lemma 4.1) is negative at a point left of `u = -1/4`. For the behaviour at
`t = 0`, the relation `(a-b) V(a,b) = a V(a+1,b) - b V(a,b+1)` and the symmetry write `V` as the
imaginary part of one integral with a simple limit.
-/
import NAKFractions.Mellin

namespace NAKFractions

open MeasureTheory Set Filter Topology Complex

/-! ### The formula for `z > 0` -/

/-- `∫₀^∞ y^{-b}/(x(1+y) + r) dy = Γ(1-b) Γ(b) x⁻¹ (1 + r/x)^{-b}`. -/
lemma integral_inner {b : ℂ} (hb : 0 < b.re) (hb1 : b.re < 1) {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (-b) * ((x * (1 + y) + r : ℝ) : ℂ)⁻¹ =
      Gamma (1 - b) * Gamma b * ((x : ℂ)⁻¹ * (1 + (r : ℂ) / x) ^ (-b)) := by
  set w : ℝ := 1 + r / x with hw
  have hw0 : 0 < w := by positivity
  have h1 := integral_comp_mul_left_Ioi'
    (fun y : ℝ => (y : ℂ) ^ (-b) * ((x * (1 + y) + r : ℝ) : ℂ)⁻¹) 0 hw0
  rw [mul_zero] at h1
  have h2 := betaIntegral_eq_Ioi (1 - b) b
  rw [betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hb1) hb, sub_add_cancel, Gamma_one,
    div_one] at h2
  have h3 : (1 + (r : ℂ) / x) = (w : ℂ) := by rw [hw]; push_cast; ring
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
  rw [← h1, h2, h3, real_smul, ← integral_const_mul, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : (0 : ℝ) < y := hy
  have h4 : (x * (1 + w * y) + r : ℝ) = x * w * (1 + y) := by rw [hw]; field_simp; ring
  have h5 : (1 + y : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 1 + y := by linarith
    exact_mod_cast this.ne'
  rw [h4, ofReal_mul w y, mul_cpow_ofReal_nonneg hw0.le hy0.le, cpow_neg_one,
    show 1 - b - 1 = -b by ring]
  push_cast
  field_simp

/-- The integrand of the second double integral. -/
noncomputable def dbl2 (a b : ℂ) (x : ℝ) (y r : ℝ) : ℂ :=
  (r : ℂ) ^ (a - 1) * cexp (-r) * ((y : ℂ) ^ (-b) * ((x * (1 + y) + r : ℝ) : ℂ)⁻¹)

lemma integrable_dbl2 {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hb1 : b.re < 1) {x : ℝ}
    (hx : 0 < x) : Integrable (Function.uncurry (dbl2 a b x))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have h1 := integrableOn_beta_Ioi (u := 1 - b) (v := b) (by simpa using hb1) hb
  have h2 := integrableOn_ker ha 0 (z := 1) one_mem_slitPlane
  have h3 := (h1.norm.mul_prod h2.norm).const_mul x⁻¹
  refine h3.mono' ?_ ?_
  · rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    have c1 : ContinuousOn (fun q : ℝ × ℝ => (q.2 : ℂ) ^ (a - 1)) (Ioi 0 ×ˢ Ioi 0) :=
      ContinuousOn.cpow_const (by fun_prop) fun q hq => ofReal_mem_slitPlane.2 hq.2
    have c2 : ContinuousOn (fun q : ℝ × ℝ => (q.1 : ℂ) ^ (-b)) (Ioi 0 ×ˢ Ioi 0) :=
      ContinuousOn.cpow_const (by fun_prop) fun q hq => ofReal_mem_slitPlane.2 hq.1
    have c3 : ContinuousOn (fun q : ℝ × ℝ => ((x * (1 + q.1) + q.2 : ℝ) : ℂ)⁻¹)
        (Ioi 0 ×ˢ Ioi 0) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun q hq => ?_
      have h1 : (0 : ℝ) < q.1 := hq.1
      have h2 : (0 : ℝ) < q.2 := hq.2
      have h3 : 0 < x * (1 + q.1) + q.2 := by positivity
      exact_mod_cast h3.ne'
    exact (c1.mul (by fun_prop)).mul (c2.mul c3)
  · rw [Measure.prod_restrict]
    refine (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun q hq => ?_
    have h1 : (0 : ℝ) < q.1 := hq.1
    have h2 : (0 : ℝ) < q.2 := hq.2
    have h4 : (0 : ℝ) < 1 + q.1 := by linarith
    simp only [Function.uncurry, dbl2, ker]
    rw [neg_zero, cpow_zero, mul_one, sub_add_cancel, show 1 - b - 1 = -b by ring, cpow_neg_one,
      show (1 + q.1 : ℂ) = ((1 + q.1 : ℝ) : ℂ) by push_cast; ring]
    simp only [norm_mul, norm_inv, norm_real]
    rw [Real.norm_of_nonneg h4.le, Real.norm_of_nonneg (by positivity)]
    have h5 : (x * (1 + q.1) + q.2)⁻¹ ≤ x⁻¹ * (1 + q.1)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) (by linarith)
    calc _ ≤ ‖(q.2 : ℂ) ^ (a - 1)‖ * ‖cexp (-q.2)‖ * (‖(q.1 : ℂ) ^ (-b)‖ *
          (x⁻¹ * (1 + q.1)⁻¹)) := by gcongr
      _ = _ := by ring

/-- The first integral over `r` after the substitution `r = (1+y) t`. -/
lemma integral_dbl2 (a b : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ r in Ioi (0 : ℝ), dbl2 a b x y r =
      ∫ t in Ioi (0 : ℝ), dbl (1 - b) (1 - a) a t y * ((x + t : ℝ) : ℂ)⁻¹ := by
  have hy1 : 0 < 1 + y := by linarith
  have h1 := integral_comp_mul_left_Ioi' (dbl2 a b x y) 0 hy1
  rw [mul_zero] at h1
  rw [← h1, real_smul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have h0 : ((1 + y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy1.ne'
  simp only [dbl2, dbl]
  rw [show (x * (1 + y) + (1 + y) * t : ℝ) = (1 + y) * (x + t) by ring, ofReal_mul (1 + y) t,
    ofReal_mul (1 + y) (x + t), mul_cpow_ofReal_nonneg hy1.le ht0.le, mul_inv,
    show -(1 - a) = a - 1 by ring, show 1 - b - 1 = -b by ring,
    show (1 + (y : ℂ)) = ((1 + y : ℝ) : ℂ) by push_cast; ring]
  field_simp

/-- `∫₀^∞ e^{-t} t^{a+b-2} V(1-b,1-a,t)/(x+t) dt = Γ(a) Γ(b) x⁻¹ V(a,b,x)` for `x > 0`,
`Re a > 0` and `0 < Re b < 1`. -/
lemma stieltjes_kerI {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hb1 : b.re < 1) {x : ℝ}
    (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), cexp (-t) * (t : ℂ) ^ (a + b - 1 - 1) * kerI (1 - b) (1 - a) t *
      ((x + t : ℝ) : ℂ)⁻¹ = Gamma a * Gamma b * ((x : ℂ)⁻¹ * kerI a b x) := by
  have hG : Gamma (1 - b) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hb1)
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hi : Integrable (Function.uncurry fun t y : ℝ =>
      dbl (1 - b) (1 - a) a t y * ((x + t : ℝ) : ℂ)⁻¹)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 := integrable_dbl (a := 1 - b) (b := 1 - a) (p := a) ha (by simpa using hb1)
      (by rw [show 1 - a + a - (1 - b) = b by ring]; exact hb)
    refine (h1.norm.const_mul x⁻¹).mono' (h1.1.mul ?_) ?_
    · exact (Measurable.inv (by fun_prop)).aestronglyMeasurable
    · rw [Measure.prod_restrict]
      refine (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun q hq => ?_
      have h2 : (0 : ℝ) < q.1 := hq.1
      simp only [Function.uncurry]
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
      gcongr
      linarith
  have e1 : ∀ t ∈ Ioi (0 : ℝ), cexp (-t) * (t : ℂ) ^ (a + b - 1 - 1) * kerI (1 - b) (1 - a) t *
      ((x + t : ℝ) : ℂ)⁻¹ = (Gamma (1 - b))⁻¹ *
        ∫ y in Ioi (0 : ℝ), dbl (1 - b) (1 - a) a t y * ((x + t : ℝ) : ℂ)⁻¹ := fun t ht => by
    rw [exp_mul_kerI ht, integral_mul_const, show a + b - 1 + (1 - b) = a by ring, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul,
    integral_integral_swap hi,
    ← setIntegral_congr_fun measurableSet_Ioi fun y hy => integral_dbl2 a b x hy,
    integral_integral_swap (integrable_dbl2 ha hb hb1 hx)]
  have e2 : ∀ r ∈ Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), dbl2 a b x y r =
      Gamma (1 - b) * Gamma b * (x : ℂ)⁻¹ * ker a b x r := fun r hr => by
    simp only [dbl2]
    rw [integral_const_mul, integral_inner hb hb1 hx hr, ker]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_const_mul, kerI]
  field_simp

/-! ### Analytic continuation -/

lemma measurable_inv_add (z : ℂ) : Measurable fun t : ℝ => (z + t)⁻¹ :=
  Measurable.inv (by fun_prop)

/-- A lower bound for `|z + t|` near a point of the cut plane. -/
lemma exists_lower {z₀ : ℂ} (hz₀ : z₀ ∈ slitPlane) : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∀ z ∈ Metric.ball z₀ δ, z ∈ slitPlane ∧ ∀ t : ℝ, 0 < t → c ≤ ‖z + t‖ := by
  obtain ⟨L, δ, hL, hδ, h⟩ := exists_ball hz₀
  refine ⟨δ * L⁻¹, δ, by positivity, hδ, fun z hz => ⟨(h z hz).1, fun t ht => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := h z hz
  have hz0 : z ≠ 0 := slitPlane_ne_zero h1
  rw [show z + t = z * (1 + t / z) by field_simp, norm_mul]
  exact mul_le_mul h2 (h3 t ht.le).1 (by positivity) (norm_nonneg _)

lemma integrableOn_div_add {h : ℝ → ℂ} (hh : IntegrableOn h (Ioi 0)) {z : ℂ}
    (hz : z ∈ slitPlane) : IntegrableOn (fun t => h t * (z + t)⁻¹) (Ioi 0) := by
  obtain ⟨c, δ, hc, hδ, H⟩ := exists_lower hz
  refine (hh.norm.const_mul c⁻¹).mono' (hh.1.mul (measurable_inv_add z).aestronglyMeasurable) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  have := (H z (Metric.mem_ball_self hδ)).2 t ht
  rw [norm_mul, norm_inv, mul_comm]
  gcongr

/-- The Stieltjes transform `∫₀^∞ h(t)/(z+t) dt` is analytic in `|arg z| < π`. -/
lemma differentiableOn_stieltjes {h : ℝ → ℂ} (hh : IntegrableOn h (Ioi 0)) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t in Ioi (0 : ℝ), h t * (z + t)⁻¹) slitPlane := by
  intro z₀ hz₀
  obtain ⟨c, δ, hc, hδ, H⟩ := exists_lower hz₀
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ)
    (F := fun (z : ℂ) t => h t * (z + t)⁻¹) (F' := fun (z : ℂ) t => h t * -((z + t) ^ 2)⁻¹)
    (bound := fun t => (c ^ 2)⁻¹ * ‖h t‖)
    (Eventually.of_forall fun z => hh.1.mul (measurable_inv_add z).aestronglyMeasurable)
    (integrableOn_div_add hh hz₀) (hh.1.mul ?_) ?_
    (hh.norm.const_mul _) ?_).2.differentiableAt.differentiableWithinAt
  · exact (Measurable.neg (Measurable.inv (by fun_prop))).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz => ?_
    have := (H z hz).2 t ht
    rw [norm_mul, norm_neg, norm_inv, norm_pow, mul_comm]
    gcongr
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz => ?_
    have h1 := (H z hz).2 t ht
    have h2 : z + t ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
    refine HasDerivAt.const_mul (h t) ?_
    exact (((hasDerivAt_id' z).add_const (t : ℂ)).inv h2).congr_deriv (by rw [neg_div, one_div])

/-- `∫₀^∞ e^{-t} t^{a+b} V(-b,-a,t)/(z+t) dt = Γ(a+1) Γ(b+1) z⁻¹ V(a+1,b+1,z)` for `|arg z| < π`,
`Re a > 0` and `0 < Re b < 1`. -/
theorem stieltjes_kerV {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hb1 : b.re < 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => cexp (-t) * (t : ℂ) ^ (a + b) * kerV (-b) (-a) t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), cexp (-t) * (t : ℂ) ^ (a + b) * kerV (-b) (-a) t * (z + t)⁻¹ =
      Gamma (a + 1) * Gamma (b + 1) * (z⁻¹ * kerI (a + 1) (b + 1) z) := by
  have hint : IntegrableOn (fun t : ℝ => cexp (-t) * (t : ℂ) ^ (a + b) * kerV (-b) (-a) t)
      (Ioi 0) := by
    have := (mellin_kerV (a := -b) (b := -a) (s := a + b + 1) (by rw [neg_re]; linarith)
      (by simp; linarith) (by simp; linarith)).1
    simpa only [add_sub_cancel_right] using this
  refine ⟨hint, ?_⟩
  have ha1 : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have hb2 : 0 < (1 - b).re := by simpa using hb1
  have hGa := Gamma_add_one a (fun h => by simp [h] at ha)
  have hGb := Gamma_add_one b (fun h => by simp [h] at hb)
  -- the identity for `z > 0`
  have pos : ∀ x : ℝ, 0 < x →
      ∫ t in Ioi (0 : ℝ), cexp (-t) * (t : ℂ) ^ (a + b) * kerV (-b) (-a) t * ((x : ℂ) + t)⁻¹ =
        Gamma (a + 1) * Gamma (b + 1) * ((x : ℂ)⁻¹ * kerI (a + 1) (b + 1) x) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hxs : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
    obtain ⟨i1, m1⟩ := mellin_kerI (a := 1 - b) (b := 1 - (a + 1)) (s := a + 1 + b - 1) hb2
      (by rw [show a + 1 + b - 1 + (1 - b) = a + 1 by ring]; exact ha1)
      (by rw [show a + 1 + b - 1 + (1 - (a + 1)) = b by ring]; exact hb)
    obtain ⟨i2, m2⟩ := mellin_kerI (a := 1 - b) (b := 1 - a) (s := a + b - 1) hb2
      (by rw [show a + b - 1 + (1 - b) = a by ring]; exact ha)
      (by rw [show a + b - 1 + (1 - a) = b by ring]; exact hb)
    have s1 := stieltjes_kerI ha1 hb hb1 hx
    have s2 := stieltjes_kerI ha hb hb1 hx
    rw [show a + 1 + b - 1 + (1 - b) = a + 1 by ring,
      show a + 1 + b - 1 + (1 - (a + 1)) = b by ring,
      show a + 1 + (1 - (a + 1)) = 1 by ring, Gamma_one, div_one] at m1
    rw [show a + b - 1 + (1 - b) = a by ring, show a + b - 1 + (1 - a) = b by ring,
      show a + (1 - a) = 1 by ring, Gamma_one, div_one] at m2
    simp only [ofReal_add] at s1 s2
    have j1 := integrableOn_div_add i1 hxs
    have j2 := integrableOn_div_add i2 hxs
    set f1 : ℝ → ℂ := fun t => cexp (-t) * (t : ℂ) ^ (a + 1 + b - 1 - 1) *
      kerI (1 - b) (1 - (a + 1)) t
    set f2 : ℝ → ℂ := fun t => cexp (-t) * (t : ℂ) ^ (a + b - 1 - 1) * kerI (1 - b) (1 - a) t
    have e : EqOn (fun t : ℝ => cexp (-t) * (t : ℂ) ^ (a + b) * kerV (-b) (-a) t *
        ((x : ℂ) + t)⁻¹) (fun t => (f1 t - x * (f1 t * ((x : ℂ) + t)⁻¹)) -
          a * (f2 t - x * (f2 t * ((x : ℂ) + t)⁻¹))) (Ioi 0) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht
      have ht1 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have ht2 : (x : ℂ) + t ≠ 0 := by
        have : 0 < x + t := by positivity
        exact_mod_cast this.ne'
      simp only [f1, f2]
      rw [kerV, show -b + 1 = 1 - b by ring, show -a + 1 = 1 - a by ring,
        show 1 - (a + 1) = -a by ring, show a + 1 + b - 1 - 1 = a + b - 1 by ring,
        cpow_sub (a + b - 1) 1 ht1, cpow_sub (a + b) 1 ht1, cpow_one]
      field_simp
      ring
    have k1 : IntegrableOn (fun t : ℝ => f1 t - x * (f1 t * ((x : ℂ) + t)⁻¹)) (Ioi 0) :=
      i1.sub (j1.const_mul _)
    have k2 : IntegrableOn (fun t : ℝ => f2 t - x * (f2 t * ((x : ℂ) + t)⁻¹)) (Ioi 0) :=
      i2.sub (j2.const_mul _)
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_sub k1 (k2.const_mul _),
      integral_const_mul, integral_sub i1 (j1.const_mul _), integral_sub i2 (j2.const_mul _),
      integral_const_mul, integral_const_mul, m1, m2, s1, s2, hGa, hGb]
    have h3 := kerI_raise ha b hxs
    rw [h3]
    field_simp
    ring
  -- the identity theorem
  have a1 : AnalyticOnNhd ℂ (fun z : ℂ => ∫ t in Ioi (0 : ℝ),
      cexp (-t) * (t : ℂ) ^ (a + b) * kerV (-b) (-a) t * (z + t)⁻¹) slitPlane :=
    (differentiableOn_stieltjes hint).analyticOnNhd isOpen_slitPlane
  have a2 : AnalyticOnNhd ℂ (fun z : ℂ => Gamma (a + 1) * Gamma (b + 1) *
      (z⁻¹ * kerI (a + 1) (b + 1) z)) slitPlane := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) isOpen_slitPlane
    refine (DifferentiableAt.const_mul (DifferentiableAt.mul ?_ ?_) _).differentiableWithinAt
    · exact differentiableAt_inv (slitPlane_ne_zero hw)
    · exact (hasDerivAt_kerI ha1 (b + 1) hw).differentiableAt
  refine a1.eqOn_of_preconnected_of_frequently_eq a2 isPreconnected_slitPlane
    (z₀ := ((1 : ℝ) : ℂ)) (ofReal_mem_slitPlane.2 one_pos) ?_ hz
  have t1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] ((1 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : (1 : ℝ) < x := hx
    simp only [mem_compl_iff, mem_singleton_iff, ofReal_inj]
    exact hx1.ne'
  refine t1.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact pos x (one_pos.trans hx)

/-- **Remark 4.2**, the Stieltjes transform (DLMF 13.16.6): for real `ξ` and `|arg z| < π`
`e^{z/2} z^{3/4} W_{-3/4,iξ}(z) = z/|Γ(5/4+iξ)|² ∫₀^∞ e^{-t/2} W_{3/4,iξ}(t) t^{-1/4}/(z+t) dt`, and
the integral converges absolutely. -/
theorem N_stieltjes (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => cexp (-t / 2) * whitW (3 / 4) (I * ξ) t *
      (t : ℂ) ^ (-1 / 4 : ℂ) / (z + t)) (Ioi 0) ∧
    cexp (z / 2) * z ^ (3 / 4 : ℂ) * whitW (-3 / 4) (I * ξ) z =
      z / (‖Gamma (5 / 4 + I * ξ)‖ ^ 2 : ℝ) * ∫ t in Ioi (0 : ℝ),
        cexp (-t / 2) * whitW (3 / 4) (I * ξ) t * (t : ℂ) ^ (-1 / 4 : ℂ) / (z + t) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  obtain ⟨h1, h2⟩ := stieltjes_kerV (a := 1 / 4 + I * ξ) (b := 1 / 4 - I * ξ) (by simp) (by simp)
    (by simp; norm_num) hz
  have e : EqOn (fun t : ℝ => cexp (-t) * (t : ℂ) ^ (1 / 4 + I * ξ + (1 / 4 - I * ξ)) *
      kerV (-(1 / 4 - I * ξ)) (-(1 / 4 + I * ξ)) t * (z + t)⁻¹)
      (fun t : ℝ => cexp (-t / 2) * whitW (3 / 4) (I * ξ) t * (t : ℂ) ^ (-1 / 4 : ℂ) / (z + t))
      (Ioi 0) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
    simp only [whitW]
    rw [show (1 / 4 + I * ξ + (1 / 4 - I * ξ) : ℂ) = 3 / 4 + -1 / 4 by ring, cpow_add _ _ ht0,
      show cexp (-(t : ℂ)) = cexp (-t / 2) * cexp (-t / 2) by
        rw [← Complex.exp_add]; congr 1; ring,
      show (1 / 2 + I * ξ - 3 / 4 : ℂ) = -(1 / 4 - I * ξ) by ring,
      show (1 / 2 - I * ξ - 3 / 4 : ℂ) = -(1 / 4 + I * ξ) by ring]
    ring
  refine ⟨(integrableOn_div_add h1 hz).congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, h2, whitW,
    show (1 / 4 + I * ξ + 1 : ℂ) = 5 / 4 + I * ξ by ring,
    show (1 / 4 - I * ξ + 1 : ℂ) = 5 / 4 - I * ξ by ring,
    show (1 / 2 + I * ξ - -3 / 4 : ℂ) = 5 / 4 + I * ξ by ring,
    show (1 / 2 - I * ξ - -3 / 4 : ℂ) = 5 / 4 - I * ξ by ring, kerV_eq (by simp) _ hz]
  have hG : Gamma (5 / 4 + I * ξ) * Gamma (5 / 4 - I * ξ) =
      ((‖Gamma (5 / 4 + I * ξ)‖ ^ 2 : ℝ) : ℂ) := by
    have h3 := conj_Gamma_line (5 / 4) ξ
    push_cast at h3
    rw [← h3, mul_conj, normSq_eq_norm_sq]
  have hG0 : ((‖Gamma (5 / 4 + I * ξ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : Gamma (5 / 4 + I * ξ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 this)
  rw [hG, show (-3 / 4 : ℂ) = -(3 / 4) by ring, cpow_neg, show -z / 2 = -(z / 2) by ring,
    Complex.exp_neg]
  have hc : z ^ (3 / 4 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hz0]
  have he := Complex.exp_ne_zero (z / 2)
  generalize ((‖Gamma (5 / 4 + I * ξ)‖ ^ 2 : ℝ) : ℂ) = G at *
  field_simp

/-! ### The density is real and takes negative values -/

lemma conj_cpow_real {t : ℝ} (ht : 0 < t) (a : ℂ) :
    (starRingEnd ℂ) ((t : ℂ) ^ a) = (t : ℂ) ^ (starRingEnd ℂ) a := by
  have h := conj_cpow (t : ℂ) a (by rw [arg_ofReal_of_nonneg ht.le]; exact Real.pi_pos.ne)
  rw [conj_ofReal] at h
  rw [h, conj_conj]

/-- The conjugate of `V(a,b,x)` for `x > 0`. -/
lemma conj_kerI (a b : ℂ) {x : ℝ} (hx : 0 < x) :
    (starRingEnd ℂ) (kerI a b x) = kerI ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) x := by
  rw [kerI, kerI, map_mul, map_inv₀, Gamma_conj, ← integral_conj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have h1 : (0 : ℝ) < 1 + t / x := by positivity
  simp only [ker]
  rw [show (1 + (t : ℂ) / x) = ((1 + t / x : ℝ) : ℂ) by push_cast; ring, map_mul, map_mul,
    conj_cpow_real ht0, conj_cpow_real h1, ← ofReal_neg, ← ofReal_exp, conj_ofReal, map_sub,
    map_one, map_neg]

/-- `V(a,b,x) = V(b,a,x)` for `x > 0`: `Γ(a) Γ(b) V(a,b,x)` is the integral of
`r^{a-1} s^{b-1} e^{-r-s-rs/x}`. -/
lemma kerI_symm {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {x : ℝ} (hx : 0 < x) :
    kerI a b x = kerI b a x := by
  have hGa := Gamma_ne_zero_of_re_pos ha
  have hGb := Gamma_ne_zero_of_re_pos hb
  set F : ℂ → ℂ → ℝ → ℝ → ℂ := fun a b r s =>
    cexp (-r) * (r : ℂ) ^ (a - 1) * ((s : ℂ) ^ (b - 1) * cexp (-((1 + r / x : ℝ) * s))) with hF
  have key : ∀ {a b : ℂ}, 0 < b.re → ∫ r in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F a b r s =
      Gamma b * ∫ r in Ioi (0 : ℝ), ker a b x r := by
    intro a b hb
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    have h1 : (0 : ℝ) < 1 + r / x := by positivity
    simp only [hF]
    rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi hb h1, one_div,
      inv_cpow_ofReal_nonneg h1.le, ← cpow_neg, ker]
    push_cast
    ring
  have hint : Integrable (Function.uncurry (F a b))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 := integrableOn_ker ha 0 (z := 1) one_mem_slitPlane
    have h2 := integrableOn_ker hb 0 (z := 1) one_mem_slitPlane
    refine (h1.norm.mul_prod h2.norm).mono' ?_ ?_
    · rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      have c1 : ContinuousOn (fun q : ℝ × ℝ => (q.1 : ℂ) ^ (a - 1)) (Ioi 0 ×ˢ Ioi 0) :=
        ContinuousOn.cpow_const (by fun_prop) fun q hq => ofReal_mem_slitPlane.2 hq.1
      have c2 : ContinuousOn (fun q : ℝ × ℝ => (q.2 : ℂ) ^ (b - 1)) (Ioi 0 ×ˢ Ioi 0) :=
        ContinuousOn.cpow_const (by fun_prop) fun q hq => ofReal_mem_slitPlane.2 hq.2
      exact (ContinuousOn.mul (by fun_prop) c1).mul (c2.mul (by fun_prop))
    · rw [Measure.prod_restrict]
      refine (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun q hq => ?_
      have h3 : (0 : ℝ) < q.1 := hq.1
      have h4 : (0 : ℝ) < q.2 := hq.2
      have h5 : ‖cexp (-((1 + q.1 / x : ℝ) * q.2))‖ ≤ ‖cexp (-q.2)‖ := by
        rw [norm_exp, norm_exp, ← ofReal_mul, ← ofReal_neg, ← ofReal_neg, ofReal_re, ofReal_re]
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have : 0 < q.1 / x * q.2 := by positivity
        linarith
      simp only [Function.uncurry, hF, ker, neg_zero, cpow_zero, mul_one]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, mul_comm ‖(q.2 : ℂ) ^ (b - 1)‖]
      gcongr
  have h1 := integral_integral_swap hint
  have h2 : ∀ r s : ℝ, F a b r s = F b a s r := fun r s => by
    simp only [hF]
    have : cexp (-r) * cexp (-((1 + r / x : ℝ) * s)) = cexp (-s) * cexp (-((1 + s / x : ℝ) * r)) :=
      by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (r : ℂ) ^ (a - 1) * (s : ℂ) ^ (b - 1) * this
  simp only [h2] at h1
  simp only [← h2] at h1
  rw [key hb] at h1
  simp only [h2] at h1
  rw [key ha] at h1
  rw [kerI, kerI, inv_mul_eq_iff_eq_mul₀ hGa, mul_left_comm, eq_inv_mul_iff_mul_eq₀ hGb, h1]

/-- `V(a,b,x) = V(b,a,x)` for `x > 0` and `Re a, Re b > -1`. -/
lemma kerV_symm {a b : ℂ} (ha : -1 < a.re) (hb : -1 < b.re) {x : ℝ} (hx : 0 < x) :
    kerV a b x = kerV b a x := by
  have hxs : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
  have ha1 : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have hb1 : 0 < (b + 1).re := by rw [add_re, one_re]; linarith
  have hb2 : 0 < (b + 1 + 1).re := by rw [add_re, one_re]; linarith
  have hb3 : -1 < (b + 1).re := by linarith
  rw [kerV_lower ha b hxs, kerV_raise ha (b + 1) hxs, kerV_raise hb a hxs, kerV_lower hb3 a hxs,
    kerV_eq ha1 _ hxs, kerV_eq ha1 _ hxs, kerV_eq hb1 _ hxs, kerV_eq hb2 _ hxs,
    kerI_symm ha1 hb1 hx, kerI_symm ha1 hb2 hx]

/-- For real `κ < 3/2`, real `ξ` and `t > 0` the value `W_{κ,iξ}(t)` is real. -/
theorem conj_whitW {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    (starRingEnd ℂ) (whitW κ (I * ξ) t) = whitW κ (I * ξ) t := by
  have h1 : (starRingEnd ℂ) (1 / 2 + I * ξ - κ) = 1 / 2 - I * ξ - κ := by
    simp [map_ofNat]; ring
  have h2 : (starRingEnd ℂ) (1 / 2 - I * ξ - κ) = 1 / 2 + I * ξ - κ := by
    simp [map_ofNat]
  have r1 : -1 < (1 / 2 + I * ξ - κ : ℂ).re := by simp; linarith
  have r2 : -1 < (1 / 2 - I * ξ - κ : ℂ).re := by simp; linarith
  have h3 : (starRingEnd ℂ) (kerV (1 / 2 + I * ξ - κ) (1 / 2 - I * ξ - κ) t) =
      kerV (1 / 2 - I * ξ - κ) (1 / 2 + I * ξ - κ) t := by
    rw [kerV, kerV, map_add, map_mul, map_div₀, conj_ofReal, conj_kerI _ _ ht, conj_kerI _ _ ht,
      map_add, map_add, map_one, h1, h2]
  rw [whitW, map_mul, map_mul, h3, conj_cpow_real ht, conj_ofReal, kerV_symm r2 r1 ht,
    show (-(t : ℂ) / 2) = ((-t / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, conj_ofReal]

/-- **Remark 4.2**: the density `e^{-t/2} W_{3/4,iξ}(t) t^{-1/4}` of this transform takes negative
values for every real `ξ`: at some `t > 0` its value is a negative real number. As in the paper, the
reason is that the Mellin transform of Lemma 4.1 at `u = -3/8` has the value
`|Γ(1/8+iξ)|²/Γ(-1/8) < 0`. For `ξ ≠ 0` see also `density_oscillates`. -/
theorem density_neg (ξ : ℝ) : ∃ t r : ℝ, 0 < t ∧ r < 0 ∧
    cexp (-t / 2) * whitW (3 / 4) (I * ξ) t * (t : ℂ) ^ (-1 / 4 : ℂ) = r := by
  suffices h : ∃ t : ℝ, 0 < t ∧
      (cexp (-t / 2) * whitW (3 / 4) (I * ξ) t * (t : ℂ) ^ (-1 / 4 : ℂ)).re < 0 by
    obtain ⟨t, ht, h1⟩ := h
    refine ⟨t, _, ht, h1, (conj_eq_iff_re.1 ?_).symm⟩
    have h2 := conj_whitW (κ := 3 / 4) (by norm_num) ξ ht
    push_cast at h2
    rw [map_mul, map_mul, h2, conj_cpow_real ht,
      show (-(t : ℂ) / 2) = ((-t / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, conj_ofReal,
      show (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring, conj_ofReal]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := gn_eq_mellin 1 ξ (u := ((-3 / 8 : ℝ) : ℂ)) (by norm_num)
  rw [show ((kap 1 : ℝ) : ℂ) = 3 / 4 by rw [kap_pos one_pos]; push_cast; ring] at h1 h2
  have h3 : 0 ≤ (gn 1 ξ ((-3 / 8 : ℝ) : ℂ)).re := by
    rw [h2, ← reCLM_apply, ← reCLM.integral_comp_comm h1]
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have ht1 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have h4 : cexp (-t / 2) * whitW (3 / 4) (I * ξ) t * (t : ℂ) ^ (((-3 / 8 : ℝ) : ℂ) - 1) =
        ((t ^ (-9 / 8 : ℝ) : ℝ) : ℂ) *
          (cexp (-t / 2) * whitW (3 / 4) (I * ξ) t * (t : ℂ) ^ (-1 / 4 : ℂ)) := by
      rw [show (((-3 / 8 : ℝ) : ℂ) - 1) = ((-9 / 8 : ℝ) : ℂ) + -1 / 4 by push_cast; ring,
        cpow_add _ _ ht1, ofReal_cpow ht0.le]
      ring
    rw [h4, reCLM_apply, re_ofReal_mul]
    exact mul_nonneg (Real.rpow_nonneg ht0.le _) (hcon t ht0)
  have h5 : gn 1 ξ ((-3 / 8 : ℝ) : ℂ) =
      ((‖Gamma (1 / 8 + I * ξ)‖ ^ 2 / Real.Gamma (-1 / 8) : ℝ) : ℂ) := by
    have h6 := conj_Gamma_line (1 / 8) ξ
    push_cast at h6
    rw [gn, kap_pos one_pos, ofReal_div (‖_‖ ^ 2), ← normSq_eq_norm_sq, ← mul_conj, h6,
      ← Gamma_ofReal,
      show ((-3 / 8 : ℝ) : ℂ) + 1 / 2 + I * ξ = 1 / 8 + I * ξ by push_cast; ring,
      show ((-3 / 8 : ℝ) : ℂ) + 1 / 2 - I * ξ = 1 / 8 - I * ξ by push_cast; ring,
      show ((-3 / 8 : ℝ) : ℂ) + 1 - (3 / 4 : ℝ) = (-1 / 8 : ℝ) by push_cast; ring]
  have h7 : Real.Gamma (-1 / 8) < 0 := by
    have h8 := Real.Gamma_add_one (s := -1 / 8) (by norm_num)
    have h9 : 0 < Real.Gamma (-1 / 8 + 1) := Real.Gamma_pos_of_pos (by norm_num)
    linarith
  rw [h5, ofReal_re] at h3
  have h10 : 0 < ‖Gamma (1 / 8 + I * ξ)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp))) 2
  exact absurd h3 (not_le.2 (div_neg_of_pos_of_neg h10 h7))

/-! ### The density near `t = 0` -/

/-- `t^b V(a,b,t) → Γ(a-b)/Γ(a)` for `t ↓ 0`, `Re a > 0` and `Re b ≤ 0`. -/
lemma tendsto_kerI_zero {a b : ℂ} (ha : 0 < a.re) (hb : b.re ≤ 0) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ (-b) * kerI a b t) (𝓝[>] 0)
      (𝓝 ((Gamma a)⁻¹ * Gamma (a - b))) := by
  have hab : 0 < (a - b).re := by rw [sub_re]; linarith
  have e : ∀ t ∈ Ioi (0 : ℝ), (Gamma a)⁻¹ * ∫ s in Ioi (0 : ℝ),
      cexp (-s) * (s : ℂ) ^ (a - 1) * ((t + s : ℝ) : ℂ) ^ (-b) =
        (t : ℂ) ^ (-b) * kerI a b t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [kerI, mul_left_comm, ← integral_const_mul ((t : ℂ) ^ (-b))]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (0 : ℝ) < s := hs
    have h1 : (0 : ℝ) ≤ 1 + s / t := by positivity
    simp only [ker]
    rw [show (t + s : ℝ) = t * (1 + s / t) by field_simp, ofReal_mul,
      mul_cpow_ofReal_nonneg ht0.le h1]
    push_cast
    ring
  have e' : ∀ᶠ t : ℝ in 𝓝[>] 0, (Gamma a)⁻¹ * ∫ s in Ioi (0 : ℝ),
      cexp (-s) * (s : ℂ) ^ (a - 1) * ((t + s : ℝ) : ℂ) ^ (-b) =
        (t : ℂ) ^ (-b) * kerI a b t := by
    filter_upwards [self_mem_nhdsWithin] with t ht using e t ht
  refine Tendsto.congr' e' (Tendsto.const_mul _ ?_)
  have h1 : Gamma (a - b) =
      ∫ s in Ioi (0 : ℝ), cexp (-s) * (s : ℂ) ^ (a - 1) * (s : ℂ) ^ (-b) := by
    rw [Gamma_eq_integral hab, GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
    rw [show a - b - 1 = a - 1 + -b by ring, cpow_add _ _ hs0, ofReal_exp, ofReal_neg]
    ring
  rw [h1]
  have hbd : Integrable (fun s : ℝ => ‖ker a b 1 s‖) (volume.restrict (Ioi 0)) :=
    (integrableOn_ker ha b one_mem_slitPlane).norm
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbd ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (ContinuousOn.mul (by fun_prop) ?_).mul ?_
    · exact ContinuousOn.cpow_const (by fun_prop) fun s hs => ofReal_mem_slitPlane.2 hs
    · refine ContinuousOn.cpow_const (by fun_prop) fun s hs => ofReal_mem_slitPlane.2 ?_
      have hs0 : (0 : ℝ) < s := hs
      positivity
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    have hs0 : (0 : ℝ) < s := hs
    have ht0 : (0 : ℝ) < t := ht.1
    have h2 : (1 + (s : ℂ) / 1) = ((1 + s : ℝ) : ℂ) := by push_cast; ring
    rw [ker, h2, norm_mul, norm_mul (cexp _ * _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith), norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith [ht.2]) (by rw [neg_re]; linarith)
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    refine Tendsto.const_mul _ ?_
    have h2 : ContinuousAt (fun t : ℝ => ((t + s : ℝ) : ℂ) ^ (-b)) 0 := by
      have h3 : ((0 + s : ℝ) : ℂ) ∈ slitPlane := by
        rw [zero_add]; exact ofReal_mem_slitPlane.2 hs
      exact ContinuousAt.cpow (f := fun t : ℝ => ((t + s : ℝ) : ℂ)) (by fun_prop)
        continuousAt_const h3
    have h3 := h2.tendsto
    rw [zero_add] at h3
    exact h3.mono_left nhdsWithin_le_nhds

/-- `(a-b) V(a,b,z) = a V(a+1,b,z) - b V(a,b+1,z)`. -/
lemma kerV_sub {a : ℂ} (ha : -1 < a.re) (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    (a - b) * kerV a b z = a * kerV (a + 1) b z - b * kerV a (b + 1) z := by
  linear_combination a * kerV_raise ha b hz - b * kerV_lower ha b hz

/-- **Remark 4.2**, the density near `t = 0`: for `ξ ≠ 0` it is
`t^{1/4} (ρ cos(ξ log t + θ) + o(1))` for `t ↓ 0`, with `ρ = |Γ(1+2iξ)/Γ(-1/4+iξ)|/ξ ≠ 0`. -/
theorem density_oscillates {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖Gamma (1 + 2 * I * ξ) / Gamma (-1 / 4 + I * ξ)‖ / ξ ≠ 0 ∧
    ∃ (θ : ℝ) (r : ℝ → ℝ), Tendsto r (𝓝[>] 0) (𝓝 0) ∧ ∀ t : ℝ, 0 < t →
      cexp (-t / 2) * whitW (3 / 4) (I * ξ) t * (t : ℂ) ^ (-1 / 4 : ℂ) =
        ((t ^ (1 / 4 : ℝ) * (‖Gamma (1 + 2 * I * ξ) / Gamma (-1 / 4 + I * ξ)‖ / ξ *
          Real.cos (ξ * Real.log t + θ) + r t) : ℝ) : ℂ) := by
  set D : ℂ := Gamma (1 + 2 * I * ξ) / Gamma (-1 / 4 + I * ξ) with hD
  have hξ' : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  have g0 : (-1 / 4 + I * ξ : ℂ) ≠ 0 := fun h => by
    exact hξ (by simpa using congr_arg im h)
  have g1 : Gamma (3 / 4 + I * ξ) = (-1 / 4 + I * ξ) * Gamma (-1 / 4 + I * ξ) := by
    rw [← Gamma_add_one _ g0]; congr 1; ring
  have g2 : Gamma (3 / 4 + I * ξ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have g3 : Gamma (-1 / 4 + I * ξ) ≠ 0 := by rw [g1] at g2; exact right_ne_zero_of_mul g2
  have g4 : Gamma (1 + 2 * I * ξ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have hD0 : D ≠ 0 := div_ne_zero g4 g3
  refine ⟨div_ne_zero (norm_ne_zero_iff.2 hD0) hξ, ?_⟩
  -- `E(t) → D`
  set E : ℝ → ℂ := fun t => cexp (-t) * ((-1 / 4 + I * ξ) *
    ((t : ℂ) ^ (-(-1 / 4 - I * ξ)) * kerI (3 / 4 + I * ξ) (-1 / 4 - I * ξ) t)) with hE
  have hE1 : Tendsto E (𝓝[>] 0) (𝓝 D) := by
    have h1 := (tendsto_kerI_zero (a := 3 / 4 + I * ξ) (b := -1 / 4 - I * ξ) (by simp)
      (by simp; norm_num)).const_mul (-1 / 4 + I * ξ : ℂ)
    have h2 : Tendsto (fun t : ℝ => cexp (-t)) (𝓝[>] 0) (𝓝 1) := by
      have h3 : Continuous fun t : ℝ => cexp (-t) := by fun_prop
      have h4 := h3.tendsto 0
      simp only [ofReal_zero, neg_zero, Complex.exp_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have h5 := h2.mul h1
    rw [one_mul, show (3 / 4 + I * ξ - (-1 / 4 - I * ξ) : ℂ) = 1 + 2 * I * ξ by ring, g1] at h5
    rw [hD]
    convert h5 using 2
    rw [mul_inv, ← mul_assoc, mul_inv_cancel_left₀ g0, div_eq_mul_inv, mul_comm]
  refine ⟨Real.pi / 2 - arg D, fun t => ((E t - D) * (t : ℂ) ^ (-(I * ξ))).im / ξ, ?_, ?_⟩
  · have h1 : Tendsto (fun t => ‖E t - D‖ / |ξ|) (𝓝[>] 0) (𝓝 0) := by
      have := ((hE1.sub_const D).norm).div_const |ξ|
      simpa using this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
    refine div_le_div_of_nonneg_right ((abs_im_le_norm _).trans (le_of_eq ?_)) (abs_nonneg _)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
    simp
  · intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hts : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 ht
    have r1 : -1 < (-1 / 4 + I * ξ : ℂ).re := by simp; norm_num
    have r2 : -1 < (-1 / 4 - I * ξ + 1 : ℂ).re := by simp; norm_num
    have r3 : 0 < (3 / 4 + I * ξ : ℂ).re := by simp
    have r4 : 0 < (3 / 4 - I * ξ : ℂ).re := by simp
    -- `D t^{-iξ}` in polar form
    have h1 : (D * (t : ℂ) ^ (-(I * ξ))).im / ξ =
        ‖D‖ / ξ * Real.cos (ξ * Real.log t + (Real.pi / 2 - arg D)) := by
      have h2 : D * (t : ℂ) ^ (-(I * ξ)) =
          (‖D‖ : ℂ) * cexp (((arg D - ξ * Real.log t : ℝ) : ℂ) * I) := by
        rw [cpow_def_of_ne_zero ht0, ← ofReal_log ht.le]
        nth_rewrite 1 [← norm_mul_exp_arg_mul_I D]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [h2, im_ofReal_mul, exp_ofReal_mul_I_im,
        show ξ * Real.log t + (Real.pi / 2 - arg D) = Real.pi / 2 - (arg D - ξ * Real.log t) by
          ring, Real.cos_pi_div_two_sub]
      ring
    -- the relation and the symmetry of `V`
    have s1 := kerV_sub r1 (-1 / 4 - I * ξ) hts
    rw [kerV_symm r1 r2 ht, show (-1 / 4 + I * ξ + 1 : ℂ) = 3 / 4 + I * ξ by ring,
      show (-1 / 4 - I * ξ + 1 : ℂ) = 3 / 4 - I * ξ by ring, kerV_eq r3 _ hts,
      kerV_eq r4 _ hts] at s1
    have c1 : (starRingEnd ℂ) (3 / 4 + I * ξ) = 3 / 4 - I * ξ := by
      simp [map_ofNat]; ring
    have c2 : (starRingEnd ℂ) (-1 / 4 - I * ξ) = -1 / 4 + I * ξ := by
      simp [map_ofNat]
    have c3 : (starRingEnd ℂ) (-1 / 4 + I * ξ) = -1 / 4 - I * ξ := by
      simp [map_ofNat]; ring
    have s2 : (starRingEnd ℂ) ((-1 / 4 + I * ξ) * kerI (3 / 4 + I * ξ) (-1 / 4 - I * ξ) t) =
        (-1 / 4 - I * ξ) * kerI (3 / 4 - I * ξ) (-1 / 4 + I * ξ) t := by
      rw [map_mul, conj_kerI _ _ ht, c1, c2, c3]
    rw [← s2, sub_conj] at s1
    set Y : ℂ := (-1 / 4 + I * ξ) * kerI (3 / 4 + I * ξ) (-1 / 4 - I * ξ) t with hY
    have s3 : kerV (-1 / 4 + I * ξ) (-1 / 4 - I * ξ) t = ((Y.im / ξ : ℝ) : ℂ) := by
      push_cast
      rw [eq_div_iff hξ']
      have h2 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
      refine mul_left_cancel₀ h2 ?_
      push_cast at s1
      linear_combination s1
    have s4 : E t * (t : ℂ) ^ (-(I * ξ)) = ((Real.exp (-t) * t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Y := by
      rw [hE, hY, ofReal_mul, ofReal_exp, ofReal_cpow ht.le]
      simp only
      rw [show -(-1 / 4 - I * ξ : ℂ) = ((1 / 4 : ℝ) : ℂ) + I * ξ by push_cast; ring,
        cpow_add _ _ ht0, cpow_neg _ (I * ξ)]
      have h2 : (t : ℂ) ^ (I * ξ) ≠ 0 := by simp [cpow_eq_zero_iff, ht0]
      field_simp
      push_cast
      ring
    rw [← h1, ← add_div, ← add_im, ← add_mul, add_sub_cancel, s4, im_ofReal_mul, whitW,
      show (1 / 2 + I * ξ - 3 / 4 : ℂ) = -1 / 4 + I * ξ by ring,
      show (1 / 2 - I * ξ - 3 / 4 : ℂ) = -1 / 4 - I * ξ by ring, s3]
    have h2 : (t : ℂ) ^ (3 / 4 : ℂ) * (t : ℂ) ^ (-1 / 4 : ℂ) =
        ((t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((t ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht.le, ← cpow_add _ _ ht0, ← cpow_add _ _ ht0]
      congr 1; push_cast; ring
    have h3 : cexp (-t / 2) * cexp (-t / 2) = ((Real.exp (-t) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, ofReal_exp]; congr 1; push_cast; ring
    push_cast at h2 h3 ⊢
    linear_combination (cexp (-t / 2) * cexp (-t / 2) * (Y.im / ξ : ℂ)) * h2 +
      ((t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Y.im / ξ : ℂ) * h3

end NAKFractions
