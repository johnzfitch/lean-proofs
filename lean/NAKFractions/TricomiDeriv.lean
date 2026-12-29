/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Section 4: the function
`V(a,b,z) = z^a U(a, 1+a-b, z)` of `Tricomi.lean` is analytic on the cut plane, with
`V' = (ab/z²) V(a+1,b+1)`, and tends to `1` as `|z| → ∞` in `Re z > 0`.
-/
import NAKFractions.Tricomi

namespace NAKFractions

open MeasureTheory Set Filter Topology Complex

/-- `d/dz V(a,b,z) = (ab/z²) V(a+1,b+1,z)` for the integral, `Re a > 0`. -/
lemma hasDerivAt_kerI {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (kerI a b) (a * b / z ^ 2 * kerI (a + 1) (b + 1) z) z := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have ha1 : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have hG : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  obtain ⟨L, δ, hL, hδ, h⟩ := exists_ball hz
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun z t => ker a b z t) (F' := fun z t => b / z ^ 2 * ker (a + 1) (b + 1) z t)
    (x₀ := z) (s := Metric.ball z δ)
    (bound := fun t => ‖b‖ / δ ^ 2 * (cpowC L (b + 1) * major (a + 1).re |(b + 1).re| t))
    (Metric.ball_mem_nhds z hδ) ?_ (integrableOn_ker ha b hz)
    ((integrableOn_ker ha1 (b + 1) hz).const_mul _).1 ?_
    (((integrableOn_major ha1 (abs_nonneg _)).const_mul _).const_mul _) ?_
  · refine (key.2.const_mul (Gamma a)⁻¹).congr_deriv ?_
    rw [integral_const_mul, kerI, Gamma_add_one _ ha0]
    field_simp
  · filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
    exact (continuousOn_ker a b (h w hw).1).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht w hw => ?_
    obtain ⟨hw1, hw2, hw3⟩ := h w hw
    obtain ⟨h1, h2⟩ := hw3 t (le_of_lt ht)
    have h3 := norm_ker_le (a + 1) (b + 1) w hL ht h1 h2
    rw [norm_mul, norm_div, norm_pow]
    have h4 : ‖b‖ / ‖w‖ ^ 2 ≤ ‖b‖ / δ ^ 2 :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by gcongr)
    exact mul_le_mul h4 h3 (norm_nonneg _) (by positivity)
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht w hw => ?_
    have hw1 := (h w hw).1
    have hw0 : w ≠ 0 := slitPlane_ne_zero hw1
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
    have d1 : HasDerivAt (fun w : ℂ => 1 + (t : ℂ) / w) (-(t : ℂ) / w ^ 2) w := by
      have := ((hasDerivAt_inv hw0).const_mul (t : ℂ)).const_add 1
      refine this.congr_deriv ?_
      ring
    have d2 := (d1.cpow_const (c := -b) (one_add_div_mem hw1 (le_of_lt ht))).const_mul
      (cexp (-t) * (t : ℂ) ^ (a - 1))
    refine d2.congr_deriv ?_
    rw [ker, show a + 1 - 1 = a - 1 + 1 by ring, cpow_add _ _ ht0, cpow_one,
      show -(b + 1) = -b - 1 by ring]
    ring

/-- `d/dz V(a,b,z) = (ab/z²) V(a+1,b+1,z)` for `Re a > -1`. -/
theorem hasDerivAt_kerV {a : ℂ} (ha : -1 < a.re) (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (kerV a b) (a * b / z ^ 2 * kerV (a + 1) (b + 1) z) z := by
  have h : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have h1 := hasDerivAt_kerI h b hz
  have h2 := hasDerivAt_kerI h (b + 1) hz
  have h3 : HasDerivAt (fun z : ℂ => b / z) (-b / z ^ 2) z := by
    refine ((hasDerivAt_inv hz0).const_mul b).congr_deriv ?_
    ring
  refine (h1.add (h3.mul h2)).congr_deriv ?_
  rw [kerV_eq h _ hz, kerI_raise h (b + 1) hz]
  field_simp
  ring

/-- `V(a,b,z) → 1` as `|z| → ∞` in the half plane `Re z > 0`, for the integral. -/
lemma tendsto_kerI {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    Tendsto (kerI a b) (Bornology.cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}) (𝓝 1) := by
  have hG : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have h1 : (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-t) * (t : ℂ) ^ (a - 1) = 1 := by
    have h2 := Gamma_eq_integral ha
    rw [GammaIntegral] at h2
    simp only [ofReal_exp, ofReal_neg] at h2
    rw [← h2, inv_mul_cancel₀ hG]
  rw [← comap_norm_atTop, ← h1]
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => cpowC 1 b * major a.re |b.re| t) ?_ ?_
    ((integrableOn_major ha (abs_nonneg _)).const_mul _) ?_
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    exact (continuousOn_ker a b (Or.inl hz)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [mem_inf_of_right (mem_principal_self {z : ℂ | 0 < z.re}),
      mem_inf_of_left (preimage_mem_comap (eventually_ge_atTop 1))] with z hz hz1
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have hz0 : 0 < z.re := hz
    have hz2 : 1 ≤ ‖z‖ := hz1
    have ht0 : (0 : ℝ) < t := ht
    refine norm_ker_le a b z le_rfl ht ?_ ?_
    · rw [inv_one]
      refine le_trans ?_ (re_le_norm _)
      have h2 : ((t : ℂ) / z).re = t * z.re / normSq z := by
        rw [div_re, ofReal_re, ofReal_im]; ring
      rw [add_re, one_re, h2]
      have := div_nonneg (mul_pos ht0 hz0).le (normSq_nonneg z)
      linarith
    · refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_div, norm_real, Real.norm_of_nonneg ht0.le, one_mul]
      have := div_le_self ht0.le hz2
      linarith
  · refine Eventually.of_forall fun t => ?_
    have h2 : Tendsto (fun z : ℂ => 1 + (t : ℂ) / z) (comap norm atTop ⊓ 𝓟 {z | 0 < z.re})
        (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h3 := (tendsto_inv₀_cobounded (α := ℂ)).const_mul (t : ℂ)
      rw [mul_zero, ← comap_norm_atTop] at h3
      exact h3.mono_left inf_le_left
    rw [add_zero] at h2
    have h3 := (h2.cpow (tendsto_const_nhds (x := -b)) (Or.inl (by simp))).const_mul
      (cexp (-t) * (t : ℂ) ^ (a - 1))
    simpa [ker] using h3

/-- `V(a,b,z) → 1` as `|z| → ∞` in the half plane `Re z > 0`, for `Re a > -1`. -/
theorem tendsto_kerV {a : ℂ} (ha : -1 < a.re) (b : ℂ) :
    Tendsto (kerV a b) (Bornology.cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}) (𝓝 1) := by
  have h : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have h1 := ((tendsto_inv₀_cobounded (α := ℂ)).const_mul b).mono_left
    (inf_le_left (b := 𝓟 {z : ℂ | 0 < z.re}))
  have h2 := (tendsto_kerI h b).add (h1.mul (tendsto_kerI h (b + 1)))
  rw [mul_zero, zero_mul, add_zero] at h2
  exact h2

/-- In every half plane `±Im z > η` there is a point with `Re z > 0` and `V(a,b,z) ≠ 0`. -/
lemma exists_kerV_ne_zero {a : ℂ} (ha : -1 < a.re) (b : ℂ) (η : ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : ∃ z : ℂ, 0 < z.re ∧ η < σ * z.im ∧ kerV a b z ≠ 0 := by
  have h0 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have h1 : Tendsto (fun x : ℝ => (x : ℂ) * (1 + σ * I)) atTop
      (Bornology.cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}) := by
    refine tendsto_inf.2 ⟨?_, ?_⟩
    · rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun x => ?_) tendsto_id
      have := re_le_norm ((x : ℂ) * (1 + σ * I))
      simpa using this
    · rw [tendsto_principal]
      filter_upwards [eventually_gt_atTop 0] with x hx
      simpa using hx
  have h2 := ((tendsto_kerV ha b).comp h1).eventually_ne one_ne_zero
  obtain ⟨x, h3, h4, h5⟩ :=
    (h2.and ((eventually_gt_atTop 0).and (eventually_gt_atTop η))).exists
  refine ⟨(x : ℂ) * (1 + σ * I), by simpa using h4, ?_, h3⟩
  have h6 : σ * ((x : ℂ) * (1 + σ * I)).im = x := by
    simp only [mul_im, add_im, one_im, ofReal_re, ofReal_im, I_re, I_im, add_re, one_re, mul_re]
    linear_combination x * h0
  rw [h6]
  exact h5

end NAKFractions
