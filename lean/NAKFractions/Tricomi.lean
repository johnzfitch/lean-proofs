/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Section 4: the function
`V(a,b,z) = z^a U(a, 1+a-b, z)` on the plane cut along `(-∞, 0]`, where `U` is Tricomi's function.
Mathlib has neither `U` nor the Whittaker functions.

For `Re a > 0` the definition is the integral
`V(a,b,z) = Γ(a)⁻¹ ∫₀^∞ e^{-t} t^{a-1} (1 + t/z)^{-b} dt` (DLMF 13.4.4) that the paper uses in the
proof of Theorem 4.2. One integration by parts gives `V(a,b) = V(a+1,b) + (b/z) V(a+1,b+1)`, and the
right side defines the continuation to `Re a > -1`, which covers all parameters of the theorem. The
file proves the two contiguous relations and the three-term recurrence.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace NAKFractions

open MeasureTheory Set Filter Topology Complex

/-! ### Bounds for the kernel -/

/-- `Re (1 + t/z) > 0` or `Im (1 + t/z) ≠ 0` for `z` off the cut and `t ≥ 0`. -/
lemma one_add_div_mem {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    1 + t / z ∈ slitPlane := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hn : 0 < normSq z := normSq_pos.2 hz0
  have h1 : ((t : ℂ) / z).re = t * z.re / normSq z := by
    rw [div_re, ofReal_re, ofReal_im]; ring
  have h2 : ((t : ℂ) / z).im = -(t * z.im / normSq z) := by
    rw [div_im, ofReal_re, ofReal_im]; ring
  rw [mem_slitPlane_iff, add_re, add_im, one_re, one_im, h1, h2, zero_add]
  rw [mem_slitPlane_iff] at hz
  by_cases him : z.im = 0
  · left
    have h3 : 0 < z.re := by
      rcases hz with h | h
      · exact h
      · exact absurd him h
    positivity
  · rcases ht.eq_or_lt with h0 | h0
    · left; rw [← h0]; norm_num
    · right
      rw [neg_ne_zero]
      exact div_ne_zero (mul_ne_zero h0.ne' him) hn.ne'

/-- The constant in the bound for `(1 + t/z)^{-b}`. -/
noncomputable def cpowC (L : ℝ) (b : ℂ) : ℝ := Real.exp (Real.pi * |b.im|) * L ^ |b.re|

lemma cpowC_nonneg {L : ℝ} (hL : 1 ≤ L) (b : ℂ) : 0 ≤ cpowC L b :=
  mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (by linarith) _)

lemma norm_cpow_neg_le {L t : ℝ} (hL : 1 ≤ L) (ht : 0 ≤ t) {w : ℂ} (h1 : L⁻¹ ≤ ‖w‖)
    (h2 : ‖w‖ ≤ L * (1 + t)) (b : ℂ) : ‖w ^ (-b)‖ ≤ cpowC L b * (1 + t) ^ |b.re| := by
  have hL0 : 0 < L := by linarith
  have hw : 0 < ‖w‖ := lt_of_lt_of_le (inv_pos.2 hL0) h1
  have hs : 0 ≤ |b.re| := abs_nonneg _
  have h3 : ‖w‖ ^ (-b).re ≤ L ^ |b.re| * (1 + t) ^ |b.re| := by
    rw [neg_re, ← Real.mul_rpow hL0.le (by linarith)]
    rcases le_total 0 b.re with hb | hb
    · rw [abs_of_nonneg hb, Real.rpow_neg hw.le, ← Real.inv_rpow hw.le]
      refine Real.rpow_le_rpow (inv_nonneg.2 hw.le) ?_ hb
      have h4 : ‖w‖⁻¹ ≤ L := inv_le_of_inv_le₀ hL0 h1
      nlinarith
    · rw [abs_of_nonpos hb]
      exact Real.rpow_le_rpow hw.le h2 (by linarith)
  have h4 : (Real.exp (arg w * (-b).im))⁻¹ ≤ Real.exp (Real.pi * |b.im|) := by
    rw [← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    rw [neg_im, mul_neg, neg_neg]
    calc arg w * b.im ≤ |arg w * b.im| := le_abs_self _
      _ = |arg w| * |b.im| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (abs_arg_le_pi w) (abs_nonneg _)
  refine (norm_cpow_le w (-b)).trans ?_
  rw [div_eq_mul_inv, cpowC]
  calc _ ≤ (L ^ |b.re| * (1 + t) ^ |b.re|) * Real.exp (Real.pi * |b.im|) :=
        mul_le_mul h3 h4 (by positivity) (by positivity)
    _ = _ := by ring

/-- Near a point off the cut, `1 + t/z` is bounded below, and above by a multiple of `1 + t`. -/
lemma exists_ball {z₀ : ℂ} (hz₀ : z₀ ∈ slitPlane) :
    ∃ L δ : ℝ, 1 ≤ L ∧ 0 < δ ∧ ∀ z ∈ Metric.ball z₀ δ, z ∈ slitPlane ∧ δ ≤ ‖z‖ ∧
      ∀ t : ℝ, 0 ≤ t → L⁻¹ ≤ ‖1 + t / z‖ ∧ ‖1 + t / z‖ ≤ L * (1 + t) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_slitPlane z₀ hz₀
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε
  have key : ∀ z ∈ Metric.ball z₀ δ, ∀ t : ℝ, 0 ≤ t → δ ≤ ‖z + t‖ := by
    intro z hz t ht
    by_contra h
    have h1 : (-(t : ℂ)) ∈ Metric.ball z₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have h2 : (-(t : ℂ)) - z₀ = -(z + t) + (z - z₀) := by ring
      rw [h2]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_neg]
      linarith [not_le.1 h]
    have h3 := mem_slitPlane_iff.1 (hball h1)
    simp only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, ne_eq, not_true_eq_false,
      or_false] at h3
    linarith
  set R := ‖z₀‖ + δ with hR
  have hR0 : 0 < R := by positivity
  refine ⟨max (R / δ) (1 + 1 / δ), δ, le_max_of_le_right (by
    have : 0 < 1 / δ := by positivity
    linarith), hδ0, fun z hz => ?_⟩
  have hz1 : δ ≤ ‖z‖ := by simpa using key z hz 0 le_rfl
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hδ0 hz1
  have hzs : z ∈ slitPlane := hball (Metric.ball_subset_ball (by linarith) hz)
  refine ⟨hzs, hz1, fun t ht => ⟨?_, ?_⟩⟩
  · have h1 : ‖1 + t / z‖ = ‖z + t‖ / ‖z‖ := by
      rw [← norm_div]; congr 1
      have := norm_pos_iff.1 hz0
      field_simp
    have h2 : ‖z‖ ≤ R := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have := norm_sub_norm_le z z₀
      linarith
    have h3 : (max (R / δ) (1 + 1 / δ))⁻¹ ≤ (R / δ)⁻¹ :=
      inv_anti₀ (by positivity) (le_max_left _ _)
    refine h3.trans ?_
    rw [h1, inv_div]
    exact div_le_div₀ (norm_nonneg _) (key z hz t ht) hz0 h2
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div, norm_real, Real.norm_of_nonneg ht]
    have h1 : t / ‖z‖ ≤ t / δ := div_le_div_of_nonneg_left ht hδ0 hz1
    have h2 : 1 + t / δ ≤ (1 + 1 / δ) * (1 + t) := by
      have h3 : 0 < 1 / δ := by positivity
      have h4 : t / δ = 1 / δ * t := by ring
      rw [h4]
      nlinarith
    refine (by linarith : 1 + t / ‖z‖ ≤ (1 + 1 / δ) * (1 + t)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- The majorant `e^{-t} t^{σ-1} (1+t)^M`. -/
noncomputable def major (σ M t : ℝ) : ℝ := Real.exp (-t) * t ^ (σ - 1) * (1 + t) ^ M

lemma integrableOn_major {σ M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M) :
    IntegrableOn (major σ M) (Ioi 0) := by
  have h1 := Real.GammaIntegral_convergent hσ
  have h2 := Real.GammaIntegral_convergent (s := σ + M) (by linarith)
  refine Integrable.mono' ((h1.add h2).const_mul (2 ^ M)) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((Real.continuous_exp.comp continuous_neg).continuousOn.mul ?_).mul ?_
    · exact continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)
    · exact (continuousOn_const.add continuousOn_id).rpow_const fun t _ => Or.inr hM
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    rw [major, Real.norm_of_nonneg (by positivity)]
    have h3 : (1 + t) ^ M ≤ 2 ^ M * (1 + t ^ M) := by
      have h4 : 0 ≤ t ^ M := by positivity
      rcases le_total t 1 with h | h
      · calc (1 + t) ^ M ≤ 2 ^ M := Real.rpow_le_rpow (by linarith) (by linarith) hM
          _ ≤ 2 ^ M * (1 + t ^ M) := le_mul_of_one_le_right (by positivity) (by linarith)
      · calc (1 + t) ^ M ≤ (2 * t) ^ M := Real.rpow_le_rpow (by linarith) (by linarith) hM
          _ = 2 ^ M * t ^ M := Real.mul_rpow two_pos.le ht0.le
          _ ≤ 2 ^ M * (1 + t ^ M) := by gcongr; linarith
    calc Real.exp (-t) * t ^ (σ - 1) * (1 + t) ^ M
        ≤ Real.exp (-t) * t ^ (σ - 1) * (2 ^ M * (1 + t ^ M)) := by gcongr
      _ = 2 ^ M * (Real.exp (-t) * t ^ (σ - 1) + Real.exp (-t) * (t ^ (σ - 1) * t ^ M)) := by
          ring
      _ = _ := by
          rw [← Real.rpow_add ht0, show σ - 1 + M = σ + M - 1 by ring]
          rfl

/-! ### The integral -/

/-- The integrand `e^{-t} t^{a-1} (1 + t/z)^{-b}`. -/
noncomputable def ker (a b z : ℂ) (t : ℝ) : ℂ :=
  cexp (-t) * (t : ℂ) ^ (a - 1) * (1 + t / z) ^ (-b)

/-- `Γ(a)⁻¹ ∫₀^∞ e^{-t} t^{a-1} (1 + t/z)^{-b} dt`. -/
noncomputable def kerI (a b z : ℂ) : ℂ := (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), ker a b z t

lemma continuousOn_ker (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousOn (ker a b z) (Ioi 0) := by
  refine (ContinuousOn.mul (by fun_prop) ?_).mul ?_
  · exact ContinuousOn.cpow_const (by fun_prop) fun t ht => ofReal_mem_slitPlane.2 ht
  · exact ContinuousOn.cpow_const (by fun_prop) fun t ht => one_add_div_mem hz (le_of_lt ht)

lemma norm_ker_le (a b z : ℂ) {L t : ℝ} (hL : 1 ≤ L) (ht : 0 < t) (h1 : L⁻¹ ≤ ‖1 + t / z‖)
    (h2 : ‖1 + t / z‖ ≤ L * (1 + t)) : ‖ker a b z t‖ ≤ cpowC L b * major a.re |b.re| t := by
  rw [ker, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp, neg_re, ofReal_re, sub_re,
    one_re, major]
  have h3 := norm_cpow_neg_le hL ht.le h1 h2 b
  calc _ ≤ Real.exp (-t) * t ^ (a.re - 1) * (cpowC L b * (1 + t) ^ |b.re|) := by gcongr
    _ = _ := by ring

lemma integrableOn_ker {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (ker a b z) (Ioi 0) := by
  obtain ⟨L, δ, hL, hδ, h⟩ := exists_ball hz
  refine Integrable.mono' ((integrableOn_major ha (abs_nonneg b.re)).const_mul (cpowC L b))
    ((continuousOn_ker a b hz).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  obtain ⟨h1, h2⟩ := (h z (Metric.mem_ball_self hδ)).2.2 t (le_of_lt ht)
  exact norm_ker_le a b z hL ht h1 h2

/-! ### The contiguous relations -/

/-- `V(a,b) = V(a,b+1) + (a/z) V(a+1,b+1)`, for the integrals. This is Step 3 of the paper's proof
of Theorem 4.2. -/
lemma kerI_lower {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    kerI a b z = kerI a (b + 1) z + a / z * kerI (a + 1) (b + 1) z := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have i1 := integrableOn_ker ha (b + 1) hz
  have i2 := integrableOn_ker (a := a + 1) (by rw [add_re, one_re]; linarith) (b + 1) hz
  have h1 : ∫ t in Ioi (0 : ℝ), ker a b z t =
      ∫ t in Ioi (0 : ℝ), (ker a (b + 1) z t + 1 / z * ker (a + 1) (b + 1) z t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
    have hw := slitPlane_ne_zero (one_add_div_mem hz (le_of_lt ht))
    simp only [ker]
    rw [show a + 1 - 1 = a - 1 + 1 by ring, cpow_add _ _ ht0, cpow_one,
      show -b = -(b + 1) + 1 by ring, cpow_add _ _ hw, cpow_one]
    field_simp
  rw [kerI, kerI, kerI, h1, integral_add i1 (i2.const_mul _), integral_const_mul,
    Gamma_add_one _ ha0]
  field_simp

/-- `V(a,b) = V(a+1,b) + (b/z) V(a+1,b+1)`, for the integrals, by parts. -/
lemma kerI_raise {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    kerI a b z = kerI (a + 1) b z + b / z * kerI (a + 1) (b + 1) z := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have ha1 : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have i0 := integrableOn_ker ha b hz
  have i1 := integrableOn_ker ha1 b hz
  have i2 := integrableOn_ker ha1 (b + 1) hz
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (ker (a + 1) b z)
      (a * ker a b z t - ker (a + 1) b z t - b / z * ker (a + 1) (b + 1) z t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    have hw := one_add_div_mem hz (le_of_lt ht)
    have d1 : HasDerivAt (fun t : ℝ => cexp (-t)) (-cexp (-t)) t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).neg).cexp
      simpa using! this
    have d2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (a + 1 - 1)) (a * (t : ℂ) ^ (a - 1)) t := by
      have := (hasDerivAt_ofReal_cpow_const ht0 ha0)
      simpa using! this
    have d3 : HasDerivAt (fun t : ℝ => (1 + t / z : ℂ) ^ (-b))
        (-b * (1 + t / z) ^ (-b - 1) * (1 / z)) t := by
      have h1 : HasDerivAt (fun s : ℂ => 1 + s / z) (1 / z) (t : ℂ) :=
        ((hasDerivAt_id (t : ℂ)).div_const z).const_add 1
      exact (h1.cpow_const (c := -b) hw).comp_ofReal
    refine ((d1.mul d2).mul d3).congr_deriv ?_
    simp only [ker, Pi.mul_apply]
    rw [show -(b + 1) = -b - 1 by ring]
    ring
  have hc : ContinuousWithinAt (ker (a + 1) b z) (Ici 0) 0 := by
    have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (a + 1 - 1)) 0 := by
      rw [add_sub_cancel_right]
      exact continuousAt_ofReal_cpow_const _ a (Or.inl ha)
    have h2 : ContinuousAt (fun t : ℝ => (1 + t / z : ℂ) ^ (-b)) 0 :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const (one_add_div_mem hz le_rfl)
    have h3 : ContinuousAt (fun t : ℝ => cexp (-t)) 0 := by fun_prop
    exact ((h3.mul h1).mul h2).continuousWithinAt
  have h0 : ker (a + 1) b z 0 = 0 := by simp [ker, zero_cpow ha0]
  have i3 := (((i0.const_mul a).sub' i1).sub' (i2.const_mul (b / z)))
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd i3 i1
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hc hd i3 hlim
  rw [h0, sub_zero, integral_sub ((i0.const_mul a).sub' i1) (i2.const_mul (b / z)),
    integral_sub (i0.const_mul a) i1, integral_const_mul, integral_const_mul] at key
  have hG : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  rw [kerI, kerI, kerI, Gamma_add_one _ ha0]
  generalize ∫ t in Ioi (0 : ℝ), ker a b z t = X at *
  generalize ∫ t in Ioi (0 : ℝ), ker (a + 1) b z t = Y at *
  generalize ∫ t in Ioi (0 : ℝ), ker (a + 1) (b + 1) z t = Z at *
  have h1 : a * X = Y + b / z * Z := by linear_combination key
  have h2 : X = (Y + b / z * Z) / a := by rw [← h1]; field_simp
  rw [h2]
  field_simp

/-- `V(a,b,z) = z^a U(a, 1+a-b, z)` for `Re a > -1`: the analytic continuation of the integral
`kerI` by `V(a,b) = V(a+1,b) + (b/z) V(a+1,b+1)`. `kerV_eq` says that it is the integral for
`Re a > 0`. -/
noncomputable def kerV (a b z : ℂ) : ℂ := kerI (a + 1) b z + b / z * kerI (a + 1) (b + 1) z

theorem kerV_eq {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    kerV a b z = kerI a b z := (kerI_raise ha b hz).symm

/-- `V(a,b) = V(a+1,b) + (b/z) V(a+1,b+1)`. -/
theorem kerV_raise {a : ℂ} (ha : -1 < a.re) (b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    kerV a b z = kerV (a + 1) b z + b / z * kerV (a + 1) (b + 1) z := by
  have h : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  rw [kerV_eq h _ hz, kerV_eq h _ hz, kerV]

/-- `V(a,b) = V(a,b+1) + (a/z) V(a+1,b+1)`. -/
theorem kerV_lower {a : ℂ} (ha : -1 < a.re) (b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    kerV a b z = kerV a (b + 1) z + a / z * kerV (a + 1) (b + 1) z := by
  have h : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have h1 := kerI_lower h b hz
  have h2 := kerI_raise h (b + 1) hz
  have h3 := kerI_lower h (b + 1) hz
  rw [kerV_eq h _ hz, kerV, kerV]
  linear_combination h1 - (a + 1) / z * h2 + (b + 1) / z * h3

/-- `V(a,b) = (1 + (a+b+1)/z) V(a+1,b+1) - ((a+1)(b+1)/z²) V(a+2,b+2)`. -/
theorem kerV_three_term {a : ℂ} (ha : -1 < a.re) (b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    z ^ 2 * kerV a b z = z * (z + a + b + 1) * kerV (a + 1) (b + 1) z -
      (a + 1) * (b + 1) * kerV (a + 2) (b + 2) z := by
  have h : -1 < (a + 1).re := by rw [add_re, one_re]; linarith
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have h1 := kerV_lower ha b hz
  have h2 := kerV_raise ha (b + 1) hz
  have h3 := kerV_lower h (b + 1) hz
  rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring] at h3
  rw [show b + 1 + 1 = b + 2 by ring] at h2
  rw [h1, h2]
  have h4 : kerV (a + 1) (b + 2) z =
      kerV (a + 1) (b + 1) z - (a + 1) / z * kerV (a + 2) (b + 2) z := by rw [h3]; ring
  rw [h4]
  field_simp
  ring

end NAKFractions
