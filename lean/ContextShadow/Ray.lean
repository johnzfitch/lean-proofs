/-
"Every Context Casts a Shadow", Section 3: the integrals along vertical rays that define the
non-holomorphic Eichler integral.

`rayInt h a` is `∫_a^{i∞} h(z) dz` along the vertical ray `z = a + is`. The file proves that it is
holomorphic in the starting point `a`, with derivative `-h(a)`, for every `h` that is holomorphic
on the upper half-plane and decays like a power `(Im z)^{-ρ}`, `ρ > 1`, near `i∞`. The derivative
under the integral sign is controlled by Cauchy's estimate.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-- The integral `∫_a^{i∞} h(z) dz` along the vertical ray `z = a + is`, `s > 0`. -/
noncomputable def rayInt (h : ℂ → ℂ) (a : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), h (a + s * I) * I

lemma mem_uhp {τ : ℂ} : τ ∈ upperHalfPlaneSet ↔ 0 < τ.im := Iff.rfl

lemma im_add_mul_I (a : ℂ) (s : ℝ) : (a + s * I).im = a.im + s := by simp

lemma re_add_mul_I (a : ℂ) (s : ℝ) : (a + s * I).re = a.re := by simp

lemma rpow_neg_le_of_comparable {a b K r : ℝ} (ha : 0 < a) (hK : 0 < K) (h1 : a / K ≤ b)
    (h2 : b ≤ K * a) : b ^ (-r) ≤ K ^ |r| * a ^ (-r) := by
  have hb : 0 < b := (div_pos ha hK).trans_le h1
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    calc b ^ (-r) ≤ (a / K) ^ (-r) := Real.rpow_le_rpow_of_nonpos (div_pos ha hK) h1 (by linarith)
      _ = K ^ r * a ^ (-r) := by
        rw [Real.div_rpow ha.le hK.le, Real.rpow_neg hK.le, div_inv_eq_mul, mul_comm]
  · rw [abs_of_nonpos hr]
    calc b ^ (-r) ≤ (K * a) ^ (-r) := Real.rpow_le_rpow hb.le h2 (by linarith)
      _ = _ := Real.mul_rpow hK.le ha.le

/-- A function that is continuous on the upper half-plane and at most `C (Im z)^{-r}` near `i∞`,
locally uniformly in `Re z`, is at most `C' (Im τ₀ + s)^{-r}` at `τ + is`, for `τ` near `τ₀`. -/
lemma vertical_bound {h : ℂ → ℂ} (hc : ContinuousOn h upperHalfPlaneSet) {r : ℝ}
    (hd : ∀ X : ℝ, ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ X → 1 ≤ w.im → ‖h w‖ ≤ C * w.im ^ (-r)) {τ₀ : ℂ}
    (h0 : 0 < τ₀.im) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Metric.closedBall τ₀ (τ₀.im / 2), ∀ s : ℝ, 0 ≤ s →
      ‖h (τ + s * I)‖ ≤ C * (τ₀.im + s) ^ (-r) := by
  set y := τ₀.im with hy
  obtain ⟨C, hC⟩ := hd (|τ₀.re| + y / 2)
  have him : ∀ τ ∈ Metric.closedBall τ₀ (y / 2), y / 2 ≤ τ.im ∧ τ.im ≤ 3 * y / 2 ∧
      |τ.re| ≤ |τ₀.re| + y / 2 := by
    intro τ hτ
    rw [Metric.mem_closedBall, dist_eq_norm] at hτ
    have h1 := (abs_le.1 ((abs_im_le_norm (τ - τ₀)).trans hτ))
    have h2 := (abs_re_le_norm (τ - τ₀)).trans hτ
    rw [sub_im] at h1
    rw [sub_re] at h2
    refine ⟨by linarith [h1.1], by linarith [h1.2], ?_⟩
    calc |τ.re| = |τ₀.re + (τ.re - τ₀.re)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  -- the compact part
  have hK : IsCompact ((fun p : ℂ × ℝ => p.1 + p.2 * I) ''
      (Metric.closedBall τ₀ (y / 2) ×ˢ Icc (0 : ℝ) 1)) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := h) (hc.mono (by
    rintro _ ⟨⟨τ, s⟩, ⟨hτ, hs⟩, rfl⟩
    rw [mem_uhp, im_add_mul_I]
    linarith [(him τ hτ).1, hs.1]))
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 < y + s := fun s hs => by linarith
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc (0 : ℝ) 1, m ≤ (y + s) ^ (-r) := by
    have hcont : ContinuousOn (fun s : ℝ => (y + s) ^ (-r)) (Icc 0 1) :=
      ContinuousOn.rpow_const (by fun_prop) fun s hs => Or.inl (hpos s hs.1).ne'
    obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hcont
    exact ⟨_, Real.rpow_pos_of_pos (hpos s hs.1) _, fun t ht => hmin ht⟩
  refine ⟨|M| / m + |C| * 2 ^ |r|, by positivity, fun τ hτ s hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := him τ hτ
  have hp := Real.rpow_pos_of_pos (hpos s hs) (-r)
  have hA : 0 ≤ |M| / m * (y + s) ^ (-r) := by positivity
  have hB : 0 ≤ |C| * 2 ^ |r| * (y + s) ^ (-r) := by positivity
  rw [add_mul]
  rcases le_or_gt s 1 with hs1 | hs1
  · have := hM _ ⟨(τ, s), ⟨hτ, hs, hs1⟩, rfl⟩
    have h4 : |M| ≤ |M| / m * (y + s) ^ (-r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
      exact mul_le_mul_of_nonneg_left (hm s ⟨hs, hs1⟩) (abs_nonneg M)
    linarith [le_abs_self M]
  · have h4 := hC (τ + s * I) (by rw [re_add_mul_I]; exact h3) (by rw [im_add_mul_I]; linarith)
    rw [im_add_mul_I] at h4
    have h5 : (τ.im + s) ^ (-r) ≤ 2 ^ |r| * (y + s) ^ (-r) :=
      rpow_neg_le_of_comparable (hpos s hs) two_pos (by linarith) (by linarith)
    have h6 : 0 ≤ (τ.im + s) ^ (-r) := Real.rpow_nonneg (by linarith) _
    calc ‖h (τ + s * I)‖ ≤ C * (τ.im + s) ^ (-r) := h4
      _ ≤ |C| * (τ.im + s) ^ (-r) := mul_le_mul_of_nonneg_right (le_abs_self C) h6
      _ ≤ |C| * (2 ^ |r| * (y + s) ^ (-r)) := mul_le_mul_of_nonneg_left h5 (abs_nonneg C)
      _ ≤ _ := by linarith

/-- The same bound for the derivative, by Cauchy's estimate. -/
lemma vertical_bound_deriv {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet) {r : ℝ}
    (hd : ∀ X : ℝ, ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ X → 1 ≤ w.im → ‖h w‖ ≤ C * w.im ^ (-r)) {τ₀ : ℂ}
    (h0 : 0 < τ₀.im) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Metric.ball τ₀ (τ₀.im / 4), ∀ s : ℝ, 0 ≤ s →
      ‖deriv h (τ + s * I)‖ ≤ C * (τ₀.im + s) ^ (-r) := by
  obtain ⟨C, hC, hb⟩ := vertical_bound hh.continuousOn hd h0
  refine ⟨C / (τ₀.im / 4), by positivity, fun τ hτ s hs => ?_⟩
  have hsub : ∀ w ∈ Metric.closedBall (τ + s * I) (τ₀.im / 4),
      w - s * I ∈ Metric.closedBall τ₀ (τ₀.im / 2) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    rw [Metric.mem_ball, dist_eq_norm] at hτ
    calc ‖w - s * I - τ₀‖ = ‖(w - (τ + s * I)) + (τ - τ₀)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hbd : ∀ w ∈ Metric.closedBall (τ + s * I) (τ₀.im / 4),
      w ∈ upperHalfPlaneSet ∧ ‖h w‖ ≤ C * (τ₀.im + s) ^ (-r) := by
    intro w hw
    have h1 := hb _ (hsub w hw) s hs
    rw [sub_add_cancel] at h1
    refine ⟨?_, h1⟩
    have h2 := hsub w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at h2
    have h3 := (abs_le.1 ((abs_im_le_norm _).trans h2)).1
    simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero] at h3
    rw [mem_uhp]
    linarith
  rw [div_mul_eq_mul_div]
  refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_
    fun z hz => (hbd z (Metric.sphere_subset_closedBall hz)).2
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball _ (by positivity)]
  exact hh.mono fun w hw => (hbd w hw).1

lemma integrable_shift_rpow {y ρ : ℝ} (hy : 0 < y) (hρ : 1 < ρ) (C : ℝ) :
    IntegrableOn (fun s : ℝ => C * (y + s) ^ (-ρ)) (Ioi 0) := by
  have := integrableOn_add_rpow_Ioi_of_lt (a := -ρ) (c := 0) (m := y) (by linarith) (by linarith)
  simp only [add_comm y]
  exact this.const_mul C

lemma continuousOn_vertical {h : ℂ → ℂ} (hc : ContinuousOn h upperHalfPlaneSet) {a : ℂ}
    (ha : 0 < a.im) : ContinuousOn (fun s : ℝ => h (a + s * I)) (Ici 0) :=
  hc.comp (by fun_prop) fun s hs => by
    rw [mem_uhp, im_add_mul_I]
    linarith [mem_Ici.1 hs]

lemma integrableOn_vertical {h : ℂ → ℂ} (hc : ContinuousOn h upperHalfPlaneSet) {ρ : ℝ}
    (hρ : 1 < ρ)
    (hd : ∀ X : ℝ, ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ X → 1 ≤ w.im → ‖h w‖ ≤ C * w.im ^ (-ρ))
    {a : ℂ} (ha : 0 < a.im) : IntegrableOn (fun s : ℝ => h (a + s * I)) (Ioi 0) := by
  obtain ⟨C, -, hb⟩ := vertical_bound hc hd ha
  refine (integrable_shift_rpow ha hρ C).mono'
    (((continuousOn_vertical hc ha).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  exact hb a (Metric.mem_closedBall_self (by positivity)) s (mem_Ioi.1 hs).le

/-- `∫_a^{i∞} h(z) dz` is holomorphic in `a`, with derivative `-h(a)`. -/
theorem hasDerivAt_rayInt {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet) {ρ : ℝ}
    (hρ : 1 < ρ)
    (hd : ∀ X : ℝ, ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ X → 1 ≤ w.im → ‖h w‖ ≤ C * w.im ^ (-ρ)) {a : ℂ}
    (ha : 0 < a.im) : HasDerivAt (rayInt h) (-h a) a := by
  obtain ⟨C, hC, hb⟩ := vertical_bound_deriv hh hd ha
  have hder : ∀ w ∈ upperHalfPlaneSet, HasDerivAt h (deriv h w) w := fun w hw =>
    (hh.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).hasDerivAt
  have hball : ∀ x ∈ Metric.ball a (a.im / 4), 0 < x.im := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h1 := (abs_lt.1 ((abs_im_le_norm _).trans_lt hx)).1
    rw [sub_im] at h1
    linarith
  have hup : ∀ x : ℂ, 0 < x.im → ∀ s : ℝ, 0 ≤ s → x + s * I ∈ upperHalfPlaneSet := by
    intro x hx s hs
    rw [mem_uhp, im_add_mul_I]
    linarith
  have hdc : ContinuousOn (deriv h) upperHalfPlaneSet :=
    (hh.deriv isOpen_upperHalfPlaneSet).continuousOn
  have hint := integrableOn_vertical hh.continuousOn hρ hd ha
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun x s => h (x + s * I) * I)
    (F' := fun x s => deriv h (x + s * I) * I) (x₀ := a) (s := Metric.ball a (a.im / 4))
    (bound := fun s => C * (a.im + s) ^ (-ρ)) (Metric.ball_mem_nhds a (by positivity))
    (by
      filter_upwards [Metric.ball_mem_nhds a (show 0 < a.im / 4 by positivity)] with x hx
      exact ((continuousOn_vertical hh.continuousOn (hball x hx)).mono
        Ioi_subset_Ici_self |>.mul continuousOn_const).aestronglyMeasurable measurableSet_Ioi)
    (hint.mul_const I)
    (((continuousOn_vertical hdc ha).mono Ioi_subset_Ici_self |>.mul
      continuousOn_const).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs x hx => by
      rw [norm_mul, norm_I, mul_one]
      exact hb x hx s (mem_Ioi.1 hs).le))
    (integrable_shift_rpow ha hρ C)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs x hx => by
      have h1 := hder _ (hup x (hball x hx) s (mem_Ioi.1 hs).le)
      simpa using (h1.comp x ((hasDerivAt_id x).add_const (s * I))).mul_const I))
  have hval : ∫ s in Ioi (0 : ℝ), deriv h (a + s * I) * I = 0 - h (a + (0 : ℝ) * I) := by
    refine integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s : ℝ => h (a + s * I)) (fun s hs => ?_)
      key.1 ?_
    · have h1 := hder _ (hup a ha s hs)
      have h2 : HasDerivAt (fun s : ℝ => a + (s : ℂ) * I) I s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.mul_const I).const_add a
      exact h1.comp s h2
    · obtain ⟨C', -, hb'⟩ := vertical_bound hh.continuousOn hd ha
      refine squeeze_zero_norm' (a := fun s => C' * (a.im + s) ^ (-ρ)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with s hs
        exact hb' a (Metric.mem_closedBall_self (by positivity)) s hs
      · rw [← mul_zero C']
        exact ((tendsto_rpow_neg_atTop (by linarith)).comp
          (tendsto_const_nhds.add_atTop tendsto_id)).const_mul C'
  rw [hval] at key
  exact key.2.congr_deriv (by simp)

/-- `∫_{x+iT}^{i∞} h(z) dz` tends to zero as `T → ∞`. -/
theorem tendsto_rayInt {h : ℂ → ℂ} (hc : ContinuousOn h upperHalfPlaneSet) {ρ : ℝ} (hρ : 1 < ρ)
    (hd : ∀ X : ℝ, ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ X → 1 ≤ w.im → ‖h w‖ ≤ C * w.im ^ (-ρ)) (x : ℝ) :
    Tendsto (fun T : ℝ => rayInt h (x + T * I)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hd |x|
  have h1 : ∀ T : ℝ, 1 ≤ T → ∀ s : ℝ, 0 ≤ s → ‖h (x + T * I + s * I)‖ ≤ |C| * (T + s) ^ (-ρ) := by
    intro T hT s hs
    have h2 := hC (x + T * I + s * I) (by simp) (by simp; linarith)
    have h3 : (x + T * I + s * I : ℂ).im = T + s := by simp
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (by linarith) _))
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (T : ℝ) (s : ℝ) => h (x + T * I + s * I) * I) (f := fun _ => 0) (l := atTop)
    (fun s => |C| * (1 + s) ^ (-ρ)) ?_ ?_ (integrable_shift_rpow one_pos hρ |C|) ?_
  · simpa [rayInt] using key
  · filter_upwards [eventually_ge_atTop 1] with T hT
    exact ((continuousOn_vertical hc (a := x + T * I) (by simp; linarith)).mono
      Ioi_subset_Ici_self |>.mul continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [eventually_ge_atTop 1] with T hT
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    rw [norm_mul, norm_I, mul_one]
    have hs := (mem_Ioi.1 hs)
    refine (h1 T hT s hs.le).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have hs := (mem_Ioi.1 hs)
    refine squeeze_zero_norm' (a := fun T => |C| * (T + s) ^ (-ρ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with T hT
      rw [norm_mul, norm_I, mul_one]
      exact h1 T hT s hs.le
    · rw [← mul_zero |C|]
      exact ((tendsto_rpow_neg_atTop (by linarith)).comp
        (tendsto_atTop_add_const_right _ s tendsto_id)).const_mul |C|

end ContextShadow
