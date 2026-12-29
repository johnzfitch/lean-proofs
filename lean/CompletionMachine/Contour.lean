/-
"Ramanujan's Completion Machine", Section 11: the branch `[u]^{-1/2}` of Lemma 11.2 and the step
"moving the path" of its proof, for a general holomorphic function.

The paper applies Cauchy's theorem to the region between a semicircle and two vertical rays. Here
the integrand has a primitive on a convex set that contains the semicircle, the ray above the cusp
and the ray above `τ`, without the point `τ`. Each of the three integrals is a limit of differences
of the primitive. The end points of the paths are compared along short segments near `τ`, near the
cusp and at large height.
-/
import CompletionMachine.RadialLimit
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace CompletionMachine
open Complex MeasureTheory Set Filter Topology

/-! ### The branch of the square root -/

/-- `[u]^{-1/2}`, the branch of `u^{-1/2}` with `-π/2 < arg u < 3π/2`. Its cut is the ray
`-i[0, ∞)`. See `cutRoot_polar`. -/
noncomputable def cutRoot (u : ℂ) : ℂ := cexp (-(Real.pi / 4 * I)) * (-I * u) ^ (-(1 / 2) : ℂ)

/-- `[r e^{iφ}]^{-1/2} = r^{-1/2} e^{-iφ/2}` for `-π/2 < φ < 3π/2`. -/
theorem cutRoot_polar {r φ : ℝ} (hr : 0 < r) (h1 : -(Real.pi / 2) < φ) (h2 : φ < 3 * Real.pi / 2) :
    cutRoot (r * cexp (φ * I)) = (r ^ (-(1 / 2) : ℝ) : ℝ) * cexp (-(φ / 2 * I)) := by
  have e : -I * (r * cexp (φ * I)) = r * cexp ((φ - Real.pi / 2 : ℝ) * I) := by
    have : cexp ((φ - Real.pi / 2 : ℝ) * I) = -I * cexp (φ * I) := by
      rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have hlog : Complex.log (r * cexp ((φ - Real.pi / 2 : ℝ) * I)) =
      (Real.log r : ℂ) + (φ - Real.pi / 2 : ℝ) * I := by
    rw [Complex.log_ofReal_mul hr (exp_ne_zero _), Complex.log_exp] <;> simp <;> linarith
  rw [cutRoot, e, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)), hlog,
    Real.rpow_def_of_pos hr, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- The branch agrees with the principal one for `-π/2 < arg u ≤ π`. -/
theorem cutRoot_eq_cpow {u : ℂ} (h0 : u ≠ 0) (h : 0 ≤ u.im ∨ 0 < u.re) :
    cutRoot u = u ^ (-(1 / 2) : ℂ) := by
  have hr : 0 < ‖u‖ := norm_pos_iff.2 h0
  have h1 : -(Real.pi / 2) < u.arg := by
    rcases h with h | h
    · linarith [Complex.arg_nonneg_iff.2 h, Real.pi_pos]
    · exact (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h))).1
  have h2 := Complex.arg_le_pi u
  have h3 := cutRoot_polar (r := ‖u‖) hr h1 (by linarith [Real.pi_pos])
  rw [Complex.norm_mul_exp_arg_mul_I] at h3
  rw [h3, cpow_def_of_ne_zero h0, Complex.log, Real.rpow_def_of_pos hr, ofReal_exp,
    ← Complex.exp_add]
  congr 1; push_cast; ring

lemma norm_cutRoot (u : ℂ) : ‖cutRoot u‖ = ‖u‖ ^ (-(1 / 2) : ℝ) := by
  have h : ‖cexp (-(Real.pi / 4 * I))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [cutRoot, norm_mul, h, one_mul, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_real]
  simp

/-- `[u]^{-1/2}` is a square root of `1/u`. -/
lemma cutRoot_sq (u : ℂ) : cutRoot u ^ 2 = u⁻¹ := by
  rw [cutRoot, mul_pow, ← cpow_nat_mul, ← Complex.exp_nat_mul]
  have h1 : cexp ((2 : ℕ) * -(Real.pi / 4 * I)) = -I := by
    rw [← Complex.exp_neg_pi_div_two_mul_I]; congr 1; push_cast; ring
  rw [h1, show ((2 : ℕ) : ℂ) * -(1 / 2) = -1 by norm_num, cpow_neg_one, mul_inv, inv_neg, inv_I]
  linear_combination -u⁻¹ * I_mul_I

lemma differentiableAt_cutRoot {u : ℂ} (h : 0 < u.im ∨ u.re ≠ 0) :
    DifferentiableAt ℂ cutRoot u := by
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.cpow_const (by fun_prop) ?_
  rw [mem_slitPlane_iff]
  simpa using h

lemma tendsto_integral_between {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) {a b : ℝ → ℝ}
    (ha : Tendsto a atTop (𝓝[>] 0)) (hb : Tendsto b atTop atTop) {G : ℝ → ℂ}
    (hG : ∀ t, 0 < t → HasDerivAt G (g t) t) :
    Tendsto (fun t => G (b t) - G (a t)) atTop (𝓝 (∫ t in Ioi 0, g t)) := by
  have h1 : AECover (volume.restrict (Ioi (0 : ℝ))) atTop fun t => Ioc (a t) (b t) :=
    (aecover_Ioi_of_Ioi (ha.mono_right nhdsWithin_le_nhds)).inter
      ((aecover_Iic hb).mono Measure.restrict_le_self)
  refine (h1.integral_tendsto_of_countably_generated hg).congr' ?_
  filter_upwards [ha.eventually self_mem_nhdsWithin, ha.eventually (nhdsWithin_le_nhds
    (Iio_mem_nhds one_pos)), hb.eventually_ge_atTop 1] with t h2 h3 h4
  have h2' : 0 < a t := h2
  have h5 : a t ≤ b t := (mem_Iio.1 h3).le.trans h4
  have h6 : Ioc (a t) (b t) ⊆ Ioi 0 := fun x hx => h2'.trans hx.1
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left h6,
    ← intervalIntegral.integral_of_le h5]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
  · rw [uIcc_of_le h5] at hx
    exact hG x (h2'.trans_le hx.1)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h5]
    exact hg.mono_set h6

/-! ### Moving the path -/

/-- For `σ ≠ 0`: the points of the upper half-plane on one side of the vertical line through `τ`,
together with the open vertical ray above `τ`. -/
def sideSet (σ : ℝ) (τ : ℂ) : Set ℂ :=
  {z | 0 < z.im ∧ (0 < σ * (z.re - τ.re) ∨ (z.re = τ.re ∧ τ.im < z.im))}

lemma convex_sideSet (σ : ℝ) (τ : ℂ) : Convex ℝ (sideSet σ τ) := by
  rw [convex_iff_forall_pos]
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  have e1 : (a • x + b • y).im = a * x.im + b * y.im := by simp
  have e2 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  refine ⟨by rw [e1]; positivity, ?_⟩
  have e3 : σ * ((a • x + b • y).re - τ.re) =
      a * (σ * (x.re - τ.re)) + b * (σ * (y.re - τ.re)) := by
    rw [e2]; linear_combination σ * τ.re * hab
  rcases hx' with h1 | ⟨h1, h1'⟩ <;> rcases hy' with h2 | ⟨h2, h2'⟩
  · left; rw [e3]; positivity
  · left; rw [e3, h2, sub_self, mul_zero, mul_zero, add_zero]; positivity
  · left; rw [e3, h1, sub_self, mul_zero, mul_zero, zero_add]; positivity
  · right
    refine ⟨by rw [e2, h1, h2, ← add_mul, hab, one_mul], ?_⟩
    rw [e1]
    have : τ.im = a * τ.im + b * τ.im := by rw [← add_mul, hab, one_mul]
    rw [this]
    gcongr

lemma differentiableAt_cutRoot_of_mem {σ : ℝ} {τ z : ℂ} (h : z ∈ sideSet σ τ) :
    DifferentiableAt ℂ (fun w => cutRoot (w - τ)) z := by
  have h1 : DifferentiableAt ℂ cutRoot (z - τ) := by
    refine differentiableAt_cutRoot ?_
    rw [sub_im, sub_re]
    rcases h.2 with h | h
    · right; intro h2; rw [h2, mul_zero] at h; exact lt_irrefl _ h
    · left; linarith [h.2]
  exact DifferentiableAt.comp (g := cutRoot) (f := fun w => w - τ) z h1
    (differentiableAt_id.sub_const τ)

/-- The mean value estimate along a segment in `sideSet`. -/
lemma norm_sub_le_of_segment {σ : ℝ} {τ : ℂ} {f Φ : ℂ → ℂ}
    (hΦ : ∀ z ∈ sideSet σ τ, HasDerivWithinAt Φ (f z) (sideSet σ τ) z) {x y : ℂ}
    (hx : x ∈ sideSet σ τ) (hy : y ∈ sideSet σ τ) {M : ℝ}
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖f (x + s • (y - x))‖ ≤ M) : ‖Φ y - Φ x‖ ≤ M * ‖y - x‖ := by
  have hsub : segment ℝ x y ⊆ sideSet σ τ := (convex_sideSet σ τ).segment_subset hx hy
  refine (convex_segment x y).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := f)
    (fun z hz => (hΦ z (hsub hz)).mono hsub) (fun z hz => ?_) (left_mem_segment ℝ x y)
    (right_mem_segment ℝ x y)
  rw [segment_eq_image'] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  exact hM s hs

/-- A curve in `sideSet` that runs into `τ` from a direction that is not vertical: the primitive has
the same limit as on the vertical ray. -/
lemma tendsto_near_start {σ : ℝ} {τ : ℂ} {F Φ : ℂ → ℂ} (hF : ContinuousAt F τ)
    (hΦ : ∀ z ∈ sideSet σ τ, HasDerivWithinAt Φ (F z * cutRoot (z - τ)) (sideSet σ τ) z)
    {l : Filter ℝ} {p : ℝ → ℂ} (hp : Tendsto p l (𝓝 τ)) (hps : ∀ᶠ t in l, p t ∈ sideSet σ τ)
    {δ : ℝ} (hδ : 0 < δ) (hdir : ∀ᶠ t in l, δ * ‖p t - τ‖ ≤ |(p t).re - τ.re|) (hτ : 0 < τ.im) :
    Tendsto (fun t => Φ (p t) - Φ (τ + (‖p t - τ‖ : ℝ) * I)) l (𝓝 0) := by
  -- `F` is bounded near `τ`
  obtain ⟨ρ, hρ, hB⟩ : ∃ ρ > 0, ∀ z, ‖z - τ‖ < ρ → ‖F z‖ ≤ ‖F τ‖ + 1 := by
    obtain ⟨ρ, hρ, h⟩ := Metric.continuousAt_iff.1 hF 1 one_pos
    refine ⟨ρ, hρ, fun z hz => ?_⟩
    have := h (by rwa [dist_eq_norm])
    rw [dist_eq_norm] at this
    calc ‖F z‖ = ‖F τ + (F z - F τ)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  set η : ℝ := min (δ / 3) (1 / 3) with hη
  have hη0 : 0 < η := by positivity
  have hr : Tendsto (fun t => ‖p t - τ‖) l (𝓝 0) := by
    have := (hp.sub_const τ).norm
    simpa using this
  have hbound : Tendsto (fun t => (‖F τ‖ + 1) * η ^ (-(1 / 2) : ℝ) * 2 * ‖p t - τ‖ ^ (1 / 2 : ℝ)) l
      (𝓝 0) := by
    have := (hr.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))).const_mul
      ((‖F τ‖ + 1) * η ^ (-(1 / 2) : ℝ) * 2)
    rwa [Real.zero_rpow (by norm_num), mul_zero] at this
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hps, hdir, hr.eventually (Iio_mem_nhds hρ)] with t h1 h2 h3
  set r := ‖p t - τ‖ with hrdef
  have hr0 : 0 < r := by
    rw [hrdef, norm_pos_iff, sub_ne_zero]
    rintro h
    rcases h1.2 with h4 | h4 <;> rw [h] at h4
    · simp at h4
    · exact lt_irrefl _ h4.2
  have hx : τ + (r : ℝ) * I ∈ sideSet σ τ := by
    refine ⟨?_, Or.inr ⟨by simp, by simpa using hr0⟩⟩
    rw [add_im, mul_I_im, ofReal_re]; positivity
  have hkey : ∀ s ∈ Icc (0 : ℝ) 1,
      η * r ≤ ‖τ + (r : ℝ) * I + s • (p t - (τ + (r : ℝ) * I)) - τ‖ ∧
        ‖τ + (r : ℝ) * I + s • (p t - (τ + (r : ℝ) * I)) - τ‖ ≤ r := by
    intro s hs
    have e : τ + (r : ℝ) * I + s • (p t - (τ + (r : ℝ) * I)) - τ =
        ((1 - s : ℝ) : ℂ) * (r * I) + (s : ℂ) * (p t - τ) := by
      rw [real_smul]; push_cast; ring
    have hs1 : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
    have n1 : ‖((1 - s : ℝ) : ℂ) * (r * I)‖ = (1 - s) * r := by
      rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hs1,
        Real.norm_of_nonneg hr0.le]
    have n2 : ‖(s : ℂ) * (p t - τ)‖ = s * r := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1]
    refine ⟨?_, ?_⟩
    · rw [e]
      rcases le_total s (1 / 3) with h | h
      · have h5 := norm_sub_le_norm_add (((1 - s : ℝ) : ℂ) * (r * I)) ((s : ℂ) * (p t - τ))
        rw [n1, n2] at h5
        have : η * r ≤ 1 / 3 * r := by gcongr; exact min_le_right _ _
        nlinarith
      · have h5 := Complex.abs_re_le_norm (((1 - s : ℝ) : ℂ) * (r * I) + (s : ℂ) * (p t - τ))
        have e2 : (((1 - s : ℝ) : ℂ) * (r * I) + (s : ℂ) * (p t - τ)).re =
            s * ((p t).re - τ.re) := by simp
        rw [e2, abs_mul, abs_of_nonneg hs.1] at h5
        refine le_trans ?_ h5
        have : η * r ≤ δ / 3 * r := by gcongr; exact min_le_left _ _
        nlinarith [abs_nonneg ((p t).re - τ.re)]
    · rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [n1, n2]; linarith
  have h5 := norm_sub_le_of_segment hΦ hx h1 (M := (‖F τ‖ + 1) * (η * r) ^ (-(1 / 2) : ℝ))
    fun s hs => by
      obtain ⟨k1, k2⟩ := hkey s hs
      rw [norm_mul, norm_cutRoot]
      refine mul_le_mul (hB _ (k2.trans_lt h3)) ?_ (by positivity) (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) k1 (by norm_num)
  refine h5.trans ?_
  have h6 : ‖p t - (τ + (r : ℝ) * I)‖ ≤ 2 * r := by
    have : p t - (τ + (r : ℝ) * I) = (p t - τ) - (r : ℝ) * I := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]; linarith
  calc _ ≤ (‖F τ‖ + 1) * (η * r) ^ (-(1 / 2) : ℝ) * (2 * r) := by gcongr
    _ = (‖F τ‖ + 1) * η ^ (-(1 / 2) : ℝ) * 2 * (r ^ (-(1 / 2) : ℝ) * r ^ (1 : ℝ)) := by
      rw [Real.mul_rpow hη0.le hr0.le, Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hr0]; norm_num

/-- Two curves in `sideSet` at bounded distance, such that the integrand tends to zero on the
segments between them: the values of the primitive have the same limit. -/
lemma tendsto_sub_of_segment {σ : ℝ} {τ : ℂ} {f Φ : ℂ → ℂ}
    (hΦ : ∀ z ∈ sideSet σ τ, HasDerivWithinAt Φ (f z) (sideSet σ τ) z) {l : Filter ℝ}
    {p q : ℝ → ℂ} (hp : ∀ᶠ t in l, p t ∈ sideSet σ τ) (hq : ∀ᶠ t in l, q t ∈ sideSet σ τ)
    {L : ℝ} (hL0 : 0 < L) (hL : ∀ᶠ t in l, ‖q t - p t‖ ≤ L)
    (hbd : ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, ‖f (p t + s • (q t - p t))‖ ≤ ε) :
    Tendsto (fun t => Φ (q t) - Φ (p t)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hp, hq, hL, hbd (ε / (2 * L)) (by positivity)] with t h1 h2 h3 h5
  rw [dist_zero_right]
  refine (norm_sub_le_of_segment hΦ h1 h2 h5).trans_lt ?_
  calc ε / (2 * L) * ‖q t - p t‖ ≤ ε / (2 * L) * L := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

lemma continuousAt_ray (w : ℂ) (t : ℝ) : ContinuousAt (fun s : ℝ => w + s * I) t := by fun_prop

/-- On the vertical ray above a point of the upper half-plane the integrand is integrable. -/
lemma integrableOn_ray {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.im})
    (hdecay : ∀ y₀ > 0, ∃ K, ∀ z : ℂ, y₀ ≤ z.im → ‖F z‖ ≤ K * Real.exp (-(2 * Real.pi * z.im)))
    {τ : ℂ} (hτ : 0 < τ.im) :
    IntegrableOn (fun t : ℝ => F (τ + t * I) * cutRoot (t * I)) (Ioi 0) := by
  have him : ∀ t : ℝ, (τ + t * I).im = τ.im + t := fun t => by simp
  obtain ⟨K, hK⟩ := hdecay τ.im hτ
  have hg := (integrableOn_gauss_ray 0).const_mul |K|
  refine Integrable.mono' hg (ContinuousOn.aestronglyMeasurable (fun t ht => ?_)
    measurableSet_Ioi) ?_
  · have ht0 : (0 : ℝ) < t := ht
    have hp : 0 < (τ + t * I).im := by rw [him]; linarith
    have h1 : ContinuousAt F (τ + t * I) :=
      ((hF _ hp).differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hp)
        ).continuousAt
    have h2 : ContinuousAt cutRoot (t * I) :=
      (differentiableAt_cutRoot (Or.inl (by simpa using ht0))).continuousAt
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
    · exact ContinuousAt.comp (g := F) h1 (continuousAt_ray τ t)
    · exact ContinuousAt.comp (g := cutRoot) h2 (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 := hK (τ + t * I) (by rw [him]; linarith)
    rw [norm_mul, norm_cutRoot, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht0.le,
      mul_comm (t ^ (-(1 / 2) : ℝ)), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
    refine mul_le_mul (le_abs_self K) ?_ (by positivity) (abs_nonneg K)
    rw [Real.exp_le_exp, him]
    have := mul_pos Real.pi_pos hτ
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
    nlinarith

/-- On the vertical ray above the cusp `x₀` the function is bounded by a multiple of `e^{-2πt}`. -/
lemma exists_ray_bound {F : ℂ → ℂ}
    (hdecay : ∀ y₀ > 0, ∃ K, ∀ z : ℂ, y₀ ≤ z.im → ‖F z‖ ≤ K * Real.exp (-(2 * Real.pi * z.im)))
    {x₀ : ℝ} (hcusp : Tendsto F (𝓝[sectorNear 0 x₀] (x₀ : ℂ)) (𝓝 0)) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ‖F (x₀ + t * I)‖ ≤ C * Real.exp (-(2 * Real.pi) * t) := by
  obtain ⟨ρ, hρ, h1⟩ : ∃ ρ > 0, ∀ t : ℝ, 0 < t → t < ρ → ‖F (x₀ + t * I)‖ ≤ 1 := by
    obtain ⟨ρ, hρ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hcusp 1 one_pos
    refine ⟨ρ, hρ, fun t ht ht' => ?_⟩
    have h2 := h (x := x₀ + t * I) ⟨by simpa using ht, by simp⟩ (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg ht.le]; exact ht')
    rw [dist_zero_right] at h2; exact h2.le
  obtain ⟨K, hK⟩ := hdecay ρ hρ
  refine ⟨|K| + Real.exp (2 * Real.pi * ρ), by positivity, fun t ht0 => ?_⟩
  rw [add_mul, ← Real.exp_add]
  rcases lt_or_ge t ρ with h | h
  · refine (h1 t ht0 h).trans ?_
    have : 1 ≤ Real.exp (2 * Real.pi * ρ + -(2 * Real.pi) * t) := by
      rw [Real.one_le_exp_iff]; nlinarith [Real.pi_pos]
    have h3 : 0 ≤ |K| * Real.exp (-(2 * Real.pi) * t) := by positivity
    linarith
  · refine (hK _ (by simpa using h)).trans ?_
    have e : -(2 * Real.pi * ((x₀ : ℂ) + t * I).im) = -(2 * Real.pi) * t := by simp
    rw [e]
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self K)
      (Real.exp_nonneg (-(2 * Real.pi) * t))
    linarith [Real.exp_nonneg (2 * Real.pi * ρ + -(2 * Real.pi) * t)]

/-- The points `w` that do not lie on the closed vertical ray above `x₀` have a positive distance
from it, and `[z - w]^{-1/2}` is differentiable at the points of the ray if `w` is not above `x₀`
either. -/
lemma exists_ray_dist {x₀ : ℝ} {w : ℂ} (hw : x₀ ≠ w.re ∨ w.im < 0) :
    ∃ d, 0 < d ∧ ∀ t : ℝ, 0 < t → d ≤ ‖(x₀ : ℂ) + t * I - w‖ := by
  rcases hw with h | h
  · refine ⟨|x₀ - w.re|, abs_pos.2 (sub_ne_zero.2 h), fun t _ => ?_⟩
    have := Complex.abs_re_le_norm ((x₀ : ℂ) + t * I - w)
    simpa using this
  · refine ⟨-w.im, by linarith, fun t ht => ?_⟩
    have := Complex.abs_im_le_norm ((x₀ : ℂ) + t * I - w)
    have e : ((x₀ : ℂ) + t * I - w).im = t - w.im := by simp
    rw [e] at this
    linarith [le_abs_self (t - w.im)]

/-- On the vertical ray above the cusp `x₀` the integrand is integrable. -/
lemma integrableOn_ray_cusp {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.im})
    (hdecay : ∀ y₀ > 0, ∃ K, ∀ z : ℂ, y₀ ≤ z.im → ‖F z‖ ≤ K * Real.exp (-(2 * Real.pi * z.im)))
    {x₀ : ℝ} (hcusp : Tendsto F (𝓝[sectorNear 0 x₀] (x₀ : ℂ)) (𝓝 0)) {w : ℂ}
    (hw : x₀ ≠ w.re ∨ w.im < 0) :
    IntegrableOn (fun t : ℝ => F (x₀ + t * I) * cutRoot (x₀ + t * I - w)) (Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_ray_bound hdecay hcusp
  obtain ⟨d, hd, hdist⟩ := exists_ray_dist hw
  have hg := (exp_neg_integrableOn_Ioi 0 (b := 2 * Real.pi) (by positivity)).const_mul
    (C * d ^ (-(1 / 2) : ℝ))
  refine Integrable.mono' hg (ContinuousOn.aestronglyMeasurable (fun t ht => ?_)
    measurableSet_Ioi) ?_
  · have ht0 : (0 : ℝ) < t := ht
    have hp : 0 < ((x₀ : ℂ) + t * I).im := by simpa using ht0
    have h1 : ContinuousAt F (x₀ + t * I) :=
      ((hF _ hp).differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hp)
        ).continuousAt
    have h2 : ContinuousAt cutRoot (x₀ + t * I - w) := by
      refine (differentiableAt_cutRoot ?_).continuousAt
      rcases hw with h | h
      · right; simpa [sub_eq_zero] using h
      · left
        have e : ((x₀ : ℂ) + t * I - w).im = t - w.im := by simp
        rw [e]; linarith
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
    · exact ContinuousAt.comp (g := F) h1 (continuousAt_ray x₀ t)
    · exact ContinuousAt.comp (g := cutRoot) h2 (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h3 : ‖cutRoot (x₀ + t * I - w)‖ ≤ d ^ (-(1 / 2) : ℝ) := by
      rw [norm_cutRoot]
      exact Real.rpow_le_rpow_of_nonpos hd (hdist t ht) (by norm_num)
    rw [norm_mul]
    calc _ ≤ C * Real.exp (-(2 * Real.pi) * t) * d ^ (-(1 / 2) : ℝ) := by
          gcongr; exact hC t ht
      _ = _ := by ring

/-- **Cauchy's theorem for the three paths of Lemma 11.2.** Let `F` be holomorphic on the upper
half-plane, with exponential decay at `i∞` and the limit `0` at the real point `x₀` in every sector.
Let `A` be a curve from `τ` to `x₀` that lies strictly on the side of `x₀` of the vertical line
through `τ`, leaves `τ` in a direction that is not vertical and reaches `x₀` inside a sector. Then
`∫_A + ∫_{x₀}^{i∞} = ∫_τ^{i∞}` for the integrand `F(z) [z - τ]^{-1/2}`. -/
theorem contour {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.im})
    (hdecay : ∀ y₀ > 0, ∃ K, ∀ z : ℂ, y₀ ≤ z.im → ‖F z‖ ≤ K * Real.exp (-(2 * Real.pi * z.im)))
    {x₀ : ℝ} (hcusp : ∀ M, Tendsto F (𝓝[sectorNear M x₀] (x₀ : ℂ)) (𝓝 0))
    {τ : ℂ} (hτ : 0 < τ.im) {σ : ℝ} (hσ : 0 < σ * (x₀ - τ.re)) {A A' : ℝ → ℂ}
    (hA : ∀ s, 0 < s → HasDerivAt A (A' s) s) (hAs : ∀ s, 0 < s → A s ∈ sideSet σ τ)
    (hA0 : Tendsto A (𝓝[>] 0) (𝓝 τ)) {δ : ℝ} (hδ : 0 < δ)
    (hdir : ∀ᶠ s in 𝓝[>] (0 : ℝ), δ * ‖A s - τ‖ ≤ |(A s).re - τ.re|)
    (hAi : Tendsto A atTop (𝓝 (x₀ : ℂ))) (hAM : ∀ᶠ s in atTop, A s ∈ sectorNear 1 x₀)
    (hint : IntegrableOn (fun s => F (A s) * cutRoot (A s - τ) * A' s) (Ioi 0)) :
    (∫ s in Ioi (0 : ℝ), F (A s) * cutRoot (A s - τ) * A' s) +
      ∫ t in Ioi (0 : ℝ), F (x₀ + t * I) * cutRoot (x₀ + t * I - τ) * I =
        ∫ t in Ioi (0 : ℝ), F (τ + t * I) * cutRoot (t * I) * I := by
  set f : ℂ → ℂ := fun z => F z * cutRoot (z - τ) with hf
  have hSo : ∀ z ∈ sideSet σ τ, 0 < z.im := fun z hz => hz.1
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hFat : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z := fun z hz =>
    (hF z hz).differentiableAt (hopen.mem_nhds hz)
  have hfat : ∀ z ∈ sideSet σ τ, DifferentiableAt ℂ f z := fun z hz =>
    (hFat z hz.1).mul (differentiableAt_cutRoot_of_mem hz)
  obtain ⟨Φ, hΦ⟩ := (convex_sideSet σ τ).exists_forall_hasDerivWithinAt
    fun z hz => (hfat z hz).differentiableWithinAt
  -- the two vertical rays
  have hVs : ∀ t : ℝ, 0 < t → τ + t * I ∈ sideSet σ τ := fun t ht =>
    ⟨by rw [add_im, mul_I_im, ofReal_re]; positivity, Or.inr ⟨by simp, by simpa using ht⟩⟩
  have hLs : ∀ t : ℝ, 0 < t → (x₀ : ℂ) + t * I ∈ sideSet σ τ := fun t ht =>
    ⟨by simpa using ht, Or.inl (by simpa using hσ)⟩
  have hray : ∀ (w : ℂ) (t : ℝ), HasDerivAt (fun s : ℝ => w + s * I) I t := fun w t => by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add w
  have hcomp : ∀ (p p' : ℝ → ℂ), (∀ s, 0 < s → HasDerivAt p (p' s) s) →
      (∀ s, 0 < s → p s ∈ sideSet σ τ) →
      ∀ s, 0 < s → HasDerivAt (fun s => Φ (p s)) (f (p s) * p' s) s := by
    intro p p' h1 h2 s hs
    have h3 := HasDerivWithinAt.scomp s (hΦ _ (h2 s hs)) (h1 s hs).hasDerivWithinAt
      (s := Ioi 0) fun x hx => h2 x hx
    rw [smul_eq_mul, mul_comm] at h3
    exact h3.hasDerivAt (Ioi_mem_nhds hs)
  have hd : 0 < |x₀ - τ.re| := by
    rw [abs_pos]; rintro h; rw [h, mul_zero] at hσ; exact lt_irrefl _ hσ
  have hintV : IntegrableOn (fun t : ℝ => f (τ + t * I) * I) (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ => F (τ + t * I) * cutRoot (t * I) * I) (Ioi 0) :=
      (integrableOn_ray hF hdecay hτ).mul_const I
    simpa only [hf, add_sub_cancel_left] using h
  have hintL : IntegrableOn (fun t : ℝ => f (x₀ + t * I) * I) (Ioi 0) :=
    integrableOn_ray_cusp hF hdecay (hcusp 0) (Or.inl (sub_ne_zero.1 (abs_pos.1 hd))) |>.mul_const I
  -- the limits of the primitive
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
  have hr : Tendsto (fun t : ℝ => ‖A t⁻¹ - τ‖) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((hA0.comp hinv).sub_const τ).norm
      simpa using this
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have h1 := (hAs t⁻¹ (inv_pos.2 ht)).2
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      rw [h] at h1
      rcases h1 with h1 | h1
      · simp at h1
      · exact lt_irrefl _ h1.2
  have him : Tendsto (fun t : ℝ => (A t).im) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hAM.mono fun t h => h.1⟩
    have := (Complex.continuous_im.tendsto _).comp hAi
    rwa [ofReal_im] at this
  have T1 := tendsto_integral_between hint hinv tendsto_id (hcomp A A' hA hAs)
  have T2 := tendsto_integral_between hintL him
    (tendsto_atTop_add_const_right atTop τ.im tendsto_id)
    (hcomp _ (fun _ => I) (fun s _ => hray x₀ s) hLs)
  have T3 := tendsto_integral_between hintV hr tendsto_id
    (hcomp _ (fun _ => I) (fun s _ => hray τ s) hVs)
  -- near `τ`
  have D1 : Tendsto (fun t : ℝ => Φ (A t⁻¹) - Φ (τ + (‖A t⁻¹ - τ‖ : ℝ) * I)) atTop (𝓝 0) :=
    tendsto_near_start (hFat τ hτ).continuousAt hΦ (hA0.comp hinv)
      ((eventually_gt_atTop 0).mono fun t ht => hAs _ (inv_pos.2 ht)) hδ (hinv.eventually hdir) hτ
  -- near `x₀`
  have D2 : Tendsto (fun t : ℝ => Φ (A t) - Φ (x₀ + ((A t).im : ℝ) * I)) atTop (𝓝 0) := by
    have hdist : Tendsto (fun t => ‖A t - x₀‖) atTop (𝓝 0) := by
      have := (hAi.sub_const (x₀ : ℂ)).norm
      simpa using this
    have hseg : ∀ t s : ℝ, x₀ + ((A t).im : ℝ) * I + s • (A t - (x₀ + ((A t).im : ℝ) * I)) =
        x₀ + (s * ((A t).re - x₀) : ℝ) + ((A t).im : ℝ) * I := fun t s => by
      apply Complex.ext <;> simp
    refine tendsto_sub_of_segment (L := 1) hΦ (hAM.mono fun t h => hLs _ h.1)
      ((eventually_gt_atTop 0).mono fun t ht => hAs t ht) one_pos ?_ fun ε hε => ?_
    · filter_upwards [hdist.eventually (Iio_mem_nhds one_pos)] with t ht
      have e : A t - (x₀ + ((A t).im : ℝ) * I) = (((A t).re - x₀ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [e, norm_real, Real.norm_eq_abs]
      have := Complex.abs_re_le_norm (A t - x₀)
      rw [sub_re, ofReal_re] at this
      exact this.trans (le_of_lt ht)
    · set c := (|x₀ - τ.re| / 2) ^ (-(1 / 2) : ℝ) with hc
      have hc0 : 0 < c := by positivity
      obtain ⟨ρ, hρ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hcusp 1) (ε / c) (by positivity)
      filter_upwards [hAM, hdist.eventually (Iio_mem_nhds (half_pos hρ)),
        hdist.eventually (Iio_mem_nhds (half_pos hd))] with t h1 h2 h3 s hs
      have h2' : ‖A t - x₀‖ < ρ / 2 := h2
      have h3' : ‖A t - x₀‖ < |x₀ - τ.re| / 2 := h3
      have a1 := Complex.abs_re_le_norm (A t - x₀)
      have a2 := Complex.abs_im_le_norm (A t - x₀)
      rw [sub_re, ofReal_re] at a1
      rw [sub_im, ofReal_im, sub_zero] at a2
      have a3 : |s * ((A t).re - x₀)| ≤ |(A t).re - x₀| := by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hs.2
      rw [hseg, hf, norm_mul, norm_cutRoot]
      set ζ : ℂ := x₀ + (s * ((A t).re - x₀) : ℝ) + ((A t).im : ℝ) * I with hζ
      have hre : ζ.re = x₀ + s * ((A t).re - x₀) := by simp [hζ]
      have him' : ζ.im = (A t).im := by simp [hζ]
      have hζs : ζ ∈ sectorNear 1 x₀ := by
        refine ⟨by rw [him']; exact h1.1, ?_⟩
        rw [hre, him', add_sub_cancel_left]
        exact a3.trans h1.2
      have hζd : dist ζ (x₀ : ℂ) < ρ := by
        rw [dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        rw [sub_re, sub_im, ofReal_re, ofReal_im, hre, him', add_sub_cancel_left, sub_zero]
        linarith
      have h4 := h hζs hζd
      rw [dist_zero_right] at h4
      have h5 : |x₀ - τ.re| / 2 ≤ ‖ζ - τ‖ := by
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        rw [sub_re, hre]
        have := abs_sub_abs_le_abs_sub (x₀ - τ.re) (-(s * ((A t).re - x₀)))
        rw [abs_neg, sub_neg_eq_add] at this
        rw [show x₀ + s * ((A t).re - x₀) - τ.re = x₀ - τ.re + s * ((A t).re - x₀) by ring]
        linarith
      have h6 : ‖ζ - τ‖ ^ (-(1 / 2) : ℝ) ≤ c :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by norm_num)
      calc ‖F ζ‖ * ‖ζ - τ‖ ^ (-(1 / 2) : ℝ) ≤ ε / c * c := by gcongr
        _ = ε := by field_simp
  -- near `i∞`
  have D3 : Tendsto (fun t : ℝ => Φ (x₀ + ((t + τ.im : ℝ) : ℂ) * I) - Φ (τ + (t : ℝ) * I)) atTop
      (𝓝 0) := by
    obtain ⟨K, hK⟩ := hdecay τ.im hτ
    have hexp : Tendsto (fun t : ℝ => |K| * Real.exp (-(2 * Real.pi) * t)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (show -(2 * Real.pi) < 0 by linarith [Real.pi_pos]))).const_mul |K|
      simpa using this
    have hseg : ∀ t s : ℝ, τ + (t : ℝ) * I + s • (x₀ + ((t + τ.im : ℝ) : ℂ) * I -
        (τ + (t : ℝ) * I)) = ((τ.re + s * (x₀ - τ.re) : ℝ) : ℂ) + ((t + τ.im : ℝ) : ℂ) * I :=
      fun t s => by
        refine Complex.ext (by simp) ?_
        simp; ring
    refine tendsto_sub_of_segment (L := |x₀ - τ.re|) hΦ
      ((eventually_gt_atTop 0).mono fun t ht => hVs t ht)
      ((eventually_gt_atTop 0).mono fun t ht => hLs _ (by positivity)) hd
      (Eventually.of_forall fun t => ?_) fun ε hε => ?_
    · have e : x₀ + ((t + τ.im : ℝ) : ℂ) * I - (τ + (t : ℝ) * I) = ((x₀ - τ.re : ℝ) : ℂ) := by
        refine Complex.ext (by simp) ?_
        simp; ring
      rw [e, norm_real, Real.norm_eq_abs]
    · filter_upwards [eventually_ge_atTop 1, hexp.eventually (Iio_mem_nhds hε)] with t h1 h2 s hs
      rw [hseg, hf, norm_mul, norm_cutRoot]
      set ζ : ℂ := ((τ.re + s * (x₀ - τ.re) : ℝ) : ℂ) + ((t + τ.im : ℝ) : ℂ) * I with hζ
      have him' : ζ.im = t + τ.im := by simp [hζ]
      have h4 := hK ζ (by rw [him']; linarith)
      have h5 : 1 ≤ ‖ζ - τ‖ := by
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        rw [sub_im, him', add_sub_cancel_right]
        exact h1.trans (le_abs_self t)
      have h6 : ‖ζ - τ‖ ^ (-(1 / 2) : ℝ) ≤ 1 := by
        have := Real.rpow_le_rpow_of_nonpos one_pos h5 (z := -(1 / 2)) (by norm_num)
        rwa [Real.one_rpow] at this
      have h7 : ‖F ζ‖ ≤ |K| * Real.exp (-(2 * Real.pi) * t) := by
        refine h4.trans (mul_le_mul (le_abs_self K) ?_ (by positivity) (abs_nonneg K))
        rw [Real.exp_le_exp, him']
        nlinarith [mul_pos Real.pi_pos hτ]
      calc ‖F ζ‖ * ‖ζ - τ‖ ^ (-(1 / 2) : ℝ) ≤ |K| * Real.exp (-(2 * Real.pi) * t) * 1 := by gcongr
        _ ≤ ε := by rw [mul_one]; exact le_of_lt h2
  have hsum := (T1.add T2).sub T3
  have hzero := (D2.sub D1).add D3
  rw [sub_zero, add_zero] at hzero
  have h0 := tendsto_nhds_unique hsum (hzero.congr fun t => by simp only [id]; ring)
  have h1 : ∫ t in Ioi (0 : ℝ), f (τ + t * I) * I =
      ∫ t in Ioi (0 : ℝ), F (τ + t * I) * cutRoot (t * I) * I := by
    simp only [hf, add_sub_cancel_left]
  rw [← h1]
  exact sub_eq_zero.1 h0

end CompletionMachine
