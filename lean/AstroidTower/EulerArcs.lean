/-
"The Astroid Tower", Proposition 8.4, additions: the Euler curve by its radius of curvature, and the
existence of its arcs.

The paper introduces the Euler curve as the curve whose radius of curvature `R` is proportional to
the square of the distance `ρ` from the origin, and derives the equation `p = a log (ρ/c)` from the
relation `R = ρ dρ/dp`. `isEulerArc_of_curvRadius` proves this. `IsEulerArc.curvRadius_eq` is the
converse at the points with `ρ' ≠ 0`. `euler_curve_of_curvRadius` states Proposition 8.4 for the
curve in this form.

The arcs exist for all `a` and `c > 0`. With the parameter `t = log (ρ/c)` the equation says
`sin μ = a t e^{-t}/c`, and the polar angle is an integral of `tan μ` (`exists_eulerArc`). Near
`t = 0` the arc is a graph `y = y(x)` (`exists_euler_graph`). So the hypotheses of the statements in
`EulerCurve.lean` can be satisfied.
-/
import AstroidTower.EulerCurve
import AstroidTower.Intrinsic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

namespace AstroidTower

open Set Filter Topology

/-! ### The radius of curvature -/

/-- The derivative of `p` is `ρ ρ' / R`, where `1/R` is the curvature with its sign. -/
lemma hasDerivAt_tangentDist {γ : ℝ → ℂ} {s : ℝ} (h1 : DifferentiableAt ℝ γ s)
    (h2 : DifferentiableAt ℝ (deriv γ) s) (h0 : deriv γ s ≠ 0) :
    HasDerivAt (tangentDist γ) ((starRingEnd ℂ (γ s) * deriv γ s).re *
      ((starRingEnd ℂ (deriv γ s) * deriv (deriv γ) s).im / ‖deriv γ s‖ ^ 3)) s := by
  have hX : HasDerivAt (fun t => (γ t).re) (deriv γ s).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1.hasDerivAt
  have hY : HasDerivAt (fun t => (γ t).im) (deriv γ s).im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1.hasDerivAt
  have hX' : HasDerivAt (fun t => (deriv γ t).re) (deriv (deriv γ) s).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h2.hasDerivAt
  have hY' : HasDerivAt (fun t => (deriv γ t).im) (deriv (deriv γ) s).im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h2.hasDerivAt
  have e : tangentDist γ = fun t => ((γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re) /
      √((deriv γ t).re ^ 2 + (deriv γ t).im ^ 2) := by
    funext t
    rw [tangentDist, Complex.norm_eq_sqrt_sq_add_sq, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hv : 0 < (deriv γ s).re ^ 2 + (deriv γ s).im ^ 2 := by
    have := Complex.normSq_pos.2 h0
    rw [Complex.normSq_apply] at this
    linarith
  have hv' := Real.sqrt_pos.2 hv
  have hsq := Real.sq_sqrt hv.le
  rw [e]
  refine (((hX.mul hY').sub (hY.mul hX')).div (((hX'.pow 2).add (hY'.pow 2)).sqrt hv.ne')
    hv'.ne').congr_deriv ?_
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Pi.add_apply,
    Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Complex.norm_eq_sqrt_sq_add_sq]
  generalize √((deriv γ s).re ^ 2 + (deriv γ s).im ^ 2) = v at *
  field_simp
  rw [hsq]
  push_cast
  ring

/-- **The equation of the Euler curve.** The Euler curve is the curve whose radius of curvature is
proportional to the square of the distance `ρ` from the origin. Let `R = ρ²/k` with `k > 0` along a
regular curve with a continuous second derivative. Then `p = a log (ρ/c)` with a constant `c > 0`,
where `a = k` or `a = -k`. -/
theorem isEulerArc_of_curvRadius {γ : ℝ → ℂ} {α β k : ℝ} (hk : 0 < k)
    (hγ : ContDiffOn ℝ 2 γ (Ioo α β)) (hd : ∀ s ∈ Ioo α β, deriv γ s ≠ 0)
    (h0 : ∀ s ∈ Ioo α β, γ s ≠ 0) (hR : ∀ s ∈ Ioo α β, curvRadius γ s = ‖γ s‖ ^ 2 / k) :
    ∃ a c : ℝ, (a = k ∨ a = -k) ∧ 0 < c ∧ IsEulerArc a c γ α β := by
  rcases (Ioo α β).eq_empty_or_nonempty with hE | ⟨s₀, hs₀⟩
  · refine ⟨k, 1, Or.inl rfl, one_pos, ?_⟩
    constructor <;> intro s hs <;> rw [hE] at hs <;> exact absurd hs (notMem_empty s)
  have h1 : ContDiffOn ℝ (1 + 1) γ (Ioo α β) := by
    rw [one_add_one_eq_two]; exact hγ
  obtain ⟨hγ1, -, h2⟩ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1 h1
  have h3 : ContDiffOn ℝ (0 + 1) (deriv γ) (Ioo α β) := by rw [zero_add]; exact h2
  obtain ⟨hγ2, -, h4⟩ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1 h3
  have hγ1' : ∀ s ∈ Ioo α β, DifferentiableAt ℝ γ s := fun s hs =>
    (hγ1 s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hγ2' : ∀ s ∈ Ioo α β, DifferentiableAt ℝ (deriv γ) s := fun s hs =>
    (hγ2 s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  -- the sign of the curvature is constant
  set N : ℝ → ℝ := fun s => (starRingEnd ℂ (deriv γ s) * deriv (deriv γ) s).im with hN
  have hNc : ContinuousOn N (Ioo α β) :=
    Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn h2.continuousOn).mul h4.continuousOn)
  have hNabs : ∀ s ∈ Ioo α β, |N s| * ‖γ s‖ ^ 2 = k * ‖deriv γ s‖ ^ 3 := by
    intro s hs
    have h5 := hR s hs
    have h6 : 0 < ‖γ s‖ := norm_pos_iff.2 (h0 s hs)
    have h7 : 0 < ‖deriv γ s‖ := norm_pos_iff.2 (hd s hs)
    have h8 : |N s| ≠ 0 := by
      intro h9
      rw [curvRadius, show |(starRingEnd ℂ (deriv γ s) * deriv (deriv γ) s).im| = 0 from h9,
        div_zero] at h5
      have : 0 < ‖γ s‖ ^ 2 / k := by positivity
      exact this.ne h5
    rw [curvRadius, div_eq_div_iff h8 hk.ne'] at h5
    linear_combination -h5
  have hN0 : ∀ s ∈ Ioo α β, N s ≠ 0 := by
    intro s hs h5
    have h6 := hNabs s hs
    have h7 : 0 < ‖deriv γ s‖ := norm_pos_iff.2 (hd s hs)
    rw [h5, abs_zero, zero_mul] at h6
    have : 0 < k * ‖deriv γ s‖ ^ 3 := by positivity
    exact this.ne h6
  obtain ⟨a, ha, haN⟩ : ∃ a : ℝ, (a = k ∨ a = -k) ∧
      ∀ s ∈ Ioo α β, N s * ‖γ s‖ ^ 2 = a * ‖deriv γ s‖ ^ 3 := by
    rcases lt_or_gt_of_ne (hN0 s₀ hs₀) with h5 | h5
    · refine ⟨-k, Or.inr rfl, fun s hs => ?_⟩
      have h6 : N s < 0 := by
        by_contra h7
        obtain ⟨u, hu, hu0⟩ := isPreconnected_Ioo.intermediate_value hs₀ hs hNc
          ⟨h5.le, not_lt.1 h7⟩
        exact hN0 u hu hu0
      have h8 := hNabs s hs
      rw [abs_of_neg h6] at h8
      linear_combination -h8
    · refine ⟨k, Or.inl rfl, fun s hs => ?_⟩
      have h6 : 0 < N s := by
        by_contra h7
        obtain ⟨u, hu, hu0⟩ := isPreconnected_Ioo.intermediate_value hs hs₀ hNc
          ⟨not_lt.1 h7, h5.le⟩
        exact hN0 u hu hu0
      have h8 := hNabs s hs
      rwa [abs_of_pos h6] at h8
  have ha0 : a ≠ 0 := by
    rcases ha with rfl | rfl
    exacts [hk.ne', (neg_neg_of_pos hk).ne]
  -- `p - a log ρ` is constant
  have hG : ∀ s ∈ Ioo α β,
      HasDerivAt (fun s => tangentDist γ s - a * Real.log (‖γ s‖ / 1)) 0 s := by
    intro s hs
    have hX : HasDerivAt (fun t => (γ t).re) (deriv γ s).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hγ1' s hs).hasDerivAt
    have hY : HasDerivAt (fun t => (γ t).im) (deriv γ s).im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hγ1' s hs).hasDerivAt
    have h5 : (γ s).re ^ 2 + (γ s).im ^ 2 = ‖γ s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h6 : 0 < ‖γ s‖ := norm_pos_iff.2 (h0 s hs)
    have h7 : 0 < ‖deriv γ s‖ := norm_pos_iff.2 (hd s hs)
    have h8 := hasDerivAt_logRadius one_pos hX hY (by rw [h5]; positivity)
    simp only [← Complex.norm_eq_sqrt_sq_add_sq] at h8
    refine ((hasDerivAt_tangentDist (hγ1' s hs) (hγ2' s hs) (hd s hs)).sub
      (h8.const_mul a)).congr_deriv ?_
    have h9 : N s / ‖deriv γ s‖ ^ 3 = a / ‖γ s‖ ^ 2 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      exact haN s hs
    rw [show (starRingEnd ℂ (deriv γ s) * deriv (deriv γ) s).im = N s from rfl, h9, h5,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hconst : ∀ s ∈ Ioo α β, tangentDist γ s - a * Real.log (‖γ s‖ / 1) =
      tangentDist γ s₀ - a * Real.log (‖γ s₀‖ / 1) := fun s hs =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hG s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hG s hs).deriv) hs hs₀
  generalize tangentDist γ s₀ - a * Real.log (‖γ s₀‖ / 1) = d at hconst
  refine ⟨a, Real.exp (-(d / a)), ha, Real.exp_pos _, hγ1', hd, h0, fun s hs => ?_⟩
  have h5 := hconst s hs
  rw [div_one] at h5
  rw [Real.log_div (norm_ne_zero_iff.2 (h0 s hs)) (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  linear_combination h5

/-- The converse: on the curve `p = a log (ρ/c)` the radius of curvature is `ρ²/|a|`, at all points
where `ρ' ≠ 0` and the second derivative exists. Here `ρ ρ' = x x' + y y'`. For `a = 0` both sides
are `0`, which is the value of `x / 0` in the library. -/
theorem IsEulerArc.curvRadius_eq {γ : ℝ → ℂ} {a c α β s : ℝ} (hc : 0 < c)
    (h : IsEulerArc a c γ α β) (hs : s ∈ Ioo α β) (h2 : DifferentiableAt ℝ (deriv γ) s)
    (hρ : (starRingEnd ℂ (γ s) * deriv γ s).re ≠ 0) : curvRadius γ s = ‖γ s‖ ^ 2 / |a| := by
  have h1 := h.differentiableAt s hs
  have hX : HasDerivAt (fun t => (γ t).re) (deriv γ s).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1.hasDerivAt
  have hY : HasDerivAt (fun t => (γ t).im) (deriv γ s).im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1.hasDerivAt
  have h5 : (γ s).re ^ 2 + (γ s).im ^ 2 = ‖γ s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h6 : 0 < ‖γ s‖ := norm_pos_iff.2 (h.ne_zero s hs)
  have h7 : 0 < ‖deriv γ s‖ := norm_pos_iff.2 (h.deriv_ne_zero s hs)
  have h8 := hasDerivAt_logRadius hc hX hY (by rw [h5]; positivity)
  simp only [← Complex.norm_eq_sqrt_sq_add_sq] at h8
  have h9 := (hasDerivAt_tangentDist h1 h2 (h.deriv_ne_zero s hs)).unique
    ((h8.const_mul a).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) h.equation))
  have h10 : (starRingEnd ℂ (γ s) * deriv γ s).re =
      (γ s).re * (deriv γ s).re + (γ s).im * (deriv γ s).im := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [← h10, h5, mul_div_left_comm a] at h9
  have h11 := mul_left_cancel₀ hρ h9
  rw [div_eq_div_iff (by positivity) (by positivity)] at h11
  have h12 := congrArg abs h11
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos h6 2), abs_of_pos (pow_pos h7 3)] at h12
  rw [curvRadius]
  rcases eq_or_ne a 0 with rfl | ha
  · have h13 : (starRingEnd ℂ (deriv γ s) * deriv (deriv γ) s).im = 0 := by
      rw [zero_mul] at h11
      exact (mul_eq_zero.1 h11).resolve_right (pow_ne_zero 2 h6.ne')
    rw [h13, abs_zero, div_zero, div_zero]
  · have h14 : |(starRingEnd ℂ (deriv γ s) * deriv (deriv γ) s).im| ≠ 0 := by
      intro h15
      rw [h15, zero_mul] at h12
      exact (mul_pos (abs_pos.2 ha) (pow_pos h7 3)).ne h12
    rw [div_eq_div_iff h14 (abs_ne_zero.2 ha)]
    linear_combination -h12

/-- **Proposition 8.4 for the curve with the radius of curvature `R = ρ²/k`.** Along an arc on which
`ρ` is not constant, no polynomial `F ≠ 0` in three variables satisfies `F(x, y, y') = 0`. -/
theorem euler_curve_of_curvRadius {γ : ℝ → ℂ} {α β k : ℝ} (hk : 0 < k)
    (hγ : ContDiffOn ℝ 2 γ (Ioo α β)) (hd : ∀ s ∈ Ioo α β, deriv γ s ≠ 0)
    (h0 : ∀ s ∈ Ioo α β, γ s ≠ 0) (hR : ∀ s ∈ Ioo α β, curvRadius γ s = ‖γ s‖ ^ 2 / k)
    (hρ : ¬ ∃ r, ∀ s ∈ Ioo α β, ‖γ s‖ = r) :
    ¬ ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ ∀ s ∈ Ioo α β, (deriv γ s).re ≠ 0 →
      MvPolynomial.eval ![(γ s).re, (γ s).im, (deriv γ s).im / (deriv γ s).re] F = 0 := by
  obtain ⟨a, c, ha, hc, h⟩ := isEulerArc_of_curvRadius hk hγ hd h0 hR
  refine euler_curve ?_ hc h hρ
  rcases ha with rfl | rfl
  exacts [hk.ne', (neg_neg_of_pos hk).ne]

/-! ### Existence of arcs -/

/-- The value `a t e^{-t} / c` of `sin μ` on the Euler curve at the distance `ρ = c e^t` from the
origin. -/
noncomputable def eulerSin (a c t : ℝ) : ℝ := a * t * Real.exp (-t) / c

lemma continuous_eulerSin (a c : ℝ) : Continuous (eulerSin a c) := by
  unfold eulerSin; fun_prop

/-- **Arcs of the Euler curve.** Let `|a t e^{-t}| < c` for all `t` in an interval. Then there is an
arc of the Euler curve with the parameter `t = log (ρ/c)`, and its polar angle `ω₀` at one parameter
`t₀` is arbitrary. The curve satisfies `γ' = γ (1 + i tan μ)`, so its polar angle is an integral of
`tan μ`. -/
theorem exists_eulerArc {a c α β t₀ : ℝ} (hc : 0 < c)
    (h : ∀ t ∈ Ioo α β, |eulerSin a c t| < 1) (ht₀ : t₀ ∈ Ioo α β) (ω₀ : ℝ) :
    ∃ γ : ℝ → ℂ, IsEulerArc a c γ α β ∧
      γ t₀ = c * Real.exp t₀ * Complex.exp (ω₀ * Complex.I) ∧ ∀ t ∈ Ioo α β,
        ‖γ t‖ = c * Real.exp t ∧ HasDerivAt γ
          (γ t * (1 + ((eulerSin a c t / √(1 - eulerSin a c t ^ 2) : ℝ) : ℂ) * Complex.I)) t := by
  set f : ℝ → ℝ := fun t => eulerSin a c t / √(1 - eulerSin a c t ^ 2) with hf
  have hpos : ∀ t ∈ Ioo α β, 0 < 1 - eulerSin a c t ^ 2 := fun t ht => by
    have := (sq_lt_one_iff_abs_lt_one _).2 (h t ht)
    linarith
  have hfc : ContinuousOn f (Ioo α β) := by
    refine (continuous_eulerSin a c).continuousOn.div ?_ fun t ht =>
      (Real.sqrt_pos.2 (hpos t ht)).ne'
    exact (continuous_const.sub ((continuous_eulerSin a c).pow 2)).sqrt.continuousOn
  set ω : ℝ → ℝ := fun t => ω₀ + ∫ u in t₀..t, f u with hω
  have hωd : ∀ t ∈ Ioo α β, HasDerivAt ω (f t) t := by
    intro t ht
    refine (intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_).const_add ω₀
    · exact (hfc.mono (ordConnected_Ioo.uIcc_subset ht₀ ht)).intervalIntegrable
    · exact hfc.stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact hfc.continuousAt (isOpen_Ioo.mem_nhds ht)
  set γ : ℝ → ℂ := fun t => c * Complex.exp (t + ω t * Complex.I) with hγ
  have hγd : ∀ t ∈ Ioo α β, HasDerivAt γ (γ t * (1 + (f t : ℂ) * Complex.I)) t := by
    intro t ht
    have h1 := (((hasDerivAt_id t).ofReal_comp.add
      ((hωd t ht).ofReal_comp.mul_const Complex.I)).cexp).const_mul (c : ℂ)
    refine h1.congr_deriv ?_
    simp [hγ]
    ring
  have hγn : ∀ t, ‖γ t‖ = c * Real.exp t := by
    intro t
    simp [hγ, Complex.norm_exp, abs_of_pos hc]
  have hγ0 : ∀ t, γ t ≠ 0 := fun t => by
    rw [← norm_ne_zero_iff, hγn]; positivity
  refine ⟨γ, ⟨fun t ht => (hγd t ht).differentiableAt, fun t ht => ?_, fun t _ => hγ0 t,
    fun t ht => ?_⟩, ?_, fun t ht => ⟨hγn t, hγd t ht⟩⟩
  · rw [(hγd t ht).deriv]
    refine mul_ne_zero (hγ0 t) fun h0 => ?_
    have := congrArg Complex.re h0
    simp at this
  · have h1 := hpos t ht
    have h2 := Real.sqrt_pos.2 h1
    have h3 : ‖(1 + (f t : ℂ) * Complex.I)‖ = (√(1 - eulerSin a c t ^ 2))⁻¹ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_inv]
      congr 1
      simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero, Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
        zero_add, hf]
      rw [div_pow, Real.sq_sqrt h1.le]
      field_simp
      ring
    have h4 : (starRingEnd ℂ (γ t) * (γ t * (1 + (f t : ℂ) * Complex.I))).im =
        ‖γ t‖ ^ 2 * f t := by
      rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul]
      simp
    have h5 : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.2 (hγ0 t)
    rw [tangentDist, (hγd t ht).deriv, h4, norm_mul (γ t), h3, hγn, mul_div_cancel_left₀ _ hc.ne',
      Real.log_exp]
    rw [hγn] at h5
    simp only [hf]
    generalize √(1 - eulerSin a c t ^ 2) = q at h2
    simp only [eulerSin, Real.exp_neg]
    field_simp
  · simp [hγ, hω, Complex.exp_add, mul_assoc]

/-- **Arcs of the Euler curve exist** for all `a` and `c > 0`, with a distance `ρ` that is not
constant. -/
theorem exists_euler_curve (a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ (γ : ℝ → ℂ) (α β : ℝ), α < β ∧
    IsEulerArc a c γ α β ∧ ¬ ∃ r, ∀ s ∈ Ioo α β, ‖γ s‖ = r := by
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), |eulerSin a c t| < 1 := by
    refine (continuous_eulerSin a c).abs.continuousAt.eventually_lt_const ?_
    simp [eulerSin]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h0
  rw [Real.ball_eq_Ioo] at hball
  have hlt : 0 - ε < 0 + ε := by linarith
  obtain ⟨γ, hγ, -, hγn⟩ := exists_eulerArc (t₀ := 0) hc hball ⟨by linarith, by linarith⟩ 0
  refine ⟨γ, _, _, hlt, hγ, ?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨u, hu1, hu2⟩ := exists_between hlt
  obtain ⟨v, hv1, hv2⟩ := exists_between hu2
  have h1 := (hγn u ⟨hu1, hu2⟩).1.symm.trans ((hr u ⟨hu1, hu2⟩).trans
    ((hr v ⟨hu1.trans hv1, hv2⟩).symm.trans (hγn v ⟨hu1.trans hv1, hv2⟩).1))
  exact hv1.ne (Real.exp_injective (mul_left_cancel₀ hc.ne' h1))

/-- **Graphs that satisfy the equation of the Euler curve exist** for all `a` and `c > 0`, with a
distance `ρ` that is not constant. -/
theorem exists_euler_graph (a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ (y : ℝ → ℝ) (α β : ℝ), α < β ∧
    (∀ x ∈ Ioo α β, DifferentiableAt ℝ y x) ∧
    (∀ x ∈ Ioo α β, (x * deriv y x - y x) / √(1 + deriv y x ^ 2) =
      a * Real.log (√(x ^ 2 + y x ^ 2) / c)) ∧
    ¬ ∃ r, ∀ x ∈ Ioo α β, √(x ^ 2 + y x ^ 2) = r := by
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), |eulerSin a c t| < 1 := by
    refine (continuous_eulerSin a c).abs.continuousAt.eventually_lt_const ?_
    simp [eulerSin]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h0
  rw [Real.ball_eq_Ioo] at hball
  have h00 : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨γ, hγ, hγ0, hγn⟩ := exists_eulerArc hc hball h00 0
  set f : ℝ → ℝ := fun t => eulerSin a c t / √(1 - eulerSin a c t ^ 2) with hf
  have hJ : Ioo (0 - ε) (0 + ε) ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h00
  -- the derivative is continuous at `0`, and the tangent is not vertical there
  have hd : ∀ t ∈ Ioo (0 - ε) (0 + ε), deriv γ t = γ t * (1 + (f t : ℂ) * Complex.I) :=
    fun t ht => (hγn t ht).2.deriv
  have hfc : ContinuousAt f 0 := by
    refine (continuous_eulerSin a c).continuousAt.div
      (continuous_const.sub ((continuous_eulerSin a c).pow 2)).sqrt.continuousAt ?_
    simp [eulerSin]
  have hdc : ContinuousAt (deriv γ) 0 := by
    have h1 : ContinuousAt (fun t => γ t * (1 + (f t : ℂ) * Complex.I)) 0 :=
      (hγn 0 h00).2.continuousAt.mul (continuousAt_const.add
        ((Complex.continuous_ofReal.continuousAt.comp hfc).mul continuousAt_const))
    exact h1.congr (Filter.eventually_of_mem hJ fun t ht => (hd t ht).symm)
  have hd0 : 0 < (deriv γ 0).re := by
    have h1 : f 0 = 0 := by simp [hf, eulerSin]
    rw [hd 0 h00, hγ0, h1]
    simpa using hc
  have hX : ∀ t ∈ Ioo (0 - ε) (0 + ε), HasDerivAt (fun t => (γ t).re) (deriv γ t).re t :=
    fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hγ.differentiableAt t ht).hasDerivAt
  have hY : ∀ t ∈ Ioo (0 - ε) (0 + ε), HasDerivAt (fun t => (γ t).im) (deriv γ t).im t :=
    fun t ht => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ.differentiableAt t ht).hasDerivAt
  have hXc : ContinuousAt (fun t => (deriv γ t).re) 0 :=
    Complex.continuous_re.continuousAt.comp hdc
  -- the inverse of the abscissa
  have hstrict : HasStrictDerivAt (fun t => (γ t).re) (deriv γ 0).re 0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Filter.eventually_of_mem hJ hX) hXc
  set e := (hstrict.hasStrictFDerivAt_equiv hd0.ne').toOpenPartialHomeomorph (fun t => (γ t).re)
    with he
  have hecoe : ∀ t, e t = (γ t).re := fun t => rfl
  have hmem : (0 : ℝ) ∈ e.source :=
    (hstrict.hasStrictFDerivAt_equiv hd0.ne').mem_toOpenPartialHomeomorph_source
  have hgood : ∀ᶠ x in 𝓝 (e 0), x ∈ e.target ∧ e.symm x ∈ Ioo (0 - ε) (0 + ε) ∧
      0 < (deriv γ (e.symm x)).re := by
    have h1 : Tendsto e.symm (𝓝 (e 0)) (𝓝 0) := e.tendsto_symm hmem
    exact (e.open_target.eventually_mem (e.map_source hmem)).and
      ((h1.eventually hJ).and (h1.eventually (hXc.eventually_const_lt hd0)))
  obtain ⟨η, hη, hball'⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  rw [Real.ball_eq_Ioo] at hball'
  have hre : ∀ x ∈ Ioo (e 0 - η) (e 0 + η), (γ (e.symm x)).re = x := fun x hx =>
    e.right_inv (hball' x hx).1
  have hnorm : ∀ x ∈ Ioo (e 0 - η) (e 0 + η),
      √(x ^ 2 + (γ (e.symm x)).im ^ 2) = ‖γ (e.symm x)‖ := fun x hx => by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre x hx]
  have hy : ∀ x ∈ Ioo (e 0 - η) (e 0 + η), HasDerivAt (fun x => (γ (e.symm x)).im)
      ((deriv γ (e.symm x)).im * ((deriv γ (e.symm x)).re)⁻¹) x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hball' x hx
    exact (hY _ h2).comp x (e.hasDerivAt_symm h1 h3.ne' (hX _ h2))
  refine ⟨fun x => (γ (e.symm x)).im, e 0 - η, e 0 + η, by linarith,
    fun x hx => (hy x hx).differentiableAt, fun x hx => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hball' x hx
    rw [hnorm x hx, ← hγ.equation _ h2, (hy x hx).deriv, tangentDist,
      Complex.norm_eq_sqrt_sq_add_sq (deriv γ (e.symm x))]
    have h4 : (starRingEnd ℂ (γ (e.symm x)) * deriv γ (e.symm x)).im =
        x * (deriv γ (e.symm x)).im - (γ (e.symm x)).im * (deriv γ (e.symm x)).re := by
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, hre x hx]
      ring
    rw [h4]
    generalize (deriv γ (e.symm x)).re = p at h3
    generalize (deriv γ (e.symm x)).im = q
    have h5 : √(p ^ 2 + q ^ 2) = p * √(1 + (q * p⁻¹) ^ 2) := by
      rw [show p ^ 2 + q ^ 2 = p ^ 2 * (1 + (q * p⁻¹) ^ 2) by field_simp,
        Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq h3.le]
    have h6 : 0 < √(1 + (q * p⁻¹) ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [h5]
    field_simp
  · rintro ⟨r, hr⟩
    obtain ⟨u, hu1, hu2⟩ := exists_between (by linarith : e 0 - η < e 0 + η)
    obtain ⟨v, hv1, hv2⟩ := exists_between hu2
    have hu : u ∈ Ioo (e 0 - η) (e 0 + η) := ⟨hu1, hu2⟩
    have hv : v ∈ Ioo (e 0 - η) (e 0 + η) := ⟨hu1.trans hv1, hv2⟩
    have h1 := (hr u hu).trans (hr v hv).symm
    simp only at h1
    rw [hnorm u hu, hnorm v hv, (hγn _ (hball' u hu).2.1).1, (hγn _ (hball' v hv).2.1).1] at h1
    have h2 := Real.exp_injective (mul_left_cancel₀ hc.ne' h1)
    exact hv1.ne (by rw [← hre u hu, ← hre v hv, h2])

end AstroidTower
