/-
"The Measure Deformation Bridge", Section 1.2, for the words "the lowest-weight vector of the
weight-`k` discrete series": the rotations in the model on holomorphic functions.

The group acts on the holomorphic functions on the upper half-plane by `F ↦ F|_k γ`, `slash k γ`,
and the vector is `v(τ) = (τ + i)^{-k}`.

* `holVec_rotation`: `v|_k r_θ = e^{ikθ} v` for the rotation `r_θ`, `|θ| < π`. So `v` has weight
  `k`.
* `kType_iff`: if a holomorphic function `F ≠ 0` satisfies `F|_k r_θ = e^{imθ} F` for small `θ`,
  then `m = k + 2n` with `n = 0, 1, 2, …`, and `F` is a multiple of `((τ-i)/(τ+i))^n v`. So `k` is
  the lowest weight, and `v` is the only vector of this weight, up to a factor.

Proof of the second statement. The derivative at `θ = 0` is `(1+τ²)F' + kτF = imF`. If `F` has a
zero of order `n` at `i`, the leading terms at `i` give `m = k + 2n`. Then
`F (τ+i)^{n+k} (τ-i)^{-n}` has derivative zero near `i`, and the identity theorem extends the
formula to the half-plane.
-/
import MeasureDeformation.Intertwiners
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness

namespace MeasureDeformation

open Complex Filter Topology

/-- The rotation `r_θ = (cos θ, sin θ; -sin θ, cos θ)`. -/
noncomputable def SL2.rot (θ : ℝ) : SL2 :=
  ⟨Real.cos θ, Real.sin θ, -Real.sin θ, Real.cos θ, by
    linear_combination Real.sin_sq_add_cos_sq θ⟩

/-- The vector `v(τ) = (τ + i)^{-k}`, with the principal value of the power. -/
noncomputable def holVec (k : ℝ) (τ : ℂ) : ℂ := (τ + I) ^ (-k : ℂ)

lemma add_I_mem {τ : ℂ} (hτ : 0 < τ.im) : τ + I ∈ slitPlane :=
  mem_slitPlane_iff.2 (.inr (by rw [add_im, I_im]; positivity))

lemma add_I_ne {τ : ℂ} (hτ : 0 < τ.im) : τ + I ≠ 0 := slitPlane_ne_zero (add_I_mem hτ)

lemma act_pos (γ : SL2) {τ : ℂ} (hτ : 0 < τ.im) : 0 < (γ.act τ).im := by
  rw [act_im γ hτ]
  exact div_pos hτ (pow_pos (norm_pos_iff.2 (den_ne_zero γ hτ)) 2)

lemma den_rot (θ : ℝ) (τ : ℂ) : (SL2.rot θ).den τ = -sin θ * τ + cos θ := by
  simp [SL2.den, SL2.rot]

lemma exp_mul_I' (θ : ℝ) : exp (θ * I) = cos θ + sin θ * I := exp_mul_I _

lemma exp_neg_mul_I' (θ : ℝ) : exp (-(θ * I)) = cos θ - sin θ * I := by
  rw [← neg_mul, exp_mul_I, cos_neg, sin_neg]; ring

/-- `r_θ τ + i = e^{-iθ} (τ + i)/(cτ + d)`. -/
lemma act_rot_add (θ : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    (SL2.rot θ).act τ + I = exp (-(θ * I)) * (τ + I) / (SL2.rot θ).den τ := by
  have h0 := den_ne_zero (SL2.rot θ) hτ
  rw [eq_div_iff h0, add_mul, SL2.act, div_mul_cancel₀ _ h0, exp_neg_mul_I', den_rot]
  simp only [SL2.rot, ofReal_cos, ofReal_sin]
  linear_combination sin θ * I_sq

/-- `r_θ τ - i = e^{iθ} (τ - i)/(cτ + d)`. -/
lemma act_rot_sub (θ : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    (SL2.rot θ).act τ - I = exp (θ * I) * (τ - I) / (SL2.rot θ).den τ := by
  have h0 := den_ne_zero (SL2.rot θ) hτ
  rw [eq_div_iff h0, sub_mul, SL2.act, div_mul_cancel₀ _ h0, exp_mul_I', den_rot]
  simp only [SL2.rot, ofReal_cos, ofReal_sin]
  linear_combination sin θ * I_sq

lemma isPreconnected_im_pos : IsPreconnected {τ : ℂ | 0 < τ.im} :=
  ((convex_Ioi (0 : ℝ)).is_linear_preimage imLm.isLinear).isPreconnected

/-- `log(cτ + d) + log(r_θ τ + i) - log(τ + i) = -iθ` for `|θ| < π`. The left side is locally
constant, and its value at `τ = i` is `log e^{-iθ}`. -/
lemma log_rot {θ : ℝ} (hθ : |θ| < Real.pi) {τ : ℂ} (hτ : 0 < τ.im) :
    log ((SL2.rot θ).den τ) + log ((SL2.rot θ).act τ + I) - log (τ + I) = -(θ * I) := by
  have hd : ∀ τ : ℂ, 0 < τ.im → HasDerivAt (fun τ => log ((SL2.rot θ).den τ) +
      log ((SL2.rot θ).act τ + I) - log (τ + I)) 0 τ := fun τ hτ => by
    have h0 := den_ne_zero (SL2.rot θ) hτ
    have h1 := (hasDerivAt_log_den (SL2.rot θ) hτ).add
      (((hasDerivAt_act (SL2.rot θ) hτ).add_const I).clog (add_I_mem (act_pos _ hτ)))
    refine (h1.sub (((hasDerivAt_id τ).add_const I).clog (add_I_mem hτ))).congr_deriv ?_
    have h2 := add_I_ne hτ
    have h3 := exp_ne_zero (-(θ * I))
    have h4 : exp (-(θ * I)) * (SL2.rot θ).c * (τ + I) + 1 =
        exp (-(θ * I)) * (SL2.rot θ).den τ := by
      rw [exp_neg_mul_I', den_rot]
      simp only [SL2.rot, ofReal_neg, ofReal_sin]
      linear_combination (sin θ) ^ 2 * I_sq - sin_sq_add_cos_sq (θ : ℂ)
    rw [act_rot_add θ hτ]
    simp only [id]
    field_simp
    linear_combination h4
  have h1 := IsOpen.is_const_of_deriv_eq_zero (isOpen_lt continuous_const continuous_im)
    isPreconnected_im_pos (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hτ (show (0 : ℝ) < I.im by simp)
  rw [h1]
  have h2 : (SL2.rot θ).den I = exp (-(θ * I)) := by
    rw [den_rot, exp_neg_mul_I']; ring
  have h3 : (SL2.rot θ).act I + I = I + I := by
    rw [act_rot_add θ (by simp), h2, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  obtain ⟨h4, h5⟩ := abs_lt.1 hθ
  have h6 : (-(θ * I) : ℂ).im = -θ := by simp
  rw [h2, h3, log_exp (by rw [h6]; linarith) (by rw [h6]; linarith)]
  ring

/-- **The vector `v(τ) = (τ + i)^{-k}` has weight `k`** (Section 1.2): `v|_k r_θ = e^{ikθ} v` on the
upper half-plane, for every real `k` and `|θ| < π`. -/
theorem holVec_rotation (k : ℝ) {θ : ℝ} (hθ : |θ| < Real.pi) {τ : ℂ} (hτ : 0 < τ.im) :
    slash k (SL2.rot θ) (holVec k) τ = exp (k * θ * I) * holVec k τ := by
  rw [slash, holVec, holVec, cpow_def_of_ne_zero (den_ne_zero _ hτ),
    cpow_def_of_ne_zero (add_I_ne (act_pos _ hτ)), cpow_def_of_ne_zero (add_I_ne hτ), ← exp_add,
    ← exp_add]
  congr 1
  linear_combination (-k : ℂ) * log_rot hθ hτ

/-- The infinitesimal rotation: `d/dθ (F|_k r_θ)(τ) = (1+τ²) F'(τ) + kτ F(τ)` at `θ = 0`. -/
lemma hasDerivAt_rot (k : ℝ) {F : ℂ → ℂ} {τ : ℂ} (hF : DifferentiableAt ℂ F τ) :
    HasDerivAt (fun θ : ℝ => slash k (SL2.rot θ) F τ)
      ((1 + τ ^ 2) * deriv F τ + k * τ * F τ) 0 := by
  have hs : HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have hc : HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ)) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have d0 : (SL2.rot 0).den τ = 1 := by simp [den_rot]
  have a0 : (SL2.rot 0).act τ = τ := by rw [SL2.act, d0]; simp [SL2.rot]
  have h1 : HasDerivAt (fun θ : ℝ => (SL2.rot θ).den τ) (-τ) 0 := by
    refine ((hs.neg.mul_const τ).add hc).congr_deriv (by ring) |>.congr_of_eventuallyEq
      (.of_forall fun θ => ?_)
    simp [den_rot]
  have h2 : HasDerivAt (fun θ : ℝ => (SL2.rot θ).den τ ^ (-k : ℂ)) (k * τ) 0 := by
    have h3 : HasDerivAt (fun z : ℂ => z ^ (-k : ℂ)) (-k : ℂ) ((SL2.rot 0).den τ) := by
      rw [d0]
      simpa using (hasDerivAt_id (1 : ℂ)).cpow_const (c := (-k : ℂ)) (by simp)
    refine (h3.comp 0 h1).congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun θ : ℝ => (SL2.rot θ).act τ) (1 + τ ^ 2) 0 := by
    refine (((hc.mul_const τ).add hs).div h1 (by rw [d0]; exact one_ne_zero)).congr_deriv ?_
    rw [d0]; simp; ring
  have h4 : HasDerivAt (fun θ : ℝ => F ((SL2.rot θ).act τ)) (deriv F τ * (1 + τ ^ 2)) 0 := by
    have h5 : HasDerivAt F (deriv F τ) ((SL2.rot 0).act τ) := by rw [a0]; exact hF.hasDerivAt
    exact h5.comp 0 h3
  refine (h2.mul h4).congr_deriv ?_
  rw [d0, a0, one_cpow]; ring

/-- **The weights that occur, and the lowest one** (Section 1.2). Let `F ≠ 0` be a holomorphic
function on the upper half-plane. The rotations multiply `F` by a character, `F|_k r_θ = e^{imθ} F`
for `θ` near `0`, if and only if `m = k + 2n` for some `n = 0, 1, 2, …` and `F` is a multiple of
`((τ-i)/(τ+i))^n (τ+i)^{-k}`. So the lowest weight is `k`, and up to a factor `v = (τ+i)^{-k}` is
the only vector of this weight. -/
theorem kType_iff (k : ℝ) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {τ | 0 < τ.im})
    (h0 : ∃ τ : ℂ, 0 < τ.im ∧ F τ ≠ 0) (m : ℂ) :
    (∀ τ : ℂ, 0 < τ.im → ∀ᶠ θ : ℝ in 𝓝 0, slash k (SL2.rot θ) F τ = exp (m * θ * I) * F τ) ↔
      ∃ n : ℕ, m = k + 2 * n ∧ ∃ c : ℂ, c ≠ 0 ∧
        ∀ τ : ℂ, 0 < τ.im → F τ = c * ((τ - I) / (τ + I)) ^ n * holVec k τ := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const continuous_im
  constructor
  · intro h
    -- the differential equation
    have ode : ∀ τ : ℂ, 0 < τ.im → (1 + τ ^ 2) * deriv F τ + k * τ * F τ = I * m * F τ := by
      intro τ hτ
      have h1 := hasDerivAt_rot k (hF.differentiableAt (hU.mem_nhds hτ))
      have h2 : HasDerivAt (fun θ : ℝ => exp (m * θ * I) * F τ) (I * m * F τ) 0 := by
        have h3 : HasDerivAt (fun θ : ℝ => m * (θ : ℂ) * I) (m * I) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul m).mul_const I
        refine (h3.cexp.mul_const (F τ)).congr_deriv ?_
        rw [ofReal_zero, mul_zero, zero_mul, exp_zero]; ring
      exact h1.unique (h2.congr_of_eventuallyEq (h τ hτ))
    have hI : (0 : ℝ) < I.im := by simp
    have hA : AnalyticOnNhd ℂ F {τ | 0 < τ.im} := hF.analyticOnNhd hU
    have hne : ¬ ∀ᶠ z in 𝓝 I, F z = 0 := fun h1 => by
      obtain ⟨τ, hτ, hτ'⟩ := h0
      exact hτ' (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_im_pos hI h1 hτ)
    obtain ⟨n, g, hg, hg0, hFg⟩ :=
      ((hA I hI).exists_eventuallyEq_pow_smul_nonzero_iff).2 hne
    -- the equation for `g` at the points near `i`
    have h1 : ∀ᶠ z in 𝓝 I, 0 < z.im ∧ F =ᶠ[𝓝 z] (fun w => (w - I) ^ n * g w) ∧ AnalyticAt ℂ g z :=
      (hU.eventually_mem hI).and ((hFg.eventually_nhds).and hg.eventually_analyticAt)
    have h2 : ∀ᶠ z in 𝓝[≠] I, (z + I) * (n * g z + (z - I) * deriv g z) + k * z * g z =
        I * m * g z := by
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzI
      obtain ⟨hz, hz1, hz2⟩ := hz
      have hzI : z - I ≠ 0 := sub_ne_zero.2 hzI
      have h3 : HasDerivAt (fun w => (w - I) ^ n * g w)
          ((n * (z - I) ^ (n - 1)) * g z + (z - I) ^ n * deriv g z) z := by
        have h4 := (((hasDerivAt_id z).sub_const I).pow n).mul hz2.differentiableAt.hasDerivAt
        refine h4.congr_deriv ?_
        simp
      have h4 := ode z hz
      rw [hz1.deriv_eq, h3.deriv, hz1.self_of_nhds] at h4
      have h5 : (z - I) * (n * (z - I) ^ (n - 1)) = n * (z - I) ^ n := by
        rcases n with _ | n
        · simp
        · rw [Nat.add_sub_cancel]; push_cast; ring
      have h6 : (z - I) ^ n ≠ 0 := pow_ne_zero n hzI
      refine mul_left_cancel₀ h6 ?_
      have h7 : (1 + z ^ 2 : ℂ) = (z + I) * (z - I) := by linear_combination I_sq
      rw [h7] at h4
      linear_combination h4 - (z + I) * g z * h5
    have hgc := hg.continuousAt
    have hgd : ContinuousAt (deriv g) I := hg.deriv.continuousAt
    have h3 : ∀ᶠ z in 𝓝 I, (z + I) * (n * g z + (z - I) * deriv g z) + k * z * g z =
        I * m * g z :=
      (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (by fun_prop) (by fun_prop)).1 h2
    have hm : m = k + 2 * n := by
      have h4 := h3.self_of_nhds
      have h5 : I * g I * (m - (k + 2 * n)) = 0 := by linear_combination -h4
      exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (mul_ne_zero I_ne_zero hg0))
    have h4 : ∀ᶠ z in 𝓝 I, (z + I) * deriv g z = -(k + n) * g z := by
      refine (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (by fun_prop)
        (by fun_prop)).1 ?_
      filter_upwards [h2, self_mem_nhdsWithin] with z hz hzI
      refine mul_left_cancel₀ (sub_ne_zero.2 hzI) ?_
      rw [hm] at hz
      linear_combination hz
    -- `g (τ+i)^{n+k}` is constant near `i`
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h4)
    have h5 : ∀ z ∈ Metric.ball I r,
        HasDerivAt (fun z => g z * (z + I) ^ (n + k : ℂ)) 0 z := fun z hz => by
      obtain ⟨⟨hz0, -, hz1⟩, hz2⟩ := hball z hz
      have h6 := hz1.differentiableAt.hasDerivAt.mul
        (((hasDerivAt_id z).add_const I).cpow_const (c := (n + k : ℂ)) (add_I_mem hz0))
      refine h6.congr_deriv ?_
      have h7 := add_I_ne hz0
      simp only [id]
      rw [cpow_sub _ _ h7, cpow_one]
      field_simp
      linear_combination (z + I) ^ (n + k : ℂ) * hz2
    set c : ℂ := g I * (I + I) ^ (n + k : ℂ) with hc
    have h6 : ∀ z ∈ Metric.ball I r, g z * (z + I) ^ (n + k : ℂ) = c := fun z hz =>
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
        (fun w hw => (h5 w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (h5 w hw).deriv) hz (Metric.mem_ball_self hr)
    refine ⟨n, hm, c, mul_ne_zero hg0 fun h7 => ?_, ?_⟩
    · rw [cpow_eq_zero_iff] at h7
      exact add_I_ne hI h7.1
    · have h7 : AnalyticOnNhd ℂ (fun τ => c * ((τ - I) / (τ + I)) ^ n * holVec k τ)
          {τ | 0 < τ.im} := by
        refine DifferentiableOn.analyticOnNhd (fun τ hτ => ?_) hU
        have h8 := add_I_ne hτ
        have h9 : DifferentiableAt ℂ (holVec k) τ :=
          (((hasDerivAt_id τ).add_const I).cpow_const (c := (-k : ℂ))
            (add_I_mem hτ)).differentiableAt
        exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))
      refine fun τ hτ => hA.eqOn_of_preconnected_of_eventuallyEq h7 isPreconnected_im_pos hI ?_ hτ
      filter_upwards [hFg, Metric.ball_mem_nhds I hr] with z hz hzr
      have hz0 := (hball z hzr).1.1
      have h8 := add_I_ne hz0
      rw [hz, ← h6 z hzr, holVec, smul_eq_mul, cpow_add _ _ h8, cpow_neg, cpow_natCast, div_pow]
      have h9 : (z + I) ^ (k : ℂ) ≠ 0 := fun h => h8 (cpow_eq_zero_iff _ _ |>.1 h).1
      field_simp
  · rintro ⟨n, rfl, c, -, h⟩ τ hτ
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos] with θ hθ
    have hθ : |θ| < Real.pi := by simpa using hθ
    have h1 := holVec_rotation k hθ hτ
    have h2 := act_pos (SL2.rot θ) hτ
    have h3 : (((SL2.rot θ).act τ - I) / ((SL2.rot θ).act τ + I)) =
        exp (2 * θ * I) * ((τ - I) / (τ + I)) := by
      have h4 := den_ne_zero (SL2.rot θ) hτ
      have h5 := add_I_ne hτ
      have h6 : exp (θ * I) = exp (2 * θ * I) * exp (-(θ * I)) := by rw [← exp_add]; congr 1; ring
      have h7 := exp_ne_zero (-(θ * I))
      rw [act_rot_add θ hτ, act_rot_sub θ hτ, h6]
      field_simp
    rw [slash] at h1 ⊢
    rw [h _ h2, h τ hτ, h3, mul_pow, ← exp_nat_mul,
      show ((k + 2 * n : ℂ) * θ * I) = n * (2 * θ * I) + k * θ * I by ring, exp_add]
    linear_combination (c * (exp (n * (2 * θ * I)) * ((τ - I) / (τ + I)) ^ n)) * h1

end MeasureDeformation
