/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", equation (13): Gauss's continued
fraction for `z ∈ ℂ ∖ [1, ∞)`,
`₂F₁(a,b+1;c+1;z)/₂F₁(a,b;c;z) = 1/(1 - α₁z/(1 - α₂z/(1 - ⋯)))` with the coefficients (14).

The paper cites this statement. The proof has three steps.
* Near `z = 0` all `|α_n z| ≤ 1/8`, so the convergents are bounded (`worpitzky`). The difference
  `F₁ - F₀ A_n/B_n = α₁⋯α_n zⁿ F_{n+1}/B_n` is `zⁿ` times an analytic function, so by the maximum
  principle it is at most `C (|z|/ρ)ⁿ` (`gauss_near_zero`).
* For `|z| < 1` the fraction cut at a high level satisfies `|α_n z| ≤ q/4`, `q < 1`, and converges
  uniformly. The value is continued from `0` (`gauss_disc`).
* For `z ∉ [0, ∞)` put `z = -1/w²` with `Re w > 0`. The fraction becomes
  `w/(w + α₁/(w + α₂/(w + ⋯)))`. Since `α_n → 1/4`, the coefficients are close to positive numbers
  from some level on, and the convergence is uniform for `Re w > r`. The value is continued in `w`
  from large `w` (`gauss_slit`).
-/
import NAKFractions.GaussCut
import NAKFractions.Continuation
import Mathlib.Analysis.Complex.AbsMax

namespace NAKFractions

open Finset Filter Topology Complex

variable {a b c : ℂ}

/-! ### Near `z = 0` -/

/-- Near `z = 0` the convergents tend to the ratio. -/
lemma gauss_near_zero (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) :
    ∀ᶠ z in 𝓝 (0 : ℂ), hyperF a b c z ≠ 0 ∧ (∀ n, gaussDen a b c z n ≠ 0) ∧
      Tendsto (fun n => gaussNum a b c z n / gaussDen a b c z n) atTop
        (𝓝 (hyperF a (b + 1) (c + 1) z / hyperF a b c z)) := by
  -- a bound for the coefficients
  obtain ⟨M, hM⟩ := (tendsto_gaussCoeff a b c).norm.bddAbove_range
  have hM' : ∀ n, ‖gaussCoeff a b c n‖ ≤ max M 1 := fun n => (hM ⟨n, rfl⟩).trans (le_max_left _ _)
  set M1 := max M 1
  have hM1 : 0 < M1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ρ : ℝ := min (1 / 4) (1 / (16 * M1)) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : 2 * ρ < 1 := by have := min_le_left (1 / 4 : ℝ) (1 / (16 * M1)); linarith
  have hρ2 : M1 * (2 * ρ) ≤ 1 / 2 / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (1 / 4 : ℝ) (1 / (16 * M1))) hM1.le
    have e : M1 * (1 / (16 * M1)) = 1 / 16 := by field_simp
    rw [e] at this
    linarith
  have hsmall : ∀ z : ℂ, ‖z‖ < 2 * ρ → ∀ n, ‖gaussCoeff a b c (n + 1) * z‖ ≤ 1 / 2 / 4 :=
    fun z hz n => by
      rw [norm_mul]
      exact (mul_le_mul (hM' _) hz.le (norm_nonneg _) hM1.le).trans hρ2
  have hB0 : ∀ z : ℂ, ‖z‖ < 2 * ρ → ∀ n, gaussDen a b c z n ≠ 0 := fun z hz n =>
    norm_pos_iff.1 (worpitzky_den (by norm_num) (hsmall z hz) n).1
  have hc1 := add_one_ne hc
  have sub : ∀ {z : ℂ}, ‖z‖ < 2 * ρ → z ∈ cutPlane := fun hz =>
    mem_cutPlane_of_norm (hz.trans hρ1)
  have dF := (hyperF_spec a b hc).1
  have dG := (hyperF_spec a (b + 1) hc1).1
  have hcomp := isCompact_closedBall (0 : ℂ) ρ
  have hmem : ∀ {z : ℂ}, z ∈ Metric.closedBall (0 : ℂ) ρ → ‖z‖ < 2 * ρ := fun hz => by
    rw [mem_closedBall_zero_iff] at hz; linarith
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuousOn
    (dF.continuousOn.mono fun z hz => sub (hmem hz))
  obtain ⟨C1, hC1⟩ := hcomp.exists_bound_of_continuousOn
    (dG.continuousOn.mono fun z hz => sub (hmem hz))
  set C := C1 + C0 * 8 with hCdef
  -- the quotients `E_n = α₁ ⋯ α_n F_{n+1}/B_n`
  set E : ℕ → ℂ → ℂ := fun n z =>
    (∏ i ∈ range n, gaussCoeff a b c (i + 1)) * gaussFam a b c (n + 1) z / gaussDen a b c z n
    with hE
  have eE : ∀ z : ℂ, ‖z‖ < 2 * ρ → ∀ n, hyperF a (b + 1) (c + 1) z -
      hyperF a b c z * (gaussNum a b c z n / gaussDen a b c z n) = z ^ n * E n z := by
    intro z hz n
    have h1 := gauss_identity (a := a) (b := b) hc (sub hz) n
    have h2 := hB0 z hz n
    simp only [hE]
    field_simp
    linear_combination h1
  have dE : ∀ n, DifferentiableOn ℂ (E n) (Metric.ball 0 (2 * ρ)) := by
    intro n
    have hsub : Metric.ball (0 : ℂ) (2 * ρ) ⊆ cutPlane := fun z hz =>
      sub (mem_ball_zero_iff.1 hz)
    have d1 : DifferentiableOn ℂ (gaussFam a b c (n + 1)) (Metric.ball 0 (2 * ρ)) :=
      (hyperF_spec _ _ (shift_ne hc (n + 1))).1.mono hsub
    have d2 : DifferentiableOn ℂ (fun z => gaussDen a b c z n) (Metric.ball 0 (2 * ρ)) :=
      differentiableOn_den (X := fun _ _ => 1) (B := fun n z => -(gaussCoeff a b c (n + 1) * z))
        (fun n => differentiableOn_const _) (fun n => by fun_prop) n
    exact (d1.const_mul _).div d2 fun z hz => hB0 z (mem_ball_zero_iff.1 hz) n
  have bound : ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ n, ‖z ^ n * E n z‖ ≤ C := by
    intro z hz n
    have hz' : z ∈ Metric.closedBall (0 : ℂ) ρ := mem_closedBall_zero_iff.2 hz
    have h1 := worpitzky (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) (hsmall z (hmem hz'))
      (Nat.zero_le n) (le_refl 0)
    rw [num_zero, zero_div, sub_zero, pow_zero, mul_one] at h1
    rw [← eE z (hmem hz')]
    refine (norm_sub_le _ _).trans (add_le_add (hC1 z hz') ?_)
    rw [norm_mul]
    refine mul_le_mul (hC0 z hz') (h1.trans (by norm_num)) (norm_nonneg _) ?_
    exact (norm_nonneg _).trans (hC0 z hz')
  have boundE : ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ n, ‖E n z‖ ≤ C / ρ ^ n := by
    intro z hz n
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 ρ)
      Metric.isBounded_ball ?_ (fun w hw => ?_) ?_
    · refine DifferentiableOn.diffContOnCl ((dE n).mono ?_)
      rw [closure_ball _ hρ0.ne']
      exact Metric.closedBall_subset_ball (by linarith)
    · rw [frontier_ball _ hρ0.ne', mem_sphere_zero_iff_norm] at hw
      have := bound w hw.le n
      rw [norm_mul, norm_pow, hw] at this
      rwa [le_div_iff₀ (by positivity), mul_comm]
    · rw [closure_ball _ hρ0.ne']; exact mem_closedBall_zero_iff.2 hz
  have F0ne : ∀ᶠ z in 𝓝 (0 : ℂ), hyperF a b c z ≠ 0 := by
    refine (dF.continuousOn.continuousAt (isOpen_cutPlane.mem_nhds zero_mem_cutPlane)).eventually_ne
      ?_
    rw [hyperF_zero a b hc]; exact one_ne_zero
  filter_upwards [F0ne, Metric.ball_mem_nhds (0 : ℂ) hρ0] with z h0 hz
  have hz1 : ‖z‖ < ρ := mem_ball_zero_iff.1 hz
  have hz2 : ‖z‖ < 2 * ρ := by linarith
  refine ⟨h0, hB0 z hz2, ?_⟩
  have t1 : Tendsto (fun n : ℕ => z ^ n * E n z) atTop (𝓝 0) := by
    have hq : ‖z‖ / ρ < 1 := (div_lt_one hρ0).2 hz1
    have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul C
    rw [mul_zero] at t2
    refine squeeze_zero_norm (fun n => ?_) t2
    rw [norm_mul, norm_pow, div_pow]
    calc ‖z‖ ^ n * ‖E n z‖ ≤ ‖z‖ ^ n * (C / ρ ^ n) := by gcongr; exact boundE z hz1.le n
      _ = _ := by ring
  have t3 := (t1.const_sub (hyperF a (b + 1) (c + 1) z)).div_const (hyperF a b c z)
  rw [sub_zero] at t3
  refine t3.congr fun n => ?_
  rw [← eE z hz2]
  field_simp
  ring

/-! ### The unit disc -/

/-- The statement for the convergents at one point `z`. -/
def GaussAt (a b c z : ℂ) : Prop :=
  (hyperF a b c z ≠ 0 → (∀ᶠ n in atTop, gaussDen a b c z n ≠ 0) ∧
    Tendsto (fun n => gaussNum a b c z n / gaussDen a b c z n) atTop
      (𝓝 (hyperF a (b + 1) (c + 1) z / hyperF a b c z))) ∧
  (hyperF a b c z = 0 → hyperF a (b + 1) (c + 1) z ≠ 0 →
    (∀ᶠ n in atTop, gaussNum a b c z n ≠ 0) ∧
      Tendsto (fun n => gaussDen a b c z n / gaussNum a b c z n) atTop (𝓝 0))

/-- Gauss's fraction for `0 < |z| < 1`. -/
lemma gauss_disc (hc : ∀ k : ℕ, c ≠ -k) (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0) {z : ℂ}
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1) : GaussAt a b c z := by
  set ρ := (‖z‖ + 1) / 2 with hρ
  have hzρ : ‖z‖ < ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg z) hzρ
  set q := (ρ + 1) / 2 with hq
  have hq1 : q < 1 := by rw [hq]; linarith
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  -- from some level on `|α_n z| ≤ q/4`
  have ev : ∀ᶠ n in atTop, ‖gaussCoeff a b c n‖ * ρ < q / 4 := by
    have h1 := (tendsto_gaussCoeff a b c).norm.mul_const ρ
    refine h1.eventually_lt_const ?_
    have : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [this, hq]; linarith
  obtain ⟨K, hK⟩ := eventually_atTop.1 ev
  set V := Metric.ball (0 : ℂ) ρ with hV
  have hsmall : ∀ w ∈ V, ∀ i, ‖gaussCoeff a b c (K + 1 + i + 1) * w‖ ≤ q / 4 := by
    intro w hw i
    rw [norm_mul]
    refine le_trans ?_ (hK (K + 1 + i + 1) (by omega)).le
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hw).le (norm_nonneg _)
  have hVcut : V ⊆ cutPlane := fun w hw =>
    mem_cutPlane_of_norm ((mem_ball_zero_iff.1 hw).trans hρ1)
  have hP : ∀ M, ∀ w ∈ V, den (fun _ => (1 : ℂ))
      (fun i => -(gaussCoeff a b c (K + 1 + i + 1) * w)) M ≠ 0 := fun M w hw =>
    norm_pos_iff.1 (worpitzky_den hq1.le (hsmall w hw) M).1
  have he : Tendsto (fun m : ℕ => 4 * q ^ m / (1 - q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul 4).div_const (1 - q)
  obtain ⟨θ, hθ⟩ := exists_uniform_limit (V := V)
    (u := fun M w => cutQuot (fun _ => 1) (fun n => -(gaussCoeff a b c (n + 1) * w)) K M) he
    fun w hw m N hN M hM => worpitzky hq0 hq1 (hsmall w hw) hN hM
  have key := continuation (X := fun _ _ => 1) (B := fun n w => -(gaussCoeff a b c (n + 1) * w))
    (k := K) (g0 := hyperF a b c) (g1 := hyperF a (b + 1) (c + 1)) Metric.isOpen_ball
    (convex_ball 0 ρ).isPreconnected (fun _ => differentiableOn_const _) (fun _ => by fun_prop) hP
    hθ.tendstoLocallyUniformlyOn ((hyperF_spec a b hc).1.mono hVcut)
    ((hyperF_spec a (b + 1) (add_one_ne hc)).1.mono hVcut) (Metric.mem_ball_self hρ0) (by
      refine Eventually.frequently (nhdsWithin_le_nhds ?_)
      filter_upwards [gauss_near_zero a b hc, Metric.ball_mem_nhds (0 : ℂ) hρ0] with w hw hwV
      have := limA_eq (Eventually.of_forall fun M => hP M w hwV) (hθ.tendsto_at hwV)
        (Eventually.of_forall hw.2.1) hw.2.2
      rw [this, ← mul_assoc, mul_div_cancel₀ _ hw.1])
  have hzV : z ∈ V := mem_ball_zero_iff.2 hzρ
  have := tendsto_of_limits (Eventually.of_forall fun M => hP M z hzV) (hθ.tendsto_at hzV)
    (limA_or_limB (fun i _ => neg_ne_zero.2 (mul_ne_zero (hα i) hz0)) _) (key z hzV)
  exact this

/-! ### Off the positive axis -/

/-- With `z w² = -1` the fraction is `w` times the fraction with partial denominators `w` and
partial numerators `α_{n+1}`. -/
lemma gauss_scale {z w : ℂ} (h : z * w ^ 2 = -1) (n : ℕ) :
    w * num (fun _ => w) (fun n => gaussCoeff a b c (n + 1)) n = w ^ n * gaussNum a b c z n ∧
      den (fun _ => w) (fun n => gaussCoeff a b c (n + 1)) n = w ^ n * gaussDen a b c z n := by
  rw [gaussNum, gaussDen]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h1 h2 =>
    rw [num_add_two, num_add_two, den_add_two, den_add_two]
    constructor
    · linear_combination w * h2.1 + gaussCoeff a b c (n + 1) * h1.1 +
        w ^ n * gaussCoeff a b c (n + 1) *
          num (fun _ => 1) (fun n => -(gaussCoeff a b c (n + 1) * z)) n * h
    · linear_combination w * h2.2 + gaussCoeff a b c (n + 1) * h1.2 +
        w ^ n * gaussCoeff a b c (n + 1) *
          den (fun _ => 1) (fun n => -(gaussCoeff a b c (n + 1) * z)) n * h

/-- The quotients of the fractions in `z = -1/w²` and in `w`. -/
lemma gauss_scale_div (a b c : ℂ) {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    num (fun _ => w) (fun n => gaussCoeff a b c (n + 1)) n /
        den (fun _ => w) (fun n => gaussCoeff a b c (n + 1)) n =
      gaussNum a b c (-1 / w ^ 2) n / gaussDen a b c (-1 / w ^ 2) n / w ∧
    den (fun _ => w) (fun n => gaussCoeff a b c (n + 1)) n /
        num (fun _ => w) (fun n => gaussCoeff a b c (n + 1)) n =
      gaussDen a b c (-1 / w ^ 2) n / gaussNum a b c (-1 / w ^ 2) n * w := by
  obtain ⟨h1, h2⟩ := gauss_scale (a := a) (b := b) (c := c)
    (div_mul_cancel₀ (-1) (pow_ne_zero 2 hw)) n
  have h3 := pow_ne_zero n hw
  generalize gaussNum a b c (-1 / w ^ 2) n = A at *
  generalize gaussDen a b c (-1 / w ^ 2) n = D at *
  have h4 : num (fun _ => w) (fun n => gaussCoeff a b c (n + 1)) n = w ^ n * A / w := by
    rw [← h1, mul_div_cancel_left₀ _ hw]
  rw [h4, h2]
  constructor
  · rw [div_right_comm, mul_div_mul_left _ _ h3]
  · rw [div_div_eq_mul_div, mul_div_right_comm, mul_div_mul_left _ _ h3]

/-- Every `z ∉ [0, ∞)` is `-1/w²` with `Re w > 0`. -/
lemma exists_neg_inv_sq {z : ℂ} (hz : -z ∈ slitPlane) : ∃ w : ℂ, 0 < w.re ∧ -1 / w ^ 2 = z := by
  have hz0 : -z ≠ 0 := slitPlane_ne_zero hz
  set s := exp (log (-z) / 2) with hs
  have hs0 : s ≠ 0 := exp_ne_zero _
  have hs2 : s ^ 2 = -z := by
    rw [hs, ← exp_nat_mul]
    convert exp_log hz0 using 2
    push_cast; ring
  have hsre : 0 < s.re := by
    rw [hs, exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have e : (log (-z) / 2).im = arg (-z) / 2 := by
      rw [show log (-z) / 2 = log (-z) / ((2 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im, log_im]
    have h1 := neg_pi_lt_arg (-z)
    have h2 := (arg_le_pi (-z)).lt_of_ne (mem_slitPlane_iff_arg.1 hz).1
    rw [e]
    exact ⟨by linarith, by linarith⟩
  refine ⟨s⁻¹, ?_, ?_⟩
  · rw [inv_re]; exact div_pos hsre (normSq_pos.2 hs0)
  · rw [inv_pow, hs2, div_inv_eq_mul]; ring

lemma neg_inv_sq_mem {w : ℂ} (hw : 0 < w.re) : -1 / w ^ 2 ∈ cutPlane := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  rw [mem_cutPlane]
  intro x hx h
  have h1 : (x : ℂ) * w ^ 2 = -1 := by rw [← h, div_mul_cancel₀ _ (pow_ne_zero 2 hw0)]
  have h2 := congr_arg im h1
  have h3 := congr_arg re h1
  rw [im_ofReal_mul, pow_two, mul_im, neg_im, one_im, neg_zero] at h2
  rw [re_ofReal_mul, pow_two, mul_re, neg_re, one_re] at h3
  have h4 : w.im = 0 := by
    have : (2 * x * w.re) * w.im = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  rw [h4] at h3
  nlinarith [mul_pos hw hw]

/-- From some level on the coefficients `α_n` are close to positive numbers. -/
lemma gaussCoeff_near (a b c : ℂ) {r : ℝ} (hr : 0 < r) : ∃ K : ℕ,
    (∀ i, 0 < ‖gaussCoeff a b c (K + 1 + i + 1)‖) ∧
    (∀ i, ‖gaussCoeff a b c (K + 1 + i + 1)‖ ≤ 1 / 2) ∧
    NearPos r fun i => gaussCoeff a b c (K + 1 + i + 1) := by
  have ev : ∀ᶠ n in atTop, ‖gaussCoeff a b c n - 1 / 4‖ < min (1 / 8) (r / 32) := by
    have h1 := ((tendsto_gaussCoeff a b c).sub_const (1 / 4)).norm
    rw [sub_self, norm_zero] at h1
    exact h1.eventually_lt_const (lt_min (by norm_num) (by positivity))
  obtain ⟨K, hK⟩ := eventually_atTop.1 ev
  have hβn : ∀ i, 1 / 8 ≤ ‖gaussCoeff a b c (K + 1 + i + 1)‖ ∧
      ‖gaussCoeff a b c (K + 1 + i + 1)‖ ≤ 1 / 2 ∧
      ‖gaussCoeff a b c (K + 1 + i + 1) - (‖gaussCoeff a b c (K + 1 + i + 1)‖ : ℂ)‖ ≤
        2 * (r / 32) := by
    intro i
    have h1 := hK (K + 1 + i + 1) (by omega)
    generalize gaussCoeff a b c (K + 1 + i + 1) = u at h1 ⊢
    have h2 := (h1.trans_le (min_le_left _ _)).le
    have h3 := (h1.trans_le (min_le_right _ _)).le
    have h4 := abs_norm_sub_norm_le u (1 / 4)
    have h5 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [h5] at h4
    have h6 := abs_le.1 (h4.trans h2)
    refine ⟨by linarith [h6.1], by linarith [h6.2], ?_⟩
    have e : u - (‖u‖ : ℂ) = (u - 1 / 4) - ((‖u‖ - 1 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs]
    linarith [h4.trans h3]
  refine ⟨K, fun i => by linarith [(hβn i).1], fun i => (hβn i).2.1, fun i => ?_⟩
  have h1 : 1 / 4 ≤ √‖gaussCoeff a b c (K + 1 + i + 1)‖ :=
    Real.le_sqrt_of_sq_le (by linarith [(hβn i).1])
  refine (hβn i).2.2.trans ?_
  calc 2 * (r / 32) = r / 4 * (1 / 4) := by ring
    _ ≤ _ := by gcongr

lemma differentiableOn_neg_inv_sq {r : ℝ} (hr : 0 < r) :
    DifferentiableOn ℂ (fun w : ℂ => -1 / w ^ 2) {w | r < w.re} := fun w hw => by
  have hw0 : w ≠ 0 := by rintro rfl; rw [Set.mem_ofPred_eq, zero_re] at hw; linarith
  have h : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) w := by fun_prop
  exact ((differentiableAt_const (-1 : ℂ)).div h (pow_ne_zero 2 hw0)).differentiableWithinAt

/-- Near some large `w` the point `z = -1/w²` is close to `0`, where `gauss_near_zero` holds. -/
lemma exists_large (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) {r : ℝ} (hr : 0 < r) :
    ∃ w1 ∈ {w : ℂ | r < w.re}, ∀ᶠ w in 𝓝 w1, hyperF a b c (-1 / w ^ 2) ≠ 0 ∧
      (∀ n, gaussDen a b c (-1 / w ^ 2) n ≠ 0) ∧
      Tendsto (fun n => gaussNum a b c (-1 / w ^ 2) n / gaussDen a b c (-1 / w ^ 2) n) atTop
        (𝓝 (hyperF a (b + 1) (c + 1) (-1 / w ^ 2) / hyperF a b c (-1 / w ^ 2))) := by
  have t1 : Tendsto (fun t : ℝ => -1 / (t : ℂ) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -1 / t ^ 2) atTop (𝓝 0) :=
      (tendsto_pow_atTop two_ne_zero).const_div_atTop (-1)
    have h2 := (continuous_ofReal.tendsto 0).comp h1
    rw [ofReal_zero] at h2
    refine h2.congr fun t => ?_
    simp
  obtain ⟨t, ht1, ht2⟩ := ((t1.eventually (gauss_near_zero a b hc).eventually_nhds).and
    (eventually_gt_atTop r)).exists
  have htV : (t : ℂ) ∈ {w : ℂ | r < w.re} := by simpa using ht2
  exact ⟨t, htV, (((differentiableOn_neg_inv_sq hr).continuousOn.continuousAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds htV)).tendsto).eventually ht1⟩

/-- The relation between the limits of numerators and denominators for the fraction in `w`. -/
lemma gauss_relation (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) {w0 : ℂ} (hw0 : 0 < w0.re) :
    ∃ (K : ℕ) (θ : ℂ),
      (∀ M, den (fun _ => w0) (fun i => gaussCoeff a b c (K + 1 + i + 1)) M ≠ 0) ∧
      Tendsto (cutQuot (fun _ => w0) (fun n => gaussCoeff a b c (n + 1)) K) atTop (𝓝 θ) ∧
      w0 * hyperF a b c (-1 / w0 ^ 2) *
          limA (fun _ => w0) (fun n => gaussCoeff a b c (n + 1)) K θ =
        hyperF a (b + 1) (c + 1) (-1 / w0 ^ 2) *
          limB (fun _ => w0) (fun n => gaussCoeff a b c (n + 1)) K θ := by
  have hr0 : 0 < w0.re / 2 := half_pos hw0
  set V : Set ℂ := {w | w0.re / 2 < w.re} with hV
  have hVre : ∀ w ∈ V, w0.re / 2 < w.re := fun w hw => hw
  have hVo : IsOpen V := isOpen_lt continuous_const continuous_re
  have hVc : IsPreconnected V := (convex_halfSpace_re_gt _).isPreconnected
  have hVne : ∀ w ∈ V, w ≠ 0 := by
    rintro w hw rfl
    have := hVre 0 hw
    rw [zero_re] at this; linarith
  obtain ⟨K, hβ0, hβ1, hnear⟩ := gaussCoeff_near a b c hr0
  have hP : ∀ M, ∀ w ∈ V,
      den (fun _ => w) (fun i => gaussCoeff a b c (K + 1 + i + 1)) M ≠ 0 := fun M w hw =>
    den_ne_zero_near hβ0 hnear hr0 (fun _ => (hVre w hw).le) M
  obtain ⟨θ, hθ⟩ := near_uniform (V := V) (X := fun _ w => w)
    (B := fun i _ => gaussCoeff a b c (K + 1 + i + 1)) (b := fun _ => 1 / 2) hr0
    (fun w hw _ => (hVre w hw).le) (fun _ _ => hnear) (fun _ _ => hβ0) (fun _ _ => hβ1) (fun h => by
      rw [summable_const_iff] at h
      have : (0 : ℝ) < 1 / √(1 / 2) := by positivity
      exact this.ne' h)
  have hmaps : Set.MapsTo (fun w : ℂ => -1 / w ^ 2) V cutPlane := fun w hw =>
    neg_inv_sq_mem (hr0.trans (hVre w hw))
  have hd : DifferentiableOn ℂ (fun w : ℂ => -1 / w ^ 2) V := differentiableOn_neg_inv_sq hr0
  obtain ⟨w1, hw1, hev⟩ := exists_large a b hc hr0
  have hw0V : w0 ∈ V := by rw [hV, Set.mem_ofPred_eq]; linarith
  refine ⟨K, θ w0, fun M => hP M w0 hw0V, hθ.tendsto_at hw0V, ?_⟩
  refine continuation (X := fun _ w => w) (B := fun n _ => gaussCoeff a b c (n + 1)) (k := K)
    (g0 := fun w => w * hyperF a b c (-1 / w ^ 2)) (g1 := fun w =>
      hyperF a (b + 1) (c + 1) (-1 / w ^ 2)) hVo hVc (fun _ => differentiableOn_id)
    (fun _ => differentiableOn_const _) hP hθ.tendstoLocallyUniformlyOn
    (differentiableOn_id.mul ((hyperF_spec a b hc).1.comp hd hmaps))
    ((hyperF_spec a (b + 1) (add_one_ne hc)).1.comp hd hmaps) hw1 ?_ w0 hw0V
  refine Eventually.frequently (nhdsWithin_le_nhds ?_)
  filter_upwards [hev, hVo.mem_nhds hw1] with w ⟨h0, h1, h2⟩ hwV
  have hwne := hVne w hwV
  have hsc := fun n => gauss_scale (a := a) (b := b) (c := c)
    (div_mul_cancel₀ (-1) (pow_ne_zero 2 hwne)) n
  have := limA_eq (x := fun _ => w) (β := fun n => gaussCoeff a b c (n + 1)) (k := K)
    (L := hyperF a (b + 1) (c + 1) (-1 / w ^ 2) / hyperF a b c (-1 / w ^ 2) / w)
    (Eventually.of_forall fun M => hP M w hwV) (hθ.tendsto_at hwV)
    (Eventually.of_forall fun n => by
      rw [(hsc n).2]; exact mul_ne_zero (pow_ne_zero n hwne) (h1 n))
    ((h2.div_const w).congr fun n => (gauss_scale_div a b c hwne n).1.symm)
  rw [this, ← mul_assoc]
  congr 1
  generalize hyperF a b c (-1 / w ^ 2) = F0 at h0 ⊢
  rw [mul_right_comm, mul_div_cancel₀ _ hwne, div_mul_cancel₀ _ h0]

/-- Gauss's fraction for `z ∉ [0, ∞)`. -/
lemma gauss_slit (hc : ∀ k : ℕ, c ≠ -k) (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0) {z : ℂ}
    (hz : -z ∈ slitPlane) : GaussAt a b c z := by
  obtain ⟨w, hw, rfl⟩ := exists_neg_inv_sq hz
  have hwne : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨K, θ, hP, hθ, key⟩ := gauss_relation a b hc hw
  have h1 := tendsto_of_limits (Eventually.of_forall hP) hθ (limA_or_limB (fun i _ => hα i) _) key
  have hsc := fun n => gauss_scale (a := a) (b := b) (c := c)
    (div_mul_cancel₀ (-1) (pow_ne_zero 2 hwne)) n
  constructor
  · intro h0
    obtain ⟨h2, h3⟩ := h1.1 (mul_ne_zero hwne h0)
    constructor
    · filter_upwards [h2] with n hn
      rw [(hsc n).2] at hn
      exact right_ne_zero_of_mul hn
    · have h4 := h3.const_mul w
      rw [← div_div, div_right_comm, mul_div_cancel₀ _ hwne] at h4
      refine h4.congr fun n => ?_
      rw [(gauss_scale_div a b c hwne n).1, mul_div_cancel₀ _ hwne]
  · intro h0 hF1
    obtain ⟨h2, h3⟩ := h1.2 (by rw [h0, mul_zero]) hF1
    constructor
    · filter_upwards [h2] with n hn
      have h4 := mul_ne_zero hwne hn
      rw [(hsc n).1] at h4
      exact right_ne_zero_of_mul h4
    · have h4 := h3.div_const w
      rw [zero_div] at h4
      refine h4.congr fun n => ?_
      rw [(gauss_scale_div a b c hwne n).2, mul_div_cancel_right₀ _ hwne]

/-! ### The theorems -/

/-- The convergents at `z = 0` are `1`. -/
lemma gauss_at_zero (hc : ∀ k : ℕ, c ≠ -k) : GaussAt a b c 0 := by
  have h1 : hyperF a b c 0 = 1 := hyperF_zero a b hc
  have h2 : hyperF a (b + 1) (c + 1) 0 = 1 := hyperF_zero a (b + 1) (add_one_ne hc)
  refine ⟨fun _ => ?_, fun h => absurd h (by rw [h1]; exact one_ne_zero)⟩
  have h3 : ∀ n, gaussDen a b c 0 n = 1 ∧ gaussNum a b c 0 (n + 1) = 1 := by
    intro n
    rw [gaussNum, gaussDen]
    simp only [mul_zero, neg_zero]
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => exact ⟨by simp, by rw [num_add_two]; simp⟩
    | more n h1 h2 =>
      rw [den_add_two, show n + 2 + 1 = n + 1 + 2 by ring, num_add_two, h2.1, h2.2]
      simp
  refine ⟨Eventually.of_forall fun n => by rw [(h3 n).1]; exact one_ne_zero, ?_⟩
  rw [h1, h2, div_one]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [(h3 _).1, (h3 _).2, div_one]

/-- Every point of the cut plane lies in the unit disc or off the positive axis. -/
lemma gaussAt (hc : ∀ k : ℕ, c ≠ -k) (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0) {z : ℂ}
    (hz : z ∈ cutPlane) : GaussAt a b c z := by
  rcases eq_or_ne z 0 with rfl | h0
  · exact gauss_at_zero hc
  by_cases h1 : ‖z‖ < 1
  · exact gauss_disc hc hα h0 h1
  refine gauss_slit hc hα ?_
  rw [mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨h2, h3⟩ := h
  rw [neg_re, neg_nonpos] at h2
  rw [neg_im, neg_eq_zero] at h3
  have e : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h3]
  rw [e, norm_real, Real.norm_of_nonneg h2, not_lt] at h1
  exact mem_cutPlane.1 hz _ h1 e

/-- **Gauss's continued fraction** (equations (13) and (14) of the paper) for
`z ∈ ℂ ∖ [1, ∞)`: when `₂F₁(a,b;c;z) ≠ 0`, the denominators `B_n` of
`1/(1 - α₁z/(1 - α₂z/(1 - ⋯)))` are not zero from some `n` on, and `A_n/B_n` tends to
`₂F₁(a,b+1;c+1;z)/₂F₁(a,b;c;z)`. Here `a`, `b`, `c` are complex, `c` is not one of
`0, -1, -2, …`, and no `α_n` is zero (`gaussCoeff_ne`). When some `α_n` is zero the fraction is
finite: see `gauss_fraction_finite`. -/
theorem gauss_fraction_cut (hc : ∀ k : ℕ, c ≠ -k) (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0) {z : ℂ}
    (hz : z ∈ cutPlane) (h : hyperF a b c z ≠ 0) :
    (∀ᶠ n in atTop, gaussDen a b c z n ≠ 0) ∧
      Tendsto (fun n => gaussNum a b c z n / gaussDen a b c z n) atTop
        (𝓝 (hyperF a (b + 1) (c + 1) z / hyperF a b c z)) :=
  (gaussAt hc hα hz).1 h

/-- Gauss's continued fraction at a zero of `₂F₁(a,b;c;z)` in the cut plane. The other function is
not zero there, and the convergents `A_n/B_n` tend to `∞`: `A_n ≠ 0` from some `n` on and
`B_n/A_n → 0`. -/
theorem gauss_fraction_cut_pole (hc : ∀ k : ℕ, c ≠ -k) (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0)
    {z : ℂ} (hz : z ∈ cutPlane) (h : hyperF a b c z = 0) :
    hyperF a (b + 1) (c + 1) z ≠ 0 ∧ (∀ᶠ n in atTop, gaussNum a b c z n ≠ 0) ∧
      Tendsto (fun n => gaussDen a b c z n / gaussNum a b c z n) atTop (𝓝 0) :=
  ⟨hyperF_ne hc hz h, (gaussAt hc hα hz).2 h (hyperF_ne hc hz h)⟩

/-- Gauss's fraction when some `α_n` is zero. If `α_{n+1} = 0` and `α₁, …, α_n` and `z` are not
zero, the fraction ends with `α_n z`, and its value `A_{n+1}/B_{n+1}` is the ratio:
`₂F₁(a,b;c;z) A_{n+1} = ₂F₁(a,b+1;c+1;z) B_{n+1}`, where `A_{n+1}` and `B_{n+1}` are not both
zero. -/
theorem gauss_fraction_finite (hc : ∀ k : ℕ, c ≠ -k) {n : ℕ} (h0 : gaussCoeff a b c (n + 1) = 0)
    (hα : ∀ i < n, gaussCoeff a b c (i + 1) ≠ 0) {z : ℂ} (hz : z ∈ cutPlane) (hz0 : z ≠ 0) :
    hyperF a b c z * gaussNum a b c z (n + 1) =
        hyperF a (b + 1) (c + 1) z * gaussDen a b c z (n + 1) ∧
      (gaussNum a b c z (n + 1) ≠ 0 ∨ gaussDen a b c z (n + 1) ≠ 0) := by
  constructor
  · have h := gauss_identity (a := a) (b := b) hc hz (n + 1)
    rw [prod_range_succ, h0] at h
    linear_combination -h
  · by_contra! h
    have hd := num_den_det (x := fun _ => (1 : ℂ))
      (β := fun n => -(gaussCoeff a b c (n + 1) * z)) n
    rw [gaussNum, gaussDen] at h
    rw [h.1, h.2] at hd
    have h1 : (-1 : ℂ) ^ n * ∏ i ∈ range n, -(gaussCoeff a b c (i + 1) * z) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (prod_ne_zero_iff.2 fun i hi =>
        neg_ne_zero.2 (mul_ne_zero (hα i (mem_range.1 hi)) hz0))
    exact h1 (by linear_combination -hd)

/-- The ratio in (13) can have a pole in the cut plane, and then the fraction has no finite value.
For `a = -1`, `b = 2`, `c = 1` it is the finite fraction `1/(1 - (z/2)/(1 - 3z/2))`
(`α₃ = 0`), and `₂F₁(-1,2;1;z) = 1 - 2z` is zero at `z = 1/2`, where `B_n = 0` for all `n ≥ 3`. -/
theorem gauss_fraction_cut_example : (1 / 2 : ℂ) ∈ cutPlane ∧
    hyperF (-1) 2 1 (1 / 2) = 0 ∧ hyperF (-1) (2 + 1) (1 + 1) (1 / 2) ≠ 0 ∧
      gaussNum (-1) 2 1 (1 / 2) 3 ≠ 0 ∧ ∀ n, gaussDen (-1) 2 1 (1 / 2) (n + 3) = 0 := by
  have hc : ∀ k : ℕ, (1 : ℂ) ≠ -k := fun k h => by
    have : ((1 + k : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
    exact absurd (Nat.cast_eq_zero.1 this) (by omega)
  have hz : (1 / 2 : ℂ) ∈ cutPlane := mem_cutPlane_of_norm (by norm_num)
  have a1 : gaussCoeff (-1) 2 1 (0 + 1) = 1 / 2 := by
    have := gaussCoeff_odd (-1) 2 1 0
    norm_num at this ⊢; exact this
  have a2 : gaussCoeff (-1) 2 1 (1 + 1) = 3 / 2 := by
    have := gaussCoeff_even (-1) 2 1 0
    norm_num at this ⊢; exact this
  have a3 : gaussCoeff (-1) 2 1 (2 + 1) = 0 := by
    have := gaussCoeff_odd (-1) 2 1 1
    norm_num at this ⊢; exact this
  have n3 : gaussNum (-1) 2 1 (1 / 2) 3 = 1 / 4 := by
    rw [gaussNum, num_add_two, num_add_two, num_one, a2]; norm_num
  have d3 : gaussDen (-1) 2 1 (1 / 2) 3 = 0 := by
    rw [gaussDen, den_add_two, den_add_two, den_one, den_zero, a1, a2]; norm_num
  have h0 : hyperF (-1) 2 1 (1 / 2) = 0 := by
    have h := (gauss_fraction_finite (a := -1) (b := 2) hc a3 (fun i hi => ?_) hz
      (by norm_num)).1
    · rw [n3, d3, mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (by norm_num)
    · interval_cases i
      · rw [a1]; norm_num
      · rw [a2]; norm_num
  refine ⟨hz, h0, hyperF_ne hc hz h0, by rw [n3]; norm_num, fun n => ?_⟩
  have d4 : gaussDen (-1) 2 1 (1 / 2) 4 = 0 := by
    have : gaussDen (-1) 2 1 (1 / 2) 4 = 1 * gaussDen (-1) 2 1 (1 / 2) 3 +
      -(gaussCoeff (-1) 2 1 (2 + 1) * (1 / 2)) * gaussDen (-1) 2 1 (1 / 2) 2 := den_add_two _
    rw [this, d3, a3]; ring
  induction n using Nat.twoStepInduction with
  | zero => exact d3
  | one => exact d4
  | more n h1 h2 =>
    have : gaussDen (-1) 2 1 (1 / 2) (n + 3 + 2) =
      1 * gaussDen (-1) 2 1 (1 / 2) (n + 3 + 1) +
        -(gaussCoeff (-1) 2 1 (n + 3 + 1) * (1 / 2)) * gaussDen (-1) 2 1 (1 / 2) (n + 3) :=
      den_add_two _
    rw [show n + 2 + 3 = n + 3 + 2 by ring, this, h1, show n + 3 + 1 = n + 1 + 3 by ring, h2]
    ring

end NAKFractions
