/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Section 4: convergence of the
Jacobi fraction with `d_n = z + a + b + 2n + 1` and `γ_n = (a+n+1)(b+n+1)` on the whole plane cut
along `(-∞, 0]`. `JConvergence.lean` has the half plane `Re z > 0`.

If `γ_n` is close to `|γ_n|` for all `n`, the convergents converge uniformly on the half planes
`±Im z > η` (`norm_approx_sub_le_near` after multiplication by `∓i`). So the limit is analytic
there, and the identity theorem extends its value from the part with `Re z > 0`. In general `Im γ_n`
is constant and `|γ_n| → ∞`, so the condition holds for the fraction that starts `K` levels later,
and `Proj.of_shift` goes back to the original one.
-/
import NAKFractions.JConvergence
import NAKFractions.TricomiDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.HalfPlane

namespace NAKFractions

open Finset Filter Topology Complex MeasureTheory

/-! ### The coefficients are close to positive numbers -/

lemma norm_sub_norm_le_im {w : ℂ} (hw : 0 ≤ w.re) : ‖w - (‖w‖ : ℂ)‖ ≤ 2 * |w.im| := by
  have h1 : w - (‖w‖ : ℂ) = ((w.re - ‖w‖ : ℝ) : ℂ) + (w.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have h2 := norm_le_abs_re_add_abs_im w
  have h3 := re_le_norm w
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by linarith : w.re - ‖w‖ ≤ 0)]
  rw [abs_of_nonneg hw] at h2
  linarith

lemma eventually_near {a b : ℂ} (h : Adm a b) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ n, K ≤ n → ‖-jg a b n - (‖-jg a b n‖ : ℂ)‖ ≤ η / 4 * √‖-jg a b n‖ := by
  have him : ∀ n : ℕ, (-jg a b n).im = (a * b).im := by
    intro n
    have h1 := h.im
    rw [add_im] at h1
    have h2 : b.im = -a.im := by linarith
    rw [jg, neg_neg]
    simp only [mul_im, add_re, add_im, natCast_re, natCast_im, one_re, one_im, h2]
    ring
  have hre : Tendsto (fun n : ℕ => (-jg a b n).re) atTop atTop := by
    have t1 : ∀ w : ℂ, Tendsto (fun n : ℕ => w.re + n + 1) atTop atTop := fun w =>
      tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    refine (tendsto_atTop_add_const_right _ (-(a.im * b.im))
      ((t1 a).atTop_mul_atTop₀ (t1 b))).congr fun n => ?_
    rw [jg, neg_neg]
    simp only [mul_re, add_re, add_im, natCast_re, natCast_im, one_re, one_im, add_zero]
    ring
  have h1 := hre.eventually_ge_atTop (max 0 ((8 * |(a * b).im| / η) ^ 2))
  obtain ⟨K, hK⟩ := eventually_atTop.1 h1
  refine ⟨K, fun n hn => ?_⟩
  have h2 := hK n hn
  refine (norm_sub_norm_le_im ((le_max_left _ _).trans h2)).trans ?_
  rw [him]
  have h3 : 8 * |(a * b).im| / η ≤ √‖-jg a b n‖ :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans (h2.trans (re_le_norm _)))
  rw [div_le_iff₀ hη] at h3
  linarith

/-! ### Uniform convergence on half planes -/

lemma differentiable_num_den (a b : ℂ) (n : ℕ) :
    Differentiable ℂ (fun z => jA a b z n) ∧ Differentiable ℂ (fun z => jB a b z n) := by
  have hd : ∀ n, Differentiable ℂ (fun z => jd a b z n) := fun n => by
    unfold jd; fun_prop
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨differentiable_const _, differentiable_const _⟩
  | one => exact ⟨differentiable_const _, hd 0⟩
  | more n h1 h2 =>
    constructor
    · simp only [jA_rec]
      exact ((hd _).mul h2.1).add (h1.1.const_mul _)
    · simp only [jB_rec]
      exact ((hd _).mul h2.2).add (h1.2.const_mul _)

section HalfPlane

variable {a b : ℂ} {η σ : ℝ} (h : Adm a b) (hη : 0 < η) (hσ : σ = 1 ∨ σ = -1)
  (hnear : NearPos η fun n => -jg a b n)

/-- The multiplier `-σ i`, which makes the real parts of `d_n` equal to `σ Im z`. -/
lemma re_mul_jd (h : Adm a b) (z : ℂ) (n : ℕ) : (-(σ : ℂ) * I * jd a b z n).re = σ * z.im := by
  have h1 := h.im
  rw [add_im] at h1
  have h2 : (jd a b z n).im = z.im := by
    rw [jd]; simp [add_im]; linarith
  have h3 : (-(σ : ℂ) * I * jd a b z n).re = σ * (jd a b z n).im := by
    simp [mul_re, mul_im]
  rw [h3, h2]

lemma mul_sq_jg (hσ : σ = 1 ∨ σ = -1) (n : ℕ) :
    (-(σ : ℂ) * I) ^ 2 * jg a b n = -jg a b n := by
  have h1 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
  rw [mul_pow, I_sq, neg_sq, h1]; ring

lemma mult_ne_zero (hσ : σ = 1 ∨ σ = -1) : -(σ : ℂ) * I ≠ 0 := by
  rcases hσ with h | h <;> simp [h]

lemma approx_eq_mul (hσ : σ = 1 ∨ σ = -1) (z : ℂ) (N : ℕ) : approx (jd a b z) (jg a b) N =
    -(σ : ℂ) * I * approx (fun n => -(σ : ℂ) * I * jd a b z n) (fun n => -jg a b n) N := by
  rw [approx_scale (mult_ne_zero hσ)]
  simp only [mul_sq_jg hσ]

include h hη hσ hnear

/-- No denominator vanishes for `σ Im z > η`, and the truncations are the quotients `A/B`. -/
lemma jB_ne_zero {z : ℂ} (hz : η < σ * z.im) (n : ℕ) : jB a b z n ≠ 0 ∧
    approx (jd a b z) (jg a b) n = jA a b z (n + 1) / jB a b z (n + 1) := by
  have hx : ∀ n, η ≤ (-(σ : ℂ) * I * jd a b z n).re := fun n => by
    rw [re_mul_jd h]; exact hz.le
  have hβ0 : ∀ n, 0 < ‖-jg a b n‖ := fun n => by
    rw [norm_neg]; exact norm_pos_iff.2 (jg_ne_zero h n)
  have hl := mult_ne_zero hσ
  have ht : ∀ n k, tail (jd a b z) (jg a b) n k ≠ 0 := by
    intro n k h0
    have h1 := tail_ne_zero_near hnear hη hx n k
    have h2 := tail_scale (x := jd a b z) (β := jg a b) hl n k
    simp only [mul_sq_jg hσ] at h2
    rw [h2, h0, mul_zero] at h1
    exact h1 rfl
  have hB : ∀ n, den (fun n => -(σ : ℂ) * I * jd a b z n) (fun n => -jg a b n) n =
      (-(σ : ℂ) * I) ^ n * jB a b z n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [jB]
    | one => simp [jB]
    | more n h1 h2 =>
      rw [den_add_two, h1, h2, jB_rec, ← mul_sq_jg hσ]
      ring
  refine ⟨fun h0 => ?_, approx_eq _ fun j _ => ht _ _⟩
  have h1 := den_ne_zero_near hβ0 hnear hη hx n
  rw [hB, h0, mul_zero] at h1
  exact h1 rfl

lemma norm_sub_le_half {z : ℂ} (hz : η < σ * z.im) {n N M : ℕ} (hN : n + 1 ≤ N)
    (hM : n + 1 ≤ M) : ‖approx (jd a b z) (jg a b) N - approx (jd a b z) (jg a b) M‖ ≤
      2 / lower (fun n => ‖-jg a b n‖) (η / 2) n := by
  have hx : ∀ n, η ≤ (-(σ : ℂ) * I * jd a b z n).re := fun n => by
    rw [re_mul_jd h]; exact hz.le
  have hβ0 : ∀ n, 0 < ‖-jg a b n‖ := fun n => by
    rw [norm_neg]; exact norm_pos_iff.2 (jg_ne_zero h n)
  have h1 : ‖-(σ : ℂ) * I‖ = 1 := by rcases hσ with h | h <;> simp [h]
  rw [approx_eq_mul hσ, approx_eq_mul hσ, ← mul_sub, norm_mul, h1, one_mul]
  exact norm_approx_sub_le_near hβ0 hnear hη hx hN hM

/-- The limit on `σ Im z > η` is analytic, and it is `V(a+1,b+1,z)/(z V(a,b,z))`. -/
lemma exists_limit : ∃ F : ℂ → ℂ, ∀ z : ℂ, η < σ * z.im →
    Tendsto (approx (jd a b z) (jg a b)) atTop (𝓝 (F z)) ∧
      F z * (z * kerV a b z) = kerV (a + 1) (b + 1) z := by
  set U : Set ℂ := {z | η < σ * z.im} with hU
  have hdiv : ¬ Summable fun n => 1 / √‖-jg a b n‖ := by
    simp only [norm_neg]
    exact not_summable_jb h
  have hlow := tendsto_two_div_lower hdiv (half_pos hη)
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_const.mul continuous_im)
  have hUc : Convex ℝ U := by
    intro z hz w hw s t hs ht hst
    simp only [hU, Set.mem_ofPred_eq] at hz hw ⊢
    have h1 : σ * (s • z + t • w).im = s * (σ * z.im) + t * (σ * w.im) := by
      simp; ring
    rw [h1]
    rcases hs.eq_or_lt with h2 | h2
    · have : t = 1 := by linarith
      rw [← h2, this]; linarith
    · have h3 := mul_lt_mul_of_pos_left hz h2
      have h4 := mul_le_mul_of_nonneg_left hw.le ht
      have h5 : s * η + t * η = η := by rw [← add_mul, hst, one_mul]
      linarith
  have hσ0 : ∀ z ∈ U, z.im ≠ 0 := by
    intro z hz h0
    simp only [hU, Set.mem_ofPred_eq, h0, mul_zero] at hz
    linarith
  have hslit : ∀ z ∈ U, z ∈ slitPlane := fun z hz => Or.inr (hσ0 z hz)
  -- pointwise limits
  have hlim : ∀ z, ∃ l, z ∈ U → Tendsto (approx (jd a b z) (jg a b)) atTop (𝓝 l) := by
    intro z
    by_cases hz : z ∈ U
    · have : CauchySeq (approx (jd a b z) (jg a b)) := by
        rw [Metric.cauchySeq_iff']
        intro ε hε
        obtain ⟨n, hn⟩ := (hlow.eventually (gt_mem_nhds hε)).exists
        refine ⟨n + 1, fun m hm => ?_⟩
        rw [dist_eq_norm]
        exact (norm_sub_le_half h hη hσ hnear hz hm le_rfl).trans_lt hn
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete this
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h1 => absurd h1 hz⟩
  choose F hF using hlim
  -- the limit is analytic
  have hunif : TendstoUniformlyOn (fun N z => approx (jd a b z) (jg a b) N) F atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := (hlow.eventually (gt_mem_nhds hε)).exists
    filter_upwards [eventually_ge_atTop (n + 1)] with N hN z hz
    refine lt_of_le_of_lt ?_ hn
    rw [dist_eq_norm]
    have h1 := ((hF z hz).sub_const (approx (jd a b z) (jg a b) N)).norm
    refine le_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with M hM
    exact norm_sub_le_half h hη hσ hnear hz hM hN
  have hFd : DifferentiableOn ℂ F U := by
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N => ?_) hUo
    have h1 : DifferentiableOn ℂ (fun z => jA a b z (N + 1) / jB a b z (N + 1)) U :=
      ((differentiable_num_den a b (N + 1)).1.differentiableOn).div
        ((differentiable_num_den a b (N + 1)).2.differentiableOn)
        fun z hz => (jB_ne_zero h hη hσ hnear hz (N + 1)).1
    exact h1.congr fun z hz => (jB_ne_zero h hη hσ hnear hz N).2
  have hVd : ∀ z ∈ U, DifferentiableAt ℂ (kerV a b) z := fun z hz =>
    (hasDerivAt_kerV h.re b (hslit z hz)).differentiableAt
  have hV1d : ∀ z ∈ U, DifferentiableAt ℂ (kerV (a + 1) (b + 1)) z := fun z hz =>
    (hasDerivAt_kerV h.succ.re (b + 1) (hslit z hz)).differentiableAt
  -- the value on the part with `Re z > 0`
  have hval : ∀ z ∈ U, 0 < z.re → kerV a b z ≠ 0 →
      F z * (z * kerV a b z) = kerV (a + 1) (b + 1) z := by
    intro z hz hre hV
    obtain ⟨c, h1, h2, h3⟩ := proj_right h hre (Or.inl hV)
    have hne : z * kerV a b z ≠ 0 := mul_ne_zero (slitPlane_ne_zero (hslit z hz)) hV
    have h4 := (h2.div h3 hne).comp (tendsto_add_atTop_nat 1)
    have h5 : Tendsto (approx (jd a b z) (jg a b)) atTop
        (𝓝 (kerV (a + 1) (b + 1) z / (z * kerV a b z))) := by
      refine h4.congr' ?_
      filter_upwards [(tendsto_add_atTop_nat 1).eventually h1] with n hn
      rw [(jB_ne_zero h hη hσ hnear hz n).2]
      simp only [Function.comp, Pi.div_apply]
      rw [div_div_div_cancel_right₀ hn]
    rw [tendsto_nhds_unique (hF z hz) h5, div_mul_cancel₀ _ hne]
  -- the identity theorem
  obtain ⟨z₀, hz₀, hre, hV0⟩ : ∃ z ∈ U, 0 < z.re ∧ kerV a b z ≠ 0 := by
    obtain ⟨z, h1, h2, h3⟩ := exists_kerV_ne_zero h.re b η hσ
    exact ⟨z, h2, h1, h3⟩
  have hG : DifferentiableOn ℂ (fun z => F z * (z * kerV a b z) - kerV (a + 1) (b + 1) z) U := by
    intro z hz
    exact ((hFd z hz).mul (differentiableWithinAt_id.mul
      (hVd z hz).differentiableWithinAt)).sub (hV1d z hz).differentiableWithinAt
  have hzero : Set.EqOn (fun z => F z * (z * kerV a b z) - kerV (a + 1) (b + 1) z) 0 U := by
    refine (hG.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hUc.isPreconnected hz₀ ?_
    have h1 : ∀ᶠ z in 𝓝 z₀, 0 < z.re := (continuous_re.tendsto z₀).eventually (lt_mem_nhds hre)
    have h2 : ∀ᶠ z in 𝓝 z₀, kerV a b z ≠ 0 :=
      (hVd z₀ hz₀).continuousAt.eventually_ne hV0
    filter_upwards [hUo.mem_nhds hz₀, h1, h2] with z h3 h4 h5
    rw [hval z h3 h4 h5, sub_self]
    rfl
  exact ⟨F, fun z hz => ⟨hF z hz, sub_eq_zero.1 (hzero hz)⟩⟩

end HalfPlane

/-- Convergence on the cut plane. The numerators and denominators of the Jacobi fraction with
`d_n = z + a + b + 2n + 1`, `γ_n = (a+n+1)(b+n+1)` converge projectively to
`(V(a+1,b+1,z) : z V(a,b,z))`. -/
theorem proj_slitPlane {a b z : ℂ} (h : Adm a b) (hz : z ∈ slitPlane)
    (hV : kerV a b z ≠ 0 ∨ kerV (a + 1) (b + 1) z ≠ 0) : Proj a b z := by
  by_cases hre : 0 < z.re
  · exact proj_right h hre hV
  have him : z.im ≠ 0 := by
    rcases hz with h1 | h1
    · exact absurd h1 hre
    · exact h1
  have hz0 := slitPlane_ne_zero hz
  obtain ⟨σ, hσ, h1⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * z.im = |z.im| := by
    rcases abs_choice z.im with h1 | h1
    · exact ⟨1, Or.inl rfl, by rw [h1, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1]; ring⟩
  have hη : 0 < |z.im| / 2 := by have := abs_pos.2 him; linarith
  have hz1 : |z.im| / 2 < σ * z.im := by rw [h1]; linarith
  obtain ⟨K, hK⟩ := eventually_near h hη
  have hK' := h.shift K
  have hnear : NearPos (|z.im| / 2) fun n => -jg (a + K) (b + K) n := by
    intro n
    have e : jg (a + K) (b + K) n = jg a b (K + n) := by
      rw [jg, jg]; push_cast; ring
    simp only [e]
    exact hK (K + n) (Nat.le_add_right _ _)
  obtain ⟨F, hF⟩ := exists_limit hK' hη hσ hnear
  obtain ⟨h2, h3⟩ := hF z hz1
  have hV0 : kerV (a + K) (b + K) z ≠ 0 := by
    intro h0
    rcases pair_ne h.re hz hV K with h4 | h4
    · exact h4 h0
    · rw [h0, mul_zero, mul_zero] at h3
      exact h4 h3.symm
  have hc : z * kerV (a + K) (b + K) z ≠ 0 := mul_ne_zero hz0 hV0
  have hB := fun n => jB_ne_zero hK' hη hσ hnear hz1 n
  refine Proj.of_shift h.re hz K
    ⟨fun n => jB (a + K) (b + K) z n / (z * kerV (a + K) (b + K) z), ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun n => div_ne_zero (hB n).1 hc
  · rw [← tendsto_add_atTop_iff_nat 1, ← h3]
    refine (h2.mul_const _).congr fun n => ?_
    rw [(hB n).2, div_div_eq_mul_div, div_mul_eq_mul_div]
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [div_div_cancel₀ (hB n).1]

end NAKFractions
