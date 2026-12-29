/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Section 3.2, towards equation (13):
the hypergeometric function on the cut plane `ℂ ∖ [1, ∞)`.

Mathlib's `₂F₁` is the sum of the power series, so it is the hypergeometric function for `|z| < 1`
only. `hyperF a b c` is its analytic continuation to `cutPlane = ℂ ∖ [1, ∞)`. It exists for all
complex `a`, `b` and all `c` that are not one of `0, -1, -2, …` (`exists_continuation`), and it is
unique (`hyperF_unique`). For `0 < Re b < Re c` it is Euler's integral
`Γ(c)/(Γ(b)Γ(c-b)) ∫₀¹ t^{b-1} (1-t)^{c-b-1} (1-zt)^{-a} dt` (`hyperF_eq_euler`). The other
parameters are reached with the contiguous relation `hyper_rec`, which raises `b` and `c - b`.

`F(a,b;c)` and `F(a,b+1;c+1)` have no common zero (`hyperF_ne`): they solve a linear system of
differential equations of first order.
-/
import NAKFractions.HyperSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Convex

namespace NAKFractions

open Finset Filter Topology Complex MeasureTheory Set

/-! ### The cut plane -/

/-- `ℂ ∖ [1, ∞)`. -/
def cutPlane : Set ℂ := {z | 1 - z ∈ slitPlane}

/-- `cutPlane` is the complement of the ray `[1, ∞)`. -/
lemma mem_cutPlane {z : ℂ} : z ∈ cutPlane ↔ ∀ x : ℝ, 1 ≤ x → z ≠ x := by
  rw [cutPlane, mem_ofPred_eq, mem_slitPlane_iff]
  constructor
  · rintro h x hx rfl
    simp at h
    linarith
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    simp only [sub_re, one_re, sub_im, one_im, zero_sub, neg_eq_zero] at h1 h2
    exact h z.re (by linarith) (by apply Complex.ext <;> simp [h2])

lemma isOpen_cutPlane : IsOpen cutPlane :=
  isOpen_slitPlane.preimage (by fun_prop : Continuous fun z : ℂ => 1 - z)

lemma isPreconnected_cutPlane : IsPreconnected cutPlane := by
  have h : cutPlane = (fun z : ℂ => 1 - z) '' slitPlane := by
    ext z
    refine ⟨fun hz => ⟨1 - z, hz, by ring⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    simpa [cutPlane] using hw
  rw [h]
  exact ((starConvex_one_slitPlane.isPathConnected
    one_mem_slitPlane).isConnected.isPreconnected).image _ (by fun_prop)

lemma mem_cutPlane_of_norm {z : ℂ} (hz : ‖z‖ < 1) : z ∈ cutPlane := by
  have := mem_slitPlane_of_norm_lt_one (z := -z) (by rwa [norm_neg])
  rwa [← sub_eq_add_neg] at this

lemma ball_subset_cutPlane : Metric.ball (0 : ℂ) 1 ⊆ cutPlane := fun _ hz =>
  mem_cutPlane_of_norm (mem_ball_zero_iff.1 hz)

lemma zero_mem_cutPlane : (0 : ℂ) ∈ cutPlane := mem_cutPlane_of_norm (by simp)

/-- `1 - zt` stays off the cut of the power function for `0 ≤ t ≤ 1`. -/
lemma one_sub_mul_mem {z : ℂ} (hz : z ∈ cutPlane) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    1 - z * t ∈ slitPlane := by
  have h := starConvex_one_slitPlane hz (a := 1 - t) (b := t) (by linarith) h0 (by ring)
  rw [real_smul, real_smul] at h
  convert h using 1
  push_cast; ring

/-! ### Analytic continuations -/

/-- `F` is an analytic continuation of `₂F₁(a,b;c;·)` from the unit disc to the cut plane. -/
def IsContinuation (a b c : ℂ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F cutPlane ∧ ∀ z, ‖z‖ < 1 → F z = ₂F₁ a b c z

lemma eqOn_cutPlane {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F cutPlane)
    (hG : DifferentiableOn ℂ G cutPlane) (h : ∀ z, ‖z‖ < 1 → F z = G z) : EqOn F G cutPlane := by
  refine (hF.analyticOnNhd isOpen_cutPlane).eqOn_of_preconnected_of_eventuallyEq
    (hG.analyticOnNhd isOpen_cutPlane) isPreconnected_cutPlane zero_mem_cutPlane ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  exact h z (mem_ball_zero_iff.1 hz)

/-! ### Euler's integral -/

/-- Euler's integral `∫₀¹ t^{b-1} (1-t)^{c-b-1} (1-zt)^{-a} dt`. -/
noncomputable def eulerI (a b c z : ℂ) : ℂ :=
  ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - z * t) ^ (-a)

section Euler

variable {a b c : ℂ}

/-- Euler's integral is `B(b,c-b) ₂F₁(a,b;c;z)` for `|z| < 1`: the binomial series is integrated
term by term. -/
lemma eulerI_eq (hb : 0 < b.re) (hc : b.re < c.re) {z : ℂ} (hz : ‖z‖ < 1) :
    eulerI a b c z = betaIntegral b (c - b) * ₂F₁ a b c z := by
  have hcb : 0 < (c - b).re := by rw [sub_re]; linarith
  have hc0 : 0 < c.re := by linarith
  have hS : Summable fun n : ℕ => ‖∏ i ∈ range n, (a + i) / (i + 1)‖ * ‖z‖ ^ n := by
    have := (hasSum_binomial a hz).summable.norm
    simpa only [norm_mul, norm_pow] using this
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := fun (n : ℕ) (t : ℝ) => ((∏ i ∈ range n, (a + i) / (i + 1)) * z ^ n) *
      ((t : ℂ) ^ (b + n - 1) * (1 - (t : ℂ)) ^ (c - b - 1)))
    (f := fun t : ℝ => (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - z * t) ^ (-a))
    (fun n t => (‖∏ i ∈ range n, (a + i) / (i + 1)‖ * ‖z‖ ^ n) *
      (t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1))) ?_ ?_ ?_ ?_ ?_
  · rw [eulerI, ← key.tsum_eq, ordinaryHypergeometric_eq_tsum]
    simp only [smul_eq_mul]
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hbn : 0 < (b + n).re := by rw [add_re, natCast_re]; positivity
    have hcn : 0 < (c + n).re := by rw [add_re, natCast_re]; positivity
    have ncn := Gamma_ne_zero_of_re_pos hcn
    have nc := Gamma_ne_zero_of_re_pos hc0
    rw [integral_const_mul, ← betaIntegral_eq_Ioo, betaIntegral_eq_Gamma_mul_div _ _ hbn hcb,
      betaIntegral_eq_Gamma_mul_div _ _ hb hcb, show b + n + (c - b) = c + n by ring,
      show b + (c - b) = c by ring, Gamma_add_nat hb, Gamma_add_nat hc0, prod_div_distrib,
      ascPochhammer_eval_eq, ascPochhammer_eval_eq, ascPochhammer_eval_eq]
    have h2 : ∏ i ∈ range n, ((i : ℂ) + 1) = (n.factorial : ℂ) := by
      rw [← prod_range_add_one_eq_factorial]; push_cast; rfl
    rw [Gamma_add_nat hc0] at ncn
    have h3 := left_ne_zero_of_mul ncn
    have h4 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [h2]
    field_simp
  · intro n
    exact ((integrableOn_beta (u := b + n)
      (by rw [add_re, natCast_re]; positivity) hcb).const_mul _).1
  · intro n
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    rw [norm_mul, norm_beta ht, norm_mul, norm_pow, show (b + n).re - 1 = b.re - 1 + n by
      simp; ring, Real.rpow_add ht.1, Real.rpow_natCast]
    have h1 : 0 ≤ t ^ (b.re - 1) := Real.rpow_nonneg ht.1.le _
    have h2 : 0 ≤ (1 - t) ^ ((c - b).re - 1) := Real.rpow_nonneg (sub_pos.2 ht.2).le _
    have h3 : t ^ n ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    gcongr
    exact mul_le_of_le_one_right h1 h3
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun t _ => hS.mul_right _
  · have h1 : IntegrableOn (fun t : ℝ => t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1))
        (Ioo 0 1) :=
      IntegrableOn.congr_fun (integrableOn_beta hb hcb).norm (fun t ht => norm_beta ht)
        measurableSet_Ioo
    simp_rw [tsum_mul_right]
    exact h1.const_mul _
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    have hzt : ‖z * t‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [norm_nonneg z, ht.1, ht.2]
    have h1 := (hasSum_binomial a hzt).mul_left
      ((t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1))
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    convert h1 using 1
    · ext n
      rw [show b + n - 1 = b - 1 + n by ring, cpow_add _ _ ht0, cpow_natCast, mul_pow]
      ring
    · rw [one_div, ← cpow_neg]

/-- Euler's integral is analytic in the cut plane. -/
lemma differentiableOn_eulerI (hb : 0 < b.re) (hc : b.re < c.re) :
    DifferentiableOn ℂ (eulerI a b c) cutPlane := by
  have hcb : 0 < (c - b).re := by rw [sub_re]; linarith
  intro z0 hz0
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_cutPlane.mem_nhds hz0)
  have cont : ∀ e : ℂ, ContinuousOn (fun p : ℂ × ℝ => (1 - p.1 * (p.2 : ℂ)) ^ e)
      (Metric.closedBall z0 ε ×ˢ Set.Icc 0 1) := fun e p hp =>
    (ContinuousAt.comp (f := fun p : ℂ × ℝ => 1 - p.1 * (p.2 : ℂ)) (g := fun w => w ^ e)
      (continuousAt_cpow_const (one_sub_mul_mem (hsub hp.1) hp.2.1 hp.2.2))
      (by fun_prop)).continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z0 ε).prod isCompact_Icc).exists_bound_of_continuousOn
    (cont (-a - 1))
  obtain ⟨M', hM'⟩ := ((isCompact_closedBall z0 ε).prod isCompact_Icc).exists_bound_of_continuousOn
    (cont (-a))
  have hint := integrableOn_beta hb hcb
  have hmeas : ∀ (z : ℂ), z ∈ Metric.closedBall z0 ε → ∀ e : ℂ,
      AEStronglyMeasurable (fun t : ℝ => (1 - z * (t : ℂ)) ^ e) (volume.restrict (Ioo 0 1)) := by
    intro z hz e
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioo
    exact (ContinuousAt.comp (f := fun t : ℝ => 1 - z * (t : ℂ)) (g := fun w => w ^ e)
      (continuousAt_cpow_const (one_sub_mul_mem (hsub hz) ht.1.le ht.2.le))
      (by fun_prop)).continuousWithinAt
  have h0 : z0 ∈ Metric.closedBall z0 ε := Metric.mem_closedBall_self hε.le
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (s := Metric.closedBall z0 ε) (x₀ := z0)
    (F := fun z t => (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - z * t) ^ (-a))
    (F' := fun z t => (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) *
      (-a * (1 - z * t) ^ (-a - 1) * (-(t : ℂ))))
    (bound := fun t => ‖(t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1)‖ * (‖a‖ * M))
    (Metric.closedBall_mem_nhds z0 hε) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · filter_upwards [Metric.closedBall_mem_nhds z0 hε] with z hz
    exact hint.1.mul (hmeas z hz _)
  · refine Integrable.mul_bdd (c := M') hint (hmeas z0 h0 _) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    exact hM' (z0, t) ⟨h0, ht.1.le, ht.2.le⟩
  · exact hint.1.mul (((hmeas z0 h0 _).const_mul (-a)).mul (by fun_prop))
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht z hz => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 := hM (z, t) ⟨hz, ht.1.le, ht.2.le⟩
    rw [norm_mul, norm_mul, norm_neg, norm_neg, norm_real, Real.norm_of_nonneg ht.1.le]
    calc ‖a‖ * ‖(1 - z * (t : ℂ)) ^ (-a - 1)‖ * t ≤ ‖a‖ * M * 1 := by
          have := (norm_nonneg _).trans h1
          have := ht.1.le
          gcongr
          exact ht.2.le
      _ = ‖a‖ * M := mul_one _
  · exact hint.norm.mul_const _
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht z hz => ?_
    have h1 : HasDerivAt (fun z : ℂ => 1 - z * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).mul_const (t : ℂ)).const_sub 1
    exact (h1.cpow_const (one_sub_mul_mem (hsub hz) ht.1.le ht.2.le)).const_mul _

/-- Euler's integral gives the continuation for `0 < Re b < Re c`. -/
lemma isContinuation_euler (hb : 0 < b.re) (hc : b.re < c.re) :
    IsContinuation a b c fun z => Gamma c / (Gamma b * Gamma (c - b)) * eulerI a b c z := by
  have hcb : 0 < (c - b).re := by rw [sub_re]; linarith
  have hc0 : 0 < c.re := by linarith
  refine ⟨(differentiableOn_eulerI hb hc).const_mul _, fun z hz => ?_⟩
  have n1 := Gamma_ne_zero_of_re_pos hb
  have n2 := Gamma_ne_zero_of_re_pos hcb
  have n3 := Gamma_ne_zero_of_re_pos hc0
  simp only
  rw [eulerI_eq hb hc hz, betaIntegral_eq_Gamma_mul_div _ _ hb hcb, show b + (c - b) = c by ring]
  field_simp

end Euler

/-! ### Existence for all parameters -/

section Existence

variable {a b c : ℂ}

/-- One step of the contiguous relation: `F(a+1,b+1;c+2)` and `F(a,b+1;c+1)` give `F(a,b;c)`. -/
lemma IsContinuation.step (hc : ∀ k : ℕ, c ≠ -k) {F G : ℂ → ℂ}
    (hF : IsContinuation a (b + 1) (c + 1) F) (hG : IsContinuation (a + 1) (b + 1) (c + 2) G) :
    IsContinuation a b c fun z => F z - a * (c - b) / (c * (c + 1)) * z * G z :=
  ⟨hF.1.sub (((differentiableOn_const _).mul differentiableOn_id).mul hG.1), fun z hz => by
    simp only [hF.2 z hz, hG.2 z hz]
    rw [hyper_rec hc hz]⟩

lemma hyper_symm (a b c : ℂ) : (₂F₁ a b c : ℂ → ℂ) = ₂F₁ b a c := by
  ext z
  rw [ordinaryHypergeometric, ordinaryHypergeometric, ordinaryHypergeometricSeries_symm]

lemma IsContinuation.symm {F : ℂ → ℂ} (h : IsContinuation a b c F) : IsContinuation b a c F :=
  ⟨h.1, fun z hz => by rw [h.2 z hz, hyper_symm]⟩

lemma add_one_ne (hc : ∀ k : ℕ, c ≠ -k) : ∀ k : ℕ, c + 1 ≠ -k := fun k h =>
  hc (k + 1) (by push_cast; linear_combination h)

/-- **The continuation exists** for all complex `a`, `b` and every `c` that is not one of
`0, -1, -2, …`. -/
theorem exists_continuation (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) : ∃ F, IsContinuation a b c F := by
  have key : ∀ (N : ℕ) (a b c : ℂ), (∀ k : ℕ, c ≠ -k) → -(N : ℝ) < b.re → -(N : ℝ) < (c - b).re →
      ∃ F, IsContinuation a b c F := by
    intro N
    induction N with
    | zero =>
      intro a b c _ h1 h2
      simp only [Nat.cast_zero, neg_zero, sub_re] at h1 h2
      exact ⟨_, isContinuation_euler h1 (by linarith)⟩
    | succ N ih =>
      intro a b c hc h1 h2
      have hc1 := add_one_ne hc
      have hc2 := add_one_ne hc1
      have hc3 := add_one_ne hc2
      push_cast at h1 h2
      obtain ⟨F2, h3⟩ := ih (a + 1) (b + 1) (c + 1 + 1) hc2 (by rw [add_re, one_re]; linarith)
        (by rw [show c + 1 + 1 - (b + 1) = c - b + 1 by ring, add_re, one_re]; linarith)
      obtain ⟨F3, h4⟩ := ih (a + 1) (b + 1 + 1) (c + 1 + 1 + 1) hc3
        (by rw [add_re, add_re, one_re]; linarith)
        (by rw [show c + 1 + 1 + 1 - (b + 1 + 1) = c - b + 1 by ring, add_re, one_re]; linarith)
      have h5 := IsContinuation.step (a := b + 1) (b := a) hc1 h3.symm
        (by rw [show c + 1 + 2 = c + 1 + 1 + 1 by ring]; exact h4.symm)
      exact ⟨_, IsContinuation.step hc h5.symm
        (by rw [show c + 2 = c + 1 + 1 by ring]; exact h3)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-b.re) (-(c - b).re))
  have h1 := (le_max_left _ _).trans_lt hN
  have h2 := (le_max_right _ _).trans_lt hN
  exact key N a b c hc (by linarith) (by linarith)

open Classical in
/-- **The hypergeometric function `₂F₁(a,b;c;z)` on `ℂ ∖ [1, ∞)`**: the analytic continuation of
the hypergeometric series. It exists when `c` is not one of `0, -1, -2, …`, where the series is not
defined. -/
noncomputable def hyperF (a b c : ℂ) : ℂ → ℂ :=
  if h : ∃ F, IsContinuation a b c F then h.choose else 0

/-- `hyperF a b c` is analytic in the cut plane and equals the series for `|z| < 1`. -/
theorem hyperF_spec (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) : IsContinuation a b c (hyperF a b c) := by
  have h := exists_continuation a b hc
  rw [hyperF, dite_eq_left h]
  exact h.choose_spec

/-- The continuation is unique. -/
theorem hyperF_unique (hc : ∀ k : ℕ, c ≠ -k) {F : ℂ → ℂ} (hF : IsContinuation a b c F) :
    EqOn F (hyperF a b c) cutPlane :=
  eqOn_cutPlane hF.1 (hyperF_spec a b hc).1 fun z hz => by
    rw [hF.2 z hz, (hyperF_spec a b hc).2 z hz]

/-- **Euler's integral** for the continuation:
`₂F₁(a,b;c;z) = Γ(c)/(Γ(b)Γ(c-b)) ∫₀¹ t^{b-1} (1-t)^{c-b-1} (1-zt)^{-a} dt` for `0 < Re b < Re c`
and `z ∈ ℂ ∖ [1, ∞)`. -/
theorem hyperF_eq_euler (hb : 0 < b.re) (hbc : b.re < c.re) {z : ℂ} (hz : z ∈ cutPlane) :
    hyperF a b c z = Gamma c / (Gamma b * Gamma (c - b)) * eulerI a b c z := by
  refine (hyperF_unique (fun k hk => ?_) (isContinuation_euler hb hbc) hz).symm
  have := congr_arg re hk
  simp at this
  linarith [k.cast_nonneg (α := ℝ)]

lemma hyperF_zero (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) : hyperF a b c 0 = 1 := by
  rw [(hyperF_spec a b hc).2 0 (by simp), ordinaryHypergeometric_zero]

/-- The contiguous relation on the cut plane. -/
theorem hyperF_rec (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) {z : ℂ} (hz : z ∈ cutPlane) :
    hyperF a b c z = hyperF a (b + 1) (c + 1) z -
      a * (c - b) / (c * (c + 1)) * z * hyperF (a + 1) (b + 1) (c + 2) z := by
  have hc1 := add_one_ne hc
  have hc2 : ∀ k : ℕ, c + 2 ≠ -k := by
    rw [show c + 2 = c + 1 + 1 by ring]; exact add_one_ne hc1
  exact (hyperF_unique hc ((hyperF_spec a (b + 1) hc1).step hc
    (hyperF_spec (a + 1) (b + 1) hc2)) hz).symm

lemma hyperF_symm (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) {z : ℂ} (hz : z ∈ cutPlane) :
    hyperF a b c z = hyperF b a c z :=
  hyperF_unique hc (hyperF_spec a b hc).symm hz

end Existence

/-! ### No common zero -/

/-- Two analytic functions that solve a linear system of first order and vanish at one point are
zero near this point. -/
lemma system_unique {f g p q r s : ℂ → ℂ} {z0 : ℂ} (hf : AnalyticAt ℂ f z0)
    (hg : AnalyticAt ℂ g z0) (hp : AnalyticAt ℂ p z0) (hq : AnalyticAt ℂ q z0)
    (hr : AnalyticAt ℂ r z0) (hs : AnalyticAt ℂ s z0)
    (h1 : deriv f =ᶠ[𝓝 z0] p * f + q * g) (h2 : deriv g =ᶠ[𝓝 z0] r * f + s * g)
    (f0 : f z0 = 0) (g0 : g z0 = 0) : ∀ᶠ z in 𝓝 z0, f z = 0 := by
  have ge : ∀ {u v : ℂ → ℂ} {n : ℕ∞}, AnalyticAt ℂ u z0 → AnalyticAt ℂ v z0 →
      n ≤ analyticOrderAt v z0 → n ≤ analyticOrderAt (u * v) z0 := fun hu hv h => by
    rw [analyticOrderAt_mul hu hv]; exact h.trans le_add_self
  have key : ∀ n : ℕ, (n : ℕ∞) ≤ analyticOrderAt f z0 ∧ (n : ℕ∞) ≤ analyticOrderAt g z0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : (n : ℕ∞) ≤ analyticOrderAt (deriv f) z0 := by
        rw [analyticOrderAt_congr h1]
        exact (le_min (ge hp hf ih.1) (ge hq hg ih.2)).trans le_analyticOrderAt_add
      have e2 : (n : ℕ∞) ≤ analyticOrderAt (deriv g) z0 := by
        rw [analyticOrderAt_congr h2]
        exact (le_min (ge hr hf ih.1) (ge hs hg ih.2)).trans le_analyticOrderAt_add
      push_cast
      exact ⟨(analyticOrderAt_deriv_ge_iff hf f0).1 e1, (analyticOrderAt_deriv_ge_iff hg g0).1 e2⟩
  rw [← analyticOrderAt_eq_top]
  exact ENat.eq_top_iff_forall_ge.2 fun n => (key n).1

section NoCommonZero

variable {a b c : ℂ}

/-- `F(a,b;c;z)` and `F(a,b+1;c+1;z)` do not vanish together on the cut plane. -/
theorem hyperF_ne (hc : ∀ k : ℕ, c ≠ -k) {z : ℂ} (hz : z ∈ cutPlane) (h : hyperF a b c z = 0) :
    hyperF a (b + 1) (c + 1) z ≠ 0 := by
  have hc1 := add_one_ne hc
  have hc0 : c ≠ 0 := by simpa using hc 0
  set F := hyperF a b c with hF
  set G := hyperF a (b + 1) (c + 1) with hG
  have sF := hyperF_spec a b hc
  have sG := hyperF_spec a (b + 1) hc1
  have aF := sF.1.analyticOnNhd isOpen_cutPlane
  have aG := sG.1.analyticOnNhd isOpen_cutPlane
  have F0 : F 0 = 1 := hyperF_zero a b hc
  have hz0 : z ≠ 0 := by rintro rfl; rw [F0] at h; exact one_ne_zero h
  -- the derivatives agree with those of the series in the unit disc
  have hd : ∀ {H : ℂ → ℂ} {a b c : ℂ}, IsContinuation a b c H → ∀ z, ‖z‖ < 1 →
      deriv H z = deriv (₂F₁ a b c : ℂ → ℂ) z := fun hH z hz => by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
    exact hH.2 w (mem_ball_zero_iff.1 hw)
  have dF : DifferentiableOn ℂ (deriv F) cutPlane := sF.1.deriv isOpen_cutPlane
  have dG : DifferentiableOn ℂ (deriv G) cutPlane := sG.1.deriv isOpen_cutPlane
  have r1 : ∀ w ∈ cutPlane, b * (c * G w + w * deriv G w) = c * (b * F w + w * deriv F w) := by
    refine eqOn_cutPlane (F := fun w => b * (c * G w + w * deriv G w))
      (G := fun w => c * (b * F w + w * deriv F w))
      (((sG.1.const_mul c).add (differentiableOn_id.mul dG)).const_mul b)
      (((sF.1.const_mul b).add (differentiableOn_id.mul dF)).const_mul c) fun w hw => ?_
    simp only [hF, hG]
    rw [sG.2 w hw, sF.2 w hw, hd sG w hw, hd sF w hw]
    exact hyper_deriv_one hc hw
  have r2 : ∀ w ∈ cutPlane, c * (w * deriv F w) = w * (b * (a * G w + w * deriv G w)) := by
    refine eqOn_cutPlane (F := fun w => c * (w * deriv F w))
      (G := fun w => w * (b * (a * G w + w * deriv G w)))
      ((differentiableOn_id.mul dF).const_mul c)
      (differentiableOn_id.mul (((sG.1.const_mul a).add (differentiableOn_id.mul dG)).const_mul b))
      fun w hw => ?_
    simp only [hF, hG]
    rw [sG.2 w hw, hd sG w hw, hd sF w hw]
    exact hyper_deriv_two hc hw
  have hone : ∀ w ∈ cutPlane, 1 - w ≠ 0 := fun w hw => slitPlane_ne_zero hw
  -- the case `b = 0`: `F = 1`
  by_cases hb : b = 0
  · exfalso
    have : ∀ w ∈ cutPlane, F w = 1 := by
      refine eqOn_cutPlane (G := fun _ => 1) sF.1 (differentiableOn_const _) fun w hw => ?_
      rw [hF, sF.2 w hw]
      refine (hasSum_hyper a b c hw).unique ?_
      have := hasSum_single (f := fun k => hyperC a b c k * w ^ k) 0 fun k hk => by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [hyperC, prod_shift b, hb]; simp
      simpa using this
    rw [this z hz] at h
    exact one_ne_zero h
  intro hG0
  have hev : ∀ᶠ w in 𝓝 z, w ∈ cutPlane ∧ w ≠ 0 :=
    (isOpen_cutPlane.eventually_mem hz).and (isOpen_ne.eventually_mem hz0)
  have a1 : AnalyticAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
  have a2 : AnalyticAt ℂ (fun w : ℂ => b / (1 - w)) z := analyticAt_const.div a1 (hone z hz)
  have a3 : AnalyticAt ℂ (fun w : ℂ => -(b * (c - a) / c) / (1 - w)) z :=
    analyticAt_const.div a1 (hone z hz)
  have a4 : AnalyticAt ℂ (fun w : ℂ => c / (1 - w) / w) z :=
    (analyticAt_const.div a1 (hone z hz)).div analyticAt_id hz0
  have a5 : AnalyticAt ℂ (fun w : ℂ => (-(c - a) / (1 - w) - a) / w) z :=
    ((analyticAt_const.div a1 (hone z hz)).sub analyticAt_const).div analyticAt_id hz0
  have e1 : ∀ w, w ∈ cutPlane ∧ w ≠ 0 →
      deriv F w = b / (1 - w) * F w + -(b * (c - a) / c) / (1 - w) * G w := by
    intro w ⟨hw, hw0⟩
    have h1 := hone w hw
    have h2 := r1 w hw
    have h3 : c * deriv F w = b * (a * G w + w * deriv G w) :=
      mul_left_cancel₀ hw0 (by linear_combination r2 w hw)
    field_simp
    linear_combination h3 + h2
  have hzero := system_unique (aF z hz) (aG z hz) a2 a3 a4 a5
    (by filter_upwards [hev] with w hw using e1 w hw) (by
      filter_upwards [hev] with w hw
      have h1 := hone w hw.1
      have h2 := r1 w hw.1
      have h4 := e1 w hw
      have hw0 := hw.2
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [h4] at h2
      field_simp at h2 ⊢
      linear_combination h2) h hG0
  have : EqOn F 0 cutPlane := aF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_cutPlane hz hzero
  have h1 := this zero_mem_cutPlane
  rw [F0] at h1
  exact one_ne_zero h1

end NoCommonZero

end NAKFractions
