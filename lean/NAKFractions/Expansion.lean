/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Remark 4.2: the large-`z`
expansion of the Whittaker functions, with the bridge values of the opposite mode as coefficients.

The paper cites DLMF 13.7.3. Here `V(a,b,z)` is bounded in a sector `|arg z| ≤ π - δ` and tends to
`1` there, by its integral, and `V(a,b)' = (ab/z²) V(a+1,b+1)`. So the expansion of `V(a+1,b+1)` to
order `N` gives that of `V(a,b)` to order `N + 1` by integration along rays.
-/
import NAKFractions.Mellin

namespace NAKFractions

open MeasureTheory Set Filter Topology Complex

/-- The cone `|z + t| ≥ c (|z| + t)` for all `t ≥ 0`. -/
def cone (c : ℝ) : Set ℂ := {z | z ∈ slitPlane ∧ ∀ t : ℝ, 0 ≤ t → c * (‖z‖ + t) ≤ ‖z + t‖}

lemma cone_smul {c : ℝ} {z : ℂ} (hz : z ∈ cone c) {r : ℝ} (hr : 0 < r) : (r : ℂ) * z ∈ cone c := by
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, fun t ht => ?_⟩
  · rcases h1 with h1 | h1
    · left; simpa using mul_pos hr h1
    · right; simpa using ⟨hr.ne', h1⟩
  · have h3 := h2 (t / r) (by positivity)
    have h4 : (r : ℂ) * z + t = r * (z + ((t / r : ℝ) : ℂ)) := by
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      push_cast; field_simp
    rw [h4, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    calc c * (r * ‖z‖ + t) = r * (c * (‖z‖ + t / r)) := by field_simp
      _ ≤ _ := by gcongr

/-- Sectors are contained in cones. -/
lemma sector_subset_cone {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ Real.pi) {z : ℂ} (hz : z ≠ 0)
    (h : |arg z| ≤ Real.pi - δ) : z ∈ cone (Real.sin (δ / 2)) := by
  have hπ := Real.pi_pos
  refine ⟨mem_slitPlane_iff_arg.2 ⟨fun h1 => ?_, hz⟩, fun t ht => ?_⟩
  · rw [h1, abs_of_pos hπ] at h; linarith
  have hs : 0 ≤ Real.sin (δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hn := norm_nonneg z
  have h1 : z.re = ‖z‖ * Real.cos (arg z) := (norm_mul_cos_arg z).symm
  have h2 : -Real.cos δ ≤ Real.cos (arg z) := by
    rw [← Real.cos_pi_sub, ← Real.cos_abs (arg z)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h
  have h3 : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
    have := Real.cos_two_mul (δ / 2)
    rw [Real.cos_sq', show 2 * (δ / 2) = δ by ring] at this
    linarith
  have h4 : ‖z + t‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * z.re + t ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp; ring
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [h4, h1]
  have h5 : (2 * Real.sin (δ / 2) ^ 2 - 1) * (2 * t * ‖z‖) ≤
      Real.cos (arg z) * (2 * t * ‖z‖) := by
    refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h6 : 0 ≤ (1 - Real.sin (δ / 2) ^ 2) * (‖z‖ - t) ^ 2 :=
    mul_nonneg (by nlinarith [Real.sin_sq_add_cos_sq (δ / 2), sq_nonneg (Real.cos (δ / 2))])
      (sq_nonneg _)
  linarith

section Bounds

variable {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
include hc hc1

lemma cone_bounds {z : ℂ} (hz : z ∈ cone c) (hz1 : 1 ≤ ‖z‖) {t : ℝ} (ht : 0 ≤ t) :
    (c⁻¹)⁻¹ ≤ ‖1 + t / z‖ ∧ ‖1 + t / z‖ ≤ c⁻¹ * (1 + t) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz.1
  have hn : 0 < ‖z‖ := by linarith
  constructor
  · have h1 : 1 + t / z = (z + t) / z := by field_simp
    rw [inv_inv, h1, norm_div, le_div_iff₀ hn]
    refine le_trans ?_ (hz.2 t ht)
    gcongr; linarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div, norm_real, Real.norm_of_nonneg ht]
    have h1 := div_le_self ht hz1
    have h2 : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 hc1
    calc 1 + t / ‖z‖ ≤ 1 * (1 + t) := by linarith
      _ ≤ _ := by gcongr

/-- `V(a,b,z)` is bounded for `|z| ≥ 1` in a cone. -/
lemma kerV_bounded {a : ℂ} (ha : -1 < a.re) (b : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ cone c, 1 ≤ ‖z‖ → ‖kerV a b z‖ ≤ C := by
  have ha1 : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have h2 : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 hc1
  have key : ∀ b : ℂ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ cone c, 1 ≤ ‖z‖ → ‖kerI (a + 1) b z‖ ≤ C := by
    intro b
    refine ⟨‖(Gamma (a + 1))⁻¹‖ * ∫ t in Ioi (0 : ℝ), cpowC c⁻¹ b * major (a + 1).re |b.re| t,
      mul_nonneg (norm_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_),
      fun z hz hz1 => ?_⟩
    · have ht0 : (0 : ℝ) < t := ht
      have := cpowC_nonneg h2 b
      rw [major]; positivity
    · rw [kerI, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine norm_integral_le_of_norm_le ((integrableOn_major ha1 (abs_nonneg _)).const_mul _) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      obtain ⟨h3, h4⟩ := cone_bounds hc hc1 hz hz1 (le_of_lt ht)
      exact norm_ker_le _ _ z h2 ht h3 h4
  obtain ⟨C₁, h3, h4⟩ := key b
  obtain ⟨C₂, h5, h6⟩ := key (b + 1)
  refine ⟨C₁ + ‖b‖ * C₂, by positivity, fun z hz hz1 => ?_⟩
  rw [kerV]
  refine (norm_add_le _ _).trans (add_le_add (h4 z hz hz1) ?_)
  rw [norm_mul, norm_div]
  exact mul_le_mul (div_le_self (norm_nonneg _) hz1) (h6 z hz hz1) (norm_nonneg _) (norm_nonneg _)

/-- `V(a,b,rz) → 1` for `r → ∞` along every ray of a cone. -/
lemma tendsto_kerV_ray {a : ℂ} (ha : -1 < a.re) (b : ℂ) {z : ℂ} (hz : z ∈ cone c) :
    Tendsto (fun r : ℝ => kerV a b (r * z)) atTop (𝓝 1) := by
  have ha1 : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz.1
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h2 : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 hc1
  have hdiv : ∀ x : ℂ, Tendsto (fun r : ℝ => x / (r * z)) atTop (𝓝 0) := by
    intro x
    have h3 : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have h4 := h3.const_mul (x / z)
    rw [ofReal_zero, mul_zero] at h4
    refine h4.congr fun r => ?_
    rw [ofReal_inv, div_mul_eq_div_div_swap, div_eq_mul_inv (x / z)]
  have key : ∀ b : ℂ, Tendsto (fun r : ℝ => kerI (a + 1) b (r * z)) atTop (𝓝 1) := by
    intro b
    have hG : Gamma (a + 1) ≠ 0 := Gamma_ne_zero_of_re_pos ha1
    have h1 : (Gamma (a + 1))⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-t) * (t : ℂ) ^ (a + 1 - 1) = 1 := by
      have h2 := Gamma_eq_integral ha1
      rw [GammaIntegral] at h2
      simp only [ofReal_exp, ofReal_neg] at h2
      rw [← h2, inv_mul_cancel₀ hG]
    suffices h : Tendsto (fun r : ℝ => kerI (a + 1) b (r * z)) atTop
        (𝓝 ((Gamma (a + 1))⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-t) * (t : ℂ) ^ (a + 1 - 1))) by
      rwa [h1] at h
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => cpowC c⁻¹ b * major (a + 1).re |b.re| t) ?_ ?_
      ((integrableOn_major ha1 (abs_nonneg _)).const_mul _) ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact (continuousOn_ker _ b (cone_smul hz hr).1).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [eventually_ge_atTop (1 / ‖z‖)] with r hr
      have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
      have hr1 : 1 ≤ ‖(r : ℂ) * z‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
        exact (div_le_iff₀ hn).1 hr
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      obtain ⟨h3, h4⟩ := cone_bounds hc hc1 (cone_smul hz hr0) hr1 (le_of_lt ht)
      exact norm_ker_le _ b _ h2 ht h3 h4
    · refine Eventually.of_forall fun t => ?_
      have h3 := (hdiv t).const_add 1
      rw [add_zero] at h3
      have h4 := (h3.cpow (tendsto_const_nhds (x := -b)) (Or.inl (by simp))).const_mul
        (cexp (-t) * (t : ℂ) ^ (a + 1 - 1))
      simpa [ker] using h4
  have h3 := (key b).add ((hdiv b).mul (key (b + 1)))
  rw [zero_mul, add_zero] at h3
  exact h3

end Bounds

/-! ### The expansion -/

/-- The coefficients `(a)_k (b)_k / k!`. -/
noncomputable def expC (a b : ℂ) (k : ℕ) : ℂ :=
  (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b / k.factorial

/-- The partial sums `∑_{k<N} (a)_k (b)_k/k! (-1)^k/z^k`. -/
noncomputable def expS (a b : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, expC a b k * ((-1) ^ k / z ^ k)

lemma expC_succ (a b : ℂ) (k : ℕ) :
    expC a b (k + 1) * (k + 1) = a * b * expC (a + 1) (b + 1) k := by
  have e : ∀ x : ℂ, (ascPochhammer ℂ (k + 1)).eval x = x * (ascPochhammer ℂ k).eval (x + 1) := by
    intro x
    rw [ascPochhammer_succ_left]
    simp [Polynomial.eval_comp]
  have h : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [expC, expC, e, e, Nat.factorial_succ]
  push_cast
  field_simp

lemma hasDerivAt_expS (a b : ℂ) (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (expS a b (N + 1)) (a * b / z ^ 2 * expS (a + 1) (b + 1) N z) z := by
  have h1 : expS a b (N + 1) = fun z =>
      ∑ k ∈ Finset.range N, expC a b (k + 1) * ((-1) ^ (k + 1) / z ^ (k + 1)) + expC a b 0 := by
    funext z
    rw [expS, Finset.sum_range_succ']
    simp
  rw [h1, expS, Finset.mul_sum]
  refine (HasDerivAt.fun_sum fun k _ => ?_).add_const _
  have d := ((hasDerivAt_pow (k + 1) z).inv (pow_ne_zero _ hz)).const_mul
    (expC a b (k + 1) * (-1) ^ (k + 1))
  have h2 : (fun z : ℂ => expC a b (k + 1) * ((-1) ^ (k + 1) / z ^ (k + 1))) =
      fun z => expC a b (k + 1) * (-1) ^ (k + 1) * (fun x : ℂ => x ^ (k + 1))⁻¹ z := by
    funext z
    simp only [Pi.inv_apply]
    ring
  rw [h2]
  refine d.congr_deriv ?_
  have h3 := expC_succ a b k
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  linear_combination z ^ 2 * z ^ (2 * k) * (-1) ^ k * h3

lemma tendsto_expS_ray (a b : ℂ) (N : ℕ) (z : ℂ) :
    Tendsto (fun r : ℝ => expS a b (N + 1) (r * z)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have h1 : ∀ k ∈ Finset.range N, Tendsto (fun r : ℝ =>
      expC a b (k + 1) * ((-1) ^ (k + 1) / (r * z) ^ (k + 1))) atTop (𝓝 0) := by
    intro k _
    have h2 := (h0.pow (k + 1)).const_mul (expC a b (k + 1) * ((-1) ^ (k + 1) / z ^ (k + 1)))
    rw [ofReal_zero, zero_pow k.succ_ne_zero, mul_zero] at h2
    refine h2.congr fun r => ?_
    rw [ofReal_inv, mul_pow, inv_pow, div_mul_eq_div_div_swap, div_eq_mul_inv _ ((r : ℂ) ^ (k + 1))]
    ring
  have h2 := (tendsto_finsetSum _ h1).add_const (expC a b 0)
  rw [Finset.sum_const_zero, zero_add, show expC a b 0 = 1 by simp [expC]] at h2
  refine h2.congr fun r => ?_
  rw [expS, Finset.sum_range_succ']
  simp [expC]

/-- `V(a,b,z) = ∑_{k<N} (a)_k (b)_k/k! (-1)^k/z^k + O(z^{-N})`, uniformly in a cone. -/
theorem kerV_expansion {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (N : ℕ) :
    ∀ {a : ℂ}, -1 < a.re → ∀ b : ℂ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ cone c, 1 ≤ ‖z‖ →
      ‖kerV a b z - expS a b N z‖ ≤ C / ‖z‖ ^ N := by
  induction N with
  | zero =>
    intro a ha b
    obtain ⟨C, h1, h2⟩ := kerV_bounded hc hc1 ha b
    exact ⟨C, h1, fun z hz hz1 => by simpa [expS] using h2 z hz hz1⟩
  | succ N ih =>
    intro a ha b
    have ha1 : -1 < (a + 1).re := by rw [add_re, one_re]; linarith
    obtain ⟨C, h1, h2⟩ := ih ha1 (b + 1)
    refine ⟨‖a * b‖ * C, by positivity, fun z hz hz1 => ?_⟩
    have hz0 : z ≠ 0 := slitPlane_ne_zero hz.1
    have hn : 0 < ‖z‖ := by linarith
    set K := ‖a * b‖ * C / ‖z‖ ^ (N + 1) with hK
    have hK0 : 0 ≤ K := by positivity
    set g : ℝ → ℂ := fun r => kerV a b (r * z) - expS a b (N + 1) (r * z) with hg
    set g' : ℝ → ℂ := fun r => a * b / (r * z) ^ 2 *
      (kerV (a + 1) (b + 1) (r * z) - expS (a + 1) (b + 1) N (r * z)) * z with hg'
    have hd : ∀ r : ℝ, 1 ≤ r → HasDerivAt g (g' r) r := by
      intro r hr
      have hr0 : 0 < r := by linarith
      have hm := cone_smul hz hr0
      have d1 := (hasDerivAt_kerV ha b hm.1).sub (hasDerivAt_expS a b N (slitPlane_ne_zero hm.1))
      have d2 : HasDerivAt (fun r : ℝ => (r : ℂ) * z) z r := by
        simpa using! (ofRealCLM.hasDerivAt (x := r)).mul_const z
      refine (d1.comp r d2).congr_deriv ?_
      simp only [hg']
      ring
    have hb : ∀ r : ℝ, 1 ≤ r → ‖g' r‖ ≤ K / r ^ 2 := by
      intro r hr
      have hr0 : 0 < r := by linarith
      have hrz : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
      have h3 := h2 _ (cone_smul hz hr0) (by rw [hrz]; exact one_le_mul_of_one_le_of_one_le hr hz1)
      rw [hrz] at h3
      simp only [hg']
      rw [norm_mul, norm_mul, norm_div, norm_pow, hrz]
      have h4 : C / (r * ‖z‖) ^ N ≤ C / ‖z‖ ^ N := by
        gcongr
        exact le_mul_of_one_le_left hn.le hr
      calc _ ≤ ‖a * b‖ / (r * ‖z‖) ^ 2 * (C / ‖z‖ ^ N) * ‖z‖ := by gcongr; exact h3.trans h4
        _ = _ := by rw [hK]; field_simp; ring
    have hbound : ∀ R : ℝ, 1 ≤ R → ‖g R - g 1‖ ≤ K := by
      intro R hR
      have h3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 1) (b := R)
        (f := fun r => g r - g 1) (f' := g') (B := fun r => K - K / r) (B' := fun r => K / r ^ 2)
        (fun r hr => ((hd r hr.1).sub_const (g 1)).continuousAt.continuousWithinAt)
        (fun r hr => ((hd r hr.1).sub_const _).hasDerivWithinAt) (by simp)
        (fun r hr => ?_) (fun r hr => ?_) (fun r hr => hb r hr.1) (right_mem_Icc.2 hR)
      · refine h3.trans ?_
        have : 0 ≤ K / R := by positivity
        linarith
      · have hr0 : r ≠ 0 := by have := hr.1; positivity
        have h4 : ContinuousAt (fun r : ℝ => K - K / r) r :=
          continuousAt_const.sub (continuousAt_const.div continuousAt_id hr0)
        exact h4.continuousWithinAt
      · have hr0 : r ≠ 0 := by have := hr.1; positivity
        refine (((hasDerivAt_inv hr0).const_mul K).const_sub K).congr_deriv ?_ |>.hasDerivWithinAt
        ring
    have hlim : Tendsto g atTop (𝓝 0) := by
      have := (tendsto_kerV_ray hc hc1 ha b hz).sub (tendsto_expS_ray a b N z)
      rwa [sub_self] at this
    have h3 : ‖0 - g 1‖ ≤ K := by
      refine le_of_tendsto (hlim.sub_const (g 1)).norm ?_
      filter_upwards [eventually_ge_atTop 1] with R hR using hbound R hR
    rw [zero_sub, norm_neg] at h3
    simpa [hg] using h3

/-- **Remark 4.2**, equation (29): for `|z| → ∞` in the sector `|arg z| ≤ π - δ`,
`e^{z/2} z^{-κ} W_{κ,iξ}(z) = ∑_{k<N} (g_{-n}(k-κ)/g_{-n}(-κ)) (-1)^k/z^k + O(z^{-N})` for every
`N`, where `κ = sgn(n) · 3/4`. -/
theorem N_moments {n : ℤ} (hn : n ≠ 0) (ξ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ Real.pi) (N : ℕ) :
    ∃ C : ℝ, ∀ z : ℂ, |arg z| ≤ Real.pi - δ → 1 ≤ ‖z‖ →
      ‖cexp (z / 2) * z ^ (-(kap n : ℂ)) * whitW (kap n) (I * ξ) z -
        ∑ k ∈ Finset.range N, gn (-n) ξ (k - kap n) / gn (-n) ξ (-kap n) * ((-1) ^ k / z ^ k)‖ ≤
          C / ‖z‖ ^ N := by
  have hs : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨C, -, h⟩ := kerV_expansion hs (Real.sin_le_one _) N (nA_re (kap_lt n) ξ) (nB (kap n) ξ)
  refine ⟨C, fun z hz hz1 => ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 := h z (sector_subset_cone hδ hδ' hz0 hz) hz1
  have h2 : cexp (z / 2) * z ^ (-(kap n : ℂ)) * whitW (kap n) (I * ξ) z =
      kerV (nA (kap n) ξ) (nB (kap n) ξ) z := by
    have e1 : cexp (z / 2) * cexp (-z / 2) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    have e2 : z ^ (-(kap n : ℂ)) * z ^ (kap n : ℂ) = 1 := by
      rw [← cpow_add _ _ hz0]; simp
    rw [whitW_nA]
    linear_combination (z ^ (-(kap n : ℂ)) * z ^ (kap n : ℂ) *
      kerV (nA (kap n) ξ) (nB (kap n) ξ) z) * e1 + kerV (nA (kap n) ξ) (nB (kap n) ξ) z * e2
  have h3 : ∑ k ∈ Finset.range N, gn (-n) ξ (k - kap n) / gn (-n) ξ (-kap n) *
      ((-1) ^ k / z ^ k) = expS (nA (kap n) ξ) (nB (kap n) ξ) N z :=
    Finset.sum_congr rfl fun k _ => by rw [← moments_eq hn, expC]
  rw [h2, h3]
  exact h1

end NAKFractions
