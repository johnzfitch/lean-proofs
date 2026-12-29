/-
"Every Context Casts a Shadow", Remark 5.4, last part: the recency-invariant mode is not preserved
best at every length of the history.

`v_0(t) = e^{(k-1)t/2}` is the ground state of `L_k` in the variable `t = log y`, and `v_1` is the
first Robin mode. For every `k > 1` and `λ > 0` the fidelity of `v_0` is larger than that of `v_1`
on short intervals and smaller on long ones. For long intervals the argument is that of the paper.
Folding the square onto `u = t - s` gives `⟨T v_0, v_0⟩ ≤ m ‖v_0‖²` with
`m = 2 ∫_0^∞ K(u) e^{-(k-1)u/2} du < σ̂(0)`, and Jensen's inequality for `x / (x + λ)` bounds the
fidelity by `m / (m + λ)`. For `v_1` the same folding gives
`⟨T v_1, v_1⟩ ≥ (σ̂(0) - o(1)) ‖v_1‖²`, because `v_1` changes by `O(u/L)` under a shift by `u`.
On a short interval the kernel is almost constant, so the fidelity of `v_0` is of the order `L`,
while that of `v_1` is `O(L²)`, because `v_1` is almost orthogonal to the constants.
-/
import ContextShadow.CosineOrder
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds

namespace ContextShadow

open MeasureTheory Set Function EichlerKernel Filter Topology

variable {k L lam : ℝ}

/-! ### Half-line integrals of the kernel -/

lemma symb_zero_eq (hk : 0 < k) : symb k 0 = 2 * ∫ u in Ioi 0, ptFun k u := by
  rw [← integral_ptFun hk, ← integral_comp_abs (f := ptFun k)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  rcases abs_choice u with h | h <;> simp only [h, ptFun_neg]

lemma integrableOn_moment (hk : 0 < k) (n : ℕ) :
    IntegrableOn (fun u => ptFun k u * u ^ n) (Ioi 0) := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := k / 2)
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) zero_lt_one (by positivity)
  refine h1.mono' ((continuous_ptFun k).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [Real.norm_of_nonneg (mul_nonneg (ptFun_pos k u).le (by positivity)), Real.rpow_natCast,
    Real.rpow_one, mul_comm]
  gcongr
  refine (ptFun_le_exp hk.le u).trans (le_of_eq ?_)
  rw [abs_of_pos hu0]

/-- `m = 2 ∫_0^∞ K(u) e^{-βu} du`. -/
noncomputable def decayRate (k β : ℝ) : ℝ := 2 * ∫ u in Ioi 0, ptFun k u * Real.exp (-β * u)

lemma integrableOn_decay (hk : 0 < k) {β : ℝ} (hβ : 0 ≤ β) :
    IntegrableOn (fun u => ptFun k u * Real.exp (-β * u)) (Ioi 0) := by
  refine (integrable_ptFun hk).integrableOn.mono'
    ((continuous_ptFun k).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have h1 := (ptFun_pos k u).le
  rw [Real.norm_of_nonneg (mul_nonneg h1 (Real.exp_pos _).le)]
  refine mul_le_of_le_one_right h1 (Real.exp_le_one_iff.2 ?_)
  nlinarith

lemma decayRate_nonneg (k β : ℝ) : 0 ≤ decayRate k β :=
  mul_nonneg (by norm_num) (integral_nonneg fun u =>
    mul_nonneg (ptFun_pos k u).le (Real.exp_pos _).le)

/-- `m < σ̂(0)` for `β > 0`. -/
lemma decayRate_lt (hk : 0 < k) {β : ℝ} (hβ : 0 < β) : decayRate k β < symb k 0 := by
  have h1 := integrableOn_decay hk hβ.le
  have h2 : IntegrableOn (ptFun k) (Ioi 0) := (integrable_ptFun hk).integrableOn
  have h3 : ∀ u ∈ Ioi (0 : ℝ), 0 < ptFun k u - ptFun k u * Real.exp (-β * u) := fun u hu => by
    have h4 : Real.exp (-β * u) < 1 := Real.exp_lt_one_iff.2 (by
      have := mul_pos hβ hu; linarith)
    nlinarith [ptFun_pos k u]
  have h5 : 0 < ∫ u in Ioi 0, (ptFun k u - ptFun k u * Real.exp (-β * u)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (h3 u hu).le) (h2.sub h1)]
    have h6 : Ioi (0 : ℝ) ⊆ support (fun u => ptFun k u - ptFun k u * Real.exp (-β * u)) ∩
        Ioi 0 := fun u hu => ⟨(h3 u hu).ne', hu⟩
    exact lt_of_lt_of_le (by simp) (measure_mono h6)
  rw [integral_sub h2 h1] at h5
  rw [symb_zero_eq hk, decayRate]
  linarith

/-! ### The form of an exponential -/

lemma continuous_overlap (L : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun u => ∫ t in u..L, f t * f (t - u) := by
  have h1 : (fun u => ∫ t in u..L, f t * f (t - u)) = fun u => -∫ t in L..u, f t * f (t - u) :=
    funext fun u => intervalIntegral.integral_symm _ _
  rw [h1]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun u t => f t * f (t - u)) (by fun_prop) continuous_id).neg

/-- `⟨T g, g⟩ ≤ m ‖g‖²` for `g(t) = e^{β(t+a)}`. -/
lemma form_exp_le (hk : 0 < k) (hL : 0 < L) {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) :
    ∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * Real.exp (β * (t + a)) * Real.exp (β * (s + a)) ≤
      decayRate k β * ∫ t in 0..L, Real.exp (β * (t + a)) ^ 2 := by
  have hK := continuous_ptFun k
  set N := ∫ t in 0..L, Real.exp (β * (t + a)) ^ 2 with hN
  have hN0 : 0 ≤ N := intervalIntegral.integral_nonneg hL.le fun t _ => by positivity
  rw [fold_square hL.le hK (ptFun_neg k) (f := fun t => Real.exp (β * (t + a))) (by fun_prop)]
  have h1 : ∀ u ∈ Icc 0 L, ∫ t in u..L, Real.exp (β * (t + a)) * Real.exp (β * (t - u + a)) ≤
      Real.exp (-β * u) * N := by
    intro u hu
    have h2 : ∀ t, Real.exp (β * (t + a)) * Real.exp (β * (t - u + a)) =
        Real.exp (-β * u) * Real.exp (β * (t + a)) ^ 2 := fun t => by
      rw [← Real.exp_add, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [intervalIntegral.integral_congr fun t _ => h2 t, intervalIntegral.integral_const_mul]
    gcongr
    exact intervalIntegral.integral_mono_interval hu.1 hu.2 le_rfl
      (.of_forall fun t => by positivity)
      ((by fun_prop : Continuous fun t => Real.exp (β * (t + a)) ^ 2).intervalIntegrable _ _)
  have hc1 : Continuous fun u => ∫ t in u..L, Real.exp (β * (t + a)) *
      Real.exp (β * (t - u + a)) :=
    continuous_overlap L (f := fun t => Real.exp (β * (t + a))) (by fun_prop)
  have h3 : ∫ u in 0..L, ptFun k u * ∫ t in u..L, Real.exp (β * (t + a)) *
      Real.exp (β * (t - u + a)) ≤ ∫ u in 0..L, ptFun k u * Real.exp (-β * u) * N := by
    refine intervalIntegral.integral_mono_on hL.le ((hK.mul hc1).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u => ptFun k u * Real.exp (-β * u) * N).intervalIntegrable
        _ _) fun u hu => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 u hu) (ptFun_pos k u).le
  have h4 : ∫ u in 0..L, ptFun k u * Real.exp (-β * u) ≤
      ∫ u in Ioi 0, ptFun k u * Real.exp (-β * u) := by
    rw [intervalIntegral.integral_of_le hL.le]
    exact setIntegral_mono_set (integrableOn_decay hk hβ)
      (.of_forall fun u => mul_nonneg (ptFun_pos k u).le (Real.exp_pos _).le)
      (Ioc_subset_Ioi_self).eventuallyLE
  rw [intervalIntegral.integral_mul_const] at h3
  rw [decayRate, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by norm_num)
  gcongr

/-! ### The form of a slowly varying function -/

/-- If `f² ≤ B` and `|f'| ≤ D`, then
`⟨T f, f⟩ ≥ 2 ∫_0^L K(u) (‖f‖² - B u - D² L u² / 2) du`. -/
lemma form_ge (hL : 0 < L) {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {B D : ℝ}
    (hB : ∀ t, f t ^ 2 ≤ B) (hD : ∀ t, |f' t| ≤ D) :
    2 * ∫ u in 0..L, ptFun k u * ((∫ t in 0..L, f t ^ 2) - B * u - D ^ 2 * L * u ^ 2 / 2) ≤
      ∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * f t * f s := by
  have hK := continuous_ptFun k
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  set N := ∫ t in 0..L, f t ^ 2 with hN
  rw [fold_square hL.le hK (ptFun_neg k) hfc]
  have hi : ∀ {g : ℝ → ℝ}, Continuous g → ∀ x y, IntervalIntegrable g volume x y :=
    fun hg x y => hg.intervalIntegrable x y
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hL.le
    (hi (hK.mul (by fun_prop)) _ _) (hi (hK.mul (continuous_overlap L hfc)) _ _) fun u hu =>
      mul_le_mul_of_nonneg_left ?_ (ptFun_pos k u).le) (by norm_num)
  obtain ⟨hu0, huL⟩ := hu
  -- `f` changes by at most `D u` under the shift
  have h1 : ∀ t, |f t - f (t - u)| ≤ D * u := fun t => by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
      (x := t - u) (y := t) (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => hD x)
      (mem_univ _) (mem_univ _)
    rwa [sub_sub_cancel, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu0] at this
  have h2 : ∀ t, f t ^ 2 / 2 + f (t - u) ^ 2 / 2 - D ^ 2 * u ^ 2 / 2 ≤ f t * f (t - u) :=
    fun t => by
      have h3 : (f t - f (t - u)) ^ 2 ≤ (D * u) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 t) 2
      nlinarith
  have hs : ∀ x y, x ≤ y → ∫ t in x..y, f t ^ 2 ≤ B * (y - x) := fun x y hxy => by
    have := intervalIntegral.integral_mono_on hxy (hi (hfc.pow 2) x y)
      (hi (continuous_const (y := B)) x y) fun t _ => hB t
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have h3 : N - B * u ≤ ∫ t in u..L, f t ^ 2 := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hi (hfc.pow 2) 0 u)
      (hi (hfc.pow 2) u L)
    have e2 := hs 0 u hu0
    simp only [Pi.pow_apply] at e1
    rw [hN]; linarith
  have h4 : N - B * u ≤ ∫ t in u..L, f (t - u) ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => f t ^ 2), sub_self]
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hi (hfc.pow 2) 0 (L - u))
      (hi (hfc.pow 2) (L - u) L)
    have e2 := hs (L - u) L (by linarith)
    simp only [Pi.pow_apply] at e1
    rw [hN]; linarith
  have h5 : ∫ t in u..L, (f t ^ 2 / 2 + f (t - u) ^ 2 / 2 - D ^ 2 * u ^ 2 / 2) =
      (∫ t in u..L, f t ^ 2) / 2 + (∫ t in u..L, f (t - u) ^ 2) / 2 -
        (L - u) * (D ^ 2 * u ^ 2 / 2) := by
    rw [intervalIntegral.integral_sub (hi (by fun_prop) _ _) (hi (by fun_prop) _ _),
      intervalIntegral.integral_add (hi (by fun_prop) _ _) (hi (by fun_prop) _ _),
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_const, smul_eq_mul]
  have h6 := intervalIntegral.integral_mono_on huL (hi (by fun_prop) u L)
    (hi (by fun_prop) u L) fun t _ => h2 t
  rw [h5] at h6
  have h7 : 0 ≤ u * (D ^ 2 * u ^ 2 / 2) := by positivity
  nlinarith

/-! ### The first Robin mode -/

/-- `cos(πt/L) + M sin(πt/L)`. -/
noncomputable def robinFun (L M t : ℝ) : ℝ :=
  Real.cos (Real.pi / L * t) + M * Real.sin (Real.pi / L * t)

lemma robinFun_spec (hL : 0 < L) (M : ℝ) :
    (∀ t, HasDerivAt (robinFun L M)
        (Real.pi / L * (M * Real.cos (Real.pi / L * t) - Real.sin (Real.pi / L * t))) t) ∧
      (∀ t, robinFun L M t ^ 2 ≤ 1 + M ^ 2) ∧
      (∀ t, |Real.pi / L * (M * Real.cos (Real.pi / L * t) - Real.sin (Real.pi / L * t))| ≤
        Real.pi / L * √(1 + M ^ 2)) ∧
      ∫ t in 0..L, robinFun L M t ^ 2 = (1 + M ^ 2) * (L / 2) := by
  have hπ := Real.pi_pos
  set ω := Real.pi / L with hω
  have hω0 : 0 < ω := by positivity
  have hωL : ω * L = Real.pi := by rw [hω]; field_simp
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩
  · have e1 : HasDerivAt (fun t => ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    exact (e1.cos.add (e1.sin.const_mul M)).congr_deriv (by ring)
  · have := Real.sin_sq_add_cos_sq (ω * t)
    rw [robinFun, ← hω]
    nlinarith [sq_nonneg (M * Real.cos (ω * t) - Real.sin (ω * t))]
  · rw [abs_mul, abs_of_pos hω0]
    gcongr
    refine Real.abs_le_sqrt ?_
    have := Real.sin_sq_add_cos_sq (ω * t)
    nlinarith [sq_nonneg (Real.cos (ω * t) + M * Real.sin (ω * t))]
  · have h1 : ∀ t ∈ uIcc 0 L, HasDerivAt (fun t => (1 + M ^ 2) / 2 * t +
        (1 - M ^ 2) / 2 * (Real.sin (ω * t) * Real.cos (ω * t) / ω) +
          M * (Real.sin (ω * t) ^ 2 / ω)) (robinFun L M t ^ 2) t := fun t _ => by
      have e1 : HasDerivAt (fun t => ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      refine ((((hasDerivAt_id t).const_mul ((1 + M ^ 2) / 2)).add
        (((e1.sin.mul e1.cos).div_const ω).const_mul ((1 - M ^ 2) / 2))).add
          (((e1.sin.pow 2).div_const ω).const_mul M)).congr_deriv ?_
      have e2 := Real.sin_sq_add_cos_sq (ω * t)
      rw [robinFun, ← hω]
      field_simp
      push_cast
      linear_combination (-(1 + M ^ 2)) * e2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((by unfold robinFun; fun_prop : Continuous fun t : ℝ =>
        robinFun L M t ^ 2).intervalIntegrable _ _), hωL]
    simp only [Real.sin_pi, mul_zero, Real.sin_zero]
    ring

/-- `v_0(t) = e^{(k-1)t/2}`. -/
noncomputable def robinMode₀ (k t : ℝ) : ℝ := Real.exp ((k - 1) * t / 2)

/-- `v_1(t) = cos(π(t-a)/L) + ((k-1)L/(2π)) sin(π(t-a)/L)`. -/
noncomputable def robinMode₁ (k a L t : ℝ) : ℝ :=
  Real.cos (Real.pi * (t - a) / L) +
    (k - 1) * L / (2 * Real.pi) * Real.sin (Real.pi * (t - a) / L)

lemma continuous_robinMode₀ (k : ℝ) : Continuous (robinMode₀ k) := by
  unfold robinMode₀; fun_prop

lemma continuous_robinMode₁ (k a L : ℝ) : Continuous (robinMode₁ k a L) := by
  unfold robinMode₁; fun_prop

lemma robinMode₀_shift (k a t : ℝ) :
    robinMode₀ k (t + a) = Real.exp ((k - 1) / 2 * (t + a)) := by
  rw [robinMode₀]; congr 1; ring

lemma robinMode₁_shift (k a L t : ℝ) :
    robinMode₁ k a L (t + a) = robinFun L ((k - 1) * L / (2 * Real.pi)) t := by
  rw [robinMode₁, robinFun, add_sub_cancel_right, mul_div_right_comm]

/-! ### Long intervals -/

/-- The lower bound for `⟨T v_1, v_1⟩ / ‖v_1‖²`. -/
noncomputable def longBound (k L : ℝ) : ℝ :=
  2 * (∫ u in 0..L, ptFun k u) - 4 * (∫ u in Ioi 0, ptFun k u * u ^ 1) / L -
    2 * Real.pi ^ 2 * (∫ u in Ioi 0, ptFun k u * u ^ 2) / L ^ 2

lemma tendsto_longBound (hk : 0 < k) : Tendsto (longBound k) atTop (𝓝 (symb k 0)) := by
  have h1 := (intervalIntegral_tendsto_integral_Ioi 0 (integrable_ptFun hk).integrableOn
    tendsto_id).const_mul 2
  have h2 : Tendsto (fun L : ℝ => 4 * (∫ u in Ioi 0, ptFun k u * u ^ 1) / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun L : ℝ => 2 * Real.pi ^ 2 * (∫ u in Ioi 0, ptFun k u * u ^ 2) / L ^ 2)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h4 := (h1.sub h2).sub h3
  rw [sub_zero, sub_zero, ← symb_zero_eq hk] at h4
  exact h4

lemma form_robin_ge (hk : 0 < k) (hL : 0 < L) (M : ℝ) :
    longBound k L * ∫ t in 0..L, robinFun L M t ^ 2 ≤
      ∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * robinFun L M t * robinFun L M s := by
  obtain ⟨h1, h2, h3, h4⟩ := robinFun_spec hL M
  refine le_trans ?_ (form_ge (k := k) hL h1 h2 h3)
  have hK := continuous_ptFun k
  set N := ∫ t in 0..L, robinFun L M t ^ 2 with hN
  have hN0 : 0 ≤ N := by rw [h4]; positivity
  have hi : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume 0 L :=
    fun hg => hg.intervalIntegrable 0 L
  have h5 : ∀ u, ptFun k u * (N - (1 + M ^ 2) * u -
      (Real.pi / L * √(1 + M ^ 2)) ^ 2 * L * u ^ 2 / 2) =
      N * (ptFun k u - 2 / L * (ptFun k u * u ^ 1) - Real.pi ^ 2 / L ^ 2 * (ptFun k u * u ^ 2)) :=
    fun u => by
      rw [mul_pow, Real.sq_sqrt (by positivity), h4]
      field_simp
  rw [intervalIntegral.integral_congr fun u _ => h5 u, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h6 : ∀ n : ℕ, ∫ u in 0..L, ptFun k u * u ^ n ≤ ∫ u in Ioi 0, ptFun k u * u ^ n := fun n => by
    rw [intervalIntegral.integral_of_le hL.le]
    refine setIntegral_mono_set (integrableOn_moment hk n) ?_ Ioc_subset_Ioi_self.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    exact mul_nonneg (ptFun_pos k u).le (by positivity)
  have h7 : 2 / L * ∫ u in 0..L, ptFun k u * u ^ 1 ≤
      2 / L * ∫ u in Ioi 0, ptFun k u * u ^ 1 := by gcongr; exact h6 1
  have h8 : Real.pi ^ 2 / L ^ 2 * ∫ u in 0..L, ptFun k u * u ^ 2 ≤
      Real.pi ^ 2 / L ^ 2 * ∫ u in Ioi 0, ptFun k u * u ^ 2 := by gcongr; exact h6 2
  have h9 : longBound k L = 2 * ((∫ u in 0..L, ptFun k u) -
      2 / L * (∫ u in Ioi 0, ptFun k u * u ^ 1) -
        Real.pi ^ 2 / L ^ 2 * ∫ u in Ioi 0, ptFun k u * u ^ 2) := by
    rw [longBound]; ring
  rw [h9, mul_comm N, ← mul_assoc]
  gcongr

lemma robin_normSq_pos (hL : 0 < L) (M : ℝ) : 0 < ∫ t in 0..L, robinFun L M t ^ 2 := by
  rw [(robinFun_spec hL M).2.2.2]; positivity

lemma exp_normSq_pos (hL : 0 < L) (β a : ℝ) : 0 < ∫ t in 0..L, Real.exp (β * (t + a)) ^ 2 :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((by fun_prop : Continuous fun t => Real.exp (β * (t + a)) ^ 2).intervalIntegrable _ _)
    (fun t => by positivity) hL

/-- **Remark 5.4, long intervals.** For `k > 1` the fidelity of `v_0` is at most `m / (m + λ)`, with
a number `m < σ̂(0)` that does not depend on the interval, and the fidelity of `v_1` tends to
`σ̂(0) / (σ̂(0) + λ)` as the length of the interval tends to infinity. -/
theorem robin_long (hk : 1 < k) (hl : 0 < lam) :
    decayRate k ((k - 1) / 2) < symb k 0 ∧
      (∀ (a L : ℝ) (hL : 0 < L), fidFun k a (a + L) lam
        (memLp_lebI (lt_add_of_pos_right a hL) (continuous_robinMode₀ k)) ≤
          decayRate k ((k - 1) / 2) / (decayRate k ((k - 1) / 2) + lam)) ∧
      ∀ e > 0, ∃ L₁ > 0, ∀ (a L : ℝ) (hL : 0 < L), L₁ ≤ L →
        |fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL)
          (continuous_robinMode₁ k a L)) - symb k 0 / (symb k 0 + lam)| < e := by
  have hk0 : 0 < k := by linarith
  have hβ : 0 < (k - 1) / 2 := by linarith
  have hS := symb_pos hk0 0
  refine ⟨decayRate_lt hk0 hβ, fun a L hL => ?_, fun e he => ?_⟩
  · have h1 := fidFun_bounds hk0 hl hL a (continuous_robinMode₀ k) (by
      simp only [robinMode₀_shift]; exact exp_normSq_pos hL _ a)
    simp only [robinMode₀_shift] at h1
    exact h1.2.2.2.2 _ (decayRate_nonneg _ _) (form_exp_le hk0 hL hβ.le a)
  · have h1 := (tendsto_longBound hk0).div_const (symb k 0 + lam)
    obtain ⟨L₁, h2⟩ := eventually_atTop.1 (h1.eventually (lt_mem_nhds (sub_lt_self
      (symb k 0 / (symb k 0 + lam)) he)))
    refine ⟨max L₁ 1, by positivity, fun a L hL hL1 => ?_⟩
    have h3 := h2 L ((le_max_left _ _).trans hL1)
    have hN := robin_normSq_pos hL ((k - 1) * L / (2 * Real.pi))
    have h4 := fidFun_bounds hk0 hl hL a (continuous_robinMode₁ k a L) (by
      simp only [robinMode₁_shift]; exact hN)
    simp only [robinMode₁_shift] at h4
    obtain ⟨-, -, h5, h6, -⟩ := h4
    have h7 := (le_div_iff₀ hN).2 (form_robin_ge hk0 hL ((k - 1) * L / (2 * Real.pi)))
    have h8 := (div_le_div_of_nonneg_right h7 (by positivity : 0 ≤ symb k 0 + lam)).trans h5
    rw [abs_lt]
    constructor <;> linarith

/-! ### Short intervals -/

/-- On `[0, L]` with `L ≤ 1` the form `⟨T f, f⟩` differs from `2^{-k} (∫ f)²` by at most
`(2k + k²) b² L⁴` if `|f| ≤ b`. -/
lemma short_form (hk : 0 ≤ k) (hL : 0 < L) (hL1 : L ≤ 1) {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ}
    (hb : ∀ t ∈ Icc 0 L, |f t| ≤ b) :
    |(∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * f t * f s) -
      2 ^ (-k) * (∫ t in 0..L, f t) ^ 2| ≤ (2 * k + k ^ 2) * b ^ 2 * L ^ 4 := by
  have hK := continuous_ptFun k
  have hc : (0 : ℝ) < 2 ^ (-k) := by positivity
  have hc1 : (2 : ℝ) ^ (-k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  set c : ℝ := 2 ^ (-k)
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0 ⟨le_rfl, hL.le⟩)
  have hi : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume 0 L :=
    fun hg => hg.intervalIntegrable 0 L
  have h1 : ∀ u, |u| ≤ L → |ptFun k u - c| ≤ (2 * k + k ^ 2) * L ^ 2 := fun u hu => by
    have e1 := ptFun_expansion hk (hu.trans hL1)
    have e2 : u ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have e3 : L ^ 2 ≤ 1 := pow_le_one₀ hL.le hL1
    have e4 : (k + k ^ 2) * u ^ 4 ≤ (k + k ^ 2) * L ^ 2 := by
      have : u ^ 4 ≤ L ^ 2 := by nlinarith [sq_nonneg u]
      gcongr
    have e5 : |c * (k / 8 * u ^ 2)| ≤ k * L ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      calc c * (k / 8 * u ^ 2) ≤ 1 * (k * L ^ 2) := by gcongr; linarith
        _ = _ := one_mul _
    have e6 : ptFun k u - c = (ptFun k u - c * (1 - k / 8 * u ^ 2)) - c * (k / 8 * u ^ 2) := by
      ring
    rw [e6]
    refine (abs_sub _ _).trans ?_
    linarith
  have h2 : c * (∫ t in 0..L, f t) ^ 2 = ∫ t in 0..L, ∫ s in 0..L, c * f t * f s := by
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    ring
  have hc2 : ∀ {G : ℝ → ℝ}, Continuous G →
      Continuous fun t => ∫ s in 0..L, G (t - s) * f t * f s := fun hG =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (by fun_prop) continuous_const
  rw [h2, ← intervalIntegral.integral_sub (hi (hc2 hK)) (hi (hc2 (continuous_const (y := c))))]
  have h3 : ∀ t ∈ uIoc 0 L, ‖(∫ s in 0..L, ptFun k (t - s) * f t * f s) -
      ∫ s in 0..L, c * f t * f s‖ ≤ (2 * k + k ^ 2) * L ^ 2 * b ^ 2 * L := fun t ht => by
    rw [← intervalIntegral.integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
    have e1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun s => ptFun k (t - s) * f t * f s - c * f t * f s)
      (C := (2 * k + k ^ 2) * L ^ 2 * b ^ 2) fun s hs => by
        rw [uIoc_of_le hL.le] at ht hs
        have e2 : |t - s| ≤ L := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
        have e3 : ptFun k (t - s) * f t * f s - c * f t * f s =
            (ptFun k (t - s) - c) * f t * f s := by ring
        rw [e3, Real.norm_eq_abs, abs_mul, abs_mul, sq b, ← mul_assoc]
        gcongr
        exacts [h1 _ e2, hb t (Ioc_subset_Icc_self ht), hb s (Ioc_subset_Icc_self hs)]
    rwa [sub_zero, abs_of_pos hL] at e1
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const h3
  rw [sub_zero, abs_of_pos hL, Real.norm_eq_abs] at h4
  exact h4.trans (le_of_eq (by ring))

lemma short_robin₁ (hk : 1 < k) (hL : 0 < L) (hL1 : L ≤ 1) :
    (∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * robinFun L ((k - 1) * L / (2 * Real.pi)) t *
      robinFun L ((k - 1) * L / (2 * Real.pi)) s) /
        ∫ t in 0..L, robinFun L ((k - 1) * L / (2 * Real.pi)) t ^ 2 ≤
      2 * ((2 * k + k ^ 2) * (1 + (k - 1) / 2) ^ 2 + ((k - 1) / 2) ^ 2) * L ^ 2 := by
  have hπ := Real.pi_pos
  have hπ1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hβ0 : 0 < (k - 1) / 2 := by linarith
  have hM : (k - 1) * L / (2 * Real.pi) = (k - 1) / 2 * L / Real.pi := by field_simp
  rw [hM]
  set β := (k - 1) / 2 with hβ
  set M := β * L / Real.pi with hM'
  have hc0 : (0 : ℝ) < 2 ^ (-k) := by positivity
  have hc1 : (2 : ℝ) ^ (-k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hM0 : 0 ≤ M := by positivity
  have hM1 : M ≤ β := by
    rw [hM', div_le_iff₀ hπ]
    nlinarith
  obtain ⟨h1, -, -, h4⟩ := robinFun_spec hL M
  have hf : Continuous (robinFun L M) := continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  have hb : ∀ t ∈ Icc 0 L, |robinFun L M t| ≤ 1 + β := fun t _ => by
    refine (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _) ?_)
    rw [abs_mul, abs_of_nonneg hM0]
    exact (mul_le_of_le_one_right hM0 (Real.abs_sin_le_one _)).trans hM1
  have h5 := (abs_le.1 (short_form (by linarith : 0 ≤ k) hL hL1 hf hb)).2
  have h6 : ∫ t in 0..L, robinFun L M t = 2 * β / Real.pi ^ 2 * L ^ 2 := by
    set ω := Real.pi / L with hω
    have hω0 : 0 < ω := by positivity
    have hωL : ω * L = Real.pi := by rw [hω]; field_simp
    have e1 : ∀ t ∈ uIcc 0 L, HasDerivAt (fun t => (Real.sin (ω * t) - M * Real.cos (ω * t)) / ω)
        (robinFun L M t) t := fun t _ => by
      have e1 : HasDerivAt (fun t => ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      refine ((e1.sin.sub (e1.cos.const_mul M)).div_const ω).congr_deriv ?_
      rw [robinFun, ← hω]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt e1 (hf.intervalIntegrable _ _), hωL]
    simp only [Real.sin_pi, Real.cos_pi, mul_zero, Real.sin_zero, Real.cos_zero]
    rw [hω, hM']
    field_simp
    ring
  have h7 : (∫ t in 0..L, robinFun L M t) ^ 2 ≤ β ^ 2 * L ^ 4 := by
    have e1 : 2 * β / Real.pi ^ 2 ≤ β := by
      rw [div_le_iff₀ (by positivity)]
      have : 2 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith
    rw [h6, mul_pow, ← pow_mul]
    gcongr
  have h8 : 2 ^ (-k) * (∫ t in 0..L, robinFun L M t) ^ 2 ≤ β ^ 2 * L ^ 4 :=
    (mul_le_of_le_one_left (sq_nonneg _) hc1).trans h7
  have h9 : L ^ 4 ≤ L ^ 3 := pow_le_pow_of_le_one hL.le hL1 (by norm_num)
  set A := (2 * k + k ^ 2) * (1 + β) ^ 2 + β ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  rw [h4, div_le_iff₀ (by positivity)]
  calc _ ≤ A * L ^ 4 := by rw [hA]; linarith
    _ ≤ A * L ^ 3 := by gcongr
    _ = 2 * A * L ^ 2 * (1 * (L / 2)) := by ring
    _ ≤ _ := by gcongr; linarith [sq_nonneg M]

lemma short_robin₀ (hk : 0 < k) (hL : 0 < L) (hL1 : L ≤ 1) {β : ℝ} (hβ : 0 < β) (a : ℝ)
    (h : (2 * k + k ^ 2) * Real.exp (2 * β) * L ≤ 2 ^ (-k) / 2) :
    2 ^ (-k) / (2 * Real.exp (2 * β)) * L ≤
      (∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * Real.exp (β * (t + a)) *
        Real.exp (β * (s + a))) / ∫ t in 0..L, Real.exp (β * (t + a)) ^ 2 := by
  have hc0 : (0 : ℝ) < 2 ^ (-k) := by positivity
  set c : ℝ := 2 ^ (-k)
  set C := 2 * k + k ^ 2 with hC
  have hC0 : 0 < C := by positivity
  set q := Real.exp (2 * β) with hq
  have hq0 : 0 < q := Real.exp_pos _
  set p := Real.exp (β * a) with hp
  have hp0 : 0 < p := Real.exp_pos _
  set b := Real.exp (β * (L + a)) with hb
  have hf : Continuous fun t => Real.exp (β * (t + a)) := by fun_prop
  have hb1 : ∀ t ∈ Icc 0 L, |Real.exp (β * (t + a))| ≤ b := fun t ht => by
    rw [abs_of_pos (Real.exp_pos _), hb]
    have := ht.2
    gcongr
  have hb2 : b ^ 2 ≤ p ^ 2 * q := by
    rw [hb, hp, hq, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have h1 := (abs_le.1 (short_form hk.le hL hL1 hf hb1)).1
  have h2 : L * p ≤ ∫ t in 0..L, Real.exp (β * (t + a)) := by
    have := intervalIntegral.integral_mono_on (μ := volume) hL.le
      ((continuous_const (y := p)).intervalIntegrable 0 L) (hf.intervalIntegrable 0 L)
      fun t ht => Real.exp_le_exp.2 (by nlinarith [ht.1] : β * a ≤ β * (t + a))
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
  have h3 : ∫ t in 0..L, Real.exp (β * (t + a)) ^ 2 ≤ L * b ^ 2 := by
    have := intervalIntegral.integral_mono_on (μ := volume) hL.le
      ((hf.pow 2).intervalIntegrable 0 L)
      ((continuous_const (y := b ^ 2)).intervalIntegrable 0 L)
      fun t ht => pow_le_pow_left₀ (Real.exp_pos _).le ((le_abs_self _).trans (hb1 t ht)) 2
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
  rw [le_div_iff₀ (exp_normSq_pos hL β a)]
  have h4 : c * (L * p) ^ 2 ≤ c * (∫ t in 0..L, Real.exp (β * (t + a))) ^ 2 := by gcongr
  have h5 : C * b ^ 2 * L ^ 4 ≤ C * (p ^ 2 * q) * L ^ 3 := by
    have : L ^ 4 ≤ L ^ 3 := pow_le_pow_of_le_one hL.le hL1 (by norm_num)
    gcongr
  have h6 : C * (p ^ 2 * q) * L ^ 3 ≤ c / 2 * (p ^ 2 * L ^ 2) := by
    calc C * (p ^ 2 * q) * L ^ 3 = C * q * L * (p ^ 2 * L ^ 2) := by ring
      _ ≤ _ := by gcongr
  calc c / (2 * q) * L * ∫ t in 0..L, Real.exp (β * (t + a)) ^ 2
      ≤ c / (2 * q) * L * (L * (p ^ 2 * q)) := by gcongr; exact h3.trans (by gcongr)
    _ = c / 2 * (p ^ 2 * L ^ 2) := by field_simp
    _ ≤ _ := by linarith

/-- **Remark 5.4, short intervals.** For `k > 1` and `λ > 0` the fidelity of `v_0` is above the
fidelity of `v_1` if the interval is short enough. -/
theorem robin_short (hk : 1 < k) (hl : 0 < lam) :
    ∃ L₀ > 0, ∀ (a L : ℝ) (hL : 0 < L), L < L₀ →
      fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL)
        (continuous_robinMode₁ k a L)) <
      fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL) (continuous_robinMode₀ k)) := by
  have hk0 : 0 < k := by linarith
  set β := (k - 1) / 2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hS := symb_pos hk0 0
  set c : ℝ := 2 ^ (-k) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  set C := 2 * k + k ^ 2 with hC
  have hC0 : 0 < C := by positivity
  set q := Real.exp (2 * β) with hq
  have hq0 : 0 < q := Real.exp_pos _
  set A := C * (1 + β) ^ 2 + β ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set G := c / (2 * q) / (symb k 0 + lam) with hG
  have hG0 : 0 < G := by positivity
  refine ⟨min 1 (min (c / (2 * C * q)) (G * lam / (2 * A))), by positivity, fun a L hL hL0 => ?_⟩
  have hL1 : L < 1 := hL0.trans_le (min_le_left _ _)
  have hL2 : L < c / (2 * C * q) :=
    hL0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hL3 : L < G * lam / (2 * A) :=
    hL0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have u1 : fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL)
      (continuous_robinMode₁ k a L)) ≤ 2 * A * L ^ 2 / lam := by
    have h1 := (fidFun_bounds hk0 hl hL a (continuous_robinMode₁ k a L) (by
      simp only [robinMode₁_shift]; exact robin_normSq_pos hL _)).1
    simp only [robinMode₁_shift] at h1
    exact h1.trans (div_le_div_of_nonneg_right (short_robin₁ hk hL hL1.le) hl.le)
  have u0 : G * L ≤ fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL)
      (continuous_robinMode₀ k)) := by
    have h1 := (fidFun_bounds hk0 hl hL a (continuous_robinMode₀ k) (by
      simp only [robinMode₀_shift]; exact exp_normSq_pos hL _ a)).2.2.1
    simp only [robinMode₀_shift] at h1
    refine le_trans ?_ h1
    rw [hG, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (short_robin₀ hk0 hL hL1.le hβ0 a ?_) (by positivity)
    have := (lt_div_iff₀ (by positivity)).1 hL2
    linarith
  refine u1.trans_lt (lt_of_lt_of_le ?_ u0)
  rw [lt_div_iff₀ (by positivity)] at hL3
  rw [div_lt_iff₀ hl]
  nlinarith

/-- **Remark 5.4, the crossing.** For every `k > 1` and `λ > 0` the fidelity of the
recency-invariant mode `v_0` is above that of `v_1` on all short intervals and below it on all long
ones. So no statement that the recency-invariant mode is preserved best holds for all lengths. -/
theorem robin_crossing (hk : 1 < k) (hl : 0 < lam) :
    ∃ L₀ > 0, ∃ L₁ > 0, ∀ (a L : ℝ) (hL : 0 < L),
      let F₀ := fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL)
        (continuous_robinMode₀ k))
      let F₁ := fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL)
        (continuous_robinMode₁ k a L))
      (L < L₀ → F₁ < F₀) ∧ (L₁ ≤ L → F₀ < F₁) := by
  obtain ⟨L₀, h0, h1⟩ := robin_short hk hl
  obtain ⟨h2, h3, h4⟩ := robin_long hk hl
  have hm := decayRate_nonneg k ((k - 1) / 2)
  have h5 : decayRate k ((k - 1) / 2) / (decayRate k ((k - 1) / 2) + lam) <
      symb k 0 / (symb k 0 + lam) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨L₁, h6, h7⟩ := h4 _ (sub_pos.2 h5)
  refine ⟨L₀, h0, L₁, h6, fun a L hL => ⟨h1 a L hL, fun h => ?_⟩⟩
  have h8 := (abs_lt.1 (h7 a L hL h)).1
  have h9 := h3 a L hL
  linarith

end ContextShadow
