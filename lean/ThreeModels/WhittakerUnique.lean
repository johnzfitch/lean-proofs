/-
"Three Models, One Forcing", the proof of Theorem 4.2: the functions `e^{2πinx} w(y)` that are
eigenfunctions of the weight-`k` Laplacian and have moderate growth at the cusp are the multiples of
one function, `e^{2πinx} W_{sgn(n)k/2,s-1/2}(4π|n|y)`.

`Δ_k(e^{2πinx}w(y)) = s(1-s)e^{2πinx}w(y)` is equation (i) of the proof, and with `t = 4π|n|y` it is
Whittaker's equation (ii). The uniqueness is proved with the Wronskian `D = w'W - wW'`, which is
constant. If `|w(t)| ≤ Ct^N`, then `g = e^{-t}t^{2κ} w/W` tends to `0`, and its derivative tends to
`D`. So `D = 0`, and the two solutions are proportional.
-/
import ThreeModels.Poisson
import ThreeModels.Whittaker
import Mathlib.Analysis.ODE.ExistUnique

namespace ThreeModels

open Complex Set Filter Topology Asymptotics

/-! ### Uniqueness for `w'' = q w` -/

/-- Two solutions of `w'' = q w` on `(0,∞)` with the same value and derivative at one point are
equal. -/
lemma linear_ode_unique {q : ℝ → ℂ} (hq : ContinuousOn q (Ioi 0)) {w w' v v' : ℝ → ℂ}
    (w1 : ∀ t, 0 < t → HasDerivAt w (w' t) t) (w2 : ∀ t, 0 < t → HasDerivAt w' (q t * w t) t)
    (v1 : ∀ t, 0 < t → HasDerivAt v (v' t) t) (v2 : ∀ t, 0 < t → HasDerivAt v' (q t * v t) t)
    {r : ℝ} (hr : 0 < r) (h1 : w r = v r) (h2 : w' r = v' r) {t : ℝ} (ht : 0 < t) :
    w t = v t := by
  set a := min t r / 2 with ha
  set b := max t r + 1 with hb
  have h0 : 0 < min t r := lt_min ht hr
  have a0 : 0 < a := by positivity
  have hab : ∀ x, min t r ≤ x → x ≤ max t r → x ∈ Ioo a b := fun x h3 h4 =>
    ⟨by linarith, by linarith⟩
  have pos : ∀ x ∈ Ioo a b, 0 < x := fun x hx => a0.trans hx.1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hq.mono fun x hx => a0.trans_le hx.1)
  have hv : ∀ x ∈ Ioo a b, LipschitzOnWith (Real.toNNReal (max 1 M))
      (fun p : ℂ × ℂ => (p.2, q x * p.1)) univ := by
    intro x hx
    refine LipschitzOnWith.of_dist_le_mul fun p _ p' _ => ?_
    rw [Real.coe_toNNReal _ (le_max_of_le_left zero_le_one), Prod.dist_eq, Prod.dist_eq]
    have h3 : 0 ≤ max (dist p.1 p'.1) (dist p.2 p'.2) := le_max_of_le_left dist_nonneg
    refine max_le ?_ ?_
    · calc dist p.2 p'.2 ≤ 1 * max (dist p.1 p'.1) (dist p.2 p'.2) := by
            rw [one_mul]; exact le_max_right _ _
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · simp only [dist_eq_norm, ← mul_sub, norm_mul]
      simp only [dist_eq_norm] at h3
      exact mul_le_mul ((hM x (Ioo_subset_Icc_self hx)).trans (le_max_right _ _))
        (le_max_left _ _) (norm_nonneg _) (le_max_of_le_left zero_le_one)
  have key := ODE_solution_unique_of_mem_Ioo (f := fun x => (w x, w' x))
    (g := fun x => (v x, v' x)) hv (hab r (min_le_right _ _) (le_max_right _ _))
    (fun x hx => ⟨(w1 x (pos x hx)).prodMk (w2 x (pos x hx)), mem_univ _⟩)
    (fun x hx => ⟨(v1 x (pos x hx)).prodMk (v2 x (pos x hx)), mem_univ _⟩)
    (by simp only [h1, h2])
  exact congrArg Prod.fst (key (hab t (min_le_left _ _) (le_max_left _ _)))

/-- If `g → 0` and `g' → L` at infinity, then `L = 0`. -/
lemma limit_deriv_zero {g g' : ℝ → ℂ} {L : ℂ} (h1 : ∀ᶠ t in atTop, HasDerivAt g (g' t) t)
    (h2 : Tendsto g atTop (𝓝 0)) (h3 : Tendsto g' atTop (𝓝 L)) : L = 0 := by
  have key : Tendsto (fun t => g (t + 1) - g t - L) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (h1.and (Metric.tendsto_nhds.1 h3 (ε / 2) (half_pos hε)))
    filter_upwards [eventually_ge_atTop T] with t ht
    have h4 : ∀ x ∈ Icc t (t + 1), HasDerivWithinAt (fun x : ℝ => g x - x * L) (g' x - 1 * L)
        (Icc t (t + 1)) x := fun x hx =>
      ((hT x (ht.trans hx.1)).1.sub
        ((hasDerivAt_id' x).ofReal_comp.mul_const L)).hasDerivWithinAt
    have h5 := norm_image_sub_le_of_norm_deriv_le_segment' (C := ε / 2) h4 (fun x hx => by
      have := (hT x (ht.trans hx.1)).2.le
      rwa [dist_eq_norm, ← one_mul L] at this) (t + 1) (right_mem_Icc.2 (by linarith))
    rw [dist_zero_right]
    have e : g (t + 1) - g t - L = g (t + 1) - ((t + 1 : ℝ) : ℂ) * L - (g t - t * L) := by
      push_cast; ring
    rw [e]
    linarith
  have h4 : Tendsto (fun t => g (t + 1) - g t - L) atTop (𝓝 (0 - 0 - L)) :=
    ((h2.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub h2).sub_const L
  have := tendsto_nhds_unique key h4
  simpa using this.symm

/-! ### Whittaker's equation -/

/-- **The proof of Theorem 4.2, uniqueness**: a solution of Whittaker's equation (ii) on `(0,∞)`
with `w(t) = O(t^N)` at infinity, for some `N`, is a multiple of `W_{κ,μ}`. -/
theorem whittaker_unique {κ μ : ℂ} {w w' : ℝ → ℂ} (h1 : ∀ t, 0 < t → HasDerivAt w (w' t) t)
    (h2 : ∀ t, 0 < t → HasDerivAt w'
      (-((-1 / 4 + κ / t + (1 / 4 - μ ^ 2) / t ^ 2) * w t)) t)
    {N : ℝ} (hN : w =O[atTop] fun t : ℝ => t ^ N) :
    ∃ c : ℂ, ∀ t, 0 < t → w t = c * whittaker κ μ t := by
  set W := whittaker κ μ with hW
  set W' := whittaker' κ μ with hW'
  have w1 : ∀ t, 0 < t → HasDerivAt W (W' t) t := fun t ht => hasDerivAt_whittaker κ μ ht
  have w2 := fun t (ht : 0 < t) => hasDerivAt_whittaker' κ μ ht
  rw [← hW, ← hW'] at w2
  -- the Wronskian
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => w' t * W t - w t * W' t) 0 t := by
    intro t ht
    refine (((h2 t ht).fun_mul (w1 t ht)).fun_sub ((h1 t ht).fun_mul (w2 t ht))).congr_deriv ?_
    ring
  obtain ⟨D, hD⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    fun y hy => (hd y hy).deriv
  -- the asymptotics of `W`
  set E : ℝ → ℂ := fun t => exp (t / 2) * (t : ℂ) ^ (-κ) * W t with hE
  have tE : Tendsto E atTop (𝓝 1) := tendsto_whittaker κ μ
  have nE : ∀ᶠ t in atTop, 0 < t ∧ W t ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0, tE.eventually_ne one_ne_zero] with t ht h
    exact ⟨ht, fun h0 => h (by simp only [hE, h0, mul_zero])⟩
  set P : ℝ → ℂ := fun t => exp (-t / 2) * (t : ℂ) ^ κ with hP
  have PE : ∀ t : ℝ, 0 < t → P t * E t = W t := fun t ht => by
    have h3 : exp (-t / 2 : ℂ) * exp (t / 2) = 1 := by
      rw [← exp_add, neg_div, neg_add_cancel, exp_zero]
    have h4 : (t : ℂ) ^ κ * (t : ℂ) ^ (-κ) = 1 := by
      rw [← cpow_add _ _ (ofReal_ne_zero.2 ht.ne'), add_neg_cancel, cpow_zero]
    simp only [hP, hE]
    linear_combination (exp (-t / 2 : ℂ) * exp (t / 2) * W t) * h4 + W t * h3
  have tP : Tendsto (fun t => P t * w t) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hN.bound
    have h3 : Tendsto (fun t : ℝ => C * (t ^ (κ.re + N) * Real.exp (-(1 / 2) * t))) atTop
        (𝓝 (C * 0)) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by norm_num)).const_mul C
    rw [mul_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hC, eventually_gt_atTop 0] with t h4 ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at h4
    have h5 : ‖P t‖ = Real.exp (-(1 / 2) * t) * t ^ κ.re := by
      rw [hP, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp]
      congr 2
      rw [show (-t / 2 : ℂ) = ((-t / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]; ring
    rw [norm_mul, h5, Real.rpow_add ht]
    calc _ ≤ Real.exp (-(1 / 2) * t) * t ^ κ.re * (C * t ^ N) := by gcongr
      _ = _ := by ring
  -- the function `g`
  have dg : ∀ᶠ t in atTop, HasDerivAt (fun t => P t ^ 2 * (w t / W t))
      ((-1 + 2 * κ / t) * (P t ^ 2 * (w t / W t)) + D / E t ^ 2) t := by
    filter_upwards [nE] with t ⟨ht, h0⟩
    have h3 := ((hasDerivAt_weight κ ht).fun_pow 2).fun_mul ((h1 t ht).fun_div (w1 t ht) h0)
    refine h3.congr_deriv ?_
    have h4 := hD t ht
    have h5 := PE t ht
    have h6 : E t ≠ 0 := fun h => h0 (by rw [← h5, h, mul_zero])
    have h7 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    change _ * (P t * _) * _ + P t ^ 2 * _ = _
    rw [h4, ← h5]
    have h8 : P t ≠ 0 := fun h => h0 (by rw [← h5, h, zero_mul])
    simp only [Nat.cast_ofNat]
    change 2 * P t ^ (2 - 1) * _ * _ + _ = _
    field_simp
    ring
  have ge : (fun t => P t ^ 2 * (w t / W t)) =ᶠ[atTop] fun t => P t * w t * (E t)⁻¹ := by
    filter_upwards [nE] with t ⟨ht, h0⟩
    have h5 := PE t ht
    have h8 : P t ≠ 0 := fun h => h0 (by rw [← h5, h, zero_mul])
    have h6 : E t ≠ 0 := fun h => h0 (by rw [← h5, h, mul_zero])
    rw [← h5]; field_simp
  have tg : Tendsto (fun t => P t ^ 2 * (w t / W t)) atTop (𝓝 0) := by
    refine Tendsto.congr' ge.symm ?_
    simpa using tP.mul (tE.inv₀ one_ne_zero)
  have tk : Tendsto (fun t : ℝ => (-1 + 2 * κ / t : ℂ)) atTop (𝓝 (-1 + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h3 : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto _).comp tendsto_inv_atTop_zero
    have h4 := h3.const_mul (2 * κ)
    rw [ofReal_zero, mul_zero] at h4
    refine h4.congr fun t => ?_
    rw [ofReal_inv, div_eq_mul_inv]
  have hD0 : D = 0 := by
    refine limit_deriv_zero dg tg ?_
    have h3 := (tk.mul tg).add (tendsto_const_nhds (x := D) |>.div (tE.pow 2) (by norm_num))
    simpa using h3
  -- the two solutions agree
  obtain ⟨r, hr, h0⟩ := nE.exists
  refine ⟨w r / W r, fun t ht => ?_⟩
  have h3 := hD r hr
  rw [hD0] at h3
  refine linear_ode_unique (q := fun t => -(-1 / 4 + κ / t + (1 / 4 - μ ^ 2) / t ^ 2))
    (v := fun t => w r / W r * W t) (v' := fun t => w r / W r * W' t) ?_ h1
    (fun t ht => (h2 t ht).congr_deriv (by ring)) (fun t ht => (w1 t ht).const_mul _)
    (fun t ht => ((w2 t ht).const_mul _).congr_deriv (by ring)) hr ?_ ?_ ht
  · have h4 : ContinuousOn (fun t : ℝ => (t : ℂ)) (Ioi 0) := continuous_ofReal.continuousOn
    have h5 : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ≠ 0 := fun t ht => ofReal_ne_zero.2 (ne_of_gt ht)
    exact ((continuousOn_const.add (continuousOn_const.div h4 h5)).add
      (continuousOn_const.div (h4.pow 2) fun t ht => pow_ne_zero 2 (h5 t ht))).neg
  · field_simp
  · field_simp
    linear_combination h3

/-! ### The modes `e^{2πinx} w(y)` -/

/-- The function `e^{2πinx} w(y)` on the upper half-plane. -/
noncomputable def nMode (n : ℝ) (w : ℝ → ℂ) (z : ℂ) : ℂ := exp (2 * Real.pi * n * z.re * I) * w z.im

lemma dx_nMode (n : ℝ) (w : ℝ → ℂ) :
    dx (nMode n w) = fun z => 2 * Real.pi * n * I * nMode n w z := by
  funext z
  have h1 : HasDerivAt (fun t : ℝ => exp (2 * Real.pi * n * z.re * I + 2 * Real.pi * n * I * t))
      (exp (2 * Real.pi * n * z.re * I + 2 * Real.pi * n * I * (0 : ℝ)) *
        (2 * Real.pi * n * I * (1 : ℝ))) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul _).const_add _).cexp
  have h2 : (fun t : ℝ => nMode n w (z + t)) = fun t : ℝ =>
      exp (2 * Real.pi * n * z.re * I + 2 * Real.pi * n * I * t) * w z.im := by
    funext t
    simp only [nMode, add_re, ofReal_re, add_im, ofReal_im, add_zero]
    congr 2; push_cast; ring
  rw [dx, h2, (h1.mul_const (w z.im)).deriv, nMode]
  simp only [ofReal_zero, mul_zero, add_zero, ofReal_one, mul_one]
  ring

lemma dy_nMode (n : ℝ) {w w' : ℝ → ℂ} (h : ∀ y, 0 < y → HasDerivAt w (w' y) y) {z : ℂ}
    (hz : 0 < z.im) : dy (nMode n w) z = nMode n w' z := by
  have h1 : (fun t : ℝ => nMode n w (z + t * I)) = fun t : ℝ =>
      exp (2 * Real.pi * n * z.re * I) * w (z.im + t) := by
    funext t; simp [nMode]
  have h2 : HasDerivAt (fun t : ℝ => w (z.im + t)) (w' z.im) 0 :=
    HasDerivAt.comp_const_add z.im 0 (by simpa using h z.im hz)
  rw [dy, h1, (h2.const_mul _).deriv, nMode]

/-- **Equation (i) in the proof of Theorem 4.2**: on `e^{2πinx} w(y)` the weight-`k` Laplacian is
`-y² w'' + 4π²n²y² w - 2πkny w`. -/
theorem laplacian_nMode (k n : ℝ) {w w' w'' : ℝ → ℂ} (h1 : ∀ y, 0 < y → HasDerivAt w (w' y) y)
    (h2 : ∀ y, 0 < y → HasDerivAt w' (w'' y) y) {z : ℂ} (hz : 0 < z.im) :
    laplacian k (nMode n w) z = nMode n (fun y => -(y : ℂ) ^ 2 * w'' y +
      4 * Real.pi ^ 2 * n ^ 2 * y ^ 2 * w y - 2 * Real.pi * k * n * y * w y) z := by
  have e1 : dx (dx (nMode n w)) z = (2 * Real.pi * n * I) ^ 2 * nMode n w z := by
    have h3 : dx (nMode n w) = nMode n fun y => 2 * Real.pi * n * I * w y := by
      rw [dx_nMode]; funext z; simp only [nMode]; ring
    rw [h3, dx_nMode]; simp only [nMode]; ring
  have e2 : dy (dy (nMode n w)) z = nMode n w'' z := by
    rw [dy_congr (fun w hw => dy_nMode n h1 hw) hz, dy_nMode n h2 hz]
  rw [laplacian, e1, e2, dx_nMode]
  simp only [nMode]
  linear_combination (exp (2 * Real.pi * n * z.re * I) * w z.im *
    (2 * Real.pi * k * n * z.im - 4 * Real.pi ^ 2 * n ^ 2 * z.im ^ 2)) * I_sq

/-- `W_{κ,μ}` has moderate growth at infinity; it tends to `0`. -/
theorem whittaker_tendsto_zero (κ μ : ℂ) : Tendsto (whittaker κ μ) atTop (𝓝 0) := by
  have h1 := tendsto_whittaker κ μ
  have h2 : Tendsto (fun t : ℝ => exp (-t / 2) * (t : ℂ) ^ κ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero κ.re (1 / 2) (by norm_num)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp,
      show (-t / 2 : ℂ) = ((-(1 / 2) * t : ℝ) : ℂ) by push_cast; ring, ofReal_re, mul_comm]
  have h3 := h2.mul h1
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h4 : exp (-t / 2 : ℂ) * exp (t / 2) = 1 := by
    rw [← exp_add, neg_div, neg_add_cancel, exp_zero]
  have h5 : (t : ℂ) ^ κ * (t : ℂ) ^ (-κ) = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.2 ht.ne'), add_neg_cancel, cpow_zero]
  linear_combination (exp (-t / 2 : ℂ) * exp (t / 2) * whittaker κ μ t) * h5 +
    whittaker κ μ t * h4

/-- **The proof of Theorem 4.2, the space of modes is one-dimensional**: let `n ≠ 0` and let `w` be
twice differentiable on `(0,∞)` with `w(y) = O(y^N)` at infinity, for some `N`. Then `e^{2πinx}w(y)`
is an eigenfunction of `Δ_k` with the eigenvalue `s(1-s)` exactly when `w` is a multiple of
`W_{sgn(n)k/2,s-1/2}(4π|n|y)`. -/
theorem nMode_iff (k : ℝ) (s : ℂ) {n : ℝ} (hn : n ≠ 0) {w w' w'' : ℝ → ℂ}
    (h1 : ∀ y, 0 < y → HasDerivAt w (w' y) y) (h2 : ∀ y, 0 < y → HasDerivAt w' (w'' y) y)
    {N : ℝ} (hN : w =O[atTop] fun y : ℝ => y ^ N) :
    (∀ z : ℂ, 0 < z.im → laplacian k (nMode n w) z = s * (1 - s) * nMode n w z) ↔
      ∃ c : ℂ, ∀ y : ℝ, 0 < y → w y = c * whittaker (kap k n) (s - 1 / 2) (4 * Real.pi * |n| * y)
    := by
  set a : ℝ := 4 * Real.pi * |n| with ha
  have a0 : 0 < a := by have := abs_pos.2 hn; positivity
  have ac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 a0.ne'
  have hk : 2 * Real.pi * k * n = kap k n * a := by
    rcases hn.lt_or_gt with h | h
    · rw [kap_neg k h, ha, abs_of_neg h]; push_cast; ring
    · rw [kap_pos k h, ha, abs_of_pos h]; push_cast; ring
  have hn2 : 4 * (Real.pi : ℂ) ^ 2 * n ^ 2 = (a : ℂ) ^ 2 / 4 := by
    have h3 : a ^ 2 = 16 * Real.pi ^ 2 * n ^ 2 := by rw [ha, mul_pow, sq_abs]; ring
    have h4 : (a : ℂ) ^ 2 = 16 * Real.pi ^ 2 * n ^ 2 := by exact_mod_cast h3
    rw [h4]; ring
  -- the eigenvalue equation is equation (i)
  have e1 : (∀ z : ℂ, 0 < z.im → laplacian k (nMode n w) z = s * (1 - s) * nMode n w z) ↔
      ∀ y : ℝ, 0 < y → -(y : ℂ) ^ 2 * w'' y + a ^ 2 / 4 * y ^ 2 * w y - kap k n * a * y * w y =
        s * (1 - s) * w y := by
    constructor
    · intro h y hy
      have h3 := h (y * I) (by simpa)
      rw [laplacian_nMode k n h1 h2 (by simpa), nMode, nMode] at h3
      simp only [re_ofReal_mul, I_re, mul_zero, im_ofReal_mul, I_im, mul_one, ofReal_zero, zero_mul,
        exp_zero, one_mul] at h3
      rw [← hn2, ← hk]
      exact h3
    · intro h z hz
      have h3 := h z.im hz
      rw [← hn2, ← hk] at h3
      rw [laplacian_nMode k n h1 h2 hz]
      simp only [nMode]
      linear_combination exp (2 * Real.pi * n * z.re * I) * h3
  rw [e1]
  constructor
  · intro h
    have pos : ∀ t : ℝ, 0 < t → 0 < t / a := fun t ht => div_pos ht a0
    have hdiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t / a) (1 / a) t := fun t =>
      (hasDerivAt_id' t).div_const a
    have d1 : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => w (t / a)) ((1 / a : ℝ) • w' (t / a)) t :=
      fun t ht => (h1 _ (pos t ht)).scomp t (hdiv t)
    have d2 : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => (1 / a : ℝ) • w' (t / a))
        ((1 / a : ℝ) • ((1 / a : ℝ) • w'' (t / a))) t :=
      fun t ht => ((h2 _ (pos t ht)).scomp t (hdiv t)).const_smul (1 / a : ℝ)
    have d3 : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => (1 / a : ℝ) • w' (t / a))
        (-((-1 / 4 + kap k n / t + (1 / 4 - (s - 1 / 2) ^ 2) / t ^ 2) * w (t / a))) t := by
      intro t ht
      refine (d2 t ht).congr_deriv ?_
      have h3 := h _ (pos t ht)
      have tc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
      simp only [real_smul]
      push_cast at h3 ⊢
      field_simp at h3 ⊢
      linear_combination -4 * h3
    have hN' : (fun t => w (t / a)) =O[atTop] fun t : ℝ => t ^ N := by
      refine (hN.comp_tendsto (tendsto_id.atTop_div_const a0)).trans
        (IsBigO.of_bound ((1 / a) ^ N) ?_)
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [Function.comp_apply, id]
      rw [div_eq_mul_one_div, Real.mul_rpow ht.le (by positivity),
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_comm]
    obtain ⟨c, hc⟩ := whittaker_unique d1 d3 hN'
    refine ⟨c, fun y hy => ?_⟩
    have h3 := hc (a * y) (mul_pos a0 hy)
    rwa [mul_div_cancel_left₀ _ a0.ne'] at h3
  · rintro ⟨c, h⟩ y hy
    have hy' : 0 < a * y := mul_pos a0 hy
    have hm : ∀ y : ℝ, HasDerivAt (fun y : ℝ => a * y) a y := fun y => by
      simpa using (hasDerivAt_id' y).const_mul a
    have g1 : ∀ y : ℝ, 0 < y → w' y = c * (a * whittaker' (kap k n) (s - 1 / 2) (a * y)) := by
      intro y hy
      refine (h1 y hy).unique ?_
      have h3 := ((hasDerivAt_whittaker (kap k n) (s - 1 / 2) (mul_pos a0 hy)).scomp y
        (hm y)).const_mul c
      refine (h3.congr_of_eventuallyEq ?_).congr_deriv (by rw [real_smul])
      filter_upwards [lt_mem_nhds hy] with t ht using h t ht
    have g2 := (h2 y hy).unique <| ((((hasDerivAt_whittaker' (kap k n) (s - 1 / 2) hy').scomp y
      (hm y)).const_mul (a : ℂ)).const_mul c).congr_of_eventuallyEq (by
        filter_upwards [lt_mem_nhds hy] with t ht using g1 t ht)
    have yc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    rw [g2, h y hy, real_smul]
    push_cast
    field_simp
    ring

end ThreeModels
