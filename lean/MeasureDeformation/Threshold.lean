/-
"The Measure Deformation Bridge", Sections 1.2, 3.1, 5, 6.1 and 6.2: facts about the symbol, the
ground state and the equation `L_k u = 0`.

* `symbol`: equation (1), the symbol as a beta integral and as `|Γ(k/2+iξ)|²/Γ(k)`.
* `symbol_continued`, `symbol_holomorphic`, `symbol_ground`, `symbol_ground_value`: the symbol
  continued to `|Im ξ| < k/2`, and its value `h(0) = Γ(1/2) Γ(k-1/2)/Γ(k)` at the parameter
  `ξ_0 = i(k-1)/2` of the ground state, which is `2` for `k = 3/2`.
* `ground_below_threshold`: the ground state and the threshold `V_0 = (k-1)²/4`.
* `impl_not_commute`: `T_PT` does not commute with `L_k` on `[ε, Y]`. `ground_not_eigen`: the
  constant `v_0` is not an eigenfunction of `T_PT` there.
* `harmonic_iff`, `largest_at_oldest`, `no_interior_max`, `largest_at_current`: the solutions
  `u = A + B y^{1-k}` of `L_k u = 0`, and where `|u|` is largest (the text after Hypothesis 6.2).
* `rope_inner`: `e^{iωz}` is an inner function on the upper half-plane.
-/
import EichlerKernel.Symbol
import EichlerKernel.Interval
import RecencyOperator.Eigen
import RecencyOperator.Isolation
import RecencyOperator.Truncation

namespace MeasureDeformation

open MeasureTheory Filter Topology Complex
open EichlerKernel (ptFun ptKer symb)

/-! ### The symbol -/

/-- The symbol for complex `ξ`: `Γ(k/2 - iξ) Γ(k/2 + iξ) / Γ(k)`. -/
noncomputable def symbC (k : ℝ) (ξ : ℂ) : ℂ :=
  Gamma (k / 2 - ξ * I) * Gamma (k / 2 + ξ * I) / Gamma k

lemma symbC_neg (k : ℝ) (ξ : ℂ) : symbC k (-ξ) = symbC k ξ := by
  rw [symbC, symbC, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm (Gamma _)]

/-- For real `ξ` this is `σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)`. -/
lemma symbC_ofReal (k ξ : ℝ) : symbC k ξ = (symb k ξ : ℂ) := by
  have h : (k / 2 - ξ * I : ℂ) = (starRingEnd ℂ) (k / 2 + ξ * I) := by
    simp [sub_eq_add_neg, map_ofNat]
  rw [symbC, h, Gamma_conj, mul_comm, mul_conj, normSq_eq_norm_sq, symb, Gamma_ofReal]
  push_cast; rfl

/-- **Equation (1)**: convolution by `(2cosh(u/2))^{-k}` has the symbol `|Γ(k/2+iξ)|²/Γ(k)`, which
is the beta integral `B(k/2-iξ, k/2+iξ)`. -/
theorem symbol {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    ∫ u : ℝ, (ptFun k u : ℂ) * exp (-(ξ * u) * I) =
        (‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k : ℝ) ∧
      ∫ u : ℝ, (ptFun k u : ℂ) * exp (-(ξ * u) * I) =
        betaIntegral (k / 2 - ξ * I) (k / 2 + ξ * I) :=
  ⟨EichlerKernel.integral_ptFun_exp hk ξ, EichlerKernel.integral_ptFun_exp_eq_beta k ξ⟩

/-- The substitution `x = e^t/(1+e^t)` for complex `ξ`. -/
lemma sigmoid_cpow (k : ℝ) (ξ : ℂ) (t : ℝ) :
    (Real.sigmoid t : ℂ) ^ (k / 2 - ξ * I : ℂ) * (1 - Real.sigmoid t : ℂ) ^ (k / 2 + ξ * I : ℂ) =
      (ptFun k t : ℂ) * exp (-(ξ * t) * I) := by
  have h1 : (1 - Real.sigmoid t : ℂ) = (Real.sigmoid (-t) : ℂ) := by
    rw [Real.sigmoid_neg]; push_cast; ring
  have hc := EichlerKernel.two_cosh_pos (t / 2)
  rw [h1, cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.sigmoid_pos t).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.sigmoid_pos (-t)).ne'),
    ← ofReal_log (Real.sigmoid_pos t).le, ← ofReal_log (Real.sigmoid_pos (-t)).le,
    EichlerKernel.log_sigmoid, EichlerKernel.log_sigmoid, neg_div, Real.cosh_neg, ptFun,
    Real.rpow_def_of_pos hc, ofReal_exp, ← exp_add, ← exp_add]
  congr 1
  push_cast
  ring

/-- **The symbol in the strip `|Im ξ| < k/2`**: the integral of equation (1) is
`Γ(k/2-iξ) Γ(k/2+iξ)/Γ(k)` there. -/
theorem symbol_continued {k : ℝ} {ξ : ℂ} (hξ : |ξ.im| < k / 2) :
    ∫ u : ℝ, (ptFun k u : ℂ) * exp (-(ξ * u) * I) = symbC k ξ := by
  have hb : ∫ t : ℝ, (ptFun k t : ℂ) * exp (-(ξ * t) * I) =
      betaIntegral (k / 2 - ξ * I) (k / 2 + ξ * I) := by
    have h := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt) Real.sigmoid_injective.injOn
      (fun x : ℝ => (x : ℂ) ^ (k / 2 - ξ * I - 1 : ℂ) * (1 - x : ℂ) ^ (k / 2 + ξ * I - 1 : ℂ))
    rw [Set.image_univ, Real.range_sigmoid, setIntegral_univ] at h
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have h0 := Real.sigmoid_pos t
    have h1 : 0 < 1 - Real.sigmoid t := sub_pos.2 (Real.sigmoid_lt_one t)
    have h2 : (1 - Real.sigmoid t : ℂ) ≠ 0 := by
      have := ofReal_ne_zero.2 h1.ne'; push_cast at this; exact this
    simp only
    rw [abs_of_pos (mul_pos h0 h1), cpow_sub _ _ (ofReal_ne_zero.2 h0.ne'), cpow_sub _ _ h2,
      cpow_one, cpow_one, ← sigmoid_cpow, real_smul]
    have := ofReal_ne_zero.2 h0.ne'
    push_cast
    field_simp
  obtain ⟨h1, h2⟩ := abs_lt.1 hξ
  have hk : 0 < k := by linarith
  have h := Gamma_mul_Gamma_eq_betaIntegral (s := k / 2 - ξ * I) (t := k / 2 + ξ * I)
    (by simp; linarith) (by simp; linarith)
  have hG : Gamma (k : ℂ) ≠ 0 := by
    rw [Gamma_ofReal]; exact ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hk).ne'
  rw [show (k / 2 - ξ * I + (k / 2 + ξ * I) : ℂ) = (k : ℂ) by ring, ← hb] at h
  rw [symbC, eq_div_iff hG, h, mul_comm]

/-- The function `symbC k` is holomorphic in the strip `|Im ξ| < k/2`, so it is the analytic
continuation of the symbol from the real line. -/
theorem symbol_holomorphic (k : ℝ) :
    DifferentiableOn ℂ (symbC k) {ξ | |ξ.im| < k / 2} := fun ξ hξ => by
  obtain ⟨h1, h2⟩ := abs_lt.1 (show |ξ.im| < k / 2 from hξ)
  have h : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ Gamma s := fun s hs =>
    differentiableAt_Gamma s fun m h => by
      rw [h] at hs; simp at hs
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  unfold symbC
  refine DifferentiableAt.differentiableWithinAt (.div_const (.mul ?_ ?_) _)
  · exact (h _ (by simp; linarith)).comp ξ (by fun_prop)
  · exact (h _ (by simp; linarith)).comp ξ (by fun_prop)

/-- **The value at the ground state** (Section 5): at `ξ_0 = i(k-1)/2` the continued symbol is
`h(0) = Γ(1/2) Γ(k-1/2)/Γ(k)`. -/
theorem symbol_ground (k : ℝ) :
    symbC k (I * (k - 1) / 2) =
      (Real.Gamma (1 / 2) * Real.Gamma (k - 1 / 2) / Real.Gamma k : ℝ) := by
  have h1 : (k / 2 - I * (k - 1) / 2 * I : ℂ) = ((k - 1 / 2 : ℝ) : ℂ) := by
    push_cast; linear_combination (-(k - 1) / 2 : ℂ) * I_mul_I
  have h2 : (k / 2 + I * (k - 1) / 2 * I : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast; linear_combination ((k - 1) / 2 : ℂ) * I_mul_I
  rw [symbC, h1, h2, Gamma_ofReal, Gamma_ofReal, Gamma_ofReal]
  push_cast
  ring

/-- `h(0) = 2` for `k = 3/2`. -/
theorem symbol_ground_value :
    Real.Gamma (1 / 2) * Real.Gamma (3 / 2 - 1 / 2) / Real.Gamma (3 / 2) = 2 := by
  have h : Real.Gamma (3 / 2) = 1 / 2 * Real.Gamma (1 / 2) := by
    rw [← Real.Gamma_add_one (by norm_num)]; norm_num
  have h0 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, Real.Gamma_one, h]
  field_simp

/-- **`T_PT = h(L_k)` on the ground state** (Section 5). On the whole line `U` takes the constant
`v_0 = 1` to `e^{(k-1)t/2}`, and convolution by the kernel multiplies this function by
`h(0) = Γ(1/2) Γ(k-1/2)/Γ(k)`, for `k > 1/2`. -/
theorem conv_ground {k : ℝ} (hk : 1 / 2 < k) (t : ℝ) :
    ∫ s : ℝ, ptKer k t s * Real.exp ((k - 1) * s / 2) =
      Real.Gamma (1 / 2) * Real.Gamma (k - 1 / 2) / Real.Gamma k * Real.exp ((k - 1) * t / 2) := by
  have h1 := symbol_continued (k := k) (ξ := I * (k - 1) / 2) (by
    have : (I * (k - 1) / 2 : ℂ).im = (k - 1) / 2 := by simp
    rw [this, abs_lt]; constructor <;> linarith)
  rw [symbol_ground] at h1
  have h2 : ∀ u : ℝ, (ptFun k u : ℂ) * exp (-(I * (k - 1) / 2 * u) * I) =
      ((ptFun k u * Real.exp ((k - 1) * u / 2) : ℝ) : ℂ) := fun u => by
    push_cast
    congr 2
    linear_combination (-(k - 1) / 2 * u : ℂ) * I_mul_I
  simp_rw [h2] at h1
  have h4 := (integral_ofReal (𝕜 := ℂ)
    (f := fun u : ℝ => ptFun k u * Real.exp ((k - 1) * u / 2)) (μ := volume)).symm.trans h1
  have h5 : ∫ u : ℝ, ptFun k u * Real.exp ((k - 1) * u / 2) =
      Real.Gamma (1 / 2) * Real.Gamma (k - 1 / 2) / Real.Gamma k := ofReal_injective h4
  have h3 : ∀ s : ℝ, ptKer k t s * Real.exp ((k - 1) * s / 2) =
      (ptFun k (s - t) * Real.exp ((k - 1) * (s - t) / 2)) * Real.exp ((k - 1) * t / 2) := by
    intro s
    rw [EichlerKernel.ptKer_eq_ptFun, ← EichlerKernel.ptFun_neg, neg_sub, mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [h3]
  rw [integral_mul_const,
    integral_sub_right_eq_self (fun u => ptFun k u * Real.exp ((k - 1) * u / 2)) t, h5]

/-! ### The threshold -/

/-- **The ground state is below the threshold** (Section 5). In `λ = V_0 + ξ²` with
`V_0 = (k-1)²/4` the eigenvalue `λ_0 = 0` of `v_0` has the parameter `ξ_0 = i(k-1)/2`. The Casimir
eigenvalue `1/4 + ξ_0²` is `(k/2)(1-k/2)`, and the eigenvalue `s(1-s)` for `s = 1/2 + iξ` is
`1/4 + ξ²`. At `k = 3/2` the first is `3/16 < 1/4`. And `V_0 = 1/4 - (k/2)(1-k/2)`, which is `1/4`
for `k = 2`. The other eigenvalues of `L_k` on `[ε, Y]` have real parameters. -/
theorem ground_below_threshold (k L : ℝ) :
    ((k - 1) ^ 2 / 4 + (I * (k - 1) / 2) ^ 2 : ℂ) = RecencyOperator.lam k L 0 ∧
    (k ≠ 1 → RecencyOperator.lam k L 0 < (k - 1) ^ 2 / 4) ∧
    (1 / 4 + (I * (k - 1) / 2) ^ 2 : ℂ) = k / 2 * (1 - k / 2) ∧
    (∀ ξ : ℂ, (1 / 2 + I * ξ) * (1 - (1 / 2 + I * ξ)) = 1 / 4 + ξ ^ 2) ∧
    ((3 / 2 : ℝ) / 2 * (1 - 3 / 2 / 2) = 3 / 16 ∧ (3 / 16 : ℝ) < 1 / 4) ∧
    (k - 1) ^ 2 / 4 = 1 / 4 - k / 2 * (1 - k / 2) ∧ ((2 : ℝ) - 1) ^ 2 / 4 = 1 / 4 ∧
    ∀ n : ℕ, n ≠ 0 → RecencyOperator.lam k L n = (k - 1) ^ 2 / 4 + (n * Real.pi / L) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := RecencyOperator.spectral_parameter k L
  refine ⟨h2.symm, h3, ?_, fun ξ => ?_, by norm_num, by ring, h4, h1⟩
  · rw [div_pow, mul_pow, I_sq]; ring
  · linear_combination (-ξ ^ 2) * I_sq

/-! ### `T_PT` does not commute with `L_k` on an interval -/

/-- On a bounded interval no exponential function is an eigenfunction of the convolution
operator. -/
theorem exp_not_eigen {k : ℝ} (hk : 0 < k) {a b : ℝ} (hab : a < b) (c : ℝ) :
    ¬ ∃ r : ℝ, ∀ t ∈ Set.Icc a b, ∫ s in a..b, ptKer k t s * Real.exp (c * s) =
      r * Real.exp (c * t) := by
  rintro ⟨r, hr⟩
  set G : ℝ → ℝ := fun u => ptFun k u * Real.exp (-(c * u)) with hG
  have hGc : Continuous G := (EichlerKernel.continuous_ptFun k).mul (by fun_prop)
  set P : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, G u with hP
  have hPd : ∀ x, HasDerivAt P (G x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable _ _)
      (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt
  have h1 : ∀ t ∈ Set.Icc a b, P (t - a) - P (t - b) = r := fun t ht => by
    have h2 := hr t ht
    have h3 : ∀ s, ptKer k t s * Real.exp (c * s) = G (t - s) * Real.exp (c * t) := fun s => by
      rw [hG, EichlerKernel.ptKer_eq_ptFun, mul_assoc, ← Real.exp_add]; congr 2; ring
    simp_rw [h3] at h2
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_left G t] at h2
    rw [hP, intervalIntegral.integral_interval_sub_left (hGc.intervalIntegrable _ _)
      (hGc.intervalIntegrable _ _)]
    exact mul_right_cancel₀ (Real.exp_pos _).ne' h2
  have h2 : ∀ t ∈ Set.Icc a b, G (t - a) = G (t - b) := by
    have h3 : Set.EqOn (fun t => G (t - a)) (fun t => G (t - b)) (Set.Ioo a b) := fun t ht => by
      have h4 : HasDerivAt (fun t => P (t - a) - P (t - b)) (G (t - a) - G (t - b)) t :=
        ((hPd (t - a)).comp_sub_const t a).sub ((hPd (t - b)).comp_sub_const t b)
      have h5 : HasDerivAt (fun t => P (t - a) - P (t - b)) 0 t :=
        (hasDerivAt_const t r).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
          exact h1 s ⟨hs.1.le, hs.2.le⟩)
      exact sub_eq_zero.1 (h4.unique h5)
    have h4 := h3.closure (by fun_prop) (by fun_prop)
    rw [closure_Ioo hab.ne] at h4
    exact h4
  have h3 := h2 a ⟨le_rfl, hab.le⟩
  have h4 := h2 b ⟨hab.le, le_rfl⟩
  rw [sub_self] at h3 h4
  have h5 : G (a - b) * G (b - a) = ptFun k (b - a) ^ 2 := by
    rw [hG]
    simp only
    rw [← EichlerKernel.ptFun_neg k (a - b), neg_sub, mul_mul_mul_comm, ← Real.exp_add,
      show -(c * (a - b)) + -(c * (b - a)) = 0 by ring, Real.exp_zero, mul_one, sq]
  rw [← h3, h4] at h5
  have h6 : ptFun k (b - a) < ptFun k 0 := by
    rw [ptFun, ptFun]
    refine Real.rpow_lt_rpow_of_neg (EichlerKernel.two_cosh_pos _) ?_ (neg_neg_of_pos hk)
    rw [zero_div, Real.cosh_zero]
    have := Real.one_lt_cosh.2 (show (b - a) / 2 ≠ 0 by linarith [sub_pos.2 hab])
    linarith
  have h7 := EichlerKernel.ptFun_pos k (b - a)
  have h8 : G 0 = ptFun k 0 := by simp [hG]
  rw [h8] at h5
  nlinarith

/-- `T_PT` in the variable `y = e^t`, on `L²([ε,Y], y^{k-2}dy)`: the operator `U⁻¹ T_PT U`, with the
kernel `(yy')^{1/2} (y+y')^{-k}`. -/
noncomputable def implY (k ε Y : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ y' in ε..Y, (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) * f y' * y' ^ (k - 2)

/-- `implY` is `U⁻¹ T_PT U` for `(Uf)(t) = e^{(k-1)t/2} f(e^t)`. -/
theorem implY_eq {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) (f : ℝ → ℝ) (t : ℝ) :
    Real.exp ((k - 1) * t / 2) * implY k ε Y f (Real.exp t) =
      ∫ s in Real.log ε..Real.log Y,
        ptKer k t s * (Real.exp ((k - 1) * s / 2) * f (Real.exp s)) := by
  have hY0 := hε.trans hY
  have hl : Real.log ε ≤ Real.log Y := Real.log_le_log hε hY.le
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioc (Real.log ε) (Real.log Y))
    measurableSet_Ioc (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun y' => (Real.exp t * y') ^ (1 / 2 : ℝ) * (Real.exp t + y') ^ (-k) * f y' * y' ^ (k - 2))
  have hi : Real.exp '' Set.Ioc (Real.log ε) (Real.log Y) = Set.Ioc ε Y := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(Real.log_lt_iff_lt_exp hε).1 hs.1, (Real.le_log_iff_exp_le hY0).1 hs.2⟩
    · intro hy
      have h0 := hε.trans hy.1
      exact ⟨Real.log y, ⟨Real.log_lt_log hε hy.1, Real.log_le_log h0 hy.2⟩, Real.exp_log h0⟩
  rw [hi] at h
  rw [implY, intervalIntegral.integral_of_le hY.le, h, intervalIntegral.integral_of_le hl,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have hc := EichlerKernel.two_cosh_pos ((t - s) / 2)
  have h1 : Real.exp t + Real.exp s = Real.exp ((t + s) / 2) * (2 * Real.cosh ((t - s) / 2)) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos s)]
  rw [h1, Real.mul_rpow (Real.exp_pos _).le hc.le, ← Real.exp_add, ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_mul, ptKer]
  have h2 : Real.exp ((k - 1) * t / 2) * (Real.exp s * (Real.exp ((t + s) * (1 / 2)) *
      Real.exp ((t + s) / 2 * -k) * Real.exp (s * (k - 2)))) = Real.exp ((k - 1) * s / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [← h2]; ring

lemma continuousOn_implY_one {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    ContinuousOn (implY k ε Y fun _ => 1) (Set.Icc ε Y) := by
  have h1 : Continuous fun t => ∫ s in Real.log ε..Real.log Y,
      ptKer k t s * (Real.exp ((k - 1) * s / 2) * 1) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
      simp only [EichlerKernel.ptKer_eq_ptFun]
      exact ((EichlerKernel.continuous_ptFun k).comp (by fun_prop)).mul (by fun_prop)) _ _
  have h2 : ∀ y ∈ Set.Icc ε Y, implY k ε Y (fun _ => 1) y =
      Real.exp (-((k - 1) * Real.log y / 2)) * ∫ s in Real.log ε..Real.log Y,
        ptKer k (Real.log y) s * (Real.exp ((k - 1) * s / 2) * 1) := fun y hy => by
    rw [← implY_eq hε hY (fun _ => 1) (Real.log y), ← mul_assoc, ← Real.exp_add,
      Real.exp_log (hε.trans_le hy.1)]
    simp
  have h3 : ContinuousOn Real.log (Set.Icc ε Y) := fun y hy =>
    (Real.continuousAt_log (hε.trans_le hy.1).ne').continuousWithinAt
  refine ContinuousOn.congr ?_ h2
  exact ((Real.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ => -((k - 1) * t / 2))).mul
    h1).comp_continuousOn h3

/-- `T_PT v_0` is not constant on `[ε, Y]`, for every `k > 0`, not even almost everywhere. -/
lemma implY_one_not_const {k ε Y : ℝ} (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (c : ℝ) :
    ¬ implY k ε Y (fun _ => 1) =ᵐ[volume.restrict (Set.Ioc ε Y)] fun _ => c := by
  intro h
  have h1 : Set.EqOn (implY k ε Y fun _ => 1) (fun _ => c) (Set.Icc ε Y) := by
    refine Measure.eqOn_Icc_of_ae_eq volume hY.ne ?_ (continuousOn_implY_one hε hY)
      continuousOn_const
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  refine exp_not_eigen hk (Real.log_lt_log hε hY) ((k - 1) / 2) ⟨c, fun t ht => ?_⟩
  have h3 := implY_eq (k := k) hε hY (fun _ => 1) t
  rw [h1 ⟨(Real.log_le_iff_le_exp hε).1 ht.1, (Real.le_log_iff_exp_le (hε.trans hY)).1 ht.2⟩] at h3
  simp only [mul_one] at h3
  have h4 : ∀ s : ℝ, (k - 1) / 2 * s = (k - 1) * s / 2 := fun s => by ring
  simp_rw [h4]
  rw [← h3, mul_comm]

/-- **`T_PT` does not commute with `L_k` on `[ε, Y]`** (Section 3.1), for every `k > 0`. Here
`IsIter k ε Y 1 u w` says that `u` is in the domain of `L_k`, with the conditions
`u'(ε) = u'(Y) = 0`, and `L_k u = w`; functions that agree almost everywhere are not distinguished.
So the negated statement is: `T_PT` maps the domain of `L_k` into itself, and
`L_k T_PT u = T_PT L_k u` for all `u` in it. The proof takes the constant function `v_0 = 1`:
`L_k v_0 = 0`, but `T_PT v_0` is not in the kernel of `L_k`, because it is not constant. -/
theorem impl_not_commute {k ε Y : ℝ} (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ¬ ∀ u w, RecencyOperator.IsIter k ε Y 1 u w →
      RecencyOperator.IsIter k ε Y 1 (implY k ε Y u) (implY k ε Y w) := by
  intro h
  have h0 : implY k ε Y (fun _ => 0) = fun _ => 0 := by funext y; simp [implY]
  have h1 := h _ _ (RecencyOperator.truncation_zero (k := k) hε hY).1
  rw [h0] at h1
  rcases h1 with _ | ⟨huv, hd, h2⟩
  rcases h2 with ⟨-, h2⟩
  obtain ⟨a, ha⟩ := RecencyOperator.recency_eigenspace hε hY hd (n := 0) (by
    filter_upwards [h2] with y hy
    rw [hy, RecencyOperator.lam_zero, zero_mul])
  refine implY_one_not_const hk hε hY a (huv.trans ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [ha y ⟨hy.1.le, hy.2⟩, RecencyOperator.ymode_zero (hε.trans hy.1) hε, mul_one]

/-- **The recency-invariant mode is a different vector** (Section 5): `U v_0 = e^{(k-1)t/2}` is not
an eigenfunction of `T_PT` on a bounded interval. -/
theorem ground_not_eigen {k : ℝ} (hk : 0 < k) {a b : ℝ} (hab : a < b)
    {u : Lp ℝ 2 (EichlerKernel.lebI a b)}
    (hu : u =ᵐ[EichlerKernel.lebI a b] fun t => Real.exp ((k - 1) * t / 2)) (r : ℝ) :
    EichlerKernel.Top k 0 a b u ≠ r • u := by
  intro h
  have hc : Continuous fun t => ∫ s in a..b, ptKer k t s * Real.exp ((k - 1) / 2 * s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
      simp only [EichlerKernel.ptKer_eq_ptFun]
      exact ((EichlerKernel.continuous_ptFun k).comp (by fun_prop)).mul (by fun_prop)) _ _
  refine exp_not_eigen hk hab ((k - 1) / 2) ⟨r, ?_⟩
  have h1 : (fun t => ∫ s in a..b, ptKer k t s * Real.exp ((k - 1) / 2 * s))
      =ᵐ[volume.restrict (Set.Ioc a b)] fun t => r * Real.exp ((k - 1) / 2 * t) := by
    have h2 := EichlerKernel.Top_ae (k := k) (α := 0) u
    rw [h] at h2
    filter_upwards [h2, Lp.coeFn_smul r u, hu] with t h3 h4 h5
    rw [h4, Pi.smul_apply, h5, smul_eq_mul] at h3
    rw [show (k - 1) / 2 * t = (k - 1) * t / 2 by ring, h3, intervalIntegral.integral_of_le hab.le]
    refine integral_congr_ae ?_
    filter_upwards [hu] with s h6
    rw [h6, EichlerKernel.aKer_zero]; congr 2; ring
  refine Measure.eqOn_Icc_of_ae_eq volume hab.ne ?_ hc.continuousOn (by fun_prop)
  rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

/-! ### The equation `L_k u = 0` -/

section harmonic

variable {k ε Y A B : ℝ}

/-- **The solutions of `L_k u = 0`** (after Hypothesis 6.2). Let `u` be differentiable on `[ε, Y]`
with derivative `u'`. Then `(y^k u')' = 0` on `[ε, Y]` exactly when `u = A + B y^{1-k}` there with
constants `A`, `B` (`k ≠ 1`). -/
theorem harmonic_iff (hk : k ≠ 1) (hε : 0 < ε) (hY : ε < Y) {u u' : ℝ → ℝ}
    (hu : ∀ y ∈ Set.Icc ε Y, HasDerivWithinAt u (u' y) (Set.Icc ε Y) y) :
    (∀ y ∈ Set.Icc ε Y, HasDerivWithinAt (fun z => z ^ k * u' z) 0 (Set.Icc ε Y) y) ↔
      ∃ A B, ∀ y ∈ Set.Icc ε Y, u y = A + B * y ^ (1 - k) := by
  have hk1 : 1 - k ≠ 0 := sub_ne_zero.2 hk.symm
  have hd : ∀ y ∈ Set.Icc ε Y, ∀ c,
      HasDerivAt (fun z => c * z ^ (1 - k)) (c * (1 - k) * y ^ (-k)) y := fun y hy c => by
    have := (Real.hasDerivAt_rpow_const (p := 1 - k) (.inl (hε.trans_le hy.1).ne')).const_mul c
    rw [show 1 - k - 1 = -k by ring] at this
    exact this.congr_deriv (by ring)
  have hun : UniqueDiffOn ℝ (Set.Icc ε Y) := uniqueDiffOn_Icc hY
  constructor
  · intro h
    have h1 : ∀ y ∈ Set.Icc ε Y, y ^ k * u' y = ε ^ k * u' ε := fun y hy =>
      constant_of_has_deriv_right_zero (fun x hx => (h x hx).continuousWithinAt)
        (fun x hx => ((h x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hx))) y hy
    set D := ε ^ k * u' ε with hD
    refine ⟨u ε - D / (1 - k) * ε ^ (1 - k), D / (1 - k), fun y hy => ?_⟩
    have h2 := constant_of_has_deriv_right_zero (a := ε) (b := Y)
      (f := fun z => u z - D / (1 - k) * z ^ (1 - k))
      (fun x hx => ((hu x hx).sub (hd x hx _).hasDerivWithinAt).continuousWithinAt)
      (fun x hx => by
        have hx' : x ∈ Set.Icc ε Y := ⟨hx.1, hx.2.le⟩
        have hx0 := hε.trans_le hx.1
        have h3 := ((hu x hx').sub (hd x hx' (D / (1 - k))).hasDerivWithinAt).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hx)
        refine h3.congr_deriv ?_
        rw [← h1 x hx', div_mul_cancel₀ _ hk1, mul_right_comm, ← Real.rpow_add hx0]
        simp) y hy
    linarith
  · rintro ⟨A, B, h⟩ y hy
    have h1 : ∀ z ∈ Set.Icc ε Y, u' z = B * (1 - k) * z ^ (-k) := fun z hz => by
      have h2 : HasDerivWithinAt u (B * (1 - k) * z ^ (-k)) (Set.Icc ε Y) z :=
        (((hd z hz B).const_add A).hasDerivWithinAt).congr h (h z hz)
      exact (hun z hz).eq_deriv _ (hu z hz) h2
    refine (hasDerivWithinAt_const y _ (B * (1 - k))).congr (fun z hz => ?_) ?_
    · rw [h1 z hz, mul_left_comm, ← Real.rpow_add (hε.trans_le hz.1)]; simp
    · rw [h1 y hy, mul_left_comm, ← Real.rpow_add (hε.trans_le hy.1)]; simp

/-- `y^{1-k}` is strictly decreasing for `k > 1`. -/
lemma rpow_one_sub_lt (hk : 1 < k) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    y ^ (1 - k) < x ^ (1 - k) := Real.rpow_lt_rpow_of_neg hx hxy (by linarith)

/-- **`|u|` is largest at position 0** (after Hypothesis 6.2): if `B ≠ 0` and `AB ≥ 0`, then
`|A + B y^{1-k}|` is strictly largest at the oldest end `y = ε`. -/
theorem largest_at_oldest (hk : 1 < k) (hε : 0 < ε) (hB : B ≠ 0) (hAB : 0 ≤ A * B) {y : ℝ}
    (hy : y ∈ Set.Ioc ε Y) : |A + B * y ^ (1 - k)| < |A + B * ε ^ (1 - k)| := by
  have h1 := rpow_one_sub_lt hk hε hy.1
  have h2 := Real.rpow_pos_of_pos (hε.trans hy.1) (1 - k)
  rw [← sq_lt_sq]
  have h3 : 0 < B ^ 2 := by positivity
  nlinarith [mul_nonneg hAB (sub_pos.2 h1).le, mul_pos h3 (mul_pos (sub_pos.2 h1)
    (add_pos h2 (h2.trans h1)))]

/-- **No interior maximum** (Hypothesis 6.2 for solutions of `L_k u = 0`): if `B ≠ 0`, then `|u|` is
strictly smaller at every interior point than at one of the two ends. -/
theorem no_interior_max (hk : 1 < k) (hε : 0 < ε) (hB : B ≠ 0) {y : ℝ} (hy : y ∈ Set.Ioo ε Y) :
    |A + B * y ^ (1 - k)| < max |A + B * ε ^ (1 - k)| |A + B * Y ^ (1 - k)| := by
  have h1 := rpow_one_sub_lt hk hε hy.1
  have h2 := rpow_one_sub_lt hk (hε.trans hy.1) hy.2
  rcases lt_or_gt_of_ne hB with h | h
  · have h3 := mul_lt_mul_of_neg_left h1 h
    have h4 := mul_lt_mul_of_neg_left h2 h
    refine abs_lt.2 ⟨?_, ?_⟩
    · have := neg_abs_le (A + B * ε ^ (1 - k))
      have := le_max_left |A + B * ε ^ (1 - k)| |A + B * Y ^ (1 - k)|
      linarith
    · have := le_abs_self (A + B * Y ^ (1 - k))
      have := le_max_right |A + B * ε ^ (1 - k)| |A + B * Y ^ (1 - k)|
      linarith
  · have h3 := mul_lt_mul_of_pos_left h1 h
    have h4 := mul_lt_mul_of_pos_left h2 h
    refine abs_lt.2 ⟨?_, ?_⟩
    · have := neg_abs_le (A + B * Y ^ (1 - k))
      have := le_max_right |A + B * ε ^ (1 - k)| |A + B * Y ^ (1 - k)|
      linarith
    · have := le_abs_self (A + B * ε ^ (1 - k))
      have := le_max_left |A + B * ε ^ (1 - k)| |A + B * Y ^ (1 - k)|
      linarith

/-- **`|u|` can be largest at the current token only when `A` and `B` have opposite signs.** -/
theorem largest_at_current (hk : 1 < k) (hε : 0 < ε) (hY : ε < Y) (hB : B ≠ 0)
    (h : ∀ y ∈ Set.Icc ε Y, |A + B * y ^ (1 - k)| ≤ |A + B * Y ^ (1 - k)|) : A * B < 0 := by
  by_contra h1
  exact absurd (h ε ⟨le_rfl, hY.le⟩)
    (not_le.2 (largest_at_oldest hk hε hB (not_lt.1 h1) ⟨hY, le_rfl⟩))

/-- This case occurs: `u = -ε^{1-k} + y^{1-k}` vanishes at `ε`, and `|u|` is largest at `Y`. -/
theorem largest_at_current_occurs (hk : 1 < k) (hε : 0 < ε) {y : ℝ}
    (hy : y ∈ Set.Ico ε Y) :
    |-ε ^ (1 - k) + 1 * y ^ (1 - k)| < |-ε ^ (1 - k) + 1 * Y ^ (1 - k)| := by
  have h0 := hε.trans_le hy.1
  have h1 := rpow_one_sub_lt hk h0 hy.2
  have h2 : y ^ (1 - k) ≤ ε ^ (1 - k) :=
    Real.rpow_le_rpow_of_nonpos hε hy.1 (by linarith)
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  linarith

end harmonic

/-! ### The RoPE phase -/

/-- **A RoPE frequency is an inner function on the upper half-plane** (Section 6.1): `e^{iωz}` with
`ω > 0` is holomorphic, has modulus `1` on the real line and modulus less than `1` above it. For the
frequencies `ω = base^{-2ℓ/d}` the condition `ω > 0` holds. -/
theorem rope_inner {ω : ℝ} (hω : 0 < ω) :
    Differentiable ℂ (fun z : ℂ => exp (I * ω * z)) ∧
      (∀ x : ℝ, ‖exp (I * ω * x)‖ = 1) ∧ ∀ z : ℂ, 0 < z.im → ‖exp (I * ω * z)‖ < 1 := by
  refine ⟨by fun_prop, fun x => ?_, fun z hz => ?_⟩
  · rw [norm_exp]; simp
  · rw [norm_exp, Real.exp_lt_one_iff]
    have : (I * ω * z).re = -(ω * z.im) := by simp
    rw [this]; exact neg_neg_of_pos (mul_pos hω hz)

/-- The frequency `base^{-2ℓ/d}` is positive. -/
theorem rope_freq_pos {base : ℝ} (hb : 0 < base) (l d : ℝ) : 0 < base ^ (-(2 * l) / d) :=
  Real.rpow_pos_of_pos hb _

end MeasureDeformation
