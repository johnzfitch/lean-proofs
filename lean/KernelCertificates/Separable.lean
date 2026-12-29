/-
The separable form of the Eichler kernel, used for the numerical tables of the shadow series
("Every Context Casts a Shadow", Table 1; "The Measure Deformation Bridge", Appendix A).

In the variable `tanh(t/2)` one has `cosh((t-s)/2) = cosh(t/2) cosh(s/2) (1 - tanh(t/2) tanh(s/2))`,
and the binomial series gives
  `e^{-αt/2} (2 cosh((t-s)/2))^{-k} e^{-αs/2} = 2^{-k} ∑_l c_l f_l(t) f_l(s)`,
  `f_l(t) = e^{-αt/2} cosh(t/2)^{-k} tanh(t/2)^l`, `c_l = k(k+1)⋯(k+l-1)/l!`.
All coefficients are positive. So the quadratic form of the operator is a sum of squares, and its
trace is the sum of the `2^{-k} c_l ‖f_l‖²`.
-/
import EichlerKernel.Kernel
import Mathlib.Analysis.Analytic.Binomial

namespace KernelCertificates

open MeasureTheory Filter Topology Function Finset EichlerKernel
open scoped InnerProductSpace

/-! ### The binomial series -/

/-- The coefficients `c_l = k(k+1)⋯(k+l-1)/l!` of `(1-x)^{-k}`. -/
noncomputable def cf (k : ℝ) : ℕ → ℝ
  | 0 => 1
  | l + 1 => cf k l * (k + l) / (l + 1)

lemma cf_pos {k : ℝ} (hk : 0 < k) : ∀ l, 0 < cf k l
  | 0 => one_pos
  | l + 1 => by have := cf_pos hk l; rw [cf]; positivity

lemma cf_eq_choose (k : ℝ) : ∀ l : ℕ, cf k l = Ring.choose (k + l - 1) l
  | 0 => by simp [cf]
  | l + 1 => by
    have h := cf_eq_choose k l
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose (k + l - 1) l
    have h2 := Ring.descPochhammer_eq_factorial_smul_choose (k + (l + 1 : ℕ) - 1) (l + 1)
    have e : k + (l + 1 : ℕ) - 1 = k + l := by push_cast; ring
    have h3 : (descPochhammer ℤ (l + 1)).smeval (k + l) =
        (k + l) * (descPochhammer ℤ l).smeval (k + l - 1) := by
      rw [descPochhammer_succ_left]
      simp only [Polynomial.smeval_mul, Polynomial.smeval_X, pow_one, Polynomial.smeval_comp]
      simp [Polynomial.smeval_sub]
    rw [e, h3, h1, nsmul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul] at h2
    have h4 : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
    have h5 : (0 : ℝ) < (l + 1 : ℕ) := by positivity
    rw [cf, h, e, div_eq_iff (by positivity)]
    refine mul_left_cancel₀ h4.ne' ?_
    push_cast at h2 ⊢
    linear_combination h2

/-- `(1-x)^{-k} = ∑ c_l x^l` for `|x| < 1`. -/
theorem hasSum_binomial (k : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun l => cf k l * x ^ l) ((1 - x) ^ (-k)) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero k).hasSum (y := x) (by
    simp only [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_one_iff]
    exact hx)
  rw [zero_add, one_div, ← Real.rpow_neg (by linarith [(abs_lt.1 hx).2])] at h
  refine h.congr_fun ?_
  intro l
  rw [FormalMultilinearSeries.ofScalars_apply_eq, cf_eq_choose, smul_eq_mul]

/-! ### The kernel -/

/-- The functions `f_l(t) = e^{-αt/2} cosh(t/2)^{-k} tanh(t/2)^l`. -/
noncomputable def feat (k α : ℝ) (l : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-α * t / 2) * Real.cosh (t / 2) ^ (-k) * Real.tanh (t / 2) ^ l

lemma continuous_tanh_half : Continuous fun t : ℝ => Real.tanh (t / 2) := by
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  exact Continuous.div (by fun_prop) (by fun_prop) fun t => (Real.cosh_pos _).ne'

lemma continuous_cosh_half_rpow (k : ℝ) : Continuous fun t : ℝ => Real.cosh (t / 2) ^ (-k) :=
  (by fun_prop : Continuous fun t : ℝ => Real.cosh (t / 2)).rpow_const
    fun _ => Or.inl (Real.cosh_pos _).ne'

lemma continuous_feat (k α : ℝ) (l : ℕ) : Continuous (feat k α l) := by
  have h1 := continuous_tanh_half
  have h2 := continuous_cosh_half_rpow k
  unfold feat
  fun_prop

lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  abs_lt.2 ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩

lemma feat_mul_feat (k α : ℝ) (l m : ℕ) (t : ℝ) :
    feat k α l t * feat k α m t =
      Real.exp (-α * t) * Real.cosh (t / 2) ^ (-(2 * k)) * Real.tanh (t / 2) ^ (l + m) := by
  have e : Real.exp (-α * t) = Real.exp (-α * t / 2) * Real.exp (-α * t / 2) := by
    rw [← Real.exp_add, add_halves]
  rw [feat, feat, e, show -(2 * k) = -k + -k by ring, Real.rpow_add (Real.cosh_pos _), pow_add]
  ring

/-- `cosh((t-s)/2) = cosh(t/2) cosh(s/2) (1 - tanh(t/2) tanh(s/2))`. -/
lemma cosh_sub_half (t s : ℝ) : Real.cosh ((t - s) / 2) =
    Real.cosh (t / 2) * Real.cosh (s / 2) * (1 - Real.tanh (t / 2) * Real.tanh (s / 2)) := by
  have h1 := (Real.cosh_pos (t / 2)).ne'
  have h2 := (Real.cosh_pos (s / 2)).ne'
  rw [sub_div, Real.cosh_sub, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- **The separable form of the kernel**: `K_α(t,s) = 2^{-k} ∑_l c_l f_l(t) f_l(s)`. -/
theorem hasSum_aKer (k α t s : ℝ) :
    HasSum (fun l => cf k l * (feat k α l t * feat k α l s)) (2 ^ k * aKer k α t s) := by
  have hx : |Real.tanh (t / 2) * Real.tanh (s / 2)| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one _).le).trans_lt
      (abs_tanh_lt_one _)
  have h := (hasSum_binomial k hx).mul_left (Real.exp (-α * t / 2) * Real.cosh (t / 2) ^ (-k) *
    (Real.exp (-α * s / 2) * Real.cosh (s / 2) ^ (-k)))
  have h1 : (0 : ℝ) ≤ 1 - Real.tanh (t / 2) * Real.tanh (s / 2) := by linarith [(abs_lt.1 hx).2]
  convert h using 1
  · funext l
    rw [feat, feat, mul_pow]; ring
  · rw [aKer, ptKer, cosh_sub_half, Real.mul_rpow two_pos.le (by positivity),
      Real.mul_rpow (by positivity) h1, Real.mul_rpow (Real.cosh_pos _).le (Real.cosh_pos _).le,
      Real.rpow_neg two_pos.le]
    have : (2 : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos two_pos k).ne'
    field_simp

/-! ### The quadratic form and the trace -/

section

variable {μ : Measure ℝ} {a b : ℝ} {K : ℝ → ℝ → ℝ} {κ : ℝ} {c : ℕ → ℝ} {f : ℕ → ℝ → ℝ}

/-- If `κ K(t,s) = ∑ c_l f_l(t) f_l(s)` with `c_l ≥ 0`, the trace `∫ κ K(t,t) dμ` is the sum of
the `c_l ‖f_l‖²`. -/
theorem hasSum_trace (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hc : ∀ l, 0 ≤ c l) (hf : ∀ l, Continuous (f l))
    (h : ∀ t s, HasSum (fun l => c l * (f l t * f l s)) (κ * K t s)) :
    HasSum (fun l => c l * ‖(hμ.memLp (hf l)).toLp (f l)‖ ^ 2) (∫ t, κ * K t t ∂μ) := by
  have hKd : Continuous fun t => κ * K t t :=
    continuous_const.mul (hK.comp (continuous_id.prodMk continuous_id))
  have hint : ∀ l, Integrable (fun t => c l * (f l t * f l t)) μ := fun l =>
    hμ.integrable (by have := hf l; fun_prop)
  have h0 : ∀ l t, 0 ≤ c l * (f l t * f l t) := fun l t =>
    mul_nonneg (hc l) (mul_self_nonneg _)
  have e : ∀ l, c l * ‖(hμ.memLp (hf l)).toLp (f l)‖ ^ 2 = ∫ t, c l * (f l t * f l t) ∂μ := by
    intro l
    rw [norm_sq_toLp, integral_const_mul]
    simp only [sq]
  have hs : Summable fun l => ∫ t, ‖c l * (f l t * f l t)‖ ∂μ := by
    simp only [Real.norm_of_nonneg (h0 _ _)]
    refine summable_of_sum_le (c := ∫ t, κ * K t t ∂μ) (fun l => integral_nonneg (h0 l))
      fun u => ?_
    rw [← integral_finsetSum _ fun l _ => hint l]
    exact integral_mono (integrable_finsetSum _ fun l _ => hint l) (hμ.integrable hKd)
      fun t => sum_le_hasSum _ (fun l _ => h0 l t) (h t t)
  have := hasSum_integral_of_summable_integral_norm hint hs
  simp only [(h _ _).tsum_eq] at this
  simpa only [e] using this

/-- If `κ K(t,s) = ∑ c_l f_l(t) f_l(s)` with `c_l ≥ 0`, the quadratic form of `κ K` is the sum of
squares `∑ c_l ⟨f_l, u⟩²`. -/
theorem hasSum_form [SFinite μ] (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hc : ∀ l, 0 ≤ c l) (hf : ∀ l, Continuous (f l))
    (h : ∀ t s, HasSum (fun l => c l * (f l t * f l s)) (κ * K t s)) (u : Lp ℝ 2 μ) :
    HasSum (fun l => c l * ⟪(hμ.memLp (hf l)).toLp (f l), u⟫_ℝ ^ 2) (κ * ⟪intOp μ K u, u⟫_ℝ) := by
  have hu := Lp.memLp u
  have hfu : ∀ l, Integrable (fun t => f l t * u t) μ := fun l =>
    integrable_mul_of_sq (hμ.memLp (hf l)) hu
  have e1 : ∀ l, ⟪(hμ.memLp (hf l)).toLp (f l), u⟫_ℝ = ∫ t, f l t * u t ∂μ := by
    intro l
    rw [inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(hμ.memLp (hf l)).coeFn_toLp] with t ht
    rw [ht]
  have hint : ∀ l, Integrable
      (fun p : ℝ × ℝ => c l * ((f l p.1 * u p.1) * (f l p.2 * u p.2))) (μ.prod μ) := fun l =>
    ((hfu l).mul_prod (hfu l)).const_mul _
  have e2 : ∀ l, ∫ p : ℝ × ℝ, c l * ((f l p.1 * u p.1) * (f l p.2 * u p.2)) ∂(μ.prod μ) =
      c l * ⟪(hμ.memLp (hf l)).toLp (f l), u⟫_ℝ ^ 2 := by
    intro l
    rw [integral_const_mul, integral_prod_mul (fun t => f l t * u t) fun t => f l t * u t, e1, sq]
  have hs : Summable fun l =>
      ∫ p : ℝ × ℝ, ‖c l * ((f l p.1 * u p.1) * (f l p.2 * u p.2))‖ ∂(μ.prod μ) := by
    have e3 : ∀ l, ∫ p : ℝ × ℝ, ‖c l * ((f l p.1 * u p.1) * (f l p.2 * u p.2))‖ ∂(μ.prod μ) =
        c l * (∫ t, ‖f l t * u t‖ ∂μ) ^ 2 := by
      intro l
      simp only [norm_mul (c l), Real.norm_of_nonneg (hc l), norm_mul (_ * _) (_ * _)]
      rw [integral_const_mul,
        integral_prod_mul (fun t => ‖f l t * u t‖) fun t => ‖f l t * u t‖, sq]
    simp only [e3]
    refine Summable.of_nonneg_of_le (fun l => mul_nonneg (hc l) (sq_nonneg _)) (fun l => ?_)
      ((hasSum_trace hμ hK hc hf h).summable.mul_right (‖u‖ ^ 2))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hc l)
    have := integral_mul_sq_le (hμ.memLp (hf l)).norm hu.norm
    simp only [norm_mul]
    refine this.trans (le_of_eq ?_)
    rw [norm_sq_toLp, norm_sq_eq_integral]
    simp only [Real.norm_eq_abs, sq_abs]
  have h1 := hasSum_integral_of_summable_integral_norm hint hs
  simp only [e2] at h1
  convert h1 using 1
  rw [inner_intOp (hμ.sqKer hK), form_eq_prod (hμ.sqKer hK) hu hu, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have h2 := (h p.1 p.2).mul_right (u p.1 * u p.2)
  have h3 := h2.tsum_eq
  simp only at h3 ⊢
  rw [← mul_assoc, ← h3]
  exact tsum_congr fun l => by ring

end

end KernelCertificates
