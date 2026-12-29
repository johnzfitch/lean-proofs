/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Definition 2.1, equation (6), and
the moments in Remark 2.1: the orthogonality of the Meixner–Pollaczek polynomials.

The paper cites equation (6). Here it is proved for all `λ > 0` and `0 < φ < π`. The weight without
the exponential factor has the moment generating function
`∫ e^{tξ} |Γ(λ+iξ)|² dξ/(2π Γ(2λ)) = (2 cos(t/2))^{-2λ}` for `|t| < π`. For imaginary `t` this is
the Fourier formula of Lemma 2.1 for general `λ`, and both sides are analytic in the strip. The
recurrence and induction on `n` then give that the integral of `P_n(ξ) e^{tξ}` is
`((2λ)_n/n!) (sin φ tan(t/2) + cos φ)ⁿ (2 cos(t/2))^{-2λ}`. At `t = 2φ - π` the bracket is `0`, so
`P_n` is orthogonal to `1` for `n ≥ 1`, and the recurrence gives the orthogonality of `P_m`, `P_n`.
-/
import NAKFractions.AAxis
import NAKFractions.GaussSum
import Mathlib.Probability.Moments.MGFAnalytic

namespace NAKFractions

open Filter Topology MeasureTheory Set Complex Polynomial ProbabilityTheory
open scoped Real

/-! ### Exponential decay -/

/-- `Γ(ν) |Γ(μ + iξ)| ≤ Γ(μ) |Γ(ν + iξ)|` for `0 < μ < ν`, from the Beta integral. -/
lemma norm_Gamma_line_le {m n : ℝ} (hm : 0 < m) (hn : m < n) (ξ : ℝ) :
    Real.Gamma n * ‖Gamma (m + I * ξ)‖ ≤ Real.Gamma m * ‖Gamma (n + I * ξ)‖ := by
  have r1 : 0 < (m + I * ξ : ℂ).re := by simpa using hm
  have r2 : 0 < ((n - m : ℝ) : ℂ).re := by simpa using hn
  have h1 := Gamma_mul_Gamma_eq_betaIntegral r1 r2
  have h2 := Gamma_mul_Gamma_eq_betaIntegral (s := m) (t := (n - m : ℝ)) (by simpa using hm) r2
  have e1 : (m + I * ξ + (n - m : ℝ) : ℂ) = n + I * ξ := by push_cast; ring
  have e2 : (m + (n - m : ℝ) : ℂ) = n := by push_cast; ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 : ‖betaIntegral (m + I * ξ) (n - m : ℝ)‖ ≤ ‖betaIntegral m (n - m : ℝ)‖ := by
    have h4 : betaIntegral m (n - m : ℝ) =
        ((∫ t in Ioo (0 : ℝ) 1, t ^ (m - 1) * (1 - t) ^ (n - m - 1) : ℝ) : ℂ) := by
      rw [betaIntegral_eq_Ioo]
      refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      simp only [coe_algebraMap]
      push_cast
      rw [ofReal_cpow ht.1.le, ofReal_cpow (by linarith [ht.2])]
      push_cast
      rfl
    rw [h4, norm_real, betaIntegral_eq_Ioo]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [norm_beta ht]
    simp
  have h5 := congr_arg norm h1
  have h6 := congr_arg norm h2
  rw [norm_mul, norm_mul] at h5 h6
  have hG : 0 < ‖Gamma ((n - m : ℝ) : ℂ)‖ := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos r2)
  have hGm : ‖Gamma (m : ℂ)‖ = Real.Gamma m := by
    rw [Gamma_ofReal, norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hm).le]
  have hGn : ‖Gamma (n : ℂ)‖ = Real.Gamma n := by
    rw [Gamma_ofReal, norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos (hm.trans hn)).le]
  rw [hGm, hGn] at h6
  refine le_of_mul_le_mul_right ?_ hG
  calc Real.Gamma n * ‖Gamma (m + I * ξ)‖ * ‖Gamma ((n - m : ℝ) : ℂ)‖
      = Real.Gamma n * (‖Gamma (n + I * ξ)‖ * ‖betaIntegral (m + I * ξ) (n - m : ℝ)‖) := by
        rw [mul_assoc, h5]
    _ ≤ Real.Gamma n * (‖Gamma (n + I * ξ)‖ * ‖betaIntegral m (n - m : ℝ)‖) := by
        have := (Real.Gamma_pos_of_pos (hm.trans hn)).le
        gcongr
    _ = _ := by linear_combination -‖Gamma (n + I * ξ)‖ * h6

/-- `|Γ(1/2 + iξ)|² = π/cosh(πξ)`. -/
lemma norm_Gamma_half_sq (ξ : ℝ) : ‖Gamma (1 / 2 + I * ξ)‖ ^ 2 = π / Real.cosh (π * ξ) := by
  have h1 := Gamma_mul_Gamma_one_sub (1 / 2 + I * ξ)
  have h2 := conj_Gamma_line (1 / 2) ξ
  push_cast at h2
  rw [show (1 - (1 / 2 + I * ξ) : ℂ) = 1 / 2 - I * ξ by ring, ← h2, mul_conj,
    show (π * (1 / 2 + I * ξ) : ℂ) = (π * ξ : ℝ) * I + π / 2 by push_cast; ring, sin_add_pi_div_two,
    cos_mul_I, ← ofReal_cosh, ← ofReal_div, ofReal_inj, normSq_eq_norm_sq] at h1
  exact h1

lemma integrable_exp_div_cosh {t : ℝ} (ht : |t| < π) :
    Integrable fun ξ : ℝ => Real.exp (t * ξ) * (π / Real.cosh (π * ξ)) := by
  have hc : ∀ x, 0 < Real.cosh x := Real.cosh_pos
  refine ((integrable_cosh_rpow (l := π - |t|) (by linarith)).const_mul (2 * π)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop (disch := exact fun x => (hc _).ne')))
    (Eventually.of_forall fun ξ => ?_)
  have hpos : 0 < Real.exp (t * ξ) * (π / Real.cosh (π * ξ)) := by have := hc (π * ξ); positivity
  rw [Real.norm_of_nonneg hpos.le]
  have h1 : Real.cosh ξ ≤ Real.exp |ξ| := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_le_exp.2 (neg_le_self (abs_nonneg ξ))
    linarith
  have h2 : Real.exp (-(π - |t|) * |ξ|) ≤ Real.cosh ξ ^ (-(π - |t|)) := by
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow_of_nonpos (hc ξ) h1 (by linarith)
  have h3 : Real.exp (π * |ξ|) / 2 ≤ Real.cosh (π * ξ) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
    have := (Real.exp_pos (-(π * |ξ|))).le
    linarith
  have h4 : t * ξ ≤ |t| * |ξ| := (le_abs_self _).trans (abs_mul _ _).le
  calc Real.exp (t * ξ) * (π / Real.cosh (π * ξ))
      ≤ Real.exp (|t| * |ξ|) * (π / (Real.exp (π * |ξ|) / 2)) := by gcongr
    _ = 2 * π * Real.exp (-(π - |t|) * |ξ|) := by
        rw [show -(π - |t|) * |ξ| = |t| * |ξ| - π * |ξ| by ring, Real.exp_sub]
        field_simp
    _ ≤ _ := by gcongr

/-! ### Polynomials and exponentials -/

section Poly

variable {μ : Measure ℝ} {t : ℝ}

lemma integrable_poly_mul_exp (ht : t ∈ interior (integrableExpSet id μ)) (p : ℝ[X]) :
    Integrable (fun ξ => p.eval ξ * Real.exp (t * ξ)) μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (Eventually.of_forall fun ξ => ?_)
    simp only [Pi.add_apply, eval_add]; ring
  | monomial n a =>
    refine ((integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht n).const_mul a).congr
      (Eventually.of_forall fun ξ => ?_)
    simp only [eval_monomial, id]; ring

lemma hasDerivAt_integral_poly (ht : t ∈ interior (integrableExpSet id μ)) (p : ℝ[X]) :
    HasDerivAt (fun t => ∫ ξ, p.eval ξ * Real.exp (t * ξ) ∂μ)
      (∫ ξ, (X * p).eval ξ * Real.exp (t * ξ) ∂μ) t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h1 : ∫ ξ, (X * (p + q)).eval ξ * Real.exp (t * ξ) ∂μ =
        ∫ ξ, (X * p).eval ξ * Real.exp (t * ξ) ∂μ + ∫ ξ, (X * q).eval ξ * Real.exp (t * ξ) ∂μ := by
      rw [← integral_add (integrable_poly_mul_exp ht _) (integrable_poly_mul_exp ht _)]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [mul_add, eval_add, add_mul]
    rw [h1]
    refine (hp.add hq).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.eventually_mem ht] with s hs
    rw [Pi.add_apply, ← integral_add (integrable_poly_mul_exp hs _) (integrable_poly_mul_exp hs _)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [eval_add, add_mul]
  | monomial n a =>
    have h := (hasDerivAt_integral_pow_mul_exp_real ht n).const_mul a
    simp only [id] at h
    have e : ∀ (k : ℕ) (s : ℝ), a * ∫ ξ, ξ ^ k * Real.exp (s * ξ) ∂μ =
        ∫ ξ, a * ξ ^ k * Real.exp (s * ξ) ∂μ := fun k s => by
      rw [← integral_const_mul]; simp only [mul_assoc]
    simp only [e] at h
    convert h using 1
    · simp only [eval_monomial]
    · refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [eval_mul, eval_X, eval_monomial]; ring

end Poly

/-! ### The weight -/

/-- The measure `|Γ(λ + iξ)|²/(2π Γ(2λ)) dξ`. -/
noncomputable def gammaMeasure (lam : ℝ) : Measure ℝ :=
  volume.withDensity fun ξ => ENNReal.ofReal (symb lam ξ / (2 * π))

lemma nuA_eq : nuA = gammaMeasure (3 / 4) := by
  rw [nuA, gammaMeasure]
  simp only [symbolT_eq]

lemma measurable_symb {lam : ℝ} (h : 0 < lam) :
    Measurable fun ξ => ENNReal.ofReal (symb lam ξ / (2 * π)) :=
  (((continuous_symb h).div_const _).measurable).ennreal_ofReal

lemma integral_gammaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {lam : ℝ}
    (h : 0 < lam) (f : ℝ → E) :
    ∫ ξ, f ξ ∂gammaMeasure lam = ∫ ξ, (symb lam ξ / (2 * π)) • f ξ := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (measurable_symb h)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (div_nonneg (symb_nonneg h ξ) (by positivity))]

lemma integrable_gammaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {lam : ℝ}
    (h : 0 < lam) {f : ℝ → E} :
    Integrable f (gammaMeasure lam) ↔ Integrable fun ξ => (symb lam ξ / (2 * π)) • f ξ := by
  rw [gammaMeasure, integrable_withDensity_iff_integrable_smul' (measurable_symb h)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (div_nonneg (symb_nonneg h ξ) (by positivity))]

/-- `∏_{k<N} ((k + 1/2)² + ξ²)`. -/
noncomputable def halfPoly (N : ℕ) : ℝ[X] :=
  ∏ k ∈ Finset.range N, (C (((k : ℝ) + 1 / 2) ^ 2) + X ^ 2)

/-- `|Γ(N + 1/2 + iξ)|² = ∏_{k<N} ((k+1/2)² + ξ²) · π/cosh(πξ)`. -/
lemma norm_Gamma_nat_half_sq (N : ℕ) (ξ : ℝ) :
    ‖Gamma ((N + 1 / 2 : ℝ) + I * ξ)‖ ^ 2 = (halfPoly N).eval ξ * (π / Real.cosh (π * ξ)) := by
  have h1 := Gamma_add_nat (z := 1 / 2 + I * ξ) (by simp) N
  rw [show ((N + 1 / 2 : ℝ) + I * ξ : ℂ) = 1 / 2 + I * ξ + N by push_cast; ring, h1, norm_mul,
    mul_pow, norm_Gamma_half_sq, halfPoly, eval_prod, norm_prod, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

/-- `|Γ(λ+iξ)|² e^{tξ}` is integrable for `|t| < π`. -/
lemma mem_expSet {lam : ℝ} (h : 0 < lam) {t : ℝ} (ht : |t| < π) :
    t ∈ interior (integrableExpSet id (gammaMeasure lam)) := by
  have hcosh : ∀ x, 0 < Real.cosh x := Real.cosh_pos
  -- the comparison measure `π/cosh(πξ) dξ`
  set ν : Measure ℝ := volume.withDensity fun ξ => ENNReal.ofReal (π / Real.cosh (π * ξ))
  have hm : Measurable fun ξ => ENNReal.ofReal (π / Real.cosh (π * ξ)) :=
    (Continuous.measurable (by fun_prop (disch := exact fun x => (hcosh _).ne'))).ennreal_ofReal
  have hν : ∀ {f : ℝ → ℝ}, Integrable f ν ↔
      Integrable fun ξ => (π / Real.cosh (π * ξ)) • f ξ := fun {f} => by
    rw [integrable_withDensity_iff_integrable_smul' hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integrable_congr (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (by have := hcosh (π * ξ); positivity)]
  have sub : ∀ m : Measure ℝ, (∀ s ∈ Ioo (-π) π, s ∈ integrableExpSet id m) →
      ∀ s ∈ Ioo (-π) π, s ∈ interior (integrableExpSet id m) := fun m hs s hs' =>
    interior_maximal hs isOpen_Ioo hs'
  have h1 : ∀ s ∈ Ioo (-π) π, s ∈ interior (integrableExpSet id ν) := sub ν fun s hs => by
    refine hν.2 ((integrable_exp_div_cosh (abs_lt.2 hs)).congr (Eventually.of_forall fun ξ => ?_))
    simp only [id, smul_eq_mul]
    ring
  refine sub _ (fun s hs => ?_) t (abs_lt.1 ht)
  obtain ⟨N, hN⟩ := exists_nat_gt lam
  have h2 := hν.1 (integrable_poly_mul_exp (h1 s hs) (halfPoly N))
  have hG : 0 < Real.Gamma (N + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (2 * lam) := Real.Gamma_pos_of_pos (by positivity)
  refine (integrable_gammaMeasure h).2 ?_
  refine (h2.const_mul ((Real.Gamma lam / Real.Gamma (N + 1 / 2)) ^ 2 /
    (Real.Gamma (2 * lam) * (2 * π)))).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact (((continuous_symb h).div_const _).smul (by fun_prop)).aestronglyMeasurable
  have h3 := norm_Gamma_line_le h (show lam < N + 1 / 2 by linarith) ξ
  have h4 : ‖Gamma (lam + I * ξ)‖ ^ 2 ≤ (Real.Gamma lam / Real.Gamma (N + 1 / 2)) ^ 2 *
      ((halfPoly N).eval ξ * (π / Real.cosh (π * ξ))) := by
    rw [← norm_Gamma_nat_half_sq, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [div_mul_eq_mul_div, le_div_iff₀ hG, mul_comm]
    exact h3
  rw [Real.norm_of_nonneg (by
    have := symb_nonneg h ξ
    simp only [smul_eq_mul]; positivity), symb]
  simp only [smul_eq_mul, id]
  have h5 := Real.exp_pos (s * ξ)
  calc ‖Gamma (lam + I * ξ)‖ ^ 2 / Real.Gamma (2 * lam) / (2 * π) * Real.exp (s * ξ)
      ≤ (Real.Gamma lam / Real.Gamma (N + 1 / 2)) ^ 2 *
        ((halfPoly N).eval ξ * (π / Real.cosh (π * ξ))) / Real.Gamma (2 * lam) / (2 * π) *
          Real.exp (s * ξ) := by gcongr
    _ = _ := by field_simp

/-- `∫ e^{tξ} |Γ(λ+iξ)|²/(2π Γ(2λ)) dξ = (2 cos(t/2))^{-2λ}` for `|t| < π`. -/
lemma integral_exp_gammaMeasure {lam : ℝ} (h : 0 < lam) {t : ℝ} (ht : |t| < π) :
    ∫ ξ, Real.exp (t * ξ) ∂gammaMeasure lam = (2 * Real.cos (t / 2)) ^ (-(2 * lam)) := by
  set U : Set ℂ := {z | |z.re| < π}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hUc : IsPreconnected U := by
    have : U = re ⁻¹' (Ioo (-π) π) := by ext z; simp [U, abs_lt]
    rw [this]
    exact ((convex_Ioo _ _).is_linear_preimage reLm.isLinear).isPreconnected
  have hre : ∀ z ∈ U, 0 < (cos (z / 2)).re := fun z hz => by
    have h1 : (cos (z / 2)).re = Real.cos (z.re / 2) * Real.cosh (z.im / 2) := by
      have e : z / 2 = ((z.re / 2 : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * I := by
        nth_rewrite 1 [← re_add_im z]; push_cast; ring
      rw [e, cos_add_mul_I, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh]
      simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_im]
      ring
    rw [h1]
    have := abs_lt.1 (show |z.re| < π from hz)
    exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) (Real.cosh_pos _)
  have h1 : AnalyticOnNhd ℂ (complexMGF id (gammaMeasure lam)) U :=
    analyticOnNhd_complexMGF.mono fun z hz => mem_expSet h hz
  have h2 : AnalyticOnNhd ℂ
      (fun z => (2 : ℂ) ^ (-(2 * lam) : ℂ) * cos (z / 2) ^ (-(2 * lam) : ℂ)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
    refine (DifferentiableAt.const_mul ?_ _).differentiableWithinAt
    exact DifferentiableAt.cpow_const (by fun_prop) (Or.inl (hre z hz))
  have h3 : EqOn _ _ U := h1.eqOn_of_preconnected_of_frequently_eq h2 hUc
    (z₀ := 0) (by simpa [U] using Real.pi_pos) (by
      have h4 : Tendsto (fun x : ℝ => 2 * I * x) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun x : ℝ => 2 * I * (x : ℂ) := by fun_prop
          have := this.tendsto 0
          simp only [ofReal_zero, mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          simpa using hx
      refine h4.frequently (Eventually.frequently (Eventually.of_forall fun x => ?_))
      rw [complexMGF, integral_gammaMeasure h]
      have h5 := integral_symb_mul_exp h x
      have h6 : ∀ ξ : ℝ, (symb lam ξ / (2 * π)) • cexp (2 * I * x * (id ξ : ℝ)) =
          1 / (2 * π) * ((symb lam ξ : ℂ) * cexp (2 * I * ξ * x)) := fun ξ => by
        rw [real_smul]; push_cast; simp only [id]
        rw [show 2 * I * (x : ℂ) * ξ = 2 * I * ξ * x by ring]; ring
      simp_rw [h6]
      rw [integral_const_mul, h5, show (2 * I * x / 2 : ℂ) = x * I by ring, cos_mul_I, ofReal_cosh,
        cpow_sub _ _ two_ne_zero, cpow_one, cpow_neg 2]
      have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      field_simp)
  have h7 := h3 (show (t : ℂ) ∈ U by simpa [U] using ht)
  have hc : 0 < Real.cos (t / 2) := by
    have := abs_lt.1 ht
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [complexMGF_ofReal, mgf] at h7
  rw [Real.mul_rpow two_pos.le hc.le]
  have h8 : ((∫ ξ, Real.exp (t * ξ) ∂gammaMeasure lam : ℝ) : ℂ) =
      ((2 ^ (-(2 * lam)) * Real.cos (t / 2) ^ (-(2 * lam)) : ℝ) : ℂ) := by
    refine h7.trans ?_
    push_cast
    rw [ofReal_cpow two_pos.le, ofReal_cpow hc.le]
    push_cast
    rfl
  exact ofReal_injective h8

/-! ### The integrals of the polynomials -/

/-- `(2λ)_n / n!`. -/
noncomputable def mpC (lam : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (2 * lam + i) / (i + 1)

lemma mpC_succ (lam : ℝ) (n : ℕ) : (n + 1) * mpC lam (n + 1) = (n + 2 * lam) * mpC lam n := by
  rw [mpC, Finset.prod_range_succ, ← mpC]; field_simp; ring

/-- `∫ P_n(ξ) e^{tξ} |Γ(λ+iξ)|²/(2π Γ(2λ)) dξ = ((2λ)_n/n!) (sin φ tan(t/2) + cos φ)ⁿ
(2 cos(t/2))^{-2λ}` for `|t| < π`. -/
lemma integral_MP_exp {lam : ℝ} (h : 0 < lam) (φ : ℝ) (n : ℕ) : ∀ t : ℝ, |t| < π →
    ∫ ξ, (MP lam φ n).eval ξ * Real.exp (t * ξ) ∂gammaMeasure lam =
      mpC lam n * (Real.sin φ * Real.tan (t / 2) + Real.cos φ) ^ n *
        (2 * Real.cos (t / 2)) ^ (-(2 * lam)) := by
  have hint : ∀ {t : ℝ}, |t| < π → ∀ p : ℝ[X],
      Integrable (fun ξ => p.eval ξ * Real.exp (t * ξ)) (gammaMeasure lam) := fun ht p =>
    integrable_poly_mul_exp (mem_expSet h ht) p
  -- one step of the recurrence
  have key : ∀ k : ℕ, (∀ t : ℝ, |t| < π →
      ∫ ξ, (MP lam φ k).eval ξ * Real.exp (t * ξ) ∂gammaMeasure lam =
        mpC lam k * (Real.sin φ * Real.tan (t / 2) + Real.cos φ) ^ k *
          (2 * Real.cos (t / 2)) ^ (-(2 * lam))) → ∀ t : ℝ, |t| < π →
      ∫ ξ, (2 * (X * C (Real.sin φ) + C ((k + lam) * Real.cos φ)) * MP lam φ k).eval ξ *
        Real.exp (t * ξ) ∂gammaMeasure lam =
      mpC lam k * (k * (Real.sin φ * Real.tan (t / 2) + Real.cos φ) ^ (k - 1) +
        (k + 2 * lam) * (Real.sin φ * Real.tan (t / 2) + Real.cos φ) ^ (k + 1)) *
          (2 * Real.cos (t / 2)) ^ (-(2 * lam)) := by
    intro k hk t ht
    have hc : 0 < Real.cos (t / 2) := by
      have := abs_lt.1 ht
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    -- the derivative of the closed form
    have d1 := hasDerivAt_integral_poly (mem_expSet h ht) (MP lam φ k)
    have d2 : HasDerivAt (fun t => mpC lam k * (Real.sin φ * Real.tan (t / 2) + Real.cos φ) ^ k *
        (2 * Real.cos (t / 2)) ^ (-(2 * lam)))
        (mpC lam k * (k * (Real.sin φ * Real.tan (t / 2) + Real.cos φ) ^ (k - 1) *
          (Real.sin φ * ((1 + Real.tan (t / 2) ^ 2) * (1 / 2)))) *
          (2 * Real.cos (t / 2)) ^ (-(2 * lam)) +
        mpC lam k * (Real.sin φ * Real.tan (t / 2) + Real.cos φ) ^ k *
          (lam * Real.tan (t / 2) * (2 * Real.cos (t / 2)) ^ (-(2 * lam)))) t := by
      have e1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      have e2 : HasDerivAt (fun t : ℝ => Real.tan (t / 2))
          ((1 + Real.tan (t / 2) ^ 2) * (1 / 2)) t := by
        have := (Real.hasDerivAt_tan hc.ne').comp t e1
        rwa [← Real.inv_one_add_tan_sq hc.ne', one_div, inv_inv] at this
      have e3 : HasDerivAt (fun t : ℝ => (2 * Real.cos (t / 2)) ^ (-(2 * lam)))
          (lam * Real.tan (t / 2) * (2 * Real.cos (t / 2)) ^ (-(2 * lam))) t := by
        have e0 : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (t / 2) * (1 / 2)) t :=
          (Real.hasDerivAt_cos _).comp t e1
        have h1 := (e0.const_mul 2).rpow_const (p := -(2 * lam)) (Or.inl (by positivity))
        convert h1 using 1
        rw [Real.rpow_sub_one (by positivity), Real.tan_eq_sin_div_cos]
        field_simp
      exact ((((e2.const_mul _).add_const _).pow k).const_mul _).mul e3
    have d3 := d1.unique (d2.congr_of_eventuallyEq (by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
      exact hk s hs))
    have e4 : ∫ ξ, (2 * (X * C (Real.sin φ) + C ((k + lam) * Real.cos φ)) * MP lam φ k).eval ξ *
        Real.exp (t * ξ) ∂gammaMeasure lam =
        2 * Real.sin φ * ∫ ξ, (X * MP lam φ k).eval ξ * Real.exp (t * ξ) ∂gammaMeasure lam +
        2 * ((k + lam) * Real.cos φ) *
          ∫ ξ, (MP lam φ k).eval ξ * Real.exp (t * ξ) ∂gammaMeasure lam := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint ht _).const_mul _) ((hint ht _).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [eval_mul, eval_add, eval_X, eval_C, eval_ofNat]
      ring
    rw [e4, d3, hk t ht]
    generalize (2 * Real.cos (t / 2)) ^ (-(2 * lam)) = c
    generalize Real.tan (t / 2) = τ
    generalize mpC lam k = K
    have hsc := Real.sin_sq_add_cos_sq φ
    cases k with
    | zero => simp; ring
    | succ k =>
      simp only [Nat.add_sub_cancel]
      push_cast
      set q := Real.sin φ * τ + Real.cos φ with hq
      have e5 : Real.sin φ ^ 2 * (1 + τ ^ 2) = 1 - 2 * q * Real.cos φ + q ^ 2 := by
        rw [hq]; linear_combination hsc
      have e6 : Real.sin φ * τ = q - Real.cos φ := by rw [hq]; ring
      linear_combination (K * c * (k + 1) * q ^ k) * e5 + 2 * K * c * lam * q ^ (k + 1) * e6
  induction n using Nat.twoStepInduction with
  | zero =>
    intro t ht
    simp only [MP, eval_one, one_mul, pow_zero, mul_one, mpC, Finset.range_zero, Finset.prod_empty]
    exact integral_exp_gammaMeasure h ht
  | one =>
    intro t ht
    have h0 : ∀ t : ℝ, |t| < π →
        ∫ ξ, (MP lam φ 0).eval ξ * Real.exp (t * ξ) ∂gammaMeasure lam =
        mpC lam 0 * (Real.sin φ * Real.tan (t / 2) + Real.cos φ) ^ 0 *
          (2 * Real.cos (t / 2)) ^ (-(2 * lam)) := fun t ht => by
      simp only [MP, eval_one, one_mul, pow_zero, mul_one, mpC, Finset.range_zero,
        Finset.prod_empty]
      exact integral_exp_gammaMeasure h ht
    have h1 := key 0 h0 t ht
    simp only [Nat.cast_zero] at h1
    rw [MP_one, h1]
    simp [mpC]
  | more n ih0 ih1 =>
    intro t ht
    have h1 := key (n + 1) ih1 t ht
    have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h2 : ∀ ξ, (MP lam φ (n + 2)).eval ξ * Real.exp (t * ξ) = (n + 2 : ℝ)⁻¹ *
        ((2 * (X * C (Real.sin φ) + C (((n + 1 : ℕ) + lam) * Real.cos φ)) *
          MP lam φ (n + 1)).eval ξ * Real.exp (t * ξ) -
          (n + 2 * lam) * ((MP lam φ n).eval ξ * Real.exp (t * ξ))) := fun ξ => by
      have := congr_arg (eval ξ) (MP_rec lam φ n)
      simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C, eval_ofNat] at this ⊢
      rw [eq_inv_mul_iff_mul_eq₀ hn]
      push_cast
      linear_combination Real.exp (t * ξ) * this
    simp_rw [h2]
    rw [integral_const_mul, integral_sub (hint ht _) ((hint ht _).const_mul _),
      integral_const_mul, h1, ih0 t ht]
    have m1 := mpC_succ lam n
    have m2 := mpC_succ lam (n + 1)
    simp only [Nat.add_sub_cancel]
    push_cast at m2 ⊢
    rw [inv_mul_eq_iff_eq_mul₀ hn]
    generalize (2 * Real.cos (t / 2)) ^ (-(2 * lam)) = c
    generalize Real.sin φ * Real.tan (t / 2) + Real.cos φ = q
    linear_combination (q ^ n * c) * m1 - (q ^ (n + 2) * c) * m2

/-! ### Orthogonality -/

/-- The three-term recurrence and `L(P_n) = 0` for `n ≥ 1` give the orthogonality. -/
lemma MP_functional (lam φ : ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) (h : ∀ n, L (MP lam φ (n + 1)) = 0) (m : ℕ) :
    ∀ n, L (MP lam φ m * MP lam φ n) = if m = n then mpC lam n * L 1 else 0 := by
  -- the recurrence in one formula
  have rec0 : ∀ q : ℝ[X], L (MP lam φ 1 * q) =
      2 * Real.sin φ * L (X * MP lam φ 0 * q) + 2 * lam * Real.cos φ * L (MP lam φ 0 * q) :=
    fun q => by
      rw [show MP lam φ 1 * q = (2 * Real.sin φ) • (X * MP lam φ 0 * q) +
        (2 * lam * Real.cos φ) • (MP lam φ 0 * q) by
          rw [MP_one, smul_eq_C_mul, smul_eq_C_mul]
          simp only [map_mul, map_add, map_zero, map_ofNat]; ring, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul]
  have rec1 : ∀ (k : ℕ) (q : ℝ[X]), (k + 2) * L (MP lam φ (k + 2) * q) =
      2 * Real.sin φ * L (X * MP lam φ (k + 1) * q) +
        2 * (k + 1 + lam) * Real.cos φ * L (MP lam φ (k + 1) * q) -
          (k + 2 * lam) * L (MP lam φ k * q) := fun k q => by
    have e := MP_rec lam φ k
    rw [← smul_eq_mul, ← map_smul, show (k + 2 : ℝ) • (MP lam φ (k + 2) * q) =
      (2 * Real.sin φ) • (X * MP lam φ (k + 1) * q) +
        (2 * (k + 1 + lam) * Real.cos φ) • (MP lam φ (k + 1) * q) -
          (k + 2 * lam) • (MP lam φ k * q) by
        rw [smul_eq_C_mul, ← mul_assoc, e]
        simp only [smul_eq_C_mul, map_mul, map_add, map_sub, map_ofNat, map_one, map_natCast]
        ring, map_sub, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
  have h1 : ∀ n, L (MP lam φ 0 * MP lam φ n) = if 0 = n then mpC lam n * L 1 else 0 := fun n => by
    cases n with
    | zero => simp [MP, mpC]
    | succ n => rw [show MP lam φ 0 = 1 from rfl, one_mul, h n]; simp
  have h0 : ∀ k, L (MP lam φ (k + 1) * MP lam φ 0) = 0 := fun k => by
    rw [show MP lam φ 0 = 1 from rfl, mul_one, h k]
  have hX : ∀ k j : ℕ, 2 * Real.sin φ * L (X * MP lam φ k * MP lam φ (j + 1)) =
      (j + 2) * L (MP lam φ k * MP lam φ (j + 2)) -
        2 * (j + 1 + lam) * Real.cos φ * L (MP lam φ k * MP lam φ (j + 1)) +
          (j + 2 * lam) * L (MP lam φ k * MP lam φ j) := fun k j => by
    have e := rec1 j (MP lam φ k)
    rw [mul_comm (MP lam φ (j + 2)), mul_comm (MP lam φ (j + 1)), mul_comm (MP lam φ j),
      show X * MP lam φ (j + 1) * MP lam φ k = X * MP lam φ k * MP lam φ (j + 1) by ring] at e
    linear_combination -e
  induction m using Nat.twoStepInduction with
  | zero => exact h1
  | one =>
    intro n
    cases n with
    | zero => simpa using h0 0
    | succ j =>
      rw [rec0, hX, h1, h1, h1]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [mpC]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]; ring
  | more m ih0 ih1 =>
    intro n
    cases n with
    | zero => rw [h0]; simp
    | succ j =>
      have e := rec1 m (MP lam φ (j + 1))
      rw [hX, ih0, ih1, ih1, ih1] at e
      have hm : ((m : ℝ) + 2) ≠ 0 := by positivity
      refine mul_left_cancel₀ hm (e.trans ?_)
      have c1 := mpC_succ lam m
      have c2 := mpC_succ lam (m + 1)
      by_cases a1 : j = m + 1
      · subst a1
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
          ite_eq_right (by omega), ite_eq_left rfl]
        push_cast at c2 ⊢
        linear_combination -(L 1) * c2
      · by_cases a2 : m = j + 1
        · subst a2
          rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
            ite_eq_right (by omega)]
          have c3 := mpC_succ lam (j + 1)
          push_cast at c3 ⊢
          linear_combination (L 1) * c3
        · by_cases a3 : j = m
          · subst a3
            rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
              ite_eq_right (by omega),
              ite_eq_right (by omega)]
            ring
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega),
              ite_eq_right (by omega)]
            ring

/-- The weight `w^{(λ)}(ξ; φ) = |Γ(λ+iξ)|² e^{(2φ-π)ξ}/(2π)` of Definition 2.1, equation (6). -/
noncomputable def MPweight (lam φ ξ : ℝ) : ℝ :=
  1 / (2 * π) * ‖Gamma (lam + I * ξ)‖ ^ 2 * Real.exp ((2 * φ - π) * ξ)

/-- `(2λ)_n/n! · Γ(2λ) = Γ(n+2λ)/n!`. -/
lemma mpC_eq {lam : ℝ} (h : 0 < lam) (n : ℕ) :
    mpC lam n * Real.Gamma (2 * lam) = Real.Gamma (n + 2 * lam) / n.factorial := by
  rw [add_comm, real_Gamma_add_nat (by positivity), mpC, Finset.prod_div_distrib,
    show (n.factorial : ℝ) = ∏ i ∈ Finset.range n, ((i : ℝ) + 1) by
      rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl]
  ring

/-- The orthogonality for the measure `|Γ(λ+iξ)|²/(2π Γ(2λ)) dξ` with the factor `e^{(2φ-π)ξ}`. -/
lemma MP_orthogonal_aux {lam φ : ℝ} (h : 0 < lam) (hφ : 0 < φ) (hφ' : φ < π) (m n : ℕ) :
    Integrable (fun ξ => (MP lam φ m * MP lam φ n).eval ξ * Real.exp ((2 * φ - π) * ξ))
      (gammaMeasure lam) ∧
      ∫ ξ, (MP lam φ m * MP lam φ n).eval ξ * Real.exp ((2 * φ - π) * ξ) ∂gammaMeasure lam =
        if m = n then mpC lam n * (2 * Real.sin φ) ^ (-(2 * lam)) else 0 := by
  have ht : |2 * φ - π| < π := abs_lt.2 ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ hφ'
  have hint : ∀ p : ℝ[X],
      Integrable (fun ξ => p.eval ξ * Real.exp ((2 * φ - π) * ξ)) (gammaMeasure lam) := fun p =>
    integrable_poly_mul_exp (mem_expSet h ht) p
  refine ⟨hint _, ?_⟩
  let L : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun p => ∫ ξ, p.eval ξ * Real.exp ((2 * φ - π) * ξ) ∂gammaMeasure lam
      map_add' := fun p q => by
        rw [← integral_add (hint p) (hint q)]
        simp only [eval_add, add_mul]
      map_smul' := fun a p => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        simp only [eval_smul, smul_eq_mul, mul_assoc] }
  have hcos : Real.cos ((2 * φ - π) / 2) = Real.sin φ := by
    rw [show (2 * φ - π) / 2 = φ - π / 2 by ring, Real.cos_sub_pi_div_two]
  have hsin : Real.sin ((2 * φ - π) / 2) = -Real.cos φ := by
    rw [show (2 * φ - π) / 2 = φ - π / 2 by ring, Real.sin_sub_pi_div_two]
  have hL : ∀ k, L (MP lam φ k) = mpC lam k * 0 ^ k * (2 * Real.sin φ) ^ (-(2 * lam)) := fun k => by
    have := integral_MP_exp h φ k (2 * φ - π) ht
    rw [Real.tan_eq_sin_div_cos, hcos, hsin, mul_div_cancel₀ _ hs.ne', neg_add_cancel] at this
    exact this
  have h1 := MP_functional lam φ L (fun k => by rw [hL]; simp) m n
  have h2 : L 1 = (2 * Real.sin φ) ^ (-(2 * lam)) := by
    have := hL 0
    simpa [MP, mpC] using this
  rw [h2] at h1
  exact h1

/-- **Definition 2.1**, orthogonality and normalization, equation (6): for `λ > 0` and `0 < φ < π`
the products `P_m^{(λ)}(ξ;φ) P_n^{(λ)}(ξ;φ) w^{(λ)}(ξ;φ)` are integrable, and
`∫ P_m P_n w dξ` is `0` for `m ≠ n` and `Γ(n+2λ)/((2 sin φ)^{2λ} n!)` for `m = n`. -/
theorem MP_orthogonal {lam φ : ℝ} (h : 0 < lam) (hφ : 0 < φ) (hφ' : φ < π) (m n : ℕ) :
    Integrable (fun ξ => (MP lam φ m).eval ξ * (MP lam φ n).eval ξ * MPweight lam φ ξ) ∧
      ∫ ξ, (MP lam φ m).eval ξ * (MP lam φ n).eval ξ * MPweight lam φ ξ =
        if m = n then Real.Gamma (n + 2 * lam) / ((2 * Real.sin φ) ^ (2 * lam) * n.factorial)
          else 0 := by
  have hG : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ hφ'
  obtain ⟨h1, h2⟩ := MP_orthogonal_aux h hφ hφ' m n
  have e : ∀ ξ, (MP lam φ m).eval ξ * (MP lam φ n).eval ξ * MPweight lam φ ξ =
      Real.Gamma (2 * lam) * ((symb lam ξ / (2 * π)) •
        ((MP lam φ m * MP lam φ n).eval ξ * Real.exp ((2 * φ - π) * ξ))) := fun ξ => by
    rw [MPweight, symb, smul_eq_mul, eval_mul]; field_simp
  simp_rw [e]
  refine ⟨((integrable_gammaMeasure h).1 h1).const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_gammaMeasure h, h2]
  split_ifs with hmn
  · rw [Real.rpow_neg (by positivity), ← mul_assoc, mul_comm (Real.Gamma _), mpC_eq h]
    field_simp
  · exact mul_zero _

/-! ### The measure on the A-axis -/

/-- **Remark 2.1**: all moments of `dν_{3/2}` are finite. -/
theorem integrable_pow_nuA (n : ℕ) : Integrable (fun ξ => ξ ^ n) nuA := by
  have := integrable_poly_mul_exp (mem_expSet (lam := 3 / 4) (by norm_num) (t := 0)
    (by simpa using Real.pi_pos)) (X ^ n)
  rw [nuA_eq]
  simpa using this

/-- **Remark 2.1**: the density is positive. -/
theorem symbolT_pos (ξ : ℝ) : 0 < symbolT ξ :=
  div_pos (pow_pos (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp))) 2)
    (Real.Gamma_pos_of_pos (by norm_num))

/-- `(n!/2ⁿ)² (3/2)_n/n! = β₁ ⋯ β_n`. -/
lemma mpC_monic (n : ℕ) : (n.factorial : ℝ) / 2 ^ n * (n.factorial / 2 ^ n) * mpC (3 / 4) n =
    ∏ k ∈ Finset.range n, ((k + 1) * (2 * (k + 1) + 1) / 8 : ℝ) := by
  induction n with
  | zero => simp [mpC]
  | succ n ih =>
    have := mpC_succ (3 / 4) n
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    push_cast
    field_simp
    linear_combination (8 * 2 ^ (n * 2)) * this

/-- Step 1 of the proof of Theorem 2.3: the polynomials `P̂_n^{(3/4)}` are orthogonal for
`dν_{3/2}`, and `∫ P̂_n² dν_{3/2} = h₀ β₁ ⋯ β_n` with `β_k = k(2k+1)/8` and `h₀ = 1/(2√2)`. -/
theorem monicMP_orthogonal (m n : ℕ) :
    Integrable (fun ξ => (monicMP (3 / 4) m).eval ξ * (monicMP (3 / 4) n).eval ξ) nuA ∧
      ∫ ξ, (monicMP (3 / 4) m).eval ξ * (monicMP (3 / 4) n).eval ξ ∂nuA =
        if m = n then 1 / (2 * √2) * ∏ k ∈ Finset.range n, ((k + 1) * (2 * (k + 1) + 1) / 8 : ℝ)
          else 0 := by
  obtain ⟨h1, h2⟩ := MP_orthogonal_aux (lam := 3 / 4) (by norm_num) Real.pi_div_two_pos
    (by linarith [Real.pi_pos]) m n
  have e : ∀ ξ : ℝ, (monicMP (3 / 4) m).eval ξ * (monicMP (3 / 4) n).eval ξ =
      (m.factorial : ℝ) / 2 ^ m * (n.factorial / 2 ^ n) *
        ((MP (3 / 4) (π / 2) m * MP (3 / 4) (π / 2) n).eval ξ *
          Real.exp ((2 * (π / 2) - π) * ξ)) := fun ξ => by
    rw [monicMP, monicMP, show (2 * (π / 2) - π) * ξ = 0 by ring, Real.exp_zero]
    simp only [eval_mul, eval_C]; ring
  simp_rw [e, nuA_eq]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, h2]
  split_ifs with hmn
  · subst hmn
    have e1 : (2 * Real.sin (π / 2)) ^ (-(2 * (3 / 4)) : ℝ) = 1 / (2 * √2) := by
      rw [Real.sin_pi_div_two, mul_one, Real.rpow_neg two_pos.le,
        show (2 * (3 / 4) : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow, one_div]
    rw [e1, ← mul_assoc, mpC_monic, mul_comm]
  · exact mul_zero _

end NAKFractions
