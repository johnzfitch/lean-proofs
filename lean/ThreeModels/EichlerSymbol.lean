/-
"Three Models, One Forcing", Section 4: the Eichler integral operator (Definition 4.5), its symbol
on Fourier modes (Theorem 4.6), the value at `k = 3/2` (Corollary 4.7), and the phase of the symbol
(the last sentence of Theorem 4.10).

The sum and the integral are exchanged by absolute convergence. The absolute convergence of the
Fourier series at the point `τ` is enough for this, because all frequencies are at least one.
-/
import ThreeModels.Laplace
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology

/-- **Definition 4.5.** The Eichler integral `(𝓔_k f)(τ) = ∫_τ^{i∞} f(z)(z-τ)^{k-2} dz` along the
vertical ray `z = τ + it`, with the principal branch of the power. -/
noncomputable def eichler (k : ℝ) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), f (τ + t * I) * (t * I) ^ ((k : ℂ) - 2) * I

/-- The Whittaker symbol `σ(k,n) = i^{k-1} (2πn)^{1-k} Γ(k-1)` of Theorem 4.6. -/
noncomputable def sigma (k n : ℝ) : ℂ :=
  I ^ ((k : ℂ) - 1) * ((2 * Real.pi * n) ^ (1 - k) : ℝ) * Real.Gamma (k - 1)

lemma mul_I_cpow {t : ℝ} (ht : 0 < t) (a : ℂ) : (t * I : ℂ) ^ a = (t : ℂ) ^ a * I ^ a := by
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero h0 I_ne_zero), cpow_def_of_ne_zero h0,
    cpow_def_of_ne_zero I_ne_zero, log_ofReal_mul ht I_ne_zero, ofReal_log ht.le, add_mul, exp_add]

/-- One mode on the vertical ray. -/
lemma mode_ray (k n : ℝ) (τ : ℂ) {t : ℝ} (ht : 0 < t) :
    exp (2 * Real.pi * I * n * (τ + t * I)) * (t * I) ^ ((k : ℂ) - 2) * I =
      exp (2 * Real.pi * I * n * τ) * I ^ ((k : ℂ) - 1) *
        ((t ^ (k - 2) * Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ) := by
  have e : 2 * Real.pi * I * n * (τ + t * I) = 2 * Real.pi * I * n * τ +
      ((-(2 * Real.pi * n * t) : ℝ) : ℂ) := by
    push_cast; linear_combination 2 * Real.pi * n * t * I_sq
  rw [mul_I_cpow ht, show ((k : ℂ) - 1) = (k - 2) + 1 by ring, cpow_add _ _ I_ne_zero, cpow_one,
    ofReal_mul, ofReal_cpow ht.le, ofReal_exp, e, exp_add]
  push_cast
  ring

lemma integral_mode {k n : ℝ} (hk : 1 < k) (hn : 0 < n) :
    ∫ t in Ioi (0 : ℝ), t ^ (k - 2) * Real.exp (-(2 * Real.pi * n * t)) =
      (2 * Real.pi * n) ^ (1 - k) * Real.Gamma (k - 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k - 1) (r := 2 * Real.pi * n)
    (by linarith) (by positivity)
  rw [show k - 1 - 1 = k - 2 by ring] at h
  rw [h, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub]

lemma integrableOn_mode {k n : ℝ} (hk : 1 < k) (hn : 0 < n) :
    IntegrableOn (fun t : ℝ => t ^ (k - 2) * Real.exp (-(2 * Real.pi * n * t))) (Ioi 0) := by
  have h := integrableOn_rpow_exp (x := k - 1) (r := 2 * Real.pi * n) (by linarith) (by positivity)
  rwa [show k - 1 - 1 = k - 2 by ring] at h

/-- **Theorem 4.6 for one mode**: for `k > 1` and a frequency `n > 0` (not only an integer),
`𝓔_k (e^{2πinz})(τ) = σ(k,n) e^{2πinτ}`. -/
theorem eichler_mode {k n : ℝ} (hk : 1 < k) (hn : 0 < n) (τ : ℂ) :
    eichler k (fun z => exp (2 * Real.pi * I * n * z)) τ =
      sigma k n * exp (2 * Real.pi * I * n * τ) := by
  rw [eichler, setIntegral_congr_fun measurableSet_Ioi fun t ht => mode_ray k n τ ht,
    integral_const_mul, integral_complex_ofReal, integral_mode hk hn, sigma]
  push_cast
  ring

/-- **The condition at `i∞` in Definition 4.5** is needed: moderate growth of `f` is not enough. For
`f = 1` the Eichler integral does not converge, for any `k`. -/
theorem not_integrableOn_one (k : ℝ) :
    ¬ IntegrableOn (fun t : ℝ => (1 : ℂ) * (t * I) ^ ((k : ℂ) - 2) * I) (Ioi 0) := by
  intro h
  refine not_integrableOn_Ioi_rpow (k - 2)
    (IntegrableOn.congr_fun h.norm (fun t ht => ?_) measurableSet_Ioi)
  have ht : 0 < t := ht
  have h1 : ((k : ℂ) - 2) = ((k - 2 : ℝ) : ℂ) := by push_cast; ring
  rw [one_mul, norm_mul, norm_I, mul_one, h1, norm_cpow_real, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_of_nonneg ht.le]

/-- For `k ≤ 1` the Eichler integral of a mode does not converge. This is why `k > 1` is needed in
Theorem 4.6. -/
theorem not_integrableOn_mode {k : ℝ} (hk : k ≤ 1) (n : ℝ) (τ : ℂ) :
    ¬ IntegrableOn (fun t : ℝ => exp (2 * Real.pi * I * n * (τ + t * I)) *
      (t * I) ^ ((k : ℂ) - 2) * I) (Ioi 0) := by
  intro h
  set C : ℝ := ‖exp (2 * Real.pi * I * n * τ) * I ^ ((k : ℂ) - 1)‖ with hC
  have h0 : IntegrableOn (fun t : ℝ => ‖exp (2 * Real.pi * I * n * (τ + t * I)) *
      (t * I) ^ ((k : ℂ) - 2) * I‖) (Ioi 0) := h.norm
  have h1 : IntegrableOn (fun t : ℝ => C *
      ‖((t ^ (k - 2) * Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ)‖) (Ioi 0) :=
    h0.congr_fun (fun t ht => by simp only [mode_ray k n τ ht, norm_mul, hC]) measurableSet_Ioi
  have hC0 : 0 < C := norm_pos_iff.2 (mul_ne_zero (exp_ne_zero _) (by
    rw [cpow_def_of_ne_zero I_ne_zero]; exact exp_ne_zero _))
  have h2 : IntegrableOn (fun t : ℝ => t ^ (k - 2)) (Ioo 0 1) := by
    have h3 := (h1.mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ _)).const_mul
      (C⁻¹ * Real.exp (|2 * Real.pi * n|))
    refine h3.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioo)
      exact (Real.continuousAt_rpow_const _ _ (Or.inl ht.1.ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have e1 : 0 ≤ t ^ (k - 2) := Real.rpow_nonneg ht.1.le _
      rw [norm_real, Real.norm_of_nonneg e1, Real.norm_of_nonneg (by positivity)]
      have e2 : 1 ≤ Real.exp (|2 * Real.pi * n|) * Real.exp (-(2 * Real.pi * n * t)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have := (abs_le.1 (abs_mul (2 * Real.pi * n) t).le).2
        have h4 := le_abs_self (2 * Real.pi * n * t)
        rw [abs_mul _ t, abs_of_pos ht.1] at h4
        nlinarith [abs_nonneg (2 * Real.pi * n), ht.2]
      calc t ^ (k - 2) ≤ t ^ (k - 2) *
            (Real.exp (|2 * Real.pi * n|) * Real.exp (-(2 * Real.pi * n * t))) :=
            le_mul_of_one_le_right e1 e2
        _ = _ := by field_simp
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h2
  linarith

/-- A series of integrable functions whose norms have a summable series of integrals has an
integrable sum. -/
lemma integrable_of_hasSum {μ : Measure ℝ} {F : ℤ → ℝ → ℂ} {G : ℝ → ℂ}
    (h1 : ∀ n, Integrable (F n) μ) (h2 : Summable fun n => ∫ t, ‖F n t‖ ∂μ)
    (h3 : ∀ᵐ t ∂μ, HasSum (fun n => F n t) (G t)) : Integrable G μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (f := fun (s : Finset ℤ) t => ∑ n ∈ s, F n t)
    (fun s => Finset.aestronglyMeasurable_fun_sum s fun n _ => (h1 n).1) h3, ?_⟩
  have e : ∀ n, ∫⁻ t, ‖F n t‖ₑ ∂μ = ENNReal.ofReal (∫ t, ‖F n t‖ ∂μ) := fun n =>
    (ofReal_integral_norm_eq_lintegral_enorm (h1 n)).symm
  calc ∫⁻ t, ‖G t‖ₑ ∂μ ≤ ∫⁻ t, ∑' n, ‖F n t‖ₑ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [h3] with t ht
        rw [← ht.tsum_eq]
        exact enorm_tsum_le_tsum_enorm
    _ = ∑' n, ENNReal.ofReal (∫ t, ‖F n t‖ ∂μ) := by
        rw [lintegral_tsum fun n => (h1 n).1.enorm]
        simp_rw [e]
    _ < ⊤ := h2.tsum_ofReal_lt_top

/-- **Theorem 4.6.** Let `f(z) = ∑ a_n e^{2πinz}` with `a_n = 0` for `n ≤ 0`, on the half-plane
`Im z ≥ Im τ`, and let the series converge absolutely at `τ`. Then for `k > 1`
`(𝓔_k f)(τ) = ∑ a_n σ(k,n) e^{2πinτ}`, and the integral and this series converge absolutely. -/
theorem eichler_eq {k : ℝ} (hk : 1 < k) {a : ℤ → ℂ} (ha : ∀ n ≤ 0, a n = 0) {f : ℂ → ℂ} {τ : ℂ}
    (hf : ∀ z : ℂ, τ.im ≤ z.im → HasSum (fun n : ℤ => a n * exp (2 * Real.pi * I * n * z)) (f z))
    (hs : Summable fun n : ℤ => ‖a n * exp (2 * Real.pi * I * n * τ)‖) :
    (Summable fun n : ℤ => ‖a n * sigma k n * exp (2 * Real.pi * I * n * τ)‖) ∧
    IntegrableOn (fun t : ℝ => f (τ + t * I) * (t * I) ^ ((k : ℂ) - 2) * I) (Ioi 0) ∧
    eichler k f τ = ∑' n : ℤ, a n * sigma k n * exp (2 * Real.pi * I * n * τ) := by
  set m : ℝ → ℝ → ℝ := fun n t => t ^ (k - 2) * Real.exp (-(2 * Real.pi * n * t)) with hm
  set F : ℤ → ℝ → ℂ := fun n t =>
    a n * exp (2 * Real.pi * I * n * τ) * I ^ ((k : ℂ) - 1) * ((m n t : ℝ) : ℂ) with hF
  have hG : 0 < Real.Gamma (k - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hint : ∀ n : ℤ, IntegrableOn (F n) (Ioi 0) := by
    intro n
    rcases le_or_gt n 0 with h | h
    · simp [hF, ha n h]
    · exact (integrableOn_mode hk (by exact_mod_cast h)).ofReal.const_mul _
  have hval : ∀ n : ℤ, ∫ t in Ioi (0 : ℝ), F n t =
      a n * sigma k n * exp (2 * Real.pi * I * n * τ) := by
    intro n
    rcases le_or_gt n 0 with h | h
    · simp [hF, ha n h]
    · have h' : (0 : ℝ) < n := by exact_mod_cast h
      rw [hF, integral_const_mul, integral_complex_ofReal, hm, integral_mode hk h', sigma]
      push_cast
      ring
  have hnorm : ∀ n : ℤ, ∫ t in Ioi (0 : ℝ), ‖F n t‖ ≤
      ‖a n * exp (2 * Real.pi * I * n * τ)‖ *
        (‖I ^ ((k : ℂ) - 1)‖ * ((2 * Real.pi) ^ (1 - k) * Real.Gamma (k - 1))) := by
    intro n
    rcases le_or_gt n 0 with h | h
    · simp [hF, ha n h]
    · have h' : (0 : ℝ) < n := by exact_mod_cast h
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
      have e : ∫ t in Ioi (0 : ℝ), ‖F n t‖ = ‖a n * exp (2 * Real.pi * I * n * τ)‖ *
          ‖I ^ ((k : ℂ) - 1)‖ * ((2 * Real.pi * n) ^ (1 - k) * Real.Gamma (k - 1)) := by
        rw [← integral_mode hk h', ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht : 0 < t := ht
        simp only [hF, norm_mul, norm_real]
        rw [Real.norm_of_nonneg (by positivity)]
      rw [e, mul_assoc]
      have h2 : (2 * Real.pi * n) ^ (1 - k) ≤ (2 * Real.pi) ^ (1 - k) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (le_mul_of_one_le_right (by positivity) h1) (by linarith)
      gcongr
  have hsum : Summable fun n : ℤ => ∫ t in Ioi (0 : ℝ), ‖F n t‖ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) hnorm
      (hs.mul_right _)
  have hterm : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun n => F n t) (f (τ + t * I) * (t * I) ^ ((k : ℂ) - 2) * I) := by
    intro t ht
    have ht : 0 < t := ht
    refine (((hf (τ + t * I) (by simp [ht.le])).mul_right _).mul_right I).congr_fun fun n => ?_
    have h2 := mode_ray k n τ ht
    simp only [hF, hm]
    push_cast at h2 ⊢
    linear_combination -a n * h2
  refine ⟨?_, integrable_of_hasSum hint hsum ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hsum
    rw [← hval n]
    exact norm_integral_le_integral_norm _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hterm t ht
  · have h := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi 0)) hint hsum
    rw [eichler]
    simp_rw [← hval]
    rw [h]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (hterm t ht).tsum_eq.symm

lemma I_cpow_half : I ^ (1 / 2 : ℂ) = exp (Real.pi / 4 * I) := by
  rw [cpow_def_of_ne_zero I_ne_zero, log_I]
  congr 1
  ring

/-- **Corollary 4.7**: `σ(3/2,n) = i^{1/2} (2πn)^{-1/2} Γ(1/2) = e^{iπ/4} / √(2n)`. -/
theorem sigma_three_halves {n : ℝ} (hn : 0 < n) :
    sigma (3 / 2) n = I ^ (1 / 2 : ℂ) * ((2 * Real.pi * n) ^ (-(1 / 2) : ℝ) : ℝ) *
      Real.Gamma (1 / 2) ∧
    sigma (3 / 2) n = exp (Real.pi / 4 * I) / (√(2 * n) : ℝ) := by
  have h1 : sigma (3 / 2) n = I ^ (1 / 2 : ℂ) * ((2 * Real.pi * n) ^ (-(1 / 2) : ℝ) : ℝ) *
      Real.Gamma (1 / 2) := by
    rw [sigma]
    norm_num
  refine ⟨h1, ?_⟩
  rw [h1, I_cpow_half, mul_assoc, div_eq_mul_inv (exp _), ← ofReal_mul, ← ofReal_inv]
  congr 3
  rw [Real.Gamma_one_half_eq, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    show 2 * Real.pi * n = Real.pi * (2 * n) by ring, Real.sqrt_mul Real.pi_pos.le, mul_inv]
  have := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

/-! ### The phase of the symbol -/

lemma norm_sigma {k n : ℝ} (hk : 1 < k) (hn : 0 < n) :
    ‖sigma k n‖ = (2 * Real.pi * n) ^ (1 - k) * Real.Gamma (k - 1) := by
  have hG : 0 < Real.Gamma (k - 1) := Real.Gamma_pos_of_pos (by linarith)
  have h1 : ‖I ^ ((k : ℂ) - 1)‖ = 1 := by
    rw [cpow_def_of_ne_zero I_ne_zero, log_I, norm_exp]
    simp
  rw [sigma, norm_mul, norm_mul, h1, one_mul, norm_real, norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hG.le]

/-- The phase of `σ(k,n)` is `i^{k-1}`. -/
theorem sigma_phase {k n : ℝ} (hk : 1 < k) (hn : 0 < n) :
    sigma k n / ‖sigma k n‖ = I ^ ((k : ℂ) - 1) := by
  have hG : 0 < Real.Gamma (k - 1) := Real.Gamma_pos_of_pos (by linarith)
  have h0 : ((2 * Real.pi * n) ^ (1 - k) * Real.Gamma (k - 1) : ℝ) ≠ 0 := by positivity
  rw [norm_sigma hk hn, div_eq_iff (ofReal_ne_zero.2 h0), sigma]
  push_cast
  ring

lemma exp_pi_div_four_primitive : IsPrimitiveRoot (exp (Real.pi / 4 * I)) 8 := by
  have h := isPrimitiveRoot_exp 8 (by norm_num)
  convert h using 2
  push_cast
  ring

/-- **The last sentence of Theorem 4.10**: the phase of `σ(3/2,n)` is `e^{iπ/4}`, a primitive eighth
root of unity, and it is not the phase `i^{k-1}` of `σ(k,m)` for an integer weight `k ≥ 2`, nor any
other integer power of `i`. -/
theorem sigma_phase_three_halves {n : ℝ} (hn : 0 < n) :
    sigma (3 / 2) n / ‖sigma (3 / 2) n‖ = exp (Real.pi / 4 * I) ∧
    IsPrimitiveRoot (sigma (3 / 2) n / ‖sigma (3 / 2) n‖) 8 ∧
    (∀ k : ℤ, sigma (3 / 2) n / ‖sigma (3 / 2) n‖ ≠ I ^ (k - 1)) ∧
    ∀ k : ℤ, 1 < k → ∀ m : ℝ, 0 < m →
      sigma (3 / 2) n / ‖sigma (3 / 2) n‖ ≠ sigma k m / ‖sigma k m‖ := by
  have h1 : sigma (3 / 2) n / ‖sigma (3 / 2) n‖ = exp (Real.pi / 4 * I) := by
    rw [sigma_phase (by norm_num) hn, ← I_cpow_half]
    norm_num
  have h2 : ∀ k : ℤ, exp (Real.pi / 4 * I) ≠ I ^ (k - 1) := by
    intro k h
    have h3 := exp_pi_div_four_primitive.pow_eq_one_iff_dvd 4
    have h4 : exp (Real.pi / 4 * I) ^ 4 = 1 := by
      rw [h, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      simp [show (I ^ (4 : ℤ)) = 1 by exact_mod_cast I_pow_four]
    exact absurd (h3.1 h4) (by norm_num)
  refine ⟨h1, h1 ▸ exp_pi_div_four_primitive, fun k => h1 ▸ h2 k, fun k hk m hm => ?_⟩
  rw [h1, sigma_phase (by exact_mod_cast hk) hm]
  have h5 := h2 k
  rwa [← cpow_intCast, Int.cast_sub, Int.cast_one] at h5

end ThreeModels
