/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity": the integrals behind the fractions
on the A-axis and the K-axis.

`hypI s l x = ∫₀^∞ e^{-xφ} (tanh φ)^s (sech φ)^l dφ`. Integration by parts gives the recurrence
`s I_{s-1} = x I_s + (s + l) I_{s+1}` (`hypI_rec`) and `x I_0 + l I_1 = 1` (`hypI_zero`), so these
integrals are solutions of the recurrences of the fractions. `summable_sq` is the estimate that
`tendsto_approx_of_rec` needs.
-/
import NAKFractions.Convergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace NAKFractions

open Finset Filter Topology MeasureTheory Set

/-! ### Real hyperbolic functions -/

lemma tanh_pos {φ : ℝ} (h : 0 < φ) : 0 < Real.tanh φ := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 h) (Real.cosh_pos φ)

lemma one_sub_tanh_sq (φ : ℝ) : 1 - Real.tanh φ ^ 2 = (Real.cosh φ ^ 2)⁻¹ := by
  have h := (Real.cosh_pos φ).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith [Real.cosh_sq φ]

lemma hasDerivAt_tanh (φ : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh φ ^ 2) φ := by
  have h := (Real.cosh_pos φ).ne'
  have h1 := (Real.hasDerivAt_sinh φ).div (Real.hasDerivAt_cosh φ) h
  have h2 : Real.tanh = fun φ => Real.sinh φ / Real.cosh φ :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [one_sub_tanh_sq, h2]
  refine h1.congr_deriv ?_
  field_simp
  linarith [Real.cosh_sq φ]

lemma continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun φ => (hasDerivAt_tanh φ).continuousAt

/-! ### The integrand -/

/-- `e^{-xφ} (tanh φ)^s (sech φ)^l`. -/
noncomputable def hyp (s l x : ℂ) (φ : ℝ) : ℂ :=
  Complex.exp (-x * φ) * (Real.tanh φ : ℂ) ^ s * (Real.cosh φ : ℂ) ^ (-l)

/-- `I_s = ∫₀^∞ e^{-xφ} (tanh φ)^s (sech φ)^l dφ`. -/
noncomputable def hypI (s l x : ℂ) : ℂ := ∫ φ in Ioi (0 : ℝ), hyp s l x φ

variable {s l x : ℂ}

lemma norm_hyp {φ : ℝ} (h : 0 < φ) : ‖hyp s l x φ‖ =
    Real.exp (-x.re * φ) * (Real.tanh φ ^ s.re * Real.cosh φ ^ (-l.re)) := by
  rw [hyp, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos (tanh_pos h),
    Complex.norm_cpow_eq_rpow_re_of_pos (Real.cosh_pos φ), mul_assoc]
  simp

lemma tanh_mul_cosh_le {σ m φ : ℝ} (hφ : 0 < φ) (hm : 0 ≤ m) (h : 0 ≤ σ + m) :
    Real.tanh φ ^ σ * Real.cosh φ ^ (-m) ≤ φ ^ min σ 0 := by
  have hc := Real.cosh_pos φ
  have hc1 := Real.one_le_cosh φ
  have ht := tanh_pos hφ
  rcases le_or_gt 0 σ with hσ | hσ
  · rw [min_eq_right hσ, Real.rpow_zero]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hc.le _)
      (Real.rpow_le_one ht.le (Real.tanh_lt_one φ).le hσ)).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith))
  · rw [min_eq_left hσ.le]
    have h1 : φ / Real.cosh φ ≤ Real.tanh φ := by
      rw [Real.tanh_eq_sinh_div_cosh]
      gcongr
      exact Real.self_le_sinh_iff.2 hφ.le
    have h2 : Real.tanh φ ^ σ ≤ (φ / Real.cosh φ) ^ σ :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 hσ.le
    calc Real.tanh φ ^ σ * Real.cosh φ ^ (-m)
        ≤ (φ / Real.cosh φ) ^ σ * Real.cosh φ ^ (-m) := by gcongr
      _ = φ ^ σ * Real.cosh φ ^ (-(σ + m)) := by
          rw [Real.div_rpow hφ.le hc.le, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hc]
          congr 2; ring
      _ ≤ φ ^ σ * 1 := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith)
      _ = φ ^ σ := mul_one _

lemma continuousOn_hyp : ContinuousOn (hyp s l x) (Ioi 0) := by
  intro φ hφ
  have h1 : ContinuousAt (fun φ : ℝ => (Real.tanh φ : ℂ) ^ s) φ :=
    (Complex.continuousAt_ofReal_cpow_const _ s (Or.inr (tanh_pos hφ).ne')).comp
      continuous_tanh.continuousAt
  have h2 : ContinuousAt (fun φ : ℝ => (Real.cosh φ : ℂ) ^ (-l)) φ :=
    (Complex.continuousAt_ofReal_cpow_const _ (-l) (Or.inr (Real.cosh_pos φ).ne')).comp
      Real.continuous_cosh.continuousAt
  have h3 : ContinuousAt (fun φ : ℝ => Complex.exp (-x * φ)) φ := by fun_prop
  exact ((h3.mul h1).mul h2).continuousWithinAt

lemma integrableOn_rpow_mul_exp {σ ρ : ℝ} (hσ : -1 < σ) (hρ : 0 < ρ) :
    IntegrableOn (fun φ : ℝ => φ ^ σ * Real.exp (-ρ * φ)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow hσ one_pos hρ

lemma integrableOn_hyp (hx : 0 < x.re) (hs : -1 < s.re) (hl : 0 ≤ l.re) (hsl : 0 ≤ s.re + l.re) :
    IntegrableOn (hyp s l x) (Ioi 0) := by
  have h1 : -1 < min s.re 0 := lt_min hs (by norm_num)
  refine (integrableOn_rpow_mul_exp h1 hx).mono'
    (continuousOn_hyp.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with φ hφ
  rw [norm_hyp hφ, mul_comm]
  gcongr
  exact tanh_mul_cosh_le hφ hl hsl

lemma integrableOn_exp_tanh_cosh {σ m ρ : ℝ} (hρ : 0 < ρ) (hσ : -1 < σ) (hm : 0 ≤ m)
    (h : 0 ≤ σ + m) : IntegrableOn
      (fun φ => Real.exp (-ρ * φ) * (Real.tanh φ ^ σ * Real.cosh φ ^ (-m))) (Ioi 0) := by
  have h1 : IntegrableOn (hyp σ m ρ) (Ioi 0) :=
    integrableOn_hyp (by simpa) (by simpa) (by simpa) (by simpa)
  refine IntegrableOn.congr_fun h1.norm (fun φ hφ => ?_) measurableSet_Ioi
  rw [norm_hyp hφ]
  simp

lemma norm_hypI_le : ‖hypI s l x‖ ≤ ∫ φ in Ioi (0 : ℝ),
    Real.exp (-x.re * φ) * (Real.tanh φ ^ s.re * Real.cosh φ ^ (-l.re)) := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  exact setIntegral_congr_fun measurableSet_Ioi fun φ hφ => norm_hyp hφ

/-! ### The recurrence -/

lemma hasDerivAt_cosh_cpow (φ : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun φ : ℝ => (Real.cosh φ : ℂ) ^ (-l))
      (-l * (Real.tanh φ : ℂ) * (Real.cosh φ : ℂ) ^ (-l)) φ := by
  have hc := (Real.cosh_pos φ).ne'
  have hc' : (Real.cosh φ : ℂ) ≠ 0 := by exact_mod_cast hc
  have h := (hasDerivAt_ofReal_cpow_const hc (neg_ne_zero.2 hl)).scomp φ (Real.hasDerivAt_cosh φ)
  refine h.congr_deriv ?_
  rw [Complex.cpow_sub _ _ hc', Complex.cpow_one, Real.tanh_eq_sinh_div_cosh, Complex.real_smul]
  push_cast
  field_simp

lemma hasDerivAt_tanh_cpow {φ : ℝ} (hφ : 0 < φ) (hs : s ≠ 0) :
    HasDerivAt (fun φ : ℝ => (Real.tanh φ : ℂ) ^ s)
      (s * (Real.tanh φ : ℂ) ^ (s - 1) - s * (Real.tanh φ : ℂ) ^ (s + 1)) φ := by
  have ht := (tanh_pos hφ).ne'
  have ht' : (Real.tanh φ : ℂ) ≠ 0 := by exact_mod_cast ht
  have h := (hasDerivAt_ofReal_cpow_const ht hs).scomp φ (hasDerivAt_tanh φ)
  refine h.congr_deriv ?_
  rw [Complex.cpow_sub _ _ ht', Complex.cpow_add _ _ ht', Complex.cpow_one, Complex.real_smul]
  push_cast
  field_simp

lemma hasDerivAt_exp_mul (φ : ℝ) :
    HasDerivAt (fun φ : ℝ => Complex.exp (-x * φ)) (Complex.exp (-x * φ) * -x) φ := by
  have := ((Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (-x)).cexp
  simpa using! this

lemma tendsto_hyp_atTop (hx : 0 < x.re) (hl : 0 ≤ l.re) (hsl : 0 ≤ s.re + l.re) :
    Tendsto (hyp s l x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun φ : ℝ => Real.exp (-x.re * φ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 1] with φ hφ
  have hφ0 : 0 < φ := by linarith
  rw [norm_hyp hφ0]
  refine mul_le_of_le_one_right (Real.exp_nonneg _) ((tanh_mul_cosh_le hφ0 hl hsl).trans ?_)
  exact Real.rpow_le_one_of_one_le_of_nonpos hφ (min_le_right _ _)

/-- `s I_{s-1} = x I_s + (s + l) I_{s+1}` for `Re s > 0`. -/
theorem hypI_rec (hx : 0 < x.re) (hs : 0 < s.re) (hl : 0 < l.re) (hsl : 1 ≤ s.re + l.re) :
    s * hypI (s - 1) l x = x * hypI s l x + (s + l) * hypI (s + 1) l x := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hl0 : l ≠ 0 := fun h => by simp [h] at hl
  have i1 : IntegrableOn (hyp (s - 1) l x) (Ioi 0) :=
    integrableOn_hyp hx (by simp; linarith) hl.le (by simp; linarith)
  have i2 : IntegrableOn (hyp s l x) (Ioi 0) :=
    integrableOn_hyp hx (by linarith) hl.le (by linarith)
  have i3 : IntegrableOn (hyp (s + 1) l x) (Ioi 0) :=
    integrableOn_hyp hx (by simp; linarith) hl.le (by simp; linarith)
  have hd : ∀ φ ∈ Ioi (0 : ℝ), HasDerivAt (hyp s l x)
      (s * hyp (s - 1) l x φ - x * hyp s l x φ - (s + l) * hyp (s + 1) l x φ) φ := by
    intro φ hφ
    have ht' : (Real.tanh φ : ℂ) ≠ 0 := by exact_mod_cast (tanh_pos hφ).ne'
    refine (((hasDerivAt_exp_mul φ).mul (hasDerivAt_tanh_cpow hφ hs0)).mul
      (hasDerivAt_cosh_cpow φ hl0)).congr_deriv ?_
    simp only [hyp, Complex.cpow_add _ _ ht', Complex.cpow_one, Pi.mul_apply]
    ring
  have h0 : hyp s l x 0 = 0 := by simp [hyp, Complex.zero_cpow hs0]
  have hc : ContinuousWithinAt (hyp s l x) (Ici 0) 0 := by
    have h1 : ContinuousAt (fun φ : ℝ => (Real.tanh φ : ℂ) ^ s) 0 :=
      (Complex.continuousAt_ofReal_cpow_const _ s (Or.inl hs)).comp continuous_tanh.continuousAt
    have h2 : ContinuousAt (fun φ : ℝ => (Real.cosh φ : ℂ) ^ (-l)) 0 :=
      (Complex.continuousAt_ofReal_cpow_const _ (-l) (Or.inr (Real.cosh_pos _).ne')).comp
        Real.continuous_cosh.continuousAt
    have h3 : ContinuousAt (fun φ : ℝ => Complex.exp (-x * φ)) 0 := by fun_prop
    exact ((h3.mul h1).mul h2).continuousWithinAt
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hc hd
    (((i1.const_mul s).sub' (i2.const_mul x)).sub' (i3.const_mul (s + l)))
    (tendsto_hyp_atTop hx hl.le (by linarith))
  rw [h0, sub_zero, integral_sub ((i1.const_mul s).sub' (i2.const_mul x)) (i3.const_mul (s + l)),
    integral_sub (i1.const_mul s) (i2.const_mul x), integral_const_mul, integral_const_mul,
    integral_const_mul] at key
  rw [hypI, hypI, hypI]
  linear_combination key

/-- `x I_0 + l I_1 = 1`. -/
theorem hypI_zero (hx : 0 < x.re) (hl : 0 < l.re) : x * hypI 0 l x + l * hypI 1 l x = 1 := by
  have hl0 : l ≠ 0 := fun h => by simp [h] at hl
  have i2 : IntegrableOn (hyp 0 l x) (Ioi 0) :=
    integrableOn_hyp hx (by simp) hl.le (by simp [hl.le])
  have i3 : IntegrableOn (hyp 1 l x) (Ioi 0) :=
    integrableOn_hyp hx (by simp) hl.le (by simp; linarith)
  have hd : ∀ φ ∈ Ici (0 : ℝ), HasDerivAt (hyp 0 l x)
      (-x * hyp 0 l x φ - l * hyp 1 l x φ) φ := by
    intro φ hφ
    have h1 : hyp 0 l x = fun φ : ℝ => Complex.exp (-x * φ) * (Real.cosh φ : ℂ) ^ (-l) := by
      ext φ; simp [hyp]
    rw [h1]
    refine ((hasDerivAt_exp_mul φ).mul (hasDerivAt_cosh_cpow φ hl0)).congr_deriv ?_
    simp only [hyp, Complex.cpow_one]
    ring
  have h0 : hyp 0 l x 0 = 1 := by simp [hyp]
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((i2.const_mul (-x)).sub (i3.const_mul l))
    (tendsto_hyp_atTop hx hl.le (by simp [hl.le]))
  rw [h0, integral_sub (i2.const_mul (-x)) (i3.const_mul l), integral_const_mul,
    integral_const_mul] at key
  rw [hypI, hypI]
  linear_combination -key

/-! ### Square summability -/

/-- Cauchy–Schwarz for the weight `e^{-ρφ}` on `(0, ∞)`. -/
lemma sq_integral_exp_le {ρ : ℝ} (hρ : 0 < ρ) {h : ℝ → ℝ}
    (h1 : IntegrableOn (fun φ => Real.exp (-ρ * φ) * h φ) (Ioi 0))
    (h2 : IntegrableOn (fun φ => Real.exp (-ρ * φ) * h φ ^ 2) (Ioi 0)) :
    (∫ φ in Ioi (0 : ℝ), Real.exp (-ρ * φ) * h φ) ^ 2 ≤
      1 / ρ * ∫ φ in Ioi (0 : ℝ), Real.exp (-ρ * φ) * h φ ^ 2 := by
  set A := ∫ φ in Ioi (0 : ℝ), Real.exp (-ρ * φ) * h φ
  have h0 : IntegrableOn (fun φ => Real.exp (-ρ * φ)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h3 : ∫ φ in Ioi (0 : ℝ), Real.exp (-ρ * φ) = 1 / ρ := by
    rw [integral_exp_mul_Ioi (by linarith)]; simp
  have h4 : 0 ≤ ∫ φ in Ioi (0 : ℝ), Real.exp (-ρ * φ) * (h φ - ρ * A) ^ 2 :=
    integral_nonneg fun φ => by positivity
  have h5 : ∀ φ : ℝ, Real.exp (-ρ * φ) * (h φ - ρ * A) ^ 2 =
      Real.exp (-ρ * φ) * h φ ^ 2 - 2 * ρ * A * (Real.exp (-ρ * φ) * h φ) +
        (ρ * A) ^ 2 * Real.exp (-ρ * φ) := fun φ => by ring
  simp_rw [h5] at h4
  rw [integral_add (h2.sub' (h1.const_mul _)) (h0.const_mul _),
    integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const_mul, h3] at h4
  have h6 : (ρ * A) ^ 2 * (1 / ρ) = ρ * A ^ 2 := by field_simp
  rw [h6] at h4
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hρ]
  linarith

/-- If `∑ w_k h_k² ≤ C` on `(0, ∞)` and `|J_k| ≤ ∫ e^{-ρφ} h_k`, then `∑ w_k |J_k|² ≤ C/ρ²`. -/
theorem summable_sq {ρ C : ℝ} (hρ : 0 < ρ) {h : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {J : ℕ → ℂ}
    (hw : ∀ k, 0 ≤ w k)
    (h1 : ∀ k, IntegrableOn (fun φ => Real.exp (-ρ * φ) * h k φ) (Ioi 0))
    (h2 : ∀ k, IntegrableOn (fun φ => Real.exp (-ρ * φ) * h k φ ^ 2) (Ioi 0))
    (hC : ∀ N, ∀ φ, 0 < φ → ∑ k ∈ Finset.range N, w k * h k φ ^ 2 ≤ C)
    (hJ : ∀ k, ‖J k‖ ≤ ∫ φ in Ioi (0 : ℝ), Real.exp (-ρ * φ) * h k φ) :
    Summable fun k => w k * ‖J k‖ ^ 2 := by
  have h0 : IntegrableOn (fun φ => Real.exp (-ρ * φ)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine summable_of_sum_range_le (c := 1 / ρ * (C * (1 / ρ)))
    (fun k => mul_nonneg (hw k) (sq_nonneg _)) fun N => ?_
  have h3 : ∀ k ∈ Finset.range N, w k * ‖J k‖ ^ 2 ≤
      1 / ρ * ∫ φ in Ioi (0 : ℝ), w k * (Real.exp (-ρ * φ) * h k φ ^ 2) := by
    intro k _
    have h4 : ‖J k‖ ^ 2 ≤ 1 / ρ * ∫ φ in Ioi (0 : ℝ), Real.exp (-ρ * φ) * h k φ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hJ k) 2).trans (sq_integral_exp_le hρ (h1 k) (h2 k))
    rw [integral_const_mul]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h4 (hw k)
      _ = _ := by ring
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ => (h2 k).const_mul (w k)]
  gcongr
  have h5 : ∫ φ in Ioi (0 : ℝ), Real.exp (-ρ * φ) = 1 / ρ := by
    rw [integral_exp_mul_Ioi (by linarith)]; simp
  rw [← h5, ← integral_const_mul]
  refine setIntegral_mono_on (integrable_finsetSum _ fun k _ => (h2 k).const_mul (w k))
    (h0.const_mul C) measurableSet_Ioi fun φ hφ => ?_
  have h6 : ∑ k ∈ Finset.range N, w k * (Real.exp (-ρ * φ) * h k φ ^ 2) =
      (∑ k ∈ Finset.range N, w k * h k φ ^ 2) * Real.exp (-ρ * φ) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h6]
  exact mul_le_mul_of_nonneg_right (hC N φ hφ) (Real.exp_nonneg _)

end NAKFractions
