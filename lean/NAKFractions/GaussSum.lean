/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity": Gauss's summation theorem for
`₂F₁(a,b;c;1)`, which the paper cites, and the second formula of Lemma 3.1.

The proof integrates the binomial series `∑ (a)_n/n! tⁿ = (1-t)^{-a}` against
`t^{b-1}(1-t)^{c-b-1}` on `(0,1)`. The interchange is dominated convergence with the binomial series
of exponent `Re a`, because `|Γ(a+n)| ≤ Γ(Re a + n)`.
-/
import NAKFractions.Binomial
import NAKFractions.Scalars
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

namespace NAKFractions

open Finset MeasureTheory Set Complex Filter

lemma Gamma_add_nat {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Gamma (z + n) = (∏ i ∈ range n, (z + i)) * Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : z + n ≠ 0 := fun h => by
      have := congr_arg re h
      simp at this
      linarith [n.cast_nonneg (α := ℝ)]
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ h, ih, prod_range_succ]
    ring

lemma real_Gamma_add_nat {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Real.Gamma (s + n) = (∏ i ∈ range n, (s + i)) * Real.Gamma s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : s + n ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one h, ih, prod_range_succ]
    ring

/-- `|(a)_n| ≤ (Γ(Re a)/|Γ(a)|) (Re a)_n`. -/
lemma norm_prod_le {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    ‖∏ i ∈ range n, (a + i) / (i + 1)‖ ≤
      Real.Gamma a.re / ‖Gamma a‖ * ∏ i ∈ range n, (a.re + i) / (i + 1) := by
  have h0 : 0 < ‖Gamma a‖ := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos ha)
  have h1 : ‖Gamma (a + n)‖ ≤ Real.Gamma (a.re + n) := by
    have := norm_Gamma_le (s := a + n) (by rw [add_re, natCast_re]; positivity)
    simpa using this
  rw [Gamma_add_nat ha, real_Gamma_add_nat ha, norm_mul] at h1
  have h2 : ‖∏ i ∈ range n, ((i : ℂ) + 1)‖ = ∏ i ∈ range n, ((i : ℝ) + 1) := by
    rw [norm_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [← Nat.cast_succ, norm_natCast]; push_cast; rfl
  have h3 : 0 < ∏ i ∈ range n, ((i : ℝ) + 1) := prod_pos fun i _ => by positivity
  rw [prod_div_distrib, prod_div_distrib, norm_div, h2, ← mul_div_assoc]
  gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  linarith

lemma betaIntegral_eq_Ioo (u v : ℂ) :
    betaIntegral u v = ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1) := by
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

lemma integrableOn_beta {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)) (Ioo 0 1) := by
  have h := betaIntegral_convergent hu hv
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  exact h

lemma norm_beta {u v : ℂ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖(t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)‖ = t ^ (u.re - 1) * (1 - t) ^ (v.re - 1) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, ← ofReal_one, ← ofReal_sub,
    norm_cpow_eq_rpow_re_of_pos (sub_pos.2 ht.2)]
  simp

/-- `∑_n (a)_n/n! B(b+n, c-b) = B(b, c-a-b)`. -/
lemma hasSum_beta {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) :
    HasSum (fun n : ℕ => (∏ i ∈ range n, (a + i) / (i + 1)) * betaIntegral (b + n) (c - b))
      (betaIntegral b (c - a - b)) := by
  have hcb : 0 < (c - b).re := by rw [sub_re]; linarith
  have hd : 0 < (c - a - b).re := by rw [sub_re, sub_re]; linarith
  set C := Real.Gamma a.re / ‖Gamma a‖
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := fun (n : ℕ) (t : ℝ) => (∏ i ∈ range n, (a + i) / (i + 1)) *
      ((t : ℂ) ^ (b + n - 1) * (1 - (t : ℂ)) ^ (c - b - 1)))
    (f := fun t : ℝ => (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - a - b - 1))
    (fun n t => C * (t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1)) *
      ((∏ i ∈ range n, (a.re + i) / (i + 1)) * t ^ n)) ?_ ?_ ?_ ?_ ?_
  · rw [betaIntegral_eq_Ioo]
    convert key using 2 with n
    rw [betaIntegral_eq_Ioo, ← integral_const_mul]
  · intro n
    exact ((integrableOn_beta (u := b + n)
      (by rw [add_re, natCast_re]; positivity) hcb).const_mul _).1
  · intro n
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    rw [norm_mul, norm_beta ht, show (b + n).re - 1 = b.re - 1 + n by simp; ring,
      Real.rpow_add ht.1, Real.rpow_natCast]
    have h1 : 0 ≤ t ^ (b.re - 1) := Real.rpow_nonneg ht.1.le _
    have h2 : 0 ≤ (1 - t) ^ ((c - b).re - 1) := Real.rpow_nonneg (sub_pos.2 ht.2).le _
    have h3 : 0 ≤ t ^ n := pow_nonneg ht.1.le _
    calc _ ≤ (C * ∏ i ∈ range n, (a.re + i) / (i + 1)) *
          (t ^ (b.re - 1) * t ^ n * (1 - t) ^ ((c - b).re - 1)) := by
          gcongr
          exact norm_prod_le ha n
      _ = _ := by ring
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    exact ((hasSum_binomial_real a.re (by rw [abs_of_pos ht.1]; exact ht.2)).summable).mul_left _
  · have h1 : IntegrableOn (fun t : ℝ => C * (t ^ (b.re - 1) * (1 - t) ^ ((c - a - b).re - 1)))
        (Ioo 0 1) :=
      (IntegrableOn.congr_fun (integrableOn_beta hb hd).norm (fun t ht => norm_beta ht)
        measurableSet_Ioo).const_mul C
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioo
    have h2 := (hasSum_binomial_real a.re (by rw [abs_of_pos ht.1]; exact ht.2)).tsum_eq
    simp only
    rw [tsum_mul_left, h2, one_div, ← Real.rpow_neg (sub_pos.2 ht.2).le, mul_assoc, mul_assoc,
      ← Real.rpow_add (sub_pos.2 ht.2)]
    congr 3
    simp; ring
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    have h1 := (hasSum_binomial a (z := (t : ℂ))
      (by rw [norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2)).mul_left
      ((t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1))
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have ht1 : (1 - t : ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub]; exact_mod_cast (sub_pos.2 ht.2).ne'
    convert h1 using 1
    · ext n
      rw [show b + n - 1 = b - 1 + n by ring, cpow_add _ _ ht0, cpow_natCast]
      ring
    · rw [one_div, ← cpow_neg, mul_assoc, ← cpow_add _ _ ht1]
      congr 2; ring

lemma ascPochhammer_eval_eq (z : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval z = ∏ i ∈ range n, (z + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]

/-- **Gauss's summation theorem**, `₂F₁(a,b;c;1) = Γ(c)Γ(c-a-b)/(Γ(c-a)Γ(c-b))`, for `Re a > 0`,
`Re b > 0` and `Re(c-a-b) > 0`. The paper cites it as DLMF 15.4.20. -/
theorem gauss_sum {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) :
    ₂F₁ a b c (1 : ℂ) = Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) := by
  have hcb : 0 < (c - b).re := by rw [sub_re]; linarith
  have hca : 0 < (c - a).re := by rw [sub_re]; linarith
  have hd : 0 < (c - a - b).re := by rw [sub_re, sub_re]; linarith
  have hc0 : 0 < c.re := by linarith
  have nb := Gamma_ne_zero_of_re_pos hb
  have nc := Gamma_ne_zero_of_re_pos hc0
  have ncb := Gamma_ne_zero_of_re_pos hcb
  have h := (hasSum_beta ha hb hc).mul_left (Gamma c / (Gamma b * Gamma (c - b)))
  have h1 : ₂F₁ a b c (1 : ℂ) = Gamma c / (Gamma b * Gamma (c - b)) *
      betaIntegral b (c - a - b) := by
    rw [ordinaryHypergeometric_eq_tsum, ← h.tsum_eq]
    refine tsum_congr fun n => ?_
    have hbn : 0 < (b + n).re := by rw [add_re, natCast_re]; positivity
    have hcn : 0 < (c + n).re := by rw [add_re, natCast_re]; positivity
    have ncn := Gamma_ne_zero_of_re_pos hcn
    rw [betaIntegral_eq_Gamma_mul_div _ _ hbn hcb, show b + n + (c - b) = c + n by ring,
      Gamma_add_nat hb, Gamma_add_nat hc0, prod_div_distrib, ascPochhammer_eval_eq,
      ascPochhammer_eval_eq, ascPochhammer_eval_eq]
    have h2 : ∏ i ∈ range n, ((i : ℂ) + 1) = (n.factorial : ℂ) := by
      rw [← prod_range_add_one_eq_factorial]; push_cast; rfl
    rw [Gamma_add_nat hc0] at ncn
    have h3 := left_ne_zero_of_mul ncn
    have h4 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [h2, one_pow, smul_eq_mul, mul_one]
    field_simp
  rw [h1, betaIntegral_eq_Gamma_mul_div _ _ hb hd, show b + (c - a - b) = c - a by ring]
  field_simp

/-- **Lemma 3.1**, equation (12):
`c^raw(ξ) = ₂F₁(3/4 + iξ, 3/4 - iξ; 7/4 + iξ; 1)/(3/4 + iξ)`. -/
theorem craw_eq_hypergeometric (ξ : ℝ) :
    craw ξ = 1 / (3 / 4 + I * ξ) *
      ₂F₁ (3 / 4 + I * ξ : ℂ) (3 / 4 - I * ξ) (7 / 4 + I * ξ) (1 : ℂ) := by
  rw [gauss_sum (by simp) (by simp) (by simp; norm_num), craw,
    show (7 / 4 + I * ξ - (3 / 4 + I * ξ) - (3 / 4 - I * ξ) : ℂ) = 1 / 4 + I * ξ by ring,
    show (7 / 4 + I * ξ - (3 / 4 + I * ξ) : ℂ) = 1 by ring,
    show (7 / 4 + I * ξ - (3 / 4 - I * ξ) : ℂ) = 1 + 2 * I * ξ by ring,
    show (7 / 4 + I * ξ : ℂ) = 3 / 4 + I * ξ + 1 by ring, Gamma_one, one_mul]
  have h : (3 / 4 + I * ξ : ℂ) ≠ 0 := fun h => by
    have := congr_arg re h; simp at this
  rw [Gamma_add_one _ h, ← mul_div_assoc, mul_assoc (3 / 4 + I * ξ : ℂ),
    one_div (3 / 4 + I * ξ : ℂ), inv_mul_cancel_left₀ h]

end NAKFractions
