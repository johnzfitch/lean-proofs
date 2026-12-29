/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Section 3.2, towards equation (13):
the hypergeometric series `₂F₁(a,b;c;z)` for `|z| < 1` and its contiguous relations.

The relations are proved by comparing coefficients. `hyper_rec` is the relation
`F(a,b;c) = F(a,b+1;c+1) - (a(c-b)/(c(c+1))) z F(a+1,b+1;c+2)` that produces the coefficients (14).
`hyper_deriv_one` and `hyper_deriv_two` express the derivatives of `F(a,b;c)` and `F(a,b+1;c+1)` by
these two functions. All parameters are complex, `c` is not one of `0, -1, -2, …`.
-/
import NAKFractions.GaussSum
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace NAKFractions

open Finset Filter Topology Complex

/-- The coefficients `(a)_k (b)_k/((c)_k k!)` of the hypergeometric series. -/
noncomputable def hyperC (a b c : ℂ) (k : ℕ) : ℂ :=
  (∏ i ∈ range k, (a + i)) * (∏ i ∈ range k, (b + i)) /
    ((∏ i ∈ range k, (c + i)) * k.factorial)

@[simp] lemma hyperC_zero (a b c : ℂ) : hyperC a b c 0 = 1 := by simp [hyperC]

lemma hyperC_symm (a b c : ℂ) (k : ℕ) : hyperC a b c k = hyperC b a c k := by
  rw [hyperC, hyperC, mul_comm (∏ i ∈ range k, (a + i))]

lemma hyperSeries_apply (a b c z : ℂ) (k : ℕ) :
    (ordinaryHypergeometricSeries ℂ a b c k fun _ => z) = hyperC a b c k * z ^ k := by
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, hyperC, ascPochhammer_eval_eq,
    ascPochhammer_eval_eq, ascPochhammer_eval_eq]
  congr 1
  rw [div_eq_mul_inv, mul_inv]; ring

lemma one_le_radius (a b c : ℂ) : 1 ≤ (ordinaryHypergeometricSeries ℂ a b c).radius := by
  by_cases h : ∀ k : ℕ, (k : ℂ) ≠ -a ∧ (k : ℂ) ≠ -b ∧ (k : ℂ) ≠ -c
  · rw [ordinaryHypergeometricSeries_radius_eq_one ℂ a b c h]
  · push Not at h
    obtain ⟨k, hk⟩ := h
    have : (ordinaryHypergeometricSeries ℂ a b c).radius = ⊤ := by
      by_cases h1 : (k : ℂ) = -a
      · rw [show a = -(k : ℂ) by rw [h1, neg_neg]]
        exact ordinaryHypergeometric_radius_top_of_neg_nat₁ ℂ b c
      by_cases h2 : (k : ℂ) = -b
      · rw [show b = -(k : ℂ) by rw [h2, neg_neg]]
        exact ordinaryHypergeometric_radius_top_of_neg_nat₂ ℂ a c
      rw [show c = -(k : ℂ) by rw [hk h1 h2, neg_neg]]
      exact ordinaryHypergeometric_radius_top_of_neg_nat₃ ℂ a b
    rw [this]; exact le_top

lemma hyper_ball (a b c : ℂ) :
    HasFPowerSeriesOnBall (₂F₁ a b c : ℂ → ℂ) (ordinaryHypergeometricSeries ℂ a b c) 0 1 :=
  ((ordinaryHypergeometricSeries ℂ a b c).hasFPowerSeriesOnBall
    (lt_of_lt_of_le one_pos (one_le_radius a b c))).mono one_pos (one_le_radius a b c)

lemma mem_unit_ball {z : ℂ} : z ∈ Metric.eball (0 : ℂ) 1 ↔ ‖z‖ < 1 := by
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]

/-- `₂F₁(a,b;c;z) = ∑ (a)_k (b)_k/((c)_k k!) z^k` for `|z| < 1`. -/
lemma hasSum_hyper (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => hyperC a b c k * z ^ k) (₂F₁ a b c z) := by
  have := (hyper_ball a b c).hasSum (mem_unit_ball.2 hz)
  simpa only [zero_add, hyperSeries_apply] using this

lemma differentiableOn_hyper (a b c : ℂ) :
    DifferentiableOn ℂ (₂F₁ a b c : ℂ → ℂ) (Metric.ball 0 1) := by
  have := (hyper_ball a b c).differentiableOn
  rwa [show Metric.eball (0 : ℂ) 1 = Metric.ball 0 1 by
    ext z; rw [mem_unit_ball, mem_ball_zero_iff]] at this

/-- `z F'(z) = ∑ (k+1) f_{k+1} z^{k+1}`. -/
lemma hasSum_hyper_deriv (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (k + 1) * hyperC a b c (k + 1) * z ^ (k + 1))
      (z * deriv (₂F₁ a b c : ℂ → ℂ) z) := by
  have h1 := (hyper_ball a b c).fderiv.hasSum (mem_unit_ball.2 hz)
  have h2 := h1.mapL (ContinuousLinearMap.apply ℂ ℂ z)
  simp only [ContinuousLinearMap.apply_apply, zero_add,
    FormalMultilinearSeries.derivSeries_apply_diag] at h2
  have e : fderiv ℂ (₂F₁ a b c : ℂ → ℂ) z z = z * deriv (₂F₁ a b c : ℂ → ℂ) z := by
    rw [fderiv_eq_smul_deriv, smul_eq_mul]
  rw [e] at h2
  refine h2.congr_fun fun k => ?_
  rw [hyperSeries_apply, nsmul_eq_mul]
  push_cast; ring

/-! ### Contiguous relations -/

section Relations

variable {a b c : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
include hc

lemma add_nat_ne (k : ℕ) : c + k ≠ 0 := fun h => hc k (by linear_combination h)

lemma prod_ne (k : ℕ) : ∏ i ∈ range k, (c + i) ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => add_nat_ne hc i

omit hc in
lemma prod_shift (a : ℂ) (k : ℕ) :
    ∏ i ∈ range (k + 1), (a + i) = a * ∏ i ∈ range k, (a + 1 + i) := by
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp
  · exact prod_congr rfl fun i _ => by push_cast; ring

/-- `f_{k+1} (k+1)(c+k) = (a+k)(b+k) f_k`. -/
lemma hyperC_succ (k : ℕ) :
    hyperC a b c (k + 1) = (a + k) * (b + k) / ((c + k) * (k + 1)) * hyperC a b c k := by
  have h1 := add_nat_ne hc k
  have h2 := prod_ne hc k
  have h3 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h4 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [hyperC, hyperC, prod_range_succ, prod_range_succ, prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- `b (c+k) g_k = c (b+k) f_k` for the coefficients `g_k` of `F(a,b+1;c+1)`. -/
lemma hyperC_shift (k : ℕ) :
    b * (c + k) * hyperC a (b + 1) (c + 1) k = c * (b + k) * hyperC a b c k := by
  have h1 := add_nat_ne hc k
  have h2 := prod_ne hc k
  have h3 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have e1 := prod_shift b k
  have e2 := prod_shift c k
  rw [prod_range_succ] at e1 e2
  have h5 : ∏ i ∈ range k, (c + 1 + i) ≠ 0 := by
    intro h
    rw [h, mul_zero] at e2
    exact mul_ne_zero h2 h1 e2
  rw [hyperC, hyperC, mul_div_assoc', mul_div_assoc', div_eq_div_iff (mul_ne_zero h5 h3)
    (mul_ne_zero h2 h3)]
  linear_combination (-(c + k) * (∏ i ∈ range k, (c + i)) * (∏ i ∈ range k, (a + i)) *
    k.factorial) * e1 + (∏ i ∈ range k, (b + i)) * (b + k) * (∏ i ∈ range k, (a + i)) *
    k.factorial * e2

/-- The relation behind the coefficients (14), for the coefficients of the series. -/
lemma hyperC_rec (k : ℕ) : hyperC a b c (k + 1) = hyperC a (b + 1) (c + 1) (k + 1) -
    a * (c - b) / (c * (c + 1)) * hyperC (a + 1) (b + 1) (c + 2) k := by
  have h0 : c ≠ 0 := by simpa using add_nat_ne hc 0
  have h1 : c + 1 ≠ 0 := by simpa using add_nat_ne hc 1
  have h2 : c + 1 + k ≠ 0 := by
    have := add_nat_ne hc (k + 1)
    push_cast at this
    rwa [add_assoc, add_comm (1 : ℂ)]
  have h3 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h4 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have h5 : ∏ i ∈ range k, (c + 1 + i) ≠ 0 := by
    have := prod_ne hc (k + 1)
    rw [prod_shift] at this
    exact right_ne_zero_of_mul this
  have e : ∏ i ∈ range k, (c + 2 + i) = (∏ i ∈ range k, (c + 1 + i)) * (c + 1 + k) / (c + 1) := by
    have := prod_shift (c + 1) k
    rw [prod_range_succ, show c + 1 + 1 = c + 2 by ring] at this
    rw [this]; field_simp
  rw [hyperC, hyperC, hyperC, prod_shift a, prod_shift b, prod_shift c, e,
    prod_range_succ (fun i : ℕ => b + 1 + (i : ℂ)), prod_range_succ (fun i : ℕ => c + 1 + (i : ℂ)),
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- `F(a,b;c) = F(a,b+1;c+1) - (a(c-b)/(c(c+1))) z F(a+1,b+1;c+2)` for `|z| < 1`. -/
theorem hyper_rec {z : ℂ} (hz : ‖z‖ < 1) : ₂F₁ a b c z =
    ₂F₁ a (b + 1) (c + 1) z - a * (c - b) / (c * (c + 1)) * z * ₂F₁ (a + 1) (b + 1) (c + 2) z := by
  have h1 := (hasSum_nat_add_iff' 1).2 (hasSum_hyper a b c hz)
  have h2 := (hasSum_nat_add_iff' 1).2 (hasSum_hyper a (b + 1) (c + 1) hz)
  have h3 := (hasSum_hyper (a + 1) (b + 1) (c + 2) hz).mul_left (a * (c - b) / (c * (c + 1)) * z)
  simp only [sum_range_one, hyperC_zero, pow_zero, mul_one] at h1 h2
  have h4 := h1.unique ((h2.sub h3).congr_fun fun k => by
    rw [hyperC_rec hc]; ring)
  linear_combination h4

/-- `b (c F₁ + z F₁') = c (b F₀ + z F₀')` for `F₀ = F(a,b;c)`, `F₁ = F(a,b+1;c+1)`, `|z| < 1`. -/
theorem hyper_deriv_one {z : ℂ} (hz : ‖z‖ < 1) :
    b * (c * ₂F₁ a (b + 1) (c + 1) z + z * deriv (₂F₁ a (b + 1) (c + 1) : ℂ → ℂ) z) =
      c * (b * ₂F₁ a b c z + z * deriv (₂F₁ a b c : ℂ → ℂ) z) := by
  have h1 := (hasSum_nat_add_iff' 1).2 (hasSum_hyper a b c hz)
  have h2 := (hasSum_nat_add_iff' 1).2 (hasSum_hyper a (b + 1) (c + 1) hz)
  simp only [sum_range_one, hyperC_zero, pow_zero, mul_one] at h1 h2
  have h3 := ((h2.mul_left c).add (hasSum_hyper_deriv a (b + 1) (c + 1) hz)).mul_left b
  have h4 := ((h1.mul_left b).add (hasSum_hyper_deriv a b c hz)).mul_left c
  have h5 := h3.unique (h4.congr_fun fun k => by
    have := hyperC_shift (a := a) (b := b) hc (k + 1)
    push_cast at this
    linear_combination z ^ (k + 1) * this)
  linear_combination h5

/-- `c z F₀' = z b (a F₁ + z F₁')` for `F₀ = F(a,b;c)`, `F₁ = F(a,b+1;c+1)`, `|z| < 1`. -/
theorem hyper_deriv_two {z : ℂ} (hz : ‖z‖ < 1) :
    c * (z * deriv (₂F₁ a b c : ℂ → ℂ) z) =
      z * (b * (a * ₂F₁ a (b + 1) (c + 1) z + z * deriv (₂F₁ a (b + 1) (c + 1) : ℂ → ℂ) z)) := by
  have h1 := hasSum_hyper a (b + 1) (c + 1) hz
  have h2 : HasSum (fun k : ℕ => (k : ℂ) * hyperC a (b + 1) (c + 1) k * z ^ k)
      (z * deriv (₂F₁ a (b + 1) (c + 1) : ℂ → ℂ) z) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    exact (hasSum_hyper_deriv a (b + 1) (c + 1) hz).congr_fun fun k => by push_cast; ring
  have h3 := (((h1.mul_left a).add h2).mul_left b).mul_left z
  refine ((hasSum_hyper_deriv a b c hz).mul_left c).unique (h3.congr_fun fun k => ?_)
  have h4 := hyperC_shift (a := a) (b := b) hc k
  have h5 := add_nat_ne hc k
  have h6 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [hyperC_succ hc]
  field_simp
  linear_combination (-(a + k) * z ^ (k + 1)) * h4

end Relations

end NAKFractions
