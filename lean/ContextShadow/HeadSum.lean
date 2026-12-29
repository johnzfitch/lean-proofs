import Mathlib

/-!
# The sum over the attention heads

A head that attends on the scale `1 / t` gives the distance `δ` the weight `t * φ (t * δ)`, where `φ` is its profile and
the factor `t` normalizes it.  If the heads are spread over the rates `t` by the Petersson measure `t ^ (k - 2) dt`, then
their sum is a constant times `δ ^ (-k)`, for every profile `φ`.  For exponential heads the constant is `Γ k`.  With a
cutoff `exp (-t * δ₀)` at high rates the sum is the Eichler kernel `Γ k * (δ + δ₀) ^ (-k)`.  The weight `k = 1` belongs to
heads that have no preferred scale, because `dt / t` does not change when `t` is rescaled.
-/

open Real MeasureTheory Set

namespace ContextShadow

/-- Every head is normalized: the weights over all distances have the same sum as the profile. -/
theorem head_mass (φ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ δ in Ioi (0 : ℝ), t * φ (t * δ) = ∫ u in Ioi (0 : ℝ), φ u := by
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun u => φ u) 0 ht, mul_zero, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ ht.ne', one_mul]

/-- Heads with one profile, spread by the Petersson measure, sum to a power law with exponent `k`. -/
theorem head_sum (φ : ℝ → ℝ) (k : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Ioi (0 : ℝ), t * φ (t * δ) * t ^ (k - 2) = δ ^ (-k) * ∫ u in Ioi (0 : ℝ), u ^ (k - 1) * φ u := by
  have h1 : ∫ t in Ioi (0 : ℝ), t * φ (t * δ) * t ^ (k - 2)
      = ∫ t in Ioi (0 : ℝ), δ ^ (1 - k) * ((t * δ) ^ (k - 1) * φ (t * δ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have e : t ^ (k - 1) = t * t ^ (k - 2) := by
      rw [show k - 1 = 1 + (k - 2) by ring, rpow_add ht, rpow_one]
    have e' : δ ^ (1 - k) * δ ^ (k - 1) = 1 := by
      rw [← rpow_add hδ]; simp
    rw [mul_rpow ht.le hδ.le, e]
    linear_combination (-(t * t ^ (k - 2) * φ (t * δ))) * e'
  rw [h1, integral_const_mul, integral_comp_mul_right_Ioi (fun u => u ^ (k - 1) * φ u) 0 hδ, zero_mul, smul_eq_mul,
    ← mul_assoc]
  congr 1
  rw [← rpow_neg_one δ, ← rpow_add hδ]
  congr 1; ring

/-- Heads without a preferred scale (`dt / t`, that is `k = 1`) sum to `1 / δ` times the mass of the profile. -/
theorem head_sum_one (φ : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Ioi (0 : ℝ), t * φ (t * δ) * t⁻¹ = (∫ u in Ioi (0 : ℝ), φ u) / δ := by
  have h := head_sum φ 1 hδ
  have e : ∀ t : ℝ, t ^ ((1 : ℝ) - 2) = t⁻¹ := fun t => by rw [show (1 : ℝ) - 2 = -1 by norm_num, rpow_neg_one]
  simp only [e, sub_self, rpow_zero, one_mul, rpow_neg_one] at h
  rw [h, div_eq_inv_mul]

/-- Exponential heads with a cutoff at high rates sum to the Eichler kernel of weight `k` in the ages `δ` and `δ₀`. -/
theorem head_sum_exp {k δ δ₀ : ℝ} (hk : 0 < k) (h : 0 < δ + δ₀) :
    ∫ t in Ioi (0 : ℝ), t * exp (-(t * δ)) * (exp (-(t * δ₀)) * t ^ (k - 2)) = Gamma k * (δ + δ₀) ^ (-k) := by
  have h1 : ∫ t in Ioi (0 : ℝ), t * exp (-(t * δ)) * (exp (-(t * δ₀)) * t ^ (k - 2))
      = ∫ t in Ioi (0 : ℝ), t ^ (k - 1) * exp (-((δ + δ₀) * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have e : t ^ (k - 1) = t * t ^ (k - 2) := by
      rw [show k - 1 = 1 + (k - 2) by ring, rpow_add ht, rpow_one]
    have e' : exp (-((δ + δ₀) * t)) = exp (-(t * δ)) * exp (-(t * δ₀)) := by
      rw [← exp_add]; congr 1; ring
    rw [e, e']; ring
  rw [h1, integral_rpow_mul_exp_neg_mul_Ioi hk h, one_div, inv_rpow h.le, ← rpow_neg h.le, mul_comm]

/-- Exponential heads with rates only between `a` and `b`, without a preferred scale. -/
theorem head_sum_range {a b δ : ℝ} (hδ : δ ≠ 0) :
    ∫ t in a..b, exp (-(t * δ)) = (exp (-(a * δ)) - exp (-(b * δ))) / δ := by
  have h : ∀ t ∈ uIcc a b, HasDerivAt (fun t => -exp (-(t * δ)) / δ) (exp (-(t * δ))) t := fun t _ => by
    have h1 : HasDerivAt (fun t : ℝ => -(t * δ)) (-δ) t := by
      have h0 := ((hasDerivAt_id t).mul_const δ).neg
      rw [one_mul] at h0
      exact h0
    have h2 := (h1.exp.neg).div_const δ
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

end ContextShadow
