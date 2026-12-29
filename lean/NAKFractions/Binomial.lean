/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity": the binomial series
`∑ (a)_n/n! zⁿ = (1 - z)^{-a}` with its coefficients written as products. It is used for the
square-summability on the A-axis and for Gauss's summation theorem.
-/
import Mathlib.Analysis.Analytic.Binomial

namespace NAKFractions

open Finset

lemma ring_choose_eq_prod {K : Type*} [Field K] [CharZero K] [BinomialRing K] (a : K) (n : ℕ) :
    Ring.choose (a + n - 1) n = ∏ i ∈ range n, (a + i) / (i + 1) := by
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [Polynomial.ascPochhammer_smeval_eq_eval] at h1
  have h2 : (ascPochhammer K n).eval a = ∏ i ∈ range n, (a + i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, prod_range_succ, ih]
      rw [← Polynomial.ascPochhammer_smeval_eq_eval]
      exact Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  have h3 : ∏ i ∈ range n, ((i : K) + 1) = (n.factorial : K) := by
    rw [← prod_range_add_one_eq_factorial]; push_cast; rfl
  have h4 : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [Ring.choose, show a + n - 1 - n + 1 = a by ring, prod_div_distrib, h3, ← h2, ← h1,
    nsmul_eq_mul, mul_div_cancel_left₀ _ h4]

/-- The binomial series, `∑_n (a)_n/n! z^n = (1 - z)^{-a}`. -/
lemma hasSum_binomial (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => (∏ i ∈ range n, (a + i) / (i + 1)) * z ^ n) (1 / (1 - z) ^ a) := by
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasSum (y := z)
    (by simpa [← ofReal_norm] using hz)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, ring_choose_eq_prod, mul_comm] using h

/-- The binomial series for real arguments. -/
lemma hasSum_binomial_real (a : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n => (∏ i ∈ range n, (a + i) / (i + 1)) * t ^ n) (1 / (1 - t) ^ a) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum (y := t)
    (by simpa [← ofReal_norm] using ht)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, ring_choose_eq_prod, mul_comm] using h

end NAKFractions
