/-
"Identity-Protected Recency Transport", Remark 5.2: the gamma quotient
`c(s, 3/2) = Γ(s + 1/4) Γ(s - 1/4) / Γ(2s)` and its shift recurrence.

The recurrence is stated for the `s` for which `s ± 1/4` and `2s` are not poles of `Γ` and
`c(s, 3/2) ≠ 0`. As an identity `2s (2s + 1) c(s + 1) = (s² - 1/16) c(s)` it needs only `s ≠ ±1/4`,
`s ≠ 0` and `s ≠ -1/2`.
-/
import EichlerKernel.Symbol
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace RecencyTransport

open Complex (Gamma)
open EichlerKernel (symb)

/-- `c(s, 3/2) = Γ(s + 1/4) Γ(s - 1/4) / Γ(2s)`. -/
noncomputable def cq (s : ℂ) : ℂ := Gamma (s + 1 / 4) * Gamma (s - 1 / 4) / Gamma (2 * s)

/-- **Remark 5.2**, the recurrence without a division by `c(s)`. -/
theorem cq_shift {s : ℂ} (h1 : s ≠ 1 / 4) (h2 : s ≠ -(1 / 4)) (h3 : s ≠ 0) (h4 : s ≠ -(1 / 2)) :
    2 * s * (2 * s + 1) * cq (s + 1) = (s ^ 2 - 1 / 16) * cq s := by
  have e1 : Gamma (s + 1 + 1 / 4) = (s + 1 / 4) * Gamma (s + 1 / 4) := by
    rw [← Complex.Gamma_add_one _ fun h => h2 (eq_neg_of_add_eq_zero_left h)]; ring_nf
  have e2 : Gamma (s + 1 - 1 / 4) = (s - 1 / 4) * Gamma (s - 1 / 4) := by
    rw [← Complex.Gamma_add_one _ (sub_ne_zero.2 h1)]; ring_nf
  have h5 : 2 * s ≠ 0 := mul_ne_zero two_ne_zero h3
  have h6 : 2 * s + 1 ≠ 0 := fun h => h4 (by linear_combination h / 2)
  have e3 : Gamma (2 * (s + 1)) = (2 * s + 1) * (2 * s * Gamma (2 * s)) := by
    rw [← Complex.Gamma_add_one _ h5, ← Complex.Gamma_add_one _ h6]; ring_nf
  rw [cq, cq, e1, e2, e3, mul_div_assoc', mul_div_assoc',
    show 2 * s * (2 * s + 1) * ((s + 1 / 4) * Gamma (s + 1 / 4) * ((s - 1 / 4) *
      Gamma (s - 1 / 4))) = 2 * s * (2 * s + 1) * ((s ^ 2 - 1 / 16) *
      (Gamma (s + 1 / 4) * Gamma (s - 1 / 4))) by ring,
    show (2 * s + 1) * (2 * s * Gamma (2 * s)) = 2 * s * (2 * s + 1) * Gamma (2 * s) by ring,
    mul_div_mul_left _ _ (mul_ne_zero h5 h6)]

/-- **Remark 5.2**, the recurrence `c(s + 1, 3/2) / c(s, 3/2) = (s² - 1/16) / (2s (2s + 1))`, for
all `s` such that none of `s + 1/4`, `s - 1/4`, `2s` is a pole of `Γ`. -/
theorem gamma_shift {s : ℂ} (h1 : ∀ m : ℕ, s + 1 / 4 ≠ -m) (h2 : ∀ m : ℕ, s - 1 / 4 ≠ -m)
    (h3 : ∀ m : ℕ, 2 * s ≠ -m) :
    cq (s + 1) / cq s = (s ^ 2 - 1 / 16) / (2 * s * (2 * s + 1)) := by
  have h4 : s ≠ 0 := fun h => h3 0 (by simp [h])
  have h5 : s ≠ -(1 / 2) := fun h => h3 1 (by rw [h]; norm_num)
  have h6 : 2 * s + 1 ≠ 0 := fun h => h5 (by linear_combination h / 2)
  have h7 : cq s ≠ 0 := div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero h1)
    (Complex.Gamma_ne_zero h2)) (Complex.Gamma_ne_zero h3)
  rw [div_eq_div_iff h7 (mul_ne_zero (mul_ne_zero two_ne_zero h4) h6), ← cq_shift
    (fun h => h2 0 (by simp [h])) (fun h => h1 0 (by simp [h])) h4 h5]
  ring

/-- **Remark 5.2**, the numerator on the critical line. At `s = 1/2 + i ξ` it is
`Γ(3/4 + i ξ) Γ(1/4 + i ξ)`, and the squared modulus of the first factor is `Γ(3/2)` times the
density of Theorem 5.1 for `k = 3/2`. -/
theorem cq_critical (ξ : ℝ) :
    cq (1 / 2 + ξ * Complex.I) = Gamma (3 / 4 + ξ * Complex.I) * Gamma (1 / 4 + ξ * Complex.I) /
      Gamma (1 + 2 * ξ * Complex.I) ∧
    ‖Gamma (3 / 4 + ξ * Complex.I)‖ ^ 2 = Real.Gamma (3 / 2) * symb (3 / 2) ξ := by
  constructor
  · rw [cq]; ring_nf
  · have h : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    rw [symb, mul_div_cancel₀ _ h.ne']
    push_cast; ring_nf

end RecencyTransport
