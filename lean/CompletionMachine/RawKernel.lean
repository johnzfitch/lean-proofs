/-
"Ramanujan's Completion Machine", Section 16: the raw kernel of Definition 16.7 with the statements
of Remark 16.9 about it, and the last statement of Remark 16.15 on nested intervals.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Average

namespace CompletionMachine

open MeasureTheory Set

/-! ### The raw kernel -/

/-- **Definition 16.7**: the raw kernel `K_k^raw(y, y') = (y + y')^{-k}`. -/
noncomputable def rawKer (k y y' : ℝ) : ℝ := (y + y') ^ (-k)

/-- **Remark 16.9**: `(y + y')^{-k} = Γ(k)⁻¹ ∫_0^∞ u^{k-1} e^{-uy} e^{-uy'} du` for `k > 0`. -/
theorem rawKer_laplace {k y y' : ℝ} (hk : 0 < k) (hy : 0 < y) (hy' : 0 < y') :
    rawKer k y y' = (Real.Gamma k)⁻¹ *
      ∫ u in Ioi (0 : ℝ), u ^ (k - 1) * (Real.exp (-(u * y)) * Real.exp (-(u * y'))) := by
  have h : 0 < y + y' := by positivity
  have h1 : ∫ u in Ioi (0 : ℝ), u ^ (k - 1) * (Real.exp (-(u * y)) * Real.exp (-(u * y'))) =
      ∫ u in Ioi (0 : ℝ), u ^ (k - 1) * Real.exp (-((y + y') * u)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun u => by
      simp only [← Real.exp_add]; congr 2; ring)
  rw [h1, Real.integral_rpow_mul_exp_neg_mul_Ioi hk h, rawKer, one_div, Real.inv_rpow h.le,
    Real.rpow_neg h.le, mul_comm ((_ : ℝ)⁻¹) (Real.Gamma k),
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hk).ne']

/-- **Remark 16.9**: under the unitary map `U`, `y = e^t`, the raw kernel becomes
`e^{(k-1)(t+s)/2} K_k^raw(e^t, e^s) = e^{-(t+s)/2} (2 cosh((t-s)/2))^{-k}`. -/
theorem rawKer_conj (k t s : ℝ) :
    Real.exp ((k - 1) * (t + s) / 2) * rawKer k (Real.exp t) (Real.exp s) =
      Real.exp (-(t + s) / 2) * (2 * Real.cosh ((t - s) / 2)) ^ (-k) := by
  have h1 : Real.exp t + Real.exp s =
      Real.exp ((t + s) / 2) * (2 * Real.cosh ((t - s) / 2)) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  have h2 : 0 ≤ 2 * Real.cosh ((t - s) / 2) := by
    have := Real.cosh_pos ((t - s) / 2); positivity
  rw [rawKer, h1, Real.mul_rpow (Real.exp_nonneg _) h2, ← mul_assoc, ← Real.exp_mul,
    ← Real.exp_add]
  congr 2; ring

/-- **Remark 16.9**: the conjugated raw kernel is not invariant under any common translation of `t`
and `s` by `c ≠ 0`. -/
theorem rawKer_conj_not_invariant (k t s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Real.exp (-((t + c) + (s + c)) / 2) * (2 * Real.cosh (((t + c) - (s + c)) / 2)) ^ (-k) ≠
      Real.exp (-(t + s) / 2) * (2 * Real.cosh ((t - s) / 2)) ^ (-k) := by
  have h0 : (2 * Real.cosh ((t - s) / 2)) ^ (-k) ≠ 0 := by
    have := Real.cosh_pos ((t - s) / 2); positivity
  rw [show (t + c) - (s + c) = t - s by ring]
  intro h
  have h1 := Real.exp_injective (mul_right_cancel₀ h0 h)
  exact hc (by linarith)

/-! ### Nested intervals -/

/-- **Remark 16.15**, the last statement: the projection onto the constants does not commute with
the extension by zero. Let `A ⊆ B` with `μ(B) < ∞` and `μ(B ∖ A) > 0`, and let `∫_A f dμ ≠ 0`. The
mean over `B` of the extension of `f` by zero, as a constant function, and the mean of `f` over `A`,
extended by zero, are different functions on `B`. In the paper `A` and `B` are intervals and `μ` is
the Petersson measure. That the ground states are the constants is `interval_ground_states`. -/
theorem nested_projectors {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B : Set X}
    (hA : MeasurableSet A) (hBm : MeasurableSet B) (hAB : A ⊆ B) (hB : μ B ≠ ⊤)
    (hBA : μ (B \ A) ≠ 0) {f : X → ℝ}
    (hf : ∫ x in A, f x ∂μ ≠ 0) :
    ¬ ((fun _ => ⨍ y in B, A.indicator f y ∂μ) =ᵐ[μ.restrict B]
      A.indicator fun _ => ⨍ y in A, f y ∂μ) := by
  intro h
  have h1 : (fun _ : X => ⨍ y in B, A.indicator f y ∂μ) =ᵐ[μ.restrict (B \ A)]
      A.indicator fun _ => ⨍ y in A, f y ∂μ := ae_restrict_of_ae_restrict_of_subset sdiff_subset h
  have hB0 : μ B ≠ 0 := fun h0 => hBA (measure_mono_null sdiff_subset h0)
  have h2 : ⨍ y in B, A.indicator f y ∂μ ≠ 0 := by
    rw [setAverage_eq, setIntegral_indicator hA, inter_eq_self_of_subset_right hAB]
    exact smul_ne_zero (inv_ne_zero (ENNReal.toReal_ne_zero.2 ⟨hB0, hB⟩)) hf
  have : (ae (μ.restrict (B \ A))).NeBot := ae_neBot.2 (by simpa using hBA)
  obtain ⟨x, hx, hx'⟩ := ((ae_restrict_mem (hBm.diff hA)).and h1).exists
  rw [indicator_of_notMem hx.2] at hx'
  exact h2 hx'

end CompletionMachine
