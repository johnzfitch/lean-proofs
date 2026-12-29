/-
"Classical Foundations", Remark 3.10 and Proposition 5.17.

Remark 3.10 has the sampling operator with integrals over the intervals, where the first paper has
averages. In Proposition 5.17(ii) the range `-(k-1) < s < 1` is exact: at `0` the integrand is of
the order `y'^{s+k-2}`, and at `∞` of the order `y'^{s-2}`, so for other `s` the integral does not
converge.
-/
import ContextShadow.Mellin
import ContextShadow.SpectralValues

namespace ClassicalFoundations

open MeasureTheory Set RecencyOperator ContextShadow

/-! ### Remark 3.10 -/

/-- **Remark 3.10, the sampling operator before the division by `μ_k(I)`.** For
`f ∈ L²([ε, Y], y^{k-2} dy)` with the coefficients `c_n` in the eigenbasis `φ_n` of `L_k` and an
interval `I = [a, b) ⊆ [ε, Y]`, `∫_I f y^{k-2} dy = Σ_n c_n ∫_I φ_n y^{k-2} dy`. The statement for
the averages, which the paper uses, is `ContextShadow.sampling_operator`. For functions with values
in `ℝ^d` this holds in each coordinate. -/
theorem sampling_integral {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {f : ℝ → ℝ}
    (hf : MemLp f 2 (muP k ε Y)) {a b : ℝ} (ha : ε ≤ a) (hab : a ≤ b) (hb : b ≤ Y) :
    HasSum (fun n => coef k ε Y f n * ∫ y in a..b, phi k ε Y n y * y ^ (k - 2))
      (∫ y in a..b, f y * y ^ (k - 2)) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have h0 : 0 < ∫ y in a..b, y ^ (k - 2) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun y hy => ?_) hab'
    · refine ContinuousOn.intervalIntegrable fun y hy => ?_
      rw [uIcc_of_le hab] at hy
      exact (Real.continuousAt_rpow_const _ _
        (Or.inl ((hε.trans_le ha).trans_le hy.1).ne')).continuousWithinAt
    · exact Real.rpow_pos_of_pos ((hε.trans_le ha).trans hy.1) _
  have h1 := (sampling_operator (k := k) hε hY hf ha hab hb).mul_left (∫ y in a..b, y ^ (k - 2))
  have h2 : ∀ u : ℝ → ℝ, (∫ y in a..b, y ^ (k - 2)) * intervalMean k a b u =
      ∫ y in a..b, u y * y ^ (k - 2) := fun u => by
    rw [intervalMean, mul_inv_cancel_left₀ h0.ne']
    exact intervalIntegral.integral_congr fun y _ => mul_comm _ _
  rw [h2] at h1
  refine h1.congr_fun fun n => ?_
  rw [← mul_assoc, h2, mul_comm]

/-! ### Proposition 5.17 -/

/-- **Proposition 5.17(i)**: `L_k(y^s) = -s(s+k-1) y^s`, and for `k > 1` the eigenvalue is positive
exactly for `-(k-1) < s < 0`. -/
theorem mellin_eigenvalue {k : ℝ} (hk : 1 < k) (s : ℝ) :
    (∀ y : ℝ, 0 < y → HasDerivAt (fun y : ℝ => y ^ s) (s * y ^ (s - 1)) y ∧
      recencyOp k (fun y => s * y ^ (s - 1)) y = -(s * (s + k - 1)) * y ^ s) ∧
    (0 < -(s * (s + k - 1)) ↔ -(k - 1) < s ∧ s < 0) := by
  refine ⟨fun y hy => recencyOp_rpow k s hy, fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · constructor
    · by_contra h1; nlinarith
    · by_contra h1; nlinarith
  · nlinarith

/-- **Proposition 5.17(ii) needs `-(k-1) < s < 1`.** For `k > 0` and `y > 0` the integral
`∫_0^∞ (y+y')^{-k} y'^{s+k-2} dy'` converges if and only if `-(k-1) < s < 1`, and then it is
`B(s+k-1, 1-s) y^{s-1}`. -/
theorem mellin_kernel_range {k : ℝ} (hk : 0 < k) (s : ℝ) {y : ℝ} (hy : 0 < y) :
    (IntegrableOn (fun y' => (y + y') ^ (-k) * y' ^ (s + k - 2)) (Ioi 0) ↔
      -(k - 1) < s ∧ s < 1) ∧
    (-(k - 1) < s → s < 1 → ∫ y' in Ioi 0, (y + y') ^ (-k) * y' ^ (s + k - 2) =
      realBeta (s + k - 1) (1 - s) * y ^ (s - 1)) := by
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩, fun h1 h2 => mellin_kernel h1 h2 hy⟩
  · -- near `0` the integrand is at least `(2y)^{-k} y'^{s+k-2}`
    have h1 : IntegrableOn (fun x : ℝ => x ^ (s + k - 2)) (Ioo 0 y) := by
      have h2 := (h.mono_set (Ioo_subset_Ioi_self : Ioo 0 y ⊆ Ioi 0)).const_mul ((2 * y) ^ k)
      refine Integrable.mono' h2 (by fun_prop) ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun x hx => ?_)
      have hx0 : 0 < x := hx.1
      have h3 : (2 * y) ^ (-k) ≤ (y + x) ^ (-k) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hx.2]) (by linarith)
      rw [Real.rpow_neg (by linarith), inv_le_iff_one_le_mul₀ (by positivity)] at h3
      rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
      refine le_mul_of_one_le_left (by positivity) ?_
      rwa [mul_comm] at h3
    have h2 := (intervalIntegral.integrableOn_Ioo_rpow_iff hy).1 h1
    linarith
  · -- near `∞` it is at least `2^{-k} y'^{s-2}`
    have h1 : IntegrableOn (fun x : ℝ => x ^ (s - 2)) (Ioi y) := by
      have h2 := (h.mono_set (Ioi_subset_Ioi hy.le)).const_mul (2 ^ k)
      refine Integrable.mono' h2 (by fun_prop) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)
      have hx0 : 0 < x := hy.trans hx
      have h3 : (2 * x) ^ (-k) ≤ (y + x) ^ (-k) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [mem_Ioi.1 hx]) (by linarith)
      rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
      calc x ^ (s - 2) = 2 ^ k * (2 * x) ^ (-k) * x ^ (s + k - 2) := by
            rw [Real.mul_rpow (by norm_num) hx0.le, ← mul_assoc, ← Real.rpow_add two_pos,
              add_neg_cancel, Real.rpow_zero, one_mul, ← Real.rpow_add hx0]
            congr 1; ring
        _ ≤ _ := by gcongr
    have h2 := (integrableOn_Ioi_rpow_iff hy).1 h1
    linarith
  · by_contra h
    have h3 := mellin_kernel (k := k) h1 h2 hy
    rw [integral_undef h] at h3
    have h4 : 0 < realBeta (s + k - 1) (1 - s) * y ^ (s - 1) := by
      rw [realBeta]
      have e1 := Real.Gamma_pos_of_pos (show 0 < s + k - 1 by linarith)
      have e2 := Real.Gamma_pos_of_pos (show 0 < 1 - s by linarith)
      have e3 := Real.Gamma_pos_of_pos (show 0 < s + k - 1 + (1 - s) by linarith)
      positivity
    exact h4.ne h3

end ClassicalFoundations
