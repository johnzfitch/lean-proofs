/- A nonzero moment for the density argument. The first Fourier term dominates
the entire tail after integration against t. -/
import CompletionMachine.PeriodProfile

namespace CompletionMachine
open Complex MeasureTheory Set Filter Topology CongruenceSubgroup
noncomputable section

private lemma cubic_tail {a : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, a n ≤ C / (n + 2 : ℝ) ^ 3) (N : ℕ) :
    ∑ n ∈ Finset.range N, a n ≤ C / 2 := by
  let b (n : ℕ) := C / 2 / (n + 1 : ℝ)
  have step (n : ℕ) : a n ≤ b n - b (n + 1) := by
    refine (h n).trans ?_
    dsimp [b]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    field_simp
    nlinarith [mul_nonneg hC (sq_nonneg (n : ℝ)), mul_nonneg hC (Nat.cast_nonneg (α := ℝ) n)]
  refine (Finset.sum_le_sum (s := Finset.range N) (fun n _ => step n)).trans ?_
  rw [Finset.sum_range_sub']
  exact (sub_le_self _ (show 0 ≤ b N by unfold b; positivity)).trans (by simp [b])

variable {f : ℕ} (χ : DirichletCharacter ℂ f)

set_option maxHeartbeats 800000 in
-- Termwise integration, the tail estimate and nonvanishing are checked together.
theorem theta_first_moment (ho : χ.Odd) (r : ℝ) :
    (∫ t in Ioi (0 : ℝ), unaryTheta (fun n => χ n) (r + t * I) * (t : ℂ)) ≠ 0 := by
  let C := (1 / (2 * Real.pi)) ^ 2
  have hC : 0 < C := by unfold C; positivity
  let a (n : ℕ) := ((n + 1 : ℤ) : ℂ) * χ ((n + 1 : ℤ) : ZMod f) * qSq (n + 1) r
  let b (n : ℕ) (t : ℝ) := t * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) ^ 2 * t))
  let u (n : ℕ) (t : ℝ) := a n * (b n t : ℂ)
  have hb (n : ℕ) : ∫ t in Ioi (0 : ℝ), b n t = C / (n + 1 : ℝ) ^ 4 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num)
      (show 0 < 2 * Real.pi * ((n : ℝ) + 1) ^ 2 by positivity)
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at h
    have htwo : Real.Gamma 2 = 1 := by
      simp
    simp only [Real.rpow_one, Real.rpow_two, htwo, mul_one] at h
    unfold b C
    rw [h]
    field_simp
  have hi (n : ℕ) : IntegrableOn (u n) (Ioi 0) :=
    ((show IntegrableOn (b n) (Ioi 0) volume from .of_integral_ne_zero
      (by rw [hb]; positivity)).ofReal (𝕜 := ℂ)).const_mul (a n)
  let v (n : ℕ) := ∫ t in Ioi (0 : ℝ), ‖u n t‖
  have hv (n : ℕ) : v n = ‖χ ((n + 1 : ℤ) : ZMod f)‖ * (C / (n + 1 : ℝ) ^ 3) := by
    have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : ‖u n t‖ = ‖a n‖ * b n t := by
      rw [show u n t = _ from rfl, norm_mul, norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (le_of_lt ht) (Real.exp_pos _).le
    unfold v
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, hb]
    unfold a
    rw [norm_mul, norm_mul, norm_qSq, Complex.norm_intCast]
    simp only [ofReal_im, mul_zero, neg_zero, Real.exp_zero, mul_one]
    push_cast
    rw [abs_of_pos (by positivity)]
    field_simp
  have bound (N : ℕ) : ∑ n ∈ Finset.range N, v (n + 1) ≤ C / 2 := by
    apply cubic_tail hC.le
    intro n
    rw [hv]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have hv0 (n : ℕ) : 0 ≤ v n := integral_nonneg (fun _ => norm_nonneg _)
  have hs : Summable v := (summable_nat_add_iff 1).1 <|
    summable_of_sum_range_le (fun n => hv0 (n + 1)) bound
  let w (n : ℕ) := ∫ t in Ioi (0 : ℝ), u n t
  have hw (n : ℕ) : ‖w n‖ ≤ v n := norm_integral_le_integral_norm _
  have hws : Summable w := .of_norm_bounded hs hw
  have h0 : ‖w 0‖ = C := by
    unfold w u
    have hreal : (∫ t in Ioi (0 : ℝ), (b 0 t : ℂ)) = ((∫ t in Ioi (0 : ℝ), b 0 t : ℝ) : ℂ) :=
      integral_ofReal
    rw [integral_const_mul, hreal, hb, norm_mul, norm_real]
    simp [a, norm_qSq, abs_of_pos hC]
  have hn : ∑' n, w n ≠ 0 := by
    intro he
    rw [hws.tsum_eq_zero_add] at he
    have hle := norm_tsum_le_tsum_norm (f := fun n => w (n + 1))
      ((summable_nat_add_iff (f := fun n => ‖w n‖) 1).2 hws.norm)
    have hle' := Real.tsum_le_of_sum_range_le (fun n => norm_nonneg (w (n + 1)))
      (fun N => (Finset.sum_le_sum (fun n _ => hw (n + 1))).trans (bound N))
    rw [eq_neg_of_add_eq_zero_right he, norm_neg, h0] at hle
    exact (not_le.mpr (half_lt_self hC)) (hle.trans hle')
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      unaryTheta (fun n => χ n) (r + t * I) * (t : ℂ) = 2 * ∑' n, u n t := by
    rw [unaryTheta_eq (chi_int_odd χ ho) (fun _ => χ.norm_le_one _) (by simpa using ht),
      mul_assoc, ← tsum_mul_right]
    congr 1
    apply tsum_congr
    intro n
    rw [qSq_ray]
    unfold u a b
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    ← integral_tsum_of_summable_integral_norm hi hs]
  exact mul_ne_zero two_ne_zero hn
end
end CompletionMachine
