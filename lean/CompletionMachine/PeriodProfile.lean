/- Evaluate the period below its cusp. All functions and branches are those of Section 11. -/
import CompletionMachine.EichlerDefect
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace CompletionMachine
open Complex MeasureTheory Set Filter Topology CongruenceSubgroup MatrixGroups
noncomputable section
variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (g : Gamma0 (4 * f ^ 2))

def cuspProfile (t : ℝ) : ℂ := unaryTheta (fun n => χ n) (cuspPt g.1 + t * I)

def belowPeriod (y : ℝ) : ℂ := eichlerC * periodInt χ g.1 (cuspPt g.1 - y * I)

omit [NeZero f] in
lemma profile_continuous (ho : χ.Odd) : ContinuousOn (cuspProfile χ g) (Ioi 0) := by
  have hd := differentiableOn_unaryTheta (χ := fun n : ℤ => χ n) (chi_int_odd χ ho)
    fun _ => χ.norm_le_one _
  exact hd.continuousOn.comp (f := fun t : ℝ => (cuspPt g.1 : ℂ) + t * I)
    (by fun_prop) (fun t ht => by simpa using ht)

lemma profile_bound (ho : χ.Odd) (hc : g.1.1 1 0 ≠ 0) :
    ∃ C ≥ 0, ∀ t > 0, ‖cuspProfile χ g t‖ ≤ C * Real.exp (-(2 * Real.pi) * t) :=
  exists_ray_bound (unaryTheta_decay (χ := fun n : ℤ => χ n) (chi_int_odd χ ho)
    fun _ => χ.norm_le_one _) (unaryTheta_cusp χ ho g hc 0)

lemma profile_integrable (ho : χ.Odd) (hc : g.1.1 1 0 ≠ 0) :
    IntegrableOn (cuspProfile χ g) (Ioi 0) := by
  obtain ⟨C, -, h⟩ := profile_bound χ g ho hc
  refine ((exp_neg_integrableOn_Ioi 0 (b := 2 * Real.pi) (by positivity)).const_mul C).mono'
    ((profile_continuous χ g ho).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using h t ht

omit [NeZero f] in
lemma belowPeriod_eq {y : ℝ} (hy : 0 < y) :
    belowPeriod χ g y = (√2 : ℝ)⁻¹ •
      ∫ t in Ioi (0 : ℝ), cuspProfile χ g t * (((y + t) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
  rw [belowPeriod, periodInt, ← integral_const_mul, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  have h : 0 < y + t := by positivity
  have h2 : (((y + t : ℝ) : ℂ) * I) ^ (-(1 / 2) : ℂ) =
      (((y + t) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * I ^ (-(1 / 2) : ℂ) := by
    rw [ofReal_cpow h.le,
      cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 h.ne') I_ne_zero),
      log_ofReal_mul h I_ne_zero, ofReal_log h.le, add_mul, Complex.exp_add,
      ← cpow_def_of_ne_zero (ofReal_ne_zero.2 h.ne'), ← cpow_def_of_ne_zero I_ne_zero]
    push_cast; rfl
  rw [show (cuspPt g.1 : ℂ) + t * I - (cuspPt g.1 - y * I) = ((y + t : ℝ) : ℂ) * I by
        push_cast; ring, cutRoot_ray h, h2, eichlerC, Complex.real_smul, ofReal_inv]
  unfold cuspProfile
  linear_combination (unaryTheta (fun n => χ n) (cuspPt g.1 + t * I) *
    (((y + t) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) / (√2 : ℝ)) * I_cpow_sq

/-- Differentiation under the integral on the open positive half-line. -/
theorem profile_derivative {F : ℝ → ℂ} (hf : IntegrableOn F (Ioi 0))
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ => ∫ t in Ioi (0 : ℝ), F t * (((x + t) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ))
      (∫ t in Ioi (0 : ℝ), F t * (((-(1 / 2) : ℝ) * (y + t) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ)) y := by
  let D (x t : ℝ) := F t * (((-(1 / 2) : ℝ) * (x + t) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ)
  have hm (x : ℝ) (p : ℝ) : AEStronglyMeasurable
      (fun t : ℝ => F t * (((x + t) ^ p : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
    hf.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t : ℝ => F t * (((x + t) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) (F' := D)
    (Ioi_mem_nhds (half_lt_self hy)) (.of_forall fun x => hm x _) ?_ ?_ ?_
    (hf.norm.mul_const ((1 / 2 : ℝ) * (y / 2) ^ (-(3 / 2) : ℝ))) ?_).2
  · refine (hf.norm.mul_const (y ^ (-(1 / 2) : ℝ))).mono' (hm _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hy (by linarith) (by norm_num)) (norm_nonneg _)
  · exact hf.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro x hx
    have ht' : 0 < t := ht
    have hx' : y / 2 < x := hx
    have hpos : 0 < x + t := by linarith
    dsimp [D]
    rw [norm_mul, norm_real, norm_mul, norm_neg, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos hy) (by linarith) (by norm_num))
      (by norm_num)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro x hx
    have ht' : 0 < t := ht
    have hx' : y / 2 < x := hx
    have h := ((((hasDerivAt_id' x).add_const t).rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (by dsimp; linarith))).ofReal_comp).const_mul (F t)
    rw [one_mul, show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num] at h
    exact h

end
end CompletionMachine
