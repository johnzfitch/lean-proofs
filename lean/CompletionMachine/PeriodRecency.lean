/- Differentiating the period on the ray below the cusp realizes the normalized
recency operator of Section 16 at k = 3 / 2. -/
import CompletionMachine.PeriodProfile
import CompletionMachine.Recency

namespace CompletionMachine
open MeasureTheory Set Filter Topology CongruenceSubgroup MeasureDeformation
noncomputable section
variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (g : Gamma0 (4 * f ^ 2))

lemma profile_memLp (ho : χ.Odd) (hc : g.1.1 1 0 ≠ 0) :
    MemLp (cuspProfile χ g) 2 (petersson (3 / 2)) := by
  have hm := (profile_continuous χ g ho).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  rw [petersson, memLp_two_iff_integrable_sq_norm (hm.mono_ac
    (withDensity_absolutelyContinuous _ _)),
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  obtain ⟨C, hC, h⟩ := profile_bound χ g ho hc
  have hI := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := 3 / 2 - 2) (by norm_num) (p := 1) one_pos (b := 4 * Real.pi) (by positivity)
  refine (hI.const_mul (C ^ 2)).mono' ?_ ?_
  · simp only [smul_eq_mul, sq]
    exact AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
      (hm.norm.mul hm.norm)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ht'.le _), smul_eq_mul,
    Real.norm_of_nonneg (by positivity), Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h t ht') 2)
    (Real.rpow_nonneg ht'.le _)).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  push_cast
  rw [show 2 * (-(2 * Real.pi) * t) = -(4 * Real.pi) * t by ring]
  ring

/-- Pointwise kernel identity, valid at every positive recency. -/
theorem belowPeriod_deriv (ho : χ.Odd) (hc : g.1.1 1 0 ≠ 0) {y : ℝ} (hy : 0 < y) :
    (-2 * (√(2 * y) : ℝ) : ℂ) * deriv (belowPeriod χ g) y =
      ∫ t, (normKer (3 / 2) y t : ℂ) * cuspProfile χ g t ∂petersson (3 / 2) := by
  have h := (profile_derivative (profile_integrable χ g ho hc) hy).const_smul (√2 : ℝ)⁻¹
  have he : belowPeriod χ g =ᶠ[𝓝 y] (fun x : ℝ => (√2 : ℝ)⁻¹ •
      ∫ t in Ioi (0 : ℝ), cuspProfile χ g t * (((x + t) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hy] with x hx using belowPeriod_eq χ g hx
  rw [(h.congr_of_eventuallyEq he).deriv, ← integral_smul, ← integral_const_mul,
    integral_petersson_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  have h1 : t ^ ((3:ℝ) / 2 - 2) * (y * t) ^ (1 / 2 : ℝ) = √y := by
    rw [Real.mul_rpow hy.le ht'.le, mul_left_comm, ← Real.rpow_add ht',
      show (3:ℝ) / 2 - 2 + 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one, Real.sqrt_eq_rpow]
  rw [normKer, Complex.real_smul, Complex.real_smul, Real.sqrt_mul (by norm_num)]
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have heq := congrArg Complex.ofReal h1
  rw [Complex.ofReal_mul] at heq
  rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [← heq]
  field_simp

/-- The same equality for the bounded operator of Theorem 16.8 on L². -/
theorem normOp_profile (ho : χ.Odd) (hc : g.1.1 1 0 ≠ 0) :
    normOp (k := 3 / 2) (by norm_num) ((profile_memLp χ g ho hc).toLp _) =ᵐ[petersson (3 / 2)]
      fun y => (-2 * (√(2 * y) : ℝ) : ℂ) * deriv (belowPeriod χ g) y := by
  refine (normOp_ae _ _).trans ?_
  have hpos : ∀ᵐ y ∂petersson (3 / 2), 0 < y :=
    (ae_petersson _).2 (.of_forall Real.exp_pos)
  filter_upwards [hpos] with y hy
  rw [belowPeriod_deriv χ g ho hc hy]
  exact integral_congr_ae (((profile_memLp χ g ho hc).coeFn_toLp).fun_comp
    (fun z => z) |>.mono (fun t ht => congrArg ((normKer (3 / 2) y t : ℂ) * ·) ht))
end
end CompletionMachine
