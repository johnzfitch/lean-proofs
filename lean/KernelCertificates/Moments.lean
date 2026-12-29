/-
The moments of the separable form of the Eichler kernel on `[-L/2, L/2]`,
  `M_s = ∫ e^{-αt} cosh(t/2)^{-2k} tanh(t/2)^s dt`.

They are the inner products of the functions `f_l` of `Separable.lean`. Integration of the
derivative of `e^{-αt} cosh(t/2)^{-2k} tanh(t/2)^s` gives a recursion with three terms, which is
used downwards: it starts at a large index, where `M_s` is almost `0`.
-/
import KernelCertificates.Separable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace KernelCertificates

open MeasureTheory Filter Topology Function EichlerKernel
open scoped InnerProductSpace

/-- The integrand of the moments. -/
noncomputable def momFun (k α : ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-α * t) * Real.cosh (t / 2) ^ (-(2 * k)) * Real.tanh (t / 2) ^ s

/-- The moment `M_s = ∫_{-L/2}^{L/2} e^{-αt} cosh(t/2)^{-2k} tanh(t/2)^s dt`. -/
noncomputable def mom (k α L : ℝ) (s : ℕ) : ℝ := ∫ t in (-L / 2)..(L / 2), momFun k α s t

lemma continuous_momFun (k α : ℝ) (s : ℕ) : Continuous (momFun k α s) := by
  have h1 := continuous_tanh_half
  have h2 := continuous_cosh_half_rpow (2 * k)
  unfold momFun
  fun_prop

/-- The functions `f_l` as elements of `L²([a,b])`. -/
noncomputable def featL {a b : ℝ} (hab : a < b) (k α : ℝ) (l : ℕ) : Lp ℝ 2 (lebI a b) :=
  ((intervalMeasure_volume hab).memLp (continuous_feat k α l)).toLp (feat k α l)

lemma inner_featL {L : ℝ} (hL : -L / 2 < L / 2) (k α : ℝ) (l m : ℕ) :
    ⟪featL hL k α l, featL hL k α m⟫_ℝ = mom k α L (l + m) := by
  rw [featL, featL, inner_toLp, mom, intervalIntegral.integral_of_le hL.le]
  exact integral_congr_ae (Eventually.of_forall fun t => feat_mul_feat k α l m t)

lemma hasDerivAt_tanh_half (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.tanh (t / 2)) ((1 - Real.tanh (t / 2) ^ 2) / 2) t := by
  have h0 := (Real.cosh_pos (t / 2)).ne'
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have h2 := (h1.sinh).div h1.cosh h0
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  · exact Real.tanh_eq_sinh_div_cosh _

lemma monotone_tanh_half : Monotone fun t : ℝ => Real.tanh (t / 2) := by
  refine monotone_of_deriv_nonneg (fun t => (hasDerivAt_tanh_half t).differentiableAt) fun t => ?_
  rw [(hasDerivAt_tanh_half t).deriv]
  linarith [Real.tanh_sq_lt_one (t / 2)]

lemma hasDerivAt_momFun (k α : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (momFun k α (n + 1)) (-α * momFun k α (n + 1) t +
      (n + 1) / 2 * momFun k α n t - ((n + 1) / 2 + k) * momFun k α (n + 2) t) t := by
  have hc := Real.cosh_pos (t / 2)
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-α * t)) (Real.exp (-α * t) * -α) t := by
    simpa using ((hasDerivAt_id t).const_mul (-α)).exp
  have h3 := h1.cosh.rpow_const (p := -(2 * k)) (Or.inl hc.ne')
  have h4 := (hasDerivAt_tanh_half t).pow (n + 1)
  refine ((h2.mul h3).mul h4).congr_deriv ?_
  have h5 : Real.sinh (t / 2) = Real.tanh (t / 2) * Real.cosh (t / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  have h6 : Real.cosh (t / 2) ^ (-(2 * k) - 1) * Real.cosh (t / 2) =
      Real.cosh (t / 2) ^ (-(2 * k)) := by
    rw [Real.rpow_sub_one hc.ne']; field_simp
  simp only [momFun, h5, Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linear_combination (-k * Real.exp (-α * t) * Real.tanh (t / 2) ^ (n + 2)) * h6

/-- **The recursion for the moments**, solved for the lowest index. -/
theorem mom_rec (k α L : ℝ) (n : ℕ) :
    (n + 1) * mom k α L n = 2 * α * mom k α L (n + 1) + (n + 1 + 2 * k) * mom k α L (n + 2) +
      2 * (momFun k α (n + 1) (L / 2) - momFun k α (n + 1) (-L / 2)) := by
  have hi : ∀ s, IntervalIntegrable (momFun k α s) volume (-L / 2) (L / 2) := fun s =>
    (continuous_momFun k α s).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -L / 2) (b := L / 2) (fun t _ => hasDerivAt_momFun k α n t)
    ((((hi _).const_mul _).add ((hi _).const_mul _)).sub ((hi _).const_mul _))
  rw [intervalIntegral.integral_sub (((hi _).const_mul _).add ((hi _).const_mul _))
    ((hi _).const_mul _), intervalIntegral.integral_add ((hi _).const_mul _) ((hi _).const_mul _)]
    at h
  simp only [intervalIntegral.integral_const_mul] at h
  rw [← h]
  simp only [mom]
  ring

/-- The boundary terms of the recursion. -/
lemma momFun_boundary (k α L : ℝ) (n : ℕ) :
    momFun k α n (L / 2) - momFun k α n (-L / 2) = Real.tanh (L / 4) ^ n *
      (Real.cosh (L / 4) ^ (-(2 * k)) * (Real.exp (-(α * L / 2)) - (-1) ^ n * Real.exp (α * L / 2)))
      := by
  have e1 : L / 2 / 2 = L / 4 := by ring
  have e2 : -L / 2 / 2 = -(L / 4) := by ring
  have e3 : -α * (L / 2) = -(α * L / 2) := by ring
  have e4 : -α * (-L / 2) = α * L / 2 := by ring
  rw [momFun, momFun, e1, e2, e3, e4, Real.cosh_neg, Real.tanh_neg, neg_pow]
  ring

/-- The start of the recursion: `|M_s| ≤ tanh(L/4)^s W` if `L e^{|α|L/2} ≤ W`. -/
theorem abs_mom_le {k α L W : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hW : L * Real.exp (|α| * L / 2) ≤ W) (s : ℕ) :
    |mom k α L s| ≤ Real.tanh (L / 4) ^ s * W := by
  have h : ∀ t ∈ Set.uIoc (-L / 2) (L / 2),
      ‖momFun k α s t‖ ≤ Real.tanh (L / 4) ^ s * Real.exp (|α| * L / 2) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have h1 : |t| ≤ L / 2 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    have h2 : Real.exp (-α * t) ≤ Real.exp (|α| * L / 2) := by
      refine Real.exp_le_exp.2 ?_
      calc -α * t ≤ |-α * t| := le_abs_self _
        _ = |α| * |t| := by rw [abs_mul, abs_neg]
        _ ≤ |α| * (L / 2) := by gcongr
        _ = |α| * L / 2 := by ring
    have h3 : Real.cosh (t / 2) ^ (-(2 * k)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_cosh _) (by linarith)
    have h4 : |Real.tanh (t / 2)| ≤ Real.tanh (L / 4) := by
      have h6 := monotone_tanh_half (show -(L / 2) ≤ t by linarith [ht.1])
      have h7 := monotone_tanh_half ht.2
      simp only at h6 h7
      rw [show -(L / 2) / 2 = -(L / 4) by ring, Real.tanh_neg] at h6
      rw [show L / 2 / 2 = L / 4 by ring] at h7
      exact abs_le.2 ⟨h6, h7⟩
    have h5 := Real.rpow_nonneg (Real.cosh_pos (t / 2)).le (-(2 * k))
    rw [momFun, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg h5, norm_pow, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul (by gcongr) ?_ (by positivity) (pow_nonneg ((abs_nonneg _).trans h4) _)
    calc _ ≤ Real.exp (|α| * L / 2) * 1 := by gcongr
      _ = _ := mul_one _
  have h0 : 0 ≤ Real.tanh (L / 4) := by
    have := monotone_tanh_half (show 0 ≤ L / 2 by linarith)
    simp only [zero_div, Real.tanh_zero] at this
    rwa [show L / 2 / 2 = L / 4 by ring] at this
  have := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  rw [show L / 2 - -L / 2 = L by ring, abs_of_nonneg hL, mul_assoc, mul_comm _ L]
  exact mul_le_mul_of_nonneg_left hW (pow_nonneg h0 _)

end KernelCertificates
