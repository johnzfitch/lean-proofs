/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Remark 2.1 and Step 5 of the proof
of Theorem 2.3: the decay of the density, `|Γ(3/4+iξ)|² ∼ 2π |ξ|^{1/2} e^{-π|ξ|}`.

The paper refers to Stirling's formula. Here Gauss's summation theorem is used: at `a = b = 1/2`,
`c = z + 1` it gives `₂F₁(1/2, 1/2; z+1; 1) = z Γ(z)²/Γ(z+1/2)²`. For `z = 1/4 + iξ` and `|ξ| → ∞`
the series tends to `1`, term by term under a summable bound, so
`|Γ(3/4+iξ)|² ∼ |ξ| |Γ(1/4+iξ)|²`. The product `|Γ(1/4+iξ) Γ(3/4+iξ)|² = 2π²/cosh(2πξ)` is known
from the reflection formula.
-/
import NAKFractions.Scalars
import NAKFractions.GaussSum
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Normed.Group.Tannery

namespace NAKFractions

open Filter Topology Complex Finset
open scoped Real

/-- The term of index `n` of `₂F₁(1/2, 1/2; 5/4 + iξ; 1)`. -/
noncomputable def decTerm (ξ : ℝ) (n : ℕ) : ℂ :=
  (∏ i ∈ range n, ((1 / 2 : ℂ) + i)) ^ 2 / n.factorial * ∏ i ∈ range n, (5 / 4 + I * ξ + i)⁻¹

lemma decTerm_eq (ξ : ℝ) :
    ₂F₁ (1 / 2 : ℂ) (1 / 2) (5 / 4 + I * ξ) (1 : ℂ) = ∑' n, decTerm ξ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [decTerm, ascPochhammer_eval_eq, ascPochhammer_eval_eq, Finset.prod_inv_distrib]
  simp only [one_pow, smul_eq_mul, mul_one]
  ring

lemma norm_factor_ge (ξ : ℝ) (i : ℕ) : (5 / 4 + i : ℝ) ≤ ‖(5 / 4 + I * ξ + i : ℂ)‖ := by
  refine le_trans (le_of_eq ?_) (re_le_norm _)
  simp

/-- `₂F₁(1/2, 1/2; 5/4 + iξ; 1) → 1` for `|ξ| → ∞`. -/
lemma tendsto_hyp_one :
    Tendsto (fun ξ : ℝ => ₂F₁ (1 / 2 : ℂ) (1 / 2) (5 / 4 + I * ξ) (1 : ℂ)) (cocompact ℝ) (𝓝 1) := by
  simp_rw [decTerm_eq]
  have hsum : Summable fun n => ‖decTerm 0 n‖ := by
    have h := (hasSum_beta (a := 1 / 2) (b := 1 / 2) (c := 5 / 4) (by norm_num) (by norm_num)
      (by norm_num)).summable.norm.mul_left ‖Gamma (5 / 4) / (Gamma (1 / 2) * Gamma (3 / 4))‖
    refine h.congr fun n => ?_
    rw [← norm_mul]
    congr 1
    have r1 : 0 < (1 / 2 : ℂ).re := by norm_num
    have r3 : 0 < (5 / 4 : ℂ).re := by norm_num
    have r2 : 0 < (3 / 4 : ℂ).re := by norm_num
    have hbn : 0 < (1 / 2 + n : ℂ).re := by rw [add_re, natCast_re]; positivity
    have hcn : 0 < (5 / 4 + n : ℂ).re := by rw [add_re, natCast_re]; positivity
    have ncn := Gamma_ne_zero_of_re_pos hcn
    have n1 := Gamma_ne_zero_of_re_pos r1
    have n2 := Gamma_ne_zero_of_re_pos r2
    rw [show (5 / 4 - 1 / 2 : ℂ) = 3 / 4 by norm_num, betaIntegral_eq_Gamma_mul_div _ _ hbn r2,
      show (1 / 2 + n + 3 / 4 : ℂ) = 5 / 4 + n by ring, Gamma_add_nat r1, Gamma_add_nat r3,
      prod_div_distrib, decTerm]
    have h2 : ∏ i ∈ range n, ((i : ℂ) + 1) = (n.factorial : ℂ) := by
      rw [← prod_range_add_one_eq_factorial]; push_cast; rfl
    rw [Gamma_add_nat r3] at ncn
    have h3 := left_ne_zero_of_mul ncn
    have h4 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h5 := right_ne_zero_of_mul ncn
    rw [h2, ofReal_zero, mul_zero, add_zero, prod_inv_distrib]
    field_simp
  have h1 : (1 : ℂ) = ∑' n, if n = 0 then (1 : ℂ) else 0 := by rw [tsum_ite_eq]
  rw [h1]
  refine tendsto_tsum_of_dominated_convergence hsum (fun n => ?_)
    (Eventually.of_forall fun ξ n => ?_)
  · cases n with
    | zero => simp [decTerm]
    | succ n =>
      have h2 : ∀ i : ℕ, Tendsto (fun ξ : ℝ => (5 / 4 + I * ξ + i : ℂ)⁻¹) (cocompact ℝ) (𝓝 0) := by
        intro i
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp_rw [norm_inv]
        refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun ξ => ?_)
          tendsto_norm_cocompact_atTop)
        refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
        simp
      have h3 := (tendsto_finsetProd (range (n + 1)) fun i _ => h2 i).const_mul
        ((∏ i ∈ range (n + 1), ((1 / 2 : ℂ) + i)) ^ 2 / (n + 1).factorial)
      simpa [decTerm] using h3
  · rw [decTerm, decTerm, norm_mul, norm_mul, norm_prod, norm_prod]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
      (norm_nonneg _)
    rw [norm_inv, norm_inv]
    have h2 : ‖(5 / 4 + I * (0 : ℝ) + i : ℂ)‖ = 5 / 4 + i := by
      rw [ofReal_zero, mul_zero, add_zero, show (5 / 4 + i : ℂ) = ((5 / 4 + i : ℝ) : ℂ) by
        push_cast; ring, norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2]
    exact inv_anti₀ (by positivity) (norm_factor_ge ξ i)

/-- `|Γ(3/4+iξ)|²/(|Γ(1/4+iξ)|² |1/4+iξ|) → 1`: Gauss's theorem gives
`₂F₁(1/2, 1/2; z+1; 1) = z Γ(z)²/Γ(z+1/2)²`. -/
lemma tendsto_Gamma_quot : Tendsto (fun ξ : ℝ => ‖Gamma (3 / 4 + I * ξ)‖ ^ 2 /
    (‖Gamma (1 / 4 + I * ξ)‖ ^ 2 * ‖(1 / 4 + I * ξ : ℂ)‖)) (cocompact ℝ) (𝓝 1) := by
  have h := (tendsto_hyp_one.norm).inv₀ (by simp)
  rw [norm_one, inv_one] at h
  refine h.congr fun ξ => ?_
  have hz : (1 / 4 + I * ξ : ℂ) ≠ 0 := fun h => by
    have := congr_arg re h; simp at this
  rw [gauss_sum (by norm_num) (by norm_num) (by simp; norm_num),
    show (5 / 4 + I * ξ - 1 / 2 : ℂ) = 3 / 4 + I * ξ by ring,
    show (3 / 4 + I * ξ - 1 / 2 : ℂ) = 1 / 4 + I * ξ by ring,
    show (5 / 4 + I * ξ : ℂ) = 1 / 4 + I * ξ + 1 by ring, Gamma_add_one _ hz, norm_div, norm_mul,
    norm_mul, norm_mul, inv_div]
  ring

/-- `|Γ(1/4+iξ)|² |Γ(3/4+iξ)|² = 2π²/cosh(2πξ)`, by the reflection formula. -/
lemma norm_Gamma_quarter_mul (ξ : ℝ) :
    ‖Gamma (1 / 4 + I * ξ)‖ ^ 2 * ‖Gamma (3 / 4 + I * ξ)‖ ^ 2 =
      2 * π ^ 2 / Real.cosh (2 * π * ξ) := by
  have h1 := Gamma_mul_Gamma_one_sub (1 / 4 + I * ξ)
  have h2 := conj_Gamma_line (3 / 4) ξ
  push_cast at h2
  rw [show (1 - (1 / 4 + I * ξ) : ℂ) = 3 / 4 - I * ξ by ring, ← h2] at h1
  have h3 := congr_arg (fun w => ‖w‖ ^ 2) h1
  simp only [norm_mul, norm_div, RCLike.norm_conj, norm_real] at h3
  rw [mul_pow, div_pow, Real.norm_of_nonneg Real.pi_pos.le] at h3
  rw [h3]
  have h4 : ‖sin (π * (1 / 4 + I * ξ))‖ ^ 2 = Real.cosh (2 * π * ξ) / 2 := by
    rw [show (π * (1 / 4 + I * ξ) : ℂ) = ((π / 4 : ℝ) : ℂ) + ((π * ξ : ℝ) : ℂ) * I by
      push_cast; ring, sin_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sinh,
      ← normSq_eq_norm_sq, ← ofReal_mul, ← ofReal_mul, normSq_add_mul_I, Real.sin_pi_div_four,
      Real.cos_pi_div_four, mul_pow, mul_pow, div_pow, Real.sq_sqrt two_pos.le,
      show 2 * π * ξ = 2 * (π * ξ) by ring, Real.cosh_two_mul]
    ring
  rw [h4]
  have := Real.cosh_pos (2 * π * ξ)
  field_simp

/-- **Remark 2.1** and Step 5 of the proof of Theorem 2.3, the decay of the density:
`|Γ(3/4+iξ)|² ∼ 2π |ξ|^{1/2} e^{-π|ξ|}` for `|ξ| → ∞`. -/
theorem density_decay : Asymptotics.IsEquivalent (cocompact ℝ)
    (fun ξ : ℝ => ‖Gamma (3 / 4 + I * ξ)‖ ^ 2)
    (fun ξ : ℝ => 2 * π * |ξ| ^ (1 / 2 : ℝ) * Real.exp (-(π * |ξ|))) := by
  have habs : Tendsto (fun ξ : ℝ => |ξ|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  have h0 : ∀ᶠ ξ : ℝ in cocompact ℝ, 0 < |ξ| := habs.eventually (eventually_gt_atTop 0)
  have hne : ∀ᶠ ξ : ℝ in cocompact ℝ,
      2 * π * |ξ| ^ (1 / 2 : ℝ) * Real.exp (-(π * |ξ|)) ≠ 0 := by
    filter_upwards [h0] with ξ hξ
    have := Real.pi_pos
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  -- `|1/4 + iξ|/|ξ| → 1`
  have t1 : Tendsto (fun ξ : ℝ => ‖(1 / 4 + I * ξ : ℂ)‖ / |ξ|) (cocompact ℝ) (𝓝 1) := by
    have h1 : Tendsto (fun ξ : ℝ => 1 + 1 / 4 * |ξ|⁻¹) (cocompact ℝ) (𝓝 1) := by
      have h := ((tendsto_inv_atTop_zero.comp habs).const_mul (1 / 4)).const_add 1
      rw [mul_zero, add_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [h0] with ξ hξ
      rw [le_div_iff₀ hξ, one_mul]
      refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
      simp
    · filter_upwards [h0] with ξ hξ
      rw [div_le_iff₀ hξ]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_I, norm_real, Real.norm_eq_abs, one_mul]
      field_simp
      norm_num
      ring
  -- `e^{2π|ξ|}/(2 cosh 2πξ) → 1`
  have t2 : Tendsto (fun ξ : ℝ => Real.exp (2 * π * |ξ|) / (2 * Real.cosh (2 * π * ξ)))
      (cocompact ℝ) (𝓝 1) := by
    have h1 : Tendsto (fun ξ : ℝ => (1 + Real.exp (-(4 * π * |ξ|)))⁻¹) (cocompact ℝ) (𝓝 1) := by
      have h2 : Tendsto (fun ξ : ℝ => Real.exp (-(4 * π * |ξ|))) (cocompact ℝ) (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (habs.const_mul_atTop (by positivity))
      simpa using (h2.const_add 1).inv₀ (by norm_num)
    refine h1.congr fun ξ => ?_
    have h3 : 2 * Real.cosh (2 * π * ξ) =
        Real.exp (2 * π * |ξ|) * (1 + Real.exp (-(4 * π * |ξ|))) := by
      rw [← Real.cosh_abs, abs_mul, abs_of_pos (by positivity), Real.cosh_eq, mul_add, mul_one,
        ← Real.exp_add]
      ring_nf
    rw [h3, div_mul_cancel_left₀ (Real.exp_pos _).ne']
  have h4 := ((tendsto_Gamma_quot.mul t1).mul t2).sqrt
  rw [mul_one, mul_one, Real.sqrt_one] at h4
  refine h4.congr' ?_
  filter_upwards [h0] with ξ hξ
  rw [Pi.div_apply]
  have hB : 0 < ‖Gamma (1 / 4 + I * ξ)‖ := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp))
  have hA : 0 < ‖Gamma (3 / 4 + I * ξ)‖ := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp))
  have hz : 0 < ‖(1 / 4 + I * ξ : ℂ)‖ := norm_pos_iff.2 fun h => by
    have := congr_arg re h; simp at this
  have hc := Real.cosh_pos (2 * π * ξ)
  have h5 := norm_Gamma_quarter_mul ξ
  have h6 : (|ξ| ^ (1 / 2 : ℝ)) ^ 2 = |ξ| := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hξ.le]
  have h7 : Real.exp (-(π * |ξ|)) ^ 2 = (Real.exp (2 * π * |ξ|))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, div_pow, mul_pow,
    mul_pow, h6, h7]
  rw [eq_div_iff hc.ne'] at h5
  generalize ‖Gamma (1 / 4 + I * ξ)‖ = B at *
  generalize ‖Gamma (3 / 4 + I * ξ)‖ = A at *
  generalize ‖(1 / 4 + I * ξ : ℂ)‖ = w at *
  field_simp
  linear_combination -h5

/-- **Remark 2.1**: the density `T̃_{3/2}(ξ)` decays like `|ξ|^{1/2} e^{-π|ξ|}`; the quotient tends
to `2π/Γ(3/2) = 4√π`. -/
theorem symbolT_decay : Asymptotics.IsEquivalent (cocompact ℝ) symbolT
    (fun ξ : ℝ => 4 * √π * (|ξ| ^ (1 / 2 : ℝ) * Real.exp (-(π * |ξ|)))) := by
  have h := density_decay.mul (Asymptotics.IsEquivalent.refl
    (u := fun _ : ℝ => (Real.Gamma (3 / 2))⁻¹) (l := cocompact ℝ))
  have hG : Real.Gamma (3 / 2) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hs : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  refine (h.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun ξ => ?_
    simp only [Pi.mul_apply, symbolT, div_eq_mul_inv]
  · refine Eventually.of_forall fun ξ => ?_
    simp only [Pi.mul_apply]
    rw [hG]
    field_simp
    rw [Real.sq_sqrt Real.pi_pos.le]
    ring

end NAKFractions
