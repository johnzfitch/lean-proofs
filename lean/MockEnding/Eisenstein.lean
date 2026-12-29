/-
"The Mock Ending Completed", Section 8, the paragraph after Theorem 8.2: the cusp condition of
Theorem 8.2(iii) is needed. The Eisenstein series `E₂` has weight `2` and the constant shadow
`-3/π`. It satisfies all the other hypotheses, but it has moderate growth itself. So it lies in
`𝔐_hol`, and its class there is zero.

The Eichler integral of a constant `c` for `k = 2` is `conj(c)/Im τ`, and `E₂ - 3/(π Im τ)` is
invariant. The transformation law of `E₂` and its expansion are in Mathlib. The growth of `E₂`
follows from `σ₁(n) ≤ n²` and `n² e^{-2πny} ≤ y^{-4}/n²`.
-/
import MockEnding.Holomorphic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ZetaValues

namespace MockEnding

open CompletionMachine ContextShadow MulOpposite Complex EisensteinSeries
open UpperHalfPlane hiding I
open MeasureTheory Filter Topology
open scoped MatrixGroups ComplexConjugate Manifold ArithmeticFunction.sigma ModularForm

/-! ### The growth of `E₂` -/

/-- `E₂` has moderate growth: `|E₂(τ)| ≤ 1 + 4π² (Im τ)^{-4}`. -/
theorem modGrowth_E2 : ModGrowth E2 := by
  refine ⟨40, 1, 4, by norm_num, one_pos, by norm_num, fun τ => ?_⟩
  have hy := τ.im_pos
  set y := τ.im with hyd
  have h1 : HasSum (fun m : ℕ => (if m = 0 then (1 : ℝ) else 0) + 24 * y ^ (-4 : ℝ) *
      (1 / (m : ℝ) ^ 2)) (1 + 24 * y ^ (-4 : ℝ) * (Real.pi ^ 2 / 6)) :=
    (hasSum_ite_eq 0 (1 : ℝ)).add (hasSum_zeta_two.mul_left _)
  have hy4 : y ^ (-4 : ℝ) = (y ^ 4)⁻¹ := by
    rw [Real.rpow_neg hy.le]; norm_cast
  have h2 : ∀ m : ℕ, ‖(if m = 0 then 1 else -24 * σ 1 m : ℂ) •
      cexp (2 * Real.pi * I * τ) ^ m‖ ≤
      (if m = 0 then (1 : ℝ) else 0) + 24 * y ^ (-4 : ℝ) * (1 / (m : ℝ) ^ 2) := by
    intro m
    by_cases hm : m = 0
    · simp [hm]
    have hm0 : 0 < (m : ℝ) := by positivity
    have e1 : ‖cexp (2 * Real.pi * I * τ) ^ m‖ = Real.exp (-(2 * Real.pi * (m * y))) := by
      rw [norm_pow, Complex.norm_exp, ← Real.exp_nat_mul]
      congr 1
      simp [hyd]
      ring
    have e2 : (σ 1 m : ℝ) ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 m
    have e3 : (m * y) ^ 4 ≤ Real.exp (2 * Real.pi * (m * y)) := by
      have hx : 0 ≤ m * y := by positivity
      have e4 := Real.pow_div_factorial_le_exp (2 * Real.pi * (m * y))
        (by positivity) 4
      refine le_trans ?_ e4
      have e5 : (24 : ℝ) ≤ (2 * Real.pi) ^ 4 := by
        have : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        calc (24 : ℝ) ≤ 6 ^ 4 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 4
      rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num [Nat.factorial], mul_pow _ (m * y),
        le_div_iff₀ (by norm_num)]
      nlinarith [pow_nonneg hx 4]
    have e6 : Real.exp (-(2 * Real.pi * (m * y))) ≤ ((m * y) ^ 4)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) e3
    rw [ite_eq_right hm, ite_eq_right hm, zero_add, norm_smul, e1, norm_mul, norm_neg,
      Complex.norm_natCast, Complex.norm_ofNat, hy4]
    calc 24 * (σ 1 m : ℝ) * Real.exp (-(2 * Real.pi * (m * y))) ≤
          24 * (m : ℝ) ^ 2 * ((m * y) ^ 4)⁻¹ := by gcongr
      _ = _ := by field_simp
  have h3 : ‖E2 τ‖ ≤ 1 + 24 * y ^ (-4 : ℝ) * (Real.pi ^ 2 / 6) := by
    rw [← (hasSum_qExpansion_E2 (z := τ)).tsum_eq]
    exact tsum_of_norm_bounded h1 h2
  refine h3.trans ?_
  have h4 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
  have h5 : 0 < y ^ (-4 : ℝ) := Real.rpow_pos_of_pos hy _
  have h6 : 0 ≤ ‖(τ : ℂ)‖ ^ (1 : ℝ) := by positivity
  nlinarith

/-! ### The Eichler integral of a constant -/

lemma integral_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫ s in Set.Ioi (0 : ℝ), ((a + s) ^ 2)⁻¹ = a⁻¹ := by
  have h1 : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s => -(a + s)⁻¹) (((a + s) ^ 2)⁻¹) s := by
    intro s hs
    have h2 : a + s ≠ 0 := (add_pos_of_pos_of_nonneg ha hs).ne'
    have h3 := (((hasDerivAt_id' s).const_add a).inv h2).neg
    refine h3.congr_deriv ?_
    rw [neg_div, neg_neg, one_div]
  have h2 : Tendsto (fun s => -(a + s)⁻¹) atTop (𝓝 0) := by
    rw [← neg_zero]
    exact (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ a tendsto_id)).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' h1 (fun s _ => by positivity) h2]
  simp

/-- For `k = 2` the Eichler integral of the constant function `c` is `conj(c)/Im τ`. -/
theorem eichler_const (c : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    eichler 2 (fun _ => c) τ = conj c / τ.im := by
  have h1 : ∀ s : ℝ, form 2 (fun _ => c) τ (-conj τ + s * I) * I =
      -(conj c * I) * (((2 * τ.im + s) ^ 2)⁻¹ : ℝ) := by
    intro s
    have h2 : -conj τ + s * I + τ = ((2 * τ.im + s : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp
      · simp; ring
    rw [form, h2, ofReal_ofNat, cpow_neg, cpow_ofNat, mul_pow, I_sq]
    push_cast
    rw [mul_neg_one, inv_neg]
    ring
  rw [eichler, rayInt]
  simp_rw [h1]
  rw [integral_const_mul, integral_complex_ofReal, integral_inv_sq (by linarith), ck, ofReal_ofNat,
    show (2 : ℂ) - 1 = 1 by norm_num, cpow_one]
  have h3 : (τ.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ.ne'
  push_cast
  field_simp
  linear_combination (-conj c) * I_sq

/-! ### The example -/

lemma isUnitaryMultiplier_two : IsUnitaryMultiplier 2 (fun _ => 1) ⊤ := by
  refine ⟨fun _ _ => norm_one, fun A _ B _ τ hτ => ?_⟩
  simp only [one_mul, ofReal_ofNat, cpow_ofNat]
  rw [den_mul A B hτ, mul_pow]

lemma isModular_const (c : ℂ) :
    IsModular (2 - 2) (fun _ => conj (1 : ℂ)) ⊤ (fun _ => c) := by
  refine ⟨differentiableOn_const c, fun _ _ => by simp, fun γ _ τ _ => by simp, fun A => ?_⟩
  exact ⟨‖c‖, 0, fun τ _ => by simp [atCusp]⟩

/-- `E₂` as an element of the space of all functions with the slash action of weight `2`. -/
noncomputable def eTwo : HFun isUnitaryMultiplier_two := E2

/-- The constant shadow `-3/π` of `E₂`. -/
noncomputable def eTwoShadow : ℂ → ℂ := fun _ => ((-3 / Real.pi : ℝ) : ℂ)

/-- `E₂ - 3/(π Im τ)` is invariant under the slash action of weight `2`. -/
theorem E2_completion_invariant (γ : (⊤ : Subgroup SL(2, ℤ))) :
    op γ • (eTwo + eichlerFun isUnitaryMultiplier_two eTwoShadow) =
      eTwo + eichlerFun isUnitaryMultiplier_two eTwoShadow := by
  funext τ
  rw [slash_apply]
  change ((1 : ℂ) * den γ τ ^ ((2 : ℝ) : ℂ))⁻¹ * (E2 ((γ : SL(2, ℤ)) • τ) +
    eichler 2 (fun _ => ((-3 / Real.pi : ℝ) : ℂ)) (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ)) =
      E2 τ + eichler 2 (fun _ => ((-3 / Real.pi : ℝ) : ℂ)) (τ : ℂ)
  have hy : (τ.im : ℂ) ≠ 0 := ofReal_ne_zero.2 τ.im_ne_zero
  have hd := den_ne_zero (γ : SL(2, ℤ)) τ.im_ne_zero
  have h1 := congrFun (E2_slash_action (γ : SL(2, ℤ))) τ
  rw [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2, riemannZeta_two,
    show denom ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = den γ τ by
      rw [ModularGroup.denom_apply]; rfl, zpow_neg, zpow_ofNat] at h1
  have h2 : ((((γ : SL(2, ℤ)) • τ : ℍ) : ℂ).im : ℂ) = τ.im / (den γ τ * conj (den γ τ)) := by
    rw [← act_coe, act_im, mul_conj]
    push_cast
    rfl
  have h3 : conj (den γ τ) = den γ τ - 2 * I * ((γ : SL(2, ℤ)) 1 0 : ℂ) * τ.im := by
    apply Complex.ext
    · simp [den]
    · simp [den]; ring
  have hcd : conj (den γ τ) ≠ 0 := (map_ne_zero _).2 hd
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [eichler_const _ ((γ : SL(2, ℤ)) • τ).im_pos, eichler_const _ τ.im_pos, h2, conj_ofReal,
    ofReal_ofNat, cpow_ofNat, one_mul]
  have h4 : E2 ((γ : SL(2, ℤ)) • τ) * (den γ τ ^ 2)⁻¹ =
      E2 τ - 6 * I * ((γ : SL(2, ℤ)) 1 0 : ℂ) / (Real.pi * den γ τ) := by
    rw [h1]
    field_simp
  have h5 : (den γ τ ^ 2)⁻¹ * (((-3 / Real.pi : ℝ) : ℂ) /
      (τ.im / (den γ τ * conj (den γ τ)))) = ((-3 / Real.pi : ℝ) : ℂ) / τ.im +
        6 * I * ((γ : SL(2, ℤ)) 1 0 : ℂ) / (Real.pi * den γ τ) := by
    rw [h3]
    push_cast
    field_simp
    ring
  rw [mul_add, mul_comm _ (E2 _), h4]
  change _ + (den γ τ ^ 2)⁻¹ * (((-3 / Real.pi : ℝ) : ℂ) / (τ.im / _)) = _ + _ / (τ.im : ℂ)
  rw [h5]
  ring

/-- **Section 8**, the paragraph after Theorem 8.2: the cusp condition of part (iii) is needed. For
`Γ = SL₂(ℤ)`, `k = 2` and the trivial multiplier let `F = E₂`, and let `g` be the constant `-3/π`,
a modular form of weight `0` that is not a cusp form. Then `F` is holomorphic, `g ≠ 0` and `F + g*`
is invariant, but `F ∈ 𝔐_hol`, so `[D(F)] = 0` in `H¹(Γ, 𝔐_hol)`. -/
theorem cusp_condition_needed :
    IsModular (2 - 2) (fun _ => conj (1 : ℂ)) ⊤ eTwoShadow ∧ (∀ τ, eTwoShadow τ ≠ 0) ∧
      MDiff (eTwo : ℍ → ℂ) ∧
      (∀ γ : (⊤ : Subgroup SL(2, ℤ)),
        op γ • (eTwo + eichlerFun isUnitaryMultiplier_two eTwoShadow) =
          eTwo + eichlerFun isUnitaryMultiplier_two eTwoShadow) ∧
      eTwo ∈ holMod isUnitaryMultiplier_two ∧
      ∃ h : IsCoefficientModule (⊤ : Subgroup SL(2, ℤ)) (holMod isUnitaryMultiplier_two) eTwo,
        defClass h = 0 := by
  have h1 : eTwo ∈ holMod isUnitaryMultiplier_two := ⟨E2_mdifferentiable, modGrowth_E2⟩
  have h2 : IsCoefficientModule (⊤ : Subgroup SL(2, ℤ)) (holMod isUnitaryMultiplier_two) eTwo :=
    ⟨fun γ a ha => holMod_stable _ γ a ha, fun γ => sub_mem (holMod_stable _ γ _ h1) h1⟩
  exact ⟨isModular_const _, fun _ => ofReal_ne_zero.2 (div_ne_zero (by norm_num) Real.pi_ne_zero),
    E2_mdifferentiable, E2_completion_invariant, h1, h2, (defClass_eq_zero_of_mem h2 h1).2.2⟩

end MockEnding
