/-
"Every Context Casts a Shadow", Lemma 5.5 and the example after it: `g(τ) = η(24τ)` with `k = 3/2`
and `N = 576` satisfies the hypotheses of Theorem 4.8 and Lemma 5.5.

`EtaCusp.lean` has `η(24τ)` as a cusp form of weight `1/2` for `Γ₀(24)` with a multiplier that is
not specified. Here the multiplier is shown to be `1` at `T` and at `(1, 0; -576, 1)`: the first
because `η(z + 24) = η(z)`, the second because `-1/z' = -1/z + 24` for `z = 24τ` and
`z' = 24τ/(1-576τ)`, so the law of `η` under `z ↦ -1/z` gives
`η(z') = (z/z')^{1/2} η(z)` with `z/z' = 1 - 576τ`. The coefficients of `η(24τ)` are bounded, so
the constant of Lemma 5.5 is at most `C₀ (1+Y)^{k+7} (1+1/ε)^{2k+12}`.
-/
import ContextShadow.GraphNormPolynomial
import ContextShadow.AxisEta

namespace ContextShadow

open Complex hiding eta
open Set Filter Topology MatrixGroups ModularForm RecencyOperator
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-- `η(z + 24) = η(z)`. -/
lemma eta_add_24 (z : ℂ) : eta (z + 24) = eta z := by
  rw [ModularForm.eta, ModularForm.eta]
  congr 1
  · rw [Function.Periodic.qParam, Function.Periodic.qParam]
    have h : 2 * (Real.pi : ℂ) * I * (z + 24) / ((24 : ℝ) : ℂ) =
        2 * Real.pi * I * z / ((24 : ℝ) : ℂ) + 2 * Real.pi * I := by push_cast; ring
    rw [h, exp_add, exp_two_pi_mul_I, mul_one]
  · refine tprod_congr fun n => ?_
    rw [eta_q_eq_cexp, eta_q_eq_cexp]
    have h : 2 * (Real.pi : ℂ) * I * (n + 1) * (z + 24) =
        2 * Real.pi * I * (n + 1) * z + ((24 * (n + 1) : ℕ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [h, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

/-- `η(-1/z) = (√i)⁻¹ z^{1/2} η(z)` on the upper half-plane. -/
lemma eta_neg_inv {z : ℂ} (hz : 0 < z.im) :
    eta (-1 / z) = (sqrt I)⁻¹ * (z ^ ((1 / 2 : ℝ) : ℂ) * eta z) := by
  have h3 := eta_comp_eq_csqrt_I_inv hz
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h3
  rw [h3]
  congr 2
  simp [sqrt]

/-- `(ab)^c = a^c b^c` for the principal branch if `Im a > 0 > Im b`. -/
lemma mul_cpow_of_im {a b : ℂ} (ha : 0 < a.im) (hb : b.im < 0) (c : ℂ) :
    (a * b) ^ c = a ^ c * b ^ c := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have h1 : Complex.log (a * b) = Complex.log a + Complex.log b :=
    Complex.log_mul ha0 hb0 ⟨by linarith [arg_nonneg_iff.2 ha.le, neg_pi_lt_arg b],
      by linarith [arg_le_pi a, arg_neg_iff.2 hb]⟩
  rw [cpow_def_of_ne_zero (mul_ne_zero ha0 hb0), cpow_def_of_ne_zero ha0, cpow_def_of_ne_zero hb0,
    h1, add_mul, exp_add]

/-- `η(24τ)` has the multiplier `1` at `(1, 0; -576, 1)`:
`η(24τ/(1-576τ)) = (1-576τ)^{1/2} η(24τ)`. -/
lemma eta_24_lower {τ : ℂ} (hτ : 0 < τ.im) : eta (24 * act (lowerN 576) τ) =
    den (lowerN 576) τ ^ ((1 / 2 : ℝ) : ℂ) * eta (24 * τ) := by
  have hD : den (lowerN 576) τ = 1 - 576 * τ := by simp [den, lowerN]; ring
  have hA : act (lowerN 576) τ = τ / (1 - 576 * τ) := by rw [act, hD]; simp [lowerN]
  have hDim : (1 - 576 * τ).im < 0 := by simp; linarith
  have hD0 : 1 - 576 * τ ≠ 0 := fun h => by rw [h] at hDim; simp at hDim
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hw : 0 < (24 * τ).im := by simp; linarith
  have hw' : 0 < (24 * (τ / (1 - 576 * τ))).im := by
    have := act_im_pos (lowerN 576) hτ
    rw [hA] at this
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    linarith
  have e1 : -1 / (24 * (τ / (1 - 576 * τ))) = -1 / (24 * τ) + 24 := by field_simp; ring
  have s1 := eta_neg_inv hw'
  rw [e1, eta_add_24, eta_neg_inv hw] at s1
  have hc : (sqrt I)⁻¹ ≠ 0 := by simp [sqrt]
  have s3 := mul_left_cancel₀ hc s1
  have key : (24 * τ) ^ ((1 / 2 : ℝ) : ℂ) = (24 * (τ / (1 - 576 * τ))) ^ ((1 / 2 : ℝ) : ℂ) *
      (1 - 576 * τ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [← mul_cpow_of_im hw' hDim, mul_assoc, div_mul_cancel₀ _ hD0]
  have hne : (24 * (τ / (1 - 576 * τ))) ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
    simp [cpow_eq_zero_iff, hτ0, hD0]
  rw [key, mul_assoc] at s3
  rw [hA, hD]
  exact (mul_left_cancel₀ hne s3).symm

/-- **The hypotheses of Theorem 4.8 and Lemma 5.5 hold for `g(τ) = η(24τ)`** with `k = 3/2` and
`N = 576`: it is a cusp form of weight `2 - k = 1/2` for `Γ₀(576)` with a multiplier that is `1` at
`T` and at `(1, 0; -576, 1)`. -/
theorem eta_24_hypotheses : ∃ ν : SL(2, ℤ) → ℂ,
    IsCuspForm (2 - (3 / 2 : ℝ)) ν (CongruenceSubgroup.Gamma0 576) (fun τ => eta (24 * τ)) ∧
      ν ModularGroup.T = 1 ∧ ν (lowerN 576) = 1 := by
  classical
  obtain ⟨ν₀, h0⟩ := eta_isCuspForm (N := 24) (by norm_num)
  have hg : (fun τ : ℂ => eta (((24 : ℕ) : ℂ) * τ)) = fun τ => eta (24 * τ) := by
    funext τ; norm_num
  rw [hg] at h0
  have hsub : ∀ γ ∈ CongruenceSubgroup.Gamma0 576, γ ∈ CongruenceSubgroup.Gamma0 24 := by
    intro γ hγ
    rw [CongruenceSubgroup.Gamma0_mem] at hγ ⊢
    have h1 : ((576 : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_trans (by norm_num) h1)
  rw [show (2 - (3 / 2 : ℝ)) = 1 / 2 by norm_num]
  refine ⟨Function.update (Function.update ν₀ ModularGroup.T 1) (lowerN 576) 1,
    ⟨⟨h0.holo, fun γ hγ => ?_, fun γ hγ τ hτ => ?_, h0.bdd⟩, h0.zero⟩, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs
    · simp
    · simp
    · exact h0.norm_mult γ (hsub γ hγ)
  · simp only [Function.update_apply]
    split_ifs with h1 h2
    · rw [h1, one_mul]
      exact eta_24_lower hτ
    · have e1 : act ModularGroup.T τ = τ + 1 := by simp [act, den, ModularGroup.T]
      have e2 : den ModularGroup.T τ = 1 := by simp [den, ModularGroup.T]
      rw [h2, e1, e2, one_cpow, one_mul, one_mul, mul_add, mul_one, eta_add_24]
    · exact h0.law γ (hsub γ hγ) τ hτ
  · simp [Function.update_apply]
  · simp

/-- **Lemma 5.5 for `g(τ) = η(24τ)`**, `k = 3/2`, `N = 576`. The coefficients are bounded, so the
exponent of `1 + 1/ε` is `2k + 12 = 15`: there is a constant `C₀` such that for all `0 < ε < Y` and
every mesh of width `δ` the quadrature residual `R` lies in `H²` and `‖R‖² + E(R) + ‖L_k R‖² ≤
C₀ (1+Y)^{17/2} (1+1/ε)^{15} (δ² + e^{-2πY} + e^{-2π/(576ε)})²`. -/
theorem graph_norm_residual_eta : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε Y : ℝ, 0 < ε → ε < Y →
    ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ →
      H2Dom (3 / 2) ε Y (shadowResidual (3 / 2) (fun τ => eta (24 * τ)) M r)
        (deriv (shadowResidual (3 / 2) (fun τ => eta (24 * τ)) M r)) ∧
      graphNormSq (3 / 2) ε Y (shadowResidual (3 / 2) (fun τ => eta (24 * τ)) M r)
        (deriv (shadowResidual (3 / 2) (fun τ => eta (24 * τ)) M r)) ≤
          C₀ * (1 + Y) ^ (17 / 2 : ℝ) * (1 + 1 / ε) ^ (15 : ℝ) * errScale 576 ε Y δ ^ 2 := by
  obtain ⟨ν, h, hT, hL⟩ := eta_24_hypotheses
  obtain ⟨C, hC, hd⟩ : ∃ C : ℝ, 0 ≤ C ∧ AxisDecay (3 / 2) 576 (fun τ => eta (24 * τ)) C :=
    h.axis_decay (by norm_num) (T_mem_Gamma0 576) hT (lowerN_mem_Gamma0 576) hL
  have hbA : ∀ n : ℕ, ‖etaCoeff n‖ ≤ 1 * ((n + 1 : ℕ) : ℝ) ^ 0 := fun n => by
    simpa using norm_etaCoeff_le n
  refine ⟨polyConst 576 C 1 0 (3 / 2), polyConst_nonneg _ _ _ _ _, fun ε Y hε hY δ M r hr => ?_⟩
  have h1 := graph_norm_residual_poly (by norm_num) (by norm_num) hC hd eta_isQSeries hbA hε hY hr
  have e1 : (3 / 2 : ℝ) + 7 = 17 / 2 := by norm_num
  have e2 : 2 * ((3 / 2 : ℝ) + (0 : ℕ) + 6) = 15 := by norm_num
  rwa [e1, e2] at h1

end ContextShadow
