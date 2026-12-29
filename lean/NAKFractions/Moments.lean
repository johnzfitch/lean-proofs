/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", proof of Theorem 2.3, Step 5: the
even moments `μ_{2n}` of `dν_{3/2}`.

The paper uses three facts for Carleman's criterion. They are proved here:
`μ_{2n} ∼ 2 Γ(2n+3/2) π^{-2n-3/2}/Γ(3/2)` (`moment_asymptotic`), `μ_{2n}^{-1/(2n)} ∼ πe/(2n)`
(`moment_root`), and the divergence of `∑ μ_{2n}^{-1/(2n)}` (`carleman_series`). The criterion
itself is not formalized; `Determinacy.lean` proves in another way that the moments determine
`dν_{3/2}`.

The first formula comes from the decay of the density (`density_decay`). The density `f` and its
leading term `g` satisfy `|f - g| ≤ ε g` for `|ξ| > R`, and the part with `|ξ| ≤ R` contributes at
most `R^{2n} ∫ (f + g)`, which is small against `Γ(2n+3/2) π^{-2n}`. The second formula follows with
Stirling's formula for `m!` and `m! ≤ Γ(m+3/2) ≤ (m+1)!`.
-/
import NAKFractions.Decay
import NAKFractions.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

namespace NAKFractions

open MeasureTheory Filter Topology Set Asymptotics
open scoped Real Nat

/-! ### The leading term -/

/-- The leading term `2 Γ(2n+3/2) π^{-2n-3/2}/Γ(3/2)` of the even moments. -/
noncomputable def momLead (n : ℕ) : ℝ :=
  2 * Real.Gamma (2 * n + 3 / 2) * π ^ (-(2 * n : ℝ) - 3 / 2) / Real.Gamma (3 / 2)

lemma momLead_pos (n : ℕ) : 0 < momLead n := by
  have h1 : 0 < Real.Gamma (2 * n + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  rw [momLead]; positivity

/-- `∫ ξ^{2n} |ξ|^{1/2} e^{-π|ξ|} dξ/Γ(3/2) = 2 Γ(2n+3/2) π^{-2n-3/2}/Γ(3/2)`. -/
lemma integral_momLead (n : ℕ) :
    ∫ ξ : ℝ, ξ ^ (2 * n) * (|ξ| ^ (1 / 2 : ℝ) * Real.exp (-(π * |ξ|)) / Real.Gamma (3 / 2)) =
      momLead n := by
  have e1 : ∀ ξ : ℝ, ξ ^ (2 * n) * (|ξ| ^ (1 / 2 : ℝ) * Real.exp (-(π * |ξ|)) /
      Real.Gamma (3 / 2)) =
      (fun t : ℝ => t ^ (2 * n) * (t ^ (1 / 2 : ℝ) * Real.exp (-(π * t)) /
        Real.Gamma (3 / 2))) |ξ| := fun ξ => by
    simp only [pow_mul, sq_abs]
  simp_rw [e1]
  rw [integral_comp_abs (f := fun t : ℝ => t ^ (2 * n) * (t ^ (1 / 2 : ℝ) * Real.exp (-(π * t)) /
        Real.Gamma (3 / 2)))]
  have e2 : ∫ t in Ioi (0 : ℝ), t ^ (2 * n) * (t ^ (1 / 2 : ℝ) * Real.exp (-(π * t)) /
      Real.Gamma (3 / 2)) = ∫ t in Ioi (0 : ℝ), (Real.Gamma (3 / 2))⁻¹ *
        (t ^ ((2 * n + 3 / 2 : ℝ) - 1) * Real.exp (-(π * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h : t ^ ((2 * n + 3 / 2 : ℝ) - 1) = t ^ (2 * n) * t ^ (1 / 2 : ℝ) := by
      rw [show (2 * n + 3 / 2 : ℝ) - 1 = (2 * n : ℕ) + 1 / 2 by push_cast; ring,
        Real.rpow_add ht, Real.rpow_natCast]
    rw [h, div_eq_mul_inv]; ring
  rw [e2, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) Real.pi_pos,
    momLead, one_div, Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le,
    show -(2 * n + 3 / 2 : ℝ) = -(2 * n : ℝ) - 3 / 2 by ring]
  ring

lemma integrable_momLead (n : ℕ) : Integrable fun ξ : ℝ =>
    ξ ^ (2 * n) * (|ξ| ^ (1 / 2 : ℝ) * Real.exp (-(π * |ξ|)) / Real.Gamma (3 / 2)) := by
  by_contra h
  exact (momLead_pos n).ne' ((integral_momLead n).symm.trans (integral_undef h))

/-! ### The even moments -/

/-- The moments as Lebesgue integrals. -/
lemma moment_eq (n : ℕ) : Integrable (fun ξ : ℝ => ξ ^ n * (symbolT ξ / (2 * π))) ∧
    ∫ ξ, ξ ^ n ∂nuA = ∫ ξ : ℝ, ξ ^ n * (symbolT ξ / (2 * π)) := by
  have h0 : ∀ ξ, 0 ≤ symbolT ξ / (2 * π) := fun ξ =>
    div_nonneg (symbolT_pos ξ).le (by positivity)
  have hm : Measurable fun ξ => ENNReal.ofReal (symbolT ξ / (2 * π)) := by
    have h1 : symbolT = symb (3 / 4) := funext symbolT_eq
    rw [h1]
    exact ((continuous_symb (by norm_num)).measurable.div_const _).ennreal_ofReal
  have hf : ∀ᵐ ξ : ℝ, ENNReal.ofReal (symbolT ξ / (2 * π)) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e : ∀ ξ : ℝ, (ENNReal.ofReal (symbolT ξ / (2 * π))).toReal • ξ ^ n =
      ξ ^ n * (symbolT ξ / (2 * π)) := fun ξ => by
    rw [ENNReal.toReal_ofReal (h0 ξ), smul_eq_mul, mul_comm]
  constructor
  · have h := integrable_pow_nuA n
    rw [nuA, integrable_withDensity_iff_integrable_smul' hm hf] at h
    exact h.congr (Eventually.of_forall e)
  · rw [nuA, integral_withDensity_eq_integral_toReal_smul hm hf]
    exact integral_congr_ae (Eventually.of_forall e)

/-- `R^{2n}` is small against the leading term. -/
lemma tendsto_pow_div_momLead (R : ℝ) : Tendsto (fun n : ℕ => R ^ (2 * n) / momLead n) atTop
    (𝓝 0) := by
  have h2 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have h1 := ((FloorSemiring.tendsto_pow_div_factorial_atTop (R * π)).comp
    (tendsto_id.const_mul_atTop' two_pos)).const_mul (Real.Gamma (3 / 2) * π ^ (3 / 2 : ℝ) / 2)
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ h1
  · exact div_nonneg (by rw [pow_mul]; positivity) (momLead_pos n).le
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h3 : ((2 * n)! : ℝ) ≤ Real.Gamma (2 * n + 3 / 2) := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← Real.Gamma_nat_eq_factorial]
    push_cast
    exact Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp; linarith) (by simp; linarith)
      (by linarith)
  have h4 : π ^ (-(2 * n : ℝ) - 3 / 2) = (π ^ (2 * n) * π ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show -(2 * n : ℝ) - 3 / 2 = -((2 * n : ℕ) + 3 / 2) by push_cast; ring,
      Real.rpow_neg Real.pi_pos.le, Real.rpow_add Real.pi_pos, Real.rpow_natCast]
  have h5 : (0 : ℝ) < (2 * n)! := by exact_mod_cast (2 * n).factorial_pos
  have h6 : 0 ≤ R ^ (2 * n) := by rw [pow_mul]; positivity
  have h7 : 0 < π ^ (3 / 2 : ℝ) := by positivity
  rw [momLead, h4]
  simp only [Function.comp, id]
  calc R ^ (2 * n) / (2 * Real.Gamma (2 * n + 3 / 2) * (π ^ (2 * n) * π ^ (3 / 2 : ℝ))⁻¹ /
        Real.Gamma (3 / 2)) =
      Real.Gamma (3 / 2) * π ^ (3 / 2 : ℝ) / 2 *
        (R ^ (2 * n) * π ^ (2 * n) / Real.Gamma (2 * n + 3 / 2)) := by
        have : Real.Gamma (2 * n + 3 / 2) ≠ 0 := (h5.trans_le h3).ne'
        field_simp
    _ ≤ Real.Gamma (3 / 2) * π ^ (3 / 2 : ℝ) / 2 * ((R * π) ^ (2 * n) / (2 * n)!) := by
        rw [mul_pow]; gcongr

/-- **Theorem 2.3, Step 5**: the even moments of `dν_{3/2}` satisfy
`μ_{2n} ∼ 2 Γ(2n+3/2) π^{-2n-3/2}/Γ(3/2)`. -/
theorem moment_asymptotic : (fun n : ℕ => ∫ ξ, ξ ^ (2 * n) ∂nuA) ~[atTop]
    fun n : ℕ => 2 * Real.Gamma (2 * n + 3 / 2) * π ^ (-(2 * n : ℝ) - 3 / 2) /
      Real.Gamma (3 / 2) := by
  change _ ~[atTop] momLead
  have hG : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  -- the density and its leading term
  set f : ℝ → ℝ := fun ξ => symbolT ξ / (2 * π) with hf
  set g : ℝ → ℝ := fun ξ => |ξ| ^ (1 / 2 : ℝ) * Real.exp (-(π * |ξ|)) / Real.Gamma (3 / 2) with hg
  have f0 : ∀ ξ, 0 ≤ f ξ := fun ξ => div_nonneg (symbolT_pos ξ).le (by positivity)
  have g0 : ∀ ξ, 0 ≤ g ξ := fun ξ => by positivity
  have hfg : f ~[cocompact ℝ] g := by
    have h1 := density_decay.mul (IsEquivalent.refl
      (u := fun _ : ℝ => (2 * π * Real.Gamma (3 / 2))⁻¹) (l := cocompact ℝ))
    refine (h1.congr_left (Eventually.of_forall fun ξ => ?_)).congr_right
      (Eventually.of_forall fun ξ => ?_)
    · simp only [Pi.mul_apply, hf, symbolT]; field_simp
    · simp only [Pi.mul_apply, hg]; field_simp
  have if0 : ∀ n : ℕ, Integrable fun ξ => ξ ^ (2 * n) * f ξ := fun n => (moment_eq _).1
  have ig0 : ∀ n : ℕ, Integrable fun ξ => ξ ^ (2 * n) * g ξ := integrable_momLead
  set C := ∫ ξ, (f ξ + g ξ) with hC
  have ifg : Integrable fun ξ => f ξ + g ξ :=
    ((if0 0).add (ig0 0)).congr (Eventually.of_forall fun ξ => by simp)
  have p0 : ∀ (n : ℕ) (ξ : ℝ), 0 ≤ ξ ^ (2 * n) := fun n ξ => by rw [pow_mul]; positivity
  rw [IsEquivalent, isLittleO_iff]
  intro ε hε
  -- outside `[-R, R]` the two differ by at most `(ε/2) g`
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ ξ, R < |ξ| → |f ξ - g ξ| ≤ ε / 2 * g ξ := by
    have h1 := (isLittleO_iff.1 hfg) (half_pos hε)
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at h1
    obtain ⟨R, hR⟩ := eventually_atTop.1 h1
    refine ⟨R, fun ξ h => ?_⟩
    have := hR |ξ| h.le ξ rfl
    rwa [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (g0 ξ)] at this
  have key : ∀ n : ℕ, |(∫ ξ, ξ ^ (2 * n) ∂nuA) - momLead n| ≤
      ε / 2 * momLead n + R ^ (2 * n) * C := by
    intro n
    rw [(moment_eq _).2, ← integral_momLead, ← integral_sub (if0 n) (ig0 n),
      hC, ← integral_const_mul, ← integral_const_mul, ← integral_add ((ig0 n).const_mul _)
        (ifg.const_mul _)]
    refine (abs_integral_le_integral_abs).trans (integral_mono ((if0 n).sub (ig0 n)).abs
      (((ig0 n).const_mul _).add (ifg.const_mul _)) fun ξ => ?_)
    simp only
    rw [← mul_sub, abs_mul, abs_of_nonneg (p0 n ξ)]
    rcases lt_or_ge R |ξ| with h | h
    · have h1 := mul_le_mul_of_nonneg_left (hR ξ h) (p0 n ξ)
      have h2 := mul_nonneg (p0 n R) (add_nonneg (f0 ξ) (g0 ξ))
      linarith
    · have h1 : |f ξ - g ξ| ≤ f ξ + g ξ := abs_sub_le_iff.2
        ⟨by linarith [g0 ξ], by linarith [f0 ξ]⟩
      have h2 : ξ ^ (2 * n) ≤ R ^ (2 * n) := by
        rw [pow_mul, pow_mul R, ← sq_abs ξ]
        gcongr
      have h3 := mul_le_mul h2 h1 (abs_nonneg _) (p0 n R)
      have h4 : 0 ≤ ε / 2 * (ξ ^ (2 * n) * g ξ) := by
        have := mul_nonneg (p0 n ξ) (g0 ξ); positivity
      linarith
  have h1 := ((tendsto_pow_div_momLead R).mul_const C)
  rw [zero_mul] at h1
  filter_upwards [h1.eventually_lt_const (half_pos hε)] with n hn
  have h2 := momLead_pos n
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg h2.le]
  refine (key n).trans ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ h2] at hn
  linarith

/-! ### The roots of the moments -/

lemma tendsto_log_div : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- `log(m!)/m - log m → -1`. -/
lemma tendsto_log_factorial :
    Tendsto (fun m : ℕ => Real.log m ! / m - Real.log m) atTop (𝓝 (-1)) := by
  have t : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).div_atTop t
  have h2 := (h1.add (((tendsto_const_nhds (x := Real.log 2)).div_atTop t).const_mul (1 / 2))).add
    (tendsto_log_div.const_mul (1 / 2))
  have h3 := h2.const_add (-1)
  simp only [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul two_ne_zero hm'.ne',
    Real.log_div hm'.ne' (Real.exp_pos 1).ne', Real.log_exp]
  field_simp
  ring

/-- `log Γ(m+3/2)/m - log m → -1`. -/
lemma tendsto_log_Gamma :
    Tendsto (fun m : ℕ => Real.log (Real.Gamma (m + 3 / 2)) / m - Real.log m) atTop (𝓝 (-1)) := by
  have t : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (tendsto_log_factorial.add ((tendsto_const_nhds (x := Real.log 2)).div_atTop t)).add
    tendsto_log_div
  rw [add_zero, add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_log_factorial h1 ?_ ?_ <;>
  filter_upwards [eventually_ge_atTop 1] with m hm
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : (m ! : ℝ) ≤ Real.Gamma (m + 3 / 2) := by
      rw [← Real.Gamma_nat_eq_factorial]
      exact Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp; linarith) (by simp; linarith)
        (by linarith)
    have h3 := Real.log_le_log (by exact_mod_cast m.factorial_pos) h2
    gcongr
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : Real.Gamma (m + 3 / 2) ≤ (m ! : ℝ) * (2 * m) := by
      have h3 : Real.Gamma (m + 3 / 2) ≤ ((m + 1)! : ℝ) := by
        rw [← Real.Gamma_nat_eq_factorial]
        push_cast
        exact Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp; linarith) (by simp; linarith)
          (by linarith)
      refine h3.trans ?_
      rw [Nat.factorial_succ]
      push_cast
      rw [mul_comm]
      gcongr
      linarith
    have h4 : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
    have h3 := Real.log_le_log (Real.Gamma_pos_of_pos (by positivity)) h2
    rw [Real.log_mul h4.ne' (by positivity), Real.log_mul two_ne_zero (by positivity)] at h3
    have h5 : Real.log (Real.Gamma (m + 3 / 2)) / m ≤
        (Real.log m ! + (Real.log 2 + Real.log m)) / m := by gcongr
    have h6 : (Real.log m ! + (Real.log 2 + Real.log m)) / m =
        Real.log m ! / m + Real.log 2 / m + Real.log m / m := by ring
    linarith

/-- The even moments are positive. -/
lemma moment_pos : ∀ᶠ n : ℕ in atTop, 0 < ∫ ξ, ξ ^ (2 * n) ∂nuA := by
  have h1 := (isEquivalent_iff_tendsto_one (Eventually.of_forall fun n =>
    (momLead_pos n).ne')).1 moment_asymptotic
  filter_upwards [h1.eventually_const_lt one_pos] with n hn
  exact (div_pos_iff_of_pos_right (momLead_pos n)).1 hn

/-- **Theorem 2.3, Step 5**: `μ_{2n}^{-1/(2n)} ∼ πe/(2n)` for the even moments of `dν_{3/2}`. -/
theorem moment_root : (fun n : ℕ => (∫ ξ, ξ ^ (2 * n) ∂nuA) ^ (-(1 / (2 * n)) : ℝ)) ~[atTop]
    fun n : ℕ => π * Real.exp 1 / (2 * n) := by
  have t2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have t : Tendsto (fun n : ℕ => (((2 * n : ℕ)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp t2
  have h1 := ((isEquivalent_iff_tendsto_one (Eventually.of_forall fun n =>
    (momLead_pos n).ne')).1 moment_asymptotic).log one_ne_zero
  have h2 := (h1.div_atTop t).add ((tendsto_log_Gamma.comp t2).add
    ((tendsto_const_nhds (x := Real.log 2 - 3 / 2 * Real.log π -
      Real.log (Real.Gamma (3 / 2)))).div_atTop t))
  have h3 := (h2.const_sub (Real.log π)).rexp
  have e : Real.exp (Real.log π - (0 + (-1 + 0))) = π * Real.exp 1 := by
    rw [show Real.log π - (0 + (-1 + 0)) = Real.log π + 1 by ring, Real.exp_add,
      Real.exp_log Real.pi_pos]
  rw [e] at h3
  have hne : π * Real.exp 1 ≠ 0 := by positivity
  have h4 := h3.div_const (π * Real.exp 1)
  rw [div_self hne] at h4
  refine isEquivalent_of_tendsto_one (h4.congr' ?_)
  filter_upwards [moment_pos, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have g1 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have g2 : 0 < Real.Gamma (2 * n + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have p1 : 0 < π ^ (-(2 * n : ℝ) - 3 / 2) := by positivity
  have l1 : Real.log (momLead n) = Real.log 2 + Real.log (Real.Gamma (2 * n + 3 / 2)) +
      (-(2 * n : ℝ) - 3 / 2) * Real.log π - Real.log (Real.Gamma (3 / 2)) := by
    rw [momLead, Real.log_div (by positivity) g1.ne', Real.log_mul (by positivity) p1.ne',
      Real.log_mul two_ne_zero g2.ne', Real.log_rpow Real.pi_pos]
  have l2 : Real.log ((∫ ξ, ξ ^ (2 * n) ∂nuA) / momLead n) =
      Real.log (∫ ξ, ξ ^ (2 * n) ∂nuA) - Real.log (momLead n) :=
    Real.log_div hn.ne' (momLead_pos n).ne'
  simp only [Pi.div_apply, Function.comp]
  rw [l2, l1, Real.rpow_def_of_pos hn, div_div_eq_mul_div]
  congr 1
  have h5 : (0 : ℝ) < 2 * n := by positivity
  rw [← Real.exp_log h5, ← Real.exp_add, Real.exp_log h5]
  congr 1
  push_cast
  field_simp
  ring

/-- **Theorem 2.3, Step 5**: the Carleman series `∑ μ_{2n}^{-1/(2n)}` of `dν_{3/2}` diverges. (The
term `n = 0` is `1` with Lean's convention `1/0 = 0`.) -/
theorem carleman_series : ¬ Summable fun n : ℕ =>
    (∫ ξ, ξ ^ (2 * n) ∂nuA) ^ (-(1 / (2 * n)) : ℝ) := by
  rw [moment_root.summable_iff_nat]
  intro h
  refine Real.not_summable_one_div_natCast ((h.mul_left (2 / (π * Real.exp 1))).congr fun n => ?_)
  have : π * Real.exp 1 ≠ 0 := by positivity
  field_simp

end NAKFractions
