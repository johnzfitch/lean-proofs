/-
"Every Context Casts a Shadow", Theorem 4.8: the statement is false for `k < 0`.

For the cusp form `Δ` of weight `12 = 2 - k`, `k = -10`, on `Γ₀(1)` and `y = 1`, no constant `C'`
makes the bound of the theorem true for all partitions. On the axis `Δ(it) > 0`, so nothing
cancels in the part `t > Y` of the integral, and `(t+1)^{10} ≥ Y^{10}` there. That part is
therefore at least a constant times `Y^{10} e^{-2πY}`.
-/
import ContextShadow.Convergence
import ContextShadow.Examples
import Mathlib.NumberTheory.ModularForms.Discriminant

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-- `Δ` as a cusp form for `Γ₀(1)`. -/
noncomputable def deltaForm : CuspForm (CongruenceSubgroup.Gamma0 1) (2 - (-10 : ℤ)) where
  toFun := ModularForm.discriminant
  slash_action_eq' γ hγ := by
    obtain ⟨A, -, rfl⟩ := hγ
    exact CuspForm.discriminant.slash_action_eq' _ ⟨A, rfl⟩
  holo' := CuspForm.discriminant.holo'
  zero_at_cusps' := by
    intro c hc
    refine CuspForm.discriminant.zero_at_cusps' ?_
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

/-- On the imaginary axis `Δ` is real and positive. -/
lemma delta_axis {t : ℝ} (ht : 0 < t) : ∃ x : ℝ, 0 < x ∧ ext deltaForm (t * I) = x :=
  discriminant_axis ht

/-- `Δ(it) ≥ c e^{-2πt}` for large `t`. -/
lemma delta_lower : ∃ c T : ℝ, 0 < c ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
    c * Real.exp (-(2 * Real.pi * t)) ≤ ‖ext deltaForm (t * I)‖ := by
  obtain ⟨c, hc, hb⟩ := ModularForm.exp_isBigO_discriminant.exists_pos
  obtain ⟨T, hT⟩ := (UpperHalfPlane.atImInfty_mem _).1 hb.bound
  refine ⟨c⁻¹, max T 1, inv_pos.2 hc, le_max_right _ _, fun t ht => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ((le_max_right _ _).trans ht)
  have him : 0 < ((t : ℂ) * I).im := by simpa using ht0
  have h1 := hT ⟨t * I, him⟩ (by
    change T ≤ ((t : ℂ) * I).im
    simpa using (le_max_left _ _).trans ht)
  have h2 : ext deltaForm (t * I) = ModularForm.discriminant ⟨t * I, him⟩ := ext_apply _ him
  have h3 : (UpperHalfPlane.im ⟨t * I, him⟩ : ℝ) = t := by
    change ((t : ℂ) * I).im = t
    simp
  simp only [mem_ofPred_eq, h3, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  rw [h2, inv_mul_le_iff₀ hc]
  convert h1 using 2
  ring

/-- The uniform partition of `[ε, Y]` with `M` steps. -/
lemma isMesh_uniform {ε Y : ℝ} (hY : ε < Y) {M : ℕ} (hM : 0 < M) :
    IsMesh M (fun j => ε + j * ((Y - ε) / M)) ε Y ((Y - ε) / M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h : 0 < (Y - ε) / M := div_pos (by linarith) hM'
  refine ⟨by simp, by field_simp; ring, fun j _ => ?_, fun j _ => ?_⟩
  · push_cast; linarith
  · push_cast; linarith

/-- **Theorem 4.8 is false for `k < 0`.** For `g = Δ`, `k = -10`, `N = 1` and `y = 1` there is no
constant `C'` with the bound of the theorem for every partition. -/
theorem trapezoid_convergence_fails :
    IsCuspForm (2 - (-10 : ℝ)) (fun _ => 1) (CongruenceSubgroup.Gamma0 1) (ext deltaForm) ∧
    ¬ ∃ C' : ℝ, ∀ (ε Y δ ζ : ℝ) (M : ℕ) (r : ℕ → ℝ), 0 < ε → IsMesh M r ε Y δ →
      (∀ t ∈ Icc ε Y, ‖iteratedDeriv 2 (eF (-10) (-10) (ext deltaForm) 1) t‖ ≤ ζ) →
      ‖ck (-10) * trapSum M r (eF (-10) (-10) (ext deltaForm) 1) -
        axisIntegral (-10) (ext deltaForm) 0 1‖ ≤ ‖ck (-10)‖ * ((Y - ε) / 12 * ζ * δ ^ 2) +
          C' * (Real.exp (-(2 * Real.pi * Y)) +
            Real.exp (-(2 * Real.pi / ((1 : ℕ) * ε)))) := by
  have hcusp : IsCuspForm (2 - (-10 : ℝ)) (fun _ => 1) (CongruenceSubgroup.Gamma0 1)
      (ext deltaForm) := by
    have h := isCuspForm_of_mathlib deltaForm
    convert h using 1
    push_cast
    ring
  refine ⟨hcusp, ?_⟩
  rintro ⟨C', hC'⟩
  set g := ext deltaForm with hg
  set F : ℝ → ℂ := eF (-10) (-10) g 1 with hF
  have hck : 0 < ‖ck (-10)‖ := by
    rw [norm_pos_iff, ck, cpow_def_of_ne_zero (by simp)]
    exact exp_ne_zero _
  -- the integrand is a constant phase times a positive function
  set G : ℝ → ℝ := fun t => ‖F t‖ with hG
  have hphase : ∀ t : ℝ, 0 < t → F t = I ^ (1 - ((-10 : ℝ) : ℂ)) * (G t : ℂ) := by
    intro t ht
    obtain ⟨x, hx, h1⟩ := delta_axis ht
    have h2 : 0 ≤ (t + 1) ^ (-(-10) : ℝ) := by positivity
    rw [hG]
    simp only
    rw [hF, norm_eF _ _ _ (by linarith), eF, hg, h1, conj_ofReal, norm_real,
      Real.norm_of_nonneg hx.le]
    push_cast
    ring
  have hG0 : ∀ t, 0 ≤ G t := fun t => norm_nonneg _
  have hFcont : ContinuousOn F (Ioi 0) := continuousOn_eF hcusp.holo zero_le_one
  have hGcont : ContinuousOn G (Ioi 0) := hFcont.norm
  -- the integrand is integrable
  have hGint : IntegrableOn G (Ioi 0) := by
    obtain ⟨C, hC, hd⟩ := hcusp.axis_decay one_pos (T_mem_Gamma0 1) rfl (lowerN_mem_Gamma0 1) rfl
    obtain ⟨D, hD, hb⟩ := rpow_mul_exp_bounded 10 Real.pi_pos
    have h1 : IntegrableOn (fun t : ℝ => C * (D * Real.exp Real.pi) * Real.exp (-Real.pi * t))
        (Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0).const_mul _
    refine h1.mono' (hGcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 0 < t := ht
    rw [Real.norm_of_nonneg (hG0 t)]
    simp only [hG, hF]
    rw [norm_eF _ _ _ (by linarith), neg_neg]
    have h2 := hb (t + 1) (by linarith)
    have h3 := (hd t ht).1
    have h4 : (t + 1) ^ (10 : ℝ) ≤ D * Real.exp (Real.pi * (t + 1)) := by
      calc (t + 1) ^ (10 : ℝ) = ((t + 1) ^ (10 : ℝ) * Real.exp (-(Real.pi * (t + 1)))) *
            Real.exp (Real.pi * (t + 1)) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    calc ‖g (t * I)‖ * (t + 1) ^ (10 : ℝ)
        ≤ (C * Real.exp (-(2 * Real.pi * t))) * (D * Real.exp (Real.pi * (t + 1))) :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = C * D * (Real.exp (-(2 * Real.pi * t)) * Real.exp (Real.pi * (t + 1))) := by ring
      _ = C * D * (Real.exp Real.pi * Real.exp (-Real.pi * t)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = _ := by ring
  have hIoc : ∀ {ε : ℝ}, IntegrableOn G (Ioc 0 ε) := fun {ε} =>
    hGint.mono_set Ioc_subset_Ioi_self
  have hIoi : ∀ {Y : ℝ}, 0 < Y → IntegrableOn G (Ioi Y) := fun {Y} hY =>
    hGint.mono_set (Ioi_subset_Ioi hY.le)
  -- the integral of `G` over `(Y, ∞)` is bounded by `C'` times the two exponentials
  have key : ∀ Y : ℝ, 1 < Y → ‖ck (-10)‖ * ∫ t in Ioi Y, G t ≤
      C' * (2 * Real.exp (-(2 * Real.pi * Y))) := by
    intro Y hY
    have hY0 : 0 < Y := one_pos.trans hY
    set ε : ℝ := Y⁻¹ with hε
    have hε0 : 0 < ε := inv_pos.2 hY0
    have hεY : ε < Y := (inv_lt_one_of_one_lt₀ hY).trans hY
    have hpos : ∀ t ∈ Icc ε Y, 0 < t := fun t ht => hε0.trans_le ht.1
    obtain ⟨ζ, hζ⟩ := (isCompact_Icc (a := ε) (b := Y)).exists_bound_of_continuousOn
      ((continuousOn_eF₂ (-10) (-10) hcusp.holo zero_le_one).mono hpos)
    -- the difference of the two integrals
    have hdiff :
        ∫ t in Ioi Y, G t ≤ ‖(∫ t in Ioi 0, F t) - ∫ t in ε..Y, F t‖ := by
      have e1 : ∫ t in Ioi 0, F t =
          I ^ (1 - ((-10 : ℝ) : ℂ)) * ((∫ t in Ioi 0, G t : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t ht => hphase t ht
      have e2 : ∫ t in ε..Y, F t =
          I ^ (1 - ((-10 : ℝ) : ℂ)) * ((∫ t in Ioc ε Y, G t : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_of_le hεY.le, ← integral_complex_ofReal,
          ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht => hphase t (hε0.trans ht.1)
      have e3 : ∫ t in Ioi 0, G t =
          (∫ t in Ioc 0 ε, G t) + ((∫ t in Ioc ε Y, G t) + ∫ t in Ioi Y, G t) := by
        rw [← Ioc_union_Ioi_eq_Ioi hε0.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
          measurableSet_Ioi hIoc (hIoi hε0), ← Ioc_union_Ioi_eq_Ioi hεY.le,
          setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
            ((hIoi hε0).mono_set Ioc_subset_Ioi_self) (hIoi hY0)]
      have e4 : 0 ≤ ∫ t in Ioc 0 ε, G t := integral_nonneg hG0
      have e5 : 0 ≤ ∫ t in Ioi Y, G t := integral_nonneg hG0
      rw [e1, e2, ← mul_sub, norm_mul, norm_I_cpow_one_sub, one_mul, ← ofReal_sub, norm_real, e3,
        Real.norm_of_nonneg (by linarith)]
      linarith
    -- the bound for the uniform partition with `M` steps
    have hM : ∀ M : ℕ, 0 < M → ‖ck (-10)‖ * ∫ t in Ioi Y, G t ≤
        2 * (‖ck (-10)‖ * ((Y - ε) / 12 * ζ * ((Y - ε) / M) ^ 2)) +
          C' * (2 * Real.exp (-(2 * Real.pi * Y))) := by
      intro M hM
      have hr := isMesh_uniform hεY hM
      set S := trapSum M (fun j => ε + j * ((Y - ε) / M)) F with hS
      have b1 := hC' ε Y _ ζ M _ hε0 hr fun t ht => by
        rw [iteratedDeriv_two_eF _ _ hcusp.holo (hpos t ht) zero_le_one]; exact hζ t ht
      have b2 := trap_error hr
        (fun t ht => hasDerivAt_eF (-10) (-10) hcusp.holo (y := 1) (hpos t ht)
          (by linarith [hpos t ht]))
        (fun t ht => hasDerivAt_eF₁ (-10) (-10) hcusp.holo (hpos t ht) (by linarith [hpos t ht]))
        ((continuousOn_eF₂ (-10) (-10) hcusp.holo zero_le_one).mono hpos) hζ
      have b3 : 2 * Real.pi / ((1 : ℕ) * ε) = 2 * Real.pi * Y := by
        rw [hε, Nat.cast_one, one_mul, div_inv_eq_mul]
      rw [axisIntegral_eq _ _ (by norm_num), ← mul_sub, norm_mul, b3, ← two_mul] at b1
      have b4 : ‖(∫ t in Ioi 0, F t) - ∫ t in ε..Y, F t‖ ≤
          ‖S - ∫ t in Ioi 0, F t‖ + ‖S - ∫ t in ε..Y, F t‖ := by
        rw [norm_sub_rev S]
        refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        congr 1; ring
      have b5 := mul_le_mul_of_nonneg_left (hdiff.trans b4) hck.le
      have b6 := mul_le_mul_of_nonneg_left b2 hck.le
      rw [mul_add] at b5
      linarith
    have hlim : Tendsto (fun M : ℕ => 2 * (‖ck (-10)‖ * ((Y - ε) / 12 * ζ *
        ((Y - ε) / M) ^ 2)) + C' * (2 * Real.exp (-(2 * Real.pi * Y)))) atTop
        (𝓝 (2 * (‖ck (-10)‖ * ((Y - ε) / 12 * ζ * 0 ^ 2)) +
          C' * (2 * Real.exp (-(2 * Real.pi * Y))))) :=
      ((((tendsto_const_div_atTop_nhds_zero_nat (Y - ε)).pow 2).const_mul _).const_mul _
        |>.const_mul 2).add_const _
    have h1 := ge_of_tendsto hlim (by
      filter_upwards [eventually_gt_atTop 0] with M h using hM M h)
    simpa using h1
  -- the integral over `(Y, ∞)` is at least a constant times `Y^{10} e^{-2πY}`
  obtain ⟨c, T, hc, hT, hlow⟩ := delta_lower
  have hpi := Real.pi_pos
  have low : ∀ Y : ℝ, T ≤ Y → Y ^ 10 * c * (Real.exp (-(2 * Real.pi * Y)) / (2 * Real.pi)) ≤
      ∫ t in Ioi Y, G t := by
    intro Y hY
    have hY0 : 0 < Y := by linarith
    have hneg : -(2 * Real.pi) < 0 := by linarith
    have h1 : ∫ t in Ioi Y, Y ^ 10 * c * Real.exp (-(2 * Real.pi) * t) =
        Y ^ 10 * c * (Real.exp (-(2 * Real.pi * Y)) / (2 * Real.pi)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi hneg, neg_mul]
      field_simp
    rw [← h1]
    refine setIntegral_mono_on ((integrableOn_exp_mul_Ioi hneg Y).const_mul _) (hIoi hY0)
      measurableSet_Ioi fun t ht => ?_
    have ht : Y < t := ht
    simp only [hG, hF]
    rw [norm_eF _ _ _ (by linarith), neg_neg, neg_mul]
    have h2 := hlow t (hY.trans ht.le)
    have h3 : Y ^ 10 ≤ (t + 1) ^ (10 : ℝ) := by
      have : (t + 1) ^ (10 : ℝ) = (t + 1) ^ 10 := by exact_mod_cast Real.rpow_natCast (t + 1) 10
      rw [this]
      exact pow_le_pow_left₀ hY0.le (by linarith) 10
    calc _ = (c * Real.exp (-(2 * Real.pi * t))) * Y ^ 10 := by ring
      _ ≤ _ := mul_le_mul h2 h3 (by positivity) (norm_nonneg _)
  -- a large `Y` gives a contradiction
  set K : ℝ := |C'| * 2 * (2 * Real.pi) / (‖ck (-10)‖ * c) with hK
  have hK0 : 0 ≤ K := by positivity
  set Y : ℝ := T + 1 + K with hYdef
  have hY1 : 1 < Y := by linarith
  have h1 := key Y hY1
  have h2 := mul_le_mul_of_nonneg_left (low Y (by linarith)) hck.le
  have hE := Real.exp_pos (-(2 * Real.pi * Y))
  have h3 : ‖ck (-10)‖ * (Y ^ 10 * c * (Real.exp (-(2 * Real.pi * Y)) / (2 * Real.pi))) ≤
      |C'| * (2 * Real.exp (-(2 * Real.pi * Y))) :=
    (h2.trans h1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have h4 : Y ^ 10 ≤ K := by
    rw [hK, le_div_iff₀ (by positivity)]
    have h5 : ‖ck (-10)‖ * (Y ^ 10 * c * (Real.exp (-(2 * Real.pi * Y)) / (2 * Real.pi))) *
        (2 * Real.pi) = Y ^ 10 * (‖ck (-10)‖ * c) * Real.exp (-(2 * Real.pi * Y)) := by
      field_simp
    have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * Real.pi)
    rw [h5] at h6
    refine le_of_mul_le_mul_right (h6.trans (le_of_eq ?_)) hE
    ring
  have h7 : Y ≤ Y ^ 10 := le_self_pow₀ hY1.le (by norm_num)
  linarith

end ContextShadow
