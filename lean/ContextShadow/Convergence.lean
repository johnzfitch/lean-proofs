/-
"Every Context Casts a Shadow", Theorem 4.8: the trapezoidal rule for the Eichler integral of a cusp
form of weight `2-k` for `Γ₀(N)` over the recency axis.

The bound needs `k ≥ 0`: `trapezoid_convergence_fails` shows for the form `Δ` of weight `12`,
`k = -10`, that no constant `C'` exists. One hypothesis is not in the paper: the two rates
`e^{-2πY}` and `e^{-2π/(Nε)}` belong to a multiplier that is trivial at `(1,1;0,1)` and at
`(1,0;-N,1)`, as the trivial multiplier and the theta multiplier (`4 ∣ N`) are.
-/
import ContextShadow.Integrand
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### Two integrals -/

/-- `∫_0^ε t^{-2} e^{-c/t} dt = e^{-c/ε}/c`. -/
lemma integral_cusp {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ) * Real.exp (-(c / t))) (Ioc 0 ε) ∧
      ∫ t in Ioc 0 ε, t ^ (-2 : ℝ) * Real.exp (-(c / t)) = Real.exp (-(c / ε)) / c := by
  set G : ℝ → ℝ := fun t => expNegInvGlue (t / c) / c with hG
  have hGv : ∀ t, 0 < t → G t = Real.exp (-(c / t)) / c := by
    intro t ht
    have : ¬ t / c ≤ 0 := not_le.2 (by positivity)
    simp only [hG, expNegInvGlue]
    rw [ite_eq_right this, inv_div]
  have hcont : ContinuousOn G (Icc 0 ε) :=
    ((expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_id.div_const c)).div_const c
      |>.continuousOn
  have hd : ∀ t ∈ Ioo 0 ε, HasDerivAt G (t ^ (-2 : ℝ) * Real.exp (-(c / t))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(c / t)) / c)
        (t ^ (-2 : ℝ) * Real.exp (-(c / t))) t := by
      have h2 := (((hasDerivAt_inv ht.1.ne').const_mul c).neg.exp).div_const c
      refine h2.congr_deriv ?_
      have h3 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [Real.rpow_neg ht.1.le]; norm_num
      rw [h3]
      simp only [Pi.neg_apply, div_eq_mul_inv]
      field_simp
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht.1] with s hs using hGv s hs
  have hpos : ∀ t ∈ Ioo 0 ε, 0 ≤ t ^ (-2 : ℝ) * Real.exp (-(c / t)) := fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont hd hpos
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_of_le hε.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.le hcont hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).2 hint), hGv ε hε]
  simp [hG]

/-! ### The residual -/

/-- The decay of a function on the imaginary axis at the two cusps, with the constant `C`. -/
def AxisDecay (k : ℝ) (N : ℕ) (g : ℂ → ℂ) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ‖g (t * I)‖ ≤ C * Real.exp (-(2 * Real.pi * t)) ∧
    ‖g (t * I)‖ ≤ C * (t ^ (k - 2) * Real.exp (-(2 * Real.pi / (N * t))))

section

variable {k p : ℝ} {N : ℕ} {g : ℂ → ℂ} {C : ℝ}

lemma continuousOn_eF (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {y : ℝ} (hy : 0 ≤ y) :
    ContinuousOn (eF k p g y) (Ioi 0) := fun _ ht =>
  (hasDerivAt_eF k p hg ht (add_pos_of_pos_of_nonneg ht hy)).continuousAt.continuousWithinAt

/-- The bound of the integrand at the cusp `0`. -/
lemma eF_bound_cusp (hk : 0 ≤ k) (hp : k ≤ p) (hC : 0 ≤ C) (h : AxisDecay k N g C) {y : ℝ}
    (hy : 0 < y) {t : ℝ} (ht : 0 < t) : ‖eF k p g y t‖ ≤
      C * y ^ (k - p) * (t ^ (-2 : ℝ) * Real.exp (-(2 * Real.pi / N / t))) := by
  have hty : 0 < t + y := by linarith
  rw [norm_eF _ _ _ hty.le]
  have h1 : (t + y) ^ (-p) = (t + y) ^ (-k) * (t + y) ^ (k - p) := by
    rw [← Real.rpow_add hty]; congr 1; ring
  have h2 : (t + y) ^ (-k) ≤ t ^ (-k) :=
    Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
  have h3 : (t + y) ^ (k - p) ≤ y ^ (k - p) :=
    Real.rpow_le_rpow_of_nonpos hy (by linarith) (by linarith)
  have h4 : t ^ (k - 2) * t ^ (-k) = t ^ (-2 : ℝ) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have h5 : 2 * Real.pi / (N * t) = 2 * Real.pi / N / t := by rw [div_div]
  have h6 := (h t ht).2
  rw [h5] at h6
  rw [h1]
  calc _ ≤ C * (t ^ (k - 2) * Real.exp (-(2 * Real.pi / N / t))) *
        (t ^ (-k) * y ^ (k - p)) := by
        refine mul_le_mul h6 (mul_le_mul h2 h3 (Real.rpow_nonneg hty.le _)
          (Real.rpow_nonneg ht.le _)) (by positivity) (by positivity)
    _ = C * y ^ (k - p) * (t ^ (k - 2) * t ^ (-k) * Real.exp (-(2 * Real.pi / N / t))) := by ring
    _ = _ := by rw [h4]

/-- The bound of the integrand at the cusp `i∞`. -/
lemma eF_bound_tail (hp : 0 ≤ p) (h : AxisDecay k N g C) {y : ℝ} (hy : 0 < y) {t : ℝ}
    (ht : 0 < t) : ‖eF k p g y t‖ ≤ C * y ^ (-p) * Real.exp (-(2 * Real.pi) * t) := by
  have hty : 0 < t + y := by linarith
  rw [norm_eF _ _ _ hty.le]
  have h1 : (t + y) ^ (-p) ≤ y ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos hy (by linarith) (by linarith)
  have h2 := (h t ht).1
  rw [neg_mul]
  calc _ ≤ C * Real.exp (-(2 * Real.pi * t)) * y ^ (-p) :=
        mul_le_mul h2 h1 (Real.rpow_nonneg hty.le _) ((norm_nonneg _).trans h2)
    _ = _ := by ring

lemma eF_cusp_integral (hk : 0 ≤ k) (hp : k ≤ p) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C) {y : ℝ}
    (hy : 0 < y) {ε : ℝ} (hε : 0 < ε) : IntegrableOn (eF k p g y) (Ioc 0 ε) ∧
      ‖∫ t in Ioc 0 ε, eF k p g y t‖ ≤
        C * y ^ (k - p) * (N / (2 * Real.pi)) * Real.exp (-(2 * Real.pi / (N * ε))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < 2 * Real.pi / N := by positivity
  obtain ⟨h1, h2⟩ := integral_cusp hc hε
  have hb : ∀ᵐ t ∂volume.restrict (Ioc 0 ε), ‖eF k p g y t‖ ≤
      C * y ^ (k - p) * (t ^ (-2 : ℝ) * Real.exp (-(2 * Real.pi / N / t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      using eF_bound_cusp hk hp hC h hy ht.1
  have hm : AEStronglyMeasurable (eF k p g y) (volume.restrict (Ioc 0 ε)) :=
    ((continuousOn_eF hg hy.le).mono fun t ht => ht.1).aestronglyMeasurable measurableSet_Ioc
  refine ⟨(h1.const_mul (C * y ^ (k - p))).mono' hm hb, ?_⟩
  refine (norm_integral_le_of_norm_le (h1.const_mul (C * y ^ (k - p))) hb).trans (le_of_eq ?_)
  rw [integral_const_mul, h2, div_div, div_eq_mul_inv, inv_div]
  ring

lemma eF_tail_integral (hp : 0 ≤ p) (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    (h : AxisDecay k N g C) {y : ℝ} (hy : 0 < y) {Y : ℝ} (hY : 0 < Y) :
    IntegrableOn (eF k p g y) (Ioi Y) ∧ ‖∫ t in Ioi Y, eF k p g y t‖ ≤
      C * y ^ (-p) * (1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * Y)) := by
  have hc : -(2 * Real.pi) < 0 := by linarith [Real.pi_pos]
  have h1 := integrableOn_exp_mul_Ioi hc Y
  have hb : ∀ᵐ t ∂volume.restrict (Ioi Y), ‖eF k p g y t‖ ≤
      C * y ^ (-p) * Real.exp (-(2 * Real.pi) * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      using eF_bound_tail hp h hy (hY.trans ht)
  have hm : AEStronglyMeasurable (eF k p g y) (volume.restrict (Ioi Y)) :=
    ((continuousOn_eF hg hy.le).mono fun t ht => hY.trans ht).aestronglyMeasurable measurableSet_Ioi
  refine ⟨(h1.const_mul _).mono' hm hb, ?_⟩
  refine (norm_integral_le_of_norm_le (h1.const_mul _) hb).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi hc, neg_mul]
  field_simp

lemma eF_integral_split (hk : 0 ≤ k) (hp : k ≤ p) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C) {y : ℝ}
    (hy : 0 < y) {ε Y : ℝ} (hε : 0 < ε) (hY : ε ≤ Y) : IntegrableOn (eF k p g y) (Ioi 0) ∧
      ∫ t in Ioi 0, eF k p g y t = (∫ t in Ioc 0 ε, eF k p g y t) + (∫ t in ε..Y, eF k p g y t) +
        ∫ t in Ioi Y, eF k p g y t := by
  have h1 := (eF_cusp_integral hk hp hN hg hC h hy hε).1
  have h2 := (eF_tail_integral (hk.trans hp) hg h hy (hε.trans_le hY)).1
  have h3 : IntegrableOn (eF k p g y) (Ioc ε Y) :=
    (((continuousOn_eF hg hy.le).mono fun t ht => hε.trans_le ht.1).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h4 : IntegrableOn (eF k p g y) (Ioi ε) := by
    rw [← Ioc_union_Ioi_eq_Ioi hY]; exact h3.union h2
  refine ⟨by rw [← Ioc_union_Ioi_eq_Ioi hε.le]; exact h1.union h4, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi hε.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    h1 h4, ← Ioc_union_Ioi_eq_Ioi hY, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi h3 h2, intervalIntegral.integral_of_le hY, add_assoc]

/-- The error of the trapezoidal sum of `conj(g(it)) i^{1-k} (t+y)^{-p}`, `p ≥ k ≥ 0`, over a
partition of `[ε, Y]`, as an approximation of the integral over `(0, ∞)`. -/
theorem eF_residual (hk : 0 ≤ k) (hp : k ≤ p) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C) {y : ℝ}
    (hy : 0 < y) {ε Y δ ζ : ℝ} (hε : 0 < ε) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ)
    (hζ : ∀ t ∈ Icc ε Y, ‖eF₂ k p g y t‖ ≤ ζ) :
    ‖trapSum M r (eF k p g y) - ∫ t in Ioi 0, eF k p g y t‖ ≤ (Y - ε) / 12 * ζ * δ ^ 2 +
      (C * y ^ (-p) * (1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * Y)) +
        C * y ^ (k - p) * (N / (2 * Real.pi)) * Real.exp (-(2 * Real.pi / (N * ε)))) := by
  have hY : ε ≤ Y := (hr.mem (Nat.zero_le M)).1.trans (hr.mem (Nat.zero_le M)).2
  have hpos : ∀ t ∈ Icc ε Y, 0 < t := fun t ht => hε.trans_le ht.1
  have h1 := trap_error hr (fun t ht => hasDerivAt_eF k p hg (hpos t ht) (by linarith [hpos t ht]))
    (fun t ht => hasDerivAt_eF₁ k p hg (hpos t ht) (by linarith [hpos t ht]))
    ((continuousOn_eF₂ k p hg hy.le).mono hpos) hζ
  have h2 := (eF_cusp_integral hk hp hN hg hC h hy hε).2
  have h3 := (eF_tail_integral (hk.trans hp) hg h hy (hε.trans_le hY)).2
  rw [(eF_integral_split hk hp hN hg hC h hy hε hY).2]
  have h4 : ∀ a b c d : ℂ, a - (b + c + d) = (a - c) - (d + b) := fun a b c d => by ring
  rw [h4]
  exact (norm_sub_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h3 h2)))

end

/-! ### Theorem 4.8 -/

/-- **Theorem 4.8.** Let `k ≥ 0` and let `g` be a cusp form of weight `2-k` for `Γ₀(N)` whose
multiplier is trivial at `(1,1;0,1)` and at `(1,0;-N,1)`. There is a constant `C`, which depends on
`g` only, such that for every `y > 0` and every partition of `[ε, Y] ⊂ (0,∞)` with steps at most `δ`
`|𝒢_M(y) - 𝒢(y)| ≤ |c_k| (Y-ε)/12 ‖F''‖_∞ δ² + |c_k| C (y^{-k} e^{-2πY} + e^{-2π/(Nε)})`. Here
`𝒢_M(y) = c_k Σ_j F(y_j) Δy_j^{trap}` and `‖F''‖_∞` is any bound of `|F''|` on `[ε, Y]`; the
integral `𝒢(y)` over `(0,∞)` converges absolutely. -/
theorem trapezoid_convergence {k : ℝ} (hk : 0 ≤ k) {N : ℕ} (hN : 0 < N)
    {ν : SL(2, ℤ) → ℂ} {g : ℂ → ℂ} (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g)
    (hνT : ν ModularGroup.T = 1) (hνL : ν (lowerN N) = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → IntegrableOn (eF k k g y) (Ioi 0) ∧
      ∀ (ε Y δ ζ : ℝ) (M : ℕ) (r : ℕ → ℝ), 0 < ε → IsMesh M r ε Y δ →
        (∀ t ∈ Icc ε Y, ‖iteratedDeriv 2 (eF k k g y) t‖ ≤ ζ) →
        ‖ck k * trapSum M r (eF k k g y) - axisIntegral k g 0 y‖ ≤
          ‖ck k‖ * ((Y - ε) / 12 * ζ * δ ^ 2) + ‖ck k‖ * C *
            (y ^ (-k) * Real.exp (-(2 * Real.pi * Y)) +
              Real.exp (-(2 * Real.pi / (N * ε)))) := by
  obtain ⟨C, hC, hd⟩ := h.axis_decay hN (T_mem_Gamma0 N) hνT (lowerN_mem_Gamma0 N) hνL
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := Real.pi_pos
  have hpi : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  refine ⟨C * N, by positivity, fun y hy =>
    ⟨(eF_integral_split hk le_rfl hN h.holo hC hd hy one_pos le_rfl).1, ?_⟩⟩
  intro ε Y δ ζ M r hε hr hζ
  have h1 := eF_residual hk le_rfl hN h.holo hC hd hy hε hr fun t ht => by
    rw [← iteratedDeriv_two_eF k k h.holo (hε.trans_le ht.1) hy.le]; exact hζ t ht
  rw [axisIntegral_eq k g (by linarith), ← mul_sub, norm_mul, mul_assoc ‖ck k‖ (C * N), ← mul_add]
  refine mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right ?_ _)) (norm_nonneg _)
  rw [sub_self, Real.rpow_zero, mul_one, mul_add]
  refine add_le_add ?_ ?_
  · calc _ = (C * (1 / (2 * Real.pi))) * (y ^ (-k) * Real.exp (-(2 * Real.pi * Y))) := by ring
      _ ≤ (C * N) * (y ^ (-k) * Real.exp (-(2 * Real.pi * Y))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpi.trans hN') hC) ?_
        exact mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_pos _).le
  · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc C * (N / (2 * Real.pi)) = C * N * (1 / (2 * Real.pi)) := by ring
      _ ≤ C * N * 1 := mul_le_mul_of_nonneg_left hpi (by positivity)
      _ = C * N := mul_one _

/-- **Theorem 4.8** for a cusp form of Mathlib of integral weight `2-k` for `Γ₀(N)`. -/
theorem trapezoid_convergence_mathlib {k : ℤ} (hk : 0 ≤ k) {N : ℕ} [NeZero N]
    (F : CuspForm (CongruenceSubgroup.Gamma0 N) (2 - k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → ∀ (ε Y δ ζ : ℝ) (M : ℕ) (r : ℕ → ℝ), 0 < ε →
      IsMesh M r ε Y δ → (∀ t ∈ Icc ε Y, ‖iteratedDeriv 2 (eF k k (ext F) y) t‖ ≤ ζ) →
        ‖ck k * trapSum M r (eF k k (ext F) y) - axisIntegral k (ext F) 0 y‖ ≤
          ‖ck k‖ * ((Y - ε) / 12 * ζ * δ ^ 2) + ‖ck k‖ * C *
            (y ^ (-(k : ℝ)) * Real.exp (-(2 * Real.pi * Y)) +
              Real.exp (-(2 * Real.pi / (N * ε)))) := by
  have h := isCuspForm_of_mathlib F
  push_cast at h
  obtain ⟨C, hC, h1⟩ := trapezoid_convergence (k := k) (by exact_mod_cast hk) (NeZero.pos N) h rfl
    rfl
  exact ⟨C, hC, fun y hy => (h1 y hy).2⟩

end ContextShadow
