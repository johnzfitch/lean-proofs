/-
"Two Apparatuses", Corollary 3.3, first sentence: the shadow operator
`ξ_k : ℋ_k^HM → M^!_{2-k}`.

The paper refers to Bruinier and Funke for this map. The file proves that `ξ_k` of a harmonic Maass
form of weight `k` with multiplier `ν` is a weakly holomorphic modular form of weight `2-k` with
the conjugate multiplier. The transformation law is the chain rule. Holomorphy is the factorization
`Δ_k = -ξ_{2-k} ξ_k` of `ContextShadow`. For the growth at the cusps the usual proof reads it off
from the Fourier expansion. Here it follows from Stokes' formula on a disc of radius one: if `b` is
a radial bump function around `τ`, the mean value property gives
`(i/2) conj(ξ_k F(τ)) ∫ b = -∫ F ∂(y^k b)/∂τ̄`, and the right side is bounded by the growth of `F`.
-/
import ContextShadow.HarmonicMaass
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TwoApparatuses.Axes

namespace TwoApparatuses

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups ContextShadow
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped Real ContDiff

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {F : ℂ → ℂ}

/-! ### The transformation law -/

lemma differentiableOn_den_cpow (A : SL(2, ℤ)) (s : ℂ) :
    DifferentiableOn ℂ (fun τ => den A τ ^ s) upperHalfPlaneSet := by
  refine DifferentiableOn.congr (f := fun τ => exp (log (den A τ) * s)) ?_ fun τ hτ =>
    cpow_def_of_ne_zero (den_ne_zero A (ne_of_gt hτ)) _
  exact ((differentiableOn_log_den A).mul_const _).cexp

/-- `ξ_k` commutes with the slash action: `ξ_k (F|_k A) = (ξ_k F)|_{2-k} A`. -/
theorem xi_atCusp (A : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) (hF : DifferentiableAt ℝ F (act A τ)) :
    xi k (atCusp k F A) τ = atCusp (2 - k) (xi k F) A τ := by
  have hd := den_ne_zero A hτ.ne'
  have h1 := (hasDerivAt_act A hτ).hasFDerivAt.restrictScalars ℝ
  have h2 := (hasFDerivAt_wirtinger hF).comp τ h1
  set c := (den A τ ^ 2)⁻¹ with hc
  have h3 : HasFDerivAt (fun w => F (act A w)) ((dbar F (act A τ) * conj c) •
      (conjCLE : ℂ →L[ℝ] ℂ) + (dtau F (act A τ) * c) • ContinuousLinearMap.id ℝ ℂ) τ := by
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.id_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
      map_mul]
    ring
  have h4 : DifferentiableAt ℂ (fun w => den A w ^ (-(k : ℂ))) τ :=
    (differentiableOn_den_cpow A _).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
  have h5 : dbar (atCusp k F A) τ = den A τ ^ (-(k : ℂ)) * (dbar F (act A τ) * conj c) := by
    have h6 := dbar_mul (h4.restrictScalars ℝ) h3.differentiableAt
    rw [dbar_of_differentiableAt h4, (wirtinger h3).1, zero_mul, zero_add] at h6
    exact h6
  have hn : 0 < normSq (den A τ) := normSq_pos.2 hd
  -- `Im(Aτ)^k conj(j^k) = Im(τ)^k j^{-k}`
  have h7 : (((act A τ).im ^ k : ℝ) : ℂ) * den A τ ^ (k : ℂ) =
      ((τ.im ^ k : ℝ) : ℂ) * conj (den A τ ^ (-(k : ℂ))) := by
    have e1 : den A τ ^ (-(k : ℂ)) * den A τ ^ (k : ℂ) = 1 := by
      rw [← cpow_add _ _ hd]; simp
    have e2 : conj (den A τ ^ (k : ℂ)) * den A τ ^ (k : ℂ) = ((normSq (den A τ) ^ k : ℝ) : ℂ) := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq, norm_cpow_real]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_mul (norm_nonneg _), mul_comm]
    have e3 : ((act A τ).im ^ k : ℝ) * normSq (den A τ) ^ k = τ.im ^ k := by
      rw [act_im, Real.div_rpow hτ.le hn.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn k).ne']
    have e4 := congrArg conj e1
    rw [map_mul, map_one] at e4
    have e5 : (((act A τ).im ^ k : ℝ) : ℂ) * ((normSq (den A τ) ^ k : ℝ) : ℂ) =
        ((τ.im ^ k : ℝ) : ℂ) := by rw [← ofReal_mul, e3]
    linear_combination -(((act A τ).im ^ k : ℝ) : ℂ) * den A τ ^ (k : ℂ) * e4 +
      (((act A τ).im ^ k : ℝ) : ℂ) * conj (den A τ ^ (-(k : ℂ))) * e2 +
      conj (den A τ ^ (-(k : ℂ))) * e5
  have h8 : den A τ ^ (-((2 - k : ℝ) : ℂ)) = den A τ ^ (k : ℂ) * c := by
    rw [hc, ← cpow_natCast, ← cpow_neg, ← cpow_add _ _ hd]
    congr 1; push_cast; ring
  rw [xi, h5, atCusp, h8, xi]
  simp only [map_mul, conj_conj]
  linear_combination -(2 * I * c * conj (dbar F (act A τ))) * h7

/-- `ξ_k` maps the transformation law of weight `k` with multiplier `ν(γ)` to the law of weight
`2-k` with multiplier `conj ν(γ)`. -/
theorem xi_law {γ : SL(2, ℤ)} {n : ℂ} (hF : DifferentiableOn ℝ F upperHalfPlaneSet)
    (h : ∀ τ : ℂ, 0 < τ.im → F (act γ τ) = n * den γ τ ^ (k : ℂ) * F τ) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k F (act γ τ) = conj n * den γ τ ^ ((2 - k : ℝ) : ℂ) * xi k F τ := by
  have hd := den_ne_zero γ hτ.ne'
  have hat : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℝ F w := fun w hw =>
    hF.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)
  have h1 := xi_atCusp (k := k) γ hτ (hat _ (act_im_pos γ hτ))
  have h2 : atCusp k F γ =ᶠ[𝓝 τ] fun w => n * F w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hτ] with w hw
    have h3 : den γ w ^ (-(k : ℂ)) * den γ w ^ (k : ℂ) = 1 := by
      rw [← cpow_add _ _ (den_ne_zero γ (ne_of_gt hw))]; simp
    rw [atCusp, h w hw]
    linear_combination n * F w * h3
  have h3 : den γ τ ^ ((2 - k : ℝ) : ℂ) * den γ τ ^ (-((2 - k : ℝ) : ℂ)) = 1 := by
    rw [← cpow_add _ _ hd]; simp
  rw [xi, dbar_congr h2, dbar_const_mul _ (hat τ hτ), atCusp] at h1
  have h4 : xi k F τ = 2 * I * ((τ.im ^ k : ℝ) : ℂ) * conj (dbar F τ) := rfl
  rw [map_mul] at h1
  linear_combination -(xi k F (act γ τ)) * h3 - den γ τ ^ ((2 - k : ℝ) : ℂ) * h1 -
    den γ τ ^ ((2 - k : ℝ) : ℂ) * conj n * h4

/-! ### Holomorphy -/

/-- `ξ_k` of a `C²` function with `Δ_k F = 0` is holomorphic. -/
theorem differentiableOn_xi (hF : ContDiffOn ℝ 2 F upperHalfPlaneSet)
    (h : ∀ τ : ℂ, 0 < τ.im → laplacian k F τ = 0) :
    DifferentiableOn ℂ (xi k F) upperHalfPlaneSet := by
  intro τ hτ
  have hF' : ContDiffAt ℝ 2 F τ := hF.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
  have h1 : dbar (xi k F) τ = 0 := by
    have h2 := laplacian_eq_xi_xi k hτ hF'
    rw [h τ hτ, xi] at h2
    have h3 : ((τ.im ^ (2 - k) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ _).ne'
    simpa [h3] using h2
  have h2 : DifferentiableAt ℝ (xi k F) τ := by
    have h3 : DifferentiableAt ℝ (fun w => conj (dbar F w)) τ :=
      conjCLE.differentiableAt.comp τ (hasFDerivAt_dbar hF').differentiableAt
    exact ((hasFDerivAt_im_rpow k hτ).differentiableAt.const_mul (2 * I)).mul h3
  have h3 := hasFDerivAt_wirtinger h2
  rw [h1, zero_smul, zero_add] at h3
  refine (HasDerivAt.differentiableAt (f' := dtau (xi k F) τ) ?_).differentiableWithinAt
  refine hasFDerivAt_of_restrictScalars ℝ h3 (ContinuousLinearMap.ext fun v => ?_)
  simp [mul_comm]

/-! ### Growth at the cusps -/

/-- The mean value property with a radial weight: `∫ η(|w|) g(τ+w) dw = g(τ) ∫ η(|w|) dw` if `g` is
holomorphic near the closed disc of radius one around `τ` and `η` vanishes from `1` on. -/
lemma integral_radial_mul {η : ℝ → ℝ} (hη : Continuous η) (h0 : ∀ r, 1 ≤ r → η r = 0) {g : ℂ → ℂ}
    {τ : ℂ} {U : Set ℂ} (hb : Metric.closedBall τ 1 ⊆ U)
    (hg : DifferentiableOn ℂ g U) :
    ∫ w : ℂ, (η ‖w‖ : ℂ) * g (τ + w) = g τ * ∫ w : ℂ, (η ‖w‖ : ℂ) := by
  have hπ := Real.pi_pos
  set f : ℝ → ℂ → ℂ := fun θ w => (η ‖w‖ : ℂ) * g (τ + exp (θ * I) * w) with hf
  have hmem : ∀ (θ : ℝ) (w : ℂ), ‖w‖ ≤ 1 → τ + exp (θ * I) * w ∈ U := fun θ w hw => by
    refine hb ?_
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact hw
  -- rotations preserve the integral
  have h1 : ∀ θ : ℝ, ∫ w, f θ w = ∫ w : ℂ, (η ‖w‖ : ℂ) * g (τ + w) := fun θ => by
    have h2 := (rotation (Circle.exp θ)).measurePreserving.integral_comp
      (rotation (Circle.exp θ)).toHomeomorph.measurableEmbedding
      (fun w : ℂ => (η ‖w‖ : ℂ) * g (τ + w))
    rw [← h2]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [hf, LinearIsometryEquiv.norm_map]
    rw [rotation_apply, Circle.coe_exp]
  -- the mean over the angle
  have h2 : ∀ w : ℂ, ∫ θ in (0 : ℝ)..2 * π, f θ w = 2 * π * (g τ * (η ‖w‖ : ℂ)) := fun w => by
    rcases le_or_gt 1 ‖w‖ with hw | hw
    · simp [hf, h0 _ hw]
    · have h3 : DiffContOnCl ℂ g (Metric.ball τ |‖w‖|) := by
        rw [abs_norm]
        have h4 : closure (Metric.ball τ ‖w‖) ⊆ U := Metric.closure_ball_subset_closedBall.trans
          ((Metric.closedBall_subset_closedBall hw.le).trans hb)
        exact ⟨hg.mono (subset_closure.trans h4), hg.continuousOn.mono h4⟩
      have h4 := h3.circleAverage
      rw [Real.circleAverage_eq_integral_add (arg w)] at h4
      have h5 : ∀ θ : ℝ, circleMap τ ‖w‖ (θ + arg w) = τ + exp (θ * I) * w := fun θ => by
        rw [circleMap]
        conv_rhs => rw [← norm_mul_exp_arg_mul_I w]
        push_cast
        rw [add_mul, exp_add]
        ring
      simp only [h5] at h4
      rw [hf, intervalIntegral.integral_const_mul, ← h4, real_smul]
      push_cast
      have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
      linear_combination (η ‖w‖ : ℂ) * (∫ θ in (0 : ℝ)..2 * π, g (τ + exp (θ * I) * w)) *
        -(mul_inv_cancel₀ (mul_ne_zero two_ne_zero this))
  -- Fubini
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume : Measure ℂ)) := by
    have h3 : (volume.restrict (Ioc 0 (2 * π))).prod (volume : Measure ℂ) =
        (volume.prod volume).restrict (Ioc 0 (2 * π) ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [h3]
    have h4 : ContinuousOn (Function.uncurry f)
        (Icc 0 (2 * π) ×ˢ Metric.closedBall (0 : ℂ) 1) := by
      refine ContinuousOn.mul (by fun_prop) (hg.continuousOn.comp (by fun_prop) fun p hp => ?_)
      exact hmem _ _ (mem_closedBall_zero_iff.1 hp.2)
    have h5 := h4.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1))
    refine IntegrableOn.of_forall_sdiff_eq_zero h5 (measurableSet_Ioc.prod .univ) fun p hp => ?_
    have h6 : 1 < ‖p.2‖ := by
      by_contra h7
      exact hp.2 ⟨Ioc_subset_Icc_self hp.1.1, mem_closedBall_zero_iff.2 (not_lt.1 h7)⟩
    simp [Function.uncurry, hf, h0 _ h6.le]
  have h3 := integral_integral_swap hint
  simp only [h1] at h3
  simp only [← intervalIntegral.integral_of_le Real.two_pi_pos.le, h2] at h3
  rw [intervalIntegral.integral_const, sub_zero, integral_const_mul, integral_const_mul,
    real_smul] at h3
  have h4 : (2 * π : ℂ) ≠ 0 := by simp [hπ.ne']
  refine mul_left_cancel₀ h4 ?_
  rw [← h3]
  push_cast
  rfl

/-- The radial bump function `b(w) = s(1-|w|²)`, where `s` is the smooth transition from `0` to `1`.
It vanishes for `|w| ≥ 1`. -/
noncomputable def disc (w : ℂ) : ℂ := (Real.smoothTransition (1 - ‖w‖ ^ 2) : ℂ)

lemma disc_eq_zero {w : ℂ} (hw : 1 ≤ ‖w‖) : disc w = 0 := by
  rw [disc, Real.smoothTransition.zero_of_nonpos (by nlinarith), ofReal_zero]

lemma contDiff_disc : ContDiff ℝ ∞ disc :=
  ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_norm_sq ℝ)))

lemma hasCompactSupport_disc : HasCompactSupport disc :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun w hw => disc_eq_zero (by
    rw [mem_closedBall_zero_iff, not_le] at hw; exact hw.le)

lemma norm_disc_le (w : ℂ) : ‖disc w‖ ≤ 1 := by
  rw [disc, norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma integral_disc_pos : 0 < ∫ w : ℂ, Real.smoothTransition (1 - ‖w‖ ^ 2) := by
  have hc : Continuous fun w : ℂ => Real.smoothTransition (1 - ‖w‖ ^ 2) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) ?_
    (fun w => Real.smoothTransition.nonneg _) (by simp)
  refine HasCompactSupport.intro (isCompact_closedBall 0 1) fun w hw => ?_
  rw [mem_closedBall_zero_iff, not_le] at hw
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- If `H` has at most linear exponential growth at `i∞` and `ξ_k H` is holomorphic, then `ξ_k H`
has at most linear exponential growth at `i∞`. -/
theorem xi_growth {H : ℂ → ℂ} (hH : ContDiffOn ℝ 1 H upperHalfPlaneSet)
    (hx : DifferentiableOn ℂ (xi k H) upperHalfPlaneSet) {C c Y : ℝ}
    (hb : ∀ τ : ℂ, Y ≤ τ.im → ‖H τ‖ ≤ C * Real.exp (c * τ.im)) :
    ∃ C' c' Y' : ℝ, ∀ τ : ℂ, Y' ≤ τ.im → ‖xi k H τ‖ ≤ C' * Real.exp (c' * τ.im) := by
  obtain ⟨M, hM⟩ := (hasCompactSupport_disc.fderiv ℝ).exists_bound_of_continuous
    (contDiff_disc.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hdM : ∀ w, ‖dbar disc w‖ ≤ M := fun w => by
    have h1 : ∀ v : ℂ, ‖v‖ = 1 → ‖fderiv ℝ disc w v‖ ≤ M := fun v hv => by
      simpa [hv] using ((fderiv ℝ disc w).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hM w) (norm_nonneg v))
    rw [dbar, norm_div, dx, dy]
    have h2 := norm_add_le (fderiv ℝ disc w 1) (I * fderiv ℝ disc w I)
    rw [norm_mul, norm_I, one_mul] at h2
    have h3 := h1 1 (by simp)
    have h4 := h1 I norm_I
    rw [Complex.norm_ofNat, div_le_iff₀ two_pos]
    linarith
  have hdc : Continuous (dbar disc) := by
    unfold dbar dx dy
    have := contDiff_disc.continuous_fderiv (by simp)
    fun_prop
  set B : ℝ := ∫ w : ℂ, Real.smoothTransition (1 - ‖w‖ ^ 2) with hB
  have hB0 : 0 < B := integral_disc_pos
  set D : ℝ := volume.real (Metric.closedBall (0 : ℂ) 1) with hD
  set L : ℝ := |k| + 1 + |c| with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨2 / B * ((|k| + M) * |C| * Real.exp L * D), L, max Y 1 + 1, fun τ hτ => ?_⟩
  -- the disc around `τ`
  set K := Metric.closedBall τ 1 with hK
  have him : ∀ w ∈ K, Y ≤ w.im ∧ 1 ≤ w.im ∧ w.im ≤ τ.im + 1 := fun w hw => by
    have h1 : |(w - τ).im| ≤ 1 := (abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hw)
    rw [sub_im, abs_le] at h1
    refine ⟨?_, ?_, by linarith⟩
    · linarith [le_max_left Y 1]
    · linarith [le_max_right Y 1]
  have hKH : K ⊆ upperHalfPlaneSet := fun w hw => one_pos.trans_le (him w hw).2.1
  have hKc : IsCompact K := isCompact_closedBall τ 1
  have hout : ∀ w, w ∉ K → (fun z => disc (z - τ)) =ᶠ[𝓝 w] fun _ => 0 := fun w hw => by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hw] with z hz
    rw [mem_compl_iff, mem_closedBall_iff_norm, not_le] at hz
    exact disc_eq_zero hz.le
  have hsh : ∀ w, dbar (fun z => disc (z - τ)) w = dbar disc (w - τ) := fun w => by
    simp only [dbar, dx, dy, fderiv_comp_sub]
  have hdout : ∀ w, w ∉ K → dbar disc (w - τ) = 0 := fun w hw => by
    rw [← hsh, dbar_congr (hout w hw)]
    simp [dbar, dx, dy]
  have hds : ContDiff ℝ ∞ fun z => disc (z - τ) :=
    contDiff_disc.comp (contDiff_id.sub contDiff_const)
  -- the function whose divergence is integrated
  set G : ℂ → ℂ := fun w => yPow k w * (disc (w - τ) * H w) with hG
  have hG0 : ∀ w, w ∉ K → G =ᶠ[𝓝 w] fun _ => 0 := fun w hw =>
    (hout w hw).mono fun z hz => by simp only [hG, hz, zero_mul, mul_zero]
  have hGc : HasCompactSupport G := HasCompactSupport.intro hKc fun w hw => (hG0 w hw).self_of_nhds
  have hG1 : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ K
    · have h1 : ContDiffOn ℝ 1 G upperHalfPlaneSet := (contDiffOn_yPow k 1).mul
        ((hds.of_le (by simp)).contDiffOn.mul hH)
      exact h1.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds (hKH hw))
    · exact contDiffAt_const.congr_of_eventuallyEq (hG0 w hw)
  set R : ℂ → ℂ := fun w => (I / 2 * k * yPow (k - 1) w * disc (w - τ) +
    yPow k w * dbar disc (w - τ)) * H w with hR
  have key : ∀ w, dbar G w = R w + I / 2 * (disc (w - τ) * conj (xi k H w)) := fun w => by
    by_cases hw : w ∈ K
    · have hw' := hKH hw
      have hHd : DifferentiableAt ℝ H w :=
        (hH.differentiableOn one_ne_zero).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw')
      have hdd : DifferentiableAt ℝ (fun z => disc (z - τ)) w := hds.differentiable (by simp) w
      have hxi : conj (xi k H w) = -2 * I * yPow k w * dbar H w := by
        rw [xi, yPow]
        simp only [map_mul, conj_conj, conj_I, map_ofNat, conj_ofReal]
        ring
      rw [hG, dbar_mul (differentiableAt_yPow _ hw') (hdd.fun_mul hHd), dbar_yPow _ hw',
        dbar_mul hdd hHd, hsh, hxi, hR]
      linear_combination (yPow k w * disc (w - τ) * dbar H w) * I_sq
    · rw [dbar_congr (hG0 w hw), hR]
      simp only [hdout w hw, (hout w hw).self_of_nhds]
      simp [dbar, dx, dy]
  have cy : ∀ a, ContinuousOn (yPow a) upperHalfPlaneSet := fun a =>
    (contDiffOn_yPow a 1).continuousOn
  have hdcτ : Continuous fun w => disc (w - τ) := hds.continuous
  have i1 : Integrable R := by
    refine integrable_of_support hKc hKH ?_ fun w hw => by
      simp only [hR, hdout w hw, (hout w hw).self_of_nhds]; ring
    exact (((continuousOn_const.mul (cy _)).mul hdcτ.continuousOn).add ((cy _).mul
      (hdc.comp (by fun_prop)).continuousOn)).mul hH.continuousOn
  have i2 : Integrable fun w => I / 2 * (disc (w - τ) * conj (xi k H w)) := by
    refine integrable_of_support hKc hKH ?_ fun w hw => by
      simp only [(hout w hw).self_of_nhds]; ring
    exact continuousOn_const.mul (hdcτ.continuousOn.mul
      (continuous_conj.comp_continuousOn hx.continuousOn))
  -- the mean value property
  have hmean : ∫ w, disc (w - τ) * conj (xi k H w) = conj (xi k H τ) * B := by
    have hη : Continuous fun r : ℝ => Real.smoothTransition (1 - r ^ 2) :=
      Real.smoothTransition.continuous.comp (by fun_prop)
    have h1 := integral_radial_mul hη (fun r hr => Real.smoothTransition.zero_of_nonpos
      (by nlinarith)) hKH hx
    have h2 := integral_add_left_eq_self (μ := volume) (fun w => disc (w - τ) * xi k H w) τ
    simp only [add_sub_cancel_left] at h2
    have h3 : ∀ w, disc (w - τ) * conj (xi k H w) = conj (disc (w - τ) * xi k H w) := fun w => by
      rw [map_mul, disc, conj_ofReal]
    simp only [h3]
    rw [integral_conj, ← h2]
    have h4 : ∫ w : ℂ, (Real.smoothTransition (1 - ‖w‖ ^ 2) : ℂ) = B := integral_ofReal
    change conj (∫ w : ℂ, (Real.smoothTransition (1 - ‖w‖ ^ 2) : ℂ) * xi k H (τ + w)) = _
    rw [h1, h4, map_mul, conj_ofReal]
  have hzero := integral_dbar_eq_zero hG1 hGc
  simp only [key] at hzero
  rw [integral_add i1 i2, integral_const_mul, hmean] at hzero
  -- the bound of the remaining integral
  have hbound : ‖∫ w, R w‖ ≤ (|k| + M) * |C| * Real.exp L * Real.exp (L * τ.im) * D := by
    have h1 : ∫ w, R w = ∫ w in K, R w := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
      simp only [hR, hdout w hw, (hout w hw).self_of_nhds]; ring
    have h2 : volume.real K = D := by
      rw [hK, hD, Measure.addHaar_real_closedBall_center]
    rw [h1, ← h2]
    refine norm_setIntegral_le_of_norm_le_const hKc.measure_lt_top fun w hw => ?_
    obtain ⟨h3, h4, h5⟩ := him w hw
    have hy : ∀ a : ℝ, |a| ≤ |k| + 1 → ‖yPow a w‖ ≤ Real.exp ((|k| + 1) * w.im) := fun a ha => by
      have h6 : 0 < w.im := one_pos.trans_le h4
      rw [yPow, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h6.le _),
        Real.rpow_def_of_pos h6]
      refine Real.exp_le_exp.2 ?_
      have h7 : Real.log w.im ≤ w.im := (Real.log_le_sub_one_of_pos h6).trans (by linarith)
      have h8 := Real.log_nonneg h4
      calc Real.log w.im * a ≤ Real.log w.im * |a| :=
            mul_le_mul_of_nonneg_left (le_abs_self a) h8
        _ ≤ w.im * (|k| + 1) := mul_le_mul h7 ha (abs_nonneg a) h6.le
        _ = _ := mul_comm _ _
    have e1 := hy (k - 1) ((abs_sub k 1).trans (by simp))
    have e2 := hy k (by linarith)
    have e3 : ‖H w‖ ≤ |C| * Real.exp (|c| * w.im) := (hb w h3).trans (mul_le_mul (le_abs_self C)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) (one_pos.le.trans h4)))
      (Real.exp_pos _).le (abs_nonneg C))
    have e4 : ‖I / 2 * k * yPow (k - 1) w * disc (w - τ) + yPow k w * dbar disc (w - τ)‖ ≤
        (|k| + M) * Real.exp ((|k| + 1) * w.im) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_I, Complex.norm_ofNat, norm_real,
        Real.norm_eq_abs, add_mul]
      have hE := Real.exp_pos ((|k| + 1) * w.im)
      have hk := abs_nonneg k
      refine add_le_add ?_ ?_
      · calc 1 / 2 * |k| * ‖yPow (k - 1) w‖ * ‖disc (w - τ)‖
            ≤ 1 / 2 * |k| * Real.exp ((|k| + 1) * w.im) * 1 := by gcongr; exact norm_disc_le _
          _ ≤ |k| * Real.exp ((|k| + 1) * w.im) := by nlinarith [mul_nonneg hk hE.le]
      · rw [mul_comm M]
        exact mul_le_mul e2 (hdM _) (norm_nonneg _) hE.le
    rw [hR, norm_mul]
    calc _ ≤ (|k| + M) * Real.exp ((|k| + 1) * w.im) * (|C| * Real.exp (|c| * w.im)) :=
          mul_le_mul e4 e3 (norm_nonneg _) (by positivity)
      _ = (|k| + M) * |C| * Real.exp (L * w.im) := by
          rw [hL, add_mul _ |c|, Real.exp_add]; ring
      _ ≤ (|k| + M) * |C| * Real.exp (L + L * τ.im) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left h5 hL0]
      _ = _ := by rw [Real.exp_add]; ring
  have hfin : ‖∫ w, R w‖ = 1 / 2 * (‖xi k H τ‖ * B) := by
    rw [eq_neg_of_add_eq_zero_left hzero, norm_neg, norm_mul, norm_mul, norm_div, norm_I,
      RCLike.norm_conj, norm_real, Real.norm_of_nonneg hB0.le, Complex.norm_ofNat]
  rw [hfin] at hbound
  have h9 : ‖xi k H τ‖ = 2 / B * (1 / 2 * (‖xi k H τ‖ * B)) := by field_simp
  rw [h9]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans (le_of_eq ?_)
  ring

/-! ### The shadow operator -/

/-- A weakly holomorphic modular form of weight `w` with multiplier `ν` on `Γ`: a holomorphic
function on `ℍ` with the transformation law of weight `w` and at most linear exponential growth at
each cusp. This is the space `M^!_w`. -/
structure IsWeaklyHolomorphic (w : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (g : ℂ → ℂ) :
    Prop where
  holo : DifferentiableOn ℂ g upperHalfPlaneSet
  law : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → g (act γ τ) = ν γ * den γ τ ^ (w : ℂ) * g τ
  growth : ∀ A : SL(2, ℤ), ∃ C c Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
    ‖atCusp w g A τ‖ ≤ C * Real.exp (c * τ.im)

/-- **Corollary 3.3, first sentence.** The shadow operator `ξ_k F = 2i y^k conj(∂F/∂τ̄)` maps
harmonic Maass forms of weight `k` with multiplier `ν` to weakly holomorphic modular forms of
weight `2-k` with multiplier `conj ν`. -/
theorem shadow_operator (h : IsHarmonicMaass k ν Γ F) :
    IsWeaklyHolomorphic (2 - k) (fun γ => conj (ν γ)) Γ (xi k F) := by
  have h2 : ContDiffOn ℝ 2 F upperHalfPlaneSet := contDiffOn_infty.1 h.smooth 2
  have hd : DifferentiableOn ℝ F upperHalfPlaneSet := h2.differentiableOn two_ne_zero
  have hx := differentiableOn_xi h2 h.harmonic
  refine ⟨hx, fun γ hγ τ hτ => xi_law hd (h.law γ hγ) hτ, fun A => ?_⟩
  obtain ⟨C, c, Y, hb⟩ := h.growth A
  have hA : ∀ τ ∈ upperHalfPlaneSet, xi k (atCusp k F A) τ = atCusp (2 - k) (xi k F) A τ :=
    fun τ hτ => xi_atCusp A hτ (hd.differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds (act_im_pos A hτ)))
  have h3 : DifferentiableOn ℂ (atCusp (2 - k) (xi k F) A) upperHalfPlaneSet :=
    (differentiableOn_den_cpow A _).mul
      (hx.comp (differentiableOn_act A) fun τ hτ => act_im_pos A hτ)
  have h4 : ContDiffOn ℝ 1 (atCusp k F A) upperHalfPlaneSet :=
    (contDiffOn_of_holo (differentiableOn_den_cpow A _) 1).mul
      ((h2.of_le (by norm_num)).comp (contDiffOn_of_holo (differentiableOn_act A) 1)
        fun τ hτ => act_im_pos A hτ)
  obtain ⟨C', c', Y', h5⟩ := xi_growth (k := k) h4 (h3.congr hA) hb
  refine ⟨C', c', max Y' 1, fun τ hτ => ?_⟩
  rw [← hA τ (one_pos.trans_le ((le_max_right _ _).trans hτ))]
  exact h5 τ ((le_max_left _ _).trans hτ)

/-- **Corollary 3.3, first sentence**, at `k = 3/2`: the target has weight `1/2`. -/
theorem shadow_operator_three_halves (h : IsHarmonicMaass (3 / 2) ν Γ F) :
    IsWeaklyHolomorphic (1 / 2) (fun γ => conj (ν γ)) Γ (xi (3 / 2) F) := by
  have := shadow_operator h
  norm_num at this ⊢
  exact this

end TwoApparatuses
