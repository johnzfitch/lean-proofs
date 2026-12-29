/-
"Every Context Casts a Shadow", Section 2.2, equation (5): bounds for `|f(τ)|² (Im τ)^k`, used in
`CoefficientBounds.lean`.

For a cusp form `f` of weight `k` the function `|f(τ)|² (Im τ)^k` is bounded, at all cusps at once
(`IsCuspForm.exists_bound`). For a form that is not zero there is a band `H ≤ Im w ≤ 32H` on which
the same function at every cusp is at least a constant `δ > 0` (`IsModular.exists_band`): near `i∞`
the form is a power of `e^{2πiw/M}` times an analytic function of `e^{2πiw/M}`, whose zeros are
isolated. `IsQSeries.parseval` is Parseval's identity on a horizontal line; it is taken from
Mathlib.
-/
import ContextShadow.AxisConditioning
import ContextShadow.FiniteDimension
import Mathlib.NumberTheory.ModularForms.Bounds

namespace ContextShadow

open Set Complex Filter Topology MeasureTheory
open scoped MatrixGroups Manifold Function
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f g : ℂ → ℂ} {b : ℕ → ℂ}

/-! ### Parseval's identity -/

lemma IsQSeries.add_one (h : IsQSeries b g) {τ : ℂ} (hτ : 0 < τ.im) : g (τ + 1) = g τ := by
  refine (h (τ + 1) (by simpa using hτ)).unique ((h τ hτ).congr_fun fun n => ?_)
  have e1 : 2 * (Real.pi : ℂ) * I * (n + 1 : ℕ) * (τ + 1) =
      2 * Real.pi * I * (n + 1 : ℕ) * τ + (n + 1 : ℕ) * (2 * Real.pi * I) := by ring
  rw [e1, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

/-- Parseval's identity on a horizontal line. -/
lemma IsQSeries.parseval (h : IsQSeries b g) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ => ‖b n‖ ^ 2 * Real.exp (-(4 * Real.pi * (n + 1 : ℕ) * y)))
      (∫ x in (0 : ℝ)..1, ‖g (x + y * I)‖ ^ 2) := by
  set F : UpperHalfPlane → ℂ := fun τ => g τ with hF
  set c : ℕ → ℂ := fun m => Nat.casesOn m 0 b with hc
  have hsum : ∀ τ : UpperHalfPlane, HasSum (fun m => c m • Function.Periodic.qParam 1 τ ^ m)
      (F τ) := fun τ => by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    have h1 : c 0 = 0 := rfl
    rw [h1, zero_smul, sub_zero]
    refine (h τ τ.im_pos).congr_fun fun n => ?_
    rw [smul_eq_mul, Function.Periodic.qParam, ← exp_nat_mul]
    change b n * _ = _
    congr 2
    simp only [ofReal_one, div_one]
    push_cast; ring
  have hbdd := UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos hsum
  have hholo : MDiff F := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine h.holo.congr fun τ hτ => ?_
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
  have hper : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) (1 : ℝ) := by
    intro τ
    by_cases hτ : 0 < τ.im
    · have hτ' : 0 < (τ + ((1 : ℝ) : ℂ)).im := by simpa using hτ
      rw [Function.comp_apply, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hτ,
        UpperHalfPlane.ofComplex_apply_of_im_pos hτ']
      simpa [hF] using h.add_one hτ
    · have hτ' : ¬ 0 < (τ + ((1 : ℝ) : ℂ)).im := by simpa using hτ
      rw [Function.comp_apply, Function.comp_apply,
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.1 hτ),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.1 hτ')]
  have han := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hholo hbdd
  have h1 := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp one_pos hper hholo hbdd hy
  have huniq : ∀ m, (UpperHalfPlane.qExpansion 1 F).coeff m = c m := fun m =>
    letI : FunLike (UpperHalfPlane → ℂ) UpperHalfPlane ℂ := ⟨id, Function.injective_id⟩
    (UpperHalfPlane.qExpansion_coeff_unique F one_pos han hsum m).symm
  simp only [huniq, div_one, inv_one, one_mul] at h1
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h1
  have h2 : c 0 = 0 := rfl
  rw [h2, norm_zero, zero_pow two_ne_zero, zero_mul, sub_zero] at h1
  exact h1

/-! ### The function `|f(τ)|² (Im τ)^k` -/

lemma norm_sq_act (A : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    ‖f (act A w)‖ ^ 2 * (act A w).im ^ k = ‖atCusp k f A w‖ ^ 2 * w.im ^ k := by
  have hd : 0 < ‖den A w‖ := norm_pos_iff.2 (den_ne_zero A hw.ne')
  have h1 := Real.rpow_pos_of_pos hd k
  have h2 : (‖den A w‖ ^ 2) ^ k = (‖den A w‖ ^ k) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le,
      mul_comm]
  rw [norm_atCusp, act_im, normSq_eq_norm_sq, Real.div_rpow hw.le (by positivity),
    Real.rpow_neg hd.le, h2]
  field_simp

lemma rpow_mul_exp_neg_le (hk : 0 < k) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    x ^ k * Real.exp (-(c * x)) ≤ (k / c) ^ k := by
  have h1 : c * x / k ≤ Real.exp (c * x / k) := by
    linarith [Real.add_one_le_exp (c * x / k)]
  have h2 := Real.rpow_le_rpow (by positivity) h1 hk.le
  rw [← Real.exp_mul, div_mul_cancel₀ _ hk.ne'] at h2
  have h3 : x ^ k = (k / c) ^ k * (c * x / k) ^ k := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  rw [h3, Real.exp_neg, mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact h2

/-- For a cusp form `|f(τ)|² (Im τ)^k` is bounded, at all cusps at once. -/
lemma IsCuspForm.exists_bound [Γ.FiniteIndex] (hk : 0 < k) (hf : IsCuspForm k ν Γ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SL(2, ℤ)) (w : ℂ), 0 < w.im →
      ‖atCusp k f A w‖ ^ 2 * w.im ^ k ≤ C := by
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
  choose C c hC hc hb using fun q : SL(2, ℤ) ⧸ Γ => hf.exp_decay q.out⁻¹ (y₁ := 3 / 4) (by norm_num)
  set D : SL(2, ℤ) ⧸ Γ → ℝ := fun q => C q ^ 2 * (k / (2 * c q)) ^ k with hD
  have hD0 : ∀ q, 0 ≤ D q := fun q => by
    have := hc q
    simp only [hD]; positivity
  refine ⟨1 + ∑ q, D q, by have := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => hD0 q; linarith,
    fun A w hw => ?_⟩
  obtain ⟨B, hB⟩ := ModularGroup.exists_smul_mem_fd ⟨w, hw⟩
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hB
  have h4 : (B • (⟨w, hw⟩ : UpperHalfPlane)).im = (act B w).im := by
    rw [← UpperHalfPlane.coe_im, ← act_coe]
  rw [h4] at h3
  have h5 := act_im_pos B hw
  have h6 : 3 / 4 ≤ (act B w).im := by nlinarith
  obtain ⟨q, γ, hγ, hq⟩ := exists_rep Γ (A * B⁻¹)
  have h7 : A = A * B⁻¹ * B := by group
  rw [← norm_sq_act A hw, h7, act_mul _ B hw, norm_sq_act _ h5, hq, hf.norm_atCusp_left hγ _ h5]
  refine le_trans ?_ ((Finset.single_le_sum (fun q _ => hD0 q) (Finset.mem_univ q)).trans
    (by linarith : ∑ q, D q ≤ 1 + ∑ q, D q))
  set x := (act B w).im
  calc ‖atCusp k f q.out⁻¹ (act B w)‖ ^ 2 * x ^ k
      ≤ (C q * Real.exp (-c q * x)) ^ 2 * x ^ k := by
        have := hb q _ h6
        gcongr
    _ = C q ^ 2 * (x ^ k * Real.exp (-(2 * c q * x))) := by
        rw [mul_pow, ← Real.exp_nat_mul,
          show ((2 : ℕ) : ℝ) * (-c q * x) = -(2 * c q * x) by push_cast; ring]
        ring
    _ ≤ D q := mul_le_mul_of_nonneg_left
        (rpow_mul_exp_neg_le hk (by linarith [hc q]) h5) (sq_nonneg _)

/-! ### A band without zeros at every cusp -/

/-- A holomorphic function on the upper half-plane that is not zero, is bounded near `i∞` and is
multiplied by a constant of modulus one under a translation has no zeros near `i∞`. -/
lemma ne_zero_of_quasiperiodic {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P upperHalfPlaneSet) {M : ℕ}
    (hM : 0 < M) {κ : ℝ} (hκ1 : κ ≤ 1)
    (hper : ∀ τ : ℂ, 0 < τ.im → P (τ + M) = exp (2 * Real.pi * I * κ) * P τ) {C Y : ℝ}
    (hb : ∀ τ : ℂ, Y ≤ τ.im → ‖P τ‖ ≤ C) (hne : ∃ τ : ℂ, 0 < τ.im ∧ P τ ≠ 0) :
    ∃ Y' : ℝ, ∀ τ : ℂ, Y' ≤ τ.im → P τ ≠ 0 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM'' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  -- the periodic function `P(τ) e^{-2πi(κ-1)τ/M}`, set to zero outside the upper half-plane
  set Q : ℂ → ℂ := fun τ =>
    if 0 < τ.im then P τ * exp (-(2 * Real.pi * I * (κ - 1) * τ / M)) else 0 with hQ
  have hQ1 : ∀ τ : ℂ, 0 < τ.im → Q τ = P τ * exp (-(2 * Real.pi * I * (κ - 1) * τ / M)) :=
    fun τ hτ => by rw [hQ]; exact ite_eq_left hτ
  have hQper : Function.Periodic Q (M : ℝ) := by
    intro τ
    by_cases hτ : 0 < τ.im
    · have h1 : 0 < (τ + ((M : ℝ) : ℂ)).im := by simpa using hτ
      rw [hQ1 _ h1, hQ1 _ hτ, ofReal_natCast, hper τ hτ, mul_assoc, mul_left_comm, ← exp_add]
      congr 1
      have h2 : 2 * (Real.pi : ℂ) * I * κ + -(2 * Real.pi * I * (κ - 1) * (τ + M) / M) =
          -(2 * Real.pi * I * (κ - 1) * τ / M) + 2 * Real.pi * I := by
        field_simp; ring
      rw [h2, exp_add, exp_two_pi_mul_I, mul_one]
    · have h1 : ¬ 0 < (τ + ((M : ℝ) : ℂ)).im := by simpa using hτ
      rw [hQ]; simp only
      rw [ite_eq_right h1, ite_eq_right hτ]
  have hI : ∀ Y : ℝ, ∀ᶠ τ : ℂ in comap im atTop, Y ≤ τ.im := fun Y =>
    tendsto_comap.eventually (eventually_ge_atTop Y)
  have hhol : ∀ᶠ τ : ℂ in comap im atTop, DifferentiableAt ℂ Q τ := by
    filter_upwards [hI 1] with τ hτ
    have hτ0 : 0 < τ.im := by linarith
    have hn : ∀ᶠ w in 𝓝 τ, 0 < w.im := isOpen_upperHalfPlaneSet.mem_nhds hτ0
    have h1 : DifferentiableAt ℂ (fun τ => P τ * exp (-(2 * Real.pi * I * (κ - 1) * τ / M))) τ :=
      (hP.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ0)).mul (by fun_prop)
    exact h1.congr_of_eventuallyEq (hn.mono fun w hw => hQ1 w hw)
  have hbd : BoundedAtFilter (comap im atTop) Q := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hI Y, hI 1] with τ hτ h1
    have hτ0 : 0 < τ.im := by linarith
    have h2 : ‖exp (-(2 * Real.pi * I * (κ - 1) * τ / M))‖ ≤ 1 := by
      have h3 : -(2 * Real.pi * I * (κ - 1) * τ / M) =
          ((2 * Real.pi * (1 - κ) / M : ℝ) : ℂ) * (I * τ) := by push_cast; ring
      rw [norm_exp, h3, re_ofReal_mul, Real.exp_le_one_iff]
      have h4 : (I * τ).re = -τ.im := by simp
      have h5 : 0 ≤ 2 * Real.pi * (1 - κ) / M := by
        have := Real.pi_pos
        have : 0 ≤ 1 - κ := by linarith
        positivity
      rw [h4]; nlinarith
    rw [hQ1 τ hτ0, norm_mul]
    have hC := (norm_nonneg _).trans (hb τ hτ)
    simpa using mul_le_mul (hb τ hτ) h2 (norm_nonneg _) hC
  -- the function of `q = e^{2πiτ/M}` is analytic at zero
  have han : AnalyticAt ℂ (Function.Periodic.cuspFunction M Q) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have h1 := Function.Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero hM' hQper
      hhol
    have h2 := Function.Periodic.differentiableAt_cuspFunction_zero hM' hQper hhol hbd
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with q hq
    by_cases h : q = 0
    · rw [h]; exact h2
    · exact hq h
  have hq := Function.Periodic.qParam_tendsto hM'
  have key : ∀ {p : ℂ → Prop}, (∀ᶠ q in 𝓝[≠] (0 : ℂ), p (Function.Periodic.cuspFunction M Q q)) →
      ∃ Y' : ℝ, ∀ τ : ℂ, Y' ≤ τ.im → p (Q τ) := fun {p} hp => by
    have h1 := hq.eventually hp
    rw [eventually_comap] at h1
    obtain ⟨Y', hY'⟩ := eventually_atTop.1 h1
    exact ⟨Y', fun τ hτ => by
      have := hY' τ.im hτ τ rfl
      rwa [Function.Periodic.eq_cuspFunction hM'.ne' hQper] at this⟩
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    obtain ⟨Y', hY'⟩ := key (p := fun z => z = 0) (h.filter_mono nhdsWithin_le_nhds)
    have hP0 : ∀ τ : ℂ, max Y' 1 ≤ τ.im → P τ = 0 := fun τ hτ => by
      have hτ0 : 0 < τ.im := one_pos.trans_le ((le_max_right _ _).trans hτ)
      have h1 := hY' τ ((le_max_left _ _).trans hτ)
      rw [hQ1 τ hτ0] at h1
      exact (mul_eq_zero.1 h1).resolve_right (exp_ne_zero _)
    obtain ⟨τ, hτ, hne⟩ := hne
    set z₀ : ℂ := ((max Y' 1 + 1 : ℝ) : ℂ) * I with hz₀
    have hzim : z₀.im = max Y' 1 + 1 := by simp [hz₀]
    have hz : z₀ ∈ upperHalfPlaneSet := by
      rw [mem_uhp, hzim]
      linarith [le_max_right Y' 1]
    have han := hP.analyticOnNhd isOpen_upperHalfPlaneSet
    refine hne (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected hz ?_ hτ)
    have : ∀ᶠ w : ℂ in 𝓝 z₀, max Y' 1 < w.im :=
      (isOpen_lt continuous_const continuous_im).mem_nhds (by
        change max Y' 1 < z₀.im
        rw [hzim]; linarith)
    exact this.mono fun w hw => hP0 w hw.le
  · obtain ⟨Y', hY'⟩ := key (p := fun z => z ≠ 0) h
    refine ⟨max Y' 1, fun τ hτ h0 => hY' τ ((le_max_left _ _).trans hτ) ?_⟩
    rw [hQ1 τ (one_pos.trans_le ((le_max_right _ _).trans hτ)), h0, zero_mul]

/-- If `f` is not zero, there is a band `H ≤ Im w ≤ 32H` on which `|f|A (w)|² (Im w)^k ≥ δ` for all
`A` in `SL(2,ℤ)`. -/
lemma IsModular.exists_band [Γ.FiniteIndex] (hf : IsModular k ν Γ f)
    (hne : ∃ τ : ℂ, 0 < τ.im ∧ f τ ≠ 0) : ∃ H δ : ℝ, 1 < H ∧ 0 < δ ∧ ∀ (A : SL(2, ℤ)) (w : ℂ),
      H ≤ w.im → w.im ≤ 32 * H → δ ≤ ‖atCusp k f A w‖ ^ 2 * w.im ^ k := by
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
  -- no zeros near each cusp
  have h1 : ∀ q : SL(2, ℤ) ⧸ Γ, ∃ Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im → atCusp k f q.out⁻¹ τ ≠ 0 := by
    intro q
    obtain ⟨M, hM, u, hu, hper⟩ := atCusp_add hf.norm_mult hf.law q.out⁻¹
    obtain ⟨κ, -, h1, rfl⟩ := exists_kappa hu
    obtain ⟨C, Y, hb⟩ := hf.bdd q.out⁻¹
    refine ne_zero_of_quasiperiodic (hf.differentiableOn_atCusp _) hM h1 hper hb ?_
    obtain ⟨τ, hτ, h0⟩ := hne
    refine ⟨act q.out τ, act_im_pos _ hτ, fun h2 => h0 ?_⟩
    rw [atCusp, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · rw [cpow_eq_zero_iff] at h2
      exact absurd h2.1 (den_ne_zero _ (act_im_pos _ hτ).ne')
    · rwa [← act_mul _ _ hτ, inv_mul_cancel, show act 1 τ = τ by simp [act, den]] at h2
  choose Y hY using h1
  choose M hM hper using fun q : SL(2, ℤ) ⧸ Γ => exists_width k ν Γ q.out⁻¹
  set H : ℝ := 2 + ∑ q, |Y q| with hH
  have hH0 : 0 ≤ ∑ q, |Y q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hYH : ∀ q, Y q ≤ H := fun q => by
    have := Finset.single_le_sum (fun q _ => abs_nonneg (Y q)) (Finset.mem_univ q)
    linarith [le_abs_self (Y q)]
  -- the minimum over a compact set
  have h2 : ∀ q : SL(2, ℤ) ⧸ Γ, ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, H ≤ w.im → w.im ≤ 32 * H →
      δ ≤ ‖atCusp k f q.out⁻¹ w‖ ^ 2 * w.im ^ k := by
    intro q
    have hM' : (0 : ℝ) < M q := by exact_mod_cast hM q
    have hcpt : IsCompact (Icc (0 : ℝ) (M q) ×ℂ Icc H (32 * H)) :=
      isCompact_Icc.reProdIm isCompact_Icc
    have hcont : ContinuousOn (fun w : ℂ => ‖atCusp k f q.out⁻¹ w‖ ^ 2 * w.im ^ k)
        (Icc (0 : ℝ) (M q) ×ℂ Icc H (32 * H)) := by
      have hsub : Icc (0 : ℝ) (M q) ×ℂ Icc H (32 * H) ⊆ upperHalfPlaneSet := fun w hw => by
        rw [mem_reProdIm] at hw
        exact (by linarith : (0 : ℝ) < H).trans_le hw.2.1
      refine ((((hf.differentiableOn_atCusp _).continuousOn.mono hsub).norm).pow 2).mul
        (continuous_im.continuousOn.rpow_const fun w hw => .inl (ne_of_gt (hsub hw)))
    obtain ⟨w₀, hw₀, hmin⟩ := hcpt.exists_isMinOn
      ⟨((H : ℝ) : ℂ) * I, by rw [mem_reProdIm]; simp; linarith⟩ hcont
    have hw₀' := (mem_reProdIm.1 hw₀).2.1
    refine ⟨‖atCusp k f q.out⁻¹ w₀‖ ^ 2 * w₀.im ^ k, ?_, fun w h1 h2 => ?_⟩
    · have := norm_pos_iff.2 (hY q w₀ ((hYH q).trans hw₀'))
      have := Real.rpow_pos_of_pos (by linarith : 0 < w₀.im) k
      positivity
    have h3 := hper q f hf (-⌊w.re / M q⌋) w (by linarith)
    set w' := w + ((-⌊w.re / M q⌋ : ℤ) : ℂ) * (M q : ℂ) with hw'
    have him : w'.im = w.im := by rw [hw']; simp
    rw [← h3, ← him]
    refine hmin (mem_reProdIm.2 ⟨?_, by rw [him]; exact ⟨h1, h2⟩⟩)
    have h4 := Int.floor_le (w.re / M q)
    have h5 := Int.lt_floor_add_one (w.re / M q)
    rw [le_div_iff₀ hM'] at h4
    rw [div_lt_iff₀ hM'] at h5
    simp only [hw', add_re, mul_re, intCast_re, natCast_re, intCast_im, natCast_im, mul_zero,
      sub_zero]
    push_cast
    constructor <;> linarith
  choose δ hδ hb using h2
  obtain ⟨q₀, hq₀⟩ := Finite.exists_min δ
  refine ⟨H, δ q₀, by linarith, hδ q₀, fun A w h1 h2 => ?_⟩
  obtain ⟨q, γ, hγ, hq⟩ := exists_rep Γ A
  rw [hq, hf.norm_atCusp_left hγ _ (by linarith)]
  exact (hq₀ q).trans (hb q w h1 h2)

end ContextShadow
