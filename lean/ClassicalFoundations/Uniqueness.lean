/-
"Classical Foundations", Theorem 5.3(c) and Corollary 5.6: a mock modular form determines its shadow
and its completion.

The paper cites the isomorphism of Eichler cohomology, which concerns cusp forms, but it states the
uniqueness for shadows `g ∈ M_{2-k}`. For cusp forms the library `ContextShadow` has a proof
(`shadow_eq_of_cocycle_eq`). For `k > 1` the statement holds for all modular forms, and this file
proves it. If the periods of `g` vanish, `g*` satisfies the transformation law of weight `k`, so
`H = g* g` has the transformation law of weight two and `∂H/∂τ̄ = -(i/2) y^{-k} |g|²`. At a cusp `g`
is bounded, and `g*` tends to zero there, because `∫_0^∞ (2y + s)^{-k} ds → 0` for `k > 1`. So the
boundary terms of Green's formula vanish and `g = 0`.
-/
import ContextShadow.CocycleModule

namespace ClassicalFoundations

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups ContextShadow
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f g p : ℂ → ℂ}

/-! ### The terms at a cusp -/

/-- For `k > 1` and `g` bounded near `i∞`, `g*(τ) → 0` as `Im τ → ∞`, uniformly in `Re τ`. -/
lemma eichler_small (hk : 1 < k) {C : ℝ} (hC : ∀ τ : ℂ, 1 ≤ τ.im → ‖g τ‖ ≤ C) {ε : ℝ}
    (hε : 0 < ε) : ∃ R : ℝ, 1 ≤ R ∧ ∀ τ : ℂ, R ≤ τ.im → ‖eichler k g τ‖ ≤ ε := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC I (by simp))
  have hk0 : 0 < k - 1 := by linarith
  have hlim : Tendsto (fun y : ℝ => ‖ck k‖ * (C * (y ^ (-(k - 1)) / (k - 1)))) atTop (𝓝 0) := by
    have h1 := (((tendsto_rpow_neg_atTop hk0).div_const (k - 1)).const_mul C).const_mul ‖ck k‖
    simpa using h1
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hε)
  refine ⟨max 1 R, le_max_left _ _, fun τ hτ => ?_⟩
  have h1 : 1 ≤ τ.im := (le_max_left _ _).trans hτ
  have h0 : 0 < τ.im := by linarith
  refine le_trans ?_ (hR τ.im ((le_max_right _ _).trans hτ)).le
  rw [eichler, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h2 : ∫ s in Ioi (0 : ℝ), C * (τ.im + s) ^ (-k) = C * (τ.im ^ (-(k - 1)) / (k - 1)) := by
    rw [integral_const_mul]
    congr 1
    have h3 := (measurePreserving_add_right volume τ.im).setIntegral_preimage_emb
      (measurableEmbedding_addRight τ.im) (fun s : ℝ => s ^ (-k)) (Ioi τ.im)
    have h4 : (fun s : ℝ => s + τ.im) ⁻¹' Ioi τ.im = Ioi 0 := by ext s; simp
    rw [h4, integral_Ioi_rpow_of_lt (by linarith) h0] at h3
    simp only [add_comm _ τ.im] at h3
    rw [h3, show -k + 1 = -(k - 1) by ring, neg_div_neg_eq]
  rw [← h2, rayInt]
  refine norm_integral_le_of_norm_le (integrable_shift_rpow h0 hk C) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_)
  have hs : 0 < s := hs
  rw [form_ray, norm_mul, norm_mul, norm_I, mul_one, RCLike.norm_conj,
    norm_mul_I_cpow (by linarith)]
  refine mul_le_mul (hC _ (by simp; linarith)) ?_ (by positivity) hC0
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

/-- The period integral of a shadow tends to zero at `i∞`, uniformly in `Re τ`. -/
lemma cocycle_small (hk : 0 < k) (A : SL(2, ℤ)) {g₁ : ℂ → ℂ} (h : ShadowDecay k g)
    (h₁ : ShadowDecay k g₁) (hlaw : ShadowLaw k 1 A g g₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ τ : ℂ, R ≤ τ.im → ‖cocycle k g₁ A τ‖ ≤ ε := by
  by_cases hc : A 1 0 = 0
  · exact ⟨1, le_rfl, fun τ _ => by simpa [cocycle, hc] using hε.le⟩
  set a : ℂ := ((A 1 1 / A 1 0 : ℝ) : ℂ) with ha
  have hint : IntegrableOn (fun s : ℝ => form k g₁ I (a + s * I)) (Ioi 0) :=
    integrableOn_form_cusp h h₁ (by simp) hlaw hc (by simp)
  set B : ℝ := 1 + ‖a‖ with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [norm_nonneg a]
  set G : ℝ → ℝ := fun s => ‖conj (g₁ (-conj (a + s * I)))‖ with hG
  -- the integrand at `i` dominates `G(s) (s+1)^{-k}`
  have hcmp : ∀ s ∈ Ioi (0 : ℝ), G s * (s + 1) ^ (-k) ≤ B ^ k * ‖form k g₁ I (a + s * I)‖ := by
    intro s hs
    have hs : 0 < s := hs
    have e1 : ‖(a + s * I + I : ℂ)‖ ≤ B * (s + 1) := by
      have : ‖(a + s * I + I : ℂ)‖ ≤ ‖a‖ + (s + 1) := by
        refine (norm_add_le _ _).trans ?_
        have h2 : ‖(s : ℂ) * I‖ = s := by simp [abs_of_pos hs]
        have h3 := norm_add_le a (s * I)
        rw [h2] at h3
        rw [norm_I]; linarith
      nlinarith [norm_nonneg a]
    have e2 : 0 < ‖(a + s * I + I : ℂ)‖ := by
      refine norm_pos_iff.2 fun h => ?_
      have := congrArg im h
      simp [ha] at this
      linarith
    have e3 : (B * (s + 1)) ^ (-k) ≤ ‖(a + s * I + I : ℂ)‖ ^ (-k) :=
      Real.rpow_le_rpow_of_nonpos e2 e1 (by linarith)
    rw [Real.mul_rpow (by linarith) (by linarith), Real.rpow_neg (by linarith),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)] at e3
    rw [form, norm_mul, ← ofReal_neg, norm_cpow_real, mul_left_comm]
    exact mul_le_mul_of_nonneg_left e3 (norm_nonneg _)
  have hmeas : AEStronglyMeasurable G (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi
    have hs : 0 < s := hs
    refine ContinuousAt.continuousWithinAt (Continuous.continuousAt continuous_norm |>.comp ?_)
    have h2 : -conj (a + s * I) ∈ upperHalfPlaneSet := by simp [ha, hs]
    refine continuous_conj.continuousAt.comp ?_
    exact ContinuousAt.comp (f := fun s : ℝ => -conj (a + s * I))
      (h₁.holo.continuousOn.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds h2)) (by fun_prop)
  have hlim : Tendsto (fun y : ℝ => ‖ck k‖ * ∫ s in Ioi (0 : ℝ), G s * (s + y) ^ (-k)) atTop
      (𝓝 (‖ck k‖ * ∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => B ^ k * ‖form k g₁ I (a + s * I)‖) ?_ ?_ (hint.norm.const_mul _) ?_
    · filter_upwards [eventually_ge_atTop 1] with y hy
      refine hmeas.mul (ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi)
      have hs : 0 < s := hs
      exact (ContinuousAt.rpow_const (f := fun s : ℝ => s + y) (by fun_prop)
        (Or.inl (by linarith : (0 : ℝ) < s + y).ne')).continuousWithinAt
    · filter_upwards [eventually_ge_atTop 1] with y hy
      refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_)
      refine le_trans ?_ (hcmp s hs)
      have hs : 0 < s := hs
      have h3 : 0 ≤ (s + y) ^ (-k) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) h3)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    · refine .of_forall fun s => ?_
      have h3 := ((tendsto_rpow_neg_atTop hk).comp
        (tendsto_atTop_add_const_left atTop s tendsto_id)).const_mul (G s)
      simpa using h3
  rw [integral_zero, mul_zero] at hlim
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hε)
  refine ⟨max 1 R, le_max_left _ _, fun τ hτ => ?_⟩
  have h1 : 1 ≤ τ.im := (le_max_left _ _).trans hτ
  refine le_trans ?_ (hR τ.im ((le_max_right _ _).trans hτ)).le
  rw [cocycle, ite_eq_right hc, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [rayInt]
  have hdom : IntegrableOn (fun s => G s * (s + τ.im) ^ (-k)) (Ioi 0) := by
    refine Integrable.mono' (hint.norm.const_mul (B ^ k)) ?_ ?_
    · refine hmeas.mul (ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi)
      have hs : 0 < s := hs
      exact (ContinuousAt.rpow_const (f := fun s : ℝ => s + τ.im) (by fun_prop)
        (Or.inl (by linarith : (0 : ℝ) < s + τ.im).ne')).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_)
      refine le_trans ?_ (hcmp s hs)
      have hs : 0 < s := hs
      have h3 : 0 ≤ (s + τ.im) ^ (-k) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) h3)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  refine norm_integral_le_of_norm_le hdom ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_)
  have hs : 0 < s := hs
  rw [norm_mul, norm_I, mul_one, form, norm_mul, ← ofReal_neg, norm_cpow_real]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (by linarith)
  have h4 := (le_abs_self _).trans (abs_im_le_norm (a + s * I + τ))
  simpa [ha] using h4

/-! ### A modular Eichler integral -/

/-- A mock modular form `p` with shadow `g` for which `(p + g*) g` tends to zero at every cusp has
the shadow zero. -/
lemma shadow_eq_zero_of_small [Γ.FiniteIndex] (hf : IsMock k ν Γ p g) (hs : ShadowDecay k g)
    (hlim : ∀ A : SL(2, ℤ), ∀ ε > 0, ∃ R₀ : ℝ, ∀ x ∈ Icc (-(1 / 2)) (1 / 2 : ℝ), ∀ s, R₀ ≤ s →
      ‖slash₂ (fun τ => completion k p g τ * g τ) A (arcMap (x, s))‖ ≤ ε) :
    ∀ τ : ℂ, 0 < τ.im → g τ = 0 := by
  have hc := hf.shadow
  have hu : ∀ γ ∈ Γ, ν γ * conj (ν γ) = 1 := fun γ hγ => by
    rw [mul_conj, normSq_eq_norm_sq, (hc.shadowLaw hγ).1]; simp
  set H : ℂ → ℂ := fun τ => completion k p g τ * g τ with hH
  have hHC : ContDiffOn ℝ 1 H upperHalfPlaneSet :=
    ((contDiffOn_completion hf.holo hs).of_le (by exact_mod_cast le_top)).mul
      (contDiffOn_of_holo hc.holo 1)
  have hlaw : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → H (act γ τ) = den γ τ ^ 2 * H τ := by
    intro γ hγ τ hτ
    have hd := den_ne_zero γ hτ.ne'
    have e1 : den γ τ ^ (k : ℂ) * den γ τ ^ ((2 - k : ℝ) : ℂ) = den γ τ ^ 2 := by
      rw [← cpow_add _ _ hd, ← cpow_natCast]
      congr 1; push_cast; ring
    simp only [hH]
    rw [hf.law γ hγ τ hτ, hc.law γ hγ τ hτ, ← e1]
    linear_combination (den γ τ ^ (k : ℂ) * den γ τ ^ ((2 - k : ℝ) : ℂ) * completion k p g τ *
      g τ) * hu γ hγ
  have hdb : ∀ τ : ℂ, 0 < τ.im →
      dbar H τ = -(I / 2) * ((τ.im ^ (-k) * ‖g τ‖ ^ 2 : ℝ) : ℂ) := by
    intro τ hτ
    have hn := isOpen_upperHalfPlaneSet.mem_nhds hτ
    have h1 : DifferentiableAt ℂ g τ := hc.holo.differentiableAt hn
    have h2 : DifferentiableAt ℝ (completion k p g) τ :=
      ((contDiffOn_completion hf.holo hs).contDiffAt hn).differentiableAt (by simp)
    rw [hH, dbar_mul h2 (h1.restrictScalars ℝ), dbar_of_differentiableAt h1, mul_zero, add_zero,
      dbar_completion hf.holo hs hτ, dbar_eichler' hs hτ, mul_assoc, conj_mul']
    push_cast; ring
  have hpos : ∀ τ : ℂ, 0 < τ.im → 0 ≤ τ.im ^ (-k) * ‖g τ‖ ^ 2 := fun τ hτ => by positivity
  set q : SL(2, ℤ) ⧸ Γ := ((1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) with hq
  have hmem : (Quotient.out q)⁻¹ ∈ Γ := by
    have h1 : ((Quotient.out q : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) = ((1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) :=
      QuotientGroup.out_eq' q
    simpa using QuotientGroup.eq.1 h1
  have hz : ∀ x ∈ Ioo (-(1 / 2)) (1 / 2 : ℝ), ∀ s : ℝ, 0 < s → g (arcMap (x, s)) = 0 := by
    intro x hx s hs0
    have h1 := vanishing hHC hlaw hpos hdb hlim q hx hs0
    have hτ := arcMap_im_pos (p := (x, s)) (Ioo_subset_Icc_self hx) hs0.le
    set A := (Quotient.out q)⁻¹ with hA
    have h2 : g (act A (arcMap (x, s))) = 0 := by
      have h3 := Real.rpow_pos_of_pos (act_im_pos A hτ) (-k)
      simpa using (mul_eq_zero.1 h1).resolve_left h3.ne'
    rw [hc.law A hmem _ hτ] at h2
    have h3 : conj (ν A) ≠ 0 := fun h => by simpa [h] using hu A hmem
    have h4 : den A (arcMap (x, s)) ^ ((2 - k : ℝ) : ℂ) ≠ 0 := by
      simp [cpow_eq_zero_iff, den_ne_zero A hτ.ne']
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero h3 h4)
  have hev : g =ᶠ[𝓝 (2 * I)] 0 := by
    have h1 : {τ : ℂ | |τ.re| < 1 / 2 ∧ 1 < τ.im} ∈ 𝓝 (2 * I) := by
      refine IsOpen.mem_nhds ?_ ⟨by simp, by simp⟩
      exact (isOpen_lt continuous_re.abs continuous_const).inter
        (isOpen_lt continuous_const continuous_im)
    filter_upwards [h1] with τ hτ
    have hx := abs_lt.1 hτ.1
    have h2 : arcMap (τ.re, τ.im - √(1 - τ.re ^ 2)) = τ := by
      apply Complex.ext <;> simp [arcMap]
    have h3 : √(1 - τ.re ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg τ.re])
    have h4 := hz τ.re ⟨hx.1, hx.2⟩ (τ.im - √(1 - τ.re ^ 2)) (by linarith [hτ.2])
    rw [h2] at h4
    exact h4
  have han := hc.holo.analyticOnNhd isOpen_upperHalfPlaneSet
  exact fun τ hτ => han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected (z₀ := 2 * I) (by simp) hev hτ

/-- **A modular form of weight `2 - k`, `k > 1`, whose periods all vanish is zero.** Equivalently,
the Eichler integral `g*` alone never has the transformation law of weight `k`, unless `g = 0`. For
cusp forms this holds for every real `k` and follows from `extension_trivial_iff`. -/
theorem eq_zero_of_cocycle_eq_zero [Γ.FiniteIndex] (hk : 1 < k)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (h0 : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = 0) : ∀ τ : ℂ, 0 < τ.im → g τ = 0 := by
  have hm : IsMock k ν Γ (fun _ => 0) g := (isMock_iff (.inr hk)).2
    ⟨differentiableOn_const _, h, fun γ hγ τ hτ => by rw [h0 γ hγ τ hτ, slash]; simp⟩
  refine shadow_eq_zero_of_small hm (h.shadowDecay (.inr hk)) fun A ε hε => ?_
  have hs := h.shadowDecay (k := k) (.inr hk)
  have hs₁ := h.shadowDecay_atCusp (k := k) (.inr hk) A
  set g₁ := atCusp (2 - k) g A with hg₁
  have hlaw : ShadowLaw k 1 A g g₁ := by
    intro w hw
    have h1 := den_ne_zero A hw.ne'
    rw [hg₁, atCusp, map_one, one_mul, ← mul_assoc, ← cpow_add _ _ h1]
    simp
  obtain ⟨C, hC⟩ := h.bounded A
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC I (by simp))
  set δ := ε / (2 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨R₁, h11, h12⟩ := eichler_small hk hC hδ0
  obtain ⟨R₂, -, h22⟩ := cocycle_small (by linarith) A hs hs₁ hlaw hδ0
  refine ⟨max R₁ R₂, fun x hx s hs' => ?_⟩
  have hs1 : 1 ≤ s := h11.trans ((le_max_left _ _).trans hs')
  have him : s ≤ (arcMap (x, s)).im := by
    rw [arcMap_im]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  set τ := arcMap (x, s)
  have hτ0 : 0 < τ.im := by linarith
  have hd := den_ne_zero A hτ0.ne'
  have e1 : slash₂ (fun τ => completion k (fun _ => 0) g τ * g τ) A τ =
      (eichler k g₁ τ - cocycle k g₁ A τ) * g₁ τ := by
    rw [← atCusp_eichler A hs hs₁ hτ0, hg₁]
    have e2 : (den A τ ^ 2)⁻¹ = den A τ ^ (-(k : ℂ)) * den A τ ^ (-((2 - k : ℝ) : ℂ)) := by
      rw [← cpow_add _ _ hd, ← cpow_natCast, ← cpow_neg]
      congr 1; push_cast; ring
    rw [slash₂, e2, atCusp, atCusp, completion]
    ring
  rw [e1, norm_mul]
  have e3 := h12 τ ((le_max_left _ _).trans (hs'.trans him))
  have e4 := h22 τ ((le_max_right _ _).trans (hs'.trans him))
  have e5 := hC τ (hs1.trans him)
  calc _ ≤ (δ + δ) * (C + 1) :=
        mul_le_mul ((norm_sub_le _ _).trans (add_le_add e3 e4)) (e5.trans (by linarith))
          (norm_nonneg _) (by positivity)
    _ = ε := by rw [hδ]; field_simp; ring

/-! ### Theorem 5.3(c) -/

lemma IsModular_sub {w : ℝ} {μ : SL(2, ℤ) → ℂ} {g₁ g₂ : ℂ → ℂ} (h₁ : IsModular w μ Γ g₁)
    (h₂ : IsModular w μ Γ g₂) : IsModular w μ Γ (fun τ => g₁ τ - g₂ τ) := by
  have h3 : IsModular w μ Γ (fun τ => -g₂ τ) := by
    refine ⟨h₂.holo.neg, h₂.norm_mult, fun γ hγ τ hτ => ?_, fun A => ?_⟩
    · rw [h₂.law γ hγ τ hτ]; ring
    · obtain ⟨C, Y, h⟩ := h₂.bdd A
      exact ⟨C, Y, fun τ hτ => by simpa [atCusp] using h τ hτ⟩
  simpa only [sub_eq_add_neg] using h₁.add h3

/-- **Theorem 5.3(c), the periods determine the shadow.** Two modular forms of weight `2 - k` with
the same periods are equal, if both are cusp forms (any real `k`) or if `k > 1`. -/
theorem shadow_unique_of_cocycle [Γ.FiniteIndex] {g₁ g₂ : ℂ → ℂ}
    (h₁ : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g₁)
    (h₂ : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g₂)
    (hc : (IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₁ ∧
      IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₂) ∨ 1 < k)
    (h : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → cocycle k g₁ γ τ = cocycle k g₂ γ τ) {τ : ℂ}
    (hτ : 0 < τ.im) : g₁ τ = g₂ τ := by
  rcases hc with ⟨c₁, c₂⟩ | hk
  · exact shadow_eq_of_cocycle_eq c₁ c₂ h hτ
  refine sub_eq_zero.1 (eq_zero_of_cocycle_eq_zero hk (IsModular_sub h₁ h₂) (fun γ hγ τ hτ => ?_)
    τ hτ)
  have h3 := h γ hγ τ hτ
  by_cases hc : γ 1 0 = 0
  · simp [cocycle, hc]
  have hi : ∀ {g : ℂ → ℂ}, IsModular (2 - k) (fun γ => conj (ν γ)) Γ g →
      IntegrableOn (fun s : ℝ => form k g τ ((γ 1 1 / γ 1 0 : ℝ) + s * I)) (Ioi 0) := by
    intro g hg
    have hd := hg.shadowDecay (k := k) (.inr hk)
    obtain ⟨a1, a2⟩ := hg.shadowLaw hγ
    exact integrableOn_form_cusp hd hd a1 a2 hc hτ
  rw [cocycle, cocycle, ite_eq_right hc, ite_eq_right hc] at h3
  rw [cocycle, ite_eq_right hc]
  have h4 : rayInt (form k (fun τ => g₁ τ - g₂ τ) τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ) =
      rayInt (form k g₁ τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ) -
        rayInt (form k g₂ τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ) := by
    rw [rayInt, rayInt, rayInt, ← integral_sub ((hi h₁).mul_const I) ((hi h₂).mul_const I)]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [form, map_sub]
    ring
  rw [h4, mul_sub, h3, sub_self]

/-- **Theorem 5.3(c), cohomological uniqueness.** A mock modular form `f` determines its shadow and
its completion: if `g₁` and `g₂` are both shadows of `f`, they agree on the upper half-plane, and so
do the completions `f + g₁*` and `f + g₂*`. The shadows are cusp forms, or `k > 1`. -/
theorem shadow_unique [Γ.FiniteIndex] {g₁ g₂ : ℂ → ℂ} (h₁ : IsMock k ν Γ f g₁)
    (h₂ : IsMock k ν Γ f g₂)
    (hc : (IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₁ ∧
      IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₂) ∨ 1 < k) :
    (∀ τ : ℂ, 0 < τ.im → g₁ τ = g₂ τ) ∧
      ∀ τ : ℂ, 0 < τ.im → completion k f g₁ τ = completion k f g₂ τ := by
  have c₁ : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₁ ∨ 1 < k := hc.imp_left And.left
  have c₂ : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₂ ∨ 1 < k := hc.imp_left And.right
  have key : ∀ τ : ℂ, 0 < τ.im → g₁ τ = g₂ τ := fun τ hτ =>
    shadow_unique_of_cocycle h₁.shadow h₂.shadow hc (fun γ hγ τ hτ => by
      rw [← ((isMock_iff c₁).1 h₁).2.2 γ hγ τ hτ, ← ((isMock_iff c₂).1 h₂).2.2 γ hγ τ hτ]) hτ
  refine ⟨key, fun τ hτ => ?_⟩
  rw [completion, completion, eichler, eichler, rayInt, rayInt]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : 0 < s := hs
  simp only [form]
  rw [key _ (by simp; linarith)]

/-- **Corollary 5.6**, for corrections that are Eichler integrals. For a mock modular form `f` the
shadow is the only modular form whose Eichler integral restores the transformation law: `f + g'*`
satisfies it if and only if `g' = g` on the upper half-plane. For arbitrary non-holomorphic
corrections in place of the Eichler integrals of modular forms this is false, see `correction_add`
and `correction_not_unique` in `Correction.lean`. -/
theorem shadow_only [Γ.FiniteIndex] {g' : ℂ → ℂ} (hf : IsMock k ν Γ f g)
    (h' : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g')
    (hc : (IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∧
      IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g') ∨ 1 < k) :
    (∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
      completion k f g' (act γ τ) = ν γ * den γ τ ^ (k : ℂ) * completion k f g' τ) ↔
      ∀ τ : ℂ, 0 < τ.im → g' τ = g τ := by
  constructor
  · intro h τ hτ
    exact ((shadow_unique hf ⟨hf.holo, h', h⟩ hc).1 τ hτ).symm
  · intro h γ hγ τ hτ
    have key : ∀ τ : ℂ, 0 < τ.im → completion k f g' τ = completion k f g τ := by
      intro τ hτ
      rw [completion, completion, eichler, eichler, rayInt, rayInt]
      congr 2
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs : 0 < s := hs
      simp only [form]
      rw [h _ (by simp; linarith)]
    rw [key _ (act_im_pos γ hτ), key τ hτ, hf.law γ hγ τ hτ]

end ClassicalFoundations
