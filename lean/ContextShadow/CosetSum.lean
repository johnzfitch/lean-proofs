/-
"Every Context Casts a Shadow", Proposition 7.4, second step: from the group `Γ` to `SL(2,ℤ)`.

Let `H` be a function on the upper half-plane with `H(γτ) = (cτ+d)² H(τ)` for `γ ∈ Γ`. The sum of
`(cτ+d)^{-2} H(Aτ)` over representatives `A` of the cosets of `Γ` has the same law for all of
`SL(2,ℤ)`, so Green's formula applies to it. If `∂H/∂τ̄ = -(i/2) h` with `h ≥ 0` and the sum tends
to zero at `i∞`, then `h = 0`.
-/
import ContextShadow.Green
import ContextShadow.Modular

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### The slash action of weight two -/

/-- `(H|A)(τ) = (cτ+d)^{-2} H(Aτ)`. -/
noncomputable def slash₂ (H : ℂ → ℂ) (A : SL(2, ℤ)) (τ : ℂ) : ℂ := (den A τ ^ 2)⁻¹ * H (act A τ)

lemma slash₂_mul (H : ℂ → ℂ) (A B : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    slash₂ H A (act B τ) = den B τ ^ 2 * slash₂ H (A * B) τ := by
  have h1 := den_ne_zero B hτ.ne'
  have h2 := den_ne_zero A (act_im_pos B hτ).ne'
  rw [slash₂, slash₂, act_mul A B hτ, den_mul A B hτ]
  field_simp

variable {Γ : Subgroup SL(2, ℤ)} {H : ℂ → ℂ}

lemma slash₂_left (hH : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → H (act γ τ) = den γ τ ^ 2 * H τ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (A : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    slash₂ H (γ * A) τ = slash₂ H A τ := by
  have h1 := den_ne_zero A hτ.ne'
  have h2 := den_ne_zero γ (act_im_pos A hτ).ne'
  rw [slash₂, slash₂, act_mul γ A hτ, den_mul γ A hτ, hH γ hγ _ (act_im_pos A hτ)]
  field_simp

/-- The sum of `H|A` over the cosets of `Γ`. The representatives are the inverses of the
representatives of the left cosets. -/
noncomputable def cosetSum (Γ : Subgroup SL(2, ℤ)) [Fintype (SL(2, ℤ) ⧸ Γ)] (H : ℂ → ℂ) (τ : ℂ) :
    ℂ := ∑ q : SL(2, ℤ) ⧸ Γ, slash₂ H (Quotient.out q)⁻¹ τ

/-- The sum over the cosets has the transformation law of weight two for all of `SL(2,ℤ)`. -/
theorem cosetSum_act [Fintype (SL(2, ℤ) ⧸ Γ)]
    (hH : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → H (act γ τ) = den γ τ ^ 2 * H τ) (B : SL(2, ℤ)) {τ : ℂ}
    (hτ : 0 < τ.im) : cosetSum Γ H (act B τ) = den B τ ^ 2 * cosetSum Γ H τ := by
  rw [cosetSum, cosetSum, Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm B⁻¹) _ _ fun q => ?_
  rw [slash₂_mul H _ B hτ]
  congr 1
  rw [MulAction.toPerm_apply]
  have h1 : ((Quotient.out (B⁻¹ • q) : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) =
      ((B⁻¹ * Quotient.out q : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) := by
    rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_coe, QuotientGroup.out_eq']
  have h2 := QuotientGroup.eq.1 h1
  have h3 : (Quotient.out q)⁻¹ * B = ((Quotient.out (B⁻¹ • q))⁻¹ * (B⁻¹ * Quotient.out q))⁻¹ *
      (Quotient.out (B⁻¹ • q))⁻¹ := by group
  rw [h3]
  exact slash₂_left hH (Γ.inv_mem h2) _ hτ

/-! ### The derivative with respect to `τ̄` -/

/-- The chain rule for `∂/∂τ̄` and a Möbius transformation. -/
lemma dbar_slash₂ (A : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im)
    (hH : DifferentiableAt ℝ H (act A τ)) :
    DifferentiableAt ℝ (slash₂ H A) τ ∧
      dbar (slash₂ H A) τ = ((‖den A τ‖ ^ 4)⁻¹ : ℝ) * dbar H (act A τ) := by
  have hd := den_ne_zero A hτ.ne'
  have h1 := (hasDerivAt_act A hτ).hasFDerivAt.restrictScalars ℝ
  have h2 := (hasFDerivAt_wirtinger hH).comp τ h1
  set c := (den A τ ^ 2)⁻¹ with hc
  have h3 : HasFDerivAt (fun w => H (act A w)) ((dbar H (act A τ) * conj c) •
      (conjCLE : ℂ →L[ℝ] ℂ) + (dtau H (act A τ) * c) • ContinuousLinearMap.id ℝ ℂ) τ := by
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.id_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
      map_mul]
    ring
  have h4 : DifferentiableAt ℂ (fun w => (den A w ^ 2)⁻¹) τ := by
    refine DifferentiableAt.inv ?_ (pow_ne_zero 2 hd)
    unfold den; fun_prop
  refine ⟨(h4.restrictScalars ℝ).mul h3.differentiableAt, ?_⟩
  have h5 := dbar_mul (h4.restrictScalars ℝ) h3.differentiableAt
  rw [dbar_of_differentiableAt h4, (wirtinger h3).1, zero_mul, zero_add] at h5
  change dbar (fun w => (den A w ^ 2)⁻¹ * H (act A w)) τ = _
  rw [h5, ← hc]
  have h6 : c * conj c = ((‖den A τ‖ ^ 4)⁻¹ : ℝ) := by
    rw [mul_conj, normSq_eq_norm_sq, hc, norm_inv, norm_pow]
    congr 1
    rw [inv_pow, ← pow_mul]
  linear_combination dbar H (act A τ) * h6

lemma contDiffOn_slash₂ (hH : ContDiffOn ℝ 1 H upperHalfPlaneSet) (A : SL(2, ℤ)) :
    ContDiffOn ℝ 1 (slash₂ H A) upperHalfPlaneSet := by
  have h1 : DifferentiableOn ℂ (fun w => (den A w ^ 2)⁻¹) upperHalfPlaneSet := by
    refine DifferentiableOn.inv ?_ fun τ hτ => pow_ne_zero 2 (den_ne_zero A (ne_of_gt hτ))
    unfold den; fun_prop
  have h2 := contDiffOn_of_holo h1 1
  have h3 := contDiffOn_of_holo (differentiableOn_act A) 1
  exact ContDiffOn.mul h2 (hH.comp h3 fun τ hτ => act_im_pos A hτ)

/-! ### Vanishing -/

lemma norm_arcFactor_le {x : ℝ} (hx : x ∈ Icc (-(1 / 2)) (1 / 2 : ℝ)) : ‖arcFactor x‖ ≤ 2 := by
  have h0 := arc_pos hx
  have hr := Real.sqrt_pos.2 h0
  have h1 : |x| ≤ √(1 - x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
  have h2 : ‖((x / √(1 - x ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hr]
    exact div_le_one_of_le₀ h1 hr.le
  calc ‖arcFactor x‖ ≤ ‖I‖ + ‖((x / √(1 - x ^ 2) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 := by rw [norm_I]; linarith

/-- **The vanishing theorem.** Let `H` have the transformation law of weight two for `Γ`, with
`∂H/∂τ̄ = -(i/2) h` and `h ≥ 0`, and let every `H|A` tend to zero at `i∞`. Then `h(Aτ) = 0` for the
representatives `A` and all `τ` above the unit arc with `|Re τ| < 1/2`. -/
theorem vanishing [Γ.FiniteIndex] (hC : ContDiffOn ℝ 1 H upperHalfPlaneSet)
    (hH : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → H (act γ τ) = den γ τ ^ 2 * H τ) {h : ℂ → ℝ}
    (h0 : ∀ τ : ℂ, 0 < τ.im → 0 ≤ h τ) (hd : ∀ τ : ℂ, 0 < τ.im → dbar H τ = -(I / 2) * h τ)
    (hlim : ∀ A : SL(2, ℤ), ∀ ε > 0, ∃ R₀ : ℝ, ∀ x ∈ Icc (-(1 / 2)) (1 / 2 : ℝ), ∀ s, R₀ ≤ s →
      ‖slash₂ H A (arcMap (x, s))‖ ≤ ε) (q : SL(2, ℤ) ⧸ Γ) {x s : ℝ}
    (hx : x ∈ Ioo (-(1 / 2)) (1 / 2 : ℝ)) (hs : 0 < s) :
    h (act (Quotient.out q)⁻¹ (arcMap (x, s))) = 0 := by
  let _ := Γ.fintypeQuotientOfFiniteIndex
  have hab : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
  set S := cosetSum Γ H with hS
  set G : ℂ → ℝ := fun τ => ∑ q : SL(2, ℤ) ⧸ Γ,
    (‖den (Quotient.out q)⁻¹ τ‖ ^ 4)⁻¹ * h (act (Quotient.out q)⁻¹ τ) with hG
  have hSC : ContDiffOn ℝ 1 S upperHalfPlaneSet := by
    have : S = fun τ => ∑ q : SL(2, ℤ) ⧸ Γ, slash₂ H (Quotient.out q)⁻¹ τ := rfl
    rw [this]
    exact ContDiffOn.sum fun q _ => contDiffOn_slash₂ hC _
  have hdiff : ∀ {τ : ℂ}, 0 < τ.im → DifferentiableAt ℝ H τ := fun hτ =>
    (hC.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)).differentiableAt one_ne_zero
  have hG0 : ∀ τ : ℂ, 0 < τ.im → 0 ≤ G τ := fun τ hτ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (by positivity) (h0 _ (act_im_pos _ hτ))
  -- `∂S/∂τ̄ = -(i/2) G`
  have hSd : ∀ τ : ℂ, 0 < τ.im → dbar S τ = -(I / 2) * G τ := by
    intro τ hτ
    have h1 : dbar S τ = ∑ q : SL(2, ℤ) ⧸ Γ, dbar (slash₂ H (Quotient.out q)⁻¹) τ := by
      have h2 : fderiv ℝ S τ =
          ∑ q : SL(2, ℤ) ⧸ Γ, fderiv ℝ (slash₂ H (Quotient.out q)⁻¹) τ :=
        fderiv_fun_sum fun q _ => (dbar_slash₂ _ hτ (hdiff (act_im_pos _ hτ))).1
      simp only [dbar, dx, dy, h2, sum_apply]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    rw [h1, hG]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [(dbar_slash₂ _ hτ (hdiff (act_im_pos _ hτ))).2, hd _ (act_im_pos _ hτ)]
    push_cast; ring
  have hGc : ContinuousOn G upperHalfPlaneSet := by
    have h1 := hSC.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet le_rfl
    have h2 : ContinuousOn (fun τ => (2 * I * dbar S τ).re) upperHalfPlaneSet := by
      unfold dbar dx dy
      exact continuous_re.comp_continuousOn (continuousOn_const.mul
        (((h1.clm_apply continuousOn_const).add
          (continuousOn_const.mul (h1.clm_apply continuousOn_const))).div_const 2))
    refine h2.congr fun τ hτ => ?_
    simp only [hSd τ hτ]
    have : 2 * I * (-(I / 2) * (G τ : ℂ)) = (G τ : ℂ) := by linear_combination -(G τ : ℂ) * I_sq
    rw [this, ofReal_re]
  have hac : Continuous arcMap := by unfold arcMap; fun_prop
  set J : ℝ → ℝ := fun R => ∫ p in Ioc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioc 0 R, G (arcMap p) with hJ
  have hsub : ∀ R : ℝ, Ioc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioc 0 R ⊆ Icc (-(1 / 2)) (1 / 2) ×ˢ Icc 0 R :=
    fun R => prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hint : ∀ R : ℝ, IntegrableOn (fun p => G (arcMap p))
      (Ioc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioc 0 R) := fun R => by
    have h1 : ContinuousOn (fun p => G (arcMap p)) (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc 0 R) :=
      hGc.comp hac.continuousOn fun p hp => arcMap_im_pos hp.1 hp.2.1
    exact (h1.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (hsub R)
  have hGp : ∀ R : ℝ, ∀ p ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioc 0 R, 0 ≤ G (arcMap p) :=
    fun R p hp => hG0 _ (arcMap_im_pos (Ioc_subset_Icc_self hp.1) hp.2.1.le)
  -- Green's formula
  have hgreen : ∀ R : ℝ, 0 ≤ R → -I * (J R : ℂ) =
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), arcFactor x * S (arcMap (x, R)) := by
    intro R hR
    have hT : ∀ τ : ℂ, 0 < τ.im → S (τ + 1) = S τ := fun τ hτ => by
      have h1 := cosetSum_act hH ModularGroup.T hτ
      simpa [act, den, ModularGroup.T] using h1
    have hI : ∀ τ : ℂ, 0 < τ.im → S (-1 / τ) = τ ^ 2 * S τ := fun τ hτ => by
      have h1 := cosetSum_act hH ModularGroup.S hτ
      simpa [act, den, ModularGroup.S] using h1
    rw [← green_weight_two hSC hT hI hR]
    have h1 : ∫ p in Ioc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioc 0 R, G (arcMap p) =
        ∫ x in Ioc (-(1 / 2) : ℝ) (1 / 2), ∫ s in Ioc 0 R, G (arcMap (x, s)) :=
      setIntegral_prod _ (hint R)
    rw [show J R = _ from h1, intervalIntegral.integral_of_le hab, ← integral_complex_ofReal,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [intervalIntegral.integral_of_le hR, ← integral_complex_ofReal, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [hSd _ (arcMap_im_pos (Ioc_subset_Icc_self hx) hs.1.le)]
    ring
  -- the integral over the upper side tends to zero
  have hsmall : ∀ ε > 0, ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → J R ≤ ε := by
    intro ε hε
    choose! R₀ hR₀ using fun A : SL(2, ℤ) => hlim A
    set c : ℝ := (Fintype.card (SL(2, ℤ) ⧸ Γ) : ℝ) with hc
    have hc0 : 0 < c := by
      rw [hc]; exact_mod_cast Fintype.card_pos_iff.2 ⟨((1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ)⟩
    set e := ε / (2 * c) with he
    have he0 : 0 < e := by positivity
    refine ⟨max 0 (∑ q : SL(2, ℤ) ⧸ Γ, |R₀ (Quotient.out q)⁻¹ e|), fun R hR => ?_⟩
    have h1 := congrArg norm (hgreen R ((le_max_left _ _).trans hR))
    rw [norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs] at h1
    refine (le_abs_self _).trans (h1.le.trans ?_)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-(1 / 2) : ℝ))
      (b := 1 / 2) (f := fun x => arcFactor x * S (arcMap (x, R))) (C := ε) fun x hx => by
        rw [uIoc_of_le hab] at hx
        have hx' := Ioc_subset_Icc_self hx
        have h3 : ‖S (arcMap (x, R))‖ ≤ c * e := by
          calc _ ≤ ∑ q : SL(2, ℤ) ⧸ Γ, e := norm_sum_le_of_le _ fun q _ => by
                refine hR₀ _ e he0 x hx' R (le_trans (le_trans (le_abs_self _) ?_)
                  ((le_max_right _ _).trans hR))
                exact Finset.single_le_sum
                  (f := fun q : SL(2, ℤ) ⧸ Γ => |R₀ (Quotient.out q)⁻¹ e|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
            _ = c * e := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        calc _ ≤ 2 * (c * e) := by
              rw [norm_mul]
              exact mul_le_mul (norm_arcFactor_le hx') h3 (norm_nonneg _) zero_le_two
          _ = ε := by rw [he]; field_simp
    refine h2.trans (le_of_eq ?_)
    norm_num
  -- so the integral is zero for every `R`
  have hzero : J (s + 1) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) (hGp _))
    obtain ⟨R₀, h1⟩ := hsmall ε hε
    refine (setIntegral_mono_set (hint (max R₀ (s + 1))) ?_ ?_).trans
      ((h1 _ (le_max_left _ _)).trans (by linarith))
    · exact (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2
        (.of_forall (hGp _))
    · exact (prod_mono_right (Ioc_subset_Ioc_right (le_max_right _ _))).eventuallyLE
  have hae : (fun p => G (arcMap p)) =ᵐ[volume.restrict
      (Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioo 0 (s + 1))] fun _ => 0 := by
    refine ae_restrict_of_ae_restrict_of_subset
      (prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self) ?_
    exact (setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff'
      (measurableSet_Ioc.prod measurableSet_Ioc)).2 (.of_forall (hGp _))) (hint _)).1 hzero
  have hmem : (x, s) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioo 0 (s + 1) := ⟨hx, hs, by linarith⟩
  have h1 := Measure.eqOn_open_of_ae_eq hae (isOpen_Ioo.prod isOpen_Ioo)
    (hGc.comp hac.continuousOn fun p hp =>
      arcMap_im_pos (Ioo_subset_Icc_self hp.1) hp.2.1.le) continuousOn_const hmem
  have hpos := arcMap_im_pos (p := (x, s)) (Ioo_subset_Icc_self hx) hs.le
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
    mul_nonneg (by positivity) (h0 _ (act_im_pos _ hpos))).1 h1 q (Finset.mem_univ q)
  refine (mul_eq_zero.1 h2).resolve_left ?_
  have := norm_pos_iff.2 (den_ne_zero (Quotient.out q)⁻¹ hpos.ne')
  positivity

end ContextShadow
