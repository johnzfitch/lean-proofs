/-
"Classical Foundations", Corollary 5.6: why the corollary is about Eichler integrals only.

The corollary says that `g*` is the only Eichler integral of a modular form of weight `2 - k` that
restores modularity, and that among these forms the shadow is the only signal that restores the
context to a harmonic Maass form. The first sentence is `shadow_only` in `Uniqueness.lean`. This
file shows that neither sentence holds for arbitrary corrections. If `f + g*` is a harmonic Maass
form, so is `f + (g* + H)` for every harmonic Maass form `H` of the same weight, multiplier and
group, for example for every `H ∈ M_k(Γ)` (`correction_add`). In weight `0` one can take
`H = conj(j)` with the modular invariant `j`: it is invariant, it is annihilated by `Δ_0`, it grows
at most like `e^{2πy}` at the cusp, and it is not holomorphic (`correction_not_unique`).
-/
import ContextShadow.Examples

namespace ClassicalFoundations

open Complex MeasureTheory Set Filter Topology ComplexConjugate ContextShadow MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f g F G : ℂ → ℂ}

lemma contDiffAt_of_uhp {n : WithTop ℕ∞} (hF : ContDiffOn ℝ n F upperHalfPlaneSet) {τ : ℂ}
    (hτ : 0 < τ.im) : ContDiffAt ℝ n F τ :=
  hF.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)

lemma dtau_add {τ : ℂ} (hF : DifferentiableAt ℝ F τ) (hG : DifferentiableAt ℝ G τ) :
    dtau (fun w => F w + G w) τ = dtau F τ + dtau G τ := by
  simp only [dtau, dx, dy, fderiv_fun_add hF hG, add_apply]
  ring

lemma laplacian_add (k : ℝ) (hF : ContDiffOn ℝ 2 F upperHalfPlaneSet)
    (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet) {τ : ℂ} (hτ : 0 < τ.im) :
    laplacian k (fun w => F w + G w) τ = laplacian k F τ + laplacian k G τ := by
  have h1 : ∀ {H : ℂ → ℂ}, ContDiffOn ℝ 2 H upperHalfPlaneSet → ∀ {z : ℂ}, 0 < z.im →
      DifferentiableAt ℝ H z := fun h z hz =>
    (contDiffAt_of_uhp h hz).differentiableAt two_ne_zero
  have h2 : dbar (fun w => F w + G w) =ᶠ[𝓝 τ] fun w => dbar F w + dbar G w :=
    Filter.Eventually.mono (isOpen_upperHalfPlaneSet.mem_nhds hτ)
      fun z hz => dbar_add (h1 hF hz) (h1 hG hz)
  have cF := contDiffAt_of_uhp hF hτ
  have cG := contDiffAt_of_uhp hG hτ
  rw [laplacian_eq_complex k (cF.add cG), laplacian_eq_complex k cF, laplacian_eq_complex k cG,
    dtau_congr h2, dtau_add (hasFDerivAt_dbar cF).differentiableAt
      (hasFDerivAt_dbar cG).differentiableAt, dbar_add (h1 hF hτ) (h1 hG hτ)]
  ring

/-- The sum of two harmonic Maass forms for the same weight, multiplier and group. -/
lemma isHarmonicMaass_add (hF : IsHarmonicMaass k ν Γ F) (hG : IsHarmonicMaass k ν Γ G) :
    IsHarmonicMaass k ν Γ fun τ => F τ + G τ := by
  refine ⟨hF.smooth.add hG.smooth, fun γ hγ τ hτ => ?_, fun τ hτ => ?_, fun A => ?_⟩
  · rw [hF.law γ hγ τ hτ, hG.law γ hγ τ hτ]; ring
  · have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.2 le_top
    rw [laplacian_add k (hF.smooth.of_le h2) (hG.smooth.of_le h2) hτ, hF.harmonic τ hτ,
      hG.harmonic τ hτ, add_zero]
  · obtain ⟨C, c, Y, h1⟩ := hF.growth A
    obtain ⟨C', c', Y', h2⟩ := hG.growth A
    refine ⟨|C| + |C'|, max c c', max (max Y Y') 0, fun τ hτ => ?_⟩
    have hy : 0 ≤ τ.im := (le_max_right _ _).trans hτ
    have hY := (le_max_left (max Y Y') 0).trans hτ
    have e1 : ∀ {D d : ℝ}, d ≤ max c c' →
        D * Real.exp (d * τ.im) ≤ |D| * Real.exp (max c c' * τ.im) := fun {D d} hd =>
      mul_le_mul (le_abs_self D) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hd hy))
        (Real.exp_pos _).le (abs_nonneg D)
    have h3 : atCusp k (fun τ => F τ + G τ) A τ = atCusp k F A τ + atCusp k G A τ := by
      simp only [atCusp]; ring
    rw [h3, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h1 τ ((le_max_left _ _).trans hY)).trans (e1 (le_max_left _ _)))
      ((h2 τ ((le_max_right _ _).trans hY)).trans (e1 (le_max_right _ _))))

/-- A modular form of weight `k` is a harmonic Maass form. -/
lemma isHarmonicMaass_of_isModular (h : IsModular k ν Γ F) : IsHarmonicMaass k ν Γ F := by
  have hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F upperHalfPlaneSet :=
    (h.holo.contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ
  refine ⟨hsm, h.law, fun τ hτ => ?_, fun A => ?_⟩
  · have h1 : ∀ z : ℂ, 0 < z.im → dbar F z = 0 := fun z hz =>
      dbar_of_differentiableAt (h.holo.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz))
    have h2 : dbar F =ᶠ[𝓝 τ] fun _ => 0 :=
      Filter.Eventually.mono (isOpen_upperHalfPlaneSet.mem_nhds hτ) h1
    rw [laplacian_eq_complex k ((contDiffAt_of_uhp hsm hτ).of_le (WithTop.coe_le_coe.2 le_top)),
      dtau_congr h2, h1 τ hτ]
    simp [dtau, dx, dy]
  · obtain ⟨C, Y, h1⟩ := h.bdd A
    exact ⟨C, 0, Y, fun τ hτ => by simpa using h1 τ hτ⟩

/-- **Corollary 5.6, the corrections form a coset.** If the completion `f + g*` is a harmonic Maass
form and `H` is a harmonic Maass form of the same weight, multiplier and group, then
`f + (g* + H)` is a harmonic Maass form. By `isHarmonicMaass_of_isModular` this includes every
`H ∈ M_k(Γ)`. So `g*` is unique at most up to such a summand. -/
theorem correction_add (hF : IsHarmonicMaass k ν Γ (completion k f g))
    (hH : IsHarmonicMaass k ν Γ G) :
    IsHarmonicMaass k ν Γ fun τ => f τ + (eichler k g τ + G τ) := by
  have h := isHarmonicMaass_add hF hH
  simpa only [completion, add_assoc] using h

/-- `|j(τ)| ≤ C e^{2π Im τ}` for large `Im τ`. -/
lemma jFun_growth : ∃ C Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
    ‖jFun τ‖ ≤ C * Real.exp (2 * Real.pi * τ.im) := by
  obtain ⟨C₁, Y₁, h1⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.1
    (ModularFormClass.bdd_at_infty ModularForm.E₄)
  obtain ⟨C₂, h2⟩ := ModularForm.exp_isBigO_discriminant.bound
  rw [UpperHalfPlane.atImInfty, eventually_comap] at h2
  obtain ⟨Y₂, h3⟩ := eventually_atTop.1 h2
  refine ⟨|C₁| ^ 3 * |C₂|, max (max Y₁ Y₂) 1, fun τ hτ => ?_⟩
  have hτ0 : 0 < τ.im := one_pos.trans_le ((le_max_right _ _).trans hτ)
  have hY := (le_max_left (max Y₁ Y₂) 1).trans hτ
  have h4 := h1 ⟨τ, hτ0⟩ ((le_max_left _ _).trans hY)
  have h5 := h3 τ.im ((le_max_right _ _).trans hY) ⟨τ, hτ0⟩ rfl
  have h6 : 0 < ‖ModularForm.discriminant ⟨τ, hτ0⟩‖ :=
    norm_pos_iff.2 (ModularForm.discriminant_ne_zero _)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h5
  have h5 : Real.exp (-(2 * Real.pi * τ.im)) ≤
      |C₂| * ‖ModularForm.discriminant ⟨τ, hτ0⟩‖ := by
    refine le_trans (le_of_eq ?_) (h5.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) h6.le))
    congr 1
    have : UpperHalfPlane.im ⟨τ, hτ0⟩ = τ.im := rfl
    rw [this]; ring
  have h7 : 1 ≤ |C₂| * ‖ModularForm.discriminant ⟨τ, hτ0⟩‖ * Real.exp (2 * Real.pi * τ.im) := by
    have := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (2 * Real.pi * τ.im)).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  rw [jFun, ext_apply _ hτ0, ext_apply _ hτ0, norm_div, norm_pow, div_le_iff₀ h6]
  have h8 : ‖ModularForm.E₄ ⟨τ, hτ0⟩‖ ^ 3 ≤ |C₁| ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) (h4.trans (le_abs_self _)) 3
  calc _ ≤ |C₁| ^ 3 * 1 := by rw [mul_one]; exact h8
    _ ≤ |C₁| ^ 3 * (|C₂| * ‖ModularForm.discriminant ⟨τ, hτ0⟩‖ *
        Real.exp (2 * Real.pi * τ.im)) := by gcongr
    _ = _ := by ring

/-- The complex conjugate of `j` is a harmonic Maass form of weight `0` for `SL(2,ℤ)` and for every
subgroup. -/
theorem conj_jFun_isHarmonicMaass (Γ : Subgroup SL(2, ℤ)) :
    IsHarmonicMaass 0 (fun _ => 1) Γ fun τ => conj (jFun τ) := by
  have hd : ∀ {τ : ℂ}, 0 < τ.im → DifferentiableAt ℂ jFun τ := fun hτ =>
    differentiableOn_jFun.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
  have hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun τ => conj (jFun τ)) upperHalfPlaneSet :=
    (conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
      ((differentiableOn_jFun.contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ)
  refine ⟨hsm, fun γ _ τ hτ => ?_, fun τ hτ => ?_, fun A => ?_⟩
  · simp [jFun_act γ hτ]
  · have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.2 le_top
    have h3 : dbar (fun τ => conj (jFun τ)) =ᶠ[𝓝 τ] fun w => conj (deriv jFun w) :=
      Filter.Eventually.mono (isOpen_upperHalfPlaneSet.mem_nhds hτ)
        fun z hz => by
          rw [dbar_conj ((hd hz).restrictScalars ℝ)]
          congr 1
          have := (hd hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ
          simp only [dtau, dx, dy, this.fderiv, ContinuousLinearMap.coe_restrictScalars',
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
          linear_combination (-(deriv jFun z) / 2) * I_mul_I
    have h4 : DifferentiableAt ℂ (deriv jFun) τ :=
      (differentiableOn_jFun.deriv isOpen_upperHalfPlaneSet).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hτ)
    have h5 : dtau (fun w => conj (deriv jFun w)) τ = 0 := by
      have h6 : DifferentiableAt ℝ (fun w => conj (deriv jFun w)) τ :=
        (conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp τ (h4.restrictScalars ℝ)
      have h7 := dbar_conj h6
      simp only [conj_conj] at h7
      rw [show (fun w => deriv jFun w) = deriv jFun from rfl, dbar_of_differentiableAt h4] at h7
      exact (map_eq_zero _).1 h7.symm
    rw [laplacian_eq_complex 0 ((contDiffAt_of_uhp hsm hτ).of_le h2), dtau_congr h3, h5]
    simp
  · obtain ⟨C, Y, h1⟩ := jFun_growth
    refine ⟨C, 2 * Real.pi, max Y 1, fun τ hτ => ?_⟩
    have hτ0 : 0 < τ.im := one_pos.trans_le ((le_max_right _ _).trans hτ)
    simpa [atCusp, jFun_act A hτ0] using h1 τ ((le_max_left _ _).trans hτ)

/-- The conjugate of `j` is not holomorphic. -/
theorem conj_jFun_not_holomorphic :
    ¬ DifferentiableOn ℂ (fun τ => conj (jFun τ)) upperHalfPlaneSet := by
  intro h
  have hd : ∀ {τ : ℂ}, 0 < τ.im → DifferentiableAt ℂ jFun τ := fun hτ =>
    differentiableOn_jFun.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
  have h1 : EqOn (deriv jFun) 0 upperHalfPlaneSet := fun τ hτ => by
    have h2 := dbar_of_differentiableAt
      (h.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ))
    rw [dbar_conj ((hd hτ).restrictScalars ℝ), map_eq_zero] at h2
    have := (hd hτ).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    simp only [dtau, dx, dy, this.fderiv, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] at h2
    rw [Pi.zero_apply]
    linear_combination h2 + (deriv jFun τ / 2) * I_mul_I
  have hconv : Convex ℝ upperHalfPlaneSet := convex_halfSpace_im_gt 0
  obtain ⟨a, h2⟩ := isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
    hconv.isPreconnected differentiableOn_jFun h1
  obtain ⟨c, Y, hc, h3⟩ := jFun_lower
  have h4 : Tendsto (fun y : ℝ => c * Real.exp (2 * Real.pi * y)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.two_pi_pos)).const_mul_atTop hc
  obtain ⟨y, h5, h6⟩ := ((h4.eventually_gt_atTop a.re).and (eventually_ge_atTop Y)).exists
  obtain ⟨h7, h8⟩ := h3 y h6
  rw [h2 _ (show (y * I : ℂ) ∈ upperHalfPlaneSet by simpa [UpperHalfPlane.upperHalfPlaneSet]
    using h7)] at h8
  exact absurd h8 (not_le.2 h5)

/-- **Corollary 5.6 does not hold for arbitrary corrections**, also up to a holomorphic summand.
Let `k = 0`, and let the completion `f + g*` be a harmonic Maass form. Then `f + (g* + conj(j))` is
one as well, for the same group, and `conj(j)` is not holomorphic. By
`ContextShadow.IsMock.isHarmonicMaass` the hypothesis holds for every mock modular form of weight
`0` with a cuspidal shadow and a growth condition at the cusps, for example for `f = g = 0`. -/
theorem correction_not_unique (hF : IsHarmonicMaass 0 (fun _ => 1) Γ (completion 0 f g)) :
    IsHarmonicMaass 0 (fun _ => 1) Γ (fun τ => f τ + (eichler 0 g τ + conj (jFun τ))) ∧
      ¬ DifferentiableOn ℂ (fun τ => conj (jFun τ)) upperHalfPlaneSet := by
  exact ⟨correction_add hF (conj_jFun_isHarmonicMaass Γ), conj_jFun_not_holomorphic⟩

end ClassicalFoundations
