/-
"Research Note: The Transformer as Harmonic Completion Solver", Section 1, equation (2), and
Section 2.2: a harmonic Maass form of weight `k` is the sum of a holomorphic function `f` and an
Eichler integral `g*`, and it determines both.

The operators `ξ_k` and `Δ_k`, the integral `g*`, and the formula `ξ_k(f + g*) = -g` are in the
library `ContextShadow`. This file has the converse. Let `Δ_k F = 0` and `g = -ξ_k F`. Then
`Δ_k = -ξ_{2-k} ξ_k` gives `∂g/∂τ̄ = 0`, so `g` is holomorphic. If the integral `g*` converges, then
`ξ_k(F - g*) = 0`, so `f = F - g*` is holomorphic. If `F` has the transformation law of weight `k`
with the multiplier `ν`, then `g` has the law of weight `2 - k` with the conjugate multiplier.
-/
import ContextShadow.HarmonicMaass

namespace HarmonicCompletion

open Complex Set Filter Topology ComplexConjugate MatrixGroups ContextShadow
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {F f g : ℂ → ℂ}

/-! ### The Cauchy-Riemann equation -/

/-- A real differentiable function with `∂F/∂τ̄ = 0` is complex differentiable. -/
lemma differentiableAt_of_dbar {τ : ℂ} (h : DifferentiableAt ℝ F τ) (h0 : dbar F τ = 0) :
    DifferentiableAt ℂ F τ := by
  have h1 := hasFDerivAt_wirtinger h
  rw [h0, zero_smul, zero_add] at h1
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := dtau F τ • ContinuousLinearMap.id ℂ ℂ) h1
    ?_).differentiableAt
  ext; simp

lemma xi_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) : xi k F τ = 0 ↔ dbar F τ = 0 := by
  have h1 : ((τ.im ^ k : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ k).ne'
  rw [xi, mul_eq_zero, mul_eq_zero]
  simp [h1]

lemma contDiffAt_xi {τ : ℂ} (hτ : 0 < τ.im)
    (h : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F upperHalfPlaneSet) :
    DifferentiableAt ℝ (xi k F) τ := by
  have h1 : ContDiffAt ℝ 2 F τ := (h.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)).of_le
    (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  have h2 : DifferentiableAt ℝ (dbar F) τ := (hasFDerivAt_dbar h1).differentiableAt
  have h3 := (hasFDerivAt_im_rpow k hτ).differentiableAt
  exact (h3.const_mul (2 * I)).mul (conjCLE.differentiableAt.comp τ h2)

/-- **The shadow is holomorphic.** If `F` is smooth and `Δ_k F = 0` on the upper half-plane, then
`g = -ξ_k F` is holomorphic there. -/
theorem shadow_holomorphic (h : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F upperHalfPlaneSet)
    (hh : ∀ τ : ℂ, 0 < τ.im → laplacian k F τ = 0) :
    DifferentiableOn ℂ (fun τ => -xi k F τ) upperHalfPlaneSet := by
  intro τ hτ
  have hτ : 0 < τ.im := hτ
  have h1 : ContDiffAt ℝ 2 F τ := (h.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)).of_le
    (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  have h2 := laplacian_eq_xi_xi k hτ h1
  rw [hh τ hτ, eq_comm, neg_eq_zero, xi_eq_zero_iff hτ] at h2
  exact (differentiableAt_of_dbar (contDiffAt_xi hτ h) h2).neg.differentiableWithinAt

/-! ### The transformation law of the shadow -/

/-- `∂(F ∘ γ)/∂τ̄ = (∂F/∂τ̄)(γτ) conj((cτ+d)^{-2})`. -/
lemma dbar_comp_act (γ : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im)
    (hF : DifferentiableAt ℝ F (act γ τ)) :
    dbar (fun w => F (act γ w)) τ = dbar F (act γ τ) * conj ((den γ τ ^ 2)⁻¹) := by
  refine (wirtinger (b := dtau F (act γ τ) * (den γ τ ^ 2)⁻¹) ?_).1
  have h1 := (hasDerivAt_act γ hτ).hasFDerivAt.restrictScalars ℝ
  refine ((hasFDerivAt_wirtinger hF).comp τ h1).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp
  ring

/-- `|z^k|² = |z|^{2k}`, which holds for every branch of the power. -/
lemma conj_cpow_mul (k : ℝ) (z : ℂ) :
    conj (z ^ (k : ℂ)) * z ^ (k : ℂ) = ((normSq z ^ k : ℝ) : ℂ) := by
  rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, normSq_eq_norm_sq, norm_cpow_real,
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z),
    ← Real.rpow_mul (norm_nonneg z), mul_comm]

/-- **The operator `ξ_k` maps weight `k` to weight `2 - k`.** If `F(γτ) = ν (cτ+d)^k F(τ)` on the
upper half-plane and `F` is real differentiable there, then
`(ξ_k F)(γτ) = conj(ν) (cτ+d)^{2-k} (ξ_k F)(τ)`. -/
theorem xi_act (γ : SL(2, ℤ)) {c : ℂ} (hF : DifferentiableOn ℝ F upperHalfPlaneSet)
    (h : ∀ τ : ℂ, 0 < τ.im → F (act γ τ) = c * den γ τ ^ (k : ℂ) * F τ) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k F (act γ τ) = conj c * den γ τ ^ ((2 - k : ℝ) : ℂ) * xi k F τ := by
  have hd := den_ne_zero γ hτ.ne'
  have hF1 : DifferentiableAt ℝ F τ :=
    hF.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
  have hF2 : DifferentiableAt ℝ F (act γ τ) :=
    hF.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds (act_im_pos γ hτ))
  -- the holomorphic factor
  have h1 : DifferentiableAt ℂ (fun w => c * den γ w ^ (k : ℂ)) τ := by
    refine DifferentiableAt.const_mul ?_ _
    have h2 : (fun w => den γ w ^ (k : ℂ)) =ᶠ[𝓝 τ] fun w => exp (log (den γ w) * k) := by
      filter_upwards [eventually_im_pos hτ] with w hw
      exact cpow_def_of_ne_zero (den_ne_zero γ hw.ne') _
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h2
    exact (((differentiableOn_log_den γ).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hτ)).mul_const _).cexp
  have h3 : dbar (fun w => F (act γ w)) τ = c * den γ τ ^ (k : ℂ) * dbar F τ := by
    have h4 : (fun w => F (act γ w)) =ᶠ[𝓝 τ] fun w => c * den γ w ^ (k : ℂ) * F w :=
      (eventually_im_pos hτ).mono h
    rw [dbar_congr h4, dbar_mul (h1.restrictScalars ℝ) hF1, dbar_of_differentiableAt h1, zero_mul,
      zero_add]
  rw [dbar_comp_act γ hτ hF2] at h3
  have hc : conj (den γ τ) ≠ 0 := by simpa using hd
  have h5 : dbar F (act γ τ) = c * den γ τ ^ (k : ℂ) * dbar F τ * conj (den γ τ) ^ 2 := by
    rw [← h3]; simp; field_simp
  have hn : 0 < normSq (den γ τ) := normSq_pos.2 hd
  have h6 : (((act γ τ).im ^ k : ℝ) : ℂ) * conj (den γ τ ^ (k : ℂ)) * den γ τ ^ (k : ℂ) =
      ((τ.im ^ k : ℝ) : ℂ) := by
    rw [mul_assoc, conj_cpow_mul k _, ← ofReal_mul, act_im, ← Real.mul_rpow (by positivity) hn.le,
      div_mul_cancel₀ _ hn.ne']
  have h7 : den γ τ ^ ((2 - k : ℝ) : ℂ) * den γ τ ^ (k : ℂ) = den γ τ ^ 2 := by
    rw [← cpow_add _ _ hd]; push_cast; simp
  have h8 : den γ τ ^ (k : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hd]
  rw [xi, xi, h5]
  simp only [map_mul, map_pow, conj_conj]
  rw [← mul_left_inj' h8]
  linear_combination 2 * I * conj c * conj (dbar F τ) * den γ τ ^ 2 * h6 -
    2 * I * conj c * conj (dbar F τ) * ((τ.im ^ k : ℝ) : ℂ) * h7

/-! ### The decomposition -/

/-- The integral `g*` depends on the values of `g` in the upper half-plane only. -/
lemma eichler_congr {g' : ℂ → ℂ} (h : ∀ τ : ℂ, 0 < τ.im → g τ = g' τ) {τ : ℂ} (hτ : 0 < τ.im) :
    eichler k g τ = eichler k g' τ := by
  rw [eichler, eichler, rayInt, rayInt]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : 0 < s := hs
  simp only [form]
  rw [h _ (by simp; linarith)]

/-- **Equation (2), the decomposition.** Let `F` be a harmonic Maass form of weight `k` with the
multiplier `ν` on `Γ`, and put `g = -ξ_k F`. Then `g` is holomorphic and transforms with weight
`2 - k` and the conjugate multiplier. If `|g(τ)| ≤ C (Im τ)^{-r}` for `Im τ ≥ 1` with an `r` such
that `k + r > 1`, which is the condition under which the integral `g*` converges, then
`F = f + g*` on the upper half-plane with a holomorphic `f`. -/
theorem harmonicMaass_decomposes (hF : IsHarmonicMaass k ν Γ F) :
    DifferentiableOn ℂ (fun τ => -xi k F τ) upperHalfPlaneSet ∧
    (∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
      -xi k F (act γ τ) = conj (ν γ) * den γ τ ^ ((2 - k : ℝ) : ℂ) * -xi k F τ) ∧
    ((∃ C r : ℝ, 1 < k + r ∧ ∀ τ : ℂ, 1 ≤ τ.im → ‖xi k F τ‖ ≤ C * τ.im ^ (-r)) →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
        ∀ τ : ℂ, 0 < τ.im → F τ = completion k f (fun τ => -xi k F τ) τ) := by
  have hg := shadow_holomorphic hF.smooth hF.harmonic
  have hd : DifferentiableOn ℝ F upperHalfPlaneSet := hF.smooth.differentiableOn (by simp)
  refine ⟨hg, fun γ hγ τ hτ => ?_, fun ⟨C, r, hr, hC⟩ => ?_⟩
  · rw [xi_act γ hd (hF.law γ hγ) hτ]; ring
  have hs : ShadowDecay k (fun τ => -xi k F τ) := ⟨hg, C, r, hr, fun τ hτ => by
    rw [norm_neg]; exact hC τ hτ⟩
  refine ⟨fun τ => F τ - eichler k (fun τ => -xi k F τ) τ, fun τ hτ => ?_, fun τ _ => by
    rw [completion]; ring⟩
  have hτ : 0 < τ.im := hτ
  have h1 : DifferentiableAt ℝ F τ := hd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
  have h2 := (hasFDerivAt_eichler hs hτ).differentiableAt
  refine (differentiableAt_of_dbar (h1.sub h2) ?_).differentiableWithinAt
  have h3 : dbar (fun w => F w - eichler k (fun τ => -xi k F τ) w) τ =
      dbar F τ + -1 * dbar (eichler k fun τ => -xi k F τ) τ := by
    rw [← dbar_const_mul (-1) h2, ← dbar_add h1 (h2.const_mul _)]
    congr 1; funext w; ring
  have h4 : dbar F τ = dbar (eichler k fun τ => -xi k F τ) τ := by
    have h5 := xi_eichler hs hτ
    rw [neg_neg, xi, xi] at h5
    have h6 : ((τ.im ^ k : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ k).ne'
    exact (star_injective (mul_left_cancel₀ (by simp [h6]) h5)).symm
  change dbar (fun w => F w - eichler k (fun τ => -xi k F τ) w) τ = 0
  rw [h3, h4]; ring

/-- **Equation (2) for a shadow in `M_{2-k}`.** Let `F` be a harmonic Maass form of weight `k` for a
subgroup `Γ` of finite index and a multiplier `ν` of modulus one, and let `g = -ξ_k F` be bounded at
every cusp. Let `k > 1`, or let `g` tend to zero at every cusp. Then `g` is a modular form of weight
`2 - k`, and `F = f + g*` with a mock modular form `f` of weight `k` that has the shadow `g`. -/
theorem harmonicMaass_isMock [Γ.FiniteIndex] (hF : IsHarmonicMaass k ν Γ F)
    (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1)
    (hb : ∀ A : SL(2, ℤ), ∃ C Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
      ‖atCusp (2 - k) (fun τ => -xi k F τ) A τ‖ ≤ C)
    (hc : 1 < k ∨ ∀ A : SL(2, ℤ), ∀ ε > 0, ∃ Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
      ‖atCusp (2 - k) (fun τ => -xi k F τ) A τ‖ ≤ ε) :
    IsModular (2 - k) (fun γ => conj (ν γ)) Γ (fun τ => -xi k F τ) ∧
      ∃ f : ℂ → ℂ, IsMock k ν Γ f (fun τ => -xi k F τ) ∧
        ∀ τ : ℂ, 0 < τ.im → F τ = completion k f (fun τ => -xi k F τ) τ := by
  obtain ⟨h1, h2, h3⟩ := harmonicMaass_decomposes hF
  have hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ (fun τ => -xi k F τ) :=
    ⟨h1, fun γ hγ => by simpa using hν γ hγ, h2, hb⟩
  have hs : ShadowDecay k (fun τ => -xi k F τ) :=
    hg.shadowDecay (hc.symm.imp_left fun h => ⟨hg, h⟩)
  obtain ⟨C, r, hr, hC⟩ := hs.decay
  obtain ⟨f, hf, h4⟩ := h3 ⟨C, r, hr, fun τ hτ => by simpa using hC τ hτ⟩
  exact ⟨hg, f, ⟨hf, hg, fun γ hγ τ hτ => by
    rw [← h4 _ (act_im_pos γ hτ), ← h4 τ hτ, hF.law γ hγ τ hτ]⟩, h4⟩

/-- **Equation (2), the text after it.** The sum `F̂ = f + g*` determines both parts:
`g = -ξ_k F̂`, and then `f = F̂ - g*`, where `g*` is computed from `-ξ_k F̂`. -/
theorem parts_of_completion (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hg : ShadowDecay k g)
    {τ : ℂ} (hτ : 0 < τ.im) :
    g τ = -xi k (completion k f g) τ ∧
      f τ = completion k f g τ - eichler k (fun w => -xi k (completion k f g) w) τ := by
  have h1 : ∀ τ : ℂ, 0 < τ.im → -xi k (completion k f g) τ = g τ := fun τ hτ => by
    rw [(xi_completion hf hg hτ).2, neg_neg]
  exact ⟨(h1 τ hτ).symm, by rw [eichler_congr h1 hτ, completion]; ring⟩

/-- **Equation (2), uniqueness.** If `f + g* = f' + g'*` on the upper half-plane, with holomorphic
`f`, `f'` and shadows `g`, `g'` for which the integrals converge, then `g = g'` and `f = f'`. -/
theorem completion_unique {f' g' : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hf' : DifferentiableOn ℂ f' upperHalfPlaneSet) (hg : ShadowDecay k g)
    (hg' : ShadowDecay k g')
    (h : ∀ τ : ℂ, 0 < τ.im → completion k f g τ = completion k f' g' τ) :
    (∀ τ : ℂ, 0 < τ.im → g τ = g' τ) ∧ ∀ τ : ℂ, 0 < τ.im → f τ = f' τ := by
  have h1 : ∀ τ : ℂ, 0 < τ.im → g τ = g' τ := fun τ hτ => by
    rw [(parts_of_completion hf hg hτ).1, (parts_of_completion hf' hg' hτ).1,
      xi_congr k ((eventually_im_pos hτ).mono h)]
  refine ⟨h1, fun τ hτ => ?_⟩
  have h2 := h τ hτ
  rw [completion, completion, eichler_congr h1 hτ] at h2
  exact add_right_cancel h2

end HarmonicCompletion
