/-
"Every Context Casts a Shadow", Section 2.3, the text after equation (7): for `k = 3/2` the period
function `Φ_m` is not a polynomial.

This is proved for every weight `k > 0` and every shadow that is not zero. On the vertical line over
`-d/c` the cocycle `P_γ` is a constant times the generalized Stieltjes transform
`w ↦ ∫_0^∞ φ(t) (t+w)^{-k} dt` of the values `φ` of the shadow on a ray. It tends to zero as
`w → ∞`, so a polynomial with these values is zero. The transform is the Laplace transform of
`s^{k-1}/Γ(k)` times the Laplace transform of `φ`, and the Laplace transform is injective. So the
shadow vanishes on a ray, and it is zero.
-/
import ContextShadow.Mock
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Moments.ComplexMGF

namespace ContextShadow

open MeasureTheory Set Complex ComplexConjugate ProbabilityTheory Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups Polynomial

/-! ### The Laplace transform and the Stieltjes transform -/

/-- The Laplace transform on the half-line is injective, for continuous functions `φ`. The positive
and the negative part of `φ(t) e^{-t} dt` are finite measures with the same moment generating
function near zero, hence with the same characteristic function. -/
lemma laplace_injective {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ioi 0))
    (hi : ∀ w : ℝ, 0 < w → IntegrableOn (fun t => φ t * Real.exp (-w * t)) (Ioi 0))
    (h0 : ∀ w : ℝ, 0 < w → ∫ t in Ioi 0, φ t * Real.exp (-w * t) = 0) {t : ℝ} (ht : 0 < t) :
    φ t = 0 := by
  -- the positive part and the negative part of `φ e^{-t}` as measures
  set d : ℝ → ℝ → ℝ := fun c t => max (c * φ t) 0 * Real.exp (-t) with hd
  set M : ℝ → Measure ℝ := fun c => (volume.restrict (Ioi 0)).withDensity fun t =>
    ENNReal.ofReal (d c t) with hM
  have hd0 : ∀ c t, 0 ≤ d c t := fun c t => mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hdc : ∀ c, ContinuousOn (d c) (Ioi 0) := fun c =>
    ((continuous_id.max continuous_const).comp_continuousOn (hc.const_mul c)).mul (by fun_prop)
  have hdm : ∀ c, AEMeasurable (d c) (volume.restrict (Ioi 0)) := fun c =>
    ((hdc c).aestronglyMeasurable measurableSet_Ioi).aemeasurable
  have hdi : ∀ c, |c| ≤ 1 → ∀ s : ℝ, s < 1 →
      IntegrableOn (fun t => d c t * Real.exp (s * t)) (Ioi 0) := fun c hc1 s hs => by
    refine (hi (1 - s) (by linarith)).norm.mono'
      (((hdc c).mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi)
      (Eventually.of_forall fun t => ?_)
    have e1 : Real.exp (-(1 - s) * t) = Real.exp (-t) * Real.exp (s * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, Real.norm_of_nonneg (mul_nonneg (hd0 c t) (Real.exp_pos _).le), norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp (-t) * Real.exp (s * t)), Real.norm_eq_abs]
    simp only [hd]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right (max_le ?_ (abs_nonneg _)) (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hc1
  have hint : ∀ c (f : ℝ → ℂ), ∫ t, f t ∂M c = ∫ t in Ioi 0, (d c t : ℂ) * f t := fun c f => by
    rw [hM]
    simp only
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hdm c).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (hd0 c t), real_smul]
  have hset : ∀ c, |c| ≤ 1 → ∀ s : ℝ, s < 1 → s ∈ integrableExpSet id (M c) := fun c hc1 s hs => by
    have := hdi c hc1 s hs
    change Integrable _ _
    rw [hM]
    simp only
    rw [integrable_withDensity_iff_integrable_smul₀' (hdm c).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp [ENNReal.toReal_ofReal (hd0 c t)]
  have hfin : ∀ c, |c| ≤ 1 → IsFiniteMeasure (M c) := fun c hc1 => by
    have := hset c hc1 0 (by norm_num)
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (M c) := by simpa [integrableExpSet] using this
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h1
  have hint2 : ∀ c, |c| ≤ 1 → interior (integrableExpSet id (M c)) ⊇ Iio 1 := fun c hc1 =>
    interior_maximal (fun s hs => hset c hc1 s hs) isOpen_Iio
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have h1' : |(-1 : ℝ)| ≤ 1 := by simp
  have := hfin 1 h1
  have := hfin (-1) h1'
  have hS : IsPreconnected {z : ℂ | z.re < 1} := (convex_halfSpace_re_lt 1).isPreconnected
  have heq : EqOn (complexMGF id (M 1)) (complexMGF id (M (-1))) {z : ℂ | z.re < 1} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_complexMGF.mono fun z hz => hint2 1 h1 hz)
      (analyticOnNhd_complexMGF.mono fun z hz => hint2 (-1) h1' hz) hS (z₀ := ((0 : ℝ) : ℂ))
      (by simp) ?_
    have key : ∀ s : ℝ, s < 1 → complexMGF id (M 1) s = complexMGF id (M (-1)) s := by
      intro s hs
      simp only [complexMGF, id]
      rw [hint, hint, ← sub_eq_zero]
      have e : ∀ c, (fun t : ℝ => (d c t : ℂ) * cexp (s * t)) =
          fun t => ((d c t * Real.exp (s * t) : ℝ) : ℂ) := fun c => by funext t; push_cast; rfl
      rw [e, e, integral_complex_ofReal, integral_complex_ofReal, ← ofReal_sub,
        ← integral_sub (hdi 1 h1 s hs) (hdi (-1) h1' s hs), ofReal_eq_zero]
      refine Eq.trans ?_ (h0 (1 - s) (by linarith))
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hd]
      have e1 : Real.exp (-(1 - s) * t) = Real.exp (-t) * Real.exp (s * t) := by
        rw [← Real.exp_add]; ring_nf
      have e2 : max (1 * φ t) 0 - max (-1 * φ t) 0 = φ t := by
        rcases le_total 0 (φ t) with h | h
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [e1]
      linear_combination Real.exp (-t) * Real.exp (s * t) * e2
    have h2 : ∃ᶠ x : ℝ in 𝓝[≠] 0, complexMGF id (M 1) x = complexMGF id (M (-1)) x := by
      refine Eventually.frequently ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with x hx using key x hx
    have h3 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0)
        (𝓝[≠] ((0 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
    exact h3.frequently h2
  have hmeas : M 1 = M (-1) := by
    refine Measure.ext_of_charFun (funext fun ξ => ?_)
    have := heq (show ((ξ : ℂ) * I) ∈ {z : ℂ | z.re < 1} by simp)
    rw [charFun_apply_real, charFun_apply_real]
    simpa [complexMGF, mul_right_comm] using this
  have hae : (fun t => ENNReal.ofReal (d 1 t)) =ᵐ[volume.restrict (Ioi 0)]
      fun t => ENNReal.ofReal (d (-1) t) :=
    (withDensity_eq_iff (hdm 1).ennreal_ofReal (hdm (-1)).ennreal_ofReal (by
      have := (hfin 1 h1).measure_univ_lt_top
      rw [hM] at this
      simpa using this.ne)).1 hmeas
  have hφ : φ =ᵐ[volume.restrict (Ioi 0)] fun _ => 0 := by
    filter_upwards [hae] with t ht
    have h2 := (ENNReal.ofReal_eq_ofReal_iff (hd0 1 t) (hd0 (-1) t)).1 ht
    have h3 := mul_right_cancel₀ (Real.exp_pos (-t)).ne' h2
    rcases le_total 0 (φ t) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)] at h3; linarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at h3; linarith
  exact Measure.eqOn_open_of_ae_eq hφ isOpen_Ioi hc continuousOn_const ht

/-- `x^k ≤ C e^{sx}` for `x > 0`. -/
lemma rpow_le_exp {k s : ℝ} (hk : 0 < k) (hs : 0 < s) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
    x ^ k ≤ C * Real.exp (s * x) := by
  refine ⟨Real.exp (-k * Real.log (s / k)), Real.exp_pos _, fun x hx => ?_⟩
  have h1 := Real.log_le_sub_one_of_pos (show 0 < x * (s / k) by positivity)
  rw [Real.log_mul hx.ne' (by positivity)] at h1
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add, Real.exp_le_exp]
  have h2 : k * (x * (s / k)) = s * x := by field_simp
  nlinarith

/-- The generalized Stieltjes transform `w ↦ ∫_0^∞ φ(t) (t+w)^{-k} dt` is injective for `k > 0`. It
is the Laplace transform of `s^{k-1}/Γ(k)` times the Laplace transform of `φ`. -/
theorem stieltjes_injective {k : ℝ} (hk : 0 < k) {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ioi 0))
    (hi : ∀ w : ℝ, 0 < w → IntegrableOn (fun t => φ t * (t + w) ^ (-k)) (Ioi 0))
    (h0 : ∀ w : ℝ, 0 < w → ∫ t in Ioi 0, φ t * (t + w) ^ (-k) = 0) {t : ℝ} (ht : 0 < t) :
    φ t = 0 := by
  have hexp : ∀ s : ℝ, 0 < s → IntegrableOn (fun t => φ t * Real.exp (-s * t)) (Ioi 0) := by
    intro s hs
    obtain ⟨C, hC, h1⟩ := rpow_le_exp hk hs
    refine ((hi 1 one_pos).norm.const_mul (C * Real.exp s)).mono'
      ((hc.mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    have ht : 0 < t := ht
    have h2 := h1 (t + 1) (by linarith)
    have h3 : Real.exp (-s * t) ≤ C * Real.exp s * (t + 1) ^ (-k) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc Real.exp (-s * t) * (t + 1) ^ k ≤ Real.exp (-s * t) * (C * Real.exp (s * (t + 1))) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = C * (Real.exp (-s * t) * Real.exp (s * (t + 1))) := by ring
        _ = C * Real.exp s := by rw [← Real.exp_add]; ring_nf
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity : 0 ≤ (t + 1) ^ (-k))]
    calc ‖φ t‖ * Real.exp (-s * t) ≤ ‖φ t‖ * (C * Real.exp s * (t + 1) ^ (-k)) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = _ := by ring
  set L : ℝ → ℝ := fun s => ∫ t in Ioi 0, φ t * Real.exp (-s * t) with hL
  have hLc : ContinuousOn L (Ioi 0) := by
    intro s hs
    have hs : 0 < s := hs
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_of_dominated (bound := fun t => ‖φ t * Real.exp (-(s / 2) * t)‖)
      (Eventually.of_forall fun x =>
        (hc.mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi) ?_
      (hexp (s / 2) (by linarith)).norm (Eventually.of_forall fun t => by fun_prop)
    filter_upwards [Ioi_mem_nhds (show s / 2 < s by linarith)] with x hx
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    have hx : s / 2 < x := hx
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    nlinarith
  -- Fubini's theorem for `φ(t) s^{k-1} e^{-(t+w)s}`
  have hG : ∀ r : ℝ, 0 < r → IntegrableOn (fun s : ℝ => s ^ (k - 1) * Real.exp (-(r * s))) (Ioi 0) ∧
      ∫ s in Ioi 0, s ^ (k - 1) * Real.exp (-(r * s)) = r ^ (-k) * Real.Gamma k := by
    intro r hr
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr
    refine ⟨?_, by rw [h1, one_div, Real.inv_rpow hr.le, Real.rpow_neg hr.le]⟩
    by_contra h2
    rw [integral_undef h2] at h1
    have := mul_pos (Real.rpow_pos_of_pos (one_div_pos.2 hr) k) (Real.Gamma_pos_of_pos hk)
    linarith
  have key : ∀ w : ℝ, 0 < w →
      IntegrableOn (fun s => s ^ (k - 1) * L s * Real.exp (-w * s)) (Ioi 0) ∧
        ∫ s in Ioi 0, s ^ (k - 1) * L s * Real.exp (-w * s) = 0 := by
    intro w hw
    set F : ℝ × ℝ → ℝ := fun p => φ p.1 * (p.2 ^ (k - 1) * Real.exp (-((p.1 + w) * p.2))) with hF
    have hFm : AEStronglyMeasurable F
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      refine (hc.comp continuousOn_fst fun p hp => hp.1).mul (ContinuousOn.mul ?_ (by fun_prop))
      exact continuousOn_snd.rpow_const fun p hp => Or.inl (ne_of_gt hp.2)
    have hFi : Integrable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      refine (integrable_prod_iff hFm).2 ⟨?_, ?_⟩
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
        have ht : 0 < t := ht
        exact (hG (t + w) (by linarith)).1.const_mul (φ t)
      · refine ((hi w hw).norm.mul_const (Real.Gamma k)).congr
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
        have ht : 0 < t := ht
        have h1 : ∫ s in Ioi 0, ‖F (t, s)‖ =
            ∫ s in Ioi 0, ‖φ t‖ * (s ^ (k - 1) * Real.exp (-((t + w) * s))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          have hs : 0 < s := hs
          simp only [hF]
          rw [norm_mul, Real.norm_of_nonneg (by positivity :
            0 ≤ s ^ (k - 1) * Real.exp (-((t + w) * s)))]
        simp only
        rw [h1, integral_const_mul, (hG (t + w) (by linarith)).2, norm_mul,
          Real.norm_of_nonneg (by positivity : 0 ≤ (t + w) ^ (-k))]
        ring
    have h2 : (fun s => ∫ t in Ioi 0, F (t, s)) =ᵐ[volume.restrict (Ioi 0)]
        fun s => s ^ (k - 1) * L s * Real.exp (-w * s) := by
      refine Eventually.of_forall fun s => ?_
      simp only [hF, hL]
      rw [mul_assoc, mul_comm (∫ _ in _, _), ← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      have : Real.exp (-((t + w) * s)) = Real.exp (-w * s) * Real.exp (-s * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; ring
    refine ⟨hFi.integral_prod_right.congr h2, ?_⟩
    rw [← integral_congr_ae h2, ← integral_integral_swap (f := fun t s => F (t, s)) hFi]
    have h3 : ∫ t in Ioi 0, ∫ s in Ioi 0, F (t, s) =
        ∫ t in Ioi 0, φ t * (t + w) ^ (-k) * Real.Gamma k := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht : 0 < t := ht
      simp only [hF]
      rw [integral_const_mul, (hG (t + w) (by linarith)).2]; ring
    rw [h3, integral_mul_const, h0 w hw, zero_mul]
  have hL0 : ∀ s : ℝ, 0 < s → L s = 0 := fun s hs => by
    have h1 := laplace_injective (φ := fun s => s ^ (k - 1) * L s)
      ((continuousOn_id.rpow_const fun s hs => Or.inl (ne_of_gt hs)).mul hLc)
      (fun w hw => (key w hw).1) (fun w hw => (key w hw).2) hs
    exact (mul_eq_zero.1 h1).resolve_left (Real.rpow_pos_of_pos hs _).ne'
  exact laplace_injective hc hexp hL0 ht

/-! ### The period function -/

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {g : ℂ → ℂ}

/-- On the vertical line over `-d/c` the cocycle is a Stieltjes transform. -/
lemma cocycle_on_line {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) {w : ℝ} (hw : 0 < w) :
    cocycle k g γ (-((γ 1 1 / γ 1 0 : ℝ) : ℂ) + w * I) = ck k * I ^ (1 - (k : ℂ)) *
      ∫ t in Ioi (0 : ℝ), conj (g (-((γ 1 1 / γ 1 0 : ℝ) : ℂ) + t * I)) *
        (((t + w) ^ (-k) : ℝ) : ℂ) := by
  rw [cocycle, ite_eq_right hc, rayInt, mul_assoc, ← integral_const_mul (I ^ (1 - (k : ℂ)))]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  have h1 : ((γ 1 1 / γ 1 0 : ℝ) : ℂ) + t * I + (-((γ 1 1 / γ 1 0 : ℝ) : ℂ) + w * I) =
      ((t + w : ℝ) : ℂ) * I := by push_cast; ring
  have h2 : I ^ (1 - (k : ℂ)) = I * I ^ (-(k : ℂ)) := by
    rw [sub_eq_add_neg, cpow_add _ _ I_ne_zero, cpow_one]
  have h3 : -conj (((γ 1 1 / γ 1 0 : ℝ) : ℂ) + t * I) = -((γ 1 1 / γ 1 0 : ℝ) : ℂ) + t * I := by
    simp only [map_add, map_mul, conj_ofReal, conj_I]; ring
  rw [form, h1, h3, ofReal_mul_cpow (by linarith) I_ne_zero, h2, ofReal_cpow (by linarith)]
  push_cast; ring

/-- **Section 2.3.** Let `k > 0` and let the shadow `g` be a cusp form, or `k > 1`. If the value
`P_γ` of the Eichler cocycle, `c ≠ 0`, is a polynomial in `τ`, then `g = 0`. -/
theorem shadow_eq_zero_of_cocycle_polynomial [Γ.FiniteIndex] (hk : 0 < k)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hcusp : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (hc : γ 1 0 ≠ 0) {P : ℂ[X]} (hP : ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = P.eval τ) {τ : ℂ}
    (hτ : 0 < τ.im) : g τ = 0 := by
  obtain ⟨h1, h2⟩ := h.shadowLaw hγ
  have h3 := h.shadowDecay hcusp
  set x : ℂ := -((γ 1 1 / γ 1 0 : ℝ) : ℂ) with hx
  have him : ∀ t : ℝ, (x + t * I).im = t := fun t => by simp [hx]
  set G : ℝ → ℂ := fun t => conj (g (x + t * I)) with hG
  set D : ℂ := ck k * I ^ (1 - (k : ℂ)) with hD
  have hD0 : D ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · rw [ck]; simp [cpow_eq_zero_iff]
    · simp [cpow_eq_zero_iff]
  have hGc : ContinuousOn G (Ioi 0) := by
    refine continuous_conj.comp_continuousOn (h.holo.continuousOn.comp (by fun_prop) fun t ht => ?_)
    rw [mem_uhp, him]; exact ht
  have hGi : ∀ w : ℝ, 0 < w →
      IntegrableOn (fun t => G t * (((t + w) ^ (-k) : ℝ) : ℂ)) (Ioi 0) := by
    intro w hw
    have h4 := (integrableOn_form_cusp h3 h3 h1 h2 hc (τ := x + w * I) (by rw [him]; exact hw)).norm
    refine h4.mono' (ContinuousOn.aestronglyMeasurable (hGc.mul ?_) measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    · refine continuous_ofReal.comp_continuousOn (ContinuousOn.rpow_const (by fun_prop) ?_)
      exact fun t ht => Or.inl (add_pos (mem_Ioi.1 ht) hw).ne'
    · have ht : 0 < t := ht
      have h5 : ((γ 1 1 / γ 1 0 : ℝ) : ℂ) + t * I + (x + w * I) = ((t + w : ℝ) : ℂ) * I := by
        rw [hx]; push_cast; ring
      have h6 : -conj (((γ 1 1 / γ 1 0 : ℝ) : ℂ) + t * I) = x + t * I := by
        rw [hx]; simp only [map_add, map_mul, conj_ofReal, conj_I]; ring
      rw [form, h5, h6, norm_mul, norm_mul, norm_mul_I_cpow (by linarith), norm_real,
        Real.norm_of_nonneg (by positivity)]
  have hval : ∀ w : ℝ, 0 < w → P.eval (x + w * I) =
      D * ∫ t in Ioi (0 : ℝ), G t * (((t + w) ^ (-k) : ℝ) : ℂ) := fun w hw => by
    rw [← hP _ (by rw [him]; exact hw), hx, cocycle_on_line hc hw]
  -- the transform tends to zero
  have hlim : Tendsto (fun w : ℝ => P.eval (x + w * I)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun w : ℝ => ∫ t in Ioi (0 : ℝ), G t * (((t + w) ^ (-k) : ℝ) : ℂ)) atTop
        (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t => ‖G t * (((t + 1) ^ (-k) : ℝ) : ℂ)‖) ?_ ?_ (hGi 1 one_pos).norm ?_
      · filter_upwards [eventually_gt_atTop 0] with w hw using (hGi w hw).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop 1] with w hw
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
        have ht : 0 < t := ht
        rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
          (by linarith)) (norm_nonneg _)
      · refine Eventually.of_forall fun t => ?_
        have h5 := (tendsto_rpow_neg_atTop hk).comp
          (tendsto_atTop_add_const_left atTop t tendsto_id)
        have h6 := ((continuous_ofReal.tendsto 0).comp h5).const_mul (G t)
        simpa [Function.comp_def] using h6
    rw [integral_zero] at h4
    have h5 := h4.const_mul D
    rw [mul_zero] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with w hw using (hval w hw).symm
  have hP0 : P = 0 := by
    have hz : Tendsto (fun w : ℝ => ‖x + w * I‖) atTop atTop := by
      refine tendsto_atTop_mono (fun w => ?_) tendsto_abs_atTop_atTop
      have := abs_im_le_norm (x + w * I)
      rwa [him] at this
    rcases lt_or_ge 0 P.degree with hd | hd
    · have h4 := P.tendsto_norm_atTop hd hz
      exact absurd (hlim.norm) (not_tendsto_nhds_of_tendsto_atTop h4 _)
    · rw [Polynomial.eq_C_of_degree_le_zero hd] at hlim ⊢
      simp only [Polynomial.eval_C] at hlim
      rw [tendsto_nhds_unique tendsto_const_nhds hlim, map_zero]
  have hzero : ∀ w : ℝ, 0 < w →
      ∫ t in Ioi (0 : ℝ), G t * (((t + w) ^ (-k) : ℝ) : ℂ) = 0 := fun w hw => by
    have h4 := hval w hw
    rw [hP0, Polynomial.eval_zero] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_left hD0
  -- the real part and the imaginary part of the shadow on the ray
  have hG0 : ∀ t : ℝ, 0 < t → G t = 0 := by
    intro t ht
    refine Complex.ext ?_ ?_
    · refine stieltjes_injective hk (φ := fun t => (G t).re)
        (continuous_re.comp_continuousOn hGc) (fun w hw => ?_) (fun w hw => ?_) ht
      · exact (hGi w hw).re.congr (Eventually.of_forall fun t => by simp [mul_comm])
      · have h4 := congrArg re (hzero w hw)
        rw [← RCLike.re_eq_complex_re, ← integral_re (hGi w hw)] at h4
        simpa [mul_comm] using h4
    · refine stieltjes_injective hk (φ := fun t => (G t).im)
        (continuous_im.comp_continuousOn hGc) (fun w hw => ?_) (fun w hw => ?_) ht
      · exact (hGi w hw).im.congr (Eventually.of_forall fun t => by simp [mul_comm])
      · have h4 := congrArg im (hzero w hw)
        rw [← RCLike.im_eq_complex_im, ← integral_im (hGi w hw)] at h4
        simpa [mul_comm] using h4
  -- the identity theorem
  have hU : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
  have h1' : (x + (1 : ℝ) * I) ∈ upperHalfPlaneSet := by rw [mem_uhp, him]; exact one_pos
  refine (h.holo.analyticOnNhd
    isOpen_upperHalfPlaneSet).eqOn_zero_of_preconnected_of_frequently_eq_zero hU h1' ?_ hτ
  have h4 : Tendsto (fun t : ℝ => x + t * I) (𝓝[≠] 1) (𝓝[≠] (x + (1 : ℝ) * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((by fun_prop : Continuous fun t : ℝ => x + t * I).tendsto 1).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht hcon
      have := congrArg im (mem_singleton_iff.1 hcon)
      rw [him, him] at this
      exact ht this
  refine h4.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)] with t ht
  simpa [hG] using hG0 t ht

/-- **Section 2.3, the period function is not a polynomial for `k > 0`**, in particular not for
`k = 3/2`. Let `g` be a cusp form of weight `2 - k`, or a modular form and `k > 1`, for a group that
contains `γ_m`, `m ≥ 1`, and let `g ≠ 0`. Then no polynomial agrees with `Φ_m` on the upper
half-plane. -/
theorem period_not_polynomial [Γ.FiniteIndex] (hk : 0 < k)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hcusp : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k)
    (hg : ∃ τ : ℂ, 0 < τ.im ∧ g τ ≠ 0) {m : ℕ} (hm : 1 ≤ m) (hγ : shift m ∈ Γ) :
    ¬ ∃ P : ℂ[X], ∀ τ : ℂ, 0 < τ.im → periodFun k g m τ = P.eval τ := by
  rintro ⟨P, hP⟩
  obtain ⟨τ, hτ, h1⟩ := hg
  refine h1 (shadow_eq_zero_of_cocycle_polynomial hk h hcusp hγ ?_ (P := P) (fun z hz => ?_) hτ)
  · have : m ≠ 0 := by omega
    simp [shift, this]
  · rw [cocycle_shift k g hm, hP z hz]

end ContextShadow
