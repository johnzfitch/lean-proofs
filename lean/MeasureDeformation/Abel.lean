/-
"The Measure Deformation Bridge", Sections 1.1 and 1.2, for the words "`|c(ξ)|^{-2}` is the
Plancherel density": the Abel transform of a function on the hyperbolic plane that depends only on
the distance from `i`. The Plancherel formula itself is in `MehlerFock.lean` and
`RadialPlancherel.lean`.

Such a function is `z ↦ f(cosh d(z, i))` with a function `f` on `ℝ`; only the values on `[1, ∞)`
matter. In the coordinates `z = e^{t/2} x + i e^t` one has `cosh d(z, i) = cosh t + x²/2`, and this
is the reason for the definition `(𝒜f)(c) = ∫ f(c + x²/2) dx`.

* `abel_inversion`: `f(c) = -(1/2π) ∫ (𝒜f)'(c + x²/2) dx`.
* `integral_half_abel`: `∫ f(cosh d(z, i)) ψ(y) dμ = ∫ (𝒜f)(cosh t) e^{-t/2} ψ(e^t) dt`, where `μ`
  is the invariant measure `dx dy/y²` of Mathlib.
* `integral_half_radial`: `∫ f(cosh d(z, i)) dμ = 2π ∫_1^∞ f(c) dc`.
* `selberg f ξ = ∫ f(cosh d(z, i)) y^{1/2+iξ} dμ` is the coefficient of `f` at the eigenfunction
  `y^{1/2+iξ}` of the Laplacian, and `selberg_eq` says that it is the Fourier transform of
  `t ↦ (𝒜f)(cosh t)`.

The functions `f` have compact support. They are smooth, or continuous where that is enough.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace MeasureDeformation

open MeasureTheory Filter Topology Set
open scoped ContDiff UpperHalfPlane

variable {f φ : ℝ → ℂ}

/-! ### The Abel transform -/

/-- The Abel transform `(𝒜f)(c) = ∫ f(c + x²/2) dx`. -/
noncomputable def abelTr (f : ℝ → ℂ) (c : ℝ) : ℂ := ∫ x : ℝ, f (c + x ^ 2 / 2)

lemma exists_zero_of_le (hc : HasCompactSupport f) : ∃ B, 1 < B ∧ ∀ c, B ≤ c → f c = 0 := by
  obtain ⟨R, -, hR⟩ := hc.exists_pos_le_norm
  refine ⟨max R 2, lt_max_of_lt_right one_lt_two, fun c h => hR c ?_⟩
  exact (le_max_left _ _).trans (h.trans (Real.le_norm_self c))

/-- If `c + r/2 < B` with `r ≥ x²`, then `|x| ≤ |B - c| + 1`. -/
lemma sq_large {B c x : ℝ} (h : |B - c| + 1 < |x|) : B ≤ c + x ^ 2 / 2 := by
  have h1 : (|B - c| + 1) ^ 2 < x ^ 2 := by
    rw [← sq_abs x]; exact pow_lt_pow_left₀ h (by positivity) two_ne_zero
  nlinarith [le_abs_self (B - c), abs_nonneg (B - c)]

lemma hasCompactSupport_shift (hc : HasCompactSupport f) (c : ℝ) :
    HasCompactSupport fun x : ℝ => f (c + x ^ 2 / 2) := by
  obtain ⟨B, -, hB⟩ := exists_zero_of_le hc
  refine .intro (isCompact_Icc (a := -(|B - c| + 1)) (b := |B - c| + 1)) fun x hx => hB _ ?_
  refine sq_large (lt_of_not_ge fun h => hx (abs_le.1 h))

lemma integrable_shift (hf : Continuous f) (hc : HasCompactSupport f) (c : ℝ) :
    Integrable fun x : ℝ => f (c + x ^ 2 / 2) :=
  (hf.comp (by fun_prop)).integrable_of_hasCompactSupport (hasCompactSupport_shift hc c)

lemma integrable_shift_prod (hf : Continuous f) (hc : HasCompactSupport f) (c : ℝ) :
    Integrable fun p : ℝ × ℝ => f (c + (p.1 ^ 2 + p.2 ^ 2) / 2) := by
  obtain ⟨B, -, hB⟩ := exists_zero_of_le hc
  refine (hf.comp (by fun_prop)).integrable_of_hasCompactSupport (.intro
    ((isCompact_Icc (a := -(|B - c| + 1)) (b := |B - c| + 1)).prod
      (isCompact_Icc (a := -(|B - c| + 1)) (b := |B - c| + 1))) fun p hp => hB _ ?_)
  by_contra h
  refine hp ⟨abs_le.1 (le_of_not_gt fun h1 => h ?_), abs_le.1 (le_of_not_gt fun h1 => h ?_)⟩
  · have := sq_large h1
    linarith [sq_nonneg p.2]
  · have := sq_large h1
    linarith [sq_nonneg p.1]

/-- `(𝒜f)' = 𝒜(f')`. -/
lemma hasDerivAt_abelTr (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (c : ℝ) :
    HasDerivAt (abelTr f) (abelTr (deriv f) c) c := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hc' : HasCompactSupport (deriv f) := hc.deriv
  obtain ⟨B, -, hB⟩ := exists_zero_of_le hc'
  obtain ⟨M, hM⟩ := hf'.bounded_above_of_compact_support hc'
  set R := |B - (c - 1)| + 1 with hR
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (c x : ℝ) => f (c + x ^ 2 / 2)) (F' := fun (c x : ℝ) => deriv f (c + x ^ 2 / 2))
    (bound := (Icc (-R) R).indicator fun _ => M) (Metric.ball_mem_nhds c one_pos)
    (.of_forall fun c => (integrable_shift hf.continuous hc c).aestronglyMeasurable)
    (integrable_shift hf.continuous hc c) (integrable_shift hf' hc' c).aestronglyMeasurable
    (.of_forall fun x c' hc' => ?_) ?_ (.of_forall fun x c' _ => ?_)).2
  · simp only [indicator]
    split_ifs with hx
    · exact hM _
    · have h1 := sq_large (lt_of_not_ge fun h => hx (abs_le.1 h))
      have h2 : c - 1 < c' := by
        have := abs_lt.1 (Real.dist_eq c' c ▸ Metric.mem_ball.1 hc'); linarith
      rw [hB _ (by linarith), norm_zero]
  · exact (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by simp) (by simp))
  · have h1 : HasDerivAt f (deriv f (c' + x ^ 2 / 2)) (c' + x ^ 2 / 2) :=
      (hf.differentiable one_ne_zero _).hasDerivAt
    simpa using h1.comp_add_const c' (x ^ 2 / 2)

lemma contDiff_abelTr (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (abelTr f) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun c =>
      (hasDerivAt_abelTr (hf.of_le (by simp)) hc c).continuousAt)
  | succ n ih =>
    have h1 : deriv (abelTr f) = abelTr (deriv f) :=
      funext fun c => (hasDerivAt_abelTr (hf.of_le (by simp)) hc c).deriv
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun c =>
      (hasDerivAt_abelTr (hf.of_le (by simp)) hc c).differentiableAt, by simp, ?_⟩
    rw [h1]
    exact ih (contDiff_infty_iff_deriv.1 hf).2 hc.deriv

lemma abelTr_eq_zero {B c : ℝ} (hB : ∀ c, B ≤ c → f c = 0) (h : B ≤ c) : abelTr f c = 0 := by
  have : ∀ x : ℝ, f (c + x ^ 2 / 2) = 0 := fun x => hB _ (by linarith [sq_nonneg x])
  simp [abelTr, this]

/-! ### Polar coordinates and the inversion -/

/-- `∬ φ(c + (x²+y²)/2) dx dy = 2π ∫_0^∞ φ(c + ρ) dρ`. -/
lemma integral_polar (φ : ℝ → ℂ) (c : ℝ) :
    ∫ p : ℝ × ℝ, φ (c + (p.1 ^ 2 + p.2 ^ 2) / 2) =
      2 * Real.pi * ∫ ρ in Ioi (0 : ℝ), φ (c + ρ) := by
  have h1 : ∀ p : ℝ × ℝ, p.1 • φ (c + ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) / 2) =
      ((p.1 : ℂ) * φ (c + p.1 ^ 2 / 2)) * 1 := fun p => by
    have : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
    rw [polarCoord_symm_apply]
    rw [this, Complex.real_smul, mul_one]
  have h2 : ∫ ρ in Ioi (0 : ℝ), φ (c + ρ) = ∫ r in Ioi (0 : ℝ), (r : ℂ) * φ (c + r ^ 2 / 2) := by
    have h3 : (fun r : ℝ => r ^ 2 / 2) '' Ioi 0 = Ioi 0 := by
      ext ρ
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hr : 0 < r := hr
        exact mem_Ioi.2 (by positivity)
      · intro hρ
        have hρ : 0 < ρ := hρ
        refine ⟨√(2 * ρ), mem_Ioi.2 (by positivity), ?_⟩
        simp only
        rw [Real.sq_sqrt (by positivity)]; ring
    have h4 := integral_image_eq_integral_abs_deriv_smul (f := fun r : ℝ => r ^ 2 / 2)
      (f' := fun r => r) (s := Ioi 0) measurableSet_Ioi (fun r _ => by
        simpa using ((hasDerivAt_pow 2 r).div_const 2).hasDerivWithinAt)
      (fun r hr s hs h => by
        have hr : 0 < r := hr
        have hs : 0 < s := hs
        have h : r ^ 2 = s ^ 2 := by simpa using h
        exact (pow_left_inj₀ hr.le hs.le two_ne_zero).1 h) fun ρ => φ (c + ρ)
    rw [h3] at h4
    rw [h4]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [abs_of_pos (mem_Ioi.1 hr), Complex.real_smul]
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  simp_rw [h1]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun r : ℝ => (r : ℂ) * φ (c + r ^ 2 / 2))
    (fun _ : ℝ => (1 : ℂ)), ← h2]
  have h5 : ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℂ) = 2 * Real.pi := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    simp; ring
  rw [h5, mul_comm]

/-- **The inversion of the Abel transform**: `f(c) = -(1/2π) ∫ (𝒜f')(c + x²/2) dx`, and `𝒜f'` is
the derivative of `𝒜f`. -/
theorem abel_inversion (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (c : ℝ) :
    ∫ x : ℝ, abelTr (deriv f) (c + x ^ 2 / 2) = -(2 * Real.pi) * f c := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hi := integrable_shift_prod hf' hc.deriv c
  have h1 : ∫ x : ℝ, abelTr (deriv f) (c + x ^ 2 / 2) =
      ∫ p : ℝ × ℝ, deriv f (c + (p.1 ^ 2 + p.2 ^ 2) / 2) := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [abelTr]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    congr 1; ring
  rw [h1, integral_polar]
  obtain ⟨B, -, hB⟩ := exists_zero_of_le hc
  have h2 : ∫ ρ in Ioi (0 : ℝ), deriv f (c + ρ) = 0 - f (c + 0) := by
    refine integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun ρ => f (c + ρ)) (fun ρ _ => ?_) ?_ ?_
    · have h3 : HasDerivAt f (deriv f (c + ρ)) (c + ρ) :=
        (hf.differentiable one_ne_zero _).hasDerivAt
      simpa using h3.comp_const_add c ρ
    · exact ((hf'.integrable_of_hasCompactSupport hc.deriv).comp_add_left c).integrableOn
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (B - c)] with ρ hρ
      exact (hB _ (by linarith)).symm
  rw [h2, add_zero]; ring

/-- `∫ φ(w) dw = ∫ φ(2 sinh(t/2)) cosh(t/2) dt`. -/
lemma integral_two_sinh (φ : ℝ → ℂ) :
    ∫ w : ℝ, φ w = ∫ t : ℝ, (Real.cosh (t / 2) : ℂ) * φ (2 * Real.sinh (t / 2)) := by
  have h1 : (fun t : ℝ => 2 * Real.sinh (t / 2)) '' univ = univ := by
    rw [image_univ, range_eq_univ]
    intro w
    obtain ⟨s, hs⟩ := Real.sinh_surjective (w / 2)
    exact ⟨2 * s, by simp only; rw [mul_div_cancel_left₀ _ two_ne_zero, hs]; ring⟩
  have h2 := integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ => 2 * Real.sinh (t / 2))
    (f' := fun t => Real.cosh (t / 2)) (s := univ) .univ (fun t _ => by
      have := (((hasDerivAt_id t).div_const 2).sinh.const_mul 2).hasDerivWithinAt (s := univ)
      refine this.congr_deriv ?_
      simp only [id]; ring)
    (fun s _ t _ h => by
      have h : Real.sinh (s / 2) = Real.sinh (t / 2) := by simpa using h
      have := Real.sinh_injective h
      linarith) φ
  rw [h1, setIntegral_univ, setIntegral_univ] at h2
  rw [h2]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [abs_of_pos (Real.cosh_pos _), Complex.real_smul]

lemma one_add_two_sinh (t : ℝ) : 1 + (2 * Real.sinh (t / 2)) ^ 2 / 2 = Real.cosh t := by
  have h1 := Real.cosh_two_mul (t / 2)
  have h2 := Real.cosh_sq (t / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h1
  rw [h1, h2]; ring

/-! ### Integrals over the hyperbolic plane -/

/-- `cosh d(z, i) = (x² + y² + 1)/(2y)`. -/
lemma cosh_dist_I (z : ℍ) :
    Real.cosh (dist z UpperHalfPlane.I) = (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) := by
  rw [UpperHalfPlane.cosh_dist']; simp

lemma le_two_mul_cosh (t : ℝ) : |t| ≤ 2 * Real.cosh t := by
  rw [← Real.cosh_abs t, Real.cosh_eq]
  linarith [Real.add_one_le_exp |t|, Real.exp_pos (-|t|)]

lemma measurePreserving_coe : MeasurePreserving UpperHalfPlane.coe
    ((volume : Measure ℂ).comap UpperHalfPlane.coe) (volume.restrict {τ : ℂ | 0 < τ.im}) := by
  refine ⟨UpperHalfPlane.measurable_coe, ?_⟩
  rw [UpperHalfPlane.measurableEmbedding_coe.map_comap, UpperHalfPlane.range_coe]

/-- Mathlib's measure on the upper half-plane is `dx dy/y²`. -/
lemma integral_uhp (G : ℂ → ℂ) :
    ∫ z : ℍ, G z = ∫ τ in {τ : ℂ | 0 < τ.im}, ((τ.im ^ 2)⁻¹ : ℝ) • G τ := by
  rw [← measurePreserving_coe.integral_comp UpperHalfPlane.measurableEmbedding_coe,
    UpperHalfPlane.volume_def, integral_withDensity_eq_integral_smul]
  · refine integral_congr_ae (.of_forall fun z => ?_)
    simp [NNReal.smul_def]
  · refine Continuous.measurable (.pow (.div₀ continuous_const ?_ ?_) _)
    · exact UpperHalfPlane.continuous_im.subtype_mk _
    · exact fun x ↦ NNReal.ne_iff.mp x.im_ne_zero

lemma integrable_uhp {G : ℂ → ℂ} (h : Integrable fun z : ℍ => G z) :
    IntegrableOn (fun τ : ℂ => ((τ.im ^ 2)⁻¹ : ℝ) • G τ) {τ : ℂ | 0 < τ.im} := by
  rw [IntegrableOn, ← measurePreserving_coe.integrable_comp_emb
    UpperHalfPlane.measurableEmbedding_coe]
  rw [UpperHalfPlane.volume_def, integrable_withDensity_iff_integrable_smul] at h
  · refine h.congr (.of_forall fun z => ?_)
    simp [NNReal.smul_def]
  · refine Continuous.measurable (.pow (.div₀ continuous_const ?_ ?_) _)
    · exact UpperHalfPlane.continuous_im.subtype_mk _
    · exact fun x ↦ NNReal.ne_iff.mp x.im_ne_zero

/-- `∫ G dμ` as an iterated integral. -/
lemma integral_uhp_iterated {G : ℂ → ℂ} (h : Integrable fun z : ℍ => G z) :
    ∫ z : ℍ, G z = ∫ y in Ioi (0 : ℝ), ∫ x : ℝ, ((y ^ 2)⁻¹ : ℝ) • G (x + y * Complex.I) := by
  have hE : MeasurePreserving Complex.measurableEquivRealProd.symm (volume : Measure (ℝ × ℝ))
      volume := Complex.volume_preserving_equiv_real_prod.symm
  have hs : Complex.measurableEquivRealProd.symm ⁻¹' {τ : ℂ | 0 < τ.im} = univ ×ˢ Ioi (0 : ℝ) := by
    ext p; simp [Complex.measurableEquivRealProd_symm_apply]
  have hr : MeasurePreserving Complex.measurableEquivRealProd.symm
      (((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)))
      (volume.restrict {τ : ℂ | 0 < τ.im}) := by
    rw [← hs]
    exact hE.restrict_preimage (measurableSet_lt measurable_const Complex.measurable_im)
  have e : ∀ x y : ℝ, Complex.measurableEquivRealProd.symm (x, y) = x + y * Complex.I :=
    fun x y => by
      rw [Complex.measurableEquivRealProd_symm_apply]; exact Complex.mk_eq_add_mul_I _ _
  have h1 := integrable_uhp h
  rw [IntegrableOn, ← hr.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding, ← Measure.prod_restrict] at h1
  rw [integral_uhp, ← hr.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding,
    ← Measure.prod_restrict]
  refine (integral_prod_symm _ h1).trans ?_
  rw [Measure.restrict_univ]
  refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => ?_))
  simp only [Function.comp]
  rw [e]; simp

lemma integrable_radial (hφ : Continuous φ) (hc : HasCompactSupport φ) {ψ : ℝ → ℂ}
    (hψ : ContinuousOn ψ (Ioi 0)) :
    Integrable fun z : ℍ => φ (Real.cosh (dist z UpperHalfPlane.I)) * ψ z.im := by
  obtain ⟨B, -, hB⟩ := exists_zero_of_le hc
  have h1 : Continuous fun z : ℍ => ψ z.im :=
    continuous_iff_continuousAt.2 fun z => (hψ.continuousAt (Ioi_mem_nhds z.im_pos)).comp
      UpperHalfPlane.continuous_im.continuousAt
  refine ((hφ.comp (by fun_prop)).mul h1).integrable_of_hasCompactSupport
    (.intro (isCompact_closedBall UpperHalfPlane.I (2 * B)) fun z hz => ?_)
  have h2 : 2 * B < dist z UpperHalfPlane.I := lt_of_not_ge fun h => hz (Metric.mem_closedBall.2 h)
  have h3 := le_two_mul_cosh (dist z UpperHalfPlane.I)
  rw [abs_of_nonneg dist_nonneg] at h3
  rw [Pi.mul_apply, Function.comp, hB _ (by linarith), zero_mul]

/-- **Integration in the coordinates `z = e^{t/2} x + i e^t`**:
`∫ φ(cosh d(z, i)) ψ(y) dμ = ∫ (𝒜φ)(cosh t) e^{-t/2} ψ(e^t) dt`. -/
theorem integral_half_abel (hφ : Continuous φ) (hc : HasCompactSupport φ) {ψ : ℝ → ℂ}
    (hψ : ContinuousOn ψ (Ioi 0)) :
    ∫ z : ℍ, φ (Real.cosh (dist z UpperHalfPlane.I)) * ψ z.im =
      ∫ t : ℝ, abelTr φ (Real.cosh t) * ((Real.exp (-(t / 2)) : ℂ) * ψ (Real.exp t)) := by
  set G : ℂ → ℂ := fun τ => φ ((τ.re ^ 2 + τ.im ^ 2 + 1) / (2 * τ.im)) * ψ τ.im with hG
  have h1 : ∀ z : ℍ, φ (Real.cosh (dist z UpperHalfPlane.I)) * ψ z.im = G z := fun z => by
    rw [cosh_dist_I, hG]; rfl
  have h2 := integrable_radial hφ hc hψ
  simp_rw [h1] at h2 ⊢
  rw [integral_uhp_iterated h2]
  have h3 : Real.exp '' univ = Ioi (0 : ℝ) := by rw [image_univ, Real.range_exp]
  have h4 := integral_image_eq_integral_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
    (s := univ) .univ (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn
    fun y => ∫ x : ℝ, ((y ^ 2)⁻¹ : ℝ) • G (x + y * Complex.I)
  rw [h3, setIntegral_univ] at h4
  rw [h4]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  have hp := Real.exp_pos t
  have h5 : ∀ x : ℝ, G (x + Real.exp t * Complex.I) =
      φ (Real.cosh t + x ^ 2 / (2 * Real.exp t)) * ψ (Real.exp t) := fun x => by
    have : (x ^ 2 + Real.exp t ^ 2 + 1) / (2 * Real.exp t) =
        Real.cosh t + x ^ 2 / (2 * Real.exp t) := by
      rw [Real.cosh_eq, Real.exp_neg]; field_simp; ring
    simp only [hG, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    rw [this]
  have h6 : ∫ x : ℝ, φ (Real.cosh t + x ^ 2 / (2 * Real.exp t)) =
      Real.exp (t / 2) • abelTr φ (Real.cosh t) := by
    have h7 := Measure.integral_comp_mul_left
      (fun x : ℝ => φ (Real.cosh t + x ^ 2 / (2 * Real.exp t))) (Real.exp (t / 2))
    have h8 : ∀ x : ℝ, φ (Real.cosh t + (Real.exp (t / 2) * x) ^ 2 / (2 * Real.exp t)) =
        φ (Real.cosh t + x ^ 2 / 2) := fun x => by
      have : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
        rw [← Real.exp_add, add_halves]
      have h9 := Real.exp_pos (t / 2)
      rw [this]; congr 2; field_simp
    simp_rw [h8] at h7
    rw [abelTr, h7, abs_of_pos (by positivity), smul_smul, mul_inv_cancel₀ (Real.exp_pos _).ne',
      one_smul]
  simp_rw [h5]
  rw [integral_smul, integral_mul_const, h6, smul_smul, abs_of_pos hp, Complex.real_smul,
    Complex.real_smul]
  have h7 : Real.exp t * (Real.exp t ^ 2)⁻¹ * Real.exp (t / 2) = Real.exp (-(t / 2)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [← h7]; push_cast; ring

lemma continuous_abelTr (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Continuous (abelTr φ) := by
  refine continuous_iff_continuousAt.2 fun c => ?_
  obtain ⟨B, -, hB⟩ := exists_zero_of_le hc
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hc
  set R := |B - (c - 1)| + 1 with hR
  refine continuousAt_of_dominated (bound := (Icc (-R) R).indicator fun _ => M)
    (.of_forall fun c => (integrable_shift hφ hc c).aestronglyMeasurable) ?_
    ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp) (by simp)))
    (.of_forall fun x => (hφ.comp (by fun_prop)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds c one_pos] with c' hc'
  refine .of_forall fun x => ?_
  simp only [indicator]
  split_ifs with hx
  · exact hM _
  · have h1 := sq_large (lt_of_not_ge fun h => hx (abs_le.1 h))
    have h2 : c - 1 < c' := by
      have := abs_lt.1 (Real.dist_eq c' c ▸ Metric.mem_ball.1 hc'); linarith
    rw [hB _ (by linarith), norm_zero]

lemma hasCompactSupport_abelTr_cosh (hc : HasCompactSupport φ) :
    HasCompactSupport fun t => abelTr φ (Real.cosh t) := by
  obtain ⟨B, -, hB⟩ := exists_zero_of_le hc
  refine .intro (isCompact_Icc (a := -(2 * B)) (b := 2 * B)) fun t ht => abelTr_eq_zero hB ?_
  have h1 : 2 * B < |t| := lt_of_not_ge fun h => ht (abs_le.1 h)
  linarith [le_two_mul_cosh t]

/-- **Polar coordinates in the hyperbolic plane**: `∫ φ(cosh d(z, i)) dμ = 2π ∫_1^∞ φ(c) dc`. -/
theorem integral_half_radial (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∫ z : ℍ, φ (Real.cosh (dist z UpperHalfPlane.I)) = 2 * Real.pi * ∫ c in Ioi (1 : ℝ), φ c := by
  have h1 := integral_half_abel hφ hc (ψ := fun _ => 1) continuousOn_const
  simp only [mul_one] at h1
  have hi : ∀ s : ℝ, Integrable fun t : ℝ =>
      abelTr φ (Real.cosh t) * (Real.exp (s * t) : ℂ) := fun s =>
    (((continuous_abelTr hφ hc).comp Real.continuous_cosh).mul
      (by fun_prop)).integrable_of_hasCompactSupport (hasCompactSupport_abelTr_cosh hc).mul_right
  have h2 : ∫ t : ℝ, abelTr φ (Real.cosh t) * (Real.exp (-(t / 2)) : ℂ) =
      ∫ t : ℝ, abelTr φ (Real.cosh t) * (Real.exp (t / 2) : ℂ) := by
    rw [← integral_neg_eq_self]
    simp only [Real.cosh_neg, neg_div, neg_neg]
  have h3 : ∫ t : ℝ, abelTr φ (Real.cosh t) * (Real.exp (-(t / 2)) : ℂ) =
      ∫ t : ℝ, (Real.cosh (t / 2) : ℂ) * abelTr φ (Real.cosh t) := by
    have e1 : ∀ t : ℝ, -(t / 2) = -(1 / 2) * t := fun t => by ring
    have e2 : ∀ t : ℝ, t / 2 = 1 / 2 * t := fun t => by ring
    have h4 : ∫ t : ℝ, (Real.cosh (t / 2) : ℂ) * abelTr φ (Real.cosh t) = (1 / 2 : ℂ) *
        ((∫ t : ℝ, abelTr φ (Real.cosh t) * (Real.exp (-(t / 2)) : ℂ)) +
          ∫ t : ℝ, abelTr φ (Real.cosh t) * (Real.exp (t / 2) : ℂ)) := by
      rw [← integral_add (by simpa only [← e1] using hi (-(1 / 2)))
        (by simpa only [← e2] using hi (1 / 2)), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only
      rw [Real.cosh_eq]; push_cast; ring
    rw [h4, ← h2]; ring
  have hp := integrable_shift_prod hφ hc 1
  have h5 : ∫ c in Ioi (1 : ℝ), φ c = ∫ ρ in Ioi (0 : ℝ), φ (1 + ρ) := by
    have := (measurePreserving_add_left volume (1 : ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_addLeft 1) φ (Ioi 1)
    simpa using this.symm
  rw [h1, h3, h5, ← integral_polar φ 1, Measure.volume_eq_prod,
    integral_prod _ (by rwa [← Measure.volume_eq_prod]),
    integral_two_sinh fun w => ∫ y : ℝ, φ (1 + (w ^ 2 + y ^ 2) / 2)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [← one_add_two_sinh t, abelTr]
  congr 2
  funext x
  congr 1; ring

/-! ### The transform -/

/-- `(𝒮f)(ξ) = ∫ f(cosh d(z, i)) y^{1/2+iξ} dμ(z)`, the coefficient of the function
`z ↦ f(cosh d(z, i))` at the eigenfunction `y^{1/2+iξ}` of the Laplacian. It is called the
spherical transform, or Selberg transform. -/
noncomputable def selberg (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ z : ℍ, f (Real.cosh (dist z UpperHalfPlane.I)) * (z.im : ℂ) ^ (1 / 2 + ξ * Complex.I)

/-- **The transform is a Fourier transform**: `(𝒮f)(ξ) = ∫ (𝒜f)(cosh t) e^{iξt} dt`. -/
theorem selberg_eq (hf : Continuous f) (hc : HasCompactSupport f) (ξ : ℝ) :
    selberg f ξ = ∫ t : ℝ, abelTr f (Real.cosh t) * Complex.exp (ξ * t * Complex.I) := by
  have h1 := integral_half_abel hf hc (ψ := fun y => (y : ℂ) ^ (1 / 2 + ξ * Complex.I))
    fun y hy => ((Complex.continuousAt_ofReal_cpow_const _ _ (.inr (mem_Ioi.1 hy).ne'))
      ).continuousWithinAt
  rw [selberg, h1]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'),
    ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2; push_cast; ring

end MeasureDeformation
