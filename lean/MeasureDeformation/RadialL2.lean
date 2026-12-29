/-
"The Measure Deformation Bridge", Sections 1.1 and 1.2: the Plancherel formula with the density
`ξ tanh(πξ) = π⁻¹ |c(ξ)|^{-2}` for all square integrable functions on the hyperbolic plane that
depend only on the distance from `i`. `RadialPlancherel.lean` has it for smooth functions with
compact support.

* `measurePreserving_cosh_dist`: the map `z ↦ cosh d(z, i)` takes the invariant measure `dx dy/y²`
  to the measure `2π dc` on `(1, ∞)`. So `h ↦ h(cosh d(·, i))` is an isometry of `L²((1,∞), 2π dc)`
  into `L²` of the hyperbolic plane, and its image consists of the functions of `cosh d(z, i)`.
* `radialTransform`: the transform `𝒮` extends to a linear isometry of `L²((1,∞), 2π dc)` into
  `L²((0,∞), (1/2π) ξ tanh(πξ) dξ)`. That it is onto is in `RadialOnto.lean`.
* `planchMeasure_eq`: the second measure is `(1/2π²) |c(ξ)|^{-2} dξ`.

The first measure is regular, and the integral formula of `Abel.lean` for continuous functions
determines it. The extension is by density.
-/
import MeasureDeformation.RadialPlancherel
import MeasureDeformation.Schroedinger
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

namespace MeasureDeformation

open MeasureTheory Filter Topology Set
open scoped ContDiff UpperHalfPlane ENNReal CompactlySupported

variable {f : ℝ → ℂ}

/-! ### The two measures -/

/-- The measure `2π dc` on `(1, ∞)`. -/
noncomputable def radMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi) • volume.restrict (Ioi 1)

/-- The Plancherel measure `(1/2π) ξ tanh(πξ) dξ` on `(0, ∞)`. -/
noncomputable def planchMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun ξ =>
    ENNReal.ofReal (1 / (2 * Real.pi) * (ξ * Real.tanh (Real.pi * ξ)))

lemma mul_tanh_nonneg (ξ : ℝ) : 0 ≤ ξ * Real.tanh (Real.pi * ξ) := by
  have key : ∀ x : ℝ, 0 ≤ x → 0 ≤ x * Real.tanh (Real.pi * x) := fun x hx => by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact mul_nonneg hx (div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg Real.pi_pos.le hx))
      (Real.cosh_pos _).le)
  rcases le_total 0 ξ with h | h
  · exact key ξ h
  · have h1 := key (-ξ) (by linarith)
    rwa [mul_neg, Real.tanh_neg, neg_mul_neg] at h1

lemma density_nonneg (ξ : ℝ) : 0 ≤ 1 / (2 * Real.pi) * (ξ * Real.tanh (Real.pi * ξ)) :=
  mul_nonneg (by positivity) (mul_tanh_nonneg ξ)

lemma measurable_density :
    Measurable fun ξ : ℝ => ENNReal.ofReal (1 / (2 * Real.pi) * (ξ * Real.tanh (Real.pi * ξ))) := by
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  fun_prop

instance : IsFiniteMeasureOnCompacts radMeasure :=
  IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top

lemma integral_radMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : ℝ → E) :
    ∫ c, h c ∂radMeasure = (2 * Real.pi) • ∫ c in Ioi 1, h c := by
  rw [radMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

lemma integral_planchMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : ℝ → E) :
    ∫ ξ, h ξ ∂planchMeasure =
      ∫ ξ in Ioi (0 : ℝ), (1 / (2 * Real.pi) * (ξ * Real.tanh (Real.pi * ξ))) • h ξ := by
  rw [planchMeasure, integral_withDensity_eq_integral_toReal_smul measurable_density
    (.of_forall fun ξ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density_nonneg _)]

lemma integrable_planchMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℝ → E} :
    Integrable h planchMeasure ↔ IntegrableOn
      (fun ξ => (1 / (2 * Real.pi) * (ξ * Real.tanh (Real.pi * ξ))) • h ξ) (Ioi 0) := by
  rw [planchMeasure, integrable_withDensity_iff_integrable_smul' measurable_density
    (.of_forall fun ξ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density_nonneg _)]
  rfl

lemma planchMeasure_ac : planchMeasure ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

/-- **The Plancherel measure is `(1/2π²) |c(ξ)|^{-2} dξ`** on `(0, ∞)`, with
`c(ξ) = Γ(iξ)/(√π Γ(½+iξ))`. -/
theorem planchMeasure_eq : planchMeasure = (volume.restrict (Ioi 0)).withDensity fun ξ =>
    ENNReal.ofReal (1 / (2 * Real.pi ^ 2) * (‖cFun ξ‖ ^ 2)⁻¹) := by
  rw [planchMeasure]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  have := Real.pi_ne_zero
  rw [plancherel_density (ne_of_gt hξ)]
  congr 1
  field_simp

/-- **The invariant measure in polar coordinates**: `z ↦ cosh d(z, i)` takes `dx dy/y²` to the
measure `2π dc` on `(1, ∞)`. -/
theorem measurePreserving_cosh_dist : MeasurePreserving
    (fun z : ℍ => Real.cosh (dist z UpperHalfPlane.I)) volume radMeasure := by
  have hm : Measurable fun z : ℍ => Real.cosh (dist z UpperHalfPlane.I) :=
    Continuous.measurable (by fun_prop)
  refine ⟨hm, ?_⟩
  have : IsFiniteMeasureOnCompacts
      ((volume : Measure ℍ).map fun z : ℍ => Real.cosh (dist z UpperHalfPlane.I)) := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨B, hB⟩ := hK.bddAbove
    rw [Measure.map_apply hm hK.measurableSet]
    refine (measure_mono fun z hz => ?_).trans_lt
      (isCompact_closedBall UpperHalfPlane.I (2 * B)).measure_lt_top
    have h1 := le_two_mul_cosh (dist z UpperHalfPlane.I)
    rw [abs_of_nonneg dist_nonneg] at h1
    exact Metric.mem_closedBall.2 (h1.trans (by linarith [hB hz]))
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ => ?_
  have h2 : AEStronglyMeasurable (fun c => φ c) ((volume : Measure ℍ).map
      fun z : ℍ => Real.cosh (dist z UpperHalfPlane.I)) := φ.continuous.aestronglyMeasurable
  rw [integral_map hm.aemeasurable h2, integral_radMeasure]
  have h1 := integral_half_radial (φ := fun c => (φ c : ℂ))
    (Complex.continuous_ofReal.comp φ.continuous)
    (φ.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp))
  rw [integral_complex_ofReal, integral_complex_ofReal] at h1
  exact_mod_cast h1

/-! ### The isometry -/

lemma norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℂ}
    (hh : MemLp h 2 μ) : ‖hh.toLp h‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ x, ‖h x‖ ^ 2 ∂μ := integral_nonneg fun _ => by positivity
  rw [Lp.norm_toLp, hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

lemma continuous_fhat {F : ℝ → ℂ} (hF : Integrable F) : Continuous (fhat F) := by
  refine continuous_iff_continuousAt.2 fun ξ => ?_
  refine continuousAt_of_dominated (bound := fun t => ‖F t‖) (.of_forall fun η =>
    hF.aestronglyMeasurable.mul (by fun_prop)) (.of_forall fun η => .of_forall fun t => ?_) hF.norm
    (.of_forall fun t => by fun_prop)
  rw [norm_mul, show (η * t * Complex.I : ℂ) = ((η * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma norm_fhat_le (F : ℝ → ℂ) (ξ : ℝ) : ‖fhat F ξ‖ ≤ ∫ t, ‖F t‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (.of_forall fun t => ?_))
  simp only
  rw [norm_mul, show (ξ * t * Complex.I : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma integrable_abelF (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Integrable (abelF f) :=
  (contDiff_abelF hf hc).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_abelTr_cosh hc)

/-- `𝒮f` is square integrable for the Plancherel measure. -/
lemma memLp_selberg (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (selberg f) 2 planchMeasure := by
  have hcont : Continuous (selberg f) := by
    rw [selberg_eq_fhat hf.continuous hc]; exact continuous_fhat (integrable_abelF hf hc)
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
    (integrable_planchMeasure.2 ?_)
  have h1 := ((integrable_pow_selberg hf hc 1).norm.const_mul
    (∫ t, ‖abelF f t‖)).integrableOn (s := Ioi 0)
  refine h1.mono' ?_ (.of_forall fun ξ => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    have := hcont.measurable
    fun_prop
  · have h2 := norm_fhat_le (abelF f) ξ
    rw [← selberg_eq_fhat hf.continuous hc] at h2
    have h3 : ξ * Real.tanh (Real.pi * ξ) ≤ |ξ| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le
    have h4 : 1 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.two_le_pi]
    rw [norm_smul, Real.norm_of_nonneg (density_nonneg ξ), Real.norm_of_nonneg (by positivity),
      norm_mul, norm_pow, Complex.norm_real, pow_one, Real.norm_eq_abs, sq]
    have h5 : 1 / (2 * Real.pi) * (ξ * Real.tanh (Real.pi * ξ)) ≤ |ξ| :=
      (mul_le_of_le_one_left (mul_tanh_nonneg ξ) h4).trans h3
    calc 1 / (2 * Real.pi) * (ξ * Real.tanh (Real.pi * ξ)) * (‖selberg f ξ‖ * ‖selberg f ξ‖)
        ≤ |ξ| * ((∫ t, ‖abelF f t‖) * ‖selberg f ξ‖) := by gcongr
      _ = _ := by ring

/-- `∫_1^∞ |f|² 2π dc = (1/2π) ∫_0^∞ |𝒮f|² ξ tanh(πξ) dξ`. -/
lemma integral_sq_eq (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ ξ, ‖selberg f ξ‖ ^ 2 ∂planchMeasure = ∫ c, ‖f c‖ ^ 2 ∂radMeasure := by
  have h1 := radial_plancherel hf hc
  have h2 : ∫ z : ℍ, ‖f (Real.cosh (dist z UpperHalfPlane.I))‖ ^ 2 =
      ∫ c, ‖f c‖ ^ 2 ∂radMeasure := by
    have h0 : AEStronglyMeasurable (fun c => ‖f c‖ ^ 2) ((volume : Measure ℍ).map
        fun z : ℍ => Real.cosh (dist z UpperHalfPlane.I)) :=
      (hf.continuous.norm.pow 2).aestronglyMeasurable
    rw [← measurePreserving_cosh_dist.map_eq, integral_map
      measurePreserving_cosh_dist.measurable.aemeasurable h0]
  have h3 := integral_comp_abs (f := fun ξ => ‖selberg f ξ‖ ^ 2 * (ξ * Real.tanh (Real.pi * ξ)))
  have h4 : ∫ ξ : ℝ, ‖selberg f |ξ|‖ ^ 2 * (|ξ| * Real.tanh (Real.pi * |ξ|)) =
      ∫ ξ : ℝ, ‖selberg f ξ‖ ^ 2 * (ξ * Real.tanh (Real.pi * ξ)) := by
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    rcases abs_choice ξ with h | h <;> simp only [h]
    rw [selberg_neg hf.continuous hc, mul_neg, Real.tanh_neg, neg_mul_neg]
  rw [← h2, h1, ← h4, h3, integral_planchMeasure, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have := Real.pi_ne_zero
  simp only [smul_eq_mul]
  field_simp
  ring

/-- The transform on smooth functions with compact support. -/
noncomputable def radSel : TestFun univ →ₗ[ℂ] Lp ℂ 2 planchMeasure where
  toFun f := (memLp_selberg (test_contDiff f) (test_compact f)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun ξ => ?_)
    have hc : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (1 / 2 + ξ * Complex.I)) (Ioi 0) :=
      fun y hy => (Complex.continuousAt_ofReal_cpow_const _ _
        (.inr (mem_Ioi.1 hy).ne')).continuousWithinAt
    simp only [selberg, Pi.add_apply]
    rw [← integral_add (integrable_radial (test_continuous f) (test_compact f) hc)
      (integrable_radial (test_continuous g) (test_compact g) hc)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun ξ => ?_)
    simp only [selberg, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

lemma test_memLp_rad (f : TestFun univ) : MemLp (f : ℝ → ℂ) 2 radMeasure :=
  (test_continuous f).memLp_of_hasCompactSupport (test_compact f)

/-- The classes of the test functions in `L²((1,∞), 2π dc)`. -/
noncomputable def radEmb : TestFun univ →ₗ[ℂ] Lp ℂ 2 radMeasure where
  toFun f := (test_memLp_rad f).toLp _
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' c _ := MemLp.toLp_const_smul c _

lemma radEmb_dense : DenseRange radEmb := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε ↦ ?_
  obtain ⟨g, hg1, hg2, hg3⟩ := MemLp.exist_eLpNorm_sub_le ENNReal.ofNat_ne_top one_le_two
    (Lp.memLp f) hε
  refine ⟨radEmb ⟨g, hg2, hg1, subset_univ _⟩, ⟨_, rfl⟩, ?_⟩
  have h1 : (f : ℝ → ℂ) - (radEmb ⟨g, hg2, hg1, subset_univ _⟩ : ℝ → ℂ) =ᵐ[radMeasure]
      (f : ℝ → ℂ) - g := by
    filter_upwards [(test_memLp_rad ⟨g, hg2, hg1, subset_univ _⟩).coeFn_toLp] with x hx
    simp only [Pi.sub_apply]
    congr 1
  rw [Metric.mem_closedBall, dist_comm, Lp.dist_def, eLpNorm_congr_ae h1]
  exact ENNReal.toReal_le_of_le_ofReal hε.le hg3

lemma norm_radSel (f : TestFun univ) : ‖radSel f‖ = ‖radEmb f‖ := by
  have h1 := norm_toLp_sq (memLp_selberg (test_contDiff f) (test_compact f))
  have h2 := norm_toLp_sq (test_memLp_rad f)
  rw [integral_sq_eq (test_contDiff f) (test_compact f), ← h2] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- **The transform on `L²`**: the extension of `𝒮` to a linear isometry of `L²((1,∞), 2π dc)` into
`L²((0,∞), (1/2π) ξ tanh(πξ) dξ)`. -/
noncomputable def radialTransform : Lp ℂ 2 radMeasure →ₗᵢ[ℂ] Lp ℂ 2 planchMeasure :=
  radSel.extendOfIsometry radEmb_dense norm_radSel

/-- The extension is `𝒮f` for a smooth function `f` with compact support. -/
theorem radialTransform_test (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hm : MemLp f 2 radMeasure) : radialTransform (hm.toLp f) =ᵐ[planchMeasure] selberg f := by
  have h1 := LinearMap.extendOfIsometry_eq radSel radEmb_dense norm_radSel
    ⟨f, hf, hc, subset_univ _⟩
  have h2 : radialTransform (hm.toLp f) = radSel ⟨f, hf, hc, subset_univ _⟩ := h1
  rw [h2]
  exact (memLp_selberg hf hc).coeFn_toLp

/-- **The Plancherel formula for all square integrable radial functions.** For `h` in
`L²((1,∞), 2π dc)` the function `z ↦ h(cosh d(z, i))` on the hyperbolic plane has the same norm in
`L²` as the transform of `h` in `L²((0,∞), (1/2π) ξ tanh(πξ) dξ)`. -/
theorem norm_radialTransform (h : Lp ℂ 2 radMeasure) : ‖radialTransform h‖ =
    ‖Lp.compMeasurePreserving (fun z : ℍ => Real.cosh (dist z UpperHalfPlane.I))
      measurePreserving_cosh_dist h‖ := by
  rw [LinearIsometry.norm_map, Lp.norm_compMeasurePreserving]

end MeasureDeformation
