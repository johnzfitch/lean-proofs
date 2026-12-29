/-
"Three Models, One Forcing", background for Sections 5, 6 and 7: unitary maps between `L²` spaces of
complex-valued functions.

The file contains the weighted composition `f ↦ w · f∘φ` as a unitary map, multiplication by a
bounded function, and the Fourier transform on `L²(ℝ)` in the normalization of the paper,
`(𝓕 g)(ξ) = (2π)^{-1/2} ∫ g(t) e^{-iξt} dt`. Mathlib defines the Fourier transform on `L²` by
continuity from Schwartz functions; here it is proved that it is given by the integral for functions
in `L¹ ∩ L²`.
-/
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace ThreeModels

open MeasureTheory Set Filter Topology FourierTransform SchwartzMap ComplexConjugate
open scoped ENNReal

/-! ### Weighted composition -/

section weighted

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {φ : β → α} {ψ : α → β} {w : β → ℝ}

/-- The change of variables `y = φ(t)` with `dμ = w² dν`. -/
structure WCov (μ : Measure α) (ν : Measure β) (φ : β → α) (ψ : α → β) (w : β → ℝ) : Prop where
  mφ : Measurable φ
  mψ : Measurable ψ
  mw : Measurable w
  pos : ∀ t, 0 < w t
  left : ∀ t, ψ (φ t) = t
  right : ∀ᵐ y ∂μ, φ (ψ y) = y
  lint : ∀ g : α → ℝ≥0∞, Measurable g →
    ∫⁻ y, g y ∂μ = ∫⁻ t, ENNReal.ofReal (w t ^ 2) * g (φ t) ∂ν

namespace WCov

variable (h : WCov μ ν φ ψ w)
include h

lemma quasi : QuasiMeasurePreserving φ ν μ := by
  refine ⟨h.mφ, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  have h1 := h.lint (s.indicator 1) (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs, h0, eq_comm] at h1
  replace h1 := (lintegral_eq_zero_iff
    ((h.mw.pow_const 2).ennreal_ofReal.mul ((measurable_one.indicator hs).comp h.mφ))).1 h1
  rw [Measure.map_apply h.mφ hs, measure_eq_zero_iff_ae_notMem]
  filter_upwards [h1] with t ht hts
  have hp := h.pos t
  have h2 : φ t ∈ s := hts
  simp only [Pi.mul_apply, Function.comp_apply, Pi.zero_apply, mul_eq_zero,
    ENNReal.ofReal_eq_zero, indicator_of_mem h2, Pi.one_apply, one_ne_zero, or_false] at ht
  exact absurd ht (not_le.2 (by positivity))

lemma quasi' : QuasiMeasurePreserving ψ μ ν := by
  refine ⟨h.mψ, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply h.mψ hs, ← lintegral_indicator_one (h.mψ hs),
    h.lint _ (measurable_one.indicator (h.mψ hs))]
  refine (lintegral_eq_zero_iff ((h.mw.pow_const 2).ennreal_ofReal.mul
    ((measurable_one.indicator (h.mψ hs)).comp h.mφ))).2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with t ht
  have : φ t ∉ ψ ⁻¹' s := by rwa [mem_preimage, h.left]
  simp [this]

lemma ae_comp {p : α → Prop} (hp : ∀ᵐ y ∂μ, p y) : ∀ᵐ t ∂ν, p (φ t) := h.quasi.ae hp

lemma ae_comp' {p : β → Prop} (hp : ∀ᵐ t ∂ν, p t) : ∀ᵐ y ∂μ, p (ψ y) := h.quasi'.ae hp

lemma aesm {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun t => (w t : ℂ) * f (φ t)) ν :=
  (Complex.measurable_ofReal.comp h.mw).aestronglyMeasurable.mul
    (hf.comp_quasiMeasurePreserving h.quasi)

lemma eLpNorm_eq {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun t => (w t : ℂ) * f (φ t)) 2 ν = eLpNorm f 2 μ := by
  have key : ∀ g : α → ℂ, StronglyMeasurable g →
      eLpNorm (fun t => (w t : ℂ) * g (φ t)) 2 ν = eLpNorm g 2 μ := by
    intro g hg
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (h.aesm hg.aestronglyMeasurable),
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hg.aestronglyMeasurable]
    congr 1
    rw [h.lint _ (hg.measurable.enorm.pow_const _)]
    refine lintegral_congr fun t => ?_
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by simp)]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (h.pos t).le,
      ENNReal.ofReal_rpow_of_nonneg (h.pos t).le (by simp)]
    simp
  have h1 : f =ᵐ[μ] hf.mk f := hf.ae_eq_mk
  rw [eLpNorm_congr_ae h1, ← key _ hf.stronglyMeasurable_mk]
  refine eLpNorm_congr_ae ?_
  filter_upwards [h.ae_comp h1] with t ht
  rw [ht]

lemma memLp {f : α → ℂ} (hf : MemLp f 2 μ) : MemLp (fun t => (w t : ℂ) * f (φ t)) 2 ν := by
  rw [memLp_iff, h.eLpNorm_eq hf.aestronglyMeasurable]; exact hf

lemma memLp' {g : β → ℂ} (hg : MemLp g 2 ν) :
    MemLp (fun y => ((w (ψ y) : ℝ) : ℂ)⁻¹ * g (ψ y)) 2 μ := by
  have hm : AEStronglyMeasurable (fun y => ((w (ψ y) : ℝ) : ℂ)⁻¹ * g (ψ y)) μ :=
    (Complex.measurable_ofReal.comp (h.mw.comp h.mψ)).inv.aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving h.quasi')
  rw [memLp_iff, ← h.eLpNorm_eq hm]
  convert memLp_iff.1 hg using 2
  funext t
  rw [h.left, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (h.pos t).ne'), one_mul]

/-- `f ↦ w · f∘φ` as an isometry. -/
noncomputable def isometry : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν where
  toFun f := (h.memLp (Lp.memLp f)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [h.ae_comp (Lp.coeFn_add f g)] with t ht
    simp only [Pi.add_apply, ht, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [h.ae_comp (Lp.coeFn_smul c f)] with t ht
    simp only [Pi.smul_apply, ht, smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖(h.memLp (Lp.memLp f)).toLp _‖ = _
    rw [Lp.norm_toLp, h.eLpNorm_eq (Lp.aestronglyMeasurable f), Lp.norm_def]

lemma isometry_surjective : Function.Surjective h.isometry := fun g => by
  refine ⟨(h.memLp' (Lp.memLp g)).toLp _, Lp.ext ?_⟩
  refine ((h.memLp (Lp.memLp ((h.memLp' (Lp.memLp g)).toLp _))).coeFn_toLp).trans ?_
  filter_upwards [h.ae_comp (h.memLp' (Lp.memLp g)).coeFn_toLp] with t ht
  rw [ht, h.left, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (h.pos t).ne'), one_mul]

/-- `f ↦ w · f∘φ` as a unitary map from `L²(μ)` onto `L²(ν)`. -/
noncomputable def unitary : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν :=
  LinearIsometryEquiv.ofSurjective h.isometry h.isometry_surjective

lemma unitary_ae (f : Lp ℂ 2 μ) : h.unitary f =ᵐ[ν] fun t => (w t : ℂ) * f (φ t) :=
  (h.memLp (Lp.memLp f)).coeFn_toLp

lemma unitary_toLp {f : α → ℂ} (hf : MemLp f 2 μ) :
    h.unitary (hf.toLp f) = (h.memLp hf).toLp _ := by
  refine Lp.ext ((h.unitary_ae _).trans ?_)
  filter_upwards [h.ae_comp hf.coeFn_toLp, (h.memLp hf).coeFn_toLp] with t h1 h2
  rw [h1, h2]

lemma unitary_symm_ae (g : Lp ℂ 2 ν) :
    h.unitary.symm g =ᵐ[μ] fun y => ((w (ψ y) : ℝ) : ℂ)⁻¹ * g (ψ y) := by
  have h1 := h.ae_comp' (h.unitary_ae (h.unitary.symm g))
  rw [h.unitary.apply_symm_apply] at h1
  filter_upwards [h1, h.right] with y h2 h3
  rw [h2, h3, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (h.pos _).ne'), one_mul]

end WCov

end weighted

/-! ### Multiplication by a bounded function -/

/-- `L²(ℝ)`, complex-valued. -/
noncomputable abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

lemma memLp_mulB {b : ℝ → ℂ} (hb : Continuous b) {C : ℝ} (hC : ∀ x, ‖b x‖ ≤ C) (f : L2R) :
    MemLp (fun x => b x * f x) 2 (volume : Measure ℝ) :=
  (Lp.memLp f).of_le_mul (hb.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- Multiplication by a bounded continuous function on `L²(ℝ)`. -/
noncomputable def mulB (b : ℝ → ℂ) (hb : Continuous b) (C : ℝ) (hC : ∀ x, ‖b x‖ ≤ C) :
    L2R →L[ℂ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mulB hb hC f).toLp (fun x => b x * f x)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add f g] with t ht
        simp only [Pi.add_apply, ht, mul_add]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c f] with t ht
        simp only [Pi.smul_apply, ht, smul_eq_mul, mul_left_comm] }
    C fun f => Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [(memLp_mulB hb hC f).coeFn_toLp] with t ht
      change ‖((memLp_mulB hb hC f).toLp (fun x => b x * f x)) t‖ ≤ _
      rw [ht, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))

lemma mulB_ae {b : ℝ → ℂ} (hb : Continuous b) {C : ℝ} (hC : ∀ x, ‖b x‖ ≤ C) (f : L2R) :
    mulB b hb C hC f =ᵐ[volume] fun x => b x * f x :=
  (memLp_mulB hb hC f).coeFn_toLp

/-! ### The Fourier transform on `L²(ℝ)` -/

/-- The Fourier transform on `L²(ℝ)`, in the normalization of Mathlib. -/
noncomputable def ft : L2R ≃ₗᵢ[ℂ] L2R := Lp.fourierTransformₗᵢ ℝ ℂ

lemma continuous_fourier {g : ℝ → ℂ} (hg : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) hg

lemma fourierInv_eq_neg (g : ℝ → ℂ) (x : ℝ) : 𝓕⁻ g x = 𝓕 g (-x) :=
  Real.fourierInv_eq_fourier_neg g x

lemma integral_fourier_mul (Ψ : 𝓢(ℝ, ℂ)) {g : ℝ → ℂ} (hg : Integrable g) :
    ∫ x, 𝓕 Ψ x * g x = ∫ x, Ψ x * 𝓕 g x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (f := Ψ) (g := g)
    (μ := volume) (ν := volume) Real.continuous_fourierChar (by exact continuous_inner)
    Ψ.integrable hg
  rw [flip_innerₗ] at this
  simp_rw [SchwartzMap.fourier_coe]
  exact this

/-- For `g ∈ L¹ ∩ L²` the Fourier transform in `L²` is the integral `∫ g(t) e^{-2πiξt} dt`. -/
theorem ft_toLp_ae {g : ℝ → ℂ} (h1 : Integrable g) (h2 : MemLp g 2 volume) :
    ft (h2.toLp g) =ᵐ[volume] 𝓕 g := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (ft (h2.toLp g))).locallyIntegrable (by norm_num))
    (continuous_fourier h1).locallyIntegrable fun φ hφ hs => ?_
  have hs' : HasCompactSupport fun x => (φ x : ℂ) := hs.comp_left Complex.ofReal_zero
  set Φ : 𝓢(ℝ, ℂ) := hs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ) with hΦ
  have hΦa : ∀ x, Φ x = φ x := fun x => rfl
  have h3 := congrArg (fun T : 𝓢'(ℝ, ℂ) => T Φ) (Lp.fourier_toTemperedDistribution_eq (h2.toLp g))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h3
  have h4 : ∫ x, 𝓕 Φ x • (h2.toLp g) x = ∫ x, 𝓕 Φ x * g x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul]
  rw [h4, integral_fourier_mul Φ h1] at h3
  simp only [hΦa] at h3
  simp only [← Complex.coe_smul]
  exact h3.symm

/-- For `g ∈ L¹ ∩ L²` the inverse Fourier transform in `L²` is the integral
`∫ g(ξ) e^{2πiξt} dξ`. -/
theorem ft_symm_toLp_ae {g : ℝ → ℂ} (h1 : Integrable g) (h2 : MemLp g 2 volume) :
    ft.symm (h2.toLp g) =ᵐ[volume] 𝓕⁻ g := by
  have hc : Continuous (𝓕⁻ g) := by
    have : 𝓕⁻ g = fun x => 𝓕 g (-x) := funext (fourierInv_eq_neg g)
    rw [this]
    exact (continuous_fourier h1).comp continuous_neg
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (ft.symm (h2.toLp g))).locallyIntegrable (by norm_num)) hc.locallyIntegrable
    fun φ hφ hs => ?_
  have hs' : HasCompactSupport fun x => (φ x : ℂ) := hs.comp_left Complex.ofReal_zero
  set Φ : 𝓢(ℝ, ℂ) := hs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ) with hΦ
  have hΦa : ∀ x, Φ x = φ x := fun x => rfl
  have h3 := congrArg (fun T : 𝓢'(ℝ, ℂ) => T Φ)
    (Lp.fourierInv_toTemperedDistribution_eq (h2.toLp g))
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at h3
  have h4 : ∫ x, 𝓕⁻ Φ x • (h2.toLp g) x = ∫ x, 𝓕⁻ Φ x * g x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul]
  have h5 : ∫ x, 𝓕⁻ Φ x * g x = ∫ x, Φ x * 𝓕⁻ g x := by
    have hgn : Integrable fun x => g (-x) := h1.comp_neg
    have e1 : ∫ x, 𝓕⁻ Φ x * g x = ∫ x, 𝓕 Φ x * g (-x) := by
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only
      rw [SchwartzMap.fourierInv_coe, fourierInv_eq_neg, neg_neg, SchwartzMap.fourier_coe]
    rw [e1, integral_fourier_mul Φ hgn]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [fourierInv_eq_neg]
    congr 1
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp
  rw [h4, h5] at h3
  simp only [hΦa] at h3
  simp only [← Complex.coe_smul]
  exact h3.symm

/-! ### The normalization of the paper -/

/-- The dilation `h ↦ (2π)^{-1/2} h(ξ/2π)`. -/
lemma wcov_dil : WCov (volume : Measure ℝ) volume (fun ξ => (2 * Real.pi)⁻¹ * ξ)
    (fun η => 2 * Real.pi * η) (fun _ => √((2 * Real.pi)⁻¹)) where
  mφ := by fun_prop
  mψ := by fun_prop
  mw := by fun_prop
  pos _ := by positivity
  left t := by field_simp
  right := .of_forall fun y => by field_simp
  lint g hg := by
    have hp : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    have h1 := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ)
      (f := fun ξ : ℝ => (2 * Real.pi)⁻¹ * ξ) (f' := fun _ => (2 * Real.pi)⁻¹) MeasurableSet.univ
      (fun x _ => by
        have := ((hasDerivAt_id' x).const_mul (2 * Real.pi)⁻¹).hasDerivWithinAt (s := univ)
        rwa [mul_one] at this)
      (fun x _ y _ h => mul_left_cancel₀ hp.ne' h) g
    have h2 : (fun ξ : ℝ => (2 * Real.pi)⁻¹ * ξ) '' univ = univ :=
      image_univ_of_surjective fun y => ⟨2 * Real.pi * y, by field_simp⟩
    rw [h2, setLIntegral_univ, setLIntegral_univ] at h1
    rw [h1]
    simp only [abs_of_pos hp, Real.sq_sqrt hp.le]

/-- The Fourier transform on `L²(ℝ)` in the normalization of the paper,
`(𝓕 g)(ξ) = (2π)^{-1/2} ∫ g(t) e^{-iξt} dt`; see `fou_toLp_ae`. -/
noncomputable def fou : L2R ≃ₗᵢ[ℂ] L2R := ft.trans wcov_dil.unitary

lemma sqrt_two_pi_inv : √((2 * Real.pi)⁻¹) = 1 / √(2 * Real.pi) := by
  rw [Real.sqrt_inv, one_div]

lemma fourier_scaled (g : ℝ → ℂ) (ξ : ℝ) :
    𝓕 g ((2 * Real.pi)⁻¹ * ξ) = ∫ t : ℝ, g t * Complex.exp (-(ξ * t) * Complex.I) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp
  field_simp

/-- For `g ∈ L¹ ∩ L²` the transform `fou` is `(2π)^{-1/2} ∫ g(t) e^{-iξt} dt`. -/
theorem fou_toLp_ae {g : ℝ → ℂ} (h1 : Integrable g) (h2 : MemLp g 2 volume) :
    fou (h2.toLp g) =ᵐ[volume] fun ξ =>
      ((1 / √(2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, g t * Complex.exp (-(ξ * t) * Complex.I) := by
  have h3 := wcov_dil.unitary_ae (ft (h2.toLp g))
  refine (show fou (h2.toLp g) =ᵐ[volume] _ from h3).trans ?_
  filter_upwards [wcov_dil.ae_comp (ft_toLp_ae h1 h2)] with ξ h4
  rw [h4, fourier_scaled, sqrt_two_pi_inv]

end ThreeModels
