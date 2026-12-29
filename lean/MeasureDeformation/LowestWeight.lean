/-
"The Measure Deformation Bridge", Section 1.2: the symbol is the spectral density of the dilation
subgroup in the lowest-weight vector of the weight-`k` discrete series. This file treats the model
on holomorphic functions, for `k > 1`.

The space is `A²_k`, the holomorphic functions on the upper half-plane with
`∫ |F|² y^{k-2} dx dy < ∞`. The group acts by `F|_k γ`, the dilations by
`(F|_k δ_u)(τ) = e^{ku/2} F(e^u τ)`, and the vector is `v(τ) = (τ + i)^{-k}`.

* `lapT f τ = ∫_0^∞ s^{k-1} f(s) e^{iτs} ds` is the Laplace transform. `lapT_differentiableOn` says
  that it is holomorphic, `lapU` that up to the constant `lapC k` it is an isometry from
  `L²((0,∞), s^{k-1} ds)` to `L²(y^{k-2} dx dy)`, `lapT_dil` that it carries the dilations of the
  one model to those of the other, and `lapT_lapVec` that it carries `e^{-s}` to a multiple of `v`.
* `holVec_coefficient` is the matrix coefficient, and `holomorphic_spectral_measure` the statement
  on the spectral measure.

The weight of `v` under the rotations, and the fact that it is the lowest one, are in `KTypes.lean`.
The isometry is Plancherel's formula in `x`, for each `y`, and the integral
`∫_0^∞ y^{k-2} e^{-2ys} dy = Γ(k-1) (2s)^{1-k}`.
-/
import MeasureDeformation.Dilation
import MeasureDeformation.KTypes
import MeasureDeformation.WholeLine
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace MeasureDeformation

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal ComplexConjugate InnerProductSpace FourierTransform

variable {k : ℝ}

/-- The measure `y^{k-2} dx dy` on the upper half-plane. -/
noncomputable def halfMeasure (k : ℝ) : Measure ℂ :=
  (volume.restrict {τ : ℂ | 0 < τ.im}).withDensity fun τ => ENNReal.ofReal (τ.im ^ (k - 2))

lemma measurableSet_half : MeasurableSet {τ : ℂ | 0 < τ.im} :=
  measurableSet_lt measurable_const measurable_im

lemma ae_halfMeasure (k : ℝ) : ∀ᵐ τ ∂halfMeasure k, 0 < τ.im :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_half)

/-- `∫ F y^{k-2} dx dy` as an iterated integral. -/
lemma lintegral_half (k : ℝ) {F : ℂ → ℝ≥0∞}
    (hF : AEMeasurable F (volume.restrict {τ | 0 < τ.im})) :
    ∫⁻ τ, F τ ∂halfMeasure k = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (k - 2)) *
      ∫⁻ x : ℝ, F (x + y * I) := by
  have hE : MeasurePreserving measurableEquivRealProd.symm (volume : Measure (ℝ × ℝ)) volume :=
    volume_preserving_equiv_real_prod.symm
  have hm : Measurable fun τ : ℂ => ENNReal.ofReal (τ.im ^ (k - 2)) := by fun_prop
  have hs : measurableEquivRealProd.symm ⁻¹' {τ : ℂ | 0 < τ.im} = univ ×ˢ Ioi (0 : ℝ) := by
    ext p; simp [measurableEquivRealProd_symm_apply]
  have hr : MeasurePreserving measurableEquivRealProd.symm
      (((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)))
      (volume.restrict {τ : ℂ | 0 < τ.im}) := by
    rw [← hs]
    exact hE.restrict_preimage measurableSet_half
  have e : ∀ x y : ℝ, measurableEquivRealProd.symm (x, y) = x + y * I := fun x y => by
    rw [measurableEquivRealProd_symm_apply]; exact mk_eq_add_mul_I _ _
  have hF' : AEMeasurable (fun τ : ℂ => ENNReal.ofReal (τ.im ^ (k - 2)) * F τ)
      (volume.restrict {τ | 0 < τ.im}) := hm.aemeasurable.mul hF
  rw [halfMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (.of_forall fun τ => ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]
  have h1 := setLIntegral_prod_symm _ (hF'.comp_quasiMeasurePreserving hr.quasiMeasurePreserving)
  simp only [Function.comp_def] at h1
  rw [← hr.lintegral_comp_emb measurableEquivRealProd.symm.measurableEmbedding, h1]
  refine lintegral_congr fun y => ?_
  rw [Measure.restrict_univ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [e]; simp

/-! ### The Laplace transform -/

lemma integrableOn_lap_exp {r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => s ^ (k - 1) * Real.exp (-(r * s))) (Ioi 0) := by
  by_contra h
  have h3 := integral_lap_exp hk hr
  rw [integral_undef h] at h3
  exact (mul_pos (Real.Gamma_pos_of_pos hk) (Real.rpow_pos_of_pos hr _)).ne h3

lemma memLp_pow_exp (hk : 0 < k) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    MemLp (fun s : ℝ => s ^ n * Real.exp (-(a * s))) 2 (petersson (k + 1)) := by
  have hc : Continuous fun s : ℝ => s ^ n * Real.exp (-(a * s)) := by fun_prop
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable, petersson,
    integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (.of_forall fun _ => by simp)]
  have h2 := integrableOn_lap_exp (k := k + 2 * n) (r := 2 * a) (by positivity) (by positivity)
  refine IntegrableOn.congr_fun h2 (fun s hs => ?_) measurableSet_Ioi
  have hs : 0 < s := hs
  have h3 : s ^ (k + 2 * n - 1) = s ^ (k + 1 - 2) * (s ^ n) ^ 2 := by
    rw [← pow_mul, ← Real.rpow_natCast s (n * 2), ← Real.rpow_add hs]
    congr 1; push_cast; ring
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hs.le _), h3, mul_pow, ← Real.exp_nat_mul]
  have h4 : -(2 * a * s) = ((2 : ℕ) : ℝ) * -(a * s) := by push_cast; ring
  rw [h4]; ring

lemma ae_petersson_pos (k : ℝ) : ∀ᵐ s ∂petersson k, 0 < s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- The Laplace transform `(𝓛f)(τ) = ∫_0^∞ s^{k-1} f(s) e^{iτs} ds`. -/
noncomputable def lapT (k : ℝ) (f : ℝ → ℂ) (τ : ℂ) : ℂ :=
  ∫ s, exp (I * τ * s) * f s ∂petersson (k + 1)

lemma norm_exp_lap (τ : ℂ) (s : ℝ) : ‖exp (I * τ * s)‖ = Real.exp (-(τ.im * s)) := by
  rw [norm_exp]; congr 1; simp

lemma lapT_integrable (hk : 0 < k) {f : ℝ → ℂ} (hf : MemLp f 2 (petersson (k + 1))) {τ : ℂ}
    (hτ : 0 < τ.im) : Integrable (fun s : ℝ => exp (I * τ * s) * f s) (petersson (k + 1)) := by
  have h1 : MemLp (fun s : ℝ => exp (I * τ * s)) 2 (petersson (k + 1)) := by
    refine (memLp_pow_exp hk 0 hτ).of_le
      (by fun_prop : Continuous fun s : ℝ => exp (I * τ * s)).aestronglyMeasurable
      (.of_forall fun s => ?_)
    rw [norm_exp_lap, pow_zero, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact h1.integrable_mul hf

/-- The Laplace transform of a function in `L²((0,∞), s^{k-1} ds)` is holomorphic. -/
theorem lapT_differentiableOn (hk : 0 < k) {f : ℝ → ℂ} (hf : MemLp f 2 (petersson (k + 1))) :
    DifferentiableOn ℂ (lapT k f) {τ | 0 < τ.im} := by
  intro τ hτ
  have hτ : 0 < τ.im := hτ
  have ha : 0 < τ.im / 2 := by positivity
  have hs : {z : ℂ | τ.im / 2 < z.im} ∈ 𝓝 τ :=
    (isOpen_lt continuous_const continuous_im).mem_nhds (by simp only [mem_ofPred_eq]; linarith)
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := petersson (k + 1))
    (F := fun (z : ℂ) (s : ℝ) => exp (I * z * s) * f s)
    (F' := fun (z : ℂ) (s : ℝ) => I * s * exp (I * z * s) * f s)
    (bound := fun s => ‖s ^ 1 * Real.exp (-(τ.im / 2 * s))‖ * ‖f s‖) hs
    (.of_forall fun z => (by fun_prop :
      Continuous fun s : ℝ => exp (I * z * s)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (lapT_integrable hk hf hτ)
    ((by fun_prop : Continuous fun s : ℝ => I * s * exp (I * τ * s)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) ?_
    ((memLp_pow_exp hk 1 ha).norm.integrable_mul hf.norm) ?_
  · exact h1.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_petersson_pos (k + 1)] with s hs z hz
    have hz : τ.im / 2 < z.im := hz
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_exp_lap, norm_mul, norm_real, pow_one,
      Real.norm_of_nonneg (Real.exp_pos (-(τ.im / 2 * s))).le]
    gcongr
  · refine .of_forall fun s z _ => ?_
    have h2 : HasDerivAt (fun z : ℂ => I * z * s) (I * s) z := by
      simpa using ((hasDerivAt_id z).const_mul I).mul_const (s : ℂ)
    exact (h2.cexp.mul_const (f s)).congr_deriv (by ring)

/-! ### The norm -/

/-- The function whose Fourier transform is `x ↦ (𝓛f)(x + iy)`. -/
noncomputable def lapG (k y : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  (Ioi 0).indicator fun s => ((s ^ (k - 1) * Real.exp (-(y * s)) : ℝ) : ℂ) * f s

lemma lapT_eq_fourier (y : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    lapT k f (x + y * I) = 𝓕 (lapG k y f) (-(2 * Real.pi)⁻¹ * x) := by
  rw [Real.fourier_real_eq_integral_exp_smul, lapT, integral_lap, ← integral_indicator
    measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [lapG, indicator]
  split_ifs with hs
  · have h1 : I * (x + y * I) * s = ((-2 * Real.pi * s * (-(2 * Real.pi)⁻¹ * x) : ℝ) : ℂ) * I +
        ((-(y * s) : ℝ) : ℂ) := by
      have h2 : -2 * Real.pi * s * (-(2 * Real.pi)⁻¹ * x) = s * x := by
        field_simp
      rw [h2]; push_cast; linear_combination (y * s : ℂ) * I_sq
    rw [h1, exp_add, ← ofReal_exp, smul_eq_mul]
    push_cast; ring
  · simp

/-- `s^{k-1} e^{-2ys}` is bounded, for `k > 1`. -/
lemma rpow_mul_exp_le (hk : 1 < k) {y s : ℝ} (hy : 0 < y) (hs : 0 < s) :
    s ^ (k - 1) * Real.exp (-(2 * y * s)) ≤ ((k - 1) / (2 * y)) ^ (k - 1) := by
  have hk' : 0 < k - 1 := by linarith
  have h1 : s ≤ (k - 1) / (2 * y) * Real.exp (2 * y * s / (k - 1)) := by
    have h2 : 2 * y * s / (k - 1) ≤ Real.exp (2 * y * s / (k - 1)) := by
      linarith [Real.add_one_le_exp (2 * y * s / (k - 1))]
    calc s = (k - 1) / (2 * y) * (2 * y * s / (k - 1)) := by field_simp
      _ ≤ _ := by gcongr
  have h3 := Real.rpow_le_rpow hs.le h1 hk'.le
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    div_mul_cancel₀ _ hk'.ne'] at h3
  calc _ ≤ ((k - 1) / (2 * y)) ^ (k - 1) * Real.exp (2 * y * s) * Real.exp (-(2 * y * s)) := by
        gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma integrable_petersson_iff {f : ℝ → ℂ} : Integrable f (petersson (k + 1)) ↔
    IntegrableOn (fun s : ℝ => ((s ^ (k - 1) : ℝ) : ℂ) * f s) (Ioi 0) := by
  rw [petersson, integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (.of_forall fun _ => by simp)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (mem_Ioi.1 hs).le _), real_smul]
  congr 3; ring

lemma integrable_lapG (hk : 0 < k) {f : ℝ → ℂ} (hf : MemLp f 2 (petersson (k + 1))) {y : ℝ}
    (hy : 0 < y) : Integrable (lapG k y f) := by
  have h1 := lapT_integrable hk hf (τ := y * I) (by simpa using hy)
  rw [integrable_petersson_iff] at h1
  refine (integrable_indicator_iff measurableSet_Ioi).2 (h1.congr_fun (fun s _ => ?_)
    measurableSet_Ioi)
  have h2 : I * (y * I) * s = ((-(y * s) : ℝ) : ℂ) := by
    push_cast; linear_combination (y * s : ℂ) * I_sq
  simp only
  rw [h2, ← ofReal_exp]; push_cast; ring

lemma lintegral_petersson_eq (F : ℝ → ℝ≥0∞) : ∫⁻ s, F s ∂petersson (k + 1) =
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (k - 1)) * F s := by
  rw [petersson, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (.of_forall fun τ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun s => ?_
  rw [Pi.mul_apply, show k + 1 - 2 = k - 1 by ring]

lemma lintegral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ s, ‖f s‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa using h

lemma enorm_lapG_sq (y : ℝ) (f : ℝ → ℂ) : ∫⁻ s, ‖lapG k y f s‖ₑ ^ 2 =
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (k - 1)) * ‖f s‖ₑ ^ 2 *
      ENNReal.ofReal (s ^ (k - 1) * Real.exp (-(2 * s * y))) := by
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun s => ?_
  simp only [lapG, indicator]
  split_ifs with hs
  · have h1 : 0 ≤ s ^ (k - 1) := Real.rpow_nonneg (mem_Ioi.1 hs).le _
    have h2 : 0 ≤ s ^ (k - 1) * Real.exp (-(y * s)) := by positivity
    rw [enorm_mul, mul_pow, ← ofReal_norm, norm_real, Real.norm_of_nonneg h2,
      ← ENNReal.ofReal_pow (by positivity), mul_right_comm, ← ENNReal.ofReal_mul h1]
    congr 2
    rw [mul_pow, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * -(y * s) = -(2 * s * y) := by push_cast; ring
    rw [this]; ring
  · simp

lemma memLp_lapG (hk : 1 < k) {f : ℝ → ℂ} (hf : MemLp f 2 (petersson (k + 1))) {y : ℝ}
    (hy : 0 < y) : MemLp (lapG k y f) 2 volume := by
  have hi := integrable_lapG (by linarith) hf hy
  rw [memLp_iff]
  have h1 : ∫⁻ s, ‖lapG k y f s‖ₑ ^ 2 ≤ (∫⁻ s, ‖f s‖ₑ ^ 2 ∂petersson (k + 1)) *
      ENNReal.ofReal (((k - 1) / (2 * y)) ^ (k - 1)) := by
    rw [enorm_lapG_sq, lintegral_petersson_eq, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
    gcongr
    have h2 := rpow_mul_exp_le hk hy hs
    rwa [mul_right_comm] at h2
  rw [← lintegral_sq hf.aestronglyMeasurable, ← lintegral_sq hi.aestronglyMeasurable] at h1
  have h2 : eLpNorm (lapG k y f) 2 volume ^ 2 < ∞ := h1.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hf.eLpNorm_lt_top) ENNReal.ofReal_lt_top)
  exact (ENNReal.pow_lt_top_iff.1 h2).resolve_right two_ne_zero

lemma lintegral_comp_mul {a : ℝ} (ha : a ≠ 0) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x, F (a * x) = ENNReal.ofReal |a⁻¹| * ∫⁻ x, F x := by
  have h : MeasurableEmbedding fun x : ℝ => a * x :=
    (Homeomorph.mulLeft₀ a ha).measurableEmbedding
  rw [← h.lintegral_map (μ := volume), Real.map_volume_mul_left ha, lintegral_smul_measure,
    smul_eq_mul]

/-- Plancherel's formula on the line of height `y`. -/
lemma lintegral_line (hk : 1 < k) {f : ℝ → ℂ} (hf : MemLp f 2 (petersson (k + 1))) {y : ℝ}
    (hy : 0 < y) : ∫⁻ x : ℝ, ‖lapT k f (x + y * I)‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s, ‖lapG k y f s‖ₑ ^ 2 := by
  have h1 := integrable_lapG (by linarith) hf hy
  have h2 := memLp_lapG hk hf hy
  have h3 : eLpNorm (𝓕 (lapG k y f)) 2 volume = eLpNorm (lapG k y f) 2 volume := by
    rw [← eLpNorm_congr_ae (ft_of_integrable h1 h2), ← Lp.enorm_def, ← Lp.enorm_toLp h2]
    exact congrArg ENNReal.ofNNReal (ft.nnnorm_map _)
  have h4 : AEStronglyMeasurable (𝓕 (lapG k y f)) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) h1).aestronglyMeasurable
  simp_rw [lapT_eq_fourier]
  rw [lintegral_comp_mul (by simp [Real.pi_ne_zero]) fun x => ‖𝓕 (lapG k y f) x‖ₑ ^ 2,
    ← lintegral_sq h4, h3, lintegral_sq h1.aestronglyMeasurable, inv_neg, inv_inv, abs_neg,
    abs_of_pos (by positivity)]

/-- The constant `2π Γ(k-1) 2^{1-k}`. -/
noncomputable def lapC (k : ℝ) : ℝ := 2 * Real.pi * (Real.Gamma (k - 1) * 2 ^ (1 - k))

lemma lapC_pos (hk : 1 < k) : 0 < lapC k := by
  have := Real.Gamma_pos_of_pos (show 0 < k - 1 by linarith)
  unfold lapC; positivity

/-- **The Laplace transform is an isometry**, up to a constant:
`∫ |𝓛f|² y^{k-2} dx dy = 2π Γ(k-1) 2^{1-k} ∫_0^∞ |f|² s^{k-1} ds` for `k > 1`. -/
theorem lintegral_lapT (hk : 1 < k) {f : ℝ → ℂ} (hm : Measurable f)
    (hf : MemLp f 2 (petersson (k + 1))) : ∫⁻ τ, ‖lapT k f τ‖ₑ ^ 2 ∂halfMeasure k =
      ENNReal.ofReal (lapC k) * ∫⁻ s, ‖f s‖ₑ ^ 2 ∂petersson (k + 1) := by
  have h0 : AEMeasurable (fun τ => ‖lapT k f τ‖ₑ ^ 2) (volume.restrict {τ : ℂ | 0 < τ.im}) :=
    ((lapT_differentiableOn (by linarith) hf).continuousOn.aestronglyMeasurable
      measurableSet_half).enorm.pow_const 2
  have hF : ∀ s : ℝ, 0 < s → ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (k - 2)) *
      ENNReal.ofReal (s ^ (k - 1) * Real.exp (-(2 * s * y))) =
      ENNReal.ofReal (Real.Gamma (k - 1) * 2 ^ (1 - k)) := fun s hs => by
    have h1 := integrableOn_lap_exp (k := k - 1) (r := 2 * s) (by linarith) (by positivity)
    have h2 := integral_lap_exp (k := k - 1) (r := 2 * s) (by linarith) (by positivity)
    rw [show k - 1 - 1 = k - 2 by ring] at h1 h2
    have h3 : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (y ^ (k - 2)) *
        ENNReal.ofReal (s ^ (k - 1) * Real.exp (-(2 * s * y))) =
        ENNReal.ofReal (s ^ (k - 1)) * ENNReal.ofReal (y ^ (k - 2) * Real.exp (-(2 * s * y))) :=
      fun y hy => by
        have hy : 0 < y := hy
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi h3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal h1 ?_, h2, ← ENNReal.ofReal_mul (by positivity)]
    · congr 1
      rw [Real.mul_rpow two_pos.le hs.le, neg_sub]
      have : s ^ (k - 1) * s ^ (1 - k) = 1 := by
        rw [← Real.rpow_add hs]; simp
      linear_combination (Real.Gamma (k - 1) * 2 ^ (1 - k)) * this
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy : 0 < y := hy
      simp only [Pi.zero_apply]
      positivity
  calc ∫⁻ τ, ‖lapT k f τ‖ₑ ^ 2 ∂halfMeasure k
      = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (y ^ (k - 2)) * (ENNReal.ofReal (s ^ (k - 1)) * ‖f s‖ₑ ^ 2 *
            ENNReal.ofReal (s ^ (k - 1) * Real.exp (-(2 * s * y)))) := by
        rw [lintegral_half k h0]
        refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        rw [lintegral_line hk hf hy, enorm_lapG_sq, mul_left_comm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (y ^ (k - 2)) * (ENNReal.ofReal (s ^ (k - 1)) * ‖f s‖ₑ ^ 2 *
            ENNReal.ofReal (s ^ (k - 1) * Real.exp (-(2 * s * y)))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
        refine Measurable.aemeasurable ?_
        simp only [Function.uncurry_def]
        fun_prop
    _ = _ := by
        have hC : ENNReal.ofReal (lapC k) = ENNReal.ofReal (2 * Real.pi) *
          ENNReal.ofReal (Real.Gamma (k - 1) * 2 ^ (1 - k)) := ENNReal.ofReal_mul (by positivity)
        rw [hC, mul_assoc, lintegral_petersson_eq,
          ← lintegral_const_mul' (ENNReal.ofReal (Real.Gamma (k - 1) * 2 ^ (1 - k))) _
            ENNReal.ofReal_ne_top]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        simp_rw [mul_left_comm (ENNReal.ofReal (_ ^ (k - 2)))]
        rw [lintegral_const_mul, hF s hs, mul_comm]
        fun_prop

lemma aestronglyMeasurable_lapT (hk : 1 < k) {f : ℝ → ℂ} (hf : MemLp f 2 (petersson (k + 1))) :
    AEStronglyMeasurable (lapT k f) (halfMeasure k) :=
  ((lapT_differentiableOn (by linarith) hf).continuousOn.aestronglyMeasurable
    measurableSet_half).mono_ac (withDensity_absolutelyContinuous _ _)

lemma eLpNorm_lapT (hk : 1 < k) (f : LapSpace k) : eLpNorm (lapT k f) 2 (halfMeasure k) ^ 2 =
    ENNReal.ofReal (lapC k) * ‖f‖ₑ ^ 2 := by
  rw [lintegral_sq (aestronglyMeasurable_lapT hk (Lp.memLp f)),
    lintegral_lapT hk (Lp.stronglyMeasurable f).measurable (Lp.memLp f), Lp.enorm_def,
    lintegral_sq (Lp.aestronglyMeasurable f)]

lemma memLp_lapT (hk : 1 < k) (f : LapSpace k) : MemLp (lapT k f) 2 (halfMeasure k) := by
  rw [memLp_iff]
  have h : eLpNorm (lapT k f) 2 (halfMeasure k) ^ 2 < ∞ := by
    rw [eLpNorm_lapT hk]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top enorm_lt_top)
  exact (ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero

/-- The Laplace transform, divided by the square root of `lapC k`, as an isometry from
`L²((0,∞), s^{k-1} ds)` to `L²(y^{k-2} dx dy)`. -/
noncomputable def lapU (hk : 1 < k) : LapSpace k →ₗᵢ[ℂ] Lp ℂ 2 (halfMeasure k) where
  toFun f := (((√(lapC k))⁻¹ : ℝ) : ℂ) • (memLp_lapT hk f).toLp _
  map_add' f g := by
    rw [← smul_add, ← MemLp.toLp_add]
    congr 1
    rw [MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_halfMeasure k] with τ hτ
    have hk0 : 0 < k := by linarith
    rw [Pi.add_apply, lapT, lapT, lapT, ← integral_add (lapT_integrable hk0 (Lp.memLp f) hτ)
      (lapT_integrable hk0 (Lp.memLp g) hτ)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with s hs
    rw [hs, Pi.add_apply]; ring
  map_smul' c f := by
    have h : (memLp_lapT hk (c • f)).toLp _ = c • (memLp_lapT hk f).toLp _ := by
      rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
      refine .of_forall fun τ => ?_
      rw [Pi.smul_apply, lapT, lapT, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c f] with s hs
      rw [hs, Pi.smul_apply, smul_eq_mul]; ring
    rw [RingHom.id_apply, smul_comm c, h]
  norm_map' f := by
    have h0 := lapC_pos hk
    have h1 : ‖(memLp_lapT hk f).toLp _‖ ^ 2 = lapC k * ‖f‖ ^ 2 := by
      have h2 := congrArg ENNReal.toReal (eLpNorm_lapT hk f)
      rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0.le, ENNReal.toReal_pow,
        toReal_enorm] at h2
      rw [Lp.norm_toLp, h2]
    change ‖(((√(lapC k))⁻¹ : ℝ) : ℂ) • (memLp_lapT hk f).toLp _‖ = ‖f‖
    rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
    refine (sq_eq_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    rw [mul_pow, h1, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel_left₀ h0.ne']

/-- The Laplace transform preserves inner products, up to the constant `lapC k`. -/
theorem inner_lapT (hk : 1 < k) (f g : LapSpace k) :
    ∫ τ, conj (lapT k f τ) * lapT k g τ ∂halfMeasure k = (lapC k : ℂ) * ⟪f, g⟫_ℂ := by
  have h0 := lapC_pos hk
  have h1 := (lapU hk).inner_map_map f g
  have h2 : ⟪lapU hk f, lapU hk g⟫_ℂ = (((lapC k)⁻¹ : ℝ) : ℂ) *
      ∫ τ, conj (lapT k f τ) * lapT k g τ ∂halfMeasure k := by
    change ⟪(((√(lapC k))⁻¹ : ℝ) : ℂ) • (memLp_lapT hk f).toLp _,
      (((√(lapC k))⁻¹ : ℝ) : ℂ) • (memLp_lapT hk g).toLp _⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, conj_ofReal, ← mul_assoc, ← ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt h0.le, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(memLp_lapT hk f).coeFn_toLp, (memLp_lapT hk g).coeFn_toLp] with τ h3 h4
    rw [h3, h4, RCLike.inner_apply, mul_comm]
  rw [← h1, h2, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ h0.ne', ofReal_one, one_mul]

/-! ### The dilations and the vector -/

/-- The dilation `δ_u = diag(e^{u/2}, e^{-u/2})`. -/
noncomputable def SL2.dia (u : ℝ) : SL2 :=
  ⟨Real.exp (u / 2), 0, 0, Real.exp (-(u / 2)), by rw [← Real.exp_add]; simp⟩

/-- `(F|_k δ_u)(τ) = e^{ku/2} F(e^u τ)`. -/
lemma slash_dia (k u : ℝ) (F : ℂ → ℂ) (τ : ℂ) :
    slash k (SL2.dia u) F τ = (Real.exp (k * u / 2) : ℂ) * F ((Real.exp u : ℂ) * τ) := by
  have h1 : (SL2.dia u).den τ = (Real.exp (-(u / 2)) : ℂ) := by simp [SL2.den, SL2.dia]
  have h2 : (SL2.dia u).act τ = (Real.exp u : ℂ) * τ := by
    rw [SL2.act, h1, div_eq_iff (ofReal_ne_zero.2 (Real.exp_pos _).ne')]
    have h3 : (Real.exp (u / 2) : ℂ) = (Real.exp u : ℂ) * (Real.exp (-(u / 2)) : ℂ) := by
      rw [← ofReal_mul, ← Real.exp_add]; congr 2; ring
    simp only [SL2.dia, ofReal_zero, add_zero]
    rw [h3]; ring
  rw [slash, h1, h2, ← ofReal_neg, ← ofReal_cpow (Real.exp_pos _).le, ← Real.exp_mul]
  congr 3; ring

/-- The Laplace transform carries the dilation `π(u)` of the Laplace model to the action of
`δ_{-u}`: `𝓛(π(u) f) = (𝓛f)|_k δ_{-u}`. -/
theorem lapT_dil (k u : ℝ) (f : LapSpace k) (τ : ℂ) :
    lapT k (dil k u f) τ = slash k (SL2.dia (-u)) (lapT k f) τ := by
  have h1 : lapT k (dil k u f) τ = ∫ s, exp (I * τ * s) *
      ((Real.exp (k * u / 2) : ℂ) * f (Real.exp u * s)) ∂petersson (k + 1) := by
    refine integral_congr_ae ?_
    filter_upwards [dil_apply k u f] with s hs
    rw [hs]
  rw [h1, slash_dia, lapT, integral_petersson, integral_petersson, ← integral_const_mul,
    ← integral_add_right_eq_self _ (-u)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h2 : Real.exp u * Real.exp (t + -u) = Real.exp t := by rw [← Real.exp_add]; congr 1; ring
  have h3 : I * τ * (Real.exp (t + -u) : ℂ) = I * ((Real.exp (-u) : ℂ) * τ) * (Real.exp t : ℂ) := by
    rw [Real.exp_add]; push_cast; ring
  have h4 : Real.exp ((k + 1 - 1) * (t + -u)) * Real.exp (k * u / 2) =
      Real.exp (k * -u / 2) * Real.exp ((k + 1 - 1) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp only [real_smul]
  rw [h2, h3]
  have h5 := congrArg ofReal h4
  rw [ofReal_mul, ofReal_mul] at h5
  linear_combination (exp (I * ((Real.exp (-u) : ℂ) * τ) * (Real.exp t : ℂ)) *
    (f : ℝ → ℂ) (Real.exp t)) * h5

/-- **The Laplace transform of `e^{-s}`** is a multiple of `v(τ) = (τ + i)^{-k}`:
`∫_0^∞ s^{k-1} e^{-s} e^{iτs} ds = Γ(k) e^{iπk/2} (τ + i)^{-k}`. -/
theorem lapT_lapVec (hk : 0 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    lapT k (lapVec hk) τ = (Real.Gamma k : ℂ) * exp (Real.pi / 2 * k * I) * holVec k τ := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const continuous_im
  have h1 : AnalyticOnNhd ℂ (lapT k (lapVec hk)) {τ | 0 < τ.im} :=
    (lapT_differentiableOn hk (Lp.memLp _)).analyticOnNhd hU
  have h2 : AnalyticOnNhd ℂ
      (fun τ => (Real.Gamma k : ℂ) * exp (Real.pi / 2 * k * I) * holVec k τ) {τ | 0 < τ.im} := by
    refine DifferentiableOn.analyticOnNhd (fun τ hτ => ?_) hU
    exact ((((hasDerivAt_id τ).add_const I).cpow_const (c := (-k : ℂ))
      (add_I_mem hτ)).differentiableAt.const_mul _).differentiableWithinAt
  have h3 : ∀ y : ℝ, 0 < y → lapT k (lapVec hk) (y * I) =
      (Real.Gamma k : ℂ) * exp (Real.pi / 2 * k * I) * holVec k (y * I) := fun y hy => by
    have h4 : lapT k (lapVec hk) (y * I) =
        ∫ s, ((Real.exp (-((1 + y) * s)) : ℝ) : ℂ) ∂petersson (k + 1) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_lapVec hk).coeFn_toLp] with s hs
      have h5 : I * (y * I) * s = ((-(y * s) : ℝ) : ℂ) := by
        push_cast; linear_combination (y * s : ℂ) * I_sq
      rw [lapVec, hs, h5, ← ofReal_exp, ← ofReal_mul, ← Real.exp_add]
      congr 2; ring
    rw [h4, integral_lap]
    have h6 : ∫ s in Ioi (0 : ℝ), ((s ^ (k - 1) : ℝ) : ℂ) *
        ((Real.exp (-((1 + y) * s)) : ℝ) : ℂ) = ((∫ s in Ioi (0 : ℝ), s ^ (k - 1) *
          Real.exp (-((1 + y) * s)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ => (ofReal_mul _ _).symm
    have h7 : (y * I + I : ℂ) = ((1 + y : ℝ) : ℂ) * I := by push_cast; ring
    have h8 : (0 : ℝ) < 1 + y := by positivity
    have h9 : (((1 + y : ℝ) : ℂ) * I) ^ (-k : ℂ) =
        (((1 + y) ^ (-k) : ℝ) : ℂ) * exp (-(Real.pi / 2 * k * I)) := by
      rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 h8.ne') I_ne_zero),
        log_ofReal_mul h8 I_ne_zero, log_I, Real.rpow_def_of_pos h8, ofReal_exp, ← exp_add]
      congr 1; push_cast; ring
    rw [h6, integral_lap_exp hk h8, holVec, h7, h9, exp_neg, ofReal_mul]
    have h10 := exp_ne_zero (Real.pi / 2 * k * I)
    field_simp
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 isPreconnected_im_pos
    (show (0 : ℝ) < I.im by simp) ?_ hτ
  have h4 : Tendsto (fun y : ℝ => (y * I : ℂ)) (𝓝[≠] 1) (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun y : ℝ => (y * I : ℂ) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy h5
      refine hy ?_
      have h6 := congrArg im h5
      simpa using h6
  refine h4.frequently (Eventually.frequently ?_)
  filter_upwards [(lt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds] with y hy
  exact h3 y hy

/-- **The matrix coefficient of the dilations in the vector `v(τ) = (τ + i)^{-k}`**, for `k > 1`:
`∫ conj(v) v|_k δ_u y^{k-2} dx dy = 4π/((k-1) 4^k) cosh(u/2)^{-k}`. -/
theorem holVec_coefficient (hk : 1 < k) (u : ℝ) :
    ∫ τ, conj (holVec k τ) * slash k (SL2.dia u) (holVec k) τ ∂halfMeasure k =
      ((4 * Real.pi / ((k - 1) * 4 ^ k) * Real.cosh (u / 2) ^ (-k) : ℝ) : ℂ) := by
  have hk0 : 0 < k := by linarith
  have hG := Real.Gamma_pos_of_pos hk0
  have h1 := inner_lapT hk (lapVec hk0) (dil k (-u) (lapVec hk0))
  rw [inner_dil_lapVec] at h1
  have h2 : ∫ τ, conj (lapT k (lapVec hk0) τ) * lapT k (dil k (-u) (lapVec hk0)) τ
      ∂halfMeasure k = ((Real.Gamma k ^ 2 : ℝ) : ℂ) *
        ∫ τ, conj (holVec k τ) * slash k (SL2.dia u) (holVec k) τ ∂halfMeasure k := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_halfMeasure k] with τ hτ
    have hτ' : 0 < ((Real.exp u : ℂ) * τ).im := by
      rw [im_ofReal_mul]; positivity
    rw [lapT_dil, neg_neg, slash_dia, slash_dia, lapT_lapVec hk0 hτ, lapT_lapVec hk0 hτ', map_mul,
      map_mul, conj_ofReal, ← exp_conj]
    have h3 : exp (conj (Real.pi / 2 * k * I : ℂ)) * exp (Real.pi / 2 * k * I) = 1 := by
      rw [← exp_add, ← exp_zero]; congr 1
      rw [map_mul, map_mul, conj_I, conj_ofReal, show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by
        push_cast; rfl, conj_ofReal]
      ring
    rw [ofReal_pow]
    linear_combination ((Real.Gamma k : ℂ) ^ 2 * conj (holVec k τ) * (Real.exp (k * u / 2) : ℂ) *
      holVec k ((Real.exp u : ℂ) * τ)) * h3
  rw [h2] at h1
  refine mul_left_cancel₀ (ofReal_ne_zero.2 (pow_pos hG 2).ne') ?_
  rw [h1, ← ofReal_mul, ← ofReal_mul, neg_div, Real.cosh_neg,
    Real.mul_rpow two_pos.le (Real.cosh_pos _).le, lapC]
  congr 1
  have h4 : Real.Gamma k = (k - 1) * Real.Gamma (k - 1) := by
    rw [← Real.Gamma_add_one (by linarith), sub_add_cancel]
  have h5 : (2 : ℝ) ^ (1 - k) * 2 ^ (-k) * 4 ^ k = 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow two_pos.le two_pos.le,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show 1 - k + -k + (k + k) = 1 by ring, Real.rpow_one]
  have h6 : (4 : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h7 : k - 1 ≠ 0 := by linarith
  field_simp
  linear_combination 2 * (k - 1) * Real.Gamma (k - 1) * h5 - 4 * h4

/-- **Section 1.2: the symbol is the spectral density of the dilations in the lowest-weight
vector**, in the model `A²_k` on holomorphic functions, for `k > 1`. A finite measure `μ` satisfies
`⟨v, v|_k δ_u⟩ = ‖v‖² ∫ e^{iuξ} dμ(ξ)` for all `u`, where `v(τ) = (τ + i)^{-k}` and the inner
product is that of `L²(y^{k-2} dx dy)`, if and only if `μ = (2^k/2π) σ̂(ξ) dξ` with
`σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)`. -/
theorem holomorphic_spectral_measure (hk : 1 < k) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∀ u : ℝ, ∫ τ, conj (holVec k τ) * slash k (SL2.dia u) (holVec k) τ ∂halfMeasure k =
      ((∫ τ, ‖holVec k τ‖ ^ 2 ∂halfMeasure k : ℝ) : ℂ) * ∫ ξ, exp (u * ξ * I) ∂μ) ↔
      μ = dilMeasure k := by
  rw [← dilation_spectral_measure (by linarith) μ]
  have h0 : 0 < 4 * Real.pi / ((k - 1) * 4 ^ k) := by
    have : 0 < k - 1 := by linarith
    positivity
  have h1 : ((∫ τ, ‖holVec k τ‖ ^ 2 ∂halfMeasure k : ℝ) : ℂ) =
      ((4 * Real.pi / ((k - 1) * 4 ^ k) : ℝ) : ℂ) := by
    have h2 := holVec_coefficient hk 0
    rw [zero_div, Real.cosh_zero, Real.one_rpow, mul_one] at h2
    rw [← h2, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun τ => ?_)
    simp only
    rw [slash_dia, mul_zero, zero_div, Real.exp_zero, ofReal_one, one_mul, one_mul, conj_mul']
    push_cast; rfl
  refine forall_congr' fun u => ?_
  rw [holVec_coefficient hk, h1, ofReal_mul, mul_right_inj' (ofReal_ne_zero.2 h0.ne'), eq_comm]

end MeasureDeformation
