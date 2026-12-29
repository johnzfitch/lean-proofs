/-
"Reading the Residual", equation (18): twice the Kullback-Leibler divergence between two centered
Gaussian laws with positive definite covariances `M` and `K` is the log-determinant (Burg)
divergence `tr(K⁻¹M) - log det(K⁻¹M) - d`. The divergence vanishes only for `M = K`, so a nonzero
odd part of `M` keeps it positive for every even `K` (Section 4.3).

The divergence does not change under an invertible linear map, so `K` is reduced to the identity.
The density of the image of the standard Gaussian law under an invertible matrix `C` is found from
the density with respect to Lebesgue measure.
-/
import ReadingTheResidual.Gauge
import ReadingTheResidual.MovingAverage
import ReadingTheResidual.Parity
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace ReadingTheResidual

open Matrix MeasureTheory ProbabilityTheory InformationTheory
open scoped MatrixOrder ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standard Gaussian law on `ι → ℝ`. -/
noncomputable abbrev stdPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- The Lebesgue density of the standard Gaussian law. -/
noncomputable def stdDensity (x : ι → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 1 (x i)

omit [DecidableEq ι] in
lemma stdDensity_eq (x : ι → ℝ) :
    stdDensity x = (√(2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-(x ⬝ᵥ x) / 2) := by
  simp only [stdDensity, gaussianPDFReal, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← Real.exp_sum]
  congr 2
  · simp
  · rw [← Finset.sum_div, dotProduct]
    simp [sq]

omit [DecidableEq ι] in
lemma stdDensity_pos (x : ι → ℝ) : 0 < stdDensity x :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero

omit [DecidableEq ι] in
lemma measurable_stdDensity : Measurable (stdDensity : (ι → ℝ) → ℝ) :=
  Finset.measurable_fun_prod _ fun i _ =>
    (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)

omit [DecidableEq ι] in
lemma stdPi_eq_withDensity :
    stdPi ι = volume.withDensity fun x => ENNReal.ofReal (stdDensity x) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  simp only [stdDensity]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod fun i => (integrable_gaussianPDFReal 0 1).restrict)
    (ae_of_all _ fun x => (stdDensity_pos x).le),
    integral_fintype_prod_eq_prod fun _ x => gaussianPDFReal 0 1 x,
    ENNReal.ofReal_prod_of_nonneg fun i _ =>
      integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero _).symm

/-- The density of the law of `C x`, `x` standard Gaussian, with respect to the law of `x`. -/
noncomputable def imageDensity (C : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  |C.det|⁻¹ * Real.exp (x ⬝ᵥ x / 2 - (C⁻¹ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ x) / 2)

lemma measurable_imageDensity (C : Matrix ι ι ℝ) : Measurable (imageDensity C) := by
  have h : Continuous (imageDensity C) := by unfold imageDensity; fun_prop
  exact h.measurable

lemma map_stdPi_eq_withDensity {C : Matrix ι ι ℝ} (hC : C.det ≠ 0) :
    (stdPi ι).map (fun x => C *ᵥ x) =
      (stdPi ι).withDensity fun x => ENNReal.ofReal (imageDensity C x) := by
  have hm : Measurable fun x : ι → ℝ => C *ᵥ x := by
    have : Continuous fun x : ι → ℝ => C *ᵥ x := by fun_prop
    exact this.measurable
  have hm' : Measurable fun x : ι → ℝ => C⁻¹ *ᵥ x := by
    have : Continuous fun x : ι → ℝ => C⁻¹ *ᵥ x := by fun_prop
    exact this.measurable
  have hv : (volume : Measure (ι → ℝ)).map (fun x => C *ᵥ x) =
      ENNReal.ofReal |C.det|⁻¹ • volume := by
    have := Real.map_matrix_volume_pi_eq_smul_volume_pi hC
    rw [abs_inv] at this
    exact this
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ hs, stdPi_eq_withDensity,
    withDensity_apply _ (hm hs), setLIntegral_withDensity_eq_setLIntegral_mul _
      measurable_stdDensity.ennreal_ofReal (measurable_imageDensity C).ennreal_ofReal hs]
  have h1 : ∀ x : ι → ℝ, (fun x => ENNReal.ofReal (stdDensity x)) x *
      ENNReal.ofReal (imageDensity C x) =
        ENNReal.ofReal |C.det|⁻¹ * ENNReal.ofReal (stdDensity (C⁻¹ *ᵥ x)) := fun x => by
    rw [← ENNReal.ofReal_mul (stdDensity_pos x).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [stdDensity_eq, stdDensity_eq, imageDensity]
    have h2 : Real.exp (-((C⁻¹ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ x)) / 2) = Real.exp (-(x ⬝ᵥ x) / 2) *
        Real.exp (x ⬝ᵥ x / 2 - (C⁻¹ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ x) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]; ring
  simp only [Pi.mul_apply]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← smul_eq_mul, ← lintegral_smul_measure,
    ← Measure.restrict_smul, ← hv]
  have h3 : Measurable fun x : ι → ℝ => ENNReal.ofReal (stdDensity (C⁻¹ *ᵥ x)) :=
    (measurable_stdDensity.comp hm').ennreal_ofReal
  rw [setLIntegral_map hs h3 hm]
  refine lintegral_congr fun x => ?_
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hC), one_mulVec]

omit [DecidableEq ι] in
/-- The second moments of a standard Gaussian vector: `E[xᵀ N x] = tr N` for symmetric `N`. -/
lemma integral_quadratic {N : Matrix ι ι ℝ} (hN : N.IsHermitian) :
    Integrable (fun x : ι → ℝ => x ⬝ᵥ N *ᵥ x) (stdPi ι) ∧
      ∫ x, x ⬝ᵥ N *ᵥ x ∂(stdPi ι) = N.trace := by
  classical
  set U : (ι → ℝ) → ι → ℝ := fun y => (∑ i, y i • hN.eigenvectorBasis i).ofLp with hU
  have hUm : Measurable U := by
    have : Continuous U := by fun_prop
    exact this.measurable
  have hq : Continuous fun x : ι → ℝ => x ⬝ᵥ N *ᵥ x := by fun_prop
  -- the coordinates in an eigenbasis are again standard Gaussian
  have h1 : (stdPi ι).map U = stdPi ι := by
    ext s hs
    rw [Measure.map_apply hUm hs, ← lintegral_indicator_one hs, ← lintegral_indicator_one (hUm hs),
      lintegral_eigenbasis hN _ (measurable_one.indicator hs)]
    rfl
  have h2 : ∀ y, U y ⬝ᵥ N *ᵥ U y = ∑ i, hN.eigenvalues i * y i ^ 2 := quadratic_eigenbasis hN
  have h3 : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
  have h4 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := h3.integrable_sq
  have h5 : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_eq_integral (μ := gaussianReal 0 1) (X := id) aemeasurable_id
    rw [variance_id_gaussianReal] at h
    simpa using h.symm
  have h6 : ∀ i, Integrable (fun y : ι → ℝ => y i ^ 2) (stdPi ι) := fun i =>
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable h4
  have h7 : ∀ i, ∫ y, y i ^ 2 ∂(stdPi ι) = 1 := fun i => by
    rw [← h5, ← (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  constructor
  · rw [← h1, integrable_map_measure hq.aestronglyMeasurable hUm.aemeasurable]
    have h8 : Integrable (fun y : ι → ℝ => ∑ i, hN.eigenvalues i * y i ^ 2) (stdPi ι) :=
      integrable_finsetSum _ fun i _ => (h6 i).const_mul (hN.eigenvalues i)
    exact h8.congr (ae_of_all _ fun y => (h2 y).symm)
  · conv_lhs => rw [← h1]
    rw [integral_map hUm.aemeasurable hq.aestronglyMeasurable]
    simp_rw [h2]
    rw [integral_finsetSum _ fun i _ => (h6 i).const_mul _]
    simp_rw [integral_const_mul, h7, mul_one]
    rw [hN.trace_eq_sum_eigenvalues]
    simp

/-- The two spectral terms of (18) in the symmetric form `R⁻¹ M R⁻¹`, `R = √K`. -/
lemma trace_det_conj (R M : Matrix ι ι ℝ) :
    (R⁻¹ * R⁻¹ * M).trace = (R⁻¹ * M * R⁻¹).trace ∧
      (R⁻¹ * R⁻¹ * M).det = (R⁻¹ * M * R⁻¹).det :=
  ⟨by rw [mul_assoc, trace_mul_comm], by simp only [det_mul]; ring⟩

/-- The divergence of the law of `C x` from the law of `x`, for `x` standard Gaussian. -/
lemma klDiv_map_stdPi {C : Matrix ι ι ℝ} (hC : C.det ≠ 0) :
    klDiv ((stdPi ι).map fun x => C *ᵥ x) (stdPi ι) = ENNReal.ofReal
      (((C * Cᵀ).trace - Real.log (C * Cᵀ).det - Fintype.card ι) / 2) := by
  have hm : Measurable fun x : ι → ℝ => C *ᵥ x := by
    have : Continuous fun x : ι → ℝ => C *ᵥ x := by fun_prop
    exact this.measurable
  set μ := (stdPi ι).map fun x => C *ᵥ x with hμ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h0 := map_stdPi_eq_withDensity hC
  have hac : μ ≪ stdPi ι := by rw [hμ, h0]; exact withDensity_absolutelyContinuous _ _
  have hpos : ∀ x, 0 < imageDensity C x := fun x => by
    have := abs_pos.2 hC
    unfold imageDensity; positivity
  have h1 : llr μ (stdPi ι) =ᵐ[μ] fun x => Real.log (imageDensity C x) := by
    refine hac.ae_le ?_
    have h2 := Measure.rnDeriv_withDensity (stdPi ι) (measurable_imageDensity C).ennreal_ofReal
    rw [← h0] at h2
    filter_upwards [h2] with x hx
    rw [llr, hx, ENNReal.toReal_ofReal (hpos x).le]
  have h2 : ∀ x : ι → ℝ, Real.log (imageDensity C (C *ᵥ x)) =
      -Real.log |C.det| + (x ⬝ᵥ (Cᵀ * C) *ᵥ x / 2 - x ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ x / 2) := by
    intro x
    rw [imageDensity, Real.log_mul (inv_ne_zero (abs_pos.2 hC).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hC),
      one_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Cᵀ, vecMul_transpose]
  have hN : (Cᵀ * C).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  obtain ⟨i1, e1⟩ := integral_quadratic hN
  obtain ⟨i2, e2⟩ := integral_quadratic (isHermitian_one (n := ι) (α := ℝ))
  have hlm : AEStronglyMeasurable (fun x => Real.log (imageDensity C x)) μ :=
    (measurable_imageDensity C).log.aestronglyMeasurable
  have h3 : Integrable (fun x => Real.log (imageDensity C x)) μ := by
    rw [hμ, integrable_map_measure hlm hm.aemeasurable]
    have i4 : Integrable (fun x => -Real.log |C.det| +
        (x ⬝ᵥ (Cᵀ * C) *ᵥ x / 2 - x ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ x / 2)) (stdPi ι) :=
      (integrable_const _).add ((i1.div_const 2).sub (i2.div_const 2))
    exact i4.congr (ae_of_all _ fun x => (h2 x).symm)
  have h4 : ∫ x, Real.log (imageDensity C x) ∂μ =
      -Real.log |C.det| + ((Cᵀ * C).trace / 2 - Fintype.card ι / 2) := by
    rw [hμ, integral_map hm.aemeasurable hlm]
    simp_rw [h2]
    have i3 : Integrable (fun x => x ⬝ᵥ (Cᵀ * C) *ᵥ x / 2 - x ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ x / 2)
        (stdPi ι) := (i1.div_const 2).sub (i2.div_const 2)
    rw [integral_add (integrable_const _) i3,
      integral_sub (i1.div_const 2) (i2.div_const 2), integral_div, integral_div, e1, e2,
      trace_one]
    simp
  rw [klDiv_of_ac_of_integrable hac (h3.congr h1.symm), integral_congr_ae h1, h4]
  simp only [probReal_univ, add_sub_cancel_right]
  congr 1
  rw [det_mul, det_transpose, ← sq, ← sq_abs, Real.log_pow, trace_mul_comm C]
  push_cast; ring

/-- Equation (18): `2 KL(N(0,M) ‖ N(0,K)) = tr(K⁻¹M) - log det(K⁻¹M) - d`, as an identity in
`[0, ∞]`. -/
theorem klDiv_gaussian {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) :
    klDiv (multivariateGaussian 0 M) (multivariateGaussian 0 K) =
      ENNReal.ofReal (burg M K / 2) := by
  have hKs := posDef_sqrt hK
  have hMs := posDef_sqrt hM
  set R := CFC.sqrt K with hR
  set Q := CFC.sqrt M with hQ
  -- the Gaussian laws as images of the standard one
  have h1 : ∀ N : Matrix ι ι ℝ, multivariateGaussian 0 N =
      (stdPi ι).map fun x => WithLp.toLp 2 (CFC.sqrt N *ᵥ x) := by
    intro N
    rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext x : 1
    simp
  have m1 : Measurable fun z : EuclideanSpace ℝ ι => R⁻¹ *ᵥ z.ofLp := by
    have : Continuous fun z : EuclideanSpace ℝ ι => R⁻¹ *ᵥ z.ofLp := by fun_prop
    exact this.measurable
  have m2 : ∀ N : Matrix ι ι ℝ, Measurable fun x : ι → ℝ => WithLp.toLp 2 (N *ᵥ x) := fun N => by
    have : Continuous fun x : ι → ℝ => WithLp.toLp 2 (N *ᵥ x) := by fun_prop
    exact this.measurable
  have m3 : ∀ N : Matrix ι ι ℝ, Measurable fun x : ι → ℝ => N *ᵥ x := fun N => by
    have : Continuous fun x : ι → ℝ => N *ᵥ x := by fun_prop
    exact this.measurable
  have hRR : R * R⁻¹ = 1 := mul_inv_cancel_of_posDef hKs
  have hRR' : R⁻¹ * R = 1 := inv_mul_cancel_of_posDef hKs
  have h1K : multivariateGaussian 0 K = (stdPi ι).map fun x => WithLp.toLp 2 (R *ᵥ x) := h1 K
  -- reduction to the identity
  have h2 : klDiv (multivariateGaussian 0 M) (multivariateGaussian 0 K) =
      klDiv ((stdPi ι).map fun x => (R⁻¹ * Q) *ᵥ x) (stdPi ι) := by
    apply le_antisymm
    · have h := klDiv_map_le ((stdPi ι).map fun x => (R⁻¹ * Q) *ᵥ x) (stdPi ι) (m2 R)
      rw [Measure.map_map (m2 R) (m3 _), ← h1K] at h
      refine le_of_eq_of_le ?_ h
      rw [h1 M]
      congr 2
      ext x : 1
      simp only [Function.comp_apply, mulVec_mulVec]
      rw [← mul_assoc, hRR, one_mul]
    · have h := klDiv_map_le (multivariateGaussian 0 M) (multivariateGaussian 0 K) m1
      refine le_of_eq_of_le ?_ h
      rw [h1 M, h1 K, Measure.map_map m1 (m2 _), Measure.map_map m1 (m2 _)]
      have h3 : (stdPi ι).map ((fun z : EuclideanSpace ℝ ι => R⁻¹ *ᵥ z.ofLp) ∘
          fun x => WithLp.toLp 2 (CFC.sqrt K *ᵥ x)) = stdPi ι := by
        have h4 : ((fun z : EuclideanSpace ℝ ι => R⁻¹ *ᵥ z.ofLp) ∘
            fun x => WithLp.toLp 2 (CFC.sqrt K *ᵥ x)) = id := by
          ext1 x
          simp only [Function.comp_apply, mulVec_mulVec, id_eq]
          rw [← hR, hRR', one_mulVec]
        rw [h4, Measure.map_id]
      rw [h3]
      congr 2
      ext1 x
      simp only [Function.comp_apply, mulVec_mulVec]
      rw [← hQ]
  clear h1K
  have hC : (R⁻¹ * Q).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero hKs.inv.det_pos.ne' hMs.det_pos.ne'
  have h5 : (R⁻¹ * Q) * (R⁻¹ * Q)ᵀ = R⁻¹ * M * R⁻¹ := by
    rw [transpose_mul, transpose_eq_of_posDef hMs, transpose_eq_of_posDef hKs.inv, mul_assoc,
      ← mul_assoc Q, sqrt_mul_sqrt hM, mul_assoc]
  have h6 : K⁻¹ = R⁻¹ * R⁻¹ := by rw [← Matrix.mul_inv_rev, sqrt_mul_sqrt hK]
  rw [h2, klDiv_map_stdPi hC, h5, burg, h6, (trace_det_conj R M).1, (trace_det_conj R M).2]

/-- The divergence (18) is `∑ (λ - 1 - log λ)` over the eigenvalues of `K^{-1/2} M K^{-1/2}`. -/
lemma burg_eq_sum {M K : Matrix ι ι ℝ} (hK : K.PosDef)
    (hN : ((CFC.sqrt K)⁻¹ * M * (CFC.sqrt K)⁻¹).PosDef) :
    burg M K = ∑ i, (hN.isHermitian.eigenvalues i - 1 -
      Real.log (hN.isHermitian.eigenvalues i)) := by
  set R := CFC.sqrt K with hR
  have h6 : K⁻¹ = R⁻¹ * R⁻¹ := by rw [← Matrix.mul_inv_rev, sqrt_mul_sqrt hK]
  have h7 : burg M K = (R⁻¹ * M * R⁻¹).trace - Real.log (R⁻¹ * M * R⁻¹).det -
      Fintype.card ι := by
    rw [burg, h6, (trace_det_conj R M).1, (trace_det_conj R M).2]
  have h8 := hN.isHermitian
  rw [h7, h8.trace_eq_sum_eigenvalues, h8.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod fun i _ => (hN.eigenvalues_pos i).ne', ← Finset.sum_sub_distrib]
  have h9 : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
  rw [h9, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The divergence (18) is nonnegative. -/
theorem burg_nonneg {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) : 0 ≤ burg M K := by
  have hN := posDef_conj' hM (posDef_sqrt hK).inv
  rw [burg_eq_sum hK hN]
  exact Finset.sum_nonneg fun i _ => by
    linarith [Real.log_le_sub_one_of_pos (hN.eigenvalues_pos i)]

/-- The divergence (18) is strict: it vanishes only for `M = K`. -/
theorem burg_eq_zero_iff {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) :
    burg M K = 0 ↔ M = K := by
  have hR := posDef_sqrt hK
  have hN := posDef_conj' hM hR.inv
  constructor
  · intro h
    rw [burg_eq_sum hK hN, Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
      linarith [Real.log_le_sub_one_of_pos (hN.eigenvalues_pos i)]] at h
    have h1 : ∀ x ∈ spectrum ℝ ((CFC.sqrt K)⁻¹ * M * (CFC.sqrt K)⁻¹), x = 1 := by
      rw [hN.isHermitian.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      by_contra hne
      have h2 := Real.log_lt_sub_one_of_pos (hN.eigenvalues_pos i) hne
      linarith [h i (Finset.mem_univ i)]
    have hsa : IsSelfAdjoint ((CFC.sqrt K)⁻¹ * M * (CFC.sqrt K)⁻¹) := hN.isHermitian
    have h3 : (CFC.sqrt K)⁻¹ * M * (CFC.sqrt K)⁻¹ = 1 := by
      rw [← cfc_id' ℝ ((CFC.sqrt K)⁻¹ * M * (CFC.sqrt K)⁻¹) hsa,
        cfc_congr (f := fun x : ℝ => x) (g := fun _ => 1) h1, cfc_const_one ℝ _ hsa]
    have h4 := sqrt_mul_inv_conj hK M
    rw [h3, mul_one, sqrt_mul_sqrt hK] at h4
    exact h4.symm
  · rintro rfl
    rw [burg, nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).1 hM.isUnit), trace_one, det_one,
      Real.log_one, sub_zero, sub_self]

/-- Section 4.3, second point, for the divergence (18): a nonzero odd part of `Σ` rules out
equality, `D_KL(N(0, Σ) ‖ N(0, K)) > 0` for every positive definite even model `K`. -/
theorem klDiv_pos_of_oddPart_ne_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {M K : Matrix (m × n) (m × n) ℝ} (hM : M.PosDef) (hK : K.PosDef)
    (hodd : oddPart M ≠ 0) (hKe : K ∈ evenSpan m n) :
    0 < klDiv (multivariateGaussian 0 M) (multivariateGaussian 0 K) := by
  rw [klDiv_gaussian hM hK, ENNReal.ofReal_pos]
  refine div_pos ((burg_nonneg hM hK).lt_of_ne fun h => ?_) two_pos
  rw [(burg_eq_zero_iff hM hK).1 h.symm] at hodd
  exact hodd (oddPart_eq_zero_iff.2 (mem_evenSpan_iff.1 hKe).2)

/-- Equation (18) as printed. The divergence is finite, and the right side is nonnegative. -/
theorem two_klDiv_gaussian {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) :
    klDiv (multivariateGaussian 0 M) (multivariateGaussian 0 K) ≠ ∞ ∧ 0 ≤ burg M K ∧
      2 * (klDiv (multivariateGaussian 0 M) (multivariateGaussian 0 K)).toReal =
        (K⁻¹ * M).trace - Real.log (K⁻¹ * M).det - Fintype.card ι := by
  have h := burg_nonneg hM hK
  rw [klDiv_gaussian hM hK]
  refine ⟨ENNReal.ofReal_ne_top, h, ?_⟩
  rw [ENNReal.toReal_ofReal (by positivity), mul_div_cancel₀ _ two_ne_zero, burg]

end ReadingTheResidual
