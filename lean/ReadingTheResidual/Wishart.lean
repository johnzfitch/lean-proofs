/-
"Reading the Residual", Section 5.4: the Wishart laws `W_m(ν, Σ)` for a real degree `ν`.

A Wishart law is defined here by its transform `E exp(tr(Θ S)) = det(I - 2ΘΣ)^{-ν/2}` for symmetric
`Θ` near zero, as in Proposition 5.1. The file proves that there is at most one such law, that for
a natural degree `k` and `Σ = I` it is the law of `A Aᵀ` with `A` a standard Gaussian matrix with
`k` columns, and how the laws behave under `S ↦ B S Bᵀ` and under sums of independent matrices.

For the uniqueness, two laws on the line whose moment generating functions agree near zero are
equal, by the identity theorem for the complex transform. This is applied to the linear forms
`tr(Θ S)`.
-/
import ReadingTheResidual.MovingAverage
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Moments.ComplexMGF

namespace ReadingTheResidual

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### Integrals of `exp(tr(Θ S))` -/

section Integrals

lemma integrable_and_integral_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (h0 : ∀ ω, 0 ≤ f ω) {c : ℝ} (hc : 0 ≤ c) :
    (Integrable f P ∧ ∫ ω, f ω ∂P = c) ↔ ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = ENNReal.ofReal c := by
  constructor
  · rintro ⟨h1, rfl⟩
    exact (ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ h0)).symm
  · intro h
    refine ⟨⟨hf, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0), h]
      exact ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hf, h, ENNReal.toReal_ofReal hc]

instance {ι κ : Type*} [Finite ι] [Finite κ] : SecondCountableTopology (Matrix ι κ ℝ) :=
  inferInstanceAs (SecondCountableTopology (ι → κ → ℝ))

variable {ι : Type*}

lemma isSymm_of_posSemidef {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : S.IsSymm := by
  have := hS.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

lemma measurableSet_isSymm [Countable ι] : MeasurableSet {S : Matrix ι ι ℝ | S.IsSymm} :=
  (isClosed_eq (by fun_prop) (by fun_prop) : IsClosed {S : Matrix ι ι ℝ | Sᵀ = S}).measurableSet

lemma measurableSet_posSemidef [Finite ι] : MeasurableSet {S : Matrix ι ι ℝ | S.PosSemidef} := by
  have := Fintype.ofFinite ι
  have e : {S : Matrix ι ι ℝ | S.PosSemidef} =
      {S : Matrix ι ι ℝ | Sᴴ = S} ∩ ⋂ x : ι → ℝ, {S | 0 ≤ star x ⬝ᵥ S *ᵥ x} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact posSemidef_iff_dotProduct_mulVec
  rw [e]
  exact ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun x =>
    isClosed_le (by fun_prop) (by fun_prop))).measurableSet

variable [Fintype ι]

lemma continuous_exp_trace (Θ : Matrix ι ι ℝ) :
    Continuous fun S : Matrix ι ι ℝ => Real.exp (Θ * S).trace := by fun_prop

/-- For independent `S` and `S'` the transform of `S + S'` is the product of the transforms. -/
lemma lintegral_exp_add {μ μ' : Measure (Matrix ι ι ℝ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (Θ : Matrix ι ι ℝ) :
    ∫⁻ S, ENNReal.ofReal (Real.exp (Θ * S).trace) ∂((μ.prod μ').map fun p => p.1 + p.2) =
      (∫⁻ S, ENNReal.ofReal (Real.exp (Θ * S).trace) ∂μ) *
        ∫⁻ S, ENNReal.ofReal (Real.exp (Θ * S).trace) ∂μ' := by
  have hc : Continuous fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => p.1 + p.2 := by fun_prop
  rw [lintegral_map (continuous_exp_trace Θ).measurable.ennreal_ofReal hc.measurable]
  have h : ∀ p : Matrix ι ι ℝ × Matrix ι ι ℝ,
      ENNReal.ofReal (Real.exp (Θ * (p.1 + p.2)).trace) =
        ENNReal.ofReal (Real.exp (Θ * p.1).trace) * ENNReal.ofReal (Real.exp (Θ * p.2).trace) :=
    fun p => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Matrix.mul_add, trace_add]
  simp_rw [h]
  exact lintegral_prod_mul (continuous_exp_trace Θ).measurable.ennreal_ofReal.aemeasurable
    (continuous_exp_trace Θ).measurable.ennreal_ofReal.aemeasurable

/-- A linear form on the symmetric matrices is `S ↦ tr(Θ S)` for a symmetric `Θ`. -/
lemma exists_trace_eq (L : Matrix ι ι ℝ →ₗ[ℝ] ℝ) :
    ∃ Θ : Matrix ι ι ℝ, Θ.IsSymm ∧ ∀ S : Matrix ι ι ℝ, S.IsSymm → L S = (Θ * S).trace := by
  classical
  set N : Matrix ι ι ℝ := Matrix.of fun j i => L (Matrix.single i j 1) with hN
  have h1 : ∀ S : Matrix ι ι ℝ, L S = (N * S).trace := by
    intro S
    conv_lhs => rw [Matrix.matrix_eq_sum_single S]
    simp only [map_sum, trace, diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have h2 : Matrix.single i j (S i j) = S i j • Matrix.single i j (1 : ℝ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h2, map_smul, hN, of_apply, smul_eq_mul, mul_comm]
  refine ⟨(1 / 2 : ℝ) • (N + Nᵀ), ?_, fun S hS => ?_⟩
  · rw [IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]
  · have h2 : (Nᵀ * S).trace = (N * S).trace := by
      rw [← trace_transpose, transpose_mul, transpose_transpose, hS.eq, trace_mul_comm]
    rw [h1, Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add, h2, smul_eq_mul]
    ring

end Integrals

/-! ### Laws on the line and on the matrices are determined by their transform near zero -/

/-- Two probability laws on the line whose moment generating functions are finite and equal near `0`
are equal. -/
theorem eq_of_mgf_near_zero {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), Integrable (fun x => Real.exp (t * x)) μ ∧
      Integrable (fun x => Real.exp (t * x)) μ' ∧
      ∫ x, Real.exp (t * x) ∂μ = ∫ x, Real.exp (t * x) ∂μ') : μ = μ' := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ) ∩ interior (integrableExpSet id μ') :=
    ⟨mem_interior_iff_mem_nhds.2 (h.mono fun t ht => ht.1),
      mem_interior_iff_mem_nhds.2 (h.mono fun t ht => ht.2.1)⟩
  set U := interior (integrableExpSet id μ) ∩ interior (integrableExpSet id μ') with hU
  have hX : AnalyticOnNhd ℂ (complexMGF id μ) {z | z.re ∈ U} :=
    analyticOnNhd_complexMGF.mono fun z hz => hz.1
  have hY : AnalyticOnNhd ℂ (complexMGF id μ') {z | z.re ∈ U} :=
    analyticOnNhd_complexMGF.mono fun z hz => hz.2
  have hc : IsPreconnected {z : ℂ | z.re ∈ U} :=
    ((convex_integrableExpSet.interior.inter convex_integrableExpSet.interior).linear_preimage
      Complex.reLm).isPreconnected
  have h1 : Set.EqOn (complexMGF id μ) (complexMGF id μ') {z | z.re ∈ U} := by
    refine hX.eqOn_of_preconnected_of_frequently_eq hY hc (z₀ := ((0 : ℝ) : ℂ))
      (by simpa using h0) ?_
    have h2 : ∃ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), complexMGF id μ t = complexMGF id μ' t := by
      refine Eventually.frequently ?_
      filter_upwards [nhdsWithin_le_nhds h] with t ht
      rw [complexMGF_ofReal, complexMGF_ofReal]
      exact congrArg _ ht.2.2
    refine Tendsto.frequently (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) h2
    · exact (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  refine Measure.ext_of_charFun ?_
  ext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact h1 (by simpa using h0)

lemma eq_of_integral_char {ι κ : Type*} [Finite ι] [Finite κ] {μ μ' : Measure (ι → κ → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] (h : ∀ L : (ι → κ → ℝ) →L[ℝ] ℝ,
      ∫ x, Complex.exp (L x * Complex.I) ∂μ = ∫ x, Complex.exp (L x * Complex.I) ∂μ') :
    μ = μ' := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine Measure.ext_of_charFunDual ?_
  ext L
  rw [charFunDual_apply, charFunDual_apply]
  exact h L

/-! ### Wishart laws -/

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- `μ` is a Wishart law `W_m(ν, Σ)` with the real degree `ν` and the scale matrix `Σ = M`: a
probability law on the symmetric `m × m` matrices with
`E exp(tr(Θ S)) = det(I - 2ΘΣ)^{-ν/2}` for the symmetric `Θ` in some neighbourhood of zero.

Nothing else is asked for. That such a law lives on the positive semidefinite matrices, and that
the formula holds on the whole domain where `Σ⁻¹ - 2Θ` is positive definite, is proved in
`Gindikin.lean` (`IsWishart.ae_posSemidef`, `IsWishart.transform_of_posDef`). -/
structure IsWishart (ν : ℝ) (M : Matrix ι ι ℝ) (μ : Measure (Matrix ι ι ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  symm : ∀ᵐ S ∂μ, S.IsSymm
  transform : ∀ᶠ Θ in 𝓝 (0 : Matrix ι ι ℝ), Θ.IsSymm →
    Integrable (fun S => Real.exp (Θ * S).trace) μ ∧
      ∫ S, Real.exp (Θ * S).trace ∂μ = (1 - (2 : ℝ) • (Θ * M)).det ^ (-ν / 2)

lemma eventually_det_pos (M : Matrix ι ι ℝ) :
    ∀ᶠ Θ in 𝓝 (0 : Matrix ι ι ℝ), 0 < (1 - (2 : ℝ) • (Θ * M)).det := by
  have h : Continuous fun Θ : Matrix ι ι ℝ => (1 - (2 : ℝ) • (Θ * M)).det := by fun_prop
  refine (h.tendsto 0).eventually_const_lt ?_
  simp

/-- The transform as an integral in `[0, ∞]`. -/
lemma isWishart_iff {ν : ℝ} {M : Matrix ι ι ℝ} {μ : Measure (Matrix ι ι ℝ)}
    (h : IsProbabilityMeasure μ) (hs : ∀ᵐ S ∂μ, S.IsSymm) :
    IsWishart ν M μ ↔ ∀ᶠ Θ in 𝓝 (0 : Matrix ι ι ℝ), Θ.IsSymm →
      ∫⁻ S, ENNReal.ofReal (Real.exp (Θ * S).trace) ∂μ =
        ENNReal.ofReal ((1 - (2 : ℝ) • (Θ * M)).det ^ (-ν / 2)) := by
  have e : ∀ Θ : Matrix ι ι ℝ, 0 < (1 - (2 : ℝ) • (Θ * M)).det → _ := fun Θ hΘ =>
    integrable_and_integral_iff (P := μ) (continuous_exp_trace Θ).aestronglyMeasurable
      (fun S => (Real.exp_pos _).le) (Real.rpow_nonneg hΘ.le (-ν / 2))
  constructor
  · intro hW
    filter_upwards [hW.transform, eventually_det_pos M] with Θ h1 h2 h3
    exact (e Θ h2).1 (h1 h3)
  · intro hW
    refine ⟨h, hs, ?_⟩
    filter_upwards [hW, eventually_det_pos M] with Θ h1 h2 h3
    exact (e Θ h2).2 (h1 h3)

omit [DecidableEq ι] in
lemma isSymm_conj {S : Matrix ι ι ℝ} (hS : S.IsSymm) (B : Matrix κ ι ℝ) :
    (B * S * Bᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

/-- If `S` has the law `W_m(ν, Σ)` then `B S Bᵀ` has the law `W_k(ν, B Σ Bᵀ)`, for every `k × m`
matrix `B`. -/
theorem IsWishart.conj [Fintype κ] [DecidableEq κ] {ν : ℝ} {M : Matrix ι ι ℝ}
    {μ : Measure (Matrix ι ι ℝ)} (h : IsWishart ν M μ) (B : Matrix κ ι ℝ) :
    IsWishart ν (B * M * Bᵀ) (μ.map fun S => B * S * Bᵀ) := by
  have hc : Continuous fun S : Matrix ι ι ℝ => B * S * Bᵀ := by fun_prop
  have := h.prob
  refine (isWishart_iff ((Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2
    inferInstance) ?_).2 ?_
  · rw [ae_map_iff hc.measurable.aemeasurable measurableSet_isSymm]
    filter_upwards [h.symm] with S hS using isSymm_conj hS B
  · have hc' : Continuous fun Θ : Matrix κ κ ℝ => Bᵀ * Θ * B := by fun_prop
    have h1 := (hc'.tendsto' 0 0 (by simp)).eventually ((isWishart_iff h.prob h.symm).1 h)
    filter_upwards [h1] with Θ h2 h3
    rw [lintegral_map (continuous_exp_trace Θ).measurable.ennreal_ofReal hc.measurable]
    have h4 := h2 (by simpa using isSymm_conj h3 Bᵀ)
    convert h4 using 3 with S
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.smul_mul, det_one_sub_mul_comm,
        Matrix.mul_smul]
      simp only [Matrix.mul_assoc]

/-- The sum of independent matrices with the laws `W_m(ν, Σ)` and `W_m(ν', Σ)` has the law
`W_m(ν + ν', Σ)`. -/
theorem IsWishart.add {ν ν' : ℝ} {M : Matrix ι ι ℝ} {μ μ' : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν M μ) (h' : IsWishart ν' M μ') :
    IsWishart (ν + ν') M ((μ.prod μ').map fun p => p.1 + p.2) := by
  have hc : Continuous fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => p.1 + p.2 := by fun_prop
  have := h.prob
  have := h'.prob
  refine (isWishart_iff ((Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2
    inferInstance) ?_).2 ?_
  · rw [ae_map_iff hc.measurable.aemeasurable measurableSet_isSymm]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.symm,
      Measure.quasiMeasurePreserving_snd.ae h'.symm] with p h1 h2 using h1.add h2
  · filter_upwards [(isWishart_iff h.prob h.symm).1 h, (isWishart_iff h'.prob h'.symm).1 h',
      eventually_det_pos M] with Θ h1 h2 h3 h4
    rw [lintegral_exp_add, h1 h4, h2 h4, ← ENNReal.ofReal_mul (Real.rpow_nonneg h3.le _),
      ← Real.rpow_add h3]
    congr 2; ring

omit [Fintype ι] [DecidableEq ι] in
lemma eventually_smul {p : Matrix ι ι ℝ → Prop} (h : ∀ᶠ Θ in 𝓝 (0 : Matrix ι ι ℝ), p Θ)
    (Θ : Matrix ι ι ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), p (t • Θ) := by
  have hc : Continuous fun t : ℝ => t • Θ := by fun_prop
  exact (hc.tendsto' 0 0 (by simp)).eventually h

/-- For given `ν` and `Σ` there is at most one Wishart law `W_m(ν, Σ)`. -/
theorem IsWishart.unique {ν : ℝ} {M : Matrix ι ι ℝ} {μ μ' : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν M μ) (h' : IsWishart ν M μ') : μ = μ' := by
  have := h.prob
  have := h'.prob
  have hm : ∀ Θ : Matrix ι ι ℝ, Measurable fun S : Matrix ι ι ℝ => (Θ * S).trace := fun Θ => by
    have : Continuous fun S : Matrix ι ι ℝ => (Θ * S).trace := by fun_prop
    exact this.measurable
  -- the laws of the linear forms agree
  have h1 : ∀ Θ : Matrix ι ι ℝ, Θ.IsSymm →
      μ.map (fun S => (Θ * S).trace) = μ'.map fun S => (Θ * S).trace := by
    intro Θ hΘ
    have := (Measure.isProbabilityMeasure_map_iff (hm Θ).aemeasurable (μ := μ)).2 inferInstance
    have := (Measure.isProbabilityMeasure_map_iff (hm Θ).aemeasurable (μ := μ')).2 inferInstance
    refine eq_of_mgf_near_zero ?_
    filter_upwards [eventually_smul h.transform Θ, eventually_smul h'.transform Θ] with t h2 h3
    have hs : (t • Θ).IsSymm := hΘ.smul t
    have he : Continuous fun x : ℝ => Real.exp (t * x) := by fun_prop
    rw [integrable_map_measure he.aestronglyMeasurable (hm Θ).aemeasurable,
      integrable_map_measure he.aestronglyMeasurable (hm Θ).aemeasurable,
      integral_map (hm Θ).aemeasurable he.aestronglyMeasurable,
      integral_map (hm Θ).aemeasurable he.aestronglyMeasurable]
    have e : ∀ S : Matrix ι ι ℝ, t * (Θ * S).trace = (t • Θ * S).trace := fun S => by
      rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
    simp only [Function.comp_def, e]
    exact ⟨(h2 hs).1, (h3 hs).1, (h2 hs).2.trans (h3 hs).2.symm⟩
  -- hence so do the characteristic functions
  refine @eq_of_integral_char ι ι _ _ μ μ' (inferInstanceAs (IsFiniteMeasure μ))
    (inferInstanceAs (IsFiniteMeasure μ')) fun L => ?_
  obtain ⟨Θ, hΘ, hL⟩ := exists_trace_eq (L.toLinearMap : (ι → ι → ℝ) →ₗ[ℝ] ℝ)
  have h2 : ∀ ρ : Measure (Matrix ι ι ℝ), (∀ᵐ S ∂ρ, S.IsSymm) →
      ∫ S, Complex.exp (L S * Complex.I) ∂ρ =
        ∫ x : ℝ, Complex.exp (x * Complex.I) ∂(ρ.map fun S => (Θ * S).trace) := by
    intro ρ hρ
    have he : Continuous fun x : ℝ => Complex.exp (x * Complex.I) := by fun_prop
    rw [integral_map (hm Θ).aemeasurable he.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hρ] with S hS
    rw [← hL S hS]
    rfl
  exact (h2 μ h.symm).trans (by rw [h1 Θ hΘ]; exact (h2 μ' h'.symm).symm)

/-! ### Laws with scale matrix `I` and all the properties of a Wishart law -/

/-- A probability law on the positive semidefinite matrices with
`E exp(tr(Θ S)) = det(I - 2Θ)^{-ν/2}` for every symmetric `Θ` for which `I - 2Θ` is positive
definite. This is what is proved of the laws that are constructed. It implies
`IsWishart ν I μ`. -/
structure IsStandardWishart (ν : ℝ) (μ : Measure (Matrix ι ι ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  posSemidef : ∀ᵐ S ∂μ, S.PosSemidef
  transform : ∀ Θ : Matrix ι ι ℝ, Θ.IsSymm → (1 - (2 : ℝ) • Θ).PosDef →
    ∫⁻ S, ENNReal.ofReal (Real.exp (Θ * S).trace) ∂μ =
      ENNReal.ofReal ((1 - (2 : ℝ) • Θ).det ^ (-ν / 2))

section
open scoped Matrix.Norms.L2Operator

omit [Fintype ι] in
lemma eventually_posDef [Finite ι] :
    ∀ᶠ Θ in 𝓝 (0 : Matrix ι ι ℝ), Θ.IsSymm → (1 - (2 : ℝ) • Θ).PosDef := by
  have := Fintype.ofFinite ι
  have h1 : ∀ᶠ Θ in 𝓝 (0 : Matrix ι ι ℝ), ‖Θ‖ < 1 / 2 :=
    (continuous_norm.tendsto (0 : Matrix ι ι ℝ)).eventually_lt_const (by simp)
  filter_upwards [h1] with Θ h2 h3
  have hΘ : Θ.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  rw [posDef_one_sub_iff hΘ]
  intro x hx
  have hsa : IsSelfAdjoint Θ := hΘ
  have h4 : |x| ≤ ‖Θ‖ := by
    simpa [cfc_id' ℝ Θ] using norm_apply_le_norm_cfc (fun x : ℝ => x) Θ hx
  linarith [le_abs_self x]

end

lemma IsStandardWishart.isWishart {ν : ℝ} {μ : Measure (Matrix ι ι ℝ)}
    (h : IsStandardWishart ν μ) : IsWishart ν 1 μ := by
  refine (isWishart_iff h.prob (h.posSemidef.mono fun S hS => isSymm_of_posSemidef hS)).2 ?_
  filter_upwards [eventually_posDef] with Θ h1 h2
  rw [mul_one]
  exact h.transform Θ h2 (h1 h2)

lemma IsStandardWishart.add {ν ν' : ℝ} {μ μ' : Measure (Matrix ι ι ℝ)}
    (h : IsStandardWishart ν μ) (h' : IsStandardWishart ν' μ') :
    IsStandardWishart (ν + ν') ((μ.prod μ').map fun p => p.1 + p.2) := by
  have hc : Continuous fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => p.1 + p.2 := by fun_prop
  have := h.prob
  have := h'.prob
  refine ⟨(Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 inferInstance,
    ?_, fun Θ hΘ hp => ?_⟩
  · rw [ae_map_iff hc.measurable.aemeasurable measurableSet_posSemidef]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.posSemidef,
      Measure.quasiMeasurePreserving_snd.ae h'.posSemidef] with p h1 h2 using h1.add h2
  · rw [lintegral_exp_add, h.transform Θ hΘ hp, h'.transform Θ hΘ hp,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hp.det_pos.le _), ← Real.rpow_add hp.det_pos]
    congr 2; ring

omit [Fintype ι] [DecidableEq ι] in
lemma IsStdGaussian.aemeasurable_mul_transpose [Finite ι] {T n Ω : Type*} [Fintype n]
    [MeasurableSpace Ω] {P : Measure Ω} {A : T → Ω → Matrix ι n ℝ} (hA : IsStdGaussian P A)
    (t : T) : AEMeasurable (fun ω => A t ω * (A t ω)ᵀ) P := by
  have h1 : AEMeasurable (A t) P :=
    AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => (hA.law t i j).aemeasurable
  have h2 : Continuous fun X : Matrix ι n ℝ => X * Xᵀ := by fun_prop
  exact h2.measurable.comp_aemeasurable h1

/-- The law of `A Aᵀ` for a standard Gaussian `m × n` matrix `A` is the Wishart law of degree `n`
with scale matrix `I`. -/
theorem isStandardWishart_gaussian {T n Ω : Type*} [Fintype n] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : T → Ω → Matrix ι n ℝ} (hA : IsStdGaussian P A) (t : T) :
    IsStandardWishart (Fintype.card n) (P.map fun ω => A t ω * (A t ω)ᵀ) := by
  have hm := hA.aemeasurable_mul_transpose t
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm).2 inferInstance, ?_, fun Θ hΘ hp => ?_⟩
  · rw [ae_map_iff hm measurableSet_posSemidef]
    refine ae_of_all _ fun ω => ?_
    simpa using posSemidef_self_mul_conjTranspose (A t ω)
  · rw [lintegral_map' (continuous_exp_trace Θ).measurable.ennreal_ofReal.aemeasurable hm]
    have hΘ' : Θ.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simpa using lintegral_exp_finset hA hΘ' (fun _ => 1) {t} (by simpa using hp)

end ReadingTheResidual
