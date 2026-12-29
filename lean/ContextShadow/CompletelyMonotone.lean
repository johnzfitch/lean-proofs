/-
"Every Context Casts a Shadow", the text after Theorem 4.3: the kernels `φ(y+y')` for a completely
monotone `φ`.

`Bernstein.lean` gives the representing measure. Here the converse is proved, so that the completely
monotone functions are exactly the Laplace transforms of measures on `[0, ∞)`
(`completelyMonotone_iff`), and the measure is unique (`laplace_unique`). The kernel `φ(y+y')` is
positive semidefinite for every completely monotone `φ`, and strictly positive definite if `φ` is
not a finite sum of exponentials, which means that the representing measure has infinite support
(`finite_support_iff`).
-/
import ContextShadow.Bernstein
import ContextShadow.Kernel
import Mathlib.Probability.Moments.MGFAnalytic

namespace ContextShadow

open MeasureTheory Set Filter Topology ComplexConjugate Matrix ComplexOrder ProbabilityTheory
open scoped ContDiff

variable {φ : ℝ → ℝ}

/-! ### The converse of Bernstein's theorem -/

lemma mgf_neg_eq (μ : Measure ℝ) (y : ℝ) :
    mgf id μ (-y) = ∫ t, Real.exp (-(y * t)) ∂μ := by
  rw [mgf]; exact integral_congr_ae (.of_forall fun t => by simp)

/-- The Laplace transform of a measure on `[0, ∞)` is completely monotone. -/
theorem completelyMonotone_laplace {μ : Measure ℝ} (h0 : μ (Iio 0) = 0)
    (h : ∀ y, 0 < y → Integrable (fun t => Real.exp (-(y * t))) μ ∧
      φ y = ∫ t, Real.exp (-(y * t)) ∂μ) : CompletelyMonotone φ := by
  have hset : ∀ y, 0 < y → -y ∈ interior (integrableExpSet id μ) := fun y hy => by
    refine mem_interior.2 ⟨Iio 0, fun x hx => ?_, isOpen_Iio, neg_lt_zero.2 hy⟩
    have hx : x < 0 := hx
    have := (h (-x) (by linarith)).1
    simp only [neg_mul, neg_neg] at this
    exact this
  have heq : ∀ y, 0 < y → φ y = mgf id μ (-y) := fun y hy => by rw [mgf_neg_eq, (h y hy).2]
  refine ⟨fun y hy => ?_, fun n y hy => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun y => mgf id μ (-y)) y :=
      ((analyticAt_mgf (hset y hy)).contDiffAt (n := ∞)).comp (f := fun y : ℝ => -y) y (by fun_prop)
    refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [Ioi_mem_nhds hy] with z hz using heq z hz
  · have h1 : φ =ᶠ[𝓝 y] fun y => mgf id μ (-y) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using heq z hz
    rw [h1.iteratedDeriv_eq, iteratedDeriv_comp_neg, iteratedDeriv_mgf (hset y hy), smul_eq_mul,
      ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    refine integral_nonneg_of_ae ?_
    have h2 : ∀ᵐ t ∂μ, 0 ≤ t := by
      rw [ae_iff]
      simpa [Iio] using h0
    filter_upwards [h2] with t ht
    simp only [Pi.zero_apply, id]
    positivity

/-- **Bernstein's theorem**, as an equivalence. -/
theorem completelyMonotone_iff : CompletelyMonotone φ ↔
    ∃ μ : Measure ℝ, μ (Iio 0) = 0 ∧ ∀ y, 0 < y →
      Integrable (fun t => Real.exp (-(y * t))) μ ∧ φ y = ∫ t, Real.exp (-(y * t)) ∂μ :=
  ⟨fun h => bernstein h.smooth h.sign, fun ⟨_, h0, h⟩ => completelyMonotone_laplace h0 h⟩

/-! ### The measure is unique -/

/-- The integral with respect to a measure on `[0, ∞)`, in the variable `u = e^{-t}`. -/
lemma lintegral_eq_unitI {μ : Measure ℝ} (h0 : μ (Iio 0) = 0) {F : ℝ → ENNReal}
    (hF : Measurable F) : ∫⁻ t, F t ∂μ =
      ∫⁻ u, ENNReal.ofReal (u : ℝ)⁻¹ * F (-Real.log (u : ℝ))
        ∂((μ.withDensity fun t => ENNReal.ofReal (Real.exp (-t))).map
          fun t => projIcc (0 : ℝ) 1 zero_le_one (Real.exp (-t))) := by
  have hT : Measurable fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (Real.exp (-t)) :=
    continuous_projIcc.measurable.comp (by fun_prop)
  have hlog : Measurable fun u : UnitI => -Real.log (u : ℝ) := by fun_prop
  have hG : Measurable fun u : UnitI => ENNReal.ofReal (u : ℝ)⁻¹ * F (-Real.log (u : ℝ)) :=
    Measurable.mul (by fun_prop) (hF.comp hlog)
  have hG' := hG.comp hT
  simp only [Function.comp_def] at hG'
  rw [lintegral_map hG hT, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hG']
  refine lintegral_congr_ae ?_
  have h2 : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]
    simpa [Iio] using h0
  filter_upwards [h2] with t ht
  have h3 : Real.exp (-t) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, by simpa using ht⟩
  simp only [Pi.mul_apply]
  rw [projIcc_of_mem _ h3, Real.log_exp, neg_neg, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_inv_cancel₀ (Real.exp_pos _).ne',
    ENNReal.ofReal_one, one_mul]

/-- A measure on `[0, ∞)` with a finite Laplace transform on `(0, ∞)` is determined by it. So the
measure in Bernstein's theorem is unique. -/
theorem laplace_unique {μ ν : Measure ℝ} (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0)
    (hμ : ∀ y, 0 < y → Integrable (fun t => Real.exp (-(y * t))) μ)
    (hν : ∀ y, 0 < y → Integrable (fun t => Real.exp (-(y * t))) ν)
    (h : ∀ y, 0 < y → ∫ t, Real.exp (-(y * t)) ∂μ = ∫ t, Real.exp (-(y * t)) ∂ν) : μ = ν := by
  have hT : Measurable fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (Real.exp (-t)) :=
    continuous_projIcc.measurable.comp (by fun_prop)
  set σ : Measure ℝ → Measure UnitI := fun μ =>
    (μ.withDensity fun t => ENNReal.ofReal (Real.exp (-t))).map
      fun t => projIcc (0 : ℝ) 1 zero_le_one (Real.exp (-t)) with hσ
  have hfin : ∀ μ : Measure ℝ, (∀ y, 0 < y → Integrable (fun t => Real.exp (-(y * t))) μ) →
      IsFiniteMeasure (σ μ) := fun μ hμ => by
    have h1 := hμ 1 one_pos
    simp only [one_mul] at h1
    have := isFiniteMeasure_withDensity_ofReal h1.2
    exact Measure.isFiniteMeasure_map _ _
  have hmom : ∀ μ : Measure ℝ, μ (Iio 0) = 0 → ∀ m : ℕ, ∫ u, (u : ℝ) ^ m ∂σ μ =
      ∫ t, Real.exp (-(((m : ℝ) + 1) * t)) ∂μ := fun μ h0 m => by
    rw [hσ, integral_map hT.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have h2 : ∀ᵐ t ∂μ, 0 ≤ t := by
      rw [ae_iff]
      simpa [Iio] using h0
    refine integral_congr_ae ?_
    filter_upwards [h2] with t ht
    have h3 : Real.exp (-t) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, by simpa using ht⟩
    rw [projIcc_of_mem _ h3, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have := hfin μ hμ
  have := hfin ν hν
  have h1 : σ μ = σ ν := ext_of_moments fun m => by
    rw [hmom μ hμ0, hmom ν hν0, h _ (by positivity)]
  refine Measure.ext fun s hs => ?_
  have h2 : Measurable (s.indicator fun _ : ℝ => (1 : ENNReal)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  change ∫⁻ t, s.indicator (fun _ => 1) t ∂μ = ∫⁻ t, s.indicator (fun _ => 1) t ∂ν
  rw [lintegral_eq_unitI hμ0 h2, lintegral_eq_unitI hν0 h2]
  change ∫⁻ u, _ ∂σ μ = ∫⁻ u, _ ∂σ ν
  rw [h1]

/-- The representing measure of a completely monotone function is carried by a finite set exactly if
the function is a finite sum `Σ c_s e^{-sy}` with `s, c_s ≥ 0`. -/
theorem finite_support_iff {μ : Measure ℝ} (h0 : μ (Iio 0) = 0)
    (hμ : ∀ y, 0 < y → Integrable (fun t => Real.exp (-(y * t))) μ ∧
      φ y = ∫ t, Real.exp (-(y * t)) ∂μ) :
    (∃ S : Set ℝ, S.Finite ∧ μ Sᶜ = 0) ↔
      ∃ (S : Finset ℝ) (c : ℝ → ℝ), (∀ s ∈ S, 0 ≤ s ∧ 0 ≤ c s) ∧
        ∀ x, 0 < x → φ x = ∑ s ∈ S, c s * Real.exp (-(x * s)) := by
  classical
  constructor
  · rintro ⟨S, hS, hzero⟩
    set T : Finset ℝ := hS.toFinset.filter fun s => 0 ≤ s with hT
    have h1 : ∀ᵐ t ∂μ, t ∈ (T : Set ℝ) := by
      have h2 : ∀ᵐ t ∂μ, t ∈ S := by rw [ae_iff]; exact hzero
      have h3 : ∀ᵐ t ∂μ, 0 ≤ t := by
        rw [ae_iff]
        simpa [Iio] using h0
      filter_upwards [h2, h3] with t h2 h3
      simp [hT, h2, h3]
    refine ⟨T, fun s => μ.real {s}, fun s hs => ⟨(Finset.mem_filter.1 hs).2, measureReal_nonneg⟩,
      fun x hx => ?_⟩
    have h4 := Measure.restrict_eq_self_of_ae_mem h1
    rw [(hμ x hx).2]
    conv_lhs => rw [← h4]
    rw [setIntegral_finset T ((hμ x hx).1.integrableOn)]
    exact Finset.sum_congr rfl fun s _ => by rw [smul_eq_mul]
  · rintro ⟨S, c, hS, h⟩
    set ν : Measure ℝ := ∑ s ∈ S, ENNReal.ofReal (c s) • Measure.dirac s with hν
    have hi : ∀ y : ℝ, ∀ s ∈ S, Integrable (fun t => Real.exp (-(y * t)))
        (ENNReal.ofReal (c s) • Measure.dirac s) := fun y s _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h1 : μ = ν := by
      refine laplace_unique h0 ?_ (fun y hy => (hμ y hy).1)
        (fun y _ => integrable_finsetSum_measure.2 (hi y)) fun y hy => ?_
      · rw [hν, Measure.finsetSum_apply]
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
          indicator_of_notMem (by simpa using (hS s hs).1), smul_zero]
      · rw [← (hμ y hy).2, h y hy, hν, integral_finsetSum_measure (hi y)]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hS s hs).2, smul_eq_mul]
    refine ⟨S, S.finite_toSet, ?_⟩
    rw [h1, hν, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ S.finite_toSet.measurableSet.compl,
      indicator_of_notMem (by simpa using hs), smul_zero]

/-! ### The kernels `φ(y + y')` -/

/-- **The text after Theorem 4.3.** For a completely monotone `φ` the kernel `φ(y+y')` is positive
semidefinite. -/
theorem completelyMonotone_posSemidef {n : Type*} [Finite n] (hφ : CompletelyMonotone φ)
    {y : n → ℝ} (hpos : ∀ i, 0 < y i) :
    (Matrix.of fun i j => ((φ (y i + y j) : ℝ) : ℂ)).PosSemidef := by
  have := Fintype.ofFinite n
  obtain ⟨μ, -, hμ⟩ := bernstein hφ.smooth hφ.sign
  have hint := fun i j => (hμ (y i + y j) (add_pos (hpos i) (hpos j))).1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, Complex.conj_ofReal, add_comm]
  have h1 : star x ⬝ᵥ ((Matrix.of fun i j => ((φ (y i + y j) : ℝ) : ℂ)) *ᵥ x) =
      ((∫ t, ‖∑ i, conj (x i) * (Real.exp (-(y i * t)) : ℂ)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← laplace_quadratic_form hint fun i => conj (x i)]
    simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      Complex.conj_conj, fun i j => (hμ (y i + y j) (add_pos (hpos i) (hpos j))).2]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Complex.zero_le_real]
  exact integral_nonneg fun t => by positivity

/-- **The text after Theorem 4.3, for a completely monotone function.** Let `φ` be completely
monotone and not a finite sum `Σ c_s e^{-sy}` with `s, c_s ≥ 0`, which means that its representing
measure has infinite support (`finite_support_iff`). Then the kernel `φ(y+y')` is strictly positive
definite: its matrix at distinct points is positive definite over `ℂ`. For `φ(s) = e^{-s}` this is
false, see `exp_kernel_not_posDef`. -/
theorem completelyMonotone_posDef {n : Type*} [Finite n] (hφ : CompletelyMonotone φ)
    (hfin : ¬ ∃ (S : Finset ℝ) (c : ℝ → ℝ), (∀ s ∈ S, 0 ≤ s ∧ 0 ≤ c s) ∧
      ∀ x, 0 < x → φ x = ∑ s ∈ S, c s * Real.exp (-(x * s)))
    {y : n → ℝ} (hy : Function.Injective y) (hpos : ∀ i, 0 < y i) :
    (Matrix.of fun i j => ((φ (y i + y j) : ℝ) : ℂ)).PosDef := by
  obtain ⟨μ, h0, hμ⟩ := bernstein hφ.smooth hφ.sign
  have key : ∀ S : Set ℝ, S.Finite → μ Sᶜ ≠ 0 := fun S hS hzero =>
    hfin ((finite_support_iff h0 hμ).1 ⟨S, hS, hzero⟩)
  have h1 := laplace_posDef key hy fun i j => (hμ (y i + y j) (add_pos (hpos i) (hpos j))).1
  convert h1 using 4 with i j
  rw [(hμ (y i + y j) (add_pos (hpos i) (hpos j))).2]

end ContextShadow
