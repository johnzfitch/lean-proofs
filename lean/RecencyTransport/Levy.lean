/-
"Identity-Protected Recency Transport", Theorem 5.1, a general fact: a form of Lévy's
convergence theorem for sums `∑ q_n G(x_n)` with weights `q_n ≥ 0` and an even function `G`. Only
the cosine sums `∑ q_n cos(s x_n)` have to converge. Mathlib has the theorem for probability
measures. `discrete_levy` is for weights of sum one, `discrete_levy_density` for weights whose sum
converges to the integral of a density.
-/
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence

namespace RecencyTransport

open MeasureTheory Filter Topology

/-! ### Discrete measures and symmetrized measures -/

/-- The measure with the masses `q n` at the points `x n`. -/
noncomputable def atoms (q x : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun n => ENNReal.ofReal (q n) • Measure.dirac (x n)

lemma isProbabilityMeasure_atoms {q x : ℕ → ℝ} (h0 : ∀ n, 0 ≤ q n) (h1 : HasSum q 1) :
    IsProbabilityMeasure (atoms q x) := ⟨by
  rw [atoms, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 h1.summable, h1.tsum_eq, ENNReal.ofReal_one]⟩

lemma integral_atoms {q x : ℕ → ℝ} (h0 : ∀ n, 0 ≤ q n) (h1 : HasSum q 1) {g : ℝ → ℂ}
    (hg : Continuous g) (hb : ∃ C, ∀ t, ‖g t‖ ≤ C) :
    ∫ t, g t ∂atoms q x = ∑' n, (q n : ℂ) * g (x n) := by
  have := isProbabilityMeasure_atoms (x := x) h0 h1
  obtain ⟨C, hC⟩ := hb
  have hi : Integrable g (atoms q x) :=
    .of_bound hg.aestronglyMeasurable C (.of_forall hC)
  rw [atoms] at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun n => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h0 n), Complex.real_smul]

/-- The mean of a measure on the line and its reflection. -/
noncomputable def symm (μ : Measure ℝ) : Measure ℝ :=
  (2⁻¹ : ENNReal) • (μ + μ.map fun x => -x)

lemma isProbabilityMeasure_symm (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symm μ) := ⟨by
  rw [symm, Measure.smul_apply, Measure.add_apply, Measure.map_apply measurable_neg
    MeasurableSet.univ, Set.preimage_univ, measure_univ, smul_eq_mul, one_add_one_eq_two,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

lemma integral_symm (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℂ} (hg : Continuous g)
    (hb : ∃ C, ∀ t, ‖g t‖ ≤ C) : ∫ t, g t ∂symm μ = ∫ t, (g t + g (-t)) / 2 ∂μ := by
  obtain ⟨C, hC⟩ := hb
  have hi : ∀ μ' : Measure ℝ, IsProbabilityMeasure μ' → Integrable g μ' := fun μ' _ =>
    .of_bound hg.aestronglyMeasurable C (.of_forall hC)
  have hi' : Integrable (fun t => g (-t)) μ :=
    .of_bound (hg.comp continuous_neg).aestronglyMeasurable C (.of_forall fun t => hC _)
  rw [symm, integral_smul_measure, integral_add_measure (hi _ inferInstance) (hi _ inferInstance),
    integral_map measurable_neg.aemeasurable hg.aestronglyMeasurable, integral_div,
    integral_add (hi _ inferInstance) hi', ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Complex.real_smul]
  push_cast
  ring

lemma charFun_symm (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    charFun (symm μ) s = ∫ x, (Real.cos (s * x) : ℂ) ∂μ := by
  rw [charFun_apply_real, integral_symm μ (by fun_prop) ⟨1, fun t => ?_⟩]
  · refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul, Complex.ofReal_neg]
    congr 3; ring
  · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

/-- Lévy's theorem for discrete measures, tested with even functions. If the cosine sums of the
probability weights `q j n` at the points `x j n` converge to the cosine integrals of a probability
measure `ν`, then `∑ q_n G(x_n)` converges to `∫ G dν` for every bounded continuous even `G`. -/
theorem discrete_levy {q x : ℕ → ℕ → ℝ} (h0 : ∀ j n, 0 ≤ q j n) (h1 : ∀ j, HasSum (q j) 1)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ s, Tendsto (fun j => ∑' n, q j n * Real.cos (s * x j n)) atTop
      (𝓝 (∫ t, Real.cos (s * t) ∂ν)))
    {G : ℝ → ℂ} (hG : Continuous G) (hb : ∃ C, ∀ t, ‖G t‖ ≤ C) (he : ∀ t, G (-t) = G t) :
    Tendsto (fun j => ∑' n, (q j n : ℂ) * G (x j n)) atTop (𝓝 (∫ t, G t ∂ν)) := by
  have hp : ∀ j, IsProbabilityMeasure (atoms (q j) (x j)) := fun j =>
    isProbabilityMeasure_atoms (h0 j) (h1 j)
  have hs : ∀ j, IsProbabilityMeasure (symm (atoms (q j) (x j))) := fun j =>
    isProbabilityMeasure_symm _
  have hν : IsProbabilityMeasure (symm ν) := isProbabilityMeasure_symm ν
  have hcos : ∀ s : ℝ, ∃ C, ∀ t : ℝ, ‖(Real.cos (s * t) : ℂ)‖ ≤ C := fun s =>
    ⟨1, fun t => by rw [Complex.norm_real]; exact Real.abs_cos_le_one _⟩
  have key : Tendsto (β := ProbabilityMeasure ℝ) (fun j => ⟨symm (atoms (q j) (x j)), hs j⟩) atTop
      (𝓝 ⟨symm ν, hν⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun s => ?_
    have e1 : ∀ j, charFun (symm (atoms (q j) (x j))) s =
        ((∑' n, q j n * Real.cos (s * x j n) : ℝ) : ℂ) := fun j => by
      rw [charFun_symm, integral_atoms (h0 j) (h1 j) (by fun_prop) (hcos s), Complex.ofReal_tsum]
      exact tsum_congr fun n => by push_cast; rfl
    have e2 : charFun (symm ν) s = ((∫ t, Real.cos (s * t) ∂ν : ℝ) : ℂ) := by
      rw [charFun_symm]; exact integral_ofReal
    change Tendsto (fun j => charFun (symm (atoms (q j) (x j))) s) atTop (𝓝 (charFun (symm ν) s))
    simp only [e1]
    rw [e2]
    exact (Complex.continuous_ofReal.tendsto _).comp (h s)
  obtain ⟨C, hC⟩ := hb
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 key
    (BoundedContinuousFunction.ofNormedAddCommGroup G hG C hC)
  have e3 : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], ∫ t, G t ∂symm μ = ∫ t, G t ∂μ :=
    fun μ _ => by
      rw [integral_symm μ hG ⟨C, hC⟩]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [he]; ring
  change Tendsto (fun j => ∫ t, G t ∂symm (atoms (q j) (x j))) atTop (𝓝 (∫ t, G t ∂symm ν)) at h2
  rw [e3 ν] at h2
  refine h2.congr fun j => ?_
  rw [e3, integral_atoms (h0 j) (h1 j) hG ⟨C, hC⟩]

/-- The same theorem for weights whose sums `M j` need not be one, and a limit measure with the
density `ρ ≥ 0`. -/
theorem discrete_levy_density {q x : ℕ → ℕ → ℝ} (h0 : ∀ j n, 0 ≤ q j n) {M : ℕ → ℝ}
    (h1 : ∀ j, HasSum (q j) (M j)) {ρ : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t) (hρm : Measurable ρ)
    (hρi : Integrable ρ) (hpos : 0 < ∫ t, ρ t)
    (h : ∀ s, Tendsto (fun j => ∑' n, q j n * Real.cos (s * x j n)) atTop
      (𝓝 (∫ t, ρ t * Real.cos (s * t))))
    {G : ℝ → ℂ} (hG : Continuous G) (hb : ∃ C, ∀ t, ‖G t‖ ≤ C) (he : ∀ t, G (-t) = G t) :
    Tendsto (fun j => ∑' n, (q j n : ℂ) * G (x j n)) atTop (𝓝 (∫ t, (ρ t : ℂ) * G t)) := by
  set m := ∫ t, ρ t with hm
  have hM : Tendsto M atTop (𝓝 m) := by
    have := h 0
    simp only [zero_mul, Real.cos_zero, mul_one, (h1 _).tsum_eq] at this
    exact this
  have hM' : ∀ᶠ j in atTop, 0 < M j := hM.eventually (lt_mem_nhds hpos)
  -- the measure with the density `ρ / m`
  set ν : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (ρ t / m) with hν
  have hν1 : IsProbabilityMeasure ν := ⟨by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hρi.div_const m)
        (.of_forall fun t => div_nonneg (hρ t) hpos.le), integral_div, ← hm, div_self hpos.ne',
      ENNReal.ofReal_one]⟩
  have hint : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F),
      ∫ t, g t ∂ν = ∫ t, (ρ t / m) • g t := fun g => by
    rw [hν, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun t => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (div_nonneg (hρ t) hpos.le)]
  -- the weights divided by their sum
  set q' : ℕ → ℕ → ℝ := fun j n => if 0 < M j then q j n / M j else if n = 0 then 1 else 0 with hq'
  have h0' : ∀ j n, 0 ≤ q' j n := fun j n => by
    rw [hq']; simp only
    split_ifs with h2
    · exact div_nonneg (h0 j n) h2.le
    · exact zero_le_one
    · exact le_rfl
  have h1' : ∀ j, HasSum (q' j) 1 := fun j => by
    rw [hq']; simp only
    split_ifs with h2
    · simpa only [div_self h2.ne'] using (h1 j).div_const (M j)
    · exact hasSum_ite_eq 0 1
  have key := discrete_levy (q := q') (x := x) h0' h1' (ν := ν) (fun s => ?_) hG hb he
  · rw [hint] at key
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp hM).mul key
    have e : (m : ℂ) * ∫ t, (ρ t / m) • G t = ∫ t, (ρ t : ℂ) * G t := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t => ?_)
      have : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
      simp only [Complex.real_smul]; push_cast; field_simp
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [hM'] with j hj
    have : (M j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hj.ne'
    rw [Function.comp_apply, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [hq', ite_eq_left hj]
    push_cast; field_simp
  · rw [hint]
    have h2 := (h s).div hM hpos.ne'
    have e : ∫ t, (ρ t / m) • Real.cos (s * t) = (∫ t, ρ t * Real.cos (s * t)) / m := by
      rw [← integral_div]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [smul_eq_mul]; ring
    rw [e]
    refine h2.congr' ?_
    filter_upwards [hM'] with j hj
    rw [Pi.div_apply, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    simp only [hq', ite_eq_left hj]
    ring

end RecencyTransport
