/-
"Every Context Casts a Shadow", Theorem 4.1 and Remark 4.2: the Petersson weights
`w_j = y_j^{2-k} / Σ y_{j'}^{2-k}`.

Theorem 4.1 says that these are the normalized weights that turn a sum over sessions, distributed
by `dμ_k = y^{k-2} dy`, into an integral against `dy`. The statement is made precise in two ways.
For independent samples `y_j` on `[ε, Y]` with the normalized law of `μ_k`, the weighted sums `Σ_j
w_j φ(y_j)` converge almost surely to the mean of `φ` with respect to `dy`, by the strong law of
large numbers. And `y^{2-k}` is, up to a constant, the only continuous weight that does this for
every continuous `φ`.
-/
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ContextShadow

open MeasureTheory Set Filter Topology ProbabilityTheory

/-! ### Definitions -/

/-- The Petersson measure `dμ_k = y^{k-2} dy` on `[ε, Y]`. -/
noncomputable def petM (k ε Y : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc ε Y)).withDensity fun y => ENNReal.ofReal (y ^ (k - 2))

/-- The normalized law of `μ_k` on `[ε, Y]`. -/
noncomputable def petLaw (k ε Y : ℝ) : Measure ℝ := (petM k ε Y univ)⁻¹ • petM k ε Y

/-- The Petersson weights `w_j = y_j^{2-k} / Σ_{j'} y_{j'}^{2-k}` of equation (18). -/
noncomputable def petWeight {ι : Type*} (s : Finset ι) (k : ℝ) (y : ι → ℝ) (j : ι) : ℝ :=
  y j ^ (2 - k) / ∑ i ∈ s, y i ^ (2 - k)

lemma petWeight_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (k : ℝ) {y : ι → ℝ}
    (hy : ∀ j ∈ s, 0 < y j) : ∑ j ∈ s, petWeight s k y j = 1 := by
  have h : 0 < ∑ i ∈ s, y i ^ (2 - k) :=
    Finset.sum_pos (fun j hj => Real.rpow_pos_of_pos (hy j hj) _) hs
  simp only [petWeight]
  rw [← Finset.sum_div, div_self h.ne']

/-! ### Theorem 4.1 -/

variable {k ε Y : ℝ}

lemma measurable_petM_density (k : ℝ) :
    Measurable fun y : ℝ => ENNReal.ofReal (y ^ (k - 2)) := by
  exact (measurable_id.pow_const (k - 2)).ennreal_ofReal

lemma integral_petM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hε : 0 < ε)
    (f : ℝ → E) : ∫ y, f y ∂petM k ε Y = ∫ y in Ioc ε Y, y ^ (k - 2) • f y := by
  rw [petM, integral_withDensity_eq_integral_toReal_smul (measurable_petM_density k)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
  have hy : 0 < y := hε.trans hy.1
  rw [ENNReal.toReal_ofReal (by positivity)]

lemma continuousOn_rpow_Icc (hε : 0 < ε) (p : ℝ) :
    ContinuousOn (fun y : ℝ => y ^ p) (Icc ε Y) := fun _ hy =>
  (Real.continuousAt_rpow_const _ _ (Or.inl (hε.trans_le hy.1).ne')).continuousWithinAt

lemma petM_univ (hε : 0 < ε) (hY : ε < Y) : petM k ε Y univ ≠ 0 ∧ petM k ε Y univ ≠ ⊤ := by
  have h1 : petM k ε Y univ = ∫⁻ y in Ioc ε Y, ENNReal.ofReal (y ^ (k - 2)) := by
    rw [petM, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h2 : IntegrableOn (fun y : ℝ => y ^ (k - 2)) (Ioc ε Y) :=
    ((continuousOn_rpow_Icc hε _).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  constructor
  · rw [h1, Ne, lintegral_eq_zero_iff (measurable_petM_density k)]
    intro h3
    have h4 := (ae_restrict_iff' measurableSet_Ioc).1 h3
    have h5 : volume (Ioc ε Y) = 0 := by
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h4)
      simp only [mem_ofPred_eq, Classical.not_imp]
      refine ⟨hy, ?_⟩
      have : 0 < y ^ (k - 2) := Real.rpow_pos_of_pos (hε.trans hy.1) _
      simpa using this
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h5
    linarith
  · rw [h1]
    exact h2.lintegral_lt_top.ne

lemma isProbabilityMeasure_petLaw (hε : 0 < ε) (hY : ε < Y) :
    IsProbabilityMeasure (petLaw k ε Y) := by
  obtain ⟨h1, h2⟩ := petM_univ (k := k) hε hY
  exact ⟨by rw [petLaw, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h1 h2]⟩

/-- **Theorem 4.1, the change of measure**: against the law of the sessions the function
`y^{2-k} φ(y)` has the integral of `φ` against `dy`, up to the normalization. -/
theorem integral_petLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hε : 0 < ε)
    (φ : ℝ → E) : ∫ y, y ^ (2 - k) • φ y ∂petLaw k ε Y =
      (petM k ε Y univ)⁻¹.toReal • ∫ y in Ioc ε Y, φ y := by
  rw [petLaw, integral_smul_measure, integral_petM hε]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
  have hy : 0 < y := hε.trans hy.1
  rw [smul_smul, ← Real.rpow_add hy]
  norm_num

/-- The strong law of large numbers for `y^{2-k} ψ(y)`. -/
lemma strong_law_petLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (hε : 0 < ε) (hY : ε < Y) {y : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (y j)) (hindep : Pairwise fun i j => IndepFun (y i) (y j) P)
    (hlaw : ∀ j, P.map (y j) = petLaw k ε Y) {ψ : ℝ → E} (hψ : Continuous ψ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ •
      ∑ j ∈ Finset.range n, (y j ω) ^ (2 - k) • ψ (y j ω)) atTop
      (𝓝 ((petM k ε Y univ)⁻¹.toReal • ∫ t in Ioc ε Y, ψ t)) := by
  have hprob := isProbabilityMeasure_petLaw (k := k) hε hY
  -- the law is carried by `(ε, Y]`
  have hsupp : ∀ᵐ x ∂petLaw k ε Y, x ∈ Ioc ε Y := by
    rw [petLaw]
    refine Measure.ae_smul_measure ?_ _
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hident : ∀ j, IdentDistrib (y j) (y 0) P P := fun j =>
    ⟨(hmeas j).aemeasurable, (hmeas 0).aemeasurable, by rw [hlaw, hlaw]⟩
  have hm : Measurable fun x : ℝ => x ^ (2 - k) • ψ x :=
    (measurable_id.pow_const (2 - k)).smul hψ.measurable
  have hbd : ∃ C, ∀ x ∈ Icc ε Y, ‖x ^ (2 - k) • ψ x‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn ((continuousOn_rpow_Icc hε _).smul hψ.continuousOn)
  obtain ⟨C, hC⟩ := hbd
  have hint : Integrable (fun x : ℝ => x ^ (2 - k) • ψ x) (petLaw k ε Y) := by
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    filter_upwards [hsupp] with x hx using hC x (Ioc_subset_Icc_self hx)
  have h1 := strong_law_ae (μ := P) (fun j ω => (y j ω) ^ (2 - k) • ψ (y j ω))
    (by
      have := (integrable_map_measure (μ := P) (f := y 0) (g := fun x => x ^ (2 - k) • ψ x)
        hm.aestronglyMeasurable (hmeas 0).aemeasurable).1 (by rw [hlaw]; exact hint)
      exact this)
    (fun i j hij => (hindep hij).comp hm hm) fun j => (hident j).comp hm
  have h2 : ∫ ω, (y 0 ω) ^ (2 - k) • ψ (y 0 ω) ∂P =
      (petM k ε Y univ)⁻¹.toReal • ∫ t in Ioc ε Y, ψ t := by
    rw [← integral_petLaw hε, ← hlaw 0,
      integral_map (hmeas 0).aemeasurable hm.aestronglyMeasurable]
  rw [← h2]
  exact h1

/-- **Theorem 4.1.** Let the recencies `y_0, y_1, …` be independent with the normalized law of the
Petersson measure `y^{k-2} dy` on `[ε, Y]`, `0 < ε < Y`. Then for every continuous `φ`, with values
in a separable Banach space, the sums `Σ_{j<n} w_j φ(y_j)` with the normalized weights
`w_j = y_j^{2-k} / Σ_{j'<n} y_{j'}^{2-k}` converge almost surely to the mean
`(Y-ε)^{-1} ∫_ε^Y φ(y) dy`. -/
theorem petersson_weights {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (hε : 0 < ε) (hY : ε < Y) {y : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (y j)) (hindep : Pairwise fun i j => IndepFun (y i) (y j) P)
    (hlaw : ∀ j, P.map (y j) = petLaw k ε Y) {φ : ℝ → E} (hφ : Continuous φ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      petWeight (Finset.range n) k (fun j => y j ω) j • φ (y j ω)) atTop
      (𝓝 ((Y - ε)⁻¹ • ∫ t in Ioc ε Y, φ t)) := by
  have hYε : 0 < Y - ε := by linarith
  obtain ⟨hz0, hz1⟩ := petM_univ (k := k) hε hY
  have hzpos : 0 < (petM k ε Y univ)⁻¹.toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hz1) (ENNReal.inv_ne_top.2 hz0)
  have hone := strong_law_petLaw hε hY hmeas hindep hlaw (ψ := fun _ => (1 : ℝ)) continuous_const
  filter_upwards [strong_law_petLaw hε hY hmeas hindep hlaw hφ, hone] with ω h1 h2
  set z : ℝ := (petM k ε Y univ)⁻¹.toReal with hz
  have h3 : z • ∫ _ in Ioc ε Y, (1 : ℝ) = z * (Y - ε) := by
    simp [hYε.le]
  rw [h3] at h2
  have h4 := (h2.inv₀ (by positivity)).smul h1
  have h5 : (z * (Y - ε))⁻¹ • z • ∫ t in Ioc ε Y, φ t = (Y - ε)⁻¹ • ∫ t in Ioc ε Y, φ t := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [h5] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [petWeight, smul_eq_mul, mul_one]
  rw [mul_inv, inv_inv, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

/-- **Theorem 4.1, uniqueness.** If a weight `ρ`, continuous on `[ε, Y]`, turns the Petersson
measure into a multiple of `dy`, that is `∫ ρ φ dμ_k = c ∫_ε^Y φ dy` for every continuous `φ`,
then `ρ(y) = c y^{2-k}` on `[ε, Y]`. -/
theorem petersson_weights_unique (hε : 0 < ε) (hY : ε < Y) {ρ : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc ε Y)) {c : ℝ}
    (h : ∀ φ : ℝ → ℝ, Continuous φ → ∫ y, ρ y * φ y ∂petM k ε Y = c * ∫ y in Ioc ε Y, φ y) :
    ∀ y ∈ Icc ε Y, ρ y = c * y ^ (2 - k) := by
  set u : ℝ → ℝ := fun y => y ^ (k - 2) * ρ y - c with hu
  have huc : ContinuousOn u (Icc ε Y) :=
    ((continuousOn_rpow_Icc hε _).mul hρ).sub continuousOn_const
  set φ : ℝ → ℝ := IccExtend hY.le ((Icc ε Y).domRestrict u) with hφ
  have hφc : Continuous φ := huc.domRestrict.Icc_extend'
  have hφu : ∀ y ∈ Icc ε Y, φ y = u y := fun y hy => by rw [hφ, IccExtend_of_mem _ _ hy]; rfl
  have h1 := h φ hφc
  rw [integral_petM hε, ← integral_const_mul] at h1
  have hi1 : IntegrableOn (fun y => y ^ (k - 2) • (ρ y * φ y)) (Ioc ε Y) :=
    (((continuousOn_rpow_Icc hε _).smul (hρ.mul hφc.continuousOn)).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun y => c * φ y) (Ioc ε Y) :=
    ((hφc.const_mul c).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have h2 : ∫ y in ε..Y, u y ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le hY.le]
    rw [← sub_eq_zero, ← integral_sub hi1 hi2] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    rw [hφu y (Ioc_subset_Icc_self hy), hu]
    simp only [smul_eq_mul]; ring
  intro y hy
  have h3 : u y = 0 := by
    by_contra h0
    have h4 := intervalIntegral.integral_pos (f := fun y => u y ^ 2) hY (huc.pow 2)
      (fun x _ => sq_nonneg _) ⟨y, hy, by positivity⟩
    exact h4.ne' h2
  have hy0 : 0 < y := hε.trans_le hy.1
  have h4 : y ^ (2 - k) * y ^ (k - 2) = 1 := by
    rw [← Real.rpow_add hy0]; norm_num
  rw [hu] at h3
  simp only at h3
  linear_combination y ^ (2 - k) * h3 - ρ y * h4

/-! ### Remark 4.2 -/

/-- The covariance of two functions on a finite set under the weights `w`. -/
def covW {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) : ℝ :=
  ∑ j ∈ s, w j * (a j * b j) - (∑ j ∈ s, w j * a j) * ∑ j ∈ s, w j * b j

/-- **Remark 4.2.** `d/dk Σ_j w_j(k) D_j = -Cov_{w(k)}(log y, D)`. -/
theorem hasDerivAt_petWeight {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {y : ι → ℝ}
    (hy : ∀ j ∈ s, 0 < y j) (D : ι → ℝ) (k : ℝ) :
    HasDerivAt (fun k => ∑ j ∈ s, petWeight s k y j * D j)
      (-covW s (petWeight s k y) (fun j => Real.log (y j)) D) k := by
  have h1 : ∀ j ∈ s, HasDerivAt (fun k : ℝ => y j ^ (2 - k))
      (-(Real.log (y j) * y j ^ (2 - k))) k := by
    intro j hj
    have h2 := ((hasDerivAt_id k).const_sub 2).const_rpow (hy j hj)
    exact h2.congr_deriv (by simp only [id_eq]; ring)
  set S : ℝ := ∑ i ∈ s, y i ^ (2 - k) with hS
  have hS0 : 0 < S := Finset.sum_pos (fun j hj => Real.rpow_pos_of_pos (hy j hj) _) hs
  have h2 : HasDerivAt (fun k : ℝ => ∑ i ∈ s, y i ^ (2 - k))
      (∑ i ∈ s, -(Real.log (y i) * y i ^ (2 - k))) k := HasDerivAt.fun_sum h1
  have h3 : HasDerivAt (fun k : ℝ => ∑ i ∈ s, y i ^ (2 - k) * D i)
      (∑ i ∈ s, -(Real.log (y i) * y i ^ (2 - k)) * D i) k :=
    HasDerivAt.fun_sum fun j hj => (h1 j hj).mul_const (D j)
  have h4 : (fun k => ∑ j ∈ s, petWeight s k y j * D j) =
      fun k => (∑ i ∈ s, y i ^ (2 - k) * D i) / ∑ i ∈ s, y i ^ (2 - k) := by
    funext k
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [petWeight]; ring
  rw [h4]
  refine (h3.div h2 hS0.ne').congr_deriv ?_
  rw [covW]
  have e1 : ∑ j ∈ s, petWeight s k y j * (Real.log (y j) * D j) =
      (∑ i ∈ s, Real.log (y i) * y i ^ (2 - k) * D i) / S := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [petWeight]; ring
  have e2 : ∑ j ∈ s, petWeight s k y j * Real.log (y j) =
      (∑ i ∈ s, Real.log (y i) * y i ^ (2 - k)) / S := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [petWeight]; ring
  have e3 : ∑ j ∈ s, petWeight s k y j * D j = (∑ i ∈ s, y i ^ (2 - k) * D i) / S := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [petWeight]; ring
  rw [e1, e2, e3]
  simp only [neg_mul, Finset.sum_neg_distrib]
  rw [← hS]
  field_simp
  ring

/-- **Remark 4.2.** At an interior extremum of the distortion, log-recency is uncorrelated with
distortion. -/
theorem covW_eq_zero_of_isLocalExtr {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {y : ι → ℝ}
    (hy : ∀ j ∈ s, 0 < y j) (D : ι → ℝ) {k : ℝ}
    (hk : IsLocalExtr (fun k => ∑ j ∈ s, petWeight s k y j * D j) k) :
    covW s (petWeight s k y) (fun j => Real.log (y j)) D = 0 := by
  have h := hk.hasDerivAt_eq_zero (hasDerivAt_petWeight hs hy D k)
  linarith

/-- **Remark 4.2.** For `k = 2` the weights are uniform. -/
theorem petWeight_two {ι : Type*} (s : Finset ι) (y : ι → ℝ) (j : ι) :
    petWeight s 2 y j = (s.card : ℝ)⁻¹ := by
  simp [petWeight]

/-- **Remark 4.2.** The weights `y^{k-1}` for sessions equally spaced in time agree with the
Petersson weights `y^{2-k}` exactly when `k = 3/2`. -/
theorem weights_agree_iff (k : ℝ) :
    (∀ y : ℝ, 0 < y → y ^ (k - 1) = y ^ (2 - k)) ↔ k = 3 / 2 := by
  constructor
  · intro h
    have h1 := congrArg Real.log (h (Real.exp 1) (Real.exp_pos 1))
    rw [Real.log_rpow (Real.exp_pos 1), Real.log_rpow (Real.exp_pos 1), Real.log_exp] at h1
    linarith
  · rintro rfl y _
    norm_num

end ContextShadow
