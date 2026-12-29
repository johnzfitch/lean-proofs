/-
"Ramanujan's Completion Machine", Section 16: the variance floor for geometric weights
(Theorem 16.12) and the failure of absoluteness for `k < 2` (Corollary 16.13).

The random variables are real. The limit variable `Z = (1-ρ) ∑ ρ^j ξ_j` is the sum of a series that
converges almost surely. The paper obtains the convergence in distribution from convergence in `L²`.
Here the weighted averages converge to `μ₀ + Z` almost surely, which gives convergence in
probability and in distribution. The mean of `Z` is computed term by term and its variance in the
Hilbert space `L²(P)`. For the indexing by age the average has the same law as for the other
indexing. The statements on the weights `y_j^{2-k}` use the library `GroundState`.
-/
import GroundState.Convergence
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

namespace CompletionMachine

open MeasureTheory ProbabilityTheory Filter Topology Finset GroundState

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Independent and identically distributed noise of mean `0` and variance `σ²`. -/
structure IsIID (P : Measure Ω) (ξ : ℕ → Ω → ℝ) (σ : ℝ) : Prop where
  indep : iIndepFun ξ P
  ident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P
  memLp : MemLp (ξ 0) 2 P
  mean : ∫ ω, ξ 0 ω ∂P = 0
  var : ∫ ω, ξ 0 ω ^ 2 ∂P = σ ^ 2

namespace IsIID

variable {ξ : ℕ → Ω → ℝ} {σ : ℝ} (h : IsIID P ξ σ)
include h

lemma memLp_two (n : ℕ) : MemLp (ξ n) 2 P := (h.ident n).memLp_iff.2 h.memLp

lemma mean_eq (n : ℕ) : ∫ ω, ξ n ω ∂P = 0 := (h.ident n).integral_eq.trans h.mean

lemma var_eq (n : ℕ) : ∫ ω, ξ n ω ^ 2 ∂P = σ ^ 2 := (h.ident n).sq.integral_eq.trans h.var

lemma mul_eq {m n : ℕ} (hmn : m ≠ n) : ∫ ω, ξ m ω * ξ n ω ∂P = 0 := by
  rw [(h.indep.indepFun hmn).integral_fun_mul_eq_mul_integral
    (h.memLp_two m).aestronglyMeasurable (h.memLp_two n).aestronglyMeasurable, h.mean_eq, zero_mul]

/-- Independent noise is uncorrelated noise. -/
lemma isNoise : IsNoise P ξ σ where
  memLp := h.memLp_two
  mean := h.mean_eq
  var n := by simp only [Real.norm_eq_abs, sq_abs]; exact h.var_eq n
  uncorr m n hmn := by
    simp only [RCLike.inner_apply, conj_trivial]; exact h.mul_eq hmn.symm

end IsIID

/-! ### The geometric weights -/

/-- The weights `w_j = (1-ρ) ρ^j / (1-ρ^N)`. -/
noncomputable def geomWeight (ρ : ℝ) (N j : ℕ) : ℝ := (1 - ρ) * ρ ^ j / (1 - ρ ^ N)

/-- The weighted average `c₀^{(N)} = ∑_{j<N} w_j (μ₀ + ξ_j)`. -/
noncomputable def geomMean (ρ μ₀ : ℝ) (ξ : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ range N, geomWeight ρ N j * (μ₀ + ξ j ω)

/-- The effective sample size `N_eff(N) = 1 / ∑ w_j²`. -/
noncomputable def geomNeff (ρ : ℝ) (N : ℕ) : ℝ := 1 / ∑ j ∈ range N, geomWeight ρ N j ^ 2

section Weights

variable {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
include h0 h1

lemma one_sub_pow_pos {N : ℕ} (hN : N ≠ 0) : 0 < 1 - ρ ^ N := sub_pos.2 (pow_lt_one₀ h0.le h1 hN)

lemma sum_geomWeight {N : ℕ} (hN : N ≠ 0) : ∑ j ∈ range N, geomWeight ρ N j = 1 := by
  have h2 := (one_sub_pow_pos h0 h1 hN).ne'
  simp only [geomWeight]
  rw [← sum_div, ← mul_sum, mul_neg_geom_sum, div_self h2]

omit h0 in
/-- The weights are the normalized weights `ρ^j`. -/
lemma geomWeight_eq (N : ℕ) : geomWeight ρ N = weight (fun j => ρ ^ j) N := by
  have h2 : (1 : ℝ) - ρ ≠ 0 := (sub_pos.2 h1).ne'
  have h3 : ∑ i ∈ range N, ρ ^ i = (1 - ρ ^ N) / (1 - ρ) := by
    rw [eq_div_iff h2, geom_sum_mul_neg]
  funext j
  rw [geomWeight, weight, h3, div_div_eq_mul_div, mul_comm]

lemma sum_geomWeight_sq (N : ℕ) : ∑ j ∈ range N, geomWeight ρ N j ^ 2 =
    (1 - ρ) ^ 2 * ((1 - (ρ ^ 2) ^ N) / (1 - ρ ^ 2)) / (1 - ρ ^ N) ^ 2 := by
  have h2 : (1 : ℝ) - ρ ^ 2 ≠ 0 := by nlinarith
  have h3 : ∑ i ∈ range N, (ρ ^ 2) ^ i = (1 - (ρ ^ 2) ^ N) / (1 - ρ ^ 2) := by
    rw [eq_div_iff h2, geom_sum_mul_neg]
  rw [← h3, mul_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [geomWeight, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j]

/-- **Theorem 16.12(3)**, first limit: `∑ w_j² → (1-ρ)/(1+ρ)`. -/
theorem tendsto_sum_geomWeight_sq :
    Tendsto (fun N => ∑ j ∈ range N, geomWeight ρ N j ^ 2) atTop (𝓝 ((1 - ρ) / (1 + ρ))) := by
  have h2 : (1 : ℝ) - ρ ^ 2 ≠ 0 := by nlinarith
  have h3 : (1 : ℝ) + ρ ≠ 0 := by linarith
  have a1 : Tendsto (fun N : ℕ => ρ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1
  have a2 : Tendsto (fun N : ℕ => (ρ ^ 2) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith)
  have a3 := (((a2.const_sub 1).div_const (1 - ρ ^ 2)).const_mul ((1 - ρ) ^ 2)).div
    ((a1.const_sub 1).pow 2) (by norm_num)
  refine (a3.congr fun N => (sum_geomWeight_sq h0 h1 N).symm).trans (le_of_eq ?_)
  congr 1
  field_simp
  ring

/-- **Theorem 16.12(3)**, second limit: `N_eff(N) → (1+ρ)/(1-ρ)`. -/
theorem tendsto_geomNeff : Tendsto (geomNeff ρ) atTop (𝓝 ((1 + ρ) / (1 - ρ))) := by
  have h3 : (1 - ρ) / (1 + ρ) ≠ 0 := (div_pos (sub_pos.2 h1) (by linarith)).ne'
  have := (tendsto_sum_geomWeight_sq h0 h1).inv₀ h3
  rw [inv_div] at this
  exact this.congr fun N => (one_div _).symm

end Weights

/-! ### Theorem 16.12 -/

section Floor

variable [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {σ ρ : ℝ}

omit [MeasurableSpace Ω] in
lemma geomMean_eq (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) (ξ : ℕ → Ω → ℝ) {N : ℕ} (hN : N ≠ 0) (ω : Ω) :
    geomMean ρ μ₀ ξ N ω = μ₀ + (1 - ρ) / (1 - ρ ^ N) * ∑ j ∈ range N, ρ ^ j * ξ j ω := by
  simp only [geomMean, mul_add]
  rw [sum_add_distrib, ← sum_mul, sum_geomWeight h0 h1 hN, one_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [geomWeight]; ring

omit [IsProbabilityMeasure P] in
lemma memLp_noiseSum (h : IsIID P ξ σ) (ρ : ℝ) (N : ℕ) :
    MemLp (fun ω => ∑ j ∈ range N, ρ ^ j * ξ j ω) 2 P :=
  memLp_finsetSum _ fun j _ => (h.memLp_two j).const_mul _

lemma memLp_geomMean (h : IsIID P ξ σ) (ρ μ₀ : ℝ) (N : ℕ) : MemLp (geomMean ρ μ₀ ξ N) 2 P :=
  memLp_finsetSum _ fun j _ => ((memLp_const μ₀).add (h.memLp_two j)).const_mul _

/-- **Theorem 16.12(1)**: `E[c₀^{(N)}] = μ₀`. -/
theorem integral_geomMean (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) {N : ℕ}
    (hN : N ≠ 0) : ∫ ω, geomMean ρ μ₀ ξ N ω ∂P = μ₀ := by
  have hi : ∀ j, Integrable (ξ j) P := fun j => (h.memLp_two j).integrable one_le_two
  simp only [geomMean]
  have hj : ∀ j ∈ range N, Integrable (fun ω => geomWeight ρ N j * (μ₀ + ξ j ω)) P :=
    fun j _ => ((integrable_const μ₀).add (hi j)).const_mul _
  rw [integral_finsetSum _ hj]
  have : ∀ j ∈ range N, ∫ ω, geomWeight ρ N j * (μ₀ + ξ j ω) ∂P = geomWeight ρ N j * μ₀ :=
    fun j _ => by
      rw [integral_const_mul, integral_add (integrable_const μ₀) (hi j), h.mean_eq j]; simp
  rw [sum_congr rfl this, ← sum_mul, sum_geomWeight h0 h1 hN, one_mul]

/-- **Theorem 16.12(2)**: `Var(c₀^{(N)}) = σ² ∑ w_j² = σ² / N_eff(N)`. -/
theorem variance_geomMean (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) {N : ℕ}
    (hN : N ≠ 0) :
    variance (geomMean ρ μ₀ ξ N) P = σ ^ 2 * ∑ j ∈ range N, geomWeight ρ N j ^ 2 ∧
      variance (geomMean ρ μ₀ ξ N) P = σ ^ 2 / geomNeff ρ N := by
  have h2 : variance (geomMean ρ μ₀ ξ N) P = σ ^ 2 * ∑ j ∈ range N, geomWeight ρ N j ^ 2 := by
    rw [variance_eq_integral (memLp_geomMean h ρ μ₀ N).aestronglyMeasurable.aemeasurable,
      integral_geomMean h h0 h1 μ₀ hN]
    have e : ∀ ω, (geomMean ρ μ₀ ξ N ω - μ₀) ^ 2 = ‖∑ j ∈ range N, geomWeight ρ N j • ξ j ω‖ ^ 2 :=
      fun ω => by
        rw [Real.norm_eq_abs, sq_abs]
        congr 1
        simp only [geomMean, mul_add, smul_eq_mul]
        rw [sum_add_distrib, ← sum_mul, sum_geomWeight h0 h1 hN, one_mul, add_sub_cancel_left]
    simp only [e]
    rw [integral_norm_sq_sum _ _ (fun j _ => h.memLp_two j)
      fun i _ j _ hij => h.isNoise.uncorr i j hij, mul_sum]
    exact sum_congr rfl fun j _ => by rw [h.isNoise.var, mul_comm]
  exact ⟨h2, by rw [h2, geomNeff, div_div_eq_mul_div, div_one]⟩

/-- **Theorem 16.12(3)**, third limit: `Var(c₀^{(N)}) → σ² (1-ρ)/(1+ρ)`. -/
theorem tendsto_variance_geomMean (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) :
    Tendsto (fun N => variance (geomMean ρ μ₀ ξ N) P) atTop
      (𝓝 (σ ^ 2 * ((1 - ρ) / (1 + ρ)))) := by
  refine ((tendsto_sum_geomWeight_sq h0 h1).const_mul (σ ^ 2)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  exact (variance_geomMean h h0 h1 μ₀ hN).1.symm

/-- The random variable `Z = (1-ρ) ∑_{j ≥ 0} ρ^j ξ_j`. -/
noncomputable def limitNoise (ρ : ℝ) (ξ : ℕ → Ω → ℝ) (ω : Ω) : ℝ := (1 - ρ) * ∑' j, ρ ^ j * ξ j ω

omit [IsProbabilityMeasure P] in
lemma integral_norm_term [IsFiniteMeasure P] (h : IsIID P ξ σ) (h0 : 0 < ρ) (j : ℕ) :
    ∫ ω, ‖ρ ^ j * ξ j ω‖ ∂P = ρ ^ j * ∫ ω, ‖ξ 0 ω‖ ∂P := by
  simp only [norm_mul, Real.norm_of_nonneg (pow_pos h0 j).le]
  rw [integral_const_mul, (h.ident j).norm.integral_eq]

/-- The series that defines `Z` converges absolutely almost surely. -/
theorem ae_summable_noise (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∀ᵐ ω ∂P, Summable fun j => ρ ^ j * ξ j ω := by
  have hi : ∀ j, Integrable (fun ω => ρ ^ j * ξ j ω) P :=
    fun j => ((h.memLp_two j).integrable one_le_two).const_mul _
  have hs : Summable fun j => ∫ ω, ‖ρ ^ j * ξ j ω‖ ∂P := by
    simp only [integral_norm_term h h0]
    exact (summable_geometric_of_lt_one h0.le h1).mul_right _
  have h2 : ∫⁻ ω, ∑' j, ‖ρ ^ j * ξ j ω‖ₑ ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun j => (hi j).1.enorm]
    have e : ∀ j, ∫⁻ ω, ‖ρ ^ j * ξ j ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, ‖ρ ^ j * ξ j ω‖ ∂P) :=
      fun j => (ofReal_integral_norm_eq_lintegral_enorm (hi j)).symm
    simp only [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j => (hi j).1.enorm) h2] with ω hω
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 hω.ne)

/-- `E[Z] = 0`. -/
theorem integral_limitNoise (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∫ ω, limitNoise ρ ξ ω ∂P = 0 := by
  have hs : Summable fun j => ∫ ω, ‖ρ ^ j * ξ j ω‖ ∂P := by
    simp only [integral_norm_term h h0]
    exact (summable_geometric_of_lt_one h0.le h1).mul_right _
  simp only [limitNoise]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm
    (fun j => ((h.memLp_two j).integrable one_le_two).const_mul _) hs]
  simp only [integral_const_mul, h.mean_eq, mul_zero, tsum_zero]

/-- The noise `ξ_j` as an element of `L²(P)`. -/
noncomputable def noiseVec (h : IsIID P ξ σ) (j : ℕ) : Lp ℝ 2 P := (h.memLp_two j).toLp

omit [IsProbabilityMeasure P] in
lemma inner_noiseVec (h : IsIID P ξ σ) (i j : ℕ) :
    inner ℝ (noiseVec h i) (noiseVec h j) = if i = j then σ ^ 2 else 0 := by
  rw [L2.inner_def]
  have e : ∫ ω, inner ℝ (noiseVec h i ω) (noiseVec h j ω) ∂P = ∫ ω, ξ i ω * ξ j ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [(h.memLp_two i).coeFn_toLp, (h.memLp_two j).coeFn_toLp] with ω h2 h3
    rw [noiseVec, noiseVec, h2, h3, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [e]
  split_ifs with hij
  · subst hij
    simp only [← sq]
    exact h.var_eq i
  · exact h.mul_eq hij

/-- The variance of the sum of the series: `E[(∑ ρ^j ξ_j)²] = σ² / (1-ρ²)`. The sum is square
integrable. -/
theorem noiseSeries_sq (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    MemLp (fun ω => ∑' j, ρ ^ j * ξ j ω) 2 P ∧
      ∫ ω, (∑' j, ρ ^ j * ξ j ω) ^ 2 ∂P = σ ^ 2 / (1 - ρ ^ 2) := by
  set x := noiseVec h
  have hnorm : ∀ j, ‖x j‖ = |σ| := fun j => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, ← real_inner_self_eq_norm_sq,
      inner_noiseVec, ite_eq_left rfl]
  have hs : Summable fun j => ρ ^ j • x j := by
    refine Summable.of_norm ?_
    simp only [norm_smul, hnorm, Real.norm_of_nonneg (pow_pos h0 _).le]
    exact (summable_geometric_of_lt_one h0.le h1).mul_right _
  set Y := ∑' j, ρ ^ j • x j
  have hY : HasSum (fun j => ρ ^ j • x j) Y := hs.hasSum
  -- the sum in `L²` is the sum of the series
  have hpart : ∀ N, (∑ j ∈ range N, ρ ^ j • x j : Lp ℝ 2 P) =ᵐ[P]
      fun ω => ∑ j ∈ range N, ρ ^ j * ξ j ω := fun N => by
    have e : (∑ j ∈ range N, ρ ^ j • x j : Lp ℝ 2 P) = (memLp_noiseSum h ρ N).toLp := by
      induction N with
      | zero =>
        refine Lp.ext ?_
        filter_upwards [(memLp_noiseSum h ρ 0).coeFn_toLp] with ω h3
        rw [h3]
        simp
      | succ N ih =>
        rw [sum_range_succ, ih]
        change (memLp_noiseSum h ρ N).toLp + ρ ^ N • (h.memLp_two N).toLp = _
        rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        refine .of_forall fun ω => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_range_succ]
    rw [e]
    exact MemLp.coeFn_toLp _
  have hae : (Y : Ω → ℝ) =ᵐ[P] fun ω => ∑' j, ρ ^ j * ξ j ω := by
    refine tendstoInMeasure_ae_unique (u := atTop)
      (f := fun N ω => ∑ j ∈ range N, ρ ^ j * ξ j ω) ?_ ?_
    · exact (tendstoInMeasure_of_tendsto_Lp hY.tendsto_sum_nat).congr_left hpart
    · refine tendstoInMeasure_of_tendsto_ae
        (fun N => (memLp_noiseSum h ρ N).aestronglyMeasurable) ?_
      filter_upwards [ae_summable_noise h h0 h1] with ω hω
      exact hω.hasSum.tendsto_sum_nat
  -- the norm
  have h2 : ∀ i, inner ℝ (x i) Y = ρ ^ i * σ ^ 2 := fun i => by
    have a := (innerSL ℝ (x i)).hasSum hY
    simp only [innerSL_apply_apply, inner_smul_right, x, inner_noiseVec, mul_ite, mul_zero] at a
    have b := hasSum_single (f := fun j => if i = j then ρ ^ j * σ ^ 2 else 0) i
      fun j hj => ite_eq_right (Ne.symm hj)
    rw [ite_eq_left rfl] at b
    exact a.unique b
  have h2' : ∀ i, inner ℝ Y (x i) = ρ ^ i * σ ^ 2 := fun i => by rw [real_inner_comm, h2]
  have h3 : inner ℝ Y Y = σ ^ 2 / (1 - ρ ^ 2) := by
    have a := (innerSL ℝ Y).hasSum hY
    simp only [innerSL_apply_apply, inner_smul_right, h2'] at a
    refine a.unique ?_
    have hr : ρ ^ 2 < 1 := by nlinarith
    have b := (hasSum_geometric_of_lt_one (sq_nonneg ρ) hr).mul_right (σ ^ 2)
    rw [inv_mul_eq_div] at b
    convert b using 2 with j
    ring
  refine ⟨(memLp_congr_ae hae).1 (Lp.memLp Y), ?_⟩
  rw [← h3, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  rw [hω, RCLike.inner_apply, conj_trivial, sq]

lemma memLp_limitNoise (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    MemLp (limitNoise ρ ξ) 2 P := (noiseSeries_sq h h0 h1).1.const_mul _

/-- `Var(Z) = σ² (1-ρ)/(1+ρ)`. -/
theorem variance_limitNoise (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    variance (limitNoise ρ ξ) P = σ ^ 2 * ((1 - ρ) / (1 + ρ)) := by
  rw [variance_of_integral_eq_zero (memLp_limitNoise h h0 h1).aestronglyMeasurable.aemeasurable
    (integral_limitNoise h h0 h1)]
  simp only [limitNoise, mul_pow]
  rw [integral_const_mul, (noiseSeries_sq h h0 h1).2]
  have h2 : (1 : ℝ) - ρ ^ 2 ≠ 0 := by nlinarith
  have h3 : (1 : ℝ) + ρ ≠ 0 := by linarith
  field_simp
  ring

/-- The weighted averages converge to `μ₀ + Z` almost surely. -/
theorem ae_tendsto_geomMean (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun N => geomMean ρ μ₀ ξ N ω) atTop (𝓝 (μ₀ + limitNoise ρ ξ ω)) := by
  filter_upwards [ae_summable_noise h h0 h1] with ω hω
  have a1 : Tendsto (fun N : ℕ => ρ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1
  have a2 := (((tendsto_const_nhds (x := 1 - ρ)).div (a1.const_sub 1) (by norm_num)).mul
    hω.hasSum.tendsto_sum_nat).const_add μ₀
  rw [sub_zero, div_one] at a2
  refine a2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  exact (geomMean_eq h0 h1 μ₀ ξ hN ω).symm

lemma tendstoInMeasure_geomMean (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) :
    TendstoInMeasure P (geomMean ρ μ₀ ξ) atTop fun ω => μ₀ + limitNoise ρ ξ ω :=
  tendstoInMeasure_of_tendsto_ae (fun N => (memLp_geomMean h ρ μ₀ N).aestronglyMeasurable)
    (ae_tendsto_geomMean h h0 h1 μ₀)

/-- **Theorem 16.12(4)** (Variance floor), convergence in distribution: `c₀^{(N)}` converges in
distribution to `μ₀ + Z`, where `Z` has mean `0` and variance `σ² (1-ρ)/(1+ρ)`. -/
theorem geomMean_tendstoInDistribution (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) :
    TendstoInDistribution (geomMean ρ μ₀ ξ) atTop (fun ω => μ₀ + limitNoise ρ ξ ω) (fun _ => P) P ∧
      ∫ ω, limitNoise ρ ξ ω ∂P = 0 ∧ variance (limitNoise ρ ξ) P = σ ^ 2 * ((1 - ρ) / (1 + ρ)) :=
  ⟨(tendstoInMeasure_geomMean h h0 h1 μ₀).tendstoInDistribution
    fun N => (memLp_geomMean h ρ μ₀ N).aestronglyMeasurable.aemeasurable,
    integral_limitNoise h h0 h1, variance_limitNoise h h0 h1⟩

/-- **Theorem 16.12(4)**, last statement: if `σ² > 0` then `c₀^{(N)}` does not converge to `μ₀` in
probability. -/
theorem geomMean_not_tendstoInMeasure (h : IsIID P ξ σ) (hσ : σ ≠ 0) (h0 : 0 < ρ) (h1 : ρ < 1)
    (μ₀ : ℝ) : ¬ TendstoInMeasure P (geomMean ρ μ₀ ξ) atTop fun _ => μ₀ := by
  intro hc
  have h2 := tendstoInMeasure_ae_unique (tendstoInMeasure_geomMean h h0 h1 μ₀) hc
  have h3 : variance (limitNoise ρ ξ) P = 0 := by
    have h4 : limitNoise ρ ξ =ᵐ[P] fun _ => 0 := by
      filter_upwards [h2] with ω hω
      linarith
    rw [variance_congr h4]
    exact variance_zero P
  rw [variance_limitNoise h h0 h1] at h3
  have h5 : 0 < σ ^ 2 * ((1 - ρ) / (1 + ρ)) :=
    mul_pos (by positivity) (div_pos (sub_pos.2 h1) (by linarith))
  exact h5.ne' h3

/-! ### Indexing by age -/

/-- The average in which the most recent of `N` observations carries the weight `w_0` has the same
law as `c₀^{(N)}`. -/
theorem map_coef_eq (h : IsIID P ξ σ) (h1 : ρ < 1) (μ₀ : ℝ) (N : ℕ) :
    P.map (coef (fun j => ρ ^ j) μ₀ ξ N) = P.map (geomMean ρ μ₀ ξ N) := by
  set Φ : (Fin N → ℝ) → ℝ := fun x => ∑ j : Fin N, geomWeight ρ N j * (μ₀ + x j) with hΦ
  have hm : Measurable Φ := by fun_prop
  have hξ : ∀ j, AEMeasurable (ξ j) P := fun j => (h.memLp_two j).aestronglyMeasurable.aemeasurable
  have key : ∀ g : Fin N → ℕ, Function.Injective g →
      P.map (fun ω => Φ fun j => ξ (g j) ω) = (Measure.pi fun _ : Fin N => P.map (ξ 0)).map Φ :=
    fun g hg => by
      have e := (iIndepFun_iff_map_fun_eq_pi_map fun j : Fin N => hξ (g j)).1 (h.indep.precomp hg)
      have e2 : (Measure.pi fun j : Fin N => P.map (ξ (g j))) =
          Measure.pi fun _ : Fin N => P.map (ξ 0) := by
        congr 1; funext j; exact (h.ident (g j)).map_eq
      rw [← e2, ← e, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable
        (AEMeasurable.of_eval fun j => hξ (g j))]
      rfl
  have h2 : coef (fun j => ρ ^ j) μ₀ ξ N = fun ω => Φ fun j => ξ (N - 1 - j) ω := by
    funext ω
    rw [coef, ← geomWeight_eq h1, hΦ, sum_range]
    rfl
  have h3 : geomMean ρ μ₀ ξ N = fun ω => Φ fun j => ξ j ω := by
    funext ω
    rw [geomMean, hΦ, sum_range]
  rw [h2, h3, key (fun j => N - 1 - j) fun i j hij => Fin.ext (by
    have := i.2; have := j.2; simp only at hij; omega), key (fun j => j) Fin.val_injective]

/-- **Theorem 16.12(4)**, for the indexing by age: the convergence in distribution holds also when
the most recent observation always carries the weight `w_0`. -/
theorem coef_tendstoInDistribution (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) :
    TendstoInDistribution (coef (fun j => ρ ^ j) μ₀ ξ) atTop (fun ω => μ₀ + limitNoise ρ ξ ω)
      (fun _ => P) P := by
  refine ⟨fun N => (memLp_finsetSum (range N) fun j _ => ((memLp_const μ₀).add (h.memLp_two
    (N - 1 - j))).const_smul (weight (fun j => ρ ^ j) N j)).aestronglyMeasurable.aemeasurable,
    (geomMean_tendstoInDistribution h h0 h1 μ₀).1.aemeasurable_limit, ?_⟩
  refine (geomMean_tendstoInDistribution h h0 h1 μ₀).1.tendsto.congr fun N => ?_
  exact Subtype.ext (map_coef_eq h h1 μ₀ N).symm

/-! ### Corollary 16.13 -/

/-- The weights `y_j^{2-k}` with `y_j = e^{-α(t_N - t_j)}` and equally spaced times
`t_j = t₀ + j Δ`. The `j`-th of the times `t_0, …, t_{N-1}` has the age `N - 1 - j`, and its weight
is `ρ` to the power of the age, `ρ = e^{-α(2-k)Δ}`. -/
theorem session_weight (α Δ k t₀ : ℝ) {N j : ℕ} (hj : j < N) :
    Real.exp (-(α * ((t₀ + (N - 1 : ℕ) * Δ) - (t₀ + j * Δ)))) ^ (2 - k) =
      Real.exp (-(α * (2 - k) * Δ)) ^ (N - 1 - j) := by
  have h : ((N - 1 - j : ℕ) : ℝ) = (N - 1 : ℕ) - j := by
    rw [Nat.cast_sub (by omega)]
  rw [← Real.exp_mul, ← Real.exp_nat_mul, h]
  congr 1; ring

/-- **Corollary 16.13** (Absoluteness fails for `k < 2`). The weights `y_j^{2-k}` of equally spaced
sessions are, by `session_weight`, the geometric weights `petersson α Δ k j = ρ^j` in terms of the
age, with `ρ = e^{-α(2-k)Δ}`, and `coef` is their weighted average. For `k < 2` the number `ρ` lies
in `(0,1)`, the average is unbiased, `N_eff(N)` tends to `(1+ρ)/(1-ρ)`, and the average converges in
distribution to `μ₀ + Z`, a random variable of mean `μ₀` and variance `σ² (1-ρ)/(1+ρ)`. If `σ ≠ 0`
it does not converge to `μ₀` in probability. The assumption `1 < k` of the paper is not used. -/
theorem absoluteness_fails (h : IsIID P ξ σ) {α Δ k : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (hk : k < 2)
    (μ₀ : ℝ) :
    let ρ := Real.exp (-(α * (2 - k) * Δ))
    (0 < ρ ∧ ρ < 1) ∧ (petersson α Δ k = fun j => ρ ^ j) ∧
    (∀ N ≠ 0, ∫ ω, coef (petersson α Δ k) μ₀ ξ N ω ∂P = μ₀) ∧
    Tendsto (neff (petersson α Δ k)) atTop (𝓝 ((1 + ρ) / (1 - ρ))) ∧
    TendstoInDistribution (coef (petersson α Δ k) μ₀ ξ) atTop (fun ω => μ₀ + limitNoise ρ ξ ω)
      (fun _ => P) P ∧
    ∫ ω, (μ₀ + limitNoise ρ ξ ω) ∂P = μ₀ ∧
    variance (fun ω => μ₀ + limitNoise ρ ξ ω) P = σ ^ 2 * ((1 - ρ) / (1 + ρ)) ∧
    (σ ≠ 0 → ¬ TendstoInMeasure P (coef (petersson α Δ k) μ₀ ξ) atTop fun _ => μ₀) := by
  intro ρ
  have h0 : 0 < ρ := ratio_pos α Δ k
  have h1 : ρ < 1 := ratio_lt_one hα hΔ hk
  have h2 : petersson α Δ k = fun j => ρ ^ j := petersson_eq α Δ k
  have hZ := memLp_limitNoise h h0 h1
  refine ⟨⟨h0, h1⟩, h2, fun N hN => integral_coef h.isNoise (sum_petersson_ne α Δ k hN) μ₀,
    tendsto_neff hα hΔ hk, ?_, ?_, ?_, fun hσ =>
      not_consistent_of_identDistrib h.isNoise hσ h.ident hα hΔ hk μ₀⟩
  · rw [h2]; exact coef_tendstoInDistribution h h0 h1 μ₀
  · rw [integral_add (integrable_const _) (hZ.integrable one_le_two), integral_limitNoise h h0 h1]
    simp
  · rw [variance_const_add hZ.aestronglyMeasurable, variance_limitNoise h h0 h1]

/-- **Corollary 16.13**, the case `k = 2`: the weights are equal, `N_eff(N) = N`, and the average
converges to `μ₀` in probability. -/
theorem absoluteness_two (h : IsIID P ξ σ) (α Δ μ₀ : ℝ) :
    (∀ N j, j < N → weight (petersson α Δ 2) N j = 1 / N) ∧
      (∀ N, neff (petersson α Δ 2) N = N) ∧
      TendstoInMeasure P (coef (petersson α Δ 2) μ₀ ξ) atTop fun _ => μ₀ := by
  refine ⟨fun N j _ => ?_, neff_two α Δ, consistent_two h.isNoise α Δ μ₀⟩
  rw [weight, petersson_eq, ratio_two]
  simp

end Floor

end CompletionMachine
