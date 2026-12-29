/-
"Ground-State Absoluteness", the probabilistic part: convergence of the identity
coefficient, and the mean-square error of its reconstruction.
-/
import GroundState.Weights
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.IdentDistrib

namespace GroundState

open Finset Filter Topology MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-! ### The signal model -/

/-- The noise of the signal model: mean zero, variance `σ²`, and uncorrelated from one
session to another. Correlation is only asked for as `E⟪η_m, η_n⟫ = 0`, which is weaker
than the paper's `E[η_m η_nᵀ] = 0`. -/
structure IsNoise (P : Measure Ω) (η : ℕ → Ω → E) (σ : ℝ) : Prop where
  memLp : ∀ n, MemLp (η n) 2 P
  mean : ∀ n, ∫ ω, η n ω ∂P = 0
  var : ∀ n, ∫ ω, ‖η n ω‖ ^ 2 ∂P = σ ^ 2
  uncorr : ∀ m n, m ≠ n → ∫ ω, inner ℝ (η m ω) (η n ω) ∂P = 0

/-- The identity coefficient `c₀^{(N)} = ∑ w_j h_j` with `h_j = μ + η_j`. The weights are
indexed by age, as in the paper's theorem on the effective sample size, so the session of
age `j` is session number `N - 1 - j`. -/
noncomputable def coef (W : ℕ → ℝ) (μ : E) (η : ℕ → Ω → E) (N : ℕ) (ω : Ω) : E :=
  ∑ j ∈ range N, weight W N j • (μ + η (N - 1 - j) ω)

omit [MeasurableSpace Ω] in
lemma coef_sub {W : ℕ → ℝ} {N : ℕ} (hW : ∑ i ∈ range N, W i ≠ 0) (μ : E) (η : ℕ → Ω → E)
    (ω : Ω) : coef W μ η N ω - μ = ∑ j ∈ range N, weight W N j • η (N - 1 - j) ω := by
  have h : μ = ∑ j ∈ range N, weight W N j • μ := by rw [← sum_smul, sum_weight hW, one_smul]
  conv_lhs => rw [h]
  rw [coef, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← h, smul_add, add_sub_cancel_left]

/-! ### Uncorrelated sums -/

lemma integrable_inner {X Y : Ω → E} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω => inner ℝ (X ω) (Y ω)) P := by
  have mX := hX.aestronglyMeasurable
  have mY := hY.aestronglyMeasurable
  have h1 := (memLp_two_iff_integrable_sq_norm mX).1 hX
  have h2 := (memLp_two_iff_integrable_sq_norm mY).1 hY
  refine (h1.add h2).mono' (mX.inner mY) (Eventually.of_forall fun ω => ?_)
  have h3 := norm_inner_le_norm (𝕜 := ℝ) (X ω) (Y ω)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖X ω‖ - ‖Y ω‖), norm_nonneg (X ω), norm_nonneg (Y ω)]

lemma integral_norm_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) {X : ι → Ω → E}
    (hX : ∀ i ∈ s, MemLp (X i) 2 P)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, inner ℝ (X i ω) (X j ω) ∂P = 0) :
    ∫ ω, ‖∑ i ∈ s, a i • X i ω‖ ^ 2 ∂P = ∑ i ∈ s, a i ^ 2 * ∫ ω, ‖X i ω‖ ^ 2 ∂P := by
  have e : ∀ ω, ‖∑ i ∈ s, a i • X i ω‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * inner ℝ (X i ω) (X j ω) := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω => a i * a j * inner ℝ (X i ω) (X j ω)) P :=
    fun i hi j hj => (integrable_inner (hX i hi) (hX j hj)).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ (hint i hi)]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ (hint i hi), sum_eq_single i]
  · rw [integral_const_mul]
    simp_rw [real_inner_self_eq_norm_sq]
    ring
  · intro j hj hji
    rw [integral_const_mul, h i hi j hj hji.symm, mul_zero]
  · intro hn; exact absurd hi hn

/-- The variance of a weighted sum of noise. -/
lemma integral_norm_sq_noise {η : ℕ → Ω → E} {σ : ℝ} (h : IsNoise P η σ) (W : ℕ → ℝ) (N : ℕ) :
    ∫ ω, ‖∑ j ∈ range N, weight W N j • η (N - 1 - j) ω‖ ^ 2 ∂P = σ ^ 2 / neff W N := by
  rw [integral_norm_sq_sum (range N) (weight W N) (X := fun j => η (N - 1 - j))
    (fun j _ => h.memLp _)
    (fun i hi j hj hij => h.uncorr _ _ (by simp only [mem_range] at hi hj; omega))]
  simp only [h.var]
  rw [← sum_mul, neff, div_div_eq_mul_div, div_one, mul_comm]

/-! ### Convergence of the identity coefficient -/

section Convergence

variable [IsProbabilityMeasure P]

/-- Convergence, (a): the coefficient is unbiased. -/
theorem integral_coef [CompleteSpace E] {η : ℕ → Ω → E} {σ : ℝ} (h : IsNoise P η σ) {W : ℕ → ℝ}
    {N : ℕ} (hW : ∑ i ∈ range N, W i ≠ 0) (μ : E) : ∫ ω, coef W μ η N ω ∂P = μ := by
  have hi : ∀ n, Integrable (η n) P := fun n => (h.memLp n).integrable one_le_two
  simp only [coef]
  have hj : ∀ j ∈ range N, Integrable (fun ω => weight W N j • (μ + η (N - 1 - j) ω)) P :=
    fun j _ => ((integrable_const μ).add (hi _)).smul _
  rw [integral_finsetSum _ hj]
  have : ∀ j ∈ range N, ∫ ω, weight W N j • (μ + η (N - 1 - j) ω) ∂P = weight W N j • μ := by
    intro j _
    rw [integral_smul, integral_add (integrable_const μ) (hi _), h.mean, add_zero, integral_const]
    simp
  rw [sum_congr rfl this, ← sum_smul, sum_weight hW, one_smul]

omit [IsProbabilityMeasure P] in
/-- Convergence, (b): the variance is `σ² ∑ w_j²`, that is `σ² / N_eff`. -/
theorem variance_coef {η : ℕ → Ω → E} {σ : ℝ} (h : IsNoise P η σ) {W : ℕ → ℝ}
    {N : ℕ} (hW : ∑ i ∈ range N, W i ≠ 0) (μ : E) :
    ∫ ω, ‖coef W μ η N ω - μ‖ ^ 2 ∂P = σ ^ 2 * ∑ j ∈ range N, weight W N j ^ 2 ∧
      ∫ ω, ‖coef W μ η N ω - μ‖ ^ 2 ∂P = σ ^ 2 / neff W N := by
  have h1 : ∫ ω, ‖coef W μ η N ω - μ‖ ^ 2 ∂P = σ ^ 2 / neff W N := by
    simp_rw [coef_sub hW]; exact integral_norm_sq_noise h W N
  refine ⟨?_, h1⟩
  rw [h1, neff, div_div_eq_mul_div, div_one]

omit [IsProbabilityMeasure P] in
lemma memLp_noise {η : ℕ → Ω → E} {σ : ℝ} (h : IsNoise P η σ) (W : ℕ → ℝ) (N : ℕ) :
    MemLp (fun ω => ∑ j ∈ range N, weight W N j • η (N - 1 - j) ω) 2 P :=
  memLp_finsetSum _ fun _ _ => (h.memLp _).const_smul _

/-- A weighted sum of noise has mean zero. -/
lemma integral_noise [CompleteSpace E] {η : ℕ → Ω → E} {σ : ℝ} (h : IsNoise P η σ) (W : ℕ → ℝ)
    (N : ℕ) : ∫ ω, ∑ j ∈ range N, weight W N j • η (N - 1 - j) ω ∂P = 0 := by
  have hj : ∀ j ∈ range N, Integrable (fun ω => weight W N j • η (N - 1 - j) ω) P :=
    fun j _ => ((h.memLp _).integrable one_le_two).smul _
  rw [integral_finsetSum _ hj]
  exact sum_eq_zero fun j _ => by rw [integral_smul, h.mean, smul_zero]

omit [InnerProductSpace ℝ E] in
/-- Mean-square convergence gives convergence in probability (Chebyshev). -/
lemma tendstoInMeasure_of_meanSquare {X : ℕ → Ω → E} {Y : Ω → E}
    (hX : ∀ᶠ N in atTop, MemLp (fun ω => X N ω - Y ω) 2 P)
    (h : Tendsto (fun N => ∫ ω, ‖X N ω - Y ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P X atTop Y := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have h2 : Tendsto (fun N => (∫ ω, ‖X N ω - Y ω‖ ^ 2 ∂P) / ε ^ 2) atTop (𝓝 0) := by
    simpa using h.div_const (ε ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun N => measureReal_nonneg) ?_ h2
  filter_upwards [hX] with N hN
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => ‖X N ω - Y ω‖ ^ 2)
    (Eventually.of_forall fun ω => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hN.aestronglyMeasurable).1 hN)
    (ε ^ 2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  have h4 : {ω | ε ≤ ‖X N ω - Y ω‖} = {ω | ε ^ 2 ≤ ‖X N ω - Y ω‖ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact (pow_le_pow_iff_left₀ hε.le (norm_nonneg _) two_ne_zero).symm
  rw [h4]
  exact h3

lemma sum_petersson_ne (α Δt k : ℝ) {N : ℕ} (hN : N ≠ 0) :
    ∑ i ∈ range N, petersson α Δt k i ≠ 0 := by
  rw [petersson_eq]; exact (sum_pow_pos (ratio_pos _ _ _) hN).ne'

/-- Convergence, (c): for `k = 2` the coefficient is consistent. -/
theorem consistent_two {η : ℕ → Ω → E} {σ : ℝ} (h : IsNoise P η σ) (α Δt : ℝ) (μ : E) :
    TendstoInMeasure P (coef (petersson α Δt 2) μ η) atTop fun _ => μ := by
  refine tendstoInMeasure_of_meanSquare ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with N hN
    simp_rw [coef_sub (sum_petersson_ne α Δt 2 hN)]
    exact memLp_noise h _ N
  · have h1 : Tendsto (fun N : ℕ => σ ^ 2 / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    rw [(variance_coef h (sum_petersson_ne α Δt 2 hN) μ).2, neff_two]

omit [IsProbabilityMeasure P] in
/-- Convergence, (d), the part about the variance: for `k < 2` it tends to
`σ² / N_eff^∞`, which is positive. -/
theorem tendsto_variance {η : ℕ → Ω → E} {σ : ℝ} (h : IsNoise P η σ) {α Δt k : ℝ} (hα : 0 < α)
    (hΔ : 0 < Δt) (hk : k < 2) (μ : E) :
    Tendsto (fun N => ∫ ω, ‖coef (petersson α Δt k) μ η N ω - μ‖ ^ 2 ∂P) atTop
      (𝓝 (σ ^ 2 / neffLim α Δt k)) ∧ (σ ≠ 0 → 0 < σ ^ 2 / neffLim α Δt k) := by
  have h0 := ratio_pos α Δt k
  have h1 := ratio_lt_one hα hΔ hk
  have hL : 0 < neffLim α Δt k := div_pos (by linarith) (by linarith)
  refine ⟨?_, fun hσ => by positivity⟩
  refine (tendsto_const_nhds.div (tendsto_neff hα hΔ hk) hL.ne').congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  exact (variance_coef h (sum_petersson_ne α Δt k hN) μ).2.symm

/-! ### Is the coefficient consistent for `k < 2`? -/

omit [MeasurableSpace Ω] in
/-- One step of the recursion: `S_{N+1} (c^{(N+1)} - μ) = η_N + ρ S_N (c^{(N)} - μ)`. -/
lemma coef_succ {ρ : ℝ} (h0 : 0 < ρ) (μ : E) (η : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    (∑ i ∈ range (N + 1), ρ ^ i) • (coef (fun j => ρ ^ j) μ η (N + 1) ω - μ) =
      η N ω + (ρ * ∑ i ∈ range N, ρ ^ i) • (coef (fun j => ρ ^ j) μ η N ω - μ) := by
  have key : ∀ M : ℕ, (∑ i ∈ range M, ρ ^ i) • (coef (fun j => ρ ^ j) μ η M ω - μ) =
      ∑ j ∈ range M, ρ ^ j • η (M - 1 - j) ω := by
    intro M
    rcases eq_or_ne M 0 with rfl | hM
    · simp
    have hS := (sum_pow_pos h0 hM).ne'
    rw [coef_sub hS, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_smul, weight, mul_div_cancel₀ _ hS]
  rw [key, mul_smul, key, sum_range_succ', smul_sum, add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun j _ => ?_
    rw [smul_smul, pow_succ', show N + 1 - 1 - (j + 1) = N - 1 - j by omega]

/-- If the coefficient converges to `μ` in probability, then the noise itself tends to zero
in probability. -/
theorem noise_tendsto_zero {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {μ : E} {η : ℕ → Ω → E}
    (h : TendstoInMeasure P (coef (fun j => ρ ^ j) μ η) atTop fun _ => μ) :
    TendstoInMeasure P η atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm] at h ⊢
  intro ε hε
  have h1' : 0 < 1 - ρ := by linarith
  have h2 := h (ε * (1 - ρ) / 2) (by positivity)
  have h3 := (h2.comp (tendsto_add_atTop_nat 1)).add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun N => measureReal_nonneg) (fun N => ?_) h3
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  have hS : ∀ M : ℕ, 0 ≤ ∑ i ∈ range M, ρ ^ i ∧ (∑ i ∈ range M, ρ ^ i) * (1 - ρ) ≤ 1 := by
    intro M
    refine ⟨sum_nonneg fun _ _ => (pow_pos h0 _).le, ?_⟩
    have := geom_sum_mul_neg ρ M
    rw [this]; linarith [pow_pos h0 M]
  have hrec := coef_succ h0 μ η N ω
  obtain ⟨a1, a2⟩ := hS (N + 1)
  obtain ⟨b1, b2⟩ := hS N
  have e : η N ω = (∑ i ∈ range (N + 1), ρ ^ i) • (coef (fun j => ρ ^ j) μ η (N + 1) ω - μ)
      - (ρ * ∑ i ∈ range N, ρ ^ i) • (coef (fun j => ρ ^ j) μ η N ω - μ) := by
    rw [hrec, add_sub_cancel_right]
  have hb : ‖η N ω‖ ≤ (∑ i ∈ range (N + 1), ρ ^ i) * ‖coef (fun j => ρ ^ j) μ η (N + 1) ω - μ‖
      + (ρ * ∑ i ∈ range N, ρ ^ i) * ‖coef (fun j => ρ ^ j) μ η N ω - μ‖ := by
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg a1,
      Real.norm_of_nonneg (mul_nonneg h0.le b1)]
  generalize ‖coef (fun j => ρ ^ j) μ η (N + 1) ω - μ‖ = x at *
  generalize ‖coef (fun j => ρ ^ j) μ η N ω - μ‖ = y at *
  generalize ∑ i ∈ range (N + 1), ρ ^ i = s at *
  generalize ∑ i ∈ range N, ρ ^ i = t at *
  have k1 : s * x ≤ s * (ε * (1 - ρ) / 2) := mul_le_mul_of_nonneg_left c1.le a1
  have k2 : ρ * t * y ≤ ρ * t * (ε * (1 - ρ) / 2) :=
    mul_le_mul_of_nonneg_left c2.le (by positivity)
  have k3 : s * (ε * (1 - ρ) / 2) ≤ ε / 2 := by nlinarith
  have k4 : ρ * t * (ε * (1 - ρ) / 2) ≤ ρ * (ε / 2) := by
    have : t * (ε * (1 - ρ) / 2) ≤ ε / 2 := by nlinarith
    nlinarith
  nlinarith

/-- Convergence, (d), the last statement: if the noise has the same distribution in every
session, and is not zero, then for `k < 2` the coefficient does not converge to `μ` in
probability. -/
theorem not_consistent_of_identDistrib [MeasurableSpace E] [BorelSpace E] {η : ℕ → Ω → E} {σ : ℝ}
    (h : IsNoise P η σ) (hσ : σ ≠ 0) (hid : ∀ n, IdentDistrib (η n) (η 0) P P)
    {α Δt k : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (hk : k < 2) (μ : E) :
    ¬ TendstoInMeasure P (coef (petersson α Δt k) μ η) atTop fun _ => μ := by
  intro hc
  rw [petersson_eq] at hc
  have hη := noise_tendsto_zero (ratio_pos α Δt k) (ratio_lt_one hα hΔ hk) hc
  rw [tendstoInMeasure_iff_norm] at hη
  -- the probabilities do not depend on the session, so they are all zero
  have h1 : ∀ ε > 0, P {ω | ε ≤ ‖η 0 ω‖} = 0 := by
    intro ε hε
    have h2 := hη ε hε
    have h3 : ∀ n, P {ω | ε ≤ ‖η n ω - 0‖} = P {ω | ε ≤ ‖η 0 ω‖} := by
      intro n
      simp only [sub_zero]
      exact (hid n).measure_mem_eq (s := {x | ε ≤ ‖x‖})
        (measurableSet_le measurable_const measurable_norm)
    simp only [h3] at h2
    exact tendsto_nhds_unique tendsto_const_nhds h2
  have h4 : ∀ᵐ ω ∂P, ∀ n : ℕ, ¬ (1 / ((n : ℝ) + 1) ≤ ‖η 0 ω‖) := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    simpa using h1 (1 / ((n : ℝ) + 1)) (by positivity)
  have h5 : (fun ω => ‖η 0 ω‖ ^ 2) =ᵐ[P] fun _ => 0 := by
    filter_upwards [h4] with ω hω
    have : ‖η 0 ω‖ ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have := lt_of_not_ge (hω n)
      linarith
    have h0 : ‖η 0 ω‖ = 0 := le_antisymm this (norm_nonneg _)
    simp [h0]
  have h6 := h.var 0
  rw [integral_congr_ae h5, integral_zero] at h6
  exact hσ (pow_eq_zero_iff two_ne_zero |>.1 h6.symm)

end Convergence

/-- Averages with geometric weights forget a sequence that is eventually zero. -/
lemma tendsto_average_zero {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {f : ℕ → E} {m : ℕ}
    (hf : ∀ n, m ≤ n → f n = 0) :
    Tendsto (fun N => ∑ j ∈ range N, weight (fun j => ρ ^ j) N j • f (N - 1 - j)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun N => ∑ n ∈ range m, weight (fun j => ρ ^ j) N (N - 1 - n) • f n) atTop
      (𝓝 (∑ n ∈ range m, (0 : ℝ) • f n)) := by
    refine tendsto_finsetSum _ fun n _ => Tendsto.smul_const ?_ _
    have h3 : Tendsto (fun N : ℕ => ρ ^ (N - 1 - n)) atTop (𝓝 0) := by
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp ?_
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (b + n + 1)] with N hN
      omega
    refine squeeze_zero' ?_ ?_ h3
    · exact Eventually.of_forall fun N =>
        div_nonneg (pow_pos h0 _).le (sum_nonneg fun _ _ => (pow_pos h0 _).le)
    · filter_upwards [eventually_ne_atTop 0] with N hN
      rw [weight]
      refine div_le_self (pow_pos h0 _).le ?_
      have := single_le_sum (f := fun i => ρ ^ i) (fun i _ => (pow_pos h0 i).le)
        (mem_range.2 (Nat.pos_of_ne_zero hN))
      simpa using this
  simp only [zero_smul, sum_const_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop m] with N hN
  rw [← sum_range_reflect (fun j => weight (fun j => ρ ^ j) N j • f (N - 1 - j))]
  have h4 : ∑ j ∈ range N, weight (fun j => ρ ^ j) N (N - 1 - j) • f (N - 1 - (N - 1 - j)) =
      ∑ j ∈ range N, weight (fun j => ρ ^ j) N (N - 1 - j) • f j := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show N - 1 - (N - 1 - j) = j by omega]
  rw [h4]
  refine sum_subset (range_subset_range.2 hN) fun n _ hn => ?_
  rw [hf n (by simpa using hn), smul_zero]

section Counterexample

open Set in
/-- Noise that lives on the interval `(2⁻ⁿ⁻¹, 2⁻ⁿ]` in session `n`: `-a` on the first half
and `a` on the second, with `a² = σ² 2ⁿ⁺¹`. -/
noncomputable def spike (σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Ioc (3 / 4 * (1 / 2 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n)).indicator (fun _ => σ * √(2 ^ (n + 1))) x -
    (Ioc (1 / 2 * (1 / 2 : ℝ) ^ n) (3 / 4 * (1 / 2 : ℝ) ^ n)).indicator
      (fun _ => σ * √(2 ^ (n + 1))) x

open Set in
lemma spike_sq (σ : ℝ) (n : ℕ) (x : ℝ) : ‖spike σ n x‖ ^ 2 =
    (Ioc (1 / 2 * (1 / 2 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n)).indicator
      (fun _ => σ ^ 2 * 2 ^ (n + 1)) x := by
  have hu : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have hs : √((2 : ℝ) ^ (n + 1)) ^ 2 = 2 ^ (n + 1) := Real.sq_sqrt (by positivity)
  simp only [spike, indicator, Set.mem_Ioc, Real.norm_eq_abs, sq_abs]
  generalize (1 / 2 : ℝ) ^ n = u at *
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;>
    first
    | (exfalso; grind)
    | linear_combination σ ^ 2 * hs
    | simp

lemma spike_eq_zero (σ : ℝ) {n : ℕ} {x : ℝ}
    (hx : ¬ (1 / 2 * (1 / 2 : ℝ) ^ n < x ∧ x ≤ (1 / 2 : ℝ) ^ n)) : spike σ n x = 0 := by
  have h := spike_sq σ n x
  rw [Set.indicator_of_notMem (by simpa only [Set.mem_Ioc] using hx)] at h
  simpa using h

/-- The uniform probability on `(0, 1]`. -/
noncomputable abbrev unif : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp⟩

lemma unif_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unif.real (Set.Ioc a b) = b - a := by
  have h : Set.Ioc a b ∩ Set.Ioc 0 1 = Set.Ioc a b :=
    Set.inter_eq_left.2 (Set.Ioc_subset_Ioc ha hb)
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc, h, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)]

lemma memLp_const_Ioc (a b c : ℝ) :
    MemLp ((Set.Ioc a b).indicator fun _ => c) 2 unif :=
  (memLp_const c).indicator measurableSet_Ioc.nullMeasurableSet

lemma memLp_spike (σ : ℝ) (n : ℕ) : MemLp (spike σ n) 2 unif :=
  MemLp.sub (memLp_const_Ioc _ _ _) (memLp_const_Ioc _ _ _)

lemma spike_mul_spike (σ : ℝ) {m n : ℕ} (hmn : m ≠ n) (x : ℝ) :
    inner ℝ (spike σ m x) (spike σ n x) = 0 := by
  have key : ∀ a b : ℕ, a < b → (1 / 2 : ℝ) ^ b ≤ 1 / 2 * (1 / 2) ^ a := by
    intro a b hab
    rw [← pow_succ']
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  by_cases hm : 1 / 2 * (1 / 2 : ℝ) ^ m < x ∧ x ≤ (1 / 2 : ℝ) ^ m
  · have hn : ¬ (1 / 2 * (1 / 2 : ℝ) ^ n < x ∧ x ≤ (1 / 2 : ℝ) ^ n) := by
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hmn with h | h
      · linarith [key _ _ h, hm.1]
      · linarith [key _ _ h, hm.2]
    rw [spike_eq_zero σ hn, inner_zero_right]
  · rw [spike_eq_zero σ hm, inner_zero_left]

/-- The spikes satisfy every assumption of the signal model. -/
lemma isNoise_spike (σ : ℝ) : IsNoise unif (spike σ) σ := by
  have hu : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  have hu1 : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨memLp_spike σ, fun n => ?_, fun n => ?_, fun m n hmn => ?_⟩
  · have := hu n
    have := hu1 n
    simp only [spike]
    rw [integral_sub ((integrable_const _).indicator measurableSet_Ioc)
      ((integrable_const _).indicator measurableSet_Ioc),
      integral_indicator_const _ measurableSet_Ioc, integral_indicator_const _ measurableSet_Ioc,
      unif_Ioc (by positivity) (by linarith) (by linarith),
      unif_Ioc (by positivity) (by linarith) (by linarith), smul_eq_mul, smul_eq_mul]
    ring
  · have := hu n
    have := hu1 n
    simp_rw [spike_sq]
    rw [integral_indicator_const _ measurableSet_Ioc,
      unif_Ioc (by positivity) (by linarith) (by linarith), smul_eq_mul, pow_succ]
    have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination σ ^ 2 * h2
  · simp_rw [spike_mul_spike σ hmn]
    exact integral_zero _ _

/-- **The last statement of convergence, (d), needs its assumption on the distribution.** There
is noise that satisfies every assumption of the signal model, and for which the coefficient
converges to `μ` in probability for every `k < 2`. Its variance still tends to
`σ² / N_eff^∞`, by `tendsto_variance`, so the coefficient is not consistent in mean square
when `σ ≠ 0`. -/
theorem consistent_example (σ : ℝ) :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (η : ℕ → ℝ → ℝ), IsNoise P η σ ∧
      ∀ α Δt k : ℝ, 0 < α → 0 < Δt → k < 2 → ∀ μ : ℝ,
        TendstoInMeasure P (coef (petersson α Δt k) μ η) atTop fun _ => μ := by
  refine ⟨unif, inferInstance, spike σ, isNoise_spike σ, fun α Δt k hα hΔ hk μ => ?_⟩
  rw [petersson_eq]
  have h0 : 0 < ratio α Δt k := Real.exp_pos _
  have h1 : ratio α Δt k < 1 := ratio_lt_one hα hΔ hk
  generalize ratio α Δt k = ρ at h0 h1 ⊢
  have hmeas : ∀ N, AEStronglyMeasurable (coef (fun j => ρ ^ j) μ (spike σ) N) unif := fun N =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => by
      have h2 : AEStronglyMeasurable (fun x => μ + spike σ (N - 1 - j) x) unif :=
        aestronglyMeasurable_const.add (memLp_spike σ _).aestronglyMeasurable
      exact h2.const_smul (weight (fun j => ρ ^ j) N j)
  refine tendstoInMeasure_of_tendsto_ae hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  -- at each point only finitely many sessions carry noise
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < x := exists_pow_lt_of_lt_one hx.1 (by norm_num)
  have hzero : ∀ n, m ≤ n → spike σ n x = 0 := fun n hn => spike_eq_zero σ fun h => by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn
    linarith [h.2]
  have h2 := (tendsto_average_zero h0 h1 hzero).add_const μ
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [← coef_sub (sum_pow_pos h0 hN).ne', sub_add_cancel]

end Counterexample

/-! ### Ground-state absoluteness -/

section Absoluteness

omit [InnerProductSpace ℝ E] in
lemma sqrt_integral_eq {X : Ω → E} (hX : MemLp X 2 P) :
    √(∫ ω, ‖X ω‖ ^ 2 ∂P) = (eLpNorm X 2 P).toReal := by
  rw [hX.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofReal
    (by positivity), Real.sqrt_eq_rpow]
  simp

/-- Absoluteness, (a): whatever the reconstruction error `R₀` is, the root-mean-square error
is at most the statistical noise `σ/√N_eff` plus the root-mean-square of `R₀`. -/
theorem absoluteness_any [IsProbabilityMeasure P] {η : ℕ → Ω → E} {σ : ℝ} (hσ : 0 ≤ σ)
    (h : IsNoise P η σ) {W : ℕ → ℝ} {N : ℕ} (hW : ∑ i ∈ range N, W i ≠ 0) (μ : E) {R₀ : Ω → E}
    (hR : MemLp R₀ 2 P) :
    √(∫ ω, ‖coef W μ η N ω + R₀ ω - μ‖ ^ 2 ∂P) ≤
      σ / √(neff W N) + √(∫ ω, ‖R₀ ω‖ ^ 2 ∂P) := by
  have h1 := memLp_noise h W N
  have e : ∀ ω, coef W μ η N ω + R₀ ω - μ =
      (∑ j ∈ range N, weight W N j • η (N - 1 - j) ω) + R₀ ω := by
    intro ω; rw [← coef_sub hW]; abel
  have h2 : σ / √(neff W N) =
      √(∫ ω, ‖∑ j ∈ range N, weight W N j • η (N - 1 - j) ω‖ ^ 2 ∂P) := by
    rw [integral_norm_sq_noise h, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hσ]
  simp_rw [e]
  have h3 : MemLp (fun ω => (∑ j ∈ range N, weight W N j • η (N - 1 - j) ω) + R₀ ω) 2 P :=
    h1.add hR
  rw [h2, sqrt_integral_eq h1, sqrt_integral_eq hR, sqrt_integral_eq h3,
    ← ENNReal.toReal_add h1.eLpNorm_ne_top hR.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1.eLpNorm_ne_top, hR.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)

/-- Two noises that are uncorrelated with each other add up to a noise. -/
lemma IsNoise.add {η ζ : ℕ → Ω → E} {σ τ : ℝ} [IsFiniteMeasure P] (h : IsNoise P η σ)
    (h' : IsNoise P ζ τ) (hc : ∀ m n, ∫ ω, inner ℝ (η m ω) (ζ n ω) ∂P = 0) :
    IsNoise P (fun n ω => η n ω + ζ n ω) √(σ ^ 2 + τ ^ 2) := by
  have hc' : ∀ m n, ∫ ω, inner ℝ (ζ m ω) (η n ω) ∂P = 0 := fun m n => by
    simp_rw [real_inner_comm]; exact hc n m
  have expand : ∀ m n, ∫ ω, inner ℝ (η m ω + ζ m ω) (η n ω + ζ n ω) ∂P =
      ∫ ω, inner ℝ (η m ω) (η n ω) ∂P + ∫ ω, inner ℝ (ζ m ω) (ζ n ω) ∂P := by
    intro m n
    simp_rw [inner_add_left, inner_add_right]
    rw [integral_add, integral_add, integral_add, hc, hc', add_zero, zero_add]
    · exact integrable_inner (h'.memLp m) (h.memLp n)
    · exact integrable_inner (h'.memLp m) (h'.memLp n)
    · exact integrable_inner (h.memLp m) (h.memLp n)
    · exact integrable_inner (h.memLp m) (h'.memLp n)
    · exact (integrable_inner (h.memLp m) (h.memLp n)).add
        (integrable_inner (h.memLp m) (h'.memLp n))
    · exact (integrable_inner (h'.memLp m) (h.memLp n)).add
        (integrable_inner (h'.memLp m) (h'.memLp n))
  refine ⟨fun n => (h.memLp n).add (h'.memLp n), fun n => ?_, fun n => ?_, fun m n hmn => ?_⟩
  · rw [integral_add ((h.memLp n).integrable one_le_two) ((h'.memLp n).integrable one_le_two),
      h.mean, h'.mean, add_zero]
  · have := expand n n
    simp_rw [real_inner_self_eq_norm_sq] at this
    rw [this, h.var, h'.var, Real.sq_sqrt (by positivity)]
  · rw [expand, h.uncorr m n hmn, h'.uncorr m n hmn, add_zero]

/-- Absoluteness, (b): with per-session errors `r_j = β + ζ_j` of mean `β` and variance `τ²`,
all uncorrelated, the mean-square error is `‖β‖² + (σ² + τ²)/N_eff`. -/
theorem absoluteness_per_session [IsProbabilityMeasure P] [CompleteSpace E] {η ζ : ℕ → Ω → E}
    {σ τ : ℝ} (h : IsNoise P η σ) (h' : IsNoise P ζ τ)
    (hc : ∀ m n, ∫ ω, inner ℝ (η m ω) (ζ n ω) ∂P = 0) {W : ℕ → ℝ} {N : ℕ}
    (hW : ∑ i ∈ range N, W i ≠ 0) (μ β : E) :
    ∫ ω, ‖coef W μ η N ω + coef W β ζ N ω - μ‖ ^ 2 ∂P =
      ‖β‖ ^ 2 + (σ ^ 2 + τ ^ 2) / neff W N := by
  have hs := h.add h' hc
  set Y : Ω → E := fun ω => ∑ j ∈ range N, weight W N j •
    (η (N - 1 - j) ω + ζ (N - 1 - j) ω) with hY
  have e : ∀ ω, coef W μ η N ω + coef W β ζ N ω - μ = β + Y ω := by
    intro ω
    have h1 := coef_sub hW μ η ω
    have h2 := coef_sub hW β ζ ω
    simp only [hY, smul_add, sum_add_distrib]
    rw [← h1, ← h2]; abel
  have hYm : MemLp Y 2 P := memLp_noise hs W N
  have hY0 : ∫ ω, Y ω ∂P = 0 := integral_noise hs W N
  have hY2 : ∫ ω, ‖Y ω‖ ^ 2 ∂P = (σ ^ 2 + τ ^ 2) / neff W N := by
    have := integral_norm_sq_noise hs W N
    rw [Real.sq_sqrt (by positivity)] at this
    exact this
  have hYi : Integrable (fun ω => ‖Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hYm.aestronglyMeasurable).1 hYm
  have hin : Integrable (fun ω => inner ℝ β (Y ω)) P := (hYm.integrable one_le_two).const_inner β
  have h1 : Integrable (fun ω => ‖β‖ ^ 2 + 2 * inner ℝ β (Y ω)) P :=
    (integrable_const _).add (hin.const_mul 2)
  simp_rw [e, norm_add_sq_real]
  rw [integral_add h1 hYi, integral_add (integrable_const _) (hin.const_mul 2), integral_const_mul,
    integral_inner (hYm.integrable one_le_two), hY0, inner_zero_right, hY2]
  simp

/-- Absoluteness, (c) and (d): under the assumptions of (b) the mean-square error tends to
`‖β‖²` for `k = 2`, and to `‖β‖² + (σ² + τ²)/N_eff^∞` for `k < 2`. -/
theorem absoluteness_limits [IsProbabilityMeasure P] [CompleteSpace E] {η ζ : ℕ → Ω → E}
    {σ τ : ℝ} (h : IsNoise P η σ) (h' : IsNoise P ζ τ)
    (hc : ∀ m n, ∫ ω, inner ℝ (η m ω) (ζ n ω) ∂P = 0) {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt)
    (μ β : E) :
    Tendsto (fun N => ∫ ω, ‖coef (petersson α Δt 2) μ η N ω + coef (petersson α Δt 2) β ζ N ω
        - (μ + β)‖ ^ 2 ∂P) atTop (𝓝 0) ∧
    ∀ k < 2, Tendsto (fun N => ∫ ω, ‖coef (petersson α Δt k) μ η N ω
        + coef (petersson α Δt k) β ζ N ω - μ‖ ^ 2 ∂P) atTop
      (𝓝 (‖β‖ ^ 2 + (σ ^ 2 + τ ^ 2) / neffLim α Δt k)) := by
  constructor
  · have h1 : Tendsto (fun N : ℕ => (σ ^ 2 + τ ^ 2) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hW := sum_petersson_ne α Δt 2 hN
    have h2 := integral_norm_sq_noise (h.add h' hc) (petersson α Δt 2) N
    rw [Real.sq_sqrt (by positivity), neff_two] at h2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have e1 := coef_sub hW μ η ω
    have e2 := coef_sub hW β ζ ω
    simp only [smul_add, sum_add_distrib]
    rw [← e1, ← e2]
    congr 2; abel
  · intro k hk
    have h0 := ratio_pos α Δt k
    have h1 := ratio_lt_one hα hΔ hk
    have hL : 0 < neffLim α Δt k := div_pos (by linarith) (by linarith)
    refine ((tendsto_const_nhds.div (tendsto_neff hα hΔ hk) hL.ne').const_add
      (‖β‖ ^ 2)).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    exact (absoluteness_per_session h h' hc (sum_petersson_ne α Δt k hN) μ β).symm

/-- Last mode standing: for the filter alone, `ĉ₀ = F₀ c₀^{(N)}`, the mean-square error is
`(1 - F₀)² ‖μ‖² + F₀² σ² / N_eff`. -/
theorem filter_error [IsProbabilityMeasure P] [CompleteSpace E] {η : ℕ → Ω → E} {σ : ℝ}
    (h : IsNoise P η σ) {W : ℕ → ℝ} {N : ℕ} (hW : ∑ i ∈ range N, W i ≠ 0) (μ : E) (F : ℝ) :
    ∫ ω, ‖F • coef W μ η N ω - μ‖ ^ 2 ∂P =
      (1 - F) ^ 2 * ‖μ‖ ^ 2 + F ^ 2 * (σ ^ 2 / neff W N) := by
  set Y : Ω → E := fun ω => ∑ j ∈ range N, weight W N j • η (N - 1 - j) ω with hY
  have hYm : MemLp Y 2 P := memLp_noise h W N
  have hY0 : ∫ ω, Y ω ∂P = 0 := integral_noise h W N
  have hY2 : ∫ ω, ‖Y ω‖ ^ 2 ∂P = σ ^ 2 / neff W N := integral_norm_sq_noise h W N
  have hYi : Integrable (fun ω => ‖Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hYm.aestronglyMeasurable).1 hYm
  have hin : Integrable (fun ω => inner ℝ μ (Y ω)) P := (hYm.integrable one_le_two).const_inner μ
  have e : ∀ ω, ‖F • coef W μ η N ω - μ‖ ^ 2 =
      (1 - F) ^ 2 * ‖μ‖ ^ 2 + (-2 * (1 - F) * F) * inner ℝ μ (Y ω) + F ^ 2 * ‖Y ω‖ ^ 2 := by
    intro ω
    have h1 : F • coef W μ η N ω - μ = -(1 - F) • μ + F • Y ω := by
      have : coef W μ η N ω = μ + Y ω := by rw [hY]; simp only; rw [← coef_sub hW]; abel
      rw [this]; module
    rw [h1, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have h1 : Integrable
      (fun ω => (1 - F) ^ 2 * ‖μ‖ ^ 2 + (-2 * (1 - F) * F) * inner ℝ μ (Y ω)) P :=
    (integrable_const _).add (hin.const_mul _)
  simp_rw [e]
  rw [integral_add h1 (hYi.const_mul _), integral_add (integrable_const _) (hin.const_mul _),
    integral_const, integral_const_mul,
    integral_const_mul, integral_inner (hYm.integrable one_le_two), hY0, inner_zero_right, hY2]
  simp

end Absoluteness

end GroundState
