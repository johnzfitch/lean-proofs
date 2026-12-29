/-
"Reading the Residual", the text after Proposition 5.1 and Section 5.4: the poles of the transform
of the moving average and of the fitted Wishart transform, and the window of steps in which the
effective sample size is below `m - 1`.

The transform (20) is infinite as soon as one of its factors is not positive definite: a single term
of the sum already has the transform `det(I - (2 w_t/n) s Θ)^{-n/2}`, which tends to `∞` as `s`
increases to the first zero of the determinant. For the scalar direction `Θ = θ I` this puts the
pole at `θ = n / (2 max_t w_t)`.
-/
import ReadingTheResidual.Cumulants
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace ReadingTheResidual

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixOrder ENNReal Matrix.Norms.L2Operator

/-! ### The transform of the moving average is infinite beyond the first pole -/

section Pole

variable {T m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n] [MeasurableSpace Ω]
  {P : Measure Ω} {A : T → Ω → Matrix m n ℝ} {Θ : Matrix m m ℝ}

/-- If `Θ` is positive semidefinite and one factor `I - 2 c_t Θ` is not positive definite, then
`E exp(tr(Θ ∑_t c_t A_t A_tᵀ)) = ∞`. -/
theorem lintegral_exp_eq_top [Countable T] [Nonempty n] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.PosSemidef) {c : T → ℝ} (h0 : ∀ t, 0 ≤ c t)
    (hc : Summable c) {t : T} (ht : ¬ (1 - (2 * c t) • Θ).PosDef) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (Θ * ∑' t, c t • (A t ω * (A t ω)ᵀ)).trace) ∂P = ∞ := by
  have hH := hΘ.isHermitian
  -- the largest eigenvalue
  have h1 : ∃ x ∈ spectrum ℝ Θ, 1 ≤ 2 * c t * x := by
    by_contra! h
    exact ht ((posDef_one_sub_iff hH _).2 fun x hx => by linarith [h x hx])
  obtain ⟨x, hx, hx1⟩ := h1
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i₀, rfl⟩ := hx
  have : Nonempty m := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max hH.eigenvalues
  set M := 2 * c t * hH.eigenvalues i with hM
  have hM1 : 1 ≤ M := hx1.trans (mul_le_mul_of_nonneg_left (hi i₀) (by linarith [h0 t]))
  have hM0 : 0 < M := by linarith
  have hev : ∀ j, 0 ≤ 2 * c t * hH.eigenvalues j := fun j =>
    mul_nonneg (by linarith [h0 t]) (hΘ.eigenvalues_nonneg j)
  have hevM : ∀ j, 2 * c t * hH.eigenvalues j ≤ M := fun j =>
    mul_le_mul_of_nonneg_left (hi j) (by linarith [h0 t])
  have hdet : ∀ s : ℝ, (1 - (2 * (s * c t)) • Θ).det =
      ∏ j, (1 - s * (2 * c t * hH.eigenvalues j)) := fun s => by
    rw [← cfc_one_sub_smul hH, det_cfc hH]
    exact Finset.prod_congr rfl fun j _ => by ring
  -- one term of the sum with a smaller coefficient is a lower bound
  have h2 : ∀ s, 0 < s → s < M⁻¹ → ENNReal.ofReal
      ((1 - (2 * (s * c t)) • Θ).det ^ (-(Fintype.card n : ℝ) / 2)) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (Θ * ∑' t, c t • (A t ω * (A t ω)ᵀ)).trace) ∂P := by
    intro s hs0 hs1
    have hsM : s * M < 1 := by rwa [lt_inv_comm₀ hs0 hM0, ← one_div, lt_div_iff₀' hs0] at hs1
    have hs2 : s ≤ 1 := hs1.le.trans (inv_le_one_of_one_le₀ hM1)
    have h3 : (1 - (2 * (s * c t)) • Θ).PosDef := by
      rw [posDef_one_sub_iff hH, hH.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨j, rfl⟩
      nlinarith [hevM j]
    have h4 := lintegral_exp_finset hA hH (fun t => s * c t) {t} (by simpa using h3)
    simp only [Finset.sum_singleton, Finset.prod_singleton] at h4
    rw [← h4]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_hasSum_trace hA h0 hc Θ] with ω hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h5 : ∀ t, 0 ≤ (Θ * (A t ω * (A t ω)ᵀ)).trace := fun t => by
      have h := trace_mono (nonneg_iff_posSemidef.2 hΘ) (A t ω)
      rwa [zero_mul, trace_zero] at h
    refine le_trans ?_ (le_hasSum hω t fun t _ => mul_nonneg (h0 t) (h5 t))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (h0 t) hs2) (h5 t)
  -- the lower bound tends to infinity
  have h3 : Tendsto (fun s : ℝ => (1 - (2 * (s * c t)) • Θ).det) (𝓝[<] M⁻¹) (𝓝[>] 0) := by
    simp_rw [hdet]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 : Continuous fun s : ℝ => ∏ j, (1 - s * (2 * c t * hH.eigenvalues j)) := by fun_prop
      refine (h4.tendsto' _ _ ?_).mono_left nhdsWithin_le_nhds
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [← hM, inv_mul_cancel₀ hM0.ne', sub_self])
    · filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 hM0)] with s hs
      rw [Set.mem_Ioi]
      refine Finset.prod_pos fun j _ => ?_
      have hsM : s * M < 1 := by
        have := hs.2
        rwa [lt_inv_comm₀ hs.1 hM0, ← one_div, lt_div_iff₀' hs.1] at this
      nlinarith [hevM j, hs.1]
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h4 := ENNReal.tendsto_ofReal_atTop.comp ((tendsto_rpow_neg_nhdsGT_zero
    (y := -(Fintype.card n : ℝ) / 2) (by linarith)).comp h3)
  refine top_le_iff.1 (le_of_tendsto h4 ?_)
  filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 hM0)] with s hs
  exact h2 s hs.1 hs.2

/-- For positive semidefinite `Θ` the transform (20) is finite exactly when every factor is positive
definite. -/
theorem integrable_exp_iff [Countable T] [Nonempty n] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.PosSemidef) {w : T → ℝ} (h0 : ∀ t, 0 ≤ w t)
    (hw : Summable w) :
    Integrable (fun ω => Real.exp (Θ * movingAverage w A ω).trace) P ↔
      ∀ t, (1 - (2 * w t / Fintype.card n) • Θ).PosDef := by
  have hs : Θ.IsSymm := by
    have := hΘ.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨fun h t => ?_, fun h => (mgf_movingAverage hA hs h0 hw h).1⟩
  by_contra ht
  rw [mul_div_assoc] at ht
  have h1 := lintegral_exp_eq_top hA hΘ (fun t => div_nonneg (h0 t) (Nat.cast_nonneg _))
    (hw.div_const _) ht
  have h2 := h.2
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.exp_pos _).le)] at h2
  exact h2.ne h1

omit [Fintype m] in
lemma posDef_one_sub_smul_one_iff [Finite m] [Nonempty m] (a θ : ℝ) :
    (1 - a • (θ • (1 : Matrix m m ℝ))).PosDef ↔ a * θ < 1 := by
  have := Fintype.ofFinite m
  have h1 : (1 : Matrix m m ℝ) - a • (θ • (1 : Matrix m m ℝ)) =
      diagonal fun _ => 1 - a * θ := by
    rw [smul_smul, smul_one_eq_diagonal, ← diagonal_one, diagonal_sub]
  rw [h1, posDef_diagonal_iff]
  simp

/-- The pole of the transform of the moving average, in the direction `Θ = θ I`: for the stationary
weights `E exp(θ tr S)` is finite exactly for `θ < n / (2(1-β))`, the value for the largest
weight `w_0 = 1 - β`. -/
theorem pole_movingAverage [Nonempty m] [Nonempty n] {A : ℕ → Ω → Matrix m n ℝ}
    (hA : IsStdGaussian P A) [IsProbabilityMeasure P] {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    Integrable (fun ω => Real.exp ((θ • (1 : Matrix m m ℝ)) *
      movingAverage (stationaryWeight β) A ω).trace) P ↔
        θ < Fintype.card n / (2 * (1 - β)) := by
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hP : (θ • (1 : Matrix m m ℝ)).PosSemidef := PosSemidef.one.smul hθ
  have h2 : 0 < 1 - β := by linarith
  rw [integrable_exp_iff hA hP (stationaryWeight_nonneg h0 h1)
    (hasSum_stationaryWeight h0 h1).summable]
  simp only [posDef_one_sub_smul_one_iff]
  rw [lt_div_iff₀ (by positivity)]
  constructor
  · intro h
    have h3 := h 0
    rw [stationaryWeight, pow_zero, mul_one, div_mul_eq_mul_div, div_lt_one hn] at h3
    linarith
  · intro h t
    rw [div_mul_eq_mul_div, div_lt_one hn]
    have h3 : stationaryWeight β t ≤ 1 - β :=
      mul_le_of_le_one_right h2.le (pow_le_one₀ h0 h1.le)
    nlinarith [mul_le_mul_of_nonneg_right h3 hθ]

/-- The pole of the transform `det(I - (2/ν) Θ)^{-ν/2}` of the fitted Wishart law in the direction
`Θ = θ I`: the matrix is positive definite exactly for `θ < ν/2`, and the transform tends to `∞` as
`θ` increases to `ν/2`. -/
theorem pole_wishart [Nonempty m] {ν : ℝ} (hν : 0 < ν) :
    (∀ θ : ℝ, (1 - (2 * ν⁻¹) • (θ • (1 : Matrix m m ℝ))).PosDef ↔ θ < ν / 2) ∧
      Tendsto (fun θ : ℝ => (1 - (2 * ν⁻¹) • (θ • (1 : Matrix m m ℝ))).det ^ (-ν / 2))
        (𝓝[<] (ν / 2)) atTop := by
  have h1 : ∀ θ : ℝ, (1 - (2 * ν⁻¹) • (θ • (1 : Matrix m m ℝ))).PosDef ↔ θ < ν / 2 := fun θ => by
    rw [posDef_one_sub_smul_one_iff, lt_div_iff₀ two_pos, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_lt_one hν, mul_comm]
  refine ⟨h1, (tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
  · have h2 : Continuous fun θ : ℝ => (1 - (2 * ν⁻¹) • (θ • (1 : Matrix m m ℝ))).det := by fun_prop
    refine (h2.tendsto' _ _ ?_).mono_left nhdsWithin_le_nhds
    rw [smul_smul, show 2 * ν⁻¹ * (ν / 2) = 1 by field_simp, one_smul, sub_self]
    exact det_zero
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact ((h1 θ).2 hθ).det_pos

end Pole

/-- After Proposition 5.1: the pole `ν_eff / 2` of the fitted Wishart transform is `1 + β` times the
pole `n / (2(1-β))` of the transform of the moving average. -/
theorem pole_ratio {β n : ℝ} (hn : 0 < n) (h0 : 0 ≤ β) (h1 : β < 1) :
    effDof n (stationaryWeight β) / 2 / (n / (2 * (1 - β))) = 1 + β := by
  rw [effDof_stationary h0 h1]
  have h2 : 1 - β ≠ 0 := by linarith
  field_simp

/-! ### Section 5.4: the warm-up window -/

/-- The weights after `N` steps started at zero, divided by their sum:
`(1-β) β^t / (1 - β^N)` for `t < N`. -/
noncomputable def warmupWeight (β : ℝ) (N : ℕ) (t : Fin N) : ℝ :=
  stationaryWeight β t / (1 - β ^ N)

lemma sum_warmupWeight {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {N : ℕ} (hN : N ≠ 0) :
    ∑ t, warmupWeight β N t = 1 := by
  have h2 : 1 - β ^ N ≠ 0 := by linarith [pow_lt_one₀ h0 h1 hN]
  simp only [warmupWeight, stationaryWeight]
  rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun t => β ^ t),
    mul_neg_geom_sum, div_self h2]

/-- The effective sample size after `N` steps:
`ν_eff(N) = n (1+β)(1-β^N) / ((1-β)(1+β^N))`. -/
theorem effDof_warmup {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {N : ℕ} (hN : N ≠ 0) (n : ℝ) :
    effDof n (warmupWeight β N) =
      n * ((1 + β) * (1 - β ^ N)) / ((1 - β) * (1 + β ^ N)) := by
  have h2 : 1 - β ^ N ≠ 0 := by linarith [pow_lt_one₀ h0 h1 hN]
  have h3 : 1 - β ≠ 0 := by linarith
  have h4 : 0 ≤ β ^ N := pow_nonneg h0 N
  have h5 : ∑' t, warmupWeight β N t ^ 2 =
      (1 - β) * (1 + β ^ N) / ((1 + β) * (1 - β ^ N)) := by
    rw [tsum_fintype]
    simp only [warmupWeight, stationaryWeight, div_pow, mul_pow]
    rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun t => (β ^ t) ^ 2)]
    have h6 : (1 - β) * (1 + β) * ∑ t ∈ Finset.range N, (β ^ t) ^ 2 = 1 - (β ^ N) ^ 2 := by
      have h7 := mul_neg_geom_sum (β ^ 2) N
      simp only [← pow_mul, mul_comm 2] at h7 ⊢
      rw [← h7]; ring
    have h8 : 1 + β ≠ 0 := by linarith
    field_simp
    linear_combination h6
  rw [effDof, h5, div_div_eq_mul_div]

/-- The effective sample size increases with the number of steps. -/
lemma effDof_warmup_strictMono {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {n : ℝ} (hn : 0 < n) {M N : ℕ}
    (hM : M ≠ 0) (h : M < N) :
    effDof n (warmupWeight β M) < effDof n (warmupWeight β N) := by
  rw [effDof_warmup h0.le h1 hM, effDof_warmup h0.le h1 (by omega)]
  have h2 : β ^ N < β ^ M := pow_lt_pow_right_of_lt_one₀ h0 h1 h
  have h3 : 0 < β ^ N := pow_pos h0 N
  have h4 : 0 < 1 - β := by linarith
  have h5 : 0 < n * (1 + β) * (1 - β) := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left h2 h5]

/-- If `ν_eff` passes `a` at step `N₀`, then the steps with `ν_eff > a` are those from `N₀` on. -/
lemma window_iff {β n a : ℝ} (h0 : 0 < β) (h1 : β < 1) (hn : 0 < n) {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    (h2 : effDof n (warmupWeight β (N₀ - 1)) ≤ a) (h3 : a < effDof n (warmupWeight β N₀)) {N : ℕ}
    (hN : N ≠ 0) : a < effDof n (warmupWeight β N) ↔ N₀ ≤ N := by
  constructor
  · intro h
    by_contra! h4
    rcases (show N ≤ N₀ - 1 by omega).eq_or_lt with h5 | h5
    · rw [h5] at h; linarith
    · linarith [effDof_warmup_strictMono h0 h1 hn hN h5]
  · intro h
    rcases h.eq_or_lt with h4 | h4
    · rwa [← h4]
    · exact h3.trans (effDof_warmup_strictMono h0 h1 hn (by omega) h4)

/-- The table of Section 5.4, first column of steps, at `β = 0.9482`: the first step with
`ν_eff > m - 1` is `1`, `5`, `3` and `45` for the four blocks. -/
theorem window_table {N : ℕ} (hN : N ≠ 0) :
    ((2048 : ℝ) - 1 < effDof 2048 (warmupWeight 0.9482 N) ↔ 1 ≤ N) ∧
    ((2048 : ℝ) - 1 < effDof 512 (warmupWeight 0.9482 N) ↔ 5 ≤ N) ∧
    ((5504 : ℝ) - 1 < effDof 2048 (warmupWeight 0.9482 N) ↔ 3 ≤ N) ∧
    ((64000 : ℝ) - 1 < effDof 2048 (warmupWeight 0.9482 N) ↔ 45 ≤ N) := by
  have h0 : (0 : ℝ) < 0.9482 := by norm_num
  have h1 : (0.9482 : ℝ) < 1 := by norm_num
  refine ⟨⟨fun _ => by omega, fun h => ?_⟩, ?_, ?_, ?_⟩
  · have h2 : (2048 : ℝ) - 1 < effDof 2048 (warmupWeight 0.9482 1) := by
      rw [effDof_warmup h0.le h1 one_ne_zero]; norm_num
    rcases h.eq_or_lt with h4 | h4
    · rwa [← h4]
    · exact h2.trans (effDof_warmup_strictMono h0 h1 (by norm_num) one_ne_zero h4)
  all_goals
    refine window_iff h0 h1 (by norm_num) (by norm_num) ?_ ?_ hN
    · rw [effDof_warmup h0.le h1 (by norm_num)]; norm_num
    · rw [effDof_warmup h0.le h1 (by norm_num)]; norm_num

/-- The table of Section 5.4, second column of steps: the first `N` with `n N ≥ m` is `1`, `4`, `3`
and `32`. -/
theorem full_rank_table (N : ℕ) :
    (2048 ≤ 2048 * N ↔ 1 ≤ N) ∧ (2048 ≤ 512 * N ↔ 4 ≤ N) ∧ (5504 ≤ 2048 * N ↔ 3 ≤ N) ∧
      (64000 ≤ 2048 * N ↔ 32 ≤ N) := by
  omega

/-! ### The sign of the Gindikin gamma function -/

/-- The Gindikin gamma function `Γ_m(s) = π^{m(m-1)/4} ∏_{j<m} Γ(s - j/2)`. -/
noncomputable def gindikinGamma (m : ℕ) (s : ℝ) : ℝ :=
  Real.pi ^ ((m : ℝ) * (m - 1) / 4) * ∏ j ∈ Finset.range m, Real.Gamma (s - j / 2)

/-- Section 5.4, the poles of `Γ_m(ν/2)`: for `ν ≥ 0` some factor `Γ(ν/2 - j/2)` is at a pole
`0, -1, -2, …` exactly when `ν` is one of `0, 1, …, m - 1`. -/
theorem gindikinGamma_poles (m : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    (∃ j ∈ Finset.range m, ∃ k : ℕ, ν / 2 - j / 2 = -k) ↔ ∃ i ∈ Finset.range m, ν = i := by
  constructor
  · rintro ⟨j, hj, k, h⟩
    have h1 : ν + 2 * k = j := by linarith
    have h2 : 2 * k ≤ j := by
      have : (2 * k : ℝ) ≤ j := by linarith
      exact_mod_cast this
    refine ⟨j - 2 * k, Finset.mem_range.2 ((Nat.sub_le _ _).trans_lt (Finset.mem_range.1 hj)), ?_⟩
    push_cast [Nat.cast_sub h2]
    linarith
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, 0, by simp⟩

/-- There are poles at negative `ν` too: for `m ≥ 2` one of them is `ν = -1`. -/
theorem gindikinGamma_pole_neg {m : ℕ} (hm : 2 ≤ m) :
    ∃ j ∈ Finset.range m, ∃ k : ℕ, (-1 : ℝ) / 2 - j / 2 = -k :=
  ⟨1, Finset.mem_range.2 hm, 1, by norm_num⟩

/-- Section 5.4: `Γ_4(ν/2) < 0` for `ν ∈ (2, 3)`. -/
theorem gindikinGamma_four_neg {ν : ℝ} (h2 : 2 < ν) (h3 : ν < 3) :
    gindikinGamma 4 (ν / 2) < 0 := by
  have h4 : Real.Gamma (ν / 2 - 3 / 2) < 0 := by
    have h5 := Real.Gamma_add_one (s := ν / 2 - 3 / 2) (by linarith)
    have h6 : 0 < Real.Gamma (ν / 2 - 3 / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
    rw [h5] at h6
    exact neg_of_mul_pos_right h6 (by linarith)
  have h7 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h8 : 0 < Real.Gamma (ν / 2 - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h9 : 0 < Real.Gamma (ν / 2 - 1) := Real.Gamma_pos_of_pos (by linarith)
  have h10 : ∏ j ∈ Finset.range 4, Real.Gamma (ν / 2 - j / 2) = Real.Gamma (ν / 2) *
      Real.Gamma (ν / 2 - 1 / 2) * Real.Gamma (ν / 2 - 1) * Real.Gamma (ν / 2 - 3 / 2) := by
    simp [Finset.prod_range_succ]
  rw [gindikinGamma, h10]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos Real.pi_pos _)
    (mul_neg_of_pos_of_neg (by positivity) h4)

end ReadingTheResidual
