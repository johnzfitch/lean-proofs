/-
"Shadow Tokens: Mathematical Proofs", Theorem 3.1(a), (b) and Remark 3.2; "Shadow KV", Theorem A.2
and the paragraph after it.

The nodes are the midpoint quantiles of a measure `p(y) dy` on `[ε, Y]`. The weights
`q(y_j)/p(y_j)`, divided by their sum, give the mean with respect to `q(y) dy`: for `φ ∈ C²` the
error is `O(δ²)`, where `δ` is the largest spacing, and no other weights `ω(y_j)` with a continuous
positive `ω` give this mean in the limit for every continuous `φ`. The theorem of the paper is the
case `p = y^{k-2}`, `q = 1`, with the weights `y^{2-k}`. Remark 3.2 is the case `p = 1/y`,
`q = y^{k-2}`, with the weights `y^{k-1}`.
-/
import ShadowTokens.Quantiles

namespace ShadowTokens

open MeasureTheory Set Filter Topology Finset

/-- The weight `ω(y_j) / ∑_i ω(y_i)` of node `j`. -/
noncomputable def nodeWeight (ω : ℝ → ℝ) (y : ℕ → ℝ) (N j : ℕ) : ℝ :=
  ω (y j) / ∑ i ∈ range N, ω (y i)

/-- The weighted mean `∑_j w_j φ(y_j)` over `N` nodes, `w_j = ω(y_j) / ∑_i ω(y_i)`. -/
noncomputable def nodeMean (ω φ : ℝ → ℝ) (y : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, nodeWeight ω y N j * φ (y j)

lemma nodeMean_eq (ω φ : ℝ → ℝ) (y : ℕ → ℝ) (N : ℕ) :
    nodeMean ω φ y N =
      (∑ j ∈ range N, φ (y j) * ω (y j)) / ∑ j ∈ range N, ω (y j) := by
  rw [nodeMean, sum_div]
  exact sum_congr rfl fun j _ => by rw [nodeWeight]; ring

/-- The mean of `φ` over `[ε, Y]` with respect to `q(y) dy`. -/
noncomputable def densityMean (q φ : ℝ → ℝ) (ε Y : ℝ) : ℝ :=
  (∫ z in ε..Y, φ z * q z) / ∫ z in ε..Y, q z

lemma densityMean_one (φ : ℝ → ℝ) (ε Y : ℝ) :
    densityMean (fun _ => 1) φ ε Y = 1 / (Y - ε) * ∫ z in ε..Y, φ z := by
  simp [densityMean, div_eq_inv_mul]

section

variable {p q ω φ : ℝ → ℝ} {ε Y : ℝ}

lemma densityMean_congr (hY : ε < Y) {q' : ℝ → ℝ} (h : ∀ z ∈ Set.Icc ε Y, q z = q' z) :
    densityMean q φ ε Y = densityMean q' φ ε Y := by
  have e : ∀ z ∈ Set.uIcc ε Y, q z = q' z := by rwa [uIcc_of_le hY.le]
  rw [densityMean, densityMean, intervalIntegral.integral_congr fun z hz => e z hz,
    intervalIntegral.integral_congr (g := fun z => φ z * q' z) fun z hz => by
      simp only [e z hz]]

lemma densityMean_mul_const {c : ℝ} (hc : c ≠ 0) :
    densityMean (fun z => c * q z) φ ε Y = densityMean q φ ε Y := by
  rw [densityMean, densityMean, intervalIntegral.integral_const_mul]
  simp_rw [mul_left_comm (φ _) c]
  rw [intervalIntegral.integral_const_mul, mul_div_mul_left _ _ hc]

/-- The limit of the weighted means is the mean with respect to `ω p dy`. -/
theorem tendsto_nodeMean (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) (hω : ContinuousOn ω (Set.Icc ε Y))
    (hω0 : ∀ y ∈ Set.Icc ε Y, 0 < ω y) (hφ : ContinuousOn φ (Set.Icc ε Y)) {y : ℕ → ℕ → ℝ}
    (h : ∀ N, IsQuantiles p ε Y N (y N)) :
    Tendsto (fun N => nodeMean ω φ (y N) N) atTop
      (𝓝 (densityMean (fun z => ω z * p z) φ ε Y)) := by
  have hP := mass_pos hY hp hp0
  have hB := mass_pos hY (p := fun z => ω z * p z) (hω.mul hp)
    fun z hz => mul_pos (hω0 z hz) (hp0 z hz)
  have h1 := tendsto_mean_quantiles hY hp hp0 (F := fun z => φ z * ω z) (hφ.mul hω) h
  have h2 := tendsto_mean_quantiles hY hp hp0 hω h
  have h3 := h1.div h2 (div_pos hB hP).ne'
  rw [div_div_div_cancel_right₀ hP.ne'] at h3
  simp only [densityMean, ← mul_assoc]
  refine h3.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hN)
  rw [nodeMean_eq, Pi.div_apply, mul_div_mul_left _ _ this]

/-- Two positive densities give the same mean to every continuous function only if one is a constant
multiple of the other. -/
lemma eq_mul_of_densityMean (hY : ε < Y) (hq : ContinuousOn q (Set.Icc ε Y))
    (hq0 : ∀ y ∈ Set.Icc ε Y, 0 < q y) (hω : ContinuousOn ω (Set.Icc ε Y))
    (hω0 : ∀ y ∈ Set.Icc ε Y, 0 < ω y)
    (h : ∀ φ, ContinuousOn φ (Set.Icc ε Y) → densityMean ω φ ε Y = densityMean q φ ε Y) :
    ∃ c > 0, ∀ z ∈ Set.Icc ε Y, ω z = c * q z := by
  have hA := mass_pos hY hω hω0
  have hB := mass_pos hY hq hq0
  have hd : ContinuousOn (fun z => ω z / (∫ z in ε..Y, ω z) - q z / ∫ z in ε..Y, q z)
      (Set.Icc ε Y) := (hω.div_const _).sub (hq.div_const _)
  have hI : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc ε Y) → IntervalIntegrable f volume ε Y :=
    fun hf => intervalIntegrable_sub hf (left_mem_Icc.2 hY.le) (right_mem_Icc.2 hY.le)
  set D := fun z => ω z / (∫ z in ε..Y, ω z) - q z / ∫ z in ε..Y, q z with hD
  have h1 : ∫ z in ε..Y, D z ^ 2 = 0 := by
    have h2 := h D hd
    rw [densityMean, densityMean, ← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
      ← sub_eq_zero, ← intervalIntegral.integral_sub
        (hI (f := fun z => D z * ω z / _) ((hd.mul hω).div_const _))
        (hI (f := fun z => D z * q z / _) ((hd.mul hq).div_const _))] at h2
    rw [← h2]
    exact intervalIntegral.integral_congr fun z _ => by simp only [hD]; ring
  have h3 : ∀ z ∈ Set.Icc ε Y, D z = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨z, hz, hne⟩ := hne
    have := intervalIntegral.integral_pos hY (f := fun z => D z ^ 2) (hd.pow 2)
      (fun x _ => sq_nonneg _) ⟨z, hz, by positivity⟩
    exact this.ne' h1
  refine ⟨(∫ z in ε..Y, ω z) / ∫ z in ε..Y, q z, div_pos hA hB, fun z hz => ?_⟩
  have h4 := h3 z hz
  simp only [hD] at h4
  rw [sub_eq_zero, div_eq_iff hA.ne'] at h4
  rw [h4]; ring

/-- **Uniqueness of the weights**, for nodes of any positive density `p` and the mean with respect
to any positive density `q`: the weighted means over the nodes tend to that mean for every
continuous `φ` exactly when `ω` is a constant multiple of `q/p`. -/
theorem weights_unique_density (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) (hq : ContinuousOn q (Set.Icc ε Y))
    (hq0 : ∀ y ∈ Set.Icc ε Y, 0 < q y) (hω : ContinuousOn ω (Set.Icc ε Y))
    (hω0 : ∀ y ∈ Set.Icc ε Y, 0 < ω y) {y : ℕ → ℕ → ℝ} (h : ∀ N, IsQuantiles p ε Y N (y N)) :
    (∀ φ, ContinuousOn φ (Set.Icc ε Y) →
      Tendsto (fun N => nodeMean ω φ (y N) N) atTop (𝓝 (densityMean q φ ε Y))) ↔
      ∃ c > 0, ∀ z ∈ Set.Icc ε Y, ω z = c * (q z / p z) := by
  constructor
  · intro H
    obtain ⟨c, hc, h1⟩ := eq_mul_of_densityMean hY hq hq0 (hω.mul hp)
      (fun z hz => mul_pos (hω0 z hz) (hp0 z hz)) fun φ hφ =>
        tendsto_nhds_unique (tendsto_nodeMean hY hp hp0 hω hω0 hφ h) (H φ hφ)
    refine ⟨c, hc, fun z hz => ?_⟩
    rw [← mul_div_assoc, eq_div_iff (hp0 z hz).ne']
    exact h1 z hz
  · rintro ⟨c, hc, H⟩ φ hφ
    have h1 := tendsto_nodeMean hY hp hp0 hω hω0 hφ h
    rwa [densityMean_congr hY (q' := fun z => c * q z) (fun z hz => by
      have := hp0 z hz
      rw [H z hz]; field_simp), densityMean_mul_const hc.ne'] at h1

/-- **The rate**, for nodes of a positive density `p ∈ C¹` and a positive weight `ω ∈ C²`: the
weighted mean of `φ ∈ C²` over `N ≥ 1` nodes differs from the mean with respect to `ω p dy` by at
most `C/N²`. -/
theorem nodeMean_error (hY : ε < Y) (hp : ContDiffOn ℝ 1 p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) (hω : ContDiffOn ℝ 2 ω (Set.Icc ε Y))
    (hω0 : ∀ y ∈ Set.Icc ε Y, 0 < ω y) (hφ : ContDiffOn ℝ 2 φ (Set.Icc ε Y)) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ), N ≠ 0 → IsQuantiles p ε Y N y →
      |nodeMean ω φ y N - densityMean (fun z => ω z * p z) φ ε Y| ≤ C / N ^ 2 := by
  have hP := mass_pos hY hp.continuousOn hp0
  have hB := mass_pos hY (p := fun z => ω z * p z) (hω.continuousOn.mul hp.continuousOn)
    fun z hz => mul_pos (hω0 z hz) (hp0 z hz)
  obtain ⟨C₁, h1⟩ := quantile_error hY hp hp0 (hφ.mul hω)
  obtain ⟨C₂, h2⟩ := quantile_error hY hp hp0 hω
  have hne : (Set.Icc ε Y).Nonempty := ⟨ε, left_mem_Icc.2 hY.le⟩
  obtain ⟨z₀, hz₀, hm⟩ := isCompact_Icc.exists_isMinOn hne hω.continuousOn
  set P := ∫ z in ε..Y, p z with hPd
  set A := ∫ z in ε..Y, φ z * ω z * p z with hA
  set B := ∫ z in ε..Y, ω z * p z with hBd
  set R := densityMean (fun z => ω z * p z) φ ε Y with hR
  have hRe : A = R * B := by
    rw [hR, densityMean, div_mul_cancel₀ _ hB.ne', hA]
    simp_rw [mul_assoc]
  refine ⟨(C₁ + |R| * C₂) / ω z₀, fun N y hN h => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h3 := h1 N y hN h
  have h4 := h2 N y hN h
  set a := (N : ℝ)⁻¹ * ∑ j ∈ range N, φ (y j) * ω (y j) with ha
  set b := (N : ℝ)⁻¹ * ∑ j ∈ range N, ω (y j) with hb
  have hb0 : ω z₀ ≤ b := by
    rw [hb, inv_mul_eq_div, le_div_iff₀ hN']
    calc ω z₀ * N = ∑ j ∈ range N, ω z₀ := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun j hj => hm (h j (Finset.mem_range.1 hj)).1
  have hz := hω0 z₀ hz₀
  have hbp := hz.trans_le hb0
  have h5 : nodeMean ω φ y N = a / b := by
    rw [nodeMean_eq, ha, hb, mul_div_mul_left _ _ (inv_ne_zero hN'.ne')]
  have h6 : a / b - R = ((a - A / P) - R * (b - B / P)) / b := by
    rw [hRe]; field_simp; ring
  rw [h5, h6, abs_div, abs_of_pos hbp]
  have h7 : |a - A / P - R * (b - B / P)| ≤ (C₁ + |R| * C₂) / N ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, add_div, mul_div_assoc]
    exact add_le_add h3 (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
  calc _ ≤ (C₁ + |R| * C₂) / N ^ 2 / b := div_le_div_of_nonneg_right h7 hbp.le
    _ ≤ (C₁ + |R| * C₂) / N ^ 2 / ω z₀ :=
        div_le_div_of_nonneg_left ((abs_nonneg _).trans h7) hz hb0
    _ = _ := by ring

/-- The set of the spacings between consecutive nodes. Its greatest element is the `δ` of the paper;
it exists for `N ≥ 2` nodes. -/
def spacings (y : ℕ → ℝ) (N : ℕ) : Set ℝ := {s | ∃ j, j + 1 < N ∧ s = y (j + 1) - y j}

lemma exists_isGreatest_spacings (y : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∃ δ, IsGreatest (spacings y N) δ := by
  have hf : (spacings y N).Finite := by
    refine ((Finset.range N).finite_toSet.image fun j => y (j + 1) - y j).subset ?_
    rintro s ⟨j, hj, rfl⟩
    exact ⟨j, by simp; omega, rfl⟩
  exact (hf.isCompact.exists_isGreatest ⟨_, 0, by omega, rfl⟩)

/-- The rate in terms of the largest spacing `δ` of the nodes: the error is at most `C δ²`. -/
theorem nodeMean_error_spacing (hY : ε < Y) (hp : ContDiffOn ℝ 1 p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) (hω : ContDiffOn ℝ 2 ω (Set.Icc ε Y))
    (hω0 : ∀ y ∈ Set.Icc ε Y, 0 < ω y) (hφ : ContDiffOn ℝ 2 φ (Set.Icc ε Y)) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsQuantiles p ε Y N y → IsGreatest (spacings y N) δ →
      |nodeMean ω φ y N - densityMean (fun z => ω z * p z) φ ε Y| ≤ C * δ ^ 2 := by
  obtain ⟨C, hC⟩ := nodeMean_error hY hp hp0 hω hω0 hφ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.continuousOn
  have hP := mass_pos hY hp.continuousOn hp0
  refine ⟨|C| * (M / ∫ z in ε..Y, p z) ^ 2, fun N y δ h hδ => ?_⟩
  obtain ⟨⟨j, hj, hδj⟩, -⟩ := hδ
  have h1 := h.inv_le hY hp.continuousOn hp0
    (fun z hz => (le_abs_self _).trans (hM z hz)) hj hδj.ge
  refine (hC N y (by omega) h).trans ?_
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  calc C / N ^ 2 ≤ |C| * ((N : ℝ)⁻¹) ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv]; gcongr; exact le_abs_self C
    _ ≤ |C| * ((M / ∫ z in ε..Y, p z) * δ) ^ 2 := by gcongr
    _ = _ := by ring

end

/-! ### The densities of the paper -/

section Powers

variable {ε Y : ℝ}

lemma contDiffOn_rpow (hε : 0 < ε) (r : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun y : ℝ => y ^ r) (Set.Icc ε Y) :=
  contDiffOn_id.rpow_const_of_ne fun _ hz => (hε.trans_le hz.1).ne'

lemma rpow_pos_on (hε : 0 < ε) (r : ℝ) : ∀ y ∈ Set.Icc ε Y, 0 < y ^ r := fun _ hy =>
  Real.rpow_pos_of_pos (hε.trans_le hy.1) _

/-- **Theorem 3.1(a), quadrature.** Let `y_1 < ⋯ < y_N` be the `(j - 1/2)/N` quantiles of `dμ_k =
y^{k-2} dy` on `[ε, Y]`, `δ` the largest spacing between consecutive nodes, and `w_j = y_j^{2-k} /
∑_i y_i^{2-k}`. For `φ ∈ C²` the sum `∑_j w_j φ(y_j)` differs from `(Y - ε)⁻¹ ∫ φ dy` by at most `C
δ²`, where `C` depends on `φ`, `k`, `ε` and `Y` only. Since `δ` is the greatest of the spacings,
there are at least two nodes. -/
theorem petersson_quadrature (hε : 0 < ε) (hY : ε < Y) (k : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc ε Y)) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsQuantiles (fun y => y ^ (k - 2)) ε Y N y →
      IsGreatest (spacings y N) δ →
      |∑ j ∈ range N, y j ^ (2 - k) / (∑ i ∈ range N, y i ^ (2 - k)) * φ (y j) -
        1 / (Y - ε) * ∫ z in ε..Y, φ z| ≤ C * δ ^ 2 := by
  obtain ⟨C, hC⟩ := nodeMean_error_spacing hY (contDiffOn_rpow hε (k - 2) 1)
    (rpow_pos_on hε _) (contDiffOn_rpow hε (2 - k) 2) (rpow_pos_on hε _) hφ
  refine ⟨C, fun N y δ h hδ => ?_⟩
  have h1 := hC N y δ h hδ
  rwa [densityMean_congr hY (q' := fun _ => 1) (fun z hz => by
    rw [← Real.rpow_add (hε.trans_le hz.1)]; simp), densityMean_one] at h1

/-- **Theorem 3.1(a)**, the bound in terms of the number `N ≥ 1` of nodes. -/
theorem petersson_quadrature_card (hε : 0 < ε) (hY : ε < Y) (k : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc ε Y)) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ), N ≠ 0 → IsQuantiles (fun y => y ^ (k - 2)) ε Y N y →
      |∑ j ∈ range N, y j ^ (2 - k) / (∑ i ∈ range N, y i ^ (2 - k)) * φ (y j) -
        1 / (Y - ε) * ∫ z in ε..Y, φ z| ≤ C / N ^ 2 := by
  obtain ⟨C, hC⟩ := nodeMean_error hY (contDiffOn_rpow hε (k - 2) 1)
    (rpow_pos_on hε _) (contDiffOn_rpow hε (2 - k) 2) (rpow_pos_on hε _) hφ
  refine ⟨C, fun N y hN h => ?_⟩
  have h1 := hC N y hN h
  rwa [densityMean_congr hY (q' := fun _ => 1) (fun z hz => by
    rw [← Real.rpow_add (hε.trans_le hz.1)]; simp), densityMean_one] at h1

/-- **Theorem 3.1(b), uniqueness.** Let `ω` be continuous and positive on `[ε, Y]`. The sums
`∑_j ω(y_j) φ(y_j) / ∑_j ω(y_j)` over the `(j - 1/2)/N` quantiles of `μ_k` tend to
`(Y - ε)⁻¹ ∫ φ dy` for every continuous `φ` exactly when `ω(y) = c y^{2-k}` with a constant `c`. -/
theorem petersson_unique (hε : 0 < ε) (hY : ε < Y) (k : ℝ) {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Set.Icc ε Y)) (hω0 : ∀ y ∈ Set.Icc ε Y, 0 < ω y) {y : ℕ → ℕ → ℝ}
    (h : ∀ N, IsQuantiles (fun y => y ^ (k - 2)) ε Y N (y N)) :
    (∀ φ, ContinuousOn φ (Set.Icc ε Y) →
      Tendsto (fun N => ∑ j ∈ range N, ω (y N j) / (∑ i ∈ range N, ω (y N i)) * φ (y N j)) atTop
        (𝓝 (1 / (Y - ε) * ∫ z in ε..Y, φ z))) ↔
      ∃ c > 0, ∀ z ∈ Set.Icc ε Y, ω z = c * z ^ (2 - k) := by
  have h1 := weights_unique_density hY (contDiffOn_rpow hε (k - 2) 0).continuousOn
    (rpow_pos_on hε _) (q := fun _ => 1) continuousOn_const (fun _ _ => one_pos) hω hω0 h
  simp only [densityMean_one] at h1
  refine h1.trans (exists_congr fun c => and_congr_right fun _ => forall₂_congr fun z hz => ?_)
  rw [one_div, ← Real.rpow_neg (hε.trans_le hz.1).le, neg_sub]

/-- **Remark 3.2**, "sessions equally spaced in time have density `dy/y`". In the time `t = log y`,
measured on `[log ε, log Y]`, the midpoint quantiles of `dy/y` are the equally spaced points
`log y_j = log ε + ((j + 1/2)/N) (log Y - log ε)`, `j = 0, …, N - 1`. -/
theorem isQuantiles_equal_spacing_iff (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {y : ℕ → ℝ} :
    IsQuantiles (fun y => 1 / y) ε Y N y ↔ ∀ j < N, 0 < y j ∧
      Real.log (y j) = Real.log ε + (j + 1 / 2) / N * (Real.log Y - Real.log ε) := by
  have hL : 0 < Real.log Y - Real.log ε := sub_pos.2 (Real.log_lt_log hε hY)
  have hcdf : ∀ z : ℝ, 0 < z → cdf (fun y => 1 / y) ε Y z =
      (Real.log z - Real.log ε) / (Real.log Y - Real.log ε) := fun z hz => by
    rw [cdf, integral_one_div_of_pos hε hz, integral_one_div_of_pos hε (hε.trans hY),
      Real.log_div hz.ne' hε.ne', Real.log_div (hε.trans hY).ne' hε.ne']
  refine forall₂_congr fun j hj => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have h0 := hε.trans_le h1.1
    rw [hcdf _ h0, div_eq_iff hL.ne'] at h2
    exact ⟨h0, by linarith⟩
  · have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le j).trans_lt hj
    have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    have h3 : 0 ≤ ((j : ℝ) + 1 / 2) / N := by positivity
    have h4 : ((j : ℝ) + 1 / 2) / N ≤ 1 := (div_le_one hN).2 (by linarith)
    refine ⟨⟨(Real.log_le_log_iff hε h1).1 ?_, (Real.log_le_log_iff h1 (hε.trans hY)).1 ?_⟩, ?_⟩
    · rw [h2]; nlinarith
    · rw [h2]; nlinarith
    · rw [hcdf _ h1, h2]; field_simp; ring

/-- **Remark 3.2.** Sessions equally spaced in time have density `dy/y`. For nodes that are the
midpoint quantiles of `dy/y`, the weights that give the mean with respect to `dμ_k = y^{k-2} dy` are
`y_j^{k-1}`, and only these up to a constant factor. -/
theorem equal_spacing_unique (hε : 0 < ε) (hY : ε < Y) (k : ℝ) {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Set.Icc ε Y)) (hω0 : ∀ y ∈ Set.Icc ε Y, 0 < ω y) {y : ℕ → ℕ → ℝ}
    (h : ∀ N, IsQuantiles (fun y => 1 / y) ε Y N (y N)) :
    (∀ φ, ContinuousOn φ (Set.Icc ε Y) →
      Tendsto (fun N => ∑ j ∈ range N, ω (y N j) / (∑ i ∈ range N, ω (y N i)) * φ (y N j)) atTop
        (𝓝 ((∫ z in ε..Y, φ z * z ^ (k - 2)) / ∫ z in ε..Y, z ^ (k - 2)))) ↔
      ∃ c > 0, ∀ z ∈ Set.Icc ε Y, ω z = c * z ^ (k - 1) := by
  have hc : ContinuousOn (fun y : ℝ => 1 / y) (Set.Icc ε Y) :=
    continuousOn_const.div continuousOn_id fun z hz => (hε.trans_le hz.1).ne'
  have h1 := weights_unique_density hY hc
    (fun z hz => one_div_pos.2 (hε.trans_le hz.1)) (q := fun y => y ^ (k - 2))
    (contDiffOn_rpow hε (k - 2) 0).continuousOn (rpow_pos_on hε _) hω hω0 h
  refine h1.trans (exists_congr fun c => and_congr_right fun _ => forall₂_congr fun z hz => ?_)
  have hz0 := hε.trans_le hz.1
  rw [div_div_eq_mul_div, div_one, ← Real.rpow_add_one hz0.ne']
  norm_num [sub_add]

/-- **Remark 3.2**, the rate: with the weights `y_j^{k-1}` the error for `φ ∈ C²` is `O(δ²)`. -/
theorem equal_spacing_quadrature (hε : 0 < ε) (hY : ε < Y) (k : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc ε Y)) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsQuantiles (fun y => 1 / y) ε Y N y →
      IsGreatest (spacings y N) δ →
      |∑ j ∈ range N, y j ^ (k - 1) / (∑ i ∈ range N, y i ^ (k - 1)) * φ (y j) -
        (∫ z in ε..Y, φ z * z ^ (k - 2)) / ∫ z in ε..Y, z ^ (k - 2)| ≤ C * δ ^ 2 := by
  obtain ⟨C, hC⟩ := nodeMean_error_spacing hY (p := fun y => 1 / y)
    (contDiffOn_const.div contDiffOn_id fun z hz => (hε.trans_le hz.1).ne')
    (fun z hz => one_div_pos.2 (hε.trans_le hz.1)) (contDiffOn_rpow hε (k - 1) 2)
    (rpow_pos_on hε _) hφ
  refine ⟨C, fun N y δ h hδ => ?_⟩
  have h1 := hC N y δ h hδ
  rwa [densityMean_congr hY (q' := fun y => y ^ (k - 2)) (fun z hz => by
    have hz0 := hε.trans_le hz.1
    rw [mul_one_div, ← Real.rpow_sub_one hz0.ne']; ring_nf)] at h1

/-- **Remark 3.2**, last claim: the weights `y^{k-1}` are proportional to the Petersson weights
`y^{2-k}` on `[ε, Y]` exactly at `k = 3/2`, where the two are equal. -/
theorem equal_spacing_eq_petersson_iff (hε : 0 < ε) (hY : ε < Y) (k : ℝ) :
    ((∃ c, ∀ y ∈ Set.Icc ε Y, y ^ (k - 1) = c * y ^ (2 - k)) ↔ k = 3 / 2) ∧
      (k = 3 / 2 → ∀ y : ℝ, y ^ (k - 1) = y ^ (2 - k)) := by
  have h2 : k = 3 / 2 → ∀ y : ℝ, y ^ (k - 1) = y ^ (2 - k) := by
    rintro rfl y; norm_num
  refine ⟨⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨1, fun y _ => by rw [one_mul, h2 h]⟩⟩, h2⟩
  have hY0 := hε.trans hY
  have key : ∀ y ∈ Set.Icc ε Y, y ^ (2 * k - 3) = c := fun y hy => by
    have hy0 := hε.trans_le hy.1
    rw [show 2 * k - 3 = (k - 1) - (2 - k) by ring, Real.rpow_sub hy0, hc y hy,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hy0 _).ne']
  have h3 : ε ^ (2 * k - 3) = Y ^ (2 * k - 3) :=
    (key ε (left_mem_Icc.2 hY.le)).trans (key Y (right_mem_Icc.2 hY.le)).symm
  by_contra hne
  have h4 : 2 * k - 3 ≠ 0 := fun h => hne (by linarith)
  exact hY.ne ((Real.rpow_left_inj hε.le hY0.le h4).1 h3)

end Powers

end ShadowTokens
