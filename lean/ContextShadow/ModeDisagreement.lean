/-
"Every Context Casts a Shadow", Remark 6.4, last sentences: in which modes of `L_k` two weight
profiles disagree.

The centroids are `s = wᵀ A c` and `s' = w'ᵀ A c` with the sampling operator `A` of
`SpectralValues.lean`, so the disagreement in the mode `φ_n` is `W_n - W'_n`, where
`W_n = Σ_j w_j μ_k(I_j)⁻¹ ∫_{I_j} φ_n dμ_k`.

* Slowly varying modes are captured similarly (`slow_modes_agree`): `|W_n - W'_n|` is at most a
  constant times `√λ_n`, because the variation of `φ_n` on `[ε, Y]` is.
* The squares of the disagreements have the sum `Σ_j (w_j - w'_j)² / μ_k(I_j)`
  (`mode_disagreement_sum`), so for fixed profiles the disagreement in rapidly varying modes tends
  to zero (`rapid_modes_agree`).
* Which modes carry most of the disagreement depends on the sessions. For two sessions of equal
  logarithmic length the share of the slowest nonconstant mode is computed in closed form
  (`modeOne_share`), and for `k = 3/2`, `Y/ε = 100` it is more than `3/4` (`modeOne_share_gt`). If
  the older of two sessions is short, these are the rapidly varying modes: the share of any finite
  number of modes tends to zero with the length of that session (`short_session_share`).
-/
import ContextShadow.SpectralValues

namespace ContextShadow

open MeasureTheory Set RecencyOperator Real

variable {k ε Y : ℝ}

/-! ### The averages of the eigenfunctions -/

/-- The mass `μ_k([a, b)) = ∫_a^b y^{k-2} dy`. -/
noncomputable def mass (k a b : ℝ) : ℝ := ∫ y in a..b, y ^ (k - 2)

/-- The coefficient of the mode `φ_n` in the centroid `s = wᵀ A c` of Remark 6.4, for the sessions
`I_j = [y_j, y_{j+1})`, `j < N`, and the weights `w`: `Σ_j w_j μ_k(I_j)⁻¹ ∫_{I_j} φ_n dμ_k`. See
`centroid_spectral`. -/
noncomputable def modeWeight (k ε Y : ℝ) (N : ℕ) (y w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, w j * intervalMean k (y j) (y (j + 1)) (phi k ε Y n)

lemma modeWeight_sub (N : ℕ) (y w w' : ℕ → ℝ) (n : ℕ) :
    modeWeight k ε Y N y w n - modeWeight k ε Y N y w' n =
      modeWeight k ε Y N y (fun j => w j - w' j) n := by
  rw [modeWeight, modeWeight, modeWeight, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma intervalIntegrable_weight (r : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable (fun y => y ^ r * f y) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact (continuousOn_id.rpow_const fun y hy => .inl (ha.trans_le hy.1).ne').mul hf

lemma mass_pos (k : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < mass k a b := by
  refine intervalIntegral.integral_pos hab
    (continuousOn_id.rpow_const fun y hy => .inl (ha.trans_le hy.1).ne')
    (fun y hy => (rpow_pos_of_pos (ha.trans hy.1) _).le)
    ⟨a, left_mem_Icc.2 hab.le, rpow_pos_of_pos ha _⟩

/-- An average is near a constant if the function is. -/
lemma abs_intervalMean_sub_le {a b c M : ℝ} (ha : 0 < a) (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (h : ∀ y ∈ Icc a b, |f y - c| ≤ M) :
    |intervalMean k a b f - c| ≤ M := by
  have hm := mass_pos k ha hab
  have h1 : intervalMean k a b f - c = (mass k a b)⁻¹ * ∫ y in a..b, y ^ (k - 2) * (f y - c) := by
    have h2 : ∫ y in a..b, y ^ (k - 2) * (f y - c) =
        (∫ y in a..b, y ^ (k - 2) * f y) - mass k a b * c := by
      rw [mass, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub
        (intervalIntegrable_weight _ ha hab.le hf)
        (intervalIntegrable_weight _ ha hab.le continuousOn_const)]
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [h2, intervalMean, ← mass, mul_sub, inv_mul_cancel_left₀ hm.ne']
  have h3 : |∫ y in a..b, y ^ (k - 2) * (f y - c)| ≤ mass k a b * M := by
    rw [mass, ← intervalIntegral.integral_mul_const, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hab.le
      (Filter.Eventually.of_forall fun y hy => ?_)
      (intervalIntegrable_weight _ ha hab.le continuousOn_const)
    have hy0 := rpow_nonneg (ha.trans hy.1).le (k - 2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy0]
    exact mul_le_mul_of_nonneg_left (h y (Ioc_subset_Icc_self hy)) hy0
  rw [h1, abs_mul, abs_inv, abs_of_pos hm]
  calc _ ≤ (mass k a b)⁻¹ * (mass k a b * M) := by gcongr
    _ = M := inv_mul_cancel_left₀ hm.ne' M

/-! ### Slowly varying modes -/

/-- The variation of `φ_n` on `[ε, Y]` is at most `(λ_n ∫_ε^Y y^{-k} dy)^{1/2}`. -/
lemma abs_phi_sub_le (hε : 0 < ε) (hY : ε < Y) (n : ℕ) {y : ℝ} (hy : y ∈ Icc ε Y) :
    |phi k ε Y n y - phi k ε Y n ε| ≤ √(lam k (log (Y / ε)) n * ∫ y in ε..Y, y ^ (-k)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [phi_zero hε hY (hε.trans_le hy.1), phi_zero hε hY hε, sub_self, abs_zero]
    exact sqrt_nonneg _
  obtain ⟨u', h, he⟩ := recencyDom_phi (k := k) hε hY n
  have hF := h.formDom hε hY
  have hl := lam_pos k (span_pos hε hY) hn.ne'
  set A := ∫ y in ε..Y, y ^ (-k) with hA
  have hA0 : 0 < A := by
    have := mass_pos (2 - k) hε hY
    rw [mass] at this
    convert this using 3
    ring_nf
  have hAi : IntervalIntegrable (fun y => y ^ (-k)) volume ε Y := by
    simpa using intervalIntegrable_weight (-k) hε hY.le (continuousOn_const (c := (1 : ℝ)))
  -- the energy is `λ_n`
  have hE : ∫ y in ε..Y, y ^ k * ‖deriv (phi k ε Y n) y‖ ^ 2 = lam k (log (Y / ε)) n := by
    have h1 := h.energy_eq_pip hε hY
    have h2 := h.pip_op_phi hε hY n
    rw [pip_eq hε hY (phi k ε Y n), (isL2Basis_phi (k := k) hε hY).ortho, ite_eq_left rfl,
      mul_one] at h2
    rw [← h2, ← h1, energy]
  -- the fundamental theorem and Cauchy-Schwarz
  have hsub : uIcc ε y ⊆ uIcc ε Y := by
    rw [uIcc_of_le hy.1, uIcc_of_le hY.le]; exact Icc_subset_Icc_right hy.2
  have h1 := (hF.ac.mono hsub).integral_deriv_eq_sub
  rw [← h1]
  set lm := lam k (log (Y / ε)) n
  set s := √(A / lm) with hs
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  have hint : IntervalIntegrable (fun y => s / 2 * (y ^ k * ‖deriv (phi k ε Y n) y‖ ^ 2) +
      1 / (2 * s) * y ^ (-k)) volume ε Y := by
    exact (hF.int.const_mul _).add (hAi.const_mul _)
  have h2 : ‖∫ t in ε..y, deriv (phi k ε Y n) t‖ ≤ ∫ t in ε..y,
      (s / 2 * (t ^ k * ‖deriv (phi k ε Y n) t‖ ^ 2) + 1 / (2 * s) * t ^ (-k)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hy.1
      (Filter.Eventually.of_forall fun t ht => ?_) (hint.mono_set hsub)
    have ht0 : 0 < t := hε.trans ht.1
    have h3 := rpow_pos_of_pos ht0 k
    have h4 : t ^ (-k) = (t ^ k)⁻¹ := rpow_neg ht0.le k
    rw [h4]
    set v := ‖deriv (phi k ε Y n) t‖
    have h5 : 0 ≤ (s * t ^ k * v - 1) ^ 2 / (2 * s * t ^ k) := by positivity
    have h6 : (s * t ^ k * v - 1) ^ 2 / (2 * s * t ^ k) =
        s / 2 * (t ^ k * v ^ 2) + 1 / (2 * s) * (t ^ k)⁻¹ - v := by
      field_simp; ring
    linarith
  have h3 : ∫ t in ε..y, (s / 2 * (t ^ k * ‖deriv (phi k ε Y n) t‖ ^ 2) +
      1 / (2 * s) * t ^ (-k)) ≤ ∫ t in ε..Y,
      (s / 2 * (t ^ k * ‖deriv (phi k ε Y n) t‖ ^ 2) + 1 / (2 * s) * t ^ (-k)) := by
    refine intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2 ?_ hint
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := hε.trans ht.1
    have := rpow_pos_of_pos ht0 k
    have := rpow_pos_of_pos ht0 (-k)
    positivity
  have h4 : ∫ t in ε..Y, (s / 2 * (t ^ k * ‖deriv (phi k ε Y n) t‖ ^ 2) +
      1 / (2 * s) * t ^ (-k)) = s / 2 * lm + 1 / (2 * s) * A := by
    rw [intervalIntegral.integral_add (hF.int.const_mul _) (hAi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hE]
  have h5 : s / 2 * lm + 1 / (2 * s) * A = √(lm * A) := by
    have e1 : s ^ 2 = A / lm := sq_sqrt (by positivity)
    have e2 : √(lm * A) = lm * s := by
      rw [hs, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have : lm * √(A / lm) * (lm * √(A / lm)) = lm ^ 2 * √(A / lm) ^ 2 := by ring
      rw [this, sq_sqrt (by positivity)]
      field_simp
    have e3 : A = lm * s ^ 2 := by rw [e1]; field_simp
    have e4 : 1 / (2 * s) * A = lm * s / 2 := by rw [e3]; field_simp
    rw [e2, e4]; ring
  rw [← Real.norm_eq_abs]
  linarith

/-- The partition points lie in `[ε, Y]`. -/
lemma partition_mem {N : ℕ} {y : ℕ → ℝ} (h0 : ε ≤ y 0) (hy : ∀ j < N, y j < y (j + 1))
    (hN : y N ≤ Y) : ∀ j ≤ N, ε ≤ y j ∧ y j ≤ Y := by
  have h1 : ∀ i, i ≤ N → ε ≤ y i := fun i => by
    induction i with
    | zero => exact fun _ => h0
    | succ i ih => exact fun hi => (ih (by omega)).trans (hy i (by omega)).le
  have h2 : ∀ d i, i + d = N → y i ≤ Y := fun d => by
    induction d with
    | zero => intro i hi; rw [show i = N by omega]; exact hN
    | succ d ih => intro i hi; exact (hy i (by omega)).le.trans (ih (i + 1) (by omega))
  exact fun j hj => ⟨h1 j hj, h2 (N - j) j (by omega)⟩

/-- **Remark 6.4, slowly varying modes.** For two weight profiles with the same sum the
coefficients of the mode `φ_n` in the two centroids differ by at most
`(λ_n ∫_ε^Y y^{-k} dy)^{1/2} Σ_j |w_j - w'_j|`. For `n = 0` they are equal. So modes with small
`λ_n` are captured similarly by both profiles, for every choice of the sessions. -/
theorem slow_modes_agree (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {y : ℕ → ℝ} (h0 : ε ≤ y 0)
    (hy : ∀ j < N, y j < y (j + 1)) (hN : y N ≤ Y) {w w' : ℕ → ℝ}
    (hw : ∑ j ∈ Finset.range N, w j = ∑ j ∈ Finset.range N, w' j) (n : ℕ) :
    |modeWeight k ε Y N y w n - modeWeight k ε Y N y w' n| ≤
      √(lam k (log (Y / ε)) n * ∫ y in ε..Y, y ^ (-k)) *
        ∑ j ∈ Finset.range N, |w j - w' j| := by
  have hmem := partition_mem h0 hy hN
  rw [modeWeight_sub, modeWeight]
  have h1 : ∑ j ∈ Finset.range N, (w j - w' j) * phi k ε Y n ε = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hw, sub_self, zero_mul]
  have h2 : ∑ j ∈ Finset.range N, (w j - w' j) * intervalMean k (y j) (y (j + 1)) (phi k ε Y n) =
      ∑ j ∈ Finset.range N, (w j - w' j) *
        (intervalMean k (y j) (y (j + 1)) (phi k ε Y n) - phi k ε Y n ε) := by
    rw [← sub_zero (∑ j ∈ Finset.range N, _ * intervalMean _ _ _ _), ← h1,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj := Finset.mem_range.1 hj
  have hsub : Icc (y j) (y (j + 1)) ⊆ Icc ε Y :=
    Icc_subset_Icc (hmem j hj.le).1 (hmem (j + 1) hj).2
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_intervalMean_sub_le (hε.trans_le (hmem j hj.le).1) (hy j hj)
    ((continuousOn_phi hε n).mono hsub) fun z hz => abs_phi_sub_le hε hY n (hsub hz))
    (abs_nonneg _)

/-! ### The sum over all modes -/

/-- Parseval's identity for the averages over two intervals. -/
lemma hasSum_mean_mul (hε : 0 < ε) (hY : ε < Y) {a b c d : ℝ} (ha : ε ≤ a) (hab : a ≤ b)
    (hb : b ≤ Y) (hc : ε ≤ c) (hcd : c ≤ d) (hd : d ≤ Y) :
    HasSum (fun n => intervalMean k a b (phi k ε Y n) * intervalMean k c d (phi k ε Y n))
      ((mass k a b)⁻¹ * (mass k c d)⁻¹ * ∫ y, (Ioc a b).indicator (fun _ : ℝ => (1 : ℝ)) y *
        (Ioc c d).indicator (fun _ : ℝ => (1 : ℝ)) y ∂muP k ε Y) := by
  have := isFiniteMeasure_muP (k := k) hε hY
  have hg : ∀ a b : ℝ, MemLp ((Ioc a b).indicator fun _ : ℝ => (1 : ℝ)) 2 (muP k ε Y) :=
    fun a b => (memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
  have h1 : ∀ a b : ℝ, ε ≤ a → a ≤ b → b ≤ Y → ∀ u : ℝ → ℝ,
      ∫ y, (Ioc a b).indicator (fun _ : ℝ => (1 : ℝ)) y * u y ∂muP k ε Y =
      ∫ y in a..b, y ^ (k - 2) * u y := fun a b ha hab hb u => by
    rw [integral_muP hε hY, intervalIntegral.integral_of_le hY.le,
      intervalIntegral.integral_of_le hab]
    have h2 : ∀ y, (Ioc a b).indicator (fun _ : ℝ => (1 : ℝ)) y * u y * y ^ (k - 2) =
        (Ioc a b).indicator (fun y => y ^ (k - 2) * u y) y := fun y => by
      by_cases hy : y ∈ Ioc a b
      · rw [indicator_of_mem hy, indicator_of_mem hy]; ring
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]; ring
    simp only [h2]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 (Ioc_subset_Ioc ha hb)]
  refine (((isL2Basis_phi (k := k) hε hY).hasSum_mul (hg a b) (hg c d)).mul_left
    ((mass k a b)⁻¹ * (mass k c d)⁻¹)).congr_fun fun n => ?_
  rw [h1 a b ha hab hb, h1 c d hc hcd hd, intervalMean, intervalMean, ← mass, ← mass]
  ring

/-- **Remark 6.4, the total disagreement.** For two weight profiles `w`, `w'` the squared
differences of the coefficients of the modes add up to `Σ_j (w_j - w'_j)² / μ_k(I_j)`. -/
theorem mode_disagreement_sum (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {y : ℕ → ℝ} (h0 : ε ≤ y 0)
    (hy : ∀ j < N, y j < y (j + 1)) (hN : y N ≤ Y) (w w' : ℕ → ℝ) :
    HasSum (fun n => (modeWeight k ε Y N y w n - modeWeight k ε Y N y w' n) ^ 2)
      (∑ j ∈ Finset.range N, (w j - w' j) ^ 2 / mass k (y j) (y (j + 1))) := by
  have hmem := partition_mem h0 hy hN
  -- the products of the averages over two sessions
  have h1 : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      HasSum (fun n => intervalMean k (y i) (y (i + 1)) (phi k ε Y n) *
        intervalMean k (y j) (y (j + 1)) (phi k ε Y n))
        (if i = j then (mass k (y j) (y (j + 1)))⁻¹ else 0) := by
    intro i hi j hj
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    have h2 := hasSum_mean_mul (k := k) hε hY (hmem i hi.le).1 (hy i hi).le (hmem (i + 1) hi).2
      (hmem j hj.le).1 (hy j hj).le (hmem (j + 1) hj).2
    convert h2 using 1
    split_ifs with hij
    · subst hij
      have hm := mass_pos k (hε.trans_le (hmem i hi.le).1) (hy i hi)
      have h3 : ∫ z, (Ioc (y i) (y (i + 1))).indicator (fun _ : ℝ => (1 : ℝ)) z *
          (Ioc (y i) (y (i + 1))).indicator (fun _ : ℝ => (1 : ℝ)) z ∂muP k ε Y =
          mass k (y i) (y (i + 1)) := by
        rw [integral_muP hε hY, mass, intervalIntegral.integral_of_le hY.le,
          intervalIntegral.integral_of_le (hy i hi).le]
        have h4 : ∀ z, (Ioc (y i) (y (i + 1))).indicator (fun _ : ℝ => (1 : ℝ)) z *
            (Ioc (y i) (y (i + 1))).indicator (fun _ : ℝ => (1 : ℝ)) z * z ^ (k - 2) =
            (Ioc (y i) (y (i + 1))).indicator (fun z => z ^ (k - 2)) z := fun z => by
          by_cases hz : z ∈ Ioc (y i) (y (i + 1))
          · rw [indicator_of_mem hz, indicator_of_mem hz]; ring
          · rw [indicator_of_notMem hz, indicator_of_notMem hz]; ring
        simp only [h4]
        rw [setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.2 (Ioc_subset_Ioc (hmem i hi.le).1 (hmem (i + 1) hi).2)]
      rw [h3, mul_assoc, inv_mul_cancel₀ hm.ne', mul_one]
    · -- different sessions are disjoint
      have hmono : ∀ d a, a + d ≤ N → y a ≤ y (a + d) := fun d => by
        induction d with
        | zero => intro a _; rfl
        | succ d ih =>
          intro a ha
          exact (ih a (by omega)).trans (hy (a + d) (by omega)).le
      have h3 : ∀ z, (Ioc (y i) (y (i + 1))).indicator (fun _ : ℝ => (1 : ℝ)) z *
          (Ioc (y j) (y (j + 1))).indicator (fun _ : ℝ => (1 : ℝ)) z = 0 := fun z => by
        by_cases hz : z ∈ Ioc (y i) (y (i + 1))
        · by_cases hz' : z ∈ Ioc (y j) (y (j + 1))
          · exfalso
            rcases lt_or_gt_of_ne hij with h | h
            · have := hmono (j - (i + 1)) (i + 1) (by omega)
              rw [Nat.add_sub_cancel' (by omega : i + 1 ≤ j)] at this
              exact absurd hz'.1 (not_lt.2 (hz.2.trans this))
            · have := hmono (i - (j + 1)) (j + 1) (by omega)
              rw [Nat.add_sub_cancel' (by omega : j + 1 ≤ i)] at this
              exact absurd hz.1 (not_lt.2 (hz'.2.trans this))
          · rw [indicator_of_notMem hz', mul_zero]
        · rw [indicator_of_notMem hz, zero_mul]
      simp only [h3, integral_zero, mul_zero]
  have h2 := hasSum_sum fun i hi => hasSum_sum fun j hj =>
    (h1 i hi j hj).mul_left ((w i - w' i) * (w j - w' j))
  convert h2 using 1
  · funext n
    rw [modeWeight_sub, modeWeight, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hi, ite_true]
    rw [div_eq_mul_inv]; ring

/-- **Remark 6.4, rapidly varying modes.** For two fixed profiles the disagreement in the mode `φ_n`
tends to zero as `n → ∞`. -/
theorem rapid_modes_agree (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {y : ℕ → ℝ} (h0 : ε ≤ y 0)
    (hy : ∀ j < N, y j < y (j + 1)) (hN : y N ≤ Y) (w w' : ℕ → ℝ) :
    Filter.Tendsto (fun n => modeWeight k ε Y N y w n - modeWeight k ε Y N y w' n) Filter.atTop
      (nhds 0) := by
  have h1 := (mode_disagreement_sum (k := k) hε hY h0 hy hN w w').summable.tendsto_atTop_zero
  have h2 := h1.sqrt
  simp only [sqrt_sq_eq_abs, sqrt_zero] at h2
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2

/-! ### Two sessions of equal logarithmic length -/

lemma integral_rpow_sub_two {a b : ℝ} (hk : k ≠ 1) (ha : 0 < a) (hab : a ≤ b) :
    mass k a b = (b ^ (k - 1) - a ^ (k - 1)) / (k - 1) := by
  rw [mass, integral_rpow (Or.inr ⟨by intro h; apply hk; linarith, fun h => ?_⟩)]
  · congr 1 <;> ring_nf
  · rw [uIcc_of_le hab] at h; exact absurd h.1 (not_le.2 ha)

/-- The integral of the first eigenfunction: `y^{(k-1)/2} sin(ω log(y/ε)) / ω` is an
antiderivative of `y^{k-2} y^{-(k-1)/2} v_1(log(y/ε))`, with `ω = π/L`. -/
lemma integral_phi_one (hε : 0 < ε) (hY : ε < Y) {a b : ℝ} (ha : ε ≤ a) (hab : a ≤ b) :
    ∫ y in a..b, y ^ (k - 2) * phi k ε Y 1 y =
      (b ^ shift k * sin (freq (log (Y / ε)) 1 * log (b / ε)) -
        a ^ shift k * sin (freq (log (Y / ε)) 1 * log (a / ε))) / (freq (log (Y / ε)) 1 *
          √(∫ s in 0..log (Y / ε), mode (shift k) (log (Y / ε)) 1 s ^ 2)) := by
  set L := log (Y / ε)
  have hL : 0 < L := span_pos hε hY
  set ω := freq L 1 with hω
  have hω0 : 0 < ω := freq_pos hL 0
  set M := √(∫ s in 0..L, mode (shift k) L 1 s ^ 2)
  have hM : 0 < M := sqrt_pos.2 (integral_mode_sq_pos _ hL 1)
  have ha0 := hε.trans_le ha
  have h1 : ∀ y ∈ uIcc a b, HasDerivAt
      (fun y => y ^ shift k * sin (ω * log (y / ε)) / (ω * M)) (y ^ (k - 2) * phi k ε Y 1 y) y := by
    intro y hy
    rw [uIcc_of_le hab] at hy
    have hy0 : 0 < y := ha0.trans_le hy.1
    have h2 : HasDerivAt (fun y => ω * log (y / ε)) (ω * y⁻¹) y := by
      have h3 := ((hasDerivAt_id y).div_const ε).log (by simp only [id]; positivity)
      refine (h3.const_mul ω).congr_deriv ?_
      simp only [id]; field_simp
    refine (((hasDerivAt_rpow_const (p := shift k) (Or.inl hy0.ne')).mul h2.sin).div_const
      (ω * M)).congr_deriv ?_
    have e1 : phi k ε Y 1 y = y ^ (-shift k) * ((cos (ω * log (y / ε)) +
        shift k / ω * sin (ω * log (y / ε))) / M) := rfl
    have e2 : y ^ (k - 2) * y ^ (-shift k) = y ^ shift k * y⁻¹ := by
      rw [← rpow_add hy0, ← div_eq_mul_inv, ← rpow_sub_one hy0.ne', shift]; congr 1; ring
    rw [e1, rpow_sub_one hy0.ne', ← mul_assoc (y ^ (k - 2)), e2]
    field_simp
    ring
  have hc : ContinuousOn (phi k ε Y 1) (Icc a b) := by
    refine ContinuousOn.mul (continuousOn_id.rpow_const fun y hy => .inl
      (ha0.trans_le hy.1).ne') ((continuous_nmode _ _ 1).comp_continuousOn ?_)
    exact (continuousOn_id.div_const ε).log fun y hy => by
      have := ha0.trans_le hy.1
      simp only [id]; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (intervalIntegrable_weight _ ha0 hab hc)]
  ring

/-- **Remark 6.4, two sessions of equal logarithmic length.** The rapidly varying modes are not
always the primary source of disagreement. Let `k > 1` and take the two sessions `[ε, √(εY))` and
`[√(εY), Y)`, which have equal logarithmic length. For any two weight profiles with the same sum
that are not equal, the share of the first nonconstant mode in the squared disagreement
`Σ_n (W_n - W'_n)²` is `4a coth(aL/2) / (L λ_1)`, with `a = (k-1)/2` and `L = log(Y/ε)`. For
`k = 3/2`, `Y/ε = 100` it is more than `3/4` (`modeOne_share_gt`). -/
theorem modeOne_share (hk : 1 < k) (hε : 0 < ε) (hY : ε < Y) {y : ℕ → ℝ} (h0 : y 0 = ε)
    (h1 : y 1 = √(ε * Y)) (h2 : y 2 = Y) {w w' : ℕ → ℝ} (hw : w 0 + w 1 = w' 0 + w' 1)
    (hne : w 0 ≠ w' 0) :
    (modeWeight k ε Y 2 y w 1 - modeWeight k ε Y 2 y w' 1) ^ 2 /
        ∑' n, (modeWeight k ε Y 2 y w n - modeWeight k ε Y 2 y w' n) ^ 2 =
      4 * shift k * (cosh (shift k * log (Y / ε) / 2) / sinh (shift k * log (Y / ε) / 2)) /
        (log (Y / ε) * lam k (log (Y / ε)) 1) := by
  have hY0 : 0 < Y := hε.trans hY
  set L := log (Y / ε) with hLdef
  have hL : 0 < L := span_pos hε hY
  set a := shift k with ha
  have ha0 : 0 < a := by rw [ha, shift]; linarith
  have hka : k - 1 = 2 * a := by rw [ha, shift]; ring
  set m := √(ε * Y) with hm
  have hm0 : 0 < m := sqrt_pos.2 (by positivity)
  have hmsq : m ^ 2 = ε * Y := sq_sqrt (by positivity)
  have hεm : ε < m := by
    refine (pow_lt_pow_iff_left₀ hε.le hm0.le two_ne_zero).1 ?_
    rw [hmsq]; nlinarith
  have hmY : m < Y := by
    refine (pow_lt_pow_iff_left₀ hm0.le hY0.le two_ne_zero).1 ?_
    rw [hmsq]; nlinarith
  have hlogm : log (m / ε) = L / 2 := by
    have e1 : (m / ε) ^ 2 = Y / ε := by rw [div_pow, hmsq]; field_simp
    have e2 := congrArg log e1
    rw [log_pow] at e2
    push_cast at e2; linarith
  -- the powers of the three points
  set E := exp (a * L / 2) with hE
  have hE1 : 1 < E := one_lt_exp_iff.2 (by positivity)
  have hE0 : 0 < E := by linarith
  set e := ε ^ a with he
  have he0 : 0 < e := rpow_pos_of_pos hε _
  have pm : m ^ a = e * E := by
    have e1 : m = ε * exp (L / 2) := by
      rw [← hlogm, exp_log (by positivity)]; field_simp
    rw [e1, mul_rpow hε.le (exp_pos _).le, ← exp_mul, hE, he]; congr 2; ring
  have pY : Y ^ a = e * E ^ 2 := by
    have e1 : Y = ε * exp L := by
      rw [hLdef, exp_log (by positivity)]; field_simp
    rw [e1, mul_rpow hε.le (exp_pos _).le, ← exp_mul, hE, he, ← exp_nat_mul]
    congr 2; push_cast; ring
  have sqp : ∀ {z : ℝ}, 0 < z → z ^ (k - 1) = (z ^ a) ^ 2 := fun hz => by
    rw [hka, ← rpow_natCast, ← rpow_mul hz.le]; congr 1; push_cast; ring
  have hk1 : k ≠ 1 := by linarith
  have m₁ : mass k ε m = e ^ 2 * (E ^ 2 - 1) / (2 * a) := by
    rw [integral_rpow_sub_two hk1 hε hεm.le, sqp hm0, sqp hε, pm, ← he, hka]; ring
  have m₂ : mass k m Y = e ^ 2 * E ^ 2 * (E ^ 2 - 1) / (2 * a) := by
    rw [integral_rpow_sub_two hk1 hm0 hmY.le, sqp hY0, sqp hm0, pm, pY, hka]; ring
  -- the integrals of the first mode
  set ω := freq L 1 with hω
  have hω0 : 0 < ω := freq_pos hL 0
  have hωL : ω * L = π := by rw [hω, freq_mul_length hL.ne']; simp
  set M := ∫ s in 0..L, mode a L 1 s ^ 2 with hM
  have hM0 : 0 < M := integral_mode_sq_pos _ hL 1
  have i₁ : ∫ y in ε..m, y ^ (k - 2) * phi k ε Y 1 y = e * E / (ω * √M) := by
    rw [integral_phi_one hε hY le_rfl hεm.le, ← hLdef, hlogm, ← ha, pm, ← hω, ← hM, div_self hε.ne',
      log_one, mul_zero, sin_zero, mul_zero, sub_zero, show ω * (L / 2) = π / 2 by linarith,
      sin_pi_div_two, mul_one]
  have i₂ : ∫ y in m..Y, y ^ (k - 2) * phi k ε Y 1 y = -(e * E / (ω * √M)) := by
    rw [integral_phi_one hε hY hεm.le hmY.le, ← hLdef, hlogm, ← ha, pm, ← hω, ← hM, hωL, sin_pi,
      mul_zero, show ω * (L / 2) = π / 2 by linarith, sin_pi_div_two, mul_one]
    ring
  -- numerator and denominator
  have hd1 : w 1 - w' 1 = -(w 0 - w' 0) := by linarith
  have hpart : ∀ j < 2, y j < y (j + 1) := fun j hj => by
    interval_cases j
    · rw [h0, h1]; exact hεm
    · rw [h1, h2]; exact hmY
  have hden := (mode_disagreement_sum (k := k) hε hY h0.ge hpart h2.le w w').tsum_eq
  rw [hden, modeWeight_sub, modeWeight]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, Nat.reduceAdd]
  rw [intervalMean, intervalMean, ← mass, ← mass, i₁, i₂, m₁, m₂, hd1]
  have hMv : M = L * lam k L 1 / (2 * ω ^ 2) := by
    rw [hM, integral_mode_sq a hL one_ne_zero, lam_of_ne_zero k L one_ne_zero,
      show (k - 1) ^ 2 / 4 = a ^ 2 by rw [hka]; ring]
    have : ω = π / L := by rw [hω, freq]; simp
    rw [this]
    have := pi_pos
    field_simp
    push_cast
    ring
  have hl := lam_pos k hL one_ne_zero
  have hcs : cosh (a * L / 2) / sinh (a * L / 2) = (E ^ 2 + 1) / (E ^ 2 - 1) := by
    have hE2 : 0 < E ^ 2 - 1 := by nlinarith
    rw [cosh_eq, sinh_eq, exp_neg, ← hE]
    have : E - E⁻¹ ≠ 0 := by
      have : E - E⁻¹ = (E ^ 2 - 1) / E := by field_simp
      rw [this]; positivity
    field_simp
  rw [hcs]
  have hE2 : 0 < E ^ 2 - 1 := by nlinarith
  have hsq : √M ^ 2 = M := sq_sqrt hM0.le
  have hsM : 0 < √M := sqrt_pos.2 hM0
  have hdne : w 0 - w' 0 ≠ 0 := sub_ne_zero.2 hne
  have key : ((w 0 - w' 0) * ((e ^ 2 * (E ^ 2 - 1) / (2 * a))⁻¹ * (e * E / (ω * √M))) +
      -(w 0 - w' 0) * ((e ^ 2 * E ^ 2 * (E ^ 2 - 1) / (2 * a))⁻¹ * -(e * E / (ω * √M)))) ^ 2 =
      (w 0 - w' 0) ^ 2 * (2 * a) ^ 2 * (E ^ 2 + 1) ^ 2 /
        (e ^ 2 * E ^ 2 * (E ^ 2 - 1) ^ 2 * ω ^ 2 * M) := by
    conv_rhs => rw [← hsq]
    field_simp
  rw [key, hMv]
  field_simp
  ring

/-- For `k = 3/2` and `Y/ε = 100` the first nonconstant mode has more than `3/4` of the squared
disagreement of any two profiles on the two sessions of `modeOne_share`. -/
theorem modeOne_share_gt (hε : 0 < ε) (hY : Y = 100 * ε) {y : ℕ → ℝ} (h0 : y 0 = ε)
    (h1 : y 1 = √(ε * Y)) (h2 : y 2 = Y) {w w' : ℕ → ℝ} (hw : w 0 + w 1 = w' 0 + w' 1)
    (hne : w 0 ≠ w' 0) :
    3 / 4 < (modeWeight (3 / 2) ε Y 2 y w 1 - modeWeight (3 / 2) ε Y 2 y w' 1) ^ 2 /
        ∑' n, (modeWeight (3 / 2) ε Y 2 y w n - modeWeight (3 / 2) ε Y 2 y w' n) ^ 2 := by
  rw [modeOne_share (by norm_num) hε (by linarith) h0 h1 h2 hw hne]
  have hL : log (Y / ε) = log 100 := by rw [hY]; congr 1; field_simp
  obtain ⟨l1, l2⟩ := log_hundred
  rw [hL, lam_of_ne_zero _ _ one_ne_zero]
  set L := log 100 with hLdef
  have hL0 : 0 < L := by linarith
  have hs : shift (3 / 2) = 1 / 4 := by rw [shift]; norm_num
  rw [hs]
  -- `coth(L/8) = (√10 + 1)/(√10 - 1)`
  set E := exp (1 / 4 * L / 2) with hE
  have hE0 : 0 < E := exp_pos _
  have hE4 : (E ^ 2) ^ 2 = 10 := by
    rw [hE, ← exp_nat_mul, ← exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * (1 / 4 * L / 2)) = log 10 := by
      have : L = 2 * log 10 := by
        rw [hLdef, show (100 : ℝ) = 10 ^ 2 by norm_num, log_pow]; push_cast; ring
      rw [this]; push_cast; ring
    rw [this, exp_log (by norm_num)]
  have hE2 : E ^ 2 < 3.17 := by nlinarith [sq_nonneg E]
  have hE2' : 3 < E ^ 2 := by nlinarith [sq_nonneg E]
  have hcs : cosh (1 / 4 * L / 2) / sinh (1 / 4 * L / 2) = (E ^ 2 + 1) / (E ^ 2 - 1) := by
    rw [cosh_eq, sinh_eq, exp_neg, ← hE]
    have : E - E⁻¹ ≠ 0 := by
      have : E - E⁻¹ = (E ^ 2 - 1) / E := by field_simp
      rw [this]
      exact div_ne_zero (by linarith) hE0.ne'
    have : E ^ 2 - 1 ≠ 0 := by linarith
    field_simp
  have hcoth : 1.92 < (E ^ 2 + 1) / (E ^ 2 - 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  rw [hcs]
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hden : L * ((3 / 2 - 1) ^ 2 / 4 + ((1 : ℕ) : ℝ) ^ 2 * π ^ 2 / L ^ 2) =
      L / 16 + π ^ 2 / L := by field_simp; push_cast; ring
  rw [hden]
  have h3 : π ^ 2 / L < 2.1432 := by
    rw [div_lt_iff₀ hL0]; nlinarith
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-! ### A short session -/

/-- The two sessions `[ε, m)` and `[m, Y)`. -/
noncomputable def twoSessions (ε m Y : ℝ) (j : ℕ) : ℝ := if j = 0 then ε else if j = 1 then m else Y

/-- **Remark 6.4, a short session.** Which modes carry the disagreement depends on the sessions. Let
the two sessions be `[ε, m)` and `[m, Y)`, and take two weight profiles with the same sum that are
not equal. For every `M` the share of the modes `n < M` in the squared disagreement tends to zero as
`m → ε`. So if the older session is short, most of the disagreement is in rapidly varying modes, as
the paper says. For sessions of equal logarithmic length this fails: `modeOne_share_gt`. -/
theorem short_session_share (hε : 0 < ε) (hY : ε < Y) {w w' : ℕ → ℝ}
    (hw : w 0 + w 1 = w' 0 + w' 1) (hne : w 0 ≠ w' 0) (M : ℕ) :
    Filter.Tendsto (fun m => (∑ n ∈ Finset.range M, (modeWeight k ε Y 2 (twoSessions ε m Y) w n -
        modeWeight k ε Y 2 (twoSessions ε m Y) w' n) ^ 2) /
      ∑' n, (modeWeight k ε Y 2 (twoSessions ε m Y) w n -
        modeWeight k ε Y 2 (twoSessions ε m Y) w' n) ^ 2) (nhdsWithin ε (Ioi ε)) (nhds 0) := by
  set d := w 0 - w' 0 with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hd1 : w 1 - w' 1 = -d := by rw [hd]; linarith
  set B := ∑ n ∈ Finset.range M,
    (√(lam k (log (Y / ε)) n * ∫ y in ε..Y, y ^ (-k)) * (|d| + |d|)) ^ 2 with hB
  -- the mass of the short session tends to zero
  have hmass : Filter.Tendsto (fun m => B / d ^ 2 * mass k ε m) (nhdsWithin ε (Ioi ε))
      (nhds 0) := by
    have h1 : IntegrableOn (fun y : ℝ => y ^ (k - 2)) (uIcc ε Y) := by
      refine ContinuousOn.integrableOn_compact isCompact_uIcc ?_
      rw [uIcc_of_le hY.le]
      exact continuousOn_id.rpow_const fun y hy => .inl (hε.trans_le hy.1).ne'
    have h2 := intervalIntegral.continuousOn_primitive_interval h1 ε left_mem_uIcc
    rw [ContinuousWithinAt, intervalIntegral.integral_same, uIcc_of_le hY.le] at h2
    have h3 := (h2.mono_left (nhdsWithin_mono ε Ioo_subset_Icc_self)).const_mul (B / d ^ 2)
    rwa [nhdsWithin_Ioo_eq_nhdsGT hY, mul_zero] at h3
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => ?_) ?_ hmass
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  filter_upwards [Ioo_mem_nhdsGT hY] with m hm
  have e0 : twoSessions ε m Y 0 = ε := by simp [twoSessions]
  have e1 : twoSessions ε m Y 1 = m := by simp [twoSessions]
  have e2 : twoSessions ε m Y 2 = Y := by simp [twoSessions]
  have hstep : ∀ j < 2, twoSessions ε m Y j < twoSessions ε m Y (j + 1) := by
    intro j hj
    interval_cases j
    · rw [e0, e1]; exact hm.1
    · rw [e1, e2]; exact hm.2
  have hsum := (mode_disagreement_sum (k := k) hε hY e0.ge hstep e2.le w w').tsum_eq
  rw [Finset.sum_range_succ, Finset.sum_range_one, e0, e1, e2, ← hd, hd1, neg_sq] at hsum
  have hle : ∑ n ∈ Finset.range M, (modeWeight k ε Y 2 (twoSessions ε m Y) w n -
      modeWeight k ε Y 2 (twoSessions ε m Y) w' n) ^ 2 ≤ B := by
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 := slow_modes_agree (k := k) hε hY e0.ge hstep e2.le (w := w) (w' := w')
      (by simpa [Finset.sum_range_succ] using hw) n
    rw [Finset.sum_range_succ, Finset.sum_range_one, ← hd, hd1, abs_neg] at h1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have m1 := mass_pos k hε hm.1
  have m2 := mass_pos k (hε.trans hm.1) hm.2
  have hT : d ^ 2 / mass k ε m ≤ d ^ 2 / mass k ε m + d ^ 2 / mass k m Y :=
    le_add_of_nonneg_right (by positivity)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsum]
  calc _ ≤ B / (d ^ 2 / mass k ε m) := div_le_div₀ hB0 hle (by positivity) hT
    _ = _ := by field_simp

end ContextShadow
