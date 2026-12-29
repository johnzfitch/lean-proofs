/-
"Shadow Tokens: Mathematical Proofs", Section 7.4, the last sentence: a lower bound for the
eigenvalues of the kernel operators. This file has the function `g(u) = -log tanh(u/2)` and its
integral, `∫_0^∞ g = π²/4`.

The function enters through Cauchy's determinant: `|e^t - e^s|/(e^t + e^s) = e^{-g(|t - s|)}`. For
`u > 0`, `g(u) = 2 ∑ e^{-(2j+1)u}/(2j+1)`, and integration term by term gives
`2 ∑ 1/(2j+1)² = π²/4`. On a bounded interval the integral is smaller, and this is where the
eigenvalues leave the law of the symbol.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues

namespace ShadowTokens

open MeasureTheory Filter Topology Set

/-- `g(u) = log(1 + e^{-u}) - log(1 - e^{-u})`, which is `-log tanh(u/2)` for `u > 0`. -/
noncomputable def logTanh (u : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-u)) - Real.log (1 - Real.exp (-u))

lemma measurable_logTanh : Measurable logTanh := by
  unfold logTanh
  fun_prop

lemma logTanh_pos {u : ℝ} (hu : 0 < u) : 0 < logTanh u := by
  have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact sub_pos.2 (Real.log_lt_log (by linarith) (by linarith [Real.exp_pos (-u)]))

lemma logTanh_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ logTanh u := by
  rcases hu.eq_or_lt with rfl | h
  · simp only [logTanh, neg_zero, Real.exp_zero, sub_self, Real.log_zero, sub_zero]
    exact Real.log_nonneg (by norm_num)
  · exact (logTanh_pos h).le

/-- `g(u) = -log tanh(u/2)`. -/
lemma logTanh_eq {u : ℝ} (hu : 0 < u) : logTanh u = -Real.log (Real.tanh (u / 2)) := by
  have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 := Real.exp_pos (-u)
  rw [logTanh, ← Real.log_div (by linarith) (by linarith), ← Real.log_inv,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  congr 1
  have h3 : Real.exp (-u) = Real.exp (-(u / 2)) * Real.exp (-(u / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 := Real.exp_pos (-(u / 2))
  have h6 : Real.exp (-(u / 2)) < Real.exp (u / 2) := Real.exp_lt_exp.2 (by linarith)
  rw [show 1 + Real.exp (-u) = Real.exp (-(u / 2)) * (Real.exp (u / 2) + Real.exp (-(u / 2))) by
      rw [h3]; linear_combination -h4,
    show 1 - Real.exp (-u) = Real.exp (-(u / 2)) * (Real.exp (u / 2) - Real.exp (-(u / 2))) by
      rw [h3]; linear_combination -h4]
  have h7 : Real.exp (u / 2) - Real.exp (-(u / 2)) ≠ 0 := (sub_pos.2 h6).ne'
  field_simp

/-- `log|e^t + e^s| - log|e^t - e^s| = g(|t - s|)`. -/
lemma log_add_sub_log_abs_sub {t s : ℝ} (h : t ≠ s) :
    Real.log (Real.exp t + Real.exp s) - Real.log |Real.exp t - Real.exp s| =
      logTanh |t - s| := by
  wlog hlt : s < t generalizing t s
  · have := this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h)
    rw [abs_sub_comm t s, ← this, add_comm, abs_sub_comm (Real.exp s)]
  have h1 : 0 < t - s := sub_pos.2 hlt
  have h2 : Real.exp (-(t - s)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h3 : Real.exp s = Real.exp t * Real.exp (-(t - s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 := Real.exp_pos t
  have h5 := Real.exp_pos (-(t - s))
  rw [abs_of_pos h1, abs_of_pos (sub_pos.2 (Real.exp_lt_exp.2 hlt)), logTanh, h3,
    show Real.exp t + Real.exp t * Real.exp (-(t - s)) =
      Real.exp t * (1 + Real.exp (-(t - s))) by ring,
    show Real.exp t - Real.exp t * Real.exp (-(t - s)) =
      Real.exp t * (1 - Real.exp (-(t - s))) by ring, Real.log_mul h4.ne' (by linarith),
    Real.log_mul h4.ne' (by linarith)]
  ring

/-- `∑ 1/(2j+1)² = π²/8`. -/
lemma hasSum_odd_sq : HasSum (fun j : ℕ => 1 / (2 * (j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ n, f n = 1 / (n : ℝ) ^ 2 := ⟨_, fun n => rfl⟩
  have h1 : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two.congr_fun hf
  have h2 : HasSum (fun j : ℕ => f (2 * j)) (Real.pi ^ 2 / 24) := by
    have h3 := h1.mul_left (1 / 4)
    rw [show 1 / 4 * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 by ring] at h3
    refine h3.congr_fun fun j => ?_
    rw [hf, hf, Nat.cast_mul, mul_pow, one_div_mul_one_div]
    norm_num
  have h4 : Summable fun j : ℕ => f (2 * j + 1) :=
    h1.summable.comp_injective (i := fun j : ℕ => 2 * j + 1) fun i j h => by
      simp only at h
      omega
  have h5 := tsum_even_add_odd h2.summable h4
  rw [h1.tsum_eq, h2.tsum_eq] at h5
  have h6 := h4.hasSum
  rw [show ∑' j : ℕ, f (2 * j + 1) = Real.pi ^ 2 / 8 by linarith] at h6
  refine h6.congr_fun fun j => ?_
  rw [hf]
  push_cast
  rfl

/-- `∫_0^∞ g = π²/4`. -/
lemma lintegral_logTanh :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (logTanh u) = ENNReal.ofReal (Real.pi ^ 2 / 4) := by
  have h1 : ∀ u ∈ Ioi (0 : ℝ), HasSum
      (fun j : ℕ => 2 * (1 / (2 * (j : ℝ) + 1)) * Real.exp (-(2 * (j : ℝ) + 1) * u))
      (logTanh u) := by
    intro u hu
    have h2 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith [mem_Ioi.1 hu])
    have h3 := Real.hasSum_log_sub_log_of_abs_lt_one (x := Real.exp (-u))
      (by rwa [abs_of_pos (Real.exp_pos _)])
    refine h3.congr_fun fun j => ?_
    rw [← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have h2 : ∀ j : ℕ, ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal
      (2 * (1 / (2 * (j : ℝ) + 1)) * Real.exp (-(2 * (j : ℝ) + 1) * u)) =
      ENNReal.ofReal (2 * (1 / (2 * (j : ℝ) + 1) ^ 2)) := by
    intro j
    have h3 : -(2 * (j : ℝ) + 1) < 0 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi h3 0).const_mul _)
      (Eventually.of_forall fun u => by positivity), integral_const_mul, integral_exp_mul_Ioi h3]
    congr 1
    have : 2 * (j : ℝ) + 1 ≠ 0 := by linarith
    simp only [mul_zero, Real.exp_zero]
    field_simp
  calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (logTanh u)
      = ∫⁻ u in Ioi (0 : ℝ), ∑' j : ℕ, ENNReal.ofReal
          (2 * (1 / (2 * (j : ℝ) + 1)) * Real.exp (-(2 * (j : ℝ) + 1) * u)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        rw [← (h1 u hu).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
          (h1 u hu).summable]
    _ = ∑' j : ℕ, ENNReal.ofReal (2 * (1 / (2 * (j : ℝ) + 1) ^ 2)) := by
        rw [lintegral_tsum fun j => by fun_prop]
        exact tsum_congr h2
    _ = ENNReal.ofReal (Real.pi ^ 2 / 4) := by
        have h3 := hasSum_odd_sq.mul_left 2
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) h3.summable, h3.tsum_eq]
        congr 1
        ring

lemma integrableOn_logTanh : IntegrableOn logTanh (Ioi 0) := by
  refine ⟨measurable_logTanh.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun u hu =>
    (logTanh_pos hu).le), lintegral_logTanh]
  exact ENNReal.ofReal_lt_top

/-- `∫_0^∞ -log tanh(u/2) du = π²/4`. -/
theorem integral_logTanh : ∫ u in Ioi (0 : ℝ), logTanh u = Real.pi ^ 2 / 4 := by
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono fun u hu =>
    (logTanh_pos hu).le) measurable_logTanh.aestronglyMeasurable, lintegral_logTanh,
    ENNReal.toReal_ofReal (by positivity)]

lemma intervalIntegrable_logTanh {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IntervalIntegrable logTanh volume c d :=
  ⟨integrableOn_logTanh.mono_set fun _ hx => lt_of_le_of_lt hc hx.1,
    integrableOn_logTanh.mono_set fun _ hx => lt_of_le_of_lt hd hx.1⟩

/-- On a bounded interval the integral of `g` is smaller than `π²/4`. -/
lemma integral_logTanh_lt {L : ℝ} (hL : 0 ≤ L) :
    ∫ u in (0 : ℝ)..L, logTanh u < Real.pi ^ 2 / 4 := by
  have h1 := intervalIntegral.integral_interval_add_Ioi integrableOn_logTanh
    (integrableOn_logTanh.mono_set (Ioi_subset_Ioi hL))
  rw [integral_logTanh] at h1
  have h2 : 0 < ∫ u in Ioi L, logTanh u := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => (logTanh_pos (hL.trans_lt hu)).le)
      (integrableOn_logTanh.mono_set (Ioi_subset_Ioi hL))]
    have h3 : Ioi L ⊆ Function.support logTanh := fun u hu => (logTanh_pos (hL.trans_lt hu)).ne'
    change 0 < volume (Function.support logTanh ∩ Ioi L)
    rw [inter_eq_right.2 h3]
    simp
  linarith

lemma logTanh_abs_left {a t : ℝ} (hat : a ≤ t) :
    IntervalIntegrable (fun s => logTanh |t - s|) volume a t ∧
      ∫ s in a..t, logTanh |t - s| = ∫ u in (0 : ℝ)..(t - a), logTanh u := by
  have h1 : EqOn (fun s => logTanh |t - s|) (fun s => logTanh (t - s)) (uIcc a t) := by
    intro s hs
    rw [uIcc_of_le hat] at hs
    simp only [abs_of_nonneg (sub_nonneg.2 hs.2)]
  constructor
  · have h2 := (intervalIntegrable_logTanh (sub_nonneg.2 hat) le_rfl).comp_sub_left t
    simp only [sub_sub_cancel, sub_zero] at h2
    exact h2.congr_uIoo fun s hs => (h1 (Ioo_subset_Icc_self hs)).symm
  · rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_comp_sub_left, sub_self]

lemma logTanh_abs_right {b t : ℝ} (htb : t ≤ b) :
    IntervalIntegrable (fun s => logTanh |t - s|) volume t b ∧
      ∫ s in t..b, logTanh |t - s| = ∫ u in (0 : ℝ)..(b - t), logTanh u := by
  have h1 : EqOn (fun s => logTanh |t - s|) (fun s => logTanh (s - t)) (uIcc t b) := by
    intro s hs
    rw [uIcc_of_le htb] at hs
    simp only [abs_of_nonpos (sub_nonpos.2 hs.1), neg_sub]
  constructor
  · have h2 := (intervalIntegrable_logTanh le_rfl (sub_nonneg.2 htb)).comp_sub_right t
    simp only [zero_add, sub_add_cancel] at h2
    exact h2.congr_uIoo fun s hs => (h1 (Ioo_subset_Icc_self hs)).symm
  · rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_comp_sub_right, sub_self]

lemma intervalIntegrable_logTanh_abs {a b t : ℝ} (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s => logTanh |t - s|) volume a b :=
  (logTanh_abs_left ht.1).1.trans (logTanh_abs_right ht.2).1

/-- `g` is decreasing on `(0, ∞)`. -/
lemma logTanh_le_logTanh {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : logTanh v ≤ logTanh u := by
  have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
  have h3 := Real.exp_pos (-v)
  have h4 := Real.log_le_log (by linarith) (by linarith : 1 + Real.exp (-v) ≤ 1 + Real.exp (-u))
  have h5 := Real.log_le_log (by linarith) (by linarith : 1 - Real.exp (-u) ≤ 1 - Real.exp (-v))
  unfold logTanh
  linarith

/-- As `g` is decreasing, two integrals from `0` with a given sum of the lengths are largest
together if the lengths are equal. -/
lemma integral_logTanh_add_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    (∫ u in (0 : ℝ)..x, logTanh u) + ∫ u in (0 : ℝ)..y, logTanh u ≤
      2 * ∫ u in (0 : ℝ)..((x + y) / 2), logTanh u := by
  set m := (x + y) / 2 with hm
  have hym : y ≤ m := by linarith
  have hmx : m ≤ x := by linarith
  rcases (hy.trans hym).eq_or_lt with h0 | h0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [← h0, hx0, hy0]
  have i1 := intervalIntegrable_logTanh hy h0.le
  have i2 := intervalIntegrable_logTanh h0.le (h0.le.trans hmx)
  have h1 : ∫ u in m..x, logTanh u ≤ (x - m) * logTanh m := by
    have h2 := intervalIntegral.integral_mono_on_of_le_Ioo hmx i2
      (intervalIntegrable_const (c := logTanh m)) fun u hu => logTanh_le_logTanh h0 hu.1.le
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h2
  have h3 : (m - y) * logTanh m ≤ ∫ u in y..m, logTanh u := by
    have h2 := intervalIntegral.integral_mono_on_of_le_Ioo hym
      (intervalIntegrable_const (c := logTanh m)) i1 fun u hu =>
        logTanh_le_logTanh (hy.trans_lt hu.1) hu.2.le
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h2
  have h4 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_logTanh le_rfl h0.le) i2
  have h5 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_logTanh le_rfl hy) i1
  have h6 : x - m = m - y := by linarith
  rw [h6] at h1
  linarith

/-- `∫_a^b g(|t - s|) ds ≤ 2 ∫_0^{(b-a)/2} g` for `t` in `[a, b]`, with equality in the middle. -/
lemma integral_logTanh_abs_le {a b t : ℝ} (ht : t ∈ Icc a b) :
    ∫ s in a..b, logTanh |t - s| ≤ 2 * ∫ u in (0 : ℝ)..((b - a) / 2), logTanh u := by
  obtain ⟨h1, h2⟩ := logTanh_abs_left ht.1
  obtain ⟨h3, h4⟩ := logTanh_abs_right ht.2
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h3, h2, h4]
  have h5 := sub_nonneg.2 ht.1
  have h6 := sub_nonneg.2 ht.2
  rcases le_total (b - t) (t - a) with h | h
  · have h7 := integral_logTanh_add_le h6 h
    rwa [show (t - a + (b - t)) / 2 = (b - a) / 2 by ring] at h7
  · have h7 := integral_logTanh_add_le h5 h
    rw [show (b - t + (t - a)) / 2 = (b - a) / 2 by ring] at h7
    linarith

end ShadowTokens
