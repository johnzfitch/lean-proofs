/-
Quantiles of a positive density on an interval, and sums over the quantiles. This is the first half
of the proof of "Shadow Tokens: Mathematical Proofs", Theorem 3.1(a) and (b).

Let `p` be continuous and positive on `[ε, Y]`, `G(y) = ∫_ε^y p / ∫_ε^Y p`, and let `y_j` be the
points with `G(y_j) = (j - 1/2)/N`. Then `N⁻¹ ∑ F(y_j)` tends to `∫ F p / ∫ p` for every continuous
`F`, and for `F ∈ C²` and `p ∈ C¹` the error is `O(N⁻²)`.

The paper substitutes `s = G(y)` and uses the midpoint rule on `[0, 1]`. Here the interval is cut at
the points with `G = j/N`, and the same estimate is made on each piece in the variable `y`, so that
no inverse function has to be differentiated: on the piece of `y_j` the linear term in
`G(y) - G(y_j)` integrates to `0`, and the rest is quadratic.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

namespace ShadowTokens

open MeasureTheory Set Filter Topology Finset

/-- The normalized mass `G(y) = μ([ε, y]) / μ([ε, Y])` for the measure `μ = p(y) dy`. -/
noncomputable def cdf (p : ℝ → ℝ) (ε Y y : ℝ) : ℝ := (∫ z in ε..y, p z) / ∫ z in ε..Y, p z

/-- `y_0, …, y_{N-1}` are the midpoint quantiles of the measure `p(y) dy` on `[ε, Y]`. The paper
counts from `1` and has the levels `(j - 1/2)/N`; here the index starts at `0` and the levels are
`(j + 1/2)/N`. -/
def IsQuantiles (p : ℝ → ℝ) (ε Y : ℝ) (N : ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ j < N, y j ∈ Set.Icc ε Y ∧ cdf p ε Y (y j) = (j + 1 / 2) / N

variable {p F : ℝ → ℝ} {ε Y : ℝ}

section Density

variable (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y)) (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y)

include hp in
lemma intervalIntegrable_sub {a b : ℝ} (ha : a ∈ Set.Icc ε Y) (hb : b ∈ Set.Icc ε Y) :
    IntervalIntegrable p volume a b :=
  (hp.mono (Set.ordConnected_Icc.uIcc_subset ha hb)).intervalIntegrable

include hY hp hp0 in
lemma mass_pos : 0 < ∫ z in ε..Y, p z :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_sub hp (left_mem_Icc.2 hY.le) (right_mem_Icc.2 hY.le))
    (fun x hx => hp0 x (Ioo_subset_Icc_self hx)) hY

include hY hp in
lemma cdf_sub {a b : ℝ} (ha : a ∈ Set.Icc ε Y) (hb : b ∈ Set.Icc ε Y) :
    cdf p ε Y b - cdf p ε Y a = (∫ z in a..b, p z) / ∫ z in ε..Y, p z := by
  have h0 : ε ∈ Set.Icc ε Y := left_mem_Icc.2 hY.le
  rw [cdf, cdf, ← sub_div, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_sub hp h0 hb) (intervalIntegrable_sub hp h0 ha)]

@[simp] lemma cdf_left : cdf p ε Y ε = 0 := by simp [cdf]

include hY hp hp0 in
lemma cdf_right : cdf p ε Y Y = 1 := div_self (mass_pos hY hp hp0).ne'

include hY hp hp0 in
lemma cdf_strictMonoOn : StrictMonoOn (cdf p ε Y) (Set.Icc ε Y) := fun a ha b hb hab => by
  rw [← sub_pos, cdf_sub hY hp ha hb]
  refine div_pos (intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_sub hp ha hb)
    (fun x hx => hp0 x ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩) hab) (mass_pos hY hp hp0)

include hY hp in
lemma cdf_continuousOn : ContinuousOn (cdf p ε Y) (Set.Icc ε Y) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (f := p)
    (intervalIntegrable_sub hp (left_mem_Icc.2 hY.le) (right_mem_Icc.2 hY.le)) left_mem_uIcc
  rw [uIcc_of_le hY.le] at h
  exact h.div_const _

include hY hp hp0 in
/-- Every level in `[0, 1]` has exactly one quantile. -/
lemma exists_cdf_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃! y, y ∈ Set.Icc ε Y ∧ cdf p ε Y y = s := by
  have h := intermediate_value_Icc hY.le (cdf_continuousOn hY hp)
  rw [cdf_left, cdf_right hY hp hp0] at h
  obtain ⟨y, hy, rfl⟩ := h hs
  exact ⟨y, ⟨hy, rfl⟩, fun z hz => (cdf_strictMonoOn hY hp hp0).injOn hz.1 hy hz.2⟩

/-- The midpoint quantiles exist. -/
theorem exists_isQuantiles (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) (N : ℕ) : ∃ y, IsQuantiles p ε Y N y := by
  have h : ∀ j : ℕ, ∃ y, j < N → y ∈ Set.Icc ε Y ∧ cdf p ε Y y = (j + 1 / 2) / N := fun j => by
    by_cases hj : j < N
    · have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le j).trans_lt hj
      have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
      obtain ⟨y, hy, -⟩ := exists_cdf_eq hY hp hp0 (s := (j + 1 / 2) / N)
        ⟨by positivity, by rw [div_le_one hN]; linarith⟩
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose y hy using h
  exact ⟨y, hy⟩

/-- The midpoint quantiles are unique, and they increase with the index. -/
theorem IsQuantiles.unique (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) {N : ℕ} {y y' : ℕ → ℝ} (h : IsQuantiles p ε Y N y)
    (h' : IsQuantiles p ε Y N y') : ∀ j < N, y j = y' j := fun j hj =>
  (cdf_strictMonoOn hY hp hp0).injOn (h j hj).1 (h' j hj).1 ((h j hj).2.trans (h' j hj).2.symm)

theorem IsQuantiles.lt (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) {N : ℕ} {y : ℕ → ℝ} (h : IsQuantiles p ε Y N y) {i j : ℕ}
    (hij : i < j) (hj : j < N) : y i < y j := by
  refine ((cdf_strictMonoOn hY hp hp0).lt_iff_lt (h i (hij.trans hj)).1 (h j hj).1).1 ?_
  rw [(h i (hij.trans hj)).2, (h j hj).2]
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have : (i : ℝ) < j := by exact_mod_cast hij
  gcongr

/-- The points that separate the quantiles: `G(c_j) = j/N`, and `c_j ≤ y_j ≤ c_{j+1}`. -/
lemma IsQuantiles.exists_cells (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) {N : ℕ} (hN : N ≠ 0) {y : ℕ → ℝ}
    (h : IsQuantiles p ε Y N y) : ∃ c : ℕ → ℝ, c 0 = ε ∧ c N = Y ∧
      (∀ j ≤ N, c j ∈ Set.Icc ε Y ∧ cdf p ε Y (c j) = j / N) ∧
      ∀ j < N, c j ≤ y j ∧ y j ≤ c (j + 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h1 : ∀ j : ℕ, ∃ c, j ≤ N → c ∈ Set.Icc ε Y ∧ cdf p ε Y c = j / N := fun j => by
    by_cases hj : j ≤ N
    · obtain ⟨y, hy, -⟩ := exists_cdf_eq hY hp hp0 (s := j / N)
        ⟨by positivity, by rw [div_le_one hN']; exact_mod_cast hj⟩
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose c hc using h1
  have hm := cdf_strictMonoOn hY hp hp0
  refine ⟨c, ?_, ?_, hc, fun j hj => ⟨?_, ?_⟩⟩
  · refine hm.injOn (hc 0 (Nat.zero_le _)).1 (left_mem_Icc.2 hY.le) ?_
    rw [(hc 0 (Nat.zero_le _)).2, cdf_left]; simp
  · refine hm.injOn (hc N le_rfl).1 (right_mem_Icc.2 hY.le) ?_
    rw [(hc N le_rfl).2, cdf_right hY hp hp0, div_self hN'.ne']
  · refine (hm.le_iff_le (hc j hj.le).1 (h j hj).1).1 ?_
    rw [(hc j hj.le).2, (h j hj).2]
    gcongr; linarith
  · refine (hm.le_iff_le (h j hj).1 (hc (j + 1) hj).1).1 ?_
    rw [(hc (j + 1) hj).2, (h j hj).2]
    push_cast
    gcongr; linarith

include hY hp hp0 in
/-- If `m ≤ p` on `[ε, Y]`, two points whose levels differ by `d` have distance at most `d P/m`. -/
lemma sub_le_of_cdf {m a b d : ℝ} (hm : 0 < m) (hm' : ∀ y ∈ Set.Icc ε Y, m ≤ p y)
    (ha : a ∈ Set.Icc ε Y) (hb : b ∈ Set.Icc ε Y) (hab : a ≤ b)
    (h : cdf p ε Y b - cdf p ε Y a = d) : b - a ≤ d * (∫ z in ε..Y, p z) / m := by
  have hP := mass_pos hY hp hp0
  rw [cdf_sub hY hp ha hb, div_eq_iff hP.ne'] at h
  rw [le_div_iff₀ hm, ← h]
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hab (f := fun _ => m)
    intervalIntegrable_const (intervalIntegrable_sub hp ha hb)
    fun x hx => hm' x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  simpa [mul_comm] using h1

include hY hp hp0 in
lemma cdf_sub_le {M a b : ℝ} (hM : ∀ y ∈ Set.Icc ε Y, p y ≤ M)
    (ha : a ∈ Set.Icc ε Y) (hb : b ∈ Set.Icc ε Y) (hab : a ≤ b) :
    cdf p ε Y b - cdf p ε Y a ≤ M * (b - a) / ∫ z in ε..Y, p z := by
  rw [cdf_sub hY hp ha hb]
  refine div_le_div_of_nonneg_right ?_ (mass_pos hY hp hp0).le
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hab (g := fun _ => M)
    (intervalIntegrable_sub hp ha hb) intervalIntegrable_const
    fun x hx => hM x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  simpa [mul_comm] using h1

include hY hp hp0 in
/-- The error of the mean over the quantiles, cell by cell. -/
lemma sum_sub_integral (hF : ContinuousOn F (Set.Icc ε Y)) {N : ℕ} (hN : N ≠ 0) {y : ℕ → ℝ}
    {c : ℕ → ℝ} (h0 : c 0 = ε) (h1 : c N = Y)
    (hc : ∀ j ≤ N, c j ∈ Set.Icc ε Y ∧ cdf p ε Y (c j) = j / N) :
    (N : ℝ)⁻¹ * ∑ j ∈ range N, F (y j) - (∫ z in ε..Y, F z * p z) / ∫ z in ε..Y, p z =
      (∑ j ∈ range N, ∫ z in c j..c (j + 1), (F (y j) - F z) * p z) / ∫ z in ε..Y, p z := by
  have hP := mass_pos hY hp hp0
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hi : ∀ j < N, IntervalIntegrable (fun z => F z * p z) volume (c j) (c (j + 1)) := fun j hj =>
    intervalIntegrable_sub (hF.mul hp) (hc j hj.le).1 (hc (j + 1) hj).1
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (a := c) hi
  rw [h0, h1] at h2
  rw [eq_div_iff hP.ne', sub_mul, div_mul_cancel₀ _ hP.ne', ← h2, mul_sum, sum_mul,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have h3 := intervalIntegrable_sub hp (hc j hj.le).1 (hc (j + 1) hj).1
  have h4 : ∫ z in c j..c (j + 1), p z = (N : ℝ)⁻¹ * ∫ z in ε..Y, p z := by
    have h5 := cdf_sub hY hp (hc j hj.le).1 (hc (j + 1) hj).1
    rw [(hc j hj.le).2, (hc (j + 1) hj).2, eq_div_iff hP.ne'] at h5
    rw [← h5]; push_cast; field_simp; ring
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (h3.const_mul _) (hi j hj), intervalIntegral.integral_const_mul,
    h4]
  ring

/-- The mean over the quantiles of `p` tends to `∫ F p / ∫ p`, for every continuous `F`. -/
theorem tendsto_mean_quantiles (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) (hF : ContinuousOn F (Set.Icc ε Y)) {y : ℕ → ℕ → ℝ}
    (h : ∀ N, IsQuantiles p ε Y N (y N)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ range N, F (y N j)) atTop
      (𝓝 ((∫ z in ε..Y, F z * p z) / ∫ z in ε..Y, p z)) := by
  have hP := mass_pos hY hp hp0
  have hne : (Set.Icc ε Y).Nonempty := ⟨ε, left_mem_Icc.2 hY.le⟩
  obtain ⟨z₀, hz₀, hm⟩ := isCompact_Icc.exists_isMinOn hne hp
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff_le] at hu
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hu⟩ := hu (η / 2) (half_pos hη)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((∫ z in ε..Y, p z) / p z₀ / δ)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hN0 : N ≠ 0 := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  obtain ⟨c, h0, h1, hc, hcy⟩ := (h N).exists_cells hY hp hp0 hN0
  rw [Real.dist_eq, sum_sub_integral hY hp hp0 hF hN0 h0 h1 hc, abs_div, abs_of_pos hP,
    div_lt_iff₀ hP]
  have key : ∀ j < N, |∫ z in c j..c (j + 1), (F (y N j) - F z) * p z| ≤
      ∫ z in c j..c (j + 1), η / 2 * p z := fun j hj => by
    have hcc := (hcy j hj).1.trans (hcy j hj).2
    have hI := (hc j hj.le).1
    have hI' := (hc (j + 1) hj).1
    have hlen : c (j + 1) - c j ≤ δ := by
      have h2 := sub_le_of_cdf hY hp hp0 (hp0 z₀ hz₀) (fun y hy => hm hy) hI hI' hcc rfl
      refine h2.trans ?_
      rw [(hc j hj.le).2, (hc (j + 1) hj).2]
      have h3 : (∫ z in ε..Y, p z) / p z₀ / δ < N := hN₀.trans_le (by exact_mod_cast by omega)
      rw [div_lt_iff₀ hδ] at h3
      have h4 : (((j + 1 : ℕ) : ℝ) / N - j / N) * (∫ z in ε..Y, p z) / p z₀ =
          (∫ z in ε..Y, p z) / p z₀ / N := by push_cast; field_simp; ring
      rw [h4, div_le_iff₀ hN']; linarith
    refine intervalIntegral.abs_integral_le_integral_abs hcc |>.trans ?_
    refine intervalIntegral.integral_mono_on hcc ?_
      ((intervalIntegrable_sub hp hI hI').const_mul _) fun z hz => ?_
    · exact (intervalIntegrable_sub ((continuousOn_const.sub hF).mul hp) hI hI').abs
    · have hz' : z ∈ Set.Icc ε Y := ⟨hI.1.trans hz.1, hz.2.trans hI'.2⟩
      rw [abs_mul, abs_of_pos (hp0 z hz')]
      refine mul_le_mul_of_nonneg_right ?_ (hp0 z hz').le
      refine hu _ (h N j hj).1 _ hz' ?_
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hcy j hj).1, (hcy j hj).2, hz.1, hz.2]
  have hs : ∑ j ∈ range N, ∫ z in c j..c (j + 1), η / 2 * p z = η / 2 * ∫ z in ε..Y, p z := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := c)
      (fun j hj => (intervalIntegrable_sub hp (hc j hj.le).1 (hc (j + 1) hj).1).const_mul _), h0,
      h1, intervalIntegral.integral_const_mul]
  calc _ ≤ ∑ j ∈ range N, |∫ z in c j..c (j + 1), (F (y N j) - F z) * p z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range N, ∫ z in c j..c (j + 1), η / 2 * p z :=
        sum_le_sum fun j hj => key j (Finset.mem_range.1 hj)
    _ = η / 2 * ∫ z in ε..Y, p z := hs
    _ < η * ∫ z in ε..Y, p z := mul_lt_mul_of_pos_right (half_lt_self hη) hP

/-- On one cell: if `F' = Q p / P` on `[ε, Y]` and `Q` is Lipschitz, then
`F(z) - F(w) - Q(w) (G(z) - G(w))` is quadratic in `z - w`. -/
lemma linear_error (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    {F' Q : ℝ → ℝ} (hF : ∀ z ∈ Set.Icc ε Y, HasDerivWithinAt F (F' z) (Set.Icc ε Y) z)
    (hQ : ∀ z ∈ Set.Icc ε Y, F' z = Q z * (p z / ∫ z in ε..Y, p z)) {Λ M : ℝ}
    (hΛ : ∀ z ∈ Set.Icc ε Y, ∀ w ∈ Set.Icc ε Y, |Q z - Q w| ≤ Λ * |z - w|)
    (hM : ∀ z ∈ Set.Icc ε Y, |p z / ∫ z in ε..Y, p z| ≤ M) (hF' : ContinuousOn F' (Set.Icc ε Y))
    {w z : ℝ} (hw : w ∈ Set.Icc ε Y) (hz : z ∈ Set.Icc ε Y) :
    |F z - F w - Q w * (cdf p ε Y z - cdf p ε Y w)| ≤ Λ * M * |z - w| ^ 2 := by
  have hsub : uIcc w z ⊆ Set.Icc ε Y := Set.ordConnected_Icc.uIcc_subset hw hz
  have h1 : ∫ x in w..z, F' x = F z - F w := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (fun x hx => (hF x (hsub hx)).continuousWithinAt.mono hsub) (fun x hx => ?_)
      (hF'.mono hsub).intervalIntegrable
    have hx' : x ∈ Set.Ioo ε Y := by
      have h2 := hw.1; have h3 := hw.2; have h4 := hz.1; have h5 := hz.2
      rcases le_total w z with h | h
      · rw [min_eq_left h, max_eq_right h] at hx
        exact ⟨h2.trans_lt hx.1, hx.2.trans_le h5⟩
      · rw [min_eq_right h, max_eq_left h] at hx
        exact ⟨h4.trans_lt hx.1, hx.2.trans_le h3⟩
    exact ((hF x (Ioo_subset_Icc_self hx')).hasDerivAt
      (Icc_mem_nhds hx'.1 hx'.2)).hasDerivWithinAt
  have hi : IntervalIntegrable (fun x => p x / ∫ z in ε..Y, p z) volume w z :=
    (intervalIntegrable_sub hp hw hz).div_const _
  have h2 : F z - F w - Q w * (cdf p ε Y z - cdf p ε Y w) =
      ∫ x in w..z, (Q x - Q w) * (p x / ∫ z in ε..Y, p z) := by
    rw [cdf_sub hY hp hw hz, ← intervalIntegral.integral_div, ← h1,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hF'.mono hsub).intervalIntegrable (hi.const_mul _)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    simp only [hQ x (hsub hx)]; ring
  rw [h2, sq, ← mul_assoc, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  have hx' := uIoc_subset_uIcc hx
  have h3 : |x - w| ≤ |z - w| := abs_sub_left_of_mem_uIcc hx'
  have h4 := hΛ x (hsub hx') w hw
  have h5 : 0 ≤ Λ * |x - w| := (abs_nonneg _).trans h4
  have h6 : 0 ≤ M := (abs_nonneg _).trans (hM w hw)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul h4 (hM x (hsub hx')) (abs_nonneg _) h5).trans ?_
  rcases eq_or_ne x w with rfl | hne
  · simp only [sub_self, abs_zero, mul_zero, zero_mul]
    have : 0 ≤ Λ * |z - x| := (abs_nonneg _).trans (hΛ z hz x hw)
    rw [mul_right_comm]
    exact mul_nonneg this h6
  · have hΛ0 : 0 ≤ Λ := nonneg_of_mul_nonneg_left h5 (abs_pos.2 (sub_ne_zero.2 hne))
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hΛ0 h6)]

/-- **The midpoint rule for quantiles.** For `F ∈ C²` and a positive density `p ∈ C¹` the mean of
`F` over the `N` midpoint quantiles differs from `∫ F p / ∫ p` by at most `C/N²`. -/
theorem quantile_error (hY : ε < Y) (hp : ContDiffOn ℝ 1 p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) (hF : ContDiffOn ℝ 2 F (Set.Icc ε Y)) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ), N ≠ 0 → IsQuantiles p ε Y N y →
      |(N : ℝ)⁻¹ * ∑ j ∈ range N, F (y j) - (∫ z in ε..Y, F z * p z) / ∫ z in ε..Y, p z| ≤
        C / N ^ 2 := by
  have hpc := hp.continuousOn
  have hP := mass_pos hY hpc hp0
  set P := ∫ z in ε..Y, p z with hPdef
  have hu : UniqueDiffOn ℝ (Set.Icc ε Y) := uniqueDiffOn_Icc hY
  have hne : (Set.Icc ε Y).Nonempty := ⟨ε, left_mem_Icc.2 hY.le⟩
  obtain ⟨z₀, hz₀, hm⟩ := isCompact_Icc.exists_isMinOn hne hpc
  set F' := derivWithin F (Set.Icc ε Y) with hF'def
  have hF' : ContDiffOn ℝ 1 F' (Set.Icc ε Y) := hF.derivWithin hu (by norm_num)
  set Q : ℝ → ℝ := fun z => F' z * (P / p z) with hQdef
  have hQ : ContDiffOn ℝ 1 Q (Set.Icc ε Y) :=
    hF'.mul (contDiffOn_const.div hp fun z hz => (hp0 z hz).ne')
  obtain ⟨Λ, hΛ⟩ := hQ.exists_lipschitzOnWith one_ne_zero (convex_Icc ε Y) isCompact_Icc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hpc.div_const P)
  have hQe : ∀ z ∈ Set.Icc ε Y, F' z = Q z * (p z / P) := fun z hz => by
    have := hp0 z hz
    simp only [hQdef]; field_simp
  have hlin : ∀ w ∈ Set.Icc ε Y, ∀ z ∈ Set.Icc ε Y,
      |F z - F w - Q w * (cdf p ε Y z - cdf p ε Y w)| ≤ Λ * M * |z - w| ^ 2 := fun w hw z hz =>
    linear_error hY hpc (fun z hz => (hF.differentiableOn (by norm_num) z hz).hasDerivWithinAt) hQe
      (fun z hz w hw => by simpa [Real.dist_eq] using hΛ.dist_le_mul z hz w hw)
      (fun z hz => hM z hz) hF'.continuousOn hw hz
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ε (left_mem_Icc.2 hY.le))
  refine ⟨Λ * M * (P / p z₀) ^ 2, fun N y hN h => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  obtain ⟨c, h0, h1, hc, hcy⟩ := h.exists_cells hY hpc hp0 hN
  rw [sum_sub_integral hY hpc hp0 hF.continuousOn hN h0 h1 hc, ← hPdef, abs_div, abs_of_pos hP,
    div_le_iff₀ hP]
  set K := Λ * M * (P / p z₀) ^ 2 / N ^ 2 with hK
  have key : ∀ j < N, |∫ z in c j..c (j + 1), (F (y j) - F z) * p z| ≤
      ∫ z in c j..c (j + 1), K * p z := fun j hj => by
    have hcc := (hcy j hj).1.trans (hcy j hj).2
    have hI := (hc j hj.le).1
    have hI' := (hc (j + 1) hj).1
    have hyI := (h j hj).1
    have hsub : Set.Icc (c j) (c (j + 1)) ⊆ Set.Icc ε Y := Set.Icc_subset_Icc hI.1 hI'.2
    have hlen : c (j + 1) - c j ≤ P / p z₀ / N := by
      have h2 := sub_le_of_cdf hY hpc hp0 (hp0 z₀ hz₀) (fun y hy => hm hy) hI hI' hcc rfl
      refine h2.trans (le_of_eq ?_)
      rw [(hc j hj.le).2, (hc (j + 1) hj).2, ← hPdef]
      push_cast; field_simp; ring
    -- the linear term integrates to zero
    have hlin0 : ∫ z in c j..c (j + 1), (cdf p ε Y z - cdf p ε Y (y j)) * p z = 0 := by
      have hd : ∀ z ∈ Set.Icc ε Y, HasDerivWithinAt (cdf p ε Y) (p z / P) (Set.Icc ε Y) z :=
        fun z hz => by
          have := Fact.mk hz
          exact (intervalIntegral.integral_hasDerivWithinAt_right
            (intervalIntegrable_sub hpc (left_mem_Icc.2 hY.le) hz)
            (hpc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc z)
            (hpc z hz)).div_const P
      have h3 : ∫ z in c j..c (j + 1), (cdf p ε Y z - cdf p ε Y (y j)) * (p z / P) = 0 := by
        have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcc
          (f := fun z => (cdf p ε Y z - cdf p ε Y (y j)) ^ 2 / 2)
          (f' := fun z => (cdf p ε Y z - cdf p ε Y (y j)) * (p z / P))
          ((((cdf_continuousOn hY hpc).mono hsub).sub continuousOn_const).pow 2 |>.div_const 2)
          (fun x hx => by
            have hx1 : x ∈ Set.Ioo ε Y := ⟨hI.1.trans_lt hx.1, hx.2.trans_le hI'.2⟩
            have h5 := (hd x (Ioo_subset_Icc_self hx1)).hasDerivAt (Icc_mem_nhds hx1.1 hx1.2)
            have h6 := ((h5.sub_const (cdf p ε Y (y j))).pow 2).div_const 2
            convert h6 using 1
            simp; ring)
          (intervalIntegrable_sub (((cdf_continuousOn hY hpc).sub continuousOn_const).mul
            (hpc.div_const P)) hI hI')
        rw [h4, (hc j hj.le).2, (hc (j + 1) hj).2, (h j hj).2]
        push_cast; field_simp; ring
      have h4 : ∀ z, (cdf p ε Y z - cdf p ε Y (y j)) * p z =
          P * ((cdf p ε Y z - cdf p ε Y (y j)) * (p z / P)) := fun z => by field_simp
      simp_rw [h4]
      rw [intervalIntegral.integral_const_mul, h3, mul_zero]
    have hsplit : ∫ z in c j..c (j + 1), (F (y j) - F z) * p z =
        -∫ z in c j..c (j + 1),
          (F z - F (y j) - Q (y j) * (cdf p ε Y z - cdf p ε Y (y j))) * p z := by
      have h5 : ∀ z, (F z - F (y j) - Q (y j) * (cdf p ε Y z - cdf p ε Y (y j))) * p z =
          -((F (y j) - F z) * p z) - Q (y j) * ((cdf p ε Y z - cdf p ε Y (y j)) * p z) :=
        fun z => by ring
      simp_rw [h5]
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, hlin0,
        intervalIntegral.integral_neg]
      · ring
      · exact (intervalIntegrable_sub ((continuousOn_const.sub hF.continuousOn).mul hpc) hI hI').neg
      · exact (intervalIntegrable_sub (((cdf_continuousOn hY hpc).sub continuousOn_const).mul hpc)
          hI hI').const_mul _
    rw [hsplit, abs_neg]
    refine intervalIntegral.abs_integral_le_integral_abs hcc |>.trans ?_
    refine intervalIntegral.integral_mono_on hcc ?_
      ((intervalIntegrable_sub hpc hI hI').const_mul _) fun z hz => ?_
    · exact (intervalIntegrable_sub (((hF.continuousOn.sub continuousOn_const).sub
        (continuousOn_const.mul ((cdf_continuousOn hY hpc).sub continuousOn_const))).mul hpc)
          hI hI').abs
    · have hz' := hsub hz
      rw [abs_mul, abs_of_pos (hp0 z hz')]
      refine mul_le_mul_of_nonneg_right ((hlin _ hyI _ hz').trans ?_) (hp0 z hz').le
      have h7 : |z - y j| ≤ P / p z₀ / N := by
        rw [abs_le]
        constructor <;> linarith [(hcy j hj).1, (hcy j hj).2, hz.1, hz.2]
      have h8 : |z - y j| ^ 2 ≤ (P / p z₀ / N) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h7 2
      rw [hK, mul_div_assoc, ← div_pow]
      exact mul_le_mul_of_nonneg_left h8 (mul_nonneg Λ.2 hM0)
  have hs : ∑ j ∈ range N, ∫ z in c j..c (j + 1), K * p z = K * P := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := c)
      (fun j hj => (intervalIntegrable_sub hpc (hc j hj.le).1 (hc (j + 1) hj).1).const_mul _), h0,
      h1, intervalIntegral.integral_const_mul]
  calc _ ≤ ∑ j ∈ range N, |∫ z in c j..c (j + 1), (F (y j) - F z) * p z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range N, ∫ z in c j..c (j + 1), K * p z :=
        sum_le_sum fun j hj => key j (Finset.mem_range.1 hj)
    _ = K * P := hs

/-- If two consecutive quantiles have distance at most `δ`, then `1/N ≤ (M/P) δ`. -/
lemma IsQuantiles.inv_le (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) {M : ℝ} (hM : ∀ y ∈ Set.Icc ε Y, p y ≤ M) {N : ℕ}
    {y : ℕ → ℝ} (h : IsQuantiles p ε Y N y) {j : ℕ} (hj : j + 1 < N) {δ : ℝ}
    (hδ : y (j + 1) - y j ≤ δ) : (N : ℝ)⁻¹ ≤ M / (∫ z in ε..Y, p z) * δ := by
  have hP := mass_pos hY hp hp0
  have h0 := h j (by omega)
  have h1 := h (j + 1) hj
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2 := cdf_sub_le hY hp hp0 hM h0.1 h1.1 (h.lt hY hp hp0 (Nat.lt_succ_self j) hj).le
  rw [h0.2, h1.2] at h2
  have h3 : (((j + 1 : ℕ) : ℝ) + 1 / 2) / N - ((j : ℝ) + 1 / 2) / N = (N : ℝ)⁻¹ := by
    push_cast; field_simp; ring
  rw [h3] at h2
  refine h2.trans ?_
  rw [mul_div_right_comm]
  have hM0 : 0 ≤ M := (hp0 ε (left_mem_Icc.2 hY.le)).le.trans (hM ε (left_mem_Icc.2 hY.le))
  exact mul_le_mul_of_nonneg_left hδ (by positivity)

end Density

end ShadowTokens
