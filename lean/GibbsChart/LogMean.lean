/-
"Softmax Beyond the Simplex", Section 7: the logarithmic mean and the elementary facts about it that
the paper uses: symmetry, positivity, homogeneity, the bounds by the minimum, the maximum and the
arithmetic mean (with the case of equality), and continuity.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace GibbsChart

/-- The logarithmic mean of two positive numbers. -/
noncomputable def Lm (u v : ℝ) : ℝ := if u = v then u else (u - v) / (Real.log u - Real.log v)

@[simp] lemma Lm_self (u : ℝ) : Lm u u = u := ite_eq_left rfl

lemma Lm_of_ne {u v : ℝ} (h : u ≠ v) : Lm u v = (u - v) / (Real.log u - Real.log v) :=
  ite_eq_right h

lemma Lm_comm (u v : ℝ) : Lm u v = Lm v u := by
  by_cases h : u = v
  · rw [h]
  · rw [Lm_of_ne h, Lm_of_ne (Ne.symm h), ← neg_sub v u, ← neg_sub (Real.log v), neg_div_neg_eq]

lemma Lm_mul {s u v : ℝ} (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) :
    Lm (s * u) (s * v) = s * Lm u v := by
  by_cases h : u = v
  · rw [h, Lm_self, Lm_self]
  · rw [Lm_of_ne h, Lm_of_ne (fun h' => h (mul_left_cancel₀ hs.ne' h')),
      Real.log_mul hs.ne' hu.ne', Real.log_mul hs.ne' hv.ne', add_sub_add_left_eq_sub, ← mul_sub,
      mul_div_assoc]

/-- `v < Lm(u, v) < (u + v) / 2` for `u > v > 0`. -/
lemma Lm_bounds {u v : ℝ} (hv : 0 < v) (h : v < u) : v < Lm u v ∧ Lm u v < (u + v) / 2 := by
  have hu : 0 < u := hv.trans h
  have hl : 0 < Real.log u - Real.log v := sub_pos.2 (Real.log_lt_log hv h)
  rw [Lm_of_ne h.ne', lt_div_iff₀ hl, div_lt_iff₀ hl]
  constructor
  · have h1 : Real.log (u / v) < u / v - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hu hv) (by rw [Ne, div_eq_one_iff_eq hv.ne']; exact h.ne')
    rw [Real.log_div hu.ne' hv.ne'] at h1
    calc v * (Real.log u - Real.log v) < v * (u / v - 1) := mul_lt_mul_of_pos_left h1 hv
      _ = u - v := by field_simp
  · have h1 := Real.lt_log_one_add_of_pos (x := u / v - 1) (by
      rw [sub_pos, one_lt_div hv]; exact h)
    rw [add_sub_cancel, Real.log_div hu.ne' hv.ne'] at h1
    have h2 : 2 * (u / v - 1) / (u / v - 1 + 2) = 2 * (u - v) / (u + v) := by
      field_simp; ring_nf
    rw [h2, div_lt_iff₀ (by linarith)] at h1
    linarith

lemma Lm_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < Lm u v := by
  rcases lt_trichotomy u v with h | rfl | h
  · rw [Lm_comm]; exact hu.trans (Lm_bounds hu h).1
  · rwa [Lm_self]
  · exact hv.trans (Lm_bounds hv h).1

lemma Lm_le_mean {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Lm u v ≤ (u + v) / 2 ∧ (Lm u v = (u + v) / 2 ↔ u = v) := by
  rcases lt_trichotomy u v with h | rfl | h
  · have h1 := (Lm_bounds hu h).2
    rw [Lm_comm, add_comm]; exact ⟨h1.le, ⟨fun h' => absurd h' h1.ne, fun h' => absurd h' h.ne⟩⟩
  · rw [Lm_self, add_self_div_two]; exact ⟨le_rfl, by simp⟩
  · have h1 := (Lm_bounds hv h).2
    exact ⟨h1.le, ⟨fun h' => absurd h' h1.ne, fun h' => absurd h' h.ne'⟩⟩

lemma min_le_Lm {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : min u v ≤ Lm u v := by
  rcases lt_trichotomy u v with h | rfl | h
  · rw [Lm_comm, min_eq_left h.le]; exact (Lm_bounds hu h).1.le
  · simp
  · rw [min_eq_right h.le]; exact (Lm_bounds hv h).1.le

lemma Lm_le_max {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : Lm u v ≤ max u v := by
  refine (Lm_le_mean hu hv).1.trans ?_
  have := le_max_left u v; have := le_max_right u v; linarith

/-- The logarithmic mean is continuous on the pairs of positive numbers, the diagonal included. -/
theorem continuousOn_Lm :
    ContinuousOn (fun q : ℝ × ℝ => Lm q.1 q.2) {q | 0 < q.1 ∧ 0 < q.2} := by
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hopen : ∀ᶠ q : ℝ × ℝ in nhds (u, v), 0 < q.1 ∧ 0 < q.2 :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hu, hv⟩
  by_cases h : u = v
  · subst h
    have h1 : Filter.Tendsto (fun q : ℝ × ℝ => min q.1 q.2) (nhds (u, u)) (nhds (min u u)) :=
      (continuous_fst.min continuous_snd).tendsto _
    have h2 : Filter.Tendsto (fun q : ℝ × ℝ => max q.1 q.2) (nhds (u, u)) (nhds (max u u)) :=
      (continuous_fst.max continuous_snd).tendsto _
    rw [min_self] at h1; rw [max_self] at h2
    change Filter.Tendsto _ _ (nhds (Lm u u))
    rw [Lm_self]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [hopen] with q hq using min_le_Lm hq.1 hq.2
    · filter_upwards [hopen] with q hq using Lm_le_max hq.1 hq.2
  · have h1 : ContinuousAt (fun q : ℝ × ℝ => (q.1 - q.2) / (Real.log q.1 - Real.log q.2)) (u, v) :=
      (continuousAt_fst.sub continuousAt_snd).div
        ((continuousAt_fst.log hu.ne').sub (continuousAt_snd.log hv.ne'))
        (sub_ne_zero.2 fun h' => h (Real.log_injOn_pos hu hv h'))
    refine h1.congr ?_
    have hne : ∀ᶠ q : ℝ × ℝ in nhds (u, v), q.1 ≠ q.2 :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h
    filter_upwards [hne] with q hq using (Lm_of_ne hq).symm

end GibbsChart
