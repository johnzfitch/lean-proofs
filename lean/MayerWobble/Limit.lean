/-
Remark 3.1 and the limit in Remark 8.1 of "The Wobble Bound for Mayer Partitions".

Remark 3.1: the three centroids of Mayer's groups lie strictly inside the unit circle.
Remark 8.1: the gap `κ(M) - √2` is positive when `ρ < 1`, and it tends to `0` when the centroids
approach an equilateral triangle on the circle. The paper says "by continuity"; the proof here
gives more, that `ρ → 1` alone is enough. If `l₀ ≥ l₁ ≥ l₂` are the squares of the singular values,
then `(l₀ - 3)(9 l₀ - 9 - l₀²) + l₀ ((6 - l₀)² - (l₁ + l₂)²) + l₀ (l₁ - l₂)² = 27 (1 - ρ²)` with
three terms that are not negative, so `ρ → 1` forces `l₀ → 3` and `l₁ - l₂ → 0`.
-/
import MayerWobble.Spectral
import MayerWobble.Data

namespace MayerWobble

open Finset Filter Topology

/-! ### Remark 3.1 -/

/-- The points of the circle that belong to observations of the table are distinct when their
directions differ. -/
lemma circlePt_ne {i j : Fin 27} (h : S i * C j ≠ C i * S j) : circlePt i ≠ circlePt j := by
  intro e
  have h0 := congrArg (fun x : Plane => x 0) e
  have h1 := congrArg (fun x : Plane => x 1) e
  change circlePt i 0 = circlePt j 0 at h0
  change circlePt i 1 = circlePt j 1 at h1
  rw [circlePt_zero, circlePt_zero, div_eq_div_iff (len_pos i).ne' (len_pos j).ne'] at h0
  rw [circlePt_one, circlePt_one, div_eq_div_iff (len_pos i).ne' (len_pos j).ne'] at h1
  apply h
  have : (S i : ℝ) * C j = C i * S j := by
    have hl : len i * len j ≠ 0 := mul_ne_zero (len_pos i).ne' (len_pos j).ne'
    apply mul_right_cancel₀ hl
    linear_combination (C j * len i : ℝ) * h0 - (S j * len i : ℝ) * h1
  exact_mod_cast this

/-- **Remark 3.1.** The nine angles in each of Mayer's groups are not all equal, so the three
centroids lie in the open unit disk. -/
theorem norm_centroid_mayer_lt_one (k : Fin 3) : ‖centroid 9 circlePt mayerPartition k‖ < 1 := by
  refine lt_of_le_of_ne
    (norm_centroid_le_one (by norm_num) (fun i => norm_pt _) mayerPartition_equal k) fun h => ?_
  have h' := (norm_centroid_eq_one_iff (by norm_num) (fun i => norm_pt _)
    mayerPartition_equal k).mp h
  fin_cases k
  · exact circlePt_ne (i := 0) (j := 1) (by decide +kernel)
      (h' 0 (mem_group.mpr (by decide +kernel)) 1 (mem_group.mpr (by decide +kernel)))
  · exact circlePt_ne (i := 9) (j := 10) (by decide +kernel)
      (h' 9 (mem_group.mpr (by decide +kernel)) 10 (mem_group.mpr (by decide +kernel)))
  · exact circlePt_ne (i := 18) (j := 19) (by decide +kernel)
      (h' 18 (mem_group.mpr (by decide +kernel)) 19 (mem_group.mpr (by decide +kernel)))

/-! ### Remark 8.1, the gap `κ - √2` -/

/-- **Remark 8.1**, "positive for any data with `ρ < 1`": the condition number exceeds `√2` exactly
when the wobble ratio is below `1`. -/
theorem sqrt_two_lt_condNumber_iff {m : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {v : ι → Plane}
    (hv : ∀ i, ‖v i‖ = 1) {π : ι → Fin 3} (hπ : IsEqualPartition m π) (hd : (mayer m v π).det ≠ 0) :
    √2 < condNumber (mayer m v π) ↔ wobbleRatio m v π < 1 := by
  have hp := norm_centroid_le_one hm hv hπ
  have h1 := condNumber_eq_sqrt_two_iff hp hd
  have h2 := wobbleRatio_eq_one_iff hm hv hπ
  have h3 : √2 ≤ condNumber (mayer m v π) := sqrt_two_le_condNumber hp hd
  have h4 := (wobbleRatio_mem hm hv hπ).2
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, and_iff_right h3, and_iff_right h4, ne_comm, ne_eq, ne_eq,
    h2, ← h1]
  rfl

/-- The estimates behind the limit. Here `l₀ ≥ l₁ ≥ l₂` are the squares of the singular values and
`ε = 27 - 4 l₀ l₁ l₂`. -/
lemma gap_estimates {l0 l1 l2 : ℝ} (h0 : 3 ≤ l0) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2)
    (hs : l0 + l1 + l2 ≤ 6) :
    9 * (l0 - 3) ≤ 27 - 4 * (l0 * l1 * l2) ∧ 3 * (l1 - l2) ^ 2 ≤ 27 - 4 * (l0 * l1 * l2) := by
  have a1 : 9 * (l0 - 3) ≤ (l0 - 3) * (9 * l0 - 9 - l0 ^ 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have a2 : 0 ≤ l0 * ((6 - l0) ^ 2 - (l1 + l2) ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  have a3 : 3 * (l1 - l2) ^ 2 ≤ l0 * (l1 - l2) ^ 2 :=
    mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
  have id : (l0 - 3) * (9 * l0 - 9 - l0 ^ 2) + l0 * ((6 - l0) ^ 2 - (l1 + l2) ^ 2) +
      l0 * (l1 - l2) ^ 2 = 27 - 4 * (l0 * l1 * l2) := by ring
  have b1 : 0 ≤ (l1 - l2) ^ 2 := sq_nonneg _
  constructor <;> linarith

lemma sv_sq_facts {p : Fin 3 → Plane} (hp : ∀ k, ‖p k‖ ≤ 1) :
    3 ≤ sv (rows p) 0 ^ 2 ∧ sv (rows p) 0 ^ 2 + sv (rows p) 1 ^ 2 + sv (rows p) 2 ^ 2 ≤ 6 := by
  obtain ⟨-, -, -, hsum, -, hcol⟩ := sv_facts (rows p)
  have h0 := (hcol 0).1
  rw [sum_col_zero] at h0
  have h3 := sum_cols p
  rw [Fin.sum_univ_three (fun k => ‖p k‖ ^ 2)] at h3
  have q := fun k => pow_le_one₀ (n := 2) (norm_nonneg (p k)) (hp k)
  rw [Fin.sum_univ_three, sum_col_zero] at hsum
  exact ⟨h0, by linarith [q 0, q 1, q 2]⟩

/-- **Remark 8.1**, the limit, in a stronger form: if the wobble ratio tends to `1`, along any
filter, the condition number tends to `√2`. -/
theorem tendsto_condNumber_of_ratio {α : Type*} {l : Filter α} {p : α → Fin 3 → Plane}
    (hp : ∀ᶠ a in l, ∀ k, ‖p a k‖ ≤ 1)
    (h : Tendsto (fun a => |(rows (p a)).det| / (3 * √3 / 2)) l (𝓝 1)) :
    Tendsto (fun a => condNumber (rows (p a))) l (𝓝 √2) := by
  set L : ℕ → α → ℝ := fun i a => sv (rows (p a)) i ^ 2 with hL
  have ht : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hprod : ∀ a, L 0 a * L 1 a * L 2 a = 27 / 4 * (|(rows (p a)).det| / (3 * √3 / 2)) ^ 2 := by
    intro a
    obtain ⟨-, -, -, -, h5, -⟩ := sv_facts (rows (p a))
    simp only [hL]
    rw [h5, div_pow, sq_abs,
      show (3 * √3 / 2) ^ 2 = (27 / 4 : ℝ) by linear_combination (9 / 4) * ht]
    ring
  have hP : Tendsto (fun a => L 0 a * L 1 a * L 2 a) l (𝓝 (27 / 4)) := by
    simp only [hprod]
    simpa using (h.pow 2).const_mul (27 / 4 : ℝ)
  have hε : Tendsto (fun a => 27 - 4 * (L 0 a * L 1 a * L 2 a)) l (𝓝 0) := by
    have := (hP.const_mul 4).const_sub 27
    norm_num at this
    exact this
  have est : ∀ᶠ a in l, 3 ≤ L 0 a ∧ 9 * (L 0 a - 3) ≤ 27 - 4 * (L 0 a * L 1 a * L 2 a) ∧
      3 * (L 1 a - L 2 a) ^ 2 ≤ 27 - 4 * (L 0 a * L 1 a * L 2 a) := by
    filter_upwards [hp] with a ha
    obtain ⟨b1, b2⟩ := sv_sq_facts ha
    exact ⟨b1, gap_estimates b1 (sq_nonneg _) (sq_nonneg _) b2⟩
  -- the largest square tends to `3`
  have t0 : Tendsto (L 0) l (𝓝 3) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (3 : ℝ))
      (h := fun a => 3 + (27 - 4 * (L 0 a * L 1 a * L 2 a)) / 9) tendsto_const_nhds ?_ ?_ ?_
    · simpa using (hε.div_const 9).const_add 3
    · filter_upwards [est] with a ha using ha.1
    · filter_upwards [est] with a ha
      linarith [ha.2.1]
  -- the difference of the other two tends to `0`
  have t1 : Tendsto (fun a => (L 1 a - L 2 a) ^ 2) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ))
      (h := fun a => (27 - 4 * (L 0 a * L 1 a * L 2 a)) / 3) tendsto_const_nhds ?_ ?_ ?_
    · simpa using hε.div_const 3
    · exact Eventually.of_forall fun a => sq_nonneg _
    · filter_upwards [est] with a ha
      linarith [ha.2.2]
  have t2 : Tendsto (fun a => L 1 a - L 2 a) l (𝓝 0) := by
    have := t1.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr this
  -- their product tends to `9/4`, hence the square of their sum to `9`
  have t3 : Tendsto (fun a => L 1 a * L 2 a) l (𝓝 (9 / 4)) := by
    have := hP.div t0 (by norm_num)
    norm_num at this
    refine this.congr' ?_
    filter_upwards [est] with a ha
    have : L 0 a ≠ 0 := by linarith [ha.1]
    simp only [Pi.div_apply]
    field_simp
  have t4 : Tendsto (fun a => L 1 a + L 2 a) l (𝓝 3) := by
    have := (t1.add (t3.const_mul 4)).sqrt
    have e : ∀ a, √((L 1 a - L 2 a) ^ 2 + 4 * (L 1 a * L 2 a)) = L 1 a + L 2 a := fun a => by
      rw [show (L 1 a - L 2 a) ^ 2 + 4 * (L 1 a * L 2 a) = (L 1 a + L 2 a) ^ 2 by ring]
      exact Real.sqrt_sq (add_nonneg (sq_nonneg _) (sq_nonneg _))
    simp only [e] at this
    rwa [show (0 : ℝ) + 4 * (9 / 4) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have t5 : Tendsto (L 2) l (𝓝 (3 / 2)) := by
    have := (t4.sub t2).div_const 2
    norm_num at this
    refine this.congr fun a => by ring
  have t6 : Tendsto (fun a => √(L 0 a / L 2 a)) l (𝓝 √(3 / (3 / 2))) :=
    (t0.div t5 (by norm_num)).sqrt
  rw [show (3 : ℝ) / (3 / 2) = 2 by norm_num] at t6
  refine t6.congr fun a => ?_
  obtain ⟨o1, o2, o3, -, -, -⟩ := sv_facts (rows (p a))
  simp only [hL]
  rw [← div_pow, Real.sqrt_sq (div_nonneg (o3.trans (o2.trans o1)) o3), condNumber]

/-- **Remark 8.1**, the limit: the condition number tends to `√2`, so the gap `κ - √2` tends to
`0`, when the centroids approach an equilateral triangle on the circle. -/
theorem tendsto_condNumber {α : Type*} {l : Filter α} {p : α → Fin 3 → Plane} {q : Fin 3 → Plane}
    (hp : ∀ᶠ a in l, ∀ k, ‖p a k‖ ≤ 1) (hq : EquilateralOnCircle (q 0) (q 1) (q 2))
    (h : Tendsto p l (𝓝 q)) :
    Tendsto (fun a => condNumber (rows (p a)) - √2) l (𝓝 0) := by
  have h1 : |(rows q).det| / (3 * √3 / 2) = 1 := by
    have h1 := (abs_signedArea_eq_iff hq.norm_a.le hq.norm_b.le hq.norm_c.le).mpr hq
    rw [det_eq_two_signedArea, abs_mul, abs_two, h1]
    field_simp
    norm_num
  have hc : Continuous fun p : Fin 3 → Plane => |(rows p).det| / (3 * √3 / 2) := by
    simp only [det_rows, cross]
    fun_prop
  have h2 := (hc.tendsto q).comp h
  rw [h1] at h2
  simpa using (tendsto_condNumber_of_ratio hp h2).sub_const √2

end MayerWobble
