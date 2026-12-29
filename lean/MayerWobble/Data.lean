/-
Mayer's 27 equations: Proposition 6.1 and Corollary 6.3 of "The Wobble Bound for Mayer Partitions".

The data are the tabulated sines and cosines (four decimals) of Table 1 of Marek and Tuček,
Results in Physics 44 (2023) 106207, times `10⁴`, in the order of Mayer's groups I, II, III.

Corollary 6.3 is proved twice: for the tabulated values themselves, exactly, and for the points of
the circle with the same angles, which is the form the paper starts from. All finite checks are
integer computations done by the kernel (`decide +kernel`); `native_decide` is not used.
-/
import MayerWobble.Arcs

namespace MayerWobble

open Finset

/-! ### The data -/

/-- The tabulated sines, times `10⁴`. -/
def S : Fin 27 → ℤ := ![8836, 9996, 9899, 9308, 9097, 10000, 9689, 8878, 9284,
  -1570, -3363, -8560, -9952, -8409, -9429, -9768, -6262, -4091,
  2221, 6, 602, 7549, 5755, 3608, 1302, -1068, 8002]

/-- The tabulated cosines, times `10⁴`. -/
def C : Fin 27 → ℤ := ![4682, 282, -1421, 3654, 4152, -55, -2476, -4602, 3716,
  -9876, -9418, -5170, 982, -5412, -3330, -2141, 7797, 9125,
  -9750, -10000, -9982, -6558, -8178, -9326, -9915, -9943, -5997]

/-- Mayer's own grouping: observations 1 to 9, 10 to 18, 19 to 27 of the table. -/
def mayerPartition : Fin 27 → Fin 3 := fun i => if i.val < 9 then 0 else if i.val < 18 then 1 else 2

lemma mayerPartition_equal : IsEqualPartition 9 mayerPartition := by
  intro k; fin_cases k <;> decide +kernel

/-- The typed-in table has the group sums that the paper prints in Section 6:
`(8.4987, 0.7932)`, `(-6.1404, -1.7443)` and `(2.7977, -7.9649)`. -/
theorem group_sums :
    (fun k => ∑ i, if mayerPartition i = k then S i else 0) = ![84987, -61404, 27977] ∧
    (fun k => ∑ i, if mayerPartition i = k then C i else 0) = ![7932, -17443, -79649] := by
  decide +kernel

/-- The tabulated point `(s_i, c_i)`. -/
noncomputable def tablePt (i : Fin 27) : Plane := !₂[(S i : ℝ) / 10000, (C i : ℝ) / 10000]

/-- The angle of an observation, taken from its tabulated sine and cosine. -/
noncomputable def angle (i : Fin 27) : ℝ := Complex.arg ⟨C i, S i⟩

/-- The point of the unit circle at that angle. -/
noncomputable def circlePt (i : Fin 27) : Plane := pt (angle i)

/-- `10⁴` times the norm of the tabulated point. -/
noncomputable def len (i : Fin 27) : ℝ := √((C i : ℝ) ^ 2 + (S i : ℝ) ^ 2)

lemma norm_sq_bounds : ∀ i, 9999 ^ 2 + 9999 ≤ C i ^ 2 + S i ^ 2 ∧
    C i ^ 2 + S i ^ 2 ≤ 10000 ^ 2 + 10000 := by decide +kernel

lemma len_bounds (i : Fin 27) : 9999.5 ≤ len i ∧ len i ≤ 10000.5 := by
  have h2 := (norm_sq_bounds i).2
  have h2' : (C i : ℝ) ^ 2 + (S i : ℝ) ^ 2 ≤ (10000 ^ 2 + 10000 : ℝ) := by exact_mod_cast h2
  constructor
  · -- `9999.5² = 9999² + 9999 + 1/4`, and the sum of squares is an integer
    have h3 : (9999 ^ 2 + 9999 + 1 : ℤ) ≤ C i ^ 2 + S i ^ 2 := by
      have : ∀ i, (9999 ^ 2 + 9999 + 1 : ℤ) ≤ C i ^ 2 + S i ^ 2 := by decide +kernel
      exact this i
    have h3' : (9999 ^ 2 + 9999 + 1 : ℝ) ≤ (C i : ℝ) ^ 2 + (S i : ℝ) ^ 2 := by exact_mod_cast h3
    exact Real.le_sqrt_of_sq_le (by norm_num at h3' ⊢; linarith)
  · rw [len, Real.sqrt_le_left (by norm_num)]
    norm_num at h2' ⊢; linarith

lemma len_pos (i : Fin 27) : 0 < len i := by linarith [(len_bounds i).1]

lemma len_sq (i : Fin 27) : len i ^ 2 = (C i : ℝ) ^ 2 + (S i : ℝ) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma circlePt_zero (i : Fin 27) : circlePt i 0 = S i / len i := by
  rw [circlePt, pt_zero, angle, Complex.sin_arg, Complex.norm_eq_sqrt_sq_add_sq]; rfl

lemma circlePt_one (i : Fin 27) : circlePt i 1 = C i / len i := by
  have hz : (⟨C i, S i⟩ : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    have := len_sq i
    rw [h1, h2] at this
    have := len_pos i
    nlinarith
  rw [circlePt, pt_one, angle, Complex.cos_arg hz, Complex.norm_eq_sqrt_sq_add_sq]; rfl

/-! ### The determinant as an integer -/

/-- A group sum of integers. -/
def sumZ (f : Fin 27 → ℤ) (π : Fin 27 → Fin 3) (k : Fin 3) : ℤ := ∑ i, if π i = k then f i else 0

/-- `10⁸ D(π)` for the tabulated values. -/
def DZ (π : Fin 27 → Fin 3) : ℤ :=
  (sumZ S π 0 * sumZ C π 1 - sumZ C π 0 * sumZ S π 1) +
    (sumZ S π 1 * sumZ C π 2 - sumZ C π 1 * sumZ S π 2) +
    (sumZ S π 2 * sumZ C π 0 - sumZ C π 2 * sumZ S π 0)

lemma gsum_apply {ι : Type*} [Fintype ι] (v : ι → Plane) (π : ι → Fin 3) (k : Fin 3) (c : Fin 2) :
    gsum v π k c = ∑ i, if π i = k then v i c else 0 := by
  rw [gsum_eq, WithLp.ofLp_sum, Finset.sum_apply]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

lemma gsum_table (π : Fin 27 → Fin 3) (k : Fin 3) :
    gsum tablePt π k 0 = (sumZ S π k : ℝ) / 10000 ∧
      gsum tablePt π k 1 = (sumZ C π k : ℝ) / 10000 := by
  constructor <;> rw [gsum_apply, sumZ, Int.cast_sum, sum_div] <;>
    exact sum_congr rfl fun i _ => by split_ifs <;> simp [tablePt]

lemma D_table (π : Fin 27 → Fin 3) : D tablePt π = (DZ π : ℝ) / 10 ^ 8 := by
  simp only [D, cross, (gsum_table π _).1, (gsum_table π _).2, DZ]
  push_cast
  ring

lemma DZ_mayer : DZ mayerPartition = 11374441421 := by decide +kernel

/-- Mayer's determinant from the tabulated values, exactly: `1.40425…`. -/
theorem det_table_mayer : (mayer 9 tablePt mayerPartition).det = 11374441421 / 8100000000 := by
  rw [det_mayer, D_table, DZ_mayer]; norm_num

/-! ### The cyclic order and the arcs -/

/-- The observations in the cyclic order of their angles. -/
def order : Equiv.Perm (Fin 27) where
  toFun := ![25, 9, 10, 13, 11, 14, 15, 12, 16, 17, 0, 4, 8, 3, 1, 5, 2, 6, 7, 26, 21, 22, 23, 18,
    24, 20, 19]
  invFun := ![10, 14, 16, 13, 11, 15, 17, 18, 12, 1, 2, 4, 7, 3, 5, 6, 8, 9, 23, 26, 25, 20, 21, 22,
    24, 0, 19]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The sum of the sines over the arc of nine observations starting at position `a`. -/
def arcS : Fin 27 → ℤ := ![-58381, -61404, -50998, -38538, -20845, -2977, 16448, 36216, 56067,
  72018, 84987, 84153, 82605, 79076, 73376, 65601, 56903, 47606, 37923, 27977, 18405, 7493, -6671,
  -18839, -30489, -41559, -52113]

/-- The sum of the cosines over the arc of nine observations starting at position `a`. -/
def arcC : Fin 27 → ℤ := ![-36511, -17443, -2885, 10685, 19813, 28637, 32249, 34335, 31932, 21659,
  7932, -2747, -13457, -25351, -38331, -48363, -58223, -66784, -74308, -79649, -83528, -86388,
  -83622, -79466, -73046, -65272, -54308]

lemma arcS_eq : ∀ a : Fin 27,
    (∑ j : Fin 27, if (j.val + 27 - a.val) % 27 < 9 then S (order j) else 0) = arcS a := by
  decide +kernel

lemma arcC_eq : ∀ a : Fin 27,
    (∑ j : Fin 27, if (j.val + 27 - a.val) % 27 < 9 then C (order j) else 0) = arcC a := by
  decide +kernel

/-- `10⁸ D` for the partition into the arcs starting at `a` and `b` and the rest. -/
def arcD (a b : Fin 27) : ℤ :=
  (arcS a * arcC b - arcC a * arcS b) +
    (arcS b * (-89160 - arcC a - arcC b) - arcC b * (51560 - arcS a - arcS b)) +
    ((51560 - arcS a - arcS b) * arcC a - (-89160 - arcC a - arcC b) * arcS a)

/-- The 117 candidates: outside Mayer's partition the best value is `11082219068`. -/
lemma arcD_bound : ∀ a b : Fin 27, 9 ≤ (b.val + 27 - a.val) % 27 → 9 ≤ (a.val + 27 - b.val) % 27 →
    |arcD a b| ≤ 11082219068 ∨
      (a.val % 9 = 1 ∧ b.val % 9 = 1 ∧ |arcD a b| = 11374441421) := by
  decide +kernel

/-- `π` and `π'` are the same partition up to the names of the groups. -/
def SamePartition {ι : Type*} (π π' : ι → Fin 3) : Prop := ∀ i j, π i = π j ↔ π' i = π' j

lemma sumZ_arc {f : Fin 27 → ℤ} {g : Fin 27 → ℤ} (hfg : ∀ a : Fin 27,
    (∑ j : Fin 27, if (j.val + 27 - a.val) % 27 < 9 then f (order j) else 0) = g a)
    {π : Fin 27 → Fin 3} {p : Fin 3} {a : Fin 27}
    (h : ∀ j : Fin 27, π (order j) = p ↔ (j.val + 27 - a.val) % 27 < 9) : sumZ f π p = g a := by
  rw [← hfg a, sumZ, ← Equiv.sum_comp order]
  exact sum_congr rfl fun j _ => if_congr (h j) rfl rfl

lemma sumZ_total (f : Fin 27 → ℤ) (π : Fin 27 → Fin 3) :
    sumZ f π 0 + sumZ f π 1 + sumZ f π 2 = ∑ i, f i := by
  rw [sumZ, sumZ, sumZ, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  generalize π i = x
  fin_cases x <;> simp

lemma abs_DZ_of_arcs {π : Fin 27 → Fin 3} {p q : Fin 3} (hpq : p ≠ q) {a b : Fin 27}
    (ha : ∀ j : Fin 27, π (order j) = p ↔ (j.val + 27 - a.val) % 27 < 9)
    (hb : ∀ j : Fin 27, π (order j) = q ↔ (j.val + 27 - b.val) % 27 < 9) :
    |DZ π| = |arcD a b| := by
  have s1 := sumZ_arc arcS_eq ha
  have s2 := sumZ_arc arcS_eq hb
  have c1 := sumZ_arc arcC_eq ha
  have c2 := sumZ_arc arcC_eq hb
  have hS := sumZ_total S π
  have hC := sumZ_total C π
  rw [show ∑ i, S i = 51560 by decide +kernel] at hS
  rw [show ∑ i, C i = -89160 by decide +kernel] at hC
  rw [abs_eq_abs, DZ, arcD, ← s1, ← s2, ← c1, ← c2]
  generalize sumZ S π = X at *
  generalize sumZ C π = Y at *
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hpq ⊢
  · left; rw [← hS, ← hC]; ring
  · right; rw [← hS, ← hC]; ring
  · right; rw [← hS, ← hC]; ring
  · left; rw [← hS, ← hC]; ring
  · left; rw [← hS, ← hC]; ring
  · right; rw [← hS, ← hC]; ring

lemma mem_arc_iff : ∀ a j : Fin 27, (∃ t < 9, j.val = (a.val + t) % 27) ↔
    (j.val + 27 - a.val) % 27 < 9 := by
  intro a j
  have ha := a.isLt
  have hj := j.isLt
  constructor
  · rintro ⟨t, ht, h⟩; omega
  · intro h; exact ⟨(j.val + 27 - a.val) % 27, h, by omega⟩

/-- A partition whose groups do not alternate in the cyclic order is either Mayer's or has
`|D| ≤ 11082219068 · 10⁻⁸`. -/
lemma arcs_cases {π : Fin 27 → Fin 3} (hπ : IsEqualPartition 9 π)
    (hno : NoAlternation (π ∘ order)) :
    |DZ π| ≤ 11082219068 ∨ (SamePartition π mayerPartition ∧ |DZ π| = 11374441421) := by
  obtain ⟨p, q, hpq, hp, hq⟩ := two_arcs (by norm_num) hno
  rw [card_colour_comp order hπ] at hp hq
  obtain ⟨a', ha', hp⟩ := hp
  obtain ⟨b', hb', hq⟩ := hq
  obtain ⟨a, rfl⟩ : ∃ a : Fin 27, a.val = a' := ⟨⟨a', ha'⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fin 27, b.val = b' := ⟨⟨b', hb'⟩, rfl⟩
  have hp' : ∀ j : Fin 27, π (order j) = p ↔ (j.val + 27 - a.val) % 27 < 9 := fun j => by
    rw [← mem_arc_iff, ← hp j, mem_colour]; rfl
  have hq' : ∀ j : Fin 27, π (order j) = q ↔ (j.val + 27 - b.val) % 27 < 9 := fun j => by
    rw [← mem_arc_iff, ← hq j, mem_colour]; rfl
  have d1 : 9 ≤ (b.val + 27 - a.val) % 27 := by
    by_contra h
    have h1 := (hp' b).mpr (by omega)
    have h2 := (hq' b).mpr (by omega)
    exact hpq (h1.symm.trans h2)
  have d2 : 9 ≤ (a.val + 27 - b.val) % 27 := by
    by_contra h
    have h1 := (hp' a).mpr (by omega)
    have h2 := (hq' a).mpr (by omega)
    exact hpq (h1.symm.trans h2)
  rw [abs_DZ_of_arcs hpq hp' hq']
  rcases arcD_bound a b d1 d2 with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨?_, h3⟩
    -- the arcs starting at 1, 10, 19 are Mayer's groups II, I, III
    have key : ∀ a : Fin 27, a.val % 9 = 1 → ∀ j : Fin 27,
        ((j.val + 27 - a.val) % 27 < 9 ↔ mayerPartition (order j) = mayerPartition (order a)) := by
      decide +kernel
    have hab : mayerPartition (order a) ≠ mayerPartition (order b) := by
      intro h
      have := (key b h2 a).mpr h
      omega
    have third : ∀ p q : Fin 3, p ≠ q → ∀ x y : Fin 3,
        (x = y ↔ ((x = p ↔ y = p) ∧ (x = q ↔ y = q))) := by decide +kernel
    intro i j
    have hi1 := (hp' (order.symm i)).trans (key a h1 (order.symm i))
    have hi2 := (hq' (order.symm i)).trans (key b h2 (order.symm i))
    have hj1 := (hp' (order.symm j)).trans (key a h1 (order.symm j))
    have hj2 := (hq' (order.symm j)).trans (key b h2 (order.symm j))
    rw [Equiv.apply_symm_apply] at hi1 hi2 hj1 hj2
    rw [third p q hpq (π i) (π j), third _ _ hab (mayerPartition i) (mayerPartition j), hi1, hi2,
      hj1, hj2]

/-! ### `|D|` depends only on the partition, not on the names of the groups -/

lemma abs_D_eq_of_same {m : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] (v : ι → Plane)
    {π π' : ι → Fin 3} (hπ' : IsEqualPartition m π') (h : SamePartition π π') :
    |D v π| = |D v π'| := by
  have ex : ∀ k, ∃ i, π' i = k := fun k => by
    obtain ⟨i, hi⟩ : (group π' k).Nonempty := card_pos.mp (hπ' k ▸ hm)
    exact ⟨i, mem_group.mp hi⟩
  choose r hr using ex
  have hg : ∀ k, gsum v π' k = gsum v π (π (r k)) := by
    intro k
    rw [gsum_eq, gsum_eq]
    refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [h i (r k), hr k]
  have ne : ∀ k l, k ≠ l → π (r k) ≠ π (r l) := fun k l hkl e => by
    rw [h, hr, hr] at e; exact hkl e
  have n01 := ne 0 1 (by decide)
  have n12 := ne 1 2 (by decide)
  have n20 := ne 2 0 (by decide)
  rw [abs_eq_abs, D, D, hg 0, hg 1, hg 2]
  generalize π (r 0) = x at *
  generalize π (r 1) = y at *
  generalize π (r 2) = z at *
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at n01 n12 n20 ⊢
  all_goals first
    | (left; simp only [cross]; done)
    | (left; simp only [cross]; ring1)
    | (right; simp only [cross]; ring1)

/-- The groups of a maximizer do not alternate, for points in strictly convex position. -/
lemma no_alternation_of_maximizer {v : Fin 27 → Plane}
    (hconv : ∀ i j k, i < j → j < k → signedArea (v (order i)) (v (order j)) (v (order k)) < 0)
    {π : Fin 27 → Fin 3} (hπ : IsEqualPartition 9 π)
    (hmax : ∀ π', IsEqualPartition 9 π' → |D v π'| ≤ |D v π|) (hne : D v π ≠ 0) :
    NoAlternation (π ∘ order) := by
  obtain ⟨W, hW, hsep⟩ := exists_separation hπ hmax hne
  exact no_alternation_of_convex (P := v ∘ order) hconv hW fun i j => hsep (order i) (order j)

lemma exists_maximizer (v : Fin 27 → Plane) : ∃ π, IsEqualPartition 9 π ∧
    ∀ π', IsEqualPartition 9 π' → |D v π'| ≤ |D v π| := by
  have : Nonempty {π : Fin 27 → Fin 3 // IsEqualPartition 9 π} :=
    ⟨⟨mayerPartition, mayerPartition_equal⟩⟩
  obtain ⟨π, h⟩ := Finite.exists_max
    fun π : {π : Fin 27 → Fin 3 // IsEqualPartition 9 π} => |D v π.1|
  exact ⟨π.1, π.2, fun π' h' => h ⟨π', h'⟩⟩

/-! ### Corollary 6.3 for the tabulated values -/

/-- Twice the signed area of three tabulated points, times `10⁸`. -/
def triZ (a b c : Fin 27) : ℤ := (S b - S a) * (C c - C a) - (S c - S a) * (C b - C a)

/-- The 27 tabulated points are in strictly convex position (2,925 triples). -/
lemma triZ_neg : ∀ i j : Fin 27, i < j → ∀ k : Fin 27, j < k →
    triZ (order i) (order j) (order k) < 0 := by
  decide +kernel

lemma table_convex (i j k : Fin 27) (hij : i < j) (hjk : j < k) :
    signedArea (tablePt (order i)) (tablePt (order j)) (tablePt (order k)) < 0 := by
  have h := triZ_neg i j hij k hjk
  have h' : (triZ (order i) (order j) (order k) : ℝ) < 0 := by exact_mod_cast h
  have e : signedArea (tablePt (order i)) (tablePt (order j)) (tablePt (order k)) =
      (triZ (order i) (order j) (order k) : ℝ) / (2 * 10 ^ 8) := by
    simp only [signedArea, tablePt, triZ, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    push_cast
    ring
  rw [e]
  exact div_neg_of_neg_of_pos h' (by norm_num)

/-- **Corollary 6.3 (Mayer's partition is optimal), for the tabulated values.** Among all partitions
of the 27 observations into three groups of nine, Mayer's has the largest `|det M|`, and up to the
names of the groups it is the only one. -/
theorem mayer_optimal_table {π : Fin 27 → Fin 3} (hπ : IsEqualPartition 9 π) :
    |(mayer 9 tablePt π).det| ≤ |(mayer 9 tablePt mayerPartition).det| ∧
      (|(mayer 9 tablePt π).det| = |(mayer 9 tablePt mayerPartition).det| ↔
        SamePartition π mayerPartition) := by
  have h9 : (0 : ℕ) < 9 := by norm_num
  have cast : ∀ ρ, |D tablePt ρ| = ((|DZ ρ| : ℤ) : ℝ) / 10 ^ 8 := fun ρ => by
    rw [D_table, abs_div, Int.cast_abs]; norm_num
  have hM : |D tablePt mayerPartition| = 11374441421 / 10 ^ 8 := by
    rw [cast, DZ_mayer]; norm_num
  have max : ∀ π₀, IsEqualPartition 9 π₀ →
      (∀ π', IsEqualPartition 9 π' → |D tablePt π'| ≤ |D tablePt π₀|) →
      SamePartition π₀ mayerPartition ∧ |D tablePt π₀| = 11374441421 / 10 ^ 8 := by
    intro π₀ h₀ hmax
    have h1 := hmax _ mayerPartition_equal
    have hne : D tablePt π₀ ≠ 0 := by
      intro h; rw [h, abs_zero, hM] at h1; norm_num at h1
    rcases arcs_cases h₀ (no_alternation_of_maximizer table_convex h₀ hmax hne) with h | ⟨h, h'⟩
    · exfalso
      have h2 : ((|DZ π₀| : ℤ) : ℝ) ≤ 11082219068 := by exact_mod_cast h
      rw [hM, cast] at h1
      linarith
    · exact ⟨h, by rw [cast, h']; norm_num⟩
  obtain ⟨π₀, h₀, hmax⟩ := exists_maximizer tablePt
  have hle : ∀ π', IsEqualPartition 9 π' → |D tablePt π'| ≤ |D tablePt mayerPartition| :=
    fun π' h' => by rw [hM, ← (max π₀ h₀ hmax).2]; exact hmax π' h'
  refine ⟨(abs_D_le_iff h9 _ _ _).mpr (hle π hπ), fun h => ?_, fun h => ?_⟩
  · have h' := (abs_D_le_iff h9 tablePt π mayerPartition).mp h.ge
    exact (max π hπ fun π' hπ' => (hle π' hπ').trans h').1
  · have := abs_D_eq_of_same h9 tablePt mayerPartition_equal h
    rw [det_mayer, det_mayer, abs_mul, abs_mul, this]

/-! ### Rounding: the circle points against the tabulated values -/

lemma abs_cross_le (x y : Plane) : |cross x y| ≤ ‖x‖ * ‖y‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_plane, norm_sq_plane, cross]
  nlinarith [sq_nonneg (x 0 * y 0 + x 1 * y 1)]

lemma norm_circle_sub_table (i : Fin 27) : ‖circlePt i - tablePt i‖ ≤ 5 / 10 ^ 5 := by
  obtain ⟨h1, h2⟩ := len_bounds i
  have hl := len_pos i
  have hsq := len_sq i
  refine le_of_sq_le_sq ?_ (by norm_num)
  have e : ‖circlePt i - tablePt i‖ ^ 2 = (1 - len i / 10000) ^ 2 := by
    rw [norm_sq_plane]
    simp only [PiLp.sub_apply, circlePt_zero, circlePt_one, tablePt]
    simp
    field_simp
    linear_combination (-(10000 - len i) ^ 2) * hsq
  rw [e]
  apply sq_le_sq'
  · linarith
  · linarith

/-- The rounding bound: replacing the tabulated values by the circle points changes no
determinant by more than `4 · 10⁻⁴`. -/
theorem abs_det_circle_sub_table {π : Fin 27 → Fin 3} (hπ : IsEqualPartition 9 π) :
    |(mayer 9 circlePt π).det - (mayer 9 tablePt π).det| ≤ 4 / 10 ^ 4 := by
  have hp : ∀ k, ‖centroid 9 circlePt π k‖ ≤ 1 :=
    norm_centroid_le_one (by norm_num) (fun i => norm_pt _) hπ
  have hd : ∀ k, ‖centroid 9 circlePt π k - centroid 9 tablePt π k‖ ≤ 5 / 10 ^ 5 := by
    intro k
    rw [centroid, centroid, ← smul_sub, ← sum_sub_distrib, norm_smul]
    have := norm_sum_le_of_le (group π k) fun i _ => norm_circle_sub_table i
    rw [sum_const, hπ k, nsmul_eq_mul] at this
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 1 / ((9 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) * (5 / 10 ^ 5)) := by gcongr
      _ = 5 / 10 ^ 5 := by norm_num
  rw [mayer, mayer, det_rows, det_rows]
  generalize centroid 9 circlePt π = p at *
  generalize centroid 9 tablePt π = q at *
  have hq : ∀ k, ‖q k‖ ≤ 1 + 5 / 10 ^ 5 := fun k => by
    have : q k = p k - (p k - q k) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add (hp k) (hd k))
  have step : ∀ k l, |cross (p k) (p l) - cross (q k) (q l)| ≤
      5 / 10 ^ 5 * 1 + (1 + 5 / 10 ^ 5) * (5 / 10 ^ 5) := by
    intro k l
    have e : cross (p k) (p l) - cross (q k) (q l) =
        cross (p k - q k) (p l) + cross (q k) (p l - q l) := by simp [cross]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_cross_le _ _).trans (mul_le_mul (hd k) (hp l) (norm_nonneg _) (by norm_num))
    · exact (abs_cross_le _ _).trans (mul_le_mul (hq k) (hd l) (norm_nonneg _) (by norm_num))
  have h1 := abs_le.mp (step 0 1)
  have h2 := abs_le.mp (step 1 2)
  have h3 := abs_le.mp (step 2 0)
  rw [abs_le]
  constructor <;> norm_num at h1 h2 h3 ⊢ <;> linarith

/-! ### Corollary 6.3 for the circle points -/

/-- `⌊10⁴ len i⌋`. -/
def R : Fin 27 → ℤ := ![99998009, 99999769, 100004720, 99995289, 99997256, 100001512, 100003648,
  99998643, 100000655, 100000137, 100004246, 100001249, 100003313, 100000512, 99997470, 99998852,
  100002926, 100000952, 99997670, 100000017, 100001363, 99997382, 99999854, 99995969, 100001214,
  100001936, 99998006]

lemma R_spec : ∀ i, 0 ≤ R i ∧ R i ^ 2 ≤ 10 ^ 8 * (C i ^ 2 + S i ^ 2) ∧
    10 ^ 8 * (C i ^ 2 + S i ^ 2) ≤ (R i + 1) ^ 2 := by decide +kernel

lemma R_bounds (i : Fin 27) : (R i : ℝ) ≤ 10 ^ 4 * len i ∧ 10 ^ 4 * len i ≤ R i + 1 := by
  obtain ⟨h0, h1, h2⟩ := R_spec i
  have h0' : (0 : ℝ) ≤ R i := by exact_mod_cast h0
  have h1' : (R i : ℝ) ^ 2 ≤ 10 ^ 8 * ((C i : ℝ) ^ 2 + (S i : ℝ) ^ 2) := by exact_mod_cast h1
  have h2' : 10 ^ 8 * ((C i : ℝ) ^ 2 + (S i : ℝ) ^ 2) ≤ ((R i : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  rw [← len_sq] at h1' h2'
  have hl := (len_pos i).le
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  · refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith

/-- `s_a c_b - c_a s_b` for the tabulated integers. -/
def crossZ (a b : Fin 27) : ℤ := S a * C b - C a * S b

/-- An upper bound, in integers, for the signed area of three circle points up to a positive
factor. -/
def triR (a b c : Fin 27) : ℤ :=
  (R c * crossZ a b + max (crossZ a b) 0) + (R a * crossZ b c + max (crossZ b c) 0) +
    (R b * crossZ c a + max (crossZ c a) 0)

lemma triR_neg : ∀ i j : Fin 27, i < j → ∀ k : Fin 27, j < k →
    triR (order i) (order j) (order k) < 0 := by
  decide +kernel

lemma circle_convex (i j k : Fin 27) (hij : i < j) (hjk : j < k) :
    signedArea (circlePt (order i)) (circlePt (order j)) (circlePt (order k)) < 0 := by
  have h := triR_neg i j hij k hjk
  generalize order i = a at *
  generalize order j = b at *
  generalize order k = c at *
  have h' : (triR a b c : ℝ) < 0 := by exact_mod_cast h
  have up : ∀ (l : Fin 27) (x : ℤ), 10 ^ 4 * len l * x ≤ (R l : ℝ) * x + ((max x 0 : ℤ) : ℝ) := by
    intro l x
    obtain ⟨r1, r2⟩ := R_bounds l
    rcases le_total 0 x with hx | hx
    · have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
      rw [max_eq_left hx]
      nlinarith
    · have hx' : (x : ℝ) ≤ 0 := by exact_mod_cast hx
      rw [max_eq_right hx, Int.cast_zero]
      nlinarith
  have hsum : 10 ^ 4 * (len c * crossZ a b + len a * crossZ b c + len b * crossZ c a) < 0 := by
    have e : (triR a b c : ℝ) = ((R c : ℝ) * crossZ a b + ((max (crossZ a b) 0 : ℤ) : ℝ)) +
        ((R a : ℝ) * crossZ b c + ((max (crossZ b c) 0 : ℤ) : ℝ)) +
        ((R b : ℝ) * crossZ c a + ((max (crossZ c a) 0 : ℤ) : ℝ)) := by
      rw [triR]; push_cast; ring
    linarith [up c (crossZ a b), up a (crossZ b c), up b (crossZ c a)]
  have ha := len_pos a
  have hb := len_pos b
  have hc := len_pos c
  have e : signedArea (circlePt a) (circlePt b) (circlePt c) =
      10 ^ 4 * (len c * crossZ a b + len a * crossZ b c + len b * crossZ c a) /
        (2 * 10 ^ 4 * (len a * len b * len c)) := by
    simp only [signedArea, circlePt_zero, circlePt_one, crossZ]
    push_cast
    field_simp
    ring
  rw [e]
  exact div_neg_of_neg_of_pos hsum (by positivity)

/-- **Corollary 6.3 (Mayer's partition is optimal), for the points of the circle.** -/
theorem mayer_optimal_circle {π : Fin 27 → Fin 3} (hπ : IsEqualPartition 9 π) :
    |(mayer 9 circlePt π).det| ≤ |(mayer 9 circlePt mayerPartition).det| ∧
      (|(mayer 9 circlePt π).det| = |(mayer 9 circlePt mayerPartition).det| ↔
        SamePartition π mayerPartition) := by
  have h9 : (0 : ℕ) < 9 := by norm_num
  have hM : 1.4038 ≤ |(mayer 9 circlePt mayerPartition).det| := by
    have h1 := abs_le.mp (abs_det_circle_sub_table mayerPartition_equal)
    rw [det_table_mayer] at h1
    refine le_trans ?_ (le_abs_self _)
    norm_num at h1 ⊢; linarith
  have max : ∀ π₀, IsEqualPartition 9 π₀ →
      (∀ π', IsEqualPartition 9 π' → |D circlePt π'| ≤ |D circlePt π₀|) →
      SamePartition π₀ mayerPartition := by
    intro π₀ h₀ hmax
    have h1 := (abs_D_le_iff h9 circlePt π₀ mayerPartition).mpr (hmax _ mayerPartition_equal)
    have hne : D circlePt π₀ ≠ 0 := by
      intro h
      rw [det_mayer 9 circlePt π₀, h, mul_zero, abs_zero] at h1
      norm_num at hM; linarith
    rcases arcs_cases h₀ (no_alternation_of_maximizer circle_convex h₀ hmax hne) with h | ⟨h, -⟩
    · exfalso
      have h2 : |(mayer 9 tablePt π₀).det| ≤ 1.3682 := by
        have h2 : ((|DZ π₀| : ℤ) : ℝ) ≤ 11082219068 := by exact_mod_cast h
        rw [Int.cast_abs] at h2
        rw [det_mayer, D_table, abs_mul, abs_div]
        norm_num at h2 ⊢
        linarith
      have h3 := abs_det_circle_sub_table h₀
      have h4 := abs_sub_abs_le_abs_sub (mayer 9 circlePt π₀).det (mayer 9 tablePt π₀).det
      norm_num at hM h2 h3
      linarith
    · exact h
  obtain ⟨π₀, h₀, hmax⟩ := exists_maximizer circlePt
  have hle : ∀ π', IsEqualPartition 9 π' → |D circlePt π'| ≤ |D circlePt mayerPartition| :=
    fun π' h' => by
      rw [← abs_D_eq_of_same h9 circlePt mayerPartition_equal (max π₀ h₀ hmax)]
      exact hmax π' h'
  refine ⟨(abs_D_le_iff h9 _ _ _).mpr (hle π hπ), fun h => ?_, fun h => ?_⟩
  · have h' := (abs_D_le_iff h9 circlePt π mayerPartition).mp h.ge
    exact max π hπ fun π' hπ' => (hle π' hπ').trans h'
  · have := abs_D_eq_of_same h9 circlePt mayerPartition_equal h
    rw [det_mayer, det_mayer, abs_mul, abs_mul, this]

/-! ### Proposition 6.1 -/

/-- **Proposition 6.1 (Mayer's partition lies strictly inside the bound).** -/
theorem mayer_open_neighborhood : 0 < |(mayer 9 circlePt mayerPartition).det| ∧
    |(mayer 9 circlePt mayerPartition).det| < 3 * √3 / 2 := by
  constructor
  · have h1 := abs_le.mp (abs_det_circle_sub_table mayerPartition_equal)
    rw [det_table_mayer] at h1
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    norm_num at h1 ⊢; linarith
  · refine wobble_bound_strict (by norm_num) (fun i => norm_pt _) mayerPartition_equal
      (i := 0) (j := 1) (by decide) fun h => ?_
    have h0 := congrArg (fun x : Plane => x 0) h
    have h1 := congrArg (fun x : Plane => x 1) h
    change circlePt 0 0 = circlePt 1 0 at h0
    change circlePt 0 1 = circlePt 1 1 at h1
    rw [circlePt_zero, circlePt_zero] at h0
    rw [circlePt_one, circlePt_one] at h1
    have l0 := len_pos 0
    have l1 := len_pos 1
    rw [div_eq_div_iff l0.ne' l1.ne'] at h0 h1
    have s0 : (S 0 : ℝ) = 8836 := by norm_num [S]
    have s1 : (S 1 : ℝ) = 9996 := by norm_num [S]
    have c0 : (C 0 : ℝ) = 4682 := by norm_num [C]
    have c1 : (C 1 : ℝ) = 282 := by norm_num [C]
    rw [s0, s1] at h0
    rw [c0, c1] at h1
    nlinarith

/-- The wobble ratio of the tabulated values lies between `0.5404` and `0.5405`. -/
theorem wobbleRatio_table :
    0.5404 < wobbleRatio 9 tablePt mayerPartition ∧
      wobbleRatio 9 tablePt mayerPartition < 0.5405 := by
  have ht : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have ht0 : (0 : ℝ) < √3 := by positivity
  have h1 : 1.732050 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √3 < 1.732051 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [wobbleRatio, det_table_mayer, abs_of_pos (by norm_num)]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num at h2 ⊢; linarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num at h1 ⊢; linarith

end MayerWobble
