/-
"The Householder Seam is the Self-Cup of the Tautological Class", Corollary 10.1: the projective
plane `ℝP²` is a closed surface.

The octahedron `|u₀| + |u₁| + |u₂| = 1` with the midpoints of its edges is a triangulated sphere,
and `u ↦ -u` permutes its triangles. The quotient is the triangulation `plane9` of
`SurfaceExamples.lean`. The file writes down the barycentric coordinates `coordF u` of the line
`[u]`, multiplied by `|u₀| + |u₁| + |u₂|`:

* at the axis `k` the coordinate is `max(0, |u_k| - |u_{k+1}| - |u_{k+2}|)`;
* at the midpoint of `e_{k+1}` and `±e_{k+2}` it is
  `max(0, min(2|u_{k+1}|, 2|u_{k+2}|, |u_{k+1}| + |u_{k+2}| - |u_k|))` if `±u_{k+1}u_{k+2} > 0`, and
  zero if not.

The nonzero coordinates belong to one triangle (`exists_tri_coordF`), they determine `u` up to the
sign (`eq_or_eq_neg_of_coordF_eq`), and all points of the realization occur (`exists_coordF_eq`). So
`planeHomeo` is a homeomorphism of `ℝP²` with the realization of `plane9`.
-/
import HouseholderSeam.Projective
import HouseholderSeam.SurfaceExamples
import Mathlib.Tactic.Linarith

namespace HouseholderSeam

noncomputable section

open Set Topology

namespace Plane9

/-! ### The barycentric coordinates -/

/-- The coordinate of the midpoint of the edge between the axes `i` and `j`, for a point of a face
of the octahedron with `|u_i| = a`, `|u_j| = b` and the third coordinate `|u_k| = c`. -/
def midAbs (a b c : ℝ) : ℝ := max 0 (min (min (2 * a) (2 * b)) (a + b - c))

lemma midAbs_nonneg (a b c : ℝ) : 0 ≤ midAbs a b c := le_max_left _ _

lemma midAbs_comm (a b c : ℝ) : midAbs a b c = midAbs b a c := by
  rw [midAbs, midAbs, min_comm (2 * a), add_comm a]

lemma midAbs_eq_zero {a b c : ℝ} (h : a ≤ 0 ∨ b ≤ 0 ∨ a + b ≤ c) : midAbs a b c = 0 := by
  refine max_eq_left ?_
  rcases h with h | h | h
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  · exact (min_le_right _ _).trans (by linarith)

lemma midAbs_pos {a b c : ℝ} (h1 : 0 < a) (h2 : 0 < b) (h3 : c < a + b) : 0 < midAbs a b c :=
  lt_max_of_lt_right (lt_min (lt_min (by linarith) (by linarith)) (by linarith))

lemma midAbs_right {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ a) :
    midAbs a b c = 2 * b := by
  rw [midAbs, min_eq_right (by linarith : 2 * b ≤ 2 * a), min_eq_left (by linarith),
    max_eq_right (by linarith)]

lemma midAbs_left {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a + c ≤ b) :
    midAbs a b c = 2 * a := by rw [midAbs_comm, midAbs_right ha hc h]

lemma midAbs_mid {a b c : ℝ} (h1 : a ≤ b + c) (h2 : b ≤ a + c) (h3 : c ≤ a + b) :
    midAbs a b c = a + b - c := by
  rw [midAbs, min_eq_right (le_min (by linarith) (by linarith)), max_eq_right (by linarith)]

/-- The coordinate of the corner at the axis `k`. -/
def corAbs (a b c : ℝ) : ℝ := max 0 (a - b - c)

/-- The coordinates have the sum `a + b + c`, and `a` is a linear function of them. -/
lemma coord_identities {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    corAbs a b c + corAbs b c a + corAbs c a b + midAbs b c a + midAbs c a b + midAbs a b c =
      a + b + c ∧ corAbs a b c + midAbs c a b / 2 + midAbs a b c / 2 = a := by
  unfold corAbs
  rcases le_total (b + c) a with h1 | h1
  · rw [midAbs_eq_zero (a := b) (b := c) (Or.inr (Or.inr h1)), midAbs_right hb hc h1,
      midAbs_left hc hb (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    constructor <;> ring
  rcases le_total (c + a) b with h2 | h2
  · rw [midAbs_eq_zero (a := c) (b := a) (Or.inr (Or.inr h2)), midAbs_right hc ha h2,
      midAbs_left ha hc (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
      max_eq_left (by linarith)]
    constructor <;> ring
  rcases le_total (a + b) c with h3 | h3
  · rw [midAbs_eq_zero (a := a) (b := b) (Or.inr (Or.inr h3)), midAbs_right ha hb h3,
      midAbs_left hb ha (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith)]
    constructor <;> ring
  · rw [midAbs_mid (by linarith) (by linarith) h1, midAbs_mid (by linarith) (by linarith) h2,
      midAbs_mid (by linarith) (by linarith) h3, max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    constructor <;> ring

/-- The coordinate of the midpoint `e_i + e_j` for the point with the coordinates `u_i = p`,
`u_j = q`, `u_k = r`: it is `midAbs |p| |q| |r|` for `p q > 0` and zero for `p q ≤ 0`. -/
def mid (p q r : ℝ) : ℝ := midAbs p q |r| + midAbs (-p) (-q) |r|

lemma mid_nonneg (p q r : ℝ) : 0 ≤ mid p q r :=
  add_nonneg (midAbs_nonneg _ _ _) (midAbs_nonneg _ _ _)

lemma mid_eq_zero {p q : ℝ} (h : p * q ≤ 0) (r : ℝ) : mid p q r = 0 := by
  rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mid, midAbs_eq_zero (Or.inr (Or.inl h2)), midAbs_eq_zero (Or.inl (by linarith)), add_zero]
  · rw [mid, midAbs_eq_zero (Or.inl h1), midAbs_eq_zero (Or.inr (Or.inl (by linarith))), add_zero]

lemma mid_eq {p q : ℝ} (h : 0 ≤ p * q) (r : ℝ) : mid p q r = midAbs |p| |q| |r| := by
  rcases mul_nonneg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mid, midAbs_eq_zero (a := -p) (Or.inl (by linarith)), add_zero, abs_of_nonneg h1,
      abs_of_nonneg h2]
  · rw [mid, midAbs_eq_zero (a := p) (Or.inl h1), zero_add, abs_of_nonpos h1, abs_of_nonpos h2]

/-- The sum over the two signs. -/
lemma mid_add_mid (p q r : ℝ) : mid p q r + mid p (-q) r = midAbs |p| |q| |r| := by
  rcases le_total 0 (p * q) with h | h
  · rw [mid_eq h, mid_eq_zero (by linarith), add_zero]
  · rw [mid_eq_zero h, mid_eq (by linarith), zero_add, abs_neg]

lemma mid_ne_zero_iff {p q r : ℝ} : mid p q r ≠ 0 ↔ 0 < p * q ∧ |r| < |p| + |q| := by
  constructor
  · intro h
    have h1 : 0 < p * q := not_le.1 fun h1 => h (mid_eq_zero h1 r)
    refine ⟨h1, not_le.1 fun h2 => h ?_⟩
    rw [mid_eq h1.le, midAbs_eq_zero (Or.inr (Or.inr h2))]
  · rintro ⟨h1, h2⟩
    rw [mid_eq h1.le]
    exact (midAbs_pos (abs_pos.2 (left_ne_zero_of_mul h1.ne'))
      (abs_pos.2 (right_ne_zero_of_mul h1.ne')) h2).ne'

lemma mid_smul (t p q r : ℝ) : mid (t * p) (t * q) (t * r) = |t| * mid p q r := by
  have key : ∀ t : ℝ, 0 ≤ t → ∀ a b c, midAbs (t * a) (t * b) (t * c) = t * midAbs a b c :=
    fun t ht a b c => by
      rw [midAbs, midAbs, mul_max_of_nonneg _ _ ht, mul_min_of_nonneg _ _ ht,
        mul_min_of_nonneg _ _ ht, mul_zero]
      congr 3 <;> ring
  rcases le_total 0 t with ht | ht
  · rw [mid, mid, abs_mul, abs_of_nonneg ht, ← mul_neg, ← mul_neg, key t ht, key t ht, mul_add]
  · have ht' : 0 ≤ -t := by linarith
    rw [mid, mid, abs_mul, abs_of_nonpos ht, ← neg_mul, ← neg_mul, key _ ht', mul_add, add_comm,
      ← neg_mul_neg t p, ← neg_mul_neg t q, key _ ht']

/-- `-1` for `true` and `1` for `false`. -/
def sg (s : Bool) : ℝ := if s then -1 else 1

lemma abs_sg (s : Bool) : |sg s| = 1 := by cases s <;> simp [sg]

lemma sg_mul_self (s : Bool) : sg s * sg s = 1 := by cases s <;> simp [sg]

/-- The barycentric coordinates of the line `[u]` in the triangulation `plane9`, before the division
by `|u₀| + |u₁| + |u₂|`. -/
def coordF (u : Fin 3 → ℝ) : Fin 3 × Option Bool → ℝ
  | (k, none) => corAbs |u k| |u (k + 1)| |u (k + 2)|
  | (k, some s) => mid (u (k + 1)) (sg s * u (k + 2)) (u k)

/-- The `ℓ¹`-norm. -/
def norm1 (u : Fin 3 → ℝ) : ℝ := |u 0| + |u 1| + |u 2|

lemma coordF_nonneg (u : Fin 3 → ℝ) (v) : 0 ≤ coordF u v := by
  obtain ⟨k, _ | s⟩ := v
  · exact le_max_left _ _
  · exact mid_nonneg _ _ _

lemma sum_coordF_some (u : Fin 3 → ℝ) (k : Fin 3) :
    coordF u (k, some false) + coordF u (k, some true) = midAbs |u (k + 1)| |u (k + 2)| |u k| := by
  rw [← mid_add_mid]; simp [coordF, sg]

lemma sum_coordF (u : Fin 3 → ℝ) : ∑ v, coordF u v = norm1 u := by
  rw [Fintype.sum_prod_type]
  have h : ∀ k, ∑ o, coordF u (k, o) = corAbs |u k| |u (k + 1)| |u (k + 2)| +
      midAbs |u (k + 1)| |u (k + 2)| |u k| := fun k => by
    rw [← sum_coordF_some, Fintype.sum_option, Fintype.sum_bool,
      add_comm (coordF u (k, some true))]
    rfl
  rw [Fin.sum_univ_three, h, h, h, norm1,
    ← (coord_identities (abs_nonneg (u 0)) (abs_nonneg (u 1)) (abs_nonneg (u 2))).1]
  change _ + (corAbs |u 1| |u 2| |u 0| + midAbs |u 2| |u 0| |u 1|) +
    (corAbs |u 2| |u 0| |u 1| + midAbs |u 0| |u 1| |u 2|) = _
  change (corAbs |u 0| |u 1| |u 2| + midAbs |u 1| |u 2| |u 0|) + _ + _ = _
  ring

lemma abs_eq_coordF (u : Fin 3 → ℝ) (k : Fin 3) : |u k| = coordF u (k, none) +
    (coordF u (k + 1, some false) + coordF u (k + 1, some true)) / 2 +
    (coordF u (k + 2, some false) + coordF u (k + 2, some true)) / 2 := by
  have h1 : k + 1 + 1 = k + 2 := by revert k; decide
  have h2 : k + 1 + 2 = k := by revert k; decide
  have h3 : k + 2 + 1 = k := by revert k; decide
  have h4 : k + 2 + 2 = k + 1 := by revert k; decide
  rw [sum_coordF_some, sum_coordF_some, h1, h2, h3, h4]
  exact (coord_identities (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)).2.symm

lemma coordF_smul (t : ℝ) (u : Fin 3 → ℝ) (v) : coordF (t • u) v = |t| * coordF u v := by
  obtain ⟨k, _ | s⟩ := v
  · simp only [coordF, corAbs, Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [mul_max_of_nonneg _ _ (abs_nonneg t), mul_zero]
    congr 1; ring
  · simp only [coordF, Pi.smul_apply, smul_eq_mul]
    rw [← mid_smul, mul_left_comm]

lemma continuous_coordF : Continuous coordF := by
  refine continuous_pi fun v => ?_
  obtain ⟨k, _ | s⟩ := v
  · simp only [coordF, corAbs]; fun_prop
  · simp only [coordF, mid, midAbs]; fun_prop

lemma cyc : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 := by
  decide

lemma cyc_ne : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by decide

lemma cyc_cases : ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by decide

/-- If the coordinate at the midpoint `(j, some s)` is not zero, then `s` is given by the sign of
`u_{j+1} u_{j+2}`. -/
lemma coordF_some_ne_zero {u : Fin 3 → ℝ} {j : Fin 3} {s : Bool} (h : coordF u (j, some s) ≠ 0) :
    s = decide (u (j + 1) * u (j + 2) < 0) ∧ |u j| < |u (j + 1)| + |u (j + 2)| := by
  obtain ⟨h1, h2⟩ := mid_ne_zero_iff.1 h
  rw [abs_mul, abs_sg, one_mul] at h2
  refine ⟨?_, h2⟩
  cases s
  · have h3 : 0 < u (j + 1) * u (j + 2) := by simpa [sg] using h1
    exact (decide_eq_false h3.not_gt).symm
  · have h3 : u (j + 1) * u (j + 2) < 0 := by simpa [sg] using h1
    exact (decide_eq_true h3).symm

/-- The coordinates that are not zero belong to the vertices of a triangle. -/
lemma exists_tri_coordF (u : Fin 3 → ℝ) : ∃ t ∈ plane9.tri, ∀ v, coordF u v ≠ 0 → v ∈ t := by
  let σ : Fin 3 → Bool := fun j => decide (u (j + 1) * u (j + 2) < 0)
  have hnone : ∀ j, coordF u (j, none) ≠ 0 → |u (j + 1)| + |u (j + 2)| < |u j| := fun j h => by
    by_contra h'
    exact h (max_eq_left (by linarith))
  have h0 := fun j => abs_nonneg (u j)
  by_cases hA : ∃ k, |u (k + 1)| + |u (k + 2)| ≤ |u k|
  · obtain ⟨k, hk⟩ := hA
    obtain ⟨e1, e2, e3, e4⟩ := cyc k
    refine ⟨{(k, none), (k + 1, some (σ (k + 1))), (k + 2, some (σ (k + 2)))},
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨(k, _, _), Finset.mem_univ _, rfl⟩), ?_⟩
    rintro ⟨j, _ | s⟩ h
    · have h1 := hnone j h
      rcases cyc_cases j k with rfl | rfl | rfl
      · simp
      · rw [e1, e2] at h1; linarith [h0 (k + 2)]
      · rw [e3, e4] at h1; linarith [h0 (k + 1)]
    · obtain ⟨h1, h2⟩ := coordF_some_ne_zero h
      rcases cyc_cases j k with rfl | rfl | rfl
      · linarith
      · simp [h1, σ]
      · simp [h1, σ]
  · push Not at hA
    refine ⟨{(0, some (σ 0)), (1, some (σ 1)), (2, some (xor (σ 0) (σ 1)))},
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨(_, _), Finset.mem_univ _, rfl⟩), ?_⟩
    have a0 : |u 0| < |u 1| + |u 2| := hA 0
    have a1 : |u 1| < |u 2| + |u 0| := hA 1
    have a2 : |u 2| < |u 0| + |u 1| := hA 2
    have h2 : xor (σ 0) (σ 1) = σ 2 := by
      have n0 : u 0 ≠ 0 := fun h => by rw [h, abs_zero] at a1 a2; linarith
      have n1 : u 1 ≠ 0 := fun h => by rw [h, abs_zero] at a0 a2; linarith
      have n2 : u 2 ≠ 0 := fun h => by rw [h, abs_zero] at a0 a1; linarith
      change xor (decide (u 1 * u 2 < 0)) (decide (u 2 * u 0 < 0)) = decide (u 0 * u 1 < 0)
      rcases lt_or_gt_of_ne n0 with m0 | m0 <;> rcases lt_or_gt_of_ne n1 with m1 | m1 <;>
        rcases lt_or_gt_of_ne n2 with m2 | m2 <;>
        simp [mul_neg_iff, m0, m1, m2, m0.not_gt, m1.not_gt, m2.not_gt]
    rintro ⟨j, _ | s⟩ h
    · exact absurd (hnone j h) (hA j).not_gt
    · obtain ⟨h1, -⟩ := coordF_some_ne_zero h
      rw [h2]
      change s = σ j at h1
      subst h1
      fin_cases j <;> simp

/-! ### Injectivity -/

/-- The coordinates determine the product `p q`, if `|r| ≤ |p|`. -/
lemma mul_eq_of_mid_eq {p q r p' q' r' : ℝ} (hp : |p| = |p'|) (hq : |q| = |q'|)
    (h : |r| ≤ |p|)
    (h1 : mid p q r = mid p' q' r') (h2 : mid p (-q) r = mid p' (-q') r') :
    p * q = p' * q' := by
  have h3 : |p * q| = |p' * q'| := by rw [abs_mul, abs_mul, hp, hq]
  rcases lt_trichotomy (p * q) 0 with h4 | h4 | h4
  · have h5 : mid p (-q) r ≠ 0 := mid_ne_zero_iff.2 ⟨by linarith, by
      have := abs_pos.2 (right_ne_zero_of_mul h4.ne)
      rw [abs_neg]; linarith⟩
    rw [h2] at h5
    have h6 := (mid_ne_zero_iff.1 h5).1
    rw [abs_of_neg h4, abs_of_neg (by linarith)] at h3
    linarith
  · rw [h4, abs_zero] at h3
    rw [h4, abs_eq_zero.1 h3.symm]
  · have h5 : mid p q r ≠ 0 := mid_ne_zero_iff.2 ⟨h4, by
      have := abs_pos.2 (right_ne_zero_of_mul h4.ne')
      linarith⟩
    rw [h1] at h5
    have h6 := (mid_ne_zero_iff.1 h5).1
    rwa [abs_of_pos h4, abs_of_pos h6] at h3

lemma mid_comm (p q r : ℝ) : mid p q r = mid q p r := by
  rw [mid, mid, midAbs_comm p, midAbs_comm (-p)]

lemma mid_neg_neg (p q r : ℝ) : mid (-p) (-q) r = mid p q r := by
  rw [mid, mid, neg_neg, neg_neg, add_comm]

/-- The coordinates determine the vector up to the sign. -/
lemma eq_or_eq_neg_of_coordF_eq {u v : Fin 3 → ℝ} (h : coordF u = coordF v) : u = v ∨ u = -v := by
  have ha : ∀ k, |u k| = |v k| := fun k => by rw [abs_eq_coordF, abs_eq_coordF v, h]
  obtain ⟨k, hk⟩ := Finite.exists_max fun k => |u k|
  obtain ⟨e1, e2, e3, e4⟩ := cyc k
  have hs : ∀ j s, mid (u (j + 1)) (sg s * u (j + 2)) (u j) =
      mid (v (j + 1)) (sg s * v (j + 2)) (v j) := fun j s => congrFun h (j, some s)
  have h1 : u k * u (k + 1) = v k * v (k + 1) := by
    have a := hs (k + 2) false
    have b := hs (k + 2) true
    simp only [e3, e4, sg, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul] at a b
    exact mul_eq_of_mid_eq (ha _) (ha _) (hk _) a b
  have h2 : u k * u (k + 2) = v k * v (k + 2) := by
    have a := hs (k + 1) false
    have b := hs (k + 1) true
    simp only [e1, e2, sg, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul] at a b
    rw [mid_comm, mid_comm (v _)] at a
    rw [mid_comm, mid_comm (v _), ← mid_neg_neg, ← mid_neg_neg (-v k), neg_neg, neg_neg] at b
    exact mul_eq_of_mid_eq (ha _) (ha _) (hk _) a b
  rcases eq_or_ne (u k) 0 with h0 | h0
  · have h3 : ∀ j, u j = 0 := fun j => by
      have := hk j
      simp only [h0, abs_zero] at this
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    left; funext j
    have := ha j
    rw [h3 j, abs_zero] at this
    rw [h3 j, abs_eq_zero.1 this.symm]
  · rcases abs_eq_abs.1 (ha k) with h3 | h3
    · left; funext j
      rw [← h3] at h1 h2
      rcases cyc_cases j k with rfl | rfl | rfl
      · exact h3
      · exact mul_left_cancel₀ h0 h1
      · exact mul_left_cancel₀ h0 h2
    · right; funext j
      have h4 : v k = -u k := by rw [h3, neg_neg]
      rw [h4] at h1 h2
      rcases cyc_cases j k with rfl | rfl | rfl
      · exact h3
      · exact mul_left_cancel₀ h0 (by rw [h1, Pi.neg_apply]; ring)
      · exact mul_left_cancel₀ h0 (by rw [h2, Pi.neg_apply]; ring)

/-! ### Surjectivity -/

lemma le_mid {x p q r : ℝ} (h : 0 ≤ p * q) (h1 : x ≤ 2 * |p|) (h2 : x ≤ 2 * |q|)
    (h3 : x ≤ |p| + |q| - |r|) : x ≤ mid p q r := by
  rw [mid_eq h]; exact le_max_of_le_right (le_min (le_min h1 h2) h3)

lemma norm1_eq (u : Fin 3 → ℝ) (k : Fin 3) : norm1 u = |u k| + |u (k + 1)| + |u (k + 2)| := by
  fin_cases k
  · rfl
  · change _ = |u 1| + |u 2| + |u 0|; rw [norm1]; ring
  · change _ = |u 2| + |u 0| + |u 1|; rw [norm1]; ring

lemma sg_xor (s t : Bool) : sg (xor s t) = sg s * sg t := by cases s <;> cases t <;> simp [sg]

lemma sg_mul_nonneg (s : Bool) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ sg s * x * (sg s * y) := by
  rw [mul_mul_mul_comm, sg_mul_self, one_mul]; exact mul_nonneg hx hy

lemma abs_sg_mul (s : Bool) {x : ℝ} (hx : 0 ≤ x) : |sg s * x| = x := by
  rw [abs_mul, abs_sg, one_mul, abs_of_nonneg hx]

/-- Every point of the realization is the vector of coordinates of some `u`. -/
lemma exists_coordF_eq {x : Fin 3 × Option Bool → ℝ} (hx : x ∈ plane9.space) :
    ∃ u, coordF u = x := by
  obtain ⟨h0, h1, t, ht, h⟩ := hx
  -- it is enough to have one inequality at each vertex of the triangle
  have key : ∀ u, norm1 u = 1 → (∀ v ∈ t, x v ≤ coordF u v) → coordF u = x := fun u hu hle => by
    have h2 : ∀ v, x v ≤ coordF u v := fun v => by
      by_cases hv : v ∈ t
      · exact hle v hv
      · rw [show x v = 0 from by_contra fun h' => hv (h v h')]; exact coordF_nonneg u v
    have h3 := (Finset.sum_eq_sum_iff_of_le fun v _ => h2 v).1 (h1.trans (hu.symm.trans
      (sum_coordF u).symm))
    exact funext fun v => (h3 v (Finset.mem_univ v)).symm
  have hsum : ∑ v ∈ t, x v = 1 := by
    rw [← h1]
    exact Finset.sum_subset (Finset.subset_univ t) fun v _ hv => by_contra fun h' => hv (h v h')
  rcases Finset.mem_union.1 ht with ht | ht
  · obtain ⟨⟨k, s, r⟩, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨e1, e2, e3, e4⟩ := cyc k
    obtain ⟨n1, n2, n3⟩ := cyc_ne k
    simp only at key hsum
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [n3.symm]),
      Finset.sum_singleton] at hsum
    have ha := h0 (k, none)
    have hb := h0 (k + 1, some s)
    have hc := h0 (k + 2, some r)
    let u : Fin 3 → ℝ := fun i =>
      if i = k then x (k, none) + (x (k + 1, some s) + x (k + 2, some r)) / 2 else
      if i = k + 1 then sg r * (x (k + 2, some r) / 2) else sg s * (x (k + 1, some s) / 2)
    have u0 : u k = x (k, none) + (x (k + 1, some s) + x (k + 2, some r)) / 2 := by simp [u]
    have u1 : u (k + 1) = sg r * (x (k + 2, some r) / 2) := by simp [u, n1]
    have u2 : u (k + 2) = sg s * (x (k + 1, some s) / 2) := by simp [u, n2, n3]
    have hp : 0 ≤ x (k, none) + (x (k + 1, some s) + x (k + 2, some r)) / 2 := by linarith
    have a0 : |u k| = x (k, none) + (x (k + 1, some s) + x (k + 2, some r)) / 2 := by
      rw [u0, abs_of_nonneg hp]
    have a1 : |u (k + 1)| = x (k + 2, some r) / 2 := by rw [u1, abs_sg_mul r (by linarith)]
    have a2 : |u (k + 2)| = x (k + 1, some s) / 2 := by rw [u2, abs_sg_mul s (by linarith)]
    refine ⟨u, key u (by rw [norm1_eq u k, a0, a1, a2]; linarith) ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, coordF, e1, e2,
      e3, e4]
    refine ⟨?_, le_mid ?_ ?_ ?_ ?_, le_mid ?_ ?_ ?_ ?_⟩
    · rw [a0, a1, a2]; exact le_max_of_le_right (by linarith)
    · rw [u0, u2]; exact sg_mul_nonneg s (by linarith) hp
    · rw [a2]; linarith
    · rw [u0, abs_sg_mul s hp]; linarith
    · rw [u0, abs_sg_mul s hp, a1, a2]; linarith
    · rw [u0, u1, ← mul_assoc (sg r), sg_mul_self, one_mul]
      exact mul_nonneg hp (by linarith)
    · rw [a0]; linarith
    · rw [u1, ← mul_assoc, sg_mul_self, one_mul, abs_of_nonneg (by linarith)]; linarith
    · rw [a0, a2, u1, ← mul_assoc, sg_mul_self, one_mul, abs_of_nonneg (by linarith)]; linarith
  · obtain ⟨⟨s, r⟩, -, rfl⟩ := Finset.mem_image.1 ht
    simp only at key hsum
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at hsum
    have ha := h0 (0, some s)
    have hb := h0 (1, some r)
    have hc := h0 (2, some (xor s r))
    generalize hq : xor s r = q at key hsum hc
    have hs : sg s * sg r = sg q := by rw [← hq, sg_xor]
    have a0 : 0 ≤ (x (1, some r) + x (2, some q)) / 2 := by linarith
    have a1 : 0 ≤ (x (0, some s) + x (2, some q)) / 2 := by linarith
    have a2 : 0 ≤ (x (0, some s) + x (1, some r)) / 2 := by linarith
    obtain ⟨u, u0, u1, u2⟩ : ∃ u : Fin 3 → ℝ, u 0 = (x (1, some r) + x (2, some q)) / 2 ∧
        u 1 = sg q * ((x (0, some s) + x (2, some q)) / 2) ∧
        u 2 = sg r * ((x (0, some s) + x (1, some r)) / 2) := ⟨![_, _, _], rfl, rfl, rfl⟩
    refine ⟨u, key u ?_ ?_⟩
    · rw [norm1, u0, u1, u2, abs_of_nonneg a0, abs_sg_mul _ a1, abs_sg_mul _ a2]; linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_⟩
      · change _ ≤ mid (u 1) (sg s * u 2) (u 0)
        rw [u0, u1, u2, ← mul_assoc (sg s), hs]
        refine le_mid (sg_mul_nonneg _ a1 a2) ?_ ?_ ?_ <;>
          simp only [abs_sg_mul _ a1, abs_sg_mul _ a2, abs_of_nonneg a0] <;> linarith
      · change _ ≤ mid (u 2) (sg r * u 0) (u 1)
        rw [u0, u1, u2]
        refine le_mid (sg_mul_nonneg _ a2 a0) ?_ ?_ ?_ <;>
          simp only [abs_sg_mul _ a1, abs_sg_mul _ a2, abs_sg_mul _ a0] <;> linarith
      · change _ ≤ mid (u 0) (sg q * u 1) (u 2)
        rw [u0, u1, u2, ← mul_assoc, sg_mul_self, one_mul]
        refine le_mid (mul_nonneg a0 a1) ?_ ?_ ?_ <;>
          simp only [abs_of_nonneg a1, abs_sg_mul _ a2, abs_of_nonneg a0] <;> linarith

/-! ### The homeomorphism -/

lemma norm1_pos {u : Fin 3 → ℝ} (hu : u ≠ 0) : 0 < norm1 u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  rw [norm1_eq u k]
  have := abs_pos.2 hk
  have := abs_nonneg (u (k + 1))
  have := abs_nonneg (u (k + 2))
  linarith

lemma norm1_smul (t : ℝ) (u : Fin 3 → ℝ) : norm1 (t • u) = |t| * norm1 u := by
  simp only [norm1, Pi.smul_apply, smul_eq_mul, abs_mul]; ring

/-- The point of the realization with the barycentric coordinates of `u`. -/
def planePoint (u : {u : Fin 3 → ℝ // u ≠ 0}) : plane9.space :=
  ⟨fun v => coordF u.1 v / norm1 u.1, fun v => div_nonneg (coordF_nonneg _ _) (norm1_pos u.2).le,
    by rw [← Finset.sum_div, sum_coordF, div_self (norm1_pos u.2).ne'], by
      obtain ⟨t, ht, h⟩ := exists_tri_coordF u.1
      exact ⟨t, ht, fun v hv => h v fun h0 => hv (by
        change coordF u.1 v / norm1 u.1 = 0; rw [h0, zero_div])⟩⟩

lemma continuous_norm1 : Continuous norm1 := by unfold norm1; fun_prop

lemma continuous_planePoint : Continuous planePoint := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  exact ((continuous_apply v).comp (continuous_coordF.comp continuous_subtype_val)).div
    (continuous_norm1.comp continuous_subtype_val) fun u => (norm1_pos u.2).ne'

/-- The map `[u] ↦ coordF u / (|u₀| + |u₁| + |u₂|)`. -/
def planeMap : RP 3 → plane9.space := Projectivization.lift planePoint fun a b t h => by
  have ht : t ≠ 0 := by rintro rfl; rw [zero_smul] at h; exact a.2 h
  refine Subtype.ext (funext fun v => ?_)
  change coordF a.1 v / norm1 a.1 = coordF b.1 v / norm1 b.1
  rw [h, coordF_smul, norm1_smul, mul_div_mul_left _ _ (abs_ne_zero.2 ht)]

lemma planeMap_bijective : Function.Bijective planeMap := by
  constructor
  · intro a b h
    induction a using Projectivization.ind with | _ u hu
    induction b using Projectivization.ind with | _ v hv
    have h1 : coordF ((norm1 u)⁻¹ • u) = coordF ((norm1 v)⁻¹ • v) := by
      funext w
      have h2 : coordF u w / norm1 u = coordF v w / norm1 v := congrFun (congrArg Subtype.val h) w
      rw [coordF_smul, coordF_smul, abs_of_pos (inv_pos.2 (norm1_pos hu)),
        abs_of_pos (inv_pos.2 (norm1_pos hv)), inv_mul_eq_div, inv_mul_eq_div, h2]
    have hu' := inv_ne_zero (norm1_pos hu).ne'
    have hv' := inv_ne_zero (norm1_pos hv).ne'
    rw [Projectivization.mk_eq_mk_iff']
    rcases eq_or_eq_neg_of_coordF_eq h1 with h2 | h2
    · exact ⟨norm1 u * (norm1 v)⁻¹, by
        rw [mul_smul, ← h2, smul_smul, mul_inv_cancel₀ (norm1_pos hu).ne', one_smul]⟩
    · exact ⟨-(norm1 u * (norm1 v)⁻¹), by
        rw [neg_smul, mul_smul, ← smul_neg, ← h2, smul_smul, mul_inv_cancel₀ (norm1_pos hu).ne',
          one_smul]⟩
  · intro x
    obtain ⟨u, hu⟩ := exists_coordF_eq x.2
    have h1 : norm1 u = 1 := by rw [← sum_coordF, hu]; exact x.2.2.1
    have h0 : u ≠ 0 := by rintro rfl; simp [norm1] at h1
    refine ⟨Projectivization.mk ℝ u h0, Subtype.ext (funext fun v => ?_)⟩
    change coordF u v / norm1 u = x.1 v
    rw [h1, div_one, hu]

end Plane9

/-- The projective plane is homeomorphic to the realization of the triangulation `plane9`. -/
def planeHomeo : RP 3 ≃ₜ plane9.space :=
  (isQuotientMap_mk.continuous_iff.2 Plane9.continuous_planePoint : Continuous Plane9.planeMap)
    |>.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ Plane9.planeMap_bijective)

/-- The projective plane `ℝP²` is a closed surface: it has a triangulation with nine vertices. -/
theorem isClosedSurface_RP3 : IsClosedSurface (RP 3) := ⟨_, _, _, plane9, ⟨planeHomeo⟩⟩

end

end HouseholderSeam
