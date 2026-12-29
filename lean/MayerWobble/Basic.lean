/-
Sections 1 to 4 of "The Wobble Bound for Mayer Partitions" (github.com/johnzfitch/mayer-wobble).

The setup (three groups of unit vectors, their centroids, the reduced matrix), the determinant
as twice the signed area, the bound on the centroids, the largest triangle in the unit disk with
its equality case, and the wobble bound.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.FieldSimp

namespace MayerWobble

open Finset

/-! ### Section 1: setup -/

/-- The plane, with coordinates `(s, c)` in the paper's order (sine first) and the Euclidean
norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The point `v = (sin φ, cos φ)` of the unit circle. -/
noncomputable def pt (φ : ℝ) : Plane := !₂[Real.sin φ, Real.cos φ]

@[simp] lemma pt_zero (φ : ℝ) : pt φ 0 = Real.sin φ := rfl
@[simp] lemma pt_one (φ : ℝ) : pt φ 1 = Real.cos φ := rfl

lemma norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

lemma norm_pt (φ : ℝ) : ‖pt φ‖ = 1 := by
  have h : ‖pt φ‖ ^ 2 = 1 := by rw [norm_sq_plane]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg (pt φ)) two_ne_zero).mp h

variable {ι : Type*} [Fintype ι]

/-- The group `G_k = π⁻¹(k)`. -/
def group (π : ι → Fin 3) (k : Fin 3) : Finset ι := univ.filter fun i => π i = k

@[simp] lemma mem_group {π : ι → Fin 3} {k : Fin 3} {i : ι} : i ∈ group π k ↔ π i = k := by
  simp [group]

/-- `π` splits the index set into three groups of size `m`. -/
def IsEqualPartition (m : ℕ) (π : ι → Fin 3) : Prop := ∀ k, (group π k).card = m

/-- The centroid `m_k = (1/m) ∑_{i ∈ G_k} v_i` of equation (1). -/
noncomputable def centroid (m : ℕ) (v : ι → Plane) (π : ι → Fin 3) (k : Fin 3) : Plane :=
  (1 / (m : ℝ)) • ∑ i ∈ group π k, v i

/-- The matrix with rows `(1, s_k, c_k)` of equation (2). -/
def rows (p : Fin 3 → Plane) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k => ![1, p k 0, p k 1]

/-- The reduced matrix `M(π)`. -/
noncomputable def mayer (m : ℕ) (v : ι → Plane) (π : ι → Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  rows (centroid m v π)

/-- The reduction operator `P ∈ {0,1}^{3 × N}`. -/
def reduction (π : ι → Fin 3) : Matrix (Fin 3) ι ℝ :=
  Matrix.of fun k i => if π i = k then 1 else 0

/-- The observation matrix `A`, with rows `(1, v_i)`. -/
def observation (v : ι → Plane) : Matrix ι (Fin 3) ℝ :=
  Matrix.of fun i => ![1, v i 0, v i 1]

/-- Equation (2): `M(π) = (1/m) P A`. -/
theorem mayer_eq_reduction {m : ℕ} (hm : 0 < m) (v : ι → Plane) {π : ι → Fin 3}
    (hπ : IsEqualPartition m π) :
    mayer m v π = (1 / (m : ℝ)) • (reduction π * observation v) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext k j
  have key : ∀ f : ι → ℝ, (∑ i, (if π i = k then (1 : ℝ) else 0) * f i) =
      ∑ i ∈ group π k, f i := by
    intro f
    rw [group, sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  fin_cases j
  · have h := hπ k
    rw [group] at h
    simp [mayer, rows, reduction, observation, Matrix.mul_apply, h, hm.ne']
  · simp only [mayer, rows, reduction, observation, Matrix.mul_apply, Matrix.of_apply,
      Matrix.smul_apply, centroid]
    simp only [key]
    simp
  · simp only [mayer, rows, reduction, observation, Matrix.mul_apply, Matrix.of_apply,
      Matrix.smul_apply, centroid]
    simp only [key]
    simp

/-! ### Section 2: the determinant as twice the signed area -/

/-- `x × y = x₁ y₂ - x₂ y₁`. -/
def cross (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

/-- The signed area of a triangle, by the shoelace formula. -/
noncomputable def signedArea (a b c : Plane) : ℝ :=
  ((b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)) / 2

/-- The determinant is `m₁ × m₂ + m₂ × m₃ + m₃ × m₁`. -/
lemma det_rows (p : Fin 3 → Plane) :
    (rows p).det = cross (p 0) (p 1) + cross (p 1) (p 2) + cross (p 2) (p 0) := by
  rw [Matrix.det_fin_three]
  simp [rows, cross]
  ring

/-- **Lemma 2.1 (determinant identity).** -/
theorem det_eq_two_signedArea (p : Fin 3 → Plane) :
    (rows p).det = 2 * signedArea (p 0) (p 1) (p 2) := by
  rw [det_rows, signedArea, cross, cross, cross]
  ring

/-! ### Section 3: the bound on the centroids -/

omit [Fintype ι] in
/-- For unit vectors, the squared distances to the centroid `c` add up to `m (1 - ‖c‖²)`. This
gives the bound and its equality case at once. -/
lemma sum_dist_centroid_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (v : ι → E) (hv : ∀ i ∈ s, ‖v i‖ = 1) (hs : 0 < s.card) :
    ∑ i ∈ s, ‖v i - (1 / (s.card : ℝ)) • ∑ j ∈ s, v j‖ ^ 2 =
      s.card * (1 - ‖(1 / (s.card : ℝ)) • ∑ j ∈ s, v j‖ ^ 2) := by
  have hs' : (s.card : ℝ) ≠ 0 := by positivity
  set c := (1 / (s.card : ℝ)) • ∑ j ∈ s, v j with hc
  have hS : ∑ j ∈ s, v j = (s.card : ℝ) • c := by
    rw [hc, smul_smul, mul_one_div_cancel hs', one_smul]
  have h1 : ∑ i ∈ s, ‖v i - c‖ ^ 2 = ∑ i ∈ s, (1 - 2 * inner ℝ (v i) c + ‖c‖ ^ 2) :=
    sum_congr rfl fun i hi => by rw [norm_sub_sq_real, hv i hi]; ring
  rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, hS, inner_smul_left,
    real_inner_self_eq_norm_sq]
  simp
  ring

/-- **Lemma 3.1 (centroid bound)**, the inequality. -/
theorem norm_centroid_le_one {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) (k : Fin 3) : ‖centroid m v π k‖ ≤ 1 := by
  have hc := hπ k
  have h := sum_dist_centroid_sq (group π k) v (fun i _ => hv i) (hc ▸ hm)
  rw [hc] at h
  have h0 : 0 ≤ (m : ℝ) * (1 - ‖centroid m v π k‖ ^ 2) := by
    rw [centroid, ← h]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : 0 ≤ 1 - ‖centroid m v π k‖ ^ 2 := nonneg_of_mul_nonneg_right h0 hm'
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith)

/-- **Lemma 3.1 (centroid bound)**, the equality case: the centroid is on the circle exactly when
all the points of the group coincide. -/
theorem norm_centroid_eq_one_iff {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) (k : Fin 3) :
    ‖centroid m v π k‖ = 1 ↔ ∀ i ∈ group π k, ∀ j ∈ group π k, v i = v j := by
  have hc := hπ k
  have h := sum_dist_centroid_sq (group π k) v (fun i _ => hv i) (hc ▸ hm)
  rw [hc] at h
  constructor
  · intro h1
    rw [centroid] at h1
    rw [h1] at h
    have h0 : ∑ i ∈ group π k, ‖v i - (1 / (m : ℝ)) • ∑ j ∈ group π k, v j‖ ^ 2 = 0 := by
      rw [h]; ring
    rw [sum_eq_zero_iff_of_nonneg fun i _ => by positivity] at h0
    have h2 : ∀ i ∈ group π k, v i = (1 / (m : ℝ)) • ∑ j ∈ group π k, v j := fun i hi => by
      have := h0 i hi
      rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
    intro i hi j hj
    rw [h2 i hi, h2 j hj]
  · intro h1
    obtain ⟨i, hi⟩ : (group π k).Nonempty := card_pos.mp (hc ▸ hm)
    have h2 : ∑ j ∈ group π k, v j = (m : ℝ) • v i := by
      rw [sum_congr rfl fun j hj => h1 j hj i hi, sum_const, hc, Nat.cast_smul_eq_nsmul]
    have hm' : (m : ℝ) ≠ 0 := by positivity
    rw [centroid, h2, smul_smul, one_div_mul_cancel hm', one_smul, hv i]

/-! ### Section 4: the largest triangle in the disk -/

/-- `a, b, c` are the vertices of a (nondegenerate) equilateral triangle on the unit circle. -/
structure EquilateralOnCircle (a b c : Plane) : Prop where
  norm_a : ‖a‖ = 1
  norm_b : ‖b‖ = 1
  norm_c : ‖c‖ = 1
  ab_bc : dist a b = dist b c
  bc_ca : dist b c = dist c a
  ne : a ≠ b

lemma dist_sq_plane (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]; simp

/-- The identity behind the area bound. With `u = b - a` and `w = c - a`, the last square is the
squared distance from `w` to `u` turned by 60 degrees. -/
lemma area_identity (r t a0 a1 b0 b1 c0 c1 : ℝ) (ht : t ^ 2 = 3) :
    9 / 2 * r ^ 2 - t * ((b0 - a0) * (c1 - a1) - (c0 - a0) * (b1 - a1)) =
      3 / 2 * ((r ^ 2 - (a0 ^ 2 + a1 ^ 2)) + (r ^ 2 - (b0 ^ 2 + b1 ^ 2)) +
        (r ^ 2 - (c0 ^ 2 + c1 ^ 2))) +
      1 / 2 * ((a0 + b0 + c0) ^ 2 + (a1 + b1 + c1) ^ 2) +
      ((c0 - a0 - ((b0 - a0) / 2 - t / 2 * (b1 - a1))) ^ 2 +
        (c1 - a1 - (t / 2 * (b0 - a0) + (b1 - a1) / 2)) ^ 2) := by
  linear_combination (-(((b0 - a0) ^ 2 + (b1 - a1) ^ 2) / 4)) * ht

/-- The area bound for a triangle in the disk of radius `r`, one orientation. -/
lemma signedArea_le {r : ℝ} {a b c : Plane} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) :
    2 * signedArea a b c ≤ r ^ 2 * (3 * √3 / 2) := by
  have ht : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have ht0 : (0 : ℝ) < √3 := by positivity
  have h := area_identity r (√3) (a 0) (a 1) (b 0) (b 1) (c 0) (c 1) ht
  have na := pow_le_pow_left₀ (norm_nonneg a) ha 2
  have nb := pow_le_pow_left₀ (norm_nonneg b) hb 2
  have nc := pow_le_pow_left₀ (norm_nonneg c) hc 2
  rw [norm_sq_plane] at na nb nc
  have h1 : √3 * (2 * signedArea a b c) ≤ √3 * (r ^ 2 * (3 * √3 / 2)) := by
    have e1 : √3 * (r ^ 2 * (3 * √3 / 2)) = 9 / 2 * r ^ 2 := by
      linear_combination (3 / 2 * r ^ 2) * ht
    have e2 : 2 * signedArea a b c =
        (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1) := by rw [signedArea]; ring
    rw [e1, e2, ← sub_nonneg, h]
    have p1 := sq_nonneg (a 0 + b 0 + c 0)
    have p2 := sq_nonneg (a 1 + b 1 + c 1)
    have p3 := sq_nonneg (c 0 - a 0 - ((b 0 - a 0) / 2 - √3 / 2 * (b 1 - a 1)))
    have p4 := sq_nonneg (c 1 - a 1 - (√3 / 2 * (b 0 - a 0) + (b 1 - a 1) / 2))
    linarith
  exact le_of_mul_le_mul_left h1 ht0

lemma signedArea_swap (a b c : Plane) : signedArea a c b = -signedArea a b c := by
  rw [signedArea, signedArea]; ring

/-- A triangle in the disk of radius `r` has area at most `r² · 3√3/4`. -/
theorem abs_signedArea_le_of_radius {r : ℝ} {a b c : Plane} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (hc : ‖c‖ ≤ r) : |signedArea a b c| ≤ r ^ 2 * (3 * √3 / 4) := by
  have h1 := signedArea_le ha hb hc
  have h2 := signedArea_le ha hc hb
  rw [signedArea_swap] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 4.1 (maximum-area inscribed triangle)**, the bound. -/
theorem abs_signedArea_le {a b c : Plane} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    |signedArea a b c| ≤ 3 * √3 / 4 := by
  simpa using abs_signedArea_le_of_radius ha hb hc

/-- When the bound is attained with positive orientation, the vertices are on the circle, `b` is
`a` turned by 120 degrees, and `c` is `b` turned by 120 degrees. -/
lemma eq_rotation_of_signedArea_eq {a b c : Plane} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (h : signedArea a b c = 3 * √3 / 4) :
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧
      (b 0 = -(a 0) / 2 - √3 / 2 * a 1 ∧ b 1 = √3 / 2 * a 0 - a 1 / 2) ∧
      (c 0 = -(a 0) / 2 + √3 / 2 * a 1 ∧ c 1 = -(√3 / 2) * a 0 - a 1 / 2) := by
  have ht : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hid := area_identity 1 (√3) (a 0) (a 1) (b 0) (b 1) (c 0) (c 1) ht
  have na := pow_le_pow_left₀ (norm_nonneg a) ha 2
  have nb := pow_le_pow_left₀ (norm_nonneg b) hb 2
  have nc := pow_le_pow_left₀ (norm_nonneg c) hc 2
  have e2 : (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1) = 3 * √3 / 2 := by
    rw [signedArea] at h; linarith
  have e3 : 9 / 2 * (1 : ℝ) ^ 2 - √3 * (3 * √3 / 2) = 0 := by linear_combination (-3 / 2) * ht
  rw [e2, e3] at hid
  rw [one_pow, norm_sq_plane] at na nb nc
  have p1 := sq_nonneg (a 0 + b 0 + c 0)
  have p2 := sq_nonneg (a 1 + b 1 + c 1)
  have p3 := sq_nonneg (c 0 - a 0 - ((b 0 - a 0) / 2 - √3 / 2 * (b 1 - a 1)))
  have p4 := sq_nonneg (c 1 - a 1 - (√3 / 2 * (b 0 - a 0) + (b 1 - a 1) / 2))
  have q1 : a 0 + b 0 + c 0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have q2 : a 1 + b 1 + c 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have q3 : c 0 - a 0 - ((b 0 - a 0) / 2 - √3 / 2 * (b 1 - a 1)) = 0 :=
    pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have q4 : c 1 - a 1 - (√3 / 2 * (b 0 - a 0) + (b 1 - a 1) / 2) = 0 :=
    pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have one : ∀ x : Plane, x 0 ^ 2 + x 1 ^ 2 = 1 → ‖x‖ = 1 := fun x hx => by
    rw [← norm_sq_plane] at hx
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).mp hx
  refine ⟨one a (by linarith), one b (by linarith), one c (by linarith), ⟨?_, ?_⟩, ?_, ?_⟩
  · linear_combination (1 / 2) * q1 - (1 / 2) * q3 + (√3 / 6) * q2 - (√3 / 6) * q4 +
      (1 / 12) * (a 0 - b 0) * ht
  · linear_combination (1 / 2) * q2 - (1 / 2) * q4 - (√3 / 6) * q1 + (√3 / 6) * q3 +
      (1 / 12) * (a 1 - b 1) * ht
  · linear_combination (1 / 2) * q1 + (1 / 2) * q3 - (√3 / 6) * q2 + (√3 / 6) * q4 -
      (1 / 12) * (a 0 - b 0) * ht
  · linear_combination (1 / 2) * q2 + (1 / 2) * q4 + (√3 / 6) * q1 - (√3 / 6) * q3 -
      (1 / 12) * (a 1 - b 1) * ht

/-- Three points obtained from a unit vector by turning through 120 degrees twice are the
vertices of an equilateral triangle on the circle. -/
lemma equilateral_of_rotation {a b c : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hb0 : b 0 = -(a 0) / 2 - √3 / 2 * a 1) (hb1 : b 1 = √3 / 2 * a 0 - a 1 / 2)
    (hc0 : c 0 = -(a 0) / 2 + √3 / 2 * a 1) (hc1 : c 1 = -(√3 / 2) * a 0 - a 1 / 2) :
    EquilateralOnCircle a b c ∧ EquilateralOnCircle a c b := by
  have ht : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h1 : a 0 ^ 2 + a 1 ^ 2 = 1 := by rw [← norm_sq_plane, ha, one_pow]
  have dab : dist a b ^ 2 = 3 := by
    rw [dist_sq_plane, hb0, hb1]
    linear_combination 3 * h1 + (a 0 ^ 2 + a 1 ^ 2) / 4 * ht
  have dbc : dist b c ^ 2 = 3 := by
    rw [dist_sq_plane, hb0, hb1, hc0, hc1]
    linear_combination 3 * h1 + (a 0 ^ 2 + a 1 ^ 2) * ht
  have dca : dist c a ^ 2 = 3 := by
    rw [dist_sq_plane, hc0, hc1]
    linear_combination 3 * h1 + (a 0 ^ 2 + a 1 ^ 2) / 4 * ht
  have eq : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 = 3 → y ^ 2 = 3 → x = y := fun hx hy h h' =>
    (sq_eq_sq₀ hx hy).mp (h.trans h'.symm)
  have nab : a ≠ b := by rintro rfl; simp at dab
  have nac : a ≠ c := by rintro rfl; simp at dca
  refine ⟨⟨ha, hb, hc, eq dist_nonneg dist_nonneg dab dbc, eq dist_nonneg dist_nonneg dbc dca,
    nab⟩, ⟨ha, hc, hb, ?_, ?_, nac⟩⟩
  · rw [dist_comm a c, dist_comm c b]; exact eq dist_nonneg dist_nonneg dca dbc
  · rw [dist_comm c b, dist_comm b a]; exact eq dist_nonneg dist_nonneg dbc dab

/-- **Theorem 4.1 (maximum-area inscribed triangle)**, the equality case: the area `3√3/4` is
attained exactly by the equilateral triangles on the circle. -/
theorem abs_signedArea_eq_iff {a b c : Plane} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    |signedArea a b c| = 3 * √3 / 4 ↔ EquilateralOnCircle a b c := by
  have ht : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have ht0 : (0 : ℝ) < √3 := by positivity
  constructor
  · intro h
    rcases abs_choice (signedArea a b c) with h' | h' <;> rw [h'] at h
    · obtain ⟨na, nb, nc, ⟨b0, b1⟩, c0, c1⟩ := eq_rotation_of_signedArea_eq ha hb hc h
      exact (equilateral_of_rotation na nb nc b0 b1 c0 c1).1
    · rw [← signedArea_swap] at h
      obtain ⟨na, nc, nb, ⟨c0, c1⟩, b0, b1⟩ := eq_rotation_of_signedArea_eq ha hc hb h
      exact (equilateral_of_rotation na nc nb c0 c1 b0 b1).2
  · rintro ⟨na, nb, nc, h1, h2, hne⟩
    have ea : a 0 ^ 2 + a 1 ^ 2 = 1 := by rw [← norm_sq_plane, na, one_pow]
    have eb : b 0 ^ 2 + b 1 ^ 2 = 1 := by rw [← norm_sq_plane, nb, one_pow]
    have ec : c 0 ^ 2 + c 1 ^ 2 = 1 := by rw [← norm_sq_plane, nc, one_pow]
    have d1 : dist a b ^ 2 = dist b c ^ 2 := by rw [h1]
    have d2 : dist b c ^ 2 = dist c a ^ 2 := by rw [h2]
    have d0 : 0 < dist a b ^ 2 := by have := dist_pos.mpr hne; positivity
    rw [dist_sq_plane] at d0
    rw [dist_sq_plane, dist_sq_plane] at d1 d2
    -- the three inner products are equal; call them `x`
    obtain ⟨x, hx⟩ : ∃ x, x = a 0 * b 0 + a 1 * b 1 := ⟨_, rfl⟩
    have hbc : b 0 * c 0 + b 1 * c 1 = x := by linear_combination (1/2) * d1 - (1/2) * ea +
      (1/2) * ec - hx
    have hca : c 0 * a 0 + c 1 * a 1 = x := by linear_combination (1/2) * d2 - (1/2) * eb +
      (1/2) * ea + hbc
    -- the Gram determinant of three vectors in the plane vanishes
    have gram : (x - 1) ^ 2 * (2 * x + 1) = 0 := by
      have g : (a 0 ^ 2 + a 1 ^ 2) * (b 0 ^ 2 + b 1 ^ 2) * (c 0 ^ 2 + c 1 ^ 2) +
          2 * (a 0 * b 0 + a 1 * b 1) * (b 0 * c 0 + b 1 * c 1) * (c 0 * a 0 + c 1 * a 1) -
          (a 0 ^ 2 + a 1 ^ 2) * (b 0 * c 0 + b 1 * c 1) ^ 2 -
          (b 0 ^ 2 + b 1 ^ 2) * (c 0 * a 0 + c 1 * a 1) ^ 2 -
          (c 0 ^ 2 + c 1 ^ 2) * (a 0 * b 0 + a 1 * b 1) ^ 2 = 0 := by ring
      rw [ea, eb, ec, hbc, hca, ← hx] at g
      linear_combination g
    have hx1 : x - 1 ≠ 0 := by
      intro h0
      have : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 0 := by linear_combination ea + eb - 2 * hx.symm
        - 2 * h0
      linarith
    have hx2 : x = -1 / 2 := by
      have := (mul_eq_zero.mp gram).resolve_left (pow_ne_zero 2 hx1)
      linarith
    have hsq : (signedArea a b c) ^ 2 = (3 * √3 / 4) ^ 2 := by
      have hS : (2 * signedArea a b c) ^ 2 =
          ((a 0 ^ 2 + a 1 ^ 2) + (b 0 ^ 2 + b 1 ^ 2) - 2 * (a 0 * b 0 + a 1 * b 1)) *
          ((a 0 ^ 2 + a 1 ^ 2) + (c 0 ^ 2 + c 1 ^ 2) - 2 * (c 0 * a 0 + c 1 * a 1)) -
          ((b 0 * c 0 + b 1 * c 1) - (a 0 * b 0 + a 1 * b 1) - (c 0 * a 0 + c 1 * a 1) +
            (a 0 ^ 2 + a 1 ^ 2)) ^ 2 := by rw [signedArea]; ring
      rw [ea, eb, ec, hbc, hca, ← hx, hx2] at hS
      linear_combination (1 / 4) * hS - (9 / 16) * ht
    rw [← abs_of_pos (show (0 : ℝ) < 3 * √3 / 4 by positivity)]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq

/-- Every unit vector is `(sin θ, cos θ)` for some angle. -/
lemma exists_pt {a : Plane} (ha : ‖a‖ = 1) : ∃ θ, a = pt θ := by
  have h1 : a 0 ^ 2 + a 1 ^ 2 = 1 := by rw [← norm_sq_plane, ha, one_pow]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨a 1, a 0⟩ := ⟨_, rfl⟩
  have hn : ‖z‖ = 1 := by
    have : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, hz, Complex.normSq_mk]; linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp this
  have hz0 : z ≠ 0 := by rintro rfl; simp at hn
  refine ⟨Complex.arg z, ?_⟩
  ext i
  fin_cases i
  · have h2 := Complex.sin_arg z
    rw [hn, div_one] at h2
    change a 0 = Real.sin (Complex.arg z)
    rw [h2, hz]
  · have h2 := Complex.cos_arg hz0
    rw [hn, div_one] at h2
    change a 1 = Real.cos (Complex.arg z)
    rw [h2, hz]

lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; norm_num

lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]; norm_num

lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_three]

/-- **Theorem 4.1**, the form "at any rotation of this configuration": the equilateral triangles
on the circle are the rotations of the cube roots of unity, in either order. -/
theorem equilateral_iff_rotation {a b c : Plane} :
    EquilateralOnCircle a b c ↔ ∃ θ, a = pt θ ∧
      ((b = pt (θ + 2 * Real.pi / 3) ∧ c = pt (θ + 4 * Real.pi / 3)) ∨
        (b = pt (θ + 4 * Real.pi / 3) ∧ c = pt (θ + 2 * Real.pi / 3))) := by
  have key : ∀ θ, EquilateralOnCircle (pt θ) (pt (θ + 4 * Real.pi / 3))
      (pt (θ + 2 * Real.pi / 3)) ∧ EquilateralOnCircle (pt θ) (pt (θ + 2 * Real.pi / 3))
      (pt (θ + 4 * Real.pi / 3)) := by
    intro θ
    apply equilateral_of_rotation (norm_pt _) (norm_pt _) (norm_pt _) <;>
      simp only [pt_zero, pt_one, mul_div_assoc] <;>
      simp only [← mul_div_assoc, Real.sin_add, Real.cos_add, cos_two_pi_div_three,
        sin_two_pi_div_three, cos_four_pi_div_three, sin_four_pi_div_three] <;> ring
  constructor
  · intro h
    obtain ⟨θ, hθ⟩ := exists_pt h.norm_a
    have hA := (abs_signedArea_eq_iff h.norm_a.le h.norm_b.le h.norm_c.le).mpr h
    refine ⟨θ, hθ, ?_⟩
    have fin : ∀ {x y : Plane}, x 0 = y 0 → x 1 = y 1 → x = y := fun h0 h1 => by
      ext i; fin_cases i <;> assumption
    rcases abs_choice (signedArea a b c) with h' | h' <;> rw [h'] at hA
    · obtain ⟨-, -, -, ⟨b0, b1⟩, c0, c1⟩ :=
        eq_rotation_of_signedArea_eq h.norm_a.le h.norm_b.le h.norm_c.le hA
      right
      constructor <;> apply fin <;>
        simp only [b0, b1, c0, c1, hθ, pt_zero, pt_one, mul_div_assoc] <;>
        simp only [← mul_div_assoc, Real.sin_add, Real.cos_add, cos_two_pi_div_three,
          sin_two_pi_div_three, cos_four_pi_div_three, sin_four_pi_div_three] <;> ring
    · rw [← signedArea_swap] at hA
      obtain ⟨-, -, -, ⟨c0, c1⟩, b0, b1⟩ :=
        eq_rotation_of_signedArea_eq h.norm_a.le h.norm_c.le h.norm_b.le hA
      left
      constructor <;> apply fin <;>
        simp only [b0, b1, c0, c1, hθ, pt_zero, pt_one, mul_div_assoc] <;>
        simp only [← mul_div_assoc, Real.sin_add, Real.cos_add, cos_two_pi_div_three,
          sin_two_pi_div_three, cos_four_pi_div_three, sin_four_pi_div_three] <;> ring
  · rintro ⟨θ, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (key θ).2
    · exact (key θ).1

/-- The optimal centroids `(0, 1)`, `(√3/2, -1/2)`, `(-√3/2, -1/2)` of Theorem 4.1. -/
noncomputable def optimal : Fin 3 → Plane := ![!₂[0, 1], !₂[√3 / 2, -1 / 2], !₂[-(√3 / 2), -1 / 2]]

theorem optimal_eq_pt :
    optimal 0 = pt 0 ∧ optimal 1 = pt (2 * Real.pi / 3) ∧ optimal 2 = pt (4 * Real.pi / 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [optimal, cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three,
      sin_four_pi_div_three]

/-- The bound of Theorem 4.1 is attained at the listed vertices. -/
theorem optimal_equilateral : EquilateralOnCircle (optimal 0) (optimal 1) (optimal 2) := by
  obtain ⟨h0, h1, h2⟩ := optimal_eq_pt
  rw [h0, h1, h2, equilateral_iff_rotation]
  exact ⟨0, rfl, Or.inl (by simp)⟩

/-- **Corollary 4.2 (the wobble bound).** -/
theorem wobble_bound {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) : |(mayer m v π).det| ≤ 3 * √3 / 2 := by
  have h := abs_signedArea_le (norm_centroid_le_one hm hv hπ 0) (norm_centroid_le_one hm hv hπ 1)
    (norm_centroid_le_one hm hv hπ 2)
  rw [mayer, det_eq_two_signedArea, abs_mul, abs_two]
  linarith

/-- **Corollary 4.2 (the wobble bound)**, the equality case. -/
theorem wobble_bound_eq_iff {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) :
    |(mayer m v π).det| = 3 * √3 / 2 ↔
      EquilateralOnCircle (centroid m v π 0) (centroid m v π 1) (centroid m v π 2) := by
  rw [← abs_signedArea_eq_iff (norm_centroid_le_one hm hv hπ 0) (norm_centroid_le_one hm hv hπ 1)
    (norm_centroid_le_one hm hv hπ 2), mayer, det_eq_two_signedArea, abs_mul, abs_two]
  constructor <;> intro h <;> linarith

/-- The step used in the proof of Proposition 6.1: centroids in the disk of radius `r` give
`|det M| ≤ r² · 3√3/2`. -/
theorem abs_det_le_of_radius {r : ℝ} {p : Fin 3 → Plane} (hp : ∀ k, ‖p k‖ ≤ r) :
    |(rows p).det| ≤ r ^ 2 * (3 * √3 / 2) := by
  have h := abs_signedArea_le_of_radius (hp 0) (hp 1) (hp 2)
  rw [det_eq_two_signedArea, abs_mul, abs_two]
  linarith

/-- **Proposition 6.1**, the strict upper bound in general: one group whose points do not all
coincide is enough. -/
theorem wobble_bound_strict {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) {i j : ι} (hij : π i = π j) (hne : v i ≠ v j) :
    |(mayer m v π).det| < 3 * √3 / 2 := by
  refine lt_of_le_of_ne (wobble_bound hm hv hπ) fun h => ?_
  have h' := (wobble_bound_eq_iff hm hv hπ).mp h
  have hall : ∀ k, ‖centroid m v π k‖ = 1 := by
    intro k; fin_cases k
    exacts [h'.norm_a, h'.norm_b, h'.norm_c]
  exact hne ((norm_centroid_eq_one_iff hm hv hπ (π j)).mp (hall _) i (by simp [hij]) j (by simp))

/-- The wobble ratio `ρ(π)` of Remark 6.1. -/
noncomputable def wobbleRatio (m : ℕ) (v : ι → Plane) (π : ι → Fin 3) : ℝ :=
  |(mayer m v π).det| / (3 * √3 / 2)

theorem wobbleRatio_mem {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) :
    0 ≤ wobbleRatio m v π ∧ wobbleRatio m v π ≤ 1 := by
  refine ⟨by rw [wobbleRatio]; positivity, ?_⟩
  rw [wobbleRatio, div_le_one (by positivity)]
  exact wobble_bound hm hv hπ

theorem wobbleRatio_eq_one_iff {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) :
    wobbleRatio m v π = 1 ↔
      EquilateralOnCircle (centroid m v π 0) (centroid m v π 1) (centroid m v π 2) := by
  rw [wobbleRatio, div_eq_one_iff_eq (by positivity), wobble_bound_eq_iff hm hv hπ]

end MayerWobble
