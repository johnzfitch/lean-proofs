/-
Section 5 of "The Wobble Bound for Mayer Partitions", with the remark after Theorem 5.1 and the
condition-number bound of Remark 8.1: the Gram matrix, singular values and condition number at the
optimum, `κ ≥ √2` for every partition with its equality case, and `κ ≤ √(128/27) / ρ`.
-/
import MayerWobble.Basic
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace

namespace MayerWobble

open Finset

/-- The singular values of a real `3 × 3` matrix, largest first (Mathlib's
`LinearMap.singularValues` for the Euclidean norms). -/
noncomputable def sv (M : Matrix (Fin 3) (Fin 3) ℝ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin M).singularValues i

/-- The condition number `σ₁ / σ₃`. For a singular matrix Lean's division by zero makes this `0`,
so the statements below assume `det M ≠ 0`. -/
noncomputable def condNumber (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := sv M 0 / sv M 2

lemma det_toEuclideanLin (A : Matrix (Fin 3) (Fin 3) ℝ) :
    LinearMap.det (Matrix.toEuclideanLin A) = A.det := by
  change LinearMap.det (Matrix.toLpLin 2 2 A) = _
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]

/-- What is used about the singular values: they are ordered and nonnegative, their squares add up
to the sum of the squares of the entries and multiply to `det²`, and the squared length of each
column lies between the smallest and the largest square. -/
lemma sv_facts (M : Matrix (Fin 3) (Fin 3) ℝ) :
    sv M 1 ≤ sv M 0 ∧ sv M 2 ≤ sv M 1 ∧ 0 ≤ sv M 2 ∧
      sv M 0 ^ 2 + sv M 1 ^ 2 + sv M 2 ^ 2 = ∑ j, ∑ i, M i j ^ 2 ∧
      sv M 0 ^ 2 * sv M 1 ^ 2 * sv M 2 ^ 2 = M.det ^ 2 ∧
      ∀ j, ∑ i, M i j ^ 2 ≤ sv M 0 ^ 2 ∧ sv M 2 ^ 2 ≤ ∑ i, M i j ^ 2 := by
  set T := Matrix.toEuclideanLin M with hT
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hsym := T.isSymmetric_adjoint_comp_self
  have sq : ∀ i : Fin 3, sv M i ^ 2 = hsym.eigenvalues hn i := fun i => T.sq_singularValues_fin hn i
  have s0 : sv M 0 ^ 2 = hsym.eigenvalues hn 0 := sq 0
  have s1 : sv M 1 ^ 2 = hsym.eigenvalues hn 1 := sq 1
  have s2 : sv M 2 ^ 2 = hsym.eigenvalues hn 2 := sq 2
  -- the squared length of column `j` is `⟪T*T e_j, e_j⟫`
  have col : ∀ j, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j)
      ((LinearMap.adjoint T ∘ₗ T) (EuclideanSpace.basisFun (Fin 3) ℝ j)) = ∑ i, M i j ^ 2 := by
    intro j
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun i _ => ?_
    simp [hT, Matrix.toLpLin_apply]
  refine ⟨T.singularValues_antitone (by norm_num), T.singularValues_antitone (by norm_num),
    T.singularValues_nonneg 2, ?_, ?_, ?_⟩
  · rw [s0, s1, s2, ← Fin.sum_univ_three (fun i => hsym.eigenvalues hn i),
      ← hsym.re_trace_eq_sum_eigenvalues hn,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp only [RCLike.re_to_real]
    exact sum_congr rfl fun j _ => col j
  · have hdet : LinearMap.det T = M.det := by
      rw [hT, det_toEuclideanLin]
    have hdet' : LinearMap.det (LinearMap.adjoint T) = M.det := by
      rw [hT, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, det_toEuclideanLin,
        Matrix.det_conjTranspose, star_trivial]
    have h := hsym.det_eq_prod_eigenvalues hn
    rw [LinearMap.det_comp, hdet, hdet', Fin.prod_univ_three] at h
    rw [s0, s1, s2]
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [← h, _root_.sq]
  · intro j
    set b := hsym.eigenvectorBasis hn
    set e := EuclideanSpace.basisFun (Fin 3) ℝ j with he
    have h1 : ∑ i, inner ℝ e (b i) * inner ℝ (b i) e = 1 := by
      rw [b.sum_inner_mul_inner, real_inner_self_eq_norm_sq, he]; simp
    have h2 : ∑ i, hsym.eigenvalues hn i * (inner ℝ e (b i) * inner ℝ (b i) e) =
        ∑ i, M i j ^ 2 := by
      rw [← col j, ← b.sum_inner_mul_inner]
      refine sum_congr rfl fun i _ => ?_
      have : inner ℝ (b i) ((LinearMap.adjoint T ∘ₗ T) e) =
          hsym.eigenvalues hn i * inner ℝ (b i) e := by
        rw [← hsym, hsym.apply_eigenvectorBasis hn i, inner_smul_left]
        simp [b]
      rw [this]; ring
    have h3 : ∀ i, 0 ≤ inner ℝ e (b i) * inner ℝ (b i) e := fun i => by
      rw [real_inner_comm]; exact mul_self_nonneg _
    have anti := hsym.eigenvalues_antitone hn
    constructor
    · rw [s0, ← h2, ← mul_one (hsym.eigenvalues hn 0), ← h1, mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (anti (Fin.zero_le i)) (h3 i)
    · rw [s2, ← h2, ← mul_one (hsym.eigenvalues hn 2), ← h1, mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (anti (Fin.le_last i)) (h3 i)

/-! ### Theorem 5.1 -/

/-- **Theorem 5.1**, the Gram matrix at the optimum. -/
theorem gram_optimal :
    (rows optimal).transpose * rows optimal = Matrix.diagonal ![3, 3/2, 3/2] := by
  have ht : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [rows, optimal] <;> nlinarith [ht]

/-- The arithmetic behind the extremal case. If `l₀ ≥ l₁ ≥ l₂ ≥ 0`, `l₀ ≥ 3` and the sum is at most
`6`, then `l₀ l₁ l₂ ≤ 27/4`, with equality only at `(3, 3/2, 3/2)`. -/
lemma eq_of_prod_ge {l0 l1 l2 : ℝ} (h0 : 3 ≤ l0) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2)
    (hs : l0 + l1 + l2 ≤ 6) (hp : 27 / 4 ≤ l0 * l1 * l2) : l0 = 3 ∧ l1 = 3 / 2 ∧ l2 = 3 / 2 := by
  have a1 : 0 ≤ (l0 - 3) * (9 * l0 - 9 - l0 ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  have a2 : 0 ≤ l0 * ((6 - l0) ^ 2 - (l1 + l2) ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  have a3 : 0 ≤ l0 * (l1 - l2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have id : (l0 - 3) * (9 * l0 - 9 - l0 ^ 2) + l0 * ((6 - l0) ^ 2 - (l1 + l2) ^ 2) +
      l0 * (l1 - l2) ^ 2 = 27 - 4 * (l0 * l1 * l2) := by ring
  have b1 : (l0 - 3) * (9 * l0 - 9 - l0 ^ 2) = 0 := by linarith
  have b2 : l0 * ((6 - l0) ^ 2 - (l1 + l2) ^ 2) = 0 := by linarith
  have b3 : l0 * (l1 - l2) ^ 2 = 0 := by linarith
  have c1 : l0 = 3 := by
    rcases mul_eq_zero.mp b1 with h | h
    · linarith
    · nlinarith
  subst c1
  have c3 : l1 = l2 := by
    have := (mul_eq_zero.mp b3).resolve_left (by norm_num)
    linarith [pow_eq_zero_iff (two_ne_zero) |>.mp this]
  subst c3
  have c2 := (mul_eq_zero.mp b2).resolve_left (by norm_num)
  have : l1 = 3 / 2 := by nlinarith
  exact ⟨rfl, this, this⟩

lemma sum_col_zero (p : Fin 3 → Plane) : ∑ i, rows p i 0 ^ 2 = 3 := by
  simp [rows]

lemma sum_cols (p : Fin 3 → Plane) :
    ∑ i, rows p i 1 ^ 2 + ∑ i, rows p i 2 ^ 2 = ∑ k, ‖p k‖ ^ 2 := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [norm_sq_plane]; simp [rows]

/-- At an equilateral triangle on the circle the singular values are `√3, √(3/2), √(3/2)`. -/
theorem sv_of_equilateral {p : Fin 3 → Plane} (h : EquilateralOnCircle (p 0) (p 1) (p 2)) :
    sv (rows p) 0 = √3 ∧ sv (rows p) 1 = √(3 / 2) ∧ sv (rows p) 2 = √(3 / 2) := by
  obtain ⟨o1, o2, o3, hsum, hprod, hcol⟩ := sv_facts (rows p)
  have hd : (rows p).det ^ 2 = 27 / 4 := by
    have h1 := (abs_signedArea_eq_iff h.norm_a.le h.norm_b.le h.norm_c.le).mpr h
    have ht : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    rw [det_eq_two_signedArea, mul_pow, ← sq_abs (signedArea _ _ _), h1]
    linear_combination (9 / 4) * ht
  rw [Fin.sum_univ_three, sum_col_zero, add_assoc (3 : ℝ), sum_cols, Fin.sum_univ_three, h.norm_a,
    h.norm_b, h.norm_c] at hsum
  have hsum' : sv (rows p) 0 ^ 2 + sv (rows p) 1 ^ 2 + sv (rows p) 2 ^ 2 ≤ 6 := by linarith
  have hc := (hcol 0).1
  rw [sum_col_zero] at hc
  obtain ⟨e0, e1, e2⟩ := eq_of_prod_ge hc (sq_nonneg _) (sq_nonneg _) hsum'
    (by rw [hprod, hd])
  refine ⟨?_, ?_, ?_⟩
  · rw [← e0, Real.sqrt_sq (o3.trans (o2.trans o1))]
  · rw [← e1, Real.sqrt_sq (o3.trans o2)]
  · rw [← e2, Real.sqrt_sq o3]

/-- **Theorem 5.1**, the singular values at the optimum. -/
theorem sv_optimal : sv (rows optimal) 0 = √3 ∧ sv (rows optimal) 1 = √(3 / 2) ∧
    sv (rows optimal) 2 = √(3 / 2) := sv_of_equilateral optimal_equilateral

/-- The condition number at any equilateral triangle on the circle. -/
theorem condNumber_of_equilateral {p : Fin 3 → Plane}
    (h : EquilateralOnCircle (p 0) (p 1) (p 2)) : condNumber (rows p) = √2 := by
  obtain ⟨h0, -, h2⟩ := sv_of_equilateral h
  rw [condNumber, h0, h2, ← Real.sqrt_div (by norm_num)]
  norm_num

/-- **Theorem 5.1**, the condition number at the optimum. -/
theorem condNumber_optimal : condNumber (rows optimal) = √2 :=
  condNumber_of_equilateral optimal_equilateral

/-- **Theorem 5.1**, the determinant cross-check. -/
theorem abs_det_optimal : |(rows optimal).det| = 3 * √3 / 2 := by
  have h := optimal_equilateral
  have h1 := (abs_signedArea_eq_iff h.norm_a.le h.norm_b.le h.norm_c.le).mpr h
  rw [det_eq_two_signedArea, abs_mul, abs_two, h1]
  ring

/-! ### The remark after Theorem 5.1: `κ ≥ √2` -/

lemma sv_pos {M : Matrix (Fin 3) (Fin 3) ℝ} (h : M.det ≠ 0) : 0 < sv M 2 := by
  obtain ⟨-, -, o3, -, hprod, -⟩ := sv_facts M
  refine lt_of_le_of_ne o3 fun h0 => h ?_
  rw [← h0] at hprod
  have : M.det ^ 2 = 0 := by rw [← hprod]; ring
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

lemma sv_two_sq_le {p : Fin 3 → Plane} (hp : ∀ k, ‖p k‖ ≤ 1) : sv (rows p) 2 ^ 2 ≤ 3 / 2 := by
  obtain ⟨-, -, -, -, -, hcol⟩ := sv_facts (rows p)
  have h1 := (hcol 1).2
  have h2 := (hcol 2).2
  have h3 := sum_cols p
  rw [Fin.sum_univ_three (fun k => ‖p k‖ ^ 2)] at h3
  have q := fun k => pow_le_one₀ (n := 2) (norm_nonneg (p k)) (hp k)
  linarith [q 0, q 1, q 2]

/-- **Remark after Theorem 5.1.** No partition has condition number below `√2`. -/
theorem sqrt_two_le_condNumber {p : Fin 3 → Plane} (hp : ∀ k, ‖p k‖ ≤ 1)
    (hd : (rows p).det ≠ 0) : √2 ≤ condNumber (rows p) := by
  obtain ⟨o1, o2, o3, -, -, hcol⟩ := sv_facts (rows p)
  have hpos := sv_pos hd
  have h0 := (hcol 0).1
  rw [sum_col_zero] at h0
  have h2 := sv_two_sq_le hp
  have hc : 0 ≤ condNumber (rows p) := div_nonneg (o3.trans (o2.trans o1)) o3
  rw [Real.sqrt_le_left hc, condNumber, div_pow, le_div_iff₀ (by positivity)]
  linarith

/-- **Remark after Theorem 5.1**, the equality case: `κ = √2` exactly when the centroids form an
equilateral triangle on the circle. -/
theorem condNumber_eq_sqrt_two_iff {p : Fin 3 → Plane} (hp : ∀ k, ‖p k‖ ≤ 1)
    (hd : (rows p).det ≠ 0) :
    condNumber (rows p) = √2 ↔ EquilateralOnCircle (p 0) (p 1) (p 2) := by
  refine ⟨fun h => ?_, condNumber_of_equilateral⟩
  obtain ⟨o1, o2, o3, hsum, hprod, hcol⟩ := sv_facts (rows p)
  have hpos := sv_pos hd
  have h0 := (hcol 0).1
  rw [sum_col_zero] at h0
  have h2 := sv_two_sq_le hp
  have hr : sv (rows p) 0 ^ 2 = 2 * sv (rows p) 2 ^ 2 := by
    have : condNumber (rows p) ^ 2 = 2 := by rw [h, Real.sq_sqrt (by norm_num)]
    rw [condNumber, div_pow, div_eq_iff (by positivity)] at this
    exact this
  have e0 : sv (rows p) 0 ^ 2 = 3 := by linarith
  have e2 : sv (rows p) 2 ^ 2 = 3 / 2 := by linarith
  have h1 := (hcol 1).2
  have h1' := (hcol 2).2
  have h3 := sum_cols p
  rw [Fin.sum_univ_three (fun k => ‖p k‖ ^ 2)] at h3
  have q := fun k => pow_le_one₀ (n := 2) (norm_nonneg (p k)) (hp k)
  rw [Fin.sum_univ_three, sum_col_zero] at hsum
  have e1 : sv (rows p) 1 ^ 2 = 3 / 2 := by linarith [q 0, q 1, q 2]
  rw [e0, e1, e2] at hprod
  rw [← abs_signedArea_eq_iff (hp 0) (hp 1) (hp 2)]
  have ht : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [det_eq_two_signedArea] at hprod
  rw [← abs_of_pos (show (0 : ℝ) < 3 * √3 / 4 by positivity)]
  refine (sq_eq_sq_iff_abs_eq_abs _ _).mp ?_
  linear_combination (-1 / 4) * hprod - (9 / 16) * ht

/-- **Remark 8.1**: the wobble ratio controls the condition number, `κ ≤ √(128/27) / ρ`. -/
theorem condNumber_le_div_ratio {p : Fin 3 → Plane} (hp : ∀ k, ‖p k‖ ≤ 1)
    (hd : (rows p).det ≠ 0) :
    condNumber (rows p) ≤ √(128 / 27) / (|(rows p).det| / (3 * √3 / 2)) := by
  obtain ⟨o1, o2, o3, hsum, hprod, -⟩ := sv_facts (rows p)
  have hpos := sv_pos hd
  have hρ : 0 < |(rows p).det| / (3 * √3 / 2) := div_pos (abs_pos.mpr hd) (by positivity)
  have ht : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3 := sum_cols p
  rw [Fin.sum_univ_three (fun k => ‖p k‖ ^ 2)] at h3
  have q := fun k => pow_le_one₀ (n := 2) (norm_nonneg (p k)) (hp k)
  rw [Fin.sum_univ_three, sum_col_zero] at hsum
  set l0 := sv (rows p) 0 ^ 2
  set l1 := sv (rows p) 1 ^ 2
  set l2 := sv (rows p) 2 ^ 2
  have p2 : 0 < l2 := by positivity
  have p1 : 0 ≤ l1 := sq_nonneg _
  have p0 : 0 ≤ l0 := sq_nonneg _
  have hs : l0 + l1 ≤ 6 := by linarith [q 0, q 1, q 2]
  have key : l0 ^ 2 * l1 ≤ 32 := by
    have a : l0 ^ 2 * l1 ≤ l0 ^ 2 * (6 - l0) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have b : 0 ≤ (l0 - 4) ^ 2 * (l0 + 2) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith [show (l0 - 4) ^ 2 * (l0 + 2) = 32 - l0 ^ 2 * (6 - l0) by ring]
  rw [le_div_iff₀ hρ]
  refine Real.le_sqrt_of_sq_le ?_
  have e : (condNumber (rows p) * (|(rows p).det| / (3 * √3 / 2))) ^ 2 =
      4 / 27 * (l0 ^ 2 * l1) := by
    rw [mul_pow, div_pow, sq_abs, ← hprod, condNumber, div_pow,
      show (3 * √3 / 2) ^ 2 = (27 / 4 : ℝ) by linear_combination (9 / 4) * ht]
    change l0 / l2 * (l0 * l1 * l2 / (27 / 4)) = _
    field_simp
  rw [e]
  linarith

end MayerWobble
