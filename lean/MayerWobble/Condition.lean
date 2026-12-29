/-
The condition numbers of Remark 8.1 of "The Wobble Bound for Mayer Partitions": `κ(M) ≈ 2.90` for
Mayer's partition, the gap `κ(M) - √2 ≈ 1.49`, the bound `4.03`, and `κ(A) ≈ 2.08` for all 27 rows.

The squares of the singular values of an `N × 3` matrix `A` are the roots of the cubic
`det (x - AᵀA)`. For the tabulated values this cubic has rational coefficients, and its sign at
four rational points gives the largest and the smallest root to five digits. The points of the
circle differ from the tabulated points by at most `5 · 10⁻⁵`, and the largest and the smallest
singular value change by at most the norm of the change of the matrix.
-/
import MayerWobble.Spectral
import MayerWobble.Data

namespace MayerWobble

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### Singular values of a matrix with three columns -/

/-- The singular values of a real matrix with three columns, largest first (Mathlib's
`LinearMap.singularValues` for the Euclidean norms). For a `3 × 3` matrix this is `sv`. -/
noncomputable def svN (A : Matrix ι (Fin 3) ℝ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues i

/-- The condition number `σ₁ / σ₃` of a real matrix with three columns. For a `3 × 3` matrix this is
`condNumber`. -/
noncomputable def condN (A : Matrix ι (Fin 3) ℝ) : ℝ := svN A 0 / svN A 2

theorem svN_eq_sv (M : Matrix (Fin 3) (Fin 3) ℝ) : svN M = sv M := rfl

theorem condN_eq_condNumber (M : Matrix (Fin 3) (Fin 3) ℝ) : condN M = condNumber M := rfl

lemma adjoint_comp_toEuclideanLin (A : Matrix ι (Fin 3) ℝ) :
    LinearMap.adjoint (Matrix.toEuclideanLin A) ∘ₗ Matrix.toEuclideanLin A =
      Matrix.toEuclideanLin (A.transpose * A) := by
  classical
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.toLpLin_mul 2 2 2 _ _).symm

/-- The squares of the singular values are the roots of `det (x - AᵀA)`. -/
theorem prod_sub_svN_sq (A : Matrix ι (Fin 3) ℝ) (x : ℝ) :
    (x - svN A 0 ^ 2) * (x - svN A 1 ^ 2) * (x - svN A 2 ^ 2) =
      (Matrix.scalar (Fin 3) x - A.transpose * A).det := by
  set T := Matrix.toEuclideanLin A with hT
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hsym := T.isSymmetric_adjoint_comp_self
  have sq : ∀ i : Fin 3, svN A i ^ 2 = hsym.eigenvalues hn i :=
    fun i => T.sq_singularValues_fin hn i
  have h0 : svN A 0 ^ 2 = hsym.eigenvalues hn 0 := sq 0
  have h1 : svN A 1 ^ 2 = hsym.eigenvalues hn 1 := sq 1
  have h2 : svN A 2 ^ 2 = hsym.eigenvalues hn 2 := sq 2
  have h := hsym.charpoly_eq hn
  have h' : (LinearMap.adjoint T ∘ₗ T).charpoly = (A.transpose * A).charpoly := by
    rw [hT, adjoint_comp_toEuclideanLin]
    change (Matrix.toLpLin 2 2 _).charpoly = _
    rw [Matrix.toLpLin_eq_toLin]
    exact Matrix.charpoly_toLin _ _
  rw [h', Fin.prod_univ_three] at h
  have := congrArg (Polynomial.eval x) h
  rw [Matrix.eval_charpoly] at this
  rw [this, h0, h1, h2]
  simp

lemma svN_order (A : Matrix ι (Fin 3) ℝ) :
    svN A 1 ≤ svN A 0 ∧ svN A 2 ≤ svN A 1 ∧ 0 ≤ svN A 2 :=
  ⟨(Matrix.toEuclideanLin A).singularValues_antitone (by norm_num),
    (Matrix.toEuclideanLin A).singularValues_antitone (by norm_num),
    (Matrix.toEuclideanLin A).singularValues_nonneg 2⟩

/-- The largest and the smallest singular value are the extreme values of `‖Ax‖ / ‖x‖`, and both
are attained. -/
lemma svN_extreme (A : Matrix ι (Fin 3) ℝ) :
    (∀ x, svN A 2 * ‖x‖ ≤ ‖Matrix.toEuclideanLin A x‖ ∧
      ‖Matrix.toEuclideanLin A x‖ ≤ svN A 0 * ‖x‖) ∧
    (∃ x, ‖x‖ = 1 ∧ ‖Matrix.toEuclideanLin A x‖ = svN A 0) ∧
    ∃ x, ‖x‖ = 1 ∧ ‖Matrix.toEuclideanLin A x‖ = svN A 2 := by
  set T := Matrix.toEuclideanLin A with hT
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hsym := T.isSymmetric_adjoint_comp_self
  have sq : ∀ i : Fin 3, svN A i ^ 2 = hsym.eigenvalues hn i :=
    fun i => T.sq_singularValues_fin hn i
  have h0 : svN A 0 ^ 2 = hsym.eigenvalues hn 0 := sq 0
  have h2 : svN A 2 ^ 2 = hsym.eigenvalues hn 2 := sq 2
  obtain ⟨o1, o2, o3⟩ := svN_order A
  set b := hsym.eigenvectorBasis hn with hb
  have key : ∀ x, ‖T x‖ ^ 2 = ∑ i, hsym.eigenvalues hn i * inner ℝ (b i) x ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← LinearMap.comp_apply, ← b.sum_inner_mul_inner]
    refine sum_congr rfl fun i _ => ?_
    have : inner ℝ (b i) ((LinearMap.adjoint T ∘ₗ T) x) =
        hsym.eigenvalues hn i * inner ℝ (b i) x := by
      rw [← hsym, hsym.apply_eigenvectorBasis hn i, inner_smul_left]
      simp [b]
    rw [this, real_inner_comm]
    ring
  have nrm : ∀ x, ‖x‖ ^ 2 = ∑ i, inner ℝ (b i) x ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm]; ring
  have anti := hsym.eigenvalues_antitone hn
  have eig : ∀ i, ‖T (b i)‖ ^ 2 = hsym.eigenvalues hn i := by
    intro i
    rw [key, sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    · intro j _ hj
      rw [b.orthonormal.2 hj]; ring
    · simp
  refine ⟨fun x => ⟨?_, ?_⟩, ⟨b 0, b.orthonormal.1 0, ?_⟩, ⟨b 2, b.orthonormal.1 2, ?_⟩⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, key, nrm, h2, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (anti (Fin.le_last i)) (sq_nonneg _)
  · refine le_of_sq_le_sq ?_ (mul_nonneg (o3.trans (o2.trans o1)) (norm_nonneg _))
    rw [mul_pow, key, nrm, h0, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (anti (Fin.zero_le i)) (sq_nonneg _)
  · rw [← Real.sqrt_sq (norm_nonneg (T (b 0))), eig, ← h0,
      Real.sqrt_sq (o3.trans (o2.trans o1))]
  · rw [← Real.sqrt_sq (norm_nonneg (T (b 2))), eig, ← h2, Real.sqrt_sq o3]

/-- The largest and the smallest singular value change by at most `δ` when the matrix changes by an
operator of norm at most `δ`. -/
lemma svN_le_add {A B : Matrix ι (Fin 3) ℝ} {δ : ℝ}
    (h : ∀ x, ‖Matrix.toEuclideanLin A x - Matrix.toEuclideanLin B x‖ ≤ δ * ‖x‖) :
    svN A 0 ≤ svN B 0 + δ ∧ svN A 2 ≤ svN B 2 + δ := by
  obtain ⟨hA, ⟨x, hx, hx0⟩, -⟩ := svN_extreme A
  obtain ⟨hB, -, ⟨y, hy, hy0⟩⟩ := svN_extreme B
  have t : ∀ z, ‖Matrix.toEuclideanLin A z‖ ≤ ‖Matrix.toEuclideanLin B z‖ + δ * ‖z‖ := fun z => by
    have := norm_le_insert' (Matrix.toEuclideanLin A z) (Matrix.toEuclideanLin B z)
    linarith [h z]
  constructor
  · have h1 := t x
    have h2 := (hB x).2
    rw [hx] at h1 h2
    linarith
  · have h1 := t y
    have h2 := (hA y).1
    rw [hy] at h1 h2
    linarith

/-- A cubic with the roots `a ≥ b ≥ c` that is negative at `l`, positive at `u`, negative at `l'`
and positive at `u'`, where `l < u < l' < u'`, has `l < c < u` and `l' < a < u'`. -/
lemma roots_between {a b c l u l' u' : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (h1 : l < u) (h2 : u < l')
    (h3 : l' < u') (s1 : (l - a) * (l - b) * (l - c) < 0) (s2 : 0 < (u - a) * (u - b) * (u - c))
    (s3 : (l' - a) * (l' - b) * (l' - c) < 0) (s4 : 0 < (u' - a) * (u' - b) * (u' - c)) :
    (l < c ∧ c < u) ∧ l' < a ∧ a < u' := by
  have top : ∀ x, a ≤ x → 0 ≤ (x - a) * (x - b) * (x - c) := fun x hx =>
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have mid : ∀ x, b ≤ x → x ≤ a → (x - a) * (x - b) * (x - c) ≤ 0 := fun x hx hx' =>
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)
  have low : ∀ x, c ≤ x → x ≤ b → 0 ≤ (x - a) * (x - b) * (x - c) := fun x hx hx' =>
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)
  have bot : ∀ x, x ≤ c → (x - a) * (x - b) * (x - c) ≤ 0 := fun x hx =>
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)
  have e1 : l' < a := lt_of_not_ge fun h => absurd s3 (not_lt.mpr (top l' h))
  have e2 : u < b := lt_of_not_ge fun h => absurd s2 (not_lt.mpr (mid u h (by linarith)))
  have e3 : c < u := lt_of_not_ge fun h => absurd s2 (not_lt.mpr (bot u h))
  have e4 : l < c := lt_of_not_ge fun h => absurd s1 (not_lt.mpr (low l h (by linarith)))
  have e5 : b < l' := lt_of_not_ge fun h => absurd s3 (not_lt.mpr (low l' (by linarith) h))
  exact ⟨⟨e4, e3⟩, e1, lt_of_not_ge fun h => absurd s4 (not_lt.mpr (mid u' (by linarith) h))⟩

/-- The cubic of a matrix with rows `(1, s_i, c_i)`. -/
lemma det_scalar_sub_gram (v : ι → Plane) (x : ℝ) :
    (Matrix.scalar (Fin 3) x - (observation v).transpose * observation v).det =
      (x - Fintype.card ι) * ((x - ∑ i, v i 0 * v i 0) * (x - ∑ i, v i 1 * v i 1) -
        (∑ i, v i 0 * v i 1) ^ 2) - (∑ i, v i 0) ^ 2 * (x - ∑ i, v i 1 * v i 1) -
      (∑ i, v i 1) ^ 2 * (x - ∑ i, v i 0 * v i 0) -
      2 * (∑ i, v i 0) * (∑ i, v i 1) * ∑ i, v i 0 * v i 1 := by
  have e : ∑ i, v i 1 * v i 0 = ∑ i, v i 0 * v i 1 := sum_congr rfl fun i _ => mul_comm _ _
  rw [Matrix.det_fin_three]
  simp [observation, Matrix.mul_apply, e]
  ring

/-- From bounds on the squares of `σ₁` and `σ₃` to bounds on `σ₁` and `σ₃`. -/
lemma svN_bounds_of_sq (A : Matrix ι (Fin 3) ℝ) {l u l' u' p q p' q' : ℝ}
    (h : (l < svN A 2 ^ 2 ∧ svN A 2 ^ 2 < u) ∧ l' < svN A 0 ^ 2 ∧ svN A 0 ^ 2 < u')
    (hp : p ^ 2 ≤ l) (hq : u ≤ q ^ 2) (hp' : p' ^ 2 ≤ l') (hq' : u' ≤ q' ^ 2)
    (q0 : 0 ≤ q) (q0' : 0 ≤ q') :
    (p < svN A 2 ∧ svN A 2 < q) ∧ p' < svN A 0 ∧ svN A 0 < q' := by
  obtain ⟨o1, o2, o3⟩ := svN_order A
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨⟨lt_of_pow_lt_pow_left₀ 2 o3 (by linarith), lt_of_pow_lt_pow_left₀ 2 q0 (by linarith)⟩,
    lt_of_pow_lt_pow_left₀ 2 (o3.trans (o2.trans o1)) (by linarith),
    lt_of_pow_lt_pow_left₀ 2 q0' (by linarith)⟩

/-! ### The tabulated values -/

lemma centroid_table (k : Fin 3) :
    centroid 9 tablePt mayerPartition k 0 = ![84987, -61404, 27977] k / 90000 ∧
      centroid 9 tablePt mayerPartition k 1 = ![7932, -17443, -79649] k / 90000 := by
  have h := gsum_table mayerPartition k
  have hS : ∀ k, sumZ S mayerPartition k = ![84987, -61404, 27977] k := by decide +kernel
  have hC : ∀ k, sumZ C mayerPartition k = ![7932, -17443, -79649] k := by decide +kernel
  have e : centroid 9 tablePt mayerPartition k =
      (1 / ((9 : ℕ) : ℝ)) • gsum tablePt mayerPartition k := rfl
  rw [e, PiLp.smul_apply, PiLp.smul_apply, h.1, h.2, hS, hC]
  constructor <;> fin_cases k <;> norm_num

/-- The norms of the three centroids: `0.948`, `0.709` and `0.938`, from the tabulated values. -/
theorem norm_centroid_table :
    (0.9484 < ‖centroid 9 tablePt mayerPartition 0‖ ∧
      ‖centroid 9 tablePt mayerPartition 0‖ < 0.9485) ∧
    (0.7092 < ‖centroid 9 tablePt mayerPartition 1‖ ∧
      ‖centroid 9 tablePt mayerPartition 1‖ < 0.7093) ∧
    0.9379 < ‖centroid 9 tablePt mayerPartition 2‖ ∧
      ‖centroid 9 tablePt mayerPartition 2‖ < 0.9380 := by
  have h := fun k => norm_sq_plane (centroid 9 tablePt mayerPartition k)
  simp only [(centroid_table _).1, (centroid_table _).2] at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num at h0 h1 h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    refine lt_of_pow_lt_pow_left₀ 2 (by first | exact norm_nonneg _ | norm_num) ?_ <;>
    first | rw [h0] | rw [h1] | rw [h2]
  all_goals norm_num

lemma svN_table_M :
    (0.64793 < svN (mayer 9 tablePt mayerPartition) 2 ∧
      svN (mayer 9 tablePt mayerPartition) 2 < 0.64795) ∧
    1.87965 < svN (mayer 9 tablePt mayerPartition) 0 ∧
      svN (mayer 9 tablePt mayerPartition) 0 < 1.87966 := by
  set A := mayer 9 tablePt mayerPartition with hA
  obtain ⟨o1, o2, o3⟩ := svN_order A
  have hc : ∀ x, (x - svN A 0 ^ 2) * (x - svN A 1 ^ 2) * (x - svN A 2 ^ 2) = _ := fun x =>
    (prod_sub_svN_sq A x).trans (det_scalar_sub_gram (centroid 9 tablePt mayerPartition) x)
  simp only [Fin.sum_univ_three, (centroid_table _).1, (centroid_table _).2] at hc
  refine svN_bounds_of_sq A (l := 0.41982) (u := 0.41983) (l' := 3.53309) (u' := 3.53310)
    (roots_between (pow_le_pow_left₀ (o3.trans o2) o1 2) (pow_le_pow_left₀ o3 o2 2)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hc]; norm_num
  · rw [hc]; norm_num
  · rw [hc]; norm_num
  · rw [hc]; norm_num
  all_goals norm_num

/-- The sums over the 27 rows that make up `AᵀA`, times `10⁴` and `10⁸`. -/
lemma gram_table_sums :
    ∑ i, S i = 51560 ∧ ∑ i, C i = -89160 ∧ ∑ i, S i * S i = 1476626494 ∧
      ∑ i, C i * C i = 1223378684 ∧ ∑ i, S i * C i = -43886942 := by decide +kernel

lemma svN_table_A :
    (2.74297 < svN (observation tablePt) 2 ∧ svN (observation tablePt) 2 < 2.74298) ∧
    5.70338 < svN (observation tablePt) 0 ∧ svN (observation tablePt) 0 < 5.70339 := by
  set A := observation tablePt with hA
  obtain ⟨o1, o2, o3⟩ := svN_order A
  obtain ⟨g1, g2, g3, g4, g5⟩ := gram_table_sums
  have r1 : ∑ i, tablePt i 0 = 51560 / 10 ^ 4 := by
    have := congrArg (Int.cast (R := ℝ)) g1
    push_cast at this
    rw [← this, sum_div]
    exact sum_congr rfl fun i _ => by simp [tablePt]; norm_num
  have r2 : ∑ i, tablePt i 1 = -89160 / 10 ^ 4 := by
    have := congrArg (Int.cast (R := ℝ)) g2
    push_cast at this
    rw [← this, sum_div]
    exact sum_congr rfl fun i _ => by simp [tablePt]; norm_num
  have r3 : ∑ i, tablePt i 0 * tablePt i 0 = 1476626494 / 10 ^ 8 := by
    have := congrArg (Int.cast (R := ℝ)) g3
    push_cast at this
    rw [← this, sum_div]
    exact sum_congr rfl fun i _ => by simp [tablePt]; ring
  have r4 : ∑ i, tablePt i 1 * tablePt i 1 = 1223378684 / 10 ^ 8 := by
    have := congrArg (Int.cast (R := ℝ)) g4
    push_cast at this
    rw [← this, sum_div]
    exact sum_congr rfl fun i _ => by simp [tablePt]; ring
  have r5 : ∑ i, tablePt i 0 * tablePt i 1 = -43886942 / 10 ^ 8 := by
    have := congrArg (Int.cast (R := ℝ)) g5
    push_cast at this
    rw [← this, sum_div]
    exact sum_congr rfl fun i _ => by simp [tablePt]; ring
  have hc : ∀ x, (x - svN A 0 ^ 2) * (x - svN A 1 ^ 2) * (x - svN A 2 ^ 2) = _ := fun x =>
    (prod_sub_svN_sq A x).trans (det_scalar_sub_gram tablePt x)
  simp only [r1, r2, r3, r4, r5, Fintype.card_fin] at hc
  refine svN_bounds_of_sq A (l := 7.52390) (u := 7.52392) (l' := 32.52857) (u' := 32.52858)
    (roots_between (pow_le_pow_left₀ (o3.trans o2) o1 2) (pow_le_pow_left₀ o3 o2 2)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hc]; norm_num
  · rw [hc]; norm_num
  · rw [hc]; norm_num
  · rw [hc]; norm_num
  all_goals norm_num

/-! ### The points of the circle -/

/-- If each row `(1, v_i)` moves by at most `η`, the matrix changes by at most `√N η` in norm. -/
lemma norm_observation_sub_le {v w : ι → Plane} {η δ : ℝ} (h : ∀ i, ‖v i - w i‖ ≤ η)
    (hδ : 0 ≤ δ) (hN : Fintype.card ι * η ^ 2 ≤ δ ^ 2) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖Matrix.toEuclideanLin (observation v) x - Matrix.toEuclideanLin (observation w) x‖ ≤
      δ * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq x]
  have hx : 0 ≤ ∑ j, ‖x j‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have row : ∀ i, ‖(Matrix.toEuclideanLin (observation v) x -
      Matrix.toEuclideanLin (observation w) x) i‖ ^ 2 ≤ η ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
    intro i
    have h1 : ‖v i - w i‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    rw [norm_sq_plane, PiLp.sub_apply, PiLp.sub_apply] at h1
    have e : (Matrix.toEuclideanLin (observation v) x -
        Matrix.toEuclideanLin (observation w) x) i =
        (v i 0 - w i 0) * x 1 + (v i 1 - w i 1) * x 2 := by
      simp [Matrix.toLpLin_apply, observation, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [e, Fin.sum_univ_three] at *
    simp only [Real.norm_eq_abs, sq_abs] at *
    have cs : ((v i 0 - w i 0) * x 1 + (v i 1 - w i 1) * x 2) ^ 2 ≤
        ((v i 0 - w i 0) ^ 2 + (v i 1 - w i 1) ^ 2) * (x 1 ^ 2 + x 2 ^ 2) := by
      nlinarith [sq_nonneg ((v i 0 - w i 0) * x 2 - (v i 1 - w i 1) * x 1)]
    refine cs.trans (mul_le_mul h1 ?_ (by positivity) (sq_nonneg _))
    nlinarith [sq_nonneg (x 0)]
  refine (sum_le_sum fun i _ => row i).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hN hx

/-- The centroids move by at most `5 · 10⁻⁵` when the tabulated points are replaced by the points of
the circle. -/
lemma norm_centroid_circle_sub_table (k : Fin 3) :
    ‖centroid 9 circlePt mayerPartition k - centroid 9 tablePt mayerPartition k‖ ≤ 5 / 10 ^ 5 := by
  rw [centroid, centroid, ← smul_sub, ← sum_sub_distrib, norm_smul]
  have := norm_sum_le_of_le (group mayerPartition k) fun i _ => norm_circle_sub_table i
  rw [sum_const, mayerPartition_equal k, nsmul_eq_mul] at this
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 1 / ((9 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) * (5 / 10 ^ 5)) := by gcongr
    _ = 5 / 10 ^ 5 := by norm_num

lemma svN_circle_M :
    (0.64784 < svN (mayer 9 circlePt mayerPartition) 2 ∧
      svN (mayer 9 circlePt mayerPartition) 2 < 0.64804) ∧
    1.87956 < svN (mayer 9 circlePt mayerPartition) 0 ∧
      svN (mayer 9 circlePt mayerPartition) 0 < 1.87975 := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := svN_table_M
  have hN : (Fintype.card (Fin 3) : ℝ) * (5 / 10 ^ 5) ^ 2 ≤ (0.00009 : ℝ) ^ 2 := by norm_num
  have h1 := svN_le_add (A := mayer 9 circlePt mayerPartition) (B := mayer 9 tablePt mayerPartition)
    (norm_observation_sub_le norm_centroid_circle_sub_table (by norm_num) hN)
  have h2 := svN_le_add (A := mayer 9 tablePt mayerPartition) (B := mayer 9 circlePt mayerPartition)
    (norm_observation_sub_le (fun k => by
      rw [norm_sub_rev]; exact norm_centroid_circle_sub_table k) (by norm_num) hN)
  norm_num at a1 a2 a3 a4 h1 h2 ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma svN_circle_A :
    (2.74270 < svN (observation circlePt) 2 ∧ svN (observation circlePt) 2 < 2.74325) ∧
    5.70311 < svN (observation circlePt) 0 ∧ svN (observation circlePt) 0 < 5.70366 := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := svN_table_A
  have hN : (Fintype.card (Fin 27) : ℝ) * (5 / 10 ^ 5) ^ 2 ≤ (0.00026 : ℝ) ^ 2 := by norm_num
  have h1 := svN_le_add (A := observation circlePt) (B := observation tablePt)
    (norm_observation_sub_le norm_circle_sub_table (by norm_num) hN)
  have h2 := svN_le_add (A := observation tablePt) (B := observation circlePt)
    (norm_observation_sub_le (fun k => by
      rw [norm_sub_rev]; exact norm_circle_sub_table k) (by norm_num) hN)
  norm_num at a1 a2 a3 a4 h1 h2 ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Remark 8.1, the numbers -/

/-- Bounds on a quotient from bounds on its two terms. -/
lemma div_between {a c p q p' q' x y : ℝ} (hp : 0 < p) (h1 : p < c) (h2 : c < q) (h3 : p' < a)
    (h4 : a < q') (hx : x * q ≤ p') (hy : q' ≤ y * p) (x0 : 0 ≤ x) (y0 : 0 ≤ y) :
    x < a / c ∧ a / c < y := by
  have hc : 0 < c := hp.trans h1
  rw [lt_div_iff₀ hc, div_lt_iff₀ hc]
  constructor <;> nlinarith

/-- **Remark 8.1**, `κ(M) ≈ 2.90` for Mayer's partition, from the tabulated values. -/
theorem condNumber_mayer_table :
    2.9009 < condNumber (mayer 9 tablePt mayerPartition) ∧
      condNumber (mayer 9 tablePt mayerPartition) < 2.9011 := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := svN_table_M
  exact div_between (by norm_num) a1 a2 a3 a4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **Remark 8.1**, `κ(M) ≈ 2.90` for Mayer's partition, for the points of the circle. -/
theorem condNumber_mayer_circle :
    2.900 < condNumber (mayer 9 circlePt mayerPartition) ∧
      condNumber (mayer 9 circlePt mayerPartition) < 2.902 := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := svN_circle_M
  exact div_between (by norm_num) a1 a2 a3 a4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **Remark 8.1**, `κ(A) ≈ 2.08` for all 27 rows, from the tabulated values. -/
theorem condN_observation_table :
    2.0792 < condN (observation tablePt) ∧ condN (observation tablePt) < 2.0793 := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := svN_table_A
  exact div_between (by norm_num) a1 a2 a3 a4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **Remark 8.1**, `κ(A) ≈ 2.08` for all 27 rows, for the points of the circle. -/
theorem condN_observation_circle :
    2.078 < condN (observation circlePt) ∧ condN (observation circlePt) < 2.080 := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := svN_circle_A
  exact div_between (by norm_num) a1 a2 a3 a4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

lemma sqrt_two_between : 1.4142 < √2 ∧ √2 < 1.4143 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- **Remark 8.1**, the gap `κ(M) - √2 ≈ 1.49`, for the tabulated values and for the points of the
circle. -/
theorem condNumber_gap :
    (1.485 < condNumber (mayer 9 tablePt mayerPartition) - √2 ∧
      condNumber (mayer 9 tablePt mayerPartition) - √2 < 1.495) ∧
    1.485 < condNumber (mayer 9 circlePt mayerPartition) - √2 ∧
      condNumber (mayer 9 circlePt mayerPartition) - √2 < 1.495 := by
  obtain ⟨a1, a2⟩ := condNumber_mayer_table
  obtain ⟨b1, b2⟩ := condNumber_mayer_circle
  obtain ⟨c1, c2⟩ := sqrt_two_between
  norm_num at a1 a2 b1 b2 c1 c2 ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **Remark 8.1**, "for Mayer's partition the bound is `4.03`", from the tabulated values. -/
theorem bound_table :
    4.025 < √(128 / 27) / wobbleRatio 9 tablePt mayerPartition ∧
      √(128 / 27) / wobbleRatio 9 tablePt mayerPartition < 4.035 := by
  obtain ⟨h1, h2⟩ := wobbleRatio_table
  have s1 : 2.177 < √(128 / 27) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : √(128 / 27) < 2.178 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact div_between (by norm_num) h1 h2 s1 s2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end MayerWobble
