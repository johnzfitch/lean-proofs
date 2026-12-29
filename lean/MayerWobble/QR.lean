/-
The first half of Section 8 of "The Wobble Bound for Mayer Partitions": what the paper says about
the factorization `A = QR` of an `N × 3` matrix, and the comparison with Mayer's reduction.

For a matrix `A` with independent columns the factorization exists and is unique up to signs; for
every factorization `R` has the singular values of `A`, so `κ(R) = κ(A)`, and the least-squares
solution is the solution of `R x = Qᵀ b`. The rows of Mayer's operator `P` are orthogonal. For the
tabulated observations there is a right-hand side for which the solution of `P A x = P b` is not the
least-squares solution.
-/
import MayerWobble.Condition
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

namespace MayerWobble

open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- `A = QR` with orthonormal columns in `Q` and an upper triangular `R`. -/
structure IsQR (A Q : Matrix ι (Fin 3) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  eq : A = Q * R
  orth : Qᵀ * Q = 1
  upper : ∀ i j, j < i → R i j = 0

/-- The columns of a matrix as vectors of a Euclidean space. -/
noncomputable def colVec (A : Matrix ι (Fin 3) ℝ) (j : Fin 3) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => A i j

/-- A matrix with independent columns has a factorization `A = QR`, by the Gram-Schmidt process. -/
theorem exists_isQR {A : Matrix ι (Fin 3) ℝ} (hA : LinearIndependent ℝ (colVec A)) :
    ∃ Q R, IsQR A Q R := by
  set q := InnerProductSpace.gramSchmidtNormed ℝ (colVec A) with hq
  have ho : Orthonormal ℝ q := InnerProductSpace.gramSchmidtNormed_orthonormal hA
  refine ⟨Matrix.of fun i j => q j i, Matrix.of fun i j => inner ℝ (q i) (colVec A j), ?_, ?_, ?_⟩
  · have hmem : ∀ j, colVec A j ∈ Submodule.span ℝ (Set.range q) := by
      intro j
      rw [hq, InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hsum : ∀ j, colVec A j = ∑ i, inner ℝ (q i) (colVec A j) • q i := by
      intro j
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hmem j)
      have : ∀ i, inner ℝ (q i) (colVec A j) = c i := fun i => by
        rw [← hc, ho.inner_right_fintype]
      simp only [this, hc]
    ext i j
    have := congrArg (fun x : EuclideanSpace ℝ ι => x i) (hsum j)
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [show A i j = colVec A j i from rfl, this, WithLp.ofLp_sum, Finset.sum_apply]
    exact sum_congr rfl fun k _ => by simp [mul_comm]
  · ext i j
    have h := orthonormal_iff_ite.mp ho i j
    rw [Matrix.one_apply, ← h, Matrix.mul_apply, PiLp.inner_apply]
    exact sum_congr rfl fun k _ => by simp [mul_comm]
  · intro i j hij
    simp only [Matrix.of_apply, hq, InnerProductSpace.gramSchmidtNormed]
    rw [inner_smul_left, InnerProductSpace.gramSchmidt_inv_triangular ℝ _ hij, mul_zero]

/-- The Gram matrices of `A` and `R` agree. -/
lemma IsQR.gram {A Q : Matrix ι (Fin 3) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsQR A Q R) :
    Rᵀ * R = Aᵀ * A := by
  rw [h.eq, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, h.orth, Matrix.one_mul]

/-- The singular values depend on the Gram matrix only. -/
lemma svN_eq_of_gram {κ : Type*} [Fintype κ] {A : Matrix ι (Fin 3) ℝ} {B : Matrix κ (Fin 3) ℝ}
    (h : Aᵀ * A = Bᵀ * B) : svN A = svN B := by
  funext i
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  by_cases hi : i < 3
  · have h1 : svN A i ^ 2 = svN B i ^ 2 := by
      have e := adjoint_comp_toEuclideanLin A
      rw [h, ← adjoint_comp_toEuclideanLin B] at e
      have h1 := (Matrix.toEuclideanLin A).sq_singularValues_of_lt hn hi
      have h2 := (Matrix.toEuclideanLin B).sq_singularValues_of_lt hn hi
      rw [svN, svN, h1, h2]
      congr 1
    exact (pow_left_inj₀ (LinearMap.singularValues_nonneg _ _)
      (LinearMap.singularValues_nonneg _ _) two_ne_zero).mp h1
  · rw [svN, svN, LinearMap.singularValues_of_finrank_le _ (by omega),
      LinearMap.singularValues_of_finrank_le _ (by omega)]

/-- **Section 8.** In every factorization `A = QR` the matrix `R` has the singular values of `A`. -/
theorem IsQR.svN_eq {A Q : Matrix ι (Fin 3) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsQR A Q R) :
    svN R = svN A := svN_eq_of_gram h.gram

/-- **Section 8**, "the condition number is preserved": `κ(R) = κ(A)`. -/
theorem IsQR.condN_eq {A Q : Matrix ι (Fin 3) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsQR A Q R) :
    condNumber R = condN A := by
  rw [← condN_eq_condNumber, condN, condN, h.svN_eq]

/-- For independent columns the triangular factor is invertible. -/
lemma IsQR.det_ne_zero {A Q : Matrix ι (Fin 3) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsQR A Q R)
    (hA : LinearIndependent ℝ (colVec A)) : R.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hRv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv
  have h1 : A *ᵥ v = 0 := by rw [h.eq, ← Matrix.mulVec_mulVec, hRv, Matrix.mulVec_zero]
  refine funext (Fintype.linearIndependent_iff.mp hA v ?_)
  ext i
  have := congrFun h1 i
  rw [Matrix.mulVec, dotProduct] at this
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Pi.zero_apply] at this
  rw [PiLp.zero_apply, ← this]
  exact sum_congr rfl fun j _ => by simp [colVec, mul_comm]

/-- **Section 8**, "unique (up to signs)": two factorizations of a matrix with independent columns
differ by a sign on each column of `Q` and on the same row of `R`. -/
theorem IsQR.unique {A Q Q' : Matrix ι (Fin 3) ℝ} {R R' : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : LinearIndependent ℝ (colVec A)) (h : IsQR A Q R) (h' : IsQR A Q' R') :
    ∃ d : Fin 3 → ℝ, (∀ j, d j = 1 ∨ d j = -1) ∧ (∀ i j, Q' i j = Q i j * d j) ∧
      ∀ i j, R' i j = d i * R i j := by
  set U := Qᵀ * Q' with hU
  have hd' := h'.det_ne_zero hA
  have e1 : U * R' = R := by
    rw [hU, Matrix.mul_assoc, ← h'.eq, h.eq, ← Matrix.mul_assoc, h.orth, Matrix.one_mul]
  have e2 : Q' = Q * U := by
    have hinv : R' * R'⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Ne.isUnit hd')
    have : (Q * U) * R' = Q' * R' := by rw [Matrix.mul_assoc, e1, ← h.eq, ← h'.eq]
    calc Q' = Q' * R' * R'⁻¹ := by rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
      _ = Q * U * R' * R'⁻¹ := by rw [this]
      _ = Q * U := by rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
  have e3 : Uᵀ * U = 1 := by
    have := h'.orth
    rw [e2, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, h.orth,
      Matrix.one_mul] at this
    exact this
  have r10 := h'.upper 1 0 (by decide)
  have r20 := h'.upper 2 0 (by decide)
  have r21 := h'.upper 2 1 (by decide)
  have hdet : R' 0 0 * R' 1 1 * R' 2 2 ≠ 0 := by
    rw [Matrix.det_fin_three] at hd'
    simpa [r10, r20, r21] using hd'
  have d0 : R' 0 0 ≠ 0 := fun h => hdet (by rw [h]; ring)
  have d1 : R' 1 1 ≠ 0 := fun h => hdet (by rw [h]; ring)
  have E := fun i j => congrFun (congrFun e1 i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at E
  have u10 : U 1 0 = 0 := by
    have := E 1 0
    rw [r10, r20, h.upper 1 0 (by decide)] at this
    simpa [d0] using this
  have u20 : U 2 0 = 0 := by
    have := E 2 0
    rw [r10, r20, h.upper 2 0 (by decide)] at this
    simpa [d0] using this
  have u21 : U 2 1 = 0 := by
    have := E 2 1
    rw [r21, u20, h.upper 2 1 (by decide)] at this
    simpa [d1] using this
  have F := fun i j => congrFun (congrFun e3 i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply] at F
  have f00 := F 0 0
  have f01 := F 0 1
  have f02 := F 0 2
  have f11 := F 1 1
  have f12 := F 1 2
  have f22 := F 2 2
  norm_num [u10, u20, u21] at f00 f01 f02 f11 f12 f22
  have s0 : U 0 0 = 1 ∨ U 0 0 = -1 := mul_self_eq_one_iff.mp f00
  have n0 : U 0 0 ≠ 0 := by rcases s0 with h | h <;> rw [h] <;> norm_num
  have u01 : U 0 1 = 0 := f01.resolve_left n0
  have u02 : U 0 2 = 0 := f02.resolve_left n0
  norm_num [u01, u02] at f11 f12 f22
  have s1 : U 1 1 = 1 ∨ U 1 1 = -1 := mul_self_eq_one_iff.mp f11
  have n1 : U 1 1 ≠ 0 := by rcases s1 with h | h <;> rw [h] <;> norm_num
  have u12 : U 1 2 = 0 := f12.resolve_left n1
  norm_num [u12] at f22
  have s2 : U 2 2 = 1 ∨ U 2 2 = -1 := mul_self_eq_one_iff.mp f22
  have hs : ∀ j, U j j = 1 ∨ U j j = -1 := by
    intro j; fin_cases j
    exacts [s0, s1, s2]
  refine ⟨fun j => U j j, hs, ?_, ?_⟩
  · intro i j
    have := congrFun (congrFun e2 i) j
    rw [this, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [u10, u20, u21, u01, u02, u12]
  · intro i j
    have q : ∀ i, U i i * U i i = 1 := fun i => by
      rcases hs i with h | h <;> rw [h] <;> norm_num
    have k0 : R' 0 j = U 0 0 * R 0 j := by
      rw [← E 0 j]
      linear_combination -(R' 0 j) * q 0 - U 0 0 * R' 1 j * u01 - U 0 0 * R' 2 j * u02
    have k1 : R' 1 j = U 1 1 * R 1 j := by
      rw [← E 1 j]
      linear_combination -(R' 1 j) * q 1 - U 1 1 * R' 0 j * u10 - U 1 1 * R' 2 j * u12
    have k2 : R' 2 j = U 2 2 * R 2 j := by
      rw [← E 2 j]
      linear_combination -(R' 2 j) * q 2 - U 2 2 * R' 0 j * u20 - U 2 2 * R' 1 j * u21
    fin_cases i
    exacts [k0, k1, k2]

/-- `x` is a least-squares solution of `A x = b`: it minimizes the sum of the squared residuals. -/
def IsLeastSquares (A : Matrix ι (Fin 3) ℝ) (b : ι → ℝ) (x : Fin 3 → ℝ) : Prop :=
  ∀ y, ∑ i, ((A *ᵥ x - b) i) ^ 2 ≤ ∑ i, ((A *ᵥ y - b) i) ^ 2

lemma sum_sq_eq_dotProduct {κ : Type*} [Fintype κ] (u : κ → ℝ) : ∑ i, u i ^ 2 = u ⬝ᵥ u :=
  sum_congr rfl fun i _ => by ring

/-- Pythagoras: `‖Ay - b‖² = ‖Ry - Qᵀb‖² + ‖b‖² - ‖Qᵀb‖²`. -/
lemma IsQR.residual {A Q : Matrix ι (Fin 3) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsQR A Q R)
    (b : ι → ℝ) (y : Fin 3 → ℝ) :
    ∑ i, ((A *ᵥ y - b) i) ^ 2 = ∑ k, ((R *ᵥ y - Qᵀ *ᵥ b) k) ^ 2 +
      (∑ i, b i ^ 2 - ∑ k, ((Qᵀ *ᵥ b) k) ^ 2) := by
  set z := R *ᵥ y with hz
  set c := Qᵀ *ᵥ b with hc
  have e1 : A *ᵥ y = Q *ᵥ z := by rw [h.eq, hz, Matrix.mulVec_mulVec]
  have e2 : (Q *ᵥ z) ⬝ᵥ (Q *ᵥ z) = z ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h.orth, Matrix.vecMul_one]
  have e3 : (Q *ᵥ z) ⬝ᵥ b = z ⬝ᵥ c := by
    rw [hc, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have e4 : b ⬝ᵥ (Q *ᵥ z) = z ⬝ᵥ c := by rw [dotProduct_comm, e3]
  rw [sum_sq_eq_dotProduct (A *ᵥ y - b), sum_sq_eq_dotProduct (z - c), sum_sq_eq_dotProduct b,
    sum_sq_eq_dotProduct c, e1, sub_dotProduct, dotProduct_sub, dotProduct_sub, e2, e3, e4,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm c z]
  ring

/-- **Section 8**, "the least-squares solution satisfies `R x = Qᵀ b`", with the converse: for
independent columns the solution of `R x = Qᵀ b` is the least-squares solution. -/
theorem IsQR.isLeastSquares_iff {A Q : Matrix ι (Fin 3) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsQR A Q R) (hA : LinearIndependent ℝ (colVec A)) (b : ι → ℝ) (x : Fin 3 → ℝ) :
    IsLeastSquares A b x ↔ R *ᵥ x = Qᵀ *ᵥ b := by
  have hd := h.det_ne_zero hA
  constructor
  · intro hx
    have hx' := hx (R⁻¹ *ᵥ (Qᵀ *ᵥ b))
    rw [h.residual, h.residual, Matrix.mulVec_mulVec _ R, Matrix.mul_nonsing_inv _ (Ne.isUnit hd),
      Matrix.one_mulVec, sub_self] at hx'
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero, zero_add] at hx'
    have h0 : ∑ k, ((R *ᵥ x - Qᵀ *ᵥ b) k) ^ 2 = 0 :=
      le_antisymm (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
    rw [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h0
    funext k
    have := pow_eq_zero_iff (two_ne_zero) |>.mp (h0 k (mem_univ k))
    rw [Pi.sub_apply] at this
    linarith
  · intro hx y
    rw [h.residual, h.residual, hx, sub_self]
    have : 0 ≤ ∑ k, ((R *ᵥ y - Qᵀ *ᵥ b) k) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simpa using this

/-! ### Mayer's reduction -/

/-- **Section 8.** Each observation belongs to one group, so the rows of Mayer's operator `P` are
orthogonal: `P Pᵀ = m · 1`. -/
theorem reduction_mul_transpose {m : ℕ} {π : ι → Fin 3} (hπ : IsEqualPartition m π) :
    reduction π * (reduction π)ᵀ = (m : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext k l
  simp only [reduction, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : k = l
  · subst h
    rw [ite_eq_left rfl, mul_one, ← hπ k, group, card_filter]
    push_cast
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  · rw [ite_eq_right h, mul_zero]
    refine sum_eq_zero fun i _ => ?_
    by_cases h1 : π i = k
    · rw [ite_eq_right (fun h2 => h (h1.symm.trans h2)), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- **Section 8**, "they do not in general span `col(A)`": for the tabulated rows and Mayer's
partition the columns of `A` are not combinations of the rows of `P`. -/
theorem mayer_rows_not_span : ¬ ∃ T : Matrix (Fin 3) (Fin 3) ℝ,
    observation tablePt = (reduction mayerPartition)ᵀ * T := by
  rintro ⟨T, hT⟩
  have h : ∀ i, observation tablePt i 1 = T (mayerPartition i) 1 := fun i => by
    rw [hT, Matrix.mul_apply]
    simp [reduction, Matrix.transpose_apply]
  have h1 : observation tablePt 0 1 = observation tablePt 1 1 := by
    rw [h, h]
    rfl
  have h2 : ((S 0 : ℤ) : ℝ) / 10000 = (S 1 : ℤ) / 10000 := h1
  have h3 : (S 0 : ℤ) = S 1 := by
    have := (div_left_inj' (by norm_num : (10000 : ℝ) ≠ 0)).1 h2
    exact_mod_cast this
  exact absurd h3 (by decide +kernel)

/-- A right-hand side orthogonal to the three columns of the table. -/
def testRhs : Fin 27 → ℤ := fun i =>
  if i = 0 then -4677893 else if i = 1 then 19745743 else if i = 2 then -15668420 else
    if i = 9 then 600570 else 0

lemma testRhs_spec : ∑ i, testRhs i = 0 ∧ ∑ i, S i * testRhs i = 0 ∧ ∑ i, C i * testRhs i = 0 ∧
    ∑ i, (if mayerPartition i = 1 then testRhs i else 0) = 600570 := by decide +kernel

/-- **Section 8**, "its solution differs in general from the least-squares solution": for the 27
tabulated rows and Mayer's partition there is a right-hand side `b` whose least-squares solution is
`0`, while no solution of the reduced system `P A x = P b` is a least-squares solution. The reduced
system has exactly one solution. -/
theorem mayer_solution_ne_leastSquares :
    ∃ b : Fin 27 → ℝ, IsLeastSquares (observation tablePt) b 0 ∧
      (∃! x, (reduction mayerPartition * observation tablePt) *ᵥ x =
        reduction mayerPartition *ᵥ b) ∧
      ∀ x, (reduction mayerPartition * observation tablePt) *ᵥ x = reduction mayerPartition *ᵥ b →
        ¬ IsLeastSquares (observation tablePt) b x := by
  obtain ⟨t1, t2, t3, t4⟩ := testRhs_spec
  set A := observation tablePt with hA
  set b : Fin 27 → ℝ := fun i => testRhs i with hb
  have hAb : Aᵀ *ᵥ b = 0 := by
    have c1 := congrArg (Int.cast (R := ℝ)) t1
    have c2 := congrArg (Int.cast (R := ℝ)) t2
    have c3 := congrArg (Int.cast (R := ℝ)) t3
    push_cast at c1 c2 c3
    funext j
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    fin_cases j
    · rw [← c1]
      exact sum_congr rfl fun i _ => by simp [hA, observation, hb]
    · have : ∑ i, (S i : ℝ) * testRhs i / 10000 = 0 := by rw [← sum_div, c2, zero_div]
      rw [← this]
      exact sum_congr rfl fun i _ => by simp [hA, observation, hb, tablePt]; ring
    · have : ∑ i, (C i : ℝ) * testRhs i / 10000 = 0 := by rw [← sum_div, c3, zero_div]
      rw [← this]
      exact sum_congr rfl fun i _ => by simp [hA, observation, hb, tablePt]; ring
  have hcross : ∀ y, (A *ᵥ y) ⬝ᵥ b = 0 := fun y => by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAb, zero_dotProduct]
  have res : ∀ y, ∑ i, ((A *ᵥ y - b) i) ^ 2 = ∑ i, (A *ᵥ y) i ^ 2 + ∑ i, b i ^ 2 := fun y => by
    have h1 : ∑ i, ((A *ᵥ y - b) i) ^ 2 =
        ∑ i, (A *ᵥ y) i ^ 2 + ∑ i, b i ^ 2 - 2 * ((A *ᵥ y) ⬝ᵥ b) := by
      rw [dotProduct, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    rw [h1, hcross]; ring
  have hls : IsLeastSquares A b 0 := fun y => by
    rw [res, res, Matrix.mulVec_zero]
    have : 0 ≤ ∑ i, (A *ᵥ y) i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simpa using this
  have hPb : (reduction mayerPartition *ᵥ b) 1 = 600570 := by
    have c4 := congrArg (Int.cast (R := ℝ)) t4
    push_cast at c4
    rw [Matrix.mulVec, dotProduct, ← c4]
    exact sum_congr rfl fun i _ => by simp only [reduction, Matrix.of_apply, hb]; split_ifs <;> simp
  have hdet : (reduction mayerPartition * A).det ≠ 0 := by
    have h1 := mayer_eq_reduction (m := 9) (by norm_num) tablePt mayerPartition_equal
    have h2 := det_table_mayer
    rw [h1, Matrix.det_smul] at h2
    intro h0
    rw [← hA, h0, mul_zero] at h2
    norm_num at h2
  refine ⟨b, hls, ⟨(reduction mayerPartition * A)⁻¹ *ᵥ (reduction mayerPartition *ᵥ b), ?_, ?_⟩, ?_⟩
  · simp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.one_mulVec]
  · intro x hx
    rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.one_mulVec]
  · intro x hx hx'
    have h1 := hx' 0
    rw [res, res, Matrix.mulVec_zero] at h1
    have h2 : ∑ i, (A *ᵥ x) i ^ 2 = 0 := by
      refine le_antisymm ?_ (sum_nonneg fun _ _ => sq_nonneg _)
      simpa using h1
    rw [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h2
    have h3 : A *ᵥ x = 0 := funext fun i => pow_eq_zero_iff (two_ne_zero) |>.mp (h2 i (mem_univ i))
    rw [← Matrix.mulVec_mulVec, h3, Matrix.mulVec_zero] at hx
    rw [← hx] at hPb
    norm_num at hPb

end MayerWobble
