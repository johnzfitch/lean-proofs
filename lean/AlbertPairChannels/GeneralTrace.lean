/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Lemma 4.2 for every simple Euclidean Jordan algebra: for rank `r ≥ 2` and Peirce dimension `d`,
`tr (L_x L_y) = (1 + d (r - 2) / 4) ⟨x, y⟩ + (d / 4) tr x tr y`.

`J` is a Euclidean Jordan algebra in the sense of the library `GibbsChart`, with the trace form as
its inner product. For `x = ∑ a_i c_i` in a frame the operator `L_x` multiplies `c_i` by `a_i` and
the block `J_ij` by `(a_i + a_j) / 2`. So `tr (L_x²) = ∑ a_i² + d ∑_{i<j} ((a_i + a_j) / 2)²`, and
this is `(1 + d (r - 2) / 4) ∑ a_i² + (d / 4) (∑ a_i)²`. The formula for `tr (L_x L_y)` follows by
polarization. The paper's proof uses Schur's lemma; this one does not.

The last section applies the general statements of Lemma 4.2, Theorem 5.1 and Corollary 5.4 to
the Albert algebra `H₃(𝕆)`, of rank `3` with `d = 8`.
-/
import AlbertPairChannels.GeneralDeterminant
import GibbsChart.Albert
import Mathlib.LinearAlgebra.Trace

namespace AlbertPairChannels

open GibbsChart Finset Module
open scoped InnerProductSpace

section generic

/-- The trace of an operator with a basis of eigenvectors. -/
lemma trace_of_eigenbasis {M κ : Type*} [AddCommGroup M] [Module ℝ M] [Fintype κ]
    (b : Basis κ ℝ M) (t : κ → ℝ) {A : M →ₗ[ℝ] M} (h : ∀ k, A (b k) = t k • b k) :
    LinearMap.trace ℝ M A = ∑ k, t k := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h, map_smul, Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- `∑_{i<j} (a_i + a_j)² = (r - 2) ∑ a_i² + (∑ a_i)²` for `r` numbers `a_i`. -/
lemma sum_pair_add_sq {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι → ℝ) :
    ∑ p : Pair ι, (a p.1.1 + a p.1.2) ^ 2 =
      ((Fintype.card ι : ℝ) - 2) * ∑ i, a i ^ 2 + (∑ i, a i) ^ 2 := by
  have h := sum_ne_eq_sum_pair fun i j : ι => (a i + a j) ^ 2 / 2
  have h1 : ∀ p : Pair ι, (a p.1.1 + a p.1.2) ^ 2 / 2 + (a p.1.2 + a p.1.1) ^ 2 / 2 =
      (a p.1.1 + a p.1.2) ^ 2 := fun p => by ring
  simp only [h1] at h
  rw [← h]
  have h2 : ∀ i : ι, ∑ j with j ≠ i, (a i + a j) ^ 2 / 2 =
      ((Fintype.card ι : ℝ) - 4) / 2 * a i ^ 2 + a i * ∑ j, a j + (∑ j, a j ^ 2) / 2 := fun i => by
    rw [filter_ne' univ i, sum_erase_eq_sub (mem_univ i)]
    have h3 : ∑ j, (a i + a j) ^ 2 / 2 =
        (Fintype.card ι : ℝ) / 2 * a i ^ 2 + a i * ∑ j, a j + (∑ j, a j ^ 2) / 2 := by
      simp only [add_sq, add_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sum,
        sum_div]
      congr 1
      · congr 1
        · ring
        · exact sum_congr rfl fun j _ => by ring
    rw [h3]; ring
  simp only [h2, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  ring

end generic

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J] {ι : Type*} [Fintype ι]

/-! ### The trace of an operator that is scalar on the Peirce blocks -/

/-- The trace of the operator that multiplies `c_i` by `m i i` and the block `J_ij` by `m i j`. -/
theorem trace_mult [LinearOrder ι] (F : Frame J ι) (m : ι → ι → ℝ) :
    LinearMap.trace ℝ J (F.mult m) =
      ∑ i, m i i + ∑ p : Pair ι, finrank ℝ (F.blk p.1.1 p.1.2) * m p.1.1 p.1.2 := by
  classical
  let b := ((Pi.basisFun ℝ ι).prod
    (Pi.basis fun p : Pair ι => finBasis ℝ (F.blk p.1.1 p.1.2))).map F.coord
  rw [trace_of_eigenbasis b (Sum.elim (fun i => m i i) fun q => m q.1.1.1 q.1.1.2) fun k => ?_,
    Fintype.sum_sum_type]
  · congr 1
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun p _ => by simp
  · have hb : ∀ k, b k = F.coord (((Pi.basisFun ℝ ι).prod
        (Pi.basis fun p : Pair ι => finBasis ℝ (F.blk p.1.1 p.1.2))) k) := fun k => by simp [b]
    rw [hb, ← map_smul]
    rcases k with i | ⟨p, q⟩
    · rw [Basis.prod_apply, F.mult_coord]
      congr 1
      refine Prod.ext (funext fun j => ?_) (funext fun p' => ?_)
      · rcases eq_or_ne j i with rfl | h <;> simp_all
      · simp
    · rw [Basis.prod_apply, F.mult_coord]
      congr 1
      refine Prod.ext (funext fun j => ?_) (funext fun p' => ?_)
      · simp
      · rcases eq_or_ne p' p with rfl | h
        · simp
        · simp [h]

/-- The trace of `L_x²` for `x = ∑ a_i c_i` in any Euclidean Jordan algebra: `L_x` has the
eigenvalue `a_i` on `c_i` and `(a_i + a_j) / 2` on the block `J_ij`. -/
theorem trace_L_sq_diag [LinearOrder ι] (F : Frame J ι) (a : ι → ℝ) :
    LinearMap.trace ℝ J (L (F.diag a) ∘ₗ L (F.diag a)) = ∑ i, a i ^ 2 +
      ∑ p : Pair ι, finrank ℝ (F.blk p.1.1 p.1.2) * ((a p.1.1 + a p.1.2) / 2) ^ 2 := by
  rw [F.L_diag, F.mult_comp, trace_mult]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun p _ => by ring

/-! ### Simple algebras -/

/-- **Lemma 4.2**, the dimension: a simple algebra of rank `r` with a frame whose block `J_kl`
has the dimension `d` has `dim J = r + r (r - 1) / 2 · d`. -/
theorem finrank_eq_of_isSimple (h : IsSimple J) (F : Frame J ι) {k l : ι} (hkl : k ≠ l) :
    finrank ℝ J = rank J + (rank J).choose 2 * finrank ℝ (F.blk k l) := by
  classical
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have h1 := h.finrank_eq F hkl
  rwa [card_eq_rank F] at h1

/-- The Peirce dimension `d` of a simple algebra: all off-diagonal blocks of all frames have the
same dimension. -/
theorem finrank_blk_eq_of_isSimple {κ : Type*} [Fintype κ] (h : IsSimple J) (F : Frame J ι)
    (G : Frame J κ) {k l : ι} (hkl : k ≠ l) {i j : κ} (hij : i ≠ j) :
    finrank ℝ (G.blk i j) = finrank ℝ (F.blk k l) := by
  have h1 := finrank_eq_of_isSimple h F hkl
  rw [finrank_eq_of_isSimple h G hij] at h1
  have h2 : 0 < (rank J).choose 2 := by
    refine Nat.choose_pos ?_
    rw [← card_eq_rank F]
    exact Fintype.one_lt_card_iff.2 ⟨k, l, hkl⟩
  exact Nat.eq_of_mul_eq_mul_left h2 (Nat.add_left_cancel h1)

/-- **Lemma 4.2**, for every simple Euclidean Jordan algebra `J` of rank `r ≥ 2`. Let `d` be the
Peirce dimension, the dimension of the block `J_kl` of a frame, `k ≠ l`. Then
`tr (L_x L_y) = (1 + d (r - 2) / 4) ⟨x, y⟩ + (d / 4) tr x tr y` for all `x, y`. A frame with two
members `k ≠ l` exists exactly when `r ≥ 2`. -/
theorem trace_L_mul_L_eja (h : IsSimple J) (F : Frame J ι) {k l : ι} (hkl : k ≠ l) (x y : J) :
    LinearMap.trace ℝ J (L x ∘ₗ L y) =
      (1 + finrank ℝ (F.blk k l) * ((rank J : ℝ) - 2) / 4) * ⟪x, y⟫_ℝ +
        (finrank ℝ (F.blk k l) : ℝ) / 4 * (tr x * tr y) := by
  have key : ∀ z : J, LinearMap.trace ℝ J (L z ∘ₗ L z) =
      (1 + finrank ℝ (F.blk k l) * ((rank J : ℝ) - 2) / 4) * ⟪z, z⟫_ℝ +
        (finrank ℝ (F.blk k l) : ℝ) / 4 * (tr z * tr z) := fun z => by
    obtain ⟨G, a, rfl⟩ := exists_frame_rank z
    rw [trace_L_sq_diag, G.inner_diag, G.tr_diag]
    have h1 : ∑ p : Pair (Fin (rank J)), (finrank ℝ (G.blk p.1.1 p.1.2) : ℝ) *
        ((a p.1.1 + a p.1.2) / 2) ^ 2 = (finrank ℝ (F.blk k l) : ℝ) / 4 *
          ∑ p : Pair (Fin (rank J)), (a p.1.1 + a p.1.2) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ => by
        rw [finrank_blk_eq_of_isSimple h F G hkl p.ne]; ring
    rw [h1, sum_pair_add_sq, Fintype.card_fin]
    simp only [← pow_two]
    ring
  have h1 : LinearMap.trace ℝ J (L (x + y) ∘ₗ L (x + y)) =
      LinearMap.trace ℝ J (L x ∘ₗ L x) + 2 * LinearMap.trace ℝ J (L x ∘ₗ L y) +
        LinearMap.trace ℝ J (L y ∘ₗ L y) := by
    have h2 : LinearMap.trace ℝ J (L y ∘ₗ L x) = LinearMap.trace ℝ J (L x ∘ₗ L y) :=
      LinearMap.trace_mul_comm ℝ (L y) (L x)
    rw [map_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, map_add, map_add,
      map_add, h2]
    ring
  rw [key, key, key, inner_add_left, inner_add_right, inner_add_right, tr_add,
    real_inner_comm x y] at h1
  linarith

/-! ### The Albert algebra -/

/-- **Lemma 4.2** for the Albert algebra `H₃(𝕆)`, of rank `3` with `d = 8`, as a case of the
general formula: `tr (L_x L_y) = 3 ⟨x, y⟩ + 2 tr x tr y`, and `tr (L_u L_v) = 3 ⟨u, v⟩` for
traceless `u, v`. -/
theorem albert_trace_L_mul_L (x y : Albert) :
    LinearMap.trace ℝ Albert (L x ∘ₗ L y) = 3 * ⟪x, y⟫_ℝ + 2 * (tr x * tr y) ∧
    (tr x = 0 → tr y = 0 → LinearMap.trace ℝ Albert (L x ∘ₗ L y) = 3 * ⟪x, y⟫_ℝ) := by
  have h := trace_L_mul_L_eja Albert.isSimple Albert.diagFrame (k := 0) (l := 1) (by decide) x y
  rw [Albert.finrank_blk _ (by decide), Albert.rank_eq] at h
  have h1 : LinearMap.trace ℝ Albert (L x ∘ₗ L y) = 3 * ⟪x, y⟫_ℝ + 2 * (tr x * tr y) := by
    rw [h]; norm_num
  exact ⟨h1, fun hx hy => by rw [h1, hx, hy]; ring⟩

/-- **Theorem 5.1** and **Corollary 5.4** for the Albert algebra `H₃(𝕆)`, as a case of the
general statements: the rank is `3`, so `δ = ⅓ log det S = ⅓ (log det q + log det K)`. -/
theorem albert_dilation_split (q K : ocone Albert) :
    scaleLog q K = Real.log (jdet (coneStar q K).1) / 3 ∧
    scaleLog q K = (Real.log (jdet q.1) + Real.log (jdet K.1)) / 3 := by
  constructor
  · rw [scaleLog, Albert.rank_eq]; norm_num
  · rw [dilation_split_eja, Albert.rank_eq]; norm_num

end AlbertPairChannels
