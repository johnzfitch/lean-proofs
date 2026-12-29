/-
"Beyond the Communication Map", Section 6.3: the two families of moves inside the Gram fiber.

`M = U Σ Vᵀ` is a full singular value decomposition of the writer. The first family rotates pairs of
right-singular coordinates through the same angle, `M(θ) = U Σ R(θ) Vᵀ`. It keeps the Gram `M Mᵀ`,
and its relative displacement is `2 sin(θ/2)`. The second family changes signs,
`M' = U Σ E Vᵀ` with a diagonal sign matrix `E`. It keeps `M Mᵀ` and `Mᵀ M`, and its relative
displacement is `2 √φ`, where `φ` is the part of `‖M‖²` in the flipped directions.

The first family changes `Mᵀ M`, except at `θ = 0` and `θ = π`, or if the two singular values of
every pair are equal (`fiber_rotation_readerGram`).
-/
import CommunicationTransport.Boosts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace CommunicationTransport

open Matrix Finset
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every square matrix has a full singular value decomposition `M = U Σ Vᵀ`. -/
theorem exists_svd (M : Matrix n n ℝ) : ∃ (U V : Matrix n n ℝ) (σ : n → ℝ),
    U ∈ orthogonalGroup n ℝ ∧ V ∈ orthogonalGroup n ℝ ∧ (∀ i, 0 ≤ σ i) ∧
      M = U * diagonal σ * Vᵀ := by
  obtain ⟨V, d, hV, hd, hG⟩ := exists_frame_nonneg (readerGram_posSemidef M)
  -- the columns of `M V` are orthogonal, with the squares of the singular values as squared norms
  have hB : (M * V)ᵀ * (M * V) = diagonal d := by
    calc (M * V)ᵀ * (M * V) = Vᵀ * (Mᵀ * M) * V := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Vᵀ * V * diagonal d * (Vᵀ * V) := by
          rw [show Mᵀ * M = V * diagonal d * Vᵀ from hG]; simp only [Matrix.mul_assoc]
      _ = diagonal d := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  have hdot : ∀ i j, (M * V).col i ⬝ᵥ (M * V).col j = diagonal d i j := fun i j => by
    rw [← hB]; rfl
  let v : n → EuclideanSpace ℝ n := fun i => WithLp.toLp 2 ((√(d i))⁻¹ • (M * V).col i)
  have hv : Orthonormal ℝ (({i | d i ≠ 0} : Set n).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have h1 : inner ℝ (v i) (v j) = (√(d i))⁻¹ * ((√(d j))⁻¹ * diagonal d i j) := by
      rw [← hdot, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [v, star_trivial, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm]
    refine h1.trans ?_
    by_cases hij : i = j
    · subst hij
      have h2 : √(d i) * √(d i) = d i := Real.mul_self_sqrt (hd i)
      have h3 : √(d i) ≠ 0 := Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (hd i) (Ne.symm hi))
      simp only [diagonal_apply_eq, ite_true]
      nth_rw 3 [← h2]
      field_simp
    · simp [hij]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Matrix n n ℝ := Matrix.of fun i j => (b j).ofLp i
  have hU : Uᵀ * U = 1 := by
    ext i j
    have h1 := orthonormal_iff_ite.1 b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
    rw [one_apply, ← h1]; rfl
  have hMV : M * V = U * diagonal fun i => √(d i) := by
    ext i j
    rw [mul_diagonal]
    change (M * V).col j i = (b j).ofLp i * √(d j)
    by_cases hj : d j = 0
    · have h1 : (M * V).col j = 0 := dotProduct_self_eq_zero.1 (by rw [hdot, diagonal_apply_eq, hj])
      rw [h1, hj]; simp
    · have h3 : √(d j) ≠ 0 := Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (hd j) (Ne.symm hj))
      rw [hb j hj]
      simp only [v, Pi.smul_apply, smul_eq_mul]
      field_simp
  refine ⟨U, V, fun i => √(d i), (mem_orthogonalGroup_iff' _ _).2 hU,
    (mem_orthogonalGroup_iff' _ _).2 hV, fun i => Real.sqrt_nonneg _, ?_⟩
  rw [← hMV, Matrix.mul_assoc, mul_eq_one_comm.1 hV, Matrix.mul_one]

/-! ### Rotations in the fiber -/

section Rotation

variable {p c : Type*} [Finite p] [DecidableEq p] [Finite c] [DecidableEq c]
  {U V : Matrix n n ℝ} {σ : n → ℝ}

/-- The rotation by `θ` in every pair of coordinates. The index set is split by `e` into pairs,
which are indexed by `p`, and into the coordinates `c` that are not paired. -/
noncomputable def pairRotation (e : Fin 2 × p ⊕ c ≃ n) (θ : ℝ) : Matrix n n ℝ :=
  Matrix.reindex e e (rotary fun _ => θ)

/-- The first family, `M(θ) = U Σ R(θ) Vᵀ`. -/
noncomputable def fiberRotation (U V : Matrix n n ℝ) (σ : n → ℝ) (e : Fin 2 × p ⊕ c ≃ n) (θ : ℝ) :
    Matrix n n ℝ := U * diagonal σ * pairRotation e θ * Vᵀ

omit [Fintype n] [DecidableEq n] [Finite p] [Finite c] in
lemma rotary_mul_transpose [Fintype p] [Fintype c] (θ : p → ℝ) :
    (rotary θ : Matrix (Fin 2 × p ⊕ c) _ ℝ) * (rotary θ)ᵀ = 1 := by
  rw [rotary, fromBlocks_transpose, fromBlocks_multiply, blockDiagonal_transpose]
  simp only [← blockDiagonal_mul, rot_mul_transpose, Matrix.zero_mul, Matrix.mul_zero,
    transpose_zero, transpose_one, Matrix.mul_one, add_zero, zero_add]
  rw [← fromBlocks_one]
  congr 1
  exact blockDiagonal_one

lemma pairRotation_mem (e : Fin 2 × p ⊕ c ≃ n) (θ : ℝ) :
    pairRotation e θ ∈ orthogonalGroup n ℝ := by
  have := Fintype.ofFinite p
  have := Fintype.ofFinite c
  rw [mem_orthogonalGroup_iff, pairRotation]
  change reindex e e _ * (reindex e e _)ᵀ = 1
  simp only [reindex_apply, transpose_submatrix, submatrix_mul_equiv, rotary_mul_transpose]
  simp

omit [Fintype n] [DecidableEq n] [Finite p] [Finite c] in
lemma pairRotation_diag (e : Fin 2 × p ⊕ c ≃ n) (θ : ℝ) (i : Fin 2 × p) :
    pairRotation e θ (e (Sum.inl i)) (e (Sum.inl i)) = Real.cos θ := by
  obtain ⟨i, j⟩ := i
  rw [pairRotation, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, rotary,
    fromBlocks_apply₁₁, blockDiagonal_apply_eq]
  fin_cases i <;> simp [rot]

omit [Finite p] [Finite c] in
/-- `tr(Σ R(θ) Σ) = cos θ tr Σ²`, if the paired coordinates contain all nonzero entries of `Σ`. -/
lemma trace_pairRotation (e : Fin 2 × p ⊕ c ≃ n) (θ : ℝ) (hσ : ∀ k, σ (e (Sum.inr k)) = 0) :
    trace (diagonal σ * pairRotation e θ * diagonal σ) = Real.cos θ * ∑ i, σ i ^ 2 := by
  have h1 : ∀ i, (diagonal σ * pairRotation e θ * diagonal σ) i i =
      Real.cos θ * σ i ^ 2 := by
    intro i
    rw [mul_diagonal, diagonal_mul]
    obtain ⟨j | k, rfl⟩ := e.surjective i
    · rw [pairRotation_diag]; ring
    · rw [hσ]; ring
  rw [mul_sum]
  exact sum_congr rfl fun i _ => h1 i

omit [Finite p] [Finite c] in
/-- `Σ R(π) = -Σ` and `Σ R(0) = Σ`. -/
lemma diagonal_mul_pairRotation (e : Fin 2 × p ⊕ c ≃ n) (hσ : ∀ k, σ (e (Sum.inr k)) = 0) :
    diagonal σ * pairRotation e 0 = diagonal σ ∧
      diagonal σ * pairRotation e Real.pi = -diagonal σ := by
  have h0 : rot 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot]
  have hπ : rot Real.pi = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot]
  constructor
  · rw [pairRotation, rotary]
    simp only [h0]
    rw [show (blockDiagonal fun _ : p => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 from blockDiagonal_one,
      fromBlocks_one]
    simp
  · ext i j
    rw [diagonal_mul, neg_apply]
    obtain ⟨i | k, rfl⟩ := e.surjective i
    · obtain ⟨j | l, rfl⟩ := e.surjective j
      · rw [pairRotation, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, rotary, fromBlocks_apply₁₁, blockDiagonal_apply, hπ]
        by_cases hij : i = j
        · subst hij; simp
        · have h2 : ¬(i.2 = j.2 ∧ i.1 = j.1) := fun h => hij (Prod.ext h.2 h.1)
          have h3 : e (Sum.inl i) ≠ e (Sum.inl j) := fun h => hij (Sum.inl.inj (e.injective h))
          rw [diagonal_apply_ne _ h3]
          split_ifs with h4
          · rw [neg_apply, one_apply_ne fun h => h2 ⟨h4, h⟩]; simp
          · simp
      · have h3 : e (Sum.inl i) ≠ e (Sum.inr l) := fun h => by simpa using e.injective h
        rw [pairRotation, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, rotary, fromBlocks_apply₁₂, diagonal_apply_ne _ h3]
        simp
    · rw [hσ, zero_mul]
      by_cases h : e (Sum.inr k) = j
      · rw [← h, diagonal_apply_eq, hσ, neg_zero]
      · rw [diagonal_apply_ne _ h, neg_zero]

lemma frobSq_diagonal (hU : U ∈ orthogonalGroup n ℝ) (hV : V ∈ orthogonalGroup n ℝ)
    (σ : n → ℝ) : frobSq (U * diagonal σ * Vᵀ) = ∑ i, σ i ^ 2 := by
  rw [frobSq_orthogonal hU (transpose_mem_orthogonalGroup hV)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ i), diagonal_apply_eq]
  intro j _ hji
  rw [diagonal_apply_ne _ hji.symm]; ring

/-- `‖Σ R - Σ‖² = 2 tr Σ² - 2 tr(Σ R Σ)` for orthogonal `R`. -/
lemma frobSq_mul_sub {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) (σ : n → ℝ) :
    frobSq (diagonal σ * R - diagonal σ) =
      2 * ∑ i, σ i ^ 2 - 2 * trace (diagonal σ * R * diagonal σ) := by
  have h1 : R * Rᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hR
  have h2 : trace (diagonal σ * diagonal σ) = ∑ i, σ i ^ 2 := by
    rw [diagonal_mul_diagonal, trace_diagonal]; exact sum_congr rfl fun i _ => (sq _).symm
  have h3 : trace (diagonal σ * Rᵀ * diagonal σ) = trace (diagonal σ * R * diagonal σ) := by
    rw [← trace_transpose]
    simp only [transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]
  rw [← trace_writerGram, writerGram, transpose_sub, transpose_mul, diagonal_transpose]
  have h4 : (diagonal σ * R - diagonal σ) * (Rᵀ * diagonal σ - diagonal σ) =
      diagonal σ * (R * Rᵀ) * diagonal σ - diagonal σ * R * diagonal σ -
        diagonal σ * Rᵀ * diagonal σ + diagonal σ * diagonal σ := by noncomm_ring
  rw [h4, h1, Matrix.mul_one, trace_add, trace_sub, trace_sub, h2, h3]
  ring

/-- Section 6.3, the first family. Let `M = U Σ Vᵀ` with orthogonal `U`, `V`, and let the paired
coordinates contain all nonzero singular values. Then `M(θ) = U Σ R(θ) Vᵀ` has the Gram of `M`, its
relative displacement is `2 sin(θ/2)` for `θ ∈ [0, π]`, and `M(0) = M`, `M(π) = -M`. -/
theorem fiber_rotation (hU : U ∈ orthogonalGroup n ℝ) (hV : V ∈ orthogonalGroup n ℝ)
    (e : Fin 2 × p ⊕ c ≃ n) (hσ : ∀ k, σ (e (Sum.inr k)) = 0) {M : Matrix n n ℝ} (hM : M ≠ 0)
    (hsvd : M = U * diagonal σ * Vᵀ) :
    (∀ θ, writerGram (fiberRotation U V σ e θ) = writerGram M) ∧
    (∀ θ ∈ Set.Icc 0 Real.pi,
      √(frobSq (fiberRotation U V σ e θ - M)) / √(frobSq M) = 2 * Real.sin (θ / 2)) ∧
    fiberRotation U V σ e 0 = M ∧ fiberRotation U V σ e Real.pi = -M := by
  have hV' := transpose_mem_orthogonalGroup hV
  refine ⟨fun θ => ?_, fun θ hθ => ?_, ?_, ?_⟩
  · have h1 : fiberRotation U V σ e θ = M * (V * pairRotation e θ * Vᵀ) := by
      rw [fiberRotation, hsvd]
      calc _ = U * diagonal σ * (1 * pairRotation e θ) * Vᵀ := by
            rw [Matrix.one_mul]
        _ = _ := by
            rw [← mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hV)]
            simp only [Matrix.mul_assoc]
    rw [h1]
    exact (gram_invariance (mul_mem (mul_mem hV (pairRotation_mem e θ)) hV') (one_mem _) 1 M).1
  · have h1 : fiberRotation U V σ e θ - M =
        U * (diagonal σ * pairRotation e θ - diagonal σ) * Vᵀ := by
      rw [fiberRotation, hsvd]; noncomm_ring
    have h2 : 0 < ∑ i, σ i ^ 2 := by
      rw [← frobSq_diagonal hU hV σ, ← hsvd]
      exact lt_of_le_of_ne (frobSq_nonneg M) fun h => hM (frobSq_eq_zero.1 h.symm)
    have h3 : frobSq (fiberRotation U V σ e θ - M) =
        (2 * Real.sin (θ / 2)) ^ 2 * ∑ i, σ i ^ 2 := by
      rw [h1, frobSq_orthogonal hU hV', frobSq_mul_sub (pairRotation_mem e θ),
        trace_pairRotation e θ hσ]
      have h4 := Real.cos_sq (θ / 2)
      rw [mul_div_cancel₀ θ two_ne_zero] at h4
      have h5 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 by linarith]
      ring
    have h4 : 0 ≤ 2 * Real.sin (θ / 2) :=
      mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
        (by linarith [hθ.2, Real.pi_pos]))
    rw [h3, hsvd, frobSq_diagonal hU hV, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h4,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.2 h2).ne']
  · rw [fiberRotation, Matrix.mul_assoc U, (diagonal_mul_pairRotation e hσ).1, hsvd]
  · rw [fiberRotation, Matrix.mul_assoc U, (diagonal_mul_pairRotation e hσ).2, hsvd, Matrix.mul_neg,
      Matrix.neg_mul]

/-- Section 6.3: the path changes `Mᵀ M` at `θ`, unless `sin θ = 0` or the two singular values of
every pair are equal. -/
theorem fiber_rotation_readerGram (hU : U ∈ orthogonalGroup n ℝ) (hV : V ∈ orthogonalGroup n ℝ)
    (e : Fin 2 × p ⊕ c ≃ n) {M : Matrix n n ℝ} (hsvd : M = U * diagonal σ * Vᵀ) (θ : ℝ) :
    readerGram (fiberRotation U V σ e θ) = readerGram M ↔
      ∀ j, Real.sin θ = 0 ∨ σ (e (Sum.inl (0, j))) ^ 2 = σ (e (Sum.inl (1, j))) ^ 2 := by
  have hUU : Uᵀ * U = 1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hU)
  have hVV : Vᵀ * V = 1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hV)
  set R := pairRotation e θ with hR
  have hRR : R * Rᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 (pairRotation_mem e θ)
  have hRR' : Rᵀ * R = 1 := mul_eq_one_comm.1 hRR
  set D := diagonal fun i => σ i * σ i with hD
  have h1 : readerGram (fiberRotation U V σ e θ) = V * (Rᵀ * D * R) * Vᵀ := by
    rw [hD, ← diagonal_mul_diagonal]
    calc _ = V * Rᵀ * diagonal σ * (Uᵀ * U) * (diagonal σ * R * Vᵀ) := by
          simp only [readerGram, fiberRotation, transpose_mul, transpose_transpose,
            diagonal_transpose, Matrix.mul_assoc, ← hR]
      _ = _ := by rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h2 : readerGram M = V * D * Vᵀ := by
    rw [hD, ← diagonal_mul_diagonal, hsvd]
    calc _ = V * diagonal σ * (Uᵀ * U) * (diagonal σ * Vᵀ) := by
          simp only [readerGram, transpose_mul, transpose_transpose,
            diagonal_transpose, Matrix.mul_assoc]
      _ = _ := by rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h3 : readerGram (fiberRotation U V σ e θ) = readerGram M ↔ D * R = R * D := by
    rw [h1, h2]
    constructor
    · intro h
      have h4 : Rᵀ * D * R = D := by
        calc Rᵀ * D * R = Vᵀ * V * (Rᵀ * D * R) * (Vᵀ * V) := by
              rw [hVV, Matrix.one_mul, Matrix.mul_one]
          _ = Vᵀ * (V * (Rᵀ * D * R) * Vᵀ) * V := by simp only [Matrix.mul_assoc]
          _ = Vᵀ * V * D * (Vᵀ * V) := by rw [h]; simp only [Matrix.mul_assoc]
          _ = D := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
      calc D * R = R * Rᵀ * (D * R) := by rw [hRR, Matrix.one_mul]
        _ = R * (Rᵀ * D * R) := by simp only [Matrix.mul_assoc]
        _ = R * D := by rw [h4]
    · intro h
      rw [Matrix.mul_assoc Rᵀ, h, ← Matrix.mul_assoc Rᵀ, hRR', Matrix.one_mul]
  have h4 : D * R = R * D ↔ ∀ i j, (σ i * σ i - σ j * σ j) * R i j = 0 := by
    rw [← Matrix.ext_iff]
    refine forall₂_congr fun i j => ?_
    rw [hD, diagonal_mul, mul_diagonal]
    constructor <;> intro h <;> linear_combination h
  rw [h3, h4]
  constructor
  · intro h j
    have h5 := h (e (Sum.inl (0, j))) (e (Sum.inl (1, j)))
    rw [hR, pairRotation, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, rotary, fromBlocks_apply₁₁, blockDiagonal_apply_eq] at h5
    rcases mul_eq_zero.1 h5 with h6 | h6
    · right; linear_combination h6
    · left; simpa [rot] using h6
  · intro h i j
    obtain ⟨i | k, rfl⟩ := e.surjective i <;> obtain ⟨j | l, rfl⟩ := e.surjective j <;>
      rw [hR, pairRotation, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, rotary]
    · obtain ⟨a, i⟩ := i
      obtain ⟨b, j⟩ := j
      rw [fromBlocks_apply₁₁, blockDiagonal_apply]
      split_ifs with hij
      · have hij' : i = j := hij
        subst hij'
        rcases h i with h5 | h5
        · fin_cases a <;> fin_cases b <;> simp [rot, h5]
        · fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, sub_self, zero_mul]
          · rw [show σ (e (Sum.inl (0, i))) * σ (e (Sum.inl (0, i))) -
              σ (e (Sum.inl (1, i))) * σ (e (Sum.inl (1, i))) = 0 by linear_combination h5,
              zero_mul]
          · rw [show σ (e (Sum.inl (1, i))) * σ (e (Sum.inl (1, i))) -
              σ (e (Sum.inl (0, i))) * σ (e (Sum.inl (0, i))) = 0 by linear_combination -h5,
              zero_mul]
      · simp
    · simp
    · simp
    · by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl]

/-- "`θ ∈ [0, π]` sweeps every relative displacement from `0` to `2`." -/
theorem exists_displacement {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    ∃ θ ∈ Set.Icc 0 Real.pi, 2 * Real.sin (θ / 2) = t := by
  refine ⟨2 * Real.arcsin (t / 2), ⟨?_, ?_⟩, ?_⟩
  · have := Real.arcsin_nonneg.2 (div_nonneg ht.1 zero_le_two)
    linarith
  · have := Real.arcsin_le_pi_div_two (t / 2)
    linarith
  · rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith [ht.1])
      (by linarith [ht.2])]
    ring

end Rotation

/-! ### Sign patterns -/

/-- Section 6.3, the second family. Let `M = U Σ Vᵀ` with orthogonal `U`, `V`, and let
`E = diag(ε)` with `ε_i = ±1`. Then `M' = U Σ E Vᵀ` has the same `M Mᵀ` and the same `Mᵀ M` as `M`,
and its relative displacement is `2 √φ`, where `φ` is the part of `‖M‖²` in the directions with
`ε_i = -1`. The full flip is `E = -I`. -/
theorem fiber_sign {U V : Matrix n n ℝ} {σ ε : n → ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hV : V ∈ orthogonalGroup n ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) {M : Matrix n n ℝ}
    (hsvd : M = U * diagonal σ * Vᵀ) :
    writerGram (U * diagonal σ * diagonal ε * Vᵀ) = writerGram M ∧
    readerGram (U * diagonal σ * diagonal ε * Vᵀ) = readerGram M ∧
    √(frobSq (U * diagonal σ * diagonal ε * Vᵀ - M)) / √(frobSq M) =
      2 * √((∑ i with ε i = -1, σ i ^ 2) / frobSq M) ∧
    U * diagonal σ * diagonal (fun _ => -1) * Vᵀ = -M := by
  have hV' := transpose_mem_orthogonalGroup hV
  have hUU : Uᵀ * U = 1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hU)
  have hVV : Vᵀ * V = 1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hV)
  have hsq : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  have hprod : ∀ τ : n → ℝ, writerGram (U * diagonal τ * Vᵀ) =
      U * diagonal (fun i => τ i * τ i) * Uᵀ ∧ readerGram (U * diagonal τ * Vᵀ) =
      V * diagonal (fun i => τ i * τ i) * Vᵀ := by
    intro τ
    rw [← diagonal_mul_diagonal]
    constructor
    · calc _ = U * diagonal τ * (Vᵀ * V) * (diagonal τ * Uᵀ) := by
            simp only [writerGram, transpose_mul, transpose_transpose, diagonal_transpose,
              Matrix.mul_assoc]
        _ = _ := by rw [hVV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    · calc _ = V * diagonal τ * (Uᵀ * U) * (diagonal τ * Vᵀ) := by
            simp only [readerGram, transpose_mul, transpose_transpose, diagonal_transpose,
              Matrix.mul_assoc]
        _ = _ := by rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h1 : U * diagonal σ * diagonal ε * Vᵀ = U * diagonal (fun i => σ i * ε i) * Vᵀ := by
    rw [Matrix.mul_assoc U, diagonal_mul_diagonal]
  have h2 : (fun i => σ i * ε i * (σ i * ε i)) = fun i => σ i * σ i := by
    ext i; linear_combination σ i * σ i * hsq i
  refine ⟨by rw [h1, hsvd, (hprod _).1, (hprod _).1, h2],
    by rw [h1, hsvd, (hprod _).2, (hprod _).2, h2], ?_, ?_⟩
  · have h3 : U * diagonal σ * diagonal ε * Vᵀ - M =
        U * diagonal (fun i => σ i * ε i - σ i) * Vᵀ := by
      rw [h1, hsvd, ← diagonal_sub]; noncomm_ring
    have h4 : ∑ i, (σ i * ε i - σ i) ^ 2 = 2 ^ 2 * ∑ i with ε i = -1, σ i ^ 2 := by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rcases hε i with h | h
      · rw [h, ite_eq_right (by norm_num)]; ring
      · rw [h, ite_eq_left rfl]; ring
    rw [h3, frobSq_diagonal hU hV, h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two,
      mul_div_assoc, Real.sqrt_div (sum_nonneg fun i _ => sq_nonneg _)]
  · rw [show diagonal (fun _ : n => (-1 : ℝ)) = -1 by
      rw [← diagonal_one, ← diagonal_neg], hsvd]
    simp

end CommunicationTransport
