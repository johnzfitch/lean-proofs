/-
"Entropy-Stratified Filesystem Reconstruction", Section 4.3: the condition on the step size of the
rank-one kernel update. For a positive definite `K` and a vector `u ≠ 0`, the matrix `K - η u uᵀ` is
positive definite exactly when `η < 1 / (uᵀ K⁻¹ u)`.

One direction tests the new matrix on `K⁻¹ u`. The other is the Cauchy-Schwarz inequality for the
inner product of `K`, `(uᵀ x)² ≤ (uᵀ K⁻¹ u) (xᵀ K x)`.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef

namespace EntropyStratified

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The facts about `v = K⁻¹ u` that both directions use: `K v = u`, and `xᵀ K v = uᵀ x`. -/
lemma mulVec_inv {K : Matrix n n ℝ} (hK : K.PosDef) (u : n → ℝ) : K *ᵥ (K⁻¹ *ᵥ u) = u := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det K).1 hK.isUnit), one_mulVec]

omit [DecidableEq n] in
lemma dotProduct_mulVec_comm {K : Matrix n n ℝ} (hK : K.PosDef) (x y : n → ℝ) :
    x ⬝ᵥ K *ᵥ y = y ⬝ᵥ K *ᵥ x := by
  have hT : Kᵀ = K := by simpa [conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

omit [DecidableEq n] in
lemma dotProduct_mulVec_self_pos {K : Matrix n n ℝ} (hK : K.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ K *ᵥ x := by
  simpa using hK.dotProduct_mulVec_pos hx

/-- `uᵀ K⁻¹ u > 0` for `u ≠ 0`. -/
lemma inv_form_pos {K : Matrix n n ℝ} (hK : K.PosDef) {u : n → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ K⁻¹ *ᵥ u :=
  dotProduct_mulVec_self_pos hK.inv hu

/-- Cauchy-Schwarz for a positive definite matrix: `(uᵀ x)² ≤ (uᵀ K⁻¹ u) (xᵀ K x)`. -/
lemma sq_dotProduct_le {K : Matrix n n ℝ} (hK : K.PosDef) (u x : n → ℝ) :
    (u ⬝ᵥ x) ^ 2 ≤ (u ⬝ᵥ K⁻¹ *ᵥ u) * (x ⬝ᵥ K *ᵥ x) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  set v := K⁻¹ *ᵥ u with hv
  set c := u ⬝ᵥ v with hc
  have hc0 : 0 < c := inv_form_pos hK hu
  have hKv : K *ᵥ v = u := mulVec_inv hK u
  have h1 : 0 ≤ (c • x - (u ⬝ᵥ x) • v) ⬝ᵥ K *ᵥ (c • x - (u ⬝ᵥ x) • v) := by
    rcases eq_or_ne (c • x - (u ⬝ᵥ x) • v) 0 with h | h
    · rw [h]; simp
    · exact (dotProduct_mulVec_self_pos hK h).le
  have h2 : v ⬝ᵥ K *ᵥ x = u ⬝ᵥ x := by
    rw [dotProduct_mulVec_comm hK, hKv, dotProduct_comm]
  have h3 : (c • x - (u ⬝ᵥ x) • v) ⬝ᵥ K *ᵥ (c • x - (u ⬝ᵥ x) • v) =
      c * (c * (x ⬝ᵥ K *ᵥ x) - (u ⬝ᵥ x) ^ 2) := by
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hKv, h2]
    rw [dotProduct_comm x u, dotProduct_comm v u, ← hc]
    ring
  rw [h3] at h1
  linarith [nonneg_of_mul_nonneg_right h1 hc0]

/-- Section 4.3: for a positive definite `K` and `u ≠ 0`, the updated kernel `K - η u uᵀ` is
positive definite exactly when `η < 1 / (uᵀ K⁻¹ u)`. -/
theorem posDef_update_iff {K : Matrix n n ℝ} (hK : K.PosDef) {u : n → ℝ} (hu : u ≠ 0) (η : ℝ) :
    (K - η • vecMulVec u u).PosDef ↔ η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u) := by
  have hc0 := inv_form_pos hK hu
  have form : ∀ x : n → ℝ, x ⬝ᵥ (K - η • vecMulVec u u) *ᵥ x =
      x ⬝ᵥ K *ᵥ x - η * (u ⬝ᵥ x) ^ 2 := by
    intro x
    rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul]
    simp only [op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm x u]
    ring
  rw [lt_div_iff₀ hc0]
  constructor
  · intro h
    have hv : K⁻¹ *ᵥ u ≠ 0 := fun h0 => hu (by rw [← mulVec_inv hK u, h0, mulVec_zero])
    have h1 := dotProduct_mulVec_self_pos h hv
    rw [form, mulVec_inv hK u, dotProduct_comm (K⁻¹ *ᵥ u) u] at h1
    nlinarith
  · intro h
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
    · refine hK.isHermitian.sub ?_
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul,
        transpose_vecMulVec]
    · have h1 := dotProduct_mulVec_self_pos hK hx
      have h2 := sq_dotProduct_le hK u x
      rw [star_trivial, form]
      rcases le_or_gt η 0 with h0 | h0
      · nlinarith [mul_nonneg (neg_nonneg.2 h0) (sq_nonneg (u ⬝ᵥ x))]
      · nlinarith [mul_le_mul_of_nonneg_left h2 h0.le, mul_lt_mul_of_pos_right h h1]

end EntropyStratified
