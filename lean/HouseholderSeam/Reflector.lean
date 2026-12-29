/-
"The Householder Seam is the Self-Cup of the Tautological Class", Sections 4 to 6: the Householder
reflector `H(u) = I - 2uuᵀ/uᵀu` as a matrix.

Definition 4.1 (`hou`, an orthogonal involution of determinant `-1`, the reflection in `u^⊥`), the
algebraic part of Lemma 4.1 (`H(cu) = H(u)`, `H(u)` determines the line of `u`,
`H(Ru) = R H(u) Rᵀ`), the eigenspaces of Lemma 5.1, the two unit `-1` eigenvectors of Lemma 6.1, and
the remark after Lemma 6.1 on the two vectors of the QR algorithm.

Vectors are functions `Fin m → ℝ`, and `u ⬝ᵥ u` is `uᵀu`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.UnitaryGroup

namespace HouseholderSeam

open Matrix

variable {m : ℕ} {u v : Fin m → ℝ}

/-- **Definition 4.1.** The Householder reflector `H(u) = I - 2uuᵀ/uᵀu`. For `u = 0` the formula
gives the identity, so statements about reflectors assume `u ≠ 0`. -/
noncomputable def hou (u : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u

lemma dot_self_pos (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  have h : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  exact lt_of_le_of_ne h fun h0 => hu (dotProduct_self_eq_zero.1 h0.symm)

lemma one_sub_hou_apply (u : Fin m → ℝ) (i j : Fin m) :
    (1 - hou u) i j = 2 / (u ⬝ᵥ u) * (u i * u j) := by
  simp [hou, vecMulVec_apply]

lemma hou_mulVec (u v : Fin m → ℝ) :
    hou u *ᵥ v = v - (2 * (u ⬝ᵥ v) / (u ⬝ᵥ u)) • u := by
  rw [hou, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  congr 2; ring

/-- `H(cu) = H(u)` for every scalar `c ≠ 0`. -/
theorem hou_smul {c : ℝ} (hc : c ≠ 0) (u : Fin m → ℝ) : hou (c • u) = hou u := by
  have : 2 / (c • u ⬝ᵥ c • u) * (c * c) = 2 / (u ⬝ᵥ u) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [hou, hou, smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul, mul_assoc, this]

lemma hou_neg (u : Fin m → ℝ) : hou (-u) = hou u := by
  rw [← hou_smul (neg_ne_zero.2 one_ne_zero) u, neg_one_smul]

lemma hou_transpose (u : Fin m → ℝ) : (hou u)ᵀ = hou u := by
  rw [hou, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

/-- `H(u)² = I`. -/
theorem hou_mul_self (u : Fin m → ℝ) : hou u * hou u = 1 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [hou]
  have h := (dot_self_pos hu).ne'
  have h1 : vecMulVec u u * vecMulVec u u = (u ⬝ᵥ u) • vecMulVec u u := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have h2 : 2 / (u ⬝ᵥ u) * (2 / (u ⬝ᵥ u)) * (u ⬝ᵥ u) = 2 / (u ⬝ᵥ u) + 2 / (u ⬝ᵥ u) := by
    field_simp; norm_num
  rw [hou, sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, h1, smul_smul,
    smul_smul, h2]
  module

/-- `H(u) ∈ O(m)`. -/
theorem hou_mem_orthogonalGroup (u : Fin m → ℝ) : hou u ∈ orthogonalGroup (Fin m) ℝ := by
  rw [mem_orthogonalGroup_iff, hou_transpose, hou_mul_self]

/-- `det H(u) = -1`. -/
theorem det_hou (hu : u ≠ 0) : (hou u).det = -1 := by
  have h := (dot_self_pos hu).ne'
  rw [hou, sub_eq_add_neg, ← neg_smul, ← smul_vecMulVec, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul, neg_mul,
    div_mul_cancel₀ _ h]
  norm_num

/-- `H(u)` is the orthogonal reflection in the hyperplane `u^⊥`. -/
theorem hou_eq_reflection (u v : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (hou u.ofLp *ᵥ v.ofLp) = (Submodule.span ℝ {u})ᗮ.reflection v := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hou_mulVec]
  have h1 : inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have h2 : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [h1]
  ext i
  simp [h2]
  ring

/-! ### The eigenspaces -/

/-- **Lemma 5.1.** `ker (H(u) + I) = ℝu`. -/
theorem ker_hou_add_one (hu : u ≠ 0) :
    LinearMap.ker (hou u + 1).mulVecLin = Submodule.span ℝ {u} := by
  have h := (dot_self_pos hu).ne'
  ext v
  rw [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, hou_mulVec,
    Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨(u ⬝ᵥ v) / (u ⬝ᵥ u), ?_⟩
    have h2 : (2 : ℝ) • v = (2 * (u ⬝ᵥ v) / (u ⬝ᵥ u)) • u := by
      rw [← sub_eq_zero, ← hv]; module
    rw [← smul_right_injective _ (two_ne_zero' ℝ) |>.eq_iff]
    simp only [h2, smul_smul]
    congr 1; ring
  · rintro ⟨c, rfl⟩
    rw [dotProduct_smul, smul_eq_mul]
    have : 2 * (c * (u ⬝ᵥ u)) / (u ⬝ᵥ u) = 2 * c := by field_simp
    rw [this]; module

/-- **Lemma 5.1.** The `+1` eigenspace of `H(u)` is `u^⊥`. -/
theorem ker_hou_sub_one (hu : u ≠ 0) (v : Fin m → ℝ) :
    v ∈ LinearMap.ker (hou u - 1).mulVecLin ↔ u ⬝ᵥ v = 0 := by
  have h := (dot_self_pos hu).ne'
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, hou_mulVec, sub_sub_cancel_left,
    neg_eq_zero, smul_eq_zero_iff_left hu]
  simp [h]

/-- `H(u)` determines the line of `u`, and only that. -/
theorem hou_eq_iff (hu : u ≠ 0) (hv : v ≠ 0) : hou u = hou v ↔ ∃ c : ℝ, c ≠ 0 ∧ v = c • u := by
  constructor
  · intro h
    have h1 : v ∈ LinearMap.ker (hou u + 1).mulVecLin := by
      rw [h, ker_hou_add_one hv]; exact Submodule.mem_span_singleton_self v
    rw [ker_hou_add_one hu, Submodule.mem_span_singleton] at h1
    obtain ⟨c, rfl⟩ := h1
    exact ⟨c, fun hc => hv (by rw [hc, zero_smul]), rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (hou_smul hc u).symm

/-- `H(Ru) = R H(u) Rᵀ` for `R ∈ O(m)`. -/
theorem hou_conj {R : Matrix (Fin m) (Fin m) ℝ} (hR : R ∈ orthogonalGroup (Fin m) ℝ)
    (u : Fin m → ℝ) : hou (R *ᵥ u) = R * hou u * Rᵀ := by
  have h1 : R * Rᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hR
  have h2 : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' _ _).1 hR
  have h3 : (R *ᵥ u) ⬝ᵥ (R *ᵥ u) = u ⬝ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, one_mulVec]
  rw [hou, hou, h3, mul_sub, mul_one, sub_mul, h1, mul_smul_comm, smul_mul_assoc, mul_vecMulVec,
    vecMulVec_mul, vecMul_transpose]

/-- **Lemma 6.1.** The unit `-1` eigenvectors of `H(u)` are `u/‖u‖` and `-u/‖u‖`. -/
theorem unit_eigenvector_iff (hu : u ≠ 0) (v : Fin m → ℝ) :
    (hou u *ᵥ v = -v ∧ v ⬝ᵥ v = 1) ↔
      v = (√(u ⬝ᵥ u))⁻¹ • u ∨ v = -((√(u ⬝ᵥ u))⁻¹ • u) := by
  have h := dot_self_pos hu
  have hs : (√(u ⬝ᵥ u))⁻¹ * (√(u ⬝ᵥ u))⁻¹ * (u ⬝ᵥ u) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']
  have key : hou u *ᵥ v = -v ↔ ∃ c : ℝ, c • u = v := by
    rw [← Submodule.mem_span_singleton, ← ker_hou_add_one hu, LinearMap.mem_ker, mulVecLin_apply,
      add_mulVec, one_mulVec, eq_neg_iff_add_eq_zero]
  rw [key]
  constructor
  · rintro ⟨⟨c, rfl⟩, h1⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← hs] at h1
    rcases mul_self_eq_mul_self_iff.1 (mul_right_cancel₀ h.ne' h1) with h2 | h2
    · exact Or.inl (by rw [h2])
    · exact Or.inr (by rw [h2, neg_smul])
  · rintro (rfl | rfl)
    · refine ⟨⟨_, rfl⟩, ?_⟩
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs]
    · refine ⟨⟨-(√(u ⬝ᵥ u))⁻¹, by rw [neg_smul]⟩, ?_⟩
      rw [neg_dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hs]

/-- `H(u) = I - 2ûûᵀ` for a unit vector `û`. -/
lemma hou_unit (h : u ⬝ᵥ u = 1) : hou u = 1 - (2 : ℝ) • vecMulVec u u := by
  rw [hou, h, div_one]

/-! ### The two vectors of the QR algorithm -/

/-- The remark after Lemma 6.1: for `α² = ‖x‖²` and a unit vector `e`, the two vectors `x - αe` and
`x + αe` between which Householder QR chooses are orthogonal. -/
theorem qr_vectors_orthogonal {x e : Fin m → ℝ} {α : ℝ} (he : e ⬝ᵥ e = 1) (hα : α ^ 2 = x ⬝ᵥ x) :
    (x - α • e) ⬝ᵥ (x + α • e) = 0 := by
  simp only [sub_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, he,
    dotProduct_comm e x, ← hα]
  ring

/-- The remark after Lemma 6.1: if both vectors are nonzero, they give two different reflectors. -/
theorem qr_reflectors_ne {x e : Fin m → ℝ} {α : ℝ} (he : e ⬝ᵥ e = 1) (hα : α ^ 2 = x ⬝ᵥ x)
    (h1 : x - α • e ≠ 0) (h2 : x + α • e ≠ 0) : hou (x - α • e) ≠ hou (x + α • e) := by
  rw [Ne, hou_eq_iff h1 h2]
  rintro ⟨c, hc, h⟩
  have h3 := qr_vectors_orthogonal he hα
  rw [h, dotProduct_smul, smul_eq_mul] at h3
  exact (mul_ne_zero hc (dot_self_pos h1).ne') h3

end HouseholderSeam
