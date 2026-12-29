/-
"Beyond the Communication Map", tools for Sections 4 and 5: square roots of real
positive semidefinite matrices and the trace form.

The square root `root A` is Mathlib's `CFC.sqrt`, the functional calculus with the square root, that
is, the root is taken on the eigenvalues.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

namespace CommunicationTransport

open Matrix
open scoped MatrixOrder

variable {m n : Type*} [Fintype m] [Fintype n] {A B R : Matrix n n ℝ}

open scoped Classical in
/-- The positive semidefinite square root `A^{1/2}` of a positive semidefinite matrix `A`. -/
noncomputable def root (A : Matrix n n ℝ) : Matrix n n ℝ := CFC.sqrt A

omit [Fintype n] in
lemma transpose_of_posSemidef (hA : A.PosSemidef) : Aᵀ = A := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian.eq

omit [Fintype n] in
lemma transpose_of_posDef (hA : A.PosDef) : Aᵀ = A := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian.eq

/-! ### Square roots -/

lemma root_posSemidef (A : Matrix n n ℝ) : (root A).PosSemidef := by
  classical exact (CFC.sqrt_nonneg A).posSemidef

lemma root_transpose (A : Matrix n n ℝ) : (root A)ᵀ = root A :=
  transpose_of_posSemidef (root_posSemidef A)

lemma root_mul_root (hA : A.PosSemidef) : root A * root A = A := by
  classical exact CFC.sqrt_mul_sqrt_self A hA.nonneg

lemma root_eq (hB : B.PosSemidef) (h : B * B = A) : root A = B := by
  classical exact CFC.sqrt_unique h hB.nonneg

lemma root_posDef (hA : A.PosDef) : (root A).PosDef := by
  classical
  exact isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.sqrt A hA.isStrictlyPositive)

lemma root_one [DecidableEq n] : root (1 : Matrix n n ℝ) = 1 := root_eq PosSemidef.one (one_mul 1)

lemma root_smul (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : root (c • A) = √c • root A := by
  refine root_eq ((root_posSemidef A).smul (Real.sqrt_nonneg c)) ?_
  rw [smul_mul_smul_comm, Real.mul_self_sqrt hc, root_mul_root hA]

omit [Fintype m] in
lemma posSemidef_conj [Finite m] (hA : A.PosSemidef) (R : Matrix m n ℝ) :
    (R * A * Rᵀ).PosSemidef := by
  simpa using hA.mul_mul_conjTranspose_same R

lemma posSemidef_conj_symm (hA : A.PosSemidef) (hB : Bᵀ = B) : (B * A * B).PosSemidef := by
  have h := posSemidef_conj hA B
  rwa [hB] at h

lemma posDef_conj [DecidableEq n] (hA : A.PosDef) (hR : IsUnit R) : (R * A * Rᵀ).PosDef :=
  (IsUnit.posDef_star_right_conjugate_iff hR).2 hA

lemma posDef_conj_root (hA : A.PosDef) (hB : B.PosDef) : (root A * B * root A).PosDef := by
  classical
  have h := posDef_conj hB (root_posDef hA).isUnit
  rwa [root_transpose] at h

/-- The square root is equivariant under orthogonal conjugation. -/
lemma root_conj [DecidableEq n] (hA : A.PosSemidef) (hR : Rᵀ * R = 1) :
    root (R * A * Rᵀ) = R * root A * Rᵀ := by
  refine root_eq (posSemidef_conj (root_posSemidef A) R) ?_
  calc R * root A * Rᵀ * (R * root A * Rᵀ)
      = R * root A * (Rᵀ * R) * root A * Rᵀ := by simp only [Matrix.mul_assoc]
    _ = R * (root A * root A) * Rᵀ := by rw [hR, Matrix.mul_one, Matrix.mul_assoc R]
    _ = _ := by rw [root_mul_root hA]

lemma commute_root (h : Commute A B) : Commute (root A) B := by
  classical
  rw [root, CFC.sqrt_eq_cfc]
  exact h.cfc_nnreal _

/-- The square roots commute exactly when the matrices do. -/
lemma commute_root_iff (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Commute (root A) (root B) ↔ Commute A B := by
  refine ⟨fun h => ?_, fun h => (commute_root (commute_root h).symm).symm⟩
  rw [← root_mul_root hA, ← root_mul_root hB]
  exact (h.mul_right h).mul_left (h.mul_right h)

/-! ### Inverses of positive definite matrices -/

section
variable [DecidableEq n]

lemma isUnit_det_of_posDef (hA : A.PosDef) : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA.isUnit

lemma inv_mul_of_posDef (hA : A.PosDef) : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_det_of_posDef hA)

lemma mul_inv_of_posDef (hA : A.PosDef) : A * A⁻¹ = 1 := mul_nonsing_inv A (isUnit_det_of_posDef hA)

omit [Fintype n] in
/-- Adding a ridge to a positive semidefinite matrix makes it positive definite. -/
lemma posDef_ridge [Finite n] (hA : A.PosSemidef) {ρ : ℝ} (hρ : 0 < ρ) :
    (A + ρ • (1 : Matrix n n ℝ)).PosDef :=
  PosDef.posSemidef_add hA (PosDef.one.smul hρ)

end

/-! ### The trace form -/

lemma trace_mul_transpose_self (M : Matrix n m ℝ) : trace (M * Mᵀ) = ∑ i, ∑ j, M i j ^ 2 := by
  simp [trace, mul_apply, pow_two]

lemma trace_mul_transpose_self_eq_zero {M : Matrix n m ℝ} : trace (M * Mᵀ) = 0 ↔ M = 0 := by
  have := trace_mul_conjTranspose_self_eq_zero_iff (A := M)
  simpa using this

omit [Fintype n] in
lemma mul_transpose_self_eq_zero {M : Matrix n m ℝ} : M * Mᵀ = 0 ↔ M = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  ext i j
  have h1 : M i ⬝ᵥ M i = 0 := congrFun (congrFun h i) i
  exact congrFun (dotProduct_self_eq_zero.1 h1) j

/-- `tr(AB) = ‖A^{1/2} B^{1/2}‖²` for positive semidefinite `A` and `B`. -/
lemma trace_mul_eq_sum_sq (hA : A.PosSemidef) (hB : B.PosSemidef) :
    trace (A * B) = ∑ i, ∑ j, (root A * root B) i j ^ 2 := by
  rw [← trace_mul_transpose_self, transpose_mul, root_transpose, root_transpose]
  conv_lhs => rw [← root_mul_root hA, ← root_mul_root hB]
  rw [Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma trace_mul_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ trace (A * B) := by
  rw [trace_mul_eq_sum_sq hA hB]; positivity

end CommunicationTransport
