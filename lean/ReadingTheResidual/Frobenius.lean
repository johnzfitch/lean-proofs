/-
The Frobenius norm of a real matrix, as the root of the sum of the squares of the entries. The
other files use the operator norm or no norm at all, so the Frobenius norm is a separate function
there; `frob_eq_norm` says that it is Mathlib's Frobenius norm.
-/
import Mathlib.Analysis.Matrix.Normed

namespace ReadingTheResidual

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The sum of the squares of the entries. -/
def frobSq (M : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- The Frobenius norm `‖M‖_F`. -/
noncomputable def frob (M : Matrix m n ℝ) : ℝ := √(frobSq M)

lemma frobSq_nonneg (M : Matrix m n ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frob_nonneg (M : Matrix m n ℝ) : 0 ≤ frob M := Real.sqrt_nonneg _

lemma frobSq_eq_zero_iff {M : Matrix m n ℝ} : frobSq M = 0 ↔ M = 0 := by
  have h : ∀ i, 0 ≤ ∑ j, M i j ^ 2 := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [frobSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i]
  simp only [Finset.mem_univ, true_imp_iff,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, sq_eq_zero_iff]
  exact ⟨fun h => Matrix.ext h, fun h i j => by rw [h, Matrix.zero_apply]⟩

lemma frob_eq_zero_iff {M : Matrix m n ℝ} : frob M = 0 ↔ M = 0 := by
  rw [frob, Real.sqrt_eq_zero (frobSq_nonneg M), frobSq_eq_zero_iff]

lemma frob_le_frob_iff {m' n' : Type*} [Fintype m'] [Fintype n'] {M : Matrix m n ℝ}
    {N : Matrix m' n' ℝ} : frob M ≤ frob N ↔ frobSq M ≤ frobSq N :=
  Real.sqrt_le_sqrt_iff (frobSq_nonneg N)

/-- `frobSq M = tr(M Mᵀ)`. -/
lemma frobSq_eq_trace (M : Matrix m n ℝ) : frobSq M = (M * M.transpose).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

open scoped Matrix.Norms.Frobenius in
/-- `frob` is the Frobenius norm of Mathlib. -/
theorem frob_eq_norm (M : Matrix m n ℝ) : frob M = ‖M‖ := by
  rw [Matrix.frobenius_norm_def, frob, frobSq, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

end ReadingTheResidual
