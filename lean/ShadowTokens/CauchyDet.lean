/-
"Shadow Tokens: Mathematical Proofs", Section 7.4, the last sentence: a lower bound for the
eigenvalues of the kernel operators. This file has Cauchy's determinant `det[1/(x_i + y_j)]`.

What is needed is not the product formula but the step from `n` to `n + 1` points
(`det_cauchy_succ`): the determinant with one more row and one more column is the smaller one times
an explicit factor. The proof is one step of Gaussian elimination. By induction the kernel
`1/(x(t) + x(s))` with a positive, strictly increasing `x` is strictly totally positive
(`stp_cauchyKer`).
-/
import EichlerKernel.STP

namespace ShadowTokens

open EichlerKernel

/-- The matrix `1/(x_i + y_j)`. -/
noncomputable def cauchyMat {n : ℕ} (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (x i + y j)⁻¹

/-- The factor between the Cauchy determinants of order `n` and `n + 1`. -/
lemma det_cauchy_succ {n : ℕ} (x y : Fin (n + 1) → ℝ) (h : ∀ i j, x i + y j ≠ 0) :
    (cauchyMat x y).det = (x 0 + y 0)⁻¹ *
      ((∏ i : Fin n, (x i.succ - x 0) / (x i.succ + y 0)) *
        ((∏ j : Fin n, (y j.succ - y 0) / (x 0 + y j.succ)) *
          (cauchyMat (fun i => x i.succ) fun j => y j.succ).det)) := by
  let c : Fin (n + 1) → ℝ := Fin.cons 0 fun i => -((x 0 + y 0) / (x i.succ + y 0))
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => cauchyMat x y i j + c i * cauchyMat x y 0 j
  have h1 : A.det = (cauchyMat x y).det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun i j => rfl
  have h2 : ∀ i : Fin n, A i.succ 0 = 0 := by
    intro i
    have := h 0 0
    have := h i.succ 0
    simp only [A, c, cauchyMat, Matrix.of_apply, Fin.cons_succ]
    field_simp
    ring
  have h3 : A.submatrix Fin.succ Fin.succ = Matrix.of fun i j : Fin n =>
      (x i.succ - x 0) / (x i.succ + y 0) * (Matrix.of fun i j : Fin n =>
        (y j.succ - y 0) / (x 0 + y j.succ) *
          cauchyMat (fun i => x i.succ) (fun j => y j.succ) i j) i j := by
    ext i j
    have := h 0 j.succ
    have := h i.succ 0
    have := h i.succ j.succ
    simp only [A, c, cauchyMat, Matrix.of_apply, Fin.cons_succ, Matrix.submatrix_apply]
    field_simp
    ring
  rw [← h1, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · rw [Fin.succAbove_zero, h3, Matrix.det_mul_column, Matrix.det_mul_row]
    simp [A, c, cauchyMat]
  · intro i _
    rw [h2 i]
    ring

/-- The determinants `det[1/(x_i + y_j)]` with positive increasing `x` and `y` are positive. -/
lemma det_cauchy_pos : ∀ {n : ℕ} (x y : Fin n → ℝ), (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    StrictMono x → StrictMono y → 0 < (cauchyMat x y).det
  | 0, x, y, _, _, _, _ => by simp
  | n + 1, x, y, hx, hy, hxm, hym => by
    rw [det_cauchy_succ x y fun i j => (add_pos (hx i) (hy j)).ne']
    have h1 := det_cauchy_pos (fun i => x i.succ) (fun j => y j.succ) (fun i => hx _)
      (fun i => hy _) (fun i j hij => hxm (Fin.succ_lt_succ_iff.2 hij))
      (fun i j hij => hym (Fin.succ_lt_succ_iff.2 hij))
    have h2 : 0 < ∏ i : Fin n, (x i.succ - x 0) / (x i.succ + y 0) :=
      Finset.prod_pos fun i _ => div_pos (sub_pos.2 (hxm i.succ_pos)) (add_pos (hx _) (hy _))
    have h3 : 0 < ∏ j : Fin n, (y j.succ - y 0) / (x 0 + y j.succ) :=
      Finset.prod_pos fun i _ => div_pos (sub_pos.2 (hym i.succ_pos)) (add_pos (hx _) (hy _))
    exact mul_pos (inv_pos.2 (add_pos (hx _) (hy _))) (mul_pos h2 (mul_pos h3 h1))

/-- The kernel `1/(X(t) + X(s))`. -/
noncomputable def cauchyKer (X : ℝ → ℝ) (t s : ℝ) : ℝ := (X t + X s)⁻¹

lemma kmat_cauchyKer (X : ℝ → ℝ) {n : ℕ} (t s : Fin n → ℝ) :
    kmat (cauchyKer X) t s = cauchyMat (fun i => X (t i)) fun j => X (s j) := rfl

/-- The kernel `1/(X(t) + X(s))` with a positive strictly increasing `X` is strictly totally
positive. -/
theorem stp_cauchyKer {X : ℝ → ℝ} (hX : StrictMono X) (h0 : ∀ t, 0 < X t) (S : Set ℝ) :
    STP S (cauchyKer X) := fun _ _ _ _ _ ht hs =>
  det_cauchy_pos _ _ (fun _ => h0 _) (fun _ => h0 _) (hX.comp ht) (hX.comp hs)

end ShadowTokens
