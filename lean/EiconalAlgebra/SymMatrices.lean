/-
"Eiconal Algebras in Dimension Twenty-Six", preparation for the example after Proposition 10.4: the
space of symmetric `4×4` matrices with trace zero, `n = 9`, with the form `B(x,y) = Tr(xy)` and the
product `x ⋆ y = t (½(xy + yx) - ¼ Tr(xy) I)`, an orthogonal basis of it, and the product in the
coordinates of this basis.
-/
import EiconalAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.Trace

namespace EiconalAlgebra

open Module (Basis finrank)
open MetricAlgebra

variable (k : Type*) [Field k] [CharZero k]

/-- The symmetric `4×4` matrices with trace zero. -/
def SymZero : Submodule k (Matrix (Fin 4) (Fin 4) k) where
  carrier := {x | x.transpose = x ∧ x.trace = 0}
  add_mem' hx hy := ⟨by rw [Matrix.transpose_add, hx.1, hy.1],
    by rw [Matrix.trace_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨Matrix.transpose_zero, Matrix.trace_zero _ _⟩
  smul_mem' a x hx := ⟨by rw [Matrix.transpose_smul, hx.1],
    by rw [Matrix.trace_smul, hx.2, smul_zero]⟩

namespace SymZero

variable {k}

/-- The matrix `½(xy + yx) - ¼ Tr(xy) I`. -/
def jprod (x y : Matrix (Fin 4) (Fin 4) k) : Matrix (Fin 4) (Fin 4) k :=
  (2⁻¹ : k) • (x * y + y * x) - (4⁻¹ * (x * y).trace) • (1 : Matrix (Fin 4) (Fin 4) k)

lemma jprod_mem {x y : Matrix (Fin 4) (Fin 4) k} (hx : x ∈ SymZero k) (hy : y ∈ SymZero k) :
    jprod x y ∈ SymZero k := by
  refine ⟨?_, ?_⟩
  · rw [jprod, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hx.1, hy.1,
      Matrix.transpose_one, add_comm]
  · rw [jprod, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_mul_comm y x, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    push_cast
    ring

/-- The product `x ⋆ y = t (½(xy + yx) - ¼ Tr(xy) I)` with the form `B(x,y) = Tr(xy)`. -/
def alg (t : k) : MetricAlgebra k (SymZero k) where
  B := LinearMap.mk₂ k (fun x y => ((x : Matrix (Fin 4) (Fin 4) k) * y).trace)
    (fun x x' y => by rw [Submodule.coe_add, add_mul, Matrix.trace_add])
    (fun a x y => by rw [Submodule.coe_smul, Matrix.smul_mul, Matrix.trace_smul])
    (fun x y y' => by rw [Submodule.coe_add, mul_add, Matrix.trace_add])
    (fun a x y => by rw [Submodule.coe_smul, Matrix.mul_smul, Matrix.trace_smul])
  mul := LinearMap.mk₂ k (fun x y => t • ⟨jprod (x : Matrix (Fin 4) (Fin 4) k) y,
      jprod_mem x.2 y.2⟩)
    (fun x x' y => by
      ext1
      simp only [Submodule.coe_add, Submodule.coe_smul, jprod, add_mul, mul_add, Matrix.trace_add]
      module)
    (fun a x y => by
      ext1
      simp only [Submodule.coe_smul, jprod, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul]
      module)
    (fun x y y' => by
      ext1
      simp only [Submodule.coe_add, Submodule.coe_smul, jprod, add_mul, mul_add, Matrix.trace_add]
      module)
    (fun a x y => by
      ext1
      simp only [Submodule.coe_smul, jprod, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul]
      module)
  symm x y := by
    rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, Matrix.trace_mul_comm]
  comm x y := by
    ext1
    rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, Submodule.coe_smul, Submodule.coe_smul]
    simp only [jprod]
    rw [Matrix.trace_mul_comm x.1 y.1, add_comm (x.1 * y.1)]
  assoc_form x y z := by
    have hx : (x : Matrix (Fin 4) (Fin 4) k).trace = 0 := x.2.2
    have hz : (z : Matrix (Fin 4) (Fin 4) k).trace = 0 := z.2.2
    simp only [LinearMap.mk₂_apply, Submodule.coe_smul, jprod, Matrix.smul_mul, Matrix.mul_smul,
      sub_mul, mul_sub, add_mul, mul_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
      one_mul, mul_one, hx, hz, smul_zero, sub_zero, ← mul_assoc]
    rw [Matrix.trace_mul_cycle x.1 z.1 y.1]

lemma alg_B (t : k) (x y : SymZero k) : (alg t).B x y = (x.1 * y.1).trace := rfl

lemma alg_mul (t : k) (x y : SymZero k) : ((alg t).mul x y).1 = t • jprod x.1 y.1 := rfl

/-- The matrix with nine given coordinates: three on the diagonal and six off it. -/
def mat (v : Fin 9 → k) : Matrix (Fin 4) (Fin 4) k :=
  !![v 0 + v 1 + v 2, v 3, v 4, v 5; v 3, v 0 - v 1 - v 2, v 6, v 7;
    v 4, v 6, -v 0 + v 1 - v 2, v 8; v 5, v 7, v 8, -v 0 - v 1 + v 2]

omit [CharZero k] in
lemma mat_mem (v : Fin 9 → k) : mat v ∈ SymZero k := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [Matrix.trace, Fin.sum_univ_four, mat]; ring

/-- The nine coordinates of a symmetric matrix with trace zero. -/
def coord : SymZero k ≃ₗ[k] (Fin 9 → k) where
  toFun x := ![(x.1 0 0 + x.1 1 1) / 2, (x.1 0 0 + x.1 2 2) / 2, (x.1 0 0 + x.1 3 3) / 2, x.1 0 1,
    x.1 0 2, x.1 0 3, x.1 1 2, x.1 1 3, x.1 2 3]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by
    ext i; fin_cases i <;> simp <;> ring
  invFun v := ⟨mat v, mat_mem v⟩
  left_inv x := by
    have h1 := x.2.2
    have h2 : ∀ i j, x.1 j i = x.1 i j := fun i j => congrFun (congrFun x.2.1 i) j
    simp only [Matrix.trace, Fin.sum_univ_four, Matrix.diag_apply] at h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat, h2 0 1, h2 0 2, h2 0 3, h2 1 2, h2 1 3, h2 2 3]
    · linear_combination (1 / 2 : k) * h1
    · linear_combination (-1 / 2 : k) * h1
    · linear_combination (-1 / 2 : k) * h1
    · linear_combination (-1 / 2 : k) * h1
  right_inv v := by
    ext i; fin_cases i <;> simp [mat] <;> ring

lemma coord_symm (v : Fin 9 → k) : (coord.symm v).1 = mat v := rfl

/-- The basis of three diagonal matrices and six off-diagonal ones. It is orthogonal. -/
noncomputable def bas : Basis (Fin 9) k (SymZero k) := Basis.ofEquivFun coord

/-- The values `B(x,x)` at the vectors of the basis. -/
def q : Fin 9 → k := ![4, 4, 4, 2, 2, 2, 2, 2, 2]

lemma bas_apply (i : Fin 9) : (bas (k := k) i).1 = mat (Pi.single i 1) := by
  rw [bas, Basis.coe_ofEquivFun, coord_symm]

lemma form_coord (t : k) (v w : Fin 9 → k) :
    (alg t).B (coord.symm v) (coord.symm w) = ∑ i, q i * (v i * w i) := by
  rw [alg_B, coord_symm, coord_symm]
  simp [mat, q, Matrix.trace, Fin.sum_univ_succ]
  ring

theorem nondegenerate (t : k) : (alg (k := k) t).B.Nondegenerate := by
  have key : ∀ x, (∀ y, (alg t).B x y = 0) → x = 0 := by
    intro x h
    obtain ⟨v, rfl⟩ := coord.symm.surjective x
    have h1 : v = 0 := by
      funext i
      have h2 := h (coord.symm (Pi.single i 1))
      rw [form_coord, Finset.sum_eq_single i (fun j _ hj => by
        rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]) (by simp), Pi.single_eq_same, mul_one] at h2
      refine (mul_eq_zero.1 h2).resolve_left ?_
      fin_cases i <;> simp [q]
    rw [h1, map_zero]
  exact ⟨key, fun y h => key y fun x => by rw [(alg t).symm]; exact h x⟩

lemma dual (t : k) (i : Fin 9) :
    (alg t).B.dualBasis (nondegenerate t) bas i = (q i : k)⁻¹ • bas i := by
  have h : (alg t).B ((alg t).B.dualBasis (nondegenerate t) bas i) =
      (alg t).B ((q i : k)⁻¹ • bas i) := by
    refine bas.ext fun j => ?_
    rw [LinearMap.BilinForm.apply_dualBasis_left, map_smul, LinearMap.smul_apply, bas,
      Basis.coe_ofEquivFun, form_coord, smul_eq_mul, Finset.sum_eq_single i (fun l _ hl => by
        rw [Pi.single_eq_of_ne hl, zero_mul, mul_zero]) (by simp), Pi.single_eq_same, one_mul,
      ← mul_assoc, inv_mul_cancel₀ (by fin_cases i <;> simp [q]), one_mul, Pi.single_apply]
    simp only [eq_comm]
  exact MetricAlgebra.eq_of_form (nondegenerate t) fun z => LinearMap.congr_fun h z

/-- The product `½(xy + yx) - ¼ Tr(xy) I` in coordinates. -/
def pv (v w : Fin 9 → k) : Fin 9 → k :=
  ![v 1 * w 2 + v 2 * w 1 + (v 3 * w 3 - v 8 * w 8) / 2,
    v 0 * w 2 + v 2 * w 0 + (v 4 * w 4 - v 7 * w 7) / 2,
    v 0 * w 1 + v 1 * w 0 + (v 5 * w 5 - v 6 * w 6) / 2,
    v 0 * w 3 + v 3 * w 0 + (v 4 * w 6 + v 6 * w 4 + v 5 * w 7 + v 7 * w 5) / 2,
    v 1 * w 4 + v 4 * w 1 + (v 3 * w 6 + v 6 * w 3 + v 5 * w 8 + v 8 * w 5) / 2,
    v 2 * w 5 + v 5 * w 2 + (v 3 * w 7 + v 7 * w 3 + v 4 * w 8 + v 8 * w 4) / 2,
    -(v 2 * w 6) - v 6 * w 2 + (v 3 * w 4 + v 4 * w 3 + v 7 * w 8 + v 8 * w 7) / 2,
    -(v 1 * w 7) - v 7 * w 1 + (v 3 * w 5 + v 5 * w 3 + v 6 * w 8 + v 8 * w 6) / 2,
    -(v 0 * w 8) - v 8 * w 0 + (v 4 * w 5 + v 5 * w 4 + v 6 * w 7 + v 7 * w 6) / 2]

lemma mul_coord (t : k) (v w : Fin 9 → k) :
    (alg t).mul (coord.symm v) (coord.symm w) = t • coord.symm (pv v w) := by
  ext1
  rw [alg_mul, Submodule.coe_smul, coord_symm, coord_symm, coord_symm]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jprod, mat, pv, Matrix.trace, Fin.sum_univ_succ] <;> ring

theorem finrank_eq : finrank k (SymZero k) = 9 := by
  rw [coord.finrank_eq, Module.finrank_fin_fun]

end SymZero

end EiconalAlgebra
