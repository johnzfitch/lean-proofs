/-
"Beyond the Communication Map", Section 3.1: the carrier `J = Sym(d)`.

The symmetric real matrices with `x ∘ y = ½(xy + yx)` form a Jordan algebra, with `P(a)x = a x a`,
unit `I` and trace form `⟨x, y⟩ = tr(xy)`. This connects the general statements of
`JordanLift.lean` and `HaarNull.lean` with the matrix statements.
-/
import CommunicationTransport.JordanLift
import CommunicationTransport.SquareRoot
import Mathlib.LinearAlgebra.Matrix.Trace

namespace CommunicationTransport

open Matrix

variable {n : Type*}

/-- The space `Sym(d)` of symmetric real matrices. -/
def Sym (n : Type*) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {X | Xᵀ = X}
  add_mem' := by intro X Y (hX : Xᵀ = X) (hY : Yᵀ = Y); simp [hX, hY]
  zero_mem' := by simp
  smul_mem' := by intro c X (hX : Xᵀ = X); simp [hX]

lemma mem_Sym {X : Matrix n n ℝ} : X ∈ Sym n ↔ Xᵀ = X := Iff.rfl

lemma Sym.transpose_coe (x : Sym n) : (x : Matrix n n ℝ)ᵀ = x := x.2

variable [Fintype n] [DecidableEq n]

namespace Sym

omit [DecidableEq n] in
lemma jmul_mem {X Y : Matrix n n ℝ} (hX : X ∈ Sym n) (hY : Y ∈ Sym n) :
    (1 / 2 : ℝ) • (X * Y + Y * X) ∈ Sym n := by
  rw [mem_Sym] at *
  rw [transpose_smul, transpose_add, transpose_mul, transpose_mul, hX, hY, add_comm]

/-- The Jordan algebra `Sym(d)`, with the product `x ∘ y = ½(xy + yx)` and the unit `I`. -/
noncomputable instance : NonAssocCommRing (Sym n) :=
  { (inferInstance : AddCommGroup (Sym n)) with
    mul := fun x y => ⟨(1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1), jmul_mem x.2 y.2⟩
    one := ⟨1, transpose_one⟩
    left_distrib := fun x y z => Subtype.ext (by
      change (1 / 2 : ℝ) • (x.1 * (y.1 + z.1) + (y.1 + z.1) * x.1) =
        (1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1) + (1 / 2 : ℝ) • (x.1 * z.1 + z.1 * x.1)
      rw [Matrix.mul_add, Matrix.add_mul]; module)
    right_distrib := fun x y z => Subtype.ext (by
      change (1 / 2 : ℝ) • ((x.1 + y.1) * z.1 + z.1 * (x.1 + y.1)) =
        (1 / 2 : ℝ) • (x.1 * z.1 + z.1 * x.1) + (1 / 2 : ℝ) • (y.1 * z.1 + z.1 * y.1)
      rw [Matrix.mul_add, Matrix.add_mul]; module)
    zero_mul := fun x => Subtype.ext (by
      change (1 / 2 : ℝ) • (0 * x.1 + x.1 * 0) = 0; simp)
    mul_zero := fun x => Subtype.ext (by
      change (1 / 2 : ℝ) • (x.1 * 0 + 0 * x.1) = 0; simp)
    one_mul := fun x => Subtype.ext (by
      change (1 / 2 : ℝ) • (1 * x.1 + x.1 * 1) = x.1; rw [Matrix.one_mul, Matrix.mul_one]; module)
    mul_one := fun x => Subtype.ext (by
      change (1 / 2 : ℝ) • (x.1 * 1 + 1 * x.1) = x.1; rw [Matrix.one_mul, Matrix.mul_one]; module)
    mul_comm := fun x y => Subtype.ext (by
      change (1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1) = (1 / 2 : ℝ) • (y.1 * x.1 + x.1 * y.1)
      rw [add_comm]) }

lemma coe_mul (x y : Sym n) :
    ((x * y : Sym n) : Matrix n n ℝ) = (1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1) := rfl

@[simp] lemma coe_one : ((1 : Sym n) : Matrix n n ℝ) = 1 := rfl

instance : IsScalarTower ℝ (Sym n) (Sym n) := ⟨fun c x y => Subtype.ext (by
  simp only [smul_eq_mul, coe_mul, Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul]
  module)⟩

instance : SMulCommClass ℝ (Sym n) (Sym n) := ⟨fun c x y => Subtype.ext (by
  simp only [smul_eq_mul, coe_mul, Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul]
  module)⟩

instance : IsCommJordan (Sym n) := ⟨fun x y => Subtype.ext (by
  simp only [coe_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]
  module)⟩

end Sym

/-- On `Sym(d)` the quadratic representation is `P(a)x = a x a`. -/
lemma Sym.coe_P (a x : Sym n) : (Jordan.P a x : Matrix n n ℝ) = a.1 * x.1 * a.1 := by
  rw [Jordan.P_apply]
  simp only [Submodule.coe_sub, Submodule.coe_smul, coe_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  module

/-- The trace, as a linear functional on `Sym(d)`. -/
def Sym.tr : Sym n →ₗ[ℝ] ℝ := (traceLinearMap n ℝ ℝ).comp (Sym n).subtype

omit [DecidableEq n] in
lemma Sym.tr_apply (x : Sym n) : tr x = trace x.1 := rfl

/-- The trace form of the Jordan product is `tr(xy)`. -/
lemma Sym.tr_mul (x y : Sym n) : tr (x * y) = trace (x.1 * y.1) := by
  rw [tr_apply, coe_mul, trace_smul, trace_add, trace_mul_comm y.1, smul_eq_mul]; ring

/-- The trace form is associative. -/
lemma Sym.tr_assoc (x y z : Sym n) : tr (x * y * z) = tr (x * (y * z)) := by
  have h : trace (x.1 * (z.1 * y.1)) = trace (y.1 * (x.1 * z.1)) := by
    rw [← Matrix.mul_assoc, trace_mul_comm]
  rw [tr_mul, tr_mul, coe_mul, coe_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, Matrix.add_mul, Matrix.mul_add,
    trace_add, Matrix.mul_assoc, h]

/-- The trace form is positive definite. -/
lemma Sym.tr_mul_self_pos {x : Sym n} (hx : x ≠ 0) : 0 < tr (x * x) := by
  have h1 : tr (x * x) = trace (x.1 * x.1ᵀ) := by rw [tr_mul, transpose_coe]
  have h2 : 0 ≤ trace (x.1 * x.1ᵀ) := by rw [trace_mul_transpose_self]; positivity
  rw [h1]
  refine lt_of_le_of_ne h2 fun h => hx (Subtype.ext ?_)
  exact trace_mul_transpose_self_eq_zero.1 h.symm

/-- `tr e = d`, the rank of `Sym(d)`. -/
lemma Sym.tr_one : tr (1 : Sym n) = Fintype.card n := by rw [tr_apply, coe_one, trace_one]

end CommunicationTransport
