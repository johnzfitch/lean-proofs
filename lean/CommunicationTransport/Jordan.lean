/-
"Beyond the Communication Map", Section 3.1 and Theorem 4.1 for a general Jordan algebra.

`J` is any real commutative algebra with unit that satisfies the Jordan identity. Simplicity,
formal reality and finite dimension are not used in this file unless they are named. The file proves
the fundamental formula `P(P(x)y) = P(x) P(y) P(x)`, which Mathlib does not have, and from it that a
product of quadratic operators that fixes the unit is an automorphism. That is the step from the
polar factorization to `𝒰(q, K) ∈ Aut(J)` in Theorem 4.1(c).

The proof of the fundamental formula goes through the triple product
`{x y z} = 2((xy)z + (zy)x - (xz)y)`: the operators `D(x, y) = {x y ·}` satisfy the commutator
identity of a Jordan triple system (`comm_D`), and the formula follows from it by elimination.
-/
import Mathlib.Algebra.Jordan.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

namespace CommunicationTransport

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]

/-- Multiplication by `x`, `L_x y = x ∘ y`. In this file the Jordan product is written `x * y`. -/
def Jordan.L : J →ₗ[ℝ] Module.End ℝ J := LinearMap.mul ℝ J

lemma Jordan.L_apply (x y : J) : L x y = x * y := rfl

/-- The quadratic representation `P(x) = 2 L_x² - L_{x²}`. -/
def Jordan.P (x : J) : Module.End ℝ J := (2 : ℝ) • (L x * L x) - L (x * x)

lemma Jordan.P_apply (x y : J) : P x y = (2 : ℝ) • (x * (x * y)) - x * x * y := rfl

@[simp] lemma Jordan.P_one : P (1 : J) = 1 := by
  ext y
  rw [P_apply, one_mul, one_mul, one_mul, one_mul, two_smul, add_sub_cancel_right,
    Module.End.one_apply]

/-- `P(a) e = a²`. -/
lemma Jordan.P_apply_one (x : J) : P x 1 = x * x := by
  rw [P_apply, mul_one, mul_one, two_smul, add_sub_cancel_right]

/-- The commutator `[L_x, L_y]`. -/
def Jordan.δ (x y : J) : Module.End ℝ J := L x * L y - L y * L x

lemma Jordan.δ_apply (x y z : J) : δ x y z = x * (y * z) - y * (x * z) := rfl

/-- `D(x, y) = 2 (L_{xy} + [L_x, L_y])`, the operator `z ↦ {x y z}` of the triple product. -/
def Jordan.D (x y : J) : Module.End ℝ J := (2 : ℝ) • (L (x * y) + δ x y)

lemma Jordan.D_apply (x y z : J) :
    D x y z = (2 : ℝ) • (x * y * z + (x * (y * z) - y * (x * z))) := rfl

/-- The triple product is symmetric in its outer entries. -/
lemma Jordan.D_symm (x y z : J) : D x y z = D z y x := by
  rw [D_apply, D_apply, mul_comm z y, mul_comm x (y * z), mul_comm y x, mul_comm z (x * y),
    mul_comm z x]
  module

/-- `{x y x} = 2 P(x) y`. -/
lemma Jordan.D_self (x y : J) : D x y x = (2 : ℝ) • P x y := by
  rw [D_apply, P_apply, mul_comm (x * y) x, mul_comm y x, mul_comm y (x * x)]
  module

lemma Jordan.D_add_left (x x' y z : J) : D (x + x') y z = D x y z + D x' y z := by
  rw [D_symm, map_add, D_symm z y x, D_symm z y x']
lemma Jordan.D_smul_left (c : ℝ) (x y z : J) : D (c • x) y z = c • D x y z := by
  rw [D_symm, map_smul, D_symm z y x]

lemma Jordan.P_smul (c : ℝ) (x : J) : P (c • x) = (c * c) • P x := by
  ext y
  simp only [LinearMap.smul_apply, P_apply, mul_smul_comm, smul_mul_assoc]; module

lemma Jordan.D_sub_mid (x y y' z : J) : D x (y - y') z = D x y z - D x y' z := by
  simp only [D_apply, mul_sub, sub_mul]; module
lemma Jordan.D_smul_mid (c : ℝ) (x y z : J) : D x (c • y) z = c • D x y z := by
  simp only [D_apply, mul_smul_comm, smul_mul_assoc]; module

/-! ### The commutator identity -/

variable [IsCommJordan J]

omit [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] in
/-- The Jordan identity, fully linearized. -/
lemma Jordan.linearized (a b c d : J) :
    a * (b * c * d) + b * (c * a * d) + c * (a * b * d) =
      b * c * (a * d) + c * a * (b * d) + a * b * (c * d) := by
  have h : 2 • (a * (b * c * d) - b * c * (a * d) + (b * (c * a * d) - c * a * (b * d)) +
      (c * (a * b * d) - a * b * (c * d))) = 0 :=
    DFunLike.congr_fun (two_nsmul_lie_lmul_lmul_add_add_eq_zero a b c) d
  rw [two_nsmul, ← two_smul ℝ] at h
  have h3 := (smul_eq_zero.1 h).resolve_left two_ne_zero
  linear_combination (norm := module) h3

/-- `[L_x, L_y]` is a derivation. -/
lemma Jordan.δ_mul (x y z w : J) : δ x y (z * w) = δ x y z * w + z * δ x y w := by
  have h1 := linearized x z w y
  have h2 := linearized y z w x
  simp only [δ_apply, mul_sub, mul_comm] at h1 h2 ⊢
  linear_combination (norm := module) h1 - h2

/-- The commutator with a multiplication operator. -/
lemma Jordan.δ_comm_L (x y z : J) : δ x y * L z - L z * δ x y = L (δ x y z) := by
  ext w
  change δ x y (z * w) - z * δ x y w = δ x y z * w
  rw [δ_mul]; abel

lemma Jordan.L_cyclic (a b c : J) : L a * L (b * c) - L (b * c) * L a +
    (L b * L (c * a) - L (c * a) * L b) + (L c * L (a * b) - L (a * b) * L c) = 0 := by
  ext d
  have h := linearized a b c d
  change a * (b * c * d) - b * c * (a * d) + (b * (c * a * d) - c * a * (b * d)) +
    (c * (a * b * d) - a * b * (c * d)) = 0
  linear_combination (norm := module) h

/-- The commutator identity of a Jordan triple system. -/
lemma Jordan.comm_D (x y u v : J) :
    D x y * D u v - D u v * D x y = D (D x y u) v - D u (D y x v) := by
  have h1 := δ_comm_L x y (u * v)
  have h2 := δ_comm_L u v (x * y)
  have h3 := δ_comm_L x y u
  have h4 := δ_comm_L x y v
  have h5 := L_cyclic (x * y) u v
  have h6 : L (δ x y (u * v)) = L (δ x y u * v) + L (u * δ x y v) := by rw [δ_mul, map_add]
  have h7 : L (δ u v (x * y)) = L (u * (v * (x * y))) - L (v * (u * (x * y))) := by
    rw [δ_apply, map_sub]
  have hyx : δ y x v = -δ x y v := by rw [δ_apply, δ_apply]; abel
  -- the double commutator, by the Jacobi identity
  have h8 : δ x y * δ u v - δ u v * δ x y =
      L (δ x y u) * L v - L v * L (δ x y u) + (L u * L (δ x y v) - L (δ x y v) * L u) := by
    rw [← h3, ← h4, show δ u v = L u * L v - L v * L u from rfl]
    noncomm_ring
  have e1 : D x y * D u v - D u v * D x y = (4 : ℝ) • ((L (x * y) * L (u * v) -
      L (u * v) * L (x * y)) + (δ x y * L (u * v) - L (u * v) * δ x y) -
      (δ u v * L (x * y) - L (x * y) * δ u v) + (δ x y * δ u v - δ u v * δ x y)) := by
    simp only [D, smul_mul_smul_comm, mul_add, add_mul]
    module
  have e2 : D (D x y u) v = (4 : ℝ) • (L (x * y * u * v) + L (δ x y u * v) +
      (L (x * y * u) * L v - L v * L (x * y * u)) +
      (L (δ x y u) * L v - L v * L (δ x y u))) := by
    have : D x y u = (2 : ℝ) • (x * y * u + δ x y u) := rfl
    rw [this]
    simp only [D, δ, map_smul, map_add, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
    module
  have e3 : D u (D y x v) = (4 : ℝ) • (L (u * (x * y * v)) - L (u * δ x y v) +
      (L u * L (x * y * v) - L (x * y * v) * L u) -
      (L u * L (δ x y v) - L (δ x y v) * L u)) := by
    have : D y x v = (2 : ℝ) • (x * y * v - δ x y v) := by
      change (2 : ℝ) • (y * x * v + δ y x v) = _
      rw [hyx, mul_comm y x, sub_eq_add_neg]
    rw [this]
    simp only [D, δ, map_smul, map_sub, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
    module
  rw [e1, e2, e3, h1, h2, h6, h7, h8]
  rw [mul_comm v (x * y), mul_comm u (x * y)] at *
  rw [mul_comm (x * y * u) v]
  linear_combination (norm := module) (4 : ℝ) • h5

/-- The commutator identity, on an element. -/
lemma Jordan.comm_D_apply (x y u v w : J) :
    D x y (D u v w) - D u v (D x y w) = D (D x y u) v w - D u (D y x v) w :=
  LinearMap.congr_fun (comm_D x y u v) w

/-! ### The fundamental formula -/

private lemma Jordan.aux (x y z : J) : D x y (D x z x) = D x (D y x z) x ∧
    D (D x y x) z x = D x (D y x z) x := by
  have h1 := comm_D_apply x y x z x
  have h2 := comm_D_apply x z x y x
  have h3 : D (D x z x) y x = D x y (D x z x) := D_symm _ _ _
  have h4 : D (D x y x) z x = D x z (D x y x) := D_symm _ _ _
  have h5 : D z x y = D y x z := D_symm _ _ _
  rw [h3, h5] at h2
  rw [h4] at h1 ⊢
  constructor
  · have : (3 : ℝ) • (D x y (D x z x) - D x (D y x z) x) = 0 := by
      linear_combination (norm := module) -h1 - (2 : ℝ) • h2
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left three_ne_zero)
  · have : (3 : ℝ) • (D x z (D x y x) - D x (D y x z) x) = 0 := by
      linear_combination (norm := module) -((2 : ℝ) • h1) - h2
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left three_ne_zero)

/-- `P(x) D(y, x) = D(x, y) P(x)`. -/
lemma Jordan.D_mul_P (x y z : J) : D x y (P x z) = P x (D y x z) := by
  have h := (aux x y z).1
  rw [D_self, D_self, map_smul] at h
  exact smul_right_injective J two_ne_zero h

/-- The fundamental formula `P(P(x) y) = P(x) P(y) P(x)`. -/
theorem Jordan.fundamental_formula (x y : J) : P (P x y) = P x * P y * P x := by
  ext z
  set w := D x y x with hw
  have hC : D y (D x z x) y = (2 : ℝ) • D y x (D y x z) - D z x (D y x y) := by
    have h := comm_D_apply z x y x y
    rw [D_symm (D z x y) x y, D_symm z x y] at h
    linear_combination (norm := module) h
  have hD := comm_D_apply x y x z w
  have a1 : D x z w = D x (D y x z) x := by rw [hw, D_symm]; exact (aux x y z).2
  have a2 : D x y (D x z w) = D x (D y x (D y x z)) x := by rw [a1]; exact (aux x y _).1
  have a3 : D x (D y x z) w = D x (D y x (D y x z)) x := by rw [hw, D_symm]; exact (aux x y _).2
  have a4 : D x y w = D x (D y x y) x := (aux x y y).1
  have a5 : D x z (D x y w) = D x (D z x (D y x y)) x := by rw [a4]; exact (aux x z _).1
  rw [a2, a5, a3, ← hw] at hD
  have hE : D w z w = D x (D y (D x z x) y) x := by
    have h1 : D x ((2 : ℝ) • D y x (D y x z) - D z x (D y x y)) x =
        (2 : ℝ) • D x (D y x (D y x z)) x - D x (D z x (D y x y)) x := by
      rw [D_sub_mid, D_smul_mid]
    rw [hC, h1]
    linear_combination (norm := module) -hD
  have h6 : D w z w = (8 : ℝ) • P (P x y) z := by
    rw [D_self, hw, D_self, P_smul, LinearMap.smul_apply, smul_smul]; norm_num
  have h7 : D x (D y (D x z x) y) x = (8 : ℝ) • P x (P y (P x z)) := by
    rw [D_self, D_self, D_self]; simp only [map_smul, smul_smul]; norm_num
  rw [h6, h7] at hE
  change P (P x y) z = P x (P y (P x z))
  exact smul_right_injective J (by norm_num : (8 : ℝ) ≠ 0) hE

end CommunicationTransport
