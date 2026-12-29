/-
"Eiconal Algebras in Dimension Twenty-Six", Section 3: the definition of an eiconal algebra,
the polarized identity (Corollary 3.2) and the eiconal form of the axiom (Corollary 3.3).

A `MetricAlgebra` is a space with a symmetric form `B` and a commutative `B`-associative
product. An `EiconalAlgebra` is a metric algebra with `x ⋆ (x ⋆ x) = ⅙ B(x, x) x`. The two are
kept apart because some identities of Section 10 do not use the last axiom.
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-- A commutative product `⋆` on `V` with a symmetric bilinear form `B` such that
`B(x ⋆ y, z) = B(x, y ⋆ z)`: axiom (M) of Definition 3.1, without axiom (E). -/
structure EiconalAlgebra.MetricAlgebra (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  /-- the symmetric bilinear form -/
  B : LinearMap.BilinForm k V
  /-- the product `x ⋆ y` -/
  mul : V →ₗ[k] V →ₗ[k] V
  symm : ∀ x y, B x y = B y x
  comm : ∀ x y, mul x y = mul y x
  assoc_form : ∀ x y z, B (mul x y) z = B x (mul y z)

/-- Definition 3.1: an eiconal algebra. The form is not assumed nondegenerate; the theorems that
need it have the hypothesis `E.B.Nondegenerate`. -/
structure EiconalAlgebra (k V : Type*) [Field k] [AddCommGroup V] [Module k V] extends
    EiconalAlgebra.MetricAlgebra k V where
  eiconal : ∀ x, mul x (mul x x) = (6⁻¹ * B x x) • x

namespace EiconalAlgebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

instance (priority := 100) neZeroSix [CharZero k] : NeZero (6 : k) := NeZero.charZero_ofNat

lemma two_ne [NeZero (6 : k)] : (2 : k) ≠ 0 := fun h =>
  NeZero.ne (6 : k) (by rw [show (6 : k) = 2 * 3 by norm_num, h, zero_mul])

lemma three_ne [NeZero (6 : k)] : (3 : k) ≠ 0 := fun h =>
  NeZero.ne (6 : k) (by rw [show (6 : k) = 2 * 3 by norm_num, h, mul_zero])

lemma four_ne [NeZero (6 : k)] : (4 : k) ≠ 0 := by
  rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero two_ne two_ne

lemma six_ne [NeZero (6 : k)] : (6 : k) ≠ 0 := NeZero.ne _

namespace MetricAlgebra

variable (E : MetricAlgebra k V)

/-- Multiplication by `x`: `L_x y = x ⋆ y`. -/
abbrev L (x : V) : Module.End k V := E.mul x

/-- The cubic tensor `c(x, y, z) = B(x ⋆ y, z)`. -/
def c (x y z : V) : k := E.B (E.mul x y) z

/-- The cubic form `C(x) = ⅓ c(x, x, x)`. -/
def C (x : V) : k := 3⁻¹ * E.c x x x

lemma isSymm : E.B.IsSymm := ⟨fun x y => E.symm x y⟩

lemma c_swap (x y z : V) : E.c x y z = E.c y x z := by rw [c, c, E.comm]

lemma c_rot (x y z : V) : E.c x y z = E.c y z x := by rw [c, c, E.assoc_form, E.symm]

lemma c_swap' (x y z : V) : E.c x y z = E.c x z y := by rw [E.c_rot, E.c_swap, E.c_rot, E.c_rot]

/-- Multiplication operators are self-adjoint. -/
lemma mul_adj (x y z : V) : E.B (E.mul x y) z = E.B y (E.mul x z) := by
  rw [E.comm, E.assoc_form]

variable {E} in
lemma eq_zero (hB : E.B.Nondegenerate) {x : V} (h : ∀ y, E.B x y = 0) : x = 0 := hB.1 x h

variable {E} in
lemma eq_of_form (hB : E.B.Nondegenerate) {x y : V} (h : ∀ z, E.B x z = E.B y z) : x = y := by
  rw [← sub_eq_zero]
  exact eq_zero hB fun z => by rw [map_sub, LinearMap.sub_apply, h, sub_self]

lemma C_def (x : V) : E.C x = 3⁻¹ * E.B (E.mul x x) x := rfl

end MetricAlgebra

variable (E : EiconalAlgebra k V)

/-! ### The polarized identity -/

/-- Corollary 3.2, equation (12): the polarized eiconal identity
`x⋆(y⋆z) + y⋆(z⋆x) + z⋆(x⋆y) = ⅙ (B(x,y) z + B(y,z) x + B(z,x) y)`. It holds in every eiconal
algebra, with no assumption of nondegeneracy, over a field with `6 ≠ 0`. -/
theorem polarized [NeZero (6 : k)] (x y z : V) :
    E.mul x (E.mul y z) + E.mul y (E.mul z x) + E.mul z (E.mul x y) =
      (6 : k)⁻¹ • (E.B x y • z + E.B y z • x + E.B z x • y) := by
  have h1 := E.eiconal (x + y + z)
  have h2 := E.eiconal (x + y)
  have h3 := E.eiconal (y + z)
  have h4 := E.eiconal (x + z)
  have h5 := E.eiconal x
  have h6 := E.eiconal y
  have h7 := E.eiconal z
  simp only [map_add, LinearMap.add_apply] at h1 h2 h3 h4
  rw [E.comm y x, E.comm z x, E.comm z y, E.symm y x, E.symm z x, E.symm z y] at h1
  rw [E.comm y x, E.symm y x] at h2
  rw [E.comm z y, E.symm z y] at h3
  rw [E.comm z x, E.symm z x] at h4
  rw [E.comm z x, E.symm z x]
  have key : (2 : k) • (E.mul x (E.mul y z) + E.mul y (E.mul x z) + E.mul z (E.mul x y)) =
      (2 : k) • ((6 : k)⁻¹ • (E.B x y • z + E.B y z • x + E.B x z • y)) := by
    linear_combination (norm := module) h1 - h2 - h3 - h4 + h5 + h6 + h7
  exact smul_right_injective V two_ne key

/-- Equation (10), the linearization of (E):
`h⋆(x⋆x) + 2 x⋆(x⋆h) = ⅓ B(x,h) x + ⅙ B(x,x) h`. -/
theorem linE [NeZero (6 : k)] (x h : V) :
    E.mul h (E.mul x x) + (2 : k) • E.mul x (E.mul x h) =
      (3 : k)⁻¹ • E.B x h • x + (6⁻¹ * E.B x x) • h := by
  have p := E.polarized x x h
  rw [E.comm h x, E.symm h x] at p
  have h3 : (3 : k)⁻¹ = 2 * 6⁻¹ := by
    rw [inv_eq_iff_eq_inv, mul_inv, inv_inv, inv_mul_eq_div, eq_div_iff two_ne]; norm_num
  rw [h3]
  linear_combination (norm := module) p

/-- Equation (11): `q ⋆ q = C(x) x - (s/6) q` for `q = x ⋆ x` and `s = B(x, x)`. -/
theorem sq_mul_sq [NeZero (6 : k)] (x : V) :
    E.mul (E.mul x x) (E.mul x x) = E.C x • x - (6⁻¹ * E.B x x) • E.mul x x := by
  have p := E.linE x (E.mul x x)
  rw [E.eiconal x, map_smul] at p
  have h : E.C x = 3⁻¹ * E.B x (E.mul x x) := by rw [MetricAlgebra.C_def, E.symm]
  rw [h]
  linear_combination (norm := module) p

/-- Equation (9): `B(x⋆x, x⋆x) = ⅙ B(x,x)²`. -/
theorem form_sq_sq (x : V) : E.B (E.mul x x) (E.mul x x) = 6⁻¹ * E.B x x ^ 2 := by
  rw [E.assoc_form, E.eiconal, map_smul, smul_eq_mul]; ring

/-! ### The eiconal form -/

/-- `g` is the `B`-gradient of `F` at `x`: for every `y` the function `t ↦ F(x + t y)` is a
polynomial with linear coefficient `B(g, y)`. This is the algebraic form of `dF_x(y) = B(g, y)`;
over an infinite field the polynomial is determined by its values. -/
def HasGradient (B : LinearMap.BilinForm k V) (F : V → k) (x g : V) : Prop :=
  ∀ y, ∃ p : Polynomial k, (∀ t, p.eval t = F (x + t • y)) ∧ p.coeff 1 = B g y

lemma HasGradient.unique [Infinite k] {B : LinearMap.BilinForm k V} (hB : B.Nondegenerate)
    {F : V → k} {x g g' : V} (h : HasGradient B F x g) (h' : HasGradient B F x g') : g = g' := by
  rw [← sub_eq_zero]
  refine hB.1 _ fun y => ?_
  obtain ⟨p, hp, hp1⟩ := h y
  obtain ⟨p', hp', hp1'⟩ := h' y
  have : p = p' := Polynomial.funext fun t => by rw [hp, hp']
  rw [map_sub, LinearMap.sub_apply, ← hp1, ← hp1', this, sub_self]

namespace MetricAlgebra

variable (A : MetricAlgebra k V)

/-- `C(x + t y) = C(x) + t c(x,x,y) + t² c(x,y,y) + t³ C(y)`. -/
lemma C_add_smul [NeZero (6 : k)] (x y : V) (t : k) :
    A.C (x + t • y) = A.C x + t * A.c x x y + t ^ 2 * A.c x y y + t ^ 3 * A.C y := by
  have h1 : A.B (A.mul x y) x = A.B (A.mul x x) y := A.c_swap' x y x
  have h2 : A.B (A.mul y y) x = A.B (A.mul x y) y := by
    rw [A.assoc_form, A.symm, A.comm y x]
  have h3 := three_ne (k := k)
  simp only [C, c, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    A.comm y x, h1, h2]
  field_simp
  ring

/-- Equation (3): the `B`-gradient of `C` at `x` is `x ⋆ x`. -/
theorem hasGradient_C [NeZero (6 : k)] (x : V) : HasGradient A.B A.C x (A.mul x x) := by
  intro y
  refine ⟨Polynomial.C (A.C x) + Polynomial.C (A.c x x y) * Polynomial.X +
    Polynomial.C (A.c x y y) * Polynomial.X ^ 2 + Polynomial.C (A.C y) * Polynomial.X ^ 3,
    fun t => ?_, ?_⟩
  · rw [C_add_smul]; simp; ring
  · simp [Polynomial.coeff_C, Polynomial.coeff_X_pow, c]

/-- The metric algebra of a cubic form, given as `C(x) = ⅓ c(x,x,x)` with a symmetric trilinear
form `c`: the product is defined by `B(x ⋆ y, z) = c(x, y, z)`. -/
noncomputable def ofCubic [FiniteDimensional k V] (B : LinearMap.BilinForm k V)
    (hB : B.Nondegenerate) (hs : ∀ x y, B x y = B y x) (c : V →ₗ[k] V →ₗ[k] V →ₗ[k] k)
    (h12 : ∀ x y z, c x y z = c y x z) (h23 : ∀ x y z, c x y z = c x z y) : MetricAlgebra k V :=
  have key : ∀ x y z, B ((c.compr₂ (B.toDual hB).symm.toLinearMap) x y) z = c x y z :=
    fun x y z => LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) (c x y) z
  { B := B
    mul := c.compr₂ (B.toDual hB).symm.toLinearMap
    symm := hs
    comm := fun x y => by
      rw [← sub_eq_zero]
      exact hB.1 _ fun z => by rw [map_sub, LinearMap.sub_apply, key, key, h12, sub_self]
    assoc_form := fun x y z => by rw [key, hs, key, h12, h23, h12, h23, h12] }

theorem ofCubic_c [FiniteDimensional k V] (B : LinearMap.BilinForm k V)
    (hB : B.Nondegenerate) (hs : ∀ x y, B x y = B y x) (c : V →ₗ[k] V →ₗ[k] V →ₗ[k] k)
    (h12 : ∀ x y z, c x y z = c y x z) (h23 : ∀ x y z, c x y z = c x z y) (x y z : V) :
    (ofCubic B hB hs c h12 h23).c x y z = c x y z :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) (c x y) z

end MetricAlgebra

open MetricAlgebra in
/-- Corollary 3.3 for a metric algebra with nondegenerate form: axiom (E) holds if and only if
the cubic form `C` satisfies the eiconal equation (13), `B(∇C(x), ∇C(x)) = ⅙ B(x,x)²`. By
`hasGradient_C` the gradient exists and is `x ⋆ x`. -/
theorem MetricAlgebra.eiconal_iff [CharZero k] (A : MetricAlgebra k V) (hB : A.B.Nondegenerate) :
    (∀ x, A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x) ↔
      ∀ x g, HasGradient A.B A.C x g → A.B g g = 6⁻¹ * A.B x x ^ 2 := by
  constructor
  · intro h x g hg
    rw [hg.unique hB (A.hasGradient_C x)]
    exact EiconalAlgebra.form_sq_sq { A with eiconal := h } x
  · intro h x
    have H : ∀ x, A.B (A.mul x x) (A.mul x x) = 6⁻¹ * A.B x x ^ 2 :=
      fun x => h x _ (A.hasGradient_C x)
    refine eq_of_form hB fun y => ?_
    have h0 := H x
    have h1 := H (x + y)
    have h2 := H (x - y)
    have h3 := H (x + (2 : k) • y)
    have h4 := H (x - (2 : k) • y)
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, A.comm y x, A.symm y x, A.symm (A.mul x y) (A.mul x x),
      A.symm (A.mul y y) (A.mul x x), A.symm (A.mul y y) (A.mul x y)] at h1 h2 h3 h4
    have e : A.B (A.mul x (A.mul x x)) y = A.B (A.mul x x) (A.mul x y) := by
      rw [A.mul_adj]
    rw [e, map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination (1 / 48 : k) * (8 * (h1 - h2) - (h3 - h4))

/-- Corollary 3.3, the converse as printed: if a cubic form `C(x) = ⅓ c(x,x,x)` satisfies the
eiconal equation, then the product defined from it is that of an eiconal algebra. -/
noncomputable def ofCubic [CharZero k] [FiniteDimensional k V] (B : LinearMap.BilinForm k V)
    (hB : B.Nondegenerate) (hs : ∀ x y, B x y = B y x) (c : V →ₗ[k] V →ₗ[k] V →ₗ[k] k)
    (h12 : ∀ x y z, c x y z = c y x z) (h23 : ∀ x y z, c x y z = c x z y)
    (h : ∀ x g, HasGradient B (fun x => 3⁻¹ * c x x x) x g → B g g = 6⁻¹ * B x x ^ 2) :
    EiconalAlgebra k V :=
  { MetricAlgebra.ofCubic B hB hs c h12 h23 with
    eiconal := ((MetricAlgebra.ofCubic B hB hs c h12 h23).eiconal_iff hB).2 fun x g hg => by
      exact h x g fun y => (hg y).imp fun p hp =>
        ⟨fun t => (hp.1 t).trans (congrArg _ (MetricAlgebra.ofCubic_c B hB hs c h12 h23 _ _ _)),
          hp.2⟩ }

/-- Corollary 3.3, the forward direction. -/
theorem eiconal_equation [CharZero k] (x : V) :
    HasGradient E.B E.C x (E.mul x x) ∧
      E.B (E.mul x x) (E.mul x x) = 6⁻¹ * E.B x x ^ 2 :=
  ⟨E.hasGradient_C x, E.form_sq_sq x⟩

end EiconalAlgebra
