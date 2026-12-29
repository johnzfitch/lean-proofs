/-
"The Weight-Four Datum", Section 2.1, Lemma 5.2 and Proposition 3.1 (i): the operators
`D_{x,y} = [L_x, L_y]`. In any commutative algebra `D_{x,y} z + D_{y,z} x + D_{z,x} y = 0`
(`D_cyclic`); this is the computation of Lemma 5.2. In the Albert algebra `D_{x,y}` is a derivation
(`D_mul`). It is derived from the polarized cubic identity, and so is the Jordan identity.
-/
import WeightFourDatum.Albert
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Jordan.Basic

namespace WeightFourDatum

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Any commutative algebra -/

section General

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]
  [IsScalarTower ℝ A A]

/-- Multiplication by `x`: `L_x y = x ∘ y`. -/
def L : A →ₗ[ℝ] Module.End ℝ A := LinearMap.mul ℝ A

@[simp] lemma L_apply (x y : A) : L x y = x * y := rfl

/-- `D_{x,y} = [L_x, L_y]`. -/
def D (x y : A) : Module.End ℝ A := ⁅L x, L y⁆

lemma D_apply (x y z : A) : D x y z = x * (y * z) - y * (x * z) := rfl

@[simp] lemma D_self (x : A) : D x x = 0 := by ext z; simp [D_apply]

lemma D_swap (x y : A) : D y x = -D x y := by ext z; simp [D_apply]

lemma D_add_left (x x' y : A) : D (x + x') y = D x y + D x' y := by
  ext z; simp only [D_apply, LinearMap.add_apply, add_mul, mul_add]; abel

lemma D_smul_left (r : ℝ) (x y : A) : D (r • x) y = r • D x y := by
  ext z; simp only [D_apply, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

lemma D_add_right (x y y' : A) : D x (y + y') = D x y + D x y' := by
  rw [D_swap, D_add_left, neg_add, ← D_swap, ← D_swap]

lemma D_smul_right (r : ℝ) (x y : A) : D x (r • y) = r • D x y := by
  rw [D_swap, D_smul_left, ← smul_neg, ← D_swap]

/-- The computation of Lemma 5.2: `D_{a,b} c + D_{b,c} a + D_{c,a} b = 0`, by commutativity of the
product alone. -/
theorem D_cyclic (a b c : A) : D a b c + D b c a + D c a b = 0 := by
  simp only [D_apply, mul_comm c a, mul_comm c b, mul_comm b a]
  abel

end General

/-! ### The Albert algebra -/

namespace Albert

lemma inner_mul_left (x y z : Albert) : (inner ℝ (x * y) z : ℝ) = inner ℝ x (y * z) := by
  rw [mul_comm x y, inner_mul]

lemma inner_mul_left' (b x y : Albert) : (inner ℝ x (b * y) : ℝ) = inner ℝ b (x * y) := by
  rw [← inner_mul, mul_comm, inner_mul]

lemma inner_rot (a b c : Albert) : (inner ℝ b (c * a) : ℝ) = inner ℝ a (b * c) := by
  rw [← inner_mul_left, real_inner_comm]

/-- The cubic identity, polarized. -/
lemma cubic_polar (a b c : Albert) : a * (b * c) + b * (c * a) + c * (a * b) =
    tr a • (b * c) + tr b • (c * a) + tr c • (a * b) -
      (2⁻¹ * (tr a * tr b - inner ℝ a b)) • c - (2⁻¹ * (tr b * tr c - inner ℝ b c)) • a -
      (2⁻¹ * (tr c * tr a - inner ℝ c a)) • b +
      (inner ℝ a (b * c) - 2⁻¹ * (tr a * inner ℝ b c + tr b * inner ℝ c a + tr c * inner ℝ a b) +
        2⁻¹ * (tr a * tr b * tr c) : ℝ) • (1 : Albert) := by
  have e1 : (inner ℝ b (c * a) : ℝ) = inner ℝ a (b * c) := inner_rot a b c
  have e2 : (inner ℝ c (a * b) : ℝ) = inner ℝ a (b * c) := by rw [inner_rot b c a, inner_rot]
  have e3 : ∀ x y : Albert, (inner ℝ x (x * y) : ℝ) = inner ℝ y (x * x) := fun x y => by
    rw [← inner_mul_left, real_inner_comm]
  have e4 : ∀ x y : Albert, (inner ℝ x (y * x) : ℝ) = inner ℝ y (x * x) := fun x y => by
    rw [mul_comm y x, e3]
  have h1 := cubic (a + b + c)
  have h2 := cubic (a + b)
  have h3 := cubic (b + c)
  have h4 := cubic (c + a)
  have h5 := cubic a
  have h6 := cubic b
  have h7 := cubic c
  simp only [norm3, map_add, inner_add_left, inner_add_right, mul_add, add_mul, mul_comm c b,
    mul_comm b a, mul_comm a c, real_inner_comm a b, real_inner_comm b c, real_inner_comm c a,
    e1, e2, e3, e4] at h1 h2 h3 h4 h5 h6 h7 ⊢
  linear_combination (norm := module)
    (2⁻¹ : ℝ) • h1 - (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h3 - (2⁻¹ : ℝ) • h4 + (2⁻¹ : ℝ) • h5 +
      (2⁻¹ : ℝ) • h6 + (2⁻¹ : ℝ) • h7

/-- `D_{x,y}` is a derivation of the Albert algebra. -/
theorem D_mul (x y a b : Albert) : D x y (a * b) = D x y a * b + a * D x y b := by
  have h1 := cubic_polar a x (b * y)
  have h2 := cubic_polar b x (a * y)
  have h4 := cubic_polar a y (b * x)
  have h5 := cubic_polar b y (a * x)
  have h6 := cubic_polar a b y
  have h7 := cubic_polar a b x
  have h6' := congrArg (fun z => x * z) h6
  have h7' := congrArg (fun z => y * z) h7
  have t : ∀ u v : Albert, tr (u * v) = inner ℝ u v := fun u v => (inner_eq_tr u v).symm
  have c1 : (inner ℝ a (x * (b * y)) : ℝ) = inner ℝ (a * x) (b * y) := by rw [inner_mul_left]
  have c2 : (inner ℝ b (x * (a * y)) : ℝ) = inner ℝ (b * x) (a * y) := by rw [inner_mul_left]
  have c3 : (inner ℝ a (y * (b * x)) : ℝ) = inner ℝ (b * x) (a * y) := by
    rw [← inner_mul_left, real_inner_comm]
  have c4 : (inner ℝ b (y * (a * x)) : ℝ) = inner ℝ (a * x) (b * y) := by
    rw [← inner_mul_left, real_inner_comm]
  have c5 : (inner ℝ x (b * y) : ℝ) = inner ℝ b (x * y) := inner_mul_left' b x y
  have c6 : (inner ℝ x (a * y) : ℝ) = inner ℝ a (x * y) := inner_mul_left' a x y
  have c7 : (inner ℝ y (b * x) : ℝ) = inner ℝ b (x * y) := by
    rw [inner_mul_left', mul_comm y x]
  have c8 : (inner ℝ y (a * x) : ℝ) = inner ℝ a (x * y) := by
    rw [inner_mul_left', mul_comm y x]
  have c9 : (inner ℝ b (a * y) : ℝ) = inner ℝ a (b * y) := inner_mul_left' a b y
  have c10 : (inner ℝ b (a * x) : ℝ) = inner ℝ a (b * x) := inner_mul_left' a b x
  simp only [D_apply, mul_add, mul_sub, sub_mul, mul_smul_comm, mul_one, t,
    mul_comm x a, mul_comm x b, mul_comm y a, mul_comm y b, mul_comm y x,
    mul_comm (b * y) a, mul_comm (a * y) b, mul_comm (b * x) a, mul_comm (a * x) b,
    mul_comm (b * y) (a * x), mul_comm (a * y) (b * x), mul_comm (x * (a * y)) b,
    mul_comm (y * (a * x)) b,
    real_inner_comm a x, real_inner_comm a y,
    real_inner_comm a (b * y), real_inner_comm b (a * y), real_inner_comm a (b * x),
    real_inner_comm b (a * x), c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]
    at h1 h2 h4 h5 h6 h7 h6' h7' ⊢
  linear_combination (norm := module)
    h6' - h7' - h1 - h2 + h4 + h5 - tr x • h6 + tr y • h7

/-- The Albert algebra is a Jordan algebra. -/
instance : IsCommJordan Albert := ⟨fun a b => by
  have h1 := cubic_polar a a b
  have h1' := congrArg (fun z => a * z) h1
  have h2 := cubic_polar a a (a * b)
  have h3 := cubic a
  have t : ∀ u v : Albert, tr (u * v) = inner ℝ u v := fun u v => (inner_eq_tr u v).symm
  have c1 : (inner ℝ a (a * (a * b)) : ℝ) = inner ℝ (a * a) (a * b) := by rw [inner_mul_left]
  have c2 : (inner ℝ a (a * b) : ℝ) = inner ℝ b (a * a) := inner_rot b a a
  have c3 : (inner ℝ (a * b) a : ℝ) = inner ℝ b (a * a) := inner_mul a b a
  have h4 : (inner ℝ (a * a) (a * b) : ℝ) = inner ℝ b (a * (a * a)) := by
    rw [real_inner_comm, mul_comm a b, inner_mul_left]
  rw [h3] at h4
  simp only [inner_add_right, inner_sub_right, inner_smul_right, real_inner_comm 1 b, inner_one,
    norm3, real_inner_comm a b] at h4
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one, t, mul_comm b a, mul_comm (a * b) a,
    mul_comm (a * b) (a * a), norm3, real_inner_comm a b, c1, c2, c3] at h1 h1' h2 h3 ⊢
  linear_combination (norm := module) h2 - h1' - tr b • h3 + h4 • (1 : Albert)⟩

end Albert

end

end WeightFourDatum
