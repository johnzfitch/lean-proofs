/-
"Softmax Beyond the Simplex": the identities for the quadratic representation
`P(a) = 2 L_a² - L_{a²}` that the paper takes from the literature. Each one is an explicit
combination of instances of the linearized Jordan identity `J4_eq_zero`. The fundamental formula
`P(P(a) b) = P(a) P(b) P(a)` is derived from three identities for the triple product `T x y z`.
-/
import GibbsChart.Basic

namespace GibbsChart

open scoped InnerProductSpace

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]

/-- Twice the triple product: `T a z a = 2 P(a) z`. -/
def T (x y z : J) : J := (2 : ℝ) • ((x ∘ⱼ y) ∘ⱼ z + x ∘ⱼ (y ∘ⱼ z) - (x ∘ⱼ z) ∘ⱼ y)

lemma T_comm (x y z : J) : T x y z = T z y x := by
  simp only [T]
  rw [jcomm x y, jcomm y z, jcomm (y ∘ⱼ x) z, jcomm x (z ∘ⱼ y), jcomm x z]
  module

lemma T_self (a z : J) : T a z a = (2 : ℝ) • P a z := by
  simp only [T, P_apply]
  rw [jcomm (a ∘ⱼ z) a, jcomm z a]
  module

/-- `T a b (P(a) z) = P(a) (T b a z)`. -/
theorem T_P (a b z : J) : T a b (P a z) = P a (T b a z) := by
  have h1 := congrArg (L a) (J4_eq_zero a a b z)
  have h2 := J4_eq_zero a b (a ∘ⱼ z) a
  have h3 := congrArg (L b) (J4_eq_zero a a a z)
  have h4 := congrArg (L a) (J4_eq_zero a b z a)
  have h5 := J4_eq_zero a a (a ∘ⱼ b) z
  have h6 := J4_eq_zero a a b (a ∘ⱼ z)
  have h7 := J4_eq_zero a a a (b ∘ⱼ z)
  simp only [J4, T, P_apply, map_add, map_sub, map_smul, map_zero,
    LinearMap.sub_apply, LinearMap.smul_apply] at h1 h2 h3 h4 h5 h6 h7 ⊢
  simp only [jcomm] at h1 h2 h3 h4 h5 h6 h7 ⊢
  linear_combination (norm := module) (2 : ℝ) • h1 + (4 : ℝ) • h2 - (2 / 3 : ℝ) • h3 -
    (4 : ℝ) • h4 + (2 : ℝ) • h5 - (2 : ℝ) • h6 - (2 / 3 : ℝ) • h7

/-- The five-term identity of the triple product. -/
theorem T_five (x y u v z : J) :
    T x y (T u v z) - T u v (T x y z) = T (T x y u) v z - T u (T y x v) z := by
  have h1 := J4_eq_zero u y (v ∘ⱼ z) x
  have h2 := J4_eq_zero v y (u ∘ⱼ z) x
  have h3 := J4_eq_zero x z (u ∘ⱼ v) y
  have h4 := congrArg (L z) (J4_eq_zero u v y x)
  have h5 := J4_eq_zero u z (x ∘ⱼ y) v
  have h6 := congrArg (L z) (J4_eq_zero u v x y)
  have h7 := J4_eq_zero y z (u ∘ⱼ v) x
  have h8 := J4_eq_zero u v (x ∘ⱼ y) z
  have h9 := congrArg (L v) (J4_eq_zero u x z y)
  have h10 := J4_eq_zero v z (x ∘ⱼ y) u
  have h11 := congrArg (L u) (J4_eq_zero v x z y)
  have h12 := J4_eq_zero v x (u ∘ⱼ z) y
  have h13 := congrArg (L v) (J4_eq_zero u y z x)
  have h14 := J4_eq_zero u x (v ∘ⱼ z) y
  have h15 := congrArg (L u) (J4_eq_zero v y z x)
  simp only [J4, T, map_add, map_sub, map_smul, map_zero, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply]
    at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ⊢
  simp only [jcomm] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ⊢
  linear_combination (norm := module) (4 : ℝ) • h1 - (4 : ℝ) • h2 - (4 : ℝ) • h3 + (4 : ℝ) • h4 +
    (4 : ℝ) • h5 - (4 : ℝ) • h6 + (4 : ℝ) • h7 - (4 : ℝ) • h8 + (4 : ℝ) • h9 - (4 : ℝ) • h10 -
    (4 : ℝ) • h11 + (4 : ℝ) • h12 - (4 : ℝ) • h13 - (4 : ℝ) • h14 + (4 : ℝ) • h15

/-- `T b a (T b a z) - T (P(b) a) a z = 2 P(b) P(a) z`. -/
theorem T_T (a b z : J) :
    T b a (T b a z) - T (P b a) a z = (2 : ℝ) • P b (P a z) := by
  have h1 := J4_eq_zero b b (a ∘ⱼ z) a
  have h2 := congrArg (L b) (J4_eq_zero a b z a)
  have h3 := J4_eq_zero a b (a ∘ⱼ b) z
  have h4 := J4_eq_zero a b (a ∘ⱼ z) b
  have h5 := congrArg (L a) (J4_eq_zero a b b z)
  have h6 := J4_eq_zero a a (b ∘ⱼ b) z
  have h7 := J4_eq_zero b z (a ∘ⱼ b) a
  have h8 := J4_eq_zero a z (b ∘ⱼ b) a
  have h9 := congrArg (L b) (J4_eq_zero a a b z)
  have h10 := congrArg (L a) (J4_eq_zero b b z a)
  simp only [J4, T, P_apply, map_add, map_sub, map_smul, map_zero, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  simp only [jcomm] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  linear_combination (norm := module) (-2 : ℝ) • h1 + (4 : ℝ) • h2 - (4 : ℝ) • h3 +
    (4 : ℝ) • h4 + (2 : ℝ) • h5 + (2 : ℝ) • h6 + (4 : ℝ) • h7 - (2 : ℝ) • h8 - (4 : ℝ) • h9 -
    (2 : ℝ) • h10

/-- `(P(a) b)² = P(a) P(b) a²`. -/
theorem P_apply_sq (a b : J) : P a b ∘ⱼ P a b = P a (P b (a ∘ⱼ a)) := by
  have h1 := J4_eq_zero a b (a ∘ⱼ b) (a ∘ⱼ a)
  have h2 := congrArg (L b) (J4_eq_zero a a a (a ∘ⱼ b))
  have h3 := congrArg (L (a ∘ⱼ b)) (J4_eq_zero a a a b)
  have h4 := congrArg (L (a ∘ⱼ a)) (J4_eq_zero a a b b)
  have h5 := J4_eq_zero a a (a ∘ⱼ b) (a ∘ⱼ b)
  have h6 := J4_eq_zero a b (b ∘ⱼ (a ∘ⱼ a)) a
  have h7 := congrArg (L b) (congrArg (L a) (J4_eq_zero a a a b))
  have h8 := J4_eq_zero a a (b ∘ⱼ (a ∘ⱼ a)) b
  have h9 := congrArg (L a) (congrArg (L b) (J4_eq_zero a a a b))
  have h10 := congrArg (L a) (J4_eq_zero a a b (a ∘ⱼ b))
  have h11 := congrArg (L a) (congrArg (L a) (J4_eq_zero a a b b))
  have h12 := J4_eq_zero a a a (b ∘ⱼ (a ∘ⱼ b))
  have h13 := J4_eq_zero a a (b ∘ⱼ (a ∘ⱼ b)) a
  simp only [J4, P_apply, map_add, map_sub, map_smul, map_zero, LinearMap.sub_apply,
    LinearMap.smul_apply] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ⊢
  simp only [jcomm] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ⊢
  linear_combination (norm := module) (-2 : ℝ) • h1 - (2 / 3 : ℝ) • h2 + (2 / 3 : ℝ) • h3 - h4 +
    (2 : ℝ) • h5 + (2 : ℝ) • h6 - (2 / 3 : ℝ) • h7 - h8 + (2 / 3 : ℝ) • h9 + (2 : ℝ) • h10 +
    (2 : ℝ) • h11 + (4 / 3 : ℝ) • h12 - (2 : ℝ) • h13

/-- The fundamental formula `P(P(a) b) = P(a) P(b) P(a)`. -/
theorem P_P_apply (a b z : J) : P (P a b) z = P a (P b (P a z)) := by
  have hs (r : ℝ) (x y z : J) : T (r • x) y z = r • T x y z := by
    simp only [T, map_smul, LinearMap.smul_apply]; module
  have hs' (r : ℝ) (x y z : J) : T x (r • y) z = r • T x y z := by
    simp only [T, map_smul, LinearMap.smul_apply]; module
  have hs'' (r : ℝ) (x y z : J) : T x y (r • z) = r • T x y z := by
    simp only [T, map_smul, LinearMap.smul_apply]; module
  have h1 := T_five a b a z (P a b)
  have h2 : T a b (T a z (P a b)) = P a (T b a (T z a b)) := by rw [T_P a z b, T_P]
  have h3 : T a z (T a b (P a b)) = (2 : ℝ) • P a (T z a (P b a)) := by
    rw [T_P a b b, T_self, map_smul, hs'', T_P]
  have h4 : T a (T b a z) (P a b) = P a (T (T b a z) a b) := T_P _ _ _
  have h5 := congrArg (P a) (T_T a b z)
  rw [h2, h3, h4, T_self, hs, T_self, T_comm z a b, T_comm z a (P b a), T_comm _ a b] at h1
  simp only [map_sub, map_smul] at h5
  linear_combination (norm := module) (-1 / 4 : ℝ) • h1 + (1 / 2 : ℝ) • h5

end GibbsChart
