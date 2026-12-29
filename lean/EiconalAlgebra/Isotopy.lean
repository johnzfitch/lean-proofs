/-
"Eiconal Algebras in Dimension Twenty-Six", Corollary 13.2, second sentence: unbased cubic data
on a 27-space recovers the Albert product on it up to isotopy, based cubic data recovers the product
itself.

`J'` is isotopic to `J` if it is isomorphic to `J` with the product
`x ∘_u y = x∘(u∘y) + y∘(u∘x) - u∘(x∘y)` for an invertible `u`. The file proves, for algebras
`J = ke ⊕ V` with `dim V ≥ 2` over a field of characteristic zero,

* `J ≅ J'` if and only if a linear bijection carries norm and unit of `J` to those of `J'`,
* `J'` is isotopic to `J` if and only if a linear bijection carries the norm of `J` to a nonzero
  multiple of the norm of `J'`.

The proof uses cubic norm structures. The isotope at `u` has the norm `N(u) N(x)`, the base point
`u⁻¹ = N(u)⁻¹ u^#` and the adjoint `N(u)⁻¹ U_{u^#}(x^#)`, and the product is determined by norm and
base point. For the other direction the norm must be determined by the product. For
`dim J ≥ 3` it is (`CubicNorm.norm_of_prod`): two norms with the same product give two generic
equations of degree three, whose difference would make every element of `J` satisfy a quadratic
equation.
-/
import EiconalAlgebra.Coordinates
import EiconalAlgebra.Dichotomy
import EiconalAlgebra.JordanTrace

namespace EiconalAlgebra

namespace CubicNorm

variable {k J : Type*} [Field k] [AddCommGroup J] [Module k J] (D : CubicNorm k J)
  [NeZero (6 : k)]

/-! ### Identities of a cubic norm structure -/

omit [NeZero (6 : k)] in
/-- `N(e; x)` and the values of the polarized norm. -/
lemma dnorm_smul_left (a : k) (x y : J) : D.dnorm (a • x) y = a ^ 2 * D.dnorm x y := by
  simp only [CubicData.dnorm, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- `(x + t y)^# = x^# + t x × y + t² y^#`. -/
lemma sharp_add_smul (x y : J) (t : k) :
    D.sharp (x + t • y) = D.sharp x + t • D.cross x y + t ^ 2 • D.sharp y := by
  have h2 := two_ne (k := k)
  simp only [CubicData.sharp, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    D.cross_comm y x]
  match_scalars <;> field_simp
  ring

omit [NeZero (6 : k)] in
lemma sharp_smul (a : k) (x : J) : D.sharp (a • x) = a ^ 2 • D.sharp x := by
  simp only [CubicData.sharp, map_smul, LinearMap.smul_apply]; module

private lemma sharp_lin (x y : J) :
    D.cross (D.sharp x) (D.cross x y) = D.norm x • y + D.dnorm x y • x ∧
    D.sharp (D.cross x y) + D.cross (D.sharp x) (D.sharp y) =
      D.dnorm x y • y + D.dnorm y x • x := by
  have h2 := two_ne (k := k)
  have h3 := three_ne (k := k)
  have h6 := six_ne (k := k)
  have key : ∀ t : k, D.sharp (D.sharp x + t • D.cross x y + t ^ 2 • D.sharp y) =
      (D.norm x + t * D.dnorm x y + t ^ 2 * D.dnorm y x + t ^ 3 * D.norm y) • (x + t • y) := by
    intro t
    rw [← sharp_add_smul, D.sharp_sharp, D.norm_add_smul]
  have k1 := key 1
  have k2 := key (-1)
  have k3 := key 2
  have k4 := key (-2)
  have hx := D.sharp_sharp x
  have hy := D.sharp_sharp y
  generalize D.sharp x = a at *
  generalize D.sharp y = b at *
  generalize D.cross x y = c at *
  simp only [CubicData.sharp, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    D.cross_comm c a, D.cross_comm b a, D.cross_comm b c] at k1 k2 k3 k4 hx hy ⊢
  constructor
  · have : (12 : k) • D.cross a c = (12 : k) • (D.norm x • y + D.dnorm x y • x) := by
      linear_combination (norm := skip) (8 : k) • (k1 - k2) - (k3 - k4)
      match_scalars <;> field_simp <;> ring
    have h12 : (12 : k) ≠ 0 := by
      rw [show (12 : k) = 2 * 6 by norm_num]; exact mul_ne_zero h2 h6
    exact smul_right_injective J h12 this
  · linear_combination (norm := skip) (2⁻¹ : k) • (k1 + k2) - hx - hy
    match_scalars <;> field_simp <;> ring

/-- `x^# × (x × y) = N(x) y + N(x; y) x`, the first linearization of the adjoint identity. -/
lemma sharp_cross_cross (x y : J) :
    D.cross (D.sharp x) (D.cross x y) = D.norm x • y + D.dnorm x y • x := (D.sharp_lin x y).1

/-- `(x × y)^# + x^# × y^# = N(x; y) y + N(y; x) x`, the second linearization. -/
lemma sharp_cross (x y : J) :
    D.sharp (D.cross x y) + D.cross (D.sharp x) (D.sharp y) =
      D.dnorm x y • y + D.dnorm y x • x := (D.sharp_lin x y).2

lemma T_cross' (x y z : J) : D.T x (D.cross y z) = D.T (D.cross x y) z := by
  rw [D.T_symm, D.T_cross, D.T_cross, D.n_swap' y z x, D.n_swap y x z]

omit [NeZero (6 : k)] in
/-- `T(x^#, x) = 3 N(x)`. -/
lemma T_sharp_self (x : J) : D.T (D.sharp x) x = 3 * D.norm x := by rw [← D.dnorm_eq]; rfl

/-- `N(x^#) = N(x)²`. -/
lemma norm_sharp (x : J) : D.norm (D.sharp x) = D.norm x ^ 2 := by
  have h3 := three_ne (k := k)
  have h := D.T_sharp_self (D.sharp x)
  rw [D.sharp_sharp, map_smul, LinearMap.smul_apply, D.T_symm, D.T_sharp_self, smul_eq_mul] at h
  refine mul_left_cancel₀ h3 ?_
  linear_combination -h

lemma cross_self (x : J) : D.cross x x = (2 : k) • D.sharp x := by
  rw [CubicData.sharp, smul_smul, mul_inv_cancel₀ (two_ne (k := k)), one_smul]

omit [NeZero (6 : k)] in
lemma norm_smul (a : k) (x : J) : D.norm (a • x) = a ^ 3 * D.norm x := by
  simp only [CubicData.norm, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- The quadratic operator `U_x y = T(x,y) x - x^# × y`. -/
def U (x : J) : J →ₗ[k] J := (D.T x).smulRight x - D.cross (D.sharp x)

omit [NeZero (6 : k)] in
lemma U_apply (x y : J) : D.U x y = D.T x y • x - D.cross (D.sharp x) y := rfl

omit [NeZero (6 : k)] in
lemma U_smul (a : k) (x y : J) : D.U (a • x) y = a ^ 2 • D.U x y := by
  simp only [U_apply, D.sharp_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; module

/-- `U_x` is self-adjoint for `T`. -/
lemma T_U (x y z : J) : D.T (D.U x y) z = D.T y (D.U x z) := by
  simp only [U_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [D.T_cross', D.cross_comm y, D.T_symm y x]
  ring

variable {D} (hT : D.T.Nondegenerate)

include hT

/-- `x × (x^# × y) = N(x) y + T(x, y) x^#`. -/
lemma cross_sharp_cross (x y : J) :
    D.cross x (D.cross (D.sharp x) y) = D.norm x • y + D.T x y • D.sharp x := by
  rw [← sub_eq_zero]
  refine hT.1 _ fun z => ?_
  have h1 : D.T (D.cross x (D.cross (D.sharp x) y)) z =
      D.norm x * D.T y z + D.T x y * D.T (D.sharp x) z := by
    rw [D.cross_comm x, ← D.T_cross', D.cross_comm (D.sharp x), ← D.T_cross',
      D.sharp_cross_cross, map_add, map_smul, map_smul, D.dnorm_eq, D.T_symm y x, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [map_sub, LinearMap.sub_apply, h1, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, sub_self]

/-- `U_{x^#} U_x = N(x)²`. -/
lemma U_sharp_U (x y : J) : D.U (D.sharp x) (D.U x y) = D.norm x ^ 2 • y := by
  have h1 : D.T (D.sharp x) (D.U x y) = D.norm x * D.T x y := by
    rw [U_apply, map_sub, map_smul, D.T_sharp_self, D.T_cross',
      D.cross_self, D.sharp_sharp, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    simp only [smul_eq_mul]; ring
  have h3 : D.cross x (D.U x y) = D.T x y • D.sharp x - D.norm x • y := by
    rw [U_apply, map_sub, map_smul, cross_sharp_cross hT, D.cross_self]
    module
  rw [U_apply D (D.sharp x), h1, D.sharp_sharp, map_smul, LinearMap.smul_apply, h3]
  module

/-- `U_x U_{x^#} = N(x)²`. -/
lemma U_U_sharp (x y : J) : D.U x (D.U (D.sharp x) y) = D.norm x ^ 2 • y := by
  rw [← sub_eq_zero]
  refine hT.1 _ fun z => ?_
  rw [map_sub, LinearMap.sub_apply, D.T_U, D.T_U, U_sharp_U hT, map_smul, map_smul,
    LinearMap.smul_apply, sub_self]

omit hT in
/-- `(U_x y)^# = U_{x^#} (y^#)`. -/
lemma sharp_U (hT : D.T.Nondegenerate) (x y : J) :
    D.sharp (D.U x y) = D.U (D.sharp x) (D.sharp y) := by
  have h1 := D.sharp_cross (D.sharp x) y
  have h2 := cross_sharp_cross hT x y
  rw [D.dnorm_eq, D.sharp_sharp, D.dnorm_eq] at h1
  rw [U_apply, U_apply, D.sharp_sharp, sub_eq_add_neg, ← neg_one_smul k (D.cross (D.sharp x) y),
    D.sharp_add_smul, D.sharp_smul, map_smul, LinearMap.smul_apply, h2, eq_sub_of_add_eq h1,
    D.T_symm (D.sharp x)]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  module

/-- `N(U_x y) = N(x)² N(y)`. -/
lemma norm_U (x y : J) : D.norm (D.U x y) = D.norm x ^ 2 * D.norm y := by
  have h3 := three_ne (k := k)
  refine mul_left_cancel₀ h3 ?_
  rw [← D.T_sharp_self, sharp_U hT, D.T_U, U_sharp_U hT, map_smul, D.T_sharp_self, smul_eq_mul]
  ring

omit hT

/-! ### The isotope -/

/-- The product `x ∘_u y = x∘(u∘y) + y∘(u∘x) - u∘(x∘y)` of the isotope at `u`. -/
def isoProd (D : CubicNorm k J) (u x y : J) : J :=
  D.prod x (D.prod u y) + D.prod y (D.prod u x) - D.prod u (D.prod x y)

/-- The linearization of `x × x^#`. -/
lemma cross_cross_cyc (D : CubicNorm k J) (x y z : J) :
    D.cross x (D.cross y z) + D.cross y (D.cross z x) + D.cross z (D.cross x y) =
      (D.tr x * D.S y z + D.tr y * D.S z x + D.tr z * D.S x y - 6 * D.n x y z) • D.e -
      (D.tr x • D.cross y z + D.tr y • D.cross z x + D.tr z • D.cross x y) -
      (D.S x y • z + D.S y z • x + D.S z x • y) := by
  have h2 := two_ne (k := k)
  have key : ∀ x, D.cross x (D.cross x x) =
      (D.tr x * D.S x x - 2 * D.norm x) • D.e - D.tr x • D.cross x x - D.S x x • x := by
    intro x
    have h := D.cross_sharp x
    rw [CubicData.sharp, map_smul] at h
    have h3 : D.cross x (D.cross x x) = (2 : k) • ((2 : k)⁻¹ • D.cross x (D.cross x x)) := by
      rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
    rw [h3, h]
    match_scalars <;> field_simp
  have k1 := key (x + y + z)
  have k2 := key (x + y)
  have k3 := key (y + z)
  have k4 := key (x + z)
  have k5 := key x
  have k6 := key y
  have k7 := key z
  have n1 : D.n y x z = D.n x y z := D.n_swap _ _ _
  have n2 : D.n x z y = D.n x y z := D.n_swap' _ _ _
  have n3 : D.n y z x = D.n x y z := by rw [D.n_swap', n1]
  have n4 : D.n z x y = D.n x y z := by rw [D.n_swap, n2]
  have n5 : D.n z y x = D.n x y z := by rw [D.n_swap, n3]
  have e : ∀ a b, D.n b a a = D.n a a b := fun a b => by rw [D.n_swap, D.n_swap']
  have e' : ∀ a b, D.n a b a = D.n a a b := fun a b => D.n_swap' _ _ _
  have m1 : D.n y x D.e = D.n x y D.e := D.n_swap _ _ _
  have m2 : D.n z x D.e = D.n x z D.e := D.n_swap _ _ _
  have m3 : D.n z y D.e = D.n y z D.e := D.n_swap _ _ _
  simp only [CubicData.norm, CubicData.S, map_add, LinearMap.add_apply, D.cross_comm y x,
    D.cross_comm z x, D.cross_comm z y, n1, n2, n3, n4, n5, e, e', m1, m2,
    m3] at k1 k2 k3 k4 k5 k6 k7 ⊢
  have : (2 : k) • (D.cross x (D.cross y z) + D.cross y (D.cross x z) + D.cross z (D.cross x y)) =
      (2 : k) • ((D.tr x * (6 * D.n y z D.e) + D.tr y * (6 * D.n x z D.e) +
        D.tr z * (6 * D.n x y D.e) - 6 * D.n x y z) • D.e -
      (D.tr x • D.cross y z + D.tr y • D.cross x z + D.tr z • D.cross x y) -
      ((6 * D.n x y D.e) • z + (6 * D.n y z D.e) • x + (6 * D.n x z D.e) • y)) := by
    linear_combination (norm := skip) k1 - k2 - k3 - k4 + k5 + k6 + k7
    match_scalars <;> ring
  exact smul_right_injective J h2 this

/-- `x ∘_u y = ½ (T(u,x) y + T(u,y) x - u × (x × y))`. -/
lemma isoProd_eq (D : CubicNorm k J) (u x y : J) : D.isoProd u x y =
    (2 : k)⁻¹ • (D.T u x • y + D.T u y • x - D.cross u (D.cross x y)) := by
  have h2 := two_ne (k := k)
  have h := cross_cross_cyc D x y u
  have hS : ∀ a b, D.S a b = D.tr a * D.tr b - D.T a b := fun a b => by
    rw [CubicData.T_apply]; ring
  have hp : ∀ a b c, D.prod a (D.prod b c) = (2 : k)⁻¹ • ((2 : k)⁻¹ • (D.cross a (D.cross b c) +
      D.tr b • D.cross a c + D.tr c • D.cross a b - D.S b c • (D.tr a • D.e - a)) +
      D.tr a • D.prod b c + D.T b c • a - (D.tr a * D.T b c - D.T (D.prod b c) a) • D.e) := by
    intro a b c
    have h3 : D.cross a (D.prod b c) = (2 : k)⁻¹ • (D.cross a (D.cross b c) +
        D.tr b • D.cross a c + D.tr c • D.cross a b - D.S b c • (D.tr a • D.e - a)) := by
      rw [CubicData.prod, map_smul, map_sub, map_add, map_add, map_smul, map_smul, map_smul,
        D.cross_comm a D.e, D.e_cross]
    rw [CubicData.prod, h3, D.tr_prod, hS a, D.tr_prod, D.T_symm a]
  have n1 : D.n u y x = D.n x y u := by rw [D.n_swap', D.n_swap, D.n_swap']
  have n2 : D.n u x y = D.n x y u := by rw [D.n_swap, D.n_swap']
  rw [isoProd, hp, hp, hp, D.T_prod, D.T_prod, D.T_prod, CubicData.prod, CubicData.prod,
    CubicData.prod]
  simp only [hS, D.T_symm y x, D.T_symm u x, D.T_symm u y, D.cross_comm u y, D.cross_comm u x,
    D.cross_comm y x, n1, n2] at h ⊢
  linear_combination (norm := skip) (4⁻¹ : k) • h
  have h4 : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  match_scalars <;> field_simp <;> ring


/-! ### The isotope -/

/-- The cubic data of the isotope at `u`: the norm `N(u) N(x)`, the base point
`u⁻¹ = N(u)⁻¹ u^#`, and the adjoint `N(u)⁻¹ U_{u^#} (x^#)`. -/
def isoData (D : CubicNorm k J) (u : J) : CubicData k J where
  n := D.norm u • D.n
  cross := (D.norm u)⁻¹ • D.cross.compr₂ (D.U (D.sharp u))
  e := (D.norm u)⁻¹ • D.sharp u
  n_swap x y z := by simp only [LinearMap.smul_apply]; rw [D.n_swap]
  n_swap' x y z := by simp only [LinearMap.smul_apply]; rw [D.n_swap']
  cross_comm x y := by
    simp only [LinearMap.smul_apply, LinearMap.compr₂_apply]; rw [D.cross_comm]

section IsoData

variable (D) (u : J)

omit [NeZero (6 : k)] in
lemma isoData_norm (x : J) : (D.isoData u).norm x = D.norm u * D.norm x := rfl

omit [NeZero (6 : k)] in
lemma isoData_e : (D.isoData u).e = (D.norm u)⁻¹ • D.sharp u := rfl

omit [NeZero (6 : k)] in
lemma isoData_cross (x y : J) :
    (D.isoData u).cross x y = (D.norm u)⁻¹ • D.U (D.sharp u) (D.cross x y) := rfl

omit [NeZero (6 : k)] in
lemma isoData_sharp (x : J) :
    (D.isoData u).sharp x = (D.norm u)⁻¹ • D.U (D.sharp u) (D.sharp x) := by
  change (2 : k)⁻¹ • ((D.norm u)⁻¹ • D.U (D.sharp u) (D.cross x x)) =
    (D.norm u)⁻¹ • D.U (D.sharp u) ((2 : k)⁻¹ • D.cross x x)
  rw [map_smul, smul_comm]

omit [NeZero (6 : k)] in
lemma isoData_dnorm (x y : J) : (D.isoData u).dnorm x y = D.norm u * D.dnorm x y := by
  change 3 * (D.norm u * D.n x x y) = D.norm u * (3 * D.n x x y); ring

variable (hu : D.norm u ≠ 0)

include hu

omit [NeZero (6 : k)] in
lemma isoData_tr (x : J) : (D.isoData u).tr x = D.T u x := by
  have h1 : (D.isoData u).tr x = (D.isoData u).dnorm (D.isoData u).e x := rfl
  rw [h1, isoData_dnorm, isoData_e, D.dnorm_eq, D.sharp_smul, D.sharp_sharp, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

lemma isoData_S (x y : J) : (D.isoData u).S x y = D.T (D.sharp u) (D.cross x y) := by
  have h1 : (D.isoData u).S x y = D.norm u * (6 * D.n x y (D.isoData u).e) := by
    change 6 * (D.norm u * D.n x y _) = _; ring
  rw [h1, ← D.T_cross, isoData_e, map_smul, smul_eq_mul, D.T_symm (D.sharp u)]
  field_simp

/-- The bilinear trace of the isotope is `T(U_u x, y)`. -/
lemma isoData_T (x y : J) : (D.isoData u).T x y = D.T (D.U u x) y := by
  rw [CubicData.T_apply, isoData_tr D u hu, isoData_tr D u hu, isoData_S D u hu, U_apply, map_sub,
    LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, D.T_cross']

end IsoData

/-- The isotope of a cubic norm structure at `u` with `N(u) ≠ 0` is a cubic norm structure. By
`isotope_prod` its product is `x∘(u∘y) + y∘(u∘x) - u∘(x∘y)`. -/
def isotope (D : CubicNorm k J) (hT : D.T.Nondegenerate) (u : J) (hu : D.norm u ≠ 0) :
    CubicNorm k J where
  toCubicData := D.isoData u
  norm_e := by
    rw [isoData_norm, isoData_e, D.norm_smul, D.norm_sharp]; field_simp
  e_cross x := by
    rw [isoData_cross, isoData_tr D u hu, isoData_e, map_smul, LinearMap.smul_apply, map_smul,
      U_apply, D.sharp_sharp, map_smul, LinearMap.smul_apply, cross_sharp_cross hT, D.T_cross',
      D.cross_self, D.sharp_sharp, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    simp only [smul_eq_mul]
    match_scalars <;> field_simp
    ring
  dnorm_eq x y := by
    rw [isoData_dnorm, isoData_T D u hu, isoData_sharp, map_smul, U_U_sharp hT, smul_smul,
      map_smul, LinearMap.smul_apply, D.dnorm_eq, smul_eq_mul]
    field_simp
  sharp_sharp x := by
    rw [isoData_sharp, isoData_sharp, D.sharp_smul, sharp_U hT, D.sharp_sharp, D.sharp_sharp,
      map_smul, map_smul, U_smul, map_smul, map_smul, U_sharp_U hT, isoData_norm]
    match_scalars; field_simp

lemma isotope_norm (hT : D.T.Nondegenerate) (u : J) (hu : D.norm u ≠ 0) (x : J) :
    (D.isotope hT u hu).norm x = D.norm u * D.norm x := rfl

lemma isotope_e (hT : D.T.Nondegenerate) (u : J) (hu : D.norm u ≠ 0) :
    (D.isotope hT u hu).e = (D.norm u)⁻¹ • D.sharp u := rfl

/-- The product of the isotope is `x ∘_u y = x∘(u∘y) + y∘(u∘x) - u∘(x∘y)`. -/
theorem isotope_prod (D : CubicNorm k J) (hT : D.T.Nondegenerate) (u : J) (hu : D.norm u ≠ 0)
    (x y : J) : (D.isotope hT u hu).prod x y = D.isoProd u x y := by
  change (2 : k)⁻¹ • ((D.isoData u).cross x y + (D.isoData u).tr x • y + (D.isoData u).tr y • x -
    (D.isoData u).S x y • (D.isoData u).e) = _
  rw [isoProd_eq, isoData_cross, isoData_tr D u hu, isoData_tr D u hu, isoData_S D u hu,
    isoData_e, U_apply, D.sharp_sharp, map_smul, LinearMap.smul_apply]
  match_scalars <;> field_simp
  ring

/-- The bilinear trace of an isotope is nondegenerate. -/
theorem isotope_nondegenerate (hT : D.T.Nondegenerate) (u : J) (hu : D.norm u ≠ 0) :
    (D.isotope hT u hu).T.Nondegenerate := by
  have key : ∀ x, (∀ y, (D.isotope hT u hu).T x y = 0) → x = 0 := fun x h => by
    have h1 : D.U u x = 0 := hT.1 _ fun y => (isoData_T D u hu x y).symm.trans (h y)
    have h2 := U_sharp_U hT u x
    rw [h1, map_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero 2 hu)
  exact ⟨key, fun y h => key y fun x => by rw [(D.isotope hT u hu).T_symm]; exact h x⟩

/-! ### Based cubic data -/

omit [NeZero (6 : k)] in
private lemma six_n (F : CubicNorm k J) (x y z : J) : 6 * F.n x y z = F.norm (x + y + z) -
    F.norm (x + y) - F.norm (y + z) - F.norm (x + z) + F.norm x + F.norm y + F.norm z := by
  have n1 : F.n y x z = F.n x y z := F.n_swap _ _ _
  have n2 : F.n x z y = F.n x y z := F.n_swap' _ _ _
  have n3 : F.n y z x = F.n x y z := by rw [F.n_swap', n1]
  have n4 : F.n z x y = F.n x y z := by rw [F.n_swap, n2]
  have n5 : F.n z y x = F.n x y z := by rw [F.n_swap, n3]
  have e : ∀ a b, F.n b a a = F.n a a b := fun a b => by rw [F.n_swap, F.n_swap']
  have e' : ∀ a b, F.n a b a = F.n a a b := fun a b => F.n_swap' _ _ _
  simp only [CubicData.norm, map_add, LinearMap.add_apply, n1, n2, n3, n4, n5, e, e']
  ring

section Based

variable {J' : Type*} [AddCommGroup J'] [Module k J'] {D' : CubicNorm k J'} (f : J ≃ₗ[k] J')

/-- Polarization: a linear map that preserves the norms preserves the trilinear forms. -/
lemma n_of_norm (h : ∀ x, D'.norm (f x) = D.norm x) (x y z : J) :
    D'.n (f x) (f y) (f z) = D.n x y z := by
  have h6 := six_ne (k := k)
  refine mul_left_cancel₀ h6 ?_
  rw [six_n, six_n]
  simp only [← map_add, h]

variable (h : ∀ x, D'.norm (f x) = D.norm x) (he : f D.e = D'.e)

include h he

lemma tr_of_norm (x : J) : D'.tr (f x) = D.tr x := by
  rw [CubicData.tr_apply, ← he, n_of_norm f h, CubicData.tr_apply]

lemma T_of_norm (x y : J) : D'.T (f x) (f y) = D.T x y := by
  rw [CubicData.T_apply, CubicData.T_apply, tr_of_norm f h he, tr_of_norm f h he, CubicData.S,
    CubicData.S, ← he, n_of_norm f h]

/-- Based cubic data recovers the algebra: a linear bijection that preserves the norm and the base
point preserves the product. -/
theorem prod_of_norm (hT' : D'.T.Nondegenerate) (x y : J) :
    f (D.prod x y) = D'.prod (f x) (f y) := by
  rw [← sub_eq_zero]
  refine hT'.1 _ fun w => ?_
  obtain ⟨z, rfl⟩ := f.surjective w
  rw [map_sub, LinearMap.sub_apply, T_of_norm f h he, D.T_prod, D'.T_prod]
  simp only [T_of_norm f h he, tr_of_norm f h he, n_of_norm f h, sub_self]

end Based


/-! ### The norm is determined by the product -/

omit [NeZero (6 : k)] in
lemma e_ne_zero (D : CubicNorm k J) : D.e ≠ 0 := fun h => by
  have h1 := D.norm_e
  rw [h, CubicData.norm, map_zero] at h1
  exact zero_ne_one h1

section Unique

variable {J' : Type*} [AddCommGroup J'] [Module k J'] {D' : CubicNorm k J'} (f : J ≃ₗ[k] J')
  (hf : ∀ x y, f (D.prod x y) = D'.prod (f x) (f y))

include hf

lemma map_e_of_prod : f D.e = D'.e := by
  have h := hf (f.symm D'.e) D.e
  rwa [D.prod_e, f.apply_symm_apply, D'.prod_comm, D'.prod_e, eq_comm] at h

/-- Two cubic norm structures with the same product and the same linear trace have the same norm. -/
lemma norm_of_tr (h : ∀ x, D'.tr (f x) = D.tr x) (x : J) : D'.norm (f x) = D.norm x := by
  have he := map_e_of_prod f hf
  have hS : ∀ x, D'.S (f x) (f x) = D.S x x := fun x => by
    have h1 := D.tr_prod x x
    have h2 := D'.tr_prod (f x) (f x)
    rw [← hf, h, h1, CubicData.T_apply, CubicData.T_apply, h] at h2
    linear_combination h2
  have h1 := congrArg f (D.cayley_hamilton x)
  have h2 := D'.cayley_hamilton (f x)
  simp only [map_add, map_sub, map_smul, map_zero, hf, he] at h1
  rw [h, hS] at h2
  have h3 : (D'.norm (f x) - D.norm x) • D'.e = 0 := by
    linear_combination (norm := module) h1 - h2
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right (e_ne_zero D'))

omit hf in
/-- An element of trace zero with `z∘z = a z + b e` has `T(z,z) = 6a²`, unless it is a multiple of
`e`. -/
lemma T_of_quadratic {z : J} (hz : D.tr z = 0) (hi : ∀ p q : k, p • D.e + q • z = 0 → q = 0)
    {a b : k} (h : D.prod z z = a • z + b • D.e) : D.T z z = 6 * a ^ 2 := by
  have h2 := two_ne (k := k)
  have h1 : D.T z z = 3 * b := by
    rw [← D.tr_prod, h, map_add, map_smul, map_smul, hz, D.tr_e, smul_eq_mul, smul_eq_mul]; ring
  have h3 : D.prod z (D.prod z z) = a • (a • z + b • D.e) + b • z := by
    rw [h, D.prod_comm, D.prod_add_left, D.prod_smul_left, D.prod_smul_left, h, D.prod_comm D.e,
      D.prod_e]
  have h4 := D.cayley_hamilton z
  have h5 : D.S z z = -(3 * b) := by rw [← h1, CubicData.T_apply, hz]; ring
  rw [h3, hz, h5] at h4
  have h6 := hi (a * b - D.norm z) (a ^ 2 + b - 2⁻¹ * (3 * b)) (by
    linear_combination (norm := module) h4)
  field_simp at h6
  rw [h1]
  linear_combination -3 * h6

/-- The linear trace is determined by the product if `dim J ≥ 3` and `T` is nondegenerate. For
`dim J = 2` this is false: on `k × k` with the coordinatewise product the norms `x²y` and `xy²`
both give cubic norm structures. -/
lemma tr_of_prod (hT : D.T.Nondegenerate) (hJ : 3 ≤ Module.finrank k J) (x : J) :
    D'.tr (f x) = D.tr x := by
  have h2 := two_ne (k := k)
  have h3 := three_ne (k := k)
  have h6 := six_ne (k := k)
  have he := map_e_of_prod f hf
  have : FiniteDimensional k J := Module.finite_of_finrank_pos (by omega)
  let l : J →ₗ[k] k := D.tr - D'.tr ∘ₗ f.toLinearMap
  have hl : ∀ x, l x = D.tr x - D'.tr (f x) := fun _ => rfl
  by_contra hx
  -- `x₁` has trace zero and different traces for the two structures
  obtain ⟨x₁, t1, l1⟩ : ∃ x₁, D.tr x₁ = 0 ∧ l x₁ ≠ 0 := by
    refine ⟨x - (3⁻¹ * D.tr x) • D.e, D.e_smul_add x, ?_⟩
    rw [map_sub, map_smul, hl D.e, he, D.tr_e, D'.tr_e, sub_self, smul_zero, sub_zero, hl]
    exact sub_ne_zero.2 (Ne.symm hx)
  have le : l D.e = 0 := by rw [hl, he, D.tr_e, D'.tr_e, sub_self]
  -- elements with different traces satisfy a quadratic equation
  have quad : ∀ y, l y ≠ 0 → ∃ a b : k, D.prod y y = a • y + b • D.e := by
    intro y hy
    have c1 := D.cayley_hamilton y
    have c2 := D'.cayley_hamilton (f y)
    rw [← hf, ← hf, ← he, ← map_smul, ← map_smul, ← map_smul, ← map_sub, ← map_add, ← map_sub] at c2
    have c3 := f.injective (c2.trans (map_zero f).symm)
    refine ⟨(l y)⁻¹ * (2⁻¹ * D.S y y - 2⁻¹ * D'.S (f y) (f y)),
      (l y)⁻¹ * (D'.norm (f y) - D.norm y), ?_⟩
    have c4 : l y • D.prod y y = (2⁻¹ * D.S y y - 2⁻¹ * D'.S (f y) (f y)) • y +
        (D'.norm (f y) - D.norm y) • D.e := by
      rw [hl]; linear_combination (norm := module) c3 - c1
    rw [mul_smul, mul_smul, ← smul_add, ← c4, smul_smul, inv_mul_cancel₀ hy, one_smul]
  obtain ⟨a₀, b₀, q1⟩ := quad x₁ l1
  have i1 : ∀ p q : k, p • D.e + q • x₁ = 0 → q = 0 := fun p q h => by
    have h1 := congrArg l h
    rw [map_add, map_smul, map_smul, le, smul_zero, zero_add, map_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right l1
  have T1 := T_of_quadratic t1 i1 q1
  -- the space of the `y` with `l y = 0` and `Tr y = 0`
  have key : ∀ y, l y = 0 → D.tr y = 0 → ∃ α : k, D.T y y = 6 * α ^ 2 ∧
      D.T x₁ y = 6 * a₀ * α := by
    intro y ly ty
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy, map_zero]; ring, by rw [hy, map_zero]; ring⟩
    have ind : ∀ p q r : k, p • D.e + q • x₁ + r • y = 0 → q = 0 ∧ r = 0 := fun p q r h => by
      have h1 := congrArg l h
      have h4 := congrArg D.tr h
      simp only [map_add, map_smul, le, ly, t1, ty, D.tr_e, map_zero, smul_eq_mul, mul_zero,
        add_zero, zero_add] at h1 h4
      have hq := (mul_eq_zero.1 h1).resolve_right l1
      have hp := (mul_eq_zero.1 h4).resolve_right h3
      rw [hq, hp, zero_smul, zero_smul, zero_add, zero_add] at h
      exact ⟨hq, (smul_eq_zero.1 h).resolve_right hy⟩
    have ex : ∀ t : k, ∃ a b : k, D.prod x₁ x₁ + (2 * t) • D.prod x₁ y + t ^ 2 • D.prod y y =
        a • (x₁ + t • y) + b • D.e := fun t => by
      obtain ⟨a, b, h⟩ := quad (x₁ + t • y) (by
        rw [map_add, map_smul, ly, smul_zero, add_zero]; exact l1)
      refine ⟨a, b, h ▸ ?_⟩
      rw [D.prod_add_left, D.prod_smul_left, D.prod_comm x₁ (_ + _), D.prod_comm y (_ + _),
        D.prod_add_left, D.prod_add_left, D.prod_smul_left, D.prod_smul_left, D.prod_comm y x₁]
      module
    obtain ⟨a1, b1, e1⟩ := ex 1
    obtain ⟨a2, b2, e2⟩ := ex (-1)
    obtain ⟨a3, b3, e3⟩ := ex 2
    -- coefficients of `y∘y` and `2 x₁∘y`
    have s1 : D.prod y y = (2⁻¹ * (a1 + a2) - a₀) • x₁ + (2⁻¹ * (a1 - a2)) • y +
        (2⁻¹ * (b1 + b2) - b₀) • D.e := by
      linear_combination (norm := skip) (2⁻¹ : k) • (e1 + e2) - q1
      match_scalars <;> field_simp <;> ring
    have s2 : D.prod x₁ y = (4⁻¹ * (a1 - a2)) • x₁ + (4⁻¹ * (a1 + a2)) • y +
        (4⁻¹ * (b1 - b2)) • D.e := by
      have h4 : (4 : k) ≠ 0 := by
        rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
      linear_combination (norm := skip) (4⁻¹ : k) • (e1 - e2)
      match_scalars <;> field_simp <;> ring
    rw [q1, s1, s2] at e3
    have h4 : (4 : k) ≠ 0 := by
      rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    obtain ⟨r1, r2⟩ := ind (b₀ + 4 * (4⁻¹ * (b1 - b2)) + 4 * (2⁻¹ * (b1 + b2) - b₀) - b3)
      (a₀ + 4 * (4⁻¹ * (a1 - a2)) + 4 * (2⁻¹ * (a1 + a2) - a₀) - a3)
      (4 * (4⁻¹ * (a1 + a2)) + 4 * (2⁻¹ * (a1 - a2)) - 2 * a3) (by
        linear_combination (norm := module) e3)
    field_simp at r1 r2
    have r3 : 2⁻¹ * (a1 + a2) = a₀ := by
      have h7 : (6 : k) * (a1 + a2) = 6 * (2 * a₀) := by linear_combination 2 * r1 - r2
      rw [mul_left_cancel₀ h6 h7, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    rw [r3, sub_self, zero_smul, zero_add] at s1
    set α := 2⁻¹ * (a1 - a2) with hα
    have Ty := T_of_quadratic ty (fun p q h => (ind p 0 q (by
      rw [zero_smul, add_zero]; exact h)).2) s1
    have s3 : D.prod (x₁ + y) (x₁ + y) = (a₀ + α) • (x₁ + y) +
        (b₀ + 2 * (4⁻¹ * (b1 - b2)) + (2⁻¹ * (b1 + b2) - b₀)) • D.e := by
      have h7 : 4⁻¹ * (a1 + a2) = 2⁻¹ * a₀ := by rw [← r3]; field_simp; ring
      have h8 : 4⁻¹ * (a1 - a2) = 2⁻¹ * α := by rw [hα]; field_simp; ring
      rw [h7, h8] at s2
      rw [D.prod_add_left, D.prod_comm x₁ (_ + _), D.prod_comm y (_ + _),
        D.prod_add_left, D.prod_add_left, D.prod_comm y x₁, q1, s1, s2]
      match_scalars <;> field_simp <;> ring
    have Txy := T_of_quadratic (by rw [map_add, t1, ty, add_zero]) (fun p q h => (ind p q q (by
      rw [add_assoc, ← smul_add]; exact h)).1) s3
    refine ⟨α, Ty, mul_left_cancel₀ h2 ?_⟩
    simp only [map_add, LinearMap.add_apply, D.T_symm y x₁, T1, Ty] at Txy
    linear_combination Txy
  -- every `z` is a combination of `e`, `x₁` and a `y`
  have zero : ∀ w, D.T w D.e = 0 → D.T w x₁ = 0 →
      (∀ y, l y = 0 → D.tr y = 0 → D.T w y = 0) → w = 0 := by
    intro w w1 w2 w3
    refine hT.1 w fun z => ?_
    have h7 := w3 (z - (3⁻¹ * D.tr z) • D.e - ((l x₁)⁻¹ * l z) • x₁)
      (by rw [map_sub, map_sub, map_smul, map_smul, le, smul_zero, sub_zero, smul_eq_mul]
          field_simp; ring)
      (by rw [map_sub, D.e_smul_add, map_smul, t1, smul_zero, sub_zero])
    rw [map_sub, map_sub, map_smul, map_smul, w1, w2, smul_zero, smul_zero, sub_zero,
      sub_zero] at h7
    exact h7
  have x0 : x₁ ≠ 0 := fun h => l1 (by rw [h, map_zero])
  by_cases ha : a₀ = 0
  · refine x0 (zero x₁ (by rw [D.T_e, t1]) (by rw [T1, ha]; ring) fun y ly ty => ?_)
    obtain ⟨α, -, h7⟩ := key y ly ty
    rw [h7, ha]; ring
  · -- a nonzero `y₁`
    obtain ⟨y₁, hy1, hy0⟩ : ∃ y ∈ LinearMap.ker (l.prod D.tr), y ≠ 0 := by
      refine Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt ?_)
      rw [Module.finrank_prod, Module.finrank_self]; omega
    replace hy1 : l y₁ = 0 ∧ D.tr y₁ = 0 :=
      Prod.mk_eq_zero.1 (show ((l y₁, D.tr y₁) : k × k) = 0 from LinearMap.mem_ker.1 hy1)
    obtain ⟨α, c1, c2⟩ := key y₁ hy1.1 hy1.2
    have hw := zero (α • x₁ - a₀ • y₁) (by
        rw [D.T_e, map_sub, map_smul, map_smul, t1, hy1.2, smul_zero, smul_zero, sub_zero])
      (by rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.smul_apply, D.T_symm y₁, T1, c2, smul_eq_mul, smul_eq_mul]; ring)
      (fun y ly ty => by
        obtain ⟨β, d1, d2⟩ := key y ly ty
        obtain ⟨γ, f1, f2⟩ := key (y₁ + y) (by rw [map_add, hy1.1, ly, add_zero])
          (by rw [map_add, hy1.2, ty, add_zero])
        rw [map_add, c2, d2] at f2
        have hγ : γ = α + β := by
          refine mul_left_cancel₀ (mul_ne_zero h6 ha) ?_
          linear_combination -f2
        simp only [map_add, LinearMap.add_apply, c1, d1, D.T_symm y y₁, hγ] at f1
        have f3 : D.T y₁ y = 6 * α * β := by
          refine mul_left_cancel₀ h2 ?_
          linear_combination f1
        rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, d2, f3, smul_eq_mul, smul_eq_mul]
        ring)
    have h7 := congrArg l hw
    rw [map_sub, map_smul, map_smul, hy1.1, smul_zero, sub_zero, map_zero, smul_eq_mul] at h7
    have hα := (mul_eq_zero.1 h7).resolve_right l1
    rw [hα, zero_smul, zero_sub, neg_eq_zero] at hw
    exact hy0 ((smul_eq_zero.1 hw).resolve_left ha)

/-- The norm is determined by the product if `dim J ≥ 3` and `T` is nondegenerate. -/
theorem norm_of_prod (hT : D.T.Nondegenerate) (hJ : 3 ≤ Module.finrank k J) (x : J) :
    D'.norm (f x) = D.norm x := norm_of_tr f hf (tr_of_prod f hf hT hJ) x

end Unique

/-! ### Unbased cubic data -/

/-- Two cubic norm structures are isotopic if the algebra of the second is isomorphic to an isotope
`(J, ∘_u)`, `N(u) ≠ 0`, of the first. By `isInvertible_iff` below `N(u) ≠ 0` says that `u` is
invertible. -/
def Isotopic {J' : Type*} [AddCommGroup J'] [Module k J'] (D : CubicNorm k J)
    (D' : CubicNorm k J') : Prop :=
  ∃ u, D.norm u ≠ 0 ∧ ∃ g : J ≃ₗ[k] J', ∀ x y, g (D.isoProd u x y) = D'.prod (g x) (g y)

section Unbased

variable {J' : Type*} [AddCommGroup J'] [Module k J'] {D' : CubicNorm k J'}

/-- Unbased cubic data recovers the algebra up to isotopy: a linear bijection `f` with
`N'(f x) = ν N(x)`, `ν ≠ 0`, is an isomorphism from an isotope of the first algebra onto the
second. -/
theorem isotopic_of_norm (hT : D.T.Nondegenerate) (hT' : D'.T.Nondegenerate) (f : J ≃ₗ[k] J')
    {ν : k} (hν : ν ≠ 0) (h : ∀ x, D'.norm (f x) = ν * D.norm x) : Isotopic D D' := by
  -- the point `p` over the base point of `J'`, and its inverse `u`
  set p := f.symm D'.e with hp
  have hfp : f p = D'.e := f.apply_symm_apply _
  have h1 : ν * D.norm p = 1 := by rw [← h, hfp, D'.norm_e]
  have hN : D.norm p ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have hu : D.norm ((D.norm p)⁻¹ • D.sharp p) = ν := by
    rw [D.norm_smul, D.norm_sharp]
    field_simp
    linear_combination -h1
  have hu0 : D.norm ((D.norm p)⁻¹ • D.sharp p) ≠ 0 := by rw [hu]; exact hν
  refine ⟨(D.norm p)⁻¹ • D.sharp p, hu0, f, fun x y => ?_⟩
  rw [← D.isotope_prod hT _ hu0]
  refine prod_of_norm f (fun z => ?_) ?_ hT' x y
  · rw [isotope_norm, hu, h]
  · rw [isotope_e, hu, D.sharp_smul, D.sharp_sharp, ← hfp]
    congr 1
    rw [smul_smul, smul_smul]
    have h2 : ν⁻¹ * ((D.norm p)⁻¹ ^ 2 * D.norm p) = 1 := by
      field_simp
      linear_combination -h1
    rw [mul_assoc, h2, one_smul]

/-- Corollary 13.2, second sentence, unbased part, for cubic norm structures of dimension at least
three with nondegenerate bilinear trace, over any field with `6 ≠ 0`: two algebras are isotopic if
and only if their norms are similar. -/
theorem isotopic_iff (hT : D.T.Nondegenerate) (hT' : D'.T.Nondegenerate)
    (hJ : 3 ≤ Module.finrank k J) :
    Isotopic D D' ↔ ∃ (f : J ≃ₗ[k] J') (ν : k), ν ≠ 0 ∧ ∀ x, D'.norm (f x) = ν * D.norm x := by
  constructor
  · rintro ⟨u, hu, g, hg⟩
    refine ⟨g, D.norm u, hu, fun x => ?_⟩
    rw [← D.isotope_norm hT u hu]
    exact norm_of_prod g (fun x y => by rw [isotope_prod, hg]) (isotope_nondegenerate hT u hu) hJ x
  · rintro ⟨f, ν, hν, h⟩
    exact isotopic_of_norm hT hT' f hν h

/-- Corollary 13.2, second sentence, based part, in the same generality: a linear bijection is an
isomorphism of algebras if and only if it preserves the norm and the base point. -/
theorem prod_iff_norm (hT : D.T.Nondegenerate) (hT' : D'.T.Nondegenerate)
    (hJ : 3 ≤ Module.finrank k J) (f : J ≃ₗ[k] J') :
    (∀ x y, f (D.prod x y) = D'.prod (f x) (f y)) ↔
      (∀ x, D'.norm (f x) = D.norm x) ∧ f D.e = D'.e :=
  ⟨fun h => ⟨norm_of_prod f h hT hJ, map_e_of_prod f h⟩, fun h => prod_of_norm f h.1 h.2 hT'⟩

end Unbased

end CubicNorm

/-! ### The statements for the algebras `J = ke ⊕ V` -/

section Unitization

open Module (finrank)

/-- The product `x ∘_u y = x∘(u∘y) + y∘(u∘x) - u∘(x∘y)` of the isotope of a Jordan algebra. -/
def isotopeMul {J : Type*} [NonUnitalNonAssocRing J] (u x y : J) : J :=
  x * (u * y) + y * (u * x) - u * (x * y)

/-- `u` is invertible in the sense of Jordan algebras: `u∘v = 1` and `u²∘v = u` for some `v`. -/
def IsJordanInvertible {J : Type*} [NonAssocRing J] (u : J) : Prop :=
  ∃ v, u * v = 1 ∧ (u * u) * v = u

/-- `J'` is isotopic to `J`: it is isomorphic to the algebra `(J, ∘_u)` for an invertible `u`. -/
def IsIsotopic (k J J' : Type*) [Field k] [NonAssocRing J] [Module k J] [NonUnitalNonAssocRing J']
    [Module k J'] : Prop :=
  ∃ u : J, IsJordanInvertible u ∧ ∃ g : J ≃ₗ[k] J', ∀ x y, g (isotopeMul u x y) = g x * g y

universe u v w

variable {k : Type u} [Field k] [CharZero k] {V : Type v} [AddCommGroup V] [Module k V]
  {V' : Type w} [AddCommGroup V'] [Module k V'] {E : EiconalAlgebra k V} {E' : EiconalAlgebra k V'}

lemma cubicNorm_nondegenerate (hB : E.B.Nondegenerate) : E.cubicNorm.T.Nondegenerate := by
  have h : E.cubicNorm.T = E.traceForm := LinearMap.ext fun x => LinearMap.ext fun y =>
    E.cubicData_T x y
  rw [h]; exact E.traceForm_nondegenerate hB

/-- An element `u` of `J = ke ⊕ V` is invertible if and only if `N(u) ≠ 0`. -/
theorem isInvertible_iff (hB : E.B.Nondegenerate) (u : E.J) :
    IsJordanInvertible u ↔ E.norm u ≠ 0 := by
  have hT := cubicNorm_nondegenerate hB
  have hN : ∀ x, E.cubicNorm.norm x = E.norm x := E.cubicData_norm
  have h2 := two_ne (k := k)
  constructor
  · rintro ⟨v, h1, h3⟩ h0
    -- `U_u (v²) = 1`
    have c1 : ∀ d, u * (v * v * d) = v * v * (u * d) := fun d => by
      have h := JordanTrace.four k v v u d
      rw [mul_comm v u, h1] at h
      simp only [one_mul] at h
      linear_combination (norm := abel) h
    have c2 : ∀ d, v * (u * u * d) = u * u * (v * d) := fun d => by
      have h := JordanTrace.four k u u v d
      rw [mul_comm v u, h1] at h
      simp only [one_mul] at h
      linear_combination (norm := abel) h
    have c3 : u * u * (v * v) = 1 := by rw [← c2, h3, mul_comm, h1]
    have c4 : E.cubicNorm.U u (v * v) = 1 := by
      have h5 : E.cubicNorm.U u (v * v) = E.cubicNorm.isoProd (v * v) u u := by
        rw [CubicNorm.isoProd_eq, CubicNorm.U_apply, CubicNorm.cross_self, map_smul,
          E.cubicNorm.T_symm u, E.cubicNorm.cross_comm]
        match_scalars <;> field_simp
        norm_num
      rw [h5, CubicNorm.isoProd]
      simp only [cubicNorm_prod]
      rw [mul_comm (v * v) u, mul_comm u (v * v), c1, mul_comm (v * v) (u * u), c3]
      abel
    have h6 := CubicNorm.norm_U hT u (v * v)
    rw [c4, hN u, h0, zero_pow two_ne_zero, zero_mul] at h6
    exact one_ne_zero (E.cubicNorm.norm_e.symm.trans h6)
  · intro h0
    have h1 : u * E.cubicNorm.sharp u = E.norm u • (1 : E.J) := by
      rw [← cubicNorm_prod, CubicNorm.prod_sharp, hN]; rfl
    refine ⟨(E.norm u)⁻¹ • E.cubicNorm.sharp u, ?_, ?_⟩
    · rw [mul_smul_comm, h1, smul_smul, inv_mul_cancel₀ h0, one_smul]
    · have h3 : u * u * E.cubicNorm.sharp u = E.norm u • u := by
        have s1 := E.cubicNorm.prod_self u
        have s2 := E.cubicNorm.prod_self (E.cubicNorm.sharp u)
        have s3 := E.cubicNorm.tr_sharp u
        have s4 := E.cubicNorm.tr_sharp (E.cubicNorm.sharp u)
        rw [E.cubicNorm.sharp_sharp, map_smul, smul_eq_mul] at s4
        rw [E.cubicNorm.sharp_sharp, ← s4, s3, hN] at s2
        rw [cubicNorm_prod] at s1 s2
        have he : E.cubicNorm.e = 1 := rfl
        rw [s1, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, s2, h1, he, one_mul]
        module
      rw [mul_smul_comm, h3, smul_smul, inv_mul_cancel₀ h0, one_smul]

variable [FiniteDimensional k V]

/-- Corollary 13.2, second sentence, for nondegenerate eiconal algebras with `dim V ≥ 2` over a
field of characteristic zero; with `dim V = 26` it is the statement for Albert algebras
(`recovery_albert`). `N` is the norm (5) of `J = ke ⊕ V`.

* Based data: `J ≅ J'` if and only if there is a linear bijection that preserves the norm and maps
  `1` to `1`.
* Unbased data: `J'` is isotopic to `J` if and only if there is a linear bijection `f` with
  `N'(f x) = ν N(x)` for some `ν ≠ 0`. -/
theorem recovery (hB : E.B.Nondegenerate) (hB' : E'.B.Nondegenerate) (hn : 2 ≤ finrank k V) :
    (Nonempty (JordanEquiv k E.J E'.J) ↔
      ∃ f : E.J ≃ₗ[k] E'.J, (∀ x, E'.norm (f x) = E.norm x) ∧ f 1 = 1) ∧
    (IsIsotopic k E.J E'.J ↔
      ∃ (f : E.J ≃ₗ[k] E'.J) (ν : k), ν ≠ 0 ∧ ∀ x, E'.norm (f x) = ν * E.norm x) := by
  have hT := cubicNorm_nondegenerate hB
  have hT' := cubicNorm_nondegenerate hB'
  have hJ : 3 ≤ finrank k E.J := by rw [J.finrank_eq]; omega
  have hN : ∀ x, E.cubicNorm.norm x = E.norm x := E.cubicData_norm
  have hN' : ∀ x, E'.cubicNorm.norm x = E'.norm x := E'.cubicData_norm
  constructor
  · constructor
    · rintro ⟨g⟩
      have h := (CubicNorm.prod_iff_norm hT hT' hJ g.toLinearEquiv).1 fun x y => by
        rw [cubicNorm_prod, cubicNorm_prod, g.map_mul]
      exact ⟨g.toLinearEquiv, fun x => by rw [← hN, ← hN', h.1], h.2⟩
    · rintro ⟨f, h1, h2⟩
      refine ⟨⟨f, fun x y => ?_⟩⟩
      have h := (CubicNorm.prod_iff_norm hT hT' hJ f).2 ⟨fun x => by rw [hN, hN', h1], h2⟩ x y
      rw [cubicNorm_prod, cubicNorm_prod] at h
      exact h
  · have h1 : IsIsotopic k E.J E'.J ↔ CubicNorm.Isotopic E.cubicNorm E'.cubicNorm := by
      refine exists_congr fun u => and_congr ((isInvertible_iff hB u).trans (by rw [hN]))
        (exists_congr fun g => forall₂_congr fun x y => ?_)
      rw [CubicNorm.isoProd, isotopeMul]
      simp only [cubicNorm_prod]
    rw [h1, CubicNorm.isotopic_iff hT hT' hJ]
    simp only [hN, hN']

/-- Corollary 13.2, second sentence: let `J` and `J'` be Albert algebras of dimension 27 over a
field of characteristic zero. They are isomorphic if and only if a linear bijection preserves the
norm and the unit, and isotopic if and only if a linear bijection preserves the norm up to a factor.
So the cubic form together with the base point determines the algebra up to isomorphism, and the
cubic form up to a factor determines it exactly up to isotopy. This is `recovery` for
`dim V = 26`; that `J` and `J'` are Albert algebras is not used. -/
theorem recovery_albert [FiniteDimensional k V'] (hB : E.B.Nondegenerate)
    (hB' : E'.B.Nondegenerate) (hn : finrank k V = 26) (_ : finrank k V' = 26)
    (_ : IsAlbert k E.J) (_ : IsAlbert k E'.J) :
    (Nonempty (JordanEquiv k E.J E'.J) ↔
      ∃ f : E.J ≃ₗ[k] E'.J, (∀ x, E'.norm (f x) = E.norm x) ∧ f 1 = 1) ∧
    (IsIsotopic k E.J E'.J ↔
      ∃ (f : E.J ≃ₗ[k] E'.J) (ν : k), ν ≠ 0 ∧ ∀ x, E'.norm (f x) = ν * E.norm x) :=
  recovery hB hB' (by omega)

/-- Over an algebraically closed field all Albert algebras of dimension 27 are isomorphic, so there
an isotopy class of Albert algebras is one isomorphism class. Over smaller fields, such as `ℝ`,
isotopic Albert algebras need not be isomorphic; this is not proved here. -/
theorem albert_unique_of_isAlgClosed [IsAlgClosed k] [FiniteDimensional k V']
    (hB : E.B.Nondegenerate) (hB' : E'.B.Nondegenerate) (hn : finrank k V = 26)
    (hn' : finrank k V' = 26) (h : IsAlbert k E.J) (h' : IsAlbert k E'.J) :
    Nonempty (JordanEquiv k E.J E'.J) := by
  obtain ⟨e⟩ := herm3_of_rho_zero hB ((isAlbert_iff_rho hB hn).1 h) hn
  obtain ⟨e'⟩ := herm3_of_rho_zero hB' ((isAlbert_iff_rho hB' hn').1 h') hn'
  exact ⟨e.trans e'.symm⟩

end Unitization

end EiconalAlgebra
