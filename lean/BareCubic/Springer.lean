/-
Section 13 of "Eiconal Algebras in Dimension Twenty-Six", Theorem 13.1 (iii): Springer's
construction (1) from a cubic form with an adjoint identity on the dual space.

Let `F` be a symmetric trilinear form on `W`, `N(x) = F(x,x,x)`, and let `x^# = F(x,x,·)`, a vector
of the dual space `W*`. Suppose that there is a trilinear form `G` on `W*`, symmetric in the first
two arguments, with

`G(x^#, x^#, η) = N(x) η(x)` for all `x` in `W` and `η` in `W*`.

Then every `e` with `N(e) = 1` is the base point of a cubic norm structure on `W` with the norm `N`
and a nondegenerate bilinear trace. The bilinear trace `T(x, y) = 9 F(e,e,x) F(e,e,y) - 6 F(e,x,y)`
is a map `T : W → W*`, and the inverse map is `T'(ξ) = ξ(e) e - ⅔ G(e^#, ξ, ·)`. The adjoint is
`x ↦ 3 T'(x^#)`.
-/
import EiconalAlgebra.CubicNorm
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace BareCubic

open Module EiconalAlgebra

variable {k W : Type*} [Field k] [CharZero k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- The adjoint identity: `G(x^#, x^#, η) = N(x) η(x)` with `x^# = F(x,x,·)` and
`N(x) = F(x,x,x)`. -/
def AdjointIdentity (F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k)
    (G : Dual k W →ₗ[k] Dual k W →ₗ[k] Dual k W →ₗ[k] k) : Prop :=
  ∀ x η, G (F x x) (F x x) η = F x x x * η x

section Springer

variable {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k}
  {G : Dual k W →ₗ[k] Dual k W →ₗ[k] Dual k W →ₗ[k] k}

omit [FiniteDimensional k W] in
/-- The parts of degree 1 and 2 in `y` of the adjoint identity at `e + y`. -/
lemma adjoint_polar (h12 : ∀ x y z, F x y z = F y x z) (h23 : ∀ x y z, F x y z = F x z y)
    (g12 : ∀ x y z, G x y z = G y x z) (hG : AdjointIdentity F G) {e : W} (he : F e e e = 1)
    (y : W) (η : Dual k W) :
    4 * G (F e e) (F e y) η = 3 * F e e y * η e + η y ∧
    2 * G (F e e) (F y y) η + 4 * G (F e y) (F e y) η = 3 * F e e y * η y + 3 * F e y y * η e := by
  have hF : ∀ t : k, F (e + t • y) (e + t • y) = F e e + (2 * t) • F e y + t ^ 2 • F y y := by
    intro t
    have h1 : F y e = F e y := LinearMap.ext fun z => h12 y e z
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1]
    module
  have h1 : F y e e = F e e y := by rw [h12, h23]
  have h2 : F e y e = F e e y := h23 _ _ _
  have h3 : F y y e = F e y y := by rw [h23, h12]
  have g1 : G (F e y) (F e e) η = G (F e e) (F e y) η := g12 _ _ _
  have g2 : G (F y y) (F e e) η = G (F e e) (F y y) η := g12 _ _ _
  have g3 : G (F y y) (F e y) η = G (F e y) (F y y) η := g12 _ _ _
  have key : ∀ t : k, t * (4 * G (F e e) (F e y) η - (3 * F e e y * η e + η y)) +
      t ^ 2 * (2 * G (F e e) (F y y) η + 4 * G (F e y) (F e y) η -
        (3 * F e e y * η y + 3 * F e y y * η e)) +
      t ^ 3 * (4 * G (F e y) (F y y) η - (3 * F e y y * η y + F y y y * η e)) +
      t ^ 4 * (G (F y y) (F y y) η - F y y y * η y) = 0 := by
    intro t
    have h4 := hG (e + t • y) η
    have h5 := hG e η
    rw [hF] at h4
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, g1, g2,
      g3, h2, h3, he] at h4 h5
    linear_combination h4 - h5
  have k1 := key 1
  have k2 := key (-1)
  have k3 := key 2
  have k4 := key (-2)
  constructor
  · have h6 : (12 : k) ≠ 0 := by norm_num
    refine mul_left_cancel₀ h6 ?_
    linear_combination 8 * (k1 - k2) - (k3 - k4)
  · have h6 : (24 : k) ≠ 0 := by norm_num
    refine mul_left_cancel₀ h6 ?_
    linear_combination 16 * (k1 + k2) - (k3 + k4)

/-- The vector `g(ξ, η)` of `W` with `ζ(g(ξ, η)) = G(ξ, η, ζ)`. -/
noncomputable def vec (G : Dual k W →ₗ[k] Dual k W →ₗ[k] Dual k W →ₗ[k] k) :
    Dual k W →ₗ[k] Dual k W →ₗ[k] W :=
  G.compr₂ (evalEquiv k W).symm.toLinearMap

omit [CharZero k] in
lemma apply_vec (ξ η ζ : Dual k W) : ζ (vec G ξ η) = G ξ η ζ := by
  have h := apply_evalEquiv_symm_apply k W ζ (G ξ η)
  exact h

omit [CharZero k] [FiniteDimensional k W] in
/-- Two vectors on which all linear forms agree are equal. -/
lemma eq_of_dual {x y : W} (h : ∀ η : Dual k W, η x = η y) : x = y :=
  sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff k _).1 fun η => by rw [map_sub, h, sub_self])

/-- The map `T'(ξ) = ξ(e) e - ⅔ g(e^#, ξ)`. -/
noncomputable def invTrace (F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k)
    (G : Dual k W →ₗ[k] Dual k W →ₗ[k] Dual k W →ₗ[k] k) (e : W) : Dual k W →ₗ[k] W :=
  (Dual.eval k W e).smulRight e - (2 / 3 : k) • vec G (F e e)

omit [CharZero k] in
lemma apply_invTrace (e : W) (ξ η : Dual k W) :
    η (invTrace F G e ξ) = ξ e * η e - 2 / 3 * G (F e e) ξ η := by
  simp only [invTrace, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    Dual.eval_apply, map_sub, map_smul, smul_eq_mul, apply_vec]

variable (h12 : ∀ x y z, F x y z = F y x z) (h23 : ∀ x y z, F x y z = F x z y)
  (g12 : ∀ x y z, G x y z = G y x z) (hG : AdjointIdentity F G)
  {e : W} (he : F e e e = 1)

/-- The cubic data of Springer's construction. -/
noncomputable def springerData (e : W) : CubicData k W where
  n := F
  cross := (6 : k) • F.compr₂ (invTrace F G e)
  e := e
  n_swap := h12
  n_swap' := h23
  cross_comm x y := by
    have h : F x y = F y x := LinearMap.ext fun z => h12 x y z
    simp only [LinearMap.smul_apply, LinearMap.compr₂_apply, h]

omit [CharZero k] in
lemma springerData_cross (e x y : W) :
    (springerData (G := G) h12 h23 e).cross x y = (6 : k) • invTrace F G e (F x y) := rfl

lemma springerData_sharp (e x : W) :
    (springerData (G := G) h12 h23 e).sharp x = (3 : k) • invTrace F G e (F x x) := by
  rw [CubicData.sharp, springerData_cross, smul_smul]
  norm_num

omit [CharZero k] in
lemma springerData_T (e x : W) : (springerData (G := G) h12 h23 e).T x =
    (9 * F e e x) • F e e - (6 : k) • F e x := by
  refine LinearMap.ext fun y => ?_
  rw [CubicData.T_apply, CubicData.tr_apply, CubicData.tr_apply, CubicData.S]
  change 3 * F e e x * (3 * F e e y) - 6 * F x y e = _
  rw [h23 x y e, h12 x e y]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

include g12 hG he in
/-- `T' T = 1`. -/
lemma invTrace_T (x : W) : invTrace F G e ((springerData (G := G) h12 h23 e).T x) = x := by
  refine eq_of_dual (k := k) fun η => ?_
  have h1 := (adjoint_polar h12 h23 g12 hG he x η).1
  have h2 := hG e η
  have h3 : F e x e = F e e x := h23 _ _ _
  rw [apply_invTrace, springerData_T]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h2, h3, he]
  linear_combination h1

include g12 hG he in
/-- `T T' = 1`. -/
lemma T_invTrace (ξ : Dual k W) : (springerData (G := G) h12 h23 e).T (invTrace F G e ξ) = ξ := by
  have h1 := invTrace_T h12 h23 g12 hG he
  let T : W →ₗ[k] Dual k W := (springerData (G := G) h12 h23 e).T
  have h2 : Function.Injective T := Function.LeftInverse.injective h1
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).1 h2 ξ
  have h3 : (springerData (G := G) h12 h23 e).T x = ξ := hx
  rw [← h3, h1]

include g12 hG he in
/-- `g(Tx, Tx) = 27 T'(x^#)`. -/
lemma vec_T (x : W) (η : Dual k W) : G ((springerData (G := G) h12 h23 e).T x)
    ((springerData (G := G) h12 h23 e).T x) η = 27 * η (invTrace F G e (F x x)) := by
  obtain ⟨h1, h2⟩ := adjoint_polar h12 h23 g12 hG he x η
  have h3 := hG e η
  have h4 : F x x e = F e x x := by rw [h23, h12]
  have g1 : G (F e x) (F e e) η = G (F e e) (F e x) η := g12 _ _ _
  rw [apply_invTrace, springerData_T, h4]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h3, he, g1]
  linear_combination 9 * h2 - 27 * F e e x * h1

/-- Springer's construction: a cubic form `N(x) = F(x,x,x)` with the adjoint identity for a form `G`
on the dual space and a point `e` with `N(e) = 1` give a cubic norm structure with the norm `N` and
the base point `e`. -/
noncomputable def springer : CubicNorm k W where
  toCubicData := springerData (G := G) h12 h23 e
  norm_e := he
  e_cross x := by
    refine eq_of_dual (k := k) fun η => ?_
    have h1 := (adjoint_polar h12 h23 g12 hG he x η).1
    have h2 : F e x e = F e e x := h23 _ _ _
    change η ((springerData (G := G) h12 h23 e).cross e x) =
      η ((springerData (G := G) h12 h23 e).tr x • e - x)
    rw [springerData_cross, map_smul, apply_invTrace, CubicData.tr_apply]
    change _ = η ((3 * F e e x) • e - x)
    rw [map_sub, map_smul, smul_eq_mul, smul_eq_mul, h2]
    linear_combination -h1
  dnorm_eq x y := by
    rw [springerData_sharp, map_smul, LinearMap.smul_apply, T_invTrace h12 h23 g12 hG he]
    rfl
  sharp_sharp x := by
    refine eq_of_dual (k := k) fun η => ?_
    have h1 := vec_T h12 h23 g12 hG he ((springerData (G := G) h12 h23 e).sharp x) η
    have h2 : (springerData (G := G) h12 h23 e).T ((springerData (G := G) h12 h23 e).sharp x) =
        (3 : k) • F x x := by
      rw [springerData_sharp, map_smul, T_invTrace h12 h23 g12 hG he]
    rw [h2] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hG x η] at h1
    rw [springerData_sharp h12 h23 e ((springerData (G := G) h12 h23 e).sharp x), map_smul,
      map_smul, smul_eq_mul, smul_eq_mul]
    change _ = F x x x * η x
    linear_combination -(1 / 9 : k) * h1

lemma springer_norm (x : W) : (springer h12 h23 g12 hG he).norm x = F x x x := rfl

lemma springer_e : (springer h12 h23 g12 hG he).e = e := rfl

/-- The bilinear trace of Springer's construction is nondegenerate. -/
theorem springer_nondegenerate : (springer h12 h23 g12 hG he).T.Nondegenerate := by
  have h1 : ∀ x, (∀ y, (springer h12 h23 g12 hG he).T x y = 0) → x = 0 := fun x hx => by
    have h2 : (springerData (G := G) h12 h23 e).T x = 0 := LinearMap.ext hx
    rw [← invTrace_T h12 h23 g12 hG he x, h2, map_zero]
  exact ⟨h1, fun y hy => h1 y fun x => by rw [CubicNorm.T_symm]; exact hy x⟩

end Springer

end BareCubic
