/-
"Eiconal Algebras in Dimension Twenty-Six", Lemma 10.12 (Doubling): a unital composition algebra of
dimension 8 over an algebraically closed field of characteristic zero is the algebra of octonions of
the file `Octonions.lean`. This is the last step in the construction of octonions from the condition
`ρ = 0`; the first steps are in `Coordinates.lean`.

This is Hurwitz's theorem in the one case that is needed. Three orthogonal unit vectors `i, j, l`
with `1, i, j, ij` orthogonal to `l` generate the algebra, and the Cayley-Dickson rules
`a(bl) = (ba)l`, `(al)b = (a b̄)l`, `(al)(bl) = -b̄a` for quaternions `a, b` follow from the
composition law by polarization.
-/
import EiconalAlgebra.Octonions
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace EiconalAlgebra

open Module (finrank)
open Quaternion

/-- A unital composition algebra: a bilinear product `m` with identity `o` and a symmetric bilinear
form `n` with `n(o,o) = 1` and `n(xy, xy) = n(x,x) n(y,y)`. -/
structure CompAlg (k C : Type*) [Field k] [AddCommGroup C] [Module k C] where
  /-- the bilinear form of the norm, with `n x x` the norm of `x` -/
  n : LinearMap.BilinForm k C
  /-- the product -/
  m : C →ₗ[k] C →ₗ[k] C
  /-- the identity -/
  o : C
  symm : ∀ x y, n x y = n y x
  one_mul : ∀ x, m o x = x
  mul_one : ∀ x, m x o = x
  norm_one : n o o = 1
  comp : ∀ x y, n (m x y) (m x y) = n x x * n y y

namespace CompAlg

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [CharZero k] (A : CompAlg k C)

/-! ### Consequences of the composition law -/

lemma comp_right (x y z : C) : A.n (A.m x y) (A.m x z) = A.n x x * A.n y z := by
  have h := A.comp x (y + z)
  simp only [map_add, LinearMap.add_apply, A.comp, A.symm (A.m x z), A.symm z y] at h
  linear_combination (1 / 2 : k) * h

lemma comp_left (x y z : C) : A.n (A.m x z) (A.m y z) = A.n x y * A.n z z := by
  have h := A.comp (x + y) z
  simp only [map_add, LinearMap.add_apply, A.comp, A.symm (A.m y z), A.symm y x] at h
  linear_combination (1 / 2 : k) * h

/-- The polarized composition law `n(xy, zw) + n(zy, xw) = 2 n(x,z) n(y,w)`. -/
lemma comp_four (x y z w : C) : A.n (A.m x y) (A.m z w) + A.n (A.m z y) (A.m x w) =
    2 * A.n x z * A.n y w := by
  have h := A.comp_right (x + z) y w
  simp only [map_add, LinearMap.add_apply, A.comp_right, A.symm z x] at h
  linear_combination h

/-- Left multiplication by an element orthogonal to the identity is skew. -/
lemma skew_left {x : C} (hx : A.n A.o x = 0) (y w : C) :
    A.n (A.m x y) w = -A.n y (A.m x w) := by
  have h := A.comp_four x y A.o w
  rw [A.one_mul, A.one_mul, A.symm x, hx] at h
  linear_combination h

/-- Right multiplication by an element orthogonal to the identity is skew. -/
lemma skew_right {x : C} (hx : A.n A.o x = 0) (y w : C) :
    A.n (A.m y x) w = -A.n y (A.m w x) := by
  have h := A.comp_four y x w A.o
  rw [A.mul_one, A.mul_one, A.symm x, hx, A.symm (A.m w x)] at h
  linear_combination h

variable (hn : A.n.Nondegenerate)

include hn

/-- `x(zy) + z(xy) = -2 n(x,z) y` for `x, z` orthogonal to the identity. -/
lemma left_two {x z : C} (hx : A.n A.o x = 0) (hz : A.n A.o z = 0) (y : C) :
    A.m x (A.m z y) + A.m z (A.m x y) = -((2 * A.n x z) • y) := by
  rw [← sub_eq_zero]
  refine hn.1 _ fun w => ?_
  have h := A.comp_four x y z w
  simp only [A.skew_left hx, A.skew_left hz] at h
  simp only [map_sub, map_add, map_neg, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, A.skew_left hx, A.skew_left hz]
  linear_combination -h

/-- `(yx)z + (yz)x = -2 n(x,z) y` for `x, z` orthogonal to the identity. -/
lemma right_two {x z : C} (hx : A.n A.o x = 0) (hz : A.n A.o z = 0) (y : C) :
    A.m (A.m y x) z + A.m (A.m y z) x = -((2 * A.n x z) • y) := by
  rw [← sub_eq_zero]
  refine hn.1 _ fun w => ?_
  have h := A.comp_four y x w z
  rw [A.symm (A.m w x)] at h
  simp only [A.skew_right hx, A.skew_right hz] at h
  simp only [map_sub, map_add, map_neg, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, A.skew_right hx, A.skew_right hz]
  linear_combination -h

/-- `x(xy) = -y` for a unit vector `x` orthogonal to the identity. -/
lemma left_sq {x : C} (hx : A.n A.o x = 0) (h1 : A.n x x = 1) (y : C) :
    A.m x (A.m x y) = -y := by
  have h := A.left_two hn hx hx y
  rw [h1] at h
  linear_combination (norm := module) (1 / 2 : k) • h

/-- `(yx)x = -y` for a unit vector `x` orthogonal to the identity. -/
lemma right_sq {x : C} (hx : A.n A.o x = 0) (h1 : A.n x x = 1) (y : C) :
    A.m (A.m y x) x = -y := by
  have h := A.right_two hn hx hx y
  rw [h1] at h
  linear_combination (norm := module) (1 / 2 : k) • h

lemma left_swap {x z : C} (hx : A.n A.o x = 0) (hz : A.n A.o z = 0) (h : A.n x z = 0) (y : C) :
    A.m x (A.m z y) = -A.m z (A.m x y) := by
  have h' := A.left_two hn hx hz y
  rw [h, mul_zero, zero_smul, neg_zero] at h'
  exact eq_neg_of_add_eq_zero_left h'

lemma right_swap {x z : C} (hx : A.n A.o x = 0) (hz : A.n A.o z = 0) (h : A.n x z = 0) (y : C) :
    A.m (A.m y x) z = -A.m (A.m y z) x := by
  have h' := A.right_two hn hx hz y
  rw [h, mul_zero, zero_smul, neg_zero] at h'
  exact eq_neg_of_add_eq_zero_left h'

lemma anti {x z : C} (hx : A.n A.o x = 0) (hz : A.n A.o z = 0) (h : A.n x z = 0) :
    A.m x z = -A.m z x := by
  simpa only [A.mul_one] using A.left_swap hn hx hz h A.o

omit hn

/-! ### The multiplication table -/

/-- Three orthogonal unit vectors `i, j, l`, orthogonal to the identity, with `ij` orthogonal to
`l`. -/
structure IsTriple (i j l : C) : Prop where
  oi : A.n A.o i = 0
  oj : A.n A.o j = 0
  ol : A.n A.o l = 0
  ii : A.n i i = 1
  jj : A.n j j = 1
  ll : A.n l l = 1
  ij : A.n i j = 0
  il : A.n i l = 0
  jl : A.n j l = 0
  kl : A.n (A.m i j) l = 0

section Table

variable {A} {i j l : C} (t : A.IsTriple i j l)

include t

lemma IsTriple.ok : A.n A.o (A.m i j) = 0 := by
  rw [A.symm, A.skew_left t.oi, A.mul_one, A.symm, t.ij, neg_zero]

omit [CharZero k] in
lemma IsTriple.kk : A.n (A.m i j) (A.m i j) = 1 := by rw [A.comp, t.ii, t.jj, _root_.mul_one]

lemma IsTriple.ik : A.n i (A.m i j) = 0 := by
  have h := A.comp_right i A.o j
  rwa [A.mul_one, t.oj, mul_zero] at h

lemma IsTriple.jk : A.n j (A.m i j) = 0 := by
  have h := A.comp_left A.o i j
  rwa [A.one_mul, t.oi, zero_mul] at h

include hn

/-- The products of `i`, `j`, `k = ij`. -/
lemma IsTriple.table_one : A.m i i = -A.o ∧ A.m j j = -A.o ∧ A.m (A.m i j) (A.m i j) = -A.o ∧
    A.m j i = -A.m i j ∧ A.m i (A.m i j) = -j ∧ A.m (A.m i j) i = j ∧ A.m j (A.m i j) = i ∧
    A.m (A.m i j) j = -i := by
  have ii := A.left_sq hn t.oi t.ii A.o
  have jj := A.left_sq hn t.oj t.jj A.o
  have kk := A.left_sq hn t.ok t.kk A.o
  rw [A.mul_one] at ii jj kk
  have ji : A.m j i = -A.m i j := by rw [A.anti hn t.oi t.oj t.ij, neg_neg]
  have ik := A.left_sq hn t.oi t.ii j
  have kj := A.right_sq hn t.oj t.jj i
  refine ⟨ii, jj, kk, ji, ik, ?_, ?_, kj⟩
  · rw [A.anti hn t.ok t.oi (by rw [A.symm, t.ik]), ik, neg_neg]
  · rw [A.anti hn t.oj t.ok t.jk, kj, neg_neg]

/-- The products `a(bl)` and `(al)b` for `a, b` among `i`, `j`, `k = ij`, and `la`. -/
lemma IsTriple.table_two :
    (A.m i (A.m i l) = -l ∧ A.m j (A.m j l) = -l ∧ A.m (A.m i j) (A.m (A.m i j) l) = -l) ∧
    (A.m i (A.m j l) = -A.m (A.m i j) l ∧ A.m j (A.m i l) = A.m (A.m i j) l ∧
      A.m i (A.m (A.m i j) l) = A.m j l ∧ A.m (A.m i j) (A.m i l) = -A.m j l ∧
      A.m j (A.m (A.m i j) l) = -A.m i l ∧ A.m (A.m i j) (A.m j l) = A.m i l) ∧
    (A.m l i = -A.m i l ∧ A.m l j = -A.m j l ∧ A.m l (A.m i j) = -A.m (A.m i j) l) ∧
    (A.m (A.m i l) i = l ∧ A.m (A.m j l) j = l ∧ A.m (A.m (A.m i j) l) (A.m i j) = l) ∧
    (A.m (A.m i l) j = -A.m (A.m i j) l ∧ A.m (A.m j l) i = A.m (A.m i j) l ∧
      A.m (A.m i l) (A.m i j) = A.m j l ∧ A.m (A.m (A.m i j) l) i = -A.m j l ∧
      A.m (A.m j l) (A.m i j) = -A.m i l ∧ A.m (A.m (A.m i j) l) j = A.m i l) := by
  obtain ⟨ii, jj, kk, ji, ik, ki, jk, kj⟩ := t.table_one hn
  have li := A.anti hn t.ol t.oi (by rw [A.symm, t.il])
  have lj := A.anti hn t.ol t.oj (by rw [A.symm, t.jl])
  have lk := A.anti hn t.ol t.ok (by rw [A.symm, t.kl])
  -- `a (b l) = l (a b)`
  have e1 : ∀ {a b}, A.n A.o a = 0 → A.n A.o b = 0 → A.n a l = 0 → A.n b l = 0 →
      A.m a (A.m b l) = A.m l (A.m a b) := fun {a b} ha hb hal hbl => by
    rw [A.anti hn hb t.ol hbl, map_neg, A.left_swap hn ha t.ol hal, neg_neg]
  -- `(a l) b = -(a b) l`
  have e2 : ∀ {a b}, A.n A.o b = 0 → A.n b l = 0 →
      A.m (A.m a l) b = -A.m (A.m a b) l := fun {a b} hb hbl => by
    rw [A.right_swap hn t.ol hb (by rw [A.symm, hbl])]
  refine ⟨⟨A.left_sq hn t.oi t.ii l, A.left_sq hn t.oj t.jj l, A.left_sq hn t.ok t.kk l⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨li, lj, lk⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [e1 t.oi t.oj t.il t.jl, lk]
  · rw [e1 t.oj t.oi t.jl t.il, ji, map_neg, lk, neg_neg]
  · rw [e1 t.oi t.ok t.il t.kl, ik, map_neg, lj, neg_neg]
  · rw [e1 t.ok t.oi t.kl t.il, ki, lj]
  · rw [e1 t.oj t.ok t.jl t.kl, jk, li]
  · rw [e1 t.ok t.oj t.kl t.jl, kj, map_neg, li, neg_neg]
  · rw [e2 t.oi t.il, ii, map_neg, LinearMap.neg_apply, A.one_mul, neg_neg]
  · rw [e2 t.oj t.jl, jj, map_neg, LinearMap.neg_apply, A.one_mul, neg_neg]
  · rw [e2 t.ok t.kl, kk, map_neg, LinearMap.neg_apply, A.one_mul, neg_neg]
  · rw [e2 t.oj t.jl]
  · rw [e2 t.oi t.il, ji, map_neg, LinearMap.neg_apply, neg_neg]
  · rw [e2 t.ok t.kl, ik, map_neg, LinearMap.neg_apply, neg_neg]
  · rw [e2 t.oi t.il, ki]
  · rw [e2 t.ok t.kl, jk]
  · rw [e2 t.oj t.jl, kj, map_neg, LinearMap.neg_apply, neg_neg]

/-- The products `(al)(bl)` for `a, b` among `1`, `i`, `j`, `k = ij`. -/
lemma IsTriple.table_three :
    (A.m l l = -A.o ∧ A.m l (A.m i l) = i ∧ A.m l (A.m j l) = j ∧
      A.m l (A.m (A.m i j) l) = A.m i j) ∧
    (A.m (A.m i l) l = -i ∧ A.m (A.m j l) l = -j ∧ A.m (A.m (A.m i j) l) l = -A.m i j) ∧
    (A.m (A.m i l) (A.m i l) = -A.o ∧ A.m (A.m j l) (A.m j l) = -A.o ∧
      A.m (A.m (A.m i j) l) (A.m (A.m i j) l) = -A.o) ∧
    (A.m (A.m i l) (A.m j l) = -A.m i j ∧ A.m (A.m j l) (A.m i l) = A.m i j ∧
      A.m (A.m i l) (A.m (A.m i j) l) = j ∧ A.m (A.m (A.m i j) l) (A.m i l) = -j ∧
      A.m (A.m j l) (A.m (A.m i j) l) = -i ∧ A.m (A.m (A.m i j) l) (A.m j l) = i) := by
  obtain ⟨⟨s1, s2, s3⟩, ⟨a1, a2, a3, a4, a5, a6⟩, -, -, -⟩ := t.table_two hn
  have ll := A.left_sq hn t.ol t.ll A.o
  rw [A.mul_one] at ll
  have rl : ∀ a, A.m (A.m a l) l = -a := A.right_sq hn t.ol t.ll
  -- `(a l)(b l) = -(a (b l)) l`
  have e : ∀ {a b}, A.n A.o b = 0 → A.n b l = 0 →
      A.m (A.m a l) (A.m b l) = -A.m (A.m a (A.m b l)) l := fun {a b} hb hbl => by
    refine A.right_swap hn t.ol ?_ ?_ a
    · rw [A.symm, A.skew_left hb, A.mul_one, A.symm, hbl, neg_zero]
    · have h := A.comp_left A.o b l
      rwa [A.one_mul, hb, zero_mul] at h
  have e0 : ∀ {b}, A.n A.o b = 0 → A.n b l = 0 → A.m l (A.m b l) = b := fun {b} hb hbl => by
    have h := e (a := A.o) hb hbl
    rwa [A.one_mul, A.one_mul, rl, neg_neg] at h
  refine ⟨⟨ll, e0 t.oi t.il, e0 t.oj t.jl, e0 t.ok t.kl⟩, ⟨rl _, rl _, rl _⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [e t.oi t.il, s1, map_neg, LinearMap.neg_apply, ll, neg_neg]
  · rw [e t.oj t.jl, s2, map_neg, LinearMap.neg_apply, ll, neg_neg]
  · rw [e t.ok t.kl, s3, map_neg, LinearMap.neg_apply, ll, neg_neg]
  · rw [e t.oj t.jl, a1, map_neg, LinearMap.neg_apply, rl, neg_neg]
  · rw [e t.oi t.il, a2, rl, neg_neg]
  · rw [e t.ok t.kl, a3, rl, neg_neg]
  · rw [e t.oi t.il, a4, map_neg, LinearMap.neg_apply, rl, neg_neg]
  · rw [e t.ok t.kl, a5, map_neg, LinearMap.neg_apply, rl, neg_neg]
  · rw [e t.oj t.jl, a6, rl, neg_neg]

end Table

/-! ### The isomorphism with the octonions -/

/-- The quaternion `a` in the algebra generated by `i` and `j`. -/
def quat (i j : C) : ℍ[k] →ₗ[k] C where
  toFun a := a.re • A.o + a.imI • i + a.imJ • j + a.imK • A.m i j
  map_add' a b := by
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
    module
  map_smul' r a := by
    simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul, RingHom.id_apply]
    module

omit [CharZero k] in
lemma quat_apply (i j : C) (a : ℍ[k]) :
    A.quat i j a = a.re • A.o + a.imI • i + a.imJ • j + a.imK • A.m i j := rfl

section Quat

variable {A} {i j l : C} (t : A.IsTriple i j l)

include hn t

/-- `h(a) h(b) = h(ab)`. -/
lemma IsTriple.quat_mul (a b : ℍ[k]) :
    A.m (A.quat i j a) (A.quat i j b) = A.quat i j (a * b) := by
  obtain ⟨ii, jj, kk, ji, ik, ki, jk, kj⟩ := t.table_one hn
  simp only [quat_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, A.one_mul,
    A.mul_one, ii, jj, kk, ji, ik, ki, jk, kj, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  module

/-- `h(a) (h(b) l) = h(ba) l`. -/
lemma IsTriple.quat_mul_two (a b : ℍ[k]) : A.m (A.quat i j a) (A.m (A.quat i j b) l) =
    A.m (A.quat i j (b * a)) l := by
  obtain ⟨⟨s1, s2, s3⟩, ⟨a1, a2, a3, a4, a5, a6⟩, -, -, -⟩ := t.table_two hn
  simp only [quat_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, A.one_mul,
    s1, s2, s3, a1, a2, a3, a4, a5, a6, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  module

/-- `(h(a) l) h(b) = h(a b̄) l`. -/
lemma IsTriple.quat_mul_three (a b : ℍ[k]) : A.m (A.m (A.quat i j a) l) (A.quat i j b) =
    A.m (A.quat i j (a * star b)) l := by
  obtain ⟨-, -, ⟨l1, l2, l3⟩, ⟨s1, s2, s3⟩, a1, a2, a3, a4, a5, a6⟩ := t.table_two hn
  simp only [quat_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, A.one_mul,
    A.mul_one, l1, l2, l3, s1, s2, s3, a1, a2, a3, a4, a5, a6, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  module

/-- `(h(a) l) (h(b) l) = -h(b̄ a)`. -/
lemma IsTriple.quat_mul_four (a b : ℍ[k]) :
    A.m (A.m (A.quat i j a) l) (A.m (A.quat i j b) l) = -A.quat i j (star b * a) := by
  obtain ⟨⟨l0, l1, l2, l3⟩, ⟨r1, r2, r3⟩, ⟨s1, s2, s3⟩, a1, a2, a3, a4, a5, a6⟩ :=
    t.table_three hn
  simp only [quat_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, A.one_mul,
    l0, l1, l2, l3, r1, r2, r3, s1, s2, s3, a1, a2, a3, a4, a5, a6, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  module

end Quat

/-- The map `(a, b) ↦ h(a) + h(b) l` from the octonions. -/
def ofOct (i j l : C) : Oct k →ₗ[k] C where
  toFun x := A.quat i j x.1 + A.m (A.quat i j x.2) l
  map_add' x y := by
    simp only [Oct.add_fst, Oct.add_snd, map_add, LinearMap.add_apply]; abel
  map_smul' r x := by
    simp only [Oct.smul_fst, Oct.smul_snd, map_smul, LinearMap.smul_apply, RingHom.id_apply,
      smul_add]

omit [CharZero k] in
lemma ofOct_apply (i j l : C) (x : Oct k) :
    A.ofOct i j l x = A.quat i j x.1 + A.m (A.quat i j x.2) l := rfl

omit [CharZero k] in
lemma ofOct_one (i j l : C) : A.ofOct i j l 1 = A.o := by
  simp [ofOct_apply, quat_apply, Oct.one_fst, Oct.one_snd]

section Oct

variable {A} {i j l : C} (t : A.IsTriple i j l)

include t

lemma IsTriple.form_ofOct_one (x : Oct k) : A.n (A.ofOct i j l x) A.o = x.1.re := by
  have h : ∀ {a}, A.n A.o a = 0 → A.n a l = 0 → A.n (A.m a l) A.o = 0 := fun {a} ha hal => by
    rw [A.skew_left ha, A.mul_one, A.symm, hal, neg_zero]
  simp only [ofOct_apply, quat_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    A.one_mul, A.norm_one, A.symm _ A.o, t.oi, t.oj, t.ok, t.ol]
  simp only [A.symm A.o, h t.oi t.il, h t.oj t.jl, h t.ok t.kl, smul_eq_mul]
  ring

include hn

theorem IsTriple.ofOct_mul (x y : Oct k) :
    A.ofOct i j l (x * y) = A.m (A.ofOct i j l x) (A.ofOct i j l y) := by
  simp only [ofOct_apply, map_add, LinearMap.add_apply, t.quat_mul hn, t.quat_mul_two hn,
    t.quat_mul_three hn, t.quat_mul_four hn, Oct.mul_fst, Oct.mul_snd, map_sub]
  abel

omit t in
/-- `z z̄ = n(z,z) 1` with `z̄ = 2 n(z,1) 1 - z`. -/
lemma mul_conj (z : C) : A.m z ((2 * A.n z A.o) • A.o - z) = A.n z z • A.o := by
  let y := z - A.n z A.o • A.o
  have hz : z = A.n z A.o • A.o + y := by simp [y]
  have hy : A.n A.o y = 0 := by
    simp only [y, map_sub, map_smul, A.norm_one, smul_eq_mul]; rw [A.symm A.o z]; ring
  have h1 := A.left_two hn hy hy A.o
  rw [A.mul_one] at h1
  have h2 : A.n z z = A.n z A.o * A.n z A.o + A.n y y := by
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      A.norm_one, hy, A.symm y A.o]
    ring
  rw [h2]
  generalize A.n z A.o = r at *
  rw [hz]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, A.one_mul,
    A.mul_one]
  linear_combination (norm := module) (-1 / 2 : k) • h1

/-- The map `ofOct` respects the forms. -/
theorem IsTriple.form_ofOct (x y : Oct k) :
    A.n (A.ofOct i j l x) (A.ofOct i j l y) = Oct.form k x y := by
  have key : ∀ x : Oct k, A.n (A.ofOct i j l x) (A.ofOct i j l x) = Oct.form k x x := by
    intro x
    have h1 : A.ofOct i j l (star x) = (2 * A.n (A.ofOct i j l x) A.o) • A.o -
        A.ofOct i j l x := by
      rw [t.form_ofOct_one]
      simp only [ofOct_apply, quat_apply, Oct.star_fst, Oct.star_snd, Quaternion.re_star,
        Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_neg,
        Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply]
      module
    have h2 := A.mul_conj hn (A.ofOct i j l x)
    rw [← h1, ← t.ofOct_mul hn, ← A.ofOct_one i j l] at h2
    have h3 : x * star x = Oct.form k x x • (1 : Oct k) := by
      have := Oct.mul_mul_star x 1
      rwa [Oct.one_mul'] at this
    rw [h3, map_smul, A.ofOct_one] at h2
    have h4 := congrArg (A.n A.o) h2
    simpa [A.norm_one] using h4.symm
  have h := key (x + y)
  simp only [map_add, LinearMap.add_apply, key, A.symm (A.ofOct i j l y), Oct.form_symm y x] at h
  linear_combination (1 / 2 : k) * h

end Oct

/-! ### The theorem -/

section Exists

variable [FiniteDimensional k C] [IsAlgClosed k]

include hn

omit hn in
/-- In a subspace on which the form is nondegenerate and of dimension at least one there is a unit
vector. -/
lemma exists_unit (S : Submodule k C) (hS : ∀ x ∈ S, (∀ y ∈ S, A.n x y = 0) → x = 0)
    (hd : 0 < finrank k S) : ∃ x ∈ S, A.n x x = 1 := by
  obtain ⟨⟨x, hx⟩, hx0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 hd
  have : ∃ z ∈ S, A.n z z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hx0 (Subtype.ext (hS x hx fun y hy => ?_))
    have h := hcon (x + y) (S.add_mem hx hy)
    simp only [map_add, LinearMap.add_apply, hcon x hx, hcon y hy, A.symm y x] at h
    linear_combination (1 / 2 : k) * h
  obtain ⟨z, hz, h⟩ := this
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (A.n z z)⁻¹ (n := 2) (by norm_num)
  refine ⟨r • z, S.smul_mem r hz, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, hr, inv_mul_cancel₀ h]

omit [CharZero k] [IsAlgClosed k] [FiniteDimensional k C] hn in
/-- The orthogonal complement in `S` of a unit vector of `S`. -/
lemma nondeg_inf (S : Submodule k C) (hS : ∀ x ∈ S, (∀ y ∈ S, A.n x y = 0) → x = 0) {z : C}
    (hz : z ∈ S) (h : A.n z z = 1) :
    ∀ x ∈ S ⊓ LinearMap.ker (A.n z), (∀ y ∈ S ⊓ LinearMap.ker (A.n z), A.n x y = 0) → x = 0 := by
  intro x hx hxy
  refine hS x hx.1 fun y hy => ?_
  have h1 := hxy (y - A.n z y • z) ⟨S.sub_mem hy (S.smul_mem _ hz), by
    simp [h]⟩
  have h2 : A.n x z = 0 := by rw [A.symm]; exact hx.2
  simpa [h2] using h1

omit [CharZero k] [IsAlgClosed k] hn in
lemma finrank_inf (S : Submodule k C) (z : C) :
    finrank k S ≤ finrank k (S ⊓ LinearMap.ker (A.n z) : Submodule k C) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.ker (A.n z))
  have h2 := LinearMap.finrank_range_add_finrank_ker (A.n z)
  have h3 := (LinearMap.range (A.n z)).finrank_le
  have h4 := (S ⊔ LinearMap.ker (A.n z)).finrank_le
  rw [Module.finrank_self] at h3
  omega

/-- Over an algebraically closed field of characteristic zero, a composition algebra of dimension at
least 5 with nondegenerate form contains a triple `i, j, l`. -/
theorem exists_isTriple (hd : 5 ≤ finrank k C) : ∃ i j l, A.IsTriple i j l := by
  have h0 : ∀ x ∈ (⊤ : Submodule k C), (∀ y ∈ (⊤ : Submodule k C), A.n x y = 0) → x = 0 :=
    fun x _ h => hn.1 x fun y => h y Submodule.mem_top
  have d0 : finrank k (⊤ : Submodule k C) = finrank k C := finrank_top k C
  have h1 := A.nondeg_inf _ h0 (z := A.o) Submodule.mem_top A.norm_one
  have d1 := A.finrank_inf ⊤ A.o
  obtain ⟨i, hi, ii⟩ := A.exists_unit _ h1 (by omega)
  have h2 := A.nondeg_inf _ h1 hi ii
  have d2 := A.finrank_inf (⊤ ⊓ LinearMap.ker (A.n A.o)) i
  obtain ⟨j, hj, jj⟩ := A.exists_unit _ h2 (by omega)
  have h3 := A.nondeg_inf _ h2 hj jj
  have d3 := A.finrank_inf (⊤ ⊓ LinearMap.ker (A.n A.o) ⊓ LinearMap.ker (A.n i)) j
  have oi : A.n A.o i = 0 := hi.2
  have oj : A.n A.o j = 0 := hj.1.2
  have ij : A.n i j = 0 := hj.2
  have kk : A.n (A.m i j) (A.m i j) = 1 := by rw [A.comp, ii, jj, _root_.mul_one]
  have ok : A.n A.o (A.m i j) = 0 := by
    rw [A.symm, A.skew_left oi, A.mul_one, A.symm, ij, neg_zero]
  have ik : A.n i (A.m i j) = 0 := by
    have h := A.comp_right i A.o j
    rwa [A.mul_one, oj, mul_zero] at h
  have jk : A.n j (A.m i j) = 0 := by
    have h := A.comp_left A.o i j
    rwa [A.one_mul, oi, zero_mul] at h
  have hk : A.m i j ∈ ⊤ ⊓ LinearMap.ker (A.n A.o) ⊓ LinearMap.ker (A.n i) ⊓
      LinearMap.ker (A.n j) := ⟨⟨⟨Submodule.mem_top, ok⟩, ik⟩, jk⟩
  have h4 := A.nondeg_inf _ h3 hk kk
  have d4 := A.finrank_inf (⊤ ⊓ LinearMap.ker (A.n A.o) ⊓ LinearMap.ker (A.n i) ⊓
    LinearMap.ker (A.n j)) (A.m i j)
  obtain ⟨l, hl, ll⟩ := A.exists_unit _ h4 (by omega)
  exact ⟨i, j, l, oi, oj, hl.1.1.1.2, ii, jj, ll, ij, hl.1.1.2, hl.1.2, hl.2⟩

end Exists

end CompAlg

/-- Lemma 10.12 (Doubling): over an algebraically closed field of characteristic zero, a composition
algebra of dimension 8 with nondegenerate form is isomorphic to the octonions, by a map that
respects the products and the forms. -/
theorem CompAlg.exists_oct {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [CharZero k]
    [FiniteDimensional k C] [IsAlgClosed k] (A : CompAlg k C) (hn : A.n.Nondegenerate)
    (hd : finrank k C = 8) : ∃ θ : Oct k ≃ₗ[k] C,
    (∀ x y, θ (x * y) = A.m (θ x) (θ y)) ∧ ∀ x y, A.n (θ x) (θ y) = Oct.form k x y := by
  obtain ⟨i, j, l, t⟩ := A.exists_isTriple hn (by omega)
  have hinj : Function.Injective (A.ofOct i j l) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine Oct.form_nondegenerate.1 x fun y => ?_
    rw [← t.form_ofOct hn, hx, map_zero, LinearMap.zero_apply]
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq _ hinj (by rw [Oct.finrank_eq, hd]),
    t.ofOct_mul hn, t.form_ofOct hn⟩

end EiconalAlgebra
