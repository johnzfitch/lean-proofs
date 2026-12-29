/-
The cubic form of Theorem 13.1 of "Eiconal Algebras in Dimension Twenty-Six" as a sum of 45
monomials.

The Zorn matrices `(a, u; v, b)` are a symmetric composition, so `EiconalAlgebra.hermModel` gives
the Albert algebra of the hermitian `3 × 3` matrices over them. In the 27 coordinates of such a
matrix, the three diagonal entries and eight coordinates for each of the three other entries, the
norm is the sum of 45 monomials with the signs of the list `cubicTable`. The trilinear form is
`cubicForm`, and its stabilizer `splitE6 k` has dimension 78. This holds over every field of
characteristic zero. Over an algebraically closed field `splitE6 k` is isomorphic to `e6 k`.
-/
import BareCubic.Model
import BareCubic.HermitianNorm
import BareCubic.ZornModel

namespace BareCubic

open Module EiconalAlgebra F4Rigidity

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The cubic form in 27 coordinates -/

/-- The monomials `(a, b, c, s)`, for `s x_a x_b x_c`, of the norm. -/
def cubicTable : List (Fin 27 × Fin 27 × Fin 27 × ℤ) :=
  [(0, 1, 2, 1), (0, 3, 10, -1), (0, 4, 7, 1), (0, 5, 8, 1), (0, 6, 9, 1), (1, 11, 18, -1),
    (1, 12, 15, 1), (1, 13, 16, 1), (1, 14, 17, 1), (2, 19, 26, -1), (2, 20, 23, 1),
    (2, 21, 24, 1), (2, 22, 25, 1), (3, 11, 19, 1), (3, 12, 23, 1), (3, 13, 24, 1),
    (3, 14, 25, 1), (4, 13, 22, 1), (4, 14, 21, -1), (4, 15, 19, 1), (4, 18, 23, 1),
    (5, 12, 22, -1), (5, 14, 20, 1), (5, 16, 19, 1), (5, 18, 24, 1), (6, 12, 21, 1),
    (6, 13, 20, -1), (6, 17, 19, 1), (6, 18, 25, 1), (7, 11, 20, 1), (7, 12, 26, 1),
    (7, 16, 25, -1), (7, 17, 24, 1), (8, 11, 21, 1), (8, 13, 26, 1), (8, 15, 25, 1),
    (8, 17, 23, -1), (9, 11, 22, 1), (9, 14, 26, 1), (9, 15, 24, -1), (9, 16, 23, 1),
    (10, 15, 20, 1), (10, 16, 21, 1), (10, 17, 22, 1), (10, 18, 26, 1)]

section Form

variable (k : Type*) [Field k]

/-- The trilinear form `x_a y_b z_c`. -/
def tri (a b c : Fin 27) :
    (Fin 27 → k) →ₗ[k] (Fin 27 → k) →ₗ[k] (Fin 27 → k) →ₗ[k] k :=
  (LinearMap.proj a : (Fin 27 → k) →ₗ[k] k).smulRight
    ((LinearMap.proj b : (Fin 27 → k) →ₗ[k] k).smulRight (LinearMap.proj c))

/-- The symmetric trilinear form of a list of monomials. -/
def triSum : List (Fin 27 × Fin 27 × Fin 27 × ℤ) →
    (Fin 27 → k) →ₗ[k] (Fin 27 → k) →ₗ[k] (Fin 27 → k) →ₗ[k] k
  | [] => 0
  | (a, b, c, s) :: l => (6⁻¹ * s : k) • (tri k a b c + tri k a c b + tri k b a c + tri k b c a +
      tri k c a b + tri k c b a) + triSum l

/-- The symmetric trilinear form with the cubic form given by `cubicTable`. -/
def cubicForm : (Fin 27 → k) →ₗ[k] (Fin 27 → k) →ₗ[k] (Fin 27 → k) →ₗ[k] k := triSum k cubicTable

variable {k}

lemma tri_apply (a b c : Fin 27) (x y z : Fin 27 → k) : tri k a b c x y z = x a * (y b * z c) := rfl

lemma triSum_cons (a b c : Fin 27) (s : ℤ) (l : List (Fin 27 × Fin 27 × Fin 27 × ℤ))
    (x y z : Fin 27 → k) : triSum k ((a, b, c, s) :: l) x y z = 6⁻¹ * s * (x a * (y b * z c) +
      x a * (y c * z b) + x b * (y a * z c) + x b * (y c * z a) + x c * (y a * z b) +
      x c * (y b * z a)) + triSum k l x y z := rfl

lemma triSum_swap (l : List (Fin 27 × Fin 27 × Fin 27 × ℤ)) (x y z : Fin 27 → k) :
    triSum k l x y z = triSum k l y x z := by
  induction l with
  | nil => rfl
  | cons p l h => obtain ⟨a, b, c, s⟩ := p; rw [triSum_cons, triSum_cons, h]; ring

lemma triSum_swap' (l : List (Fin 27 × Fin 27 × Fin 27 × ℤ)) (x y z : Fin 27 → k) :
    triSum k l x y z = triSum k l x z y := by
  induction l with
  | nil => rfl
  | cons p l h => obtain ⟨a, b, c, s⟩ := p; rw [triSum_cons, triSum_cons, h]; ring

variable (k) in
lemma cubicForm_swap (x y z : Fin 27 → k) : cubicForm k x y z = cubicForm k y x z :=
  triSum_swap _ x y z

variable (k) in
lemma cubicForm_swap' (x y z : Fin 27 → k) : cubicForm k x y z = cubicForm k x z y :=
  triSum_swap' _ x y z

variable [CharZero k]

/-- The part of a cubic form that is linear in `y`. -/
lemma triSum_apply_self (l : List (Fin 27 × Fin 27 × Fin 27 × ℤ)) (x y : Fin 27 → k) :
    triSum k l x x y = 3⁻¹ * (l.map fun p => (p.2.2.2 : k) * (x p.1 * x p.2.1 * y p.2.2.1 +
      x p.1 * y p.2.1 * x p.2.2.1 + y p.1 * x p.2.1 * x p.2.2.1)).sum := by
  induction l with
  | nil => simp [triSum]
  | cons p l h =>
    obtain ⟨a, b, c, s⟩ := p
    rw [triSum_cons, h, List.map_cons, List.sum_cons]
    field_simp
    ring

/-- The part of the cubic form that is linear in `y`. -/
lemma cubicForm_apply_self (x y : Fin 27 → k) : cubicForm k x x y =
    3⁻¹ * (cubicTable.map fun p => (p.2.2.2 : k) * (x p.1 * x p.2.1 * y p.2.2.1 +
      x p.1 * y p.2.1 * x p.2.2.1 + y p.1 * x p.2.1 * x p.2.2.1)).sum :=
  triSum_apply_self _ x y

/-- The cubic form is the sum of the 45 monomials. -/
lemma cubicForm_self (x : Fin 27 → k) : cubicForm k x x x =
    (cubicTable.map fun p => (p.2.2.2 : k) * (x p.1 * x p.2.1 * x p.2.2.1)).sum := by
  rw [cubicForm, triSum_apply_self]
  generalize cubicTable = l
  induction l with
  | nil => simp
  | cons p l h =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add, h]
    field_simp
    ring

attribute [irreducible] cubicForm

/-- The 27 coordinates of a hermitian matrix over the Zorn matrices: the diagonal
`r + a, r + b, r - a - b` and the coordinates of the entries `x₁, x₂, x₃`. -/
def coords (z : (zornModel k).J) : Fin 27 → k := ![z.re + z.im.1, z.re + z.im.2.1,
  z.re - z.im.1 - z.im.2.1,
  z.im.2.2.1 0, z.im.2.2.1 1, z.im.2.2.1 2, z.im.2.2.1 3,
  z.im.2.2.1 4, z.im.2.2.1 5, z.im.2.2.1 6, z.im.2.2.1 7,
  z.im.2.2.2.1 0, z.im.2.2.2.1 1, z.im.2.2.2.1 2, z.im.2.2.2.1 3,
  z.im.2.2.2.1 4, z.im.2.2.2.1 5, z.im.2.2.2.1 6, z.im.2.2.2.1 7,
  z.im.2.2.2.2 0, z.im.2.2.2.2 1, z.im.2.2.2.2 2, z.im.2.2.2.2 3,
  z.im.2.2.2.2 4, z.im.2.2.2.2 5, z.im.2.2.2.2 6, z.im.2.2.2.2 7]

/-- In these coordinates the norm is the sum of the 45 monomials. -/
theorem cubicForm_coords (z : (zornModel k).J) :
    cubicForm k (coords z) (coords z) (coords z) = (zornModel k).norm z := by
  obtain ⟨r, a, b, x, y, w⟩ := z
  have hn : ∀ u v, (zornComp k).n u v = zornForm u v := fun _ _ => rfl
  have hP : ∀ u v, (zornComp k).P u v = zornP u v := fun _ _ => rfl
  have hN := hermModel_norm (zornComp k) r a b x y w
  rw [hn, hn, hn, hn, hP] at hN
  refine Eq.trans ?_ hN.symm
  rw [cubicForm_self]
  simp [cubicTable, coords, zornP, zornForm]
  ring

/-- The coordinates as a linear bijection. -/
noncomputable def coordsEquiv : (zornModel k).J ≃ₗ[k] (Fin 27 → k) :=
  let f : (zornModel k).J →ₗ[k] (Fin 27 → k) :=
    { toFun := coords
      map_add' := fun z w => by ext i; fin_cases i <;> simp [coords] <;> ring
      map_smul' := fun a z => by ext i; fin_cases i <;> simp [coords] <;> ring }
  LinearEquiv.ofInjectiveOfFinrankEq f (by
    rw [injective_iff_map_eq_zero]
    rintro ⟨r, a, b, x, y, w⟩ h
    have h1 : ∀ i, coords (⟨r, a, b, x, y, w⟩ : (zornModel k).J) i = 0 := fun i => congrFun h i
    have h0 : r + a = 0 := h1 0
    have h0' : r + b = 0 := h1 1
    have h0'' : r - a - b = 0 := h1 2
    have hr : (3 : k) * r = 0 := by linear_combination h0 + h0' + h0''
    have hr0 : r = 0 := (mul_eq_zero.1 hr).resolve_left three_ne_zero
    have hx : x = 0 := by
      ext i; fin_cases i
      exacts [h1 3, h1 4, h1 5, h1 6, h1 7, h1 8, h1 9, h1 10]
    have hy : y = 0 := by
      ext i; fin_cases i
      exacts [h1 11, h1 12, h1 13, h1 14, h1 15, h1 16, h1 17, h1 18]
    have hw : w = 0 := by
      ext i; fin_cases i
      exacts [h1 19, h1 20, h1 21, h1 22, h1 23, h1 24, h1 25, h1 26]
    rw [hr0, zero_add] at h0 h0'
    rw [hr0, h0, h0', hx, hy, hw]
    rfl) (by rw [J.finrank_eq, finrank_zornModel, Module.finrank_fin_fun])

lemma coordsEquiv_apply (z : (zornModel k).J) : coordsEquiv z = coords z := rfl

lemma cubicForm_equiv (x y z : (zornModel k).J) :
    cubicForm k (coordsEquiv x) (coordsEquiv y) (coordsEquiv z) =
      1 * (zornModel k).cubicNorm.n x y z := by
  have h1 : ∀ x : (zornModel k).J, cubicForm k (coordsEquiv x) (coordsEquiv x) (coordsEquiv x) =
      1 * (zornModel k).cubicNorm.n x x x := fun x => by
    rw [one_mul, coordsEquiv_apply]
    exact (cubicForm_coords x).trans ((zornModel k).cubicData_norm x).symm
  exact trilinear_eq (zornModel k).cubicNorm.n_swap (zornModel k).cubicNorm.n_swap'
    (cubicForm_swap k) (cubicForm_swap' k) (coordsEquiv (k := k)).toLinearMap h1 x y z

variable (k) in
/-- The stabilizer of the cubic form in `𝔤𝔩₂₇`. Over an algebraically closed field it is of type
`E₆`, by `nonempty_splitE6_equiv` and `isTypeE6_e6`. -/
abbrev splitE6 : LieSubalgebra k (Module.End k (Fin 27 → k)) := cubicStab (cubicForm k)

variable (k) in
theorem finrank_splitE6 : finrank k (splitE6 k) = 78 := by
  rw [← finrank_cubicStab_conj (coordsEquiv (k := k)) one_ne_zero cubicForm_equiv,
    finrank_cubicStab_eq]
  exact (basepoint (zornModel_nondegenerate k) (finrank_zornModel k) (zornModel_isAlbert k)).1

/-- Two Albert algebras of dimension 27 over an algebraically closed field have the same cubic form
up to a linear bijection. -/
theorem exists_isometry_albert [IsAlgClosed k] {V V' : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] [FiniteDimensional k V] [FiniteDimensional k V']
    {E : EiconalAlgebra k V} {E' : EiconalAlgebra k V'} (hB : E.B.Nondegenerate)
    (hB' : E'.B.Nondegenerate) (hn : finrank k V = 26) (hn' : finrank k V' = 26)
    (h : IsAlbert k E.J) (h' : IsAlbert k E'.J) :
    ∃ g : E.J ≃ₗ[k] E'.J, (∀ x, E'.norm (g x) = E.norm x) ∧
      ∀ x y z, E'.cubicNorm.n (g x) (g y) (g z) = 1 * E.cubicNorm.n x y z := by
  obtain ⟨g, hg, -⟩ := (recovery hB hB' (by omega)).1.1
    (albert_unique_of_isAlgClosed hB hB' hn hn' h h')
  refine ⟨g, hg, trilinear_eq E.cubicNorm.n_swap E.cubicNorm.n_swap' E'.cubicNorm.n_swap
    E'.cubicNorm.n_swap' g.toLinearMap fun x => ?_⟩
  rw [one_mul]
  exact (E'.cubicData_norm _).trans ((hg x).trans (E.cubicData_norm x).symm)

variable (k) in
/-- Over an algebraically closed field the stabilizer of the 45 monomials is isomorphic to the
stabilizer of the norm of `H₃(𝕆)`. -/
theorem nonempty_splitE6_equiv [IsAlgClosed k] : Nonempty (splitE6 k ≃ₗ⁅k⁆ e6 k) := by
  obtain ⟨g, -, hg⟩ := exists_isometry_albert (zornModel_nondegenerate k)
    (albertModel_nondegenerate k) (finrank_zornModel k) (finrank_albertModel k)
    (zornModel_isAlbert k) (albert_branch_occurs k).2.2.1
  have h1 := mem_cubicStab_conj (coordsEquiv (k := k)) one_ne_zero cubicForm_equiv
  obtain ⟨f⟩ := nonempty_lieEquiv (coordsEquiv (k := k)) h1
  obtain ⟨f'⟩ := nonempty_lieEquiv g (mem_cubicStab_conj g one_ne_zero hg)
  exact ⟨f.symm.trans f'⟩

end Form

end BareCubic
