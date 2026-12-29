/-
"Eiconal Algebras in Dimension Twenty-Six", Definition 2.1: over an algebraically closed field the
octonions `Oct k` of the file `Octonions.lean`, whose norm is the sum of eight squares, are the
split octonions, that is, Zorn's vector matrices.
-/
import EiconalAlgebra.Hurwitz

namespace EiconalAlgebra

open Module (finrank)

/-- The bilinear form of the norm `ab - u·v` on Zorn's vector matrices `(a, u; v, b)`, written as
`(a, u₁, u₂, u₃, v₁, v₂, v₃, b)`. -/
def zornForm {k : Type*} [Field k] (x y : Fin 8 → k) : k :=
  2⁻¹ * (x 0 * y 7 + y 0 * x 7 - (x 1 * y 4 + x 2 * y 5 + x 3 * y 6)
    - (y 1 * x 4 + y 2 * x 5 + y 3 * x 6))

/-- The product of Zorn's vector matrices: `(a, u; v, b)(a', u'; v', b')` has the entries
`aa' + u·v'`, `au' + b'u - v×v'`, `a'v + bv' + u×u'` and `bb' + v·u'`. -/
def zornMul {k : Type*} [Field k] (x y : Fin 8 → k) : Fin 8 → k := ![
      x 0 * y 0 + (x 1 * y 4 + x 2 * y 5 + x 3 * y 6),
      x 0 * y 1 + y 7 * x 1 - (x 5 * y 6 - x 6 * y 5),
      x 0 * y 2 + y 7 * x 2 - (x 6 * y 4 - x 4 * y 6),
      x 0 * y 3 + y 7 * x 3 - (x 4 * y 5 - x 5 * y 4),
      y 0 * x 4 + x 7 * y 4 + (x 2 * y 3 - x 3 * y 2),
      y 0 * x 5 + x 7 * y 5 + (x 3 * y 1 - x 1 * y 3),
      y 0 * x 6 + x 7 * y 6 + (x 1 * y 2 - x 2 * y 1),
      x 7 * y 7 + (x 4 * y 1 + x 5 * y 2 + x 6 * y 3)]

lemma zornForm_self {k : Type*} [Field k] [CharZero k] (x : Fin 8 → k) :
    zornForm x x = x 0 * x 7 - (x 1 * x 4 + x 2 * x 5 + x 3 * x 6) := by
  rw [zornForm]; ring

lemma zornForm_mul {k : Type*} [Field k] [CharZero k] (x y : Fin 8 → k) :
    zornForm (zornMul x y) (zornMul x y) = zornForm x x * zornForm y y := by
  have e0 : zornMul x y 0 = x 0 * y 0 + (x 1 * y 4 + x 2 * y 5 + x 3 * y 6) := rfl
  have e1 : zornMul x y 1 = x 0 * y 1 + y 7 * x 1 - (x 5 * y 6 - x 6 * y 5) := rfl
  have e2 : zornMul x y 2 = x 0 * y 2 + y 7 * x 2 - (x 6 * y 4 - x 4 * y 6) := rfl
  have e3 : zornMul x y 3 = x 0 * y 3 + y 7 * x 3 - (x 4 * y 5 - x 5 * y 4) := rfl
  have e4 : zornMul x y 4 = y 0 * x 4 + x 7 * y 4 + (x 2 * y 3 - x 3 * y 2) := rfl
  have e5 : zornMul x y 5 = y 0 * x 5 + x 7 * y 5 + (x 3 * y 1 - x 1 * y 3) := rfl
  have e6 : zornMul x y 6 = y 0 * x 6 + x 7 * y 6 + (x 1 * y 2 - x 2 * y 1) := rfl
  have e7 : zornMul x y 7 = x 7 * y 7 + (x 4 * y 1 + x 5 * y 2 + x 6 * y 3) := rfl
  rw [zornForm_self, zornForm_self, zornForm_self, e0, e1, e2, e3, e4, e5, e6, e7]
  ring

/-- Zorn's vector matrices, the split octonions, as a composition algebra. -/
def zorn (k : Type*) [Field k] [CharZero k] : CompAlg k (Fin 8 → k) where
  n := LinearMap.mk₂ k zornForm
    (fun _ _ _ => by simp only [zornForm, Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [zornForm, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [zornForm, Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [zornForm, Pi.smul_apply, smul_eq_mul]; ring)
  m := LinearMap.mk₂ k zornMul
    (fun _ _ _ => by ext i; fin_cases i <;> simp [zornMul] <;> ring)
    (fun _ _ _ => by ext i; fin_cases i <;> simp [zornMul] <;> ring)
    (fun _ _ _ => by ext i; fin_cases i <;> simp [zornMul] <;> ring)
    (fun _ _ _ => by ext i; fin_cases i <;> simp [zornMul] <;> ring)
  o := ![1, 0, 0, 0, 0, 0, 0, 1]
  symm x y := by simp only [LinearMap.mk₂_apply, zornForm]; ring
  one_mul x := by ext i; fin_cases i <;> simp [zornMul]
  mul_one x := by ext i; fin_cases i <;> simp [zornMul]
  norm_one := by simp only [LinearMap.mk₂_apply, zornForm_self]; simp
  comp x y := zornForm_mul x y

/-- Over an algebraically closed field of characteristic zero `Oct k` is Zorn's algebra. -/
theorem oct_split (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ θ : Oct k ≃ₗ[k] (Fin 8 → k), ∀ x y, θ (x * y) = zornMul (θ x) (θ y) := by
  have hn : (zorn k).n.Nondegenerate := by
    have key : ∀ x, (∀ y, (zorn k).n x y = 0) → x = 0 := by
      intro x h
      have h' : ∀ y : Fin 8 → k, zornForm x y = 0 := h
      ext i
      fin_cases i
      · simpa [zornForm] using h' (Pi.single 7 1)
      · simpa [zornForm] using h' (Pi.single 4 1)
      · simpa [zornForm] using h' (Pi.single 5 1)
      · simpa [zornForm] using h' (Pi.single 6 1)
      · simpa [zornForm] using h' (Pi.single 1 1)
      · simpa [zornForm] using h' (Pi.single 2 1)
      · simpa [zornForm] using h' (Pi.single 3 1)
      · simpa [zornForm] using h' (Pi.single 0 1)
    exact ⟨key, fun y h => key y fun x => by rw [(zorn k).symm]; exact h x⟩
  obtain ⟨θ, h, -⟩ := (zorn k).exists_oct hn (by simp)
  exact ⟨θ, h⟩

end EiconalAlgebra
