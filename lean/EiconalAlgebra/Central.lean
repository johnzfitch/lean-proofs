/-
"Eiconal Algebras in Dimension Twenty-Six", Definition 2.1: an Albert algebra is a central simple
exceptional Jordan algebra. `IsAlbert` asks for simple and exceptional. This file proves that the
algebras `J = ke ⊕ V` of the paper are then central too, and that "special" does not depend on
whether the associative algebra has an identity.
-/
import EiconalAlgebra.Coordinates

namespace EiconalAlgebra

open Module (finrank)

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {E : EiconalAlgebra k V}

/-- If `ρ = 0` and `n ≥ 3` then `J` is central: a map `T` with `T(xy) = x T(y)` is a scalar. -/
theorem central_of_rho (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0) (hn : 3 ≤ finrank k V)
    (T : E.J → E.J) (h1 : ∀ x y, T (x * y) = x * T y) : ∃ a : k, ∀ x, T x = a • x := by
  let f := T 1
  have hT : ∀ x, T x = f * x := fun x => by
    have := h1 x 1
    rw [mul_one] at this
    rw [this, mul_comm]
  have hcomm : ∀ x z : E.J, f * (x * z) = x * (f * z) := fun x z => by
    rw [← hT, ← hT, h1]
  have hfim : f.im = 0 := by
    refine eq_zero_of_delta hB h0 hn fun x => ?_
    ext z
    refine J.ofV_injective (E := E) ?_
    rw [← (lie_mulLeft E x f.im).2 z, Ring.lie_def]
    have e : J.ofV E f.im = f - f.re • 1 := by
      conv_rhs => rw [J.eq_add f]
      simp
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      LinearMap.zero_apply, map_zero, e, sub_mul, smul_mul_assoc, one_mul, mul_sub,
      mul_smul_comm, hcomm]
    abel
  refine ⟨f.re, fun x => ?_⟩
  have hfe : f = f.re • 1 := by
    conv_lhs => rw [J.eq_add f, hfim]
    simp
  rw [hT]
  conv_lhs => rw [hfe]
  rw [smul_mul_assoc, one_mul]

/-- Definition 2.1 with the word "central": in dimension 26 an Albert algebra in the sense of
`IsAlbert`, simple and exceptional, is central. -/
theorem IsAlbert.central (hB : E.B.Nondegenerate) (hn : finrank k V = 26) (h : IsAlbert k E.J)
    (T : E.J → E.J) (h1 : ∀ x y, T (x * y) = x * T y) : ∃ a : k, ∀ x, T x = a • x :=
  central_of_rho hB ((isAlbert_iff_rho hB hn).1 h) (by omega) T h1

/-- An embedding in a non-unital associative algebra also makes an algebra special. -/
theorem special_of_nonunital {k J A : Type*} [Field k] [NonUnitalNonAssocRing J] [Module k J]
    [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] (φ : J →ₗ[k] A)
    (h1 : Function.Injective φ) (h2 : ∀ x y, (2 : k) • φ (x * y) = φ x * φ y + φ y * φ x) :
    IsSpecial k J := by
  let ι : A →ₗ[k] Unitization k A := Unitization.inrHom k k A
  refine .of_map (A := Unitization k A) (ι ∘ₗ φ) (fun x y h => h1 (Unitization.inr_injective h))
    fun x y => ?_
  change (2 : k) • ((φ (x * y) : A) : Unitization k A) =
    ((φ x : A) : Unitization k A) * ((φ y : A) : Unitization k A) +
      ((φ y : A) : Unitization k A) * ((φ x : A) : Unitization k A)
  rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_add, ← h2,
    Unitization.inr_smul]

end EiconalAlgebra
