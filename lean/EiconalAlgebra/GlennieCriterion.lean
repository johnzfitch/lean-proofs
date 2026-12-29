/-
"Eiconal Algebras in Dimension Twenty-Six", Remark 6.1. `Glennie.lean` evaluates Glennie's
expression `G₈` in `H₃(𝕆)` and shows that a nonzero value of `G₈` forces `J` to be an Albert
algebra. This file proves the converse: every Albert algebra `J = ke ⊕ V` of dimension 27 over a
field of characteristic zero has elements with `G₈(x,y,z) ≠ 0`. So the test by `G₈` decides between
the two branches over every field of characteristic zero.

Over the algebraic closure `K` the algebra is `H₃(𝕆)`. The coordinates of `G₈(x,y,z)` are
polynomials over `k` in the coordinates of `x`, `y`, `z`. If they vanish at all points over the
infinite field `k` they are zero, and then `G₈` vanishes on `K ⊗ J`.
-/
import EiconalAlgebra.Glennie
import EiconalAlgebra.Coordinates
import Mathlib.Algebra.MvPolynomial.Funext

namespace EiconalAlgebra

open Module (finrank Basis)
open MvPolynomial (aeval X)
open scoped TensorProduct

universe u v

lemma map_glennie {A B : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
    (φ : A →ₙ+* B) (x y z : A) : φ (glennie x y z) = glennie (φ x) (φ y) (φ z) := by
  simp only [glennie, glennieH, triple, quadU, map_sub, map_add, map_mul, map_nsmul]

section Generic

variable {k J : Type*} [Field k] [NonUnitalNonAssocRing J] [Module k J] [IsScalarTower k J J]
  [SMulCommClass k J J]

/-- The change of coefficients `R ⊗ J → S ⊗ J` as a homomorphism of rings. -/
noncomputable def coeffMap (J : Type*) [NonUnitalNonAssocRing J] [Module k J] [IsScalarTower k J J]
    [SMulCommClass k J J] {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) : R ⊗[k] J →ₙ+* S ⊗[k] J where
  toFun := TensorProduct.map φ.toLinearMap LinearMap.id
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' s t := by
    induction s using TensorProduct.inductionOn with
    | add s s' hs hs' => rw [add_mul, map_add, hs, hs', map_add, add_mul]
    | tmul a x =>
      induction t using TensorProduct.inductionOn with
      | add t t' ht ht' => rw [mul_add, map_add, ht, ht', map_add, mul_add]
      | tmul b y =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          AlgHom.toLinearMap_apply, map_mul, LinearMap.id_apply]

lemma coeffMap_tmul {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (a : R) (x : J) : coeffMap J φ (a ⊗ₜ[k] x) = φ a ⊗ₜ x := rfl

/-- The multiplication `k ⊗ J → J` as a homomorphism of rings. -/
noncomputable def scalarMap (k J : Type*) [Field k] [NonUnitalNonAssocRing J] [Module k J]
    [IsScalarTower k J J] [SMulCommClass k J J] : k ⊗[k] J →ₙ+* J where
  toFun := TensorProduct.lid k J
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' s t := by
    induction s using TensorProduct.inductionOn with
    | add s s' hs hs' => rw [add_mul, map_add, hs, hs', map_add, add_mul]
    | tmul a x =>
      induction t using TensorProduct.inductionOn with
      | add t t' ht ht' => rw [mul_add, map_add, ht, ht', map_add, mul_add]
      | tmul b y =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lid_tmul, smul_mul_smul_comm]

lemma scalarMap_tmul (a : k) (x : J) : scalarMap k J (a ⊗ₜ[k] x) = a • x := rfl

variable [Infinite k] [FiniteDimensional k J]

/-- If `G₈` vanishes on `J`, it vanishes on `K ⊗ J` for every extension `K` of the infinite field
`k`. -/
theorem glennie_eq_zero_baseChange (h : ∀ x y z : J, glennie x y z = 0) (K : Type*) [Field K]
    [Algebra k K] (x y z : K ⊗[k] J) : glennie x y z = 0 := by
  let b := Module.finBasis k J
  let R := MvPolynomial (Fin 3 × Fin (finrank k J)) k
  let gen : Fin 3 → R ⊗[k] J := fun s => ∑ j, (X (s, j) : R) ⊗ₜ[k] b j
  have hg : glennie (gen 0) (gen 1) (gen 2) = 0 := by
    let β := b.baseChange R
    refine β.ext_elem fun j => MvPolynomial.funext fun c => ?_
    let φ : R →ₐ[k] k := aeval c
    have h1 := h (scalarMap k J (coeffMap J φ (gen 0))) (scalarMap k J (coeffMap J φ (gen 1)))
      (scalarMap k J (coeffMap J φ (gen 2)))
    rw [← map_glennie, ← map_glennie, ← β.sum_repr (glennie (gen 0) (gen 1) (gen 2))] at h1
    have h2 : ∀ (r : R) i, scalarMap k J (coeffMap J φ (r • β i)) = φ r • b i := fun r i => by
      rw [Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, coeffMap_tmul,
        scalarMap_tmul]
    simp only [map_sum, h2] at h1
    have h3 := Fintype.linearIndependent_iff.1 b.linearIndependent _ h1 j
    rw [map_zero, Finsupp.zero_apply, map_zero, ← MvPolynomial.coe_aeval_eq_eval]
    exact h3
  have hx : ∀ t : Fin 3 → K ⊗[k] J, ∃ φ : R →ₐ[k] K, ∀ s, coeffMap J φ (gen s) = t s := by
    intro t
    refine ⟨aeval fun p => (b.baseChange K).repr (t p.1) p.2, fun s => ?_⟩
    rw [map_sum, ← (b.baseChange K).sum_repr (t s)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeffMap_tmul, MvPolynomial.aeval_X, Basis.baseChange_apply, TensorProduct.smul_tmul']
    exact congrArg (· ⊗ₜ[k] b j) (mul_one _).symm
  obtain ⟨φ, hφ⟩ := hx ![x, y, z]
  have h1 := congrArg (coeffMap J φ) hg
  rw [map_glennie, hφ, hφ, hφ, map_zero] at h1
  exact h1

end Generic

/-- Remark 6.1, the criterion: a nondegenerate eiconal algebra with `dim V = 26` over a field of
characteristic zero has the Albert algebra `J = ke ⊕ V` if and only if `G₈(x,y,z) ≠ 0` for some
`x, y, z` in `J`. -/
theorem isAlbert_iff_glennie {k : Type u} {V : Type v} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)
    (hn : finrank k V = 26) : IsAlbert k E.J ↔ ∃ x y z : E.J, glennie x y z ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨x, y, z, h⟩ => isAlbert_of_glennie hB hn h⟩
  by_contra hc
  push Not at hc
  obtain ⟨e⟩ := (isAlbert_iff_herm3 hB hn (AlgebraicClosure k)).1 h
  have : CharZero (AlgebraicClosure k) :=
    charZero_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective
  let φ : AlgebraicClosure k ⊗[k] E.J →ₙ+* Herm3 (AlgebraicClosure k) :=
    { e.toLinearEquiv with
      map_zero' := map_zero e.toLinearEquiv
      map_add' := map_add e.toLinearEquiv
      map_mul' := e.map_mul }
  have h1 := map_glennie φ (e.toLinearEquiv.symm (Herm3.gx _)) (e.toLinearEquiv.symm (Herm3.gy _))
    (e.toLinearEquiv.symm (Herm3.gz _))
  have h2 : ∀ w, φ (e.toLinearEquiv.symm w) = w := e.toLinearEquiv.apply_symm_apply
  rw [glennie_eq_zero_baseChange hc, map_zero, h2, h2, h2] at h1
  exact Herm3.glennie_ne_zero h1.symm

end EiconalAlgebra
