/-
The steps "simple" and "identify" in the proof of Lemma 11.1 of "Eiconal Algebras in Dimension
Twenty-Six", for abstract Lie algebras.

* No simple Lie algebra over an algebraically closed field of characteristic zero has dimension 49,
  50 or 51, and one of dimension 52 has the Cartan matrix `F₄`. The paper takes this from the
  classification; here it is the root count, applied to the root system.
* Two simple Lie algebras of dimension 52 are isomorphic.
* A semisimple Lie algebra of dimension 52 with a faithful irreducible representation of dimension
  26 is simple. If it is not, then it is the sum of two ideals that have faithful irreducible
  representations of the dimensions 2 and 13. The first ideal has dimension at most 3, and the
  second one is simple, because 13 is a prime, and has dimension 49, 50 or 51. (The paper argues
  with all simple factors and with the classification.)
-/
import F4Rigidity.ModuleWeights
import F4Rigidity.TensorFactor
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Tactic.NormNum.Prime

namespace F4Rigidity

open Module LieAlgebra LieAlgebra.IsKilling

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L]

/-! ### Dimensions of simple Lie algebras -/

omit [IsAlgClosed k] [CharZero k] [FiniteDimensional k L] in
/-- A simple Lie algebra has more than one element. -/
lemma nontrivial_of_isSimple [IsSimple k L] : Nontrivial L := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact IsSimple.non_abelian k (L := L) ⟨fun x y => Subsingleton.elim _ _⟩

/-- No simple Lie algebra over an algebraically closed field of characteristic zero has dimension
49, 50 or 51. The proof does not use the classification. -/
theorem finrank_ne_of_isSimple [IsSimple k L] : finrank k L < 49 ∨ 52 ≤ finrank k L := by
  have := nontrivial_of_isSimple (k := k) (L := L)
  obtain ⟨x, hx⟩ := exists_isCartanSubalgebra_engel k L
  have h := (root_count (rootSystem (LieSubalgebra.engel k x))).1
  rwa [Subspace.dual_finrank_eq, ← finrank_eq_rank_add_card] at h

/-- The root system of a simple Lie algebra of dimension 52, for any Cartan subalgebra, has the
coordinates of `F₄`. -/
theorem exists_coordinates [IsSimple k L] (h : finrank k L = 52) (H : LieSubalgebra k L)
    [H.IsCartanSubalgebra] : ∃ X, HasF4Coordinates (rootSystem H) X := by
  have := nontrivial_of_isSimple (k := k) (L := L)
  refine (root_count (rootSystem H)).2 ?_
  rwa [Subspace.dual_finrank_eq, ← finrank_eq_rank_add_card]

variable (k L) in
/-- `L` is of type `F₄`: it is simple, and for some Cartan subalgebra the root system has a base
with Mathlib's Cartan matrix `CartanMatrix.F₄`. -/
def IsTypeF4 : Prop :=
  ∃ _ : IsSimple k L, ∃ (H : LieSubalgebra k L) (_ : H.IsCartanSubalgebra)
    (b : (rootSystem H).Base) (e : Fin 4 ≃ b.support),
    ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.F₄ i j

/-- A simple Lie algebra of dimension 52 over an algebraically closed field of characteristic zero
is of type `F₄`. The proof does not use the classification. -/
theorem isTypeF4_of_finrank [IsSimple k L] (h : finrank k L = 52) : IsTypeF4 k L := by
  obtain ⟨x, hx⟩ := exists_isCartanSubalgebra_engel k L
  obtain ⟨X, hX⟩ := exists_coordinates h (LieSubalgebra.engel k x)
  obtain ⟨b, e, -, he⟩ := hX.exists_base
  exact ⟨inferInstance, _, hx, b, e, he⟩

/-- Two Lie algebras of type `F₄` are isomorphic. -/
theorem IsTypeF4.nonempty_equiv {L' : Type*} [LieRing L'] [LieAlgebra k L'] [FiniteDimensional k L']
    (h : IsTypeF4 k L) (h' : IsTypeF4 k L') : Nonempty (L ≃ₗ⁅k⁆ L') := by
  classical
  obtain ⟨_, H, _, b, e, he⟩ := h
  obtain ⟨_, H', _, b', e', he'⟩ := h'
  have E := RootPairing.Base.equivOfCartanMatrixEq b b' (e.symm.trans e') (by
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp [he, he'])
  exact ⟨equivOfRootSystemEquiv E⟩

/-! ### Simplicity -/

section Simplicity

variable [IsKilling k L]

omit [CharZero k] [IsAlgClosed k] in
/-- A semisimple Lie algebra whose only nonzero ideal is itself is simple. -/
lemma isSimple_of_isAtom_top (h : IsAtom (⊤ : LieIdeal k L)) : IsSimple k L where
  eq_bot_or_eq_top I := by
    rcases eq_or_ne I ⊤ with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (h.2 I (lt_top_iff_ne_top.2 h1))
  non_abelian hab := by
    have h1 : LieAlgebra.center k L = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [LieModule.mem_maxTrivSubmodule]
      exact fun y => trivial_lie_zero L L y x
    rw [center_eq_bot] at h1
    exact h.1 h1.symm

omit [CharZero k] in
omit [IsAlgClosed k] in
/-- A semisimple Lie algebra that is not zero is the sum of a minimal ideal and an ideal. -/
lemma exists_atom [Nontrivial L] : ∃ I J : LieIdeal k L, IsAtom I ∧ IsCompl I J := by
  obtain ⟨I, hI⟩ := IsAtomic.exists_atom (LieIdeal k L)
  exact ⟨I, I.killingCompl, hI, I.isCompl_killingCompl⟩

omit [CharZero k] [IsAlgClosed k] [IsKilling k L] in
lemma finrank_add_of_isCompl {I J : LieIdeal k L} (h : IsCompl I J) :
    finrank k I + finrank k J = finrank k L :=
  Submodule.finrank_add_eq_of_isCompl (LieSubmodule.isCompl_toSubmodule.2 h)

omit [CharZero k] [IsAlgClosed k] [IsKilling k L] in
lemma eq_bot_of_finrank {I : LieIdeal k L} (h : finrank k I = 0) : I = ⊥ := by
  rw [← LieSubmodule.toSubmodule_eq_bot]
  exact Submodule.finrank_eq_zero.1 h

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- A semisimple Lie algebra with a faithful irreducible representation whose dimension is a prime
is simple. -/
theorem isSimple_of_prime (ρ : L →ₗ⁅k⁆ Module.End k V) (hinj : Function.Injective ρ)
    (hirr : Irr ρ) (hV : (finrank k V).Prime) : IsSimple k L := by
  have hVn : Nontrivial V := Module.nontrivial_of_finrank_pos hV.pos
  have hL : Nontrivial L := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    rcases hirr (k ∙ v) fun x u _ => by
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _ with h1 | h1
    · exact hv (Submodule.span_singleton_eq_bot.1 h1)
    · have h2 := finrank_span_singleton (K := k) hv
      rw [h1, finrank_top] at h2
      exact hV.one_lt.ne' h2
  obtain ⟨I, J, hI, hIJ⟩ := exists_atom (k := k) (L := L)
  obtain ⟨p, q, σ, τ, hpq, hσ, hτ, -, -⟩ := exists_factors ρ hinj hirr I J hIJ
  have := isKilling_ideal I
  have := isKilling_ideal J
  have h0 : p * q ≠ 0 := by rw [hpq]; exact hV.pos.ne'
  have h1 := finrank_add_one_le (left_ne_zero_of_mul h0) σ hσ
  have h2 := finrank_add_one_le (right_ne_zero_of_mul h0) τ hτ
  rw [← hpq, Nat.prime_mul_iff] at hV
  rcases hV with ⟨-, hq⟩ | ⟨-, hp⟩
  · have h3 : J = ⊥ := eq_bot_of_finrank (by rw [hq] at h2; omega)
    have h4 := hIJ.sup_eq_top
    rw [h3, sup_bot_eq] at h4
    exact isSimple_of_isAtom_top (h4 ▸ hI)
  · exact absurd (eq_bot_of_finrank (by rw [hp] at h1; omega)) hI.1

/-- The step "`𝔥` is simple" of the proof of Lemma 11.1: a semisimple Lie algebra of dimension 52
with a faithful irreducible representation of dimension 26 is simple. -/
theorem isSimple_of_finrank (ρ : L →ₗ⁅k⁆ Module.End k V) (hinj : Function.Injective ρ)
    (hirr : Irr ρ) (hV : finrank k V = 26) (hL : finrank k L = 52) : IsSimple k L := by
  have hVn : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have hLn : Nontrivial L := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨I, J, hI, hIJ⟩ := exists_atom (k := k) (L := L)
  obtain ⟨p, q, σ, τ, hpq, hσ, hτ, hσ', hτ'⟩ := exists_factors ρ hinj hirr I J hIJ
  have := isKilling_ideal I
  have := isKilling_ideal J
  rw [hV] at hpq
  have h0 : p * q ≠ 0 := by omega
  have h1 := finrank_add_one_le (left_ne_zero_of_mul h0) σ hσ
  have h2 := finrank_add_one_le (right_ne_zero_of_mul h0) τ hτ
  have hd := finrank_add_of_isCompl hIJ
  have hI0 : finrank k I ≠ 0 := fun h => hI.1 (eq_bot_of_finrank h)
  by_cases hJ0 : finrank k J = 0
  · have h4 := hIJ.sup_eq_top
    rw [eq_bot_of_finrank hJ0, sup_bot_eq] at h4
    exact isSimple_of_isAtom_top (h4 ▸ hI)
  exfalso
  have hp : p ∈ Nat.divisors 26 := Nat.mem_divisors.2 ⟨⟨q, hpq.symm⟩, by norm_num⟩
  have hp' : p = 1 ∨ p = 2 ∨ p = 13 ∨ p = 26 := by
    have h5 : Nat.divisors 26 = {1, 2, 13, 26} := by decide +kernel
    rw [h5] at hp
    simpa using hp
  rcases hp' with rfl | rfl | rfl | rfl
  · omega
  · obtain rfl : q = 13 := by omega
    have := isSimple_of_prime τ hτ hτ' (by rw [finrank_fin_fun]; norm_num)
    have := finrank_ne_of_isSimple (k := k) (L := J)
    omega
  · obtain rfl : q = 2 := by omega
    have := isSimple_of_prime σ hσ hσ' (by rw [finrank_fin_fun]; norm_num)
    have := finrank_ne_of_isSimple (k := k) (L := I)
    omega
  · obtain rfl : q = 1 := by omega
    omega

end Simplicity

end F4Rigidity
