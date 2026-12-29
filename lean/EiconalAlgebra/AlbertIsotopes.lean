/-
"Eiconal Algebras in Dimension Twenty-Six", Theorem 13.1 (iii) and Corollary 13.2: the base points
of the norm of an Albert algebra `J = ke ⊕ V` of dimension 27. Theorem 13.1 starts from a cubic form
with a stabilizer of dimension 78 and shows that it is the norm of an Albert algebra. That part is
proved in the library `BareCubic`. Here the cubic form is the norm `N` of an Albert algebra, and the
file proves

* if `dim V' = 26` and the norm of `J' = ke ⊕ V'` is similar to `N`, then `J'` is an Albert algebra
  (`isAlbert_of_similar`),
* every `e` with `N(e) ≠ 0` is the unit of a Jordan algebra on `J` with the norm `N/N(e)`; it is an
  Albert algebra and isotopic to `J` (`basepoint_isAlbert`),
* over an algebraically closed field the linear bijections that preserve `N` act transitively on
  `{N = c}` for every `c ≠ 0` (`exists_isometry`). The paper cites this in Step 4 of the proof.

Proof. Similar norms have stabilizers of the same dimension. By `finrank_normStab` it is
`26 + dim Der(J)`, which is 78 for an Albert algebra and 326 otherwise. The algebra with the unit
`e` is the isotope at `e⁻¹ = N(e)⁻¹ e^#`. Over an algebraically closed field two Albert algebras are
isomorphic, and an isomorphism of the algebras with the units `e` and `e'` preserves the norms.
-/
import EiconalAlgebra.Isotopy
import EiconalAlgebra.Constructors

namespace EiconalAlgebra

open Module (finrank)

universe u v w

variable {k : Type u} [Field k] [CharZero k] {V : Type v} [AddCommGroup V] [Module k V]
  {V' : Type w} [AddCommGroup V'] [Module k V'] {E : EiconalAlgebra k V} {E' : EiconalAlgebra k V'}

/-- A linear map that multiplies the norm by `ν` multiplies `N(z; w)` by `ν`. -/
private lemma dnorm_of_similar (f : E.J ≃ₗ[k] E'.J) {ν : k}
    (h : ∀ x, E'.norm (f x) = ν * E.norm x) (z w : E.J) :
    E'.cubicNorm.dnorm (f z) (f w) = ν * E.cubicNorm.dnorm z w := by
  have h1 : ∀ x, E'.cubicNorm.norm (f x) = ν * E.cubicNorm.norm x := fun x =>
    (E'.cubicData_norm _).trans ((h x).trans (by rw [← E.cubicData_norm]; rfl))
  have a1 := E.cubicNorm.norm_add_smul z w 1
  have a2 := E.cubicNorm.norm_add_smul z w (-1)
  have b1 := E'.cubicNorm.norm_add_smul (f z) (f w) 1
  have b2 := E'.cubicNorm.norm_add_smul (f z) (f w) (-1)
  rw [← map_smul, ← map_add, h1, h1, h1] at b1 b2
  refine mul_left_cancel₀ (two_ne_zero (α := k)) ?_
  linear_combination b2 - b1 + ν * a1 - ν * a2

/-- Similar norms have infinitesimal stabilizers of the same dimension. -/
theorem finrank_normStab_of_similar (f : E.J ≃ₗ[k] E'.J) {ν : k} (hν : ν ≠ 0)
    (h : ∀ x, E'.norm (f x) = ν * E.norm x) :
    finrank k (normStab E') = finrank k (normStab E) := by
  have h1 : normStab E' = (normStab E).map (f.conj : Module.End k E.J →ₗ[k] Module.End k E'.J) := by
    ext Y
    rw [Submodule.mem_map_equiv]
    have h2 : ∀ z, E'.cubicNorm.dnorm (f z) (Y (f z)) =
        ν * E.cubicNorm.dnorm z (f.conj.symm Y z) := fun z => by
      rw [← dnorm_of_similar f h]
      exact congrArg _ (f.apply_symm_apply _).symm
    constructor
    · intro hY z
      have h3 := hY (f z)
      rw [h2] at h3
      exact (mul_eq_zero.1 h3).resolve_left hν
    · intro hY z'
      obtain ⟨z, rfl⟩ := f.surjective z'
      rw [h2, hY z, mul_zero]
  rw [h1, LinearEquiv.finrank_map_eq]

variable [FiniteDimensional k V]

/-- Let `J = ke ⊕ V` be an Albert algebra of dimension 27 and `J' = ke ⊕ V'` the algebra of a
nondegenerate eiconal algebra. If a linear bijection carries the norm of `J` to a nonzero multiple
of the norm of `J'`, then `J'` is an Albert algebra. -/
theorem isAlbert_of_similar [FiniteDimensional k V'] (hB : E.B.Nondegenerate)
    (hB' : E'.B.Nondegenerate) (hn : finrank k V = 26) (ha : IsAlbert k E.J)
    (f : E.J ≃ₗ[k] E'.J) {ν : k} (hν : ν ≠ 0) (h : ∀ x, E'.norm (f x) = ν * E.norm x) :
    IsAlbert k E'.J := by
  have hn' : finrank k V' = 26 := by
    have h1 := f.finrank_eq
    rw [J.finrank_eq, J.finrank_eq] at h1
    omega
  have h1 := finrank_normStab_of_similar f hν h
  rw [finrank_normStab hB (by omega), finrank_normStab hB' (by omega), hn, hn',
    (finrank_Der_cases hB hn).1 ((isAlbert_iff_rho hB hn).1 ha)] at h1
  refine (isAlbert_iff_rho hB' hn').2 ?_
  by_contra hr
  rw [(finrank_Der_cases hB' hn').2 hr] at h1
  omega

omit [FiniteDimensional k V] in
/-- Every point `e` with `N(e) ≠ 0` is the base point of a cubic norm structure with the norm
`N/N(e)`, for every nondegenerate eiconal algebra. -/
private lemma exists_basepoint (hB : E.B.Nondegenerate) {e : E.J} (he : E.norm e ≠ 0) :
    ∃ D : CubicNorm k E.J, (∀ x, D.norm x = E.norm x / E.norm e) ∧ D.e = e ∧ D.T.Nondegenerate := by
  have hT := cubicNorm_nondegenerate hB
  have hN : ∀ x, E.cubicNorm.norm x = E.norm x := E.cubicData_norm
  have hu : E.cubicNorm.norm ((E.norm e)⁻¹ • E.cubicNorm.sharp e) = (E.norm e)⁻¹ := by
    rw [CubicNorm.norm_smul, CubicNorm.norm_sharp, hN]
    field_simp
  have hu0 : E.cubicNorm.norm ((E.norm e)⁻¹ • E.cubicNorm.sharp e) ≠ 0 := by
    rw [hu]; exact inv_ne_zero he
  refine ⟨E.cubicNorm.isotope hT _ hu0, fun x => ?_, ?_, CubicNorm.isotope_nondegenerate hT _ hu0⟩
  · rw [CubicNorm.isotope_norm, hu, hN, div_eq_inv_mul]
  · rw [CubicNorm.isotope_e, hu, inv_inv, CubicNorm.sharp_smul, E.cubicNorm.sharp_sharp, hN,
      smul_smul, smul_smul]
    have h1 : E.norm e * (E.norm e)⁻¹ ^ 2 * E.norm e = 1 := by field_simp
    rw [h1, one_smul]

/-- The Jordan algebra of a cubic norm structure with a norm similar to that of an Albert algebra is
an Albert algebra. -/
private lemma isAlbert_toEiconal (hB : E.B.Nondegenerate) (hn : finrank k V = 26)
    (ha : IsAlbert k E.J) {D : CubicNorm k E.J} (hD : D.T.Nondegenerate) {ν : k} (hν : ν ≠ 0)
    (h : ∀ x, D.norm x = ν * E.norm x) :
    IsAlbert k D.toEiconal.J ∧ IsIsotopic k E.J D.toEiconal.J := by
  have hB' := D.toEiconal_nondegenerate hD
  have h1 : ∀ x, D.toEiconal.norm (D.unitizationEquiv.symm x) = ν * E.norm x := fun x => by
    rw [← D.unitizationEquiv_norm, D.unitizationEquiv.apply_symm_apply, h]
  exact ⟨isAlbert_of_similar hB hB' hn ha _ hν h1,
    (recovery hB hB' (by omega)).2.2 ⟨_, ν, hν, h1⟩⟩

/-- Theorem 13.1 (iii), for the norm `N` of an Albert algebra `J = ke₀ ⊕ V` of dimension 27 over a
field of characteristic zero: for every `e` with `N(e) ≠ 0` the space `J` has a cubic norm structure
`D` with base point `e` and norm `N/N(e)`. Its product (1) is determined by these two conditions,
and `J` with this product is an Albert algebra, isotopic to the given one. The trace-zero space
`D.toEiconal` and the isomorphism of its unitization with `J` are those of Theorem 3.1. -/
theorem basepoint_isAlbert (hB : E.B.Nondegenerate) (hn : finrank k V = 26) (ha : IsAlbert k E.J)
    {e : E.J} (he : E.norm e ≠ 0) :
    ∃ D : CubicNorm k E.J, ((∀ x, D.norm x = E.norm x / E.norm e) ∧ D.e = e) ∧
      (∀ D' : CubicNorm k E.J, (∀ x, D'.norm x = E.norm x / E.norm e) → D'.e = e →
        ∀ x y, D'.prod x y = D.prod x y) ∧
      (D.unitizationEquiv 1 = e ∧ ∀ z w, D.unitizationEquiv (z * w) =
        D.prod (D.unitizationEquiv z) (D.unitizationEquiv w)) ∧
      IsAlbert k D.toEiconal.J ∧ IsIsotopic k E.J D.toEiconal.J := by
  obtain ⟨D, h1, h2, h3⟩ := exists_basepoint hB he
  refine ⟨D, ⟨h1, h2⟩, fun D' h5 h6 x y => ?_,
    ⟨D.unitizationEquiv_one.trans h2, D.unitizationEquiv_mul⟩,
    isAlbert_toEiconal hB hn ha h3 (inv_ne_zero he) fun x => by rw [h1, div_eq_inv_mul]⟩
  exact CubicNorm.prod_of_norm (D := D') (D' := D) (LinearEquiv.refl k E.J)
    (fun x => (h1 x).trans (h5 x).symm) (h6.trans h2.symm) h3 x y

/-- Step 4 of the proof of Theorem 13.1: over an algebraically closed field of characteristic zero
the group of the linear bijections of an Albert algebra `J` of dimension 27 that preserve the norm
acts transitively on the elements of norm `c`, for every `c ≠ 0`. -/
theorem exists_isometry [IsAlgClosed k] (hB : E.B.Nondegenerate) (hn : finrank k V = 26)
    (ha : IsAlbert k E.J) {e e' : E.J} (he : E.norm e ≠ 0) (h : E.norm e' = E.norm e) :
    ∃ f : E.J ≃ₗ[k] E.J, (∀ x, E.norm (f x) = E.norm x) ∧ f e = e' := by
  have he' : E.norm e' ≠ 0 := by rwa [h]
  obtain ⟨D, h1, h2, h3⟩ := exists_basepoint hB he
  obtain ⟨D', h1', h2', h3'⟩ := exists_basepoint hB he'
  have hD := D.toEiconal_nondegenerate h3
  have hD' := D'.toEiconal_nondegenerate h3'
  have a1 := (isAlbert_toEiconal hB hn ha h3 (inv_ne_zero he) fun x => by
    rw [h1, div_eq_inv_mul]).1
  have a1' := (isAlbert_toEiconal hB hn ha h3' (inv_ne_zero he') fun x => by
    rw [h1', div_eq_inv_mul]).1
  have d : ∀ D : CubicNorm k E.J, finrank k D.V₀ = 26 := fun D => by
    have h4 := D.unitizationEquiv.finrank_eq
    rw [J.finrank_eq, J.finrank_eq] at h4
    omega
  obtain ⟨g, g1, g2⟩ := (recovery hD hD' (by rw [d]; omega)).1.1
    (albert_unique_of_isAlgClosed hD hD' (d D) (d D') a1 a1')
  refine ⟨(D.unitizationEquiv.symm.trans g).trans D'.unitizationEquiv, fun x => ?_, ?_⟩
  · have h5 : D'.norm (D'.unitizationEquiv (g (D.unitizationEquiv.symm x))) = D.norm x := by
      rw [D'.unitizationEquiv_norm, g1, ← D.unitizationEquiv_norm,
        D.unitizationEquiv.apply_symm_apply]
    rw [h1, h1', h] at h5
    exact (div_left_inj' he).1 h5
  · have h5 : D.unitizationEquiv.symm e = 1 := by
      rw [LinearEquiv.symm_apply_eq, D.unitizationEquiv_one, h2]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h5, g2, D'.unitizationEquiv_one, h2']

end EiconalAlgebra
