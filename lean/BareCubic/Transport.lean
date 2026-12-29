/-
Section 13 of "Eiconal Algebras in Dimension Twenty-Six": cubic forms and their stabilizers under
linear bijections, and cubic norm structures from a form with a stabilizer of dimension 78.

A cubic form `N(x) = F(x,x,x)` is given by its symmetric trilinear form `F`, which it determines
(`trilinear_eq`). The stabilizer `𝔥_N` is `F4Rigidity.cubicStab F`. A linear bijection that carries
one cubic form to another one carries the stabilizers onto each other.

Let `D` be a cubic norm structure of dimension 27 with nondegenerate bilinear trace. The stabilizer
of its norm has the dimension `26 + dim Der`, so it has dimension 78 if and only if `dim Der = 52`,
and then the algebra is an Albert algebra (`isAlbert_of_finrank`).
-/
import EiconalAlgebra.AlbertIsotopes
import F4Rigidity.BareCubic

namespace BareCubic

open Module EiconalAlgebra F4Rigidity

attribute [local instance 100] LieRing.ofAssociativeRing

section Forms

variable {k W W' : Type*} [Field k] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- Polarization of a cubic form. -/
lemma polar_eq {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} (h12 : ∀ x y z, F x y z = F y x z)
    (h23 : ∀ x y z, F x y z = F x z y) (x y z : W) :
    6 * F x y z = F (x + y + z) (x + y + z) (x + y + z) - F (x + y) (x + y) (x + y) -
      F (y + z) (y + z) (y + z) - F (x + z) (x + z) (x + z) + F x x x + F y y y + F z z z := by
  have r : ∀ x y, F y x x = F x x y := fun x y => by rw [h12, h23]
  have r' : ∀ x y, F x y x = F x x y := fun x y => h23 _ _ _
  have s1 : F x z y = F x y z := h23 _ _ _
  have s2 : F y x z = F x y z := h12 _ _ _
  have s3 : F y z x = F x y z := by rw [h23, h12]
  have s4 : F z x y = F x y z := by rw [h12, h23]
  have s5 : F z y x = F x y z := by rw [h23, h12, h23]
  simp only [map_add, LinearMap.add_apply, s1, s2, s3, s4, s5, r, r']
  ring

/-- A symmetric trilinear form is determined by its cubic form. -/
theorem trilinear_eq [NeZero (6 : k)] {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k}
    {F' : W' →ₗ[k] W' →ₗ[k] W' →ₗ[k] k} (h12 : ∀ x y z, F x y z = F y x z)
    (h23 : ∀ x y z, F x y z = F x z y) (h12' : ∀ x y z, F' x y z = F' y x z)
    (h23' : ∀ x y z, F' x y z = F' x z y) (g : W →ₗ[k] W') {a : k}
    (h : ∀ x, F' (g x) (g x) (g x) = a * F x x x) (x y z : W) :
    F' (g x) (g y) (g z) = a * F x y z := by
  have h6 : (6 : k) ≠ 0 := NeZero.ne _
  refine mul_left_cancel₀ h6 ?_
  rw [polar_eq h12' h23', ← map_add, ← map_add, ← map_add, ← map_add, h, h, h, h, h, h, h]
  linear_combination -a * polar_eq h12 h23 x y z

/-- A nonzero cubic form has a nonzero value. -/
theorem exists_ne_zero [NeZero (6 : k)] {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k}
    (h12 : ∀ x y z, F x y z = F y x z) (h23 : ∀ x y z, F x y z = F x z y) (hF : F ≠ 0) :
    ∃ e, F e e e ≠ 0 := by
  by_contra! h
  refine hF (LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_)
  have h1 := trilinear_eq (a := 0) h12 h23 h12 h23 LinearMap.id
    (fun x => by rw [zero_mul]; exact h x) x y z
  rw [zero_mul] at h1
  exact h1

/-- The stabilizer of a nonzero cubic form contains no nonzero scalar. -/
lemma scalar_eq_zero_of_mem [CharZero k] {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} (hF : F ≠ 0) {a : k}
    (ha : a • (1 : Module.End k W) ∈ cubicStab F) : a = 0 := by
  by_contra h0
  refine hF (LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_)
  have h1 := ha x y z
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul] at h1
  have h2 : 3 * a * F x y z = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero (by norm_num) h0)

/-- A linear bijection that carries `F` to a nonzero multiple of `F'` carries the stabilizers onto
each other. -/
theorem mem_cubicStab_conj {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} {F' : W' →ₗ[k] W' →ₗ[k] W' →ₗ[k] k}
    (g : W ≃ₗ[k] W') {a : k} (ha : a ≠ 0) (h : ∀ x y z, F' (g x) (g y) (g z) = a * F x y z)
    (X : Module.End k W) : X ∈ cubicStab F ↔ g.conj X ∈ cubicStab F' := by
  have h1 : ∀ x, g.conj X (g x) = g (X x) := fun x => by
    rw [LinearEquiv.conj_apply_apply, g.symm_apply_apply]
  constructor
  · intro hX x' y' z'
    obtain ⟨x, rfl⟩ := g.surjective x'
    obtain ⟨y, rfl⟩ := g.surjective y'
    obtain ⟨z, rfl⟩ := g.surjective z'
    rw [h1, h1, h1, h, h, h, ← mul_add, ← mul_add, hX x y z, mul_zero]
  · intro hX x y z
    have h2 := hX (g x) (g y) (g z)
    rw [h1, h1, h1, h, h, h, ← mul_add, ← mul_add] at h2
    exact (mul_eq_zero.1 h2).resolve_left ha

/-- Two stabilizers that correspond under a linear bijection are isomorphic Lie algebras. -/
theorem nonempty_lieEquiv {h : LieSubalgebra k (Module.End k W)}
    {h' : LieSubalgebra k (Module.End k W')} (g : W ≃ₗ[k] W')
    (H : ∀ X, X ∈ h ↔ g.conj X ∈ h') : Nonempty (h ≃ₗ⁅k⁆ h') :=
  ⟨{ toFun := fun X => ⟨g.conj X, (H X).1 X.2⟩
     map_add' := fun X Y => Subtype.ext (map_add g.conj _ _)
     map_smul' := fun a X => Subtype.ext (map_smul g.conj a _)
     map_lie' := fun {X Y} => Subtype.ext (LinearMap.ext fun w => by
       change g.conj ((X : Module.End k W) * Y - Y * X) w =
         (g.conj X * g.conj Y - g.conj Y * g.conj X) w
       simp [LinearEquiv.conj_apply])
     invFun := fun Y => ⟨g.conj.symm Y, (H _).2 (by rw [LinearEquiv.apply_symm_apply]; exact Y.2)⟩
     left_inv := fun X => Subtype.ext (g.conj.symm_apply_apply _)
     right_inv := fun Y => Subtype.ext (g.conj.apply_symm_apply _) }⟩

lemma finrank_cubicStab_conj {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} {F' : W' →ₗ[k] W' →ₗ[k] W' →ₗ[k] k}
    (g : W ≃ₗ[k] W') {a : k} (ha : a ≠ 0) (h : ∀ x y z, F' (g x) (g y) (g z) = a * F x y z) :
    finrank k (cubicStab F) = finrank k (cubicStab F') := by
  obtain ⟨f⟩ := nonempty_lieEquiv g (mem_cubicStab_conj g ha h)
  exact f.toLinearEquiv.finrank_eq

/-- Irreducibility is carried along by a linear bijection. -/
lemma ActsIrr.conj {h : LieSubalgebra k (Module.End k W)} {h' : LieSubalgebra k (Module.End k W')}
    (hirr : ActsIrr h) (g : W ≃ₗ[k] W') (H : ∀ X, X ∈ h ↔ g.conj X ∈ h') : ActsIrr h' := by
  intro U hU
  have h1 := hirr (U.comap g.toLinearMap) fun X hX u hu => by
    have h2 := hU _ ((H X).1 hX) (g u) hu
    rwa [LinearEquiv.conj_apply_apply, g.symm_apply_apply] at h2
  rcases h1 with h1 | h1
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun u hu => ?_)
    have h2 : g.symm u ∈ U.comap g.toLinearMap := by
      change g (g.symm u) ∈ U
      rwa [g.apply_symm_apply]
    rw [h1, Submodule.mem_bot] at h2
    rw [← g.apply_symm_apply u, h2, map_zero]
  · refine Or.inr (eq_top_iff.2 fun u _ => ?_)
    have h2 : g.symm u ∈ U.comap g.toLinearMap := by rw [h1]; trivial
    have h3 : g (g.symm u) ∈ U := h2
    rwa [g.apply_symm_apply] at h3

end Forms

section Norms

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

/-- The stabilizer `normStab` of the norm of `J = ke ⊕ V` is the stabilizer of its trilinear
form. -/
lemma mem_normStab_iff {E : EiconalAlgebra k V} {X : Module.End k E.J} :
    X ∈ normStab E ↔ X ∈ cubicStab E.cubicNorm.n := by
  rw [mem_cubicStab_iff E.cubicNorm.n_swap E.cubicNorm.n_swap']
  refine forall_congr' fun z => ?_
  rw [CubicData.dnorm, mul_eq_zero, or_iff_right (three_ne (k := k))]

lemma finrank_cubicStab_eq (E : EiconalAlgebra k V) :
    finrank k (cubicStab E.cubicNorm.n) = finrank k (normStab E) := by
  have h : (cubicStab E.cubicNorm.n).toSubmodule = normStab E := by
    ext X
    exact mem_normStab_iff.symm
  rw [← h]
  rfl

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- The trilinear form of the unitization of the trace-zero space of `D` is that of `D`. -/
lemma unitization_n (D : CubicNorm k W) (x y z : D.toEiconal.J) :
    D.n (D.unitizationEquiv x) (D.unitizationEquiv y) (D.unitizationEquiv z) =
      1 * D.toEiconal.cubicNorm.n x y z := by
  refine trilinear_eq D.toEiconal.cubicNorm.n_swap D.toEiconal.cubicNorm.n_swap' D.n_swap D.n_swap'
    D.unitizationEquiv.toLinearMap (fun x => ?_) x y z
  rw [one_mul]
  exact (D.unitizationEquiv_norm x).trans (D.toEiconal.cubicData_norm x).symm

/-- A cubic norm structure of dimension 27 with nondegenerate bilinear trace, for which the
stabilizer of the norm has dimension 78, is an Albert algebra. -/
theorem isAlbert_of_finrank [FiniteDimensional k W] (D : CubicNorm k W) (hD : D.T.Nondegenerate)
    (hW : finrank k W = 27) (hd : finrank k (cubicStab D.n) = 78) :
    finrank k D.V₀ = 26 ∧ IsAlbert k D.toEiconal.J := by
  have hB := D.toEiconal_nondegenerate hD
  have h1 : finrank k D.V₀ = 26 := by
    have h2 := D.unitizationEquiv.finrank_eq
    rw [J.finrank_eq, hW] at h2
    omega
  refine ⟨h1, (isAlbert_iff_rho hB h1).2 ?_⟩
  have h3 := finrank_cubicStab_conj D.unitizationEquiv one_ne_zero (unitization_n D)
  rw [finrank_cubicStab_eq, finrank_normStab hB (by omega), h1, hd] at h3
  by_contra h0
  have h4 := (finrank_Der_cases hB h1).2 h0
  omega

end Norms

end BareCubic
