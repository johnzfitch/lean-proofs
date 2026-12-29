/-
"Albert 27", Sections 1.5, 2.1 and 4.1: the carrier `(V, q, d)` and its automorphism group.

Everything is stated for an eiconal algebra `(V, B, ⋆)` over `ℝ` (library `EiconalAlgebra`) whose
form is positive definite, whose multiplication operators have trace zero, and whose dimension `n`
is at least 3 (`IsCarrier`). In the notation of the paper `B = q`, `⋆ = *`, `E.c = d`,
`E.C = N|_V`, and `E.J = ℝ1 ⊕ V` is the Jordan algebra. The four carriers of the paper, the
trace-zero parts of `H₃(ℝ)`, `H₃(ℂ)`, `H₃(ℍ)`, `H₃(𝕆)`, are `carrierR`, `carrierC`, `carrierH`,
`carrierO`.

The group `F₄` of the paper is `Aut(J)`. Its action on `V` is the group `Aut E` defined here.
-/
import EiconalAlgebra.AlbertModel
import EiconalAlgebra.Dimensions
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open LinearMap (trace)
open Quaternion

section Defs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The standing hypotheses: a real eiconal algebra with positive definite form, whose
multiplication operators have trace zero, of dimension at least 3. The dimension is then 5, 8, 14
or 26 (`IsCarrier.finrank_mem`). -/
structure IsCarrier (E : EiconalAlgebra ℝ V) : Prop where
  finite : FiniteDimensional ℝ V
  pos : ∀ x, x ≠ 0 → 0 < E.B x x
  trace_zero : ∀ x, trace ℝ V (E.L x) = 0
  three_le : 3 ≤ finrank ℝ V

variable {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

lemma IsCarrier.nonneg (x : V) : 0 ≤ E.B x x := by
  by_cases h : x = 0
  · simp [h]
  · exact (hE.pos x h).le

lemma IsCarrier.eq_zero {x : V} (h : E.B x x = 0) : x = 0 := by
  by_contra hx
  exact (hE.pos x hx).ne' h

lemma IsCarrier.form_pos_iff {x : V} : 0 < E.B x x ↔ x ≠ 0 :=
  ⟨fun h hx => by simp [hx] at h, hE.pos x⟩

lemma IsCarrier.nondeg : E.B.Nondegenerate :=
  ⟨fun x h => hE.eq_zero (h x), fun x h => hE.eq_zero (h x)⟩

lemma IsCarrier.rho [FiniteDimensional ℝ V] : E.rho hE.nondeg = 0 :=
  (rho_eq_zero_iff hE.nondeg).2 hE.trace_zero

lemma IsCarrier.nontrivial : Nontrivial V := by
  have := hE.three_le
  exact Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)

/-- The dimension of a carrier is 5, 8, 14 or 26. -/
theorem IsCarrier.finrank_mem : finrank ℝ V ∈ ({5, 8, 14, 26} : Finset ℕ) := by
  have := hE.finite
  exact dimensions hE.nondeg hE.rho hE.three_le

end Defs

/-! ### Orthonormal bases -/

section ONB

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `b` is an orthonormal basis of `(V, q)`: the basis `e_i` of the index formulas. -/
def IsONB (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) : Prop :=
  ∀ i j, E.B (b i) (b j) = if i = j then 1 else 0

/-- Orthonormal bases exist. -/
lemma IsCarrier.exists_onb (hE : IsCarrier E) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, IsONB E b := by
  have := hE.finite
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := E.B) ⟨fun x y => E.symm x y⟩
  have h : ∀ i, 0 < E.B (v i) (v i) := fun i => hE.pos _ (v.ne_zero i)
  refine ⟨v.isUnitSMul (w := fun i => (√(E.B (v i) (v i)))⁻¹) fun i =>
    (inv_ne_zero (Real.sqrt_ne_zero'.2 (h i))).isUnit, fun i j => ?_⟩
  simp only [Basis.isUnitSMul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (h i).le,
      inv_mul_cancel₀ (h i).ne']
  · rw [ite_eq_right hij, show E.B (v i) (v j) = 0 from hv hij, mul_zero, mul_zero]

variable {b : Basis ι ℝ V} (hb : IsONB E b)

include hb

omit [Fintype ι] in
lemma IsONB.repr_apply (x : V) (i : ι) : b.repr x i = E.B x (b i) := by
  have h : b.coord i = E.B.flip (b i) := b.ext fun j => by
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    exact (hb j i).symm
  exact LinearMap.congr_fun h x

omit [Fintype ι] in
lemma IsONB.nondeg : E.B.Nondegenerate := by
  have key : ∀ x, (∀ y, E.B x y = 0) → x = 0 := fun x h =>
    b.ext_elem fun i => by rw [hb.repr_apply, h, map_zero, Finsupp.zero_apply]
  exact ⟨key, fun x h => key x fun y => by rw [E.symm]; exact h y⟩

omit [Fintype ι] in
lemma IsONB.dualBasis [Finite ι] (hB : E.B.Nondegenerate) : E.B.dualBasis hB b = b := by
  refine Basis.eq_of_apply_eq fun i => eq_of_form hB fun z => ?_
  have : E.B (E.B.dualBasis hB b i) = E.B (b i) := b.ext fun j => by
    rw [LinearMap.BilinForm.apply_dualBasis_left, hb]
    simp only [eq_comm]
  rw [this]

/-- `x = Σ q(x, e_i) e_i`. -/
lemma IsONB.sum_form (x : V) : ∑ i, E.B x (b i) • b i = x := by
  have h := sum_left' hb.nondeg b LinearMap.id x
  simpa only [hb.dualBasis, LinearMap.id_apply] using h

/-- The trace in an orthonormal basis. -/
lemma IsONB.trace (T : Module.End ℝ V) : trace ℝ V T = ∑ i, E.B (T (b i)) (b i) := by
  have h := trace_eq_sum hb.nondeg b T
  rwa [hb.dualBasis] at h

/-- Moving a map across a contraction. -/
lemma IsONB.sum_adj {W : Type*} [AddCommGroup W] [Module ℝ W] {A A' : Module.End ℝ V}
    (h : ∀ x y, E.B (A x) y = E.B x (A' y)) (f : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    ∑ i, f (A (b i)) (b i) = ∑ i, f (b i) (A' (b i)) := by
  have h := MetricAlgebra.sum_adj hb.nondeg b h f
  rwa [hb.dualBasis] at h

end ONB

/-! ### The four carriers -/

section Models

variable {C : Type*} [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C] [Nontrivial C]

omit [FiniteDimensional ℝ C] [Nontrivial C] in
lemma hermForm_pos (S : SymComp ℝ C) (hS : ∀ x, x ≠ 0 → 0 < S.n x x) (x : ℝ × ℝ × C × C × C)
    (hx : x ≠ 0) : 0 < (hermModel S).B x x := by
  have h0 : ∀ y, 0 ≤ S.n y y := fun y => by
    by_cases h : y = 0
    · simp [h]
    · exact (hS y h).le
  have hz : ∀ y, S.n y y = 0 → y = 0 := fun y h => by
    by_contra hy; exact (hS y hy).ne' h
  change 0 < hermForm S x x
  obtain ⟨a, b, x1, x2, x3⟩ := x
  rw [hermForm_apply]
  have h1 := h0 x1
  have h2 := h0 x2
  have h3 := h0 x3
  refine lt_of_le_of_ne (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)])
    fun h => hx ?_
  simp only at h
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)]
  have e1 := hz x1 (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)])
  have e2 := hz x2 (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)])
  have e3 := hz x3 (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)])
  subst ha hb e1 e2 e3
  rfl

/-- The model on the hermitian `3 × 3` matrices of trace zero is a carrier when the norm of the
composition algebra is positive definite. -/
theorem isCarrier_hermModel (S : SymComp ℝ C) (hS : ∀ x, x ≠ 0 → 0 < S.n x x) :
    IsCarrier (hermModel S) := by
  have hn : S.n.Nondegenerate :=
    ⟨fun x h => by by_contra hx; exact (hS x hx).ne' (h x),
      fun x h => by by_contra hx; exact (hS x hx).ne' (h x)⟩
  refine ⟨inferInstance, hermForm_pos S hS,
    (rho_eq_zero_iff (hermModel_nondegenerate S hn)).1 (hermModel_rho S hn), ?_⟩
  rw [finrank_hermModel]
  have : 0 < finrank ℝ C := Module.finrank_pos
  omega

end Models

lemma quatForm_pos (x : ℍ[ℝ]) (hx : x ≠ 0) : 0 < quatForm ℝ x x := by
  rw [quatForm_apply]
  have h0 : 0 ≤ x.re * x.re + x.imI * x.imI + x.imJ * x.imJ + x.imK * x.imK := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  refine lt_of_le_of_ne h0 fun h => hx ?_
  ext <;> simp <;> nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]

lemma octForm_pos (x : Oct ℝ) (hx : x ≠ 0) : 0 < Oct.form ℝ x x := by
  rw [Oct.form_apply]
  by_cases h1 : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h2 => hx (Oct.ext h1 h2)
    rw [h1]; simpa using quatForm_pos _ h2
  · have h2 := quatForm_pos _ h1
    by_cases h3 : x.2 = 0
    · rw [h3]; simpa using h2
    · linarith [quatForm_pos _ h3]

/-- The space of `(H₃(ℝ))₀`: the coordinates are two diagonal entries and three off-diagonal
entries. -/
abbrev VR : Type := ℝ × ℝ × ℝ × ℝ × ℝ
/-- The space of `(H₃(ℂ))₀`, with `ℂ` written as `ℝ × ℝ`. -/
abbrev VC : Type := ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)
/-- The space of `(H₃(ℍ))₀`. -/
abbrev VH : Type := ℝ × ℝ × ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]
/-- The space of `(H₃(𝕆))₀`, the paper's `V = J₀`. -/
abbrev VO : Type := ℝ × ℝ × Oct ℝ × Oct ℝ × Oct ℝ

/-- The carrier `(H₃(ℝ))₀`. By `equivR` (`Matrices.lean`) the Jordan algebra `carrierR.J`
is the algebra of the symmetric real `3 × 3` matrices. -/
noncomputable def carrierR : EiconalAlgebra ℝ VR := hermModel (compOne ℝ)
/-- The carrier `(H₃(ℂ))₀`. By `equivC` the Jordan algebra `carrierC.J` is the algebra of the
Hermitian complex `3 × 3` matrices. -/
noncomputable def carrierC : EiconalAlgebra ℝ VC := hermModel (compTwo ℝ)
/-- The carrier `(H₃(ℍ))₀`. By `equivH` the Jordan algebra `carrierH.J` is the algebra of the
Hermitian quaternionic `3 × 3` matrices. -/
noncomputable def carrierH : EiconalAlgebra ℝ VH := hermModel (compFour ℝ)
/-- The Albert carrier `V = (H₃(𝕆))₀`. By `EiconalAlgebra.albertModelEquiv` the Jordan algebra
`carrierO.J` is the algebra `Herm3 ℝ` of hermitian `3 × 3` matrices over the octonions. -/
noncomputable def carrierO : EiconalAlgebra ℝ VO := albertModel ℝ

theorem isCarrier_R : IsCarrier carrierR :=
  isCarrier_hermModel _ fun x hx => by
    change 0 < x * x
    exact mul_self_pos.2 hx

theorem isCarrier_C : IsCarrier carrierC :=
  isCarrier_hermModel _ fun x hx => by
    change 0 < x.1 * x.1 + x.2 * x.2
    refine lt_of_le_of_ne (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]) fun h => hx ?_
    ext <;> simp <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

theorem isCarrier_H : IsCarrier carrierH := isCarrier_hermModel _ quatForm_pos

theorem isCarrier_O : IsCarrier carrierO := isCarrier_hermModel (compEight ℝ) octForm_pos

theorem finrank_VR : finrank ℝ VR = 5 := by simp
theorem finrank_VC : finrank ℝ VC = 8 := by simp
theorem finrank_VH : finrank ℝ VH = 14 := by simp [Quaternion.finrank_eq_four]
theorem finrank_VO : finrank ℝ VO = 26 := finrank_albertModel ℝ

/-! ### Automorphisms -/

section Groups

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The automorphism group of `(V, q, *)`. By `jautEquiv` it is the automorphism group of the Jordan
algebra `J = k1 ⊕ V`, acting on `V`; for `carrierO` this is the paper's `F₄`. -/
def Aut (E : EiconalAlgebra k V) : Subgroup (V ≃ₗ[k] V) where
  carrier := {g | (∀ x y, E.B (g x) (g y) = E.B x y) ∧ ∀ x y, g (E.mul x y) = E.mul (g x) (g y)}
  mul_mem' {g h} hg hh := ⟨fun x y => (hg.1 _ _).trans (hh.1 _ _), fun x y => by
    change g (h _) = _
    rw [hh.2, hg.2]; rfl⟩
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  inv_mem' {g} hg := ⟨fun x y => by
      conv_rhs => rw [← g.apply_symm_apply x, ← g.apply_symm_apply y, hg.1]
      rfl,
    fun x y => g.injective (by
      change g (g.symm _) = g (E.mul (g.symm x) (g.symm y))
      rw [hg.2, g.apply_symm_apply, g.apply_symm_apply, g.apply_symm_apply])⟩

variable {E : EiconalAlgebra k V}

lemma mem_Aut {g : V ≃ₗ[k] V} : g ∈ Aut E ↔
    (∀ x y, E.B (g x) (g y) = E.B x y) ∧ ∀ x y, g (E.mul x y) = E.mul (g x) (g y) := Iff.rfl

lemma Aut.form {g : V ≃ₗ[k] V} (hg : g ∈ Aut E) (x y : V) : E.B (g x) (g y) = E.B x y :=
  hg.1 x y

lemma Aut.map_mul {g : V ≃ₗ[k] V} (hg : g ∈ Aut E) (x y : V) :
    g (E.mul x y) = E.mul (g x) (g y) := hg.2 x y

lemma Aut.tensor {g : V ≃ₗ[k] V} (hg : g ∈ Aut E) (x y z : V) :
    E.c (g x) (g y) (g z) = E.c x y z := by
  rw [MetricAlgebra.c, ← Aut.map_mul hg, Aut.form hg]; rfl

lemma Aut.cubic {g : V ≃ₗ[k] V} (hg : g ∈ Aut E) (x : V) : E.C (g x) = E.C x := by
  rw [MetricAlgebra.C, Aut.tensor hg]; rfl

lemma Aut.isIdem {g : V ≃ₗ[k] V} (hg : g ∈ Aut E) {w : V} (hw : IsIdem E w) : IsIdem E (g w) :=
  ⟨fun h => hw.1 (g.injective (by rw [h, map_zero])), by rw [← Aut.map_mul hg, hw.2]⟩

/-- The image of a frame under an automorphism. -/
def Aut.frame {g : V ≃ₗ[k] V} (hg : g ∈ Aut E) (f : Frame E) : Frame E :=
  ⟨g f.a, g f.b, g f.c, Aut.isIdem hg f.ha, Aut.isIdem hg f.hb, Aut.isIdem hg f.hc, by
    rw [← map_add, ← map_add, f.sum, map_zero]⟩

/-- An automorphism commutes with the inner derivations in the sense `g D_{x,y} = D_{gx,gy} g`. -/
lemma Aut.delta {g : V ≃ₗ[k] V} (hg : g ∈ Aut E) (x y z : V) :
    g (E.delta x y z) = E.delta (g x) (g y) (g z) := by
  simp only [delta_apply, map_add, map_sub, map_smul, Aut.map_mul hg, Aut.form hg]

/-- The automorphism group of the Jordan algebra `J`. -/
def JAut (E : EiconalAlgebra k V) : Subgroup (E.J ≃ₗ[k] E.J) where
  carrier := {φ | ∀ z w, φ (z * w) = φ z * φ w}
  mul_mem' {g h} hg hh z w := by
    change g (h _) = _
    rw [hh, hg]; rfl
  one_mem' _ _ := rfl
  inv_mem' {g} hg z w := g.injective (by
    change g (g.symm _) = g (g.symm z * g.symm w)
    rw [hg, g.apply_symm_apply, g.apply_symm_apply, g.apply_symm_apply])

/-- The stabilizer of the cubic tensor `d` in the orthogonal group `O(V, q)`. -/
def tensorStab (E : EiconalAlgebra k V) : Subgroup (V ≃ₗ[k] V) where
  carrier := {g | (∀ x y, E.B (g x) (g y) = E.B x y) ∧
    ∀ x y z, E.c (g x) (g y) (g z) = E.c x y z}
  mul_mem' {g h} hg hh := ⟨fun x y => (hg.1 _ _).trans (hh.1 _ _),
    fun x y z => (hg.2 _ _ _).trans (hh.2 _ _ _)⟩
  one_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  inv_mem' {g} hg := ⟨fun x y => by
      conv_rhs => rw [← g.apply_symm_apply x, ← g.apply_symm_apply y, hg.1]
      rfl,
    fun x y z => by
      conv_rhs => rw [← g.apply_symm_apply x, ← g.apply_symm_apply y, ← g.apply_symm_apply z, hg.2]
      rfl⟩

lemma mem_tensorStab {g : V ≃ₗ[k] V} : g ∈ tensorStab E ↔ (∀ x y, E.B (g x) (g y) = E.B x y) ∧
    ∀ x y z, E.c (g x) (g y) (g z) = E.c x y z := Iff.rfl

end Groups

end Albert27
