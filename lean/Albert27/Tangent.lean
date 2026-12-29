/-
"Albert 27", Sections 4 to 7: the infinitesimal action of the automorphism group.

The Lie algebra of derivations of `J` acts on `V`; by `EiconalAlgebra.derEquiv` its image is
`E.kerDefect`, the skew operators that kill the cubic tensor. The tangent space at `x` of the orbit
of `Aut(J)` is taken to be `Der(J) x = {A x}`. At an idempotent vector `w` it is the Peirce space
`V_½(w)`, at a vector with three different eigenvalues it is `V₁₂ ⊕ V₂₃ ⊕ V₃₁`, and the derivations
that fix a frame form a space of dimension `dim Der(J) - (n - 2)`.
-/
import Albert27.Spectral
import EiconalAlgebra.Spectral

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

section Field

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {E : EiconalAlgebra k V}

/-- An element of `ker D_c` is a derivation of the product of `V`. -/
lemma der_mul (hB : E.B.Nondegenerate) {A : Module.End k V} (hA : A ∈ E.kerDefect) (x y : V) :
    A (E.mul x y) = E.mul (A x) y + E.mul x (A y) := (Dc_eq_zero_iff _ hB hA.1).1 hA.2 x y

lemma der_skew {A : Module.End k V} (hA : A ∈ E.kerDefect) (x y : V) :
    E.B (A x) y = -E.B x (A y) := mem_so.1 hA.1 x y

/-- The tangent space `Der(J) x` of the orbit of `x`. -/
def tangent (E : EiconalAlgebra k V) (x : V) : Submodule k V :=
  E.kerDefect.toSubmodule.map (LinearMap.applyₗ x)

lemma mem_tangent {x v : V} : v ∈ tangent E x ↔ ∃ A ∈ E.kerDefect, A x = v := Iff.rfl

/-- The space `Der(J) x` in terms of the derivations of `J`. -/
lemma mem_tangent_iff_der [CharZero k] [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h2 : 2 ≤ finrank k V) {x v : V} :
    v ∈ tangent E x ↔ ∃ D ∈ Der k E.J, D (J.ofV E x) = J.ofV E v := by
  rw [mem_tangent]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨(derEquiv hB h2).symm ⟨A, hA⟩, Subtype.prop _, ?_⟩
    rw [derEquiv_apply hB h2, LieEquiv.apply_symm_apply]
  · rintro ⟨D, hD, h⟩
    refine ⟨_, (derEquiv hB h2 ⟨D, hD⟩).2, ?_⟩
    have := derEquiv_apply hB h2 ⟨D, hD⟩ x
    exact J.ofV_injective (this.symm.trans h)

/-- The dimension formula for the orbit map: the derivations that kill `x`, and `Der(J) x`. -/
lemma finrank_tangent_add [FiniteDimensional k V] (x : V) :
    finrank k (tangent E x) +
      finrank k (E.kerDefect.toSubmodule ⊓ LinearMap.ker (LinearMap.applyₗ x) :
        Submodule k (Module.End k V)) = finrank k E.kerDefect := by
  have h := LinearMap.finrank_range_add_finrank_ker
    ((LinearMap.applyₗ x : Module.End k V →ₗ[k] V).domRestrict E.kerDefect.toSubmodule)
  rw [LinearMap.range_domRestrict] at h
  have h1 : finrank k ((LinearMap.applyₗ x : Module.End k V →ₗ[k] V).domRestrict
      E.kerDefect.toSubmodule).ker = finrank k (E.kerDefect.toSubmodule ⊓
        LinearMap.ker (LinearMap.applyₗ x) : Submodule k (Module.End k V)) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
    rfl
  rw [← h1]; exact h

variable [CharZero k]

lemma der_half (hB : E.B.Nondegenerate) {A : Module.End k V} (hA : A ∈ E.kerDefect) {w : V}
    (hw : IsIdem E w) : A w ∈ half E w := by
  have h := der_mul hB hA w w
  rw [hw.2, E.comm (A w) w] at h
  rw [mem_half]
  linear_combination (norm := module) (-(2⁻¹ : k)) • h

/-- Corollary 5.5, tangent part: `Der(J) w = V_½(w)` for an idempotent vector `w`. -/
theorem tangent_idem (hB : E.B.Nondegenerate) {w : V} (hw : IsIdem E w) :
    tangent E w = half E w := by
  refine le_antisymm (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨A, hA, rfl⟩ := mem_tangent.1 hv
    exact der_half hB hA hw
  · refine mem_tangent.2 ⟨(-(4 / 9) : k) • E.delta w v,
      E.kerDefect.smul_mem _ (delta_mem_kerDefect hB w v), ?_⟩
    rw [LinearMap.smul_apply, hw.delta_half hv]
    module

end Field

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

/-- The orthogonal complement `V₁₂ ⊕ V₂₃ ⊕ V₃₁` of the plane of a frame. -/
noncomputable def offDiag (f : Frame E) : Submodule ℝ V := f.U ⊔ f.rot.U ⊔ f.rot.rot.U

lemma mem_offDiag_iff (f : Frame E) (x : V) :
    x ∈ offDiag f ↔ E.B f.a x = 0 ∧ E.B f.b x = 0 := by
  constructor
  · intro h
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
    have e1 : E.B f.a u = 0 := f.ha.form_half hu.1
    have e2 : E.B f.b u = 0 := f.hb.form_half hu.2
    have e3 : E.B f.b v = 0 := f.hb.form_half hv.1
    have e4 : E.B f.a v = 0 := f.ha.form_neg (f.rot.U_le_neg hv)
    have e5 : E.B f.a w = 0 := f.ha.form_half hw.2
    have e6 : E.B f.b w = 0 := f.hb.form_neg (f.rot.rot.U_le_neg hw)
    simp [e1, e2, e3, e4, e5, e6]
  · rintro ⟨h1, h2⟩
    obtain ⟨s, t, u, hu, v, hv, w, hw, hx⟩ := f.decomp x
    have e1 : E.B f.a u = 0 := f.ha.form_half hu.1
    have e2 : E.B f.b u = 0 := f.hb.form_half hu.2
    have e3 : E.B f.b v = 0 := f.hb.form_half hv.1
    have e4 : E.B f.a v = 0 := f.ha.form_neg (f.rot.U_le_neg hv)
    have e5 : E.B f.a w = 0 := f.ha.form_half hw.2
    have e6 : E.B f.b w = 0 := f.hb.form_neg (f.rot.rot.U_le_neg hw)
    have e7 : E.B f.b f.c = -3 := f.rot.form_ab
    have e8 : E.B f.a f.c = -3 := by rw [E.symm]; exact f.rot.rot.form_ab
    rw [hx] at h1 h2
    simp only [map_add, map_smul, map_sub, e1, e2, e3, e4, e5, e6, e7, e8, f.ha.form, f.hb.form,
      f.form_ab, E.symm f.b f.a, smul_eq_mul] at h1 h2
    have hs : s = 0 := by linarith
    have ht : t = 0 := by linarith
    rw [hx, hs, ht, zero_smul, zero_smul, zero_add, zero_add]
    exact add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hu))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv))) (Submodule.mem_sup_right hw)

include hE

/-- The complement of the plane of a frame has dimension `n - 2`. -/
lemma IsCarrier.finrank_offDiag (f : Frame E) : finrank ℝ (offDiag f) + 2 = finrank ℝ V := by
  have := hE.finite
  have h1 := hE.finrank_U f
  have h2 := hE.finrank_U f.rot
  have h3 := hE.finrank_U f.rot.rot
  have d1 : Disjoint f.U f.rot.U := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    exact hE.eq_zero (f.form_U_rot hx hy)
  have d2 : Disjoint (f.U ⊔ f.rot.U) f.rot.rot.U := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
    refine hE.eq_zero ?_
    have e : ∀ z, E.B (u + v) z = E.B u z + E.B v z := fun z => by simp
    rw [e, f.form_U_rot' hu hy, f.rot.form_U_rot hv hy, add_zero]
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq f.U f.rot.U
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq (f.U ⊔ f.rot.U) f.rot.rot.U
  rw [d1.eq_bot, finrank_bot] at e1
  rw [d2.eq_bot, finrank_bot] at e2
  rw [offDiag]
  omega

omit hE in
lemma delta_diag (f : Frame E) {u : V} (hu : u ∈ f.U) (r s t : ℝ) :
    E.delta f.a u (diag f r s t) = (3 / 4 * (s - r)) • u := by
  have h : diag f r s t = (3⁻¹ * (r - t)) • f.a + (3⁻¹ * (s - t)) • f.b := by
    rw [diag, f.c_eq]; module
  rw [h, f.delta_plane hu]
  congr 1; ring

/-- Theorem 4.2 (v), tangent part: at a diagonal element with three different eigenvalues the
tangent space of the orbit is `V₁₂ ⊕ V₂₃ ⊕ V₃₁`. -/
theorem IsCarrier.tangent_diag (f : Frame E) {r s t : ℝ} (h1 : r ≠ s) (h2 : s ≠ t)
    (h3 : r ≠ t) : tangent E (diag f r s t) = offDiag f := by
  have key : ∀ (g : Frame E) {r s t : ℝ}, r ≠ s → g.U ≤ tangent E (diag g r s t) := by
    intro g r s t h u hu
    refine mem_tangent.2 ⟨(3 / 4 * (s - r))⁻¹ • E.delta g.a u,
      E.kerDefect.smul_mem _ (delta_mem_kerDefect hE.nondeg _ _), ?_⟩
    rw [LinearMap.smul_apply, delta_diag g hu, smul_smul, inv_mul_cancel₀, one_smul]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.2 (Ne.symm h))
  refine le_antisymm (fun v hv => ?_) (sup_le (sup_le (key f h1) ?_) ?_)
  · obtain ⟨A, hA, rfl⟩ := mem_tangent.1 hv
    have ha := mem_half.1 (der_half hE.nondeg hA f.ha)
    have hb := mem_half.1 (der_half hE.nondeg hA f.hb)
    have aa : E.B f.a (A f.a) = 0 := f.ha.form_half (der_half hE.nondeg hA f.ha)
    have bb : E.B f.b (A f.b) = 0 := f.hb.form_half (der_half hE.nondeg hA f.hb)
    have ab : E.B f.b (A f.a) = 0 := by
      have h := E.mul_adj f.a f.b (A f.a)
      have hc := f.hc.form_half (der_half hE.nondeg hA f.hc)
      rw [f.mul_ab, ha, map_smul, smul_eq_mul, f.c_eq] at h
      simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, aa] at h
      linarith
    have ba : E.B f.a (A f.b) = 0 := by
      have h := der_skew hA f.b f.a
      rw [E.symm, ab] at h
      linarith
    have e : diag f r s t = (3⁻¹ * (r - t)) • f.a + (3⁻¹ * (s - t)) • f.b := by
      rw [diag, f.c_eq]; module
    rw [mem_offDiag_iff]
    rw [e, map_add, map_smul, map_smul]
    simp only [map_add, map_smul, aa, ab, ba, bb]
    simp
  · have h := key f.rot (r := s) (s := t) (t := r) h2
    rwa [diag_rot] at h
  · have h := key f.rot.rot (r := t) (s := r) (t := s) (Ne.symm h3)
    rwa [diag_rot, diag_rot] at h

/-- The derivations that fix the vectors of a frame. -/
noncomputable def frameIso (f : Frame E) : Submodule ℝ (Module.End ℝ V) where
  carrier := {A | A ∈ E.kerDefect ∧ A f.a = 0 ∧ A f.b = 0 ∧ A f.c = 0}
  add_mem' h h' := ⟨add_mem h.1 h'.1, by simp [h.2.1, h'.2.1], by simp [h.2.2.1, h'.2.2.1],
    by simp [h.2.2.2, h'.2.2.2]⟩
  zero_mem' := ⟨zero_mem _, rfl, rfl, rfl⟩
  smul_mem' a A h := ⟨E.kerDefect.smul_mem a h.1, by simp [h.2.1], by simp [h.2.2.1],
    by simp [h.2.2.2]⟩

/-- Proposition 5.1, the isotropy algebra of a frame: the derivations of `J` that fix a frame form a
space of dimension `dim Der(J) - (n - 2)`, so the frame space has dimension `n - 2 = 3δ`. -/
theorem IsCarrier.finrank_frameIso (f : Frame E) :
    finrank ℝ (frameIso f) + finrank ℝ (offDiag f) = finrank ℝ E.kerDefect := by
  have := hE.finite
  have h := finrank_tangent_add (E := E) (diag f 1 0 (-1))
  rw [hE.tangent_diag f (by norm_num) (by norm_num) (by norm_num)] at h
  have e : (E.kerDefect.toSubmodule ⊓ LinearMap.ker (LinearMap.applyₗ (diag f 1 0 (-1))) :
      Submodule ℝ (Module.End ℝ V)) = frameIso f := by
    ext A
    constructor
    · rintro ⟨hA, h0⟩
      have h0 : A (diag f 1 0 (-1)) = 0 := h0
      have h1 : A f.a = A f.c := by
        rw [diag, map_smul, map_add, map_add, map_smul, map_smul, map_smul] at h0
        have := (smul_eq_zero.1 h0).resolve_left (by norm_num)
        linear_combination (norm := module) this
      have h2 : A f.a + A f.b + A f.c = 0 := by rw [← map_add, ← map_add, f.sum, map_zero]
      have h3 := mem_half.1 (der_half hE.nondeg hA f.ha)
      have h4 := mem_half.1 (der_half hE.nondeg hA f.hb)
      have h5 := mem_half.1 (der_half hE.nondeg hA f.hc)
      have h6 : A f.b = -(2 : ℝ) • A f.a := by
        rw [← h1] at h2
        linear_combination (norm := module) h2
      rw [h6, map_smul] at h4
      rw [← h1] at h5
      have h7 : E.mul f.b (A f.a) = (2⁻¹ : ℝ) • A f.a :=
        smul_right_injective V (show (-(2 : ℝ)) ≠ 0 by norm_num)
          (by linear_combination (norm := module) h4)
      have h8 : A f.a = 0 := by
        have h9 : E.mul (f.a + f.b + f.c) (A f.a) = 0 := by rw [f.sum]; simp
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h3, h7, h5] at h9
        have : (3 / 2 : ℝ) • A f.a = 0 := by linear_combination (norm := module) h9
        exact (smul_eq_zero.1 this).resolve_left (by norm_num)
      exact ⟨hA, h8, by rw [h6, h8, smul_zero], by rw [← h1, h8]⟩
    · rintro ⟨hA, ha, -, hc⟩
      refine ⟨hA, ?_⟩
      change A (diag f 1 0 (-1)) = 0
      simp [diag, ha, hc]
  rw [e] at h
  omega

/-- The dimension of `Der(J)`: 3, 8, 21, 52 for `n = 5, 8, 14, 26`. -/
theorem IsCarrier.finrank_der : (finrank ℝ V = 5 → finrank ℝ E.kerDefect = 3) ∧
    (finrank ℝ V = 8 → finrank ℝ E.kerDefect = 8) ∧
    (finrank ℝ V = 14 → finrank ℝ E.kerDefect = 21) ∧
    (finrank ℝ V = 26 → finrank ℝ E.kerDefect = 52) := by
  have := hE.finite
  have h2 : 2 ≤ finrank ℝ V := by have := hE.three_le; omega
  have h := finrank_Der_rho_zero hE.nondeg hE.rho h2
  rw [finrank_Der hE.nondeg h2] at h
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_⟩ <;> rw [hn] at h <;> omega

/-- Proposition 5.1 for `n = 26`: the derivations that fix a frame form a space of dimension 28, the
dimension of `so(8)`, and `52 - 28 = 24`. -/
theorem IsCarrier.finrank_frameIso_26 (hn : finrank ℝ V = 26) (f : Frame E) :
    finrank ℝ (frameIso f) = 28 ∧ finrank ℝ (offDiag f) = 24 := by
  have h1 := hE.finrank_frameIso f
  have h2 := hE.finrank_offDiag f
  have h3 := hE.finrank_der.2.2.2 hn
  omega

end Real

end Albert27
