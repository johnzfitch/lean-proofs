/-
"Albert 27", Theorem 7.8 and Corollary 7.9: the normal parts of the ambient Killing fields along the
focal manifold.

The points of the focal manifold `𝔸P² ⊂ S(V)` are the unit vectors `w/√6` for the idempotent
vectors `w`, `w * w = w`. The tangent space at such a point is `V_½(w)` and the normal space in the
sphere is `V_{-1}(w)`. A skew operator `A` is a Killing field `x ↦ Ax` of the sphere, and
`normalField E A` is its normal part along the focal manifold. The paper proves that these fields
are all the Jacobi fields. This file proves the algebraic part of the statement: the normal parts
form a space isomorphic to `so(V)/Der(J)`, of dimension 7, 20, 70, 273 for the four algebras.

The proof does not use Lemma 7.7. If `A` is tangent to the focal manifold, then `Aw` is in `V_½(w)`,
which says that `A(w * w) = 2w * Aw`. By the spectral theorem and polarization `A` is a derivation.
-/
import Albert27.Channels
import Albert27.Spectral

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (finrank)

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

variable (E) in
/-- The normal part of the Killing field `x ↦ Ax` along the focal manifold, as a function of the
idempotent vector `w`: the component of `Aw` in `V_{-1}(w)`. -/
def normalField : E.so →ₗ[ℝ] ({w : V // IsIdem E w} → V) where
  toFun A w := negProj E w ((A : Module.End ℝ V) w)
  map_add' A B := funext fun w => by
    change negProj E w ((A : Module.End ℝ V) w + (B : Module.End ℝ V) w) = _
    rw [map_add]; rfl
  map_smul' r A := funext fun w => by
    change negProj E w (r • (A : Module.End ℝ V) w) = _
    rw [map_smul]; rfl

lemma negProj_equiv {g : V ≃ₗ[ℝ] V} (hg : g ∈ Aut E) (w v : V) :
    negProj E (g w) (g v) = g (negProj E w v) := by
  simp only [negProj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.one_apply, LinearMap.smulRight_apply, map_add, map_smul, map_sub, Aut.form hg]
  rw [show E.L (g w) (g v) = g (E.L w v) from (hg.2 w v).symm]

variable (hE : IsCarrier E)

include hE

/-- A skew operator `A` with `Aw ∈ V_½(w)` for all idempotent vectors `w` is a derivation. -/
theorem IsCarrier.der_of_tangent {A : Module.End ℝ V} (hA : A ∈ E.so)
    (h : ∀ w, IsIdem E w → A w ∈ half E w) : A ∈ E.kerDefect := by
  let δ : V →ₗ[ℝ] V →ₗ[ℝ] V := E.mul.compr₂ A - E.mul ∘ₗ A - E.mul.compl₂ A
  have hδ : ∀ x y, δ x y = A (E.mul x y) - E.mul (A x) y - E.mul x (A y) := fun _ _ => rfl
  have hsymm : ∀ x y, δ x y = δ y x := fun x y => by
    rw [hδ, hδ, E.comm x y, E.comm (A x) y, E.comm x (A y)]; abel
  have h0 : ∀ w, IsIdem E w → δ w w = 0 := fun w hw => by
    rw [hδ, hw.2, E.comm (A w) w, mem_half.1 (h w hw)]; module
  have h1 : ∀ f : Frame E, δ f.a f.b = 0 := fun f => by
    have hc : f.c = -(f.a + f.b) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact f.sum
    have h2 := h0 f.c f.hc
    rw [hc, map_neg, map_neg, LinearMap.neg_apply, neg_neg, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, h0 _ f.ha, h0 _ f.hb, hsymm f.b f.a, zero_add, add_zero, ← two_smul ℝ]
      at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have h2 : ∀ x, δ x x = 0 := fun x => by
    obtain ⟨f, r, s, t, -, rfl⟩ := hE.spectral x
    have e1 := h1 f
    have e2 : δ f.b f.c = 0 := h1 f.rot
    have e3 : δ f.c f.a = 0 := h1 f.rot.rot
    have e1' := (hsymm f.b f.a).trans e1
    have e2' := (hsymm f.c f.b).trans e2
    have e3' := (hsymm f.a f.c).trans e3
    simp only [diag, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, h0 _ f.ha,
      h0 _ f.hb, h0 _ f.hc, e1, e2, e3, e1', e2', e3', smul_zero, add_zero]
  have h3 : ∀ x y, δ x y = 0 := fun x y => by
    have h4 := h2 (x + y)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h2, h2, hsymm y x, zero_add,
      add_zero, ← two_smul ℝ] at h4
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  refine ⟨hA, ?_⟩
  ext x y z
  have h4 := congrArg (fun v => E.B v z) (h3 x y)
  simp only [hδ, map_sub, LinearMap.sub_apply, map_zero, LinearMap.zero_apply] at h4
  have h5 := mem_so.1 hA (E.mul x y) z
  change E.B (E.mul (A x) y) z + E.B (E.mul x (A y)) z + E.B (E.mul x y) (A z) = 0
  linarith

/-- Theorem 7.8 and Corollary 7.9, the algebraic part of the statement on Jacobi fields. For a skew
operator `A` and an idempotent vector `w` the vector `Aw` is the sum of a vector of the tangent
space `V_½(w)` and of the normal part, which is in `V_{-1}(w)`. The map from `A` to its normal part
commutes with the automorphisms, and its kernel is `Der(J)`. So the normal parts of the ambient
Killing fields form a space isomorphic to `so(V)/Der(J)`; the dimensions are in `IsCarrier.ladder`.
That these are all the Jacobi fields is not proved. -/
theorem IsCarrier.normal_fields :
    (∀ (A : E.so) (w : {w : V // IsIdem E w}), normalField E A w ∈ neg E (w : V) ∧
      (A : Module.End ℝ V) w - normalField E A w ∈ half E (w : V)) ∧
    (∀ (g : V ≃ₗ[ℝ] V) (hg : g ∈ Aut E) (A A' : E.so),
      (∀ x, (A' : Module.End ℝ V) (g x) = g ((A : Module.End ℝ V) x)) → ∀ w : {w : V // IsIdem E w},
        normalField E A' ⟨g w, Aut.isIdem hg w.2⟩ = g (normalField E A w)) ∧
    LinearMap.ker (normalField E) = E.kerSo ∧
    finrank ℝ (LinearMap.range (normalField E)) = finrank ℝ (E.so ⧸ E.kerSo) := by
  have h1 : ∀ (A : E.so) (w : {w : V // IsIdem E w}), normalField E A w ∈ neg E (w : V) ∧
      (A : Module.End ℝ V) w - normalField E A w ∈ half E (w : V) := fun A w => by
    have hw := w.2
    obtain ⟨u, hu, y, hy, hx⟩ := hw.decomp ((A : Module.End ℝ V) w)
    have h0 : E.B w ((A : Module.End ℝ V) w) = 0 := E.so_self A w
    rw [h0, zero_div, zero_smul, zero_add] at hx
    have h2 : normalField E A w = y := by
      change negProj E w ((A : Module.End ℝ V) w) = y
      have h3 : E.L (w : V) (u + y) = (2⁻¹ : ℝ) • u - y := by
        change E.mul (w : V) (u + y) = _
        rw [map_add, mem_half.1 hu, mem_neg.1 hy, sub_eq_add_neg]
      simp only [negProj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        Module.End.one_apply, LinearMap.smulRight_apply, h0]
      rw [hx, h3]
      module
    rw [h2]
    exact ⟨hy, by rw [hx, add_sub_cancel_right]; exact hu⟩
  have h2 : LinearMap.ker (normalField E) = E.kerSo := by
    ext A
    rw [LinearMap.mem_ker, E.mem_kerSo]
    constructor
    · intro h
      refine hE.der_of_tangent A.2 fun w hw => ?_
      have h3 := (h1 A ⟨w, hw⟩).2
      rw [h] at h3
      simpa using h3
    · intro h
      funext w
      have h3 := der_half hE.nondeg h w.2
      have h4 := (h1 A w).2
      have h5 : normalField E A w ∈ half E (w : V) := by
        have := sub_mem h3 h4
        rwa [sub_sub_cancel] at this
      have h6 := mem_half.1 h5
      rw [mem_neg.1 (h1 A w).1] at h6
      have h7 : (3 / 2 : ℝ) • normalField E A w = 0 := by
        linear_combination (norm := module) -h6
      exact (smul_eq_zero.1 h7).resolve_left (by norm_num)
  refine ⟨h1, fun g hg A A' h w => ?_, h2, ?_⟩
  · change negProj E (g w) ((A' : Module.End ℝ V) (g w)) = g (negProj E w _)
    rw [h, negProj_equiv hg]
  · rw [← h2]
    exact (normalField E).quotKerEquivRange.finrank_eq.symm

end

end Albert27
