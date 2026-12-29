/-
"Eiconal Algebras in Dimension Twenty-Six", the last sentences of Corollary 11.3 (Projector):
self-adjointness of the projector `P` is not needed for the reconstruction (`projector` in
`Constructions.lean` does not assume it), but "it is needed only if one also wants `ker P = 𝔥^⊥` and
the orthogonal reading `Λ²V = 52 ⊕ 273`". Here `𝔥` is the image of `P`, and the orthogonal space is
that for the form (20), `⟨X, Y⟩ = -½ Tr(X Y)`.
-/
import F4Rigidity.Constructions

namespace F4Rigidity

open Module LieAlgebra EiconalAlgebra EiconalAlgebra.MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For a projector `P` on a space with a nondegenerate symmetric form, the kernel is the orthogonal
space of the image if and only if `P` is self-adjoint. -/
lemma ker_eq_orthogonal_iff {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    {Q : LinearMap.BilinForm k W} (hs : ∀ X Y, Q X Y = Q Y X) (hQ : Q.Nondegenerate)
    {P : Module.End k W} (hP : P * P = P) :
    LinearMap.ker P = Q.orthogonal (LinearMap.range P) ↔ ∀ X Y, Q (P X) Y = Q X (P Y) := by
  have hPP : ∀ X, P (P X) = P X := fun X => LinearMap.congr_fun hP X
  constructor
  · intro h X Y
    have h1 : ∀ X Y, Q (P X) (Y - P Y) = 0 := fun X Y => by
      have h2 : Y - P Y ∈ LinearMap.ker P := by rw [LinearMap.mem_ker, map_sub, hPP, sub_self]
      rw [h] at h2
      exact h2 (P X) ⟨X, rfl⟩
    have e1 := h1 X Y
    have e2 := h1 Y X
    rw [map_sub] at e1 e2
    rw [hs (P Y) X, hs (P Y) (P X)] at e2
    linear_combination e1 - e2
  · intro h
    refine le_antisymm (fun X hX => ?_) fun X hX => ?_
    · rintro _ ⟨Y, rfl⟩
      change Q (P Y) X = 0
      rw [h, LinearMap.mem_ker.1 hX, map_zero]
    · rw [LinearMap.mem_ker]
      refine hQ.2 _ fun Y => ?_
      rw [← h]
      exact hX (P Y) ⟨Y, rfl⟩

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k] [FiniteDimensional k V]
  {B : LinearMap.BilinForm k V}

/-- Corollary 11.3, the last sentences. Let `P` be a linear map of `𝔰𝔬(V, B) = Λ²V` with `P² = P`
and rank 52. Then `Λ²V` is the direct sum of the image and the kernel, of the dimensions 52 and 273,
and the kernel is the orthogonal space of the image if and only if `P` is self-adjoint. -/
theorem projector_orthogonal (hV : finrank k V = 26) (hs : ∀ x y, B x y = B y x)
    (hB : B.Nondegenerate) (P : Module.End k (skewAdjointLieSubalgebra B)) (hP : P * P = P)
    (hr : finrank k (LinearMap.range P) = 52) :
    IsCompl (LinearMap.range P) (LinearMap.ker P) ∧ finrank k (LinearMap.ker P) = 273 ∧
      (LinearMap.ker P = (quad B hs).pair.orthogonal (LinearMap.range P) ↔
        ∀ X Y, (quad B hs).pair (P X) Y = (quad B hs).pair X (P Y)) := by
  have hPP : ∀ X, P (P X) = P X := fun X => LinearMap.congr_fun hP X
  have h325 : finrank k (skewAdjointLieSubalgebra B) = 325 := by
    have h : (finrank k (skewAdjointLieSubalgebra B) : k) = _ := finrank_so (E := quad B hs) hB
    rw [hV] at h
    have h2 : (finrank k (skewAdjointLieSubalgebra B) : k) = ((325 : ℕ) : k) := by rw [h]; norm_num
    exact_mod_cast h2
  refine ⟨⟨?_, ?_⟩, ?_, ker_eq_orthogonal_iff (quad B hs).pair_symm
    (pair_nondegenerate (E := quad B hs) hB) hP⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨X, rfl⟩ hX
    rw [LinearMap.mem_ker, hPP] at hX
    exact hX
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    rw [← add_sub_cancel (P X) X]
    exact Submodule.add_mem_sup ⟨X, rfl⟩ (by rw [LinearMap.mem_ker, map_sub, hPP, sub_self])
  · have h := LinearMap.finrank_range_add_finrank_ker P
    rw [hr] at h
    change _ = finrank k (skewAdjointLieSubalgebra B) at h
    omega

end F4Rigidity
