/-
"The Weight-Four Datum", Theorem 7.1 (cyclic reduction), as a statement on vertex algebras.

The mode identity `b_(0) c = ½ L_{-1}(b ∘ c) + A_{D_{b,c}}` is used in the form
`X_b(0) X_c - A_{D_{b,c}} ∈ L_{-1} U`. The construction of a carrier with this identity is not
part of the paper. The paper also assumes that the cyclic sum of the datum
`T(a, b, c) = (A_{D_{a,b}})_(0) X_c` is an `L_{-1}`-descendant. This follows from the mode identity,
by the Jacobi identity modulo `L_{-1} U` (`jacobi_mod`), so it is a conclusion here.
-/
import WeightFourDatum.TwoFields

namespace WeightFourDatum

noncomputable section

open Albert LinearMap VertexAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The cyclic sum sees only the alternating part: `σ ∘ cyc = 3 σ^Λ`. -/
theorem B_cyc (x : (⋀[ℝ]^2 V) ⊗[ℝ] V) : B (cyc x) = (3 : ℝ) • BLambda x := by
  rw [cyc, LinearMap.comp_apply, B_J3, BLambda_eq, LinearMap.smul_apply, smul_smul,
    LinearMap.comp_apply]
  norm_num

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]

/-- Theorem 7.1. Let `X_b(0) X_c - A_{D_{b,c}}` lie in `L_{-1} U` for all `b, c` in `V`; the mode
identity `b_(0) c = ½ L_{-1}(b ∘ c) + A_{D_{b,c}}` of the paper has this form. Then the datum
`T(a, b, c) = (A_{D_{a,b}})_(0) X_c` is antisymmetric in `(a, b)`, it is
`a_(0)(b_(0) c) - b_(0)(a_(0) c)`, and its cyclic sum lies in `L_{-1} U`. The class of the datum in
`U / L_{-1} U`, as a map on `Λ²V ⊗ V`, is `Y ∘ σ` with `Y = classMap A X`.
(i) The class is zero on the alternating part: `Y ∘ σ^Λ = 0`.
(ii) The cyclic sum of any map `Y ∘ σ` depends only on its alternating part, so by itself it puts
no condition on `Y ∘ σ^hook`. -/
theorem cyclic_reduction (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U)
    (h : ∀ b c : V, prod 0 (X b) (X c) - A (dd (b : Albert) c) ∈
      LinearMap.range (transl : U →ₗ[ℝ] U)) :
    (∀ a b c : V, prod 0 (A (dd (b : Albert) a)) (X c) = -prod 0 (A (dd (a : Albert) b)) (X c)) ∧
    (∀ a b c : V, prod 0 (A (dd (a : Albert) b)) (X c) =
      prod 0 (X a) (prod 0 (X b) (X c)) - prod 0 (X b) (prod 0 (X a) (X c))) ∧
    (∀ a b c : V, prod 0 (A (dd (a : Albert) b)) (X c) + prod 0 (A (dd (b : Albert) c)) (X a) +
      prod 0 (A (dd (c : Albert) a)) (X b) ∈ LinearMap.range (transl : U →ₗ[ℝ] U)) ∧
    (∀ a b c : V, classMap A X (B (wedge2 a b ⊗ₜ[ℝ] c)) =
      Submodule.Quotient.mk (prod 0 (A (dd (a : Albert) b)) (X c))) ∧
    classMap A X ∘ₗ BLambda = 0 ∧
    ∀ {M : Type*} [AddCommGroup M] [Module ℝ M] (Y : T →ₗ[ℝ] M),
      (∀ x, Y (B (cyc x)) = 0) ↔ Y ∘ₗ BLambda = 0 := by
  have h1 : ∀ a b c : V, prod 0 (A (dd (a : Albert) b)) (X c) =
      prod 0 (prod 0 (X a) (X b)) (X c) := fun a b c => by
    obtain ⟨u, hu⟩ := h a b
    have h2 := transl_prod_zero u (X c)
    rw [hu, map_sub, LinearMap.sub_apply, sub_eq_zero] at h2
    exact h2.symm
  refine ⟨fun a b c => ?_, fun a b c => ?_, fun a b c => ?_, fun a b c => ?_, ?_, fun Y => ?_⟩
  · rw [dd_swap (a : Albert) b, map_neg, map_neg, LinearMap.neg_apply]
  · rw [h1, prod_zero 0 (X a) (X b) (X c), add_sub_cancel_right]
  · rw [h1, h1, h1]; exact jacobi_mod _ _ _
  · rw [B, TensorProduct.map_tmul, D2_wedge2, classMap_tmul]; rfl
  · refine LinearMap.ext fun x => ?_
    refine (datum_vanishing X A h).1 _ ?_
    rw [← ker_q, ← range_ObL, ← range_BLambda.1]
    exact ⟨x, rfl⟩
  · have h2 : ∀ x, Y (B (cyc x)) = (3 : ℝ) • Y (BLambda x) := fun x => by rw [B_cyc, map_smul]
    refine ⟨fun h3 => LinearMap.ext fun x => ?_, fun h3 x => ?_⟩
    · have h4 := h3 x
      rw [h2, smul_eq_zero] at h4
      exact h4.resolve_left (by norm_num)
    · rw [h2]; exact smul_eq_zero_of_right _ (LinearMap.congr_fun h3 x)

end

end WeightFourDatum
