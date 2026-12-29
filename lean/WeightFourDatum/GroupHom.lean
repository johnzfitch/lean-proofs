/-
"The Weight-Four Datum", Section 2.2, Lemma 2.2 for the group: `Hom_{F₄}(Sym² 𝔣₄, 𝔣₄ ⊗ V) = 0`.

A bilinear map that commutes with the group `F₄` of automorphisms of the Albert algebra commutes
with the Lie algebra `𝔣₄`, by the derivative along `exp(s Z)` at `s = 0`. So the statement follows
from `symSq_hom_eq_zero`.
-/
import WeightFourDatum.Branching
import WeightFourDatum.Vanishing

namespace WeightFourDatum

noncomputable section

open Albert NormedSpace
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The automorphism `exp(s Z)` as an element of the group `F₄`. -/
def flow (Z : f4) (s : ℝ) : F4 :=
  ⟨LinearEquiv.ofBijective ((exp (s • cev Z) : Albert →L[ℝ] Albert) : Albert →ₗ[ℝ] Albert)
    ⟨(isAut_exp Z s).injective, (isAut_exp Z s).surjective⟩, (isAut_exp Z s).map_mul⟩

lemma flow_apply (Z : f4) (s : ℝ) (x : Albert) : (flow Z s).1 x = exp (s • cev Z) x := rfl

lemma flow_zero (Z : f4) : flow Z 0 = 1 := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  rw [flow_apply, zero_smul, exp_zero]; rfl

/-- The derivative of a bilinear map along two curves. -/
lemma hasDerivAt_bilin {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →ₗ[ℝ] F →ₗ[ℝ] G) {u : ℝ → E} {v : ℝ → F}
    {u' : E} {v' : F} {s : ℝ} (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun s => B (u s) (v s)) (B u' (v s) + B (u s) v') s := by
  let C : E →L[ℝ] F →L[ℝ] G := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B)
  exact (C.hasFDerivAt.comp_hasDerivAt s hu).clm_apply hv

lemma hasDerivAt_flow (Z : f4) (x : Albert) :
    HasDerivAt (fun s => (flow Z s).1 x) (ev Z x) 0 := by
  have h := hasDerivAt_exp_apply Z x 0
  rwa [zero_smul, exp_zero] at h

lemma hasDerivAt_onV (Z : f4) (c : V) : HasDerivAt (fun s => F4.onV (flow Z s) c) (act Z c) 0 := by
  let P := V.orthogonalProjectionOnto
  have h := P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_flow Z c)
  have h1 : ∀ v : V, P (v : Albert) = v := fun v =>
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
  have h2 : P (ev Z c) = act Z c := h1 (act Z c)
  rw [h2] at h
  exact h.congr_of_eventuallyEq (.of_forall fun s => (h1 (F4.onV (flow Z s) c)).symm)

lemma hasDerivAt_onF (Z : f4) (X : f4) : HasDerivAt (fun s => F4.onF (flow Z s) X) ⁅Z, X⁆ 0 := by
  have hX : X ∈ Submodule.span ℝ (Set.range fun p : Albert × Albert => dd p.1 p.2) := by
    rw [span_dd]; trivial
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    have h := hasDerivAt_bilin dd (hasDerivAt_flow Z a) (hasDerivAt_flow Z b)
    simp only [flow_zero] at h
    rw [lie_dd]
    simp only [F4.onF_dd]
    exact h
  | zero => simpa using hasDerivAt_const (0 : ℝ) (0 : f4)
  | add x y _ _ hx hy =>
    rw [lie_add]
    exact (hx.add hy).congr_of_eventuallyEq (.of_forall fun s => map_add _ _ _)
  | smul r x _ hx =>
    rw [lie_smul]
    exact (hx.const_smul r).congr_of_eventuallyEq (.of_forall fun s => map_smul _ _ _)

lemma hasDerivAt_onT (Z : f4) (t : T) : HasDerivAt (fun s => F4.onT (flow Z s) t) (lieT Z t) 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul X c =>
    have h := hasDerivAt_bilin (TensorProduct.mk ℝ f4 V) (hasDerivAt_onF Z X) (hasDerivAt_onV Z c)
    simp only [flow_zero, map_one, Module.End.one_apply] at h
    exact h
  | add x y hx hy =>
    rw [map_add]
    exact (hx.add hy).congr_of_eventuallyEq (.of_forall fun s => map_add _ _ _)

/-- Lemma 2.2: `Hom_{F₄}(Sym² 𝔣₄, 𝔣₄ ⊗ V) = 0`. A symmetric bilinear map `B : 𝔣₄ × 𝔣₄ → 𝔣₄ ⊗ V` that
commutes with the group `F₄` of automorphisms of the Albert algebra is zero. -/
theorem symSq_group_hom_eq_zero (B : f4 →ₗ[ℝ] f4 →ₗ[ℝ] T) (hB : ∀ X Y, B X Y = B Y X)
    (h : ∀ (g : F4) X Y, F4.onT g (B X Y) = B (F4.onF g X) (F4.onF g Y)) : B = 0 := by
  refine symSq_hom_eq_zero B hB fun Z X Y => ?_
  have h1 := hasDerivAt_onT Z (B X Y)
  have h2 := hasDerivAt_bilin B (hasDerivAt_onF Z X) (hasDerivAt_onF Z Y)
  simp only [flow_zero, map_one, Module.End.one_apply, ← h] at h2
  exact h1.unique h2

end

end WeightFourDatum
