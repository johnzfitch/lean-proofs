/-
"Classical Foundations", Section 6: Definition 6.2 and Proposition 6.5 for functions.

Section 6 is proved in the library `MeasureDeformation`, for the operators on `L²`. This file has
the reflection symmetry as an identity for the integral operators on functions: with
`R(t) = -(t + L)` one has `T_{-α}(f ∘ R) = e^{-αL} (T_α f) ∘ R`, so `R` maps the eigenfunctions of
`T_α` to those of `T_{-α}`, and an eigenvalue `σ` of `T_α` belongs to the eigenvalue `e^{-αL} σ` of
`T_{-α}`.
-/
import MeasureDeformation.Hierarchy

namespace ClassicalFoundations

open Set MeasureTheory
open EichlerKernel (ptKer)

/-- **Definition 6.2** for functions:
`(T_α f)(t) = ∫_a^b (2 cosh((t-s)/2))^{-k} f(s) e^{-αs} ds`. -/
noncomputable def deformOp (k α a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in a..b, ptKer k t s * f s * Real.exp (-α * s)

/-- `(σ, f)` is an eigenpair of `T_α` on `[a, b]`: `f` is continuous on `[a,b]`, not zero there, and
`T_α f = σ f`. -/
def IsEigenpair (k α a b σ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧ (∃ t ∈ Icc a b, f t ≠ 0) ∧
    ∀ t ∈ Icc a b, deformOp k α a b f t = σ * f t

lemma ptKer_reflect' (k L t s : ℝ) : ptKer k (-(t + L)) (-(s + L)) = ptKer k t s := by
  rw [ptKer, ptKer, show (-(t + L) - -(s + L)) / 2 = -((t - s) / 2) by ring, Real.cosh_neg]

/-- The proof of **Proposition 6.5** for functions: `T_{-α}(f ∘ R) = e^{-αL} (T_α f) ∘ R`. -/
theorem deformOp_reflect (k α L : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deformOp k (-α) (-L) 0 (fun s => f (-(s + L))) t =
      Real.exp (-(α * L)) * deformOp k α (-L) 0 f (-(t + L)) := by
  have h := intervalIntegral.integral_comp_sub_left (a := -L) (b := 0)
    (fun s => ptKer k (-(t + L)) s * f s * Real.exp (-α * s)) (-L)
  rw [sub_zero, sub_neg_eq_add, neg_add_cancel] at h
  rw [deformOp, deformOp, ← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [show -L - s = -(s + L) by ring, ptKer_reflect', show - -α * s = -(α * L) + -α * -(s + L) by
    ring, Real.exp_add]
  ring

/-- **Proposition 6.5** for eigenpairs: `(σ, f)` is an eigenpair of `T_α` on `[-L, 0]` if and only
if `(e^{-αL} σ, f ∘ R)` is an eigenpair of `T_{-α}`, `R(t) = -(t + L)`. For the ordered lists of
eigenvalues, `σ_n(T_α) = e^{αL} σ_n(T_{-α})` for all `n`, this is
`MeasureDeformation.reflection`. -/
theorem reflection_eigenpair (k α L σ : ℝ) (f : ℝ → ℝ) :
    IsEigenpair k α (-L) 0 σ f ↔
      IsEigenpair k (-α) (-L) 0 (Real.exp (-(α * L)) * σ) fun t => f (-(t + L)) := by
  have hR : MapsTo (fun t : ℝ => -(t + L)) (Icc (-L) 0) (Icc (-L) 0) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hRR : ∀ t : ℝ, -(-(t + L) + L) = t := fun t => by ring
  have hc : Continuous fun t : ℝ => -(t + L) := by fun_prop
  refine ⟨fun ⟨h1, ⟨t, ht, h2⟩, h3⟩ => ⟨h1.comp hc.continuousOn hR,
    ⟨-(t + L), hR ht, by simpa only [hRR] using h2⟩, fun t ht => ?_⟩,
    fun ⟨h1, ⟨t, ht, h2⟩, h3⟩ => ⟨?_, ⟨-(t + L), hR ht, h2⟩, fun t ht => ?_⟩⟩
  · rw [deformOp_reflect, h3 _ (hR ht), mul_assoc]
  · refine (h1.comp hc.continuousOn hR).congr fun t _ => ?_
    simp only [Function.comp, hRR]
  · have h4 := h3 _ (hR ht)
    rw [deformOp_reflect, mul_assoc] at h4
    simp only [hRR] at h4
    exact mul_left_cancel₀ (Real.exp_pos _).ne' h4

end ClassicalFoundations
