/-
"The Triple Coincidence at c = 26", Proposition 5.2 (ii), the part that is linear algebra: the
signature `(25,1)` does not carry the product of the Albert algebra.

Let `E` be a real space of dimension 26 with a symmetric form `B` that is positive on the orthogonal
space of every vector `t` with `B(t,t) < 0`, and let `x ⋆ y` be a commutative product with
`B(x ⋆ y, z) = B(x, y ⋆ z)`, `tr L_x = 0` and `x ⋆ (x ⋆ x) = c B(x,x) x`, `c ≠ 0`. Choose `x` with
`μ = c B(x,x) < 0`, and let `P` be the span of `x` and `x ⋆ x`. The polarized identity gives
`tr L_x² = 14 μ`. On `P` the operator `L_x²` is `μ`, so its trace there is at least `2 μ`. One of
`x` and `x ⋆ x` has a negative square, so `B` is positive definite on `P^⊥`, and the trace of the
square of the selfadjoint operator `L_x` on `P^⊥` is not negative. So `14 μ ≥ 2 μ`, which is false.
-/
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

namespace TripleCoincidence

open Module (finrank)

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The trace of the square of an operator that is selfadjoint for a positive definite form is not
negative. -/
lemma trace_sq_nonneg {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (B : LinearMap.BilinForm ℝ W) (hs : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (A : Module.End ℝ W) (hA : ∀ x y, B (A x) y = B x (A y)) :
    0 ≤ LinearMap.trace ℝ W (A * A) := by
  have hnn : ∀ x, 0 ≤ B x x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hpos x hx).le
  let core : InnerProductSpace.Core ℝ W :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => hs y x
      re_inner_nonneg := fun x => hnn x
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra h
        exact (hpos x h).ne' hx }
  let _ : NormedAddCommGroup W := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ W := InnerProductSpace.ofCore core.toCore
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ W)]
  refine Finset.sum_nonneg fun i _ => ?_
  change 0 ≤ B _ (A (A _))
  rw [← hA]
  exact hnn _

/-- The trace of an operator that keeps two complementary subspaces. -/
lemma trace_of_isCompl {P Q : Submodule ℝ E} (h : IsCompl P Q) (f : Module.End ℝ E)
    (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    LinearMap.trace ℝ E f =
      LinearMap.trace ℝ P (f.restrict hP) + LinearMap.trace ℝ Q (f.restrict hQ) := by
  let N : Bool → Submodule ℝ E := fun b => if b then P else Q
  have hN : DirectSum.IsInternal N :=
    (DirectSum.isInternal_submodule_iff_isCompl N (i := true) (j := false) (by simp)
      (by ext b; cases b <;> simp)).2 h
  have hf : ∀ b, Set.MapsTo f (N b) (N b) := fun b => by
    cases b
    · exact hQ
    · exact hP
  rw [LinearMap.trace_eq_sum_trace_restrict hN hf, Fintype.sum_bool]
  rfl

/-- The linear algebra of **Proposition 5.2** (ii); see the head of the file. -/
theorem no_lorentz_product (hE : finrank ℝ E = 26) (B : LinearMap.BilinForm ℝ E)
    (hs : ∀ x y, B x y = B y x) {t : E} (ht : B t t < 0)
    (hB : ∀ s, B s s < 0 → ∀ y, B s y = 0 → y ≠ 0 → 0 < B y y)
    (m : E →ₗ[ℝ] E →ₗ[ℝ] E) (hc : ∀ x y, m x y = m y x)
    (ha : ∀ x y z, B (m x y) z = B x (m y z)) (htr : ∀ x, LinearMap.trace ℝ E (m x) = 0) {c : ℝ}
    (h0 : c ≠ 0) (h : ∀ x, m x (m x x) = (c * B x x) • x) : False := by
  -- the polarized identity
  have hpol : ∀ x y, (2 : ℝ) • m x (m x y) + m (m x x) y =
      (c * B x x) • y + (2 * c * B x y) • x := fun x y => by
    have h1 := h (x + y)
    have h2 := h (x - y)
    have h3 := h y
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2
    rw [hc y x, hs y x] at h1 h2
    rw [hc (m x x) y]
    linear_combination (norm := module) (2⁻¹ : ℝ) • (h1 - h2) - h3
  -- a vector `x` with `c B(x,x) < 0`, and a vector with negative square in the span of `x`, `x⋆x`
  obtain ⟨x, hx⟩ : ∃ x, c * B x x < 0 := by
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have h1 : LinearMap.ker (B t) ≠ ⊥ := fun h1 => by
        have h2 := LinearMap.finrank_range_add_finrank_ker (B t)
        have h3 := Submodule.finrank_le (LinearMap.range (B t))
        rw [h1, finrank_bot, hE] at h2
        rw [Module.finrank_self] at h3
        omega
      obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 h1
      exact ⟨y, mul_neg_of_neg_of_pos hneg (hB t ht y (LinearMap.mem_ker.1 hy) hy0)⟩
    · exact ⟨t, mul_neg_of_pos_of_neg hpos ht⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = c * B x x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = m x x := ⟨_, rfl⟩
  have hxw : m x w = μ • x := by rw [hw, h, hμ]
  let P : Submodule ℝ E := Submodule.span ℝ {x, w}
  have hxP : x ∈ P := Submodule.subset_span (by simp)
  have hwP : w ∈ P := Submodule.subset_span (by simp)
  obtain ⟨s, hsP, hs0⟩ : ∃ s ∈ P, B s s < 0 := by
    by_cases h1 : B x x < 0
    · exact ⟨x, hxP, h1⟩
    · have h2 : B x x ≠ 0 := fun h2 => by rw [h2, mul_zero] at hx; exact lt_irrefl _ hx
      have h3 : 0 < B x x := lt_of_le_of_ne (not_lt.1 h1) h2.symm
      refine ⟨w, hwP, ?_⟩
      have h4 : B w w = μ * B x x := by
        nth_rw 1 [hw]
        rw [ha, hxw, map_smul, smul_eq_mul]
      rw [h4]
      exact mul_neg_of_neg_of_pos (hμ ▸ hx) h3
  -- the decomposition into `P` and its orthogonal space
  let Q : Submodule ℝ E := B.orthogonal P
  have hQ : ∀ {y}, y ∈ Q ↔ ∀ p ∈ P, B p y = 0 := fun {y} => LinearMap.BilinForm.mem_orthogonal_iff
  have hQpos : ∀ y ∈ Q, y ≠ 0 → 0 < B y y := fun y hy => hB s hs0 y (hQ.1 hy s hsP)
  have hdis : ∀ y ∈ P, y ∈ Q → y = 0 := fun y h1 h2 => by
    by_contra h3
    exact (hQpos y h2 h3).ne' (hQ.1 h2 y h1)
  have hcompl : IsCompl P Q := by
    refine LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
      (fun a b hab => by rw [hs]; exact hab) ⟨fun p hp => ?_, fun p hp => ?_⟩
    · exact Subtype.ext (hdis p p.2 (hQ.2 fun q hq => by rw [hs]; exact hp ⟨q, hq⟩))
    · exact Subtype.ext (hdis p p.2 (hQ.2 fun q hq => hp ⟨q, hq⟩))
  have hmP : ∀ y ∈ P, m x y ∈ P := fun y hy => by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
    rw [map_add, map_smul, map_smul, hxw, ← hw]
    exact P.add_mem (P.smul_mem _ hwP) (P.smul_mem _ (P.smul_mem _ hxP))
  have hself : ∀ y z, B (m x y) z = B y (m x z) := fun y z => by rw [hc, ha]
  have hmQ : ∀ y ∈ Q, m x y ∈ Q := fun y hy => hQ.2 fun p hp => by
    rw [← hself]; exact hQ.1 hy _ (hmP p hp)
  -- the trace of `L_x²`
  have h1 : LinearMap.trace ℝ E (m x * m x) = 14 * μ := by
    have h2 : (2 : ℝ) • (m x * m x) + m (m x x) =
        (c * B x x) • (1 : Module.End ℝ E) + (2 * c) • (B x).smulRight x :=
      LinearMap.ext fun y => by
        have h3 := hpol x y
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
          Module.End.one_apply, Module.End.mul_apply]
        rw [h3, smul_smul]
    have h3 := congrArg (LinearMap.trace ℝ E) h2
    rw [map_add, map_smul, htr, map_add, map_smul, map_smul, LinearMap.trace_one,
      LinearMap.trace_smulRight, hE] at h3
    simp only [smul_eq_mul] at h3
    push_cast at h3
    rw [hμ]
    linarith
  have hsqP : ∀ y ∈ P, (m x * m x) y = μ • y := fun y hy => by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
    simp only [Module.End.mul_apply, map_add, map_smul, hxw, ← hw]
    module
  rw [trace_of_isCompl hcompl (m x * m x) (fun y hy => hmP _ (hmP y hy))
    (fun y hy => hmQ _ (hmQ y hy))] at h1
  have h2 : LinearMap.trace ℝ P ((m x * m x).restrict fun y hy => hmP _ (hmP y hy)) =
      μ * finrank ℝ P := by
    have h3 : (m x * m x).restrict (fun y hy => hmP _ (hmP y hy)) = μ • (1 : Module.End ℝ P) :=
      LinearMap.ext fun y => Subtype.ext (hsqP y y.2)
    rw [h3, map_smul, LinearMap.trace_one, smul_eq_mul]
  have h3 : finrank ℝ P ≤ 2 := by
    classical
    have := finrank_span_finset_le_card (R := ℝ) ({x, w} : Finset E)
    rw [Finset.coe_pair] at this
    exact this.trans Finset.card_le_two
  have h4 : 0 ≤ LinearMap.trace ℝ Q ((m x * m x).restrict fun y hy => hmQ _ (hmQ y hy)) :=
    trace_sq_nonneg (B.restrict Q) (fun a b => hs a b)
      (fun a ha' => hQpos a a.2 fun h => ha' (Subtype.ext h)) ((m x).restrict hmQ)
      fun a b => hself a b
  rw [h2] at h1
  have h5 : μ < 0 := hμ ▸ hx
  have h6 : (finrank ℝ P : ℝ) ≤ 2 := by exact_mod_cast h3
  nlinarith

end TripleCoincidence
