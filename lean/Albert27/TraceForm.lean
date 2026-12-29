/-
Traces in a real space with a positive definite form.

This file contains no numbered statement of the paper. It proves that `Tr(T' T) > 0` for a linear
map `T ≠ 0` with adjoint `T'`, which is used for the Cartan decomposition of Theorem 7.4 and for the
irreducibility statements of Proposition 7.5.
-/
import EiconalAlgebra.Curvature
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Algebra.CharP.Invertible

namespace Albert27

open LinearMap (trace)
open Module (Basis finrank)

section

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {β : LinearMap.BilinForm ℝ W} (hs : ∀ x y, β x y = β y x) (hp : ∀ x, x ≠ 0 → 0 < β x x)

include hs hp

/-- The trace of a linear map in an orthogonal basis of a positive definite form. -/
lemma exists_trace_formula : ∃ v : Basis (Fin (finrank ℝ W)) ℝ W, ∀ T : Module.End ℝ W,
    trace ℝ W T = ∑ i, β (v i) (T (v i)) / β (v i) (v i) := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := β) ⟨fun x y => hs x y⟩
  have h : ∀ i, 0 < β (v i) (v i) := fun i => hp _ (v.ne_zero i)
  have h1 : ∀ x i, v.repr x i = (β (v i) (v i))⁻¹ * β (v i) x := fun x i => by
    have h2 : v.coord i = (β (v i) (v i))⁻¹ • β (v i) := v.ext fun j => by
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, LinearMap.smul_apply,
        smul_eq_mul]
      by_cases hij : j = i
      · subst hij; rw [ite_eq_left rfl, inv_mul_cancel₀ (h j).ne']
      · rw [ite_eq_right hij, show β (v i) (v j) = 0 from hv (Ne.symm hij), mul_zero]
    exact LinearMap.congr_fun h2 x
  refine ⟨v, fun T => ?_⟩
  rw [EiconalAlgebra.trace_of_frame (fun i => (β (v i) (v i))⁻¹ • β (v i)) v (fun x => ?_)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul]; ring
  · conv_rhs => rw [← v.sum_repr x]
    exact Finset.sum_congr rfl fun i _ => by rw [h1]; rfl

/-- `Tr(T' T) > 0` for a linear map `T ≠ 0` with adjoint `T'` in a positive definite space. -/
theorem trace_adj_mul_pos {T T' : Module.End ℝ W} (h : ∀ x y, β (T x) y = β x (T' y))
    (hT : T ≠ 0) : 0 < trace ℝ W (T' * T) := by
  obtain ⟨v, hv⟩ := exists_trace_formula hs hp
  have h1 : ∀ x, 0 ≤ β x x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hp x hx).le
  have h2 : ∀ i, β (v i) ((T' * T) (v i)) = β (T (v i)) (T (v i)) := fun i => (h _ _).symm
  rw [hv]
  simp only [h2]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => div_nonneg (h1 _) (h1 _)) fun h0 => hT ?_
  refine v.ext fun i => ?_
  by_contra hi
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    div_nonneg (h1 (T (v i))) (h1 (v i))).1 h0.symm i (Finset.mem_univ i)
  exact (div_pos (hp _ hi) (hp _ (v.ne_zero i))).ne' h3

/-- A linear map and its adjoint have the same trace. -/
theorem trace_adjoint {T T' : Module.End ℝ W} (h : ∀ x y, β (T x) y = β x (T' y)) :
    trace ℝ W T = trace ℝ W T' := by
  obtain ⟨v, hv⟩ := exists_trace_formula hs hp
  rw [hv, hv]
  exact Finset.sum_congr rfl fun i _ => by rw [hs, h]

/-- `Tr(T²) > 0` for a self-adjoint linear map `T ≠ 0`. -/
theorem trace_sq_pos {T : Module.End ℝ W} (h : ∀ x y, β (T x) y = β x (T y)) (hT : T ≠ 0) :
    0 < trace ℝ W (T * T) := trace_adj_mul_pos hs hp h hT

/-- `Tr(T²) < 0` for a skew-adjoint linear map `T ≠ 0`. -/
theorem trace_sq_neg {T : Module.End ℝ W} (h : ∀ x y, β (T x) y = -β x (T y)) (hT : T ≠ 0) :
    trace ℝ W (T * T) < 0 := by
  have h1 := trace_adj_mul_pos hs hp (T := T) (T' := -T) (fun x y => by
    rw [h, LinearMap.neg_apply, map_neg]) hT
  rwa [neg_mul, map_neg, neg_pos] at h1

end

end Albert27
