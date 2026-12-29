/-
"The Weight-Four Datum", Proposition 3.1, the parts (i) and (iii) that concern the Albert algebra.

(i) The `D_{a,b}` span `𝔣₄`, `dim 𝔣₄ = 52`, they are derivations and kill the unit, and the kernel
of `a ∧ b ↦ D_{a,b}` on `Λ²V` has dimension 273.

(iii) The contraction `∑ᵢ T(vᵢ ∘ vᵢ, y)` of the cubic form vanishes on `V`, and every invariant
linear form on `V` is zero. The second statement is Schur's lemma for the map `26 → 1`; it follows
from `V = 𝔣₄ V`.

Part (ii) and the anomaly in part (iii) are statements about a vertex algebra. They are not
formalized.
-/
import WeightFourDatum.TwoFields

namespace WeightFourDatum

noncomputable section

open Albert
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Proposition 3.1 (i): the derivations `D_{a,b}` with `a, b` in `V` span `𝔣₄`, `dim 𝔣₄ = 52`, the
`D_{a,b}` are derivations of the Jordan product and kill the unit, and `Λ²V → 𝔣₄` is onto with a
kernel of dimension 273. -/
theorem settled : Submodule.span ℝ (Set.range fun p : V × V => dd (p.1 : Albert) p.2) = ⊤ ∧
    finrank ℝ f4 = 52 ∧ (∀ a b x y : Albert,
      ev (dd a b) (x * y) = ev (dd a b) x * y + x * ev (dd a b) y) ∧
    (∀ a b : Albert, ev (dd a b) 1 = 0) ∧ Function.Surjective D2 ∧ finrank ℝ W273 = 273 := by
  refine ⟨?_, finrank_f4, fun a b => ev_mul _, fun a b => ev_one _, D2_surjective, finrank_W273⟩
  rw [eq_top_iff, ← span_dd, Submodule.span_le]
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have h : ∀ x : Albert, tr (x - (3⁻¹ * tr x) • 1) = 0 := fun x => by
    rw [map_sub, map_smul, tr_one, smul_eq_mul]; ring
  refine Submodule.subset_span ⟨(⟨_, h a⟩, ⟨_, h b⟩), ?_⟩
  change dd (a - (3⁻¹ * tr a) • 1) (b - (3⁻¹ * tr b) • 1) = dd a b
  rw [map_sub, map_smul, dd_one, smul_zero, sub_zero, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, dd_swap b 1, dd_one, neg_zero, smul_zero, sub_zero]

/-- Proposition 3.1 (iii), the trace: `∑ᵢ T(vᵢ ∘ vᵢ, y) = 0` for an orthonormal basis `vᵢ` of `V`
and `y` in `V`. -/
theorem cubic_trace {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ V) (y : V) :
    ∑ i, (inner ℝ ((v i : Albert) * v i) (y : Albert) : ℝ) = 0 := by
  let R : Module.End ℝ Albert := LinearMap.toSpanSingleton ℝ Albert 1 ∘ₗ tr
  let P : Albert →ₗ[ℝ] V := LinearMap.codRestrict V (1 - (3⁻¹ : ℝ) • R) fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_smul]
    change tr x - (3⁻¹ : ℝ) • tr (tr x • (1 : Albert)) = 0
    rw [map_smul, tr_one, smul_eq_mul, smul_eq_mul]; ring
  have h1 : LinearMap.trace ℝ V (P ∘ₗ L (y : Albert) ∘ₗ V.subtype) = 0 := by
    rw [LinearMap.trace_comp_comm']
    have h2 : (L (y : Albert) ∘ₗ V.subtype) ∘ₗ P =
        L (y : Albert) - (3⁻¹ : ℝ) • (L (y : Albert) ∘ₗ R) := LinearMap.ext fun x => by
      change (y : Albert) * (x - (3⁻¹ : ℝ) • R x) = y * x - (3⁻¹ : ℝ) • (y * R x)
      rw [mul_sub, mul_smul_comm]
    have h3 : LinearMap.trace ℝ Albert (L (y : Albert) ∘ₗ R) = 0 := by
      have h4 : L (y : Albert) ∘ₗ R = LinearMap.toSpanSingleton ℝ Albert y ∘ₗ tr :=
        LinearMap.ext fun x => by
          change (y : Albert) * (tr x • (1 : Albert)) = tr x • (y : Albert)
          rw [mul_smul_comm, mul_one]
      rw [h4, LinearMap.trace_comp_comm']
      have h5 : (tr : Albert →ₗ[ℝ] ℝ) ∘ₗ LinearMap.toSpanSingleton ℝ Albert y = 0 :=
        LinearMap.ext fun r => by
          rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul, y.2, smul_zero]
          rfl
      rw [h5, map_zero]
    rw [h2, map_sub, map_smul, h3, trace_L, y.2]; simp
  rw [LinearMap.trace_eq_sum_inner _ v] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ((P ((y : Albert) * v i) : V) : Albert) =
      y * v i - (3⁻¹ : ℝ) • (tr ((y : Albert) * v i) • (1 : Albert)) := rfl
  change _ = (inner ℝ (v i : Albert) ((P ((y : Albert) * v i) : V) : Albert) : ℝ)
  rw [h2, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (1 : Albert), inner_one, (v i).2, inner_mul, mul_comm (y : Albert)]
  ring

/-- Proposition 3.1 (iii), Schur's lemma for `26 → 1`: a linear form on `V` that is invariant under
`𝔣₄` is zero. -/
theorem invariant_form_eq_zero (f : V →ₗ[ℝ] ℝ) (h : ∀ (X : f4) (c : V), f (act X c) = 0) :
    f = 0 := by
  have h1 : f ∘ₗ q = 0 := TensorProduct.ext' fun X c => h X c
  refine LinearMap.ext fun c => ?_
  obtain ⟨t, rfl⟩ := q_surjective c
  exact LinearMap.congr_fun h1 t

end

end WeightFourDatum
