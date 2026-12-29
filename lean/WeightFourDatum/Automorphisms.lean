/-
"The Weight-Four Datum", Sections 2.1 and 6 and Appendix H: automorphisms of the Albert algebra.

The group `F₄` is the group of isometric automorphisms (`IsAut`); it is compact. Every
derivation `X` gives the automorphisms `exp(tX)`. The paper uses that an element can be moved to a
diagonal one by `F₄`, and that the stabilizer of `diag(1, 1, -2)` acts transitively on the unit
sphere of the traceless elements of the `2 × 2` block. Here both follow from one argument
(`exists_max`): maximize `T(p, g y)` over the compact group of the automorphisms `g` that fix `a`.
At the maximum `T(p, X(g y)) = 0` for every derivation `X` with `X a = 0`. If `D_{p, gy}` kills `a`,
then `X = D_{p, gy}` gives `2 ‖D_{p, gy}‖² = 0`, so multiplication by `p` commutes with
multiplication by `g y`. For a diagonal `p` with distinct entries this makes `g y` diagonal.
-/
import WeightFourDatum.Derivations
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace WeightFourDatum

noncomputable section

open Albert NormedSpace

/-- An automorphism of the Albert algebra that preserves the trace form. -/
structure IsAut (g : Albert →L[ℝ] Albert) : Prop where
  map_mul : ∀ x y, g (x * y) = g x * g y
  inner_map : ∀ x y, (inner ℝ (g x) (g y) : ℝ) = inner ℝ x y

namespace IsAut

variable {g h : Albert →L[ℝ] Albert}

lemma one : IsAut 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma mul (hg : IsAut g) (hh : IsAut h) : IsAut (g * h) :=
  ⟨fun x y => by simp only [mul_apply_eq_comp, hh.map_mul, hg.map_mul],
    fun x y => by simp only [mul_apply_eq_comp, hg.inner_map, hh.inner_map]⟩

lemma norm_map (hg : IsAut g) (x : Albert) : ‖g x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_real_inner Albert, hg.inner_map, ← norm_eq_sqrt_real_inner]

lemma injective (hg : IsAut g) : Function.Injective g := fun x y h => by
  rw [← sub_eq_zero, ← norm_eq_zero, ← hg.norm_map, map_sub, h, sub_self, norm_zero]

lemma surjective (hg : IsAut g) : Function.Surjective g :=
  LinearMap.surjective_of_injective (f := (g : Albert →ₗ[ℝ] Albert)) hg.injective

lemma map_one (hg : IsAut g) : g 1 = 1 := by
  obtain ⟨y, hy⟩ := hg.surjective 1
  calc g 1 = g 1 * g y := by rw [hy, mul_one]
    _ = 1 := by rw [← hg.map_mul, one_mul, hy]

lemma tr_map (hg : IsAut g) (x : Albert) : tr (g x) = tr x := by
  rw [← inner_one, ← hg.map_one, hg.inner_map, inner_one]

/-- The inverse of an automorphism. -/
lemma exists_inv (hg : IsAut g) : ∃ h, IsAut h ∧ (∀ x, h (g x) = x) ∧ ∀ x, g (h x) = x := by
  let e := LinearEquiv.ofBijective (g : Albert →ₗ[ℝ] Albert) ⟨hg.injective, hg.surjective⟩
  have h1 : ∀ x, g (e.symm x) = x := fun x => e.apply_symm_apply x
  have h2 : ∀ x, e.symm (g x) = x := fun x => e.symm_apply_apply x
  refine ⟨LinearMap.toContinuousLinearMap (e.symm : Albert →ₗ[ℝ] Albert), ⟨fun x y => ?_,
    fun x y => ?_⟩, h2, h1⟩
  · exact hg.injective (by
      change g (e.symm (x * y)) = g (e.symm x * e.symm y)
      rw [hg.map_mul, h1, h1, h1])
  · change (inner ℝ (e.symm x) (e.symm y) : ℝ) = _
    rw [← hg.inner_map, h1, h1]

end IsAut

/-! ### Exponentials of derivations -/

/-- A derivation as a continuous linear map. -/
def cev (X : f4) : Albert →L[ℝ] Albert := LinearMap.toContinuousLinearMap (ev X)

@[simp] lemma cev_apply (X : f4) (x : Albert) : cev X x = ev X x := rfl

lemma hasDerivAt_exp_apply (X : f4) (x : Albert) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • cev X) x) (ev X (exp (t • cev X) x)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (cev X) t).clm_apply (hasDerivAt_const t x)
  simpa using h

/-- The product of two differentiable curves. -/
lemma hasDerivAt_mul {u v : ℝ → Albert} {u' v' : Albert} {s : ℝ} (hu : HasDerivAt u u' s)
    (hv : HasDerivAt v v' s) : HasDerivAt (fun s => u s * v s) (u' * v s + u s * v') s := by
  let C : Albert →L[ℝ] Albert →L[ℝ] Albert := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (L : Albert →ₗ[ℝ] Module.End ℝ Albert))
  exact (C.hasFDerivAt.comp_hasDerivAt s hu).clm_apply hv

/-- `exp(tX)` is an automorphism. -/
theorem isAut_exp (X : f4) (t : ℝ) : IsAut (exp (t • cev X)) := by
  constructor
  · intro x y
    let w : ℝ → Albert := fun s =>
      exp (s • cev X) (x * y) - exp (s • cev X) x * exp (s • cev X) y
    have hw : ∀ s, HasDerivAt w (ev X (w s)) s := fun s => by
      have h := (hasDerivAt_exp_apply X (x * y) s).sub
        (hasDerivAt_mul (hasDerivAt_exp_apply X x s) (hasDerivAt_exp_apply X y s))
      rwa [← ev_mul, ← map_sub] at h
    have h : ∀ s, HasDerivAt (fun s : ℝ => (inner ℝ (w s) (w s) : ℝ)) 0 s := fun s => by
      have h1 := (hw s).inner ℝ (hw s)
      rwa [ev_skew, add_neg_cancel] at h1
    have h2 := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
      (fun s => (h s).deriv) t 0
    have h3 : w 0 = 0 := by simp [w]
    simp only [h3, inner_zero_left] at h2
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)
  · intro x y
    have h : ∀ s, HasDerivAt (fun s : ℝ => (inner ℝ (exp (s • cev X) x) (exp (s • cev X) y) : ℝ))
        0 s := fun s => by
      have h1 := (hasDerivAt_exp_apply X x s).inner ℝ (hasDerivAt_exp_apply X y s)
      rwa [ev_skew, add_neg_cancel] at h1
    have h2 := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
      (fun s => (h s).deriv) t 0
    simpa using h2

lemma exp_fix {X : f4} {a : Albert} (h : ev X a = 0) (t : ℝ) : exp (t • cev X) a = a := by
  have h1 : ∀ s, HasDerivAt (fun s : ℝ => exp (s • cev X) a) 0 s := fun s => by
    have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (cev X) s).clm_apply (hasDerivAt_const s a)
    simpa [h] using h2
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) t 0
  simpa using h2

/-! ### Maximizing over a compact group of automorphisms -/

lemma isCompact_aut (a : Albert) :
    IsCompact {g : Albert →L[ℝ] Albert | IsAut g ∧ g a = a} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h : {g : Albert →L[ℝ] Albert | IsAut g ∧ g a = a} =
        (⋂ x, ⋂ y, {g | L (g x) (g y) = g (x * y)}) ∩
          (⋂ x, ⋂ y, {g | (inner ℝ (g x) (g y) : ℝ) = inner ℝ x y}) ∩ {g | g a = a} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, L_apply]
      exact ⟨fun h => ⟨⟨fun x y => (h.1.map_mul x y).symm, h.1.inner_map⟩, h.2⟩,
        fun h => ⟨⟨fun x y => (h.1.1 x y).symm, h.1.2⟩, h.2⟩⟩
    have hL : Continuous fun p : Albert × Albert => p.1 * p.2 := by
      let C : Albert →L[ℝ] Albert →L[ℝ] Albert := LinearMap.toContinuousLinearMap
        (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
          (L : Albert →ₗ[ℝ] Module.End ℝ Albert))
      exact (C.continuous.comp continuous_fst).clm_apply continuous_snd
    rw [h]
    refine ((isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ ?_).inter
      (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ ?_)).inter
        (isClosed_eq ?_ ?_)
    · exact hL.comp (((ContinuousLinearMap.apply ℝ Albert x).continuous).prodMk
        ((ContinuousLinearMap.apply ℝ Albert y).continuous))
    all_goals fun_prop
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun g hg => ?_⟩
    rw [mem_closedBall_zero_iff]
    exact g.opNorm_le_bound zero_le_one fun x => by rw [hg.1.norm_map, one_mul]

/-- Among the automorphisms that fix `a` there is one, `g`, with `T(p, X (g y)) = 0` for every
derivation `X` that kills `a`: one that maximizes `T(p, g y)`. -/
theorem exists_max (a p y : Albert) : ∃ g, IsAut g ∧ g a = a ∧
    ∀ X : f4, ev X a = 0 → (inner ℝ p (ev X (g y)) : ℝ) = 0 := by
  obtain ⟨g, hg, hmax⟩ := (isCompact_aut a).exists_isMaxOn (f := fun g => (inner ℝ p (g y) : ℝ))
    ⟨1, IsAut.one, rfl⟩ (by fun_prop)
  refine ⟨g, hg.1, hg.2, fun X hX => ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => (inner ℝ p (exp (s • cev X) (g y)) : ℝ))
      (inner ℝ p (ev X (g y))) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) p).inner ℝ (hasDerivAt_exp_apply X (g y) 0)
    simpa using h
  refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun s => ?_) h1
  have h2 := hmax (show exp (s • cev X) * g ∈ _ from
    ⟨(isAut_exp X s).mul hg.1, by
      rw [mul_apply_eq_comp, hg.2, exp_fix hX]⟩)
  simpa using h2

/-- If `D_{p, z}` kills `a` for `z = g y` at the maximum, then it is zero. -/
lemma dd_eq_zero_of_max {p z : Albert} (h : (inner ℝ p (ev (dd p z) z) : ℝ) = 0) : dd p z = 0 := by
  rw [inner_ev, mul_eq_zero, or_iff_right two_ne_zero] at h
  exact inner_self_eq_zero.1 h

lemma dd_diag_apply (d : Fin 3 → ℝ) (z : Albert) (i : Fin 3) :
    (ev (dd (diag d) z) (diag d)).o i = (-(4⁻¹ * (d (i + 1) - d (i + 2)) ^ 2)) • z.o i := by
  rw [ev_dd_apply, mul_comm z (diag d), diag_mul_diag, sub_o]
  simp only [mul_o, diag_o, diag_d, Pi.mul_apply, smul_zero, zero_mul, mul_zero, add_zero,
    star_zero]
  module

/-- If the diagonal of `p` has three distinct entries and `D_{p, z} = 0`, then `z` is diagonal. -/
lemma eq_diag_of_dd {d : Fin 3 → ℝ} (hd : ∀ i, d (i + 1) ≠ d (i + 2)) {z : Albert}
    (h : dd (diag d) z = 0) : z = diag z.d := by
  ext1 i
  · rfl
  · have h1 := dd_diag_apply d z i
    rw [h, map_zero, LinearMap.zero_apply, zero_o, eq_comm, smul_eq_zero, neg_eq_zero] at h1
    refine h1.resolve_left ?_
    have := pow_ne_zero 2 (sub_ne_zero.2 (hd i))
    positivity

/-- Every element of the Albert algebra can be moved to a diagonal one by an automorphism. -/
theorem exists_diag (y : Albert) : ∃ g, IsAut g ∧ ∃ d, g y = diag d := by
  obtain ⟨g, hg, -, h⟩ := exists_max 0 (diag ![1, -1, 0]) y
  refine ⟨g, hg, (g y).d, eq_diag_of_dd (d := ![1, -1, 0]) (fun i => ?_)
    (dd_eq_zero_of_max (h _ (map_zero _)))⟩
  revert i
  simp [Fin.forall_fin_succ]
  norm_num

end

end WeightFourDatum
