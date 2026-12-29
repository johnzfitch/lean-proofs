/-
"The Triple Coincidence at c = 26", Section 8.6, for the proof of Theorem 8.4 that is given in this
library: the integral of polynomials over the unit sphere of `ℝ^σ`.

The surface measure is invariant under rotations, so the integral of `(x_a ∂_b - x_b ∂_a) f` over
the sphere is zero (`mean_ang`).
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact

namespace TripleCoincidence

open MvPolynomial MeasureTheory Metric
open scoped Pointwise

variable {σ : Type*} [Fintype σ]

/-- The unit sphere of `ℝ^σ`. -/
abbrev Sph (σ : Type*) [Fintype σ] := sphere (0 : EuclideanSpace ℝ σ) 1

/-- The surface measure of the unit sphere. -/
noncomputable abbrev surf (σ : Type*) [Fintype σ] : Measure (Sph σ) :=
  (volume : Measure (EuclideanSpace ℝ σ)).toSphere

/-- A polynomial as a continuous function on the sphere. -/
noncomputable def evS : MvPolynomial σ ℝ →ₐ[ℝ] C(Sph σ, ℝ) :=
  aeval fun i => ⟨fun x => x.1 i, by fun_prop⟩

lemma evS_apply (f : MvPolynomial σ ℝ) (x : Sph σ) : evS f x = eval (fun i => x.1 i) f := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [evS, algHom_C, eval_C]; rfl
  | add p q hp hq => rw [_root_.map_add, _root_.map_add, ContinuousMap.add_apply, hp, hq]
  | mul_X p i hp =>
    rw [_root_.map_mul, _root_.map_mul, ContinuousMap.mul_apply, hp, evS, aeval_X, eval_X]; rfl

/-- The integral over the sphere. -/
noncomputable def mean (u : C(Sph σ, ℝ)) : ℝ := ∫ x, u x ∂(surf σ)

lemma integrable_cont (u : C(Sph σ, ℝ)) : Integrable u (surf σ) :=
  u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A linear isometry preserves the surface measure. -/
lemma mean_comp (R : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) (h : Sph σ → Sph σ)
    (hR : ∀ x, (h x : EuclideanSpace ℝ σ) = R x) (u : C(Sph σ, ℝ)) :
    ∫ x, u (h x) ∂(surf σ) = mean u := by
  have hc : Continuous h := by
    refine Continuous.subtype_mk (R.continuous.comp continuous_subtype_val) (fun x => ?_) |>.congr
      fun x => Subtype.ext (hR x).symm
    rw [Function.comp_apply, ← hR]; exact (h x).2
  have hm : MeasurePreserving h (surf σ) (surf σ) := by
    refine ⟨hc.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hc.measurable hs, Measure.toSphere_apply' _ hs,
      Measure.toSphere_apply' _ (hc.measurable hs)]
    congr 1
    have h2 : Set.Ioo (0 : ℝ) 1 • ((↑) '' (h ⁻¹' s) : Set (EuclideanSpace ℝ σ)) =
        R ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
      ext x
      simp only [Set.mem_smul, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨r, hr, h y, ⟨h y, hy, rfl⟩, by rw [hR, map_smul]⟩
      · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hx⟩
        have h3 : ‖R.symm y‖ = 1 := by
          rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 y.2
        have h4 : h ⟨R.symm y, mem_sphere_zero_iff_norm.2 h3⟩ = y :=
          Subtype.ext (by rw [hR]; exact R.apply_symm_apply _)
        refine ⟨r, hr, R.symm y, ⟨⟨R.symm y, mem_sphere_zero_iff_norm.2 h3⟩, ?_, rfl⟩, ?_⟩
        · rw [h4]; exact hy
        · rw [← map_smul, hx, R.symm_apply_apply]
    rw [h2]
    exact (LinearIsometryEquiv.measurePreserving R).measure_preimage_emb
      R.toHomeomorph.measurableEmbedding _
  rw [mean, ← hm.map_eq, integral_map hc.measurable.aemeasurable
    u.continuous.aestronglyMeasurable, hm.map_eq]

/-! ### Rotations in a coordinate plane -/

variable [DecidableEq σ]

/-- The rotation in the plane of the coordinates `a` and `b`, as a function. -/
noncomputable def turn (a b : σ) (t : ℝ) (x : σ → ℝ) (i : σ) : ℝ :=
  if i = a then Real.cos t * x a - Real.sin t * x b
  else if i = b then Real.sin t * x a + Real.cos t * x b else x i

lemma sum_turn {a b : σ} (hab : a ≠ b) (t : ℝ) (x : σ → ℝ) :
    ∑ i, turn a b t x i ^ 2 = ∑ i, x i ^ 2 := by
  have e : ∀ i, turn a b t x i ^ 2 = x i ^ 2 +
      ((if i = a then (Real.cos t * x a - Real.sin t * x b) ^ 2 - x a ^ 2 else 0) +
        if i = b then (Real.sin t * x a + Real.cos t * x b) ^ 2 - x b ^ 2 else 0) := fun i => by
    rw [turn]
    by_cases h1 : i = a
    · subst h1; simp [hab]
    · by_cases h2 : i = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have := Real.sin_sq_add_cos_sq t
  linear_combination (x a ^ 2 + x b ^ 2) * this

/-- The rotation in the plane of the coordinates `a` and `b`. -/
noncomputable def turnL (a b : σ) (t : ℝ) : EuclideanSpace ℝ σ →ₗ[ℝ] EuclideanSpace ℝ σ where
  toFun x := WithLp.toLp 2 (turn a b t x)
  map_add' x y := by
    ext i; simp only [turn, PiLp.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext i
    simp only [turn, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The rotation as a linear isometry. -/
noncomputable def turnI {a b : σ} (hab : a ≠ b) (t : ℝ) :
    EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ :=
  LinearIsometry.toLinearIsometryEquiv
    { turnL a b t with
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        exact sum_turn hab t x } rfl

lemma turnI_apply {a b : σ} (hab : a ≠ b) (t : ℝ) (x : EuclideanSpace ℝ σ) (i : σ) :
    turnI hab t x i = turn a b t x i := rfl

/-- The rotation of the sphere. -/
noncomputable def turnS {a b : σ} (hab : a ≠ b) (t : ℝ) (x : Sph σ) : Sph σ :=
  ⟨turnI hab t x, mem_sphere_zero_iff_norm.2 (by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 x.2)⟩

/-- The derivation `x_a ∂_b - x_b ∂_a`. -/
noncomputable def ang (a b : σ) : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ) :=
  (X a : MvPolynomial σ ℝ) • pderiv b - (X b : MvPolynomial σ ℝ) • pderiv a

omit [Fintype σ] [DecidableEq σ] in
lemma ang_apply (a b : σ) (f : MvPolynomial σ ℝ) :
    ang a b f = X a * pderiv b f - X b * pderiv a f := rfl

omit [Fintype σ] in
lemma hasDerivAt_turn {a b : σ} (hab : a ≠ b) (x : σ → ℝ) (f : MvPolynomial σ ℝ) (t : ℝ) :
    HasDerivAt (fun t => eval (turn a b t x) f) (eval (turn a b t x) (ang a b f)) t := by
  induction f using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const t r
  | add p q hp hq =>
    simp only [_root_.map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h1 : HasDerivAt (fun t => turn a b t x i) (eval (turn a b t x) (ang a b (X i))) t := by
      have h2 : eval (turn a b t x) (ang a b (X i)) =
          if i = a then -turn a b t x b else if i = b then turn a b t x a else 0 := by
        rw [ang_apply, pderiv_X, pderiv_X]
        by_cases h1 : i = a
        · subst h1; simp [hab]
        · by_cases h2 : i = b
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [h2]
      by_cases h1 : i = a
      · subst h1
        simp only [turn, ite_true, hab.symm, ite_false]
        exact (((Real.hasDerivAt_cos t).mul_const (x i)).sub
          ((Real.hasDerivAt_sin t).mul_const (x b))).congr_deriv (by ring)
      · by_cases h2 : i = b
        · subst h2
          simp only [turn, h1, ite_true, ite_false]
          exact (((Real.hasDerivAt_sin t).mul_const (x a)).add
            ((Real.hasDerivAt_cos t).mul_const (x i))).congr_deriv (by ring)
        · simp only [turn, h1, h2, ite_false]
          exact hasDerivAt_const t _
    have h3 := hp.mul h1
    simp only [_root_.map_mul, eval_X, Derivation.leibniz, _root_.map_add, smul_eq_mul]
    refine h3.congr_deriv ?_
    ring

omit [DecidableEq σ] in
/-- The integral of `(x_a ∂_b - x_b ∂_a) f` over the sphere is zero. -/
theorem mean_ang (a b : σ) (f : MvPolynomial σ ℝ) : mean (evS (ang a b f)) = 0 := by
  classical
  by_cases hab : a = b
  · subst hab
    rw [ang_apply, sub_self, _root_.map_zero]
    exact integral_zero _ _
  have hc : ∀ (g : MvPolynomial σ ℝ) t, Continuous fun x => evS g (turnS hab t x) := fun g t =>
    (evS g).continuous.comp (Continuous.subtype_mk
      ((turnI hab t).continuous.comp continuous_subtype_val) _)
  have hi : ∀ (g : MvPolynomial σ ℝ) t,
      Integrable (fun x => evS g (turnS hab t x)) (surf σ) := fun g t =>
    integrable_cont ⟨_, hc g t⟩
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := surf σ) (x₀ := (0 : ℝ))
    (s := Set.univ) (bound := fun _ => ‖evS (ang a b f)‖)
    (F := fun t x => evS f (turnS hab t x)) (F' := fun t x => evS (ang a b f) (turnS hab t x))
    Filter.univ_mem (Filter.Eventually.of_forall fun t => (hc f t).aestronglyMeasurable)
    (hi f 0) (hc _ 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x t _ => ContinuousMap.norm_coe_le_norm _ _)
    (integrable_const _)
    (Filter.Eventually.of_forall fun x t _ => by
      simp only [evS_apply]
      exact hasDerivAt_turn hab (fun i => x.1 i) f t)).2
  have h2 : (fun t => ∫ x, evS f (turnS hab t x) ∂(surf σ)) = fun _ => mean (evS f) :=
    funext fun t => mean_comp (turnI hab t) _ (fun x => rfl) _
  rw [h2, mean_comp (turnI hab 0) _ (fun x => rfl)] at h1
  exact h1.unique (hasDerivAt_const _ _)

end TripleCoincidence
