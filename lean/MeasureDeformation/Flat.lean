/-
"Spectral Foundations of the Bridge Theorem" (supplement to "The Measure Deformation Bridge"),
Remark 3.1, the last paragraph: the recency expression in the coordinate `t = log y`, with the flat
measure `dt`.

* `flat_expr`: in the coordinate `t = log y` the expression `-y^{2-k} (y^k f')'` is
  `-∂_t² + (1-k)∂_t`.
* `flat_symmetric_iff`: on `L²(ℝ, dt)` this operator is symmetric exactly when `k = 1`. So the flat
  measure singles out the value 1, whatever the weight of the form is.

The paper calls `k = 1` the self-adjointness condition. Symmetry on `C_c^∞(ℝ)` is necessary for it,
and at `k = 1` the operator is `-∂_t²`, which is self-adjoint (`schroedinger_isSelfAdjoint`).
-/
import MeasureDeformation.Friedrichs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace MeasureDeformation

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ContDiff

/-- **`L_k` in the coordinate `t = log y`** (Remark 3.1): for `f(y) = g(log y)`,
`-y^{2-k} (y^k f')' = -g'' + (1-k) g'` at `y = e^t`. -/
theorem flat_expr (k : ℝ) {g g' g'' : ℝ → ℂ} (h1 : ∀ t, HasDerivAt g (g' t) t)
    (h2 : ∀ t, HasDerivAt g' (g'' t) t) (t : ℝ) :
    recExpr k (fun y => g (Real.log y)) (Real.exp t) = -g'' t + (1 - k) • g' t := by
  have hy := Real.exp_pos t
  have h3 : ∀ y : ℝ, 0 < y → y ^ k • deriv (fun y => g (Real.log y)) y =
      y ^ (k - 1) • g' (Real.log y) := fun y hy => by
    have h : HasDerivAt (fun y => g (Real.log y)) (y⁻¹ • g' (Real.log y)) y :=
      (h1 (Real.log y)).scomp y (Real.hasDerivAt_log hy.ne')
    rw [h.deriv, smul_smul, Real.rpow_sub_one hy.ne', div_eq_mul_inv]
  have h4 : HasDerivAt (fun y => y ^ (k - 1) • g' (Real.log y))
      (Real.exp t ^ (k - 1) • ((Real.exp t)⁻¹ • g'' (Real.log (Real.exp t))) +
        ((k - 1) * Real.exp t ^ (k - 1 - 1)) • g' (Real.log (Real.exp t))) (Real.exp t) :=
    (Real.hasDerivAt_rpow_const (p := k - 1) (.inl hy.ne')).smul
      ((h2 _).scomp _ (Real.hasDerivAt_log hy.ne'))
  have h5 : (fun y => y ^ k • deriv (fun y => g (Real.log y)) y) =ᶠ[𝓝 (Real.exp t)]
      fun y => y ^ (k - 1) • g' (Real.log y) := by
    filter_upwards [eventually_gt_nhds hy] with y hy
    exact h3 y hy
  rw [recExpr, h5.deriv_eq, h4.deriv, Real.log_exp, Real.rpow_sub_one hy.ne' (k - 1),
    smul_add, smul_smul, smul_smul, smul_smul]
  have h6 : Real.exp t ^ (2 - k) * Real.exp t ^ (k - 1) = Real.exp t := by
    rw [← Real.rpow_add hy]; ring_nf; exact Real.rpow_one _
  have h7 : Real.exp t ^ (2 - k) * Real.exp t ^ (k - 1) * (Real.exp t)⁻¹ = 1 := by
    rw [h6, mul_inv_cancel₀ hy.ne']
  have h8 : Real.exp t ^ (2 - k) * ((k - 1) * (Real.exp t ^ (k - 1) / Real.exp t)) = k - 1 := by
    rw [div_eq_mul_inv]; linear_combination (k - 1) * h7
  rw [h7, h8, one_smul, neg_add, ← neg_smul, neg_sub]

/-- The operator `-∂_t² + (1-k)∂_t` on `C_c^∞(ℝ)`. -/
noncomputable def flatTest (k : ℝ) : TestFun univ →ₗ[ℂ] TestFun univ :=
  -(testD univ ∘ₗ testD univ) + ((1 - k : ℝ) : ℂ) • testD univ

/-- There is a test function whose derivative is not zero. -/
lemma exists_testD_ne : ∃ φ : TestFun univ, testD univ φ ≠ 0 := by
  obtain ⟨f, -, hc, hf, -, h1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 (0 : ℝ))
  set φ : TestFun univ := ⟨fun t => (f t : ℂ), Complex.ofRealCLM.contDiff.comp hf,
    hc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp), subset_univ _⟩ with hφ
  refine ⟨φ, fun h => ?_⟩
  have h2 : ∀ t, deriv (φ : ℝ → ℂ) t = 0 := fun t => congrFun (congrArg Subtype.val h) t
  have h3 : ∀ t, f t = 1 := fun t => by
    have h4 : (f t : ℂ) = f 0 := is_const_of_deriv_eq_zero (test_differentiable φ) h2 t 0
    rw [h1] at h4
    exact_mod_cast h4
  refine hc.isCompact.ne_univ (eq_univ_of_forall fun t => subset_tsupport f ?_)
  rw [Function.mem_support, h3]
  exact one_ne_zero

/-- **The self-adjointness condition on the flat measure** (Remark 3.1): `-∂_t² + (1-k)∂_t` is
symmetric on `C_c^∞(ℝ) ⊂ L²(ℝ, dt)` exactly when `k = 1`. -/
theorem flat_symmetric_iff (k : ℝ) :
    (∀ φ ψ : TestFun univ, ⟪toL2 (flatTest k φ), toL2 ψ⟫_ℂ = ⟪toL2 φ, toL2 (flatTest k ψ)⟫_ℂ) ↔
      k = 1 := by
  have h : ∀ φ ψ : TestFun univ, ⟪toL2 (flatTest k φ), toL2 ψ⟫_ℂ =
      ⟪toL2 φ, toL2 (flatTest k ψ)⟫_ℂ - 2 * (1 - k : ℝ) * ⟪toL2 φ, toL2 (testD univ ψ)⟫_ℂ := by
    intro φ ψ
    have e : ∀ χ : TestFun univ, toL2 (flatTest k χ) =
        -toL2 (testD univ (testD univ χ)) + ((1 - k : ℝ) : ℂ) • toL2 (testD univ χ) := fun χ => by
      simp only [flatTest, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, map_add, map_neg, map_smul]
    rw [e, e, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left,
      inner_smul_right, inner_testD, inner_testD, inner_testD, Complex.conj_ofReal]
    ring
  refine ⟨fun h1 => ?_, fun h1 φ ψ => by rw [h, h1]; simp⟩
  obtain ⟨φ, hφ⟩ := exists_testD_ne
  have h2 := h (testD univ φ) φ
  rw [h1, eq_comm, sub_eq_self, mul_eq_zero, mul_eq_zero] at h2
  rcases h2 with (h2 | h2) | h2
  · exact absurd h2 two_ne_zero
  · have : 1 - k = 0 := by exact_mod_cast h2
    linarith
  · rw [inner_self_eq_zero] at h2
    exact absurd (toL2_injective (h2.trans (map_zero _).symm)) hφ

end MeasureDeformation
