/-
"The Astroid Tower", Remark 6.1 (Krause's chart: arc length against contingency angle) and the
natural equation of the clothoid in Remark 8.1.

The contingency angle is the integral of `ds/ρ`. For the clothoid `s² = 2aε` with `a = 1/π`, for the
involute of the circle of radius `k` it is `kε² = 2s`.
-/
import AstroidTower.Clothoid
import AstroidTower.NaturalCurves

namespace AstroidTower

open Complex MeasureTheory Set
open scoped Real

/-- The contingency angle, the total turning `∫ ds/ρ` of the tangent from the parameter `x₀`. -/
noncomputable def contingency (γ : ℝ → ℂ) (x₀ x : ℝ) : ℝ :=
  ∫ y in x₀..x, ‖deriv γ y‖ / curvRadius γ y

lemma clothoid_deriv : deriv clothoid = fun v : ℝ => exp ((π * v ^ 2 / 2 : ℝ) * I) :=
  funext fun v => by
    rw [(hasDerivAt_clothoid v).1.deriv]; congr 1; push_cast; ring

/-- **Remark 8.1**: the parameter `v` of the clothoid is its arc length `s`, and the natural
equation is `ρ s = a²` with `a² = 1/π`. -/
theorem clothoid_natural {v : ℝ} (hv : 0 < v) :
    arcLength clothoid 0 v = v ∧ curvRadius clothoid v * arcLength clothoid 0 v = 1 / π := by
  have hn : ∀ x, ‖deriv clothoid x‖ = 1 := fun x => by
    rw [clothoid_deriv, Complex.norm_exp_ofReal_mul_I]
  have hs : arcLength clothoid 0 v = v := by
    rw [arcLength, intervalIntegral.integral_congr fun x _ => hn x]; simp
  refine ⟨hs, ?_⟩
  have h1 : HasDerivAt (deriv clothoid) (((π * v : ℝ) : ℂ) * I * exp ((π * v ^ 2 / 2 : ℝ) * I))
      v := by
    rw [clothoid_deriv]
    have h2 : HasDerivAt (fun v : ℝ => π * v ^ 2 / 2) (π * v) v := by
      refine (((hasDerivAt_pow 2 v).const_mul π).div_const 2).congr_deriv ?_
      push_cast; ring
    refine (h2.ofReal_comp.mul_const I).cexp.congr_deriv ?_
    ring
  have h3 : starRingEnd ℂ (deriv clothoid v) * deriv (deriv clothoid) v =
      ((π * v : ℝ) : ℂ) * I := by
    rw [h1.deriv, clothoid_deriv]
    have h4 : starRingEnd ℂ (exp ((π * v ^ 2 / 2 : ℝ) * I)) * exp ((π * v ^ 2 / 2 : ℝ) * I) =
        1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      norm_num
    linear_combination ((π * v : ℝ) : ℂ) * I * h4
  have hpos : 0 < π * v := by positivity
  rw [hs, curvRadius, hn, h3, Complex.im_ofReal_mul, I_im, mul_one, abs_of_pos hpos]
  field_simp

/-- **Remark 6.1**: the clothoid has the equation `s² = 2aε`, `a = 1/π`, in arc length and
contingency angle, a parabola. -/
theorem clothoid_contingency {v : ℝ} (hv : 0 < v) :
    arcLength clothoid 0 v ^ 2 = 2 * (1 / π) * contingency clothoid 0 v := by
  have h1 : ∀ x ∈ uIoc 0 v, ‖deriv clothoid x‖ / curvRadius clothoid x = π * x := by
    intro x hx
    rw [uIoc_of_le hv.le] at hx
    obtain ⟨h2, h3⟩ := clothoid_natural hx.1
    rw [h2] at h3
    have hx0 := hx.1.ne'
    rw [clothoid_deriv, Complex.norm_exp_ofReal_mul_I, eq_div_of_mul_eq hx0 h3]
    field_simp
  rw [(clothoid_natural hv).1, contingency, intervalIntegral.integral_congr_ae
    (ae_of_all _ h1), intervalIntegral.integral_const_mul, integral_id]
  field_simp; ring

/-- **Remark 6.1**: the involute of the circle of radius `k` has the equation `kε² = 2s` in arc
length and contingency angle, a parabola. -/
theorem circleInvolute_contingency {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    k * contingency (circleInvolute k) 0 x ^ 2 = 2 * arcLength (circleInvolute k) 0 x := by
  have h1 : ∀ y ∈ uIoc 0 x, ‖deriv (circleInvolute k) y‖ / curvRadius (circleInvolute k) y = 1 := by
    intro y hy
    rw [uIoc_of_le hx.le] at hy
    have hy0 : k * y ≠ 0 := (mul_pos hk hy.1).ne'
    rw [(circleInvolute_linearAngle k).norm_deriv,
      (circleInvolute_linearAngle k).curvRadius_eq (by fun_prop) hy0, div_one]
    exact div_self (abs_ne_zero.2 hy0)
  have h2 : contingency (circleInvolute k) 0 x = x := by
    rw [contingency, intervalIntegral.integral_congr_ae (ae_of_all _ h1)]; simp
  have h3 := circleInvolute_natural hk hx
  rw [(circleInvolute_linearAngle k).curvRadius_eq (by fun_prop) (mul_pos hk hx).ne', sq_abs,
    div_one] at h3
  rw [h2]
  have h4 : k * (k * x ^ 2) = k * (2 * arcLength (circleInvolute k) 0 x) := by
    linear_combination h3
  exact mul_left_cancel₀ hk.ne' h4

end AstroidTower
