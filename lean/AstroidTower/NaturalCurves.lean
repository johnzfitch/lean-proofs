/-
"The Astroid Tower", Theorem 6.2, forward direction: the curves named in the theorem and their
natural equations. These are the epicycloids and hypocycloids (traces of a rolling circle), the
cycloid, the involute of the circle, the logarithmic spiral, and the two pseudo-cycloids. The
converse, that a curve with such a natural equation is an arc of one of them, is in
`Trichotomy.lean`.

The theorem is quoted from Cesàro in the paper, without proof.
-/
import AstroidTower.Intrinsic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace AstroidTower

open Complex Filter Topology Set
open scoped Real

/-! ### The curves of Theorem 6.2 -/

lemma sub_exp_eq (α β : ℝ) : exp (α * I) - exp (β * I) =
    ((2 * Real.sin ((α - β) / 2) : ℝ) : ℂ) * (I * exp (((α + β) / 2 : ℝ) * I)) := by
  have e1 : exp (α * I) = exp (((α + β) / 2 : ℝ) * I) * exp (((α - β) / 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : exp (β * I) = exp (((α + β) / 2 : ℝ) * I) * exp ((-((α - β) / 2) : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1, e2, Complex.exp_mul_I (((α - β) / 2 : ℝ) : ℂ),
    Complex.exp_mul_I ((-((α - β) / 2) : ℝ) : ℂ), ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- The trace `rolling R r` of a rolling circle: for `0 < r < R` the hypocycloid, and with `-r` in
place of `r` the epicycloid, where the circle of radius `r` rolls outside. -/
lemma rolling_linearAngle {R r : ℝ} (hr : r ≠ 0) : LinearAngle (rolling R r)
    (fun x => -2 * (R - r) * Real.sin (R / (2 * r) * x)) 1 (1 - R / (2 * r)) where
  unit := norm_one
  hasDerivAt x := by
    have h1 : ∀ c : ℝ, HasDerivAt (fun x : ℝ => exp ((c * x : ℝ) * I))
        (c * I * exp ((c * x : ℝ) * I)) x := fun c => by
      simpa using hasDerivAt_unit_exp 1 c x
    have h2 := ((h1 1).const_mul ((R : ℂ) - r)).fun_add ((h1 (1 - R / r)).const_mul (r : ℂ))
    have e : rolling R r = fun x : ℝ => ((R : ℂ) - r) * exp ((1 * x : ℝ) * I) +
        r * exp (((1 - R / r) * x : ℝ) * I) := by
      funext x
      rw [rolling, one_mul, show (1 - R / r) * x = x - R * x / r by ring]
    rw [e]
    refine h2.congr_deriv ?_
    have h3 := sub_exp_eq (1 * x) ((1 - R / r) * x)
    have a1 : (1 * x - (1 - R / r) * x) / 2 = R / (2 * r) * x := by field_simp; ring
    have a2 : (1 * x + (1 - R / r) * x) / 2 = (1 - R / (2 * r)) * x := by field_simp; ring
    rw [a1, a2] at h3
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    have h4 : (r : ℂ) * ((1 - R / r : ℝ) : ℂ) = -(R - r) := by push_cast; field_simp; ring
    have h5 : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
    rw [one_mul (exp (((1 - R / (2 * r)) * x : ℝ) * I)), h5]
    push_cast at h3 h4 ⊢
    linear_combination I * exp ((1 - R / r) * x * I) * h4 + I * (R - r) * h3 +
      2 * (R - r) * sin (R / (2 * r) * x) * exp ((1 - R / (2 * r)) * x * I) * I_sq

/-- The cycloid of a circle of radius `r` rolling on the real axis. -/
noncomputable def cycloid (r x : ℝ) : ℂ := ⟨r * (x - Real.sin x), r * (1 - Real.cos x)⟩

lemma cycloid_linearAngle (r : ℝ) :
    LinearAngle (cycloid r) (fun x => 2 * r * Real.sin (x / 2)) I (-(1 / 2)) where
  unit := norm_I
  hasDerivAt x := by
    have h1 : HasDerivAt (fun x : ℝ => r * (x - Real.sin x)) (r * (1 - Real.cos x)) x :=
      ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).const_mul r
    have h2 : HasDerivAt (fun x : ℝ => r * (1 - Real.cos x)) (r * Real.sin x) x := by
      simpa using ((Real.hasDerivAt_cos x).const_sub 1).const_mul r
    have h3 := h1.ofReal_comp.fun_add (h2.ofReal_comp.mul_const I)
    have e : cycloid r = fun x : ℝ =>
        ((r * (x - Real.sin x) : ℝ) : ℂ) + ((r * (1 - Real.cos x) : ℝ) : ℂ) * I :=
      funext fun x => Complex.mk_eq_add_mul_I _ _
    rw [e]
    refine h3.congr_deriv ?_
    have h4 := sub_exp_eq 0 (-x)
    rw [show (0 - -x) / 2 = x / 2 by ring, show (0 + -x) / 2 = -(1 / 2) * x by ring,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, exp_neg_mul_I, Complex.mk_eq_add_mul_I] at h4
    push_cast at h4 ⊢
    linear_combination (r : ℂ) * h4

/-- The involute of the circle of radius `k`: the end of a thread unwound from the circle, the point
`k e^{ix}` of contact minus the unwound length `kx` along the tangent `i e^{ix}`. -/
noncomputable def circleInvolute (k x : ℝ) : ℂ := k * exp (x * I) - (k * x : ℝ) * (I * exp (x * I))

lemma circleInvolute_linearAngle (k : ℝ) :
    LinearAngle (circleInvolute k) (fun x => k * x) 1 1 where
  unit := norm_one
  hasDerivAt x := by
    have h1 : HasDerivAt (fun x : ℝ => exp (x * I)) (I * exp (x * I)) x := by
      simpa using hasDerivAt_unit_exp 1 1 x
    have h2 : HasDerivAt (fun x : ℝ => ((k * x : ℝ) : ℂ)) (k : ℂ) x := by
      simpa using ((hasDerivAt_id x).const_mul k).ofReal_comp
    have h3 := (h1.const_mul (k : ℂ)).fun_sub (h2.fun_mul (h1.const_mul I))
    refine h3.congr_deriv ?_
    rw [one_mul, one_mul]; push_cast
    linear_combination (-(k * x * exp (x * I)) : ℂ) * I_sq

/-- The logarithmic spiral `r = e^{Ax}`, `x` the polar angle. -/
noncomputable def logSpiral (A x : ℝ) : ℂ := (Real.exp (A * x) : ℝ) * exp (x * I)

lemma logSpiral_linearAngle (A : ℝ) : LinearAngle (logSpiral A)
    (fun x => √(A ^ 2 + 1) * Real.exp (A * x)) ((A + I) / √(A ^ 2 + 1)) 1 where
  unit := by
    have h : (0 : ℝ) < A ^ 2 + 1 := by positivity
    have h1 : ‖(A : ℂ) + I‖ = √(A ^ 2 + 1) := by
      have := Complex.norm_add_mul_I A 1
      simpa using this
    rw [norm_div, h1, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_self (Real.sqrt_pos.2 h).ne'
  hasDerivAt x := by
    have hs : ((√(A ^ 2 + 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < A ^ 2 + 1)).ne'
    have h1 : HasDerivAt (fun x : ℝ => exp (x * I)) (I * exp (x * I)) x := by
      simpa using hasDerivAt_unit_exp 1 1 x
    have h2 : HasDerivAt (fun x : ℝ => ((Real.exp (A * x) : ℝ) : ℂ))
        ((Real.exp (A * x) * A : ℝ) : ℂ) x := by
      simpa using (((hasDerivAt_id x).const_mul A).exp).ofReal_comp
    refine (h2.fun_mul h1).congr_deriv ?_
    rw [one_mul]
    simp only [ofReal_mul]
    field_simp

/-- The first pseudo-cycloid `e^{-iβx}(α cosh αx + iβ sinh αx)`. It has a cusp at `x = 0`. -/
noncomputable def pseudoCycloid₁ (α β x : ℝ) : ℂ :=
  (α * Real.cosh (α * x) + β * Real.sinh (α * x) * I) * exp ((-β * x : ℝ) * I)

/-- The second pseudo-cycloid `e^{-iβx}(α sinh αx + iβ cosh αx)`. It has no cusp. -/
noncomputable def pseudoCycloid₂ (α β x : ℝ) : ℂ :=
  (α * Real.sinh (α * x) + β * Real.cosh (α * x) * I) * exp ((-β * x : ℝ) * I)

lemma hasDerivAt_cosh_mul (α x : ℝ) : HasDerivAt (fun x : ℝ => ((Real.cosh (α * x) : ℝ) : ℂ))
    ((Real.sinh (α * x) * α : ℝ) : ℂ) x := by
  simpa using (((hasDerivAt_id x).const_mul α).cosh).ofReal_comp

lemma hasDerivAt_sinh_mul (α x : ℝ) : HasDerivAt (fun x : ℝ => ((Real.sinh (α * x) : ℝ) : ℂ))
    ((Real.cosh (α * x) * α : ℝ) : ℂ) x := by
  simpa using (((hasDerivAt_id x).const_mul α).sinh).ofReal_comp

lemma pseudoCycloid₁_linearAngle (α β : ℝ) : LinearAngle (pseudoCycloid₁ α β)
    (fun x => (α ^ 2 + β ^ 2) * Real.sinh (α * x)) 1 (-β) where
  unit := norm_one
  hasDerivAt x := by
    have h1 : HasDerivAt (fun x : ℝ => exp ((-β * x : ℝ) * I))
        (((-β : ℝ) : ℂ) * I * exp ((-β * x : ℝ) * I)) x := by
      simpa using hasDerivAt_unit_exp 1 (-β) x
    have h2 := (((hasDerivAt_cosh_mul α x).const_mul (α : ℂ)).fun_add
      (((hasDerivAt_sinh_mul α x).const_mul (β : ℂ)).mul_const I)).fun_mul h1
    refine h2.congr_deriv ?_
    rw [one_mul]
    simp only [ofReal_mul, ofReal_add, ofReal_pow, ofReal_neg]
    linear_combination (-(β ^ 2 * Real.sinh (α * x) * exp (-β * x * I)) : ℂ) * I_sq

lemma pseudoCycloid₂_linearAngle (α β : ℝ) : LinearAngle (pseudoCycloid₂ α β)
    (fun x => (α ^ 2 + β ^ 2) * Real.cosh (α * x)) 1 (-β) where
  unit := norm_one
  hasDerivAt x := by
    have h1 : HasDerivAt (fun x : ℝ => exp ((-β * x : ℝ) * I))
        (((-β : ℝ) : ℂ) * I * exp ((-β * x : ℝ) * I)) x := by
      simpa using hasDerivAt_unit_exp 1 (-β) x
    have h2 := (((hasDerivAt_sinh_mul α x).const_mul (α : ℂ)).fun_add
      (((hasDerivAt_cosh_mul α x).const_mul (β : ℂ)).mul_const I)).fun_mul h1
    refine h2.congr_deriv ?_
    rw [one_mul]
    simp only [ofReal_mul, ofReal_add, ofReal_pow, ofReal_neg]
    linear_combination (-(β ^ 2 * Real.cosh (α * x) * exp (-β * x * I)) : ℂ) * I_sq

/-! ### Their natural equations -/

/-- **Theorem 6.2**, forward direction, epi- and hypocycloids. On the arc between two cusps of the
trace of a circle of radius `r` rolling on a circle of radius `R` (outside for `r < 0`), with `s`
measured from the middle `x₀ = πr/R` of the arc:
`ρ² = -(R/(R-2r))² s² + (4r(R-r)/(R-2r))²`. -/
theorem rolling_natural {R r x : ℝ} (hR : R ≠ 0) (hr : r ≠ 0) (hRr : R ≠ r) (hR2 : R - 2 * r ≠ 0)
    (hx : R / (2 * r) * x ∈ Ioo 0 π) :
    curvRadius (rolling R r) x ^ 2 =
      -(R / (R - 2 * r)) ^ 2 * arcLength (rolling R r) (π * r / R) x ^ 2 +
        (4 * r * (R - r) / (R - 2 * r)) ^ 2 := by
  have hκ : R / (2 * r) * (π * r / R) = π / 2 := by field_simp
  have hs0 : 0 < Real.sin (R / (2 * r) * x) := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hS : ∀ y, HasDerivAt (fun y : ℝ => 4 * r * (R - r) / R * Real.cos (R / (2 * r) * y))
      (-2 * (R - r) * Real.sin (R / (2 * r) * y)) y := fun y => by
    have h1 := (((hasDerivAt_id y).const_mul (R / (2 * r))).cos).const_mul (4 * r * (R - r) / R)
    refine h1.congr_deriv ?_
    simp only [id]; field_simp; ring
  have hsgn : ∀ y ∈ uIcc (π * r / R) x, 0 ≤ Real.sin (R / (2 * r) * y) := by
    intro y hy
    have h1 : R / (2 * r) * y ∈ uIcc (R / (2 * r) * (π * r / R)) (R / (2 * r) * x) := by
      rw [← Set.image_const_mul_uIcc]; exact mem_image_of_mem _ hy
    rw [hκ] at h1
    have h2 := uIcc_subset_Icc (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
      π / 2 ∈ Icc 0 π) (Ioo_subset_Icc_self hx) h1
    exact Real.sin_nonneg_of_nonneg_of_le_pi h2.1 h2.2
  have hdiff : R - r ≠ 0 := sub_ne_zero.2 hRr
  have harc : arcLength (rolling R r) (π * r / R) x ^ 2 =
      (4 * r * (R - r) / R * Real.cos (R / (2 * r) * x)) ^ 2 := by
    rcases lt_or_gt_of_ne hdiff with hd | hd
    · rw [(rolling_linearAngle hr).arcLength_eq (ε := 1) (by fun_prop) hS (by norm_num)
        fun y hy => by have := hsgn y hy; nlinarith, hκ, Real.cos_pi_div_two]; ring
    · rw [(rolling_linearAngle hr).arcLength_eq (ε := -1) (by fun_prop) hS (by norm_num)
        fun y hy => by have := hsgn y hy; nlinarith, hκ, Real.cos_pi_div_two]; ring
  rw [(rolling_linearAngle hr).curvRadius_eq (by fun_prop)
    (mul_ne_zero (mul_ne_zero (by norm_num) hdiff) hs0.ne'), sq_abs, harc]
  have hsq := Real.sin_sq_add_cos_sq (R / (2 * r) * x)
  have hp : 1 - R / (2 * r) = -(R - 2 * r) / (2 * r) := by field_simp; ring
  rw [hp]
  generalize Real.sin (R / (2 * r) * x) = u at *
  generalize Real.cos (R / (2 * r) * x) = v at *
  field_simp
  linear_combination 16 * hsq

/-- **Theorem 6.2**: the coefficient `a = -(R/(R+2r))²` of an epicycloid lies in `(-1, 0)`. -/
lemma epicycloid_index {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    -1 < -(R / (R - 2 * -r)) ^ 2 ∧ -(R / (R - 2 * -r)) ^ 2 < 0 := by
  have h1 : R / (R - 2 * -r) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h2 : 0 < R / (R - 2 * -r) := div_pos hR (by linarith)
  constructor <;> nlinarith

/-- **Theorem 6.2**: the coefficient `a = -(R/(R-2r))²` of a hypocycloid, `0 < r < R`, `r ≠ R/2`, is
less than `-1`. For `r = R/2` the hypocycloid is a segment. -/
lemma hypocycloid_index {R r : ℝ} (hr : 0 < r) (hrR : r < R) (h2 : R - 2 * r ≠ 0) :
    -(R / (R - 2 * r)) ^ 2 < -1 := by
  rw [neg_lt_neg_iff, div_pow, one_lt_div (by positivity)]
  nlinarith

/-- **Theorem 6.2**, the cycloid: `ρ² = -s² + 16r²` on the arc `0 < x < 2π`, with `s` measured from
the top `x = π`. -/
theorem cycloid_natural {r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo 0 (2 * π)) :
    curvRadius (cycloid r) x ^ 2 = -arcLength (cycloid r) π x ^ 2 + 16 * r ^ 2 := by
  have hs0 : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hS : ∀ y, HasDerivAt (fun y : ℝ => -4 * r * Real.cos (y / 2))
      (2 * r * Real.sin (y / 2)) y := fun y => by
    refine ((((hasDerivAt_id y).div_const 2).cos).const_mul (-4 * r)).congr_deriv ?_
    simp only [id]; ring
  rw [(cycloid_linearAngle r).curvRadius_eq (by fun_prop) (by positivity), sq_abs,
    (cycloid_linearAngle r).arcLength_eq (ε := 1) (by fun_prop) hS (by norm_num), one_mul,
    Real.cos_pi_div_two]
  · linear_combination 16 * r ^ 2 * Real.sin_sq_add_cos_sq (x / 2)
  · intro y hy
    have h2 := uIcc_subset_Icc (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
      π ∈ Icc 0 (2 * π)) (Ioo_subset_Icc_self hx) hy
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := y / 2) (by linarith [h2.1])
      (by linarith [h2.2])
    positivity

/-- **Theorem 6.2**, the involute of the circle of radius `k`: `ρ² = 2k s`, with `s` measured from
its cusp `x = 0`. -/
theorem circleInvolute_natural {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    curvRadius (circleInvolute k) x ^ 2 = 2 * k * arcLength (circleInvolute k) 0 x := by
  have hS : ∀ y, HasDerivAt (fun y : ℝ => k * y ^ 2 / 2) (k * y) y := fun y => by
    refine (((hasDerivAt_pow 2 y).const_mul k).div_const 2).congr_deriv ?_
    push_cast; ring
  rw [(circleInvolute_linearAngle k).curvRadius_eq (by fun_prop) (by positivity), sq_abs,
    (circleInvolute_linearAngle k).arcLength_eq (ε := 1) (by fun_prop) hS (by norm_num)]
  · ring
  · intro y hy
    rw [uIcc_of_le hx.le] at hy
    have := hy.1
    positivity

/-- **Theorem 6.2**, the logarithmic spiral `r = e^{Ax}`: `ρ² = A²(s + s₀)²`, where `s` is measured
from the parameter `x₀` and `s₀` is the length from the pole to `x₀`. The discriminant is zero. -/
theorem logSpiral_natural {A : ℝ} (hA : 0 < A) (x₀ x : ℝ) : curvRadius (logSpiral A) x ^ 2 =
    A ^ 2 * (arcLength (logSpiral A) x₀ x + √(A ^ 2 + 1) / A * Real.exp (A * x₀)) ^ 2 := by
  have hq : 0 < √(A ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hS : ∀ y, HasDerivAt (fun y : ℝ => √(A ^ 2 + 1) / A * Real.exp (A * y))
      (√(A ^ 2 + 1) * Real.exp (A * y)) y := fun y => by
    refine ((((hasDerivAt_id y).const_mul A).exp).const_mul (√(A ^ 2 + 1) / A)).congr_deriv ?_
    simp only [id]; field_simp
  rw [(logSpiral_linearAngle A).curvRadius_eq (by fun_prop) (by positivity), sq_abs,
    (logSpiral_linearAngle A).arcLength_eq (ε := 1) (by fun_prop) hS (by norm_num)
      (fun y _ => by positivity)]
  field_simp
  ring

/-- **Theorem 6.2**, the pseudo-cycloid with a cusp:
`ρ² = (α²/β²)(s + s₀)² - (α²+β²)²/β²` with `s` measured from the cusp and `s₀ = (α²+β²)/α`. The
discriminant is positive. -/
theorem pseudoCycloid₁_natural {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    curvRadius (pseudoCycloid₁ α β) x ^ 2 =
      (α / β) ^ 2 * (arcLength (pseudoCycloid₁ α β) 0 x + (α ^ 2 + β ^ 2) / α) ^ 2 -
        ((α ^ 2 + β ^ 2) / β) ^ 2 := by
  have hS : ∀ y, HasDerivAt (fun y : ℝ => (α ^ 2 + β ^ 2) / α * Real.cosh (α * y))
      ((α ^ 2 + β ^ 2) * Real.sinh (α * y)) y := fun y => by
    refine ((((hasDerivAt_id y).const_mul α).cosh).const_mul ((α ^ 2 + β ^ 2) / α)).congr_deriv ?_
    simp only [id]; field_simp
  have hs0 : 0 < Real.sinh (α * x) := Real.sinh_pos_iff.2 (by positivity)
  rw [(pseudoCycloid₁_linearAngle α β).curvRadius_eq (by fun_prop) (by positivity), sq_abs,
    (pseudoCycloid₁_linearAngle α β).arcLength_eq (ε := 1) (by fun_prop) hS (by norm_num)]
  · rw [mul_zero, Real.cosh_zero]
    have := Real.cosh_sq (α * x)
    field_simp
    linear_combination -this
  · intro y hy
    rw [uIcc_of_le hx.le] at hy
    have := Real.sinh_nonneg_iff.2 (mul_nonneg hα.le hy.1)
    positivity

/-- **Theorem 6.2**, the pseudo-cycloid without cusp: `ρ² = (α²/β²) s² + (α²+β²)²/β²` with `s`
measured from the vertex `x = 0`. The discriminant is negative. -/
theorem pseudoCycloid₂_natural {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    curvRadius (pseudoCycloid₂ α β) x ^ 2 =
      (α / β) ^ 2 * arcLength (pseudoCycloid₂ α β) 0 x ^ 2 + ((α ^ 2 + β ^ 2) / β) ^ 2 := by
  have hS : ∀ y, HasDerivAt (fun y : ℝ => (α ^ 2 + β ^ 2) / α * Real.sinh (α * y))
      ((α ^ 2 + β ^ 2) * Real.cosh (α * y)) y := fun y => by
    refine ((((hasDerivAt_id y).const_mul α).sinh).const_mul ((α ^ 2 + β ^ 2) / α)).congr_deriv ?_
    simp only [id]; field_simp
  have hc := Real.cosh_pos (α * x)
  rw [(pseudoCycloid₂_linearAngle α β).curvRadius_eq (by fun_prop) (by positivity), sq_abs,
    (pseudoCycloid₂_linearAngle α β).arcLength_eq (ε := 1) (by fun_prop) hS (by norm_num)
      (fun y _ => by have := Real.cosh_pos (α * y); positivity)]
  rw [mul_zero, Real.sinh_zero]
  have := Real.cosh_sq (α * x)
  field_simp
  linear_combination this

end AstroidTower
