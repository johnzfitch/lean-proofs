/-
"The Astroid Tower", Proposition 6.3 (parastroids and offset): curves given by a support function,
the effect of an offset on `ρ` and `s`, the offsets of the astroid, which satisfy no conic equation
in `(ρ, s)` and are oblique astroids exactly for `|a| < l/2`, their position outside and inside the
astroid, and their equation of degree 6.

The proposition is quoted from Loria in the paper, without proof. The oblique astroid is described
by its tangent lines: a segment of constant length slides with its ends on two fixed lines. That the
order of each offset is exactly 6 is in `ParallelOrder.lean`.
-/
import AstroidTower.Intrinsic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace AstroidTower

open Complex Filter Topology Set
open scoped Real

/-! ### Support functions -/

/-- The line with the normal angle `φ` at the signed distance `d` from the origin. -/
def lineAt (φ d : ℝ) : Set ℂ := {z | (z * exp ((-φ : ℝ) * I)).re = d}

/-- The curve with the support function `h`: the point `(h(φ) + i h'(φ)) e^{iφ}` on the tangent line
with the normal angle `φ`. -/
noncomputable def supportCurve (h : ℝ → ℝ) (φ : ℝ) : ℂ :=
  ((h φ : ℝ) + (deriv h φ : ℝ) * I) * exp (φ * I)

/-- The signed radius of curvature `ρ = h + h''`. -/
noncomputable def supportRadius (h : ℝ → ℝ) (φ : ℝ) : ℝ := h φ + deriv (deriv h) φ

/-- The signed arc length from the angle `φ₀`: the integral of `ρ`. -/
noncomputable def supportLength (h : ℝ → ℝ) (φ₀ φ : ℝ) : ℝ := ∫ x in φ₀..φ, supportRadius h x

lemma exp_mul_exp_neg (φ : ℝ) : exp (φ * I) * exp ((-φ : ℝ) * I) = 1 := by
  rw [← Complex.exp_add]; push_cast; rw [neg_mul, add_neg_cancel, Complex.exp_zero]

lemma supportCurve_mem (h : ℝ → ℝ) (φ : ℝ) : supportCurve h φ ∈ lineAt φ (h φ) := by
  change (supportCurve h φ * exp ((-φ : ℝ) * I)).re = h φ
  rw [supportCurve, mul_assoc, exp_mul_exp_neg, mul_one, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, I_re, mul_zero, add_zero]

/-- The derivative of the curve is `ρ` times the unit vector `i e^{iφ}`. So `lineAt φ (h φ)` is the
tangent line, `|ρ|` is the radius of curvature, and `ρ` is the derivative of the arc length. -/
lemma hasDerivAt_supportCurve {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (φ : ℝ) :
    HasDerivAt (supportCurve h) (supportRadius h φ * (I * exp (φ * I))) φ := by
  have h0 : Differentiable ℝ h := hh.differentiable two_ne_zero
  have h1 : Differentiable ℝ (deriv h) := by
    have : ContDiff ℝ (1 + 1) h := by simpa [one_add_one_eq_two] using hh
    exact ((contDiff_succ_iff_deriv.1 this).2.2).differentiable one_ne_zero
  have hE : HasDerivAt (fun x : ℝ => exp (x * I)) (I * exp (φ * I)) φ := by
    simpa using hasDerivAt_unit_exp 1 1 φ
  have h2 := (((h0 φ).hasDerivAt.ofReal_comp).fun_add
    (((h1 φ).hasDerivAt.ofReal_comp).mul_const I)).fun_mul hE
  refine h2.congr_deriv ?_
  rw [supportRadius]; push_cast
  linear_combination ((deriv h φ : ℝ) * exp (φ * I) : ℂ) * I_sq

/-- **Proposition 6.3**: the offset at the distance `a`, along the normal `e^{iφ}`, is the curve
with the support function `h + a`, and it changes `ρ` into `ρ + a` and `s` into `s + a(φ - φ₀)`.
The paper writes `s + aφ`, the difference is the choice of the origin of `s`. -/
theorem offset {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (a φ₀ φ : ℝ) :
    supportCurve (fun x => h x + a) φ = supportCurve h φ + a * exp (φ * I) ∧
      supportRadius (fun x => h x + a) φ = supportRadius h φ + a ∧
      supportLength (fun x => h x + a) φ₀ φ = supportLength h φ₀ φ + a * (φ - φ₀) := by
  have hd : deriv (fun x => h x + a) = deriv h := by
    funext x; exact deriv_add_const a
  have hr : ∀ x, supportRadius (fun x => h x + a) x = supportRadius h x + a := fun x => by
    rw [supportRadius, supportRadius, hd]; ring
  refine ⟨?_, hr φ, ?_⟩
  · rw [supportCurve, supportCurve, hd]; push_cast; ring
  · have hc : Continuous (supportRadius h) := by
      have h1 : ContDiff ℝ (1 + 1) h := by simpa [one_add_one_eq_two] using hh
      have h2 : ContDiff ℝ (0 + 1) (deriv h) := by
        simpa using (contDiff_succ_iff_deriv.1 h1).2.2
      exact hh.continuous.add ((contDiff_succ_iff_deriv.1 h2).2.2).continuous
    rw [supportLength, intervalIntegral.integral_congr fun x _ => hr x,
      intervalIntegral.integral_add (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, supportLength,
      smul_eq_mul]
    ring

/-! ### The astroid and its parallel curves -/

/-- The support function of the offset by `a` of the astroid of tangent length `l`. -/
noncomputable def offsetSupport (l a φ : ℝ) : ℝ := l / 2 * Real.sin (2 * φ) + a

lemma hasDerivAt_sin_two (l a φ : ℝ) :
    HasDerivAt (offsetSupport l a) (l * Real.cos (2 * φ)) φ := by
  have h := ((((hasDerivAt_id φ).const_mul 2).sin).const_mul (l / 2)).add_const a
  refine h.congr_deriv ?_
  simp only [id]; ring

lemma deriv_offsetSupport (l a : ℝ) :
    deriv (offsetSupport l a) = fun φ => l * Real.cos (2 * φ) :=
  funext fun φ => (hasDerivAt_sin_two l a φ).deriv

lemma contDiff_offsetSupport (l a : ℝ) : ContDiff ℝ 2 (offsetSupport l a) := by
  have : offsetSupport l a = fun φ => l / 2 * Real.sin (2 * φ) + a := rfl
  rw [this]; fun_prop

/-- The curve with the support function `(l/2) sin 2φ` is the regular astroid of tangent length `l`.
Its point with the normal angle `φ` is the point with the parameter `π/2 - φ`. -/
theorem supportCurve_astroid (l φ : ℝ) :
    supportCurve (offsetSupport l 0) φ = astroidCurve l (π / 2 - φ) := by
  rw [supportCurve, deriv_offsetSupport, astroidCurve, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub, offsetSupport]
  simp only
  rw [Real.sin_two_mul, Real.cos_two_mul']
  have e : exp (φ * I) = ⟨Real.cos φ, Real.sin φ⟩ := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
    · rw [Complex.exp_ofReal_mul_I_im]
  rw [e]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.im_ofReal_mul, I_re, I_im]
    ring
  · simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofReal_mul, I_re, I_im]
    ring

/-- The radius of curvature and the arc length, measured from `φ = π/4`, of the offsets. -/
theorem offset_rho_s (l a φ : ℝ) :
    supportRadius (offsetSupport l a) φ = -(3 * l / 2) * Real.sin (2 * φ) + a ∧
      supportLength (offsetSupport l a) (π / 4) φ =
        3 * l / 4 * Real.cos (2 * φ) + a * (φ - π / 4) := by
  have hr : ∀ x, supportRadius (offsetSupport l a) x = -(3 * l / 2) * Real.sin (2 * x) + a := by
    intro x
    have h1 : HasDerivAt (fun φ => l * Real.cos (2 * φ)) (-(2 * l) * Real.sin (2 * x)) x := by
      refine ((((hasDerivAt_id x).const_mul 2).cos).const_mul l).congr_deriv ?_
      simp only [id]; ring
    rw [supportRadius, deriv_offsetSupport, h1.deriv, offsetSupport]; ring
  refine ⟨hr φ, ?_⟩
  have h2 : ∀ x ∈ uIcc (π / 4) φ,
      HasDerivAt (fun x => 3 * l / 4 * Real.cos (2 * x) + a * (x - π / 4))
        (supportRadius (offsetSupport l a) x) x := by
    intro x _
    rw [hr]
    have h3 := (((hasDerivAt_id x).const_mul 2).cos).const_mul (3 * l / 4)
    have h4 := ((hasDerivAt_id x).sub_const (π / 4)).const_mul a
    refine (h3.fun_add h4).congr_deriv ?_
    simp only [id]; ring
  have hc : Continuous (supportRadius (offsetSupport l a)) := by
    rw [funext hr]; fun_prop
  rw [supportLength, intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (hc.intervalIntegrable _ _),
    show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two]
  ring

/-- **Proposition 6.3**: for `a ≠ 0` the intrinsic ellipse of the astroid does not go to a conic.
The pairs `(ρ + a, s + aφ)` satisfy no equation of degree 2, not even on a small interval `U` of the
parameter: all coefficients of such an equation are zero. -/
theorem offset_not_conic {l a : ℝ} (hl : l ≠ 0) (ha : a ≠ 0) {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) {A B C D E F : ℝ}
    (h : ∀ φ ∈ U, A * (supportRadius (offsetSupport l 0) φ + a) ^ 2 +
      B * (supportRadius (offsetSupport l 0) φ + a) *
        (supportLength (offsetSupport l 0) (π / 4) φ + a * φ) +
      C * (supportLength (offsetSupport l 0) (π / 4) φ + a * φ) ^ 2 +
      D * (supportRadius (offsetSupport l 0) φ + a) +
      E * (supportLength (offsetSupport l 0) (π / 4) φ + a * φ) + F = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 := by
  set ρ : ℝ → ℝ := fun φ => -(3 * l / 2) * Real.sin (2 * φ) + a with hρ
  set s : ℝ → ℝ := fun φ => 3 * l / 4 * Real.cos (2 * φ) + a * φ with hs
  set f : ℝ → ℝ := fun φ => A * ρ φ ^ 2 + B * ρ φ * s φ + C * s φ ^ 2 + D * ρ φ + E * s φ + F
    with hf
  have hfU : ∀ φ ∈ U, f φ = 0 := by
    intro φ hφ
    have h1 := h φ hφ
    rw [(offset_rho_s l 0 φ).1, (offset_rho_s l 0 φ).2, add_zero, zero_mul, add_zero] at h1
    exact h1
  have han : AnalyticOnNhd ℝ f univ := by
    intro x _
    have h1 : AnalyticAt ℝ (fun φ : ℝ => Real.sin (2 * φ)) x := by fun_prop
    have h2 : AnalyticAt ℝ (fun φ : ℝ => Real.cos (2 * φ)) x := by fun_prop
    simp only [hf, hρ, hs]
    fun_prop
  obtain ⟨φ₀, hφ₀⟩ := hne
  have hall : ∀ φ, f φ = 0 := by
    have h1 : f =ᶠ[𝓝 φ₀] 0 := by
      filter_upwards [hU.mem_nhds hφ₀] with x hx using hfU x hx
    exact fun φ => congrFun (han.eq_of_eventuallyEq analyticOnNhd_const h1) φ
  -- the shift `φ ↦ φ + kπ` changes `s` by `kaπ`
  have key : ∀ φ : ℝ, C = 0 ∧ B * ρ φ + E = 0 := by
    intro φ
    have hs1 : ∀ k : ℤ, Real.sin (2 * (φ + k * π)) = Real.sin (2 * φ) := fun k => by
      rw [show 2 * (φ + k * π) = 2 * φ + k * (2 * π) by ring, Real.sin_add_int_mul_two_pi]
    have hc1 : ∀ k : ℤ, Real.cos (2 * (φ + k * π)) = Real.cos (2 * φ) := fun k => by
      rw [show 2 * (φ + k * π) = 2 * φ + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
    have hv : ∀ k : ℤ, A * ρ φ ^ 2 + B * ρ φ * (s φ + a * π * k) + C * (s φ + a * π * k) ^ 2 +
        D * ρ φ + E * (s φ + a * π * k) + F = 0 := by
      intro k
      have h1 := hall (φ + k * π)
      simp only [hf, hρ, hs, hs1, hc1] at h1 ⊢
      linear_combination h1
    have v0 := hv 0
    have v1 := hv 1
    have v2 := hv (-1)
    push_cast at v0 v1 v2
    have haπ : a * π ≠ 0 := mul_ne_zero ha Real.pi_ne_zero
    have hC : C = 0 := by
      have : C * (a * π) ^ 2 = 0 := by linear_combination (v1 + v2 - 2 * v0) / 2
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 haπ)
    refine ⟨hC, ?_⟩
    have : (B * ρ φ + E) * (a * π) = 0 := by
      rw [hC] at v1 v2; linear_combination (v1 - v2) / 2
    exact (mul_eq_zero.1 this).resolve_right haπ
  have hC : C = 0 := (key 0).1
  have r0 : ρ 0 = a := by simp [hρ]
  have r1 : ρ (π / 4) = -(3 * l / 2) + a := by
    simp only [hρ]; rw [show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two]; ring
  have r2 : ρ (-(π / 4)) = 3 * l / 2 + a := by
    simp only [hρ]
    rw [show 2 * -(π / 4) = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]; ring
  have hB : B = 0 := by
    have h1 := (key 0).2
    have h2 := (key (π / 4)).2
    rw [r0] at h1; rw [r1] at h2
    have : B * l = 0 := by linear_combination (h1 - h2) * (2 / 3)
    exact (mul_eq_zero.1 this).resolve_right hl
  have hE : E = 0 := by have h1 := (key 0).2; rw [hB, zero_mul, zero_add] at h1; exact h1
  have hq : ∀ φ, A * ρ φ ^ 2 + D * ρ φ + F = 0 := fun φ => by
    have h1 := hall φ
    simp only [hf] at h1
    rw [hB, hC, hE] at h1; linear_combination h1
  have q0 := hq 0
  have q1 := hq (π / 4)
  have q2 := hq (-(π / 4))
  rw [r0] at q0; rw [r1] at q1; rw [r2] at q2
  have hA : A = 0 := by
    have : A * l ^ 2 = 0 := by linear_combination (q1 + q2 - 2 * q0) * (2 / 9)
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 hl)
  have hD : D = 0 := by
    have : D * l = 0 := by rw [hA] at q0 q2; linear_combination (q2 - q0) * (2 / 3)
    exact (mul_eq_zero.1 this).resolve_right hl
  refine ⟨hA, hB, hC, hD, hE, ?_⟩
  rw [hA, hD] at q0; linear_combination q0

/-! ### Oblique astroids -/

lemma mem_lineAt_polar (φ d t ψ : ℝ) :
    ((t : ℂ) * exp (ψ * I)) ∈ lineAt φ d ↔ t * Real.cos (ψ - φ) = d := by
  change ((t : ℂ) * exp (ψ * I) * exp ((-φ : ℝ) * I)).re = d ↔ _
  have : (t : ℂ) * exp (ψ * I) * exp ((-φ : ℝ) * I) = t * exp ((ψ - φ : ℝ) * I) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma dist_polar_sq (t₁ t₂ ψ₁ ψ₂ : ℝ) :
    dist ((t₁ : ℂ) * exp (ψ₁ * I)) (t₂ * exp (ψ₂ * I)) ^ 2 =
      t₁ ^ 2 + t₂ ^ 2 - 2 * t₁ * t₂ * Real.cos (ψ₁ - ψ₂) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_im, Real.cos_sub]
  linear_combination t₁ ^ 2 * Real.sin_sq_add_cos_sq ψ₁ + t₂ ^ 2 * Real.sin_sq_add_cos_sq ψ₂

/-- The curve with support function `h` is the envelope of a segment of length `L` that slides with
its ends on the lines through the origin with the directions `ψ₁` and `ψ₂`: each tangent line
carries such a segment, and each such segment lies on a tangent line. -/
def IsSlidingEnvelope (h : ℝ → ℝ) (ψ₁ ψ₂ L : ℝ) : Prop :=
  (∀ φ, ∃ t₁ t₂ : ℝ, (t₁ * exp (ψ₁ * I) : ℂ) ∈ lineAt φ (h φ) ∧
    (t₂ * exp (ψ₂ * I) : ℂ) ∈ lineAt φ (h φ) ∧
      dist (t₁ * exp (ψ₁ * I) : ℂ) (t₂ * exp (ψ₂ * I)) = L) ∧
  ∀ t₁ t₂ : ℝ, dist (t₁ * exp (ψ₁ * I) : ℂ) (t₂ * exp (ψ₂ * I)) = L →
    ∃ φ, (t₁ * exp (ψ₁ * I) : ℂ) ∈ lineAt φ (h φ) ∧ (t₂ * exp (ψ₂ * I) : ℂ) ∈ lineAt φ (h φ)

/-- An astroid, regular or oblique: the envelope of a segment of constant positive length whose ends
slide on two different lines through the origin. It is regular when the lines are perpendicular. -/
def IsAstroid (h : ℝ → ℝ) : Prop :=
  ∃ ψ₁ ψ₂ L : ℝ, Real.sin (ψ₁ - ψ₂) ≠ 0 ∧ 0 < L ∧ IsSlidingEnvelope h ψ₁ ψ₂ L

/-- **Proposition 6.3**, the explicit form: for `|a| < l/2` and `cos 2β = 2a/l`, `0 < 2β < π`, the
offset by `a` of the astroid of tangent length `l` is the envelope of a segment of length
`l sin 2β` that slides on the lines with the directions `π/4 + β` and `π/4 - β`. -/
theorem offset_sliding {l a β : ℝ} (hl : 0 < l) (hβ : Real.cos (2 * β) = 2 * a / l)
    (hs : 0 < Real.sin (2 * β)) :
    IsSlidingEnvelope (offsetSupport l a) (π / 4 + β) (π / 4 - β) (l * Real.sin (2 * β)) := by
  have ha : a = l / 2 * Real.cos (2 * β) := by rw [hβ]; field_simp
  have hprod : ∀ φ, l * Real.cos (π / 4 - β - φ) * Real.cos (π / 4 + β - φ) =
      offsetSupport l a φ := by
    intro φ
    have h1 := Real.cos_add (π / 4 - β - φ) (π / 4 + β - φ)
    have h2 := Real.cos_sub (π / 4 - β - φ) (π / 4 + β - φ)
    rw [show π / 4 - β - φ + (π / 4 + β - φ) = π / 2 - 2 * φ by ring,
      Real.cos_pi_div_two_sub] at h1
    rw [show π / 4 - β - φ - (π / 4 + β - φ) = -(2 * β) by ring, Real.cos_neg] at h2
    rw [offsetSupport, ha, h1, h2]; ring
  have hang : π / 4 + β - (π / 4 - β) = 2 * β := by ring
  constructor
  · intro φ
    refine ⟨l * Real.cos (π / 4 - β - φ), l * Real.cos (π / 4 + β - φ), ?_, ?_, ?_⟩
    · rw [mem_lineAt_polar]; exact hprod φ
    · rw [mem_lineAt_polar, ← hprod φ]; ring
    · rw [← sq_eq_sq₀ dist_nonneg (mul_pos hl hs).le, dist_polar_sq, hang]
      have h1 : Real.cos (π / 4 - β - φ) = Real.cos (π / 4 + β - φ) * Real.cos (2 * β) +
          Real.sin (π / 4 + β - φ) * Real.sin (2 * β) := by
        rw [← Real.cos_sub]; congr 1; ring
      rw [h1]
      linear_combination (l * Real.sin (2 * β)) ^ 2 * Real.sin_sq_add_cos_sq (π / 4 + β - φ) +
        (l * Real.cos (π / 4 + β - φ)) ^ 2 * -Real.sin_sq_add_cos_sq (2 * β)
  · intro t₁ t₂ h
    have h1 := congrArg (· ^ 2) h
    simp only [dist_polar_sq, hang] at h1
    -- `(t₂/l, (t₁ - t₂ cos 2β)/(l sin 2β))` is a point of the unit circle
    set x := t₂ / l with hx
    set y := (t₁ - t₂ * Real.cos (2 * β)) / (l * Real.sin (2 * β)) with hy
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      have h2 := Real.sin_sq_add_cos_sq (2 * β)
      rw [hx, hy, div_pow, div_pow, div_add_div _ _ (by positivity) (by positivity),
        div_eq_one_iff_eq (by positivity)]
      linear_combination l ^ 2 * h1 + t₂ ^ 2 * l ^ 2 * h2
    obtain ⟨u, hu⟩ := (Complex.norm_eq_one_iff (⟨x, y⟩ : ℂ)).1 (by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk, one_pow,
        ← hxy]; ring)
    have hux : Real.cos u = x := by
      have := congrArg Complex.re hu; rwa [Complex.exp_ofReal_mul_I_re] at this
    have huy : Real.sin u = y := by
      have := congrArg Complex.im hu; rwa [Complex.exp_ofReal_mul_I_im] at this
    have ht₂ : t₂ = l * Real.cos u := by rw [hux, hx]; field_simp
    have ht₁ : t₁ = l * Real.cos (u - 2 * β) := by
      rw [Real.cos_sub, hux, huy, hx, hy]; field_simp; ring
    refine ⟨π / 4 + β - u, ?_, ?_⟩
    · rw [mem_lineAt_polar, ← hprod, show π / 4 + β - (π / 4 + β - u) = u by ring,
        show π / 4 - β - (π / 4 + β - u) = u - 2 * β by ring, ht₁]
    · rw [mem_lineAt_polar, ← hprod, show π / 4 + β - (π / 4 + β - u) = u by ring,
        show π / 4 - β - (π / 4 + β - u) = u - 2 * β by ring, ht₂]; ring

/-- **Proposition 6.3**: the offset by `a` of the regular astroid of tangent length `l` is an
astroid, regular or oblique, if and only if `|a| < l/2`. For `|a| ≥ l/2` the paper calls the offset
a Parastroide. -/
theorem offset_isAstroid_iff {l : ℝ} (hl : 0 < l) (a : ℝ) :
    IsAstroid (offsetSupport l a) ↔ |a| < l / 2 := by
  constructor
  · rintro ⟨ψ₁, ψ₂, L, hψ, -, h, -⟩
    -- the tangent line parallel to one of the two lines is that line
    have key : ∀ ψ : ℝ, (∀ φ, ∃ t : ℝ, (t * exp (ψ * I) : ℂ) ∈ lineAt φ (offsetSupport l a φ)) →
        a = l / 2 * Real.sin (2 * ψ) := by
      intro ψ hψ
      obtain ⟨t, ht⟩ := hψ (ψ + π / 2)
      rw [mem_lineAt_polar, show ψ - (ψ + π / 2) = -(π / 2) by ring, Real.cos_neg,
        Real.cos_pi_div_two, mul_zero, offsetSupport,
        show 2 * (ψ + π / 2) = 2 * ψ + π by ring, Real.sin_add_pi] at ht
      linarith
    have h1 := key ψ₁ fun φ => by obtain ⟨t₁, _, h1, -⟩ := h φ; exact ⟨t₁, h1⟩
    have h2 := key ψ₂ fun φ => by obtain ⟨_, t₂, -, h2, -⟩ := h φ; exact ⟨t₂, h2⟩
    by_contra hge
    rw [not_lt, h1, abs_mul, abs_of_pos (half_pos hl)] at hge
    have hge' : 1 ≤ |Real.sin (2 * ψ₁)| := by
      by_contra hlt; rw [not_le] at hlt
      have := mul_lt_mul_of_pos_left hlt (half_pos hl)
      linarith
    have heq : Real.sin (2 * ψ₁) = Real.sin (2 * ψ₂) :=
      mul_left_cancel₀ (half_pos hl).ne' (h1.symm.trans h2)
    have hsq : Real.sin (2 * ψ₁) ^ 2 = 1 :=
      le_antisymm (Real.sin_sq_le_one _) (by rw [← sq_abs]; exact one_le_pow₀ hge')
    have hc1 : Real.cos (2 * ψ₁) = 0 := by
      have := Real.sin_sq_add_cos_sq (2 * ψ₁)
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hc2 : Real.cos (2 * ψ₂) = 0 := by
      have := Real.sin_sq_add_cos_sq (2 * ψ₂)
      rw [← heq] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hcos : Real.cos (2 * (ψ₁ - ψ₂)) = 1 := by
      rw [mul_sub, Real.cos_sub, hc1, hc2, ← heq]; linarith
    rw [Real.cos_two_mul'] at hcos
    have := Real.sin_sq_add_cos_sq (ψ₁ - ψ₂)
    exact hψ (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  · intro h
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    set x := 2 * a / l with hx
    have hx1 : -1 < x := by rw [hx, lt_div_iff₀ hl]; linarith
    have hx2 : x < 1 := by rw [hx, div_lt_one hl]; linarith
    set β := Real.arccos x / 2 with hβ
    have e : 2 * β = Real.arccos x := by rw [hβ]; ring
    have hc : Real.cos (2 * β) = 2 * a / l := by rw [e, Real.cos_arccos hx1.le hx2.le]
    have hs : 0 < Real.sin (2 * β) := by
      rw [e, Real.sin_arccos]; exact Real.sqrt_pos.2 (by nlinarith)
    refine ⟨π / 4 + β, π / 4 - β, l * Real.sin (2 * β), ?_, mul_pos hl hs,
      offset_sliding hl hc hs⟩
    rw [show π / 4 + β - (π / 4 - β) = 2 * β by ring]
    exact hs.ne'

/-- **Proposition 6.3**: the two lines of the oblique astroid make the angle `2β` with
`cos 2β = 2a/l`. So they are perpendicular only for `a = 0`, and for `0 < |a| < l/2` the astroid is
oblique. -/
theorem oblique_angle {l a ψ₁ ψ₂ L : ℝ} (hl : 0 < l) (hψ : Real.sin (ψ₁ - ψ₂) ≠ 0)
    (h : IsSlidingEnvelope (offsetSupport l a) ψ₁ ψ₂ L) : Real.cos (ψ₁ - ψ₂) = 0 ↔ a = 0 := by
  have key : ∀ ψ : ℝ, (∀ φ, ∃ t : ℝ, (t * exp (ψ * I) : ℂ) ∈ lineAt φ (offsetSupport l a φ)) →
      Real.sin (2 * ψ) = 2 * a / l := by
    intro ψ hψ
    obtain ⟨t, ht⟩ := hψ (ψ + π / 2)
    rw [mem_lineAt_polar, show ψ - (ψ + π / 2) = -(π / 2) by ring, Real.cos_neg,
      Real.cos_pi_div_two, mul_zero, offsetSupport,
      show 2 * (ψ + π / 2) = 2 * ψ + π by ring, Real.sin_add_pi] at ht
    field_simp; linarith
  have h1 := key ψ₁ fun φ => by obtain ⟨t₁, _, h1, -⟩ := h.1 φ; exact ⟨t₁, h1⟩
  have h2 := key ψ₂ fun φ => by obtain ⟨_, t₂, -, h2, -⟩ := h.1 φ; exact ⟨t₂, h2⟩
  -- `sin 2ψ₁ = sin 2ψ₂` and `ψ₁ ≠ ψ₂ mod π`, so `cos (ψ₁ + ψ₂) = 0`
  have h3 : Real.cos (ψ₁ + ψ₂) = 0 := by
    have e := Real.sin_sub_sin (2 * ψ₁) (2 * ψ₂)
    rw [h1, h2, sub_self, show (2 * ψ₁ - 2 * ψ₂) / 2 = ψ₁ - ψ₂ by ring,
      show (2 * ψ₁ + 2 * ψ₂) / 2 = ψ₁ + ψ₂ by ring] at e
    rcases mul_eq_zero.1 e.symm with h | h
    · exact absurd ((mul_eq_zero.1 h).resolve_left two_ne_zero) hψ
    · exact h
  have h4 : Real.sin (2 * ψ₁) = Real.sin (ψ₁ + ψ₂) * Real.cos (ψ₁ - ψ₂) := by
    rw [show 2 * ψ₁ = ψ₁ + ψ₂ + (ψ₁ - ψ₂) by ring, Real.sin_add, h3]; ring
  have h5 : Real.sin (ψ₁ + ψ₂) ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq (ψ₁ + ψ₂)
    rw [h, h3] at this; norm_num at this
  rw [h1] at h4
  constructor
  · intro h; rw [h, mul_zero] at h4; field_simp at h4; linarith
  · intro h
    rw [h, mul_zero, zero_div] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_left h5

/-! ### The two parallel curves -/

/-- **Proposition 6.3**: the offsets by `a` and `-a` are congruent, one is the other turned by a
right angle about the centre. -/
theorem offset_congruent (l a : ℝ) :
    range (supportCurve (offsetSupport l (-a))) =
      (fun z => I * z) '' range (supportCurve (offsetSupport l a)) := by
  have key : ∀ φ, supportCurve (offsetSupport l (-a)) φ =
      I * supportCurve (offsetSupport l a) (φ + π / 2) := by
    intro φ
    have h1 : offsetSupport l a (φ + π / 2) = -offsetSupport l (-a) φ := by
      rw [offsetSupport, offsetSupport, show 2 * (φ + π / 2) = 2 * φ + π by ring, Real.sin_add_pi]
      ring
    have h2 : deriv (offsetSupport l a) (φ + π / 2) = -deriv (offsetSupport l (-a)) φ := by
      rw [deriv_offsetSupport, deriv_offsetSupport]
      simp only
      rw [show 2 * (φ + π / 2) = 2 * φ + π by ring, Real.cos_add_pi]; ring
    have h3 : exp ((φ + π / 2 : ℝ) * I) = I * exp (φ * I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring
    rw [supportCurve, supportCurve, h1, h2, h3]
    push_cast
    linear_combination (((offsetSupport l (-a) φ : ℝ) +
      (deriv (offsetSupport l (-a)) φ : ℝ) * I) * exp (φ * I)) * I_sq
  rw [← range_comp]
  ext z
  constructor
  · rintro ⟨φ, rfl⟩; exact ⟨φ + π / 2, (key φ).symm⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨φ - π / 2, by rw [key, Function.comp_apply, sub_add_cancel]⟩

lemma abs_add_mul {u v a : ℝ} (hu : u ≠ 0) (ha : 0 < a) (hs : 0 < u * v) (h : a * |v| < |u|) :
    |u| < |u + a * v| ∧ |u - a * v| < |u| := by
  rcases lt_or_gt_of_ne hu with h0 | h0
  · have hv : v < 0 := by nlinarith
    rw [abs_of_neg h0, abs_of_neg hv] at *
    constructor
    · rw [abs_of_neg (by nlinarith)]; nlinarith
    · rw [abs_of_neg (by nlinarith)]; nlinarith
  · have hv : 0 < v := by nlinarith
    rw [abs_of_pos h0, abs_of_pos hv] at *
    constructor
    · rw [abs_of_pos (by nlinarith)]; nlinarith
    · rw [abs_of_pos (by nlinarith)]; nlinarith

/-- **Proposition 6.3**, the branches: let `φ` be the normal angle of a point of the astroid
`|x|^(2/3) + |y|^(2/3) = l^(2/3)` that is not a cusp, and let the distance `a > 0` be small. If
`sin 2φ > 0`, the offset by `a` lies outside the astroid at `φ` and the offset by `-a` inside, and
if `sin 2φ < 0` it is the other way round. So each of the two curves belongs partly to the outer and
partly to the inner branch of the parallel curve. -/
theorem offset_branches {l a φ : ℝ} (hl : 0 < l) (ha : 0 < a) (h1 : a < l * |Real.sin φ| ^ 3)
    (h2 : a < l * |Real.cos φ| ^ 3) :
    let G : ℂ → ℝ := fun z => |z.re| ^ (2 / 3 : ℝ) + |z.im| ^ (2 / 3 : ℝ)
    (0 < Real.sin (2 * φ) → l ^ (2 / 3 : ℝ) < G (supportCurve (offsetSupport l a) φ) ∧
        G (supportCurve (offsetSupport l (-a)) φ) < l ^ (2 / 3 : ℝ)) ∧
      (Real.sin (2 * φ) < 0 → G (supportCurve (offsetSupport l a) φ) < l ^ (2 / 3 : ℝ) ∧
        l ^ (2 / 3 : ℝ) < G (supportCurve (offsetSupport l (-a)) φ)) := by
  intro G
  set s := Real.sin φ with hs
  set c := Real.cos φ with hc
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at h1; norm_num at h1; linarith
  have hc0 : c ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2; linarith
  have hu : l * s ^ 3 ≠ 0 := by positivity
  have hv : l * c ^ 3 ≠ 0 := by positivity
  have hP : ∀ a : ℝ, supportCurve (offsetSupport l a) φ =
      ⟨l * s ^ 3 + a * c, l * c ^ 3 + a * s⟩ := by
    intro a
    have h := (offset (contDiff_offsetSupport l 0) a 0 φ).1
    have e : (fun x => offsetSupport l 0 x + a) = offsetSupport l a := by
      funext x; simp [offsetSupport]
    rw [e, supportCurve_astroid, astroidCurve, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub] at h
    rw [h]
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re, hc, hs]
    · simp [Complex.exp_ofReal_mul_I_im, hc, hs]
  have hG0 : |l * s ^ 3| ^ (2 / 3 : ℝ) + |l * c ^ 3| ^ (2 / 3 : ℝ) = l ^ (2 / 3 : ℝ) := by
    have e : ∀ t : ℝ, |l * t ^ 3| ^ (2 / 3 : ℝ) = l ^ (2 / 3 : ℝ) * t ^ 2 := fun t => by
      rw [abs_mul, abs_of_pos hl, abs_pow, Real.mul_rpow hl.le (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
      norm_num
    rw [e, e, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  have hb1 : a * |c| < |l * s ^ 3| := by
    rw [abs_mul, abs_of_pos hl, abs_pow]
    exact (mul_le_of_le_one_right ha.le (Real.abs_cos_le_one φ)).trans_lt h1
  have hb2 : a * |s| < |l * c ^ 3| := by
    rw [abs_mul, abs_of_pos hl, abs_pow]
    exact (mul_le_of_le_one_right ha.le (Real.abs_sin_le_one φ)).trans_lt h2
  have hlt : ∀ {x y x' y' : ℝ}, |x| < |x'| → |y| < |y'| →
      G ⟨x, y⟩ < G ⟨x', y'⟩ := fun h h' =>
    add_lt_add (Real.rpow_lt_rpow (abs_nonneg _) h (by norm_num))
      (Real.rpow_lt_rpow (abs_nonneg _) h' (by norm_num))
  have hG0 : G ⟨l * s ^ 3, l * c ^ 3⟩ = l ^ (2 / 3 : ℝ) := hG0
  have hsq : 0 < s ^ 2 := by positivity
  have hcq : 0 < c ^ 2 := by positivity
  rw [hP, hP, Real.sin_two_mul, ← hs, ← hc, ← hG0]
  constructor
  · intro h
    have h' : 0 < s * c := by linarith
    obtain ⟨a1, a2⟩ := abs_add_mul (v := c) hu ha
      (by rw [show l * s ^ 3 * c = l * s ^ 2 * (s * c) by ring]; positivity) hb1
    obtain ⟨b1, b2⟩ := abs_add_mul (v := s) hv ha
      (by rw [show l * c ^ 3 * s = l * c ^ 2 * (s * c) by ring]; positivity) hb2
    exact ⟨hlt a1 b1, hlt (by rwa [neg_mul, ← sub_eq_add_neg])
      (by rwa [neg_mul, ← sub_eq_add_neg])⟩
  · intro h
    have h' : 0 < s * -c := by linarith
    obtain ⟨a1, a2⟩ := abs_add_mul (v := -c) hu ha
      (by rw [show l * s ^ 3 * -c = l * s ^ 2 * (s * -c) by ring]; positivity) (by rwa [abs_neg])
    obtain ⟨b1, b2⟩ := abs_add_mul (v := -s) hv ha
      (by rw [show l * c ^ 3 * -s = l * c ^ 2 * (s * -c) by ring]; positivity) (by rwa [abs_neg])
    rw [mul_neg] at a1 a2 b1 b2
    rw [sub_neg_eq_add] at a2 b2
    exact ⟨hlt a2 b2, hlt (by rwa [neg_mul]) (by rwa [neg_mul])⟩

/-- The equation of degree 6 of the offset by `a` of the astroid of tangent length `l`, in the form
`(3l² + 4a² - 3(x² + y²))³ = (18al² - 8a³ + 9a(x² + y²) - 27lxy)²`. For `a = 0` it is the equation
`(l² - x² - y²)³ = 27l²x²y²` of the astroid. -/
def sextic {R : Type*} [CommRing R] (l a x y : R) : R :=
  (3 * l ^ 2 + 4 * a ^ 2 - 3 * (x ^ 2 + y ^ 2)) ^ 3 -
    (18 * a * l ^ 2 - 8 * a ^ 3 + 9 * a * (x ^ 2 + y ^ 2) - 27 * l * x * y) ^ 2

/-- **Proposition 6.3**: the offset by `a` satisfies an equation of degree 6. The two brackets of
the equation are `ρ²` and `ρ³`, with the radius of curvature `ρ` at the point. The offsets by `a`
and `-a` together satisfy the equation of degree 12 that is the product of the two. This gives upper
bounds for the orders in the paper. -/
theorem offset_sextic (l a φ : ℝ) :
    3 * l ^ 2 + 4 * a ^ 2 - 3 * ((supportCurve (offsetSupport l a) φ).re ^ 2 +
        (supportCurve (offsetSupport l a) φ).im ^ 2) =
      supportRadius (offsetSupport l a) φ ^ 2 ∧
    18 * a * l ^ 2 - 8 * a ^ 3 + 9 * a * ((supportCurve (offsetSupport l a) φ).re ^ 2 +
        (supportCurve (offsetSupport l a) φ).im ^ 2) - 27 * l *
        (supportCurve (offsetSupport l a) φ).re * (supportCurve (offsetSupport l a) φ).im =
      supportRadius (offsetSupport l a) φ ^ 3 ∧
    sextic l a (supportCurve (offsetSupport l a) φ).re (supportCurve (offsetSupport l a) φ).im
      = 0 := by
  have hre : (supportCurve (offsetSupport l a) φ).re =
      offsetSupport l a φ * Real.cos φ - l * Real.cos (2 * φ) * Real.sin φ := by
    rw [supportCurve, deriv_offsetSupport, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, I_re, I_im]
    ring
  have him : (supportCurve (offsetSupport l a) φ).im =
      offsetSupport l a φ * Real.sin φ + l * Real.cos (2 * φ) * Real.cos φ := by
    rw [supportCurve, deriv_offsetSupport, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, I_re, I_im]
    ring
  have hr : (supportCurve (offsetSupport l a) φ).re ^ 2 +
      (supportCurve (offsetSupport l a) φ).im ^ 2 =
        offsetSupport l a φ ^ 2 + l ^ 2 * (1 - Real.sin (2 * φ) ^ 2) := by
    rw [hre, him]
    linear_combination (offsetSupport l a φ ^ 2 + (l * Real.cos (2 * φ)) ^ 2) *
      Real.sin_sq_add_cos_sq φ + l ^ 2 * Real.sin_sq_add_cos_sq (2 * φ)
  have hxy : 2 * ((supportCurve (offsetSupport l a) φ).re *
      (supportCurve (offsetSupport l a) φ).im) =
        offsetSupport l a φ ^ 2 * Real.sin (2 * φ) +
          (2 * l * offsetSupport l a φ - l ^ 2 * Real.sin (2 * φ)) *
            (1 - Real.sin (2 * φ) ^ 2) := by
    have h1 : (supportCurve (offsetSupport l a) φ).re *
        (supportCurve (offsetSupport l a) φ).im =
        (offsetSupport l a φ ^ 2 - (l * Real.cos (2 * φ)) ^ 2) * (Real.sin φ * Real.cos φ) +
          offsetSupport l a φ * (l * Real.cos (2 * φ)) *
            (Real.cos φ ^ 2 - Real.sin φ ^ 2) := by rw [hre, him]; ring
    rw [h1, ← Real.cos_two_mul']
    have h2 : 2 * (Real.sin φ * Real.cos φ) = Real.sin (2 * φ) := by
      rw [Real.sin_two_mul]; ring
    linear_combination (offsetSupport l a φ ^ 2 - (l * Real.cos (2 * φ)) ^ 2) * h2 +
      (2 * l * offsetSupport l a φ - l ^ 2 * Real.sin (2 * φ)) *
        Real.sin_sq_add_cos_sq (2 * φ)
  have h1 : 3 * l ^ 2 + 4 * a ^ 2 - 3 * ((supportCurve (offsetSupport l a) φ).re ^ 2 +
      (supportCurve (offsetSupport l a) φ).im ^ 2) =
        supportRadius (offsetSupport l a) φ ^ 2 := by
    rw [hr, (offset_rho_s l a φ).1, offsetSupport]; ring
  have h2 : 18 * a * l ^ 2 - 8 * a ^ 3 + 9 * a * ((supportCurve (offsetSupport l a) φ).re ^ 2 +
      (supportCurve (offsetSupport l a) φ).im ^ 2) - 27 * l *
        (supportCurve (offsetSupport l a) φ).re * (supportCurve (offsetSupport l a) φ).im =
        supportRadius (offsetSupport l a) φ ^ 3 := by
    have e : 27 * l * (supportCurve (offsetSupport l a) φ).re *
        (supportCurve (offsetSupport l a) φ).im = 27 * l / 2 *
          (2 * ((supportCurve (offsetSupport l a) φ).re *
            (supportCurve (offsetSupport l a) φ).im)) := by ring
    rw [e, hr, hxy, (offset_rho_s l a φ).1, offsetSupport]; ring
  refine ⟨h1, h2, ?_⟩
  rw [sextic, h1, h2]; ring

end AstroidTower
