/-
"The Astroid Tower", Remark 6.2: the support function separates the astroid from the curves of
constant width. A support function `h` with period `2π` is the sum of `h₊` and `h₋`, the parts with
the even and with the odd harmonics. The curve is centrally symmetric exactly for `h₋ = 0` and has
constant width `w` exactly for `2h₊ = w`. Both together give a circle. The astroid has no odd part
and no constant term.

Symmetry and width are first read from the tangent lines, which works for every support function,
cusps included. For convex curves, `ρ ≥ 0`, the same is proved for the curve as a set of points.
-/
import AstroidTower.Parallel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace AstroidTower

open Complex Set
open scoped Real

/-! ### The two parts -/

/-- The even part `h₊(φ) = (h(φ) + h(φ + π))/2`. -/
noncomputable def evenPart (h : ℝ → ℝ) (φ : ℝ) : ℝ := (h φ + h (φ + π)) / 2

/-- The odd part `h₋(φ) = (h(φ) - h(φ + π))/2`. -/
noncomputable def oddPart (h : ℝ → ℝ) (φ : ℝ) : ℝ := (h φ - h (φ + π)) / 2

lemma even_add_odd (h : ℝ → ℝ) (φ : ℝ) : evenPart h φ + oddPart h φ = h φ := by
  rw [evenPart, oddPart]; ring

/-- The Fourier coefficient `(1/2π) ∫ h(φ) e^{-inφ} dφ` over a period. -/
noncomputable def coeff (h : ℝ → ℝ) (n : ℤ) : ℂ :=
  1 / (2 * π) * ∫ φ in (0 : ℝ)..2 * π, (h φ : ℂ) * exp (-(n * φ * I))

lemma coeff_shift {h : ℝ → ℝ} (hp : Function.Periodic h (2 * π)) (n : ℤ) :
    coeff (fun φ => h (φ + π)) n = (-1) ^ n * coeff h n := by
  have h1 : ∀ φ : ℝ, (h (φ + π) : ℂ) * exp (-(n * φ * I)) =
      (-1) ^ n * ((h (φ + π) : ℂ) * exp (-(n * (φ + π : ℝ) * I))) := by
    intro φ
    have : exp (-(n * (φ + π : ℝ) * I)) = (-1) ^ n * exp (-(n * φ * I)) := by
      rw [show -(n * (φ + π : ℝ) * I : ℂ) = ((-n : ℤ) : ℂ) * (π * I) + -(n * φ * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg,
        ← inv_zpow, inv_neg, inv_one]
    rw [this]
    have h2 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
      rw [← mul_zpow]; norm_num
    linear_combination -((h (φ + π) : ℂ) * exp (-(n * φ * I))) * h2
  have hper : Function.Periodic (fun φ : ℝ => (h φ : ℂ) * exp (-(n * φ * I))) (2 * π) := by
    intro φ
    simp only
    rw [hp φ]
    congr 1
    rw [show -(n * (φ + 2 * π : ℝ) * I : ℂ) = -(n * φ * I) + ((-n : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [coeff, coeff, intervalIntegral.integral_congr fun φ _ => h1 φ,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun φ : ℝ => (h φ : ℂ) * exp (-(n * φ * I))) π,
    zero_add, add_comm (2 * π) π, hper.intervalIntegral_add_eq π 0, zero_add]
  ring

/-- **Remark 6.2**: `h₊` holds the even harmonics and `h₋` the odd ones. -/
theorem coeff_parts {h : ℝ → ℝ} (hh : Continuous h) (hp : Function.Periodic h (2 * π)) (n : ℤ) :
    coeff (evenPart h) n = (if Even n then coeff h n else 0) ∧
      coeff (oddPart h) n = (if Even n then 0 else coeff h n) := by
  have i1 : IntervalIntegrable (fun φ : ℝ => (h φ : ℂ) * exp (-(n * φ * I))) MeasureTheory.volume
      0 (2 * π) := by apply Continuous.intervalIntegrable; fun_prop
  have i2 : IntervalIntegrable (fun φ : ℝ => (h (φ + π) : ℂ) * exp (-(n * φ * I)))
      MeasureTheory.volume 0 (2 * π) := by apply Continuous.intervalIntegrable; fun_prop
  have e1 : coeff (evenPart h) n = (coeff h n + coeff (fun φ => h (φ + π)) n) / 2 := by
    have : ∀ φ : ℝ, (evenPart h φ : ℂ) * exp (-(n * φ * I)) = 1 / 2 *
        ((h φ : ℂ) * exp (-(n * φ * I)) + (h (φ + π) : ℂ) * exp (-(n * φ * I))) := fun φ => by
      rw [evenPart]; push_cast; ring
    rw [coeff, intervalIntegral.integral_congr fun φ _ => this φ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2, coeff, coeff]
    ring
  have e2 : coeff (oddPart h) n = (coeff h n - coeff (fun φ => h (φ + π)) n) / 2 := by
    have : ∀ φ : ℝ, (oddPart h φ : ℂ) * exp (-(n * φ * I)) = 1 / 2 *
        ((h φ : ℂ) * exp (-(n * φ * I)) - (h (φ + π) : ℂ) * exp (-(n * φ * I))) := fun φ => by
      rw [oddPart]; push_cast; ring
    rw [coeff, intervalIntegral.integral_congr fun φ _ => this φ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1 i2, coeff, coeff]
    ring
  rw [e1, e2, coeff_shift hp]
  split_ifs with hn
  · rw [hn.neg_one_zpow]; constructor <;> ring
  · rw [(Int.not_even_iff_odd.1 hn).neg_one_zpow]; constructor <;> ring

/-! ### Symmetry and width, read from the tangent lines -/

/-- The set of tangent lines of the curve with the support function `h`. -/
def tangentLines (h : ℝ → ℝ) : Set (Set ℂ) := range fun φ => lineAt φ (h φ)

lemma neg_lineAt (φ d : ℝ) : (fun z => -z) '' lineAt φ d = lineAt φ (-d) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change (-w * exp ((-φ : ℝ) * I)).re = -d
    rw [neg_mul, Complex.neg_re]; exact congrArg Neg.neg hw
  · intro hz
    refine ⟨-z, ?_, neg_neg z⟩
    change (-z * exp ((-φ : ℝ) * I)).re = d
    have hz' : (z * exp ((-φ : ℝ) * I)).re = -d := hz
    rw [neg_mul, Complex.neg_re, hz', neg_neg]

lemma lineAt_add_pi (φ d : ℝ) : lineAt (φ + π) d = lineAt φ (-d) := by
  ext z
  change (z * exp ((-(φ + π) : ℝ) * I)).re = d ↔ (z * exp ((-φ : ℝ) * I)).re = -d
  have : exp ((-(φ + π) : ℝ) * I) = -exp ((-φ : ℝ) * I) := by
    rw [show ((-(φ + π) : ℝ) * I : ℂ) = (-φ : ℝ) * I - π * I by push_cast; ring, Complex.exp_sub,
      Complex.exp_pi_mul_I]; ring
  rw [this, mul_neg, Complex.neg_re, neg_eq_iff_eq_neg]

/-- Two lines are equal if and only if the normals differ by a multiple of `π` and the distances
agree. -/
lemma lineAt_eq {φ ψ d e : ℝ} (h : lineAt φ d = lineAt ψ e) : ∃ k : ℤ, ψ = φ + k * π := by
  -- the direction `i e^{iφ}` of the first line is orthogonal to `e^{iψ}`
  have h1 : ∀ t : ℝ, ((d + t * I) * exp (φ * I) : ℂ) ∈ lineAt ψ e := by
    intro t
    rw [← h]
    change ((d + t * I) * exp (φ * I) * exp ((-φ : ℝ) * I) : ℂ).re = d
    rw [mul_assoc, exp_mul_exp_neg, mul_one, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, I_re, mul_zero, add_zero]
  have h2 : ∀ t : ℝ, d * Real.cos (φ - ψ) - t * Real.sin (φ - ψ) = e := by
    intro t
    have h3 : ((d + t * I) * exp (φ * I) * exp ((-ψ : ℝ) * I) : ℂ).re = e := h1 t
    have h4 : (exp (φ * I) * exp ((-ψ : ℝ) * I) : ℂ) = exp ((φ - ψ : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_assoc, h4, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, I_re, I_im] at h3
    linarith
  have h5 : Real.sin (φ - ψ) = 0 := by linarith [h2 0, h2 1]
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h5
  exact ⟨-k, by push_cast; linarith⟩

lemma lineAt_inj {φ d e : ℝ} (h : lineAt φ d = lineAt φ e) : d = e := by
  have h1 : ((d : ℝ) * exp (φ * I) : ℂ) ∈ lineAt φ d := by
    change ((d : ℝ) * exp (φ * I) * exp ((-φ : ℝ) * I) : ℂ).re = d
    rw [mul_assoc, exp_mul_exp_neg, mul_one, Complex.ofReal_re]
  rw [h] at h1
  have h2 : ((d : ℝ) * exp (φ * I) * exp ((-φ : ℝ) * I) : ℂ).re = e := h1
  rwa [mul_assoc, exp_mul_exp_neg, mul_one, Complex.ofReal_re] at h2

/-- A tangent line with the normal `φ` is the one at `φ` or the one at `φ + π`. -/
lemma mem_tangentLines {h : ℝ → ℝ} (hp : Function.Periodic h (2 * π)) {φ d : ℝ}
    (hd : lineAt φ d ∈ tangentLines h) : d = h φ ∨ d = -h (φ + π) := by
  obtain ⟨ψ, hψ⟩ := hd
  obtain ⟨k, hk⟩ := lineAt_eq hψ
  have hs : ψ = φ - k * π := by linarith
  simp only at hψ
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    have e : ψ = φ - m * (2 * π) := by rw [hs]; push_cast; ring
    have h1 : h ψ = h φ := by rw [e]; exact hp.sub_int_mul_eq m
    have h2 : lineAt ψ (h ψ) = lineAt φ (h φ) := by
      rw [h1, e]
      ext z
      change (z * exp ((-(φ - m * (2 * π)) : ℝ) * I)).re = _ ↔ (z * exp ((-φ : ℝ) * I)).re = _
      have : exp ((-(φ - m * (2 * π)) : ℝ) * I) = exp ((-φ : ℝ) * I) := by
        rw [show ((-(φ - m * (2 * π)) : ℝ) * I : ℂ) = (-φ : ℝ) * I + m * (2 * π * I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [this]
    exact (lineAt_inj (h2.symm.trans hψ)).symm
  · right
    have e : ψ = φ + π - (m + 1 : ℤ) * (2 * π) := by rw [hs]; push_cast; ring
    have h1 : h ψ = h (φ + π) := by rw [e]; exact hp.sub_int_mul_eq (m + 1)
    have h2 : lineAt ψ (h ψ) = lineAt φ (-h (φ + π)) := by
      rw [h1, ← lineAt_add_pi, e]
      ext z
      change (z * exp ((-(φ + π - (m + 1 : ℤ) * (2 * π)) : ℝ) * I)).re = _ ↔
        (z * exp ((-(φ + π) : ℝ) * I)).re = _
      have : exp ((-(φ + π - (m + 1 : ℤ) * (2 * π)) : ℝ) * I) = exp ((-(φ + π) : ℝ) * I) := by
        rw [show ((-(φ + π - (m + 1 : ℤ) * (2 * π)) : ℝ) * I : ℂ) =
          (-(φ + π) : ℝ) * I + (m + 1 : ℤ) * (2 * π * I) by push_cast; ring, Complex.exp_add,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [this]
    exact (lineAt_inj (h2.symm.trans hψ)).symm

/-- **Remark 6.2**: the curve is centrally symmetric about the origin exactly when `h₋ = 0`. Here a
curve is symmetric if the reflection `z ↦ -z` maps the set of its tangent lines to itself. This
holds for every support function with period `2π`, also with cusps. -/
theorem symmetric_iff {h : ℝ → ℝ} (hp : Function.Periodic h (2 * π)) :
    (fun L => (fun z => -z) '' L) '' tangentLines h = tangentLines h ↔ ∀ φ, oddPart h φ = 0 := by
  have hodd : ∀ φ, oddPart h φ = 0 ↔ h φ = h (φ + π) := fun φ => by
    rw [oddPart, div_eq_zero_iff, sub_eq_zero]; simp
  constructor
  · intro hs φ
    rw [hodd]
    have key : ∀ ψ, lineAt ψ (-h ψ) ∈ tangentLines h := fun ψ => by
      rw [← hs, ← neg_lineAt]; exact ⟨_, ⟨ψ, rfl⟩, rfl⟩
    have h1 := mem_tangentLines hp (key φ)
    have h2 := key (φ + π)
    rw [lineAt_add_pi, neg_neg] at h2
    have h2 := mem_tangentLines hp h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  · intro ho
    have h1 : ∀ φ, h φ = h (φ + π) := fun φ => (hodd φ).1 (ho φ)
    have h2 : ∀ φ, (fun z => -z) '' lineAt φ (h φ) = lineAt (φ + π) (h (φ + π)) := fun φ => by
      rw [neg_lineAt, lineAt_add_pi, ← h1]
    ext L
    constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      exact ⟨φ + π, (h2 φ).symm⟩
    · rintro ⟨φ, rfl⟩
      refine ⟨lineAt (φ - π) (h (φ - π)), ⟨φ - π, rfl⟩, ?_⟩
      have := h2 (φ - π)
      rwa [sub_add_cancel] at this

/-- The signed distance of the two parallel tangent lines with the normals `φ` and `φ + π`. Each
line `lineAt φ d` has the signed distance `d` from the origin in the direction `e^{iφ}`, and the
second tangent line is `lineAt φ (-h (φ + π))`. -/
noncomputable def widthAt (h : ℝ → ℝ) (φ : ℝ) : ℝ := h φ - -h (φ + π)

/-- **Remark 6.2**: the curve has constant width `w` exactly when `2h₊ = w`. -/
theorem constantWidth_iff (h : ℝ → ℝ) (w : ℝ) :
    (∀ φ, widthAt h φ = w) ↔ ∀ φ, 2 * evenPart h φ = w := by
  have : ∀ φ, widthAt h φ = 2 * evenPart h φ := fun φ => by rw [widthAt, evenPart]; ring
  simp only [this]

/-- **Remark 6.2**: a curve that is centrally symmetric and has constant width `w` is the circle of
radius `w/2` about the origin. -/
theorem symmetric_constantWidth {h : ℝ → ℝ} {w : ℝ} (h1 : ∀ φ, oddPart h φ = 0)
    (h2 : ∀ φ, 2 * evenPart h φ = w) :
    range (supportCurve h) = {z | ‖z‖ = |w / 2|} := by
  have hc : h = fun _ => w / 2 := by
    funext φ
    have := even_add_odd h φ
    rw [h1 φ] at this; linarith [h2 φ]
  have hs : ∀ φ, supportCurve h φ = (w / 2 : ℝ) * exp (φ * I) := fun φ => by
    rw [supportCurve, hc, deriv_const]; simp
  ext z
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨φ, rfl⟩
    rw [hs, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · intro hz
    rcases eq_or_ne w 0 with hw | hw
    · refine ⟨0, ?_⟩
      rw [hw, zero_div, abs_zero, norm_eq_zero] at hz
      rw [hs, hw, hz]; simp
    · have hw2 : (w / 2 : ℝ) ≠ 0 := div_ne_zero hw two_ne_zero
      obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff (z / (w / 2 : ℝ))).1 (by
        rw [norm_div, hz, Complex.norm_real, Real.norm_eq_abs]
        exact div_self (abs_ne_zero.2 hw2))
      exact ⟨φ, by rw [hs, hφ, mul_div_cancel₀ _ (by exact_mod_cast hw2)]⟩

/-- **Remark 6.2**: a support function of constant width is a constant plus the odd part. -/
theorem constantWidth_parts {h : ℝ → ℝ} {w : ℝ} (h2 : ∀ φ, 2 * evenPart h φ = w) (φ : ℝ) :
    h φ = w / 2 + oddPart h φ := by
  rw [← even_add_odd h φ, ← h2 φ]; ring

/-- **Remark 6.2**: the support function `(l/2) sin 2φ` of the regular astroid has no odd part and
no constant term. Its only harmonics are `±2`. -/
theorem astroid_harmonics (l : ℝ) :
    (∀ φ, oddPart (offsetSupport l 0) φ = 0) ∧ coeff (offsetSupport l 0) 0 = 0 ∧
      ∀ φ : ℝ, (offsetSupport l 0 φ : ℂ) =
        l / (4 * I) * exp (2 * φ * I) - l / (4 * I) * exp (-(2 * φ * I)) := by
  refine ⟨fun φ => ?_, ?_, fun φ => ?_⟩
  · rw [oddPart, offsetSupport, offsetSupport, show 2 * (φ + π) = 2 * φ + 2 * π by ring,
      Real.sin_add_two_pi]; ring
  · have h1 : ∀ φ : ℝ, (offsetSupport l 0 φ : ℂ) * exp (-((0 : ℤ) * φ * I)) =
        ((l / 2 * Real.sin (2 * φ) : ℝ) : ℂ) := fun φ => by
      rw [offsetSupport]; simp
    have h2 : ∫ φ in (0 : ℝ)..2 * π, l / 2 * Real.sin (2 * φ) = 0 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
        (fun x => Real.sin x) two_ne_zero, integral_sin,
        show 2 * (2 * π) = (0 : ℝ) + (2 : ℤ) * (2 * π) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, mul_zero, sub_self, smul_zero, mul_zero]
    rw [coeff, intervalIntegral.integral_congr fun φ _ => h1 φ, intervalIntegral.integral_ofReal,
      h2, Complex.ofReal_zero, mul_zero]
  · rw [offsetSupport, add_zero]
    push_cast
    rw [Complex.sin]
    field_simp
    rw [I_sq]; ring_nf

/-! ### Convex curves as sets of points -/

/-- For `ρ ≥ 0` the curve lies on the inner side of each of its tangent lines, so `h` is the support
function of the curve as a set. -/
theorem support_le {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hp : Function.Periodic h (2 * π))
    (hρ : ∀ φ, 0 ≤ supportRadius h φ) (φ ψ : ℝ) :
    (supportCurve h ψ * exp ((-φ : ℝ) * I)).re ≤ h φ := by
  set f : ℝ → ℝ := fun ψ => (supportCurve h ψ * exp ((-φ : ℝ) * I)).re with hf
  have hper : Function.Periodic f (2 * π) := by
    intro x
    have hd : Function.Periodic (deriv h) (2 * π) := fun y => by
      have : (fun z => h (z + 2 * π)) = h := funext hp
      rw [← deriv_comp_add_const, this]
    simp only [hf, supportCurve]
    rw [hp x, hd x, show ((x + 2 * π : ℝ) * I : ℂ) = x * I + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hder : ∀ x, HasDerivAt f (-(supportRadius h x * Real.sin (x - φ))) x := by
    intro x
    have h1 := (hasDerivAt_supportCurve hh x).mul_const (exp ((-φ : ℝ) * I))
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
    refine h2.congr_deriv ?_
    have h3 : exp (x * I) * exp ((-φ : ℝ) * I) = exp ((x - φ : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [Complex.reCLM_apply, mul_assoc, mul_assoc I, h3, Complex.re_ofReal_mul, Complex.I_mul_re,
      Complex.exp_ofReal_mul_I_im]; ring
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => (hder x).continuousAt
  have hval : f φ = h φ := supportCurve_mem h φ
  have main : ∀ x ∈ Icc (φ - π) (φ + π), f x ≤ f φ := by
    intro x hx
    rcases le_total x φ with hxφ | hxφ
    · have hm : MonotoneOn f (Icc (φ - π) φ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
          (fun z _ => (hder z).differentiableAt.differentiableWithinAt) fun z hz => ?_
        rw [interior_Icc] at hz
        rw [(hder z).deriv, ← mul_neg, ← Real.sin_neg, neg_sub]
        exact mul_nonneg (hρ z) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hz.2])
          (by linarith [hz.1]))
      exact hm ⟨hx.1, hxφ⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hxφ
    · have hm : AntitoneOn f (Icc φ (φ + π)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
          (fun z _ => (hder z).differentiableAt.differentiableWithinAt) fun z hz => ?_
        rw [interior_Icc] at hz
        rw [(hder z).deriv]
        exact neg_nonpos.2 (mul_nonneg (hρ z) (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [hz.1]) (by linarith [hz.2])))
      exact hm ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hxφ, hx.2⟩ hxφ
  -- move `ψ` into `[φ - π, φ + π]`
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos ψ (φ - π)
  have h1 : f (ψ + n • (2 * π)) = f ψ := hper.zsmul n ψ
  change f ψ ≤ h φ
  rw [← hval, ← h1]
  exact main _ ⟨hn.1, by linarith [hn.2]⟩

/-- For `ρ ≥ 0` the support function is determined by the set of points of the curve. -/
lemma support_isGreatest {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hp : Function.Periodic h (2 * π))
    (hρ : ∀ φ, 0 ≤ supportRadius h φ) (φ : ℝ) :
    IsGreatest ((fun z => (z * exp ((-φ : ℝ) * I)).re) '' range (supportCurve h)) (h φ) :=
  ⟨⟨_, ⟨φ, rfl⟩, supportCurve_mem h φ⟩, by
    rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩; exact support_le hh hp hρ φ ψ⟩

/-- **Remark 6.2** for the curve as a set of points: a convex curve, `ρ ≥ 0`, is mapped to itself by
`z ↦ -z` exactly when `h₋ = 0`. -/
theorem convex_symmetric_iff {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hp : Function.Periodic h (2 * π))
    (hρ : ∀ φ, 0 ≤ supportRadius h φ) :
    (fun z => -z) '' range (supportCurve h) = range (supportCurve h) ↔
      ∀ φ, oddPart h φ = 0 := by
  have hodd : ∀ φ, oddPart h φ = 0 ↔ h φ = h (φ + π) := fun φ => by
    rw [oddPart, div_eq_zero_iff, sub_eq_zero]; simp
  have hexp : ∀ φ : ℝ, exp ((-(φ + π) : ℝ) * I) = -exp ((-φ : ℝ) * I) := fun φ => by
    rw [show ((-(φ + π) : ℝ) * I : ℂ) = (-φ : ℝ) * I - π * I by push_cast; ring, Complex.exp_sub,
      Complex.exp_pi_mul_I]; ring
  constructor
  · intro hs φ
    rw [hodd]
    refine (support_isGreatest hh hp hρ φ).unique ?_
    have h1 := support_isGreatest hh hp hρ (φ + π)
    have h2 : (fun z => (z * exp ((-(φ + π) : ℝ) * I)).re) '' range (supportCurve h) =
        (fun z => (z * exp ((-φ : ℝ) * I)).re) '' range (supportCurve h) := by
      conv_rhs => rw [← hs, image_image]
      refine image_congr fun z _ => ?_
      rw [hexp, mul_neg, neg_mul]
    rwa [h2] at h1
  · intro ho
    have h1 : (fun φ => h (φ + π)) = h := funext fun φ => ((hodd φ).1 (ho φ)).symm
    have h2 : ∀ φ, -supportCurve h φ = supportCurve h (φ + π) := by
      intro φ
      have h3 : deriv h (φ + π) = deriv h φ := by rw [← deriv_comp_add_const, h1]
      have h4 : exp ((φ + π : ℝ) * I) = -exp (φ * I) := by
        push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [supportCurve, supportCurve, h3, h4, ← (hodd φ).1 (ho φ)]; ring
    ext z
    constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩; exact ⟨φ + π, (h2 φ).symm⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨_, ⟨φ - π, rfl⟩, by simp only; rw [h2, sub_add_cancel]⟩

/-- **Remark 6.2** for the curve as a set of points: the width of a convex curve in the direction
`e^{iφ}`, the length of its projection to this direction, is `h(φ) + h(φ + π) = 2h₊(φ)`. So the
width is constant exactly when `h₊` is. -/
theorem convex_width {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hp : Function.Periodic h (2 * π))
    (hρ : ∀ φ, 0 ≤ supportRadius h φ) (φ : ℝ) :
    sSup ((fun z => (z * exp ((-φ : ℝ) * I)).re) '' range (supportCurve h)) -
      sInf ((fun z => (z * exp ((-φ : ℝ) * I)).re) '' range (supportCurve h)) =
        2 * evenPart h φ := by
  have h1 := (support_isGreatest hh hp hρ φ).csSup_eq
  have h2 : IsLeast ((fun z => (z * exp ((-φ : ℝ) * I)).re) '' range (supportCurve h))
      (-h (φ + π)) := by
    have h3 := support_isGreatest hh hp hρ (φ + π)
    have hexp : exp ((-(φ + π) : ℝ) * I) = -exp ((-φ : ℝ) * I) := by
      rw [show ((-(φ + π) : ℝ) * I : ℂ) = (-φ : ℝ) * I - π * I by push_cast; ring, Complex.exp_sub,
        Complex.exp_pi_mul_I]; ring
    simp only [hexp, mul_neg, Complex.neg_re] at h3
    obtain ⟨⟨z, hz, hz'⟩, h5⟩ := h3
    refine ⟨⟨z, hz, by simp only at hz' ⊢; linarith⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have := h5 ⟨y, hy, rfl⟩
    simp only at this ⊢; linarith
  rw [h1, h2.csInf_eq, evenPart]; ring

end AstroidTower
