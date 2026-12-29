/-
"The Astroid Tower", Section 6: radius of curvature and arc length of a plane curve, and Lemma 6.1,
the intrinsic ellipse of the astroid.

The astroid and the curves of Theorem 6.2 have a velocity of the form `σ(x) u e^{ipx}` with a real
function `σ`, a unit number `u` and a constant `p`. Then the radius of curvature is `|σ/p|`, and the
arc length is the primitive of `|σ|`.
-/
import AstroidTower.Pedal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace AstroidTower

open Complex Filter Topology Set
open scoped Real

/-- The radius of curvature `|γ'|³/|x'y'' - x''y'|` of a plane curve. -/
noncomputable def curvRadius (γ : ℝ → ℂ) (φ : ℝ) : ℝ :=
  ‖deriv γ φ‖ ^ 3 / |(starRingEnd ℂ (deriv γ φ) * deriv (deriv γ) φ).im|

/-- The arc length measured from the parameter `φ₀`. -/
noncomputable def arcLength (γ : ℝ → ℂ) (φ₀ φ : ℝ) : ℝ := ∫ x in φ₀..φ, ‖deriv γ x‖

/-- The curve `m` has the velocity `σ(x) u e^{ipx}` with `σ` real and `|u| = 1`. -/
structure LinearAngle (m : ℝ → ℂ) (σ : ℝ → ℝ) (u : ℂ) (p : ℝ) : Prop where
  unit : ‖u‖ = 1
  hasDerivAt : ∀ x, HasDerivAt m (σ x * (u * exp ((p * x : ℝ) * I))) x

lemma norm_unit_exp {u : ℂ} (hu : ‖u‖ = 1) (y : ℝ) : ‖u * exp (y * I)‖ = 1 := by
  rw [norm_mul, hu, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma hasDerivAt_unit_exp (u : ℂ) (p x : ℝ) : HasDerivAt (fun x : ℝ => u * exp ((p * x : ℝ) * I))
    (p * I * (u * exp ((p * x : ℝ) * I))) x := by
  have h1 := ((((hasDerivAt_id (x : ℂ)).const_mul (p : ℂ)).mul_const I).cexp.const_mul
    u).comp_ofReal
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · simp only [id]; push_cast; ring
  · simp only [id]; push_cast; ring_nf

namespace LinearAngle

variable {m : ℝ → ℂ} {σ S : ℝ → ℝ} {u : ℂ} {p : ℝ}

lemma norm_deriv (h : LinearAngle m σ u p) (x : ℝ) : ‖deriv m x‖ = |σ x| := by
  rw [(h.hasDerivAt x).deriv, norm_mul, norm_unit_exp h.unit, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- The radius of curvature is `|σ/p|`. -/
lemma curvRadius_eq (h : LinearAngle m σ u p) {x : ℝ} (hσ : DifferentiableAt ℝ σ x)
    (h0 : σ x ≠ 0) : curvRadius m x = |σ x / p| := by
  have hd : deriv m = fun x => (σ x : ℂ) * (u * exp ((p * x : ℝ) * I)) :=
    funext fun x => (h.hasDerivAt x).deriv
  have hdd := (hσ.hasDerivAt.ofReal_comp).fun_mul (hasDerivAt_unit_exp u p x)
  have hE : starRingEnd ℂ (u * exp ((p * x : ℝ) * I)) * (u * exp ((p * x : ℝ) * I)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unit_exp h.unit]; norm_num
  have e : starRingEnd ℂ (deriv m x) * deriv (deriv m) x =
      ((σ x * deriv σ x : ℝ) : ℂ) + ((σ x ^ 2 * p : ℝ) : ℂ) * I := by
    rw [hd, hdd.deriv, map_mul, Complex.conj_ofReal]
    generalize u * exp ((p * x : ℝ) * I) = E at hE
    push_cast
    linear_combination ((σ x : ℂ) * ((deriv σ x : ℝ) : ℂ) + σ x ^ 2 * p * I) * hE
  rw [curvRadius, h.norm_deriv, e, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, I_im,
    zero_add, mul_one, abs_mul, abs_pow, sq_abs, abs_div]
  have h1 : |σ x| ^ 3 = σ x ^ 2 * |σ x| := by rw [← sq_abs]; ring
  rw [h1, mul_div_mul_left _ _ (pow_ne_zero 2 h0)]

/-- If `σ` has the constant sign `ε = ±1` between `x₀` and `x`, the arc length is `ε(S x - S x₀)`,
where `S' = σ`. -/
lemma arcLength_eq (h : LinearAngle m σ u p) (hσ : Continuous σ) (hS : ∀ x, HasDerivAt S (σ x) x)
    {ε x₀ x : ℝ} (hε : |ε| = 1) (hs : ∀ y ∈ uIcc x₀ x, 0 ≤ ε * σ y) :
    arcLength m x₀ x = ε * (S x - S x₀) := by
  have e : EqOn (fun y => ‖deriv m y‖) (fun y => ε * σ y) (uIcc x₀ x) := by
    intro y hy
    simp only
    rw [h.norm_deriv, ← one_mul |σ y|, ← hε, ← abs_mul, abs_of_nonneg (hs y hy)]
  rw [arcLength, intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hS y) (hσ.intervalIntegrable _ _)]

end LinearAngle

/-! ### Lemma 6.1 -/

lemma astroid_linearAngle (l : ℝ) :
    LinearAngle (astroidCurve l) (fun x => -(3 * l / 2) * Real.sin (2 * x)) 1 (-1) where
  unit := norm_one
  hasDerivAt x := by
    have := hasDerivAt_astroidCurve l x
    rwa [one_mul, neg_one_mul]

/-- On the arc `0 < φ < π/2` of the astroid of tangent length `l`, with the arc length `s` measured
from `φ = π/4`: `ρ = (3l/2) sin 2φ` and `s = -(3l/4) cos 2φ`. -/
theorem astroid_rho_s {l : ℝ} (hl : 0 < l) {φ : ℝ} (hφ : φ ∈ Ioo 0 (π / 2)) :
    curvRadius (astroidCurve l) φ = 3 * l / 2 * Real.sin (2 * φ) ∧
      arcLength (astroidCurve l) (π / 4) φ = -(3 * l / 4) * Real.cos (2 * φ) := by
  have hsin : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Real.sin (2 * x) := fun x hx =>
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hs0 : 0 < Real.sin (2 * φ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
  constructor
  · rw [(astroid_linearAngle l).curvRadius_eq (by fun_prop)
      (mul_ne_zero (by linarith) hs0.ne'), div_neg, div_one, neg_mul, neg_neg,
      abs_of_pos (by positivity)]
  · have hS : ∀ x, HasDerivAt (fun x : ℝ => 3 * l / 4 * Real.cos (2 * x))
        (-(3 * l / 2) * Real.sin (2 * x)) x := fun x => by
      have h1 := (((hasDerivAt_id x).const_mul 2).cos).const_mul (3 * l / 4)
      refine h1.congr_deriv ?_
      simp only [id]; ring
    rw [(astroid_linearAngle l).arcLength_eq (ε := -1) (by fun_prop) hS (by norm_num)]
    · rw [show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two]; ring
    · intro y hy
      have hy' : y ∈ Icc (0 : ℝ) (π / 2) := by
        have h1 : π / 4 ∈ Icc (0 : ℝ) (π / 2) :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        exact uIcc_subset_Icc h1 (Ioo_subset_Icc_self hφ) hy
      have := hsin y hy'
      have : 0 ≤ 3 * l / 2 * Real.sin (2 * y) := by positivity
      linarith

/-- **Lemma 6.1** (intrinsic ellipse): `ρ² + 4s² = (3l/2)²` on the astroid of tangent length `l`,
with `s` measured from `φ = π/4`. -/
theorem intrinsic_ellipse {l : ℝ} (hl : 0 < l) {φ : ℝ} (hφ : φ ∈ Ioo 0 (π / 2)) :
    curvRadius (astroidCurve l) φ ^ 2 + 4 * arcLength (astroidCurve l) (π / 4) φ ^ 2 =
      (3 * l / 2) ^ 2 := by
  obtain ⟨h1, h2⟩ := astroid_rho_s hl hφ
  rw [h1, h2]
  linear_combination (3 * l / 2) ^ 2 * Real.sin_sq_add_cos_sq (2 * φ)

/-- **Lemma 6.1**, the locus: the pairs `(ρ, s)` of one arc of the astroid fill the half `ρ > 0` of
the ellipse with semi-axes `3l/2` and `3l/4`. -/
theorem intrinsic_locus {l : ℝ} (hl : 0 < l) :
    (fun φ => (curvRadius (astroidCurve l) φ, arcLength (astroidCurve l) (π / 4) φ)) ''
      Ioo 0 (π / 2) =
        {q : ℝ × ℝ | 0 < q.1 ∧ (q.1 / (3 * l / 2)) ^ 2 + (q.2 / (3 * l / 4)) ^ 2 = 1} := by
  ext ⟨ρ, s⟩
  constructor
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨h1, h2⟩ := astroid_rho_s hl hφ
    have hs0 : 0 < Real.sin (2 * φ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
    simp only [Prod.mk.injEq] at h
    rw [h1, h2] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp only; positivity, ?_⟩
    simp only
    have := Real.sin_sq_add_cos_sq (2 * φ)
    field_simp
    linarith
  · rintro ⟨hρ, h⟩
    simp only at hρ h
    set x := -(s / (3 * l / 4)) with hx
    have hρ' : 0 < ρ / (3 * l / 2) := by positivity
    have hx1 : x ^ 2 < 1 := by rw [hx, neg_sq]; nlinarith [pow_pos hρ' 2]
    obtain ⟨hx2, hx3⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one x).1 hx1)
    have h0 : 0 < Real.arccos x := Real.arccos_pos.2 hx3
    have h1 : Real.arccos x < π := by
      refine lt_of_le_of_ne (Real.arccos_le_pi x) fun h => ?_
      rw [Real.arccos_eq_pi] at h; linarith
    have hφ : Real.arccos x / 2 ∈ Ioo 0 (π / 2) := ⟨by linarith, by linarith⟩
    refine ⟨Real.arccos x / 2, hφ, ?_⟩
    obtain ⟨h2, h3⟩ := astroid_rho_s hl hφ
    simp only
    rw [h2, h3, show 2 * (Real.arccos x / 2) = Real.arccos x by ring, Real.sin_arccos,
      Real.cos_arccos hx2.le hx3.le]
    have h4 : 1 - x ^ 2 = (ρ / (3 * l / 2)) ^ 2 := by rw [hx, neg_sq]; linarith
    rw [h4, Real.sqrt_sq hρ'.le, hx]
    congr 1 <;> field_simp

/-- **Lemma 6.1**, the cusp: at the cusp `φ = 0` the radius of curvature tends to `0` and the arc
length to the finite value `-3l/4`. -/
theorem intrinsic_cusp {l : ℝ} (hl : 0 < l) :
    Tendsto (curvRadius (astroidCurve l)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (arcLength (astroidCurve l) (π / 4)) (𝓝[>] 0) (𝓝 (-(3 * l / 4))) := by
  have hev : ∀ᶠ φ in 𝓝[>] (0 : ℝ), φ ∈ Ioo 0 (π / 2) :=
    Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
  have h1 : Tendsto (fun φ : ℝ => 3 * l / 2 * Real.sin (2 * φ)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun φ : ℝ => 3 * l / 2 * Real.sin (2 * φ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun φ : ℝ => -(3 * l / 4) * Real.cos (2 * φ)) (𝓝[>] 0)
      (𝓝 (-(3 * l / 4))) := by
    have : Continuous fun φ : ℝ => -(3 * l / 4) * Real.cos (2 * φ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ⟨h1.congr' (hev.mono fun φ hφ => (astroid_rho_s hl hφ).1.symm),
    h2.congr' (hev.mono fun φ hφ => (astroid_rho_s hl hφ).2.symm)⟩

end AstroidTower
