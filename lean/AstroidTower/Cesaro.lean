/-
"The Astroid Tower", Theorem 6.2 (Cesàro trichotomy), first step: curves parametrized by arc length
with the natural equation `ρ² = as² + bs + c`. Two such curves on the same interval are congruent,
because the quotient of their unit tangents is constant (after a reflection, if the curvatures have
opposite signs). And a curve whose tangent angle is linear in its parameter is parametrized by arc
length. The classification is in `Trichotomy.lean`.
-/
import AstroidTower.NaturalCurves
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Algebra.Order.Field

namespace AstroidTower

open Complex Filter Topology Set
open scoped Real

/-- `γ` is a twice continuously differentiable curve on `J`, parametrized by arc length, with
positive finite radius of curvature `ρ` and with the natural equation `ρ² = as² + bs + c`. -/
structure NaturalArc (γ : ℝ → ℂ) (J : Set ℝ) (a b c : ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 γ J
  speed : ∀ s ∈ J, ‖deriv γ s‖ = 1
  pos : ∀ s ∈ J, 0 < curvRadius γ s
  radius : ∀ s ∈ J, curvRadius γ s ^ 2 = a * s ^ 2 + b * s + c

/-- The parameter of a `NaturalArc` is the arc length. -/
lemma NaturalArc.arcLength_eq {γ : ℝ → ℂ} {J : Set ℝ} {a b c : ℝ} (h : NaturalArc γ J a b c)
    (hJ : J.OrdConnected) {s₀ s : ℝ} (h0 : s₀ ∈ J) (hs : s ∈ J) : arcLength γ s₀ s = s - s₀ := by
  have e : EqOn (fun x => ‖deriv γ x‖) (fun _ => (1 : ℝ)) (uIcc s₀ s) :=
    fun x hx => h.speed x (hJ.uIcc_subset h0 hs hx)
  rw [arcLength, intervalIntegral.integral_congr e]; simp

/-! ### The curvature determines the curve -/

lemma NaturalArc.frame {γ : ℝ → ℂ} {J : Set ℝ} {a b c : ℝ} (h : NaturalArc γ J a b c)
    (hJ : IsOpen J) : ∃ κ : ℝ → ℝ, ContinuousOn κ J ∧ (∀ s ∈ J, HasDerivAt γ (deriv γ s) s ∧
      HasDerivAt (deriv γ) (κ s * I * deriv γ s) s) ∧
        ∀ s ∈ J, κ s ^ 2 * (a * s ^ 2 + b * s + c) = 1 := by
  have h2 : ContDiffOn ℝ (1 + 1) γ J := by simpa [one_add_one_eq_two] using h.smooth
  have h1 := (contDiffOn_succ_iff_deriv_of_isOpen hJ).1 h2
  have h3 : ContDiffOn ℝ (0 + 1) (deriv γ) J := by simpa using h1.2.2
  have h4 := (contDiffOn_succ_iff_deriv_of_isOpen hJ).1 h3
  have hc0 : ContinuousOn (deriv γ) J := h1.2.2.continuousOn
  have hc1 : ContinuousOn (deriv (deriv γ)) J := h4.2.2.continuousOn
  have hd : ∀ s ∈ J, HasDerivAt (deriv γ) (deriv (deriv γ) s) s := fun s hs =>
    ((h4.1 s hs).differentiableAt (hJ.mem_nhds hs)).hasDerivAt
  set κ : ℝ → ℝ := fun s => (starRingEnd ℂ (deriv γ s) * deriv (deriv γ) s).im with hκ
  have hT : ∀ s ∈ J, starRingEnd ℂ (deriv γ s) * deriv γ s = 1 := fun s hs => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.speed s hs]; norm_num
  have hre : ∀ s ∈ J, (starRingEnd ℂ (deriv γ s) * deriv (deriv γ) s).re = 0 := by
    intro s hs
    have e1 := (hd s hs).norm_sq
    have e2 : (fun s => ‖deriv γ s‖ ^ 2) =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [hJ.mem_nhds hs] with x hx
      rw [h.speed x hx, one_pow]
    have e3 := e1.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq e2)
    rw [Complex.inner] at e3
    have e4 : (deriv (deriv γ) s * starRingEnd ℂ (deriv γ s)).re = 0 := by linarith
    rwa [mul_comm] at e4
  refine ⟨κ, ?_, fun s hs => ⟨?_, ?_⟩, fun s hs => ?_⟩
  · exact Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hc0).mul hc1)
  · exact ((h1.1 s hs).differentiableAt (hJ.mem_nhds hs)).hasDerivAt
  · refine (hd s hs).congr_deriv ?_
    have e : starRingEnd ℂ (deriv γ s) * deriv (deriv γ) s = (κ s : ℂ) * I := by
      apply Complex.ext
      · rw [hre s hs, Complex.re_ofReal_mul, I_re, mul_zero]
      · rw [Complex.im_ofReal_mul, I_im, mul_one]
    linear_combination (deriv γ s) * e - (deriv (deriv γ) s) * hT s hs
  · have e1 := h.pos s hs
    rw [← h.radius s hs, curvRadius, h.speed s hs, one_pow, div_pow, one_pow, sq_abs]
    rw [curvRadius, h.speed s hs, one_pow] at e1
    have e2 : κ s ≠ 0 := fun h0 => by
      have : |(starRingEnd ℂ (deriv γ s) * deriv (deriv γ) s).im| = 0 := by
        rw [abs_eq_zero]; exact h0
      rw [this, div_zero] at e1; exact lt_irrefl _ e1
    exact mul_one_div_cancel (pow_ne_zero 2 e2)

/-- The motion `z ↦ uz + v`, `|u| = 1`. -/
noncomputable def motion (u : ℂ) (hu : ‖u‖ = 1) (v : ℂ) : ℂ ≃ᵢ ℂ :=
  (rotation ⟨u, mem_sphere_zero_iff_norm.2 hu⟩).toIsometryEquiv.trans (IsometryEquiv.addRight v)

lemma motion_apply (u : ℂ) (hu : ‖u‖ = 1) (v z : ℂ) : motion u hu v z = u * z + v := rfl

lemma const_of_hasDerivAt {J : Set ℝ} (hJ : J.OrdConnected) {f : ℝ → ℂ}
    (hf : ∀ s ∈ J, HasDerivAt f 0 s) {s₀ s : ℝ} (h0 : s₀ ∈ J) (hs : s ∈ J) : f s = f s₀ := by
  have h := hJ.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (f' := fun _ => 0)
    (fun x hx => (hf x hx).hasDerivWithinAt) (fun x _ => by simp) h0 hs
  rw [zero_mul] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

lemma congruent_of_eq {J : Set ℝ} (hJc : J.OrdConnected) {γ₁ γ₂ T₁ T₂ : ℝ → ℂ}
    {κ : ℝ → ℝ} (h₁ : ∀ s ∈ J, HasDerivAt γ₁ (T₁ s) s ∧ HasDerivAt T₁ (κ s * I * T₁ s) s)
    (h₂ : ∀ s ∈ J, HasDerivAt γ₂ (T₂ s) s ∧ HasDerivAt T₂ (κ s * I * T₂ s) s)
    (hT₁ : ∀ s ∈ J, ‖T₁ s‖ = 1) (hT₂ : ∀ s ∈ J, ‖T₂ s‖ = 1) :
    ∃ e : ℂ ≃ᵢ ℂ, ∀ s ∈ J, γ₁ s = e (γ₂ s) := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨s₀, h0⟩
  · exact ⟨IsometryEquiv.refl ℂ, fun s hs => hs.elim⟩
  set u := T₁ s₀ * starRingEnd ℂ (T₂ s₀) with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_mul, RCLike.norm_conj, hT₁ s₀ h0, hT₂ s₀ h0, one_mul]
  have hq : ∀ s ∈ J, T₁ s * starRingEnd ℂ (T₂ s) = u := by
    intro s hs
    refine const_of_hasDerivAt hJc (f := fun s => T₁ s * starRingEnd ℂ (T₂ s))
      (fun x hx => ?_) h0 hs
    have h3 : HasDerivAt (fun s => starRingEnd ℂ (T₂ s)) (starRingEnd ℂ (κ x * I * T₂ x)) x :=
      ((h₂ x hx).2).star
    refine ((h₁ x hx).2.fun_mul h3).congr_deriv ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, conj_I]; ring
  have hTu : ∀ s ∈ J, T₁ s = u * T₂ s := by
    intro s hs
    have h3 : starRingEnd ℂ (T₂ s) * T₂ s = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hT₂ s hs]; norm_num
    rw [← hq s hs, mul_assoc, h3, mul_one]
  refine ⟨motion u hu1 (γ₁ s₀ - u * γ₂ s₀), fun s hs => ?_⟩
  have h4 := const_of_hasDerivAt hJc (f := fun s => γ₁ s - u * γ₂ s) (fun x hx => by
    refine ((h₁ x hx).1.fun_sub ((h₂ x hx).1.const_mul u)).congr_deriv ?_
    rw [hTu x hx, sub_self]) h0 hs
  rw [motion_apply]
  linear_combination h4

/-- Two curves parametrized by arc length on an open interval, with the same natural equation, are
congruent. -/
theorem NaturalArc.congruent {γ₁ γ₂ : ℝ → ℂ} {J : Set ℝ} {a b c : ℝ} (hJ : IsOpen J)
    (hJc : J.OrdConnected) (h₁ : NaturalArc γ₁ J a b c) (h₂ : NaturalArc γ₂ J a b c) :
    ∃ e : ℂ ≃ᵢ ℂ, ∀ s ∈ J, γ₁ s = e (γ₂ s) := by
  obtain ⟨κ₁, hc₁, hd₁, hq₁⟩ := h₁.frame hJ
  obtain ⟨κ₂, hc₂, hd₂, hq₂⟩ := h₂.frame hJ
  have hsq : EqOn (κ₁ ^ 2) (κ₂ ^ 2) J := fun s hs => by
    have h1 := hq₁ s hs
    have h2 := hq₂ s hs
    have h3 : a * s ^ 2 + b * s + c ≠ 0 := fun h => by rw [h, mul_zero] at h1; norm_num at h1
    simp only [Pi.pow_apply]
    exact mul_right_cancel₀ h3 (h1.trans h2.symm)
  have hne : ∀ {s}, s ∈ J → κ₂ s ≠ 0 := fun {s} hs h => by
    have := hq₂ s hs; rw [h] at this; norm_num at this
  rcases hJc.isPreconnected.eq_or_eq_neg_of_sq_eq hc₁ hc₂ hsq hne with h | h
  · exact congruent_of_eq hJc hd₁ (fun s hs => by rw [h hs]; exact hd₂ s hs) h₁.speed h₂.speed
  · obtain ⟨e, he⟩ := congruent_of_eq (κ := κ₁) (γ₂ := fun s => starRingEnd ℂ (γ₂ s))
      (T₂ := fun s => starRingEnd ℂ (deriv γ₂ s)) hJc hd₁ (fun s hs => ⟨(hd₂ s hs).1.star, by
        refine ((hd₂ s hs).2.star).congr_deriv ?_
        rw [Complex.star_def, map_mul, map_mul, Complex.conj_ofReal, conj_I, h hs, Pi.neg_apply]
        push_cast; ring⟩) h₁.speed
        (fun s hs => by simp only [RCLike.norm_conj]; exact h₂.speed s hs)
    exact ⟨conjLIE.toIsometryEquiv.trans e, fun s hs => he s hs⟩

/-! ### The named curves, parametrized by arc length -/

/-- `γ` is, on `J`, an arc of the curve `m` up to a congruence of the plane, traversed regularly:
the parameter change `θ` has a derivative different from zero. -/
def IsArcOf (γ : ℝ → ℂ) (J : Set ℝ) (m : ℝ → ℂ) : Prop :=
  ∃ (e : ℂ ≃ᵢ ℂ) (θ : ℝ → ℝ), (∀ s ∈ J, DifferentiableAt ℝ θ s ∧ deriv θ s ≠ 0) ∧
    ∀ s ∈ J, γ s = e (m (θ s))

/-- The curve `m` with velocity `σ u e^{ipx}`, after a parameter change with `θ' = ε/σ(θ)`,
`ε = ±1`, has arc length as parameter and `ρ = |σ/p|`. -/
lemma naturalArc_of {m : ℝ → ℂ} {σ θ : ℝ → ℝ} {u : ℂ} {p a b c ε : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hm : LinearAngle m σ u p) (hσ : Continuous σ) (hp : p ≠ 0) (hε : ε ^ 2 = 1)
    (h0 : ∀ s ∈ J, σ (θ s) ≠ 0) (hθ : ∀ s ∈ J, HasDerivAt θ (ε / σ (θ s)) s)
    (hq : ∀ s ∈ J, (σ (θ s) / p) ^ 2 = a * s ^ 2 + b * s + c) :
    NaturalArc (fun s => m (θ s)) J a b c ∧
      ∀ γ, NaturalArc γ J a b c → J.OrdConnected → IsArcOf γ J m := by
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; norm_num at hε
  have hεa : |ε| = 1 := by
    have := sq_abs ε; rw [hε] at this
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg ε) two_ne_zero).1 this
  set T : ℝ → ℂ := fun s => ε * (u * exp ((p * θ s : ℝ) * I)) with hT
  have hd1 : ∀ s ∈ J, HasDerivAt (fun s => m (θ s)) (T s) s := by
    intro s hs
    have h1 := (hm.hasDerivAt (θ s)).scomp s (hθ s hs)
    refine h1.congr_deriv ?_
    have h2 : ((σ (θ s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0 s hs
    rw [Complex.real_smul, hT]; push_cast; field_simp
  have hd2 : ∀ s ∈ J, HasDerivAt T (((ε * p / σ (θ s) : ℝ) : ℂ) * I * T s) s := by
    intro s hs
    have h1 := ((hasDerivAt_unit_exp u p (θ s)).scomp s (hθ s hs)).const_mul (ε : ℂ)
    refine h1.congr_deriv ?_
    rw [Complex.real_smul, hT]; push_cast; ring
  have hTn : ∀ s, ‖T s‖ = 1 := fun s => by
    simp only [hT]
    rw [norm_mul, norm_unit_exp hm.unit, mul_one, Complex.norm_real, Real.norm_eq_abs, hεa]
  have hdT : ∀ s ∈ J, deriv (fun s => m (θ s)) s = T s := fun s hs => (hd1 s hs).deriv
  have hddT : ∀ s ∈ J, deriv (deriv fun s => m (θ s)) s =
      ((ε * p / σ (θ s) : ℝ) : ℂ) * I * T s := by
    intro s hs
    have : deriv (fun s => m (θ s)) =ᶠ[𝓝 s] T := by
      filter_upwards [hJ.mem_nhds hs] with x hx using hdT x hx
    rw [this.deriv_eq, (hd2 s hs).deriv]
  have hcθ : ContinuousOn θ J := fun s hs => (hθ s hs).continuousAt.continuousWithinAt
  have hcT : ContinuousOn T J := fun s hs => (hd2 s hs).continuousAt.continuousWithinAt
  have hcurv : ∀ s ∈ J, curvRadius (fun s => m (θ s)) s = |σ (θ s) / p| := by
    intro s hs
    have h1 : starRingEnd ℂ (T s) * T s = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hTn s]; norm_num
    have h2 : starRingEnd ℂ (T s) * (((ε * p / σ (θ s) : ℝ) : ℂ) * I * T s) =
        ((ε * p / σ (θ s) : ℝ) : ℂ) * I := by
      linear_combination (((ε * p / σ (θ s) : ℝ) : ℂ) * I) * h1
    rw [curvRadius, hddT s hs, hdT s hs, hTn s, h2, Complex.im_ofReal_mul, I_im, mul_one, one_pow,
      abs_div, abs_mul, hεa, one_mul, abs_div, one_div_div]
  have hN : NaturalArc (fun s => m (θ s)) J a b c := by
    refine ⟨?_, fun s hs => by rw [hdT s hs, hTn s], fun s hs => ?_, fun s hs => ?_⟩
    · have h1 : ContDiffOn ℝ (0 + 1) T J := by
        refine (contDiffOn_succ_iff_deriv_of_isOpen hJ).2
          ⟨fun s hs => (hd2 s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        rw [contDiffOn_zero]
        refine ContinuousOn.congr (f := fun s => ((ε * p / σ (θ s) : ℝ) : ℂ) * I * T s) ?_
          fun s hs => (hd2 s hs).deriv
        refine ContinuousOn.mul (ContinuousOn.mul ?_ continuousOn_const) hcT
        exact Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.div (hσ.comp_continuousOn hcθ) h0)
      have h2 : ContDiffOn ℝ (1 + 1) (fun s => m (θ s)) J := by
        refine (contDiffOn_succ_iff_deriv_of_isOpen hJ).2
          ⟨fun s hs => (hd1 s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        rw [zero_add] at h1
        exact h1.congr hdT
      simpa [one_add_one_eq_two] using h2
    · rw [hcurv s hs]; exact abs_pos.2 (div_ne_zero (h0 s hs) hp)
    · rw [hcurv s hs, sq_abs, hq s hs]
  refine ⟨hN, fun γ hγ hJc => ?_⟩
  obtain ⟨e, he⟩ := hγ.congruent hJ hJc hN
  exact ⟨e, θ, fun s hs => ⟨(hθ s hs).differentiableAt, by
    rw [(hθ s hs).deriv]; exact div_ne_zero hε0 (h0 s hs)⟩, he⟩

end AstroidTower
