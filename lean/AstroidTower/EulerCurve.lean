/-
"The Astroid Tower", Proposition 8.4: the Euler curve is not panalgebraic.

The Euler curve is the curve `p = a log (ρ/c)` with `a ≠ 0` and `c > 0`. Here `ρ` is the distance of
the point from the origin, and `p = ρ sin μ` is the signed distance of the tangent from the origin,
where `μ` is the angle from the radius to the tangent. `euler_curve` treats an arc with any regular
parameter, and `euler_curve_graph` and `not_panalgebraic_euler` treat a graph `y = y(x)`.

The proof. Let `t = log (ρ/c)`, `z = e^{iμ}`, and `e = e^{iω}` with the polar angle `ω`. On a part
of the arc with `cos μ ≠ 0` and `t ≠ 0` (`exists_part`) the derivatives of `z` and `e` with respect
to `t` are rational functions of `t`, `z` and `e`, and these three functions are algebraically
independent (`eval₃_eq_zero` in `EulerRelation.lean`). Since `x + iy = ρ e`, `x - iy = ρ / e`,
`(1 + iy')/(1 - iy') = (e z)²` and `ρ = 2 i a t z / (z² - 1)`, an equation `F(x, y, y') = 0` is a
relation between them, and this substitution does not lose a polynomial. So `F = 0`.

Only the first derivative of the curve is used, and it need not be continuous.
-/
import AstroidTower.EulerRelation
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace AstroidTower

open Set Filter Topology

/-! ### The functions of the proof -/

section frame

variable {X Y : ℝ → ℝ} {a c X' Y' s : ℝ}

/-- The derivative of `ρ = √(x² + y²)`. -/
lemma hasDerivAt_radius (hX : HasDerivAt X X' s) (hY : HasDerivAt Y Y' s)
    (hR : 0 < X s ^ 2 + Y s ^ 2) : HasDerivAt (fun s => √(X s ^ 2 + Y s ^ 2))
      (√(X s ^ 2 + Y s ^ 2) * ((X s * X' + Y s * Y') / (X s ^ 2 + Y s ^ 2))) s := by
  refine (((hX.pow 2).add (hY.pow 2)).sqrt hR.ne').congr_deriv ?_
  have h1 := Real.sq_sqrt hR.le
  have h2 := (Real.sqrt_pos.2 hR).ne'
  simp only [Pi.add_apply, Pi.pow_apply]
  field_simp
  rw [h1]
  push_cast
  ring

/-- The derivative of `t = log (ρ / c)`. -/
lemma hasDerivAt_logRadius (hc : 0 < c) (hX : HasDerivAt X X' s) (hY : HasDerivAt Y Y' s)
    (hR : 0 < X s ^ 2 + Y s ^ 2) : HasDerivAt (fun s => Real.log (√(X s ^ 2 + Y s ^ 2) / c))
      ((X s * X' + Y s * Y') / (X s ^ 2 + Y s ^ 2)) s := by
  have h2 := (Real.sqrt_pos.2 hR).ne'
  refine (((hasDerivAt_radius hX hY hR).div_const c).log (div_ne_zero h2 hc.ne')).congr_deriv ?_
  field_simp

/-- The derivative of `S = sin μ = a t / ρ`. -/
lemma hasDerivAt_sin (hc : 0 < c) (hX : HasDerivAt X X' s) (hY : HasDerivAt Y Y' s)
    (hR : 0 < X s ^ 2 + Y s ^ 2) :
    HasDerivAt (fun s => a * Real.log (√(X s ^ 2 + Y s ^ 2) / c) / √(X s ^ 2 + Y s ^ 2))
      (a * (1 - Real.log (√(X s ^ 2 + Y s ^ 2) / c)) / √(X s ^ 2 + Y s ^ 2) *
        ((X s * X' + Y s * Y') / (X s ^ 2 + Y s ^ 2))) s := by
  have h2 := (Real.sqrt_pos.2 hR).ne'
  refine (((hasDerivAt_logRadius hc hX hY hR).const_mul a).div
    (hasDerivAt_radius hX hY hR) h2).congr_deriv ?_
  field_simp

/-- The complex coordinates of the frame: `z = C + i S` with `C = σ √(1 - S²)`. -/
lemma hasDerivAt_frame {S : ℝ → ℝ} {S' σ : ℝ} (hσ : σ ^ 2 = 1) (hS : HasDerivAt S S' s)
    (h1 : S s ^ 2 < 1) : HasDerivAt
      (fun s => ((σ * √(1 - S s ^ 2) : ℝ) : ℂ) + (S s : ℂ) * Complex.I)
      (S' * Complex.I * ((σ * √(1 - S s ^ 2) : ℝ) + (S s : ℂ) * Complex.I) /
        (σ * √(1 - S s ^ 2) : ℝ)) s := by
  have h2 : 0 < 1 - S s ^ 2 := by linarith
  have h3 := Real.sq_sqrt h2.le
  have h4 := (Real.sqrt_pos.2 h2).ne'
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have h5 : HasDerivAt (fun s => σ * √(1 - S s ^ 2)) (-(S s * S') / (σ * √(1 - S s ^ 2))) s := by
    refine ((((hS.pow 2).const_sub 1).sqrt h2.ne').const_mul σ).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    rw [hσ]
    push_cast
    ring
  refine (h5.ofReal_comp.add (hS.ofReal_comp.mul_const Complex.I)).congr_deriv ?_
  have h6 : ((σ * √(1 - S s ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hσ0 h4
  generalize σ * √(1 - S s ^ 2) = C at h6
  push_cast
  field_simp
  linear_combination (-(S' : ℂ) * S s) * Complex.I_sq

end frame

/-- A part of the arc on which `cos μ` has a constant sign `σ` and `t = log (ρ / c)` is not zero.
Here `cos μ = (x x' + y y') / (ρ v)` with the speed `v`, and `sin μ = a t / ρ`. -/
lemma exists_part {X Y : ℝ → ℝ} {a c α β : ℝ} (hc : 0 < c)
    (hd : ∀ s ∈ Ioo α β, DifferentiableAt ℝ X s ∧ DifferentiableAt ℝ Y s)
    (hreg : ∀ s ∈ Ioo α β, deriv X s ≠ 0 ∨ deriv Y s ≠ 0)
    (heq : ∀ s ∈ Ioo α β, (X s * deriv Y s - Y s * deriv X s) /
      √(deriv X s ^ 2 + deriv Y s ^ 2) = a * Real.log (√(X s ^ 2 + Y s ^ 2) / c))
    (hρ : ¬ ∃ r, ∀ s ∈ Ioo α β, √(X s ^ 2 + Y s ^ 2) = r) :
    ∃ α' β' σ : ℝ, α' < β' ∧ Ioo α' β' ⊆ Ioo α β ∧ σ ^ 2 = 1 ∧ ∀ s ∈ Ioo α' β',
      0 < X s ^ 2 + Y s ^ 2 ∧ Real.log (√(X s ^ 2 + Y s ^ 2) / c) ≠ 0 ∧
      (a * Real.log (√(X s ^ 2 + Y s ^ 2) / c) / √(X s ^ 2 + Y s ^ 2)) ^ 2 < 1 ∧
      X s * deriv X s + Y s * deriv Y s =
        σ * √(1 - (a * Real.log (√(X s ^ 2 + Y s ^ 2) / c) / √(X s ^ 2 + Y s ^ 2)) ^ 2) *
          (√(X s ^ 2 + Y s ^ 2) * √(deriv X s ^ 2 + deriv Y s ^ 2)) := by
  have hR' : ∀ s ∈ Ioo α β, HasDerivAt (fun s => X s ^ 2 + Y s ^ 2)
      (2 * (X s * deriv X s + Y s * deriv Y s)) s := by
    intro s hs
    refine (((hd s hs).1.hasDerivAt.pow 2).add ((hd s hs).2.hasDerivAt.pow 2)).congr_deriv ?_
    push_cast
    ring
  -- a point where `ρ' ≠ 0`
  obtain ⟨s₀, hs₀, h₀⟩ : ∃ s ∈ Ioo α β, X s * deriv X s + Y s * deriv Y s ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    refine hρ ?_
    rcases (Ioo α β).eq_empty_or_nonempty with h1 | ⟨s₀, hs₀⟩
    · exact ⟨0, fun s hs => by rw [h1] at hs; exact absurd hs (notMem_empty s)⟩
    · refine ⟨√(X s₀ ^ 2 + Y s₀ ^ 2), fun s hs => congrArg Real.sqrt ?_⟩
      refine isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun s => X s ^ 2 + Y s ^ 2)
        isPreconnected_Ioo (fun s hs => (hR' s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_) hs hs₀
      rw [(hR' s hs).deriv, hcon s hs, mul_zero, Pi.zero_apply]
  set S : ℝ → ℝ := fun s =>
    a * Real.log (√(X s ^ 2 + Y s ^ 2) / c) / √(X s ^ 2 + Y s ^ 2) with hS
  -- `sin² μ + cos² μ = 1`
  have hv : ∀ s ∈ Ioo α β, 0 < deriv X s ^ 2 + deriv Y s ^ 2 := by
    intro s hs
    rcases hreg s hs with h1 | h1 <;> positivity
  have hsq : ∀ s ∈ Ioo α β, 0 < X s ^ 2 + Y s ^ 2 →
      (X s * deriv X s + Y s * deriv Y s) ^ 2 = (1 - S s ^ 2) *
        ((X s ^ 2 + Y s ^ 2) * (deriv X s ^ 2 + deriv Y s ^ 2)) := by
    intro s hs hR
    have h1 : X s * deriv Y s - Y s * deriv X s =
        S s * √(X s ^ 2 + Y s ^ 2) * √(deriv X s ^ 2 + deriv Y s ^ 2) := by
      rw [hS]
      simp only
      rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 hR).ne', ← heq s hs,
        div_mul_cancel₀ _ (Real.sqrt_pos.2 (hv s hs)).ne']
    have h2 := congrArg (· ^ 2) h1
    simp only [mul_pow, Real.sq_sqrt hR.le, Real.sq_sqrt (hv s hs).le] at h2
    linear_combination -h2
  -- near this point `ρ' ≠ 0`
  have hR₀ : 0 < X s₀ ^ 2 + Y s₀ ^ 2 := by
    by_contra h1
    have h2 : X s₀ = 0 := by nlinarith [sq_nonneg (X s₀), sq_nonneg (Y s₀)]
    have h3 : Y s₀ = 0 := by nlinarith [sq_nonneg (X s₀), sq_nonneg (Y s₀)]
    exact h₀ (by rw [h2, h3]; ring)
  have hSd : ∀ s ∈ Ioo α β, 0 < X s ^ 2 + Y s ^ 2 → ContinuousAt S s := fun s hs hR =>
    (hasDerivAt_sin hc (hd s hs).1.hasDerivAt (hd s hs).2.hasDerivAt hR).continuousAt
  have hS₀ : S s₀ ^ 2 < 1 := by
    have h1 := hsq s₀ hs₀ hR₀
    have h2 : 0 < (X s₀ * deriv X s₀ + Y s₀ * deriv Y s₀) ^ 2 := by positivity
    have h3 := mul_pos hR₀ (hv s₀ hs₀)
    rw [h1] at h2
    linarith [(pos_iff_pos_of_mul_pos h2).2 h3]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((isOpen_Ioo.eventually_mem hs₀).and
      (((hR' s₀ hs₀).continuousAt.eventually_const_lt hR₀).and
        (((hSd s₀ hs₀ hR₀).pow 2).eventually_lt_const hS₀)))
  rw [Real.ball_eq_Ioo] at hball
  have hne : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), X s * deriv X s + Y s * deriv Y s ≠ 0 := by
    intro s hs h1
    obtain ⟨h2, h3, h4⟩ := hball s hs
    have h5 := hsq s h2 h3
    rw [h1, zero_pow two_ne_zero] at h5
    exact (mul_pos (sub_pos.2 h4) (mul_pos h3 (hv s h2))).ne h5
  -- its sign is constant
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε),
      X s * deriv X s + Y s * deriv Y s = σ * |X s * deriv X s + Y s * deriv Y s| := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo (s₀ - ε) (s₀ + ε))
      (fun s hs => (hR' s (hball s hs).1).hasDerivWithinAt) (m := 0)
      (fun s hs => mul_ne_zero two_ne_zero (hne s hs)) with h1 | h1
    · refine ⟨-1, by norm_num, fun s hs => ?_⟩
      rw [abs_of_neg (by linarith [h1 s hs])]
      ring
    · refine ⟨1, by norm_num, fun s hs => ?_⟩
      rw [abs_of_pos (by linarith [h1 s hs]), one_mul]
  have hcos : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), X s * deriv X s + Y s * deriv Y s =
      σ * √(1 - S s ^ 2) * (√(X s ^ 2 + Y s ^ 2) * √(deriv X s ^ 2 + deriv Y s ^ 2)) := by
    intro s hs
    obtain ⟨h2, h3, h4⟩ := hball s hs
    have h4 : S s ^ 2 < 1 := h4
    rw [mul_assoc, ← Real.sqrt_mul h3.le, ← Real.sqrt_mul (sub_nonneg.2 h4.le), ← hsq s h2 h3,
      Real.sqrt_sq_eq_abs]
    exact hσs s hs
  -- a point where `t ≠ 0`
  have hmem₀ : s₀ ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  have ht : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), HasDerivAt
      (fun s => Real.log (√(X s ^ 2 + Y s ^ 2) / c)) _ s := fun s hs =>
    hasDerivAt_logRadius hc (hd s (hball s hs).1).1.hasDerivAt (hd s (hball s hs).1).2.hasDerivAt
      (hball s hs).2.1
  obtain ⟨s₁, hs₁, h₁⟩ := (((ht s₀ hmem₀).eventually_ne (c := 0)
    (div_ne_zero h₀ hR₀.ne')).and (eventually_nhdsWithin_of_eventually_nhds
      (isOpen_Ioo.eventually_mem hmem₀))).exists
  obtain ⟨η, hη, hball'⟩ := Metric.eventually_nhds_iff_ball.1
    ((isOpen_Ioo.eventually_mem h₁).and ((ht s₁ h₁).continuousAt.eventually_ne hs₁))
  rw [Real.ball_eq_Ioo] at hball'
  refine ⟨s₁ - η, s₁ + η, σ, by linarith, fun s hs => (hball s (hball' s hs).1).1, hσ,
    fun s hs => ?_⟩
  obtain ⟨h2, h3⟩ := hball' s hs
  exact ⟨(hball s h2).2.1, h3, (hball s h2).2.2, hcos s h2⟩

/-- The coordinates `x`, `y` and the slope `y' / x'` satisfy no polynomial relation with complex
coefficients. The theorems below state this in the terms of the paper. -/
theorem eq_zero_of_euler {X Y : ℝ → ℝ} {a c α β : ℝ} (ha : a ≠ 0) (hc : 0 < c)
    (hd : ∀ s ∈ Ioo α β, DifferentiableAt ℝ X s ∧ DifferentiableAt ℝ Y s)
    (hreg : ∀ s ∈ Ioo α β, deriv X s ≠ 0 ∨ deriv Y s ≠ 0)
    (heq : ∀ s ∈ Ioo α β, (X s * deriv Y s - Y s * deriv X s) /
      √(deriv X s ^ 2 + deriv Y s ^ 2) = a * Real.log (√(X s ^ 2 + Y s ^ 2) / c))
    (hρ : ¬ ∃ r, ∀ s ∈ Ioo α β, √(X s ^ 2 + Y s ^ 2) = r) {F : MvPolynomial (Fin 3) ℂ}
    (hF : ∀ s ∈ Ioo α β, deriv X s ≠ 0 →
      MvPolynomial.eval ![(X s : ℂ), (Y s : ℂ), ((deriv Y s / deriv X s : ℝ) : ℂ)] F = 0) :
    F = 0 := by
  obtain ⟨α', β', σ, hαβ, hsub, hσ, hpart⟩ := exists_part hc hd hreg heq hρ
  have hI := Complex.I_ne_zero
  have hI2 := Complex.I_sq
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  -- the functions of the proof
  set ρ : ℝ → ℝ := fun s => √(X s ^ 2 + Y s ^ 2) with hρdef
  set t : ℝ → ℝ := fun s => Real.log (√(X s ^ 2 + Y s ^ 2) / c) with htdef
  set S : ℝ → ℝ := fun s =>
    a * Real.log (√(X s ^ 2 + Y s ^ 2) / c) / √(X s ^ 2 + Y s ^ 2) with hSdef
  set C : ℝ → ℝ := fun s => σ * √(1 - S s ^ 2) with hCdef
  set v : ℝ → ℝ := fun s => √(deriv X s ^ 2 + deriv Y s ^ 2) with hvdef
  set z : ℝ → ℂ := fun s => (C s : ℂ) + (S s : ℂ) * Complex.I with hzdef
  set e : ℝ → ℂ := fun s => ((X s : ℂ) + (Y s : ℂ) * Complex.I) / (ρ s : ℂ) with hedef
  set δ : ℝ → ℝ := fun s => (X s * deriv X s + Y s * deriv Y s) / (X s ^ 2 + Y s ^ 2) with hδdef
  -- real identities
  have hreal : ∀ s ∈ Ioo α' β', 0 < ρ s ∧ 0 < v s ∧ t s ≠ 0 ∧ C s ≠ 0 ∧
      ρ s ^ 2 = X s ^ 2 + Y s ^ 2 ∧ v s ^ 2 = deriv X s ^ 2 + deriv Y s ^ 2 ∧
      C s ^ 2 + S s ^ 2 = 1 ∧ S s * ρ s = a * t s ∧ δ s * ρ s = C s * v s ∧
      X s * deriv Y s - Y s * deriv X s = S s * ρ s * v s ∧
      X s * deriv X s + Y s * deriv Y s = C s * ρ s * v s ∧ ρ s = c * Real.exp (t s) := by
    intro s hs
    obtain ⟨h1, h2, h3, h4⟩ := hpart s hs
    have h3 : S s ^ 2 < 1 := h3
    have h4 : X s * deriv X s + Y s * deriv Y s = C s * (ρ s * v s) := h4
    have hv0 : 0 < deriv X s ^ 2 + deriv Y s ^ 2 := by
      rcases hreg s (hsub hs) with h5 | h5 <;> positivity
    have r1 : 0 < ρ s := Real.sqrt_pos.2 h1
    have r2 : 0 < v s := Real.sqrt_pos.2 hv0
    have r3 : C s ≠ 0 := mul_ne_zero hσ0 (Real.sqrt_pos.2 (by linarith)).ne'
    have r4 : ρ s ^ 2 = X s ^ 2 + Y s ^ 2 := Real.sq_sqrt h1.le
    have r5 : v s ^ 2 = deriv X s ^ 2 + deriv Y s ^ 2 := Real.sq_sqrt hv0.le
    have r6 : C s ^ 2 + S s ^ 2 = 1 := by
      simp only [hCdef]
      rw [mul_pow, hσ, Real.sq_sqrt (by linarith)]
      ring
    have r7 : S s * ρ s = a * t s := div_mul_cancel₀ _ r1.ne'
    have r8 : δ s * ρ s = C s * v s := by
      simp only [hδdef]
      rw [← r4, h4]
      field_simp
    have r9 : X s * deriv Y s - Y s * deriv X s = S s * ρ s * v s := by
      rw [r7]
      exact (div_eq_iff r2.ne').1 (heq s (hsub hs))
    have r10 : ρ s = c * Real.exp (t s) := by
      simp only [htdef]
      rw [Real.exp_log (div_pos r1 hc)]
      field_simp
    exact ⟨r1, r2, h2, r3, r4, r5, r6, r7, r8, r9, by rw [h4]; ring, r10⟩
  -- complex identities
  have hcomplex : ∀ s ∈ Ioo α' β', (C s : ℂ) ≠ 0 ∧ (S s : ℂ) ≠ 0 ∧ z s ≠ 0 ∧ e s ≠ 0 ∧
      z s ^ 2 + 1 = 2 * C s * z s ∧ z s ^ 2 - 1 = 2 * Complex.I * S s * z s ∧
      e s * z s * v s = deriv X s + deriv Y s * Complex.I ∧
      2 * a * Complex.I * t s * z s / (z s ^ 2 - 1) = ρ s := by
    intro s hs
    obtain ⟨r1, r2, r3, r4, r5, -, r7, r8, -, r10, r11, -⟩ := hreal s hs
    have q1 : (ρ s : ℂ) ≠ 0 := by exact_mod_cast r1.ne'
    have q2 : (v s : ℂ) ≠ 0 := by exact_mod_cast r2.ne'
    have q3 : (t s : ℂ) ≠ 0 := by exact_mod_cast r3
    have q4 : (C s : ℂ) ≠ 0 := by exact_mod_cast r4
    have q5 : (ρ s : ℂ) ^ 2 = X s ^ 2 + Y s ^ 2 := by exact_mod_cast r5
    have q7 : (C s : ℂ) ^ 2 + S s ^ 2 = 1 := by exact_mod_cast r7
    have q8 : (S s : ℂ) * ρ s = a * t s := by exact_mod_cast r8
    have q10 : (X s : ℂ) * (deriv Y s : ℝ) - Y s * (deriv X s : ℝ) = S s * ρ s * v s := by
      exact_mod_cast r10
    have q11 : (X s : ℂ) * (deriv X s : ℝ) + Y s * (deriv Y s : ℝ) = C s * ρ s * v s := by
      exact_mod_cast r11
    have q13 : (S s : ℂ) ≠ 0 := left_ne_zero_of_mul (q8 ▸ mul_ne_zero hac q3)
    have hz : z s = (C s : ℂ) + (S s : ℂ) * Complex.I := rfl
    have he : e s = ((X s : ℂ) + (Y s : ℂ) * Complex.I) / (ρ s : ℂ) := rfl
    have p1 : z s ≠ 0 := by
      intro h0
      have h1 : z s * ((C s : ℂ) - (S s : ℂ) * Complex.I) = 1 := by
        rw [hz]; linear_combination q7 - (S s : ℂ) ^ 2 * hI2
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have p2 : z s ^ 2 + 1 = 2 * C s * z s := by
      rw [hz]; linear_combination (S s : ℂ) ^ 2 * hI2 - q7
    have p3 : z s ^ 2 - 1 = 2 * Complex.I * S s * z s := by
      rw [hz]; linear_combination q7 - (S s : ℂ) ^ 2 * hI2
    have p4 : e s * z s * v s = deriv X s + deriv Y s * Complex.I := by
      have h1 : z s * v s * ρ s =
          ((X s : ℂ) - (Y s : ℂ) * Complex.I) *
            ((deriv X s : ℝ) + (deriv Y s : ℝ) * Complex.I) := by
        rw [hz]
        linear_combination -q11 - Complex.I * q10 + (Y s : ℂ) * (deriv Y s : ℝ) * hI2
      have h2 : e s * ρ s = (X s : ℂ) + (Y s : ℂ) * Complex.I := by
        rw [he]; field_simp
      refine mul_right_cancel₀ (pow_ne_zero 2 q1) ?_
      linear_combination z s * v s * ρ s * h2 + ((X s : ℂ) + (Y s : ℂ) * Complex.I) * h1 -
        ((deriv X s : ℝ) + (deriv Y s : ℝ) * Complex.I) * q5 -
        (Y s : ℂ) ^ 2 * ((deriv X s : ℝ) + (deriv Y s : ℝ) * Complex.I) * hI2
    refine ⟨q4, q13, p1, ?_, p2, p3, p4, ?_⟩
    · intro h0
      rw [h0, zero_mul, zero_mul] at p4
      have h1 := congrArg Complex.re p4
      have h2 := congrArg Complex.im p4
      simp at h1 h2
      rcases hreg s (hsub hs) with h3 | h3
      exacts [h3 h1.symm, h3 h2.symm]
    · rw [p3]
      field_simp
      linear_combination -q8
  -- the polynomial in `t`, `z`, `e`
  obtain ⟨n, H, hH⟩ := exists_cleared F
  obtain ⟨m, K, hK⟩ := exists_cleared₃ (2 * a * Complex.I) ((MvPolynomial.X 2 ^ 2 + 1) * H)
  have hK0 : K = 0 := by
    refine eval₃_eq_zero (k := 2 * a * Complex.I / c) (τ := t) (δ := δ) (z := z) (e := e)
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hac) hI) hcc) hαβ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      K ?_
    · intro s hs h0
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := hreal s hs
      rw [h0, zero_mul] at r9
      exact mul_ne_zero r4 r2.ne' r9.symm
    · exact fun s hs => (hreal s hs).2.2.1
    · exact fun s hs => (hcomplex s hs).2.2.2.1
    · intro s hs
      obtain ⟨p1, p2, p3, p4, p5, -⟩ := hcomplex s hs
      rw [p5]
      exact mul_ne_zero (mul_ne_zero two_ne_zero p1) p3
    · intro s hs
      exact hasDerivAt_logRadius hc (hd s (hsub hs)).1.hasDerivAt (hd s (hsub hs)).2.hasDerivAt
        (hpart s hs).1
    · intro s hs
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := hreal s hs
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hcomplex s hs
      have h1 := hasDerivAt_sin (a := a) hc (hd s (hsub hs)).1.hasDerivAt
        (hd s (hsub hs)).2.hasDerivAt (hpart s hs).1
      refine (hasDerivAt_frame hσ h1 (hpart s hs).2.2.1).congr_deriv ?_
      have q1 : (ρ s : ℂ) ≠ 0 := by exact_mod_cast r1.ne'
      have q3 : (t s : ℂ) ≠ 0 := by exact_mod_cast r3
      have q8 : (S s : ℂ) * ρ s = a * t s := by exact_mod_cast r8
      change ((a * (1 - t s) / ρ s * δ s : ℝ) : ℂ) * Complex.I * z s / C s = _
      rw [p5, p6]
      push_cast
      field_simp
      linear_combination (-((1 - t s) * δ s) : ℂ) * q8
    · intro s hs
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := hreal s hs
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hcomplex s hs
      have q1 : (ρ s : ℂ) ≠ 0 := by exact_mod_cast r1.ne'
      have q9 : (δ s : ℂ) * ρ s = C s * v s := by exact_mod_cast r9
      have h1 := (hd s (hsub hs)).1.hasDerivAt
      have h2 := (hd s (hsub hs)).2.hasDerivAt
      refine ((h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).div
        (hasDerivAt_radius h1 h2 (hpart s hs).1).ofReal_comp q1).congr_deriv ?_
      change ((deriv X s + deriv Y s * Complex.I) * (ρ s : ℂ) -
        (X s + Y s * Complex.I) * ((ρ s * δ s : ℝ) : ℂ)) / (ρ s : ℂ) ^ 2 = _
      have h3 : (X s : ℂ) + Y s * Complex.I = e s * ρ s := by
        simp only [hedef]; field_simp
      rw [p5, p6, h3, ← p7]
      push_cast
      field_simp
      simp only [hzdef]
      linear_combination (-(C s + S s * Complex.I) : ℂ) * q9
    · intro s hs
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := hreal s hs
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hcomplex s hs
      have q8 : (S s : ℂ) * ρ s = a * t s := by exact_mod_cast r8
      have q12 : (ρ s : ℂ) = c * Complex.exp (t s) := by exact_mod_cast congrArg Complex.ofReal r12
      have h1 := Complex.exp_ne_zero (t s)
      rw [q12] at q8
      rw [Complex.exp_neg]
      field_simp
      linear_combination c * Complex.exp (t s) * p6 + 2 * Complex.I * z s * q8
    · intro s hs
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := hreal s hs
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hcomplex s hs
      have q1 : (ρ s : ℂ) ≠ 0 := by exact_mod_cast r1.ne'
      have q2 : (v s : ℂ) ≠ 0 := by exact_mod_cast r2.ne'
      have q5 : (ρ s : ℂ) ^ 2 = X s ^ 2 + Y s ^ 2 := by exact_mod_cast r5
      have q6 : (v s : ℂ) ^ 2 = (deriv X s : ℝ) ^ 2 + (deriv Y s : ℝ) ^ 2 := by exact_mod_cast r6
      have h1 : z s ^ 2 - 1 ≠ 0 := by
        rw [p6]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hI) p2) p3
      have h3 : e s * ρ s = (X s : ℂ) + Y s * Complex.I := by
        simp only [hedef]; field_simp
      have h4 : (ρ s : ℂ) / e s = (X s : ℂ) - Y s * Complex.I := by
        rw [div_eq_iff p4]
        refine mul_right_cancel₀ q1 ?_
        linear_combination q5 - ((X s : ℂ) - Y s * Complex.I) * h3 + (Y s : ℂ) ^ 2 * hI2
      rw [hK _ _ _ h1 p4, p8, mul_comm (ρ s : ℂ) (e s), h3, h4, map_mul]
      refine mul_eq_zero_of_right _ ?_
      -- `e z` is the unit tangent
      have h5 : ((e s * z s) ^ 2 + 1) * v s ^ 2 =
          2 * (deriv X s : ℝ) * ((deriv X s : ℝ) + (deriv Y s : ℝ) * Complex.I) := by
        linear_combination (e s * z s * v s + (deriv X s : ℝ) + (deriv Y s : ℝ) * Complex.I) * p7
          + q6 + ((deriv Y s : ℝ) : ℂ) ^ 2 * hI2
      have h6 : ((e s * z s) ^ 2 - 1) * v s ^ 2 = 2 * Complex.I * (deriv Y s : ℝ) *
          ((deriv X s : ℝ) + (deriv Y s : ℝ) * Complex.I) := by
        linear_combination (e s * z s * v s + (deriv X s : ℝ) + (deriv Y s : ℝ) * Complex.I) * p7
          - q6 - ((deriv Y s : ℝ) : ℂ) ^ 2 * hI2
      by_cases hX : deriv X s = 0
      · -- a vertical tangent
        have h7 : (e s * z s) ^ 2 + 1 = 0 := by
          refine (mul_eq_zero.1 (h5.trans ?_)).resolve_right (pow_ne_zero 2 q2)
          rw [hX, Complex.ofReal_zero, mul_zero, zero_mul]
        simp [h7]
      · have hX' : ((deriv X s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hX
        have h7 : ((deriv X s : ℝ) : ℂ) + (deriv Y s : ℝ) * Complex.I ≠ 0 := by
          rw [← p7]
          exact mul_ne_zero (mul_ne_zero p4 p3) q2
        have h8 : (e s * z s) ^ 2 + 1 ≠ 0 := by
          refine left_ne_zero_of_mul (b := (v s : ℂ) ^ 2) ?_
          rw [h5]
          exact mul_ne_zero (mul_ne_zero two_ne_zero hX') h7
        have e1 : ((X s : ℂ) + Y s * Complex.I + (X s - Y s * Complex.I)) / 2 = X s := by ring
        have e2 : ((X s : ℂ) + Y s * Complex.I - (X s - Y s * Complex.I)) / (2 * Complex.I) =
            Y s := by
          field_simp; ring
        have e3 : -Complex.I * ((e s * z s) ^ 2 - 1) / ((e s * z s) ^ 2 + 1) =
            ((deriv Y s / deriv X s : ℝ) : ℂ) := by
          rw [div_eq_iff h8]
          refine mul_right_cancel₀ (pow_ne_zero 2 q2) ?_
          rw [mul_assoc, h6, mul_assoc ((deriv Y s / deriv X s : ℝ) : ℂ), h5]
          push_cast
          field_simp
          linear_combination (-((deriv Y s : ℝ) *
            ((deriv X s : ℝ) + (deriv Y s : ℝ) * Complex.I)) : ℂ) * hI2
        rw [hH _ _ _ h8, e1, e2, e3, hF s (hsub hs) hX, mul_zero, mul_zero]
  have hG0 : (MvPolynomial.X 2 ^ 2 + 1) * H = 0 := by
    refine eq_zero_of_cleared₃ (mul_ne_zero (mul_ne_zero two_ne_zero hac) hI)
      fun t z e hz he => ?_
    have h1 := hK t z e hz he
    rw [hK0, map_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ (mul_ne_zero hz he))
  have hH0 : H = 0 := by
    refine (mul_eq_zero.1 hG0).resolve_left fun h0 => ?_
    have h1 := congrArg (MvPolynomial.eval (0 : Fin 3 → ℂ)) h0
    simp at h1
  refine eq_zero_of_cleared fun u v w hw => ?_
  have h1 := hH u v w hw
  rw [hH0, map_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hw)

/-! ### The Euler curve -/

/-- The signed distance `p = ρ sin μ` of the tangent from the origin, for the direction in which the
parameter grows: `p = (x y' - y x')/√(x'² + y'²)`. See `tangentDist_eq`. -/
noncomputable def tangentDist (γ : ℝ → ℂ) (s : ℝ) : ℝ :=
  (starRingEnd ℂ (γ s) * deriv γ s).im / ‖deriv γ s‖

/-- `p = ρ sin μ`, where `μ` is the angle from the radius `γ` to the tangent `γ'`. -/
theorem tangentDist_eq {γ : ℝ → ℂ} {s : ℝ} (h : γ s ≠ 0) :
    tangentDist γ s = ‖γ s‖ * Real.sin (Complex.arg (deriv γ s / γ s)) := by
  have h1 : (‖γ s‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
  have h2 : deriv γ s / γ s = (((‖γ s‖ ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (γ s) * deriv γ s) := by
    have h3 := Complex.mul_conj' (γ s)
    rw [div_eq_iff h]
    push_cast
    field_simp
    linear_combination (-deriv γ s) * h3
  have h4 := norm_ne_zero_iff.2 h
  rw [Complex.sin_arg, norm_div, h2, Complex.im_ofReal_mul, tangentDist]
  field_simp

/-- An arc of the Euler curve `p = a log (ρ/c)`, with a regular parameter `s` in `(α, β)`. The
curve does not go through the origin, where the logarithm has no meaning. -/
structure IsEulerArc (a c : ℝ) (γ : ℝ → ℂ) (α β : ℝ) : Prop where
  differentiableAt : ∀ s ∈ Ioo α β, DifferentiableAt ℝ γ s
  deriv_ne_zero : ∀ s ∈ Ioo α β, deriv γ s ≠ 0
  ne_zero : ∀ s ∈ Ioo α β, γ s ≠ 0
  equation : ∀ s ∈ Ioo α β, tangentDist γ s = a * Real.log (‖γ s‖ / c)

/-- **Proposition 8.4, with complex coefficients.** Along an arc of the Euler curve on which `ρ` is
not constant, `x`, `y` and `y' = dy/dx` satisfy no equation `F(x, y, y') = 0` with a polynomial
`F ≠ 0` with complex coefficients. The equation is asked for only where the tangent is not vertical,
so that `y'` has a value. -/
theorem euler_curve_complex {a c α β : ℝ} {γ : ℝ → ℂ} (ha : a ≠ 0) (hc : 0 < c)
    (h : IsEulerArc a c γ α β) (hρ : ¬ ∃ r, ∀ s ∈ Ioo α β, ‖γ s‖ = r) :
    ¬ ∃ F : MvPolynomial (Fin 3) ℂ, F ≠ 0 ∧ ∀ s ∈ Ioo α β, (deriv γ s).re ≠ 0 →
      MvPolynomial.eval ![((γ s).re : ℂ), ((γ s).im : ℂ),
        (((deriv γ s).im / (deriv γ s).re : ℝ) : ℂ)] F = 0 := by
  rintro ⟨F, hF0, hF⟩
  have hX : ∀ s ∈ Ioo α β, HasDerivAt (fun s => (γ s).re) (deriv γ s).re s := fun s hs =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h.differentiableAt s hs).hasDerivAt
  have hY : ∀ s ∈ Ioo α β, HasDerivAt (fun s => (γ s).im) (deriv γ s).im s := fun s hs =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (h.differentiableAt s hs).hasDerivAt
  refine hF0 (eq_zero_of_euler (X := fun s => (γ s).re) (Y := fun s => (γ s).im) ha hc
    (fun s hs => ⟨(hX s hs).differentiableAt, (hY s hs).differentiableAt⟩) (fun s hs => ?_)
    (fun s hs => ?_) ?_ fun s hs => ?_)
  · rw [(hX s hs).deriv, (hY s hs).deriv]
    by_contra h0
    simp only [not_or, not_not] at h0
    exact h.deriv_ne_zero s hs (Complex.ext h0.1 h0.2)
  · rw [(hX s hs).deriv, (hY s hs).deriv, ← Complex.norm_eq_sqrt_sq_add_sq,
      ← Complex.norm_eq_sqrt_sq_add_sq, ← h.equation s hs, tangentDist]
    congr 1
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  · simpa only [← Complex.norm_eq_sqrt_sq_add_sq] using hρ
  · rw [(hX s hs).deriv, (hY s hs).deriv]
    exact hF s hs

/-- **Proposition 8.4 (The Euler curve is not panalgebraic).** Let `a ≠ 0` and `c > 0`, and take an
arc of the curve `p = a log (ρ/c)` on which `ρ` is not constant. No polynomial `F ≠ 0` in three
variables satisfies `F(x, y, y') = 0` along this arc. The arc has any regular parameter, and
`y' = dy/dx` has a value where the tangent is not vertical. -/
theorem euler_curve {a c α β : ℝ} {γ : ℝ → ℂ} (ha : a ≠ 0) (hc : 0 < c)
    (h : IsEulerArc a c γ α β) (hρ : ¬ ∃ r, ∀ s ∈ Ioo α β, ‖γ s‖ = r) :
    ¬ ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ ∀ s ∈ Ioo α β, (deriv γ s).re ≠ 0 →
      MvPolynomial.eval ![(γ s).re, (γ s).im, (deriv γ s).im / (deriv γ s).re] F = 0 := by
  rintro ⟨F, hF0, hF⟩
  refine euler_curve_complex ha hc h hρ
    ⟨MvPolynomial.map Complex.ofRealHom F, map_ofReal_ne_zero hF0, fun s hs h0 => ?_⟩
  have e : (![((γ s).re : ℂ), ((γ s).im : ℂ), (((deriv γ s).im / (deriv γ s).re : ℝ) : ℂ)] :
      Fin 3 → ℂ) = fun i =>
        ((![(γ s).re, (γ s).im, (deriv γ s).im / (deriv γ s).re] i : ℝ) : ℂ) := by
    funext i; fin_cases i <;> rfl
  rw [e, eval_cast, hF s hs h0, Complex.ofReal_zero]

/-- **Proposition 8.4, for a graph.** Let `y` be differentiable on an interval, and let its graph
satisfy `p = a log (ρ/c)`. The distance of the point `(x, y)` from the origin is `ρ = √(x² + y²)`,
and `p = (x y' - y)/√(1 + y'²)` is the signed distance of the tangent, for the direction in which
`x` grows. The other direction gives the equation with `-a`. If `ρ` is not constant, no polynomial
`F ≠ 0` satisfies `F(x, y, y') = 0` on the interval. The condition `ρ > 0` is not needed: where
`ρ = 0`, the equation is read with the value `log 0 = 0` of the library. -/
theorem euler_curve_graph {a c α β : ℝ} {y : ℝ → ℝ} (ha : a ≠ 0) (hc : 0 < c)
    (hy : ∀ x ∈ Ioo α β, DifferentiableAt ℝ y x)
    (h : ∀ x ∈ Ioo α β, (x * deriv y x - y x) / √(1 + deriv y x ^ 2) =
      a * Real.log (√(x ^ 2 + y x ^ 2) / c))
    (hρ : ¬ ∃ r, ∀ x ∈ Ioo α β, √(x ^ 2 + y x ^ 2) = r) :
    ¬ ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧
      ∀ x ∈ Ioo α β, MvPolynomial.eval ![x, y x, deriv y x] F = 0 := by
  rintro ⟨F, hF0, hF⟩
  have hid : ∀ x : ℝ, deriv (fun x : ℝ => x) x = 1 := fun x => (hasDerivAt_id x).deriv
  refine map_ofReal_ne_zero hF0 (eq_zero_of_euler (X := fun x => x) (Y := y) ha hc
    (fun x hx => ⟨differentiableAt_id, hy x hx⟩) (fun x _ => Or.inl ?_) (fun x hx => ?_) hρ
    fun x hx _ => ?_)
  · rw [hid]; exact one_ne_zero
  · rw [hid, one_pow, mul_one]
    exact h x hx
  · rw [hid, div_one]
    have e : (![(x : ℂ), ((y x : ℝ) : ℂ), ((deriv y x : ℝ) : ℂ)] : Fin 3 → ℂ) =
        fun i => ((![x, y x, deriv y x] i : ℝ) : ℂ) := by
      funext i; fin_cases i <;> rfl
    rw [e, eval_cast, hF x hx, Complex.ofReal_zero]

/-- **Proposition 8.4 (The Euler curve is not panalgebraic)**, in the terms of the definition
`Panalgebraic`: a function whose graph satisfies `p = a log (ρ/c)` on an interval, with `a ≠ 0`,
`c > 0` and `ρ` not constant, is not panalgebraic there. -/
theorem not_panalgebraic_euler {a c α β : ℝ} {y : ℝ → ℝ} (ha : a ≠ 0) (hc : 0 < c)
    (h : ∀ x ∈ Ioo α β, (x * deriv y x - y x) / √(1 + deriv y x ^ 2) =
      a * Real.log (√(x ^ 2 + y x ^ 2) / c))
    (hρ : ¬ ∃ r, ∀ x ∈ Ioo α β, √(x ^ 2 + y x ^ 2) = r) : ¬ Panalgebraic y α β := by
  rintro ⟨hy, F, hF, hFy⟩
  exact euler_curve_graph ha hc hy h hρ ⟨F, hF.ne_zero, hFy⟩

end AstroidTower
