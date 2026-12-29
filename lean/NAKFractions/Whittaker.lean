/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Section 4: the Whittaker function
`W_{κ,μ}` on the plane cut along `(-∞, 0]`.

Mathlib has no Whittaker functions. The definition is
`whitW κ μ z = e^{-z/2} z^κ V(1/2+μ-κ, 1/2-μ-κ, z)` with `V` from `Tricomi.lean`, the integral that
the paper uses in the proof of Theorem 4.2, continued to `Re (1/2+μ-κ) > -1`.

The file proves that this is the classical function: it satisfies Whittaker's equation
`W'' = (1/4 - κ/z + (μ²-1/4)/z²) W`, and `e^{z/2} z^{-κ} W → 1` for `|z| → ∞` in `Re z > 0`, which
singles out one solution. It also proves the recurrence in Remark 4.1 and that `W_{κ,μ}` and
`W_{κ-1,μ}` have no common zero.
-/
import NAKFractions.TricomiDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace NAKFractions

open Filter Topology Complex Set

/-! ### No common zeros -/

section Vanish

variable {U : Set ℂ} {V₀ V₁ p q : ℂ → ℂ} {z₀ : ℂ}

/-- If `V₀' = p V₁` and `V₁' = q V₁ - V₀`, and `V₀`, `V₁` vanish at `z₀`, then all derivatives of
`f V₀ + g V₁` vanish there. -/
lemma iteratedDeriv_eq_zero (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (h₀ : ∀ z ∈ U, HasDerivAt V₀ (p z * V₁ z) z)
    (h₁ : ∀ z ∈ U, HasDerivAt V₁ (q z * V₁ z - V₀ z) z)
    (hp : DifferentiableOn ℂ p U) (hq : DifferentiableOn ℂ q U) (hV₀ : V₀ z₀ = 0)
    (hV₁ : V₁ z₀ = 0) (k : ℕ) : ∀ f g : ℂ → ℂ, DifferentiableOn ℂ f U → DifferentiableOn ℂ g U →
      iteratedDeriv k (fun z => f z * V₀ z + g z * V₁ z) z₀ = 0 := by
  induction k with
  | zero => intro f g _ _; simp [hV₀, hV₁]
  | succ k ih =>
    intro f g hf hg
    rw [iteratedDeriv_succ']
    have h : deriv (fun z => f z * V₀ z + g z * V₁ z) =ᶠ[𝓝 z₀]
        fun z => (deriv f z - g z) * V₀ z + (f z * p z + deriv g z + g z * q z) * V₁ z := by
      filter_upwards [hU.mem_nhds hz₀] with z hz
      have d1 := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      have d2 := (hg.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      refine (((d1.mul (h₀ z hz)).add (d2.mul (h₁ z hz))).congr_deriv ?_).deriv
      ring
    rw [h.iteratedDeriv_eq k]
    exact ih _ _ ((hf.deriv hU).sub hg) (((hf.mul hp).add (hg.deriv hU)).add (hg.mul hq))

end Vanish

/-- `V(a+1,b+1)' = (1 + (a+b+1)/z) V(a+1,b+1) - V(a,b)`. -/
lemma hasDerivAt_kerV_succ {a : ℂ} (ha : -1 < a.re) (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (kerV (a + 1) (b + 1))
      ((z + a + b + 1) / z * kerV (a + 1) (b + 1) z - kerV a b z) z := by
  have ha' : -1 < (a + 1).re := by rw [add_re, one_re]; linarith
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  refine (hasDerivAt_kerV ha' (b + 1) hz).congr_deriv ?_
  have h := kerV_three_term ha b hz
  rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring]
  have h2 : kerV a b z = (z * (z + a + b + 1) * kerV (a + 1) (b + 1) z -
      (a + 1) * (b + 1) * kerV (a + 2) (b + 2) z) / z ^ 2 := by
    rw [← h]; field_simp
  rw [h2]
  field_simp
  ring

lemma isPreconnected_slitPlane : IsPreconnected slitPlane :=
  (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected

/-- `V(a,b,z)` and `V(a+1,b+1,z)` do not both vanish. -/
theorem kerV_ne {a : ℂ} (ha : -1 < a.re) (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    kerV a b z ≠ 0 ∨ kerV (a + 1) (b + 1) z ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  have hd : DifferentiableOn ℂ (kerV a b) slitPlane := fun w hw =>
    (hasDerivAt_kerV ha b hw).differentiableAt.differentiableWithinAt
  have han := hd.analyticOnNhd isOpen_slitPlane
  have hne : ∀ w ∈ slitPlane, w ≠ 0 := fun w hw => slitPlane_ne_zero hw
  have hk : ∀ k, iteratedDeriv k (kerV a b) z = 0 := by
    intro k
    have hp : DifferentiableOn ℂ (fun w : ℂ => a * b / w ^ 2) slitPlane :=
      (differentiableOn_const _).div (by fun_prop) fun w hw => pow_ne_zero 2 (hne w hw)
    have hq : DifferentiableOn ℂ (fun w : ℂ => (w + a + b + 1) / w) slitPlane :=
      DifferentiableOn.div (by fun_prop) differentiableOn_id hne
    have := iteratedDeriv_eq_zero isOpen_slitPlane hz (fun w hw => hasDerivAt_kerV ha b hw)
      (fun w hw => hasDerivAt_kerV_succ ha b hw) hp hq h0 h1 k (fun _ => 1) (fun _ => 0)
      (differentiableOn_const _) (differentiableOn_const _)
    simpa using this
  have htop : analyticOrderAt (kerV a b) z = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han z hz)).2 fun i _ => hk i
  have hz' := analyticOrderAt_eq_top.1 htop
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_slitPlane hz hz'
  obtain ⟨w, hw1, -, hw2⟩ := exists_kerV_ne_zero ha b 0 (Or.inl rfl)
  exact hw2 (hall (Or.inl hw1))

/-- `V(0,b,z)` is constant and tends to `1`, so it does not vanish. -/
lemma kerV_zero_ne (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : kerV 0 b z ≠ 0 := by
  intro h0
  have ha : -1 < (0 : ℂ).re := by simp
  obtain ⟨w, hw, -, hw1⟩ := exists_kerV_ne_zero ha b 0 (Or.inl rfl)
  have hd : ∀ x ∈ slitPlane, HasDerivAt (kerV 0 b) 0 x := fun x hx =>
    (hasDerivAt_kerV ha b hx).congr_deriv (by simp)
  have := isOpen_slitPlane.is_const_of_deriv_eq_zero isPreconnected_slitPlane
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) (Or.inl hw) hz
  exact hw1 (this.trans h0)

/-! ### The Whittaker function -/

/-- The Whittaker function `W_{κ,μ}(z)` for `z` off the cut and `Re (1/2 + μ - κ) > -1`:
`e^{-z/2} z^κ` times the continuation `kerV` of
`Γ(a)⁻¹ ∫₀^∞ e^{-t} t^{a-1} (1 + t/z)^{-b} dt`, `a = 1/2 + μ - κ`, `b = 1/2 - μ - κ`
(DLMF 13.14.3 and 13.4.4). -/
noncomputable def whitW (κ μ z : ℂ) : ℂ :=
  cexp (-z / 2) * z ^ κ * kerV (1 / 2 + μ - κ) (1 / 2 - μ - κ) z

/-- For `Re (1/2 + μ - κ) > 0` the function is given by the integral. -/
theorem whitW_eq_integral {κ μ z : ℂ} (h : 0 < (1 / 2 + μ - κ).re) (hz : z ∈ slitPlane) :
    whitW κ μ z = cexp (-z / 2) * z ^ κ * ((Gamma (1 / 2 + μ - κ))⁻¹ *
      ∫ t in Ioi (0 : ℝ), cexp (-t) * (t : ℂ) ^ (1 / 2 + μ - κ - 1) *
        (1 + t / z) ^ (-(1 / 2 - μ - κ))) := by
  rw [whitW, kerV_eq h _ hz, kerI]
  rfl

lemma whit_factor_ne_zero {z : ℂ} (hz : z ∈ slitPlane) (κ : ℂ) :
    cexp (-z / 2) * z ^ κ ≠ 0 :=
  mul_ne_zero (exp_ne_zero _) fun h => slitPlane_ne_zero hz ((cpow_eq_zero_iff _ _).1 h).1

/-- The derivative of the factor `e^{-z/2} z^κ`. -/
lemma hasDerivAt_whit_factor {z : ℂ} (hz : z ∈ slitPlane) (κ : ℂ) :
    HasDerivAt (fun z => cexp (-z / 2) * z ^ κ)
      ((-1 / 2 + κ / z) * (cexp (-z / 2) * z ^ κ)) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have d1 : HasDerivAt (fun z : ℂ => cexp (-z / 2)) (cexp (-z / 2) * (-1 / 2)) z :=
    (((hasDerivAt_id z).neg).div_const 2).cexp
  have d2 : HasDerivAt (fun z : ℂ => z ^ κ) (κ * z ^ (κ - 1) * 1) z :=
    (hasDerivAt_id z).cpow_const hz
  refine (d1.mul d2).congr_deriv ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp

/-- The derivative of `W_{κ,μ}`. -/
noncomputable def whitW' (κ μ z : ℂ) : ℂ :=
  (-1 / 2 + κ / z) * whitW κ μ z + cexp (-z / 2) * z ^ κ *
    ((1 / 2 + μ - κ) * (1 / 2 - μ - κ) / z ^ 2 *
      kerV (1 / 2 + μ - κ + 1) (1 / 2 - μ - κ + 1) z)

theorem hasDerivAt_whitW {κ μ z : ℂ} (h : -1 < (1 / 2 + μ - κ).re) (hz : z ∈ slitPlane) :
    HasDerivAt (whitW κ μ) (whitW' κ μ z) z := by
  refine ((hasDerivAt_whit_factor hz κ).mul (hasDerivAt_kerV h (1 / 2 - μ - κ) hz)).congr_deriv ?_
  rw [whitW', whitW]
  ring

/-- **Whittaker's equation** `W'' = (1/4 - κ/z + (μ² - 1/4)/z²) W`. -/
theorem whitW_ode {κ μ z : ℂ} (h : -1 < (1 / 2 + μ - κ).re) (hz : z ∈ slitPlane) :
    HasDerivAt (whitW' κ μ) ((1 / 4 - κ / z + (μ ^ 2 - 1 / 4) / z ^ 2) * whitW κ μ z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have d1 : HasDerivAt (fun z : ℂ => -1 / 2 + κ / z) (-κ / z ^ 2) z := by
    refine (((hasDerivAt_inv hz0).const_mul κ).const_add (-1 / 2)).congr_deriv ?_
    ring
  have d2 : HasDerivAt (fun z : ℂ => (1 / 2 + μ - κ) * (1 / 2 - μ - κ) / z ^ 2)
      (-2 * ((1 / 2 + μ - κ) * (1 / 2 - μ - κ)) / z ^ 3) z := by
    have := ((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz0)).const_mul
      ((1 / 2 + μ - κ) * (1 / 2 - μ - κ))
    refine this.congr_deriv ?_
    push_cast
    field_simp
  have d3 := (d1.mul (hasDerivAt_whitW h hz)).add ((hasDerivAt_whit_factor hz κ).mul
    (d2.mul (hasDerivAt_kerV_succ h (1 / 2 - μ - κ) hz)))
  refine d3.congr_deriv ?_
  rw [whitW', whitW]
  simp only [Pi.mul_apply]
  generalize kerV (1 / 2 + μ - κ + 1) (1 / 2 - μ - κ + 1) z = X
  generalize kerV (1 / 2 + μ - κ) (1 / 2 - μ - κ) z = Y
  generalize cexp (-z / 2) * z ^ κ = E
  field_simp
  ring

/-- `e^{z/2} z^{-κ} W_{κ,μ}(z) → 1` for `|z| → ∞` in the half plane `Re z > 0`. -/
theorem tendsto_whitW {κ μ : ℂ} (h : -1 < (1 / 2 + μ - κ).re) :
    Tendsto (fun z => cexp (z / 2) * z ^ (-κ) * whitW κ μ z)
      (Bornology.cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}) (𝓝 1) := by
  refine (tendsto_kerV h (1 / 2 - μ - κ)).congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self {z : ℂ | 0 < z.re})] with z hz
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hz)
  have h1 : cexp (z / 2) * cexp (-z / 2) = 1 := by
    rw [← Complex.exp_add]; ring_nf; simp
  have h2 : z ^ (-κ) * z ^ κ = 1 := by
    rw [← cpow_add _ _ hz0]; simp
  rw [whitW]
  linear_combination (-(z ^ (-κ) * z ^ κ) * kerV (1 / 2 + μ - κ) (1 / 2 - μ - κ) z) * h1 -
    kerV (1 / 2 + μ - κ) (1 / 2 - μ - κ) z * h2

/-- `W_{κ,μ}` is analytic on the cut plane. -/
theorem differentiableOn_whitW {κ μ : ℂ} (h : -1 < (1 / 2 + μ - κ).re) :
    DifferentiableOn ℂ (whitW κ μ) slitPlane := fun _ hz =>
  (hasDerivAt_whitW h hz).differentiableAt.differentiableWithinAt

/-! ### Contiguous relations -/

/-- `W_{κ-1,μ}` in terms of `V`. -/
lemma whitW_sub_one {κ μ z : ℂ} (hz : z ∈ slitPlane) : whitW (κ - 1) μ z =
    cexp (-z / 2) * z ^ κ / z * kerV (1 / 2 + μ - κ + 1) (1 / 2 - μ - κ + 1) z := by
  rw [whitW, cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one,
    show 1 / 2 + μ - (κ - 1) = 1 / 2 + μ - κ + 1 by ring,
    show 1 / 2 - μ - (κ - 1) = 1 / 2 - μ - κ + 1 by ring]
  ring

/-- `z^{1/2} W_{κ-1/2,μ-1/2}` in terms of `V`. -/
lemma whitW_half {κ μ z : ℂ} (hz : z ∈ slitPlane) :
    z ^ (1 / 2 : ℂ) * whitW (κ - 1 / 2) (μ - 1 / 2) z =
      cexp (-z / 2) * z ^ κ * kerV (1 / 2 + μ - κ) (1 / 2 - μ - κ + 1) z := by
  have h : z ^ κ = z ^ (1 / 2 : ℂ) * z ^ (κ - 1 / 2) := by
    rw [← cpow_add _ _ (slitPlane_ne_zero hz)]; ring_nf
  rw [whitW, h, show 1 / 2 + (μ - 1 / 2) - (κ - 1 / 2) = 1 / 2 + μ - κ by ring,
    show 1 / 2 - (μ - 1 / 2) - (κ - 1 / 2) = 1 / 2 - μ - κ + 1 by ring]
  ring

/-- **Theorem 4.2, Step 3**: `W_{κ,μ} - z^{1/2} W_{κ-1/2,μ-1/2} = a W_{κ-1,μ}` with
`a = 1/2 + μ - κ`. -/
theorem whitW_step {κ μ z : ℂ} (h : -1 < (1 / 2 + μ - κ).re) (hz : z ∈ slitPlane) :
    whitW κ μ z - z ^ (1 / 2 : ℂ) * whitW (κ - 1 / 2) (μ - 1 / 2) z =
      (1 / 2 + μ - κ) * whitW (κ - 1) μ z := by
  rw [whitW_half hz, whitW_sub_one hz, whitW, kerV_lower h _ hz]
  ring

/-- **Remark 4.1**, the recurrence (DLMF 13.15.11):
`W_{κ+1,μ} + (2κ - z) W_{κ,μ} + ((κ - 1/2)² - μ²) W_{κ-1,μ} = 0`. -/
theorem whitW_recurrence {κ μ z : ℂ} (h : 0 < (1 / 2 + μ - κ).re) (hz : z ∈ slitPlane) :
    whitW (κ + 1) μ z + (2 * κ - z) * whitW κ μ z +
      ((κ - 1 / 2) ^ 2 - μ ^ 2) * whitW (κ - 1) μ z = 0 := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have h' : -1 < (1 / 2 + μ - κ - 1).re := by rw [sub_re _ 1, one_re]; linarith
  have h1 := kerV_three_term h' (1 / 2 - μ - κ - 1) hz
  rw [show 1 / 2 + μ - κ - 1 + 1 = 1 / 2 + μ - κ by ring,
    show 1 / 2 - μ - κ - 1 + 1 = 1 / 2 - μ - κ by ring,
    show 1 / 2 + μ - κ - 1 + 2 = 1 / 2 + μ - κ + 1 by ring,
    show 1 / 2 - μ - κ - 1 + 2 = 1 / 2 - μ - κ + 1 by ring] at h1
  rw [whitW_sub_one hz, whitW, whitW, cpow_add _ _ hz0, cpow_one,
    show 1 / 2 + μ - (κ + 1) = 1 / 2 + μ - κ - 1 by ring,
    show 1 / 2 - μ - (κ + 1) = 1 / 2 - μ - κ - 1 by ring, ← mul_assoc (cexp (-z / 2))]
  generalize kerV (1 / 2 + μ - κ - 1) (1 / 2 - μ - κ - 1) z = X at *
  generalize kerV (1 / 2 + μ - κ) (1 / 2 - μ - κ) z = Y at *
  generalize kerV (1 / 2 + μ - κ + 1) (1 / 2 - μ - κ + 1) z = Z at *
  generalize cexp (-z / 2) * z ^ κ = E
  field_simp
  linear_combination 4 * E * h1

/-- `W_{κ,μ}` and `W_{κ-1,μ}` have no common zero. -/
theorem whitW_ne {κ μ z : ℂ} (h : -1 < (1 / 2 + μ - κ).re) (hz : z ∈ slitPlane) :
    whitW κ μ z ≠ 0 ∨ whitW (κ - 1) μ z ≠ 0 := by
  have hE := whit_factor_ne_zero hz κ
  rcases kerV_ne h (1 / 2 - μ - κ) hz with h1 | h1
  · exact Or.inl (mul_ne_zero hE h1)
  · refine Or.inr ?_
    rw [whitW_sub_one hz]
    exact mul_ne_zero (div_ne_zero hE (slitPlane_ne_zero hz)) h1

end NAKFractions
