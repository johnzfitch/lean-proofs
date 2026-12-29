/-
"Three Models, One Forcing", Theorem 6.6, Remark 4.4 and the radial part of Theorem 4.2: Whittaker's
function `W_{κ,μ}`.

`W_{κ,μ}(t) = e^{-t/2} t^{μ+1/2} U(μ-κ+1/2, 2μ+1, t)` with Tricomi's `U`, which `Tricomi.lean`
defines for all parameters. For `Re (μ-κ+1/2) > 0` this is the classical integral. The file proves
Whittaker's differential equation, the asymptotics at infinity, the closed form for `μ = κ - 1/2`,
and the Mellin transform of `e^{-t/2} W_{κ,μ}(t)` for all `κ` and `μ`. At `k = 3/2`, `n > 0` one has
`κ = 3/4`, `μ = iξ`, where the classical integral does not converge.
-/
import ThreeModels.Tricomi
import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.Basic.Real.Sign

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology

/-- Whittaker's function `W_{κ,μ}(t) = e^{-t/2} t^{μ+1/2} U(μ-κ+1/2, 2μ+1, t)`, where Tricomi's
`U(p, p+c+1, t)` is `tricomi p c t`. -/
noncomputable def whittaker (κ μ : ℂ) (t : ℝ) : ℂ :=
  exp (-t / 2) * (t : ℂ) ^ (μ + 1 / 2) * tricomi (μ - κ + 1 / 2) (μ + κ - 1 / 2) t

/-- The classical integral: for `Re (μ-κ+1/2) > 0`,
`W_{κ,μ}(t) = e^{-t/2} t^{μ+1/2} / Γ(μ-κ+1/2) ∫_0^∞ e^{-ts} s^{μ-κ-1/2} (1+s)^{μ+κ-1/2} ds`. -/
theorem whittaker_eq_integral {κ μ : ℂ} (h : 0 < (μ - κ + 1 / 2).re) {t : ℝ} (ht : 0 < t) :
    whittaker κ μ t = exp (-t / 2) * (t : ℂ) ^ (μ + 1 / 2) / Gamma (μ - κ + 1 / 2) *
      ∫ s in Ioi (0 : ℝ), exp (-(t * s)) * (s : ℂ) ^ (μ - κ - 1 / 2) *
        ((1 + s : ℝ) : ℂ) ^ (μ + κ - 1 / 2) := by
  have e : ∫ s in Ioi (0 : ℝ), exp (-(t * s)) * (s : ℂ) ^ (μ - κ - 1 / 2) *
      ((1 + s : ℝ) : ℂ) ^ (μ + κ - 1 / 2) =
      ∫ s in Ioi (0 : ℝ), uInt (μ - κ + 1 / 2) (μ + κ - 1 / 2) t s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [uInt]
    rw [show μ - κ + 1 / 2 - 1 = μ - κ - 1 / 2 by ring]
    ring
  rw [whittaker, tricomi_of_pos _ ht h, e]
  ring

/-! ### The differential equation -/

/-- The derivative of `W_{κ,μ}`. -/
noncomputable def whittaker' (κ μ : ℂ) (t : ℝ) : ℂ :=
  exp (-t / 2) * (t : ℂ) ^ (μ + 1 / 2) *
    ((-1 / 2 + (μ + 1 / 2) / t) * tricomi (μ - κ + 1 / 2) (μ + κ - 1 / 2) t -
      (μ - κ + 1 / 2) * tricomi (μ - κ + 1 / 2 + 1) (μ + κ - 1 / 2) t)

lemma hasDerivAt_weight (m : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => exp (-t / 2) * (t : ℂ) ^ m)
      (exp (-t / 2) * (t : ℂ) ^ m * (-1 / 2 + m / t)) t := by
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h1 : HasDerivAt (fun y : ℝ => (-y / 2 : ℂ)) (-1 / 2) t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp.fun_neg).div_const (2 : ℂ)
  refine (h1.cexp.mul (hasDerivAt_ofReal_cpow (r := m) ht)).congr_deriv ?_
  rw [cpow_sub _ _ h0, cpow_one]
  ring

theorem hasDerivAt_whittaker (κ μ : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (whittaker κ μ) (whittaker' κ μ t) t := by
  refine ((hasDerivAt_weight (μ + 1 / 2) ht).mul (hasDerivAt_tricomi _ _ ht)).congr_deriv ?_
  rw [whittaker']
  ring

/-- Kummer's equation `t V'' + (p+c+1-t) V' - p V = 0`, written with the shifts of `V`. -/
lemma tricomi_kummer (p c : ℂ) {t : ℝ} (ht : 0 < t) :
    t * ((p + 1) * (p * tricomi (p + 1 + 1) c t)) =
      p * tricomi p c t + (p + c + 1 - t) * (p * tricomi (p + 1) c t) := by
  linear_combination -p * tricomi_step p c ht - p * (p + 1) * tricomi_step (p + 1) c ht -
    p * c * tricomi_step' (p + 1) c ht

/-- **Whittaker's equation** (equation (ii) in the proof of Theorem 4.2):
`W'' + (-1/4 + κ/t + (1/4-μ²)/t²) W = 0`. -/
theorem hasDerivAt_whittaker' (κ μ : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (whittaker' κ μ)
      (-((-1 / 4 + κ / t + (1 / 4 - μ ^ 2) / t ^ 2) * whittaker κ μ t)) t := by
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  obtain ⟨p, hp⟩ : ∃ p, p = μ - κ + 1 / 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = μ + κ - 1 / 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = μ + 1 / 2 := ⟨_, rfl⟩
  have e : whittaker' κ μ = fun t : ℝ => exp (-t / 2) * (t : ℂ) ^ m *
      ((-1 / 2 + m / t) * tricomi p c t - p * tricomi (p + 1) c t) := by
    funext t; rw [whittaker', hp, hc, hm]
  have d1 : HasDerivAt (fun y : ℝ => (-1 / 2 + m / y : ℂ)) (-(m / t ^ 2)) t := by
    have h := ((hasDerivAt_id' t).ofReal_comp.inv h0).const_mul m |>.const_add (-1 / 2 : ℂ)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · push_cast; field_simp
  have d2 := (d1.mul (hasDerivAt_tricomi p c ht)).sub
    ((hasDerivAt_tricomi (p + 1) c ht).const_mul p)
  have kum := tricomi_kummer p c ht
  have hb : p + c + 1 = 2 * m := by rw [hm, hp, hc]; ring
  have hk : κ = m - p := by rw [hm, hp]; ring
  have hmu : 1 / 4 - μ ^ 2 = m - m ^ 2 := by rw [hm]; ring
  rw [hb] at kum
  rw [e, whittaker, ← hp, ← hc, ← hm, hk, hmu]
  clear hp hc hm hk hmu e hb
  refine ((hasDerivAt_weight m ht).mul d2).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  generalize tricomi p c t = V at *
  generalize tricomi (p + 1) c t = V1 at *
  generalize tricomi (p + 1 + 1) c t = V2 at *
  generalize exp (-t / 2) * (t : ℂ) ^ m = E at *
  field_simp
  linear_combination (16 * E * t : ℂ) * kum

/-! ### Special values and asymptotics -/

/-- **Remark 4.4, the closed form**: `W_{κ,κ-1/2}(t) = e^{-t/2} t^κ`. -/
theorem whittaker_lowest (κ : ℂ) {t : ℝ} (ht : 0 < t) :
    whittaker κ (κ - 1 / 2) t = exp (-t / 2) * (t : ℂ) ^ κ := by
  rw [whittaker, show κ - 1 / 2 - κ + 1 / 2 = 0 by ring, tricomi_zero _ ht, mul_one,
    sub_add_cancel]

/-- **Remark 4.4**: `W_{k/2,(k-1)/2}(t) = e^{-t/2} t^{k/2}`. -/
theorem whittaker_holomorphic (k : ℝ) {t : ℝ} (ht : 0 < t) :
    whittaker (k / 2) ((k - 1) / 2) t = exp (-t / 2) * (t : ℂ) ^ (k / 2 : ℂ) := by
  rw [← whittaker_lowest _ ht]
  congr 1; ring

/-- `W_{κ,μ}(t) = e^{-t/2} t^κ (1 + o(1))` as `t → ∞`, for all `κ` and `μ`. -/
theorem tendsto_whittaker (κ μ : ℂ) :
    Tendsto (fun t : ℝ => exp (t / 2) * (t : ℂ) ^ (-κ) * whittaker κ μ t) atTop (𝓝 1) := by
  refine (tendsto_tricomi (μ - κ + 1 / 2) (μ + κ - 1 / 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h1 : exp (t / 2 : ℂ) * exp (-t / 2) = 1 := by
    rw [← exp_add, neg_div, add_neg_cancel, exp_zero]
  rw [whittaker, show μ - κ + 1 / 2 = -κ + (μ + 1 / 2) by ring, cpow_add _ _ h0]
  linear_combination -((t : ℂ) ^ (-κ) * (t : ℂ) ^ (μ + 1 / 2) *
    tricomi (-κ + (μ + 1 / 2)) (μ + κ - 1 / 2) t) * h1

/-! ### The Mellin transform -/

/-- The integrand of the Mellin transform in terms of `V`. -/
lemma mellin_integrand (κ μ u : ℂ) {t : ℝ} (ht : 0 < t) :
    exp (-t / 2) * whittaker κ μ t * (t : ℂ) ^ (u - 1) =
      (t : ℂ) ^ (u + μ + 1 / 2 - 1) * exp (-t) *
        tricomi (μ - κ + 1 / 2) (μ + κ - 1 / 2) t := by
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [whittaker, show u + μ + 1 / 2 - 1 = (μ + 1 / 2) + (u - 1) by ring,
    cpow_add (μ + 1 / 2) (u - 1) h0,
    show (-t : ℂ) = -t / 2 + -t / 2 by ring, exp_add]
  ring_nf

lemma mellin_whittaker_aux {κ μ u : ℂ} (h1 : 0 < (u + 1 / 2 + μ).re)
    (h2 : 0 < (u + 1 / 2 - μ).re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (u + μ + 1 / 2 - 1) * exp (-t) *
      tricomi (μ - κ + 1 / 2) (μ + κ - 1 / 2) t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (u + μ + 1 / 2 - 1) * exp (-t) *
      tricomi (μ - κ + 1 / 2) (μ + κ - 1 / 2) t =
      Gamma (u + 1 / 2 + μ) * Gamma (u + 1 / 2 - μ) / Gamma (u + 1 - κ) := by
  have h := mellin_tricomi (μ - κ + 1 / 2) (μ + κ - 1 / 2) (u + μ + 1 / 2)
    (by rwa [show u + μ + 1 / 2 = u + 1 / 2 + μ by ring])
    (by rwa [show u + μ + 1 / 2 - (μ + κ - 1 / 2) - (μ - κ + 1 / 2) = u + 1 / 2 - μ by ring])
  rwa [show u + μ + 1 / 2 - (μ + κ - 1 / 2) - (μ - κ + 1 / 2) = u + 1 / 2 - μ by ring,
    show u + μ + 1 / 2 - (μ + κ - 1 / 2) = u + 1 - κ by ring,
    show Gamma (u + μ + 1 / 2) = Gamma (u + 1 / 2 + μ) by congr 1; ring] at h

/-- The integral in `mellin_whittaker` converges. -/
theorem integrableOn_mellin_whittaker {κ μ u : ℂ} (h1 : 0 < (u + 1 / 2 + μ).re)
    (h2 : 0 < (u + 1 / 2 - μ).re) :
    IntegrableOn (fun t : ℝ => exp (-t / 2) * whittaker κ μ t * (t : ℂ) ^ (u - 1)) (Ioi 0) :=
  (mellin_whittaker_aux h1 h2).1.congr_fun (fun _ ht => (mellin_integrand κ μ u ht).symm)
    measurableSet_Ioi

/-- **The classical Mellin transform in the proof of Theorem 6.6**, for all `κ`, `μ` and all `u` for
which it converges:
`∫_0^∞ e^{-t/2} W_{κ,μ}(t) t^{u-1} dt = Γ(u+1/2+μ) Γ(u+1/2-μ) / Γ(u+1-κ)`. -/
theorem mellin_whittaker {κ μ u : ℂ} (h1 : 0 < (u + 1 / 2 + μ).re)
    (h2 : 0 < (u + 1 / 2 - μ).re) :
    ∫ t in Ioi (0 : ℝ), exp (-t / 2) * whittaker κ μ t * (t : ℂ) ^ (u - 1) =
      Gamma (u + 1 / 2 + μ) * Gamma (u + 1 / 2 - μ) / Gamma (u + 1 - κ) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => mellin_integrand κ μ u ht]
  exact (mellin_whittaker_aux h1 h2).2

/-- `κ_n = sgn(n) k/2`. -/
noncomputable def kap (k n : ℝ) : ℂ := ((Real.sign n * k / 2 : ℝ) : ℂ)

lemma kap_pos (k : ℝ) {n : ℝ} (hn : 0 < n) : kap k n = k / 2 := by
  rw [kap, Real.sign_of_pos hn]; push_cast; ring

lemma kap_neg (k : ℝ) {n : ℝ} (hn : n < 0) : kap k n = -(k / 2) := by
  rw [kap, Real.sign_of_neg hn]; push_cast; ring

/-- The bridge `B_{n,k,ξ}(u)`: the right side in Theorem 6.6. -/
noncomputable def bridge (n k ξ : ℝ) (u : ℂ) : ℂ :=
  ((4 * Real.pi * |n| : ℝ) : ℂ) ^ (-u) *
    (Gamma (u + 1 / 2 + ξ * I) * Gamma (u + 1 / 2 - ξ * I) / Gamma (u + 1 - kap k n))

/-- **Theorem 6.6 (Whittaker-Mellin bridge).** For `n ≠ 0`, real `k` and `ξ`, and `Re u > -1/2`,
`∫_0^∞ e^{-2π|n|y} W_{κ_n,iξ}(4π|n|y) y^{u-1} dy =
(4π|n|)^{-u} Γ(u+1/2+iξ) Γ(u+1/2-iξ) / Γ(u+1-κ_n)`, `κ_n = sgn(n) k/2`. -/
theorem whittaker_mellin_bridge {n : ℝ} (hn : n ≠ 0) (k ξ : ℝ) {u : ℂ} (hu : -1 / 2 < u.re) :
    ∫ y in Ioi (0 : ℝ), exp (-(2 * Real.pi * |n| * y)) *
      whittaker (kap k n) (ξ * I) (4 * Real.pi * |n| * y) * (y : ℂ) ^ (u - 1) =
      ((4 * Real.pi * |n| : ℝ) : ℂ) ^ (-u) *
        (Gamma (u + 1 / 2 + ξ * I) * Gamma (u + 1 / 2 - ξ * I) / Gamma (u + 1 - kap k n)) := by
  have hc : 0 < 4 * Real.pi * |n| := by positivity
  have hc0 : ((4 * Real.pi * |n| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have h1 : 0 < (u + 1 / 2 + ξ * I).re := by simp; linarith
  have h2 : 0 < (u + 1 / 2 - ξ * I).re := by simp; linarith
  rw [← mellin_whittaker h1 h2]
  have k1 := integral_comp_mul_left_Ioi (fun t : ℝ => exp (-t / 2) *
    whittaker (kap k n) (ξ * I) t * (t : ℂ) ^ (u - 1)) 0 hc
  rw [mul_zero, real_smul, eq_comm, ofReal_inv, inv_mul_eq_iff_eq_mul₀ hc0] at k1
  rw [k1, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy : 0 < y := hy
  have e1 : ((4 * Real.pi * |n| : ℝ) : ℂ) ^ (-u) * ((4 * Real.pi * |n| : ℝ) : ℂ) *
      (((4 * Real.pi * |n| : ℝ) : ℂ) ^ (u - 1)) = 1 := by
    rw [cpow_sub _ _ hc0, cpow_neg, cpow_one]
    have h3 : ((4 * Real.pi * |n| : ℝ) : ℂ) ^ u ≠ 0 := by
      rw [cpow_def_of_ne_zero hc0]; exact exp_ne_zero _
    field_simp
  have e2 : (-((4 * Real.pi * |n| * y : ℝ) : ℂ) / 2) = -(2 * Real.pi * |n| * y) := by
    push_cast; ring
  rw [e2, ofReal_mul (4 * Real.pi * |n|) y, mul_cpow_ofReal_nonneg hc.le hy.le]
  linear_combination -(exp (-(2 * Real.pi * |n| * y)) *
    whittaker (kap k n) (ξ * I) (4 * Real.pi * |n| * y) * (y : ℂ) ^ (u - 1)) * e1

/-- **Theorem 6.6, the continuation**: the right side is meromorphic in `u` on the whole plane. -/
theorem meromorphic_bridge {n : ℝ} (hn : n ≠ 0) (k ξ : ℝ) : Meromorphic (bridge n k ξ) := by
  have hG : ∀ f : ℂ → ℂ, Differentiable ℂ f → Meromorphic fun s => Gamma (f s) := fun f hf =>
    meromorphicOn_univ.1 ((Meromorphic.Gamma.meromorphicOn (s := univ)).comp_analyticOnNhd
      (analyticOnNhd_univ_iff_differentiable.2 hf) fun _ _ => mem_univ _)
  have hc : ((4 * Real.pi * |n| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hp : Meromorphic fun u : ℂ => ((4 * Real.pi * |n| : ℝ) : ℂ) ^ (-u) := by
    have : Differentiable ℂ fun u : ℂ => ((4 * Real.pi * |n| : ℝ) : ℂ) ^ (-u) :=
      Differentiable.const_cpow (by fun_prop) (Or.inl hc)
    exact fun s => (this.analyticAt s).meromorphicAt
  exact hp.mul (((hG _ (by fun_prop)).mul (hG _ (by fun_prop))).div (hG _ (by fun_prop)))

/-- **Theorem 6.6 at `k = 3/2`, `n > 0`**: the denominator is `Γ(u+1/4)`. -/
theorem bridge_pos {n : ℝ} (hn : 0 < n) (ξ : ℝ) {u : ℂ} (hu : -1 / 2 < u.re) :
    ∫ y in Ioi (0 : ℝ), exp (-(2 * Real.pi * n * y)) *
      whittaker (3 / 4) (ξ * I) (4 * Real.pi * n * y) * (y : ℂ) ^ (u - 1) =
      ((4 * Real.pi * n : ℝ) : ℂ) ^ (-u) *
        (Gamma (u + 1 / 2 + ξ * I) * Gamma (u + 1 / 2 - ξ * I) / Gamma (u + 1 / 4)) := by
  have h := whittaker_mellin_bridge hn.ne' (3 / 2) ξ hu
  rwa [abs_of_pos hn, kap_pos _ hn, show (((3 / 2 : ℝ) : ℂ) / 2) = 3 / 4 by push_cast; norm_num,
    show u + 1 - 3 / 4 = u + 1 / 4 by ring] at h

/-- **Theorem 6.6 at `k = 3/2`, `n < 0`**: the denominator is `Γ(u+7/4)`. -/
theorem bridge_neg {n : ℝ} (hn : n < 0) (ξ : ℝ) {u : ℂ} (hu : -1 / 2 < u.re) :
    ∫ y in Ioi (0 : ℝ), exp (-(2 * Real.pi * |n| * y)) *
      whittaker (-3 / 4) (ξ * I) (4 * Real.pi * |n| * y) * (y : ℂ) ^ (u - 1) =
      ((4 * Real.pi * |n| : ℝ) : ℂ) ^ (-u) *
        (Gamma (u + 1 / 2 + ξ * I) * Gamma (u + 1 / 2 - ξ * I) / Gamma (u + 7 / 4)) := by
  have h := whittaker_mellin_bridge hn.ne (3 / 2) ξ hu
  rwa [kap_neg _ hn, show -(((3 / 2 : ℝ) : ℂ) / 2) = -3 / 4 by push_cast; norm_num,
    show u + 1 - -3 / 4 = u + 7 / 4 by ring] at h

/-- **Theorem 7.3(5).** The Mellin pairing of `W_{3/4,iξ}` with `W_{3/4,1/4}(t) = e^{-t/2} t^{3/4}`:
`|Γ(3/4+iξ)|²/Γ(3/2) = √π/Γ(3/2) ∫_0^∞ W_{3/4,iξ}(t) W_{3/4,1/4}(t) t^{-1/2} dt/t`. -/
theorem symbol_eq_pairing (ξ : ℝ) :
    ((‖Gamma (3 / 4 + ξ * I)‖ ^ 2 / Real.Gamma (3 / 2) : ℝ) : ℂ) =
      (√Real.pi : ℝ) / Real.Gamma (3 / 2) * ∫ t in Ioi (0 : ℝ),
        whittaker (3 / 4) (ξ * I) t * whittaker (3 / 4) (1 / 4) t * (t : ℂ) ^ (-1 / 2 : ℂ) / t := by
  have h := mellin_whittaker (κ := 3 / 4) (μ := ξ * I) (u := 1 / 4) (by simp; norm_num)
    (by simp; norm_num)
  have e : ∀ t ∈ Ioi (0 : ℝ), whittaker (3 / 4) (ξ * I) t * whittaker (3 / 4) (1 / 4) t *
      (t : ℂ) ^ (-1 / 2 : ℂ) / t =
      exp (-t / 2) * whittaker (3 / 4) (ξ * I) t * (t : ℂ) ^ (1 / 4 - 1 : ℂ) := by
    intro t ht
    have ht : 0 < t := ht
    have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have h1 := whittaker_lowest (3 / 4) ht
    rw [show (3 / 4 : ℂ) - 1 / 2 = 1 / 4 by norm_num] at h1
    rw [h1, show (1 / 4 - 1 : ℂ) = 3 / 4 + -1 / 2 + -1 by norm_num, cpow_add _ _ h0,
      cpow_add _ _ h0, cpow_neg_one]
    ring
  have hG : Gamma (1 / 4 + 1 - 3 / 4) = (√Real.pi : ℝ) := by
    rw [show (1 / 4 + 1 - 3 / 4 : ℂ) = 1 / 2 by norm_num, Gamma_one_half_eq, Real.sqrt_eq_rpow,
      ofReal_cpow Real.pi_pos.le]
    push_cast; rfl
  have hp : ((√Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hc : Gamma (3 / 4 - ξ * I) = (starRingEnd ℂ) (Gamma (3 / 4 + ξ * I)) := by
    rw [← Gamma_conj]; congr 1
    simp only [map_add, map_mul, map_div₀, conj_ofReal, conj_I, map_ofNat]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, h, hG,
    show (1 / 4 + 1 / 2 + ξ * I : ℂ) = 3 / 4 + ξ * I by ring,
    show (1 / 4 + 1 / 2 - ξ * I : ℂ) = 3 / 4 - ξ * I by ring, hc, mul_conj, normSq_eq_norm_sq]
  push_cast
  field_simp

end ThreeModels
