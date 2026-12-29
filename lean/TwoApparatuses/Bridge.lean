/-
"Two Apparatuses", Section 6.7: the radialization `𝒲 = E ∘ 𝓕₂ ∘ R` (Lemma 6.10), the self-duality
of `sech(πx)` (Lemma 6.11), the Mordell kernel (Lemma 6.12) and the kernel-level bridge
(Theorem 6.13).

The paper proves Lemma 6.10 with polar coordinates and the integral formula of `J₀`. Here the case
of the exponentials is Lemma 6.9 with the Fourier transform of the Gaussian on `ℝ²`, and the general
case follows by the approximation theorem of `TestFunctions.lean`. For Lemma 6.11 the paper
integrates over a rectangle. Here the integral is Euler's beta integral
`∫ (2cosh(t/2))^{-1} e^{st} dt = Γ(1/2+s) Γ(1/2-s)` with the reflection formula.
-/
import ContextShadow.Mellin
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TwoApparatuses.WeylHankel

namespace TwoApparatuses

open Complex MeasureTheory Set Filter Topology SchwartzMap FourierTransform RealInnerProductSpace
open scoped Real

/-- The plane `ℝ²` with the Euclidean norm. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Lemma 6.10 -/

/-- The radial lift `Rf(x) = f(|x|²)` on `ℝ²`. -/
noncomputable def radialLift (f : ℝ → ℂ) (x : Plane) : ℂ := f (‖x‖ ^ 2)

lemma ae_ne_zero_plane : ∀ᵐ x : Plane, x ≠ 0 := by
  rw [ae_iff]
  simp

/-- The Fourier transform of the Gaussian on `ℝ²`. -/
lemma fourier_gaussian_plane {b : ℂ} (hb : 0 < b.re) (ξ : Plane) :
    𝓕 (radialLift fun t => exp (-b * t)) ξ = π / b * exp (-π ^ 2 * ‖ξ‖ ^ 2 / b) := by
  have h1 : radialLift (fun t => exp (-b * t)) = fun v : Plane => exp (-b * ‖v‖ ^ 2) := by
    funext v; simp [radialLift]
  rw [h1, fourier_gaussian_innerProductSpace hb]
  have h2 : ((Module.finrank ℝ Plane : ℕ) : ℂ) / 2 = 1 := by simp
  rw [h2, cpow_one]

lemma integrable_gaussian_plane {b : ℂ} (hb : 0 < b.re) :
    Integrable fun v : Plane => exp (-b * ((‖v‖ ^ 2 : ℝ) : ℂ)) := by
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : Plane)

lemma radialization_sum (s : Finset ℕ) (c : ℕ → ℂ) (hs : ∀ j ∈ s, 0 < j) (ξ : Plane) :
    weylHankel (fun t => ∑ j ∈ s, c j * exp (-(j : ℂ) * t)) (‖ξ‖ ^ 2 / 4) =
      2 * 𝓕 (radialLift fun t => ∑ j ∈ s, c j * exp (-(j : ℂ) * t)) ξ := by
  have hre : ∀ j ∈ s, 0 < ((j : ℕ) : ℂ).re := fun j hj' => by simpa using hs j hj'
  rw [weylHankel_sum s c (fun j => j) hre (by positivity), Real.fourier_eq']
  have h1 : ∀ v : Plane, exp (((-2 * π * ⟪v, ξ⟫ : ℝ) : ℂ) * I) •
      radialLift (fun t => ∑ j ∈ s, c j * exp (-(j : ℂ) * t)) v =
      ∑ j ∈ s, c j * (exp (((-2 * π * ⟪v, ξ⟫ : ℝ) : ℂ) * I) •
        radialLift (fun t => exp (-(j : ℂ) * t)) v) := fun v => by
    simp only [radialLift, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [integral_finsetSum _ fun j hj => ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_const_mul, ← Real.fourier_eq', fourier_gaussian_plane (hre j hj)]
    have e : -4 * (π : ℂ) ^ 2 * ((‖ξ‖ ^ 2 / 4 : ℝ) : ℂ) / j = -π ^ 2 * ‖ξ‖ ^ 2 / j := by
      push_cast; ring
    rw [e]
    ring
  · refine Integrable.const_mul ?_ _
    have h2 := integrable_gaussian_plane (hre j hj)
    refine h2.norm.mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun v => ?_)
    · simp only [radialLift]; fun_prop
    · rw [norm_smul, norm_exp_ofReal_mul_I, one_mul, radialLift]

lemma radialization_schwartz (φ : 𝓢(ℝ, ℂ)) : ∀ ξ : Plane,
    weylHankel φ (‖ξ‖ ^ 2 / 4) = 2 * 𝓕 (radialLift φ) ξ := by
  refine schwartz_induction
    (P := fun f => ∀ ξ : Plane, weylHankel f (‖ξ‖ ^ 2 / 4) = 2 * 𝓕 (radialLift f) ξ)
    (fun s c hs ξ => radialization_sum s c hs ξ) (fun F f C h hF ξ => ?_) φ
  refine tendsto_nhds_unique ((h.tendsto_weylHankel _).congr fun n => hF n ξ) ?_
  refine Tendsto.const_mul _ ?_
  simp only [Real.fourier_eq']
  refine tendsto_integral_of_dominated_convergence
    (fun v : Plane => C * (1 + ‖v‖ ^ 2) ^ (-(12 : ℝ) / 2)) (fun n => ?_) ?_ (fun n => ?_) ?_
  · have hc : Continuous (F n) := (h.bound n).cont
    refine Continuous.aestronglyMeasurable ?_
    simp only [radialLift]
    fun_prop
  · exact (integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)).const_mul C
  · refine .of_forall fun v => ?_
    rw [norm_smul, norm_exp_ofReal_mul_I, one_mul, radialLift]
    refine ((h.bound n).norm_le (by positivity)).trans (le_of_eq ?_)
    have h2 : (-(12 : ℝ) / 2) = -((6 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv]
  · exact .of_forall fun v => (h.tendsto _ (by positivity)).const_smul _

/-- **Lemma 6.10** (Radialization, `𝒲 = E ∘ 𝓕₂ ∘ R`). For a Mellin-Schwartz function `f` and
`y ≥ 0`, `𝒲f(y) = 2 (𝓕₂ Rf)(ξ)` for every `ξ` in the plane with `|ξ| = 2√y`, where
`Rf(x) = f(|x|²)` and `𝓕₂` is the Fourier transform on `ℝ²`. -/
theorem radialization {f : ℝ → ℂ} (hf : IsMellinSchwartz f) {y : ℝ} (hy : 0 ≤ y) {ξ : Plane}
    (hξ : ‖ξ‖ = 2 * √y) : weylHankel f y = 2 * 𝓕 (radialLift f) ξ := by
  obtain ⟨φ, hφ⟩ := hf
  have h1 : ‖ξ‖ ^ 2 / 4 = y := by rw [hξ, mul_pow, Real.sq_sqrt hy]; ring
  have h2 := radialization_schwartz φ ξ
  rw [h1] at h2
  rw [weylHankel_congr hφ y, h2, Real.fourier_eq', Real.fourier_eq']
  congr 1
  refine integral_congr_ae (ae_ne_zero_plane.mono fun v hv => ?_)
  have h3 : 0 < ‖v‖ ^ 2 := by positivity
  simp only [radialLift, hφ _ h3]

/-! ### Lemma 6.11 -/

/-- The hyperbolic wall `σ(x) = sech(πx)`. -/
noncomputable def wall (x : ℝ) : ℂ := (1 / Real.cosh (π * x) : ℝ)

/-- `∫ sech(πx) e^{2πsx} dx = Γ(1/2+s) Γ(1/2-s)/π` for `|Re s| < 1/2`. -/
lemma integral_wall_mul_exp {s : ℂ} (h1 : -(1 / 2) < s.re) (h2 : s.re < 1 / 2) :
    ∫ x : ℝ, exp (2 * π * s * x) * wall x = 1 / sin (π * (1 / 2 + s)) := by
  have hπ := Real.pi_pos
  have h3 := ContextShadow.integral_ptFun_cexp 1 s
  have h4 := Measure.integral_comp_mul_left
    (fun t : ℝ => (EichlerKernel.ptFun 1 t : ℂ) * exp (s * t)) (2 * π)
  rw [h3, ofReal_one] at h4
  have h5 : ∀ x : ℝ, (EichlerKernel.ptFun 1 (2 * π * x) : ℂ) * exp (s * ((2 * π * x : ℝ) : ℂ)) =
      1 / 2 * (exp (2 * π * s * x) * wall x) := by
    intro x
    have e1 : 2 * π * x / 2 = π * x := by ring
    have e2 : s * ((2 * π * x : ℝ) : ℂ) = 2 * π * s * x := by push_cast; ring
    rw [EichlerKernel.ptFun, e1, e2, Real.rpow_neg_one, wall]
    push_cast
    ring
  simp only [h5] at h4
  have ha : 0 < (1 / 2 + s : ℂ).re := by
    simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num at h1 ⊢; linarith
  have hb : 0 < (1 / 2 - s : ℂ).re := by
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num at h2 ⊢; linarith
  have h6 := Gamma_mul_Gamma_eq_betaIntegral ha hb
  have h7 := Gamma_mul_Gamma_one_sub (1 / 2 + s)
  have e3 : (1 : ℂ) - (1 / 2 + s) = 1 / 2 - s := by ring
  have e4 : (1 / 2 + s : ℂ) + (1 / 2 - s) = 1 := by ring
  rw [e3] at h7
  rw [e4, Gamma_one, one_mul, h7] at h6
  rw [integral_const_mul, ← h6, abs_of_pos (by positivity : 0 < (2 * π)⁻¹), real_smul] at h4
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  push_cast at h4
  field_simp at h4 ⊢
  linear_combination h4

/-- **Lemma 6.11** (Self-duality of the hyperbolic wall): `sech(πx)` is its own Fourier
transform. -/
theorem fourier_wall : 𝓕 wall = wall := by
  funext ξ
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : ∀ x : ℝ, exp (((-2 * π * x * ξ : ℝ) : ℂ) * I) • wall x =
      exp (2 * π * (-(ξ * I)) * x) * wall x := fun x => by
    rw [smul_eq_mul]; congr 2; push_cast; ring
  simp only [h1]
  rw [integral_wall_mul_exp (by simp) (by simp), wall]
  have h2 : (π : ℂ) * (1 / 2 + -(ξ * I)) = π / 2 - (π * ξ : ℝ) * I := by push_cast; ring
  rw [h2, sin_pi_div_two_sub, cos_mul_I]
  push_cast
  rfl

/-! ### Lemma 6.12 -/

/-- The integrand `e^{πiτx² - 2πwx}/cosh(πx)` of the Mordell kernel. -/
noncomputable def mordellIntegrand (w τ : ℂ) (x : ℝ) : ℂ :=
  exp (π * I * τ * x ^ 2 - 2 * π * w * x) / cosh (π * x)

/-- The Mordell kernel `h(w; τ) = ∫ e^{πiτx² - 2πwx}/cosh(πx) dx`. -/
noncomputable def mordell (w τ : ℂ) : ℂ := ∫ x : ℝ, mordellIntegrand w τ x

lemma norm_wall_le (x : ℝ) : ‖wall x‖ ≤ 1 := by
  rw [wall, norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (Real.one_le_cosh _) (Real.cosh_pos _).le

lemma mordellIntegrand_eq (w τ : ℂ) (x : ℝ) : mordellIntegrand w τ x =
    exp (π * I * τ * x ^ 2 - 2 * π * w * x) * wall x := by
  rw [mordellIntegrand, wall]; push_cast; ring

lemma continuous_wall : Continuous wall := by
  unfold wall
  exact continuous_ofReal.comp
    (continuous_const.div (by fun_prop) fun x => (Real.cosh_pos _).ne')

/-- **Lemma 6.12**. For `Im τ > 0` and every complex `w` the integral of the Mordell kernel
converges absolutely, with the integrand bounded by `C e^{-πvx²/2}`, `v = Im τ`, and it is the
pairing of the Gaussian `e^{πiτx² - 2πwx}` with the wall `sech(πx)`. The pairing `⟨f, g⟩` is
`∫ f g`. -/
theorem mordell_structure (w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (∃ C : ℝ, ∀ x : ℝ, ‖mordellIntegrand w τ x‖ ≤ C * Real.exp (-(π * τ.im / 2) * x ^ 2)) ∧
      Integrable (mordellIntegrand w τ) ∧
      mordell w τ = ∫ x : ℝ, exp (π * I * τ * x ^ 2 - 2 * π * w * x) * wall x := by
  have hπ := Real.pi_pos
  set v := τ.im with hv
  have hb : ∀ x : ℝ, ‖mordellIntegrand w τ x‖ ≤
      Real.exp (2 * π * w.re ^ 2 / v) * Real.exp (-(π * v / 2) * x ^ 2) := by
    intro x
    rw [mordellIntegrand_eq, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_wall_le x)).trans ?_
    rw [norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (π * I * τ * x ^ 2 - 2 * π * w * x : ℂ).re =
        -(π * v) * x ^ 2 - 2 * π * w.re * x := by
      have h2 : (π * I * τ * x ^ 2 - 2 * π * w * x : ℂ) =
          ((π * x ^ 2 : ℝ) : ℂ) * (I * τ) - ((2 * π * x : ℝ) : ℂ) * w := by push_cast; ring
      rw [h2, sub_re, re_ofReal_mul, re_ofReal_mul, I_mul_re]
      ring
    rw [h1]
    have h3 : 0 ≤ π / (2 * v) * (v * x + 2 * w.re) ^ 2 := by positivity
    have h4 : π / (2 * v) * (v * x + 2 * w.re) ^ 2 =
        π * v / 2 * x ^ 2 + 2 * π * w.re * x + 2 * π * w.re ^ 2 / v := by
      field_simp; ring
    linarith
  have hc : Continuous (mordellIntegrand w τ) := by
    rw [funext (mordellIntegrand_eq w τ)]
    have := continuous_wall
    fun_prop
  refine ⟨⟨_, hb⟩, ?_, by simp only [mordell, mordellIntegrand_eq]⟩
  exact ((integrable_exp_neg_mul_sq (by positivity : 0 < π * v / 2)).const_mul _).mono'
    hc.aestronglyMeasurable (.of_forall hb)

/-! ### Theorem 6.13 -/

/-- **Theorem 6.13(i)** (Kernel-level bridge, Mordell side). For `Re λ > 0` and real `ρ`,
`h(iρ; iλ/π) = 𝓕₁[e^{-λx²} sech(πx)](ρ)`. The point `τ = iλ/π` lies in the upper half-plane. -/
theorem kernel_bridge_mordell {l : ℂ} (hl : 0 < l.re) (ρ : ℝ) :
    0 < (I * l / π).im ∧
      mordell (I * ρ) (I * l / π) = 𝓕 (fun x : ℝ => exp (-l * x ^ 2) * wall x) ρ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [div_ofReal_im, I_mul_im]
    exact div_pos hl Real.pi_pos
  · rw [Real.fourier_real_eq_integral_exp_smul, mordell]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [mordellIntegrand_eq, smul_eq_mul, ← mul_assoc (exp _), ← exp_add]
    congr 2
    push_cast
    field_simp
    linear_combination (l * x ^ 2 : ℂ) * I_sq

/-- **Theorem 6.13(ii)** (Kernel-level bridge, Weyl-Hankel side). For `Re λ > 0`, `ρ ≥ 0` and every
`ξ` in the plane with `|ξ| = ρ`,
`𝒲G_λ(ρ²/4) = (2π/λ) e^{-π²ρ²/λ} = 2 𝓕₂[e^{-λ|x|²}](ξ)`, where `G_λ(t) = e^{-λt}`. -/
theorem kernel_bridge_weyl {l : ℂ} (hl : 0 < l.re) {ρ : ℝ} {ξ : Plane} (hξ : ‖ξ‖ = ρ) :
    weylHankel (fun t => exp (-l * t)) (ρ ^ 2 / 4) = 2 * π / l * exp (-π ^ 2 * ρ ^ 2 / l) ∧
      2 * π / l * exp (-π ^ 2 * ρ ^ 2 / l) =
        2 * 𝓕 (fun x : Plane => exp (-l * ‖x‖ ^ 2)) ξ := by
  refine ⟨?_, ?_⟩
  · rw [weylHankel_exp hl (by positivity)]
    congr 2
    push_cast
    ring
  · have h1 : (fun x : Plane => exp (-l * ‖x‖ ^ 2)) = radialLift fun t => exp (-l * t) := by
      funext v; simp [radialLift]
    rw [h1, fourier_gaussian_plane hl, hξ]
    ring

end TwoApparatuses
