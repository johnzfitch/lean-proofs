/-
"The Measure Deformation Bridge", Section 1.1, for the words "the eigenfunction expansion of the
Laplacian": the transform `𝒮` of `Abel.lean` takes the hyperbolic Laplacian to the multiplication by
`1/4 + ξ²`. This is proved for smooth functions with compact support that depend only on the
distance from `i`. The extension of `𝒮` to a unitary map is in `RadialOnto.lean`.

* `hypLaplacian_radial`: `-y²(∂_x² + ∂_y²)` acts on `z ↦ f(cosh d(z, i))` as the operator
  `radLap f = -((c²-1) f')'` in the variable `c = cosh d(z, i)`.
* `hypLaplacian_cpow`: `y^{1/2+iξ}` is an eigenfunction for the eigenvalue `1/4 + ξ²`.
* `selberg_radLap`: `𝒮(radLap f)(ξ) = (1/4 + ξ²) (𝒮f)(ξ)`.

Proof of the last statement. With `F(t) = (𝒜f)(cosh t)` it says that `𝒜(radLap f)(cosh t)` is
`F/4 - F''`. The difference of the two sides is the integral over `x` of the derivative of
`(x cosh t + x³/4) f'(u) + (x/4) f(u)`, `u = cosh t + x²/2`.
-/
import MeasureDeformation.MehlerFock
import RecencyOperator.Isolation

namespace MeasureDeformation

open MeasureTheory Filter Topology Set RecencyOperator
open scoped ContDiff UpperHalfPlane

variable {f : ℝ → ℂ}

/-- The Laplacian on functions of `c = cosh d(z, i)`: `-((c²-1) f')' = -((c²-1) f'' + 2c f')`. -/
noncomputable def radLap (f : ℝ → ℂ) (c : ℝ) : ℂ :=
  -((c ^ 2 - 1 : ℝ) * deriv (deriv f) c + (2 * c : ℝ) * deriv f c)

/-- **The hyperbolic Laplacian of a function of the distance from `i`.** The number
`(x²+y²+1)/(2y)` is `cosh d(x+iy, i)`, see `cosh_dist_I`. -/
theorem hypLaplacian_radial (hf : ContDiff ℝ 2 f) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    hypLaplacian 0 (fun x y => f ((x ^ 2 + y ^ 2 + 1) / (2 * y))) x y =
      radLap f ((x ^ 2 + y ^ 2 + 1) / (2 * y)) := by
  have hf1 : ∀ c, HasDerivAt f (deriv f c) c := fun c =>
    (hf.differentiable two_ne_zero c).hasDerivAt
  have hf' : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2
  have hf2 : ∀ c, HasDerivAt (deriv f) (deriv (deriv f) c) c := fun c =>
    (hf'.differentiable one_ne_zero c).hasDerivAt
  set c := (x ^ 2 + y ^ 2 + 1) / (2 * y) with hc
  -- the derivatives in `x`
  have hu : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (r ^ 2 + y ^ 2 + 1) / (2 * y)) (s / y) s := by
    intro s
    refine ((((hasDerivAt_pow 2 s).add_const (y ^ 2)).add_const 1).div_const (2 * y)).congr_deriv ?_
    push_cast; field_simp
  have hx1 : (fun s => deriv (fun r : ℝ => f ((r ^ 2 + y ^ 2 + 1) / (2 * y))) s) =
      fun s : ℝ => (s / y) • deriv f ((s ^ 2 + y ^ 2 + 1) / (2 * y)) := funext fun s =>
    ((hf1 _).scomp s (hu s)).deriv
  have hx2 : deriv (fun s => deriv (fun r : ℝ => f ((r ^ 2 + y ^ 2 + 1) / (2 * y))) s) x =
      (x / y) • (x / y) • deriv (deriv f) c + (1 / y) • deriv f c := by
    rw [hx1]
    exact (((hasDerivAt_id x).div_const y).smul ((hf2 _).scomp x (hu x))).deriv
  -- the derivatives in `y`
  have hv : ∀ s : ℝ, 0 < s → HasDerivAt (fun r : ℝ => (x ^ 2 + r ^ 2 + 1) / (2 * r))
      ((s ^ 2 - x ^ 2 - 1) / (2 * s ^ 2)) s := fun s hs => by
    refine ((((hasDerivAt_pow 2 s).const_add (x ^ 2)).add_const 1).div
      ((hasDerivAt_id s).const_mul 2) (by simpa using hs.ne')).congr_deriv ?_
    simp only [id]
    push_cast; field_simp; ring
  have hv2 : HasDerivAt (fun s : ℝ => (s ^ 2 - x ^ 2 - 1) / (2 * s ^ 2))
      ((x ^ 2 + 1) / y ^ 3) y := by
    refine ((((hasDerivAt_pow 2 y).sub_const (x ^ 2)).sub_const 1).div
      ((hasDerivAt_pow 2 y).const_mul 2) (by positivity)).congr_deriv ?_
    push_cast; field_simp; ring
  have hy1 : (fun s => deriv (fun r : ℝ => f ((x ^ 2 + r ^ 2 + 1) / (2 * r))) s) =ᶠ[𝓝 y]
      fun s : ℝ => ((s ^ 2 - x ^ 2 - 1) / (2 * s ^ 2)) •
        deriv f ((x ^ 2 + s ^ 2 + 1) / (2 * s)) := by
    filter_upwards [Ioi_mem_nhds hy] with s hs
    exact ((hf1 _).scomp s (hv s hs)).deriv
  have hy2 : deriv (fun s => deriv (fun r : ℝ => f ((x ^ 2 + r ^ 2 + 1) / (2 * r))) s) y =
      ((y ^ 2 - x ^ 2 - 1) / (2 * y ^ 2)) • ((y ^ 2 - x ^ 2 - 1) / (2 * y ^ 2)) •
        deriv (deriv f) c + ((x ^ 2 + 1) / y ^ 3) • deriv f c := by
    rw [hy1.deriv_eq]
    exact (hv2.smul ((hf2 _).scomp y (hv y hy))).deriv
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  simp only [hypLaplacian]
  rw [hx2, hy2, radLap, hc]
  simp only [Complex.real_smul]
  push_cast
  field_simp
  ring

/-- **`y^{1/2+iξ}` is an eigenfunction of the hyperbolic Laplacian** for the eigenvalue
`1/4 + ξ²`. -/
theorem hypLaplacian_cpow (ξ x : ℝ) {y : ℝ} (hy : 0 < y) :
    hypLaplacian 0 (fun _ y => (y : ℂ) ^ (1 / 2 + ξ * Complex.I)) x y =
      (1 / 4 + ξ ^ 2 : ℂ) * (y : ℂ) ^ (1 / 2 + ξ * Complex.I) := by
  have hd : ∀ (s : ℂ) {r : ℝ}, 0 < r → HasDerivAt (fun r : ℝ => (r : ℂ) ^ s)
      (s * (r : ℂ) ^ (s - 1)) r := fun s r hr => by
    have h1 := (hasDerivAt_id (r : ℂ)).cpow_const (c := s) (.inl (by simpa using hr))
    simpa using h1.comp_ofReal
  set s : ℂ := 1 / 2 + ξ * Complex.I with hs
  have h1 : (fun r => deriv (fun r : ℝ => (r : ℂ) ^ s) r) =ᶠ[𝓝 y]
      fun r : ℝ => s * (r : ℂ) ^ (s - 1) := by
    filter_upwards [Ioi_mem_nhds hy] with r hr
    exact (hd s hr).deriv
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have h2 : (y : ℂ) ^ (s - 1 - 1) = (y : ℂ) ^ s / (y : ℂ) ^ 2 := by
    rw [show s - 1 - 1 = s - (2 : ℕ) by push_cast; ring, Complex.cpow_sub _ _ hy0,
      Complex.cpow_natCast]
  simp only [hypLaplacian, deriv_const, zero_add, mul_zero, zero_mul, Complex.ofReal_zero, sub_zero,
    add_zero]
  rw [h1.deriv_eq, ((hd (s - 1) hy).const_mul s).deriv, h2]
  have h3 : s * (s - 1) = -(1 / 4 + (ξ : ℂ) ^ 2) := by
    rw [hs]; linear_combination (ξ : ℂ) ^ 2 * Complex.I_sq
  generalize (y : ℂ) ^ s = Y
  have h4 : -(y : ℂ) ^ 2 * (s * ((s - 1) * (Y / (y : ℂ) ^ 2))) = -(s * (s - 1)) * Y := by
    field_simp
  rw [h4, h3, neg_neg]

lemma contDiff_radLap (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radLap f) := by
  have h1 := (contDiff_infty_iff_deriv.1 hf).2
  have h2 := (contDiff_infty_iff_deriv.1 h1).2
  have h3 : ∀ {p : ℝ → ℝ}, ContDiff ℝ ∞ p → ContDiff ℝ ∞ fun c => (p c : ℂ) := fun hp =>
    Complex.ofRealCLM.contDiff.comp hp
  exact (((h3 (by fun_prop)).mul h2).add ((h3 (by fun_prop)).mul h1)).neg

lemma hasCompactSupport_radLap (hc : HasCompactSupport f) : HasCompactSupport (radLap f) := by
  have h1 := HasCompactSupport.add (f := fun c : ℝ => ((c ^ 2 - 1 : ℝ) : ℂ) * deriv (deriv f) c)
    (f' := fun c : ℝ => ((2 * c : ℝ) : ℂ) * deriv f c) hc.deriv.deriv.mul_left hc.deriv.mul_left
  exact h1.comp_left (g := fun z : ℂ => -z) neg_zero

/-- `𝒜(radLap f)(cosh t) = F(t)/4 - F''(t)` with `F(t) = (𝒜f)(cosh t)`. -/
theorem abelF_radLap (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (t : ℝ) :
    abelF (radLap f) t = 1 / 4 * abelF f t - deriv (deriv (abelF f)) t := by
  have hf1 := (contDiff_infty_iff_deriv.1 hf).2
  have hf2 := (contDiff_infty_iff_deriv.1 hf1).2
  set u : ℝ → ℝ := fun x => Real.cosh t + x ^ 2 / 2 with hu
  have hF2 : deriv (deriv (abelF f)) t = abelTr (deriv (deriv f)) (Real.cosh t) * Real.sinh t ^ 2 +
      abelTr (deriv f) (Real.cosh t) * Real.cosh t := by
    rw [funext (deriv_abelF hf hc)]
    have h1 := (hasDerivAt_abelTr (hf1.of_le (by simp)) hc.deriv (Real.cosh t)).scomp t
      (Real.hasDerivAt_cosh t)
    have h2 := (Real.hasDerivAt_sinh t).ofReal_comp
    refine (h1.mul h2).deriv.trans ?_
    simp only [Function.comp, Complex.real_smul]
    ring
  have i0 := integrable_shift hf.continuous hc (Real.cosh t)
  have i1 := integrable_shift hf1.continuous hc.deriv (Real.cosh t)
  have i2 := integrable_shift hf2.continuous hc.deriv.deriv (Real.cosh t)
  have i3 := integrable_shift (contDiff_radLap hf).continuous (hasCompactSupport_radLap hc)
    (Real.cosh t)
  set H : ℝ → ℂ := fun x => ((x * Real.cosh t + x ^ 3 / 4 : ℝ) : ℂ) * deriv f (u x) +
    ((x / 4 : ℝ) : ℂ) * f (u x) with hH
  have hud : ∀ x : ℝ, HasDerivAt u x x := fun x => by
    refine (((hasDerivAt_pow 2 x).div_const 2).const_add (Real.cosh t)).congr_deriv ?_
    push_cast; ring
  have hd : ∀ x : ℝ, HasDerivAt H (1 / 4 * f (u x) - (deriv (deriv f) (u x) * Real.sinh t ^ 2 +
      deriv f (u x) * Real.cosh t) - radLap f (u x)) x := fun x => by
    have h1 := (hf1.differentiable (by simp) (u x)).hasDerivAt.scomp x (hud x)
    have h2 := (hf.differentiable (by simp) (u x)).hasDerivAt.scomp x (hud x)
    have h3 : HasDerivAt (fun x : ℝ => x * Real.cosh t + x ^ 3 / 4)
        (Real.cosh t + 3 * x ^ 2 / 4) x := by
      refine (((hasDerivAt_id x).mul_const (Real.cosh t)).add
        ((hasDerivAt_pow 3 x).div_const 4)).congr_deriv ?_
      push_cast; ring
    have h4 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) x := (hasDerivAt_id x).div_const 4
    refine ((h3.ofReal_comp.mul h1).add (h4.ofReal_comp.mul h2)).congr_deriv ?_
    have h5 : (Real.cosh t : ℂ) ^ 2 = (Real.sinh t : ℂ) ^ 2 + 1 := by
      exact_mod_cast congrArg Complex.ofReal (Real.cosh_sq t)
    simp only [Function.comp, Complex.real_smul, radLap, hu]
    push_cast at h5 ⊢
    linear_combination (-(deriv (deriv f) (Real.cosh t + x ^ 2 / 2))) * h5
  have hHc : HasCompactSupport H :=
    ((hasCompactSupport_shift hc.deriv (Real.cosh t)).mul_left).add
      ((hasCompactSupport_shift hc (Real.cosh t)).mul_left)
  have hHi : Integrable H :=
    (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).integrable_of_hasCompactSupport hHc
  have i4 := (i0.const_mul (1 / 4 : ℂ))
  have i5 := (i2.mul_const ((Real.sinh t : ℂ) ^ 2)).add (i1.mul_const (Real.cosh t : ℂ))
  have h1 := integral_eq_zero_of_hasDerivAt_of_integrable hd ((i4.sub i5).sub i3) hHi
  have h2 := integral_sub (i4.sub i5) i3
  have h3 := integral_sub i4 i5
  have h4 := integral_add (i2.mul_const ((Real.sinh t : ℂ) ^ 2)) (i1.mul_const (Real.cosh t : ℂ))
  rw [integral_mul_const, integral_mul_const] at h4
  rw [integral_const_mul] at h3
  rw [hF2]
  simp only [Pi.sub_apply, Pi.add_apply] at h2 h3 h4
  simp only [hu] at h1
  rw [h1, h3, h4] at h2
  simp only [abelF, abelTr]
  linear_combination h2

/-- **The transform diagonalizes the Laplacian**: `𝒮(radLap f)(ξ) = (1/4 + ξ²) (𝒮f)(ξ)`. -/
theorem selberg_radLap (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : ℝ) :
    selberg (radLap f) ξ = (1 / 4 + ξ ^ 2 : ℂ) * selberg f ξ := by
  have hF := contDiff_abelF hf hc
  have hFs : HasCompactSupport (abelF f) := hasCompactSupport_abelTr_cosh hc
  have hF1 := (contDiff_infty_iff_deriv.1 hF).2
  have hF2 := (contDiff_infty_iff_deriv.1 hF1).2
  rw [selberg_eq_fhat (contDiff_radLap hf).continuous (hasCompactSupport_radLap hc),
    selberg_eq_fhat hf.continuous hc, funext (abelF_radLap hf hc)]
  have hi : ∀ {G : ℝ → ℂ}, ContDiff ℝ ∞ G → HasCompactSupport G →
      Integrable fun t : ℝ => G t * Complex.exp (ξ * t * Complex.I) := fun hG hGc =>
    (hG.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hGc.mul_right
  have h1 : fhat (fun t => 1 / 4 * abelF f t - deriv (deriv (abelF f)) t) ξ =
      1 / 4 * fhat (abelF f) ξ - fhat (deriv (deriv (abelF f))) ξ := by
    simp only [fhat]
    rw [← integral_const_mul, ← integral_sub ((hi hF hFs).const_mul _) (hi hF2 hFs.deriv.deriv)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only; ring
  rw [h1, fhat_deriv hF1 hFs.deriv, fhat_deriv hF hFs]
  linear_combination (-(ξ : ℂ) ^ 2 * fhat (abelF f) ξ) * Complex.I_sq

end MeasureDeformation
