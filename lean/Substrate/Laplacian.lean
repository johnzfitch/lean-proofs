/-
"The Substrate" (paper 06 of the shadow series), Section 3.2: the hyperbolic Laplacian of weight `k`
and Proposition 3.1.

* Equation (7) defines `Δ_k = -y² (∂_x² + ∂_y²) + i k y (∂_x + i ∂_y)`. On functions of `y` alone
  it is `-y² ∂_y² - k y ∂_y`, the recency operator.
* Proposition 3.1: `Δ_k (f|_k g) = (Δ_k f)|_k g` for `g` in `SL(2, ℝ)`, where
  `(f|_k g)(τ) = (cτ + d)^{-k} f(gτ)`, for every real `k` and every `f` with two continuous
  derivatives.
* (F3): the same for functions that are defined on an open set only.
* For an integer `k` the maps `f ↦ f|_k g` are Mathlib's weight-`k` action. For `k = 3/2` they are
  not an action of `SL(2, ℝ)`. For `k ≠ 0` they do not preserve the constants.

The paper derives Proposition 3.1 from the fact that `Δ_k` comes from the Casimir element. Here it
is a direct computation with `∂ = ½(∂_x - i ∂_y)` and `∂̄ = ½(∂_x + i ∂_y)`, in which
`Δ_k = -4 y² ∂∂̄ + 2 i k y ∂̄`. The connection with the Casimir element is in `Descent.lean`.

A function on the upper half-plane is written as a function `ℂ → ℂ` of which only the values on
`{Im τ > 0}` matter.
-/
import RecencyOperator.Isolation
import Substrate.Wirtinger
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.ModularForms.SlashActions

namespace Substrate

open Complex Set Filter Topology ComplexConjugate MatrixGroups ContDiff

/-! ### Equation (7) -/

/-- **Equation (7)**, the hyperbolic Laplacian of weight `k`,
`Δ_k = -y² (∂_x² + ∂_y²) + i k y (∂_x + i ∂_y)`. -/
noncomputable def lap (k : ℝ) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -(τ.im : ℂ) ^ 2 * (dx (dx f) τ + dy (dy f) τ) + I * k * τ.im * (dx f τ + I * dy f τ)

/-- `Δ_k = -4 y² ∂∂̄ + 2 i k y ∂̄`. -/
lemma lap_eq (k : ℝ) {f : ℂ → ℂ} {τ : ℂ} (h : ContDiffAt ℝ 2 f τ) :
    lap k f τ = -4 * (τ.im : ℂ) ^ 2 * wd (wdb f) τ + 2 * I * k * τ.im * wdb f τ := by
  rw [(wd_wdb h).1, lap, wdb]; ring

/-- **Section 3.2, last sentence before Proposition 3.1.** On functions of `y` alone `Δ_k` is
`-y² ∂_y² - k y ∂_y`, and this is the recency operator `L_k u = -y^{2-k} (y^k u')'`. -/
theorem lap_of_im {k y : ℝ} (hy : 0 < y) {u u' : ℝ → ℝ} {u'' : ℝ}
    (hu : ∀ᶠ z in 𝓝 y, HasDerivAt u (u' z) z) (hu' : HasDerivAt u' u'' y) (x : ℝ) :
    lap k (fun τ => (u τ.im : ℂ)) (x + y * I) = ((-y ^ 2 * u'' - k * y * u' y : ℝ) : ℂ) ∧
      -y ^ 2 * u'' - k * y * u' y = RecencyOperator.recencyOp k u' y := by
  refine ⟨?_, (RecencyOperator.hypLaplacian_eq hy hu hu' x).1.symm⟩
  set τ : ℂ := x + y * I with hτ
  have him : τ.im = y := by simp [hτ]
  have key : ∀ (w w' : ℝ → ℝ) (z : ℂ), HasDerivAt w (w' z.im) z.im →
      dx (fun τ => (w τ.im : ℂ)) z = 0 ∧ dy (fun τ => (w τ.im : ℂ)) z = w' z.im := by
    intro w w' z h
    have h1 : HasFDerivAt (fun τ : ℂ => (w τ.im : ℂ))
        (((w' z.im : ℂ)) • (ofRealCLM.comp imCLM)) z := by
      have h2 : HasDerivAt (fun t : ℝ => (w t : ℂ)) (w' z.im) (imCLM z) := h.ofReal_comp
      refine (HasFDerivAt.comp z h2.hasFDerivAt imCLM.hasFDerivAt).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v => by simp [mul_comm]
    rw [dx, dy, h1.fderiv]
    simp
  have hc : Tendsto (fun z : ℂ => z.im) (𝓝 τ) (𝓝 y) := by
    rw [← him]; exact continuous_im.continuousAt
  have h1 : ∀ᶠ z in 𝓝 τ, HasDerivAt u (u' z.im) z.im := hc.eventually hu
  have e1 : dx (fun τ => (u τ.im : ℂ)) =ᶠ[𝓝 τ] fun z => (((0 : ℝ → ℝ) z.im : ℝ) : ℂ) :=
    h1.mono fun z hz => by rw [(key u u' z hz).1]; simp
  have e2 : dy (fun τ => (u τ.im : ℂ)) =ᶠ[𝓝 τ] fun z => (u' z.im : ℂ) :=
    h1.mono fun z hz => (key u u' z hz).2
  have h2 := (key 0 0 τ (hasDerivAt_const τ.im (0 : ℝ))).1
  have h3 := (key u' (fun _ => u'') τ (by simpa [him] using hu')).2
  rw [lap, dx, e1.fderiv_eq, ← dx, h2, dy, e2.fderiv_eq, ← dy, h3, e1.self_of_nhds,
    e2.self_of_nhds]
  simp only [Pi.zero_apply, him]
  push_cast
  linear_combination (k * y * (u' y : ℂ)) * I_sq

/-- `Δ_k` in the coordinates `x` and `y`. For `f` with two continuous derivatives it is the
operator `RecencyOperator.hypLaplacian`. -/
theorem lap_eq_hypLaplacian (k : ℝ) {f : ℂ → ℂ} {x y : ℝ} (h : ContDiffAt ℝ 2 f (x + y * I)) :
    lap k f (x + y * I) = RecencyOperator.hypLaplacian k (fun x y => f (x + y * I)) x y := by
  have hx : ∀ {g : ℂ → ℂ} {r s : ℝ}, DifferentiableAt ℝ g (r + s * I) →
      HasDerivAt (fun t : ℝ => g (t + s * I)) (dx g (r + s * I)) r := fun {g r s} hg => by
    have h1 : HasDerivAt (fun t : ℝ => (t + s * I : ℂ)) 1 r :=
      (hasDerivAt_id r).ofReal_comp.add_const _
    exact HasFDerivAt.comp_hasDerivAt r hg.hasFDerivAt h1
  have hy : ∀ {g : ℂ → ℂ} {r s : ℝ}, DifferentiableAt ℝ g (r + s * I) →
      HasDerivAt (fun t : ℝ => g (r + t * I)) (dy g (r + s * I)) s := fun {g r s} hg => by
    have h1 : HasDerivAt (fun t : ℝ => (r + t * I : ℂ)) I s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.mul_const I).const_add (r : ℂ)
    exact HasFDerivAt.comp_hasDerivAt s hg.hasFDerivAt h1
  have hd : ∀ᶠ z in 𝓝 (x + y * I : ℂ), DifferentiableAt ℝ f z :=
    (h.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have c1 : Tendsto (fun t : ℝ => (t + y * I : ℂ)) (𝓝 x) (𝓝 (x + y * I)) :=
    Continuous.tendsto (by fun_prop) x
  have c2 : Tendsto (fun t : ℝ => (x + t * I : ℂ)) (𝓝 y) (𝓝 (x + y * I)) :=
    Continuous.tendsto (by fun_prop) y
  have e1 : (fun s : ℝ => deriv (fun r : ℝ => f (r + y * I)) s) =ᶠ[𝓝 x]
      fun s => dx f (s + y * I) := (c1.eventually hd).mono fun s hs => (hx hs).deriv
  have e2 : (fun s : ℝ => deriv (fun r : ℝ => f (x + r * I)) s) =ᶠ[𝓝 y]
      fun s => dy f (x + s * I) := (c2.eventually hd).mono fun s hs => (hy hs).deriv
  rw [RecencyOperator.hypLaplacian, e1.deriv_eq, e2.deriv_eq, (hx hd.self_of_nhds).deriv,
    (hy hd.self_of_nhds).deriv,
    (hx (g := dx f) (hasFDerivAt_apply h 1).differentiableAt).deriv,
    (hy (g := dy f) (hasFDerivAt_apply h I).differentiableAt).deriv, lap]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero,
    zero_add]
  linear_combination (k * y * dy f (x + y * I)) * I_sq

/-! ### Proposition 3.1 -/

/-- `cτ + d`. -/
noncomputable def cocycle (g : SL(2, ℝ)) (τ : ℂ) : ℂ := g 1 0 * τ + g 1 1

/-- The Möbius action `gτ = (aτ + b) / (cτ + d)`, equation (1). -/
noncomputable def moebius (g : SL(2, ℝ)) (τ : ℂ) : ℂ := (g 0 0 * τ + g 0 1) / cocycle g τ

/-- The weight-`k` action `(f|_k g)(τ) = (cτ + d)^{-k} f(gτ)`. The power is the principal one, so
that `k` may be any real number. -/
noncomputable def slash (k : ℝ) (g : SL(2, ℝ)) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  cocycle g τ ^ (-(k : ℂ)) * f (moebius g τ)

section action

variable {g : SL(2, ℝ)} {τ : ℂ}

lemma det_eq (g : SL(2, ℝ)) : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

lemma cocycle_ne_zero (hτ : τ ∈ halfPlane) : cocycle g τ ≠ 0 := by
  intro h
  have h1 := congrArg im h
  have h2 := congrArg re h
  have h3 := det_eq g
  have h4 : 0 < τ.im := hτ
  simp only [cocycle, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im,
    mul_eq_zero, h4.ne', or_false, add_re, mul_re, sub_zero, zero_re] at h1 h2
  rw [h1, zero_mul, zero_add] at h2
  rw [h1, h2] at h3
  simp at h3

lemma conj_cocycle (g : SL(2, ℝ)) (τ : ℂ) : conj (cocycle g τ) = cocycle g (conj τ) := by
  simp [cocycle]

lemma ofReal_im_eq (z : ℂ) : (z.im : ℂ) = (z - conj z) / (2 * I) := by
  rw [sub_conj]; field_simp; push_cast; ring

/-- `Im gτ = Im τ / |cτ + d|²`. -/
lemma moebius_im (hτ : τ ∈ halfPlane) :
    ((moebius g τ).im : ℂ) = τ.im / (cocycle g τ * conj (cocycle g τ)) := by
  have h1 := cocycle_ne_zero (g := g) hτ
  have h2 : conj (cocycle g τ) ≠ 0 := (map_ne_zero _).2 h1
  have h3 := det_eq g
  rw [ofReal_im_eq, ofReal_im_eq τ, moebius, map_div₀]
  simp only [map_add, map_mul, conj_ofReal]
  field_simp
  rw [conj_cocycle, cocycle, cocycle]
  linear_combination (τ - conj τ) * h3

lemma moebius_mem (hτ : τ ∈ halfPlane) : moebius g τ ∈ halfPlane := by
  have h1 := moebius_im (g := g) hτ
  rw [mul_conj, ← ofReal_div] at h1
  have h2 : (moebius g τ).im = _ := ofReal_injective h1
  change 0 < (moebius g τ).im
  rw [h2]
  exact div_pos hτ (normSq_pos.2 (cocycle_ne_zero hτ))

lemma hasDerivAt_cocycle (g : SL(2, ℝ)) (τ : ℂ) : HasDerivAt (cocycle g) (g 1 0) τ := by
  have h := ((hasDerivAt_id τ).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)
  rw [mul_one] at h
  exact h

lemma hasDerivAt_moebius (hτ : τ ∈ halfPlane) :
    HasDerivAt (moebius g) ((cocycle g τ)⁻¹ ^ 2) τ := by
  have h1 := cocycle_ne_zero (g := g) hτ
  have h2 : HasDerivAt (fun z : ℂ => g 0 0 * z + g 0 1) (g 0 0 : ℂ) τ := by
    have h := ((hasDerivAt_id τ).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)
    rw [mul_one] at h
    exact h
  refine (h2.div (hasDerivAt_cocycle g τ) h1).congr_deriv ?_
  field_simp
  rw [cocycle]
  linear_combination det_eq g

lemma hasDerivAt_power (k : ℝ) (hτ : τ ∈ halfPlane) : HasDerivAt
    (fun z => cocycle g z ^ (-(k : ℂ)))
      (-(k * g 1 0 / cocycle g τ) * cocycle g τ ^ (-(k : ℂ))) τ := by
  by_cases hc : g 1 0 = 0
  · have h1 : (fun z => cocycle g z ^ (-(k : ℂ))) = fun _ => cocycle g τ ^ (-(k : ℂ)) := by
      funext z; simp [cocycle, hc]
    rw [h1, hc]
    simpa using hasDerivAt_const τ (cocycle g τ ^ (-(k : ℂ)))
  · have h1 := cocycle_ne_zero (g := g) hτ
    have h2 : cocycle g τ ∈ slitPlane := by
      refine Or.inr ?_
      have h3 : (cocycle g τ).im = g 1 0 * τ.im := by simp [cocycle]
      rw [h3]
      exact mul_ne_zero hc (ne_of_gt hτ)
    refine ((hasDerivAt_cocycle g τ).cpow_const (c := -(k : ℂ)) h2).congr_deriv ?_
    rw [cpow_sub _ _ h1, cpow_one]
    field_simp

end action

/-- A holomorphic function on the half-plane has real derivatives of every order. -/
lemma contDiffAt_of_holo {f f' : ℂ → ℂ} (h : ∀ τ ∈ halfPlane, HasDerivAt f (f' τ) τ) {n : ℕ∞ω}
    {τ : ℂ} (hτ : τ ∈ halfPlane) : ContDiffAt ℝ n f τ := by
  have h1 : DifferentiableOn ℂ f halfPlane := fun z hz =>
    (h z hz).differentiableAt.differentiableWithinAt
  exact ((h1.contDiffOn isOpen_halfPlane).contDiffAt
    (isOpen_halfPlane.mem_nhds hτ)).restrict_scalars ℝ

/-- **Proposition 3.1**, at one point and with any automorphy factor: let `J` be holomorphic on the
upper half-plane with `J' = -k c / (cτ + d) J`, which holds for every branch of `(cτ + d)^{-k}`. If
`f` has two continuous derivatives near `gτ`, then `Δ_k (J · f ∘ g) = J · (Δ_k f) ∘ g` at `τ`. -/
theorem lap_factor (k : ℝ) (g : SL(2, ℝ)) {J f : ℂ → ℂ}
    (hJ : ∀ τ ∈ halfPlane, HasDerivAt J (-(k * g 1 0 / cocycle g τ) * J τ) τ) {τ : ℂ}
    (hτ : τ ∈ halfPlane) (hf : ContDiffAt ℝ 2 f (moebius g τ)) :
    lap k (fun z => J z * f (moebius g z)) τ = J τ * lap k f (moebius g τ) := by
  have hf' : ∀ᶠ z in 𝓝 τ, z ∈ halfPlane ∧ ContDiffAt ℝ 2 f (moebius g z) :=
    (isOpen_halfPlane.eventually_mem hτ).and
      ((hasDerivAt_moebius hτ).continuousAt.eventually (hf.eventually (by simp)))
  -- the first derivatives, at the points near `τ`
  have h1 : ∀ z, z ∈ halfPlane ∧ ContDiffAt ℝ 2 f (moebius g z) →
      HasW (fun z => J z * f (moebius g z))
        (-(k * g 1 0 / cocycle g z) * J z * f (moebius g z) +
          J z * (wd f (moebius g z) * (cocycle g z)⁻¹ ^ 2))
        (conj ((cocycle g z)⁻¹ ^ 2) * (J z * wdb f (moebius g z))) z := fun z hz =>
    ((HasW.of_hasDerivAt (hJ z hz.1)).mul
      ((hasW_self hz.2).comp_holo (hasDerivAt_moebius hz.1))).congr_val rfl (by ring)
  have h2 : wdb (fun z => J z * f (moebius g z)) =ᶠ[𝓝 τ]
      fun z => conj ((cocycle g z)⁻¹ ^ 2) * (J z * wdb f (moebius g z)) :=
    hf'.mono fun z hz => (h1 z hz).wdb_eq
  -- the second derivative
  have hj := cocycle_ne_zero (g := g) hτ
  have h3 : HasDerivAt (fun z => (cocycle g z)⁻¹ ^ 2)
      (2 * (cocycle g τ)⁻¹ * (-g 1 0 / cocycle g τ ^ 2)) τ :=
    (((hasDerivAt_cocycle g τ).inv hj).pow 2).congr_deriv (by simp)
  have h4 := (HasW.conj_of_hasDerivAt h3).mul ((HasW.of_hasDerivAt (hJ τ hτ)).mul
    ((hasW_wdb hf).comp_holo (hasDerivAt_moebius hτ)))
  have hc : ContDiffAt ℝ 2 (fun z => J z * f (moebius g z)) τ :=
    (contDiffAt_of_holo hJ hτ).mul (hf.comp τ
      (contDiffAt_of_holo (fun z hz => hasDerivAt_moebius hz) hτ))
  rw [lap_eq k hc, wd_congr h2, h4.wd_eq, h2.self_of_nhds, lap_eq k hf, moebius_im hτ]
  have hj' : conj (cocycle g τ) ≠ 0 := (map_ne_zero _).2 hj
  have h5 : (cocycle g τ) - conj (cocycle g τ) = 2 * I * g 1 0 * τ.im := by
    rw [conj_cocycle, cocycle, cocycle, ofReal_im_eq]; field_simp; ring
  simp only [map_pow, map_inv₀]
  field_simp
  linear_combination (τ.im * J τ * wdb f (moebius g τ) * k * cocycle g τ) *
    (2 * I * h5 + 4 * g 1 0 * τ.im * I_sq)

/-- **Proposition 3.1.** `Δ_k` commutes with the action of `SL(2, ℝ)` on functions of weight `k`:
`Δ_k (f|_k g) = (Δ_k f)|_k g` on the upper half-plane, for every real `k`, every `g` in `SL(2, ℝ)`
and every `f` with two continuous derivatives. -/
theorem casimir_equivariance (k : ℝ) (g : SL(2, ℝ)) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f halfPlane) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    lap k (slash k g f) τ = slash k g (lap k f) τ :=
  lap_factor k g (fun _ hz => hasDerivAt_power k hz) hτ
    (hf.contDiffAt (isOpen_halfPlane.mem_nhds (moebius_mem hτ)))

/-- **(F3) in Section 2.4, and Section 8.1**, for the operator `Δ_k`: `g` carries functions on a
sub-domain `X` to functions on `gX`, and `Δ_k` on `X` to `Δ_k` on `gX`. If `f` is defined on an open
set `U = gX` and has two continuous derivatives there, then `Δ_k (f|_k g) = (Δ_k f)|_k g` on
`X = g⁻¹ U`. The values of `f` outside `U` do not matter. -/
theorem equivariance_on (k : ℝ) (g : SL(2, ℝ)) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f U) {τ : ℂ} (hτ : τ ∈ halfPlane) (hg : moebius g τ ∈ U) :
    lap k (slash k g f) τ = slash k g (lap k f) τ :=
  lap_factor k g (fun _ hz => hasDerivAt_power k hz) hτ (hf.contDiffAt (hU.mem_nhds hg))

/-! ### The two actions as actions on the half-plane -/

/-- `moebius` is Mathlib's action of `SL(2, ℝ)` on the upper half-plane. -/
theorem coe_smul_eq (g : SL(2, ℝ)) (τ : UpperHalfPlane) :
    ((g • τ : UpperHalfPlane) : ℂ) = moebius g τ :=
  UpperHalfPlane.coe_specialLinearGroup_apply g τ

/-- For an integer `k` the power in `slash` is the usual one. -/
lemma slash_int (k : ℤ) (g : SL(2, ℝ)) (f : ℂ → ℂ) (τ : ℂ) :
    slash k g f τ = cocycle g τ ^ (-k) * f (moebius g τ) := by
  rw [slash, ← cpow_intCast]; push_cast; rfl

open scoped ModularForm in
/-- For an integer `k` the action `slash` is Mathlib's action of weight `k`. -/
theorem slash_eq_modularForm (k : ℤ) (g : SL(2, ℝ)) (f : ℂ → ℂ) (τ : UpperHalfPlane) :
    slash k g f τ =
      ((fun z : UpperHalfPlane => f z) ∣[k] (Matrix.SpecialLinearGroup.toGL g)) τ := by
  have h : Matrix.SpecialLinearGroup.toGL g • τ = g • τ := by
    refine UpperHalfPlane.ext ?_
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_smul_of_det_pos (by simp)]
    rfl
  rw [slash_int, ← coe_smul_eq, mul_comm, ← h]
  simp [ModularForm.slash_def, UpperHalfPlane.σ, UpperHalfPlane.denom, cocycle]

/-- The rule for a product: `c τ + d` for `g h` is the product of `cτ + d` for `g` at `hτ` and
`cτ + d` for `h` at `τ`. -/
lemma cocycle_mul (g h : SL(2, ℝ)) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    cocycle (g * h) τ = cocycle g (moebius h τ) * cocycle h τ := by
  have h4 : moebius h τ * cocycle h τ = h 0 0 * τ + h 0 1 := div_mul_cancel₀ _ (cocycle_ne_zero hτ)
  have h5 : cocycle g (moebius h τ) * cocycle h τ =
      g 1 0 * (moebius h τ * cocycle h τ) + g 1 1 * cocycle h τ := by
    rw [cocycle]; ring
  rw [h5, h4, cocycle, cocycle]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  ring

/-- For an integer `k` the maps `f ↦ f|_k g` are an action: `(f|_k g)|_k h = f|_k (g h)`. -/
theorem slash_mul (k : ℤ) (g h : SL(2, ℝ)) (f : ℂ → ℂ) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    slash k h (slash k g f) τ = slash k (g * h) f τ := by
  have h1 : moebius (g * h) τ = moebius g (moebius h τ) := by
    have h2 := coe_smul_eq (g * h) ⟨τ, hτ⟩
    rw [mul_smul, coe_smul_eq, coe_smul_eq] at h2
    exact h2.symm
  rw [slash_int, slash_int, slash_int, h1, cocycle_mul g h hτ, mul_zpow]
  ring

/-- Sections 2.3 and 8.2: for `k = 3/2` the maps `f ↦ f|_k g` are not an action of `SL(2, ℝ)`. The
matrix `g = -1` has `g² = 1`, and `(f|_k g)|_k g = -f`. The sign is the reason why weight `3/2`
needs the double cover. Proposition 3.1 is a statement about each `g` and does not use the group
law. -/
theorem slash_neg_one (f : ℂ → ℂ) (τ : ℂ) : (-1 : SL(2, ℝ)) * -1 = 1 ∧
    slash (3 / 2) (-1) (slash (3 / 2) (-1) f) τ = -f τ := by
  have h1 : ∀ τ, cocycle (-1) τ = -1 := fun τ => by simp [cocycle]
  have h2 : ∀ τ, moebius (-1) τ = τ := fun τ => by simp [moebius, h1]
  refine ⟨by simp, ?_⟩
  rw [slash, h1, h2, slash, h1, h2, ← mul_assoc, ← cpow_add _ _ (neg_ne_zero.2 one_ne_zero)]
  have h3 : (-((3 / 2 : ℝ) : ℂ) + -((3 / 2 : ℝ) : ℂ)) = ((-3 : ℤ) : ℂ) := by push_cast; ring
  rw [h3, cpow_intCast]
  norm_num

/-- Section 8.1: for `k ≠ 0` the constant function `1` satisfies `Δ_k 1 = 0`, but the weight-`k`
action does not preserve the constants. -/
theorem constants_not_preserved {k : ℝ} (hk : k ≠ 0) :
    (∀ c τ : ℂ, lap k (fun _ => c) τ = 0) ∧
      ∃ g : SL(2, ℝ), ¬ ∃ c, ∀ τ ∈ halfPlane, slash k g (fun _ => 1) τ = c := by
  refine ⟨fun c τ => ?_, ⟨!![1, 0; 1, 1], by simp⟩, ?_⟩
  · have h1 : ∀ c : ℂ, dx (fun _ => c) = fun _ => 0 := fun c => by
      funext z; rw [dx, HasFDerivAt.fderiv (hasFDerivAt_const c z)]; rfl
    have h2 : ∀ c : ℂ, dy (fun _ => c) = fun _ => 0 := fun c => by
      funext z; rw [dy, HasFDerivAt.fderiv (hasFDerivAt_const c z)]; rfl
    rw [lap, h1, h2, h1, h2]; ring
  · rintro ⟨c, hc⟩
    set g : SL(2, ℝ) := ⟨!![1, 0; 1, 1], by simp⟩ with hg
    have hI : I ∈ halfPlane := by simp [halfPlane]
    have h1 := hasDerivAt_power (g := g) k hI
    have h2 : (fun z => cocycle g z ^ (-(k : ℂ))) =ᶠ[𝓝 I] fun _ => c :=
      eventually_of_mem (isOpen_halfPlane.mem_nhds hI) fun z hz => by
        have := hc z hz
        rwa [slash, mul_one] at this
    have h3 := h1.unique ((hasDerivAt_const I c).congr_of_eventuallyEq h2)
    have h4 := cocycle_ne_zero (g := g) hI
    have h5 : cocycle g I ^ (-(k : ℂ)) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; exact fun h => h4 h.1
    have h6 : ((g 1 0 : ℝ) : ℂ) ≠ 0 := by simp [hg]
    have h7 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero (mul_ne_zero h7 h6) h4)) h5 h3

end Substrate
