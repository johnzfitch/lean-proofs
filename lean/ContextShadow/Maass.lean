/-
"Every Context Casts a Shadow", Sections 3.2 and 3.3: the weight-`k` Laplacian, the operator `ξ_k`,
Theorem 3.6 (harmonicity of the completion), Remark 3.7 (factorization) and Theorem 3.8
(`ξ_k` maps the completion to the shadow).

Mathlib has no Wirtinger derivatives. They are defined here through the real Fréchet derivative of a
function `ℂ → ℂ`. Functions are defined on all of `ℂ`, and only their values on the upper half-plane
matter.
-/
import ContextShadow.Eichler
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### Definitions -/

/-- `∂F/∂x`, where `τ = x + iy`. -/
noncomputable def dx (F : ℂ → ℂ) (τ : ℂ) : ℂ := fderiv ℝ F τ 1

/-- `∂F/∂y`, where `τ = x + iy`. -/
noncomputable def dy (F : ℂ → ℂ) (τ : ℂ) : ℂ := fderiv ℝ F τ I

/-- `∂F/∂τ = (∂F/∂x - i ∂F/∂y)/2`. -/
noncomputable def dtau (F : ℂ → ℂ) (τ : ℂ) : ℂ := (dx F τ - I * dy F τ) / 2

/-- `∂F/∂τ̄ = (∂F/∂x + i ∂F/∂y)/2`. -/
noncomputable def dbar (F : ℂ → ℂ) (τ : ℂ) : ℂ := (dx F τ + I * dy F τ) / 2

/-- The weight-`k` hyperbolic Laplacian
`Δ_k = -y²(∂²/∂x² + ∂²/∂y²) + iky ∂/∂x - ky ∂/∂y`, equation (11). -/
noncomputable def laplacian (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -(τ.im : ℂ) ^ 2 * (dx (dx F) τ + dy (dy F) τ) + I * k * τ.im * dx F τ - k * τ.im * dy F τ

/-- The operator `ξ_k F = 2i y^k conj(∂F/∂τ̄)`, equation (13). -/
noncomputable def xi (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  2 * I * ((τ.im ^ k : ℝ) : ℂ) * conj (dbar F τ)

/-! ### Wirtinger derivatives -/

/-- If the real derivative of `F` is `v ↦ a v̄ + b v`, then `∂F/∂τ̄ = a` and `∂F/∂τ = b`. -/
lemma wirtinger {F : ℂ → ℂ} {a b τ : ℂ}
    (h : HasFDerivAt F (a • (conjCLE : ℂ →L[ℝ] ℂ) + b • ContinuousLinearMap.id ℝ ℂ) τ) :
    dbar F τ = a ∧ dtau F τ = b := by
  have h1 : dx F τ = a + b := by simp [dx, h.fderiv]
  have h2 : dy F τ = a * -I + b * I := by simp [dy, h.fderiv]
  have h3 : I * I = -1 := I_mul_I
  constructor
  · rw [dbar, h1, h2]
    linear_combination (-a / 2 + b / 2) * h3
  · rw [dtau, h1, h2]
    linear_combination (a / 2 - b / 2) * h3

/-- The real derivative in terms of the Wirtinger derivatives. -/
lemma fderiv_eq_wirtinger (F : ℂ → ℂ) (τ : ℂ) : fderiv ℝ F τ =
    dbar F τ • (conjCLE : ℂ →L[ℝ] ℂ) + dtau F τ • ContinuousLinearMap.id ℝ ℂ := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : fderiv ℝ F τ v = v.re * dx F τ + v.im * dy F τ := by
    have h2 : v = v.re • (1 : ℂ) + v.im • I := by simp [re_add_im]
    conv_lhs => rw [h2]
    rw [map_add, map_smul, map_smul, real_smul, real_smul, dx, dy]
  have h3 : I * I = -1 := I_mul_I
  rw [h1]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    ContinuousLinearMap.id_apply, dbar, dtau]
  have h4 : conj v = v.re - v.im * I := by
    apply Complex.ext <;> simp
  have h5 : v = v.re + v.im * I := (re_add_im v).symm
  rw [h4]
  conv_rhs => rw [h5]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  linear_combination (v.im * dy F τ) * h3

lemma hasFDerivAt_wirtinger {F : ℂ → ℂ} {τ : ℂ} (h : DifferentiableAt ℝ F τ) :
    HasFDerivAt F
      (dbar F τ • (conjCLE : ℂ →L[ℝ] ℂ) + dtau F τ • ContinuousLinearMap.id ℝ ℂ) τ := by
  rw [← fderiv_eq_wirtinger]
  exact h.hasFDerivAt

/-- A holomorphic function has `∂F/∂τ̄ = 0`. -/
lemma dbar_of_differentiableAt {F : ℂ → ℂ} {τ : ℂ} (h : DifferentiableAt ℂ F τ) :
    dbar F τ = 0 := by
  refine (wirtinger (b := deriv F τ) ?_).1
  refine (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [mul_comm]

lemma dbar_add {F G : ℂ → ℂ} {τ : ℂ} (hF : DifferentiableAt ℝ F τ) (hG : DifferentiableAt ℝ G τ) :
    dbar (fun w => F w + G w) τ = dbar F τ + dbar G τ := by
  simp only [dbar, dx, dy, fderiv_fun_add hF hG, add_apply]
  ring

lemma dbar_const_mul (c : ℂ) {F : ℂ → ℂ} {τ : ℂ} (hF : DifferentiableAt ℝ F τ) :
    dbar (fun w => c * F w) τ = c * dbar F τ := by
  simp only [dbar, dx, dy, fderiv_const_mul hF, smul_apply, smul_eq_mul]
  ring

lemma dbar_mul {F G : ℂ → ℂ} {τ : ℂ} (hF : DifferentiableAt ℝ F τ) (hG : DifferentiableAt ℝ G τ) :
    dbar (fun w => F w * G w) τ = dbar F τ * G τ + F τ * dbar G τ := by
  simp only [dbar, dx, dy, fderiv_fun_mul hF hG, add_apply, smul_apply, smul_eq_mul]
  ring

/-- `∂(conj F)/∂τ̄ = conj(∂F/∂τ)`. -/
lemma dbar_conj {F : ℂ → ℂ} {τ : ℂ} (hF : DifferentiableAt ℝ F τ) :
    dbar (fun w => conj (F w)) τ = conj (dtau F τ) := by
  refine (wirtinger (b := conj (dbar F τ)) ?_).1
  refine ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp τ (hasFDerivAt_wirtinger hF)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [add_comm]

lemma dbar_congr {F G : ℂ → ℂ} {τ : ℂ} (h : F =ᶠ[𝓝 τ] G) : dbar F τ = dbar G τ := by
  simp only [dbar, dx, dy, h.fderiv_eq]

lemma dtau_congr {F G : ℂ → ℂ} {τ : ℂ} (h : F =ᶠ[𝓝 τ] G) : dtau F τ = dtau G τ := by
  simp only [dtau, dx, dy, h.fderiv_eq]

lemma hasFDerivAt_dbar {F : ℂ → ℂ} {τ : ℂ} (hF : ContDiffAt ℝ 2 F τ) : HasFDerivAt (dbar F)
    ((2⁻¹ : ℂ) • ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ F) τ) +
      I • (ContinuousLinearMap.apply ℝ ℂ I).comp (fderiv ℝ (fderiv ℝ F) τ))) τ := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) τ :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hv : ∀ v : ℂ, HasFDerivAt (fun w => fderiv ℝ F w v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ F) τ)) τ := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp τ h1.hasFDerivAt
  refine (((hv 1).add ((hv I).const_mul I)).const_mul (2⁻¹ : ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall fun w => ?_)
  simp only [dbar, dx, dy, Pi.add_apply]
  ring

/-- The Laplacian in complex coordinates, equation (12):
`Δ_k = -4y² ∂²/∂τ∂τ̄ + 2iky ∂/∂τ̄` on functions that are twice continuously differentiable. -/
theorem laplacian_eq_complex (k : ℝ) {F : ℂ → ℂ} {τ : ℂ} (hF : ContDiffAt ℝ 2 F τ) :
    laplacian k F τ = -4 * (τ.im : ℂ) ^ 2 * dtau (dbar F) τ + 2 * I * k * τ.im * dbar F τ := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) τ :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : ∀ v w : ℂ, fderiv ℝ (fun z => fderiv ℝ F z v) τ w =
      fderiv ℝ (fderiv ℝ F) τ w v := fun v w => by
    have h3 : HasFDerivAt (fun z => fderiv ℝ F z v)
        ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ F) τ)) τ :=
      (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp τ h1.hasFDerivAt
    rw [h3.fderiv]; rfl
  have h4 : ∀ w : ℂ, fderiv ℝ (dbar F) τ w = 2⁻¹ * (fderiv ℝ (fderiv ℝ F) τ w 1 +
      I * fderiv ℝ (fderiv ℝ F) τ w I) := fun w => by
    rw [(hasFDerivAt_dbar hF).fderiv]; rfl
  have h5 : fderiv ℝ (fderiv ℝ F) τ 1 I = fderiv ℝ (fderiv ℝ F) τ I 1 :=
    hF.isSymmSndFDerivAt (by simp) 1 I
  have h6 : I * I = -1 := I_mul_I
  have h7 : dx (dx F) τ = fderiv ℝ (fderiv ℝ F) τ 1 1 := h2 1 1
  have h8 : dy (dy F) τ = fderiv ℝ (fderiv ℝ F) τ I I := h2 I I
  have h9 : dtau (dbar F) τ = (fderiv ℝ (dbar F) τ 1 - I * fderiv ℝ (dbar F) τ I) / 2 := rfl
  rw [laplacian, h7, h8, h9, h4, h4, h5, dbar]
  linear_combination ((τ.im : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ F) τ I I + k * τ.im * dy F τ) * -h6

/-! ### The operator `ξ_k` and the factorization of the Laplacian -/

lemma eventually_im_pos {τ : ℂ} (hτ : 0 < τ.im) : ∀ᶠ w in 𝓝 τ, 0 < w.im :=
  isOpen_upperHalfPlaneSet.mem_nhds hτ

/-- `∂(y^k)/∂τ̄ = (i/2) k y^{k-1}`. -/
lemma hasFDerivAt_im_rpow (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasFDerivAt (fun w : ℂ => ((w.im ^ k : ℝ) : ℂ)) (((k * τ.im ^ (k - 1) : ℝ) : ℂ) • imC) τ := by
  have h1 := (Real.hasDerivAt_rpow_const (p := k) (Or.inl hτ.ne')).ofReal_comp.hasFDerivAt.comp τ
    (imCLM.hasFDerivAt (x := τ))
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [mul_comm]

lemma imC_eq : imC = (I / 2) • (conjCLE : ℂ →L[ℝ] ℂ) + (-I / 2) • ContinuousLinearMap.id ℝ ℂ := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : I * I = -1 := I_mul_I
  have h2 : v - conj v = 2 * v.im * I := by rw [sub_conj]; push_cast; ring
  simp only [imC_apply, add_apply, smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, ContinuousLinearMap.id_apply]
  linear_combination (I / 2) * h2 + (v.im : ℂ) * h1

lemma dbar_im_rpow (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    dbar (fun w : ℂ => ((w.im ^ k : ℝ) : ℂ)) τ = I / 2 * (k * τ.im ^ (k - 1) : ℝ) := by
  refine (wirtinger (b := -I / 2 * (k * τ.im ^ (k - 1) : ℝ)) ?_).1
  refine (hasFDerivAt_im_rpow k hτ).congr_fderiv ?_
  rw [imC_eq, smul_add, smul_smul, smul_smul, mul_comm, mul_comm _ (-I / 2)]

/-- Remark 3.7: **the Laplacian factors as `Δ_k = -ξ_{2-k} ∘ ξ_k`**. -/
theorem laplacian_eq_xi_xi (k : ℝ) {F : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im) (hF : ContDiffAt ℝ 2 F τ) :
    laplacian k F τ = -xi (2 - k) (xi k F) τ := by
  have hb : DifferentiableAt ℝ (dbar F) τ := (hasFDerivAt_dbar hF).differentiableAt
  have h2 : dbar (xi k F) τ = 2 * I * (I / 2 * (k * τ.im ^ (k - 1) : ℝ) * conj (dbar F τ) +
      ((τ.im ^ k : ℝ) : ℂ) * conj (dtau (dbar F) τ)) := by
    have h3 : xi k F = fun w => 2 * I * (((w.im ^ k : ℝ) : ℂ) * conj (dbar F w)) := by
      funext w; rw [xi, mul_assoc]
    have h4 : DifferentiableAt ℝ (fun w => conj (dbar F w)) τ :=
      (conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp τ hb
    rw [h3, dbar_const_mul _ ((hasFDerivAt_im_rpow k hτ).differentiableAt.fun_mul h4),
      dbar_mul (hasFDerivAt_im_rpow k hτ).differentiableAt h4, dbar_im_rpow k hτ, dbar_conj hb]
  rw [laplacian_eq_complex k hF, xi, h2]
  simp only [map_mul, map_add, conj_conj, conj_I, map_ofNat, conj_ofReal, map_div₀]
  have h5 : τ.im ^ (2 - k) * τ.im ^ (k - 1) = τ.im := by
    rw [← Real.rpow_add hτ]; norm_num
  have h6 : τ.im ^ (2 - k) * τ.im ^ k = τ.im ^ 2 := by
    rw [← Real.rpow_add hτ]; norm_num
  have h5' : ((τ.im ^ (2 - k) : ℝ) : ℂ) * ((τ.im ^ (k - 1) : ℝ) : ℂ) = τ.im := mod_cast h5
  have h6' : ((τ.im ^ (2 - k) : ℝ) : ℂ) * ((τ.im ^ k : ℝ) : ℂ) = (τ.im : ℂ) ^ 2 := mod_cast h6
  have h7 : I * I = -1 := I_mul_I
  rw [ofReal_mul]
  linear_combination (-2 * I * k * dbar F τ) * h5' + (4 * dtau (dbar F) τ) * h6' +
    (2 * I * k * dbar F τ * ((τ.im ^ (2 - k) : ℝ) : ℂ) * ((τ.im ^ (k - 1) : ℝ) : ℂ) -
      4 * dtau (dbar F) τ * ((τ.im ^ (2 - k) : ℝ) : ℂ) * ((τ.im ^ k : ℝ) : ℂ)) * h7

/-! ### The completion -/

lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((r : ℂ) * z) ^ w = (r : ℂ) ^ w * z ^ w := by
  have h1 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero h1 hz), cpow_def_of_ne_zero h1, cpow_def_of_ne_zero hz,
    ← exp_add, log_ofReal_mul hr hz, ofReal_log hr.le, add_mul]

/-- `c_k (2iy)^{-k} = -(i/2) y^{-k}`. -/
lemma ck_mul (k : ℝ) {y : ℝ} (hy : 0 < y) :
    ck k * (((2 * y : ℝ) : ℂ) * I) ^ (-(k : ℂ)) = -(I / 2) * ((y ^ (-k) : ℝ) : ℂ) := by
  have h0 : (2 * I : ℂ) ≠ 0 := by simp
  have h1 : ((2 * y : ℝ) : ℂ) * I = (y : ℂ) * (2 * I) := by push_cast; ring
  rw [h1, ofReal_mul_cpow hy h0, ck, mul_left_comm, ← cpow_add _ _ h0]
  have h2 : (k : ℂ) - 1 + -(k : ℂ) = -1 := by ring
  rw [h2, cpow_neg_one, ofReal_cpow hy.le, ofReal_neg, mul_comm]
  congr 1
  rw [mul_inv, inv_I]
  ring

lemma hasFDerivAt_eichler {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    HasFDerivAt (eichler k g)
      ((ck k * (conj (g τ) * (((2 * τ.im : ℝ) : ℂ) * I) ^ (-(k : ℂ)))) •
          (conjCLE : ℂ →L[ℝ] ℂ) +
        (ck k * (-(k : ℂ) * rayInt (form (k + 1) g τ) (-conj τ))) •
          ContinuousLinearMap.id ℝ ℂ) τ := by
  refine ((hasFDerivAt_ray_form h hτ).const_mul (ck k)).congr_fderiv ?_
  rw [smul_add, smul_smul, smul_smul]

/-- Equation (14): `∂g*/∂τ̄ = c_k conj(g(τ)) (2iy)^{-k}`. -/
theorem dbar_eichler {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    dbar (eichler k g) τ = ck k * conj (g τ) * (2 * I * τ.im) ^ (-(k : ℂ)) := by
  rw [(wirtinger (hasFDerivAt_eichler h hτ)).1, mul_assoc]
  congr 3
  push_cast; ring

/-- `∂g*/∂τ = -k c_k ∫_{-τ̄}^{i∞} conj(g(-z̄)) (z+τ)^{-k-1} dz`. -/
theorem dtau_eichler {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    dtau (eichler k g) τ = -k * ck k * rayInt (form (k + 1) g τ) (-conj τ) := by
  rw [(wirtinger (hasFDerivAt_eichler h hτ)).2]
  ring

lemma dbar_eichler' {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    dbar (eichler k g) τ = -(I / 2) * ((τ.im ^ (-k) : ℝ) : ℂ) * conj (g τ) := by
  rw [(wirtinger (hasFDerivAt_eichler h hτ)).1, mul_left_comm, ck_mul k hτ]
  ring

lemma contDiffOn_of_holo {g : ℂ → ℂ} (h : DifferentiableOn ℂ g upperHalfPlaneSet) (n : ℕ∞) :
    ContDiffOn ℝ n g upperHalfPlaneSet :=
  (h.contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ

/-- The Eichler integral is a smooth function on the upper half-plane. -/
theorem contDiffOn_eichler {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (eichler k g) upperHalfPlaneSet := by
  have key : ∀ (n : ℕ) (k : ℝ), ShadowDecay k g →
      ContDiffOn ℝ n (fun τ => rayInt (form k g τ) (-conj τ)) upperHalfPlaneSet := by
    intro n
    induction n with
    | zero =>
      intro k h
      exact contDiffOn_zero.2 fun τ hτ =>
        (hasFDerivAt_ray_form h hτ).continuousAt.continuousWithinAt
    | succ n ih =>
      intro k h
      push_cast
      rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_upperHalfPlaneSet]
      refine ⟨fun τ hτ => (hasFDerivAt_ray_form h hτ).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have h1 : ContDiffOn ℝ n (fun τ : ℂ => (((2 * τ.im : ℝ) : ℂ) * I) ^ (-(k : ℂ)))
          upperHalfPlaneSet := by
        have h3 : ContDiffOn ℝ n (fun τ : ℂ => (2 * τ.im) ^ (-k)) upperHalfPlaneSet :=
          ContDiffOn.rpow_const_of_ne (contDiffOn_const.mul imCLM.contDiff.contDiffOn)
            fun τ hτ => (mul_pos two_pos hτ).ne'
        refine ((ofRealCLM.contDiff.comp_contDiffOn h3).mul
          (contDiffOn_const (c := I ^ (-(k : ℂ))))).congr fun τ hτ => ?_
        have h4 : 0 < 2 * τ.im := mul_pos two_pos hτ
        rw [ofReal_mul_cpow h4 I_ne_zero, ← ofReal_neg, ← ofReal_cpow h4.le]
        rfl
      have h2 : ContDiffOn ℝ n (fun τ : ℂ => conj (g τ)) upperHalfPlaneSet :=
        (conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn (mod_cast contDiffOn_of_holo h.holo n)
      refine ContDiffOn.congr ?_ fun τ hτ => (hasFDerivAt_ray_form h hτ).fderiv
      exact ((h2.mul h1).smul contDiffOn_const).add
        ((contDiffOn_const.mul (ih (k + 1) (h.mono (by linarith)))).smul contDiffOn_const)
  exact contDiffOn_infty.2 fun n => contDiffOn_const.mul (key n k h)

/-- The completion of a holomorphic function is smooth on the upper half-plane. -/
theorem contDiffOn_completion {k : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (h : ShadowDecay k g) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (completion k f g) upperHalfPlaneSet :=
  (contDiffOn_of_holo hf ⊤).add (contDiffOn_eichler h)

lemma dbar_completion {k : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    dbar (completion k f g) τ = dbar (eichler k g) τ := by
  have h1 := hf.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
  have h2 : dbar (completion k f g) τ = dbar f τ + dbar (eichler k g) τ :=
    dbar_add (h1.restrictScalars ℝ) (hasFDerivAt_eichler h hτ).differentiableAt
  rw [h2, dbar_of_differentiableAt h1, zero_add]

/-- **Theorem 3.8** for the Eichler integral: `ξ_k(g*) = -g`. -/
theorem xi_eichler {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k (eichler k g) τ = -g τ := by
  rw [xi, dbar_eichler' h hτ]
  simp only [map_mul, map_neg, map_div₀, conj_I, map_ofNat, conj_ofReal, conj_conj]
  have h1 : ((τ.im ^ k : ℝ) : ℂ) * ((τ.im ^ (-k) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.rpow_add hτ]; simp
  have h2 : I * I = -1 := I_mul_I
  linear_combination (I * I * g τ) * h1 + g τ * h2

/-- **Theorem 3.8.** `ξ_k(F̂) = ξ_k(g*) = -g` for the completion `F̂ = f + g*`. -/
theorem xi_completion {k : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k (completion k f g) τ = xi k (eichler k g) τ ∧ xi k (completion k f g) τ = -g τ := by
  have h1 : xi k (completion k f g) τ = xi k (eichler k g) τ := by
    rw [xi, dbar_completion hf h hτ, xi]
  exact ⟨h1, h1.trans (xi_eichler h hτ)⟩

/-- **Remark 3.3.** With Zagier's constant `(i/2)^{k-1}` in place of `c_k` the operator `ξ_k` gives
`-4^{1-k} g`. -/
theorem xi_zagier {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k (fun τ => (I / 2) ^ ((k : ℂ) - 1) * rayInt (form k g τ) (-conj τ)) τ =
      -((4 ^ (1 - k) : ℝ) : ℂ) * g τ := by
  have h1 : (I / 2 : ℂ) = ((1 / 4 : ℝ) : ℂ) * (2 * I) := by push_cast; ring
  have h2 : (I / 2 : ℂ) ^ ((k : ℂ) - 1) = ((4 ^ (1 - k) : ℝ) : ℂ) * ck k := by
    rw [h1, ofReal_mul_cpow (by norm_num) (by simp), ck]
    congr 1
    have h3 : (k : ℂ) - 1 = ((k - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h3, ← ofReal_cpow (by norm_num)]
    congr 1
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  have h3 : (fun τ => (I / 2 : ℂ) ^ ((k : ℂ) - 1) * rayInt (form k g τ) (-conj τ)) =
      fun τ => ((4 ^ (1 - k) : ℝ) : ℂ) * eichler k g τ := by
    funext w; rw [h2, eichler, mul_assoc]
  rw [h3, xi, dbar_const_mul _ (hasFDerivAt_eichler h hτ).differentiableAt, map_mul, conj_ofReal,
    mul_left_comm]
  have h4 := xi_eichler h hτ
  rw [xi] at h4
  rw [h4]; ring

/-- **Remark 3.3.** The constant `conj((i/4π)^{k-1})` of the implementation has modulus
`(4π)^{1-k}`. -/
theorem norm_implementation_constant (k : ℝ) :
    ‖conj ((I / (4 * Real.pi)) ^ ((k : ℂ) - 1))‖ = (4 * Real.pi) ^ (1 - k) := by
  have hp := Real.pi_pos
  have h3 : (k : ℂ) - 1 = ((k - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [RCLike.norm_conj, h3, norm_cpow_real, norm_div, norm_I]
  have h4 : ‖(4 * (Real.pi : ℂ))‖ = 4 * Real.pi := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hp.le]; norm_num
  rw [h4, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1; ring

/-- `ξ_k F` depends only on the values of `F` near the point. -/
lemma xi_congr (k : ℝ) {F G : ℂ → ℂ} {τ : ℂ} (h : F =ᶠ[𝓝 τ] G) : xi k F τ = xi k G τ := by
  rw [xi, dbar_congr h, xi]

/-- `ξ_k` of a holomorphic function is zero. -/
lemma xi_holo (k : ℝ) {F : ℂ → ℂ} {τ : ℂ} (h : DifferentiableAt ℂ F τ) : xi k F τ = 0 := by
  rw [xi, dbar_of_differentiableAt h, map_zero, mul_zero]

/-- **Theorem 3.6.** The completion is harmonic: `Δ_k F̂ = 0`. -/
theorem laplacian_completion {k : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) : laplacian k (completion k f g) τ = 0 := by
  have h1 : ContDiffAt ℝ 2 (completion k f g) τ :=
    ((contDiffOn_completion hf h).contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)).of_le
      (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  have h2 : xi k (completion k f g) =ᶠ[𝓝 τ] fun w => -g w := by
    filter_upwards [eventually_im_pos hτ] with w hw using (xi_completion hf h hw).2
  rw [laplacian_eq_xi_xi k hτ h1, xi_congr _ h2, xi_holo, neg_zero]
  exact (h.holo.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)).neg

end ContextShadow
