/-
"The Substrate" (paper 06 of the shadow series), used in Section 3.2: the derivatives
`∂ = ½(∂_x - i ∂_y)` and `∂̄ = ½(∂_x + i ∂_y)`.

The file has the rules for `∂` and `∂̄` that the computations with the weight-`k` Laplacian need:
products, inner functions that are holomorphic, conjugates of holomorphic functions, and
`∂∂̄ = ∂̄∂ = ¼(∂_x² + ∂_y²)`.

A function on the upper half-plane is written as a function `ℂ → ℂ` of which only the values on
`{Im τ > 0}` matter. The derivatives are real derivatives, since `f` need not be holomorphic.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination

namespace Substrate

open Complex Filter Topology ComplexConjugate

/-- The upper half-plane as an open subset of `ℂ`. -/
def halfPlane : Set ℂ := {τ | 0 < τ.im}

lemma isOpen_halfPlane : IsOpen halfPlane := isOpen_lt continuous_const continuous_im

/-! ### The derivatives `∂` and `∂̄` -/

/-- `∂f / ∂x`. -/
noncomputable def dx (f : ℂ → ℂ) (τ : ℂ) : ℂ := fderiv ℝ f τ 1

/-- `∂f / ∂y`. -/
noncomputable def dy (f : ℂ → ℂ) (τ : ℂ) : ℂ := fderiv ℝ f τ I

/-- `∂f = ½ (∂_x - i ∂_y) f`. -/
noncomputable def wd (f : ℂ → ℂ) (τ : ℂ) : ℂ := (dx f τ - I * dy f τ) / 2

/-- `∂̄f = ½ (∂_x + i ∂_y) f`. -/
noncomputable def wdb (f : ℂ → ℂ) (τ : ℂ) : ℂ := (dx f τ + I * dy f τ) / 2

/-- The real-linear map `v ↦ p v + q v̄`. -/
noncomputable def W (p q : ℂ) : ℂ →L[ℝ] ℂ :=
  p • (1 : ℂ →L[ℝ] ℂ) + q • (conjCLE : ℂ →L[ℝ] ℂ)

@[simp] lemma W_apply (p q v : ℂ) : W p q v = p * v + q * conj v := by simp [W]

/-- `f` is differentiable at `τ` with `∂f = p` and `∂̄f = q`. -/
def HasW (f : ℂ → ℂ) (p q τ : ℂ) : Prop := HasFDerivAt f (W p q) τ

lemma clm_ext {L M : ℂ →L[ℝ] ℂ} (h1 : L 1 = M 1) (h2 : L I = M I) : L = M := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h3 : v = v.re • (1 : ℂ) + v.im • I := by simp
  rw [h3, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

namespace HasW

variable {f g : ℂ → ℂ} {p q r s τ : ℂ}

lemma wd_eq (h : HasW f p q τ) : wd f τ = p := by
  rw [wd, dx, dy, HasFDerivAt.fderiv h, W_apply, W_apply, map_one, conj_I]
  linear_combination (-(p - q) / 2) * I_sq

lemma wdb_eq (h : HasW f p q τ) : wdb f τ = q := by
  rw [wdb, dx, dy, HasFDerivAt.fderiv h, W_apply, W_apply, map_one, conj_I]
  linear_combination ((p - q) / 2) * I_sq

lemma of_differentiableAt (h : DifferentiableAt ℝ f τ) : HasW f (wd f τ) (wdb f τ) τ := by
  have h1 : W (wd f τ) (wdb f τ) = fderiv ℝ f τ := by
    refine clm_ext ?_ ?_
    · rw [W_apply, wd, wdb, dx, dy, map_one conj]; ring
    · rw [W_apply, wd, wdb, dx, dy, conj_I]
      linear_combination (-(fderiv ℝ f τ) I) * I_sq
  rw [HasW, h1]
  exact h.hasFDerivAt

lemma congr (h : HasW f p q τ) (hg : g =ᶠ[𝓝 τ] f) : HasW g p q τ :=
  HasFDerivAt.congr_of_eventuallyEq h hg

lemma congr_val {p' q' : ℂ} (h : HasW f p q τ) (hp : p = p') (hq : q = q') : HasW f p' q' τ := by
  subst hp hq; exact h

lemma add (hf : HasW f p q τ) (hg : HasW g r s τ) :
    HasW (fun z => f z + g z) (p + r) (q + s) τ := by
  refine (HasFDerivAt.add hf hg).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [add_apply, W_apply]; ring

lemma mul (hf : HasW f p q τ) (hg : HasW g r s τ) :
    HasW (fun z => f z * g z) (p * g τ + f τ * r) (q * g τ + f τ * s) τ := by
  refine (HasFDerivAt.mul hf hg).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [add_apply, smul_apply, W_apply, smul_eq_mul]
  ring

lemma const (c τ : ℂ) : HasW (fun _ => c) 0 0 τ := by
  refine (hasFDerivAt_const c τ).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp

/-- A holomorphic function has `∂̄f = 0`. -/
lemma of_hasDerivAt (h : HasDerivAt f p τ) : HasW f p 0 τ := by
  refine h.complexToReal_fderiv.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp

/-- The conjugate of a holomorphic function has `∂f = 0`. -/
lemma conj_of_hasDerivAt (h : HasDerivAt f p τ) : HasW (fun z => conj (f z)) 0 (conj p) τ := by
  refine ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp τ h.complexToReal_fderiv).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp

/-- The chain rule for a holomorphic inner function. -/
lemma comp_holo (hf : HasW f p q (g τ)) (hg : HasDerivAt g r τ) :
    HasW (fun z => f (g z)) (p * r) (q * conj r) τ := by
  refine (HasFDerivAt.comp τ hf hg.complexToReal_fderiv).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp only [ContinuousLinearMap.comp_apply, W_apply, smul_apply,
    one_apply_eq_self, smul_eq_mul, map_mul]
  ring

end HasW

lemma wd_congr {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[𝓝 τ] g) : wd f τ = wd g τ := by
  rw [wd, wd, dx, dx, dy, dy, h.fderiv_eq]

lemma wdb_congr {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[𝓝 τ] g) : wdb f τ = wdb g τ := by
  rw [wdb, wdb, dx, dx, dy, dy, h.fderiv_eq]

section second

variable {f : ℂ → ℂ} {τ : ℂ}

lemma hasFDerivAt_apply (h : ContDiffAt ℝ 2 f τ) (v : ℂ) :
    HasFDerivAt (fun z => fderiv ℝ f z v) ((fderiv ℝ (fderiv ℝ f) τ).flip v) τ := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) τ :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (h1.hasFDerivAt.clm_apply (hasFDerivAt_const v τ)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun w => by simp

lemma hasFDerivAt_wdb (h : ContDiffAt ℝ 2 f τ) :
    HasFDerivAt (wdb f) ((2⁻¹ : ℂ) • (fderiv ℝ (dx f) τ + I • fderiv ℝ (dy f) τ)) τ := by
  have h1 : DifferentiableAt ℝ (dx f) τ := (hasFDerivAt_apply h 1).differentiableAt
  have h2 : DifferentiableAt ℝ (dy f) τ := (hasFDerivAt_apply h I).differentiableAt
  refine HasFDerivAt.congr_of_eventuallyEq
    ((h1.hasFDerivAt.add (h2.hasFDerivAt.const_smul I)).const_smul (2⁻¹ : ℂ))
    (.of_forall fun z => ?_)
  simp only [wdb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma hasFDerivAt_wd (h : ContDiffAt ℝ 2 f τ) :
    HasFDerivAt (wd f) ((2⁻¹ : ℂ) • (fderiv ℝ (dx f) τ - I • fderiv ℝ (dy f) τ)) τ := by
  have h1 : DifferentiableAt ℝ (dx f) τ := (hasFDerivAt_apply h 1).differentiableAt
  have h2 : DifferentiableAt ℝ (dy f) τ := (hasFDerivAt_apply h I).differentiableAt
  refine HasFDerivAt.congr_of_eventuallyEq
    ((h1.hasFDerivAt.sub (h2.hasFDerivAt.const_smul I)).const_smul (2⁻¹ : ℂ))
    (.of_forall fun z => ?_)
  simp only [wd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma second_symm (h : ContDiffAt ℝ 2 f τ) : dx (dy f) τ = dy (dx f) τ := by
  have h1 : IsSymmSndFDerivAt ℝ f τ := h.isSymmSndFDerivAt (by simp)
  have h2 := h1 1 I
  rw [dx, dy, show dy f = fun z => fderiv ℝ f z I from rfl,
    show dx f = fun z => fderiv ℝ f z 1 from rfl, (hasFDerivAt_apply h I).fderiv,
    (hasFDerivAt_apply h 1).fderiv]
  exact h2

/-- `∂∂̄ = ∂̄∂ = ¼ (∂_x² + ∂_y²)`. -/
lemma wd_wdb (h : ContDiffAt ℝ 2 f τ) :
    wd (wdb f) τ = (dx (dx f) τ + dy (dy f) τ) / 4 ∧
      wdb (wd f) τ = (dx (dx f) τ + dy (dy f) τ) / 4 := by
  have hs := second_symm h
  constructor
  · rw [wd, dx, dy, (hasFDerivAt_wdb h).fderiv]
    change (2⁻¹ * (dx (dx f) τ + I * dx (dy f) τ) -
      I * (2⁻¹ * (dy (dx f) τ + I * dy (dy f) τ))) / 2 = _
    rw [hs]
    linear_combination (-(dy (dy f) τ) / 4) * I_sq
  · rw [wdb, dx, dy, (hasFDerivAt_wd h).fderiv]
    change (2⁻¹ * (dx (dx f) τ - I * dx (dy f) τ) +
      I * (2⁻¹ * (dy (dx f) τ - I * dy (dy f) τ))) / 2 = _
    rw [hs]
    linear_combination (-(dy (dy f) τ) / 4) * I_sq

lemma wd_wdb_comm (h : ContDiffAt ℝ 2 f τ) : wd (wdb f) τ = wdb (wd f) τ :=
  (wd_wdb h).1.trans (wd_wdb h).2.symm

/-- For `f` with two continuous derivatives, `∂̄f` is differentiable. -/
lemma hasW_wdb (h : ContDiffAt ℝ 2 f τ) : HasW (wdb f) (wd (wdb f) τ) (wdb (wdb f) τ) τ :=
  .of_differentiableAt (hasFDerivAt_wdb h).differentiableAt

/-- For `f` with two continuous derivatives, `∂f` is differentiable. -/
lemma hasW_wd (h : ContDiffAt ℝ 2 f τ) : HasW (wd f) (wd (wd f) τ) (wdb (wd f) τ) τ :=
  .of_differentiableAt (hasFDerivAt_wd h).differentiableAt

lemma hasW_self (h : ContDiffAt ℝ 2 f τ) : HasW f (wd f τ) (wdb f τ) τ :=
  .of_differentiableAt (h.differentiableAt (by norm_num))

end second

end Substrate
