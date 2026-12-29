/-
"Spectral Foundations of the Bridge Theorem" (supplement to "The Measure Deformation Bridge"),
Remarks 2.3 and 3.1: the relations between the Maass operators `R_k` and `L_k` of Remark 3.1.

For functions that are twice continuously differentiable:

* `maass_commutator`: `R_{k-2} L_k - L_{k+2} R_k = k`.
* `maass_casimir`: `-(k² + 2 R_{k-2} L_k + 2 L_{k+2} R_k)/4` is the Laplacian of weight `k`,
  `-y²(∂_x² + ∂_y²) + iky ∂_x`, written with `∂/∂τ` and `∂/∂τ̄`.

These are the relations `[R, L] = H` and `λ = -(H² + 2RL + 2LR)/4` that `norm_lowering_sq` assumes,
with `H = k` in weight `k`. So the theorem there is about the operators of the paper, in the
paper's normalization.
-/
import MeasureDeformation.Intertwiners
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace MeasureDeformation

open Complex Filter Topology
open scoped ComplexConjugate

variable {F G : ℂ → ℂ} {a b a' b' τ : ℂ}

lemma HasW.add (h : HasW F a b τ) (h' : HasW G a' b' τ) :
    HasW (fun z => F z + G z) (a + a') (b + b') τ := by
  refine (HasFDerivAt.add h h').congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change (a * conj v + b * v) + (a' * conj v + b' * v) = (a + a') * conj v + (b + b') * v
  ring

lemma hasW_const (c τ : ℂ) : HasW (fun _ => c) 0 0 τ := hasW_of_hasDerivAt (hasDerivAt_const τ c)

lemma hasW_sub_conj (τ : ℂ) : HasW (fun z => z - conj z) (-1) 1 τ := by
  refine ((hasFDerivAt_id (𝕜 := ℝ) τ).sub
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change v - conj v = -1 * conj v + 1 * v
  ring

section

variable (hF : ContDiffAt ℝ 2 F τ)

include hF

lemma differentiableAt_fderiv : DifferentiableAt ℝ (fderiv ℝ F) τ :=
  (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

lemma hasFDerivAt_dtau : HasFDerivAt (dtau F)
    ((2 : ℂ)⁻¹ • (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ F) τ)) -
      I • ((ContinuousLinearMap.apply ℝ ℂ I).comp (fderiv ℝ (fderiv ℝ F) τ)))) τ := by
  have h := (differentiableAt_fderiv hF).hasFDerivAt
  have h1 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp τ h
  have h2 := (ContinuousLinearMap.apply ℝ ℂ I).hasFDerivAt.comp τ h
  refine ((h1.sub (h2.const_smul I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
    (.of_forall fun z => ?_)
  change (fderiv ℝ F z 1 - I * fderiv ℝ F z I) / 2 =
    (2 : ℂ)⁻¹ * (fderiv ℝ F z 1 - I * fderiv ℝ F z I)
  ring

lemma hasFDerivAt_dbar : HasFDerivAt (dbar F)
    ((2 : ℂ)⁻¹ • (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ F) τ)) +
      I • ((ContinuousLinearMap.apply ℝ ℂ I).comp (fderiv ℝ (fderiv ℝ F) τ)))) τ := by
  have h := (differentiableAt_fderiv hF).hasFDerivAt
  have h1 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp τ h
  have h2 := (ContinuousLinearMap.apply ℝ ℂ I).hasFDerivAt.comp τ h
  refine ((h1.add (h2.const_smul I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
    (.of_forall fun z => ?_)
  change (fderiv ℝ F z 1 + I * fderiv ℝ F z I) / 2 =
    (2 : ℂ)⁻¹ * (fderiv ℝ F z 1 + I * fderiv ℝ F z I)
  ring

/-- `∂/∂τ` and `∂/∂τ̄` commute on `C²` functions, and `4 ∂²/∂τ∂τ̄ = ∂_x² + ∂_y²`. -/
lemma dtau_dbar : dtau (dbar F) τ = dbar (dtau F) τ ∧
    dtau (dbar F) τ = (fderiv ℝ (fderiv ℝ F) τ 1 1 + fderiv ℝ (fderiv ℝ F) τ I I) / 4 := by
  have hs := hF.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) 1 I
  have h1 : dtau (dbar F) τ =
      ((2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ F) τ 1 1 + I * fderiv ℝ (fderiv ℝ F) τ 1 I) -
        I * ((2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ F) τ I 1 + I * fderiv ℝ (fderiv ℝ F) τ I I))) / 2 := by
    rw [dtau, (hasFDerivAt_dbar hF).fderiv]; rfl
  have h2 : dbar (dtau F) τ =
      ((2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ F) τ 1 1 - I * fderiv ℝ (fderiv ℝ F) τ 1 I) +
        I * ((2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ F) τ I 1 - I * fderiv ℝ (fderiv ℝ F) τ I I))) / 2 := by
    rw [dbar, (hasFDerivAt_dtau hF).fderiv]; rfl
  rw [h1, h2, hs]
  constructor
  · ring
  · linear_combination (-(fderiv ℝ (fderiv ℝ F) τ I I) / 4) * I_sq

lemma lower_raise (k : ℝ) : lower (k + 2) (raise k F) τ =
    -(τ - conj τ) ^ 2 * dtau (dbar F) τ - k / 2 * (τ - conj τ) * (dtau F τ + dbar F τ) -
      k * (k + 2) / 4 * F τ := by
  have hd : DifferentiableAt ℝ F τ := hF.differentiableAt two_ne_zero
  have h1 := hasW_of_differentiableAt (hasFDerivAt_dtau hF).differentiableAt
  have h2 := ((hasW_sub_conj τ).mul h1).add
    ((hasW_const (k / 2 : ℂ) τ).mul (hasW_of_differentiableAt hd))
  have h3 : dbar (raise k F) τ = _ := h2.dbar
  rw [lower, h3, raise, ← (dtau_dbar hF).1]
  push_cast; ring

lemma raise_lower (k : ℝ) : raise (k - 2) (lower k F) τ =
    -(τ - conj τ) ^ 2 * dtau (dbar F) τ - k / 2 * (τ - conj τ) * (dtau F τ + dbar F τ) -
      k * (k - 2) / 4 * F τ := by
  have hd : DifferentiableAt ℝ F τ := hF.differentiableAt two_ne_zero
  have h1 := hasW_of_differentiableAt (hasFDerivAt_dbar hF).differentiableAt
  have h2 := ((hasW_const (-1) τ).mul ((hasW_sub_conj τ).mul h1)).add
    ((hasW_const (-(k / 2) : ℂ) τ).mul (hasW_of_differentiableAt hd))
  have h3 := (h2.congr (G := lower k F) (.of_forall fun z => by rw [lower]; ring) rfl rfl).dtau
  rw [raise, h3, lower]
  push_cast; ring

/-- **The commutator of the Maass operators**: `R_{k-2} L_k - L_{k+2} R_k = k`. -/
theorem maass_commutator (k : ℝ) :
    raise (k - 2) (lower k F) τ - lower (k + 2) (raise k F) τ = k * F τ := by
  rw [lower_raise hF, raise_lower hF]; ring

/-- **The Casimir operator of the Maass operators** is the Laplacian of weight `k`: with
`τ - τ̄ = 2iy`, `4 ∂²/∂τ∂τ̄ = ∂_x² + ∂_y²` and `∂/∂τ + ∂/∂τ̄ = ∂_x` the right side is
`-y²(∂_x² + ∂_y²)F + iky ∂_x F`. -/
theorem maass_casimir (k : ℝ) :
    -((k ^ 2 * F τ + 2 * raise (k - 2) (lower k F) τ + 2 * lower (k + 2) (raise k F) τ) / 4) =
      -τ.im ^ 2 * (fderiv ℝ (fderiv ℝ F) τ 1 1 + fderiv ℝ (fderiv ℝ F) τ I I) +
        I * k * τ.im * fderiv ℝ F τ 1 := by
  have h : dtau F τ + dbar F τ = fderiv ℝ F τ 1 := by rw [dtau, dbar]; ring
  rw [lower_raise hF, raise_lower hF, h, (dtau_dbar hF).2, sub_conj_eq]
  linear_combination ((τ.im : ℂ) ^ 2 *
    (fderiv ℝ (fderiv ℝ F) τ 1 1 + fderiv ℝ (fderiv ℝ F) τ I I)) * I_sq

end

end MeasureDeformation
