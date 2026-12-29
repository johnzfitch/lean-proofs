/-
"The Shadow Line", Proposition 1.1: the weighted Laplacian of the hypersurface `M_r ⊂ ℂHⁿ(-4)` on
height functions.

The Laplacian of a metric in coordinates is `(1/√g) ∑ᵢ ∂ᵢ(√g ∑ⱼ gⁱʲ ∂ⱼ f)` (`lap`). For the induced
metric of `M_r` and a function `φ(t)`, `t = log y`, this is `sech² r (φ'' - (2n-1) φ')`
(`lap_height`). The weight `y^{k+2n-2}` adds `(k+2n-2) sech² r φ'`, and the sum is `-sech² r L_k f`
(`height_operator`). For `k = 2 - 2n` the weight is `1` (`height_operator_unweighted`, the remark
after the proposition).
-/
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import RecencyOperator.Liouville
import ShadowLine.InducedMetric

namespace ShadowLine

open Matrix RecencyOperator Filter Topology

/-! ### The Laplacian in coordinates -/

section Lap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The partial derivative in the direction of the coordinate `i`. -/
noncomputable def pd (i : ι) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := fderiv ℝ F x (Pi.single i 1)

/-- The Laplace–Beltrami operator of the metric with the matrix `G` in coordinates:
`(1/√g) ∑ᵢ ∂ᵢ(√g ∑ⱼ gⁱʲ ∂ⱼ F)`. -/
noncomputable def lap (G : (ι → ℝ) → Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  (√(G x).det)⁻¹ * ∑ i, pd i (fun x => √(G x).det * ∑ j, (G x)⁻¹ i j * pd j F x) x

/-- The product `⟨∇F, ∇H⟩` of the gradients in coordinates: `∑ gⁱʲ ∂ᵢF ∂ⱼH`. -/
noncomputable def gradInner (G : (ι → ℝ) → Matrix ι ι ℝ) (F H : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, pd i F x * ∑ j, (G x)⁻¹ i j * pd j H x

/-- The Laplacian weighted by `w`: `ΔF + ⟨∇ log w, ∇F⟩`. -/
noncomputable def wlap (G : (ι → ℝ) → Matrix ι ι ℝ) (w F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  lap G F x + gradInner G (fun x => Real.log (w x)) F x

omit [Fintype ι] in
/-- A function of one coordinate. -/
lemma pd_comp [Finite ι] {φ : ℝ → ℝ} {φ' : ℝ} {x : ι → ℝ} (i₀ : ι) (h : HasDerivAt φ φ' (x i₀))
    (i : ι) : pd i (fun x => φ (x i₀)) x = if i = i₀ then φ' else 0 := by
  have := Fintype.ofFinite ι
  have h1 : HasFDerivAt (fun x : ι → ℝ => φ (x i₀))
      (φ' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i₀) x :=
    h.comp_hasFDerivAt x (hasFDerivAt_apply i₀ x)
  rw [pd, h1.fderiv]
  simp [Pi.single_apply, eq_comm]

omit [Fintype ι] in
/-- If a function does not depend on a coordinate, the partial derivative is zero. -/
lemma pd_eq_zero [Finite ι] {F : (ι → ℝ) → ℝ} {i : ι} {x : ι → ℝ}
    (h : ∀ s : ℝ, F (x + s • Pi.single i 1) = F x) : pd i F x = 0 := by
  have := Fintype.ofFinite ι
  rw [pd]
  by_cases hd : DifferentiableAt ℝ F x
  · rw [← DifferentiableAt.lineDeriv_eq_fderiv hd, lineDeriv]
    simp only [h, deriv_const]
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

end Lap

/-! ### Height functions on `M_r` -/

variable {m : ℕ}

lemma sqrt_det (r : ℝ) (x : Idx m → ℝ) :
    √(pullMetric (param r) x).det = Real.cosh r * Real.exp (-x none) ^ (2 * (m + 2) - 1) := by
  have := Real.cosh_pos r
  rw [pullMetric_param, det_metric, Real.sqrt_sq (by positivity)]

/-- The gradient of a height function. -/
lemma grad_height {r : ℝ} {φ : ℝ → ℝ} {φ' : ℝ} {x : Idx m → ℝ} (h : HasDerivAt φ φ' (x none))
    (i : Idx m) : ∑ j, (pullMetric (param r) x)⁻¹ i j * pd j (fun x => φ (x none)) x =
      (Real.cosh r ^ 2)⁻¹ * ((if i = none then 1 else 0) +
        if i = some none then omg r x none else 0) * φ' := by
  rw [Finset.sum_eq_single none, pd_comp none h, ite_eq_left rfl, pullMetric_param, inv_metric]
  · intro j _ hj
    rw [pd_comp none h, ite_eq_right hj, mul_zero]
  · simp

/-- **Proposition 1.1**, `|∇t|² = sech² r` on `M_r`. -/
theorem norm_grad_height (r : ℝ) (x : Idx m → ℝ) :
    gradInner (pullMetric (param r)) (fun x => x none) (fun x => x none) x =
      (Real.cosh r ^ 2)⁻¹ := by
  rw [gradInner]
  simp_rw [grad_height (φ := fun t => t) (hasDerivAt_id' _), pd_comp none (hasDerivAt_id' _)]
  simp

/-- **Proposition 1.1**, the Laplacian of `M_r` on functions of `t = log y`:
`Δ_{M_r} f = sech² r (f'' - (2n-1) f')`. Here `n = m + 2`, and `φ` is twice differentiable at
`t`. -/
theorem lap_height {r : ℝ} {φ φ' : ℝ → ℝ} {φ'' : ℝ} {x : Idx m → ℝ}
    (h : ∀ᶠ t in 𝓝 (x none), HasDerivAt φ (φ' t) t) (h' : HasDerivAt φ' φ'' (x none)) :
    lap (pullMetric (param r)) (fun x => φ (x none)) x =
      (Real.cosh r ^ 2)⁻¹ * (φ'' - (2 * (m + 2) - 1) * φ' (x none)) := by
  have hc := Real.cosh_pos r
  have hE := Real.exp_pos (-x none)
  set N := 2 * (m + 2) - 1 with hN
  have hNR : (N : ℝ) = 2 * (m + 2) - 1 := by rw [hN, Nat.cast_sub (by omega)]; push_cast; ring
  have hcont : Tendsto (fun x : Idx m → ℝ => x none) (𝓝 x) (𝓝 (x none)) :=
    (continuous_apply _).tendsto x
  -- the vector field `√g ∇f` near `x`
  have h1 : ∀ i : Idx m, (fun x => √(pullMetric (param r) x).det *
      ∑ j, (pullMetric (param r) x)⁻¹ i j * pd j (fun x => φ (x none)) x) =ᶠ[𝓝 x]
        fun x => Real.cosh r * Real.exp (-x none) ^ N * ((Real.cosh r ^ 2)⁻¹ *
          ((if i = none then 1 else 0) + if i = some none then omg r x none else 0) *
            φ' (x none)) := fun i => by
    filter_upwards [hcont.eventually h] with z hz
    rw [grad_height hz, sqrt_det]
  have h2 : ∀ i : Idx m, pd i (fun x => √(pullMetric (param r) x).det *
      ∑ j, (pullMetric (param r) x)⁻¹ i j * pd j (fun x => φ (x none)) x) x =
        if i = none then Real.cosh r * (Real.cosh r ^ 2)⁻¹ * Real.exp (-x none) ^ N *
          (φ'' - N * φ' (x none)) else 0 := fun i => by
    rw [pd, (h1 i).fderiv_eq]
    match i with
    | none =>
      have h3 : HasDerivAt (fun t => Real.cosh r * (Real.cosh r ^ 2)⁻¹ * (Real.exp (-t) ^ N * φ' t))
          (Real.cosh r * (Real.cosh r ^ 2)⁻¹ *
            (Real.exp (-x none) ^ N * (φ'' - N * φ' (x none)))) (x none) := by
        have h4 : HasDerivAt (fun t : ℝ => Real.exp (-t) ^ N) (-(N * Real.exp (-x none) ^ N))
            (x none) := by
          have h5 := ((hasDerivAt_neg (x none)).exp).pow N
          refine h5.congr_deriv ?_
          obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨2 * m + 2, by omega⟩
          rw [hM, Nat.add_sub_cancel, pow_succ]; ring
        refine ((h4.mul h').const_mul _).congr_deriv ?_
        ring
      have h6 := pd_comp none h3 none
      simp only [ite_true] at h6 ⊢
      rw [pd] at h6
      rw [← mul_assoc] at h6
      rw [← h6]
      congr 2
      funext z
      simp; ring
    | some none =>
      refine pd_eq_zero fun s => ?_
      simp [omg]
    | some (some j) =>
      refine pd_eq_zero fun s => ?_
      simp
  rw [lap, sqrt_det, ← hN]
  simp_rw [h2]
  rw [Finset.sum_ite_eq' Finset.univ none, ite_eq_left (Finset.mem_univ _), hNR]
  have : Real.exp (-x none) ^ N ≠ 0 := (pow_pos hE N).ne'
  field_simp

/-- **Proposition 1.1**: for a function `f` of `y` alone, `-Δ_{k,r} f = sech² r · L_k f` on `M_r`,
where `Δ_{k,r}` is the Laplacian of `M_r` weighted by `y^{k+2n-2}`, `n = m + 2`, and
`L_k f = -y^{2-k} (y^k f')'`. The point of `M_r` has the coordinates `x`, and `y = e^{x none}`; `f'`
is the derivative of `f` near this value and is differentiable there. -/
theorem height_operator (k r : ℝ) {f f' : ℝ → ℝ} {x : Idx m → ℝ}
    (hf : ∀ᶠ y in 𝓝 (Real.exp (x none)), HasDerivAt f (f' y) y)
    (hf' : DifferentiableAt ℝ f' (Real.exp (x none))) :
    -wlap (pullMetric (param r)) (fun x => Real.exp (x none) ^ (k + 2 * (m + 2 : ℕ) - 2))
      (fun x => f (Real.exp (x none))) x =
        (Real.cosh r ^ 2)⁻¹ * recencyOp k f' (Real.exp (x none)) := by
  have hy := Real.exp_pos (x none)
  have hcont : Tendsto Real.exp (𝓝 (x none)) (𝓝 (Real.exp (x none))) :=
    Real.continuous_exp.tendsto _
  have h1 : ∀ᶠ t in 𝓝 (x none), HasDerivAt (fun t => f (Real.exp t))
      (f' (Real.exp t) * Real.exp t) t := by
    filter_upwards [hcont.eventually hf] with t ht
    exact ht.comp t (Real.hasDerivAt_exp t)
  have h2 : HasDerivAt (fun t => f' (Real.exp t) * Real.exp t)
      (deriv f' (Real.exp (x none)) * Real.exp (x none) * Real.exp (x none) +
        f' (Real.exp (x none)) * Real.exp (x none)) (x none) :=
    (hf'.hasDerivAt.comp _ (Real.hasDerivAt_exp _)).mul (Real.hasDerivAt_exp _)
  have h3 : (fun x : Idx m → ℝ => Real.log (Real.exp (x none) ^ (k + 2 * (m + 2 : ℕ) - 2))) =
      fun x => (k + 2 * (m + 2 : ℕ) - 2) * x none := by
    funext x; rw [Real.log_rpow (Real.exp_pos _), Real.log_exp]
  have h4 : HasDerivAt (fun t : ℝ => (k + 2 * (m + 2 : ℕ) - 2) * t)
      ((k + 2 * (m + 2 : ℕ) - 2) * 1) (x none) := (hasDerivAt_id' _).const_mul _
  have h5 : deriv (fun z => z ^ k * f' z) (Real.exp (x none)) =
      k * Real.exp (x none) ^ (k - 1) * f' (Real.exp (x none)) +
        Real.exp (x none) ^ k * deriv f' (Real.exp (x none)) :=
    ((Real.hasDerivAt_rpow_const (.inl hy.ne')).mul hf'.hasDerivAt).deriv
  rw [wlap, lap_height (φ := fun t => f (Real.exp t)) h1 h2, h3, gradInner]
  simp_rw [grad_height (φ := fun t => f (Real.exp t)) h1.self_of_nhds, pd_comp none h4]
  rw [recencyOp, h5]
  have e1 : Real.exp (x none) ^ (2 - k) * Real.exp (x none) ^ (k - 1) = Real.exp (x none) := by
    rw [← Real.rpow_add hy]; norm_num
  have e2 : Real.exp (x none) ^ (2 - k) * Real.exp (x none) ^ k = Real.exp (x none) ^ 2 := by
    rw [← Real.rpow_add hy, ← Real.rpow_natCast]; norm_num
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast
  simp
  linear_combination (Real.cosh r ^ 2)⁻¹ * k * f' (Real.exp (x none)) * e1 +
    (Real.cosh r ^ 2)⁻¹ * deriv f' (Real.exp (x none)) * e2

/-- The remark after Proposition 1.1: for `k = 2 - 2n` no weight is needed, `L_{2-2n}` is the height
part of the Laplacian of `M_r`. -/
theorem height_operator_unweighted (r : ℝ) {f f' : ℝ → ℝ} {x : Idx m → ℝ}
    (hf : ∀ᶠ y in 𝓝 (Real.exp (x none)), HasDerivAt f (f' y) y)
    (hf' : DifferentiableAt ℝ f' (Real.exp (x none))) :
    -lap (pullMetric (param r)) (fun x => f (Real.exp (x none))) x =
      (Real.cosh r ^ 2)⁻¹ * recencyOp (2 - 2 * (m + 2 : ℕ)) f' (Real.exp (x none)) := by
  rw [← height_operator (2 - 2 * (m + 2 : ℕ)) r hf hf', wlap, gradInner]
  have h1 : (fun x : Idx m → ℝ => Real.log (Real.exp (x none) ^
      ((2 : ℝ) - 2 * (m + 2 : ℕ) + 2 * (m + 2 : ℕ) - 2))) =
        fun x => (fun _ : ℝ => (0 : ℝ)) (x none) := by
    funext x; simp
  rw [h1]
  simp_rw [pd_comp none (hasDerivAt_const _ (0 : ℝ))]
  simp

end ShadowLine
