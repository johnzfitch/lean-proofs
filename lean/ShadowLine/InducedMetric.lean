/-
"The Shadow Line", Proposition 1.1: the metric that `ℂHⁿ(-4)` induces on the hypersurface `M_r`.

`M_r` has the coordinates `t, v, η` and `ξⱼ, ηⱼ` for `1 ≤ j ≤ n - 2` (`param`, `param_mem`,
`exists_param`), together `2n - 1` real numbers. In these coordinates the induced metric is
`cosh² r dt² + e^{-2t}(dη² + ∑ (dξⱼ² + dηⱼ²)) + e^{-4t}(dv - ω)²` with a one-form `ω`
(`pullMetric_param`). From this formula one reads off the determinant `cosh² r e^{-2(2n-1)t}`
(`det_metric`) and the gradient of `t` (`inv_metric`).

The paper gets the same quantities from the left-invariant metric of the group that acts on `M_r`;
the coordinates replace the formula for the Laplacian of a left-invariant metric.
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import ShadowLine.Equidistant

namespace ShadowLine

open Complex ComplexConjugate Matrix

/-! ### The induced metric of a parametrized submanifold -/

section Pull

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the metric that `ℂHⁿ(-4)` induces by the map `F` in the coordinates `x`: the
products of the partial derivatives of `F`. -/
noncomputable def pullMetric (F : (ι → ℝ) → Fin (n + 1) → ℂ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  of fun i j => cmet (F x) (fderiv ℝ F x (Pi.single i 1)) (fderiv ℝ F x (Pi.single j 1))

lemma cmet_comm (z w w' : Fin (n + 1) → ℂ) : cmet z w w' = cmet z w' w := by
  rw [cmet, cmet, ← form_conj, conj_re]

lemma cmet_add_right (z w a b : Fin (n + 1) → ℂ) :
    cmet z w (a + b) = cmet z w a + cmet z w b := by
  have : hor z (a + b) = hor z a + hor z b := by
    rw [hor, hor, hor, form_add_right]; module
  rw [cmet, this, form_add_right, add_re]; rfl

lemma cmet_smul_right (z w a : Fin (n + 1) → ℂ) (c : ℝ) :
    cmet z w (c • a) = c * cmet z w a := by
  have h1 : c • a = (c : ℂ) • a := by ext i; simp
  have : hor z ((c : ℂ) • a) = (c : ℂ) • hor z a := by
    rw [hor, hor, form_smul_right]; module
  rw [h1, cmet, this, form_smul_right, re_ofReal_mul]; rfl

/-- The metric as a bilinear map over `ℝ`. -/
noncomputable def cmetB (z : Fin (n + 1) → ℂ) :
    (Fin (n + 1) → ℂ) →ₗ[ℝ] (Fin (n + 1) → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (cmet z)
    (fun a b c => by rw [cmet_comm, cmet_add_right, cmet_comm z c, cmet_comm z c])
    (fun c a b => by rw [cmet_comm, cmet_smul_right, cmet_comm z b, smul_eq_mul])
    (fun a b c => cmet_add_right z a b c) (fun c a b => by rw [cmet_smul_right, smul_eq_mul])

/-- The quadratic form of the induced metric is the squared length of the image vector. -/
lemma pullMetric_quad (F : (ι → ℝ) → Fin (n + 1) → ℂ) (x ξ : ι → ℝ) :
    ξ ⬝ᵥ pullMetric F x *ᵥ ξ = cmet (F x) (fderiv ℝ F x ξ) (fderiv ℝ F x ξ) := by
  have h1 : fderiv ℝ F x ξ = ∑ i, ξ i • fderiv ℝ F x (Pi.single i 1) := by
    have h0 : ξ = ∑ i, ξ i • (Pi.single i 1 : ι → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h0, map_sum]
    simp only [map_smul]
  have h2 : cmet (F x) (fderiv ℝ F x ξ) (fderiv ℝ F x ξ) =
      cmetB (F x) (fderiv ℝ F x ξ) (fderiv ℝ F x ξ) := rfl
  rw [h2, h1]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dotProduct,
    mulVec, pullMetric, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ = ξ i * (ξ j * cmet (F x) _ _)
  rw [cmet_comm]; ring

omit [Fintype ι] in
lemma pullMetric_symm (F : (ι → ℝ) → Fin (n + 1) → ℂ) (x : ι → ℝ) (i j : ι) :
    pullMetric F x i j = pullMetric F x j i := cmet_comm _ _ _

omit [DecidableEq ι] in
/-- A symmetric matrix is determined by its quadratic form. -/
lemma eq_of_quad {A B : Matrix ι ι ℝ} (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (h : ∀ ξ : ι → ℝ, ξ ⬝ᵥ A *ᵥ ξ = ξ ⬝ᵥ B *ᵥ ξ) : A = B := by
  classical
  have h1 : ∀ (M : Matrix ι ι ℝ) i j, (Pi.single i 1 : ι → ℝ) ⬝ᵥ M *ᵥ Pi.single j 1 = M i j :=
    fun M i j => by simp
  ext i j
  have h2 := h (Pi.single i 1 + Pi.single j 1)
  have h3 := h (Pi.single i 1)
  have h4 := h (Pi.single j 1)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, h1] at h2 h3 h4
  linarith [hA i j, hB i j]

end Pull

/-! ### Coordinates of `M_r` -/

/-- The index set of the `2n - 1` coordinates of `M_r`, `n = m + 2`. The first one is `t = log y`,
the second one the central coordinate `v`, the third one `η = Im ζ₀`; the others are the real and
the imaginary parts of `ζ₁, …, ζ_m`. -/
abbrev Idx (m : ℕ) := Option (Option (Option (Fin m × Fin 2)))

lemma card_Idx (m : ℕ) : Fintype.card (Idx m) = 2 * (m + 2) - 1 := by
  simp only [Idx, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega

variable {m : ℕ}

/-- The vector `ζ` of the point of `M_r` with the coordinates `x`. -/
noncomputable def zeta (r : ℝ) (x : Idx m → ℝ) : Fin (m + 1) → ℂ :=
  Fin.cons (((Real.exp (x none) * Real.sinh r : ℝ) : ℂ) + x (some (some none)) * I)
    fun j => (x (some (some (some (j, 0)))) : ℂ) + x (some (some (some (j, 1)))) * I

/-- The point of `M_r` with the coordinates `x`. -/
noncomputable def param (r : ℝ) (x : Idx m → ℝ) : Fin (m + 2 + 1) → ℂ :=
  lift (x none) (zeta r x) (x (some none))

lemma param_mem (r : ℝ) (x : Idx m → ℝ) : param r x ∈ Mr m r :=
  ⟨1, _, _, _, norm_one, (one_smul _ _).symm, by
    rw [zeta, Fin.cons_zero, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]⟩

/-- The coordinates of the point of `M_r` that is given by `t, ζ, v`. -/
def coordsOf (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) : Idx m → ℝ
  | none => t
  | some none => v
  | some (some none) => (ζ 0).im
  | some (some (some (j, k))) => if k = 0 then (ζ j.succ).re else (ζ j.succ).im

/-- `param` reaches all points of `M_r`, each of them once. -/
theorem exists_param {r : ℝ} {z : Fin (m + 2 + 1) → ℂ} (hz : z ∈ Mr m r) :
    ∃! x : Idx m → ℝ, ∃ c : ℂ, ‖c‖ = 1 ∧ z = c • param r x := by
  obtain ⟨c, t, ζ, v, hc, rfl, hr⟩ := hz
  refine ⟨coordsOf t ζ v, ⟨c, hc, ?_⟩, ?_⟩
  · rw [param]; congr 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [zeta, coordsOf, Fin.cons_zero, ← hr]; exact (re_add_im _).symm
    · simp only [zeta, coordsOf, Fin.cons_succ]; exact (re_add_im _).symm
  · rintro x ⟨c', hc', h⟩
    obtain ⟨rfl, rfl, rfl⟩ := coords_unique hc hc' h
    funext i
    match i with
    | none => rfl
    | some none => rfl
    | some (some none) => simp [zeta, coordsOf]
    | some (some (some (j, k))) => fin_cases k <;> simp [zeta, coordsOf]

/-! ### The formula for the metric -/

/-- The coefficients of the one-form `ω = Im ⟨ζ, dζ⟩` on `M_r`. -/
noncomputable def omg (r : ℝ) (x : Idx m → ℝ) : Idx m → ℝ
  | none => -(x (some (some none)) * (Real.exp (x none) * Real.sinh r))
  | some none => 0
  | some (some none) => Real.exp (x none) * Real.sinh r
  | some (some (some (j, k))) =>
    if k = 0 then -x (some (some (some (j, 1)))) else x (some (some (some (j, 0))))

/-- The squared lengths of the orthogonal frame that is dual to `dt, dv - ω, dη, dξⱼ, dηⱼ`. -/
noncomputable def dgl (r : ℝ) (x : Idx m → ℝ) : Idx m → ℝ
  | none => Real.cosh r ^ 2
  | some none => Real.exp (-x none) ^ 4
  | some (some _) => Real.exp (-x none) ^ 2

/-- The matrix that replaces `dv` by `dv - ω`. -/
noncomputable def shr (r : ℝ) (x : Idx m → ℝ) : Matrix (Idx m) (Idx m) ℝ :=
  1 - vecMulVec (Pi.single (some none) 1) (omg r x)

/-- The matrix of `cosh² r dt² + e^{-2t}(dη² + ∑ (dξⱼ² + dηⱼ²)) + e^{-4t}(dv - ω)²`. -/
noncomputable def metric (r : ℝ) (x : Idx m → ℝ) : Matrix (Idx m) (Idx m) ℝ :=
  (shr r x)ᵀ * diagonal (dgl r x) * shr r x

lemma shr_mulVec (r : ℝ) (x ξ : Idx m → ℝ) (i : Idx m) :
    (shr r x *ᵥ ξ) i = ξ i - (if i = some none then omg r x ⬝ᵥ ξ else 0) := by
  rw [shr, sub_mulVec, one_mulVec, Pi.sub_apply, vecMulVec_mulVec]
  congr 1
  by_cases h : i = some none
  · subst h; simp
  · simp [h]

lemma metric_symm (r : ℝ) (x : Idx m → ℝ) (i j : Idx m) : metric r x i j = metric r x j i := by
  have h : (metric r x)ᵀ = metric r x := by
    rw [metric, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, mul_assoc]
  conv_lhs => rw [← h]
  rfl

lemma metric_quad (r : ℝ) (x ξ : Idx m → ℝ) : ξ ⬝ᵥ metric r x *ᵥ ξ =
    Real.cosh r ^ 2 * ξ none ^ 2 +
      Real.exp (-x none) ^ 4 * (ξ (some none) - omg r x ⬝ᵥ ξ) ^ 2 +
      Real.exp (-x none) ^ 2 * (ξ (some (some none)) ^ 2 +
        ∑ j : Fin m, (ξ (some (some (some (j, 0)))) ^ 2 + ξ (some (some (some (j, 1)))) ^ 2)) := by
  rw [metric, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hp := shr_mulVec r x ξ
  generalize omg r x ⬝ᵥ ξ = w at hp ⊢
  generalize shr r x *ᵥ ξ = p at hp ⊢
  have h1 : ∀ j : Fin m, p (some (some (some (j, 0)))) * (Real.exp (-x none) ^ 2 *
        p (some (some (some (j, 0))))) + p (some (some (some (j, 1)))) *
          (Real.exp (-x none) ^ 2 * p (some (some (some (j, 1))))) =
      Real.exp (-x none) ^ 2 *
        (ξ (some (some (some (j, 0)))) ^ 2 + ξ (some (some (some (j, 1)))) ^ 2) := fun j => by
    rw [hp, hp]; simp; ring
  simp only [dotProduct, mulVec_diagonal, Fintype.sum_option, Fintype.sum_prod_type,
    Fin.sum_univ_two, dgl, h1, ← Finset.mul_sum]
  rw [hp, hp, hp]
  simp; ring

/-- The determinant of the induced metric is `cosh² r e^{-2(2n-1)t}`. -/
theorem det_metric (r : ℝ) (x : Idx m → ℝ) :
    (metric r x).det = (Real.cosh r * Real.exp (-x none) ^ (2 * (m + 2) - 1)) ^ 2 := by
  have h1 : (shr r x).det = 1 := by
    rw [shr, vecMulVec_eq Unit, det_one_sub_mul_comm, det_unique]
    simp [mul_apply, omg]
  have h2 : ∏ j : Option (Fin m × Fin 2), dgl r x (some (some j)) =
      (Real.exp (-x none) ^ 2) ^ (m * 2 + 1) := by
    simp only [dgl, Finset.prod_const, Finset.card_univ, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin]
  rw [metric, det_mul, det_mul, det_transpose, h1, det_diagonal, Fintype.prod_option,
    Fintype.prod_option, h2, show 2 * (m + 2) - 1 = 2 * m + 3 by omega]
  simp only [dgl]
  ring

/-- The column of the inverse matrix that belongs to `t`: the gradient of `t` on `M_r` is
`sech² r (∂_t + ω(∂_t) ∂_v)`. -/
theorem inv_metric (r : ℝ) (x : Idx m → ℝ) (i : Idx m) : (metric r x)⁻¹ i none =
    (Real.cosh r ^ 2)⁻¹ * ((if i = none then 1 else 0) +
      if i = some none then omg r x none else 0) := by
  have hc := Real.cosh_pos r
  have hdet : IsUnit (metric r x).det := by
    rw [det_metric]
    exact (pow_pos (mul_pos hc (pow_pos (Real.exp_pos _) _)) 2).ne'.isUnit
  set c : Idx m → ℝ := fun i => (Real.cosh r ^ 2)⁻¹ * ((if i = none then 1 else 0) +
      if i = some none then omg r x none else 0) with hcdef
  have h1 : shr r x *ᵥ c = Pi.single none (Real.cosh r ^ 2)⁻¹ := by
    have h2 : omg r x ⬝ᵥ c = (Real.cosh r ^ 2)⁻¹ * omg r x none := by
      simp [dotProduct, hcdef, Fintype.sum_option, omg, mul_comm]
    funext i
    rw [shr_mulVec, h2]
    match i with
    | none => simp [hcdef]
    | some none => simp [hcdef]
    | some (some j) => simp [hcdef]
  have h3 : metric r x *ᵥ c = Pi.single none 1 := by
    rw [metric, ← mulVec_mulVec, h1, ← mulVec_mulVec]
    have h4 : diagonal (dgl r x) *ᵥ Pi.single none (Real.cosh r ^ 2)⁻¹ =
        (Pi.single none 1 : Idx m → ℝ) := by
      funext i
      rw [mulVec_diagonal]
      match i with
      | none => simp [dgl, hc.ne']
      | some j => simp
    rw [h4]
    funext i
    rw [mulVec_single_one, col_apply, transpose_apply, shr, Matrix.sub_apply, vecMulVec_apply]
    simp [one_apply, Pi.single_apply, eq_comm]
  have h5 : c = (metric r x)⁻¹ *ᵥ Pi.single none 1 := by
    rw [← h3, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have h6 := congrFun h5 i
  rw [mulVec_single_one] at h6
  exact h6.symm

/-! ### The induced metric -/

lemma nsq_cons (a b : ℝ) (c d : Fin m → ℝ) :
    nsq (Fin.cons ((a : ℂ) + b * I) fun j => (c j : ℂ) + d j * I : Fin (m + 1) → ℂ) =
      a ^ 2 + b ^ 2 + ∑ j, (c j ^ 2 + d j ^ 2) := by
  simp only [nsq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← normSq_eq_norm_sq,
    normSq_add_mul_I]

lemma im_hip_cons (a b a' b' : ℝ) (c d c' d' : Fin m → ℝ) :
    (hip (Fin.cons ((a : ℂ) + b * I) fun j => (c j : ℂ) + d j * I : Fin (m + 1) → ℂ)
      (Fin.cons ((a' : ℂ) + b' * I) fun j => (c' j : ℂ) + d' j * I)).im =
        a * b' - b * a' + ∑ j, (c j * d' j - d j * c' j) := by
  simp only [hip, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_im, im_sum]
  congr 1
  · simp; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp; ring

lemma differentiable_param (r : ℝ) : Differentiable ℝ (param (m := m) r) := by
  have hre : ∀ {f : (Idx m → ℝ) → ℝ}, Differentiable ℝ f →
      Differentiable ℝ fun x => (f x : ℂ) := fun hf => ofRealCLM.differentiable.comp hf
  have hz : ∀ i, Differentiable ℝ fun x : Idx m → ℝ => zeta r x i := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [zeta, Fin.cons_zero]
      exact (hre (by fun_prop)).add ((hre (by fun_prop)).mul_const I)
    · simp only [zeta, Fin.cons_succ]
      exact (hre (by fun_prop)).add ((hre (by fun_prop)).mul_const I)
  have hu : Differentiable ℝ fun x : Idx m → ℝ => ucoord (x none) (zeta r x) (x (some none)) := by
    simp only [ucoord, zeta, nsq_cons]
    exact (hre (by fun_prop)).add ((hre (by fun_prop)).mul_const I)
  have he : Differentiable ℝ fun x : Idx m → ℝ => (Real.exp (-x none) : ℂ) := hre (by fun_prop)
  refine differentiable_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  · simp only [param, lift, siegel, Pi.smul_apply, Fin.cons_zero, smul_eq_mul, div_eq_mul_inv]
    exact he.mul ((hu.add_const 1).mul_const _)
  · simp only [param, lift, siegel, Pi.smul_apply, Fin.cons_zero, Fin.cons_succ, smul_eq_mul,
      div_eq_mul_inv]
    exact he.mul ((hu.sub_const 1).mul_const _)
  · simp only [param, lift, siegel, Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
    exact he.mul (hz j)

/-- **Proposition 1.1**, the induced metric of `M_r` in the coordinates of `param`. -/
theorem pullMetric_param (r : ℝ) (x : Idx m → ℝ) : pullMetric (param r) x = metric r x := by
  refine eq_of_quad (pullMetric_symm _ x) (metric_symm r x) fun ξ => ?_
  rw [pullMetric_quad, metric_quad]
  -- the derivative in the direction `ξ` along the line `x + sξ`
  have hl : ∀ i : Idx m, HasDerivAt (fun s : ℝ => (x + s • ξ) i) (ξ i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ i)).const_add (x i)
  set ζ' : Fin (m + 1) → ℂ := Fin.cons
    (((Real.exp (x none) * ξ none * Real.sinh r : ℝ) : ℂ) + ξ (some (some none)) * I)
    fun j => (ξ (some (some (some (j, 0)))) : ℂ) + ξ (some (some (some (j, 1)))) * I with hζ'
  have hz : HasDerivAt (fun s : ℝ => zeta r (x + s • ξ)) ζ' 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [zeta, hζ', Fin.cons_zero]
      have h1 := ((hl none).exp.mul_const (Real.sinh r)).ofReal_comp.fun_add
        ((hl (some (some none))).ofReal_comp.mul_const I)
      rw [zero_smul, add_zero] at h1
      exact h1
    · simp only [zeta, hζ', Fin.cons_succ]
      exact (hl _).ofReal_comp.add ((hl _).ofReal_comp.mul_const I)
  obtain ⟨L, hL, h1⟩ := cmet_lift (hl none) hz (hl (some none))
  have hline : HasDerivAt (fun s : ℝ => x + s • ξ) ξ 0 := hasDerivAt_pi.2 hl
  have hd : HasDerivAt (fun s : ℝ => param r (x + s • ξ)) (fderiv ℝ (param r) x ξ) 0 := by
    have h2 := (differentiable_param r (x + (0 : ℝ) • ξ)).hasFDerivAt.comp_hasDerivAt 0 hline
    rw [zero_smul, add_zero] at h2
    exact h2
  have h3 : fderiv ℝ (param r) x ξ = L := hd.unique hL
  rw [zero_smul, add_zero] at h1
  have h4 : omg r x ⬝ᵥ ξ = (hip (zeta r x) ζ').im := by
    rw [zeta, hζ', im_hip_cons]
    simp [dotProduct, omg, Fintype.sum_option, Fintype.sum_prod_type, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    ring
  have hE := exp_neg_mul (x none)
  rw [h3, param, h1, h4, hζ', nsq_cons, Real.cosh_sq]
  linear_combination (Real.sinh r ^ 2 * ξ none ^ 2 * (Real.exp (-x none) * Real.exp (x none) + 1)) *
    hE

end ShadowLine
