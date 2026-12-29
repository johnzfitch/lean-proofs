/-
"The Shadow Line", Lemma 3.1: the shape operator of the hypersurfaces `M_r` and of the horosphere in
`ℂHⁿ(-4)`, `n = m + 2`.

The paper quotes the lemma from Berndt and from Maeda and Tanabe. Here the unit normal field `N` of
`M_r` is given by a formula (`nMr`), and its covariant derivative is computed (`dNormal_Mr`).
Results: `∇_{JN} N = 2 tanh r JN - sech² r JA`, where `A` is the unit vector field in the direction
of the ideal point `p_∞`, so no point of `M_r` is a Hopf point (`Mr_not_hopf`); the mean curvature
is `2n tanh r` (`meanCurv_Mr`), so only `HR = M_0` is minimal (`minimal_iff`); the horosphere is a
Hopf hypersurface with the principal curvatures `1` and `2` (`dNormal_horo`, `horo_hopf`). For
`n = 1` every regular curve is a Hopf hypersurface (`hopf_of_dim_one`), so `n ≥ 2` is needed.

The covariant derivative is the one of `ShadowLine/Helix.lean`, the horizontal part of the
derivative, with a term for lifts that are not horizontal (`covLift`, `covLift_smul`).
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import ShadowLine.InducedMetric

namespace ShadowLine

open Complex ComplexConjugate Matrix

variable {n m : ℕ}

/-! ### Hypersurfaces -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma hor_add (z a b : Fin (n + 1) → ℂ) : hor z (a + b) = hor z a + hor z b := by
  rw [hor, hor, hor, form_add_right]; module

lemma hor_smul (z a : Fin (n + 1) → ℂ) (c : ℂ) : hor z (c • a) = c • hor z a := by
  rw [hor, hor, form_smul_right]; module

lemma hor_of_form {z a : Fin (n + 1) → ℂ} (h : form z a = 0) : hor z a = a := by
  rw [hor, h, zero_smul, add_zero]

/-- The covariant derivative of a vector field along a curve of `ℂHⁿ`. The curve has the lift `γ`
with `γ = z` and `γ' = z'` at the point, the field has the lift `X` with the derivative `X'`. If the
lift is horizontal, `form z z' = 0`, this is the horizontal part of `X'`, as in Lemma 2.1. The other
term makes the formula independent of the lift (`covLift_smul`). -/
noncomputable def covLift (z z' X X' : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  hor z (X' + form z z' • X)

/-- The covariant derivative does not depend on the lift: if the lifts are multiplied by a function
`c` with `|c| = 1`, the result is multiplied by `c`. -/
theorem covLift_smul {γ X : ℝ → Fin (n + 1) → ℂ} {γ' X' : Fin (n + 1) → ℂ} {c : ℝ → ℂ} {c' : ℂ}
    {s : ℝ} (hγ : HasDerivAt γ γ' s) (hX : HasDerivAt X X' s) (hc : HasDerivAt c c' s)
    (h1 : form (γ s) (γ s) = -1) (h2 : ∀ s, ‖c s‖ = 1) : ∃ γ'' X'',
      HasDerivAt (fun s => c s • γ s) γ'' s ∧ HasDerivAt (fun s => c s • X s) X'' s ∧
      covLift (c s • γ s) γ'' (c s • X s) X'' = c s • covLift (γ s) γ' (X s) X' := by
  refine ⟨_, _, hc.smul hγ, hc.smul hX, ?_⟩
  have hcc : c s * conj (c s) = 1 := by rw [mul_conj', h2]; simp
  have hh : ∀ w, hor (c s • γ s) w = hor (γ s) w := fun w => by
    rw [hor, hor, form_smul_left, smul_smul, mul_right_comm, mul_comm (conj (c s)), hcc, one_mul]
  have hf : form (c s • γ s) (c s • γ' + c' • γ s) = form (γ s) γ' - conj (c s) * c' := by
    rw [form_smul_left, form_add_right, form_smul_right, form_smul_right, h1]
    linear_combination form (γ s) γ' * hcc
  rw [covLift, covLift, hh, hf, ← hor_smul]
  congr 1
  have h3 : (conj (c s) * c') • c s • X s = c' • X s := by
    rw [smul_smul]; congr 1; linear_combination c' * hcc
  rw [sub_smul, h3]; module

/-- `N` is a unit normal field of the hypersurface with the parametrization `F`: at each point it is
a horizontal vector of length 1 that is orthogonal to the tangent vectors. -/
structure IsUnitNormal (F N : E → Fin (n + 1) → ℂ) : Prop where
  horizontal : ∀ x, form (F x) (N x) = 0
  unit : ∀ x, form (N x) (N x) = 1
  normal : ∀ x ξ, (form (N x) (hor (F x) (fderiv ℝ F x ξ))).re = 0

/-- The covariant derivative of the unit normal field in the direction of the coordinate vector `ξ`.
It is `-A`, for the shape operator `A` with respect to `N`. -/
noncomputable def dNormal (F N : E → Fin (n + 1) → ℂ) (x ξ : E) : Fin (n + 1) → ℂ :=
  covLift (F x) (fderiv ℝ F x ξ) (N x) (fderiv ℝ N x ξ)

/-- The hypersurface is a Hopf hypersurface at the point `x`: the tangent vector `JN` is an
eigenvector of the shape operator. -/
def IsHopfAt (F N : E → Fin (n + 1) → ℂ) (x : E) : Prop :=
  ∃ (l : ℝ) (ξ : E), hor (F x) (fderiv ℝ F x ξ) = I • N x ∧
    dNormal F N x ξ = (l : ℂ) • I • N x

end General

/-- The mean curvature with respect to `N`: the trace of `X ↦ ∇_X N`, computed with the matrix of
the induced metric and the matrix of the second fundamental form. -/
noncomputable def meanCurv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F N : (ι → ℝ) → Fin (n + 1) → ℂ) (x : ι → ℝ) : ℝ :=
  trace ((pullMetric F x)⁻¹ *
    of fun i j => cmet (F x) (dNormal F N x (Pi.single i 1)) (fderiv ℝ F x (Pi.single j 1)))

/-! ### The lift and its derivatives -/

/-- The vector of the coordinate `ζ₀`. -/
noncomputable def eVec : Fin (m + 2 + 1) → ℂ := siegel 0 (Pi.single 0 1) 0

lemma hip_single_left (a : Fin (m + 1) → ℂ) : hip (Pi.single 0 1) a = a 0 := by
  simp only [hip, Pi.single_apply]
  rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

lemma form_eVec (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) :
    form eVec (lift t ζ v) = Real.exp (-t) * ζ 0 := by
  rw [eVec, lift, form_smul_right, form_siegel, hip_single_left]; simp

lemma form_eVec_self : form (eVec : Fin (m + 2 + 1) → ℂ) eVec = 1 := by
  rw [eVec, form_siegel, hip_single_left]; simp

lemma form_eVec_pInf : form (eVec : Fin (m + 2 + 1) → ℂ) pInf = 0 := by
  rw [eVec, pInf, form_siegel, hip_single_left]; simp

lemma hasDerivAt_form_const (w : Fin (n + 1) → ℂ) {γ : ℝ → Fin (n + 1) → ℂ}
    {γ' : Fin (n + 1) → ℂ} {s : ℝ} (h : HasDerivAt γ γ' s) :
    HasDerivAt (fun s => form w (γ s)) (form w γ') s := by
  have := hasDerivAt_form (hasDerivAt_const s w) h
  refine this.congr_deriv ?_
  simp [form]

/-- The derivative `L` of the lift along a curve: its products with the lift, with `p_∞` and with
`e`. -/
lemma hasDerivAt_lift {t v : ℝ → ℝ} {ζ : ℝ → Fin (m + 1) → ℂ} {t' v' : ℝ} {ζ' : Fin (m + 1) → ℂ}
    {s : ℝ} (ht : HasDerivAt t t' s) (hζ : HasDerivAt ζ ζ' s) (hv : HasDerivAt v v' s) :
    ∃ L, HasDerivAt (fun s => lift (t s) (ζ s) (v s)) L s ∧
      form (lift (t s) (ζ s) (v s)) L =
        ((Real.exp (-t s) ^ 2 * ((hip (ζ s) ζ').im - v') : ℝ) : ℂ) * I ∧
      form pInf L = ((Real.exp (-t s) * t' : ℝ) : ℂ) ∧
      form eVec L = Real.exp (-t s) * (ζ' 0 - t' * ζ s 0) := by
  set z := lift (t s) (ζ s) (v s) with hz
  have h1 : HasDerivAt (fun s => (Real.exp (-t s) : ℂ)) ((Real.exp (-t s) * -t' : ℝ) : ℂ) s :=
    ht.neg.exp.ofReal_comp
  have hu : HasDerivAt (fun s => ucoord (t s) (ζ s) (v s))
      ((((hip (ζ s) ζ').re + Real.exp (t s) ^ 2 * t' : ℝ) : ℂ) + v' * I) s := by
    refine (((((hasDerivAt_nsq hζ).add (ht.exp.pow 2)).div_const 2).ofReal_comp).add
      (hv.ofReal_comp.mul_const I)).congr_deriv ?_
    congr 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hL : HasDerivAt (fun s => lift (t s) (ζ s) (v s)) _ s :=
    h1.smul (hasDerivAt_siegel hu hζ (hasDerivAt_const s 1))
  refine ⟨_, hL, ?_, ?_, ?_⟩
  · have hEe : (Real.exp (-t s) : ℂ) * Real.exp (t s) = 1 := by exact_mod_cast exp_neg_mul (t s)
    have h2 : form z (siegel (ucoord (t s) (ζ s) (v s)) (ζ s) 1) = -(Real.exp (t s) : ℂ) := by
      have h3 : form z z = -1 := lift_point _ _ _
      have h4 : form z z = Real.exp (-t s) *
          form z (siegel (ucoord (t s) (ζ s) (v s)) (ζ s) 1) := by
        rw [← form_smul_right]; rfl
      rw [h3] at h4
      linear_combination (-Real.exp (t s) : ℂ) * h4 -
        form z (siegel (ucoord (t s) (ζ s) (v s)) (ζ s) 1) * hEe
    have h5 := re_add_im (hip (ζ s) ζ')
    rw [form_add_right, form_smul_right, form_smul_right, h2, hz, lift, form_smul_left, form_siegel,
      conj_ofReal, map_one]
    push_cast at hEe h5 ⊢
    linear_combination (exp (-t s) ^ 2 : ℂ) * h5 * (-1) +
      (-t' * exp (-t s) * exp (t s) : ℂ) * hEe
  · exact (hasDerivAt_form_const pInf hL).unique (by
      simp only [form_pInf]
      exact (h1.neg).congr_deriv (by push_cast; ring))
  · refine (hasDerivAt_form_const eVec hL).unique ?_
    simp only [form_eVec]
    exact (h1.mul (hasDerivAt_pi.1 hζ 0)).congr_deriv (by push_cast; ring)

/-! ### The shape operator of `M_r` -/

/-- The unit vector field `A` in the direction of the ideal point `p_∞`. It is the gradient of the
coordinate `t` of `ℂHⁿ`, at a point `z` with this coordinate. -/
noncomputable def vA (t : ℝ) (z : Fin (m + 2 + 1) → ℂ) : Fin (m + 2 + 1) → ℂ :=
  (Real.exp t : ℂ) • hor z pInf

/-- The unit normal field of `M_r`. -/
noncomputable def nMr (r : ℝ) (x : Idx m → ℝ) : Fin (m + 2 + 1) → ℂ :=
  ((Real.cosh r)⁻¹ : ℂ) • (eVec + (Real.sinh r : ℂ) • param r x - (x (some (some none)) * I) • pInf)

lemma form_lift_eVec (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) :
    form (lift t ζ v) eVec = Real.exp (-t) * conj (ζ 0) := by
  rw [← form_conj, form_eVec, map_mul, conj_ofReal]

lemma form_lift_pInf (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) :
    form (lift t ζ v) pInf = -(Real.exp (-t) : ℂ) := by
  rw [← form_conj, form_pInf, map_neg, conj_ofReal]

lemma param_point (r : ℝ) (x : Idx m → ℝ) : form (param r x) (param r x) = -1 := lift_point _ _ _

lemma zeta_zero (r : ℝ) (x : Idx m → ℝ) :
    zeta r x 0 = (Real.exp (x none) * Real.sinh r : ℝ) + x (some (some none)) * I := by
  rw [zeta, Fin.cons_zero]

/-- The number `ω(ξ)`, the product of the tangent vector of `ξ` and the vector `-JA`. -/
noncomputable def omv (r : ℝ) (x ξ : Idx m → ℝ) : ℝ :=
  Real.exp (-x none) ^ 2 * (omg r x ⬝ᵥ ξ - ξ (some none))

lemma hasDerivAt_line (x ξ : Idx m → ℝ) (i : Idx m) :
    HasDerivAt (fun s : ℝ => (x + s • ξ) i) (ξ i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ i)).const_add (x i)

/-- The products of the tangent vector of `M_r` in the direction `ξ`. -/
lemma param_deriv (r : ℝ) (x ξ : Idx m → ℝ) :
    form (param r x) (fderiv ℝ (param r) x ξ) = (omv r x ξ : ℂ) * I ∧
      form pInf (fderiv ℝ (param r) x ξ) = ((Real.exp (-x none) * ξ none : ℝ) : ℂ) ∧
      form eVec (fderiv ℝ (param r) x ξ) = ((Real.exp (-x none) *
        (ξ (some (some none)) - ξ none * x (some (some none))) : ℝ) : ℂ) * I := by
  have hl := hasDerivAt_line x ξ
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
  obtain ⟨L, hL, h1, h2, h3⟩ := hasDerivAt_lift (hl none) hz (hl (some none))
  have hline : HasDerivAt (fun s : ℝ => x + s • ξ) ξ 0 := hasDerivAt_pi.2 hl
  have hd : HasDerivAt (fun s : ℝ => param r (x + s • ξ)) (fderiv ℝ (param r) x ξ) 0 := by
    have h2 := (differentiable_param r (x + (0 : ℝ) • ξ)).hasFDerivAt.comp_hasDerivAt 0 hline
    rw [zero_smul, add_zero] at h2
    exact h2
  rw [zero_smul, add_zero] at h1 h2 h3
  have h4 : (hip (zeta r x) ζ').im = omg r x ⬝ᵥ ξ := by
    rw [zeta, hζ', im_hip_cons]
    simp [dotProduct, omg, Fintype.sum_option, Fintype.sum_prod_type, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    ring
  have hE : (Real.exp (-x none) : ℂ) * Real.exp (x none) = 1 := by
    exact_mod_cast exp_neg_mul (x none)
  rw [hd.unique hL]
  refine ⟨by rw [param, h1, h4]; rfl, h2, ?_⟩
  rw [h3, zeta_zero, hζ', Fin.cons_zero]
  push_cast; ring

lemma form_pInf_param (r : ℝ) (x : Idx m → ℝ) :
    form pInf (param r x) = -(Real.exp (-x none) : ℂ) := form_pInf _ _ _

lemma form_param_pInf (r : ℝ) (x : Idx m → ℝ) :
    form (param r x) pInf = -(Real.exp (-x none) : ℂ) := form_lift_pInf _ _ _

lemma form_eVec_param (r : ℝ) (x : Idx m → ℝ) : form eVec (param r x) =
    Real.sinh r + (Real.exp (-x none) * x (some (some none)) : ℝ) * I := by
  have hE : (Real.exp (-x none) : ℂ) * Real.exp (x none) = 1 := by
    exact_mod_cast exp_neg_mul (x none)
  rw [param, form_eVec, zeta_zero]
  push_cast at hE ⊢
  linear_combination sinh r * hE

lemma form_param_eVec (r : ℝ) (x : Idx m → ℝ) : form (param r x) eVec =
    Real.sinh r - (Real.exp (-x none) * x (some (some none)) : ℝ) * I := by
  rw [← form_conj, form_eVec_param, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]; ring

lemma form_pInf_eVec : form (pInf : Fin (m + 2 + 1) → ℂ) eVec = 0 := by
  rw [← form_conj, form_eVec_pInf, map_zero]

lemma cosh_ne (r : ℝ) : (Real.cosh r : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos r).ne'

lemma form_param_nMr (r : ℝ) (x : Idx m → ℝ) : form (param r x) (nMr r x) = 0 := by
  rw [nMr, form_smul_right, form_sub_right, form_add_right, form_smul_right, form_smul_right,
    form_param_eVec, param_point, form_param_pInf]
  push_cast; ring

/-- The product of the normal vector with any vector. -/
lemma form_nMr (r : ℝ) (x : Idx m → ℝ) (w : Fin (m + 2 + 1) → ℂ) : form (nMr r x) w =
    (Real.cosh r : ℂ)⁻¹ * (form eVec w + Real.sinh r * form (param r x) w +
      x (some (some none)) * I * form pInf w) := by
  rw [nMr, sub_eq_add_neg, ← neg_smul, form_smul_left, form_add_left, form_add_left, form_smul_left,
    form_smul_left, map_inv₀, conj_ofReal, conj_ofReal, map_neg, map_mul, conj_ofReal, conj_I]
  ring

lemma form_nMr_self (r : ℝ) (x : Idx m → ℝ) : form (nMr r x) (nMr r x) = 1 := by
  have h0 := cosh_ne r
  have h1 : (Real.cosh r : ℂ) ^ 2 = Real.sinh r ^ 2 + 1 := by exact_mod_cast Real.cosh_sq r
  rw [form_nMr, form_param_nMr]
  conv_lhs => rw [nMr]
  rw [form_smul_right, form_smul_right, form_sub_right, form_sub_right, form_add_right,
    form_add_right, form_smul_right, form_smul_right, form_smul_right, form_smul_right,
    form_eVec_self, form_eVec_param, form_eVec_pInf, form_pInf_eVec, form_pInf_param, pInf_null.2]
  field_simp
  rw [h1]; push_cast; ring

/-- The product of the normal vector with the tangent vector of `ξ` is imaginary. -/
lemma form_nMr_deriv (r : ℝ) (x ξ : Idx m → ℝ) : form (nMr r x) (fderiv ℝ (param r) x ξ) =
    (((Real.cosh r)⁻¹ * (Real.exp (-x none) * ξ (some (some none)) + Real.sinh r * omv r x ξ) :
      ℝ) : ℂ) * I := by
  obtain ⟨h1, h2, h3⟩ := param_deriv r x ξ
  rw [form_nMr, h1, h2, h3]
  push_cast; ring

/-- `nMr r` is the unit normal field of `M_r`. -/
theorem isUnitNormal_nMr (r : ℝ) : IsUnitNormal (param (m := m) r) (nMr r) := by
  refine ⟨form_param_nMr r, form_nMr_self r, fun x ξ => ?_⟩
  have h4 : form (nMr r x) (param r x) = 0 := by rw [← form_conj, form_param_nMr, map_zero]
  rw [hor, form_add_right, form_smul_right, h4, mul_zero, add_zero, form_nMr_deriv,
    re_ofReal_mul, I_re, mul_zero]

lemma form_vA (r : ℝ) (x : Idx m → ℝ) (w : Fin (m + 2 + 1) → ℂ) :
    form (vA (x none) (param r x)) w = Real.exp (x none) * form pInf w - form (param r x) w := by
  have hE : (Real.exp (-x none) : ℂ) * Real.exp (x none) = 1 := by
    exact_mod_cast exp_neg_mul (x none)
  rw [vA, hor, form_smul_left, form_add_left, form_smul_left, form_param_pInf, map_neg, conj_ofReal,
    conj_ofReal]
  linear_combination (-form (param r x) w) * hE

lemma form_param_vA (r : ℝ) (x : Idx m → ℝ) :
    form (param r x) (vA (x none) (param r x)) = 0 := by
  rw [vA, hor, form_smul_right, form_add_right, form_smul_right, param_point]; ring

lemma form_vA_self (r : ℝ) (x : Idx m → ℝ) :
    form (vA (x none) (param r x)) (vA (x none) (param r x)) = 1 := by
  have hE : (Real.exp (-x none) : ℂ) * Real.exp (x none) = 1 := by
    exact_mod_cast exp_neg_mul (x none)
  rw [form_vA, form_param_vA, vA, hor, form_smul_right, form_add_right, form_smul_right,
    form_param_pInf, form_pInf_param, pInf_null.2]
  linear_combination (Real.exp (-x none) * Real.exp (x none) + 1 : ℂ) * hE

/-- The product `⟨A, N⟩ = -tanh r`. -/
lemma form_vA_nMr (r : ℝ) (x : Idx m → ℝ) :
    form (vA (x none) (param r x)) (nMr r x) = -(Real.sinh r / Real.cosh r : ℝ) := by
  have hE : (Real.exp (-x none) : ℂ) * Real.exp (x none) = 1 := by
    exact_mod_cast exp_neg_mul (x none)
  rw [form_vA, form_param_nMr, nMr, form_smul_right, form_sub_right, form_add_right,
    form_smul_right, form_smul_right, form_pInf_eVec, form_pInf_param, pInf_null.2]
  push_cast at hE ⊢
  linear_combination (-(sinh r / cosh r)) * hE

lemma differentiable_nMr (r : ℝ) : Differentiable ℝ (nMr (m := m) r) := by
  have h1 : Differentiable ℝ fun x : Idx m → ℝ => ((x (some (some none)) : ℝ) : ℂ) :=
    ofRealCLM.differentiable.comp (by fun_prop)
  exact (((differentiable_param r).const_smul (Real.sinh r : ℂ)).const_add _ |>.sub
    ((h1.mul_const I).smul_const _)).const_smul ((Real.cosh r)⁻¹ : ℂ)

/-- **Lemma 3.1**, the shape operator of `M_r`: for the tangent vector `W` of the coordinate vector
`ξ` the covariant derivative of the unit normal field is
`tanh r W - (e^{-t} dη(W)/cosh r) JA + ω(W) JN`. -/
theorem dNormal_Mr (r : ℝ) (x ξ : Idx m → ℝ) : dNormal (param r) (nMr r) x ξ =
    ((Real.sinh r / Real.cosh r : ℝ) : ℂ) • hor (param r x) (fderiv ℝ (param r) x ξ) -
      ((Real.exp (-x none) * ξ (some (some none)) / Real.cosh r : ℝ) : ℂ) •
        I • vA (x none) (param r x) + (omv r x ξ : ℂ) • I • nMr r x := by
  have hE : (Real.exp (-x none) : ℂ) * Real.exp (x none) = 1 := by
    exact_mod_cast exp_neg_mul (x none)
  have hline : HasDerivAt (fun s : ℝ => x + s • ξ) ξ 0 := hasDerivAt_pi.2 (hasDerivAt_line x ξ)
  have hcomp : ∀ {F : (Idx m → ℝ) → Fin (m + 2 + 1) → ℂ}, Differentiable ℝ F →
      HasDerivAt (fun s : ℝ => F (x + s • ξ)) (fderiv ℝ F x ξ) 0 := fun {F} hF => by
    have h2 := (hF (x + (0 : ℝ) • ξ)).hasFDerivAt.comp_hasDerivAt 0 hline
    rw [zero_smul, add_zero] at h2
    exact h2
  have h1 := hcomp (differentiable_param r)
  have h2 := hcomp (differentiable_nMr (m := m) r)
  have h3 : fderiv ℝ (nMr r) x ξ = ((Real.cosh r)⁻¹ : ℂ) • ((Real.sinh r : ℂ) •
      fderiv ℝ (param r) x ξ - (ξ (some (some none)) * I) • pInf) := by
    refine h2.unique ?_
    have h4 : HasDerivAt (fun s : ℝ => (((x + s • ξ) (some (some none)) : ℝ) : ℂ))
        (ξ (some (some none)) : ℂ) 0 := (hasDerivAt_line x ξ _).ofReal_comp
    exact ((h1.const_smul (Real.sinh r : ℂ)).const_add _ |>.sub
      ((h4.mul_const I).smul_const _)).const_smul ((Real.cosh r)⁻¹ : ℂ)
  have h5 : vA (x none) (param r x) = (Real.exp (x none) : ℂ) • hor (param r x) pInf := rfl
  have h6 : ((Real.exp (-x none) * ξ (some (some none)) / Real.cosh r : ℝ) : ℂ) •
      I • vA (x none) (param r x) = ((Real.cosh r : ℂ)⁻¹ * (ξ (some (some none)) * I)) •
        hor (param r x) pInf := by
    rw [h5, smul_smul, smul_smul]; congr 1
    push_cast at hE ⊢
    linear_combination (ξ (some (some none)) * I / cosh r) * hE
  rw [dNormal, covLift, (param_deriv r x ξ).1, h3, h6, hor_add, hor_smul, hor_smul,
    hor_of_form (form_param_nMr r x), sub_eq_add_neg, ← neg_smul, hor_add, hor_smul, hor_smul]
  push_cast
  module

/-! ### `M_r` is not a Hopf hypersurface -/

lemma form_hor_right {z a : Fin (n + 1) → ℂ} (h : form a z = 0) (w : Fin (n + 1) → ℂ) :
    form a (hor z w) = form a w := by rw [hor, form_add_right, form_smul_right, h]; ring

lemma form_nMr_param (r : ℝ) (x : Idx m → ℝ) : form (nMr r x) (param r x) = 0 := by
  rw [← form_conj, form_param_nMr, map_zero]

lemma form_vA_param (r : ℝ) (x : Idx m → ℝ) : form (vA (x none) (param r x)) (param r x) = 0 := by
  rw [← form_conj, form_param_vA, map_zero]

/-- The product of `A` and the tangent vector of `ξ`. -/
lemma form_vA_deriv (r : ℝ) (x ξ : Idx m → ℝ) :
    form (vA (x none) (param r x)) (fderiv ℝ (param r) x ξ) = (ξ none : ℂ) - omv r x ξ * I := by
  have hE : (Real.exp (-x none) : ℂ) * Real.exp (x none) = 1 := by
    exact_mod_cast exp_neg_mul (x none)
  rw [form_vA, (param_deriv r x ξ).1, (param_deriv r x ξ).2.1]
  push_cast at hE ⊢
  linear_combination (ξ none : ℂ) * hE

/-- The tangent vector `JN` of `M_r` in the coordinates of `param`: it is `(e^t/cosh r) ∂_η`. -/
noncomputable def jN (r : ℝ) (x : Idx m → ℝ) : Idx m → ℝ :=
  Pi.single (some (some none)) (Real.exp (x none) / Real.cosh r)

lemma jN_apply (r : ℝ) (x : Idx m → ℝ) : jN r x none = 0 ∧ jN r x (some none) = 0 ∧
    Real.exp (-x none) * jN r x (some (some none)) = (Real.cosh r)⁻¹ ∧
    omv r x (jN r x) = Real.sinh r / Real.cosh r := by
  have hE := exp_neg_mul (x none)
  refine ⟨by simp [jN], by simp [jN], ?_, ?_⟩
  · rw [jN, Pi.single_eq_same, mul_div_assoc', hE, one_div]
  · have h1 : jN r x (some none) = 0 := by simp [jN]
    rw [omv, h1, jN, dotProduct_single, sub_zero, omg]
    linear_combination (Real.sinh r / Real.cosh r) * (Real.exp (-x none) * Real.exp (x none) + 1) *
      hE

/-- A tangent vector with the length 1 and the product `I` with the unit normal vector `N` is `JN`.
-/
lemma hor_eq_J {z N L : Fin (n + 1) → ℂ} (hz : form z z = -1) (hzN : form z N = 0)
    (hN : form N N = 1) (h1 : cmet z L L = 1) (h2 : form N L = I) : hor z L = I • N := by
  have hz1 : form z (hor z L) = 0 := by
    rw [hor, form_add_right, form_smul_right, hz]; ring
  have hNz : form N z = 0 := by rw [← form_conj, hzN, map_zero]
  have e1 : form (hor z L) (hor z L) = 1 :=
    Complex.ext (by rw [one_re]; exact h1) (by rw [form_self_im, one_im])
  have e4 : form (hor z L) N = -I := by rw [← form_conj, form_hor_right hNz, h2, conj_I]
  have h9 : hor z L + (-I) • N = 0 := by
    refine eq_zero_of_null hz ?_ ?_
    · rw [form_add_right, form_smul_right, hz1, hzN]; ring
    · rw [form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
        form_smul_right, form_smul_right, e1, e4, form_hor_right hNz, h2, hN, map_neg, conj_I]
      linear_combination I_sq
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h9
  exact h9

lemma hor_jN (r : ℝ) (x : Idx m → ℝ) :
    hor (param r x) (fderiv ℝ (param r) x (jN r x)) = I • nMr r x := by
  obtain ⟨h1, h2, h3, h4⟩ := jN_apply r x
  have hc := (Real.cosh_pos r).ne'
  set L := fderiv ℝ (param r) x (jN r x) with hL
  refine hor_eq_J (param_point r x) (form_param_nMr r x) (form_nMr_self r x) ?_ ?_
  · have h5 := pullMetric_quad (param r) x (jN r x)
    rw [pullMetric_param, metric_quad, ← hL] at h5
    have h7 : Real.exp (-x none) ^ 4 * (jN r x (some none) - omg r x ⬝ᵥ jN r x) ^ 2 =
        omv r x (jN r x) ^ 2 := by rw [omv]; ring
    have h8 : ∀ j k, jN r x (some (some (some (j, k)))) = 0 := fun j k => by simp [jN]
    rw [h7, h4, h1] at h5
    simp only [h8] at h5
    rw [← h5, show Real.exp (-x none) ^ 2 * (jN r x (some (some none)) ^ 2 +
      ∑ _j : Fin m, ((0 : ℝ) ^ 2 + 0 ^ 2)) =
        (Real.exp (-x none) * jN r x (some (some none))) ^ 2 by simp; ring, h3]
    field_simp
    rw [Real.cosh_sq]; ring
  · rw [hL, form_nMr_deriv, h3, h4]
    have : (Real.cosh r)⁻¹ * ((Real.cosh r)⁻¹ + Real.sinh r * (Real.sinh r / Real.cosh r)) = 1 := by
      field_simp; rw [Real.cosh_sq]; ring
    rw [this, ofReal_one, one_mul]

/-- **Lemma 3.1**: the derivative of the unit normal field of `M_r` in the direction `JN`,
`∇_{JN} N = 2 tanh r JN - sech² r JA`. -/
theorem dNormal_jN (r : ℝ) (x : Idx m → ℝ) : dNormal (param r) (nMr r) x (jN r x) =
    ((2 * (Real.sinh r / Real.cosh r) : ℝ) : ℂ) • I • nMr r x -
      (((Real.cosh r ^ 2)⁻¹ : ℝ) : ℂ) • I • vA (x none) (param r x) := by
  obtain ⟨-, -, h3, h4⟩ := jN_apply r x
  have h5 : Real.exp (-x none) * jN r x (some (some none)) / Real.cosh r = (Real.cosh r ^ 2)⁻¹ := by
    rw [h3, sq, mul_inv, div_eq_mul_inv]
  rw [dNormal_Mr, hor_jN, h4, h5]
  push_cast; module

/-- **Lemma 3.1 (1) and (2)**: `HR = M_0` and the hypersurfaces `M_r` are not Hopf hypersurfaces, at
none of their points. -/
theorem Mr_not_hopf (r : ℝ) (x : Idx m → ℝ) : ¬ IsHopfAt (param r) (nMr r) x := by
  rintro ⟨l, ξ, h1, h2⟩
  have hc := (Real.cosh_pos r).ne'
  have hsq := Real.cosh_sq r
  -- the numbers `ω(ξ)` and `dη(ξ)`
  have a1 : omv r x ξ = Real.sinh r / Real.cosh r := by
    have h3 := form_vA_deriv r x ξ
    rw [← form_hor_right (form_vA_param r x), h1, form_smul_right, form_vA_nMr] at h3
    have h4 := congrArg im h3
    simp only [sub_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_sub, mul_comm I, neg_mul,
      neg_im] at h4
    linarith
  have a2 : Real.exp (-x none) * ξ (some (some none)) = (Real.cosh r)⁻¹ := by
    have h3 := form_nMr_deriv r x ξ
    rw [← form_hor_right (form_nMr_param r x), h1, form_smul_right, form_nMr_self, a1] at h3
    have h4 := congrArg im h3
    rw [mul_one, I_im, im_ofReal_mul, I_im, mul_one] at h4
    field_simp at h4 ⊢
    linear_combination -h4 + hsq
  rw [dNormal_Mr, h1, a1, a2] at h2
  -- so `JA` is a multiple of `JN`
  have h3 : I • vA (x none) (param r x) =
      ((Real.cosh r ^ 2 * (2 * (Real.sinh r / Real.cosh r) - l) : ℝ) : ℂ) • I • nMr r x := by
    have h4 : (((Real.cosh r)⁻¹ / Real.cosh r : ℝ) : ℂ) • I • vA (x none) (param r x) =
        ((2 * (Real.sinh r / Real.cosh r) - l : ℝ) : ℂ) • I • nMr r x := by
      rw [ofReal_sub, sub_smul, ← h2]; push_cast; module
    have h5 : ((Real.cosh r ^ 2 : ℝ) : ℂ) * (((Real.cosh r)⁻¹ / Real.cosh r : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul]; norm_cast; field_simp
    rw [ofReal_mul, mul_smul, ← h4, smul_smul, h5, one_smul]
  have h4 : vA (x none) (param r x) =
      ((Real.cosh r ^ 2 * (2 * (Real.sinh r / Real.cosh r) - l) : ℝ) : ℂ) • nMr r x := by
    rw [smul_comm] at h3
    exact smul_right_injective _ I_ne_zero h3
  set μ := Real.cosh r ^ 2 * (2 * (Real.sinh r / Real.cosh r) - l)
  have h5 := form_vA_nMr r x
  have h6 := form_vA_self r x
  rw [h4, form_smul_left, form_nMr_self, conj_ofReal, mul_one] at h5
  rw [h4, form_smul_left, form_smul_right, form_nMr_self, conj_ofReal, mul_one, h5] at h6
  have h7 : (-(Real.sinh r / Real.cosh r)) * (-(Real.sinh r / Real.cosh r)) = 1 := by
    exact_mod_cast h6
  field_simp at h7
  linarith

/-! ### The mean curvature of `M_r` -/

lemma metric_isUnit (r : ℝ) (x : Idx m → ℝ) : IsUnit (metric r x).det := by
  rw [det_metric]
  exact (pow_pos (mul_pos (Real.cosh_pos r) (pow_pos (Real.exp_pos _) _)) 2).ne'.isUnit

/-- The one-form `ω` of `omv`, as a vector of coefficients. -/
noncomputable def omw (r : ℝ) (x : Idx m → ℝ) : Idx m → ℝ :=
  Real.exp (-x none) ^ 2 • (omg r x - Pi.single (some none) 1)

lemma omw_dot (r : ℝ) (x ξ : Idx m → ℝ) : omw r x ⬝ᵥ ξ = omv r x ξ := by
  rw [omw, smul_dotProduct, sub_dotProduct, single_dotProduct, one_mul, smul_eq_mul, omv]

/-- The one-form `e^{-t} dη`. -/
noncomputable def etw (x : Idx m → ℝ) : Idx m → ℝ :=
  Pi.single (some (some none)) (Real.exp (-x none))

lemma metric_mulVec_v (r : ℝ) (x : Idx m → ℝ) :
    metric r x *ᵥ Pi.single (some none) (-Real.exp (x none) ^ 2) = omw r x := by
  have hE := exp_neg_mul (x none)
  have h0 : omg r x ⬝ᵥ Pi.single (some none) (-Real.exp (x none) ^ 2) = 0 := by
    simp [omg]
  have h1 : diagonal (dgl r x) *ᵥ shr r x *ᵥ Pi.single (some none) (-Real.exp (x none) ^ 2) =
      Pi.single (some none) (-Real.exp (-x none) ^ 2) := by
    funext i
    rw [mulVec_diagonal, shr_mulVec, h0, ite_self, sub_zero]
    by_cases h : i = some none
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same, dgl]
      linear_combination (-(Real.exp (-x none) ^ 2) *
        (Real.exp (-x none) * Real.exp (x none) + 1)) * hE
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
  rw [metric, ← mulVec_mulVec, ← mulVec_mulVec, h1]
  funext i
  rw [mulVec_single, omw, shr]
  simp [one_apply, vecMulVec_apply, Pi.single_apply, eq_comm]
  ring

lemma metric_mulVec_eta (r : ℝ) (x : Idx m → ℝ) : metric r x *ᵥ
    (Pi.single (some (some none)) (Real.exp (x none)) +
      Pi.single (some none) (Real.exp (x none) ^ 2 * Real.sinh r)) = etw x := by
  have hE := exp_neg_mul (x none)
  set c : Idx m → ℝ := Pi.single (some (some none)) (Real.exp (x none)) +
      Pi.single (some none) (Real.exp (x none) ^ 2 * Real.sinh r) with hc
  have h0 : omg r x ⬝ᵥ c = Real.exp (x none) ^ 2 * Real.sinh r := by
    rw [hc, dotProduct_add, dotProduct_single, dotProduct_single, omg]
    simp [omg]; ring
  have h1 : diagonal (dgl r x) *ᵥ shr r x *ᵥ c =
      Pi.single (some (some none)) (Real.exp (-x none)) := by
    funext i
    rw [mulVec_diagonal, shr_mulVec, h0]
    match i with
    | none => simp [hc]
    | some none => simp [hc]
    | some (some none) =>
      simp only [hc, dgl, Pi.add_apply, Pi.single_eq_same]
      simp
      linear_combination Real.exp (-x none) * hE
    | some (some (some j)) => simp [hc]
  rw [metric, ← mulVec_mulVec, ← mulVec_mulVec, h1]
  funext i
  rw [mulVec_single, etw, shr]
  simp [one_apply, vecMulVec_apply, Pi.single_apply, eq_comm]

/-- The second fundamental form of `M_r`:
`h = tanh r g + (e^{-t}dη ⊗ ω + ω ⊗ e^{-t}dη + sinh r ω ⊗ ω)/cosh r`. -/
theorem secondForm_Mr (r : ℝ) (x : Idx m → ℝ) :
    (of fun i j => cmet (param r x) (dNormal (param r) (nMr r) x (Pi.single i 1))
      (fderiv ℝ (param r) x (Pi.single j 1)) : Matrix (Idx m) (Idx m) ℝ) =
    (Real.sinh r / Real.cosh r) • metric r x + (Real.cosh r)⁻¹ •
      (vecMulVec (etw x) (omw r x) + vecMulVec (omw r x) (etw x) +
        Real.sinh r • vecMulVec (omw r x) (omw r x)) := by
  ext i j
  have hz : form (param r x) (dNormal (param r) (nMr r) x (Pi.single i 1)) = 0 := by
    rw [dNormal, covLift, hor, form_add_right, form_smul_right, param_point]; ring
  have he : ∀ k, etw x k = Real.exp (-x none) * (Pi.single k 1 : Idx m → ℝ) (some (some none)) :=
    fun k => by rw [etw]; simp [Pi.single_apply, eq_comm]
  have hw : ∀ k, omw r x k = omv r x (Pi.single k 1) := fun k => by
    rw [← omw_dot, dotProduct_single, mul_one]
  have hg : (form (hor (param r x) (fderiv ℝ (param r) x (Pi.single i 1)))
      (hor (param r x) (fderiv ℝ (param r) x (Pi.single j 1)))).re = metric r x i j := by
    rw [← pullMetric_param]; rfl
  have hc1 : conj I = -I := conj_I
  rw [of_apply, cmet, hor_of_form hz, dNormal_Mr]
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, he, hw, ← hg]
  generalize hP : (Real.exp (-x none) * (Pi.single i 1 : Idx m → ℝ) (some (some none))) = p
  generalize hor (param r x) (fderiv ℝ (param r) x (Pi.single i 1)) = W
  rw [sub_eq_add_neg, ← neg_smul, form_add_left, form_add_left, form_smul_left, form_smul_left,
    form_smul_left, form_smul_left, form_smul_left, form_hor_right (form_vA_param r x),
    form_hor_right (form_nMr_param r x), form_vA_deriv, form_nMr_deriv, hc1, conj_ofReal,
    ← ofReal_neg, conj_ofReal, conj_ofReal, add_re, add_re, re_ofReal_mul, re_ofReal_mul,
    re_ofReal_mul]
  simp only [neg_mul, neg_re, I_mul_re, sub_im, ofReal_im, im_ofReal_mul, I_im, mul_one]
  ring

/-- **Lemma 3.1 (1)**: the mean curvature of `M_r` in `ℂHⁿ`, `n = m + 2`, is `2n tanh r`. -/
theorem meanCurv_Mr (r : ℝ) (x : Idx m → ℝ) :
    meanCurv (param r) (nMr r) x = 2 * (m + 2 : ℕ) * (Real.sinh r / Real.cosh r) := by
  have hu := metric_isUnit r x
  have h1 : (metric r x)⁻¹ *ᵥ omw r x = Pi.single (some none) (-Real.exp (x none) ^ 2) := by
    rw [← metric_mulVec_v, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have h2 : (metric r x)⁻¹ *ᵥ etw x = Pi.single (some (some none)) (Real.exp (x none)) +
      Pi.single (some none) (Real.exp (x none) ^ 2 * Real.sinh r) := by
    rw [← metric_mulVec_eta (r := r), mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hE := exp_neg_mul (x none)
  have w1 : omw r x (some none) = -Real.exp (-x none) ^ 2 := by simp [omw, omg]
  have w2 : omw r x (some (some none)) = Real.exp (-x none) ^ 2 *
      (Real.exp (x none) * Real.sinh r) := by simp [omw, omg]
  have w3 : etw x (some none) = 0 := by simp [etw]
  have hs : (Real.exp (-x none) * Real.exp (x none)) ^ 2 = 1 := by rw [hE, one_pow]
  rw [meanCurv, secondForm_Mr, pullMetric_param, Matrix.mul_add, Matrix.mul_smul,
    nonsing_inv_mul _ hu, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
    mul_vecMulVec, mul_vecMulVec, mul_vecMulVec, h1, h2, trace_add, trace_smul, trace_smul,
    trace_add, trace_add, trace_smul, trace_vecMulVec, trace_vecMulVec, trace_vecMulVec, trace_one,
    card_Idx, add_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct,
    single_dotProduct, w1, w2, w3, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show 2 * (m + 2) - 1 = 2 * m + 3 by omega]
  push_cast
  linear_combination (Real.sinh r / Real.cosh r) * hs

/-- **Lemma 3.1 (1)**: `HR = M_0` is minimal, and the other `M_r` are not. -/
theorem minimal_iff (r : ℝ) : (∀ x : Idx m → ℝ, meanCurv (param r) (nMr r) x = 0) ↔ r = 0 := by
  constructor
  · intro h
    have h1 := h 0
    rw [meanCurv_Mr] at h1
    have h2 : (2 * (m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 := (mul_eq_zero.1 h1).resolve_left h2
    exact Real.sinh_eq_zero.1 ((div_eq_zero_iff.1 h3).resolve_right (Real.cosh_pos r).ne')
  · rintro rfl x
    rw [meanCurv_Mr, Real.sinh_zero, zero_div, mul_zero]

/-! ### The horosphere -/

/-- The parametrization of the horosphere `t = a` centred at `p_∞` by `ζ ∈ ℂ^{n-1}` and `v ∈ ℝ`. -/
noncomputable def horo (a : ℝ) (x : (Fin (m + 1) → ℂ) × ℝ) : Fin (m + 2 + 1) → ℂ := lift a x.1 x.2

lemma contDiff_nsq : ContDiff ℝ ⊤ (nsq (m := m)) :=
  ContDiff.sum fun j _ => (contDiff_pi.1 contDiff_id j).norm_sq ℝ

/-- The point `lift t ζ v` depends smoothly on `(t, ζ, v)`. -/
theorem contDiff_lift : ContDiff ℝ ⊤ fun q : ℝ × (Fin (m + 1) → ℂ) × ℝ => lift q.1 q.2.1 q.2.2 := by
  have hre : ∀ {f : ℝ × (Fin (m + 1) → ℂ) × ℝ → ℝ}, ContDiff ℝ ⊤ f →
      ContDiff ℝ ⊤ fun x => (f x : ℂ) := fun hf => ofRealCLM.contDiff.comp hf
  have hz : ContDiff ℝ ⊤ fun q : ℝ × (Fin (m + 1) → ℂ) × ℝ => q.2.1 := by fun_prop
  have hu : ContDiff ℝ ⊤ fun q : ℝ × (Fin (m + 1) → ℂ) × ℝ => ucoord q.1 q.2.1 q.2.2 :=
    (hre (((contDiff_nsq.comp hz).add
      ((Real.contDiff_exp.comp contDiff_fst).pow 2)).div_const 2)).add
        ((hre (by fun_prop)).mul contDiff_const)
  have he : ContDiff ℝ ⊤ fun q : ℝ × (Fin (m + 1) → ℂ) × ℝ => (Real.exp (-q.1) : ℂ) :=
    hre (Real.contDiff_exp.comp contDiff_fst.neg)
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  · simp only [lift, siegel, Pi.smul_apply, Fin.cons_zero, smul_eq_mul, div_eq_mul_inv]
    exact he.mul ((hu.add contDiff_const).mul contDiff_const)
  · simp only [lift, siegel, Pi.smul_apply, Fin.cons_zero, Fin.cons_succ, smul_eq_mul,
      div_eq_mul_inv]
    exact he.mul ((hu.sub contDiff_const).mul contDiff_const)
  · simp only [lift, siegel, Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
    exact he.mul (contDiff_pi.1 hz j)

lemma differentiable_horo (a : ℝ) : Differentiable ℝ (horo (m := m) a) :=
  (contDiff_lift.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

/-- The products of the tangent vector of the horosphere in the direction `ξ`. -/
lemma horo_deriv (a : ℝ) (x ξ : (Fin (m + 1) → ℂ) × ℝ) :
    form (horo a x) (fderiv ℝ (horo a) x ξ) =
        ((Real.exp (-a) ^ 2 * ((hip x.1 ξ.1).im - ξ.2) : ℝ) : ℂ) * I ∧
      form pInf (fderiv ℝ (horo a) x ξ) = 0 ∧
      cmet (horo a x) (fderiv ℝ (horo a) x ξ) (fderiv ℝ (horo a) x ξ) =
        Real.exp (-a) ^ 2 * nsq ξ.1 + Real.exp (-a) ^ 4 * (ξ.2 - (hip x.1 ξ.1).im) ^ 2 := by
  have h1 : HasDerivAt (fun s : ℝ => x.1 + s • ξ.1) ξ.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ.1).const_add x.1
  have h2 : HasDerivAt (fun s : ℝ => x.2 + s • ξ.2) ξ.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ.2).const_add x.2
  obtain ⟨L, hL, e1, e2, -⟩ := hasDerivAt_lift (hasDerivAt_const (0 : ℝ) a) h1 h2
  obtain ⟨L', hL', e3⟩ := cmet_lift (hasDerivAt_const (0 : ℝ) a) h1 h2
  obtain rfl := hL.unique hL'
  have hline : HasDerivAt (fun s : ℝ => x + s • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x
  have hd : HasDerivAt (fun s : ℝ => horo a (x + s • ξ)) (fderiv ℝ (horo a) x ξ) 0 := by
    have h2 := (differentiable_horo a (x + (0 : ℝ) • ξ)).hasFDerivAt.comp_hasDerivAt 0 hline
    rw [zero_smul, add_zero] at h2
    exact h2
  simp only [zero_smul, add_zero] at e1 e2 e3
  rw [hd.unique hL]
  exact ⟨e1, by rw [e2]; simp, by rw [horo, e3]; ring⟩

/-- **Lemma 3.1 (3)**: `A` is a unit normal field of the horosphere, and for a tangent vector `W`
its covariant derivative is `-W - ⟨JA, W⟩ JA`. So the principal curvatures are `1`, on the vectors
orthogonal to `JA`, and `2`. -/
theorem dNormal_horo (a : ℝ) :
    IsUnitNormal (horo (m := m) a) (fun x => vA a (horo a x)) ∧
      ∀ x ξ : (Fin (m + 1) → ℂ) × ℝ, dNormal (horo a) (fun x => vA a (horo a x)) x ξ =
        -hor (horo a x) (fderiv ℝ (horo a) x ξ) -
          ((form (I • vA a (horo a x)) (hor (horo a x) (fderiv ℝ (horo a) x ξ))).re : ℂ) •
            I • vA a (horo a x) := by
  have hE : (Real.exp (-a) : ℂ) * Real.exp a = 1 := by exact_mod_cast exp_neg_mul a
  have hz : ∀ x : (Fin (m + 1) → ℂ) × ℝ, form (horo a x) (horo a x) = -1 :=
    fun x => lift_point _ _ _
  have hp : ∀ x : (Fin (m + 1) → ℂ) × ℝ, form (horo a x) pInf = -(Real.exp (-a) : ℂ) :=
    fun x => form_lift_pInf _ _ _
  have hA : ∀ x : (Fin (m + 1) → ℂ) × ℝ, vA a (horo a x) = (Real.exp a : ℂ) • pInf - horo a x :=
    fun x => by
      rw [vA, hor, hp, smul_add, smul_smul, sub_eq_add_neg, ← neg_one_smul ℂ (horo a x)]
      congr 2; linear_combination -hE
  have hzA : ∀ x : (Fin (m + 1) → ℂ) × ℝ, form (horo a x) (vA a (horo a x)) = 0 := fun x => by
    rw [hA, form_sub_right, form_smul_right, hz, hp]; linear_combination -hE
  have hAz : ∀ x : (Fin (m + 1) → ℂ) × ℝ, form (vA a (horo a x)) (horo a x) = 0 := fun x => by
    rw [← form_conj, hzA, map_zero]
  have hAw : ∀ (x : (Fin (m + 1) → ℂ) × ℝ) w, form (vA a (horo a x)) w =
      Real.exp a * form pInf w - form (horo a x) w := fun x w => by
    rw [hA, sub_eq_add_neg, ← neg_one_smul ℂ (horo a x), form_add_left, form_smul_left,
      form_smul_left, conj_ofReal, map_neg, map_one]; ring
  have hAL : ∀ x ξ : (Fin (m + 1) → ℂ) × ℝ, form (vA a (horo a x)) (fderiv ℝ (horo a) x ξ) =
      ((-(Real.exp (-a) ^ 2 * ((hip x.1 ξ.1).im - ξ.2)) : ℝ) : ℂ) * I := fun x ξ => by
    rw [hAw, (horo_deriv a x ξ).1, (horo_deriv a x ξ).2.1]; push_cast; ring
  refine ⟨⟨hzA, fun x => ?_, fun x ξ => ?_⟩, fun x ξ => ?_⟩
  · rw [hAw, hzA, hA, form_sub_right, form_smul_right, pInf_null.2, ← form_conj, hp, map_neg,
      conj_ofReal]
    linear_combination hE
  · rw [form_hor_right (hAz x), hAL, re_ofReal_mul, I_re, mul_zero]
  · have h1 : fderiv ℝ (fun x => vA a (horo a x)) x ξ = -fderiv ℝ (horo a) x ξ := by
      rw [show (fun x : (Fin (m + 1) → ℂ) × ℝ => vA a (horo a x)) =
        fun x => (Real.exp a : ℂ) • pInf - horo a x from funext hA, fderiv_const_sub]; rfl
    rw [dNormal, covLift, h1, (horo_deriv a x ξ).1, form_smul_left, form_hor_right (hAz x), hAL,
      hor_add, hor_smul, hor_of_form (hzA x), ← neg_one_smul ℂ (fderiv ℝ (horo a) x ξ), hor_smul,
      conj_I]
    have h2 : (-I * (((-(Real.exp (-a) ^ 2 * ((hip x.1 ξ.1).im - ξ.2)) : ℝ) : ℂ) * I)).re =
        -(Real.exp (-a) ^ 2 * ((hip x.1 ξ.1).im - ξ.2)) := by
      rw [show -I * (((-(Real.exp (-a) ^ 2 * ((hip x.1 ξ.1).im - ξ.2)) : ℝ) : ℂ) * I) =
        ((-(Real.exp (-a) ^ 2 * ((hip x.1 ξ.1).im - ξ.2)) : ℝ) : ℂ) by
          linear_combination (-((-(Real.exp (-a) ^ 2 * ((hip x.1 ξ.1).im - ξ.2)) : ℝ) : ℂ)) * I_sq,
        ofReal_re]
    rw [h2]; push_cast; module

/-- **Lemma 3.1 (3)**: the horosphere is a Hopf hypersurface. -/
theorem horo_hopf (a : ℝ) (x : (Fin (m + 1) → ℂ) × ℝ) :
    IsHopfAt (horo a) (fun x => vA a (horo a x)) x := by
  obtain ⟨⟨h1, h2, -⟩, h3⟩ := dNormal_horo (m := m) a
  have hE := exp_neg_mul a
  have hAz : form (vA a (horo a x)) (horo a x) = 0 := by rw [← form_conj, h1, map_zero]
  have h4 : hor (horo a x) (fderiv ℝ (horo a) x (0, Real.exp a ^ 2)) = I • vA a (horo a x) := by
    refine hor_eq_J (lift_point _ _ _) (h1 x) (h2 x) ?_ ?_
    · rw [(horo_deriv a x _).2.2]
      simp only [hip, nsq, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero,
        Finset.sum_const_zero, zero_im]
      linear_combination (Real.exp (-a) * Real.exp a + 1) *
        ((Real.exp (-a) * Real.exp a) ^ 2 + 1) * hE
    · have hA : vA a (horo a x) = (Real.exp a : ℂ) • pInf - horo a x := by
        have hE' : (Real.exp (-a) : ℂ) * Real.exp a = 1 := by exact_mod_cast hE
        rw [vA, hor, show form (horo a x) pInf = -(Real.exp (-a) : ℂ) from form_lift_pInf _ _ _,
          smul_add, smul_smul, sub_eq_add_neg, ← neg_one_smul ℂ (horo a x)]
        congr 2; linear_combination -hE'
      rw [hA, sub_eq_add_neg, ← neg_one_smul ℂ (horo a x), form_add_left, form_smul_left,
        form_smul_left, (horo_deriv a x _).1, (horo_deriv a x _).2.1, map_neg, map_one]
      have h5 : Real.exp (-a) ^ 2 * ((hip x.1 0).im - Real.exp a ^ 2) = -1 := by
        simp only [hip, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_im]
        linear_combination (-(Real.exp (-a) * Real.exp a + 1)) * hE
      rw [h5]; push_cast; ring
  refine ⟨-2, (0, Real.exp a ^ 2), h4, ?_⟩
  rw [h3, h4, form_smul_left, form_smul_right, h2, conj_I, show -I * (I * 1) = (1 : ℂ) by
    linear_combination -I_sq, one_re]
  push_cast; module

/-! ### The case `n = 1` -/

/-- The orthogonal complement of a point of `ℂH¹` is a complex line. -/
lemma dim_one_line {z N w : Fin 2 → ℂ} (hz : form z z = -1) (hzN : form z N = 0)
    (hN : form N N = 1) (hw : form z w = 0) : w = form N w • N := by
  have e : ∀ a b : Fin 2 → ℂ, form a b = -(conj (a 0) * b 0) + conj (a 1) * b 1 := fun a b => by
    simp [form]
  have key : ∀ u : Fin 2 → ℂ, form z u = 0 → form N u = 0 → u = 0 := by
    intro u h1 h2
    have hNz : form N z = 0 := by rw [← form_conj, hzN, map_zero]
    rw [e] at hz hzN hN h1 h2 hNz
    have h3 : conj (z 0) * conj (N 1) - conj (z 1) * conj (N 0) ≠ 0 := by
      intro h3
      have h4 : conj (N 1) = 0 := by
        linear_combination conj (N 1) * hz + z 0 * h3 - conj (z 1) * hNz
      have h5 : conj (N 0) = 0 := by
        linear_combination conj (N 0) * hz + z 1 * h3 - conj (z 0) * hNz
      rw [h4, h5] at hN; norm_num at hN
    refine funext fun i => ?_
    fin_cases i
    · exact (mul_eq_zero.1 (show _ * u 0 = 0 by
        linear_combination conj (z 1) * h2 - conj (N 1) * h1)).resolve_left h3
    · exact (mul_eq_zero.1 (show _ * u 1 = 0 by
        linear_combination conj (z 0) * h2 - conj (N 0) * h1)).resolve_left h3
  refine sub_eq_zero.1 (key _ ?_ ?_)
  · rw [form_sub_right, form_smul_right, hw, hzN]; ring
  · rw [form_sub_right, form_smul_right, hN]; ring

/-- The condition `n ≥ 2`. For `n = 1` a hypersurface is a curve in `ℂH¹`, and every regular curve
is a Hopf hypersurface. So the statements of Definition 1.2 and Lemma 3.1 that `HR` and `M_r` are
not Hopf need `n ≥ 2`. -/
theorem hopf_of_dim_one {F N : ℝ → Fin 2 → ℂ} (hF : ∀ x, form (F x) (F x) = -1)
    (hd : Differentiable ℝ F) (hN : Differentiable ℝ N) (h : IsUnitNormal F N) (x : ℝ)
    (h0 : hor (F x) (fderiv ℝ F x 1) ≠ 0) : IsHopfAt F N x := by
  obtain ⟨h1, h2, h3⟩ := h
  have hhor : ∀ w, form (F x) (hor (F x) w) = 0 := fun w => by
    rw [hor, form_add_right, form_smul_right, hF]; ring
  have him : ∀ c : ℂ, c.re = 0 → c = (c.im : ℂ) * I := fun c hc => by
    apply Complex.ext <;> simp [hc]
  have hNz : form (N x) (F x) = 0 := by rw [← form_conj, h1, map_zero]
  -- the derivatives of the conditions `form F F = -1` and `form N N = 1`
  have hre : ∀ {G : ℝ → Fin 2 → ℂ} {k : ℂ}, Differentiable ℝ G → (∀ x, form (G x) (G x) = k) →
      (form (G x) (fderiv ℝ G x 1)).re = 0 := by
    intro G k hG hk
    have h5 := hasDerivAt_form (hG x).hasDerivAt (hG x).hasDerivAt
    rw [funext hk] at h5
    have h6 := h5.unique (hasDerivAt_const x k)
    have h7 := congrArg re h6
    rw [← form_conj, add_re, conj_re, zero_re] at h7
    rw [fderiv_apply_one_eq_deriv]; linarith
  set W := hor (F x) (fderiv ℝ F x 1) with hW
  have hWN : W = ((form (N x) W).im : ℂ) • I • N x := by
    rw [smul_smul, ← him _ (h3 x 1)]
    exact dim_one_line (hF x) (h1 x) (h2 x) (hhor _)
  set a := (form (N x) W).im
  have ha : a ≠ 0 := fun ha => h0 (by rw [hWN, ha, ofReal_zero, zero_smul])
  have hD : (form (N x) (dNormal F N x a⁻¹)).re = 0 := by
    rw [dNormal, covLift, form_hor_right hNz, form_add_right, form_smul_right, h2, mul_one,
      add_re, show a⁻¹ = a⁻¹ • (1 : ℝ) by simp, map_smul, map_smul, ← Complex.coe_smul,
      ← Complex.coe_smul, form_smul_right, form_smul_right, re_ofReal_mul, re_ofReal_mul,
      hre hN h2, hre hd hF]
    ring
  refine ⟨(form (N x) (dNormal F N x a⁻¹)).im, a⁻¹, ?_, ?_⟩
  · rw [show a⁻¹ = a⁻¹ • (1 : ℝ) by simp, map_smul, ← Complex.coe_smul, hor_smul, ← hW]
    nth_rw 1 [hWN]
    rw [smul_smul, ← ofReal_mul, inv_mul_cancel₀ ha, ofReal_one, one_smul]
  · rw [smul_smul, ← him _ hD]
    exact dim_one_line (hF x) (h1 x) (h2 x) (hhor _)


end ShadowLine
