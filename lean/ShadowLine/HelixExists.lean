/-
"The Shadow Line", Lemma 2.1 and Remark 2.1: for all `κ₁, κ₂ > 0` there is a holomorphic helix of
proper order 3 in `ℂH²(-4)` with these curvatures (`exists_helix`).

The frame of the helix is the matrix exponential `exp(sA)` of the matrix in the proof of Lemma 2.1:
`γ, V₁, ε₂` are its columns. Because `A` is skew for the form, the columns stay a unitary frame.

With this, the statements of Remark 2.1 on the regimes are statements on helices that exist:
for `κ₂ > 1/√3` every helix has two ideal endpoints, and for `κ₂ < 1/√3` all three behaviours occur
(`remark_regimes`).
-/
import ShadowLine.HelixTrichotomy
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace ShadowLine

open Complex ComplexConjugate Filter Topology Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {κ₁ κ₂ : ℝ}

/-- The columns of the exponential function. -/
noncomputable def expCol (κ₁ κ₂ : ℝ) (v : Fin 3 → ℂ) (s : ℝ) : Fin 3 → ℂ :=
  NormedSpace.exp (s • helixMatrix κ₁ κ₂) *ᵥ v

/-- Evaluation of a matrix at a vector. -/
noncomputable def evalAt (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] (Fin 3 → ℂ) where
  toFun M := M *ᵥ v
  map_add' M M' := add_mulVec M M' v
  map_smul' c M := smul_mulVec c M v

lemma hasDerivAt_expCol (v : Fin 3 → ℂ) (s : ℝ) :
    HasDerivAt (expCol κ₁ κ₂ v) (helixMatrix κ₁ κ₂ *ᵥ expCol κ₁ κ₂ v s) s := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (helixMatrix κ₁ κ₂) s
  have h2 := (LinearMap.toContinuousLinearMap (evalAt v)).hasFDerivAt.comp_hasDerivAt s h1
  refine h2.congr_deriv ?_
  exact (mulVec_mulVec v (helixMatrix κ₁ κ₂) _).symm

lemma hasDerivAt_expCol' (v : Fin 3 → ℂ) (s : ℝ) :
    HasDerivAt (expCol κ₁ κ₂ v) (expCol κ₁ κ₂ (helixMatrix κ₁ κ₂ *ᵥ v) s) s := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (helixMatrix κ₁ κ₂) s
  have h2 := (LinearMap.toContinuousLinearMap (evalAt v)).hasFDerivAt.comp_hasDerivAt s h1
  refine h2.congr_deriv ?_
  exact (mulVec_mulVec v _ (helixMatrix κ₁ κ₂)).symm

lemma expCol_zero (v : Fin 3 → ℂ) : expCol κ₁ κ₂ v 0 = v := by simp [expCol]

/-- The exponential function preserves the form. -/
lemma form_expCol (v w : Fin 3 → ℂ) (s : ℝ) :
    form (expCol κ₁ κ₂ v s) (expCol κ₁ κ₂ w s) = form v w := by
  have h1 : ∀ s, HasDerivAt (fun s => form (expCol κ₁ κ₂ v s) (expCol κ₁ κ₂ w s)) 0 s := fun s =>
    (hasDerivAt_form (hasDerivAt_expCol v s) (hasDerivAt_expCol w s)).congr_deriv
      (helix_skew κ₁ κ₂ _ _)
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) s 0
  simpa only [expCol_zero] using h2

lemma expCol_add (v w : Fin 3 → ℂ) (s : ℝ) :
    expCol κ₁ κ₂ (v + w) s = expCol κ₁ κ₂ v s + expCol κ₁ κ₂ w s := mulVec_add _ _ _

lemma expCol_smul (c : ℂ) (v : Fin 3 → ℂ) (s : ℝ) :
    expCol κ₁ κ₂ (c • v) s = c • expCol κ₁ κ₂ v s := mulVec_smul _ _ _

/-- For all `κ₁ > 0` and all `κ₂` there is a holomorphic helix in `ℂH²(-4)` with these curvatures.
It has proper order 3 if `κ₂ > 0`. -/
theorem exists_helix (h1 : 0 < κ₁) (κ₂ : ℝ) :
    ∃ γ V, IsHolomorphicHelix κ₁ κ₂ γ V := by
  have hK : (bigK κ₁ κ₂ : ℂ) ≠ 0 := by exact_mod_cast (bigK_pos (κ₂ := κ₂) h1).ne'
  have hK2 : (bigK κ₁ κ₂ : ℂ) ^ 2 = κ₁ ^ 2 + κ₂ ^ 2 := by exact_mod_cast bigK_sq κ₁ κ₂
  set K : ℂ := ((bigK κ₁ κ₂ : ℝ) : ℂ) with hKdef
  set z := expCol κ₁ κ₂ ![1, 0, 0] with hz
  set u := expCol κ₁ κ₂ ![0, 1, 0] with hu
  set e := expCol κ₁ κ₂ ![0, 0, 1] with he
  have fzz : ∀ s, form (z s) (z s) = -1 := fun s => by rw [hz, form_expCol]; simp [form]
  have fzu : ∀ s, form (z s) (u s) = 0 := fun s => by
    rw [hz, hu, form_expCol]; simp [form]
  have fze : ∀ s, form (z s) (e s) = 0 := fun s => by
    rw [hz, he, form_expCol]; simp [form]
  have fuu : ∀ s, form (u s) (u s) = 1 := fun s => by rw [hu, form_expCol]; simp [form]
  have fee : ∀ s, form (e s) (e s) = 1 := fun s => by
    rw [he, form_expCol]; simp [form, Fin.sum_univ_two]
  have fue : ∀ s, form (u s) (e s) = 0 := fun s => by
    rw [hu, he, form_expCol]; simp [form, Fin.sum_univ_two]
  have feu : ∀ s, form (e s) (u s) = 0 := fun s => by rw [← form_conj, fue, map_zero]
  have dz : ∀ s, HasDerivAt z (u s) s := fun s => by
    refine (hasDerivAt_expCol' _ s).congr_deriv ?_
    rw [hu]; congr 1
    funext i; fin_cases i <;> simp [helixMatrix, mulVec, dotProduct, Fin.sum_univ_three]
  have du : ∀ s, HasDerivAt u
      (z s + (I * (κ₁ ^ 2 / K)) • u s + (κ₁ * κ₂ / K) • e s) s := fun s => by
    refine (hasDerivAt_expCol' _ s).congr_deriv ?_
    rw [hz, hu, he, ← expCol_smul, ← expCol_smul, ← expCol_add, ← expCol_add]; congr 1
    funext i; fin_cases i <;> simp [helixMatrix, mulVec, dotProduct, Fin.sum_univ_three, hKdef]
  have de : ∀ s, HasDerivAt e (-(κ₁ * κ₂ / K) • u s + (I * (κ₂ ^ 2 / K)) • e s) s := fun s => by
    refine (hasDerivAt_expCol' _ s).congr_deriv ?_
    rw [hu, he, ← expCol_smul, ← expCol_smul, ← expCol_add]; congr 1
    funext i; fin_cases i <;> simp [helixMatrix, mulVec, dotProduct, Fin.sum_univ_three, hKdef]
  have d1 : ∀ s, HasDerivAt (fun s => (I * (κ₁ / K)) • u s + (κ₂ / K) • e s)
      ((I * (κ₁ / K)) • (z s + (I * (κ₁ ^ 2 / K)) • u s + (κ₁ * κ₂ / K) • e s) +
        (κ₂ / K) • (-(κ₁ * κ₂ / K) • u s + (I * (κ₂ ^ 2 / K)) • e s)) s := fun s =>
    ((du s).const_smul (I * (κ₁ / K))).add ((de s).const_smul (κ₂ / K))
  have d2 : ∀ s, HasDerivAt (fun s => I • e s)
      (I • (-(κ₁ * κ₂ / K) • u s + (I * (κ₂ ^ 2 / K)) • e s)) s := fun s => (de s).const_smul I
  have hcK : conj K = K := conj_ofReal _
  have hnorm : -(I * (κ₁ / K) * (I * (κ₁ / K))) + κ₂ / K * (κ₂ / K) = 1 := by
    field_simp
    linear_combination -(κ₁ ^ 2 : ℂ) * I_sq - hK2
  -- the Gram matrix of the frame is constant
  set V : Fin 3 → ℝ → Fin 3 → ℂ :=
    ![u, fun s => (I * (κ₁ / K)) • u s + (κ₂ / K) • e s, fun s => I • e s] with hV
  have hgram : ∀ i j s, form (V i s) (V j s) =
      !![1, I * (κ₁ / K), 0; -(I * (κ₁ / K)), 1, I * (κ₂ / K); 0, -(I * (κ₂ / K)), 1] i j := by
    intro i j s
    fin_cases i <;> fin_cases j <;>
      simp [hV, form_add_left, form_add_right, form_smul_left, form_smul_right, fuu, fee, fue, feu,
        map_div₀, hcK, mul_comm (κ₂ / K : ℂ) I, hnorm]
  refine ⟨z, V, fzz, dz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s
    fin_cases i
    exacts [(du s).differentiableAt, (d1 s).differentiableAt, (d2 s).differentiableAt]
  · intro i s
    fin_cases i <;> simp [hV, form_add_right, form_smul_right, fzu, fze]
  · intro i j s
    rw [hgram]
    fin_cases i <;> fin_cases j <;> simp [hKdef, ← ofReal_div]
  · intro s
    change deriv u s + form (z s) (deriv u s) • z s = _
    rw [(du s).deriv]
    simp only [form_add_right, form_smul_right, fzz, fzu, fze, hV, cons_val_one, cons_val_zero]
    module
  · intro s
    change deriv (fun s => (I * (κ₁ / K)) • u s + (κ₂ / K) • e s) s +
      form (z s) (deriv (fun s => (I * (κ₁ / K)) • u s + (κ₂ / K) • e s) s) • z s =
        -(κ₁ : ℂ) • u s + (κ₂ : ℂ) • I • e s
    rw [(d1 s).deriv]
    simp only [form_add_right, form_smul_right, fzz, fzu, fze]
    match_scalars <;> field_simp
    · ring
    · linear_combination (κ₁ : ℂ) ^ 3 * I_sq + κ₁ * hK2
    · linear_combination -(κ₂ : ℂ) * hK2
  · intro s
    change deriv (fun s => I • e s) s + form (z s) (deriv (fun s => I • e s) s) • z s =
      -(κ₂ : ℂ) • ((I * (κ₁ / K)) • u s + (κ₂ / K) • e s)
    rw [(d2 s).deriv]
    simp only [form_add_right, form_smul_right, fzu, fze]
    match_scalars <;> field_simp
    · linear_combination (κ₂ : ℂ) ^ 2 * I_sq
    · ring
  · intro i j
    refine ⟨(form (V i 0) (I • V j 0)).re, fun s => ?_⟩
    rw [form_smul_right, form_smul_right, hgram, hgram]

/-- **Remark 2.1** on helices: for `κ₂ > 1/√3` a helix always has two ideal endpoints. For
`κ₂ < 1/√3` all three behaviours occur as `κ₁` varies, and for small `κ₁` there are two ideal
endpoints. -/
theorem remark_regimes :
    (∀ κ₁ κ₂ γ V, 0 < κ₁ → 1 / √3 < κ₂ → IsHolomorphicHelix κ₁ κ₂ γ V → HasTwoIdealEnds γ) ∧
      ∀ κ₂, 0 < κ₂ → κ₂ < 1 / √3 →
        (∃ δ : ℝ, 0 < δ ∧ ∀ κ₁ γ V, 0 < κ₁ → κ₁ < δ → IsHolomorphicHelix κ₁ κ₂ γ V →
          HasTwoIdealEnds γ) ∧
        (∃ κ₁ γ V, 0 < κ₁ ∧ IsHolomorphicHelix κ₁ κ₂ γ V ∧ HasTwoIdealEnds γ) ∧
        (∃ κ₁ γ V, 0 < κ₁ ∧ IsHolomorphicHelix κ₁ κ₂ γ V ∧ HasOneIdealEnd γ) ∧
        ∃ κ₁ γ V, 0 < κ₁ ∧ IsHolomorphicHelix κ₁ κ₂ γ V ∧ IsBoundedCurve γ := by
  refine ⟨fun κ₁ κ₂ γ V h1 h2 H => ?_, fun κ₂ h2 h3 => ?_⟩
  · exact helix_two_ends H h1 (lt_trans (by positivity) h2) (regime_above_cusp h1 h2)
  · obtain ⟨⟨δ, hδ, a1⟩, ⟨x, hx, a2⟩, ⟨y, hy, a3⟩⟩ := regimes_below_cusp h2 h3
    refine ⟨⟨δ, hδ, fun κ₁ γ V h1 h4 H => helix_two_ends H h1 h2 (a1 κ₁ h1 h4)⟩, ?_, ?_, ?_⟩
    · obtain ⟨γ, V, H⟩ := exists_helix (half_pos hδ) κ₂
      exact ⟨_, γ, V, half_pos hδ, H,
        helix_two_ends H (half_pos hδ) h2 (a1 _ (half_pos hδ) (half_lt_self hδ))⟩
    · obtain ⟨γ, V, H⟩ := exists_helix hx κ₂
      exact ⟨x, γ, V, hx, H, helix_one_end H hx h2 a2⟩
    · obtain ⟨γ, V, H⟩ := exists_helix hy κ₂
      exact ⟨y, γ, V, hy, H, helix_bounded H hy h2 a3⟩

end ShadowLine
