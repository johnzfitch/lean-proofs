/-
"Two Apparatuses", Remark 2.6: the functions `u = y^{κ/2} g` with a holomorphic modular form `g` of
weight `κ`.

The file proves that `u` is automorphic of weight `κ` in the unitary normalization exactly if `g`
has the transformation law of weight `κ`, and that for `κ < 1` the function `u` is square-integrable
on `Γ\ℍ` for the measure `dx dy/y²`, for every holomorphic modular form `g`, cuspidal or not. The
second statement is the paper's remark on theta functions, with the paper's reason: `g` is bounded
near each cusp, and `∫^∞ y^{κ-2} dy` converges for `κ < 1`.
-/
import ContextShadow.Modular
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.NumberTheory.Modular
import TwoApparatuses.Axes

namespace TwoApparatuses

open Complex MeasureTheory Set Filter Topology MatrixGroups ContextShadow
open UpperHalfPlane (upperHalfPlaneSet)
open scoped UpperHalfPlane Modular Pointwise

variable {κ : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {g : ℂ → ℂ}

/-- `y^{κ/2}` at `γτ`, with `Im γτ = Im τ/|cτ+d|²`. -/
lemma yPow_act (κ : ℝ) (γ : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    yPow (κ / 2) (act γ τ) = yPow (κ / 2) τ / ((‖den γ τ‖ ^ κ : ℝ) : ℂ) := by
  have h : ‖den γ τ‖ ^ κ = (‖den γ τ‖ ^ 2) ^ (κ / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [yPow, act_im, normSq_eq_norm_sq, Real.div_rpow hτ.le (by positivity), h, yPow, ofReal_div]

/-- **Remark 2.6, automorphy.** The function `u = y^{κ/2} g` satisfies
`u(γτ) = ν ((cτ+d)^κ/|cτ+d|^κ) u(τ)`, the law of weight `κ` in the unitary normalization, if and
only if `g(γτ) = ν (cτ+d)^κ g(τ)`. -/
theorem unitary_law_iff (κ : ℝ) (g : ℂ → ℂ) (γ : SL(2, ℤ)) (n : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    yPow (κ / 2) (act γ τ) * g (act γ τ) =
        n * (den γ τ ^ (κ : ℂ) / ((‖den γ τ‖ ^ κ : ℝ) : ℂ)) * (yPow (κ / 2) τ * g τ) ↔
      g (act γ τ) = n * den γ τ ^ (κ : ℂ) * g τ := by
  have h1 : ((‖den γ τ‖ ^ κ : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 (den_ne_zero γ hτ.ne')) _).ne'
  have h2 : yPow (κ / 2) τ ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ _).ne'
  rw [yPow_act κ γ hτ]
  constructor
  · intro h
    field_simp at h
    linear_combination h
  · intro h
    rw [h]
    field_simp

/-! ### Square integrability -/

lemma measurePreserving_smul_SL (A : SL(2, ℤ)) :
    MeasurePreserving (fun τ : ℍ => A • τ) volume volume :=
  measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ A : GL (Fin 2) ℝ) volume

/-- `∫ y^{κ-2} dxdy` converges on the strip `|x| ≤ 1/2`, `y > 1/2`, for `κ < 1`. -/
lemma integrableOn_strip (hκ : κ < 1) : IntegrableOn (fun z : ℂ => z.im ^ (κ - 2))
    (Icc (-(1 / 2)) (1 / 2 : ℝ) ×ℂ Ioi (1 / 2)) := by
  have h1 : IntegrableOn (fun p : ℝ × ℝ => (1 : ℝ) * p.2 ^ (κ - 2))
      (Icc (-(1 / 2)) (1 / 2 : ℝ) ×ˢ Ioi (1 / 2 : ℝ)) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (g := fun y : ℝ => y ^ (κ - 2))
      (integrableOn_const (by simp)) (integrable_cusp hκ (by norm_num))
  have h2 := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).2 h1
  simp only [one_mul] at h2
  exact h2

/-- `∫_𝒟 y^κ dxdy/y²` converges for `κ < 1`. -/
lemma integrableOn_fd (hκ : κ < 1) :
    IntegrableOn (fun τ : ℍ => τ.im ^ κ) 𝒟 volume := by
  set S : Set ℂ := Icc (-(1 / 2)) (1 / 2 : ℝ) ×ℂ Ioi (1 / 2) with hS
  have hSm : MeasurableSet S :=
    (measurable_re measurableSet_Icc).inter (measurable_im measurableSet_Ioi)
  have hsub : 𝒟 ⊆ UpperHalfPlane.coe ⁻¹' S := fun τ hτ => by
    have h1 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    refine ⟨abs_le.1 hτ.2, ?_⟩
    change 1 / 2 < τ.im
    nlinarith [τ.im_pos]
  refine IntegrableOn.mono_set ?_ hsub
  have hf : Measurable fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 := by
    refine Measurable.pow_const (measurable_const.div ?_) _
    exact (Complex.measurable_im.comp UpperHalfPlane.measurable_coe).subtype_mk
  rw [IntegrableOn, UpperHalfPlane.volume_def,
    restrict_withDensity (UpperHalfPlane.measurable_coe hSm)]
  have h1 := integrable_withDensity_iff_integrable_smul
    (μ := (volume.comap UpperHalfPlane.coe).restrict (UpperHalfPlane.coe ⁻¹' S)) hf
    (g := fun τ : ℍ => τ.im ^ κ)
  refine h1.2 ?_
  have h2 : Integrable (fun z : ℂ => z.im ^ (κ - 2))
      (((volume.comap UpperHalfPlane.coe).restrict (UpperHalfPlane.coe ⁻¹' S)).map
        UpperHalfPlane.coe) := by
    rw [← UpperHalfPlane.measurableEmbedding_coe.restrict_map,
      UpperHalfPlane.measurableEmbedding_coe.map_comap]
    exact (integrableOn_strip hκ).mono_measure Measure.restrict_le_self
  refine (UpperHalfPlane.measurableEmbedding_coe.integrable_map_iff.1 h2).congr
    (.of_forall fun τ => ?_)
  have h3 := τ.im_pos
  simp only [Function.comp_apply, UpperHalfPlane.coe_im, NNReal.smul_def, smul_eq_mul]
  push_cast
  rw [Real.rpow_sub h3, Real.rpow_ofNat]
  field_simp

/-- **Remark 2.6, square integrability at `κ < 1`.** For a holomorphic modular form `g` of weight
`κ < 1` on a group `Γ` of finite index, `|y^{κ/2} g|²` is integrable for `dxdy/y²` over every
translate `A𝒟` of the standard fundamental domain `𝒟` of `SL(2,ℤ)`. -/
theorem integrableOn_translate [Γ.FiniteIndex] (hκ : κ < 1) (hg : IsModular κ ν Γ g)
    (A : SL(2, ℤ)) :
    IntegrableOn (fun τ : ℍ => ‖yPow (κ / 2) τ * g τ‖ ^ 2) (A • 𝒟) volume := by
  have hemb : MeasurableEmbedding fun τ : ℍ => A • τ :=
    measurableEmbedding_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ A : GL (Fin 2) ℝ)
  rw [← image_smul, (measurePreserving_smul_SL A).integrableOn_image hemb]
  -- `|u(Aτ)|² = y^κ |g|_κ A|²`
  have h1 : ∀ τ : ℍ, ‖yPow (κ / 2) ((A • τ : ℍ) : ℂ) * g ((A • τ : ℍ) : ℂ)‖ ^ 2 =
      ‖atCusp κ g A τ‖ ^ 2 * τ.im ^ κ := fun τ => by
    have hτ : 0 < (τ : ℂ).im := τ.im_pos
    have h2 : (τ.im ^ (κ / 2)) ^ 2 = τ.im ^ κ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul τ.im_pos.le]
      congr 1; push_cast; ring
    have h3 : ‖den A τ ^ (-(κ : ℂ))‖ = (‖den A τ‖ ^ κ)⁻¹ := by
      rw [← ofReal_neg, norm_cpow_real, Real.rpow_neg (norm_nonneg _)]
    rw [← act_coe, yPow_act κ A hτ, atCusp, norm_mul, norm_mul, norm_div, h3, yPow, norm_real,
      norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← h2, UpperHalfPlane.coe_im]
    ring
  -- `g|_κ A` is bounded on `𝒟`
  obtain ⟨C₁, hC₁⟩ := hg.bounded A
  obtain ⟨M, hM, u, hu, hper⟩ := atCusp_add hg.norm_mult hg.law A
  obtain ⟨C, hC0, hC⟩ := bounded_of_quasiperiodic (hg.differentiableOn_atCusp A).continuousOn hM hu
    hper (y₁ := 1 / 2) (by norm_num) hC₁
  have hcont : Continuous fun τ : ℍ => atCusp κ g A τ :=
    (hg.differentiableOn_atCusp A).continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      fun τ => τ.im_pos
  have hfd : MeasurableSet 𝒟 := ModularGroup.isClosed_fd.measurableSet
  refine Integrable.mono' ((integrableOn_fd hκ).const_mul (C ^ 2)) ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    simp only [Function.comp_def, h1]
    exact (hcont.norm.pow 2).mul (UpperHalfPlane.continuous_im.rpow_const fun τ =>
      Or.inl τ.im_pos.ne')
  · refine (ae_restrict_iff' hfd).2 (.of_forall fun τ hτ => ?_)
    have h2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    have h3 : 1 / 2 ≤ (τ : ℂ).im := by
      change 1 / 2 ≤ τ.im
      nlinarith [τ.im_pos]
    rw [Function.comp_apply, h1, Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg τ.im_pos.le _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC τ h3) 2)
      (Real.rpow_nonneg τ.im_pos.le _)

/-- **Remark 2.6, square integrability at `κ < 1`**, for instance `κ = 1/2`. For a holomorphic
modular form `g` of weight `κ < 1` on a group `Γ` of finite index, the function `u = y^{κ/2} g` is
square-integrable on `Γ\ℍ` for the measure `dxdy/y²`: there is a set `D` that meets every orbit of
`Γ` and over which `|u|²` is integrable. `D` is a finite union of translates of `𝒟`. The form `g`
need not be cuspidal. -/
theorem square_integrable_modular [Γ.FiniteIndex] (hκ : κ < 1) (hg : IsModular κ ν Γ g) :
    ∃ D : Set ℍ, (∀ τ : ℍ, ∃ γ ∈ Γ, γ • τ ∈ D) ∧
      IntegrableOn (fun τ : ℍ => ‖yPow (κ / 2) τ * g τ‖ ^ 2) D volume := by
  have := Subgroup.finite_quotient_of_finiteIndex (H := Γ)
  refine ⟨⋃ q : SL(2, ℤ) ⧸ Γ, (Quotient.out q)⁻¹ • 𝒟, fun τ => ?_,
    integrableOn_finite_iUnion.2 fun q => integrableOn_translate hκ hg _⟩
  obtain ⟨a, ha⟩ := ModularGroup.exists_smul_mem_fd τ
  have h1 : (Quotient.out (a : SL(2, ℤ) ⧸ Γ))⁻¹ * a ∈ Γ :=
    QuotientGroup.leftRel_apply.1 (Quotient.exact (Quotient.out_eq (a : SL(2, ℤ) ⧸ Γ)))
  refine ⟨_, h1, mem_iUnion.2 ⟨a, ?_⟩⟩
  rw [mul_smul]
  exact smul_mem_smul_set ha

end TwoApparatuses
