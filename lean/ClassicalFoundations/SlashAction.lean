/-
"Classical Foundations", Theorem 3.5, step 2 of the proof and part (ii): the slash action of weight
`k` maps the weighted Bergman space `A²_k(ℍ)` isometrically to itself, and the functions
`Φ_γ = f̂*|_k γ - f̂*` lie in `A²_k(ℍ)`.

The proof is the change of variables `w = (aτ + b)/(cτ + d)`. With `ad - bc = 1` the derivative is
`(cτ + d)^{-2}` and `Im w = Im τ / |cτ + d|²`, so
`|(cτ + d)^{-k} F(w)|² (Im τ)^{k-2} dx dy = |F(w)|² (Im w)^{k-2} du dv`.
This holds for every real `k`. If `k` is not an integer, the operators satisfy the relation for
products only up to factors of modulus one. For subgroups of `SL(2,ℤ)` with a multiplier system the
relation is `slash_mul` in the library `ContextShadow`.
-/
import ClassicalFoundations.Bergman

namespace ClassicalFoundations

open Complex Set Filter Topology ComplexConjugate MeasureTheory ContextShadow MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {F : ℂ → ℂ} {a b c d : ℝ}

/-- The denominator `cτ + d`. -/
noncomputable def moebDen (c d : ℝ) (τ : ℂ) : ℂ := c * τ + d

/-- The fractional linear map `τ ↦ (aτ + b)/(cτ + d)`. -/
noncomputable def moeb (a b c d : ℝ) (τ : ℂ) : ℂ := (a * τ + b) / moebDen c d τ

/-- The slash action `(F|_k g)(τ) = (cτ + d)^{-k} F((aτ + b)/(cτ + d))` of a real matrix. -/
noncomputable def slashR (k a b c d : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  moebDen c d τ ^ (-(k : ℂ)) * F (moeb a b c d τ)

lemma moebDen_ne_zero (h : a * d - b * c = 1) {τ : ℂ} (hτ : 0 < τ.im) : moebDen c d τ ≠ 0 := by
  intro h0
  have h1 := congrArg im h0
  have h2 := congrArg re h0
  simp only [moebDen, add_im, im_ofReal_mul, ofReal_im, add_zero, zero_im, mul_eq_zero,
    hτ.ne', or_false] at h1
  simp only [moebDen, h1, ofReal_zero, zero_mul, zero_add, ofReal_re, zero_re] at h2
  simp [h1, h2] at h

lemma moeb_im (h : a * d - b * c = 1) (τ : ℂ) :
    (moeb a b c d τ).im = τ.im / ‖moebDen c d τ‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, moeb, div_im, moebDen]
  simp only [add_im, im_ofReal_mul, ofReal_im, add_zero, add_re, re_ofReal_mul, ofReal_re]
  rw [← sub_div]
  congr 1
  linear_combination τ.im * h

lemma moeb_im_pos (h : a * d - b * c = 1) {τ : ℂ} (hτ : 0 < τ.im) : 0 < (moeb a b c d τ).im := by
  rw [moeb_im h]
  have := norm_pos_iff.2 (moebDen_ne_zero h hτ)
  positivity

lemma moeb_inv (h : a * d - b * c = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    moeb d (-b) (-c) a (moeb a b c d τ) = τ := by
  have h1 := moebDen_ne_zero h hτ
  have hC : (a : ℂ) * d - b * c = 1 := by exact_mod_cast h
  have h2 : moebDen (-c) a (moeb a b c d τ) = (moebDen c d τ)⁻¹ := by
    rw [← mul_eq_one_iff_eq_inv₀ h1, moebDen, moeb, add_mul, mul_assoc, div_mul_cancel₀ _ h1,
      moebDen]
    push_cast
    linear_combination hC
  rw [moeb, h2, div_inv_eq_mul, moeb, add_mul, mul_assoc, div_mul_cancel₀ _ h1, moebDen]
  push_cast
  linear_combination τ * hC

lemma moeb_image (h : a * d - b * c = 1) :
    moeb a b c d '' upperHalfPlaneSet = upperHalfPlaneSet := by
  have h' : d * a - -b * -c = 1 := by linear_combination h
  refine Subset.antisymm ?_ fun w hw => ⟨moeb d (-b) (-c) a w, moeb_im_pos h' hw, ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact moeb_im_pos h hτ
  · simpa using moeb_inv h' hw

lemma moeb_injOn (h : a * d - b * c = 1) : InjOn (moeb a b c d) upperHalfPlaneSet :=
  fun z hz w hw hzw => by rw [← moeb_inv h hz, hzw, moeb_inv h hw]

lemma moeb_hasDerivAt (h : a * d - b * c = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (moeb a b c d) (1 / moebDen c d τ ^ 2) τ := by
  have h1 := moebDen_ne_zero h hτ
  have hC : (a : ℂ) * d - b * c = 1 := by exact_mod_cast h
  have h2 : HasDerivAt (fun z : ℂ => a * z + b) a τ := by
    simpa using ((hasDerivAt_id τ).const_mul (a : ℂ)).add_const (b : ℂ)
  have h3 : HasDerivAt (moebDen c d) c τ := by
    have := ((hasDerivAt_id τ).const_mul (c : ℂ)).add_const (d : ℂ)
    rw [mul_one] at this
    exact this
  refine (h2.div h3 h1).congr_deriv ?_
  congr 1
  rw [moebDen]
  linear_combination hC

lemma slashR_differentiableOn (h : a * d - b * c = 1)
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) :
    DifferentiableOn ℂ (slashR k a b c d F) upperHalfPlaneSet := by
  refine DifferentiableOn.mul ?_ (hF.comp (fun τ hτ =>
    (moeb_hasDerivAt h hτ).differentiableAt.differentiableWithinAt) fun τ hτ => moeb_im_pos h hτ)
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [moebDen, ofReal_zero, zero_mul, zero_add]
    exact differentiableOn_const _
  · intro τ hτ
    have hτ : 0 < τ.im := hτ
    refine (DifferentiableAt.cpow (by unfold moebDen; fun_prop) (by fun_prop)
      (Or.inr ?_)).differentiableWithinAt
    simp [moebDen, hc, hτ.ne']

lemma norm_toSpan_det (z : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ z : ℂ →L[ℂ] ℂ).restrictScalars ℝ).det| = ‖z‖ ^ 2 := by
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ z : ℂ →L[ℂ] ℂ).restrictScalars ℝ).det =
      normSq z := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply, ContinuousLinearMap.det]
    congr 1
    ext w
    simp [mul_comm]
  rw [h, abs_of_nonneg (normSq_nonneg _), normSq_eq_norm_sq]

/-- `|(F|_k g)(τ)|² y^{k-2} = |g'(τ)|² |F(gτ)|² Im(gτ)^{k-2}`. -/
lemma slashR_density (h : a * d - b * c = 1) (k : ℝ) (F : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖1 / moebDen c d τ ^ 2‖ ^ 2 •
        ((moeb a b c d τ).im ^ (k - 2) • ‖F (moeb a b c d τ)‖ ^ 2) =
      τ.im ^ (k - 2) • ‖slashR k a b c d F τ‖ ^ 2 := by
  have h0 := norm_pos_iff.2 (moebDen_ne_zero h hτ)
  set r := ‖moebDen c d τ‖ with hr
  have h1 : ‖moebDen c d τ ^ (-(k : ℂ))‖ = r ^ (-k) := by
    rw [← ofReal_neg, norm_cpow_real]
  have h2 : (r ^ (-k)) ^ 2 * ((r ^ 2) ^ (k - 2) * r ^ 4) = 1 := by
    rw [← Real.rpow_natCast (r ^ (-k)), ← Real.rpow_natCast r 2, ← Real.rpow_natCast r 4,
      ← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le, ← Real.rpow_add h0, ← Real.rpow_add h0,
      ← Real.rpow_zero r]
    congr 1; push_cast; ring
  have h3 : 0 < (r ^ 2) ^ (k - 2) := by positivity
  rw [slashR, moeb_im h, norm_mul, h1, norm_div, norm_one, norm_pow, ← hr,
    Real.div_rpow hτ.le (by positivity), smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_pow]
  field_simp
  linear_combination -‖F (moeb a b c d τ)‖ ^ 2 * h2

/-- **Theorem 3.5, step 2 of the proof**: the slash action is isometric. For a real matrix with
determinant `1` and `F ∈ A²_k(ℍ)` the function `(cτ + d)^{-k} F((aτ + b)/(cτ + d))` is in
`A²_k(ℍ)` and has the same norm. This holds for every real `k`. -/
theorem InBergman.slashR (hF : InBergman k F) (h : a * d - b * c = 1) :
    InBergman k (slashR k a b c d F) ∧ bergNormSq k (ClassicalFoundations.slashR k a b c d F) =
      bergNormSq k F := by
  have h0 := isOpen_upperHalfPlaneSet.measurableSet
  have hd : ∀ τ ∈ upperHalfPlaneSet, HasFDerivWithinAt (moeb a b c d)
      ((ContinuousLinearMap.toSpanSingleton ℂ (1 / moebDen c d τ ^ 2) :
        ℂ →L[ℂ] ℂ).restrictScalars ℝ)
      upperHalfPlaneSet τ := fun τ hτ =>
    ((moeb_hasDerivAt h hτ).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hh := slashR_differentiableOn (k := k) h hF.holo
  have hcongr : EqOn (fun τ => |((ContinuousLinearMap.toSpanSingleton ℂ
      (1 / moebDen c d τ ^ 2) : ℂ →L[ℂ] ℂ).restrictScalars ℝ).det| •
        ((moeb a b c d τ).im ^ (k - 2) • ‖F (moeb a b c d τ)‖ ^ 2))
      (fun τ => τ.im ^ (k - 2) • ‖ClassicalFoundations.slashR k a b c d F τ‖ ^ 2)
      upperHalfPlaneSet := fun τ hτ => by
    simp only
    rw [norm_toSpan_det, slashR_density h k F hτ]
  have h1 := (integrable_berg k _).1
    ((memLp_two_iff_integrable_sq_norm hF.memLp.aestronglyMeasurable).1 hF.memLp)
  refine ⟨⟨hh, (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_berg hh.continuousOn k)).2 ?_⟩, ?_⟩
  · rw [integrable_berg]
    rw [← moeb_image h, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume h0 hd
      (moeb_injOn h)] at h1
    exact (integrableOn_congr_fun hcongr h0).1 h1
  · rw [bergNormSq, bergNormSq, integral_berg, integral_berg, ← setIntegral_congr_fun h0 hcongr,
      ← integral_image_eq_integral_abs_det_fderiv_smul volume h0 hd (moeb_injOn h)
        (fun τ => τ.im ^ (k - 2) • ‖F τ‖ ^ 2), moeb_image h]

/-- **Theorem 3.5, step 2 of the proof**, for the slash action of `SL(2,ℤ)` with a multiplier of
modulus one: `F|_k γ` is in `A²_k(ℍ)` and has the norm of `F`. -/
theorem InBergman.slash {ν : SL(2, ℤ) → ℂ} {γ : SL(2, ℤ)} (hF : InBergman k F) (hν : ‖ν γ‖ = 1) :
    InBergman k (slash k ν F γ) ∧ bergNormSq k (ContextShadow.slash k ν F γ) = bergNormSq k F := by
  have h : ((γ 0 0 : ℤ) : ℝ) * (γ 1 1 : ℤ) - (γ 0 1 : ℤ) * (γ 1 0 : ℤ) = 1 := by
    have := Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) ℤ)
    rw [γ.det_coe] at this
    exact_mod_cast this.symm
  have h1 : ContextShadow.slash k ν F γ = fun τ => (ν γ)⁻¹ *
      ClassicalFoundations.slashR k (γ 0 0 : ℤ) (γ 0 1 : ℤ) (γ 1 0 : ℤ) (γ 1 1 : ℤ) F τ := by
    funext τ
    simp only [ContextShadow.slash, ClassicalFoundations.slashR, moeb, moebDen, act, den,
      ofReal_intCast]
    ring
  obtain ⟨h2, h3⟩ := hF.slashR h
  rw [h1]
  refine ⟨⟨h2.holo.const_mul _, h2.memLp.const_mul _⟩, ?_⟩
  rw [← h3, bergNormSq, bergNormSq]
  simp [hν]

/-- **Theorem 3.5(ii), the cocycle in `A²_k(ℍ)`.** For `k > 1` the functions
`Φ_γ = f̂*|_k γ - f̂*` are elements of `A²_k(ℍ)`. -/
theorem defect_mem_bergman {ι : Type*} [Fintype ι] {α : ι → ℂ} {y : ι → ℝ} (hk : 1 < k)
    (hy : ∀ j, 0 < y j) {ν : SL(2, ℤ) → ℂ} {γ : SL(2, ℤ)} (hν : ‖ν γ‖ = 1) :
    InBergman k (defect k ν α y γ) := by
  have h1 := (extension_mem_bergman (α := α) hk hy).1
  have h2 := (h1.slash hν).1
  exact ⟨h2.holo.sub h1.holo, h2.memLp.sub h1.memLp⟩

end ClassicalFoundations
