/-
"Identity-Protected Recency Transport", tools for Section 3: absolutely continuous functions on an
interval with values in a finite-dimensional space.

Mathlib has the fundamental theorem of calculus for absolutely continuous functions with real
values. Here it is carried over to finite-dimensional values, by means of coordinates. The rest is
integration by parts for an inner product, and the fact that an absolutely continuous function whose
derivative agrees almost everywhere with a continuous function is differentiable everywhere.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace RecencyTransport

open Set MeasureTheory

/-- Lebesgue measure on the interval `(a, b]`. -/
noncomputable abbrev iv (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {a b : ℝ} {f g : ℝ → F}

lemma ae_iv_mem_Ioo (a b : ℝ) : ∀ᵐ t ∂iv a b, t ∈ Ioo a b := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume b)]
    with t h1 h2
  exact ⟨h1.1, lt_of_le_of_ne h1.2 h2⟩

lemma ac_clm (φ : F →L[ℝ] G) (h : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => φ (f t)) a b :=
  φ.lipschitzWith.comp_absolutelyContinuousOnInterval h

omit [NormedSpace ℝ F] in
lemma ac_const (c : F) : AbsolutelyContinuousOnInterval (fun _ => c) a b :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

omit [NormedSpace ℝ F] in
lemma ac_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → F}
    (h : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ac_const (0 : F)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

variable [FiniteDimensional ℝ F]

/-- The coordinates in some basis, as continuous linear maps. -/
noncomputable def coordL (i : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord i)

lemma sum_coordL (x : F) : ∑ i, coordL i x • Module.finBasis ℝ F i = x := by
  simp [coordL]

/-- A function is absolutely continuous if all its coordinates are. -/
lemma ac_of_coord (h : ∀ i, AbsolutelyContinuousOnInterval (fun t => coordL i (f t)) a b) :
    AbsolutelyContinuousOnInterval f a b := by
  have e : f = fun t => ∑ i, coordL i (f t) • Module.finBasis ℝ F i :=
    funext fun t => (sum_coordL (f t)).symm
  rw [e]
  exact ac_sum _ fun i _ => ac_clm ((ContinuousLinearMap.id ℝ ℝ).smulRight _) (h i)

lemma ac_hasDerivAt (hab : a ≤ b) (h : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ t ∂iv a b, HasDerivAt f (deriv f t) t := by
  have h1 := h.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h1] with t h2 h3
  exact (h3 (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self h2)).hasDerivAt

lemma ac_deriv_clm (hab : a ≤ b) (φ : F →L[ℝ] G) (h : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ t ∂iv a b, deriv (fun t => φ (f t)) t = φ (deriv f t) := by
  filter_upwards [ac_hasDerivAt hab h] with t ht
  exact (φ.hasFDerivAt.comp_hasDerivAt t ht).deriv

lemma ac_integrable_deriv (hab : a ≤ b) (h : AbsolutelyContinuousOnInterval f a b) :
    Integrable (deriv f) (iv a b) := by
  have h1 : Integrable (fun t => ∑ i, deriv (fun t => coordL i (f t)) t • Module.finBasis ℝ F i)
      (iv a b) := by
    refine integrable_finsetSum _ fun i _ => Integrable.smul_const ?_ _
    have := (ac_clm (coordL i) h).intervalIntegrable_deriv
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at this
  refine h1.congr ?_
  have h2 : ∀ᵐ t ∂iv a b, ∀ i, deriv (fun t => coordL i (f t)) t = coordL i (deriv f t) :=
    ae_all_iff.2 fun i => ac_deriv_clm hab _ h
  filter_upwards [h2] with t ht
  simp only [ht, sum_coordL]

/-- The fundamental theorem of calculus for absolutely continuous functions with values in a
finite-dimensional space. -/
lemma ac_integral_deriv (hab : a ≤ b) (h : AbsolutelyContinuousOnInterval f a b) :
    ∫ t, deriv f t ∂iv a b = f b - f a := by
  have hi := ac_integrable_deriv hab h
  have key : ∀ i, coordL i (∫ t, deriv f t ∂iv a b) = coordL i (f b - f a) := fun i => by
    rw [← (coordL i).integral_comp_comm hi, map_sub,
      ← (ac_clm (coordL i) h).integral_deriv_eq_sub, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae ((ac_deriv_clm hab _ h).mono fun t ht => ht.symm)
  rw [← sum_coordL (∫ t, deriv f t ∂iv a b), ← sum_coordL (f b - f a)]
  simp only [key]

/-- The primitive of an integrable function is absolutely continuous. -/
lemma ac_primitive (hab : a ≤ b) (h : Integrable f (iv a b)) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in a..t, f s) a b := by
  have h' : IntervalIntegrable f volume a b := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine ac_of_coord fun i => ?_
  have h1 := (((coordL i).integrable_comp h : Integrable (fun t => coordL i (f t)) (iv a b)))
  have h2 : IntervalIntegrable (fun t => coordL i (f t)) volume a b := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (h2.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)).congr
    fun t ht => ?_
  exact (coordL i).intervalIntegral_comp_comm (h'.mono_set (uIcc_subset_uIcc_left ht))

lemma ae_hasDerivAt_primitive (hab : a ≤ b) (h : Integrable f (iv a b)) :
    ∀ᵐ t ∂iv a b, HasDerivAt (fun t => ∫ s in a..t, f s) (f t) t := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have h' : IntervalIntegrable f volume a b := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h'.ae_hasDerivAt_integral]
    with t h1 h2
  exact h2 (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self h1) a (by simp)

/-- An absolutely continuous function whose derivative vanishes almost everywhere is constant. -/
lemma ac_const_of_deriv (hab : a ≤ b) (h : AbsolutelyContinuousOnInterval f a b)
    (h0 : ∀ᵐ t ∂iv a b, HasDerivAt f 0 t) : ∀ t ∈ Icc a b, f t = f a := fun t ht => by
  have h1 : ∫ s, deriv f s ∂iv a t = f t - f a := ac_integral_deriv ht.1
    (h.mono (by rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
  have h2 : ∀ᵐ s ∂iv a t, deriv f s = 0 :=
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) h0).mono fun s hs => hs.deriv
  rw [integral_congr_ae h2, integral_zero] at h1
  exact sub_eq_zero.1 h1.symm

/-- An absolutely continuous function whose derivative agrees almost everywhere with a continuous
function is differentiable everywhere. -/
lemma hasDerivWithinAt_of_ae (hab : a ≤ b) (h : AbsolutelyContinuousOnInterval f a b)
    (hg : ContinuousOn g (Icc a b)) (h0 : ∀ᵐ t ∂iv a b, HasDerivAt f (g t) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hgi : Integrable g (iv a b) :=
    (hg.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have h1 : AbsolutelyContinuousOnInterval (fun t => f t - ∫ s in a..t, g s) a b :=
    h.sub (ac_primitive hab hgi)
  have h2 := ac_const_of_deriv hab h1 <| by
    filter_upwards [h0, ae_hasDerivAt_primitive hab hgi] with t h3 h4
    exact (h3.sub h4).congr_deriv (sub_self _)
  intro t ht
  have h3 : HasDerivWithinAt (fun u => ∫ s in a..u, g s) (g t) (Icc a b) t := by
    have hint : IntervalIntegrable g volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1]
      exact hg.mono (Icc_subset_Icc_right ht.2)
    have : Fact (t ∈ Icc a b) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)
  refine (h3.add_const (f a)).congr_of_mem (fun s hs => ?_) ht
  have := h2 s hs
  simp only [intervalIntegral.integral_same, sub_zero] at this
  rw [← this]; abel

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
lemma ac_norm_sq {f : ℝ → F} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖f t‖ ^ 2) a b := by
  have h : AbsolutelyContinuousOnInterval (fun t => ‖f t‖) a b :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hf
  simpa only [sq] using h.fun_mul h

lemma ac_ofReal {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => (f t : ℂ)) a b :=
  ac_clm Complex.ofRealCLM hf

/-- The inner product of two absolutely continuous functions is absolutely continuous, by
polarization. -/
lemma ac_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f g : ℝ → E} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => inner ℂ (f t) (g t)) a b := by
  have hI := hg.const_smul Complex.I
  have h1 := ac_ofReal (ac_norm_sq (hf.add hg))
  have h2 := ac_ofReal (ac_norm_sq (hf.sub hg))
  have h3 := ac_ofReal (ac_norm_sq (hf.sub hI))
  have h4 := ac_ofReal (ac_norm_sq (hf.add hI))
  refine (((h1.sub h2).add ((h3.sub h4).const_smul Complex.I)).const_smul (4⁻¹ : ℂ)).congr
    fun t _ => ?_
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ)]
  simp only [Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  push_cast
  simp only [RCLike.I_to_complex, Complex.coe_algebraMap]
  ring

/-- Integration by parts for an inner product. -/
lemma ac_integral_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (hab : a ≤ b)
    {f g : ℝ → E} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    ∫ t, (inner ℂ (f t) (deriv g t) + inner ℂ (deriv f t) (g t)) ∂iv a b =
      inner ℂ (f b) (g b) - inner ℂ (f a) (g a) := by
  rw [← ac_integral_deriv hab (ac_inner hf hg)]
  refine integral_congr_ae ?_
  filter_upwards [ac_hasDerivAt hab hf, ac_hasDerivAt hab hg] with t h1 h2
  exact (h1.inner ℂ h2).deriv.symm

end RecencyTransport
