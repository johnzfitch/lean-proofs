/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6: what holds for generic arguments. A real analytic function on a finite dimensional space
that is not identically zero is different from zero on an open dense set, and its zeros have
Lebesgue measure zero.

The measure statement is proved by polar coordinates around a point where the function is not zero:
each ray meets the zeros in a countable set.
-/
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace AlbertPairChannels

open Set MeasureTheory Topology Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set where an analytic function is different from zero is dense if it is not empty. -/
theorem dense_ne_zero {f : E → ℝ} (hf : AnalyticOnNhd ℝ f univ) {x₀ : E} (h0 : f x₀ ≠ 0) :
    Dense {x | f x ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  refine h0 (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ x) ?_ (mem_univ x₀))
  filter_upwards [hU.mem_nhds hx] with y hy
  by_contra h1
  exact (eq_empty_iff_forall_notMem.1 h y) ⟨hy, h1⟩

lemma isOpen_ne_zero {f : E → ℝ} (hf : AnalyticOnNhd ℝ f univ) : IsOpen {x | f x ≠ 0} :=
  isOpen_ne_fun (continuous_iff_continuousAt.2 fun x => (hf x (mem_univ x)).continuousAt)
    continuous_const

lemma volume_zeros {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g univ) {t : ℝ} (h0 : g t ≠ 0) :
    volume {x | g x = 0} = 0 := by
  have h1 := hg.preimage_zero_mem_codiscrete (x := t) h0
  have h2 := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ h1
  rw [Measure.restrict_univ, mem_ae_iff] at h2
  refine measure_mono_null (fun x hx => ?_) h2
  simpa using hx

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The zeros of an analytic function that is not identically zero have measure zero. -/
theorem measure_zeros {f : E → ℝ} (hf : AnalyticOnNhd ℝ f univ) {x₀ : E} (h0 : f x₀ ≠ 0)
    (μ : Measure E) [μ.IsAddHaarMeasure] : μ {x | f x = 0} = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x (mem_univ x)).continuousAt
  obtain ⟨A, hA⟩ : ∃ A, A = {x | f (x₀ + x) = 0} := ⟨_, rfl⟩
  have h1 : μ {x | f x = 0} = μ A := by
    rw [← measure_preimage_add μ x₀, hA]; rfl
  have hAm : MeasurableSet A := by
    rw [hA]; exact (isClosed_eq (hc.comp (by fun_prop)) continuous_const).measurableSet
  have h2 : μ A = (μ.comap ((↑) : ({0}ᶜ : Set E) → E)) ((↑) ⁻¹' A) := by
    rw [comap_subtype_coe_apply (measurableSet_singleton _).compl, Subtype.image_preimage_coe,
      inter_eq_right.2]
    rintro x hx (rfl : x = 0)
    rw [hA] at hx
    exact h0 (by simpa using hx)
  have hp := μ.measurePreserving_homeomorphUnitSphereProd
  have hS : MeasurableSet ((homeomorphUnitSphereProd E).symm ⁻¹' ((↑) ⁻¹' A)) :=
    (homeomorphUnitSphereProd E).symm.measurable (measurable_subtype_coe hAm)
  have h3 : (μ.comap ((↑) : ({0}ᶜ : Set E) → E)) ((↑) ⁻¹' A) =
      (μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1)))
        ((homeomorphUnitSphereProd E).symm ⁻¹' ((↑) ⁻¹' A)) := by
    rw [← hp.measure_preimage hS.nullMeasurableSet, ← preimage_comp, ← preimage_comp]
    congr 1
    ext x; simp
  rw [h1, h2, h3, Measure.measure_prod_null hS]
  refine Eventually.of_forall fun x => ?_
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [comap_subtype_coe_apply measurableSet_Ioi]
  have h4 : AnalyticOnNhd ℝ (fun t : ℝ => f (x₀ + t • (x : E))) univ := fun t _ =>
    (hf _ (mem_univ _)).comp (f := fun t : ℝ => x₀ + t • (x : E))
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  refine measure_mono_null ?_ (volume_zeros h4 (t := 0) (by simpa using h0))
  rintro _ ⟨r, hr, rfl⟩
  have h5 : ((homeomorphUnitSphereProd E).symm (x, r) : E) ∈ A := hr
  rw [hA] at h5
  simpa using h5

end AlbertPairChannels
