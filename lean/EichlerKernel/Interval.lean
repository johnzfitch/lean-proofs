/-
Continuous kernels on a compact interval.

`IntervalMeasure μ a b` says that `μ` is a finite measure without atoms that lives on `[a, b]` and
charges every subinterval: Lebesgue measure on `(a, b]`, and Lebesgue measure with a positive
continuous density, such as `y^{k-2} dy`. For a kernel that is continuous on `ℝ × ℝ` the function
`t ↦ ∫ K(t,s) u(s) dμ(s)` is continuous, so eigenfunctions have continuous representatives. The
composition of two strictly totally positive kernels is strictly totally positive.
-/
import EichlerKernel.Operator
import EichlerKernel.STP

namespace EichlerKernel

open MeasureTheory Filter Topology Function Set
open scoped InnerProductSpace

/-- A finite measure without atoms on `[a, b]` that charges every subinterval. -/
structure IntervalMeasure (μ : Measure ℝ) (a b : ℝ) : Prop where
  lt : a < b
  finite : IsFiniteMeasure μ
  noAtoms : NullSingletonClass μ
  ae_mem : ∀ᵐ s ∂μ, s ∈ Icc a b
  pos : ∀ c d, a ≤ c → c < d → d ≤ b → μ (Ioo c d) ≠ 0

/-- Lebesgue measure on `(a, b]`, the measure of `L²([a,b], dt)`. -/
theorem intervalMeasure_volume {a b : ℝ} (h : a < b) :
    IntervalMeasure (volume.restrict (Ioc a b)) a b where
  lt := h
  finite := inferInstance
  noAtoms := inferInstance
  ae_mem := (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs
  pos := fun c d hc hcd hd => by
    have h2 : Ioo c d ⊆ Ioc a b := fun x hx => ⟨hc.trans_lt hx.1, hx.2.le.trans hd⟩
    rw [Measure.restrict_apply' measurableSet_Ioc, inter_eq_self_of_subset_left h2,
      Real.volume_Ioo]
    simpa using hcd

/-- A positive continuous density preserves the properties of the measure. -/
theorem IntervalMeasure.withDensity {μ : Measure ℝ} {a b : ℝ} (hμ : IntervalMeasure μ a b)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hm : Measurable w)
    (hw0 : ∀ t ∈ Icc a b, 0 < w t) :
    IntervalMeasure (μ.withDensity fun t => ENNReal.ofReal (w t)) a b := by
  have := hμ.finite
  have := hμ.noAtoms
  have hac := withDensity_absolutelyContinuous μ fun t => ENNReal.ofReal (w t)
  refine ⟨hμ.lt, ?_, ⟨fun x => hac (measure_singleton x)⟩, hac.ae_le hμ.ae_mem, ?_⟩
  · obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hw
    refine isFiniteMeasure_withDensity (ne_of_lt ?_)
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C) ?_).trans_lt ?_
    · filter_upwards [hμ.ae_mem] with t ht
      exact ENNReal.ofReal_le_ofReal (hC ⟨t, ht, rfl⟩)
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  · intro c d hc hcd hd h0
    rw [withDensity_apply_eq_zero' hm.ennreal_ofReal.aemeasurable] at h0
    refine hμ.pos c d hc hcd hd (measure_mono_null (fun t ht => ?_) h0)
    have := hw0 t ⟨hc.trans ht.1.le, ht.2.le.trans hd⟩
    exact ⟨by simpa using this, ht⟩

variable {μ : Measure ℝ} {a b : ℝ} {K M : ℝ → ℝ → ℝ}

namespace IntervalMeasure

/-- A continuous function that vanishes almost everywhere on `[a, b]` vanishes on `[a, b]`. -/
lemma eq_zero_of_ae (hμ : IntervalMeasure μ a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ᵐ s ∂μ, f s = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  by_contra hne
  have h1 : ∀ᶠ s in 𝓝[Icc a b] t, f s ≠ 0 := (hf t ht).eventually_ne hne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, hε, h1⟩ := h1
  have hlt : max a (t - ε) < min b (t + ε) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    have := hμ.lt
    exact ⟨⟨hμ.lt, by linarith [ht.1]⟩, by linarith [ht.2], by linarith⟩
  refine hμ.pos _ _ (le_max_left _ _) hlt (min_le_left _ _) (measure_mono_null (fun s hs => ?_) h)
  have h2 := (max_lt_iff.1 hs.1)
  have h3 := (lt_min_iff.1 hs.2)
  exact h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) ⟨h2.1.le, h3.1.le⟩

/-- Two continuous functions that agree almost everywhere agree on `[a, b]`. -/
lemma eq_of_ae (hμ : IntervalMeasure μ a b) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h : f =ᵐ[μ] g) : ∀ t ∈ Icc a b, f t = g t := by
  intro t ht
  have := hμ.eq_zero_of_ae (hf.sub hg) (h.mono fun s hs => by simp [hs]) t ht
  simpa [sub_eq_zero] using this

/-- The integral of a nonnegative continuous function is positive if the function is positive
somewhere. -/
lemma integral_pos (hμ : IntervalMeasure μ a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hi : Integrable f μ) (h0 : ∀ᵐ s ∂μ, 0 ≤ f s) {t : ℝ} (ht : t ∈ Icc a b) (hft : f t ≠ 0) :
    0 < ∫ s, f s ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg_of_ae h0) fun h => hft ?_
  exact hμ.eq_zero_of_ae hf ((integral_eq_zero_iff_of_nonneg_ae h0 hi).1 h.symm) t ht

lemma bound (hμ : IntervalMeasure μ a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ C, ∀ᵐ s ∂μ, ‖f s‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨C, hμ.ae_mem.mono fun s hs => hC s hs⟩

/-- Continuous functions are square-integrable. -/
lemma memLp (hμ : IntervalMeasure μ a b) {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 μ := by
  have := hμ.finite
  obtain ⟨C, hC⟩ := hμ.bound hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C hC

lemma integrable (hμ : IntervalMeasure μ a b) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have := hμ.finite
  exact (hμ.memLp hf).integrable one_le_two

/-- A continuous kernel is square-integrable. -/
lemma sqKer (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K)) : SqKer μ K := by
  have := hμ.finite
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hK.continuousOn (s := Icc a b ×ˢ Icc a b))
  refine MemLp.of_bound hK.aestronglyMeasurable C ?_
  have h1 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Icc a b := Measure.quasiMeasurePreserving_fst.ae hμ.ae_mem
  have h2 : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ Icc a b := Measure.quasiMeasurePreserving_snd.ae hμ.ae_mem
  filter_upwards [h1, h2] with p hp1 hp2 using hC p ⟨hp1, hp2⟩

/-- An integral with a parameter is continuous. -/
lemma continuous_integral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (hμ : IntervalMeasure μ a b) {F : X → ℝ → ℝ}
    (hF : Continuous (uncurry F)) {u : ℝ → ℝ} (hu : Integrable u μ) :
    Continuous fun x => ∫ s, F x s * u s ∂μ := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨V, hV, hVx⟩ := exists_compact_mem_nhds x
  obtain ⟨C, hC⟩ := (hV.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    hF.continuousOn
  have hFx : ∀ x, Continuous (F x) := fun x => hF.comp (Continuous.prodMk_right x)
  refine continuousAt_of_dominated (bound := fun s => C * ‖u s‖)
    (Eventually.of_forall fun x => (hFx x).aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    (hu.norm.const_mul C) (Eventually.of_forall fun s => ?_)
  · filter_upwards [hVx] with y hy
    filter_upwards [hμ.ae_mem] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (y, s) ⟨hy, hs⟩) (norm_nonneg _)
  · exact ((hF.comp (Continuous.prodMk_left s)).mul continuous_const).continuousAt

end IntervalMeasure

/-! ### Composition of kernels -/

/-- The composition of two kernels, the kernel of the product of the operators. -/
noncomputable def compK (μ : Measure ℝ) (K M : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ := ∫ r, K t r * M r s ∂μ

lemma IntervalMeasure.continuous_compK (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hM : Continuous (uncurry M)) : Continuous (uncurry (compK μ K M)) := by
  have := hμ.finite
  have h : Continuous (uncurry fun (p : ℝ × ℝ) (r : ℝ) => K p.1 r * M r p.2) :=
    (hK.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2))).mul
      (hM.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2)))
  have h1 := hμ.continuous_integral h (integrable_const (1 : ℝ))
  simp only [mul_one] at h1
  exact h1

/-- **The composition of strictly totally positive kernels is strictly totally positive.** -/
theorem STP.compK (hμ : IntervalMeasure μ a b) (h1 : STP (Icc a b) K) (h2 : STP (Icc a b) M)
    (hK : Continuous (uncurry K)) (hM : Continuous (uncurry M)) :
    STP (Icc a b) (compK μ K M) := by
  have := hμ.finite
  intro n x y hx hy hx1 hy1
  obtain ⟨p, δ, hδ, hp, hp2⟩ := exists_consecutive hμ.lt n
  refine det_integral_pos (ν := μ) hμ.ae_mem (fun i r => K (x i) r) (fun j r => M r (y j))
    (fun i j => hμ.integrable ?_) (fun s hs hs1 => ?_) (fun l => Ioo (p l) (p l + δ))
    (fun l r hr => ⟨(hp l).1.trans hr.1.le, hr.2.le.trans (hp l).2⟩)
    (fun l => hμ.pos _ _ (hp l).1 (by linarith) (hp l).2) hp2
  · exact (hK.comp (Continuous.prodMk_right (x i))).mul (hM.comp (Continuous.prodMk_left (y j)))
  · refine mul_pos (h1 n x s hx hs hx1 hs1) ?_
    have := h2 n s y hs hy hs1 hy1
    rwa [← Matrix.det_transpose] at this

/-- The iterated kernels: `iterK μ K m` is the kernel of the power `m + 1`. -/
noncomputable def iterK (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => K
  | m + 1 => compK μ K (iterK μ K m)

lemma IntervalMeasure.continuous_iterK (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K)) :
    ∀ m, Continuous (uncurry (iterK μ K m))
  | 0 => hK
  | m + 1 => hμ.continuous_compK hK (hμ.continuous_iterK hK m)

lemma STP.iterK (hμ : IntervalMeasure μ a b) (h : STP (Icc a b) K) (hK : Continuous (uncurry K)) :
    ∀ m, STP (Icc a b) (iterK μ K m)
  | 0 => h
  | m + 1 => STP.compK hμ h (STP.iterK hμ h hK m) hK (hμ.continuous_iterK hK m)

/-- The operator of the composed kernel is the product of the operators. -/
lemma IntervalMeasure.intOp_compK [SFinite μ] (hμ : IntervalMeasure μ a b)
    (hK : Continuous (uncurry K)) (hM : Continuous (uncurry M)) (u : Lp ℝ 2 μ) :
    intOp μ (compK μ K M) u = intOp μ K (intOp μ M u) := by
  have := hμ.finite
  have hu : Integrable u μ := (Lp.memLp u).integrable one_le_two
  refine Lp.ext ?_
  have hKs := hμ.sqKer hK
  have hMs := hμ.sqKer hM
  filter_upwards [intOp_ae (hμ.sqKer (hμ.continuous_compK hK hM)) u,
    intOp_ae hKs (intOp μ M u)] with t h1 h2
  rw [h1, h2, integral_congr_mul (intOp_ae hMs u) (K t)]
  simp only [compK, ← integral_mul_const, ← integral_const_mul]
  have hKt : Continuous (K t) := hK.comp (Continuous.prodMk_right t)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (((hKt.comp continuous_snd).mul (hM.comp continuous_swap)).continuousOn
      (s := Icc a b ×ˢ Icc a b))
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only; ring)
  · have h3 : Integrable (fun p : ℝ × ℝ => C * ‖u p.1‖) (μ.prod μ) :=
      (hu.norm.comp_fst μ).const_mul C
    refine h3.mono' ?_ ?_
    · exact ((hKt.comp continuous_snd).mul (hM.comp continuous_swap)).aestronglyMeasurable.mul
        hu.aestronglyMeasurable.comp_fst
    · have h1 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Icc a b := Measure.quasiMeasurePreserving_fst.ae hμ.ae_mem
      have h2 : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ Icc a b := Measure.quasiMeasurePreserving_snd.ae hμ.ae_mem
      filter_upwards [h1, h2] with p hp1 hp2
      simp only [uncurry]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC p ⟨hp1, hp2⟩) (norm_nonneg _)

end EichlerKernel
