/-
"Classical Foundations", Theorem 3.5(i): the extension of the reconstruction lies in the weighted
Bergman space `A²_k(ℍ)`, and restriction to the imaginary axis identifies `A²_k(ℍ)` with the
reproducing kernel Hilbert space of `(y + y')^{-k}` on `(0, ∞)`, up to a constant factor of the
norm.

The paper cites this. The proof here starts from the reproducing property of `BergmanKernel.lean`.
It gives a bound of `F(τ)` by the norm of `F`, uniform on compact sets, so `A²_k(ℍ)` is closed in
`L²`. With point evaluations at `iy` it is a reproducing kernel space on `(0, ∞)`; the evaluation is
injective by the identity theorem. Its kernel is a multiple of `(y + y')^{-k}`, and a reproducing
kernel space is determined by its kernel.

All of this needs `k > 1`, the condition of the theorem. For `k ≤ 1` no kernel function lies in
`A²_k(ℍ)` (`extension_not_mem_bergman`).
-/
import ClassicalFoundations.BergmanKernel
import ClassicalFoundations.Extension
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace ClassicalFoundations

open Complex Set Filter Topology ComplexConjugate MeasureTheory ContextShadow
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped InnerProductSpace

/-! ### The space `A²_k(ℍ)` -/

/-- `F ∈ A²_k(ℍ)`: `F` is holomorphic on the upper half-plane and `∫ |F|² (Im τ)^{k-2} dx dy` is
finite. -/
structure InBergman (k : ℝ) (F : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ F upperHalfPlaneSet
  memLp : MemLp F 2 (bergMeasure k)

/-- The squared norm `∫ |F(τ)|² (Im τ)^{k-2} dx dy` of `A²_k(ℍ)`. -/
noncomputable def bergNormSq (k : ℝ) (F : ℂ → ℂ) : ℝ := ∫ τ, ‖F τ‖ ^ 2 ∂bergMeasure k

variable {k : ℝ} {F G : ℂ → ℂ}

lemma inner_toLp_berg (hF : MemLp F 2 (bergMeasure k)) (hG : MemLp G 2 (bergMeasure k)) :
    ⟪hF.toLp, hG.toLp⟫_ℂ = ∫ τ, conj (F τ) * G τ ∂bergMeasure k := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with τ h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

lemma ofReal_bergNormSq (k : ℝ) (F : ℂ → ℂ) :
    (bergNormSq k F : ℂ) = ∫ τ, conj (F τ) * F τ ∂bergMeasure k := by
  rw [bergNormSq, ← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun τ => by simp only; rw [conj_mul']; push_cast; rfl)

lemma norm_sq_toLp_berg (hF : MemLp F 2 (bergMeasure k)) : ‖hF.toLp‖ ^ 2 = bergNormSq k F := by
  have h1 := inner_toLp_berg hF hF
  rw [inner_self_eq_norm_sq_to_K, ← ofReal_bergNormSq] at h1
  have h3 : ((‖hF.toLp‖ ^ 2 : ℝ) : ℂ) = (bergNormSq k F : ℝ) := by
    rw [← h1]; push_cast; rfl
  exact_mod_cast h3

lemma inBergman_kerF (hk : 1 < k) {y : ℝ} (hy : 0 < y) : InBergman k (kerF k y) :=
  ⟨differentiableOn_kerF k hy, (memLp_kerF_iff k hy).2 hk⟩

/-- `∫ conj((τ + iy)^{-k}) (τ + iy')^{-k} (Im τ)^{k-2} dx dy = C (y + y')^{-k}`. -/
theorem integral_kerF_kerF (hk : 1 < k) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    ∫ τ, conj (kerF k y τ) * kerF k y' τ ∂bergMeasure k =
      ((bergC k * (y + y') ^ (-k) : ℝ) : ℂ) := by
  rw [integral_kerF_mul hk hy (inBergman_kerF hk hy').holo (inBergman_kerF hk hy').memLp]
  have h0 : 0 < y + y' := add_pos hy hy'
  have h1 : (y : ℂ) * I + y' * I = ((y + y' : ℝ) : ℂ) * I := by push_cast; ring
  have h2 : I ^ (k : ℂ) * I ^ (-(k : ℂ)) = 1 := by
    rw [← cpow_add _ _ I_ne_zero]; simp
  rw [kerF, h1, ofReal_mul_cpow h0 I_ne_zero, ofReal_mul, ofReal_cpow h0.le, ofReal_neg]
  linear_combination (bergC k : ℂ) * ((y + y' : ℝ) : ℂ) ^ (-(k : ℂ)) * h2

/-! ### Point evaluations are bounded -/

lemma measurePreserving_berg (k x : ℝ) :
    MeasurePreserving (fun τ : ℂ => τ + x) (bergMeasure k) (bergMeasure k) := by
  refine ⟨by fun_prop, Measure.ext fun s hs => ?_⟩
  have h0 := isOpen_upperHalfPlaneSet.measurableSet
  have h1 : bergMeasure k = volume.withDensity
      (upperHalfPlaneSet.indicator fun τ => ENNReal.ofReal (τ.im ^ (k - 2))) := by
    rw [bergMeasure, withDensity_indicator h0]
  rw [Measure.map_apply (by fun_prop) hs, h1, withDensity_apply _ hs,
    withDensity_apply _ (hs.preimage (by fun_prop)),
    ← (measurePreserving_add_right volume (x : ℂ)).setLIntegral_comp_preimage hs
      ((measurable_im_rpow _).indicator h0)]
  refine lintegral_congr fun τ => ?_
  by_cases h : τ ∈ upperHalfPlaneSet
  · have h' : τ + x ∈ upperHalfPlaneSet := by simpa [mem_uhp] using h
    rw [indicator_of_mem h, indicator_of_mem h']; simp
  · have h' : τ + x ∉ upperHalfPlaneSet := by simpa [mem_uhp] using h
    rw [indicator_of_notMem h, indicator_of_notMem h']

lemma InBergman.translate (hF : InBergman k F) (x : ℝ) :
    InBergman k (fun τ => F (τ + x)) ∧ bergNormSq k (fun τ => F (τ + x)) = bergNormSq k F := by
  have h1 := measurePreserving_berg k x
  refine ⟨⟨hF.holo.comp (by fun_prop) fun τ hτ => ?_, hF.memLp.comp_measurePreserving h1⟩, ?_⟩
  · simpa [mem_uhp] using hτ
  · exact h1.integral_comp (measurableEmbedding_addRight (x : ℂ)) (fun τ => ‖F τ‖ ^ 2)

/-- `|F(τ)|² ≤ C⁻¹ (2 Im τ)^{-k} ‖F‖²` for `F ∈ A²_k(ℍ)`. -/
theorem InBergman.norm_sq_le (hk : 1 < k) (hF : InBergman k F) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖F τ‖ ^ 2 ≤ (bergC k)⁻¹ * (2 * τ.im) ^ (-k) * bergNormSq k F := by
  have hC := bergC_pos hk
  have key : ∀ {G : ℂ → ℂ}, InBergman k G → ∀ {y : ℝ}, 0 < y →
      ‖G (y * I)‖ ^ 2 ≤ (bergC k)⁻¹ * (2 * y) ^ (-k) * bergNormSq k G := by
    intro G hG y hy
    have hK := inBergman_kerF hk hy
    have h1 := norm_inner_le_norm (𝕜 := ℂ) hK.memLp.toLp hG.memLp.toLp
    rw [inner_toLp_berg, integral_kerF_mul hk hy hG.holo hG.memLp, norm_mul, norm_mul,
      norm_I_cpow, Real.exp_zero, mul_one, norm_real, Real.norm_of_nonneg hC.le] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : bergNormSq k (kerF k y) = bergC k * (2 * y) ^ (-k) := by
      have h4 := integral_kerF_kerF hk hy hy
      rw [← ofReal_bergNormSq] at h4
      rw [two_mul]
      exact ofReal_injective h4
    rw [mul_pow, mul_pow, norm_sq_toLp_berg, norm_sq_toLp_berg, h3] at h2
    have h6 : (bergC k) ^ 2 * ‖G (y * I)‖ ^ 2 ≤
        (bergC k) ^ 2 * ((bergC k)⁻¹ * (2 * y) ^ (-k) * bergNormSq k G) := by
      refine h2.trans (le_of_eq ?_)
      field_simp
    exact le_of_mul_le_mul_left h6 (by positivity)
  obtain ⟨h1, h2⟩ := hF.translate τ.re
  have h3 := key h1 hτ
  rw [h2] at h3
  have h4 : (τ.im : ℂ) * I + τ.re = τ := by rw [add_comm]; exact re_add_im τ
  rwa [h4] at h3

/-! ### Completeness -/

lemma bergMeasure_ae_mem (k : ℝ) : ∀ᵐ τ ∂bergMeasure k, τ ∈ upperHalfPlaneSet :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem isOpen_upperHalfPlaneSet.measurableSet)

/-- Two holomorphic functions that agree almost everywhere for `bergMeasure k` agree on the upper
half-plane. -/
lemma eqOn_of_ae_berg (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ G upperHalfPlaneSet) (h : F =ᵐ[bergMeasure k] G) :
    EqOn F G upperHalfPlaneSet := by
  have h0 := isOpen_upperHalfPlaneSet.measurableSet
  have h1 : F =ᵐ[volume.restrict upperHalfPlaneSet] G := by
    have h2 := (ae_withDensity_iff (measurable_im_rpow (k - 2))).1 h
    filter_upwards [h2, ae_restrict_mem h0] with τ h3 h4
    exact h3 (by simpa using Real.rpow_pos_of_pos h4 (k - 2))
  exact Measure.eqOn_open_of_ae_eq h1 isOpen_upperHalfPlaneSet hF.continuousOn hG.continuousOn

/-- `A²_k(ℍ)` as a subspace of `L²`. -/
noncomputable def bergman (k : ℝ) : Submodule ℂ (Lp ℂ 2 (bergMeasure k)) where
  carrier := {f | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F upperHalfPlaneSet ∧ f =ᵐ[bergMeasure k] F}
  zero_mem' := ⟨fun _ => 0, differentiableOn_const _, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro f g ⟨F, h1, h2⟩ ⟨G, h3, h4⟩
    exact ⟨fun τ => F τ + G τ, h1.add h3, (Lp.coeFn_add f g).trans (h2.add h4)⟩
  smul_mem' := by
    rintro c f ⟨F, h1, h2⟩
    exact ⟨fun τ => c * F τ, h1.const_mul c, (Lp.coeFn_smul c f).trans (h2.const_smul c)⟩

lemma toLp_mem_bergman (hF : InBergman k F) : hF.memLp.toLp ∈ bergman k :=
  ⟨F, hF.holo, hF.memLp.coeFn_toLp⟩

lemma exists_inBergman {f : Lp ℂ 2 (bergMeasure k)} (hf : f ∈ bergman k) :
    ∃ F, ∃ h : InBergman k F, h.memLp.toLp = f := by
  obtain ⟨F, h1, h2⟩ := hf
  refine ⟨F, ⟨h1, (memLp_congr_ae h2).1 (Lp.memLp f)⟩, ?_⟩
  exact Lp.ext ((MemLp.coeFn_toLp _).trans h2.symm)

/-- `A²_k(ℍ)` is closed in `L²`, for `k > 1`. -/
theorem isClosed_bergman (hk : 1 < k) : IsClosed (bergman k : Set (Lp ℂ 2 (bergMeasure k))) := by
  refine IsSeqClosed.isClosed fun f f₀ hf hlim => ?_
  choose F hF hFf using fun n => exists_inBergman (hf n)
  have hC := bergC_pos hk
  have hd : ∀ n m, InBergman k (fun τ => F n τ - F m τ) := fun n m =>
    ⟨(hF n).holo.sub (hF m).holo, (hF n).memLp.sub (hF m).memLp⟩
  have hdn : ∀ n m, bergNormSq k (fun τ => F n τ - F m τ) = dist (f n) (f m) ^ 2 := by
    intro n m
    rw [← norm_sq_toLp_berg (hd n m).memLp, dist_eq_norm, ← hFf n, ← hFf m, ← MemLp.toLp_sub]
    rfl
  have hcau : CauchySeq f := hlim.cauchySeq
  have hb : ∀ δ > 0, UniformCauchySeqOn F atTop {τ : ℂ | δ ≤ τ.im} := by
    intro δ hδ
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set M := (bergC k)⁻¹ * (2 * δ) ^ (-k) with hM
    have hM0 : 0 < M := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcau (ε / √M) (by positivity)
    refine ⟨N, fun m hm n hn τ hτ => ?_⟩
    have hτ : δ ≤ τ.im := hτ
    have h1 := (hd m n).norm_sq_le hk (hδ.trans_le hτ)
    rw [hdn] at h1
    have h2 := hN m hm n hn
    have h3 : (bergC k)⁻¹ * (2 * τ.im) ^ (-k) ≤ M := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hC.le)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    calc ‖F m τ - F n τ‖ ^ 2 ≤ M * dist (f m) (f n) ^ 2 :=
          h1.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
      _ < M * (ε / √M) ^ 2 := by
          refine mul_lt_mul_of_pos_left ?_ hM0
          exact pow_lt_pow_left₀ h2 dist_nonneg two_ne_zero
      _ = ε ^ 2 := by rw [div_pow, Real.sq_sqrt hM0.le]; field_simp
  have hp : ∀ τ : ℂ, 0 < τ.im → ∃ l, Tendsto (fun n => F n τ) atTop (𝓝 l) := fun τ hτ =>
    cauchySeq_tendsto_of_complete ((hb τ.im hτ).cauchySeq (le_refl τ.im))
  choose! F₀ hF₀ using hp
  have hunif : TendstoLocallyUniformlyOn F F₀ atTop upperHalfPlaneSet := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet]
    intro K hK hKc
    obtain rfl | hne := K.eq_empty_or_nonempty
    · exact tendstoUniformlyOn_empty
    obtain ⟨τ₀, h0, hmin⟩ := hKc.exists_isMinOn hne continuous_im.continuousOn
    have h1 := (hb τ₀.im (hK h0)).tendstoUniformlyOn_of_tendsto (f := F₀) fun τ hτ =>
      hF₀ τ ((hK h0).trans_le hτ)
    exact h1.mono fun τ hτ => hmin hτ
  refine ⟨F₀, hunif.differentiableOn (.of_forall fun n => (hF n).holo) isOpen_upperHalfPlaneSet, ?_⟩
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hall : ∀ᵐ τ ∂bergMeasure k, ∀ n, f n τ = F n τ := ae_all_iff.2 fun n => by
    have := (hF n).memLp.coeFn_toLp
    rw [hFf n] at this
    exact this
  filter_upwards [hae, hall, bergMeasure_ae_mem k] with τ h1 h2 h3
  refine tendsto_nhds_unique h1 ?_
  simp_rw [h2]
  exact (hF₀ τ h3).comp hns.tendsto_atTop

/-! ### The reproducing kernel space on the imaginary axis -/

/-- The kernel `(y + y')^{-k}` on `(0, ∞)`, with complex scalars, as a matrix of operators of `ℂ`,
which is the form in which Mathlib takes a kernel. -/
noncomputable def eichlerMatC (k : ℝ) : Matrix (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun y y' => (((y : ℝ) + y') ^ (-k) : ℝ) • ContinuousLinearMap.id ℂ ℂ

/-- The element `C^{-1/2} i^k (τ + iy)^{-k}` of `A²_k(ℍ)`. -/
noncomputable def axisVec (hk : 1 < k) (y : Ioi (0 : ℝ)) : bergman k :=
  ⟨(((√(bergC k) : ℝ) : ℂ)⁻¹ * I ^ (k : ℂ)) • (inBergman_kerF hk y.2).memLp.toLp,
    (bergman k).smul_mem _ (toLp_mem_bergman (inBergman_kerF hk y.2))⟩

/-- The scalar product with `axisVec y` is `C^{1/2}` times the evaluation at `iy`. -/
lemma inner_axisVec (hk : 1 < k) (y : Ioi (0 : ℝ)) (hF : InBergman k F) :
    ⟪axisVec hk y, ⟨hF.memLp.toLp, toLp_mem_bergman hF⟩⟫_ℂ = √(bergC k) * F ((y : ℝ) * I) := by
  have hC := bergC_pos hk
  have h1 : conj (I ^ (k : ℂ)) * I ^ (k : ℂ) = 1 := by
    rw [conj_mul', norm_I_cpow]; simp
  have h2 : (√(bergC k) : ℂ) * √(bergC k) = bergC k := by
    rw [← ofReal_mul, Real.mul_self_sqrt hC.le]
  have h3 : (√(bergC k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hC)
  rw [Submodule.coe_inner]
  simp only [axisVec]
  rw [inner_smul_left, inner_toLp_berg, integral_kerF_mul hk y.2 hF.holo hF.memLp, map_mul,
    map_inv₀, conj_ofReal]
  rw [← h2]
  field_simp
  linear_combination F ((y : ℝ) * I) * h1

lemma eq_zero_of_inner_axisVec (hk : 1 < k) {f : bergman k}
    (h : ∀ y, ⟪axisVec hk y, f⟫_ℂ = 0) : f = 0 := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨F, hF, rfl⟩ := exists_inBergman hf
  have h1 : EqOn F (fun _ => 0) upperHalfPlaneSet :=
    eqOn_of_axis hF.holo (differentiableOn_const _) fun t ht => by
      have h2 := h ⟨t, ht⟩
      rw [inner_axisVec hk _ hF] at h2
      exact (mul_eq_zero.1 h2).resolve_left
        (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (bergC_pos hk)))
  refine Subtype.ext (Lp.ext ((hF.memLp.coeFn_toLp).trans ?_))
  filter_upwards [bergMeasure_ae_mem k, Lp.coeFn_zero ℂ 2 (bergMeasure k)] with τ h2 h3
  rw [h1 h2]
  exact h3.symm

/-- `A²_k(ℍ)` as a space of functions on `(0, ∞)`: `F` is sent to `y ↦ C^{1/2} F(iy)`. -/
@[reducible] noncomputable def bergmanRKHS (hk : 1 < k) : RKHS ℂ (bergman k) (Ioi (0 : ℝ)) ℂ where
  coeCLM := ContinuousLinearMap.pi fun y => innerSL ℂ (axisVec hk y)
  coeCLM_injective := by
    intro f g h
    refine sub_eq_zero.1 (eq_zero_of_inner_axisVec hk fun y => ?_)
    have h1 := congrFun h y
    simp only [ContinuousLinearMap.coe_pi', innerSL_apply_apply] at h1
    rw [inner_sub_right, h1, sub_self]

lemma completeSpace_bergman (hk : 1 < k) : CompleteSpace (bergman k) :=
  (isClosed_bergman hk).completeSpace_coe

/-- The kernel of `A²_k(ℍ)`, as a space of functions on `(0, ∞)`, is `(y + y')^{-k}`. -/
theorem kernel_bergman (hk : 1 < k) :
    letI := bergmanRKHS hk
    haveI := completeSpace_bergman hk
    RKHS.kernel (bergman k) = eichlerMatC k := by
  let _ := bergmanRKHS hk
  have := completeSpace_bergman hk
  have h0 : ∀ (f : bergman k) (y : Ioi (0 : ℝ)), f y = ⟪axisVec hk y, f⟫_ℂ := fun f y => rfl
  have h1 : ∀ (y : Ioi (0 : ℝ)) (v : ℂ), RKHS.kerFun (bergman k) y v = v • axisVec hk y := by
    intro y v
    refine ext_inner_right ℂ fun f => ?_
    rw [RKHS.kerFun_inner, h0, inner_smul_left, RCLike.inner_apply, mul_comm]
  ext x y
  rw [← RKHS.kerFun_apply, h1, h0, inner_smul_right, one_mul]
  have h2 : axisVec hk y = (((√(bergC k) : ℝ) : ℂ)⁻¹ * I ^ (k : ℂ)) •
      (⟨(inBergman_kerF hk y.2).memLp.toLp, toLp_mem_bergman (inBergman_kerF hk y.2)⟩ :
        bergman k) := rfl
  have h3 : I ^ (k : ℂ) * I ^ (-(k : ℂ)) = 1 := by
    rw [← cpow_add _ _ I_ne_zero]; simp
  have h4 : (√(bergC k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (bergC_pos hk))
  have h5 : 0 < (x : ℝ) + y := add_pos x.2 y.2
  have h6 : ((x : ℝ) : ℂ) * I + (y : ℝ) * I = (((x : ℝ) + y : ℝ) : ℂ) * I := by push_cast; ring
  rw [h2, inner_smul_right, inner_axisVec hk x (inBergman_kerF hk y.2), kerF, h6,
    ofReal_mul_cpow h5 I_ne_zero]
  simp only [eichlerMatC, Matrix.of_apply, smul_apply,
    ContinuousLinearMap.id_apply, real_smul, mul_one]
  rw [ofReal_cpow h5.le, ofReal_neg]
  field_simp
  linear_combination ((x + y : ℝ) : ℂ) ^ (-(k : ℂ)) * h3

/-- **Theorem 3.5(i), step 1 of the proof.** Let `k > 1` and let `H` be the reproducing kernel
Hilbert space of `(y + y')^{-k}` on `(0, ∞)`, with complex scalars. Restriction to the imaginary
axis maps `A²_k(ℍ)` onto `H`, and `‖F‖²_{A²} = C ‖f‖²_H` with `C = 4π 2^{-k} / (k-1)` when
`f(y) = F(iy)`. For given `f` the function `F` is unique, even among all holomorphic functions on
the upper half-plane. -/
theorem bergman_restriction (hk : 1 < k) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H (Ioi (0 : ℝ)) ℂ]
    (hker : RKHS.kernel H = eichlerMatC k) :
    (∀ F : ℂ → ℂ, InBergman k F → ∃ f : H, (∀ y : Ioi (0 : ℝ), f y = F ((y : ℝ) * I)) ∧
      bergNormSq k F = bergC k * ‖f‖ ^ 2) ∧
    ∀ f : H, ∃ F : ℂ → ℂ, InBergman k F ∧ (∀ y : Ioi (0 : ℝ), F ((y : ℝ) * I) = f y) ∧
      bergNormSq k F = bergC k * ‖f‖ ^ 2 ∧
      ∀ G : ℂ → ℂ, DifferentiableOn ℂ G upperHalfPlaneSet →
        (∀ y : Ioi (0 : ℝ), G ((y : ℝ) * I) = f y) → EqOn G F upperHalfPlaneSet := by
  let _ := bergmanRKHS hk
  have := completeSpace_bergman hk
  have hC := bergC_pos hk
  have hs : (√(bergC k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hC)
  set e := RKHS.equiv ((kernel_bergman hk).trans hker.symm) with he
  have he1 : ∀ (F : ℂ → ℂ) (hF : InBergman k F) (y : Ioi (0 : ℝ)),
      e ⟨hF.memLp.toLp, toLp_mem_bergman hF⟩ y = √(bergC k) * F ((y : ℝ) * I) := by
    intro F hF y
    rw [he, RKHS.coe_equiv]
    exact inner_axisVec hk y hF
  have hn : ∀ (F : ℂ → ℂ) (hF : InBergman k F),
      ‖(√(bergC k) : ℂ)⁻¹ • e ⟨hF.memLp.toLp, toLp_mem_bergman hF⟩‖ ^ 2 =
        (bergC k)⁻¹ * bergNormSq k F := by
    intro F hF
    rw [norm_smul, e.norm_map, mul_pow, ← norm_sq_toLp_berg hF.memLp, norm_inv, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hC.le]
    rfl
  have hv : ∀ (F : ℂ → ℂ) (hF : InBergman k F) (y : Ioi (0 : ℝ)),
      ((√(bergC k) : ℂ)⁻¹ • e ⟨hF.memLp.toLp, toLp_mem_bergman hF⟩) y = F ((y : ℝ) * I) := by
    intro F hF y
    rw [RKHS.coe_smul, Pi.smul_apply, he1 F hF, smul_eq_mul, inv_mul_cancel_left₀ hs]
  refine ⟨fun F hF => ⟨_, hv F hF, ?_⟩, fun f => ?_⟩
  · rw [hn F hF]; field_simp
  · obtain ⟨F, hF, h1⟩ := exists_inBergman (e.symm ((√(bergC k) : ℂ) • f)).2
    have h2 : (√(bergC k) : ℂ)⁻¹ • e ⟨hF.memLp.toLp, toLp_mem_bergman hF⟩ = f := by
      have h3 : (⟨hF.memLp.toLp, toLp_mem_bergman hF⟩ : bergman k) =
          e.symm ((√(bergC k) : ℂ) • f) := Subtype.ext h1
      rw [h3, e.apply_symm_apply, smul_smul, inv_mul_cancel₀ hs, one_smul]
    have h4 : ∀ y : Ioi (0 : ℝ), F ((y : ℝ) * I) = f y := fun y => by rw [← hv F hF y, h2]
    refine ⟨F, hF, h4, ?_, fun G hG h5 => ?_⟩
    · rw [← h2, hn F hF]; field_simp
    · exact eqOn_of_axis hG hF.holo fun t ht => by
        rw [h5 ⟨t, ht⟩, h4 ⟨t, ht⟩]

/-- The space `H` of `bergman_restriction` exists. -/
theorem exists_rkhsC (hk : 1 < k) : ∃ (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (_ : RKHS ℂ H (Ioi (0 : ℝ)) ℂ),
      RKHS.kernel H = eichlerMatC k := by
  let _ := bergmanRKHS hk
  have := completeSpace_bergman hk
  exact ⟨bergman k, inferInstance, inferInstance, inferInstance, inferInstance, kernel_bergman hk⟩

/-! ### The reconstruction -/

variable {ι : Type*} [Fintype ι] {α : ι → ℂ} {y : ι → ℝ}

/-- **Theorem 3.5(i).** For `k > 1` the extension `f̂*` of the reconstruction lies in `A²_k(ℍ)`, and
`‖f̂*‖² = C ∑ α_i conj(α_j) (y_i + y_j)^{-k}`, which is `C` times the squared norm of `f*` in the
reproducing kernel space. -/
theorem extension_mem_bergman (hk : 1 < k) (hy : ∀ j, 0 < y j) :
    InBergman k (extension k α y) ∧ ((bergNormSq k (extension k α y) : ℝ) : ℂ) =
      bergC k * ∑ i, ∑ j, conj (α i) * α j * (((y i + y j) ^ (-k) : ℝ) : ℂ) := by
  have h1 : ∀ j, MemLp (fun τ => α j * kerF k (y j) τ) 2 (bergMeasure k) := fun j =>
    (inBergman_kerF hk (hy j)).memLp.const_mul (α j)
  have h2 : MemLp (extension k α y) 2 (bergMeasure k) :=
    (memLp_finsetSum Finset.univ fun j _ => h1 j).const_mul (I ^ (k : ℂ))
  refine ⟨⟨extension_differentiableOn hy, h2⟩, ?_⟩
  rw [ofReal_bergNormSq]
  have h3 : ∀ τ, conj (extension k α y τ) * extension k α y τ =
      ∑ i, ∑ j, conj (α i) * α j * (conj (kerF k (y i) τ) * kerF k (y j) τ) := by
    intro τ
    have h4 : conj (I ^ (k : ℂ)) * I ^ (k : ℂ) = 1 := by
      rw [conj_mul', norm_I_cpow]; simp
    have h5 : extension k α y τ = I ^ (k : ℂ) * ∑ j, α j * kerF k (y j) τ := rfl
    rw [h5, map_mul, mul_mul_mul_comm, h4, one_mul, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  have h6 : ∀ i j, Integrable (fun τ => conj (α i) * α j *
      (conj (kerF k (y i) τ) * kerF k (y j) τ)) (bergMeasure k) := fun i j =>
    ((inBergman_kerF hk (hy i)).memLp.star.integrable_mul
      (inBergman_kerF hk (hy j)).memLp).const_mul _
  simp_rw [h3]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h6 i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h6 i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_kerF_kerF hk (hy i) (hy j)]
  push_cast; ring

/-- **Theorem 3.5(i) needs `k > 1`.** For `k ≤ 1` the extension of a single kernel function
`f*(t) = (t + s)^{-k}` does not lie in `A²_k(ℍ)`. -/
theorem extension_not_mem_bergman (hk : k ≤ 1) {s : ℝ} (hs : 0 < s) :
    ¬ InBergman k (extension k (fun _ : Fin 1 => 1) fun _ => s) := by
  intro h
  refine not_lt.2 hk ((memLp_kerF_iff k hs).1 ?_)
  have h1 : kerF k s =
      fun τ => I ^ (-(k : ℂ)) * extension k (fun _ : Fin 1 => 1) (fun _ => s) τ := by
    funext τ
    have h3 : I ^ (-(k : ℂ)) * I ^ (k : ℂ) = 1 := by
      rw [← cpow_add _ _ I_ne_zero]; simp
    simp only [extension, Finset.univ_unique, Finset.sum_singleton, one_mul]
    rw [← mul_assoc, h3, one_mul, kerF]
  rw [h1]
  exact h.memLp.const_mul _

end ClassicalFoundations
