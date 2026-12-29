/-
"The Measure Deformation Bridge", Sections 1.2 and 5: on the whole line `T_PT = h(L_k)`.

The operator `T_PT` on `L²(ℝ)` is convolution by `(2cosh(u/2))^{-k}`. The Fourier transform takes it
to multiplication by the symbol `σ̂(2πξ)` and takes `-∂_t² + V_0` to multiplication by
`V_0 + (2πξ)²`. So `T_PT` is the function `h` of `-∂_t² + V_0 = U L_k U⁻¹`, with
`h(V_0 + ξ²) = σ̂(ξ)`. The function `h` is defined for complex arguments by the continued symbol, so
that `h(0)`, the value at the ground state below the threshold, is `Γ(1/2) Γ(k-1/2)/Γ(k)`.

* `line_spec`: `T_PT` is a bounded operator on `L²(ℝ)`, given by the convolution integral at almost
  every point.
* `hFun_add_sq`, `hFun_zero`: `h(V_0 + ξ²) = σ̂(ξ)` for complex `ξ`, and `h(0)`.
* `line_symbol`: `T_PT = h(-∂_t² + V_0)` in the Fourier picture; `line_recency`: the same for `L_k`
  itself.
* `line_commute`, `line_commute_recency`: `T_PT` commutes with `-∂_t² + V_0`, and `U⁻¹ T_PT U` with
  `L_k`, in contrast to a bounded interval (`impl_not_commute`).
-/
import MeasureDeformation.Spectrum
import MeasureDeformation.Threshold
import Mathlib.Analysis.Fourier.Convolution

namespace MeasureDeformation

open MeasureTheory Filter Topology Set LinearPMap FourierTransform
open EichlerKernel (ptFun symb)
open scoped InnerProductSpace ContDiff ComplexConjugate Convolution

/-! ### The Fourier transform on `L¹ ∩ L²` -/

/-- The complex conjugate of a test function. -/
noncomputable def testConj (φ : TestFun univ) : TestFun univ :=
  ⟨fun t => conj ((φ : ℝ → ℂ) t), Complex.conjCLE.contDiff.comp (test_contDiff φ),
    (test_compact φ).comp_left (g := fun z : ℂ => conj z) (by simp), subset_univ _⟩

lemma ft_symm_test (φ : TestFun univ) :
    ft.symm (toL2 φ) =ᵐ[volume] fun x => conj (𝓕 (testConj φ : ℝ → ℂ) x) := by
  set F := (test_compact φ).toSchwartzMap (test_contDiff φ) with hF
  have h2 : ft.symm (F.toLp 2) = (𝓕⁻ F).toLp 2 := SchwartzMap.toLp_fourierInv_eq F
  change ft.symm (F.toLp 2) =ᵐ[volume] _
  rw [h2]
  refine (SchwartzMap.coeFn_toLp (𝓕⁻ F) 2).trans (.of_forall fun x => ?_)
  rw [SchwartzMap.fourierInv_coe]
  change 𝓕⁻ (φ : ℝ → ℂ) x = _
  rw [Real.fourierInv_eq', Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [smul_eq_mul, map_mul, testConj, Complex.conj_conj, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_ofReal]
  congr 2
  push_cast
  ring

/-- For `f ∈ L¹ ∩ L²` the Fourier transform on `L²` is given by the integral. -/
lemma ft_of_integrable {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 volume) :
    ft (h2.toLp f) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) h1
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    hc.locallyIntegrable fun g hg hgc => ?_
  set φ : TestFun univ := ⟨fun t => (g t : ℂ), Complex.ofRealCLM.contDiff.comp hg,
    hgc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp), subset_univ _⟩ with hφ
  have h3 : ⟪toL2 φ, ft (h2.toLp f)⟫_ℂ = ⟪ft.symm (toL2 φ), h2.toLp f⟫_ℂ := by
    rw [← ft.inner_map_map (ft.symm (toL2 φ)), ft.apply_symm_apply]
  have h4 : testConj φ = φ := by ext t; simp [testConj, hφ]
  have h5 : ∫ x, 𝓕 (φ : ℝ → ℂ) x • f x = ∫ x, (φ : ℝ → ℂ) x • 𝓕 f x := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      (e := Real.fourierChar) (μ := volume) (ν := volume) (f := (φ : ℝ → ℂ)) (g := f)
      Real.continuous_fourierChar
      (by exact continuous_inner)
      ((test_continuous φ).integrable_of_hasCompactSupport (test_compact φ)) h1
    rw [flip_innerₗ] at this
    exact this
  rw [inner_toL2, L2.inner_def] at h3
  have h6 : ∫ x, ⟪(ft.symm (toL2 φ) : ℝ → ℂ) x, (h2.toLp f : ℝ → ℂ) x⟫_ℂ =
      ∫ x, 𝓕 (φ : ℝ → ℂ) x • f x := by
    refine integral_congr_ae ?_
    filter_upwards [ft_symm_test φ, h2.coeFn_toLp] with x h7 h8
    rw [h7, h8, h4, RCLike.inner_apply, Complex.conj_conj, smul_eq_mul, mul_comm]
  rw [h6, h5] at h3
  simpa [hφ] using h3

/-! ### The convolution operator -/

variable {k : ℝ}

/-- `(T_PT u)(t) = ∫ (2cosh((t-s)/2))^{-k} u(s) ds` over the whole line. -/
noncomputable def convPT (k : ℝ) (u : ℝ → ℂ) (t : ℝ) : ℂ := ∫ s, (ptFun k (t - s) : ℂ) * u s

/-- The multiplier `σ̂(2πξ)`. -/
noncomputable def lineMul (k ξ : ℝ) : ℂ := (symb k (2 * Real.pi * ξ) : ℂ)

lemma fourier_ptFun (hk : 0 < k) (ξ : ℝ) :
    𝓕 (fun u => (ptFun k u : ℂ)) ξ = lineMul k ξ := by
  rw [Real.fourier_eq', lineMul, ← EichlerKernel.integral_ptFun_exp hk]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  simp
  ring

lemma integrable_ptFunC (hk : 0 < k) : Integrable fun u => (ptFun k u : ℂ) :=
  (EichlerKernel.integrable_ptFun hk).ofReal

lemma continuous_lineMul (hk : 0 < k) : Continuous (lineMul k) := by
  have h : lineMul k = 𝓕 (fun u => (ptFun k u : ℂ)) := funext fun ξ => (fourier_ptFun hk ξ).symm
  rw [h]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) (integrable_ptFunC hk)

lemma lineMul_bound (hk : 0 < k) (ξ : ℝ) : ‖lineMul k ξ‖ ≤ symb k 0 := by
  rw [lineMul, Complex.norm_real, Real.norm_of_nonneg (EichlerKernel.symb_pos hk _).le]
  exact EichlerKernel.symb_le_zero hk _

/-- **`T_PT` on the whole line**, as a bounded operator on `L²(ℝ)`. It is defined by its Fourier
multiplier; `line_spec` says that it is the convolution operator. -/
noncomputable def lineOp (hk : 0 < k) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (ft.symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
    mulB (lineMul k) (continuous_lineMul hk).measurable (symb k 0) (lineMul_bound hk) ∘L
      (ft : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))

lemma ft_lineOp (hk : 0 < k) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ft (lineOp hk u) =ᵐ[volume] fun ξ => lineMul k ξ * ft u ξ := by
  have h : ft (lineOp hk u) = mulB (lineMul k) (continuous_lineMul hk).measurable (symb k 0)
      (lineMul_bound hk) (ft u) := ft.apply_symm_apply _
  rw [h]
  exact mulB_ae _ _ _

lemma convPT_eq_convolution (k : ℝ) (u : ℝ → ℂ) :
    convPT k u = u ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] fun t => (ptFun k t : ℂ) := by
  funext t
  exact integral_congr_ae (.of_forall fun s => mul_comm _ _)

lemma integrable_convPT_test (hk : 0 < k) (φ : TestFun univ) : Integrable (convPT k φ) := by
  rw [convPT_eq_convolution]
  exact ((test_continuous φ).integrable_of_hasCompactSupport
    (test_compact φ)).integrable_convolution _ (integrable_ptFunC hk)

lemma memLp_convPT_test (hk : 0 < k) (φ : TestFun univ) : MemLp (convPT k φ) 2 volume := by
  have hi := integrable_convPT_test hk φ
  obtain ⟨C, hC⟩ := (test_continuous φ).bounded_above_of_compact_support (test_compact φ)
  have hb : ∀ t, ‖convPT k φ t‖ ≤ (∫ u, ptFun k u) * C := fun t => by
    have h1 : ∫ s, ptFun k (t - s) * C = (∫ u, ptFun k u) * C := by
      rw [integral_mul_const, integral_sub_left_eq_self (ptFun k) volume t]
    rw [← h1]
    refine norm_integral_le_of_norm_le
      (((EichlerKernel.integrable_ptFun hk).comp_sub_left t).mul_const C) (.of_forall fun s => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (EichlerKernel.ptFun_pos k _).le]
    exact mul_le_mul_of_nonneg_left (hC s) (EichlerKernel.ptFun_pos k _).le
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine (hi.norm.const_mul ((∫ u, ptFun k u) * C)).mono'
    (hi.aestronglyMeasurable.norm.pow 2) (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

/-- On test functions the operator is the convolution integral. -/
lemma lineOp_test (hk : 0 < k) (φ : TestFun univ) :
    lineOp hk (toL2 φ) = (memLp_convPT_test hk φ).toLp _ := by
  refine ft.injective (Lp.ext ((ft_lineOp hk _).trans ?_))
  filter_upwards [ft_test φ, ft_of_integrable (integrable_convPT_test hk φ)
    (memLp_convPT_test hk φ)] with ξ h1 h2
  rw [h1, h2, convPT_eq_convolution,
    Real.fourier_mul_convolution_eq ((test_continuous φ).integrable_of_hasCompactSupport
      (test_compact φ)) (integrable_ptFunC hk), fourier_ptFun hk, mul_comm]

lemma memLp_ptFun (hk : 0 < k) : MemLp (fun u => (ptFun k u : ℂ)) 2 volume := by
  have hi := integrable_ptFunC hk
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine (EichlerKernel.integrable_ptFun (k := 2 * k) (by positivity)).congr
    (.of_forall fun u => ?_)
  simp only [Complex.norm_real, ptFun]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (EichlerKernel.two_cosh_pos _).le _),
    ← Real.rpow_natCast, ← Real.rpow_mul (EichlerKernel.two_cosh_pos _).le]
  congr 1
  push_cast; ring

/-- **`T_PT` on the whole line is the convolution operator**: for every `u ∈ L²(ℝ)`,
`(T_PT u)(t) = ∫ (2cosh((t-s)/2))^{-k} u(s) ds` for almost every `t`. -/
theorem line_spec (hk : 0 < k) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    lineOp hk u =ᵐ[volume] convPT k u := by
  have hsl : ∀ t, MemLp (fun s => (ptFun k (t - s) : ℂ)) 2 volume := fun t =>
    (memLp_ptFun hk).comp_measurePreserving (Measure.measurePreserving_sub_left volume t)
  have hint : ∀ t, Integrable fun s => (ptFun k (t - s) : ℂ) * u s := fun t =>
    (hsl t).integrable_mul (Lp.memLp u)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => (ptFun k (p.1 - p.2) : ℂ) * u p.2)
      (volume.prod volume) := by
    refine Continuous.aestronglyMeasurable ?_ |>.mul (Lp.aestronglyMeasurable u).comp_snd
    exact Complex.continuous_ofReal.comp ((EichlerKernel.continuous_ptFun k).comp (by fun_prop))
  -- the integral is bounded by Cauchy-Schwarz
  obtain ⟨B, hB⟩ : ∃ B, ∀ t, ∫ s, ‖(ptFun k (t - s) : ℂ) * u s‖ ≤ B := by
    set v : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp u).norm.toLp _ with hv
    have hm : MemLp (ptFun k) 2 volume := (memLp_ptFun hk).re
    refine ⟨‖hm.toLp _‖ * ‖v‖, fun t => ?_⟩
    have ht : MemLp (fun s => ptFun k (t - s)) 2 volume :=
      hm.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)
    have h1 : ∫ s, ‖(ptFun k (t - s) : ℂ) * u s‖ = ⟪ht.toLp _, v⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ht.coeFn_toLp, (Lp.memLp u).norm.coeFn_toLp] with s h2 h3
      rw [h2, h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (EichlerKernel.ptFun_pos k _).le]
      simp [mul_comm]
    have h2 : ‖ht.toLp _‖ = ‖hm.toLp _‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      congr 1
      exact eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
        (Measure.measurePreserving_sub_left volume t)
    rw [h1, ← h2]
    exact real_inner_le_norm _ _
  have hcm : AEStronglyMeasurable (convPT k u) volume := hmeas.integral_prod_right'
  have hcb : ∀ t, ‖convPT k u t‖ ≤ B := fun t => (norm_integral_le_integral_norm _).trans (hB t)
  have hloc : LocallyIntegrable (convPT k u) volume :=
    (memLp_top_of_bound hcm B (.of_forall hcb)).locallyIntegrable le_top
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two) hloc
    fun g hg hgc => ?_
  set φ : TestFun univ := ⟨fun t => (g t : ℂ), Complex.ofRealCLM.contDiff.comp hg,
    hgc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp), subset_univ _⟩ with hφ
  have hφi : Integrable (φ : ℝ → ℂ) :=
    (test_continuous φ).integrable_of_hasCompactSupport (test_compact φ)
  -- the operator is symmetric, because the multiplier is real
  have h1 : ⟪toL2 φ, lineOp hk u⟫_ℂ = ⟪lineOp hk (toL2 φ), u⟫_ℂ := by
    rw [← ft.inner_map_map, ← ft.inner_map_map (lineOp hk (toL2 φ)), L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ft_lineOp hk u, ft_lineOp hk (toL2 φ)] with ξ h2 h3
    rw [h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, lineMul, Complex.conj_ofReal]
    ring
  rw [lineOp_test, inner_toL2, L2.inner_def] at h1
  have h2 : ∫ t, conj ((φ : ℝ → ℂ) t) * lineOp hk u t = ∫ t, g t • lineOp hk u t := by
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp [hφ]
  have h3 : ∫ t, ⟪((memLp_convPT_test hk φ).toLp _ : ℝ → ℂ) t, u t⟫_ℂ =
      ∫ t, ∫ s, (g s : ℂ) * ((ptFun k (s - t) : ℂ) * u t) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_convPT_test hk φ).coeFn_toLp] with t h4
    rw [h4, RCLike.inner_apply, convPT, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [map_mul, Complex.conj_ofReal, hφ]
    rw [← EichlerKernel.ptFun_neg k (t - s), neg_sub]
    ring
  have h4 : Integrable (Function.uncurry fun s t : ℝ => (g s : ℂ) * ((ptFun k (s - t) : ℂ) * u t))
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun s t : ℝ =>
        (g s : ℂ) * ((ptFun k (s - t) : ℂ) * u t)) (volume.prod volume) :=
      (hφi.aestronglyMeasurable.comp_fst).mul hmeas
    rw [integrable_prod_iff hm]
    refine ⟨.of_forall fun s => (hint s).const_mul (g s : ℂ), ?_⟩
    refine (hφi.norm.mul_const B).mono' hm.norm.integral_prod_right' (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry]
    simp_rw [norm_mul (g s : ℂ)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB s) (norm_nonneg _)
  rw [h2, h3, ← integral_integral_swap h4] at h1
  rw [h1]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [convPT]
  rw [integral_const_mul, Complex.real_smul]

/-! ### `T_PT = h(L_k)` -/

/-- The function `h` of Section 5, for complex `l`: the continued symbol at `ξ = √(l - V_0)`, where
`V_0 = (k-1)²/4`. The symbol is even, so the choice of the root does not matter (`hFun_add_sq`). The
poles of the Gamma functions are at real `l ≤ V_0 - k²/4`, which is negative for `k > 1/2`; there
the value is `0` by convention. -/
noncomputable def hFun (k : ℝ) (l : ℂ) : ℂ := symbC k ((l - V0 k) ^ ((2 : ℕ) : ℂ)⁻¹)

/-- `h(V_0 + ξ²) = Γ(k/2-iξ) Γ(k/2+iξ)/Γ(k)` for every complex `ξ`. -/
theorem hFun_add_sq (k : ℝ) (ξ : ℂ) : hFun k (V0 k + ξ ^ 2) = symbC k ξ := by
  rw [hFun, add_sub_cancel_left]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (Complex.cpow_nat_inv_pow (ξ ^ 2) two_ne_zero) with h | h <;>
    rw [h]
  exact symbC_neg k ξ

/-- **The value of `h` at the ground state** (Section 5): `h(0) = Γ(1/2) Γ(k-1/2)/Γ(k)`. -/
theorem hFun_zero (k : ℝ) :
    hFun k 0 = (Real.Gamma (1 / 2) * Real.Gamma (k - 1 / 2) / Real.Gamma k : ℝ) := by
  rw [← symbol_ground, ← hFun_add_sq]
  congr 1
  rw [V0, div_pow, mul_pow, Complex.I_sq]
  push_cast; ring

lemma hFun_fmul (k ξ : ℝ) : hFun k (fmul (V0 k) ξ : ℝ) = lineMul k ξ := by
  rw [lineMul, ← symbC_ofReal, ← hFun_add_sq, fmul]
  push_cast; rfl

/-- **`T_PT = h(L_k)` on the whole line** (Section 5). In the Fourier picture `U L_k U⁻¹`
multiplies `û(ξ)` by `λ = V_0 + (2πξ)²`, and `T_PT` multiplies it by `h(λ)`, where
`h(V_0 + ξ²) = σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)` for real `ξ`. -/
theorem line_symbol (hk : 0 < k) :
    (∀ u w, (u, w) ∈ (schroedinger (V0 k)).graph ↔
      ft w =ᵐ[volume] fun ξ => (fmul (V0 k) ξ : ℂ) * ft u ξ) ∧
    (∀ u, ft (lineOp hk u) =ᵐ[volume] fun ξ => hFun k (fmul (V0 k) ξ : ℝ) * ft u ξ) ∧
    ∀ ξ : ℝ, hFun k (V0 k + ξ ^ 2) = symb k ξ := by
  refine ⟨fourier_schroedinger (V0_nonneg k), fun u => ?_, fun ξ => ?_⟩
  · filter_upwards [ft_lineOp hk u] with ξ h
    rw [h, hFun_fmul]
  · rw [hFun_add_sq, symbC_ofReal]

/-- **On the whole line `T_PT` commutes with `L_k`**: if `u` is in the domain of `U L_k U⁻¹`, then
so is `T_PT u`, and `(U L_k U⁻¹) T_PT u = T_PT (U L_k U⁻¹) u`. -/
theorem line_commute (hk : 0 < k) {u w : Lp ℂ 2 (volume : Measure ℝ)}
    (h : (u, w) ∈ (schroedinger (V0 k)).graph) :
    (lineOp hk u, lineOp hk w) ∈ (schroedinger (V0 k)).graph := by
  rw [fourier_schroedinger (V0_nonneg k)] at h ⊢
  filter_upwards [h, ft_lineOp hk u, ft_lineOp hk w] with ξ h1 h2 h3
  rw [h2, h3, h1]
  ring

/-- `U⁻¹ T_PT U`, the operator `T_PT` on `L²((0,∞), y^{k-2}dy)`. -/
noncomputable def linePet (hk : 0 < k) (u : Lp ℂ 2 (petersson k)) : Lp ℂ 2 (petersson k) :=
  (lioU ℂ k).symm (lineOp hk (lioU ℂ k u))

/-- `line_symbol` for the recency operator `L_k` itself: the unitary map `f ↦ (U f)^` takes `L_k` to
multiplication by `λ = V_0 + (2πξ)²` and `U⁻¹ T_PT U` to multiplication by `h(λ)`. -/
theorem line_recency (hk : 0 < k) :
    (∀ u w, (u, w) ∈ (recency k).graph ↔
      ft (lioU ℂ k w) =ᵐ[volume] fun ξ => (fmul (V0 k) ξ : ℂ) * ft (lioU ℂ k u) ξ) ∧
    ∀ u, ft (lioU ℂ k (linePet hk u)) =ᵐ[volume]
      fun ξ => hFun k (fmul (V0 k) ξ : ℝ) * ft (lioU ℂ k u) ξ := by
  refine ⟨fun u w => (liouville_normal_form k u w).trans ((line_symbol hk).1 _ _), fun u => ?_⟩
  rw [linePet, LinearIsometryEquiv.apply_symm_apply]
  exact (line_symbol hk).2.1 _

/-- **`U⁻¹ T_PT U` commutes with `L_k`** on `(0, ∞)`. -/
theorem line_commute_recency (hk : 0 < k) {u w : Lp ℂ 2 (petersson k)}
    (h : (u, w) ∈ (recency k).graph) : (linePet hk u, linePet hk w) ∈ (recency k).graph := by
  rw [liouville_normal_form, linePet, linePet, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact line_commute hk ((liouville_normal_form k u w).1 h)

end MeasureDeformation
