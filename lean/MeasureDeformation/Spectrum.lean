/-
"Spectral Foundations of the Bridge Theorem" (supplement to "The Measure Deformation Bridge"),
Remark 1.5: the spectrum of `-∂_t² + V_0` on `L²(ℝ)` and of the recency operator `L_k` on
`L²((0,∞), y^{k-2}dy)`.

* `fourier_schroedinger`: the Fourier transform takes `-∂_t² + V` to multiplication by
  `V + (2πξ)²`, with the domains.
* `spec_schroedinger`, `spec_recency`: the spectrum is `[V, ∞)`, and `[V_0(k), ∞)` for `L_k`.
* `no_eigenvalue`, `recency_no_eigenvalue`: there are no eigenvalues.
* `schroedinger_ac`, `recency_ac`: the spectrum is absolutely continuous. For every vector `u`
  there is a finite measure `μ_u` on the line, absolutely continuous with respect to Lebesgue
  measure, with `⟨u, (A - z)⁻¹ u⟩ = ∫ dμ_u(λ)/(λ - z)` for all `z` in the resolvent set, and it is
  the only finite measure with this property. It is the image of `|û(ξ)|² dξ` under
  `ξ ↦ V + (2πξ)²`.

Mathlib has no spectral theorem for unbounded operators and no definition of their spectrum, so the
resolvent set is defined here (`InResolvent`), and the spectral measure is defined by its
resolvent formula (`IsSpecMeasure`). The Fourier transform is Mathlib's, with the kernel
`e^{-2πi tξ}`; the parameter `ξ` of the paper is `2πξ` here.
-/
import MeasureDeformation.Friedrichs
import MeasureDeformation.Stieltjes
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Function.Jacobian

namespace MeasureDeformation

open MeasureTheory Filter Topology Set LinearPMap FourierTransform
open scoped InnerProductSpace ContDiff ComplexConjugate ENNReal

/-! ### The resolvent set of an unbounded operator -/

section abstract

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']

/-- `R` is the resolvent `(A - z)⁻¹`: a bounded operator with values in the domain of `A`, and
inverse to `A - z` on both sides. -/
def IsResolvent (A : H →ₗ.[ℂ] H) (z : ℂ) (R : H →L[ℂ] H) : Prop :=
  (∀ h, (R h, h + z • R h) ∈ A.graph) ∧ ∀ u w, (u, w) ∈ A.graph → R (w - z • u) = u

/-- `z` is in the resolvent set of `A`: `A - z` has a bounded inverse. -/
def InResolvent (A : H →ₗ.[ℂ] H) (z : ℂ) : Prop := ∃ R, IsResolvent A z R

/-- The spectrum of `A`. -/
def spec (A : H →ₗ.[ℂ] H) : Set ℂ := {z | ¬ InResolvent A z}

/-- The resolvent under a unitary equivalence. -/
lemma isResolvent_congr {A : H →ₗ.[ℂ] H} {B : H' →ₗ.[ℂ] H'} (U : H ≃ₗᵢ[ℂ] H')
    (h : ∀ u w, (u, w) ∈ A.graph ↔ (U u, U w) ∈ B.graph) {z : ℂ} {R : H' →L[ℂ] H'}
    (hR : IsResolvent B z R) :
    IsResolvent A z ((U.symm : H' →L[ℂ] H) ∘L R ∘L (U : H →L[ℂ] H')) := by
  refine ⟨fun v => ?_, fun u w huw => ?_⟩
  · rw [h]
    simpa using hR.1 (U v)
  · have := hR.2 _ _ ((h u w).1 huw)
    have h1 : U (w - z • u) = U w - z • U u := by rw [_root_.map_sub, _root_.map_smul]
    change U.symm (R (U (w - z • u))) = u
    rw [h1, this, U.symm_apply_apply]

lemma spec_congr {A : H →ₗ.[ℂ] H} {B : H' →ₗ.[ℂ] H'} (U : H ≃ₗᵢ[ℂ] H')
    (h : ∀ u w, (u, w) ∈ A.graph ↔ (U u, U w) ∈ B.graph) : spec A = spec B := by
  have h' : ∀ u w, (u, w) ∈ B.graph ↔ (U.symm u, U.symm w) ∈ A.graph := fun u w => by
    rw [h, U.apply_symm_apply, U.apply_symm_apply]
  ext z
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨R, hR⟩; exact ⟨_, isResolvent_congr U.symm h' hR⟩
  · rintro ⟨R, hR⟩; exact ⟨_, isResolvent_congr U h hR⟩

/-- There is at most one resolvent. -/
lemma isResolvent_unique {A : H →ₗ.[ℂ] H} {z : ℂ} {R R' : H →L[ℂ] H} (h : IsResolvent A z R)
    (h' : IsResolvent A z R') : R = R' := by
  ext v
  have h1 := h.2 _ _ (h'.1 v)
  rwa [add_sub_cancel_right] at h1

/-- `μ` is the spectral measure of the vector `u` for the operator `A`: a finite measure on the line
with `⟨u, (A-z)⁻¹ u⟩ = ∫ dμ(λ)/(λ-z)` for every `z` in the resolvent set. -/
def IsSpecMeasure (A : H →ₗ.[ℂ] H) (u : H) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧
    ∀ (z : ℂ) (R), IsResolvent A z R → ⟪u, R u⟫_ℂ = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ

/-- A vector has at most one spectral measure if the upper half-plane is in the resolvent set. -/
lemma isSpecMeasure_unique {A : H →ₗ.[ℂ] H} (hA : ∀ z : ℂ, 0 < z.im → InResolvent A z) {u : H}
    {μ ν : Measure ℝ} (hμ : IsSpecMeasure A u μ) (hν : IsSpecMeasure A u ν) : μ = ν := by
  have := hμ.1
  have := hν.1
  refine stieltjes_unique fun z hz => ?_
  obtain ⟨R, hR⟩ := hA z hz
  rw [← hμ.2 z R hR, ← hν.2 z R hR]

end abstract

/-! ### Multiplication operators on `L²(ℝ)` -/

lemma memLp_mulB {b : ℝ → ℂ} (hb : Measurable b) {C : ℝ} (hC : ∀ x, ‖b x‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : MemLp (fun x => b x * f x) 2 (volume : Measure ℝ) :=
  (Lp.memLp f).of_le_mul (hb.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- Multiplication by a bounded measurable function. -/
noncomputable def mulB (b : ℝ → ℂ) (hb : Measurable b) (C : ℝ) (hC : ∀ x, ‖b x‖ ≤ C) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mulB hb hC f).toLp (fun x => b x * f x)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add f g] with t ht
        simp only [Pi.add_apply, ht, mul_add]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c f] with t ht
        simp only [Pi.smul_apply, ht, smul_eq_mul, mul_left_comm] }
    C fun f => Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [(memLp_mulB hb hC f).coeFn_toLp] with t ht
      change ‖((memLp_mulB hb hC f).toLp (fun x => b x * f x)) t‖ ≤ _
      rw [ht, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))

lemma mulB_ae {b : ℝ → ℂ} (hb : Measurable b) {C : ℝ} (hC : ∀ x, ‖b x‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : mulB b hb C hC f =ᵐ[volume] fun x => b x * f x :=
  (memLp_mulB hb hC f).coeFn_toLp

/-! ### The Fourier transform of `-∂_t² + V` -/

/-- The Fourier transform on `L²(ℝ)`. -/
noncomputable abbrev ft : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierTransformₗᵢ ℝ ℂ

/-- The multiplier `V + (2πξ)²`. -/
noncomputable def fmul (V ξ : ℝ) : ℝ := V + (2 * Real.pi * ξ) ^ 2

lemma continuous_fmul (V : ℝ) : Continuous (fmul V) := by unfold fmul; fun_prop

lemma le_fmul (V ξ : ℝ) : V ≤ fmul V ξ := by rw [fmul]; nlinarith [sq_nonneg (2 * Real.pi * ξ)]

/-- On test functions the Fourier transform is given by the integral. -/
lemma ft_test (φ : TestFun univ) : ft (toL2 φ) =ᵐ[volume] 𝓕 (φ : ℝ → ℂ) := by
  set F := (test_compact φ).toSchwartzMap (test_contDiff φ) with hF
  have h1 : toL2 φ = F.toLp 2 := rfl
  have h2 : ft (F.toLp 2) = (𝓕 F).toLp 2 := SchwartzMap.toLp_fourier_eq F
  rw [h1, h2]
  exact SchwartzMap.coeFn_toLp (𝓕 F) 2

lemma fourier_testD (φ : TestFun univ) (ξ : ℝ) :
    𝓕 (testD univ φ : ℝ → ℂ) ξ = (2 * Real.pi * Complex.I * ξ) * 𝓕 (φ : ℝ → ℂ) ξ := by
  have hi : ∀ φ : TestFun univ, Integrable (φ : ℝ → ℂ) := fun φ =>
    (test_continuous φ).integrable_of_hasCompactSupport (test_compact φ)
  exact congrFun (Real.fourier_deriv (hi φ) (test_differentiable φ) (hi (testD univ φ))) ξ

/-- `(-φ'' + V φ)^ = (V + (2πξ)²) φ̂`. -/
lemma fourier_schroedingerTest (V : ℝ) (φ : TestFun univ) :
    ft (toL2 (schroedingerTest V φ)) =ᵐ[volume] fun ξ => (fmul V ξ : ℂ) * ft (toL2 φ) ξ := by
  have h1 : toL2 (schroedingerTest V φ) =
      -toL2 (testD univ (testD univ φ)) + (V : ℂ) • toL2 φ := by
    simp only [schroedingerTest, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, _root_.map_add, _root_.map_neg, _root_.map_smul]
  rw [h1, _root_.map_add, _root_.map_neg, _root_.map_smul]
  filter_upwards [Lp.coeFn_add (-ft (toL2 (testD univ (testD univ φ)))) ((V : ℂ) • ft (toL2 φ)),
    Lp.coeFn_neg (ft (toL2 (testD univ (testD univ φ)))), Lp.coeFn_smul (V : ℂ) (ft (toL2 φ)),
    ft_test (testD univ (testD univ φ)), ft_test φ] with ξ h2 h3 h4 h5 h6
  rw [h2, Pi.add_apply, h3, Pi.neg_apply, h4, Pi.smul_apply, h5, h6, fourier_testD, fourier_testD,
    fmul, smul_eq_mul]
  push_cast
  linear_combination (-(2 * Real.pi * ξ) ^ 2 * 𝓕 (φ : ℝ → ℂ) ξ : ℂ) * Complex.I_sq

lemma schroedinger_of_fourier {V : ℝ} {u w : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ft w =ᵐ[volume] fun ξ => (fmul V ξ : ℂ) * ft u ξ) : (u, w) ∈ (schroedinger V).graph := by
  rw [mem_schroedinger_graph]
  intro φ
  rw [← ft.inner_map_map w, ← ft.inner_map_map u, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h, fourier_schroedingerTest V φ] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

lemma schroedinger_nonneg {V : ℝ} (hV : 0 ≤ V) {u w : Lp ℂ 2 (volume : Measure ℝ)}
    (h : (u, w) ∈ (schroedinger V).graph) : 0 ≤ (⟪u, w⟫_ℂ).re := by
  rw [← Real.sq_sqrt hV, ← friedrichs_firstOrder] at h
  obtain ⟨x, h1, h2⟩ := (mem_graph_iff _).1 h
  simp only at h1 h2
  rw [← h1, ← h2]
  exact (friedrichs_nonneg (dense_firstOrder _) (isClosable_firstOrder _) x).2

/-- The multiplier `1/(V + (2πξ)² - z)`. -/
noncomputable def rmul (V : ℝ) (z : ℂ) (ξ : ℝ) : ℂ := ((fmul V ξ : ℂ) - z)⁻¹

lemma measurable_rmul (V : ℝ) (z : ℂ) : Measurable (rmul V z) := by
  have := (continuous_fmul V).measurable
  unfold rmul
  fun_prop

/-- Off `[V, ∞)` the multiplier is bounded. -/
lemma rmul_bound {V : ℝ} {z : ℂ} (hz : z ∉ Complex.ofReal '' Ici V) :
    ∃ C, ∀ ξ, ‖rmul V z ξ‖ ≤ C ∧ (fmul V ξ : ℂ) - z ≠ 0 := by
  have hc : IsClosed (Complex.ofReal '' Ici V) :=
    Complex.isUniformEmbedding_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  obtain ⟨δ, h0, hδ⟩ := Metric.isOpen_iff.1 hc.isOpen_compl z hz
  have h : ∀ ξ, δ ≤ ‖(fmul V ξ : ℂ) - z‖ := fun ξ => by
    by_contra h1
    exact hδ (by rw [Metric.mem_ball, Complex.dist_eq]; exact not_le.1 h1)
      ⟨fmul V ξ, le_fmul V ξ, rfl⟩
  refine ⟨δ⁻¹, fun ξ => ⟨?_, fun h1 => ?_⟩⟩
  · rw [rmul, norm_inv]
    exact inv_anti₀ h0 (h ξ)
  · have := h ξ
    rw [h1, norm_zero] at this
    linarith

/-- **`-∂_t² + V` in the Fourier picture** (Remark 1.5), for `V ≥ 0`: `u` is in the domain with the
value `w` exactly when `ŵ(ξ) = (V + (2πξ)²) û(ξ)`. So the operator is unitarily equivalent to
multiplication by `V + (2πξ)²` with its largest domain. -/
theorem fourier_schroedinger {V : ℝ} (hV : 0 ≤ V) (u w : Lp ℂ 2 (volume : Measure ℝ)) :
    (u, w) ∈ (schroedinger V).graph ↔
      ft w =ᵐ[volume] fun ξ => (fmul V ξ : ℂ) * ft u ξ := by
  refine ⟨fun h => ?_, schroedinger_of_fourier⟩
  have hz : (-1 : ℂ) ∉ Complex.ofReal '' Ici V := by
    rintro ⟨x, hx, h1⟩
    have h2 : x = -1 := by exact_mod_cast h1
    have := mem_Ici.1 hx
    linarith
  obtain ⟨C, hC⟩ := rmul_bound hz
  set u₂ := ft.symm (mulB (rmul V (-1)) (measurable_rmul V _) C (fun ξ => (hC ξ).1) (ft (u + w)))
    with hu₂
  have h1 : ft (u + w - u₂) =ᵐ[volume] fun ξ => (fmul V ξ : ℂ) * ft u₂ ξ := by
    rw [_root_.map_sub, hu₂, LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [Lp.coeFn_sub (ft (u + w)) (mulB (rmul V (-1)) (measurable_rmul V _) C
      (fun ξ => (hC ξ).1) (ft (u + w))), mulB_ae (measurable_rmul V (-1)) (fun ξ => (hC ξ).1)
      (ft (u + w))] with ξ h2 h3
    rw [h2, Pi.sub_apply, h3, rmul]
    have := (hC ξ).2
    field_simp
    ring
  have h2 := Submodule.sub_mem _ h (schroedinger_of_fourier h1)
  have h3 : ((u, w) - (u₂, u + w - u₂) : _ × _) = (u - u₂, -(u - u₂)) := by
    ext1 <;> simp only [Prod.fst_sub, Prod.snd_sub]; abel
  rw [h3] at h2
  have h4 := schroedinger_nonneg hV h2
  rw [inner_neg_right, inner_self_eq_norm_sq_to_K] at h4
  have h5 : ‖u - u₂‖ = 0 := by
    have h7 : (-((‖u - u₂‖ : ℂ) ^ 2)).re = -‖u - u₂‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_re]
    have h8 : 0 ≤ -‖u - u₂‖ ^ 2 := h4.trans_eq h7
    nlinarith [norm_nonneg (u - u₂)]
  have h6 : u₂ = u := (sub_eq_zero.1 (norm_eq_zero.1 h5)).symm
  rw [h6, add_sub_cancel_left] at h1
  exact h1

/-! ### The spectrum -/

/-- Off `[V, ∞)` the resolvent is multiplication by `1/(V + (2πξ)² - z)` in the Fourier picture. -/
theorem schroedinger_resolvent {V : ℝ} (hV : 0 ≤ V) {z : ℂ} (hz : z ∉ Complex.ofReal '' Ici V) :
    ∃ R, IsResolvent (schroedinger V) z R ∧
      ∀ h, ft (R h) =ᵐ[volume] fun ξ => rmul V z ξ * ft h ξ := by
  obtain ⟨C, hC⟩ := rmul_bound hz
  set M := mulB (rmul V z) (measurable_rmul V _) C (fun ξ => (hC ξ).1) with hM
  have hMa := mulB_ae (measurable_rmul V z) (fun ξ => (hC ξ).1)
  set R : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (ft.symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) ∘L M ∘L
      (ft : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) with hR
  have hRa : ∀ h, R h = ft.symm (M (ft h)) := fun h => rfl
  have hRf : ∀ h, ft (R h) = M (ft h) := fun h => by
    rw [hRa, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨R, ⟨fun h => ?_, fun u w huw => ?_⟩, fun h => by rw [hRf]; exact hMa _⟩
  · rw [fourier_schroedinger hV, _root_.map_add, _root_.map_smul, hRf]
    filter_upwards [Lp.coeFn_add (ft h) (z • M (ft h)), Lp.coeFn_smul z (M (ft h)), hMa (ft h)]
      with ξ h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, rmul, smul_eq_mul]
    have := (hC ξ).2
    field_simp
    ring
  · rw [fourier_schroedinger hV] at huw
    refine ft.injective ?_
    rw [hRf]
    refine Lp.ext ((hMa _).trans ?_)
    rw [_root_.map_sub, _root_.map_smul]
    filter_upwards [Lp.coeFn_sub (ft w) (z • ft u), Lp.coeFn_smul z (ft u), huw] with ξ h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, rmul, smul_eq_mul]
    have := (hC ξ).2
    field_simp

/-- A point of `[V, ∞)` is not in the resolvent set. -/
lemma not_inResolvent {V x : ℝ} (hV : 0 ≤ V) (hx : V ≤ x) : ¬ InResolvent (schroedinger V) x := by
  rintro ⟨R, -, hR⟩
  set a := √(x - V) / (2 * Real.pi) with ha
  have hpi := Real.pi_pos
  have ha0 : 0 ≤ a := by positivity
  have hax : (2 * Real.pi * a) ^ 2 = x - V := by
    rw [ha, mul_div_cancel₀ _ (by positivity), Real.sq_sqrt (sub_nonneg.2 hx)]
  -- the function `D(δ) = sup |V + (2πξ)² - x|` on `(a, a + δ]`
  set D : ℝ → ℝ := fun δ => (2 * Real.pi) ^ 2 * (2 * a * δ + δ ^ 2) with hD
  have hDc : Tendsto (fun δ => ‖R‖ * D δ) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun δ => ‖R‖ * D δ := by fun_prop
    have h1 := this.tendsto 0
    simp only [hD, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, h1, h2⟩ := ((hDc.eventually_lt_const one_pos).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := h2
  set E := Ioc a (a + δ) with hE
  have hEv : volume E ≠ (⊤ : ℝ≥0∞) := by rw [hE, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  set g : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Ioc hEv 1 with hg
  have hga : g =ᵐ[volume] E.indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn
  have hbd : ∀ ξ ∈ E, |fmul V ξ - x| ≤ D δ := fun ξ hξ => by
    have e : fmul V ξ - x = (2 * Real.pi) ^ 2 * (ξ ^ 2 - a ^ 2) := by
      rw [fmul]; linear_combination hax
    have h3 : 0 ≤ ξ - a := by linarith [hξ.1]
    have h4 : ξ - a ≤ δ := by linarith [hξ.2]
    have h5 : ξ ^ 2 - a ^ 2 = 2 * a * (ξ - a) + (ξ - a) ^ 2 := by ring
    rw [e, h5, abs_of_nonneg (by positivity), hD]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · exact mul_le_mul_of_nonneg_left h4 (by positivity)
    · exact pow_le_pow_left₀ h3 h4 2
  -- multiplication by `V + (2πξ)² - x` on `E`
  have hDn : 0 ≤ D δ := by rw [hD]; positivity
  have hb : ∀ ξ, ‖E.indicator (fun ξ => ((fmul V ξ - x : ℝ) : ℂ)) ξ‖ ≤ D δ := fun ξ => by
    by_cases h3 : ξ ∈ E
    · rw [indicator_of_mem h3, Complex.norm_real]; exact hbd ξ h3
    · rw [indicator_of_notMem h3, norm_zero]; exact hDn
  have hbm : Measurable (E.indicator fun ξ => ((fmul V ξ - x : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp
      ((continuous_fmul V).measurable.sub_const x)).indicator measurableSet_Ioc
  set q := mulB _ hbm (D δ) hb g with hq
  have hqa := mulB_ae hbm hb g
  have h3 : (ft.symm g, ft.symm q + (x : ℂ) • ft.symm g) ∈ (schroedinger V).graph := by
    rw [fourier_schroedinger hV, _root_.map_add, _root_.map_smul,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [Lp.coeFn_add q ((x : ℂ) • g), Lp.coeFn_smul (x : ℂ) g, hqa, hga]
      with ξ h4 h5 h6 h7
    rw [h4, Pi.add_apply, h5, Pi.smul_apply, h6, h7, smul_eq_mul]
    by_cases h8 : ξ ∈ E
    · rw [indicator_of_mem h8, indicator_of_mem h8]; push_cast; ring
    · rw [indicator_of_notMem h8, indicator_of_notMem h8]; ring
  have h4 := hR _ _ h3
  rw [add_sub_cancel_right] at h4
  have h5 : ‖q‖ ≤ D δ * ‖g‖ := ((mulB _ hbm (D δ) hb).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hDn _) (norm_nonneg _))
  have h6 := R.le_opNorm (ft.symm q)
  rw [h4, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h6
  have hg0 : 0 < ‖g‖ := by
    rw [hg, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
    refine Real.rpow_pos_of_pos ?_ _
    rw [measureReal_def, Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal hδ.le]
    exact hδ
  have h7 : ‖R‖ * ‖q‖ ≤ ‖R‖ * D δ * ‖g‖ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
  nlinarith

/-- **The spectrum of `-∂_t² + V` on `L²(ℝ)` is `[V, ∞)`** (Remark 1.5), for `V ≥ 0`. -/
theorem spec_schroedinger {V : ℝ} (hV : 0 ≤ V) :
    spec (schroedinger V) = Complex.ofReal '' Ici V := by
  ext z
  constructor
  · intro h
    by_contra h1
    obtain ⟨R, hR, -⟩ := schroedinger_resolvent hV h1
    exact h ⟨R, hR⟩
  · rintro ⟨x, hx, rfl⟩
    exact not_inResolvent hV hx

lemma V0_nonneg (k : ℝ) : 0 ≤ V0 k := by rw [V0]; positivity

/-- **Remark 1.5: the spectrum of the recency operator** on `L²((0,∞), y^{k-2}dy)` is
`[V_0(k), ∞)`, `V_0(k) = (k-1)²/4`. -/
theorem spec_recency (k : ℝ) : spec (recency k) = Complex.ofReal '' Ici (V0 k) := by
  rw [spec_congr (lioU ℂ k) (liouville_normal_form k), spec_schroedinger (V0_nonneg k)]

/-! ### Absolute continuity -/

/-- The set where `V + (2πξ)²` takes a value in a null set is a null set. -/
lemma volume_fmul_preimage (V : ℝ) {N : Set ℝ} (hN : volume N = 0) :
    volume (fmul V ⁻¹' N) = 0 := by
  have hpi := Real.pi_pos
  have h1 : ∀ c : ℝ, volume ((fun x => c * √(x - V)) '' (N ∩ Ioi V)) = 0 := fun c => by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun x hx => ?_) (measure_mono_null inter_subset_left hN)
    exact (((((differentiableAt_id).sub_const V).sqrt
      (sub_pos.2 hx.2).ne').const_mul c)).differentiableWithinAt
  refine measure_mono_null (t := {0} ∪ ((fun x => (2 * Real.pi)⁻¹ * √(x - V)) '' (N ∩ Ioi V) ∪
    (fun x => -(2 * Real.pi)⁻¹ * √(x - V)) '' (N ∩ Ioi V))) (fun ξ hξ => ?_)
    (measure_union_null (by simp) (measure_union_null (h1 _) (h1 _)))
  by_cases h0 : ξ = 0
  · exact .inl h0
  · refine .inr ?_
    have h2 : fmul V ξ - V = (2 * Real.pi * ξ) ^ 2 := by rw [fmul]; ring
    have h3 : V < fmul V ξ := by
      have : 0 < (2 * Real.pi * ξ) ^ 2 := by positivity
      linarith
    rcases lt_or_gt_of_ne h0 with h | h
    · refine .inr ⟨fmul V ξ, ⟨hξ, h3⟩, ?_⟩
      simp only
      rw [h2, Real.sqrt_sq_eq_abs, abs_of_neg (mul_neg_of_pos_of_neg (by positivity) h)]
      field_simp
    · refine .inl ⟨fmul V ξ, ⟨hξ, h3⟩, ?_⟩
      simp only
      rw [h2, Real.sqrt_sq (by positivity)]
      field_simp

/-- **There are no eigenvalues.** -/
theorem no_eigenvalue {V : ℝ} (hV : 0 ≤ V) {z : ℂ} {u : Lp ℂ 2 (volume : Measure ℝ)}
    (h : (u, z • u) ∈ (schroedinger V).graph) : u = 0 := by
  rw [fourier_schroedinger hV, _root_.map_smul] at h
  have h1 : volume (fmul V ⁻¹' {z.re}) = 0 := volume_fmul_preimage V (by simp)
  have h2 : ft u = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [h, Lp.coeFn_smul z (ft u), measure_eq_zero_iff_ae_notMem.1 h1] with ξ h3 h4 h5
    rw [h4, Pi.smul_apply, smul_eq_mul] at h3
    have h6 : (z - fmul V ξ) * ft u ξ = 0 := by linear_combination h3
    refine (mul_eq_zero.1 h6).resolve_left fun h7 => h5 ?_
    rw [mem_preimage, mem_singleton_iff, sub_eq_zero.1 h7, Complex.ofReal_re]
  exact ft.injective (h2.trans (_root_.map_zero ft).symm)

/-- The measure `|û(ξ)|² dξ` carried to the line of eigenvalues by `λ = V + (2πξ)²`. -/
noncomputable def specMeasure (V : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) : Measure ℝ :=
  Measure.map (fmul V) (volume.withDensity fun ξ => ENNReal.ofReal (‖ft u ξ‖ ^ 2))

lemma upper_inResolvent {V : ℝ} (hV : 0 ≤ V) {z : ℂ} (hz : 0 < z.im) :
    InResolvent (schroedinger V) z := by
  obtain ⟨R, hR, -⟩ := schroedinger_resolvent hV (z := z) (by
    rintro ⟨x, -, rfl⟩
    simp at hz)
  exact ⟨R, hR⟩

lemma specMeasure_spec {V : ℝ} (hV : 0 ≤ V) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    specMeasure V u ≪ volume ∧ specMeasure V u (Iio V) = 0 ∧
      specMeasure V u univ = ENNReal.ofReal (‖u‖ ^ 2) ∧
      ∀ (z : ℂ) (R), IsResolvent (schroedinger V) z R →
        ⟪u, R u⟫_ℂ = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂specMeasure V u := by
  have hmm := (continuous_fmul V).measurable
  have hdm : AEMeasurable (fun ξ => ENNReal.ofReal (‖ft u ξ‖ ^ 2)) volume :=
    ((Lp.aestronglyMeasurable (ft u)).norm.aemeasurable.pow_const 2).ennreal_ofReal
  refine ⟨?_, ?_, ?_, fun z R hR => ?_⟩
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [specMeasure, Measure.map_apply hmm hN]
    exact withDensity_absolutelyContinuous _ _ (volume_fmul_preimage V h0)
  · rw [specMeasure, Measure.map_apply hmm measurableSet_Iio]
    have h1 : fmul V ⁻¹' Iio V = ∅ := by
      ext ξ
      simpa using le_fmul V ξ
    rw [h1, measure_empty]
  · rw [specMeasure, Measure.map_apply hmm MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp (ft u)).integrable_norm_pow two_ne_zero)
        (.of_forall fun ξ => by positivity)]
    congr 1
    rw [← ft.norm_map u, ← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
    have h1 : ∫ ξ, ⟪(ft u : ℝ → ℂ) ξ, (ft u : ℝ → ℂ) ξ⟫_ℂ =
        ((∫ ξ, ‖(ft u : ℝ → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
      refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun ξ => ‖(ft u : ℝ → ℂ) ξ‖ ^ 2))
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      simp only [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h1]
    exact (Complex.ofReal_re _).symm
  · have hz : z ∉ Complex.ofReal '' Ici V := by
      rw [← spec_schroedinger hV]
      exact fun h => h ⟨R, hR⟩
    obtain ⟨R', hR', h1⟩ := schroedinger_resolvent hV hz
    rw [isResolvent_unique hR hR', ← ft.inner_map_map, L2.inner_def, specMeasure,
      integral_map hmm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_withDensity_eq_integral_toReal_smul₀ hdm (.of_forall fun ξ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [h1 u] with ξ h2
    rw [h2, RCLike.inner_apply, ENNReal.toReal_ofReal (by positivity), rmul, Complex.real_smul,
      mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]

/-- **The spectrum of `-∂_t² + V` is purely absolutely continuous** (Remark 1.5), for `V ≥ 0`. Every
`u ∈ L²(ℝ)` has exactly one spectral measure `μ_u`. It is absolutely continuous with respect to
Lebesgue measure, lives on `[V, ∞)` and has the total mass `‖u‖²`. -/
theorem schroedinger_ac {V : ℝ} (hV : 0 ≤ V) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃ μ, IsSpecMeasure (schroedinger V) u μ ∧ (∀ ν, IsSpecMeasure (schroedinger V) u ν → ν = μ) ∧
      μ ≪ volume ∧ μ (Iio V) = 0 ∧ μ univ = ENNReal.ofReal (‖u‖ ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := specMeasure_spec hV u
  have h5 : IsSpecMeasure (schroedinger V) u (specMeasure V u) :=
    ⟨⟨by rw [h3]; exact ENNReal.ofReal_lt_top⟩, h4⟩
  exact ⟨_, h5, fun ν hν => isSpecMeasure_unique (fun z hz => upper_inResolvent hV hz) hν h5,
    h1, h2, h3⟩

/-- **Remark 1.5 for the recency operator**: the spectrum of `L_k` on `L²((0,∞), y^{k-2}dy)` is
purely absolutely continuous. Every `u` has exactly one spectral measure; it is absolutely
continuous with respect to Lebesgue measure, lives on `[V_0(k), ∞)` and has the total mass
`‖u‖²`. -/
theorem recency_ac (k : ℝ) (u : Lp ℂ 2 (petersson k)) :
    ∃ μ, IsSpecMeasure (recency k) u μ ∧ (∀ ν, IsSpecMeasure (recency k) u ν → ν = μ) ∧
      μ ≪ volume ∧ μ (Iio (V0 k)) = 0 ∧ μ univ = ENNReal.ofReal (‖u‖ ^ 2) := by
  obtain ⟨μ, h1, -, h2, h3, h4⟩ := schroedinger_ac (V0_nonneg k) (lioU ℂ k u)
  rw [LinearIsometryEquiv.norm_map] at h4
  have h5 : ∀ u w, (u, w) ∈ (schroedinger (V0 k)).graph ↔
      ((lioU ℂ k).symm u, (lioU ℂ k).symm w) ∈ (recency k).graph := fun u w => by
    rw [liouville_normal_form, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have h6 : IsSpecMeasure (recency k) u μ := ⟨h1.1, fun z R hR => by
    rw [← h1.2 z _ (isResolvent_congr (lioU ℂ k).symm h5 hR)]
    simp⟩
  refine ⟨μ, h6, fun ν hν => isSpecMeasure_unique (fun z hz => ?_) hν h6, h2, h3, h4⟩
  obtain ⟨R, hR⟩ := upper_inResolvent (V0_nonneg k) hz
  exact ⟨_, isResolvent_congr (lioU ℂ k) (liouville_normal_form k) hR⟩

/-- The operator `L_k` has no eigenvalues. -/
theorem recency_no_eigenvalue (k : ℝ) {z : ℂ} {u : Lp ℂ 2 (petersson k)}
    (h : (u, z • u) ∈ (recency k).graph) : u = 0 := by
  rw [liouville_normal_form, _root_.map_smul] at h
  exact (lioU ℂ k).injective ((no_eigenvalue (V0_nonneg k) h).trans (_root_.map_zero _).symm)

end MeasureDeformation
