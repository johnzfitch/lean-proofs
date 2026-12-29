/-
"The Substrate" (paper 06 of the shadow series), Section 3.3: "On the whole axis its spectrum is
`[V_0, ∞)`".

The operator (8), `-∂² + V_0` on `L²(ℝ)`, is defined with the Fourier transform: its domain is the
set of `f` with `(4π²ξ² + V_0) f̂` in `L²`, which is the Sobolev space `H²(ℝ)`, and
`(A f)^ = (4π²ξ² + V_0) f̂`. For Schwartz functions this is `-f'' + V_0 f`. A complex number `z` is
in the spectrum if `A - z` has no bounded inverse. For `z` outside `[V_0, ∞)` the inverse is the
multiplication by `1 / (4π²ξ² + V_0 - z)`. For `z = l ≥ V_0` the functions whose Fourier transform
is the indicator of a short interval at `ξ` with `4π²ξ² + V_0 = l` show that there is none.
-/
import Substrate.Matryoshka
import Mathlib.Analysis.Fourier.LpSpace

namespace Substrate

open Real Set MeasureTheory FourierTransform SchwartzMap

/-- `L²(ℝ)`, complex valued. -/
noncomputable abbrev L2R := Lp (α := ℝ) ℂ 2 volume

/-- The Fourier transform on `L²(ℝ)`, `f̂(ξ) = ∫ f(t) e^{-2πitξ} dt`. -/
noncomputable def Fou : L2R ≃ₗᵢ[ℂ] L2R := Lp.fourierTransformₗᵢ ℝ ℂ

/-- The multiplier `4π²ξ² + V_0`. -/
noncomputable def mult (k ξ : ℝ) : ℝ := (2 * π * ξ) ^ 2 + V0 k

lemma continuous_mult (k : ℝ) : Continuous (mult k) := by unfold mult; fun_prop

lemma le_mult (k ξ : ℝ) : V0 k ≤ mult k ξ := le_add_of_nonneg_left (sq_nonneg _)

section

variable {m : ℝ → ℂ} {v w : L2R}

lemma toLp_mul_add (h : MemLp (fun ξ => m ξ * (v + w : L2R) ξ) 2 volume)
    (hv : MemLp (fun ξ => m ξ * v ξ) 2 volume) (hw : MemLp (fun ξ => m ξ * w ξ) 2 volume) :
    h.toLp = hv.toLp + hw.toLp := by
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ ?_
  filter_upwards [Lp.coeFn_add v w] with ξ h1
  rw [h1, Pi.add_apply, Pi.add_apply, mul_add]

lemma toLp_mul_smul (c : ℂ) (h : MemLp (fun ξ => m ξ * (c • v : L2R) ξ) 2 volume)
    (hv : MemLp (fun ξ => m ξ * v ξ) 2 volume) : h.toLp = c • hv.toLp := by
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ ?_
  filter_upwards [Lp.coeFn_smul c v] with ξ h1
  rw [h1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

end

/-- The functions `v` in `L²(ℝ)` with `(4π²ξ² + V_0) v` in `L²(ℝ)`. -/
def multDom (k : ℝ) : Submodule ℂ L2R where
  carrier := {v | MemLp (fun ξ => (mult k ξ : ℂ) * v ξ) 2 volume}
  add_mem' {v w} hv hw := by
    refine (MemLp.add hv hw).ae_eq ?_
    filter_upwards [Lp.coeFn_add v w] with ξ h1
    rw [h1]; simp [mul_add]
  zero_mem' := by
    refine (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 volume).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1
    rw [h1]; simp
  smul_mem' c v hv := by
    refine (MemLp.const_smul hv c).ae_eq ?_
    filter_upwards [Lp.coeFn_smul c v] with ξ h1
    rw [h1]; simp [mul_left_comm]

/-- The multiplication by `4π²ξ² + V_0`. -/
noncomputable def multOp (k : ℝ) : multDom k →ₗ[ℂ] L2R where
  toFun v := MemLp.toLp (fun ξ => (mult k ξ : ℂ) * v.1 ξ) v.2
  map_add' v w := toLp_mul_add (m := fun ξ => (mult k ξ : ℂ)) (v + w).2 v.2 w.2
  map_smul' c v := toLp_mul_smul (m := fun ξ => (mult k ξ : ℂ)) c (c • v).2 v.2

lemma multOp_ae (k : ℝ) (v : multDom k) :
    multOp k v =ᵐ[volume] fun ξ => (mult k ξ : ℂ) * v.1 ξ := MemLp.coeFn_toLp v.2

/-- **Equation (8) on the whole axis.** The operator `-∂² + V_0` on `L²(ℝ)`: the domain consists of
the `f` with `(4π²ξ² + V_0) f̂` in `L²`, and `(A f)^ = (4π²ξ² + V_0) f̂`. -/
noncomputable def axisOp (k : ℝ) : L2R →ₗ.[ℂ] L2R where
  domain := (multDom k).comap (Fou : L2R →ₗ[ℂ] L2R)
  toFun := (Fou.symm : L2R →ₗ[ℂ] L2R) ∘ₗ multOp k ∘ₗ
    ((Fou : L2R →ₗ[ℂ] L2R).restrict fun _ h => h)

lemma Fou_axisOp (k : ℝ) (f : (axisOp k).domain) {w : L2R} (h : Fou f = w) :
    Fou (axisOp k f) =ᵐ[volume] fun ξ => (mult k ξ : ℂ) * w ξ := by
  have h1 : Fou (axisOp k f) = multOp k ⟨Fou f, f.2⟩ := Fou.apply_symm_apply _
  rw [h1, ← h]
  exact multOp_ae k _

lemma mem_domain_symm {k : ℝ} {w : L2R} (hw : w ∈ multDom k) :
    Fou.symm w ∈ (axisOp k).domain := by
  have h : (Fou : L2R →ₗ[ℂ] L2R) (Fou.symm w) = w := Fou.apply_symm_apply w
  exact Submodule.mem_comap.2 (h.symm ▸ hw)

/-- `z` is in the resolvent set of `A` if `A - z` has a bounded inverse `R`: `R` maps into the
domain, `(A - z) R g = g` for all `g`, and `R (A - z) f = f` for `f` in the domain. -/
def InResolvent (A : L2R →ₗ.[ℂ] L2R) (z : ℂ) : Prop :=
  ∃ R : L2R →L[ℂ] L2R, (∀ g, ∃ h : R g ∈ A.domain, A ⟨R g, h⟩ - z • R g = g) ∧
    ∀ f : A.domain, R (A f - z • (f : L2R)) = f

lemma memLp_bdd {r : ℝ → ℂ} (hr : Continuous r) {C : ℝ} (hC : ∀ ξ, ‖r ξ‖ ≤ C) (v : L2R) :
    MemLp (fun ξ => r ξ * v ξ) 2 volume :=
  (Lp.memLp v).of_le_mul (c := C) (hr.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (.of_forall fun ξ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _))

/-- The multiplication by a bounded continuous function. -/
noncomputable def bddMul (r : ℝ → ℂ) (hr : Continuous r) (C : ℝ) (hC : ∀ ξ, ‖r ξ‖ ≤ C) :
    L2R →L[ℂ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun v => (memLp_bdd hr hC v).toLp
      map_add' := fun _ _ => toLp_mul_add _ _ _
      map_smul' := fun c _ => toLp_mul_smul c _ _ } C fun v => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_bdd hr hC v).coeFn_toLp] with ξ h1
    change ‖(memLp_bdd hr hC v).toLp _ ξ‖ ≤ _
    rw [h1, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)

lemma bddMul_ae (r : ℝ → ℂ) (hr : Continuous r) (C : ℝ) (hC : ∀ ξ, ‖r ξ‖ ≤ C) (v : L2R) :
    bddMul r hr C hC v =ᵐ[volume] fun ξ => r ξ * v ξ :=
  (memLp_bdd hr hC v).coeFn_toLp

lemma resolvent_of_not_mem (k : ℝ) {z : ℂ} (hz : ¬ ∃ l : ℝ, V0 k ≤ l ∧ z = l) :
    InResolvent (axisOp k) z := by
  -- the distance of `z` from `[V_0, ∞)` is positive
  obtain ⟨δ, hδ, hd⟩ : ∃ δ > 0, ∀ ξ, δ ≤ ‖(mult k ξ : ℂ) - z‖ := by
    have h1 : IsClosed ((fun l : ℝ => (l : ℂ)) '' Ici (V0 k)) :=
      Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
    have h2 : z ∉ (fun l : ℝ => (l : ℂ)) '' Ici (V0 k) := fun ⟨l, hl, h⟩ => hz ⟨l, hl, h.symm⟩
    have h3 : ((fun l : ℝ => (l : ℂ)) '' Ici (V0 k)).Nonempty := ⟨_, V0 k, self_mem_Ici, rfl⟩
    refine ⟨Metric.infDist z _, (h1.notMem_iff_infDist_pos h3).1 h2, fun ξ => ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem ⟨_, le_mult k ξ, rfl⟩
  have h0 : ∀ ξ, (mult k ξ : ℂ) - z ≠ 0 := fun ξ => norm_pos_iff.1 (hδ.trans_le (hd ξ))
  set r : ℝ → ℂ := fun ξ => ((mult k ξ : ℂ) - z)⁻¹ with hr
  have hrc : Continuous r :=
    ((Complex.continuous_ofReal.comp (continuous_mult k)).sub continuous_const).inv₀ h0
  have hrb : ∀ ξ, ‖r ξ‖ ≤ δ⁻¹ := fun ξ => by
    rw [hr, norm_inv]; exact inv_anti₀ hδ (hd ξ)
  set M := bddMul r hrc δ⁻¹ hrb with hM
  have hMae : ∀ v, M v =ᵐ[volume] fun ξ => r ξ * v ξ := bddMul_ae r hrc _ hrb
  have hdom : ∀ v, M v ∈ multDom k := fun v => by
    refine ((Lp.memLp v).add ((Lp.memLp (M v)).const_mul z)).ae_eq ?_
    filter_upwards [hMae v] with ξ h1
    rw [Pi.add_apply, h1, hr]
    have := h0 ξ
    field_simp
    ring
  refine ⟨(Fou.symm : L2R →L[ℂ] L2R) ∘L M ∘L (Fou : L2R →L[ℂ] L2R), fun g => ?_, fun f => ?_⟩
  · refine ⟨mem_domain_symm (hdom (Fou g)), Fou.injective ?_⟩
    have e : Fou (Fou.symm (M (Fou g))) = M (Fou g) := Fou.apply_symm_apply _
    have h1 := Fou_axisOp k ⟨_, mem_domain_symm (hdom (Fou g))⟩ e
    rw [map_sub, map_smul]
    refine Lp.ext ?_
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [h1, Lp.coeFn_smul z (Fou (Fou.symm (M (Fou g)))), hMae (Fou g)]
      with ξ h3 h4 h5
    have h6 : (Fou (Fou.symm (M (Fou g)))) ξ = r ξ * (Fou g) ξ := by rw [e, h5]
    refine (congrArg₂ (· - ·) h3 h4).trans ?_
    rw [Pi.smul_apply, smul_eq_mul, h6, h5, hr]
    have := h0 ξ
    field_simp
  · refine Fou.injective ?_
    change Fou (Fou.symm (M (Fou _))) = _
    rw [Fou.apply_symm_apply, map_sub, map_smul]
    refine Lp.ext ((hMae _).trans ?_)
    filter_upwards [Lp.coeFn_sub (Fou (axisOp k f)) (z • Fou f), Fou_axisOp k f rfl,
      Lp.coeFn_smul z (Fou f)] with ξ h2 h3 h4
    rw [h2, Pi.sub_apply, h3, h4, Pi.smul_apply, smul_eq_mul, hr]
    have := h0 ξ
    field_simp

/-- For `l ≥ V_0` there are `v ≠ 0` for which `(4π²ξ² + V_0 - l) v` is as small as one likes,
compared with `v`. -/
lemma exists_approx (k : ℝ) {l : ℝ} (hl : V0 k ≤ l) {ε : ℝ} (hε0 : 0 < ε) : ∃ v ∈ multDom k,
    0 < ‖v‖ ∧ ∀ᵐ ξ, ‖(mult k ξ : ℂ) * v ξ - l * v ξ‖ ≤ ε * ‖v ξ‖ := by
  -- a point `ξ₀` with `4π²ξ₀² + V_0 = l`, and a short interval on which the multiplier is near `l`
  obtain ⟨ξ₀, h0⟩ : ∃ ξ₀, mult k ξ₀ = l := ⟨√(l - V0 k) / (2 * π), by
    rw [mult, mul_div_cancel₀ _ two_pi_pos.ne', sq_sqrt (sub_nonneg.2 hl)]; ring⟩
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (continuous_mult k).continuousAt ε hε0
  have h2 : ∀ ξ ∈ Ioo (ξ₀ - δ) (ξ₀ + δ), ‖(mult k ξ : ℂ) - l‖ ≤ ε := fun ξ hξ' => by
    have h3 := (h1 (show dist ξ ξ₀ < δ by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hξ'.1], by linarith [hξ'.2]⟩)).le
    rw [h0, Real.dist_eq] at h3
    rwa [← Complex.ofReal_sub, Complex.norm_real]
  -- its indicator
  have hfin : volume (Ioo (ξ₀ - δ) (ξ₀ + δ)) ≠ ⊤ := by simp
  obtain ⟨v, hv⟩ : ∃ v : L2R, v = indicatorConstLp 2 measurableSet_Ioo hfin (1 : ℂ) := ⟨_, rfl⟩
  have hva : v =ᵐ[volume] (Ioo (ξ₀ - δ) (ξ₀ + δ)).indicator fun _ => 1 := by
    rw [hv]; exact indicatorConstLp_coeFn
  have hv0 : 0 < ‖v‖ := by
    rw [hv, norm_indicatorConstLp (by simp) (by simp), norm_one, one_mul]
    refine rpow_pos_of_pos ?_ _
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨by simp [hδ], by simp⟩
  have key : ∀ᵐ ξ, ‖((mult k ξ : ℂ) - l) * v ξ‖ ≤ ε * ‖v ξ‖ := by
    filter_upwards [hva] with ξ h3
    rw [h3, norm_mul]
    by_cases h4 : ξ ∈ Ioo (ξ₀ - δ) (ξ₀ + δ)
    · exact mul_le_mul_of_nonneg_right (h2 ξ h4) (norm_nonneg _)
    · rw [indicator_of_notMem h4]; simp
  refine ⟨v, ?_, hv0, key.mono fun ξ h => by rwa [← sub_mul]⟩
  have h3 : MemLp (fun ξ => ((mult k ξ : ℂ) - l) * v ξ) 2 volume :=
    (Lp.memLp v).of_le_mul (((Complex.continuous_ofReal.comp (continuous_mult k)).sub
      continuous_const).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) key
  refine (h3.add ((Lp.memLp v).const_mul (l : ℂ))).ae_eq (.of_forall fun ξ => ?_)
  simp only [Pi.add_apply]; ring

lemma not_resolvent (k : ℝ) {l : ℝ} (hl : V0 k ≤ l) : ¬ InResolvent (axisOp k) l := by
  rintro ⟨R, -, hR⟩
  have hR0 := norm_nonneg R
  obtain ⟨v, hdom, hv0, key⟩ := exists_approx k hl (ε := (2 * (‖R‖ + 1))⁻¹) (by positivity)
  have e : Fou (Fou.symm v) = v := Fou.apply_symm_apply v
  obtain ⟨f, hf⟩ : ∃ f : (axisOp k).domain, (f : L2R) = Fou.symm v :=
    ⟨⟨_, mem_domain_symm hdom⟩, rfl⟩
  have e' : Fou f = v := by rw [hf, e]
  have h6 : ‖axisOp k f - (l : ℂ) • (f : L2R)‖ ≤ (2 * (‖R‖ + 1))⁻¹ * ‖v‖ := by
    rw [← Fou.norm_map, map_sub, map_smul, e']
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (Fou (axisOp k f)) ((l : ℂ) • v), Fou_axisOp k f e',
      Lp.coeFn_smul (l : ℂ) v, key] with ξ h7 h8 h9 h10
    rwa [h7, Pi.sub_apply, h8, h9, Pi.smul_apply, smul_eq_mul]
  have h7 : ‖v‖ ≤ ‖R‖ * ((2 * (‖R‖ + 1))⁻¹ * ‖v‖) := by
    calc ‖v‖ = ‖R (axisOp k f - (l : ℂ) • (f : L2R))‖ := by rw [hR f, ← e', Fou.norm_map]
      _ ≤ ‖R‖ * ‖axisOp k f - (l : ℂ) • (f : L2R)‖ := R.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 hR0
  have h8 : ‖R‖ * (2 * (‖R‖ + 1))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  rw [← mul_assoc] at h7
  exact absurd h7 (not_le.2 (by simpa using mul_lt_mul_of_pos_right h8 hv0))

/-- **Section 3.3.** The spectrum of `-∂² + V_0` on the whole axis is `[V_0, ∞)`. -/
theorem axis_spectrum (k : ℝ) (z : ℂ) :
    ¬ InResolvent (axisOp k) z ↔ ∃ l : ℝ, V0 k ≤ l ∧ z = l :=
  ⟨fun h => by_contra fun h1 => h (resolvent_of_not_mem k h1), fun ⟨_, hl, h⟩ => by
    rw [h]; exact not_resolvent k hl⟩

lemma fourier_schwartz_deriv (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (derivCLM ℂ ℂ f) ξ = 2 * π * Complex.I * ξ * 𝓕 f ξ := by
  have h : (derivCLM ℂ ℂ f : ℝ → ℂ) = deriv f := funext fun t => derivCLM_apply ℂ f t
  have h1 : Integrable (deriv f) := h ▸ (derivCLM ℂ ℂ f).integrable
  rw [fourier_coe, h, Real.fourier_deriv f.integrable f.differentiable h1, fourier_coe]
  rfl

/-- The Fourier transform of the class of a Schwartz function is the class of its Fourier
transform. -/
lemma Fou_schwartz (f : 𝓢(ℝ, ℂ)) {v : L2R} (hv : v =ᵐ[volume] f) :
    Fou v =ᵐ[volume] (𝓕 f : 𝓢(ℝ, ℂ)) := by
  have h1 : v = f.toLp 2 := Lp.ext (hv.trans (coeFn_toLp f 2 volume).symm)
  have h2 : Fou v = (𝓕 f).toLp 2 := by rw [h1]; exact toLp_fourier_eq f
  rw [h2]
  exact coeFn_toLp (𝓕 f) 2 volume

/-- The Schwartz function `-f'' + V_0 f`. -/
noncomputable def schwartzOp (k : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  -derivCLM ℂ ℂ (derivCLM ℂ ℂ f) + (V0 k : ℂ) • f

lemma schwartzOp_apply (k : ℝ) (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    schwartzOp k f t = -deriv (deriv f) t + V0 k * f t := by
  have h5 : (derivCLM ℂ ℂ f : ℝ → ℂ) = deriv f := funext fun t => derivCLM_apply ℂ f t
  change -(derivCLM ℂ ℂ (derivCLM ℂ ℂ f)) t + (V0 k : ℂ) • f t = _
  rw [derivCLM_apply, h5, smul_eq_mul]

lemma fourier_schwartzOp (k : ℝ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (schwartzOp k f) ξ = (mult k ξ : ℂ) * 𝓕 f ξ := by
  have h1 : 𝓕 (schwartzOp k f) =
      -𝓕 (derivCLM ℂ ℂ (derivCLM ℂ ℂ f)) + (V0 k : ℂ) • 𝓕 f := by
    simp only [schwartzOp, ← fourierTransformCLM_apply ℂ, map_add, map_neg, map_smul]
  rw [h1]
  change -(𝓕 (derivCLM ℂ ℂ (derivCLM ℂ ℂ f))) ξ + (V0 k : ℂ) • (𝓕 f) ξ = _
  rw [fourier_schwartz_deriv, fourier_schwartz_deriv, mult, smul_eq_mul]
  push_cast
  linear_combination (-(2 * π * ξ) ^ 2 * 𝓕 f ξ : ℂ) * Complex.I_sq

/-- On Schwartz functions the operator is `f ↦ -f'' + V_0 f`: the class `v` of a Schwartz function
`f` is in the domain, and `A v` is the class of `-f'' + V_0 f`. -/
theorem axisOp_schwartz (k : ℝ) (f : 𝓢(ℝ, ℂ)) {v : L2R} (hv : v =ᵐ[volume] f) :
    ∃ h : v ∈ (axisOp k).domain,
      axisOp k ⟨v, h⟩ =ᵐ[volume] fun t => -deriv (deriv f) t + V0 k * f t := by
  obtain ⟨w, hw⟩ : ∃ w : L2R, w =ᵐ[volume] schwartzOp k f :=
    ⟨(schwartzOp k f).toLp 2, coeFn_toLp _ 2 volume⟩
  have h1 : (fun ξ => (mult k ξ : ℂ) * (Fou v) ξ) =ᵐ[volume] Fou w := by
    filter_upwards [Fou_schwartz f hv, Fou_schwartz _ hw] with ξ h2 h3
    rw [h2, h3, fourier_schwartzOp]
  have h2 : Fou v ∈ multDom k := (Lp.memLp (Fou w)).ae_eq h1.symm
  have h3 : v ∈ (axisOp k).domain := by
    have h4 := mem_domain_symm h2
    rwa [Fou.symm_apply_apply] at h4
  refine ⟨h3, ?_⟩
  have h4 : axisOp k ⟨v, h3⟩ = w :=
    Fou.injective (Lp.ext ((Fou_axisOp k ⟨v, h3⟩ rfl).trans h1))
  rw [h4]
  exact hw.trans (.of_eq (funext fun t => schwartzOp_apply k f t))

end Substrate
