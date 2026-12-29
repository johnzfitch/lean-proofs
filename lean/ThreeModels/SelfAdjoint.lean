/-
"Three Models, One Forcing", Proposition 6.2: the operator `P = -i(y ∂_y + α_k)` is self-adjoint
on `L²((0,∞), y^{k-2} dy)`, and the weighted Mellin transform `𝓜_k` carries it to multiplication by
`ξ`.

`PA k` is the operator with the domain `{f : ξ (𝓜_k f)(ξ) ∈ L²}`. On the functions
`y^{-(k-1)/2} g(log y)` with a Schwartz function `g` it is the differential operator. These
functions are a core: the adjoint of the restriction to them is already `PA k`, so the differential
operator is essentially self-adjoint there.
-/
import ThreeModels.MellinModel
import Mathlib.Analysis.InnerProductSpace.LinearPMap

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology ComplexConjugate SchwartzMap FourierTransform
open scoped LinearPMap InnerProductSpace

/-! ### Multiplication by `ξ` and the operator `P` -/

/-- The functions `h ∈ L²(ℝ)` with `ξ h(ξ) ∈ L²`. -/
noncomputable def mulXDom : Submodule ℂ L2R where
  carrier := {h | MemLp (fun ξ : ℝ => (ξ : ℂ) * h ξ) 2 volume}
  zero_mem' := by
    refine (MemLp.zero (ε := ℂ) (p := 2) (μ := volume)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h
    simp
  add_mem' := fun {f g} hf hg => by
    refine (MemLp.add hf hg).ae_eq ?_
    filter_upwards [Lp.coeFn_add f g] with ξ h
    simp only [Pi.add_apply, h, mul_add]
  smul_mem' := fun c f hf => by
    refine (MemLp.const_smul hf c).ae_eq ?_
    filter_upwards [Lp.coeFn_smul c f] with ξ h
    simp only [Pi.smul_apply, h, smul_eq_mul, mul_left_comm]

lemma mem_mulXDom {h : L2R} : h ∈ mulXDom ↔ MemLp (fun ξ : ℝ => (ξ : ℂ) * h ξ) 2 volume := Iff.rfl

/-- Multiplication by `ξ` on its natural domain. -/
noncomputable def mulX : mulXDom →ₗ[ℂ] L2R where
  toFun h := (mem_mulXDom.1 h.2).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [Lp.coeFn_add (f : L2R) (g : L2R)] with t ht
    simp only [Submodule.coe_add, Pi.add_apply, ht, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [Lp.coeFn_smul c (f : L2R)] with t ht
    simp only [Submodule.coe_smul, Pi.smul_apply, ht, smul_eq_mul, mul_left_comm]

lemma mulX_ae (h : mulXDom) : mulX h =ᵐ[volume] fun ξ : ℝ => (ξ : ℂ) * (h : L2R) ξ :=
  (mem_mulXDom.1 h.2).coeFn_toLp

/-- **Proposition 6.2, the operator** `P_{A,k}` on `L²((0,∞), y^{k-2} dy)`, with the domain
`{f : ξ (𝓜_k f)(ξ) ∈ L²}`. By `PA_core` it is `-i(y ∂_y + α_k)`. -/
noncomputable def PA (k : ℝ) : HA k →ₗ.[ℂ] HA k where
  domain := mulXDom.comap ((Mk k).toLinearEquiv : HA k →ₗ[ℂ] L2R)
  toFun := ((Mk k).symm.toLinearEquiv : L2R →ₗ[ℂ] HA k) ∘ₗ mulX ∘ₗ
    (((Mk k).toLinearEquiv : HA k →ₗ[ℂ] L2R).restrict fun _ h => h)

lemma mem_PA {k : ℝ} {f : HA k} :
    f ∈ (PA k).domain ↔ MemLp (fun ξ : ℝ => (ξ : ℂ) * Mk k f ξ) 2 volume := Iff.rfl

/-- **Proposition 6.2, `𝓜_k P 𝓜_k^{-1} = ξ`**. -/
theorem Mk_PA {k : ℝ} (f : (PA k).domain) :
    Mk k (PA k f) =ᵐ[volume] fun ξ : ℝ => (ξ : ℂ) * Mk k (f : HA k) ξ := by
  have h : Mk k (PA k f) = mulX ⟨Mk k (f : HA k), f.2⟩ := (Mk k).apply_symm_apply _
  rw [h]
  exact mulX_ae _

lemma PA_of_ae {k : ℝ} {f w : HA k} (h : Mk k w =ᵐ[volume] fun ξ : ℝ => (ξ : ℂ) * Mk k f ξ) :
    ∃ hf : f ∈ (PA k).domain, PA k ⟨f, hf⟩ = w := by
  have hf : f ∈ (PA k).domain := mem_PA.2 ((Lp.memLp (Mk k w)).ae_eq h)
  exact ⟨hf, (Mk k).injective (Lp.ext ((Mk_PA ⟨f, hf⟩).trans h.symm))⟩

/-- `P` is symmetric. -/
lemma PA_symm {k : ℝ} (f g : (PA k).domain) : ⟪PA k f, (g : HA k)⟫_ℂ = ⟪(f : HA k), PA k g⟫_ℂ := by
  rw [← (Mk k).inner_map_map (PA k f), ← (Mk k).inner_map_map (f : HA k), L2.inner_def,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Mk_PA f, Mk_PA g] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, conj_ofReal]
  ring

/-! ### The core -/

/-- The class of the function `y^{-(k-1)/2} g(log y)` for a Schwartz function `g`. -/
noncomputable def coreV (k : ℝ) (g : 𝓢(ℝ, ℂ)) : HA k := (Vk k).symm (g.toLp 2)

lemma coreV_ae (k : ℝ) (g : 𝓢(ℝ, ℂ)) : coreV k g =ᵐ[petM k] vkInv k g := by
  filter_upwards [Vk_symm_ae k (g.toLp 2), (wcov_vk k).ae_comp' (coeFn_toLp g 2 volume)]
    with y h1 h2
  rw [show coreV k g y = _ from h1, vkInv, vkInv, h2]

lemma Mk_coreV (k : ℝ) (g : 𝓢(ℝ, ℂ)) : Mk k (coreV k g) =ᵐ[volume] fun ξ =>
    (√((2 * Real.pi)⁻¹) : ℂ) * 𝓕 g ((2 * Real.pi)⁻¹ * ξ) := by
  have h1 : Mk k (coreV k g) = wcov_dil.unitary ((𝓕 g).toLp 2) := by
    rw [← SchwartzMap.toLp_fourier_eq]
    exact congrArg fou ((Vk k).apply_symm_apply _)
  rw [h1]
  filter_upwards [wcov_dil.unitary_ae ((𝓕 g).toLp 2),
    wcov_dil.ae_comp (coeFn_toLp (𝓕 g) 2 volume)] with ξ h2 h3
  rw [h2, h3]

lemma fourier_schwartz_deriv (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (derivCLM ℂ ℂ g) ξ = 2 * Real.pi * I * ξ * 𝓕 g ξ := by
  have h : (derivCLM ℂ ℂ g : ℝ → ℂ) = deriv g := funext fun t => derivCLM_apply ℂ g t
  have h1 : Integrable (deriv g) := h ▸ (derivCLM ℂ ℂ g).integrable
  rw [fourier_coe, h, Real.fourier_deriv g.integrable g.differentiable h1, fourier_coe]
  rfl

/-- The Schwartz function `-i g'`. -/
noncomputable def dS (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := -I • derivCLM ℂ ℂ g

lemma dS_apply (g : 𝓢(ℝ, ℂ)) (t : ℝ) : dS g t = -I * deriv g t := by
  rw [dS]
  change -I • derivCLM ℂ ℂ g t = _
  rw [derivCLM_apply, smul_eq_mul]

lemma fourier_dS (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) : 𝓕 (dS g) ξ = 2 * Real.pi * ξ * 𝓕 g ξ := by
  have h3 : 𝓕 (dS g) = -I • 𝓕 (derivCLM ℂ ℂ g) := by
    simp only [dS, ← fourierTransformCLM_apply ℂ, map_smul]
  rw [h3]
  change -I • 𝓕 (derivCLM ℂ ℂ g) ξ = _
  rw [fourier_schwartz_deriv, smul_eq_mul]
  linear_combination -(2 * Real.pi * ξ * 𝓕 g ξ : ℂ) * I_sq

lemma Mk_coreV_deriv (k : ℝ) (g : 𝓢(ℝ, ℂ)) :
    Mk k (coreV k (dS g)) =ᵐ[volume] fun ξ : ℝ => (ξ : ℂ) * Mk k (coreV k g) ξ := by
  filter_upwards [Mk_coreV k (dS g), Mk_coreV k g] with ξ h1 h2
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [h1, h2, fourier_dS]
  generalize 𝓕 g ((2 * Real.pi)⁻¹ * ξ) = G
  push_cast
  field_simp

lemma vkInv_differentiable (k : ℝ) (g : 𝓢(ℝ, ℂ)) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ (vkInv k g) y := by
  have h1 := (hasDerivAt_rpowC (-((k - 1) / 2)) hy).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : ℝ => g (Real.log y)) y :=
    (g.differentiableAt).comp y (Real.differentiableAt_log hy.ne')
  exact h1.fun_mul h2

/-- `V_k^{-1}(-i g') = P (V_k^{-1} g)`. -/
lemma vkInv_deriv (k : ℝ) (g : 𝓢(ℝ, ℂ)) {y : ℝ} (hy : 0 < y) :
    vkInv k (dS g) y = pA k (vkInv k g) y := by
  have h4 := vk_pA k (f := vkInv k g) fun y hy => vkInv_differentiable k g hy
  rw [← vkInv_vk k (pA k (vkInv k g)) hy, h4, vk_vkInv, vkInv, vkInv, dS_apply]

lemma twiceDiff_vkInv (k : ℝ) (g : 𝓢(ℝ, ℂ)) : TwiceDiff (vkInv k g) := by
  refine ⟨fun y hy => vkInv_differentiable k g hy, fun y hy => ?_⟩
  have h5 : deriv (vkInv k g) =ᶠ[𝓝 y] fun t =>
      (t : ℂ)⁻¹ * (I * vkInv k (dS g) t - (k - 1) / 2 * vkInv k g t) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    rw [vkInv_deriv k g ht, pA]
    field_simp
    linear_combination (t * deriv (vkInv k g) t * 2 + (k - 1) * vkInv k g t : ℂ) * I_sq
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h5
  have h6 : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ)⁻¹) y :=
    ((hasDerivAt_id' y).ofReal_comp.differentiableAt).inv (ofReal_ne_zero.2 hy.ne')
  exact h6.fun_mul (((vkInv_differentiable k _ hy).const_mul I).fun_sub
    ((vkInv_differentiable k g hy).const_mul _))

/-- **Proposition 6.2, `P` is the differential operator**: for a Schwartz function `g` the class of
`f(y) = y^{-(k-1)/2} g(log y)` is in the domain of `P`, and `P f = -i (y f' + (k-1)/2 f)`. -/
theorem PA_core (k : ℝ) (g : 𝓢(ℝ, ℂ)) : ∃ h : coreV k g ∈ (PA k).domain,
    coreV k g =ᵐ[petM k] vkInv k g ∧ PA k ⟨coreV k g, h⟩ =ᵐ[petM k] pA k (vkInv k g) := by
  obtain ⟨h, h1⟩ := PA_of_ae (Mk_coreV_deriv k g)
  refine ⟨h, coreV_ae k g, ?_⟩
  rw [h1]
  filter_upwards [coreV_ae k (dS g), ae_petM_pos k] with y h2 h3
  rw [h2, vkInv_deriv k g h3]

/-- Every smooth function with compact support is `𝓜_k` of an element of the core. -/
lemma exists_core (k : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∃ g : 𝓢(ℝ, ℂ), Mk k (coreV k g) =ᵐ[volume] fun ξ => (φ ξ : ℂ) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  set c : ℝ := (√((2 * Real.pi)⁻¹))⁻¹ with hcdef
  have hs : HasCompactSupport fun u : ℝ => ((c * φ (2 * Real.pi * u) : ℝ) : ℂ) := by
    have h1 : HasCompactSupport fun u : ℝ => φ (2 * Real.pi * u) :=
      hc.comp_homeomorph (Homeomorph.mulLeft₀ (2 * Real.pi) hp.ne')
    exact h1.comp_left (g := fun x : ℝ => ((c * x : ℝ) : ℂ)) (by simp)
  have hd : ContDiff ℝ (⊤ : ℕ∞) fun u : ℝ => ((c * φ (2 * Real.pi * u) : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_const.mul (hφ.comp (contDiff_const.mul contDiff_id)))
  set η : 𝓢(ℝ, ℂ) := hs.toSchwartzMap hd with hη
  refine ⟨𝓕⁻ η, ?_⟩
  filter_upwards [Mk_coreV k (𝓕⁻ η)] with ξ h1
  rw [h1, FourierTransform.fourier_fourierInv_eq]
  change _ * ((c * φ (2 * Real.pi * ((2 * Real.pi)⁻¹ * ξ)) : ℝ) : ℂ) = _
  rw [mul_inv_cancel_left₀ hp.ne', ← ofReal_mul, ← mul_assoc, hcdef,
    mul_inv_cancel₀ (by positivity), one_mul]

lemma key_adj {k : ℝ} {y w : HA k}
    (h : ∀ g : 𝓢(ℝ, ℂ), ⟪w, coreV k g⟫_ℂ = ⟪y, coreV k (dS g)⟫_ℂ) :
    ∃ hy : y ∈ (PA k).domain, PA k ⟨y, hy⟩ = w := by
  refine PA_of_ae ?_
  have hloc : LocallyIntegrable (fun ξ : ℝ => (ξ : ℂ) * Mk k y ξ) volume := by
    have h1 := (Lp.memLp (Mk k y)).locallyIntegrable (by norm_num)
    exact locallyIntegrableOn_univ.1 ((locallyIntegrableOn_univ.2 h1).continuousOn_mul
      continuous_ofReal.continuousOn isOpen_univ.isLocallyClosed)
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (Mk k w)).locallyIntegrable (by norm_num)) hloc fun φ hφ hc => ?_
  obtain ⟨g, hg⟩ := exists_core k hφ hc
  have h2 := congrArg conj (h g)
  rw [inner_conj_symm, inner_conj_symm, ← (Mk k).inner_map_map (coreV k g),
    ← (Mk k).inner_map_map (coreV k (dS g)), L2.inner_def, L2.inner_def] at h2
  have h3 : ∫ ξ, φ ξ • Mk k w ξ = ∫ ξ, ⟪Mk k (coreV k g) ξ, Mk k w ξ⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with ξ h4
    rw [h4, RCLike.inner_apply, conj_ofReal, real_smul, mul_comm]
  have h4 : ∫ ξ, φ ξ • ((ξ : ℂ) * Mk k y ξ) =
      ∫ ξ, ⟪Mk k (coreV k (dS g)) ξ, Mk k y ξ⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [hg, Mk_coreV_deriv k g] with ξ h5 h6
    rw [h6, h5, RCLike.inner_apply, map_mul, conj_ofReal, conj_ofReal, real_smul]
    ring
  rw [h3, h4, h2]

lemma dense_core (k : ℝ) {S : Set (HA k)} (h : ∀ g, coreV k g ∈ S) : Dense S := by
  have h1 : DenseRange (coreV k) :=
    (Vk k).symm.surjective.denseRange.comp
      (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top)
      (Vk k).symm.continuous
  exact h1.mono (range_subset_iff.2 h)

lemma adj_eq {k : ℝ} {T : HA k →ₗ.[ℂ] HA k} (hT : T ≤ PA k)
    (hc : ∀ g, coreV k g ∈ T.domain) : T† = PA k := by
  have hd : Dense (T.domain : Set (HA k)) := dense_core k hc
  have hTa : ∀ g, T ⟨coreV k g, hc g⟩ = coreV k (dS g) := by
    intro g
    obtain ⟨h1, h2⟩ := PA_of_ae (Mk_coreV_deriv k g)
    rw [← h2]
    exact hT.2 rfl
  refine le_antisymm (show _ ∧ _ from ⟨fun y hy => ?_, fun y y' hyy' => ?_⟩) ?_
  · obtain ⟨h1, -⟩ := key_adj (y := y) (w := T† ⟨y, hy⟩) fun g => by
      rw [← hTa g]; exact LinearPMap.adjoint_isFormalAdjoint hd ⟨y, hy⟩ ⟨_, hc g⟩
    exact h1
  · obtain ⟨h1, h2⟩ := key_adj (y := (y : HA k)) (w := T† y) fun g => by
      rw [← hTa g]; exact LinearPMap.adjoint_isFormalAdjoint hd y ⟨_, hc g⟩
    rw [← h2]
    congr 1
    exact Subtype.ext hyy'
  · refine LinearPMap.IsFormalAdjoint.le_adjoint hd fun x y => ?_
    have h1 : T x = PA k ⟨x, hT.1 x.2⟩ := hT.2 rfl
    rw [h1]
    exact PA_symm _ _

/-- **Proposition 6.2, first statement**: `P` is self-adjoint on `L²((0,∞), y^{k-2} dy)`. -/
theorem PA_selfAdjoint (k : ℝ) : IsSelfAdjoint (PA k) :=
  adj_eq le_rfl fun g => (PA_core k g).1

/-- The restriction of `P` to the functions `y^{-(k-1)/2} g(log y)` with `g` a Schwartz function,
where `P` is the differential operator `-i(y ∂_y + α_k)`. -/
noncomputable def PCore (k : ℝ) : HA k →ₗ.[ℂ] HA k :=
  (PA k).domRestrict (LinearMap.range
    (((Vk k).symm.toLinearEquiv : L2R →ₗ[ℂ] HA k) ∘ₗ (toLpCLM ℂ (E := ℝ) ℂ 2 volume).toLinearMap))

/-- **Proposition 6.2, the differential operator is essentially self-adjoint**: the adjoint of its
restriction to the functions `y^{-(k-1)/2} g(log y)`, `g` a Schwartz function, is `P`. -/
theorem PCore_adjoint (k : ℝ) : (PCore k)† = PA k := by
  refine adj_eq ⟨inf_le_right, fun x y h => LinearPMap.domRestrict_apply h⟩ fun g => ?_
  exact ⟨⟨g, rfl⟩, (PA_core k g).1⟩

/-- **Proposition 6.2, the Casimir operator** `C = P² + 1/4` under `𝓜_k`: it is multiplication by
`ξ² + 1/4 = s(1-s)`, `s = 1/2 + iξ`. Here `f` and `P f` are in the domain of `P`. -/
theorem Mk_casimir {k : ℝ} (f : (PA k).domain) (hf : PA k f ∈ (PA k).domain) :
    Mk k (PA k ⟨PA k f, hf⟩ + (1 / 4 : ℂ) • (f : HA k)) =ᵐ[volume] fun ξ : ℝ =>
      (1 / 2 + ξ * I) * (1 - (1 / 2 + ξ * I)) * Mk k (f : HA k) ξ := by
  rw [map_add, map_smul]
  filter_upwards [Lp.coeFn_add (Mk k (PA k ⟨PA k f, hf⟩)) ((1 / 4 : ℂ) • Mk k (f : HA k)),
    Lp.coeFn_smul (1 / 4 : ℂ) (Mk k (f : HA k)), Mk_PA ⟨PA k f, hf⟩, Mk_PA f] with ξ h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  linear_combination (ξ : ℂ) ^ 2 * Mk k (f : HA k) ξ * I_sq

/-- **Proposition 6.2, the Casimir operator is `L_k + V_0(k)`**, on the core: for a Schwartz
function `g` and `f(y) = y^{-(k-1)/2} g(log y)` the element `P² f + f/4` is the class of the
function `L_k f + V_0(k) f`. -/
theorem casimir_core (k : ℝ) (g : 𝓢(ℝ, ℂ)) :
    ∃ (h1 : coreV k g ∈ (PA k).domain) (h2 : PA k ⟨coreV k g, h1⟩ ∈ (PA k).domain),
      PA k ⟨PA k ⟨coreV k g, h1⟩, h2⟩ + (1 / 4 : ℂ) • coreV k g =ᵐ[petM k] fun y =>
        recL k (vkInv k g) y + V0 k * vkInv k g y := by
  obtain ⟨h1, e1⟩ := PA_of_ae (Mk_coreV_deriv k g)
  obtain ⟨h2, e2⟩ := PA_of_ae (Mk_coreV_deriv k (dS g))
  have h3 : PA k ⟨coreV k g, h1⟩ ∈ (PA k).domain := by rw [e1]; exact h2
  refine ⟨h1, h3, ?_⟩
  have e3 : PA k ⟨PA k ⟨coreV k g, h1⟩, h3⟩ =
      coreV k (dS (dS g)) := by
    rw [← e2]; congr 1; exact Subtype.ext e1
  rw [e3]
  generalize hg2 : dS (dS g) = g2
  have h8 : ∀ y, 0 < y → vkInv k g2 y = pA k (pA k (vkInv k g)) y := by
    intro y hy
    have h9 : vkInv k (dS g) =ᶠ[𝓝 y] pA k (vkInv k g) := by
      filter_upwards [lt_mem_nhds hy] with t ht using vkInv_deriv k g ht
    rw [← hg2, vkInv_deriv k _ hy, pA, h9.deriv_eq, vkInv_deriv k g hy]
    rfl
  filter_upwards [Lp.coeFn_add (coreV k g2) ((1 / 4 : ℂ) • coreV k g),
    Lp.coeFn_smul (1 / 4 : ℂ) (coreV k g), coreV_ae k g2, coreV_ae k g, ae_petM_pos k]
    with y a1 a2 a3 a4 hy
  rw [a1, Pi.add_apply, a2, Pi.smul_apply, a3, a4, smul_eq_mul,
    ← casimir_eq k (twiceDiff_vkInv k g) hy, h8 y hy]

end ThreeModels
