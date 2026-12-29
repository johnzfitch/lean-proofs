/-
"Three Models, One Forcing", Sections 5 and 6, on `L²`: the Hilbert space `L²((0,∞), y^{k-2} dy)`,
the Liouville unitary `V_k` (Definition 5.3), the weighted Mellin transform `𝓜_k` (Definition 6.1),
the Plancherel measure `dξ/2π` (Theorem 5.6), and the diagonalization of the operator `T̃_k` by
`𝓜_k` on the whole space (Theorem 6.3).

In the variable `t = log y` the operator is the convolution with `ψ(t) = (2cosh(t/2))^{-k}`. For
`g ∈ L²` the function `ψ̂ ĝ` is in `L¹ ∩ L²`, so its inverse transform is an integral, and by
Plancherel's theorem this integral is `∫ ψ(t-s) g(s) ds` at every point `t`.
-/
import ThreeModels.Recency
import ThreeModels.UnitaryL2

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology ComplexConjugate EichlerKernel
open scoped FourierTransform ENNReal

/-! ### The Hilbert space and the Liouville unitary -/

/-- The measure `y^{k-2} dy` on `(0,∞)`. -/
noncomputable def petM (k : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun y => ENNReal.ofReal (y ^ (k - 2))

/-- The Hilbert space `𝓗_A^{(k)} = L²((0,∞), y^{k-2} dy)` of Definitions 5.1 and 6.1. -/
noncomputable abbrev HA (k : ℝ) := Lp ℂ 2 (petM k)

lemma ae_petM_pos (k : ℝ) : ∀ᵐ y ∂petM k, 0 < y :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma wcov_vk (k : ℝ) : WCov (petM k) volume Real.exp Real.log
    (fun t => Real.exp ((k - 1) / 2 * t)) where
  mφ := Real.measurable_exp
  mψ := Real.measurable_log
  mw := by fun_prop
  pos _ := Real.exp_pos _
  left := Real.log_exp
  right := (ae_petM_pos k).mono fun _ hy => Real.exp_log hy
  lint g hg := by
    have hd : Measurable fun y : ℝ => ENNReal.ofReal (y ^ (k - 2)) := by fun_prop
    have h1 := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
      (fun y => ENNReal.ofReal (y ^ (k - 2)) * g y)
    rw [image_univ, Real.range_exp, setLIntegral_univ] at h1
    rw [petM, lintegral_withDensity_eq_lintegral_mul _ hd hg]
    simp only [Pi.mul_apply]
    rw [h1]
    refine lintegral_congr fun t => ?_
    rw [← mul_assoc, abs_of_pos (Real.exp_pos t), ← ENNReal.ofReal_mul (Real.exp_pos t).le,
      ← Real.exp_mul, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 3
    push_cast
    ring

/-- **Definition 5.3**, the Liouville unitary `V_k : L²((0,∞), y^{k-2} dy) → L²(ℝ, dt)`. -/
noncomputable def Vk (k : ℝ) : HA k ≃ₗᵢ[ℂ] L2R := (wcov_vk k).unitary

/-- `V_k` is given by `(V_k f)(t) = e^{(k-1)t/2} f(e^t)`. -/
theorem Vk_ae (k : ℝ) (f : HA k) : Vk k f =ᵐ[volume] vk k f := (wcov_vk k).unitary_ae f

lemma Vk_toLp (k : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 (petM k)) :
    Vk k (hf.toLp f) = ((wcov_vk k).memLp hf).toLp (vk k f) := (wcov_vk k).unitary_toLp hf

lemma Vk_symm_ae (k : ℝ) (g : L2R) : (Vk k).symm g =ᵐ[petM k] vkInv k g := by
  filter_upwards [(wcov_vk k).unitary_symm_ae g, ae_petM_pos k] with y h1 h2
  rw [show (Vk k).symm g y = _ from h1, vkInv, ← ofReal_inv, ← Real.exp_neg,
    Real.rpow_def_of_pos h2]
  congr 3
  ring

/-! ### The weighted Mellin transform -/

/-- **Definition 6.1**, the weighted Mellin transform `𝓜_k = 𝓕 ∘ V_k`, a unitary map from
`L²((0,∞), y^{k-2} dy)` onto `L²(ℝ, dξ)`. -/
noncomputable def Mk (k : ℝ) : HA k ≃ₗᵢ[ℂ] L2R := (Vk k).trans fou

/-- **Definition 6.1**, the integral `(2π)^{-1/2} ∫_0^∞ f(y) y^{α_k-iξ} dy/y`, `α_k = (k-1)/2`. -/
noncomputable def mellinK (k : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ((1 / √(2 * Real.pi) : ℝ) : ℂ) *
    ∫ y in Ioi (0 : ℝ), f y * (y : ℂ) ^ (((k : ℂ) - 1) / 2 - ξ * I) / y

lemma mellinK_eq (k : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    mellinK k f ξ = ((1 / √(2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, vk k f t * exp (-(ξ * t) * I) := by
  rw [mellinK, integral_Ioi_exp]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h0 : ((Real.exp t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos t).ne'
  simp only
  rw [vk, cpow_def_of_ne_zero h0, ← ofReal_log (Real.exp_pos t).le, Real.log_exp,
    mul_div_cancel₀ _ h0, ofReal_exp ((k - 1) / 2 * t),
    show (t : ℂ) * (((k : ℂ) - 1) / 2 - ξ * I) =
      (((k - 1) / 2 * t : ℝ) : ℂ) + -(ξ * t) * I by push_cast; ring, exp_add]
  ring

/-- `𝓜_k` is given by the integral of Definition 6.1 whenever `V_k f` is integrable. -/
theorem Mk_ae (k : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 (petM k)) (hi : Integrable (vk k f)) :
    Mk k (hf.toLp f) =ᵐ[volume] mellinK k f := by
  have h := fou_toLp_ae hi ((wcov_vk k).memLp hf)
  rw [← Vk_toLp k hf] at h
  refine (show Mk k (hf.toLp f) =ᵐ[volume] _ from h).trans (.of_forall fun ξ => ?_)
  exact (mellinK_eq k f ξ).symm

/-! ### The Plancherel measure -/

/-- The coefficient `∫_0^∞ f(y) conj(φ_ξ(y)) y^{k-2} dy` of `f` on the eigenfunction `φ_ξ`. -/
noncomputable def coefPhi (k : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), f y * conj (phi k ξ y) * ((y ^ (k - 2) : ℝ) : ℂ)

lemma coefPhi_eq (k : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    coefPhi k f ξ = ∫ t : ℝ, vk k f t * exp (-(ξ * t) * I) := by
  rw [coefPhi, integral_Ioi_exp]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  have h := vk_phi k ξ t
  have h2 : conj (phi k ξ (Real.exp t)) =
      ((Real.exp (-((k - 1) / 2 * t)) : ℝ) : ℂ) * exp (-(ξ * t) * I) := by
    have e : phi k ξ (Real.exp t) =
        ((Real.exp (-((k - 1) / 2 * t)) : ℝ) : ℂ) * exp (ξ * t * I) := by
      rw [← h, vk, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ofReal_one, one_mul]
    rw [e, map_mul, conj_ofReal, ← exp_conj, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_I]
    congr 2; ring
  rw [h2, vk, ← Real.exp_mul]
  have e3 : Real.exp t * Real.exp (-((k - 1) / 2 * t)) * Real.exp (t * (k - 2)) =
      Real.exp ((k - 1) / 2 * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [← e3]
  push_cast
  ring

lemma coefPhi_eq_mellinK (k : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    coefPhi k f ξ = √(2 * Real.pi) * mellinK k f ξ := by
  have h : √(2 * Real.pi) ≠ 0 := by positivity
  rw [coefPhi_eq, mellinK_eq, ← mul_assoc, ← ofReal_mul, mul_one_div_cancel h, ofReal_one, one_mul]

lemma integral_norm_sq_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : ∫ x, ‖f x‖ ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  have h : ‖hf.toLp f‖ ^ 2 = (inner ℂ (hf.toLp f) (hf.toLp f)).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h, L2.inner_def, ← reCLM_apply, ← reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, reCLM_apply, RCLike.inner_apply, mul_conj, normSq_eq_norm_sq, ofReal_re]

lemma integral_petM (k : ℝ) (F : ℝ → ℝ) :
    ∫ y, F y ∂petM k = ∫ y in Ioi (0 : ℝ), F y * y ^ (k - 2) := by
  rw [petM, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun y => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy : 0 < y := hy
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hy.le _), smul_eq_mul, mul_comm]

/-- **Theorem 5.6, the Plancherel measure `dξ/2π`**, for the norm: for `f` in
`L²((0,∞), y^{k-2} dy)` with `V_k f` integrable,
`∫ |⟨f, φ_ξ⟩|² dξ/2π = ∫_0^∞ |f(y)|² y^{k-2} dy`. -/
theorem plancherel_phi (k : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 (petM k)) (hi : Integrable (vk k f)) :
    ∫ ξ : ℝ, ‖coefPhi k f ξ‖ ^ 2 * (1 / (2 * Real.pi)) =
      ∫ y in Ioi (0 : ℝ), ‖f y‖ ^ 2 * y ^ (k - 2) := by
  have h1 : ∀ ξ, ‖coefPhi k f ξ‖ ^ 2 * (1 / (2 * Real.pi)) = ‖mellinK k f ξ‖ ^ 2 := by
    intro ξ
    rw [coefPhi_eq_mellinK, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
  have h2 := Mk_ae k hf hi
  simp_rw [h1]
  rw [← integral_petM k fun y => ‖f y‖ ^ 2, integral_norm_sq_L2 hf,
    ← (Mk k).norm_map (hf.toLp f), ← Lp.toLp_coeFn (Mk k (hf.toLp f)) (Lp.memLp _),
    ← integral_norm_sq_L2 (Lp.memLp _)]
  refine integral_congr_ae ?_
  filter_upwards [h2] with ξ h3
  rw [h3]

/-- **Theorem 5.6, the Plancherel measure `dξ/2π`**, for the inversion: if `V_k f` is continuous and
integrable, and `ξ ↦ ⟨f, φ_ξ⟩` is integrable, then `f(y) = ∫ ⟨f, φ_ξ⟩ φ_ξ(y) dξ/2π` for `y > 0`. -/
theorem inversion_phi (k : ℝ) {f : ℝ → ℂ} (hc : Continuous (vk k f)) (hi : Integrable (vk k f))
    (hi2 : Integrable (coefPhi k f)) {y : ℝ} (hy : 0 < y) :
    f y = ∫ ξ : ℝ, coefPhi k f ξ * phi k ξ y * (1 / (2 * Real.pi) : ℝ) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have e1 : ∀ ξ, 𝓕 (vk k f) ξ = coefPhi k f (2 * Real.pi * ξ) := by
    intro ξ
    have h := fourier_scaled (vk k f) (2 * Real.pi * ξ)
    rwa [inv_mul_cancel_left₀ hp.ne', ← coefPhi_eq] at h
  have hF : Integrable (𝓕 (vk k f)) := by
    rw [show 𝓕 (vk k f) = _ from funext e1]
    exact hi2.comp_mul_left' hp.ne'
  have h := congrFun (hc.fourierInv_fourier_eq hi hF) (Real.log y)
  rw [Real.fourierInv_eq'] at h
  have h2 := Measure.integral_comp_mul_left
    (fun ξ : ℝ => coefPhi k f ξ * exp (ξ * Real.log y * I)) (2 * Real.pi)
  rw [abs_of_pos (by positivity), real_smul] at h2
  have h3 : ∀ ξ, phi k ξ y =
      ((Real.exp (-((k - 1) / 2 * Real.log y)) : ℝ) : ℂ) * exp (ξ * Real.log y * I) := by
    intro ξ
    have h := vk_phi k ξ (Real.log y)
    rw [vk, Real.exp_log hy] at h
    rw [← h, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one,
      one_mul]
  have h4 : f y = ((Real.exp (-((k - 1) / 2 * Real.log y)) : ℝ) : ℂ) * vk k f (Real.log y) := by
    rw [vk, Real.exp_log hy, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ofReal_one, one_mul]
  have h5 : ∫ ξ : ℝ, coefPhi k f ξ * phi k ξ y * (1 / (2 * Real.pi) : ℝ) =
      ((Real.exp (-((k - 1) / 2 * Real.log y)) : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) *
        ∫ ξ : ℝ, coefPhi k f ξ * exp (ξ * Real.log y * I)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only
    rw [h3 ξ, one_div]
    ring
  rw [h5, ← h2, h4, ← h]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [smul_eq_mul]
  rw [e1, mul_comm]
  congr 2
  simp
  ring

/-! ### The operator `T̃_k` on `L²` -/

lemma memLp_ptFunC {k : ℝ} (hk : 0 < k) : MemLp (fun u => (ptFun k u : ℂ)) 2 volume := by
  have hi := integrable_ptFunC hk
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine (integrable_ptFun (k := 2 * k) (by positivity)).congr (.of_forall fun u => ?_)
  simp only [norm_real, ptFun]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (two_cosh_pos _).le _),
    ← Real.rpow_natCast, ← Real.rpow_mul (two_cosh_pos _).le]
  congr 1
  push_cast; ring

lemma memLp_symb {k : ℝ} (hk : 0 < k) : MemLp (fun ξ => (symb k ξ : ℂ)) 2 volume := by
  have hm : AEStronglyMeasurable (fun ξ => (symb k ξ : ℂ)) volume :=
    (continuous_ofReal.comp (continuous_symb hk)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((integrable_symb hk).const_mul (symb k 0)).mono' (hm.norm.pow 2) (.of_forall fun ξ => ?_)
  have h1 := (symb_pos hk ξ).le
  rw [Real.norm_of_nonneg (by positivity), norm_real, Real.norm_of_nonneg h1, sq]
  exact mul_le_mul_of_nonneg_right (symb_le_zero hk ξ) h1

lemma memLp_shift {k : ℝ} (hk : 0 < k) (t : ℝ) :
    MemLp (fun s => (ptFun k (t - s) : ℂ)) 2 volume :=
  (memLp_ptFunC hk).comp_measurePreserving (Measure.measurePreserving_sub_left volume t)

/-- **The convolution theorem on `L²`** for `ψ(t) = (2cosh(t/2))^{-k}`: for `g ∈ L²(ℝ)` the integral
`∫ ψ(t-s) g(s) ds` converges absolutely for every `t`, it is in `L²`, and its Fourier transform is
`a_k(ξ) (𝓕 g)(ξ)`. -/
theorem conv_L2 {k : ℝ} (hk : 0 < k) (g : L2R) :
    (∀ t, Integrable fun s => (ptFun k (t - s) : ℂ) * g s) ∧
    ∃ h : L2R, (h =ᵐ[volume] fun t => ∫ s, (ptFun k (t - s) : ℂ) * g s) ∧
      fou h =ᵐ[volume] fun ξ => (symb k ξ : ℂ) * fou g ξ := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨fun t => (memLp_shift hk t).integrable_mul (Lp.memLp g), ?_⟩
  set m : ℝ → ℂ := fun ξ => (symb k (2 * Real.pi * ξ) : ℂ) with hm
  have hmc : Continuous m := continuous_ofReal.comp ((continuous_symb hk).comp (by fun_prop))
  have hmb : ∀ ξ, ‖m ξ‖ ≤ symb k 0 := fun ξ => by
    rw [hm, norm_real, Real.norm_of_nonneg (symb_pos hk _).le]; exact symb_le_zero hk _
  have hm2 : MemLp m 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hmc.aestronglyMeasurable]
    exact ((memLp_two_iff_integrable_sq_norm (memLp_symb hk).aestronglyMeasurable).1
      (memLp_symb hk)).comp_mul_left' hp.ne'
  have hG2 : MemLp (fun ξ => m ξ * ft g ξ) 2 volume := memLp_mulB hmc hmb (ft g)
  have hG1 : Integrable fun ξ => m ξ * ft g ξ := hm2.integrable_mul (Lp.memLp _)
  have key : ∀ t : ℝ, 𝓕⁻ (fun ξ => m ξ * ft g ξ) t = ∫ s, (ptFun k (t - s) : ℂ) * g s := by
    intro t
    have hi : Integrable fun s => (ptFun k (t - s) : ℂ) := (integrable_ptFunC hk).comp_sub_left t
    have hF : ∀ ξ, 𝓕 (fun s => (ptFun k (t - s) : ℂ)) ξ =
        m ξ * exp (-(2 * Real.pi * ξ) * t * I) := by
      intro ξ
      have h1 := integral_ptFun_shift hk (-(2 * Real.pi * ξ)) t
      rw [symb_neg] at h1
      push_cast at h1
      rw [Real.fourier_eq']
      refine Eq.trans ?_ h1
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only [smul_eq_mul]
      rw [mul_comm]
      congr 2
      simp
      ring
    have h2 : inner ℂ (ft ((memLp_shift hk t).toLp _)) (ft g) =
        inner ℂ ((memLp_shift hk t).toLp _) g := ft.inner_map_map _ _
    rw [L2.inner_def, L2.inner_def] at h2
    have h3 : ∫ s, (ptFun k (t - s) : ℂ) * g s =
        ∫ s, inner ℂ (((memLp_shift hk t).toLp _ : L2R) s) (g s) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_shift hk t).coeFn_toLp] with s h4
      rw [h4, RCLike.inner_apply, conj_ofReal, mul_comm]
    rw [h3, ← h2, Real.fourierInv_eq']
    refine integral_congr_ae ?_
    filter_upwards [ft_toLp_ae hi (memLp_shift hk t)] with ξ h5
    have e6 : ∀ a b : ℂ, inner ℂ a b = b * conj a := fun a b => RCLike.inner_apply a b
    rw [h5, hF, e6, map_mul, hm, conj_ofReal, ← exp_conj, smul_eq_mul]
    have e : conj (-(2 * Real.pi * ξ) * t * I : ℂ) =
        ((2 * Real.pi * inner ℝ ξ t : ℝ) : ℂ) * I := by
      simp only [map_mul, map_neg, conj_ofReal, conj_I, map_ofNat]
      simp
      ring
    rw [e]
    ring
  refine ⟨ft.symm (hG2.toLp _), ?_, ?_⟩
  · exact (ft_symm_toLp_ae hG1 hG2).trans (.of_forall key)
  · have h1 : ft (ft.symm (hG2.toLp _)) =ᵐ[volume] fun ξ => m ξ * ft g ξ := by
      rw [ft.apply_symm_apply]; exact hG2.coeFn_toLp
    have h2 := wcov_dil.unitary_ae (ft (ft.symm (hG2.toLp _)))
    have h3 := wcov_dil.unitary_ae (ft g)
    filter_upwards [show fou (ft.symm (hG2.toLp _)) =ᵐ[volume] _ from h2,
      show fou g =ᵐ[volume] _ from h3, wcov_dil.ae_comp h1] with ξ h4 h5 h6
    rw [h4, h5, h6, hm]
    simp only
    rw [mul_inv_cancel_left₀ hp.ne']
    ring

/-- **Theorem 6.3.** For `k > 0` the operator `T̃_k` with the kernel `(yy')^{1/2} (y+y')^{-k}` is a
bounded operator on `L²((0,∞), y^{k-2} dy)`, and `𝓜_k` diagonalizes it with the symbol
`a_k(ξ) = |Γ(k/2+iξ)|²/Γ(k)`: `𝓜_k (T̃_k f)(ξ) = a_k(ξ) (𝓜_k f)(ξ)` for every `f` in the space. The
integral that defines `(T̃_k f)(y)` converges absolutely for every `y > 0`. -/
theorem beta_diagonalization {k : ℝ} (hk : 0 < k) : ∃ T : HA k →L[ℂ] HA k,
    (∀ f : HA k, T f =ᵐ[petM k] tKer k f) ∧
    (∀ f : HA k, Mk k (T f) =ᵐ[volume] fun ξ => (symb k ξ : ℂ) * Mk k f ξ) ∧
    ‖T‖ ≤ symb k 0 := by
  have hc : Continuous fun ξ => (symb k ξ : ℂ) := continuous_ofReal.comp (continuous_symb hk)
  have hb : ∀ ξ, ‖(symb k ξ : ℂ)‖ ≤ symb k 0 := fun ξ => by
    rw [norm_real, Real.norm_of_nonneg (symb_pos hk _).le]; exact symb_le_zero hk _
  set B := mulB _ hc _ hb with hB
  have hBn : ‖B‖ ≤ symb k 0 := LinearMap.mkContinuous_norm_le _ (symb_pos hk 0).le _
  set T : HA k →L[ℂ] HA k := ((Mk k).symm : L2R →L[ℂ] HA k) ∘L B ∘L (Mk k : HA k →L[ℂ] L2R) with hT
  have hM : ∀ f, Mk k (T f) = B (Mk k f) := fun f => (Mk k).apply_symm_apply _
  refine ⟨T, fun f => ?_, fun f => ?_, ?_⟩
  · obtain ⟨-, h, h1, h2⟩ := conv_L2 hk (Vk k f)
    have h3 : Vk k (T f) = h := by
      refine fou.injective (Lp.ext ?_)
      refine (show fou (Vk k (T f)) =ᵐ[volume] _ from ?_).trans h2.symm
      rw [show fou (Vk k (T f)) = B (Mk k f) from hM f]
      exact mulB_ae hc hb _
    have h4 : T f = (Vk k).symm h := by rw [← h3, LinearIsometryEquiv.symm_apply_apply]
    have h5 := Vk_symm_ae k h
    rw [← h4] at h5
    filter_upwards [h5, (wcov_vk k).ae_comp' h1, ae_petM_pos k] with y h6 h7 h8
    rw [h6, ← vkInv_vk k (tKer k f) h8, vkInv, vkInv, h7, vk_tKer]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Vk_ae k f] with s h9
    rw [h9]
  · rw [hM]; exact mulB_ae hc hb _
  · refine ContinuousLinearMap.opNorm_le_bound _ (symb_pos hk 0).le fun f => ?_
    rw [← (Mk k).norm_map, hM, ← (Mk k).norm_map f]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hBn (norm_nonneg _))

end ThreeModels
