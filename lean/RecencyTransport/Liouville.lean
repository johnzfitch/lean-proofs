/-
"Identity-Protected Recency Transport", Definition 3.1, Lemma 3.1, Remark 2.1, Remark 3.1 and
Appendix B: the Liouville unitary `(U_k f)(t) = e^{α t} f(e^t)`, `α = (k - 1) / 2`, from
`L²((1, e^L), y^{k-2} dy)` to `L²(0, L)`, for functions with values in a complex space `E`.

The operator `𝓛_k f = -y^{2-k} (y^k f')'` is unbounded, so the statement `U_k 𝓛_k U_k⁻¹ = H_α` needs
domains. For `𝓛_k` the maximal domain is used: `f` is differentiable on `[1, e^L]`, `y^k f'` is
absolutely continuous, and `𝓛_k f` is square integrable. `U_k` maps it onto `H²(0, L)`. The theorem
is proved for every boundary condition. In particular `f'(1) = f'(e^L) = 0` corresponds to
`u' = α u` at both ends.

The change of variables for the measure is taken from the library `RecencyOperator`, which has these
results for real functions.
-/
import RecencyOperator.Domain
import RecencyTransport.Calculus

namespace RecencyTransport

open Set MeasureTheory ComplexConjugate Filter Topology
open RecencyOperator (muOn dil shift eig mode freq nmode)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {k L : ℝ} {f f' : ℝ → E}

/-! ### The unitary -/

/-- The measure `y^{k-2} dy` on `(1, e^L)`. -/
noncomputable abbrev pet (k L : ℝ) : Measure ℝ := muOn k (Ioc 1 (Real.exp L))

lemma dil_one (t : ℝ) : dil 1 t = Real.exp t := one_mul _

lemma image_exp (hL : 0 < L) : dil 1 '' Ioc 0 L = Ioc 1 (Real.exp L) := by
  have h := RecencyOperator.image_dil_Ioc one_pos (Real.one_lt_exp_iff.2 hL)
  rwa [div_one, Real.log_exp] at h

lemma ae_pet (hL : 0 < L) {p : ℝ → Prop} :
    (∀ᵐ y ∂pet k L, p y) ↔ ∀ᵐ t ∂iv 0 L, p (Real.exp t) := by
  have h := RecencyOperator.ae_muOn (k := k) one_pos
    (measurableSet_Ioc (a := (0 : ℝ)) (b := L)) (p := p)
  rw [image_exp hL] at h
  simpa only [dil_one] using h

lemma qmp_exp (k : ℝ) (hL : 0 < L) :
    QuasiMeasurePreserving Real.exp (iv 0 L) (pet k L) :=
  ⟨Real.measurable_exp, Measure.AbsolutelyContinuous.mk fun s hs h0 => by
    rw [Measure.map_apply Real.measurable_exp hs]
    exact measure_eq_zero_iff_ae_notMem.2
      ((ae_pet hL (p := fun y => y ∉ s)).1 (measure_eq_zero_iff_ae_notMem.1 h0))⟩

lemma qmp_log (k : ℝ) (hL : 0 < L) :
    QuasiMeasurePreserving Real.log (pet k L) (iv 0 L) :=
  ⟨Real.measurable_log, Measure.AbsolutelyContinuous.mk fun s hs h0 => by
    rw [Measure.map_apply Real.measurable_log hs]
    refine measure_eq_zero_iff_ae_notMem.2 ((ae_pet hL (p := fun y => Real.log y ∉ s)).2 ?_)
    simpa only [Real.log_exp] using measure_eq_zero_iff_ae_notMem.1 h0⟩

/-- The substitution `y = e^t` in integrals with respect to `y^{k-2} dy`. -/
lemma integral_pet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℝ) (hL : 0 < L)
    (h : ℝ → F) :
    ∫ y, h y ∂pet k L = ∫ t, Real.exp t ^ (k - 1) • h (Real.exp t) ∂iv 0 L := by
  rw [pet, ← image_exp hL, ← RecencyOperator.map_dil k one_pos measurableSet_Ioc,
    (RecencyOperator.measurableEmbedding_dil one_pos).integral_map,
    integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (.of_forall fun t => by simp)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [dil_one]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- `(U_k f)(t) = e^{α t} f(e^t)`, `α = (k - 1) / 2`. -/
noncomputable def Uk (k : ℝ) (f : ℝ → E) (t : ℝ) : E := Real.exp (shift k * t) • f (Real.exp t)

/-- `(U_k⁻¹ u)(y) = y^{-α} u(log y)`. -/
noncomputable def Vk (k : ℝ) (u : ℝ → E) (y : ℝ) : E := y ^ (-shift k) • u (Real.log y)

lemma Uk_Vk (k : ℝ) (u : ℝ → E) : Uk k (Vk k u) = u := by
  funext t
  rw [Uk, Vk, Real.log_exp, ← Real.exp_mul, smul_smul, ← Real.exp_add,
    show shift k * t + t * -shift k = 0 by ring, Real.exp_zero, one_smul]

lemma exp_mul_log {y : ℝ} (hy : 0 < y) (c : ℝ) : Real.exp (c * Real.log y) = y ^ c := by
  rw [Real.rpow_def_of_pos hy, mul_comm]

lemma Vk_Uk {y : ℝ} (hy : 0 < y) (k : ℝ) (f : ℝ → E) : Vk k (Uk k f) y = f y := by
  rw [Vk, Uk, Real.exp_log hy, exp_mul_log hy, smul_smul, ← Real.rpow_add hy, neg_add_cancel,
    Real.rpow_zero, one_smul]

lemma exp_shift_sq (k t : ℝ) :
    Real.exp t ^ (k - 1) = Real.exp (shift k * t) * Real.exp (shift k * t) := by
  rw [← Real.exp_mul, ← Real.exp_add, shift]; ring_nf

lemma aesm_Uk (hL : 0 < L) (hf : AEStronglyMeasurable f (pet k L)) :
    AEStronglyMeasurable (Uk k f) (iv 0 L) :=
  (Continuous.aestronglyMeasurable (f := fun t : ℝ => Real.exp (shift k * t)) (by fun_prop)).smul
    (hf.comp_quasiMeasurePreserving (qmp_exp k hL))

lemma aesm_Vk (hL : 0 < L) {u : ℝ → E} (hu : AEStronglyMeasurable u (iv 0 L)) :
    AEStronglyMeasurable (Vk k u) (pet k L) :=
  (Measurable.aestronglyMeasurable (f := fun y : ℝ => y ^ (-shift k)) (by fun_prop)).smul
    (hu.comp_quasiMeasurePreserving (qmp_log k hL))

lemma ae_pos (k : ℝ) (hL : 0 < L) : ∀ᵐ y ∂pet k L, 0 < y :=
  (ae_pet hL).2 (.of_forall fun t => Real.exp_pos t)

/-- `f` is square integrable for `y^{k-2} dy` if and only if `U_k f` is square integrable. -/
theorem memLp_Uk (hL : 0 < L) : MemLp f 2 (pet k L) ↔ MemLp (Uk k f) 2 (iv 0 L) := by
  have h : ∀ {f : ℝ → E}, AEStronglyMeasurable f (pet k L) →
      (MemLp f 2 (pet k L) ↔ MemLp (Uk k f) 2 (iv 0 L)) := fun {f} hf => by
    rw [memLp_two_iff_integrable_sq_norm hf, memLp_two_iff_integrable_sq_norm (aesm_Uk hL hf), pet,
      ← image_exp hL, RecencyOperator.integrable_muOn one_pos measurableSet_Ioc]
    refine integrable_congr (.of_forall fun t => ?_)
    simp only [dil_one, Uk]
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_pow, exp_shift_sq, sq (Real.exp _)]
  refine ⟨fun hf => (h hf.aestronglyMeasurable).1 hf, fun hf => ?_⟩
  have h1 : AEStronglyMeasurable f (pet k L) := (aesm_Vk hL hf.aestronglyMeasurable).congr <| by
    filter_upwards [ae_pos k hL] with y hy using Vk_Uk hy k f
  exact (h h1).2 hf

/-- **Lemma 3.1**: `U_k` preserves the inner product. -/
theorem integral_inner_Uk (hL : 0 < L) (f g : ℝ → E) :
    ∫ t, inner ℂ (Uk k f t) (Uk k g t) ∂iv 0 L = ∫ y, inner ℂ (f y) (g y) ∂pet k L := by
  rw [integral_pet k hL]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [Uk]
  rw [← Complex.coe_smul, ← Complex.coe_smul (Real.exp _) (g _), inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, exp_shift_sq, Complex.real_smul]
  push_cast; ring

/-- `U_k` as a linear isometry. -/
noncomputable def liouIso (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (k : ℝ)
    (hL : 0 < L) : Lp E 2 (pet k L) →ₗᵢ[ℂ] L2 0 L E where
  toFun f := ((memLp_Uk hL).1 (Lp.memLp f)).toLp (Uk k f)
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(ae_pet hL).1 (Lp.coeFn_add f g)] with t ht
    simp only [Uk, Pi.add_apply, ht, smul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(ae_pet hL).1 (Lp.coeFn_smul c f)] with t ht
    simp only [Uk, Pi.smul_apply, ht]
    exact smul_comm _ _ _
  norm_map' f := by
    have h : inner ℂ (((memLp_Uk hL).1 (Lp.memLp f)).toLp (Uk k f))
        (((memLp_Uk hL).1 (Lp.memLp f)).toLp (Uk k f)) = inner ℂ f f := by
      rw [inner_toLp, integral_inner_Uk hL, L2.inner_def]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖((memLp_Uk hL).1 (Lp.memLp f)).toLp (Uk k f)‖ ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

lemma liouIso_surjective (k : ℝ) (hL : 0 < L) : Function.Surjective (liouIso E k hL) := fun g => by
  have hg : MemLp (Vk k g) 2 (pet k L) := by
    rw [memLp_Uk hL, Uk_Vk]; exact Lp.memLp g
  refine ⟨hg.toLp _, Lp.ext ?_⟩
  refine (((memLp_Uk hL).1 (Lp.memLp (hg.toLp _))).coeFn_toLp).trans ?_
  filter_upwards [(ae_pet hL).1 hg.coeFn_toLp] with t ht
  rw [Uk, ht]
  exact congrFun (Uk_Vk k g) t

/-- **Definition 3.1** and the first statement of **Lemma 3.1**: `U_k` is a unitary map of
`L²((1, e^L), y^{k-2} dy)` onto `L²(0, L)`, here for functions with values in `E`. -/
noncomputable def liouU (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (k : ℝ)
    (hL : 0 < L) : Lp E 2 (pet k L) ≃ₗᵢ[ℂ] L2 0 L E :=
  LinearIsometryEquiv.ofSurjective (liouIso E k hL) (liouIso_surjective k hL)

/-- The values of `U_k`: `(U_k f)(t) = e^{α t} f(e^t)`. -/
theorem liouU_ae (k : ℝ) (hL : 0 < L) (f : Lp E 2 (pet k L)) :
    liouU E k hL f =ᵐ[iv 0 L] fun t => Real.exp (shift k * t) • f (Real.exp t) :=
  ((memLp_Uk hL).1 (Lp.memLp f)).coeFn_toLp

/-- The values of the inverse: `(U_k⁻¹ u)(y) = y^{-α} u(log y)`. -/
theorem liouU_symm_ae (k : ℝ) (hL : 0 < L) (g : L2 0 L E) :
    (liouU E k hL).symm g =ᵐ[pet k L] fun y => y ^ (-shift k) • g (Real.log y) := by
  have h1 := liouU_ae k hL ((liouU E k hL).symm g)
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  refine (ae_pet hL).2 ?_
  filter_upwards [h1] with t ht
  rw [Real.log_exp, ht, smul_smul, ← Real.exp_mul, ← Real.exp_add,
    show t * -shift k + shift k * t = 0 by ring, Real.exp_zero, one_smul]

/-! ### The operator `𝓛_k` -/

/-- `𝓛_k f = -y^{2-k} (y^k f')'`. The argument is the derivative `f'`. -/
noncomputable def Lk (k : ℝ) (f' : ℝ → E) (y : ℝ) : E :=
  -(y ^ (2 - k) • deriv (fun z => z ^ k • f' z) y)

/-- The maximal domain of `𝓛_k` on `(1, e^L)`. -/
structure PetDom (k L : ℝ) (f f' : ℝ → E) : Prop where
  hasDeriv : ∀ y ∈ Icc 1 (Real.exp L), HasDerivWithinAt f (f' y) (Icc 1 (Real.exp L)) y
  ac : AbsolutelyContinuousOnInterval (fun y => y ^ k • f' y) 1 (Real.exp L)
  sq : MemLp (Lk k f') 2 (pet k L)

/-- The derivative of `U_k f`. -/
noncomputable def Uk' (k : ℝ) (f f' : ℝ → E) (t : ℝ) : E :=
  Real.exp (shift k * t) • (shift k • f (Real.exp t) + Real.exp t • f' (Real.exp t))

lemma Uk'_eq (k : ℝ) (f f' : ℝ → E) (t : ℝ) : Uk' k f f' t =
    shift k • Uk k f t + Real.exp (-(shift k * t)) • (Real.exp t ^ k • f' (Real.exp t)) := by
  have e : Real.exp (-(shift k * t)) * Real.exp t ^ k = Real.exp (shift k * t) * Real.exp t := by
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, shift]; ring_nf
  rw [smul_smul, e, Uk', Uk]
  module

lemma exp_mem {t : ℝ} (ht : t ∈ Icc 0 L) : Real.exp t ∈ Icc 1 (Real.exp L) :=
  ⟨Real.one_le_exp ht.1, Real.exp_le_exp.2 ht.2⟩

lemma log_mem {y : ℝ} (hy : y ∈ Icc 1 (Real.exp L)) : Real.log y ∈ Icc 0 L :=
  ⟨Real.log_nonneg hy.1, (Real.log_le_iff_le_exp (one_pos.trans_le hy.1)).2 hy.2⟩

lemma hasDeriv_Uk (k : ℝ)
    (h : ∀ y ∈ Icc 1 (Real.exp L), HasDerivWithinAt f (f' y) (Icc 1 (Real.exp L)) y) :
    ∀ t ∈ Icc 0 L, HasDerivWithinAt (Uk k f) (Uk' k f f' t) (Icc 0 L) t := fun t ht => by
  have h1 := (h _ (exp_mem ht)).scomp t (Real.hasDerivAt_exp t).hasDerivWithinAt
    fun s hs => exp_mem hs
  have h2 := (((hasDerivAt_id t).const_mul (shift k)).exp).hasDerivWithinAt (s := Icc 0 L)
  refine (h2.smul h1).congr_deriv ?_
  simp only [Uk', Function.comp_apply, id]
  module

/-- `f` is differentiable if `U_k f` is. -/
lemma hasDeriv_of_Uk (k : ℝ)
    (h : ∀ t ∈ Icc 0 L, HasDerivWithinAt (Uk k f) (Uk' k f f' t) (Icc 0 L) t) :
    ∀ y ∈ Icc 1 (Real.exp L), HasDerivWithinAt f (f' y) (Icc 1 (Real.exp L)) y := fun y hy => by
  have hy0 : 0 < y := one_pos.trans_le hy.1
  have h1 := (h _ (log_mem hy)).scomp y (Real.hasDerivAt_log hy0.ne').hasDerivWithinAt
    fun z hz => log_mem hz
  have h2 := ((Real.hasDerivAt_rpow_const (p := -shift k) (.inl hy0.ne')).hasDerivWithinAt
    (s := Icc 1 (Real.exp L))).smul h1
  refine (h2.congr (fun z hz => (Vk_Uk (one_pos.trans_le hz.1) k f).symm)
    (Vk_Uk hy0 k f).symm).congr_deriv ?_
  have e : y ^ (-shift k) * y ^ shift k = 1 := by
    rw [← Real.rpow_add hy0, neg_add_cancel, Real.rpow_zero]
  simp only [Uk', Uk, Function.comp_apply]
  rw [exp_mul_log hy0, Real.exp_log hy0, Real.rpow_sub_one hy0.ne']
  simp only [smul_add, smul_smul]
  have e1 : y ^ (-shift k) * (y⁻¹ * (y ^ shift k * y)) = 1 := by
    field_simp; linear_combination e
  have e2 : -shift k * (y ^ (-shift k) / y) * y ^ shift k =
      -(y ^ (-shift k) * (y⁻¹ * (y ^ shift k * shift k))) := by
    field_simp
  rw [e1, e2]
  module

section

variable [FiniteDimensional ℂ E]

/-- `U_k 𝓛_k f = -(U_k f)'' + α² U_k f` almost everywhere. -/
lemma Uk_Lk (k : ℝ) (hL : 0 < L)
    (h : ∀ y ∈ Icc 1 (Real.exp L), HasDerivWithinAt f (f' y) (Icc 1 (Real.exp L)) y)
    (hac : AbsolutelyContinuousOnInterval (fun y => y ^ k • f' y) 1 (Real.exp L)) :
    Uk k (Lk k f') =ᵐ[iv 0 L] sch (shift k) (Uk k f) (Uk' k f f') := by
  have hae : ∀ᵐ y ∂pet k L, HasDerivAt (fun y => y ^ k • f' y)
      (deriv (fun y => y ^ k • f' y) y) y :=
    (RecencyOperator.ae_muP_iff one_pos).2 (ac_hasDerivAt (Real.one_le_exp hL.le) hac)
  filter_upwards [(ae_pet hL).1 hae, ae_iv_mem_Ioo 0 L] with t h1 h2
  have h3 := (hasDeriv_Uk k h t (Ioo_subset_Icc_self h2)).hasDerivAt (Icc_mem_nhds h2.1 h2.2)
  have h4 := (h3.const_smul (shift k)).add
    ((((hasDerivAt_id t).const_mul (shift k)).neg.exp).smul
      (h1.scomp t (Real.hasDerivAt_exp t)))
  have h5 : HasDerivAt (Uk' k f f') _ t :=
    h4.congr_of_eventuallyEq (.of_forall fun s => Uk'_eq k f f' s)
  have e : Real.exp (shift k * t) * Real.exp t ^ (2 - k) =
      Real.exp (-(shift k * t)) * Real.exp t := by
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, shift]; ring_nf
  rw [sch, h5.deriv, Uk'_eq]
  simp only [Function.comp_apply, id, Pi.neg_apply]
  rw [Uk, Lk, smul_neg, smul_smul, e, ← Complex.ofReal_pow, Complex.coe_smul]
  module

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
lemma ac_comp_exp (hL : 0 < L) {G : ℝ → E}
    (hG : AbsolutelyContinuousOnInterval G 1 (Real.exp L)) :
    AbsolutelyContinuousOnInterval (fun t => G (Real.exp t)) 0 L := by
  have h := RecencyOperator.ac_comp_dil one_pos (Real.one_lt_exp_iff.2 hL) hG
  rw [div_one, Real.log_exp] at h
  simpa only [dil_one] using h

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
lemma ac_comp_log (hL : 0 < L) {G : ℝ → E} (hG : AbsolutelyContinuousOnInterval G 0 L) :
    AbsolutelyContinuousOnInterval (fun y => G (Real.log y)) 1 (Real.exp L) := by
  have h : AbsolutelyContinuousOnInterval G 0 (Real.log (Real.exp L / 1)) := by
    rwa [div_one, Real.log_exp]
  simpa only [div_one] using
    RecencyOperator.ac_comp_log one_pos (Real.one_lt_exp_iff.2 hL) h

lemma ac_exp (c a b : ℝ) : AbsolutelyContinuousOnInterval (fun t => Real.exp (c * t)) a b := by
  refine ContDiffOn.absolutelyContinuousOnInterval fun t _ => ?_
  exact ContDiff.contDiffWithinAt (by fun_prop)

/-- **Lemma 3.1**: `U_k` maps the maximal domain of `𝓛_k` onto `H²(0, L)`. -/
theorem petDom_iff (hL : 0 < L) : PetDom k L f f' ↔ H2 0 L (Uk k f) (Uk' k f f') := by
  have hY : (1 : ℝ) < Real.exp L := Real.one_lt_exp_iff.2 hL
  constructor
  · intro h
    have hc : ContinuousOn f' (Icc 1 (Real.exp L)) := by
      have h1 : ContinuousOn (fun y : ℝ => y ^ (-k) • (y ^ k • f' y)) (Icc 1 (Real.exp L)) := by
        have h2 := h.ac.continuousOn
        rw [uIcc_of_le hY.le] at h2
        exact (continuousOn_id.rpow_const fun y hy =>
          .inl (one_pos.trans_le hy.1).ne').smul h2
      refine h1.congr fun y hy => ?_
      have hy0 : 0 < y := one_pos.trans_le hy.1
      simp only
      rw [smul_smul, ← Real.rpow_add hy0, neg_add_cancel, Real.rpow_zero, one_smul]
    have hf := ac_comp_exp hL (ac_of_hasDerivWithinAt hY.le h.hasDeriv hc)
    have hU : AbsolutelyContinuousOnInterval (Uk k f) 0 L := (ac_exp (shift k) 0 L).smul hf
    have hU' : AbsolutelyContinuousOnInterval (Uk' k f f') 0 L := by
      have h1 := (hU.const_smul (shift k)).add
        ((ac_exp (-shift k) 0 L).smul (ac_comp_exp hL h.ac))
      refine h1.congr fun t _ => ?_
      rw [Uk'_eq, ← neg_mul]; rfl
    refine ⟨hasDeriv_Uk k h.hasDeriv, hU', ?_⟩
    have h1 := ((memLp_Uk hL).1 h.sq).ae_eq (Uk_Lk k hL h.hasDeriv h.ac)
    have h2 : MemLp (Uk k f) 2 (iv 0 L) := by
      refine memLp_of_continuousOn ?_
      have := hU.continuousOn
      rwa [uIcc_of_le hL.le] at this
    refine ((h2.const_smul ((shift k : ℂ) ^ 2)).sub h1).ae_eq (.of_forall fun t => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, sch]; abel
  · intro h
    have hd := hasDeriv_of_Uk k h.hasDeriv
    have hac : AbsolutelyContinuousOnInterval (fun y => y ^ k • f' y) 1 (Real.exp L) := by
      have h1 := (RecencyOperator.ac_rpow one_pos hY (shift k)).smul
        ((ac_comp_log hL h.ac).sub ((ac_comp_log hL (h.ac_fun hL.le)).const_smul (shift k)))
      refine h1.congr fun y hy => ?_
      rw [uIcc_of_le hY.le] at hy
      have hy0 : 0 < y := one_pos.trans_le hy.1
      simp only [Pi.smul_apply', Pi.sub_apply]
      rw [Uk'_eq, add_sub_cancel_left, Real.exp_log hy0, ← neg_mul, exp_mul_log hy0, smul_smul,
        ← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero, one_smul]
    exact ⟨hd, hac, (memLp_Uk hL).2 ((h.memLp_sch (shift k)).ae_eq (Uk_Lk k hL hd hac).symm)⟩

/-- The derivative of `U_k⁻¹ u`. -/
noncomputable def Vk' (k : ℝ) (u u' : ℝ → E) (y : ℝ) : E :=
  y ^ (-shift k) • (y⁻¹ • (u' (Real.log y) - shift k • u (Real.log y)))

omit [FiniteDimensional ℂ E] in
lemma Uk'_Vk (k : ℝ) (u u' : ℝ → E) : Uk' k (Vk k u) (Vk' k u u') = u' := by
  funext t
  have h := Real.exp_pos t
  have e : Real.exp (shift k * t) * Real.exp t ^ (-shift k) = 1 := by
    rw [← Real.exp_mul, ← Real.exp_add, show shift k * t + t * -shift k = 0 by ring,
      Real.exp_zero]
  rw [Uk', Vk, Vk', Real.log_exp, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  rw [show Real.exp (shift k * t) * shift k * Real.exp t ^ (-shift k) = shift k by
      linear_combination shift k * e,
    show Real.exp (shift k * t) * Real.exp t * Real.exp t ^ (-shift k) * (Real.exp t)⁻¹ = 1 by
      field_simp; linear_combination e]
  module

/-- **Lemma 3.1**, the conjugation `U_k 𝓛_k U_k⁻¹ = -d²/dt² + α²`, as an equality of unbounded
operators, for every boundary condition `Θ`. The operator `𝓛_k`, on the functions `f` of its maximal
domain for which `U_k f` satisfies the condition, maps `g` to `h` if and only if the operator
`-∂² + α²` with the condition `Θ` maps `U_k g` to `U_k h`. For `Θ = ⊤` there is no boundary
condition. -/
theorem liouville_operator (k : ℝ) (hL : 0 < L) (Θ : Submodule ℂ (Bd E × Bd E))
    (g h : Lp E 2 (pet k L)) :
    (∃ f f', PetDom k L f f' ∧ (bv0 0 L (Uk k f), bv1 0 L (Uk' k f f')) ∈ Θ ∧
      g =ᵐ[pet k L] f ∧ h =ᵐ[pet k L] Lk k f') ↔
    ∃ hd : liouU E k hL g ∈ (extOp (shift k) Θ 0 L).domain,
      extOp (shift k) Θ 0 L ⟨_, hd⟩ = liouU E k hL h := by
  constructor
  · rintro ⟨f, f', hf, hb, hg, hh⟩
    have h1 : Dom Θ 0 L (Uk k f) (Uk' k f f') := ⟨(petDom_iff hL).1 hf, hb⟩
    have h2 : liouU E k hL g =ᵐ[iv 0 L] Uk k f := by
      filter_upwards [liouU_ae k hL g, (ae_pet hL).1 hg] with t h3 h4
      rw [h3, h4, Uk]
    refine ⟨⟨_, _, h1, h2⟩, Lp.ext ?_⟩
    filter_upwards [ext_apply (α := shift k) (Θ := Θ) ⟨_, _, _, h1, h2⟩ h1.h2 h2,
      Uk_Lk k hL hf.hasDeriv hf.ac, liouU_ae k hL h, (ae_pet hL).1 hh] with t h3 h4 h5 h6
    rw [h3, ← h4, h5, h6, Uk]
  · rintro ⟨⟨u, u', hu, hu1⟩, he⟩
    have h1 : PetDom k L (Vk k u) (Vk' k u u') := by
      rw [petDom_iff hL, Uk_Vk, Uk'_Vk]; exact hu.h2
    refine ⟨Vk k u, Vk' k u u', h1, by rw [Uk_Vk, Uk'_Vk]; exact hu.bc, ?_, ?_⟩
    · refine (ae_pet hL).2 ?_
      filter_upwards [liouU_ae k hL g, hu1] with t h3 h4
      have h5 : Uk k (Vk k u) t = Real.exp (shift k * t) • g (Real.exp t) := by
        rw [Uk_Vk, ← h4, h3]
      exact (smul_right_injective E (Real.exp_pos (shift k * t)).ne' h5).symm
    · refine (ae_pet hL).2 ?_
      filter_upwards [liouU_ae k hL h, ext_apply (α := shift k) (Θ := Θ) ⟨_, _, _, hu, hu1⟩ hu.h2
        hu1, Uk_Lk k hL h1.hasDeriv h1.ac] with t h3 h4 h5
      rw [Uk_Vk, Uk'_Vk, ← h4, he, h3] at h5
      exact (smul_right_injective E (Real.exp_pos (shift k * t)).ne' h5).symm

omit [FiniteDimensional ℂ E] in
/-- The Neumann conditions `f'(1) = f'(e^L) = 0` are the Robin conditions `u' = α u` for
`u = U_k f`. -/
lemma neumann_iff (k L : ℝ) (f f' : ℝ → E) :
    (bv0 0 L (Uk k f), bv1 0 L (Uk' k f f')) ∈ (robinB E (shift k)).graph ↔
      f' 1 = 0 ∧ f' (Real.exp L) = 0 := by
  have h : ∀ t, Uk' k f f' t = (shift k : ℂ) • Uk k f t ↔ f' (Real.exp t) = 0 := fun t => by
    have h1 := Real.exp_pos (-(shift k * t))
    have h2 : 0 < Real.exp t ^ k := by positivity
    rw [Uk'_eq, Complex.coe_smul, add_eq_left, smul_eq_zero_iff_right h1.ne',
      smul_eq_zero_iff_right h2.ne']
  have h0 := h 0
  rw [Real.exp_zero] at h0
  rw [← h0, ← h L]
  constructor
  · intro h1
    have h2 := congrArg (fun p : Bd E => p 0) (mem_graph.1 h1)
    have h3 := congrArg (fun p : Bd E => p 1) (mem_graph.1 h1)
    exact ⟨h2, neg_injective (h3.trans (neg_smul _ _))⟩
  · rintro ⟨h1, h2⟩
    exact mem_graph.2 (pair_ext h1 ((congrArg Neg.neg h2).trans (neg_smul _ _).symm))

/-- **Lemma 3.1** for the operator of Theorem 3.5: `H^id = U_k 𝓛_k U_k⁻¹`, where `𝓛_k` has the
conditions `f'(1) = f'(e^L) = 0`. -/
theorem liouville_neumann (k : ℝ) (hL : 0 < L) (g h : Lp E 2 (pet k L)) :
    (∃ f f', PetDom k L f f' ∧ (f' 1 = 0 ∧ f' (Real.exp L) = 0) ∧
      g =ᵐ[pet k L] f ∧ h =ᵐ[pet k L] Lk k f') ↔
    ∃ hd : liouU E k hL g ∈ (Hid E (shift k) L).domain,
      Hid E (shift k) L ⟨_, hd⟩ = liouU E k hL h := by
  refine Iff.trans ?_ (liouville_operator k hL _ g h)
  exact exists_congr fun f => exists_congr fun f' => by rw [neumann_iff]

/-! ### The Petersson gauge -/

/-- `ψ_n(y) = y^{-α} φ_n(log y)`. -/
noncomputable def psi (k L : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  y ^ (-shift k) * phi (shift k) 0 L n (Real.log y)

omit [FiniteDimensional ℂ E] in
/-- **Remark 3.1.** `c_n(U_k g) = ∫ ψ_n g y^{k-2} dy`, the coefficient of `g` with respect to
`ψ_n` in the space `L²((1, e^L), y^{k-2} dy)`. -/
theorem coeff_liouU (k : ℝ) (hL : 0 < L) (n : ℕ) (g : Lp E 2 (pet k L)) :
    coeff (shift k) 0 L n (liouU E k hL g) = ∫ y, (psi k L n y : ℂ) • g y ∂pet k L := by
  rw [integral_pet k hL, coeff]
  refine integral_congr_ae ?_
  filter_upwards [liouU_ae k hL g] with t ht
  have e : Real.exp t ^ (k - 1) * Real.exp t ^ (-shift k) = Real.exp (shift k * t) := by
    rw [← Real.rpow_add (Real.exp_pos t), ← Real.exp_mul, shift]; ring_nf
  rw [ht, psi, Real.log_exp, Complex.coe_smul, Complex.coe_smul, smul_smul, smul_smul, ← mul_assoc,
    e, mul_comm]

end

/-! ### The invariant mode, the constants and the normalization -/

/-- **Lemma 3.1**, last statement. `U_k` maps the constant `1` to `e^{α t}`. This function satisfies
`-u'' + α² u = 0`, and `𝓛_k 1 = 0`. -/
theorem invariant_mode (k t : ℝ) :
    Uk k (fun _ => (1 : ℂ)) t = Real.exp (shift k * t) ∧
    HasDerivAt (fun t => (Real.exp (shift k * t) : ℂ)) (shift k * Real.exp (shift k * t)) t ∧
    sch (shift k) (fun t => (Real.exp (shift k * t) : ℂ))
      (fun t => (shift k * Real.exp (shift k * t) : ℂ)) t = 0 ∧
    Lk k (fun _ => (0 : ℂ)) t = 0 := by
  have h : ∀ c : ℝ, HasDerivAt (fun t => (Real.exp (c * t) : ℂ)) (c * Real.exp (c * t)) t :=
    fun c => by
      have h1 := (((hasDerivAt_id t).const_mul c).exp).ofReal_comp
      refine h1.congr_deriv ?_
      rw [id]; push_cast; ring
  refine ⟨by simp [Uk], h _, ?_, by simp [Lk]⟩
  rw [sch, ((h (shift k)).const_mul (shift k : ℂ)).deriv, smul_eq_mul]
  ring

/-- **Remark 2.1.** With `s = k / 2` and `α = (k - 1) / 2` one has `α² = 1/4 - s (1 - s)` and
`k (2 - k) / 4 + (k - 1)² / 4 = 1/4`. For `k = 3/2` this is `3/16 + 1/16 = 1/4`, with `α = 1/4`. -/
theorem roelcke_bridge (k : ℝ) :
    shift k ^ 2 = 1 / 4 - k / 2 * (1 - k / 2) ∧ k * (2 - k) / 4 + (k - 1) ^ 2 / 4 = 1 / 4 ∧
      shift (3 / 2) = 1 / 4 ∧ (3 / 2 : ℝ) * (2 - 3 / 2) / 4 = 3 / 16 ∧
      ((3 / 2 : ℝ) - 1) ^ 2 / 4 = 1 / 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [shift]) <;> ring

/-- **Appendix B.** `φ_n = C_n u_n` with `C_0⁻² = (e^{2αL} - 1) / (2α)` for `α ≠ 0`, `C_0⁻² = L` for
`α = 0`, and `C_n⁻² = (L/2) (1 + α² L² / (n² π²))` for `n ≥ 1`. The `φ_n` are orthonormal. -/
theorem normalization (α : ℝ) (hL : 0 < L) :
    (∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ (∀ n t, phi α 0 L n t = C n * mode α L n t) ∧
      (α ≠ 0 → (C 0 ^ 2)⁻¹ = (Real.exp (2 * α * L) - 1) / (2 * α)) ∧
      (α = 0 → (C 0 ^ 2)⁻¹ = L) ∧
      ∀ n, n ≠ 0 → (C n ^ 2)⁻¹ = L / 2 * (1 + α ^ 2 * L ^ 2 / (n ^ 2 * Real.pi ^ 2))) ∧
    ∀ m n, ∫ t in 0..L, phi α 0 L m t * phi α 0 L n t = if m = n then 1 else 0 := by
  have h0 := RecencyOperator.integral_mode_sq_pos α hL
  have h1 : ∀ n, (((√(∫ s in 0..L, mode α L n s ^ 2))⁻¹) ^ 2)⁻¹ = ∫ s in 0..L, mode α L n s ^ 2 :=
    fun n => by rw [inv_pow, inv_inv, Real.sq_sqrt (h0 n).le]
  refine ⟨⟨fun n => (√(∫ s in 0..L, mode α L n s ^ 2))⁻¹,
    fun n => inv_pos.2 (Real.sqrt_pos.2 (h0 n)), fun n t => ?_, fun h => ?_, fun h => ?_,
    fun n hn => ?_⟩, fun m n => ?_⟩
  · rw [phi_eq, sub_zero, sub_zero]
  · simp only [h1]; exact RecencyOperator.integral_mode_zero_sq h L
  · simp only [h1]; subst h; exact RecencyOperator.integral_mode_zero_sq_zero L
  · simp only [h1]; exact RecencyOperator.integral_mode_sq α hL hn
  · rw [intervalIntegral.integral_of_le hL.le]
    exact (isL2Basis_phi α hL).ortho m n

end RecencyTransport
