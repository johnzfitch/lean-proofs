/-
The substitution `y = e^t`, `(U f)(t) = e^{(k-1) t / 2} f(e^t)`, which the papers call the Liouville
unitary.

It carries `L²(y^{k-2} dy)` on a set of positive numbers isometrically onto `L²(dt)` on the
corresponding set, and the operator `L_k u = -y^{2-k} (y^k u')'` to `-∂² + (k-1)²/4`. On the
interval `[ε, Y]` the substitution used here is `y = ε e^t`, so that `t` runs from `0` to
`L = log (Y / ε)`. That is the substitution of the papers followed by a translation by `log ε`.
-/
import RecencyOperator.Robin
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace RecencyOperator

open Real Set MeasureTheory

/-! ### The measure and the substitution -/

/-- The Petersson measure `y^{k-2} dy` on a set of positive numbers. -/
noncomputable def muOn (k : ℝ) (S : Set ℝ) : Measure ℝ :=
  (volume.restrict S).withDensity fun y => ENNReal.ofReal (y ^ (k - 2))

/-- The substitution `t ↦ a e^t`. -/
noncomputable def dil (a t : ℝ) : ℝ := a * exp t

lemma dil_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < dil a t := by rw [dil]; positivity

lemma hasDerivAt_dil (a t : ℝ) : HasDerivAt (dil a) (dil a t) t :=
  (Real.hasDerivAt_exp t).const_mul a

@[fun_prop] lemma continuous_dil (a : ℝ) : Continuous (dil a) := by unfold dil; fun_prop

lemma strictMono_dil {a : ℝ} (ha : 0 < a) : StrictMono (dil a) :=
  fun _ _ h => mul_lt_mul_of_pos_left (exp_lt_exp.2 h) ha

lemma measurableEmbedding_dil {a : ℝ} (ha : 0 < a) : MeasurableEmbedding (dil a) :=
  (continuous_dil a).measurableEmbedding (strictMono_dil ha).injective

/-- `(U f)(t) = y^{(k-1)/2} f(y)` with `y = a e^t`. For `a = 1` this is the Liouville unitary of the
papers. -/
noncomputable def liou (k a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := dil a t ^ shift k * f (dil a t)

/-- The formula of the papers, `(U f)(t) = e^{(k-1) t / 2} f(e^t)`, translated by `log a`. -/
lemma liou_eq (k : ℝ) {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (t : ℝ) :
    liou k a f t = exp ((k - 1) * (t + log a) / 2) * f (exp (t + log a)) := by
  have h : dil a t = exp (t + log a) := by rw [dil, exp_add, exp_log ha, mul_comm]
  rw [liou, h, ← exp_mul, shift]
  congr 2; ring

lemma dil_sq {k a : ℝ} (ha : 0 < a) (t : ℝ) :
    dil a t ^ shift k * dil a t ^ shift k = dil a t ^ (k - 1) := by
  rw [← rpow_add (dil_pos ha t), shift]; congr 1; ring

/-- The change of variables `y = a e^t` for the measure `y^{k-2} dy`. -/
lemma map_dil (k : ℝ) {a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s) :
    Measure.map (dil a) ((volume.restrict s).withDensity
      fun t => ENNReal.ofReal (dil a t ^ (k - 1))) = muOn k (dil a '' s) := by
  have he := measurableEmbedding_dil ha
  ext A hA
  have hB : MeasurableSet (dil a ⁻¹' A) := he.measurable hA
  rw [muOn, Measure.map_apply he.measurable hA, withDensity_apply _ hB, withDensity_apply _ hA,
    Measure.restrict_restrict hB, Measure.restrict_restrict hA, ← image_preimage_inter,
    lintegral_image_eq_lintegral_abs_deriv_mul (hB.inter hs)
      (fun t _ => (hasDerivAt_dil a t).hasDerivWithinAt) (strictMono_dil ha).injective.injOn]
  refine lintegral_congr fun t => ?_
  have h := dil_pos ha t
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos h]
  congr 1
  rw [show k - 1 = 1 + (k - 2) by ring, rpow_add h, rpow_one]

section

variable {k a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s)
include ha hs

lemma ae_muOn {p : ℝ → Prop} :
    (∀ᵐ y ∂muOn k (dil a '' s), p y) ↔ ∀ᵐ t ∂volume.restrict s, p (dil a t) := by
  rw [← map_dil k ha hs, (measurableEmbedding_dil ha).ae_map_iff, ae_withDensity_iff' (by fun_prop)]
  refine Filter.eventually_congr (.of_forall fun t => ?_)
  have := rpow_pos_of_pos (dil_pos ha t) (k - 1)
  simp [this]

lemma integral_muOn (f : ℝ → ℝ) : ∫ y, f y ∂muOn k (dil a '' s) =
    ∫ t in s, dil a t ^ (k - 1) * f (dil a t) := by
  rw [← map_dil k ha hs, (measurableEmbedding_dil ha).integral_map,
    integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (.of_forall fun t => by simp)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [ENNReal.toReal_ofReal (rpow_pos_of_pos (dil_pos ha t) _).le, smul_eq_mul]

lemma integrable_muOn {f : ℝ → ℝ} : Integrable f (muOn k (dil a '' s)) ↔
    IntegrableOn (fun t => dil a t ^ (k - 1) * f (dil a t)) s := by
  rw [← map_dil k ha hs, (measurableEmbedding_dil ha).integrable_map_iff,
    integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (.of_forall fun t => by simp)]
  refine integrable_congr (.of_forall fun t => ?_)
  simp only [ENNReal.toReal_ofReal (rpow_pos_of_pos (dil_pos ha t) _).le, smul_eq_mul,
    Function.comp]

lemma aestronglyMeasurable_muOn {f : ℝ → ℝ} : AEStronglyMeasurable f (muOn k (dil a '' s)) ↔
    AEStronglyMeasurable (liou k a f) (volume.restrict s) := by
  have hc : ∀ r : ℝ, Continuous fun t => dil a t ^ r := fun r =>
    (continuous_dil a).rpow_const fun t => .inl (dil_pos ha t).ne'
  have hac : (volume.restrict s).withDensity (fun t => ENNReal.ofReal (dil a t ^ (k - 1))) ≪
      volume.restrict s := withDensity_absolutelyContinuous _ _
  have hac' : volume.restrict s ≪
      (volume.restrict s).withDensity (fun t => ENNReal.ofReal (dil a t ^ (k - 1))) := by
    refine withDensity_absolutelyContinuous' (by fun_prop) (.of_forall fun t => ?_)
    have := rpow_pos_of_pos (dil_pos ha t) (k - 1)
    simp [this]
  rw [← map_dil k ha hs, (measurableEmbedding_dil ha).aestronglyMeasurable_map_iff]
  constructor
  · intro h
    exact (hc _).aestronglyMeasurable.mul (h.mono_ac hac')
  · intro h
    refine (((hc (-shift k)).aestronglyMeasurable.mul h).congr (.of_forall fun t => ?_)).mono_ac hac
    have := dil_pos ha t
    simp only [liou, Pi.mul_apply, Function.comp]
    rw [← mul_assoc, ← rpow_add this]; simp

end

/-- `U` maps `L²(y^{k-2} dy)` to `L²(dt)`, and only functions in `L²(y^{k-2} dy)`. -/
theorem memLp_liou {k a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℝ} :
    MemLp f 2 (muOn k (dil a '' s)) ↔ MemLp (liou k a f) 2 (volume.restrict s) := by
  have h : ∀ {f : ℝ → ℝ}, AEStronglyMeasurable f (muOn k (dil a '' s)) →
      (MemLp f 2 (muOn k (dil a '' s)) ↔ MemLp (liou k a f) 2 (volume.restrict s)) := by
    intro f hf
    rw [memLp_two_iff_integrable_sq hf,
      memLp_two_iff_integrable_sq ((aestronglyMeasurable_muOn ha hs).1 hf), integrable_muOn ha hs]
    refine integrable_congr (.of_forall fun t => ?_)
    simp only [liou]
    rw [mul_pow, ← dil_sq ha, sq (dil a t ^ shift k)]
  exact ⟨fun hf => (h hf.aestronglyMeasurable).1 hf, fun hf =>
    (h ((aestronglyMeasurable_muOn ha hs).2 hf.aestronglyMeasurable)).2 hf⟩

/-- `U` preserves the inner product. -/
theorem integral_liou_mul_liou {k a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s)
    (f g : ℝ → ℝ) :
    ∫ t in s, liou k a f t * liou k a g t = ∫ y, f y * g y ∂muOn k (dil a '' s) := by
  rw [integral_muOn ha hs]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [liou]
  rw [← dil_sq ha]; ring

/-- The inverse of `U`: `(U⁻¹ g)(y) = y^{-(k-1)/2} g(log (y / a))`. -/
noncomputable def linv (k a : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ := y ^ (-shift k) * g (log (y / a))

lemma log_dil {a : ℝ} (ha : 0 < a) (t : ℝ) : log (dil a t / a) = t := by
  rw [dil, mul_div_cancel_left₀ _ ha.ne', log_exp]

lemma dil_log {a y : ℝ} (ha : 0 < a) (hy : 0 < y) : dil a (log (y / a)) = y := by
  rw [dil, exp_log (by positivity), mul_div_cancel₀ _ ha.ne']

lemma liou_linv {k a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) : liou k a (linv k a g) = g := by
  funext t
  rw [liou, linv, log_dil ha, ← mul_assoc, ← rpow_add (dil_pos ha t)]; simp

lemma linv_liou {k a y : ℝ} (ha : 0 < a) (hy : 0 < y) (f : ℝ → ℝ) :
    linv k a (liou k a f) y = f y := by
  rw [linv, liou, dil_log ha hy, ← mul_assoc, ← rpow_add hy]; simp

/-- The map `f ↦ U f` as a linear isometry. -/
noncomputable def liouIsometry (k : ℝ) {a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s) :
    Lp ℝ 2 (muOn k (dil a '' s)) →ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict s) where
  toFun f := ((memLp_liou ha hs).1 (Lp.memLp f)).toLp (liou k a f)
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(ae_muOn ha hs).1 (Lp.coeFn_add f g)] with t ht
    simp only [liou, Pi.add_apply, ht, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(ae_muOn ha hs).1 (Lp.coeFn_smul c f)] with t ht
    simp only [liou, Pi.smul_apply, ht, smul_eq_mul, mul_left_comm]
  norm_map' f := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change inner ℝ (((memLp_liou ha hs).1 (Lp.memLp f)).toLp (liou k a f))
      (((memLp_liou ha hs).1 (Lp.memLp f)).toLp (liou k a f)) = _
    rw [inner_toLp, integral_liou_mul_liou ha hs, L2.inner_def]
    exact integral_congr_ae (.of_forall fun y => by simp [sq])

lemma liouIsometry_surjective (k : ℝ) {a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s) :
    Function.Surjective (liouIsometry k ha hs) := fun g => by
  have hg : MemLp (linv k a g) 2 (muOn k (dil a '' s)) := by
    rw [memLp_liou ha hs, liou_linv ha]; exact Lp.memLp g
  refine ⟨hg.toLp _, Lp.ext ?_⟩
  refine (((memLp_liou ha hs).1 (Lp.memLp (hg.toLp _))).coeFn_toLp).trans ?_
  filter_upwards [(ae_muOn ha hs).1 hg.coeFn_toLp] with t ht
  rw [liou, ht]
  exact congrFun (liou_linv ha g) t

/-- **The Liouville unitary.** `(U f)(t) = y^{(k-1)/2} f(y)`, `y = a e^t`, is a linear isometry of
`L²(y^{k-2} dy)` on the set `{a e^t : t ∈ s}` onto `L²(dt)` on `s`. For `a = 1` and `s = ℝ` it is
the unitary map of `L²((0, ∞), y^{k-2} dy)` onto `L²(ℝ)`. -/
noncomputable def liouEquiv (k : ℝ) {a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s) :
    Lp ℝ 2 (muOn k (dil a '' s)) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict s) :=
  LinearIsometryEquiv.ofSurjective (liouIsometry k ha hs) (liouIsometry_surjective k ha hs)

/-- The values of `liouEquiv`. -/
lemma liouEquiv_apply (k : ℝ) {a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s)
    (f : Lp ℝ 2 (muOn k (dil a '' s))) :
    liouEquiv k ha hs f =ᵐ[volume.restrict s] liou k a f :=
  ((memLp_liou ha hs).1 (Lp.memLp f)).coeFn_toLp

lemma image_dil_univ : dil 1 '' univ = Ioi 0 := by
  rw [image_univ]
  ext y
  simp only [mem_range, mem_Ioi]
  exact ⟨by rintro ⟨t, rfl⟩; exact dil_pos one_pos t,
    fun hy => ⟨log (y / 1), dil_log one_pos hy⟩⟩

lemma image_dil_Ioc {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    dil ε '' Ioc 0 (log (Y / ε)) = Ioc ε Y := by
  ext y
  simp only [mem_image, mem_Ioc]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 := strictMono_dil hε ht.1
    have h2 := (strictMono_dil hε).monotone ht.2
    rw [dil_log hε (hε.trans hY)] at h2
    rw [dil, exp_zero, mul_one] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hy : 0 < y := hε.trans h1
    exact ⟨log (y / ε), ⟨log_pos ((one_lt_div hε).2 h1),
      log_le_log (by positivity) (by gcongr)⟩, dil_log hε hy⟩

/-! ### The operator -/

/-- The recency operator `L_k u = -y^{2-k} (y^k u')'`, as a function of `y`. The argument is the
derivative `u'`. -/
noncomputable def recencyOp (k : ℝ) (u' : ℝ → ℝ) (y : ℝ) : ℝ :=
  -y ^ (2 - k) * deriv (fun z => z ^ k * u' z) y

lemma hasDerivAt_dil_rpow {a : ℝ} (ha : 0 < a) (r t : ℝ) :
    HasDerivAt (fun t => dil a t ^ r) (r * dil a t ^ r) t := by
  have h := dil_pos ha t
  convert! (hasDerivAt_dil a t).rpow_const (p := r) (.inl h.ne') using 1
  rw [rpow_sub_one h.ne']; field_simp

/-- **Liouville normal form.** If `f` is twice differentiable at `y = a e^t` and `g = U f`, then
`y^{(k-1)/2} (L_k f)(y) = -g''(t) + ((k-1)²/4) g(t)`, that is `U (L_k f) = -(U f)'' + V₀ U f`. -/
theorem liouville_normal_form {k a : ℝ} (ha : 0 < a) {f f' : ℝ → ℝ} {t : ℝ}
    (hf : ∀ᶠ y in nhds (dil a t), HasDerivAt f (f' y) y)
    (hf' : DifferentiableAt ℝ f' (dil a t)) :
    liou k a (recencyOp k f') t =
      -deriv (deriv (liou k a f)) t + (k - 1) ^ 2 / 4 * liou k a f t := by
  set c := shift k with hc
  have hp := dil_pos ha t
  -- the first derivative of `U f`
  have h1 : ∀ᶠ s in nhds t, HasDerivAt (liou k a f)
      (dil a s ^ c * (c * f (dil a s) + dil a s * f' (dil a s))) s := by
    filter_upwards [(hasDerivAt_dil a t).continuousAt.eventually hf] with s hs
    convert! (hasDerivAt_dil_rpow ha c s).mul (hs.scomp s (hasDerivAt_dil a s)) using 1
    simp only [Function.comp, smul_eq_mul]; ring
  have h2 : deriv (liou k a f) =ᶠ[nhds t]
      fun s => dil a s ^ c * (c * f (dil a s) + dil a s * f' (dil a s)) :=
    h1.mono fun s hs => hs.deriv
  have hd := hf'.hasDerivAt
  have h3 := (hasDerivAt_dil_rpow ha c t).mul (((hf.self_of_nhds.scomp t (hasDerivAt_dil a t)
    ).const_mul c).add ((hasDerivAt_dil a t).mul (hd.scomp t (hasDerivAt_dil a t))))
  have h4 : deriv (deriv (liou k a f)) t = _ := h2.deriv_eq.trans h3.deriv
  have h5 : deriv (fun z => z ^ k * f' z) (dil a t) =
      k * dil a t ^ (k - 1) * f' (dil a t) + dil a t ^ k * deriv f' (dil a t) :=
    ((hasDerivAt_rpow_const (.inl hp.ne')).mul hd).deriv
  rw [h4, liou, recencyOp, h5, liou]
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp, smul_eq_mul]
  rw [show (k - 1) ^ 2 / 4 = c ^ 2 by rw [hc, shift]; ring]
  have e1 : dil a t ^ (2 - k) * dil a t ^ (k - 1) = dil a t := by
    rw [← rpow_add hp]; norm_num
  have e2 : dil a t ^ (2 - k) * dil a t ^ k = dil a t ^ 2 := by
    rw [← rpow_add hp, ← rpow_natCast]; norm_num
  have hk : k = 2 * c + 1 := by rw [hc, shift]; ring
  linear_combination (-(dil a t ^ c * k * f' (dil a t))) * e1 -
    dil a t ^ c * deriv f' (dil a t) * e2 - dil a t ^ c * dil a t * f' (dil a t) * hk

/-- The same statement for a function `g` of `t` that is twice continuously differentiable:
`U L_k U⁻¹ g = -g'' + ((k-1)²/4) g` on `ℝ`. -/
theorem liouville_conjugation (k : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ) :
    liou k 1 (recencyOp k (deriv (linv k 1 g))) t =
      -deriv (deriv g) t + (k - 1) ^ 2 / 4 * g t := by
  have h1 : ∀ y ∈ Ioi (0 : ℝ), ContDiffAt ℝ 2 (linv k 1 g) y := fun y hy => by
    have hy' : y ≠ 0 := (mem_Ioi.1 hy).ne'
    refine (contDiffAt_id.rpow_const_of_ne hy').mul (hg.contDiffAt.comp y ?_)
    exact (contDiffAt_id.div_const 1).log (by simpa using hy')
  have hp := dil_pos one_pos t
  have h2 : ContDiffAt ℝ 1 (deriv (linv k 1 g)) (dil 1 t) :=
    (ContDiffOn.deriv_of_isOpen (fun y hy => (h1 y hy).contDiffWithinAt) isOpen_Ioi
      (by norm_num)).contDiffAt (Ioi_mem_nhds hp)
  have h3 := liouville_normal_form (k := k) one_pos (f := linv k 1 g) (f' := deriv (linv k 1 g))
    (t := t) (by
      filter_upwards [Ioi_mem_nhds hp] with y hy
      exact ((h1 y hy).differentiableAt (by norm_num)).hasDerivAt)
    (h2.differentiableAt (by norm_num))
  rwa [liou_linv one_pos] at h3

/-- `(U f)' - ((k-1)/2) U f = y^{(k-1)/2} · y f'(y)`: the Neumann condition for `f` is the Robin
condition `v' = ((k-1)/2) v` for `v = U f`. -/
theorem deriv_liou_sub {k a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' (dil a t)) :
    deriv (liou k a f) t - shift k * liou k a f t = dil a t ^ shift k * (dil a t * f') := by
  have h : HasDerivAt (liou k a f) _ t :=
    (hasDerivAt_dil_rpow ha (shift k) t).mul (hf.scomp t (hasDerivAt_dil a t))
  rw [h.deriv, liou, smul_eq_mul]; ring

end RecencyOperator
