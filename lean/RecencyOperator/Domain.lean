/-
The recency operator `L_k u = -y^{2-k} (y^k u')'` on a bounded interval `[ε, Y]`, `0 < ε`, with
the Neumann conditions `u'(ε) = u'(Y) = 0`, in `L²(y^{k-2} dy)`.

The file defines the inner product, the mean and the domain, and shows that the Liouville map `U`
carries the domain to that of `-∂² + (k-1)²/4` on `[0, L]`, `L = log (Y / ε)`, with the Robin
condition `v' = ((k-1)/2) v`. The files after this one use it to carry the results on that operator
back to `L_k`.
-/
import RecencyOperator.Spectrum
import RecencyOperator.Liouville

namespace RecencyOperator

open Real Set MeasureTheory

/-! ### Composition of an absolutely continuous function with a monotone Lipschitz function -/

lemma disjoint_Ioc_image {φ : ℝ → ℝ} {a b p q r s : ℝ} (hφ : MonotoneOn φ (Icc a b))
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b)
    (h : Disjoint (Ioc p q) (Ioc r s)) :
    Disjoint (Ioc (φ p) (φ q)) (Ioc (φ r) (φ s)) := by
  rw [Set.disjoint_left]
  rintro z ⟨h1, h2⟩ ⟨h3, h4⟩
  have h5 : min q s ≤ max p r := by
    rw [← Set.Ioc_eq_empty_iff.trans not_lt, ← Ioc_inter_Ioc]
    exact disjoint_iff_inter_eq_empty.1 h
  rcases le_total p r with hpr | hpr <;> rcases le_total q s with hqs | hqs
  · rw [max_eq_right hpr, min_eq_left hqs] at h5
    exact absurd (hφ hq hr h5) (by linarith)
  · rw [max_eq_right hpr, min_eq_right hqs] at h5
    exact absurd (hφ hs hr h5) (by linarith)
  · rw [max_eq_left hpr, min_eq_left hqs] at h5
    exact absurd (hφ hq hp h5) (by linarith)
  · rw [max_eq_left hpr, min_eq_right hqs] at h5
    exact absurd (hφ hs hp h5) (by linarith)

open AbsolutelyContinuousOnInterval in
/-- `f ∘ φ` is absolutely continuous if `f` is and `φ` is monotone and Lipschitz. -/
lemma ac_comp_monotone {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {φ : ℝ → ℝ} {a b : ℝ}
    {K : NNReal} (hab : a ≤ b) (hφ : MonotoneOn φ (Icc a b)) (hK : LipschitzOnWith K φ (Icc a b))
    (hf : AbsolutelyContinuousOnInterval f (φ a) (φ b)) :
    AbsolutelyContinuousOnInterval (fun t => f (φ t)) a b := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hφab := hφ ha hb hab
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro e he
  obtain ⟨δ, hδ, h⟩ := hf e he
  refine ⟨δ / (K + 1), by positivity, fun E hE hlen => ?_⟩
  simp only [disjWithin, mem_ofPred_eq, uIcc_of_le hab] at hE
  refine h (E.1, fun i => (φ (E.2 i).1, φ (E.2 i).2)) ?_ ?_
  · simp only [disjWithin, mem_ofPred_eq, uIcc_of_le hφab]
    refine ⟨fun i hi => ⟨?_, ?_⟩, fun i hi j hj hij => ?_⟩
    · have := (hE.1 i hi).1
      exact ⟨hφ ha this this.1, hφ this hb this.2⟩
    · have := (hE.1 i hi).2
      exact ⟨hφ ha this this.1, hφ this hb this.2⟩
    · have h1 := hE.2 hi hj hij
      have key : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b →
          uIoc (φ x) (φ y) = Ioc (φ (min x y)) (φ (max x y)) := fun {x y} hx hy => by
        rcases le_total x y with hxy | hxy
        · rw [uIoc_of_le (hφ hx hy hxy), min_eq_left hxy, max_eq_right hxy]
        · rw [uIoc_of_ge (hφ hy hx hxy), min_eq_right hxy, max_eq_left hxy]
      have hi' := hE.1 i hi
      have hj' := hE.1 j hj
      simp only [Function.onFun] at h1 ⊢
      rw [key hi'.1 hi'.2, key hj'.1 hj'.2]
      have mm : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → min x y ∈ Icc a b ∧ max x y ∈ Icc a b :=
        fun {x y} hx hy => ⟨⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩,
          ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩⟩
      exact disjoint_Ioc_image hφ (mm hi'.1 hi'.2).1 (mm hi'.1 hi'.2).2 (mm hj'.1 hj'.2).1
        (mm hj'.1 hj'.2).2 h1
  · refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun i => K * dist (E.2 i).1 (E.2 i).2)
      fun i hi => hK.dist_le_mul _ (hE.1 i hi).1 _ (hE.1 i hi).2) ?_
    rw [← Finset.mul_sum]
    have h0 : 0 ≤ ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 :=
      Finset.sum_nonneg fun _ _ => dist_nonneg
    rw [lt_div_iff₀ (by positivity)] at hlen
    nlinarith

/-! ### The measure on the interval -/

/-- The Petersson measure `dμ_k = y^{k-2} dy` on `[ε, Y]`. -/
noncomputable abbrev muP (k ε Y : ℝ) : Measure ℝ := muOn k (Ioc ε Y)

section

variable {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y)

include hε hY in
lemma muP_eq : muP k ε Y = muOn k (dil ε '' Ioc 0 (log (Y / ε))) := by
  rw [muP, image_dil_Ioc hε hY]

include hε hY in
lemma span_pos : 0 < log (Y / ε) := log_pos ((one_lt_div hε).2 hY)

lemma dil_zero (ε : ℝ) : dil ε 0 = ε := by simp [dil]

include hε hY in
lemma dil_span : dil ε (log (Y / ε)) = Y := dil_log hε (hε.trans hY)

include hε hY in
lemma dil_mem {t : ℝ} (ht : t ∈ Icc 0 (log (Y / ε))) : dil ε t ∈ Icc ε Y := by
  have h1 := (strictMono_dil hε).monotone ht.1
  have h2 := (strictMono_dil hε).monotone ht.2
  rw [dil_zero] at h1; rw [dil_span hε hY] at h2
  exact ⟨h1, h2⟩

include hε in
lemma log_mem {y : ℝ} (hy : y ∈ Icc ε Y) : log (y / ε) ∈ Icc 0 (log (Y / ε)) := by
  have h0 : 0 < y := hε.trans_le hy.1
  exact ⟨log_nonneg ((one_le_div hε).2 hy.1),
    log_le_log (by positivity) (by have := hy.2; gcongr)⟩

include hε in
lemma ae_muP_iff {p : ℝ → Prop} :
    (∀ᵐ y ∂muP k ε Y, p y) ↔ ∀ᵐ y ∂volume.restrict (Ioc ε Y), p y := by
  rw [muP, muOn, ae_withDensity_iff' (by fun_prop)]
  refine ⟨fun h => ?_, fun h => h.mono fun y hy _ => hy⟩
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with y h1 h2
  exact h1 (by simpa using rpow_pos_of_pos (hε.trans h2.1) (k - 2))

include hε hY in
lemma integral_muP (f : ℝ → ℝ) :
    ∫ y, f y ∂muP k ε Y = ∫ y in ε..Y, f y * y ^ (k - 2) := by
  rw [muP, muOn, integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
    (.of_forall fun t => by simp), intervalIntegral.integral_of_le hY.le]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [ENNReal.toReal_ofReal (rpow_pos_of_pos (hε.trans hy.1) _).le, smul_eq_mul, mul_comm]

include hε in
lemma integrable_muP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} :
    Integrable f (muP k ε Y) ↔ IntegrableOn (fun y => y ^ (k - 2) • f y) (Ioc ε Y) := by
  rw [muP, muOn, integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (.of_forall fun t => by simp)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [ENNReal.toReal_ofReal (rpow_pos_of_pos (hε.trans hy.1) _).le]

/-- The inner product of `L²(y^{k-2} dy)` on `[ε, Y]`. -/
noncomputable def pip (k ε Y : ℝ) (f g : ℝ → ℝ) : ℝ := ∫ y in ε..Y, f y * g y * y ^ (k - 2)

/-- The mean of `f` over `[ε, Y]` with respect to `y^{k-2} dy`. -/
noncomputable def mean (k ε Y : ℝ) (f : ℝ → ℝ) : ℝ :=
  pip k ε Y f (fun _ => 1) / pip k ε Y (fun _ => 1) (fun _ => 1)

include hε hY in
lemma pip_eq (f g : ℝ → ℝ) : pip k ε Y f g = ∫ y, f y * g y ∂muP k ε Y :=
  (integral_muP hε hY _).symm

include hε hY in
lemma pip_one_pos : 0 < pip k ε Y (fun _ => 1) (fun _ => 1) := by
  simp only [pip, one_mul]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuousOn_id.rpow_const fun y hy => .inl (by
      rw [uIcc_of_le hY.le] at hy; exact (hε.trans_le hy.1).ne')).intervalIntegrable)
    (fun y hy => rpow_pos_of_pos (hε.trans hy.1) _) hY

end

/-! ### The domain -/

/-- The domain of `L_k` on `[ε, Y]` with Neumann conditions: `u` is differentiable on `[ε, Y]` with
derivative `u'` (one-sided at the ends), `y^k u'` is absolutely continuous, `L_k u` lies in
`L²(y^{k-2} dy)`, and `u'(ε) = u'(Y) = 0`. This is the maximal domain of the differential
expression with the two boundary conditions. -/
structure RecencyDom (k ε Y : ℝ) (u u' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ y ∈ Icc ε Y, HasDerivWithinAt u (u' y) (Icc ε Y) y
  ac : AbsolutelyContinuousOnInterval (fun y => y ^ k * u' y) ε Y
  sq : MemLp (recencyOp k u') 2 (muP k ε Y)
  left : u' ε = 0
  right : u' Y = 0

/-- The derivative of `U u` in terms of `u` and `u'`. -/
noncomputable def dliou (k a : ℝ) (u u' : ℝ → ℝ) (t : ℝ) : ℝ :=
  dil a t ^ shift k * (shift k * u (dil a t) + dil a t * u' (dil a t))

section

variable {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y)

include hε in
lemma dliou_eq (u u' : ℝ → ℝ) (t : ℝ) : dliou k ε u u' t =
    shift k * liou k ε u t + dil ε t ^ (-shift k) * (dil ε t ^ k * u' (dil ε t)) := by
  have h := dil_pos hε t
  rw [dliou, liou, ← mul_assoc (dil ε t ^ (-shift k)), ← rpow_add h,
    show -shift k + k = shift k + 1 by rw [shift]; ring, rpow_add h, rpow_one]
  ring

lemma lipschitz_dil (ε L : ℝ) : ∃ K, LipschitzOnWith K (dil ε) (Icc 0 L) :=
  (ContDiff.contDiffOn (n := 1) (by unfold dil; fun_prop)).exists_lipschitzOnWith (by norm_num)
    (convex_Icc _ _) isCompact_Icc

include hε hY in
/-- Composition with `t ↦ ε e^t` preserves absolute continuity. -/
lemma ac_comp_dil {X : Type*} [PseudoMetricSpace X] {f : ℝ → X}
    (hf : AbsolutelyContinuousOnInterval f ε Y) :
    AbsolutelyContinuousOnInterval (fun t => f (dil ε t)) 0 (log (Y / ε)) := by
  obtain ⟨K, hK⟩ := lipschitz_dil ε (log (Y / ε))
  refine ac_comp_monotone (span_pos hε hY).le ((strictMono_dil hε).monotone.monotoneOn _) hK ?_
  rwa [dil_zero, dil_span hε hY]

include hε hY in
/-- Composition with `y ↦ log (y / ε)` preserves absolute continuity. -/
lemma ac_comp_log {X : Type*} [PseudoMetricSpace X] {f : ℝ → X}
    (hf : AbsolutelyContinuousOnInterval f 0 (log (Y / ε))) :
    AbsolutelyContinuousOnInterval (fun y => f (log (y / ε))) ε Y := by
  have hpos : ∀ y ∈ Icc ε Y, 0 < y := fun y hy => hε.trans_le hy.1
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith (n := 1) (f := fun y => log (y / ε))
    (s := Icc ε Y) (fun y hy => ((contDiffAt_id.div_const ε).log (by
      have := hpos y hy; simp only [id]; positivity)).contDiffWithinAt) (by norm_num)
    (convex_Icc _ _) isCompact_Icc
  refine ac_comp_monotone hY.le (fun x hx y hy hxy => ?_) hK ?_
  · have := hpos x hx
    exact log_le_log (by positivity) (by gcongr)
  · rwa [div_self hε.ne', log_one]

include hε hY in
lemma ac_rpow (r : ℝ) : AbsolutelyContinuousOnInterval (fun y : ℝ => y ^ r) ε Y := by
  refine ContDiffOn.absolutelyContinuousOnInterval fun y hy => ?_
  rw [uIcc_of_le hY.le] at hy
  exact (contDiffAt_id.rpow_const_of_ne (hε.trans_le hy.1).ne').contDiffWithinAt

include hε hY in
lemma hasDeriv_liou {u u' : ℝ → ℝ}
    (h : ∀ y ∈ Icc ε Y, HasDerivWithinAt u (u' y) (Icc ε Y) y) :
    ∀ t ∈ Icc 0 (log (Y / ε)),
      HasDerivWithinAt (liou k ε u) (dliou k ε u u' t) (Icc 0 (log (Y / ε))) t := fun t ht => by
  have h1 := (h _ (dil_mem hε hY ht)).scomp t (hasDerivAt_dil ε t).hasDerivWithinAt
    fun s hs => dil_mem hε hY hs
  convert! (hasDerivAt_dil_rpow hε (shift k) t).hasDerivWithinAt.mul h1 using 1
  simp only [dliou, Function.comp, smul_eq_mul]; ring

include hε hY in
/-- The operator in the variable `t`: `U (L_k u) = -(U u)'' + ((k-1)²/4) U u` almost everywhere. -/
lemma liou_recencyOp {u u' : ℝ → ℝ}
    (h : ∀ y ∈ Icc ε Y, HasDerivWithinAt u (u' y) (Icc ε Y) y)
    (hac : AbsolutelyContinuousOnInterval (fun y => y ^ k * u' y) ε Y) :
    liou k ε (recencyOp k u') =ᵐ[lebI (log (Y / ε))]
      schrod (shift k) (liou k ε u) (dliou k ε u u') := by
  have hae : ∀ᵐ y ∂muP k ε Y, HasDerivAt (fun y => y ^ k * u' y)
      (deriv (fun y => y ^ k * u' y) y) y := (ae_muP_iff hε).2 (ae_hasDerivAt hY.le hac)
  rw [muP_eq hε hY, ae_muOn hε measurableSet_Ioc] at hae
  filter_upwards [hae, ae_mem_Ioo 0 (log (Y / ε))] with t h1 h2
  have h3 := hasDerivAt_of_mem_Ioo (hasDeriv_liou (k := k) hε hY h) h2
  have h4 := (h3.const_mul (shift k)).add ((hasDerivAt_dil_rpow hε (-shift k) t).mul
    (h1.scomp t (hasDerivAt_dil ε t)))
  have h5 : HasDerivAt (dliou k ε u u') _ t :=
    h4.congr_of_eventuallyEq (.of_forall fun s => dliou_eq hε u u' s)
  have hp := dil_pos hε t
  rw [liou, recencyOp, schrod, h5.deriv, dliou_eq hε]
  simp only [Function.comp, smul_eq_mul]
  have e : dil ε t ^ shift k * dil ε t ^ (2 - k) = dil ε t ^ (-shift k) * dil ε t := by
    rw [← rpow_add hp, ← rpow_add_one hp.ne']; congr 1; rw [shift]; ring
  linear_combination (-deriv (fun y => y ^ k * u' y) (dil ε t)) * e

/-- `U` maps the domain of `L_k` with Neumann conditions onto the domain of `-∂² + (k-1)²/4` with
the Robin condition `v' = ((k-1)/2) v`. -/
theorem recencyDom_iff (hε : 0 < ε) (hY : ε < Y) {u u' : ℝ → ℝ} : RecencyDom k ε Y u u' ↔
    RobinDom (shift k) (log (Y / ε)) (liou k ε u) (dliou k ε u u') := by
  have hL := span_pos hε hY
  constructor
  · intro h
    have hd := hasDeriv_liou (k := k) hε hY h.hasDeriv
    have hac : AbsolutelyContinuousOnInterval (dliou k ε u u') 0 (log (Y / ε)) := by
      have hu : AbsolutelyContinuousOnInterval u ε Y :=
        ac_of_hasDerivWithinAt hY.le h.hasDeriv (by
          have h1 : ContinuousOn (fun y => y ^ (-k) * (y ^ k * u' y)) (Icc ε Y) := by
            have := (ac_rpow hε hY (-k)).continuousOn.mul h.ac.continuousOn
            rwa [uIcc_of_le hY.le] at this
          refine h1.congr fun y hy => ?_
          have := hε.trans_le hy.1
          simp only
          rw [← mul_assoc, ← rpow_add this]; simp)
      have h1 := ((ac_comp_dil hε hY ((ac_rpow hε hY (shift k)).mul hu)).const_mul (shift k)).add
        (ac_comp_dil hε hY ((ac_rpow hε hY (-shift k)).mul h.ac))
      exact h1.congr fun t _ => (dliou_eq hε u u' t).symm
    refine ⟨hd, hac, ?_, ?_, ?_⟩
    · have h1 := (muP_eq (k := k) hε hY) ▸ h.sq
      have h2 := ((memLp_liou hε measurableSet_Ioc).1 h1).ae_eq
        (liou_recencyOp hε hY h.hasDeriv h.ac)
      have h3 := (ac_memLp hL.le (ac_of_hasDerivWithinAt hL.le hd (by
        simpa [uIcc_of_le hL.le] using hac.continuousOn))).const_mul (shift k ^ 2)
      refine (h3.sub h2).ae_eq (.of_forall fun t => ?_)
      simp only [Pi.sub_apply, schrod]; ring
    · rw [dliou, liou, dil_zero, h.left]; ring
    · rw [dliou, liou, dil_span hε hY, h.right]; ring
  · intro h
    have hpos : ∀ y ∈ Icc ε Y, 0 < y := fun y hy => hε.trans_le hy.1
    have hu : ∀ y ∈ Icc ε Y, HasDerivWithinAt u (u' y) (Icc ε Y) y := fun y hy => by
      have hy0 := hpos y hy
      have h1 := h.hasDeriv _ (log_mem hε hy)
      have h2 : HasDerivWithinAt (fun y => log (y / ε)) y⁻¹ (Icc ε Y) y := by
        have := ((hasDerivAt_id y).div_const ε).log (by simp only [id]; positivity)
        convert! this.hasDerivWithinAt using 1
        simp only [id]; field_simp
      have h3 := ((hasDerivAt_rpow_const (p := -shift k) (.inl hy0.ne')).hasDerivWithinAt
        (s := Icc ε Y)).mul (h1.scomp y h2 fun z hz => log_mem hε hz)
      have h4 : ∀ z ∈ Icc ε Y, u z = (fun y => y ^ (-shift k)) z *
          (liou k ε u ∘ fun y => log (y / ε)) z := fun z hz => (linv_liou hε (hpos z hz) u).symm
      refine (h3.congr h4 (h4 y hy)).congr_deriv ?_
      simp only [Function.comp, dliou, liou, dil_log hε hy0, smul_eq_mul]
      have e : y ^ (-shift k) * y ^ shift k = 1 := by rw [← rpow_add hy0]; simp
      rw [rpow_sub_one hy0.ne']
      field_simp
      linear_combination (y * u' y) * e
    have hac : AbsolutelyContinuousOnInterval (fun y => y ^ k * u' y) ε Y := by
      have h1 := (ac_rpow hε hY (shift k)).mul
        ((ac_comp_log hε hY h.ac).sub ((ac_comp_log hε hY (h.ac_fun hL.le)).const_mul (shift k)))
      refine h1.congr fun y hy => ?_
      rw [uIcc_of_le hY.le] at hy
      have hy0 := hpos y hy
      simp only [Pi.mul_apply, Pi.sub_apply, dliou, liou, dil_log hε hy0]
      rw [show k = shift k + shift k + 1 by rw [shift]; ring, rpow_add hy0, rpow_add hy0, rpow_one,
        ← show k = shift k + shift k + 1 by rw [shift]; ring]
      ring
    refine ⟨hu, hac, ?_, ?_, ?_⟩
    · rw [muP_eq hε hY, memLp_liou hε measurableSet_Ioc]
      exact (h.memLp_schrod hL.le (shift k)).ae_eq (liou_recencyOp hε hY hu hac).symm
    · have h1 := h.left
      rw [dliou, liou, dil_zero] at h1
      have h2 : ε ^ shift k * ε ≠ 0 := by positivity
      exact (mul_eq_zero.1 (by linear_combination h1 : (ε ^ shift k * ε) * u' ε = 0)).resolve_left
        h2
    · have h1 := h.right
      have hY0 := hε.trans hY
      rw [dliou, liou, dil_span hε hY] at h1
      have h2 : Y ^ shift k * Y ≠ 0 := by positivity
      exact (mul_eq_zero.1 (by linear_combination h1 : (Y ^ shift k * Y) * u' Y = 0)).resolve_left
        h2

end

end RecencyOperator
