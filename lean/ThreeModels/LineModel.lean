/-
"Three Models, One Forcing", Section 2, equation (1): the principal series `π_{s,k}`, `k = m/2`, on
functions on the line,
`(π(g)f)(x) = j̃(g,x)^{-2k} |j(g,x)|^{-2s+k} f(g·x)`.

`j(g,x) = cx+d`, and `j̃(g,x)` is the boundary value at the real point `x` of the holomorphic square
root of `cτ+d` that belongs to `g`. The file proves that the boundary value exists for `cx+d ≠ 0`,
that (1) is a right action, that the multiplier has modulus `|cx+d|^{-2 Re s}`, and that (1) is
unitary on `L²(ℝ)` for `Re s = 1/2`. It also proves that (1) is the induced representation: for `v`
in the space `InPS` of functions on the group, the function `f(x) = v(w̃ñ(x))` on the line
transforms by (1) when `v` is translated from the right.
-/
import ThreeModels.LowestWeight
import ThreeModels.UnitaryL2
import Mathlib.Topology.ExtendFrom
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology ComplexConjugate Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I I_re I_im re im re_add_im
open scoped MatrixGroups ENNReal

/-- The point `i` of the upper half-plane. -/
local notation "𝐢" => UpperHalfPlane.I

/-! ### The action on the line and the boundary value of the square root -/

/-- `j(g,x) = cx+d` at a real point. -/
def Mp.lj (g : Mp) (x : ℝ) : ℝ := g.mat 1 0 * x + g.mat 1 1

/-- `g·x = (ax+b)/(cx+d)` at a real point. -/
noncomputable def Mp.mob (g : Mp) (x : ℝ) : ℝ := (g.mat 0 0 * x + g.mat 0 1) / g.lj x

/-- **`j̃(g,x)`** at a real point: the limit of the square root `j̃(g,τ)` for `τ → x`. -/
noncomputable def Mp.bd (g : Mp) (x : ℝ) : ℂ :=
  extendFrom {z : ℂ | 0 < z.im} (g.root ∘ ofComplex) x

lemma real_mem_closure (x : ℝ) : (x : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
  rw [Complex.closure_setOfPred_lt_im]; simp

/-- The square root has a boundary value at every real `x` with `cx+d ≠ 0`. -/
lemma Mp.exists_bd (g : Mp) {x : ℝ} (hx : g.lj x ≠ 0) : ∃ β : ℂ, β ^ 2 = g.lj x ∧
    Tendsto (g.root ∘ ofComplex) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 β) := by
  set a : ℂ := ((g.lj x : ℝ) : ℂ) with ha
  have a0 : a ≠ 0 := ofReal_ne_zero.2 hx
  set b : ℂ := a ^ (1 / 2 : ℂ) with hb
  have b2 : b ^ 2 = a := by rw [hb, ← cpow_nat_mul]; norm_num
  have b0 : b ≠ 0 := fun h => a0 (by rw [← b2, h]; ring)
  set φ : ℂ → ℂ := fun z => ((g.mat 1 0 : ℝ) * z + (g.mat 1 1 : ℝ)) / a with hφ
  have cφ : Continuous φ := by fun_prop
  have φx : φ x = 1 := by
    rw [hφ]; simp only; rw [div_eq_one_iff_eq a0, ha, Mp.lj]; push_cast; ring
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (cφ.continuousAt.preimage_mem_nhds
      (by rw [φx]; exact isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  set S := Metric.ball (x : ℂ) δ ∩ {z : ℂ | 0 < z.im} with hS
  have pre : IsPreconnected S :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have cR : ContinuousOn (g.root ∘ ofComplex) S :=
    (UpperHalfPlane.mdifferentiable_iff.1 g.holo).continuousOn.mono inter_subset_right
  have cG : ContinuousOn (fun z => b * φ z ^ (1 / 2 : ℂ)) S :=
    continuousOn_const.mul (cφ.continuousOn.cpow continuousOn_const fun z hz => hball hz.1)
  have hsq : EqOn ((g.root ∘ ofComplex) ^ 2) ((fun z => b * φ z ^ (1 / 2 : ℂ)) ^ 2) S := by
    intro z hz
    have hz' : 0 < z.im := hz.2
    simp only [Pi.pow_apply, Function.comp_apply]
    rw [g.sq, jac, ofComplex_apply_of_im_pos hz', mul_pow, b2, ← cpow_nat_mul]
    norm_num
    rw [hφ]; simp only; field_simp
  have tG : Tendsto (fun z => b * φ z ^ (1 / 2 : ℂ)) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 b) := by
    have h1 : ContinuousAt (fun z => b * φ z ^ (1 / 2 : ℂ)) (x : ℂ) :=
      continuousAt_const.mul (cφ.continuousAt.cpow continuousAt_const
        (by rw [φx]; exact one_mem_slitPlane))
    have h2 := h1.tendsto
    rw [φx, one_cpow, mul_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have memS : S ∈ 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)) self_mem_nhdsWithin
  rcases pre.eq_or_eq_neg_of_sq_eq cR cG hsq (fun {z} hz => mul_ne_zero b0 fun h =>
      slitPlane_ne_zero (hball hz.1) ((cpow_eq_zero_iff _ _).1 h).1) with h | h
  · exact ⟨b, b2, tG.congr' (eventually_of_mem memS fun z hz => (h hz).symm)⟩
  · exact ⟨-b, by rw [neg_sq, b2], tG.neg.congr' (eventually_of_mem memS fun z hz => (h hz).symm)⟩

lemma Mp.tendsto_bd (g : Mp) {x : ℝ} (hx : g.lj x ≠ 0) :
    Tendsto (g.root ∘ ofComplex) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (g.bd x)) :=
  tendsto_extendFrom (let ⟨β, _, h⟩ := g.exists_bd hx; ⟨β, h⟩)

/-- `j̃(g,x)² = cx+d`. -/
theorem Mp.bd_sq (g : Mp) {x : ℝ} (hx : g.lj x ≠ 0) : g.bd x ^ 2 = g.lj x := by
  obtain ⟨β, h1, h2⟩ := g.exists_bd hx
  rwa [Mp.bd, extendFrom_eq (real_mem_closure x) h2]

lemma Mp.bd_ne_zero (g : Mp) {x : ℝ} (hx : g.lj x ≠ 0) : g.bd x ≠ 0 := fun h => hx (by
  have := g.bd_sq hx
  rw [h, zero_pow two_ne_zero] at this
  exact ofReal_eq_zero.1 this.symm)

lemma Mp.norm_bd (g : Mp) {x : ℝ} (hx : g.lj x ≠ 0) : ‖g.bd x‖ ^ 2 = |g.lj x| := by
  rw [← norm_pow, g.bd_sq hx, norm_real, Real.norm_eq_abs]

/-- The boundary value along any path in the upper half-plane. -/
lemma Mp.tendsto_root (g : Mp) {x : ℝ} (hx : g.lj x ≠ 0) {ι : Type*} {l : Filter ι} {u : ι → ℍ}
    (hu : Tendsto (fun i => (u i : ℂ)) l (𝓝 (x : ℂ))) :
    Tendsto (fun i => g.root (u i)) l (𝓝 (g.bd x)) := by
  have h1 := (g.tendsto_bd hx).comp
    (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall fun i => (u i).im_pos⟩)
  refine h1.congr fun i => ?_
  simp only [Function.comp_apply, ofComplex_apply]

/-- The point `x + it` for `t > 0`. -/
noncomputable def vert (x t : ℝ) : ℍ := ofComplex (x + t * I)

lemma coe_vert (x : ℝ) {t : ℝ} (ht : 0 < t) : ((vert x t : ℍ) : ℂ) = x + t * I := by
  rw [vert, ofComplex_apply_of_im_pos (by simpa using ht)]

lemma tendsto_vert (x : ℝ) : Tendsto (fun t => ((vert x t : ℍ) : ℂ)) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
  have h1 : Continuous fun t : ℝ => (x + t * I : ℂ) := by fun_prop
  have h2 := h1.tendsto 0
  rw [ofReal_zero, zero_mul, add_zero] at h2
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (coe_vert x ht).symm

lemma Mp.tendsto_jac (g : Mp) (x : ℝ) :
    Tendsto (fun t => jac g.mat (vert x t)) (𝓝[>] 0) (𝓝 (g.lj x : ℂ)) := by
  have h := ((tendsto_vert x).const_mul ((g.mat 1 0 : ℝ) : ℂ)).add_const ((g.mat 1 1 : ℝ) : ℂ)
  have e : (g.lj x : ℂ) = ((g.mat 1 0 : ℝ) : ℂ) * x + ((g.mat 1 1 : ℝ) : ℂ) := by
    rw [Mp.lj]; push_cast; rfl
  rw [e]
  exact h

/-- `g·(x+it) → g·x`. -/
lemma Mp.tendsto_act (g : Mp) {x : ℝ} (hx : g.lj x ≠ 0) :
    Tendsto (fun t => ((g.mat • vert x t : ℍ) : ℂ)) (𝓝[>] 0) (𝓝 (g.mob x : ℂ)) := by
  have h1 := ((tendsto_vert x).const_mul ((g.mat 0 0 : ℝ) : ℂ)).add_const ((g.mat 0 1 : ℝ) : ℂ)
  have h2 := h1.div (g.tendsto_jac x) (ofReal_ne_zero.2 hx)
  have e : (g.mob x : ℂ) = (((g.mat 0 0 : ℝ) : ℂ) * x + ((g.mat 0 1 : ℝ) : ℂ)) / (g.lj x : ℂ) := by
    rw [Mp.mob]; push_cast; rfl
  rw [e]
  exact h2.congr fun t => (coe_act _ _).symm

/-! ### The cocycle relations -/

lemma Mp.lj_mul (g h : Mp) {x : ℝ} (hx : h.lj x ≠ 0) :
    (g * h).lj x = g.lj (h.mob x) * h.lj x := by
  rw [Mp.lj, Mp.lj, Mp.mob, mat_mul]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  rw [Mp.lj]; ring

lemma Mp.mob_mul (g h : Mp) {x : ℝ} (hx : h.lj x ≠ 0) (hx' : (g * h).lj x ≠ 0) :
    (g * h).mob x = g.mob (h.mob x) := by
  have h1 : g.lj (h.mob x) ≠ 0 := fun h0 => hx' (by rw [g.lj_mul h hx, h0, zero_mul])
  have h2 : ((g * h).mat 0 0 : ℝ) * x + (g * h).mat 0 1 =
      (g.mat 0 0 * h.mob x + g.mat 0 1) * h.lj x := by
    rw [Mp.mob, mat_mul]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    rw [Mp.lj]; ring
  change ((g * h).mat 0 0 * x + (g * h).mat 0 1) / (g * h).lj x =
    (g.mat 0 0 * h.mob x + g.mat 0 1) / g.lj (h.mob x)
  rw [h2, g.lj_mul h hx, mul_div_mul_right _ _ hx]

@[simp] lemma Mp.lj_one (x : ℝ) : (1 : Mp).lj x = 1 := by simp [Mp.lj]
@[simp] lemma Mp.mob_one (x : ℝ) : (1 : Mp).mob x = x := by simp [Mp.mob]

/-- `j̃(gh,x) = j̃(g,h·x) j̃(h,x)`. -/
theorem Mp.bd_mul (g h : Mp) {x : ℝ} (hx : h.lj x ≠ 0) (hx' : (g * h).lj x ≠ 0) :
    (g * h).bd x = g.bd (h.mob x) * h.bd x := by
  have h1 : g.lj (h.mob x) ≠ 0 := fun h0 => hx' (by rw [g.lj_mul h hx, h0, zero_mul])
  exact tendsto_nhds_unique ((g * h).tendsto_root hx' (tendsto_vert x))
    ((g.tendsto_root h1 (h.tendsto_act hx)).mul (h.tendsto_root hx (tendsto_vert x)))

@[simp] lemma Mp.bd_one (x : ℝ) : (1 : Mp).bd x = 1 :=
  tendsto_nhds_unique ((1 : Mp).tendsto_root (by simp) (tendsto_vert x)) tendsto_const_nhds

/-- The exceptional set `cx+d = 0` has at most one point. -/
lemma Mp.lj_zero (g : Mp) : {x : ℝ | g.lj x = 0} ⊆ {-g.mat 1 1 / g.mat 1 0} := by
  intro x hx
  have hx : g.mat 1 0 * x + g.mat 1 1 = 0 := hx
  have hc : (g.mat 1 0 : ℝ) ≠ 0 := fun hc => by
    have h1 := g.mat.det_coe
    rw [Matrix.det_fin_two, hc] at h1
    rw [hc] at hx
    simp only [zero_mul, zero_add] at hx
    rw [hx] at h1
    norm_num at h1
  rw [mem_singleton_iff, eq_div_iff hc]
  linear_combination hx

lemma Mp.ae_lj (g : Mp) : ∀ᵐ x : ℝ, g.lj x ≠ 0 :=
  measure_mono_null (fun _ hx => g.lj_zero (not_not.1 hx)) (measure_singleton _)

/-! ### Equation (1) -/

/-- **Equation (1)**, the principal series `π_{s,k}` on functions on the line, `k = m/2`:
`(π(g)f)(x) = j̃(g,x)^{-2k} |j(g,x)|^{-2s+k} f(g·x)`. -/
noncomputable def line (s : ℂ) (m : ℤ) (g : Mp) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  g.bd x ^ (-m) * ((|g.lj x| : ℝ) : ℂ) ^ (-2 * s + m / 2) * f (g.mob x)

/-- **Equation (1), the modulus of the multiplier** is `|j(g,x)|^{-2 Re s}`. -/
theorem norm_line (s : ℂ) (m : ℤ) (g : Mp) (f : ℝ → ℂ) {x : ℝ} (hx : g.lj x ≠ 0) :
    ‖line s m g f x‖ = |g.lj x| ^ (-2 * s.re) * ‖f (g.mob x)‖ := by
  have h0 : 0 < |g.lj x| := abs_pos.2 hx
  have h1 : ‖g.bd x‖ = |g.lj x| ^ (1 / 2 : ℝ) := by
    rw [← g.norm_bd hx, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have h2 : (-2 * s + m / 2 : ℂ).re = -2 * s.re + m / 2 := by simp
  rw [line, norm_mul, norm_mul, norm_zpow, norm_cpow_eq_rpow_re_of_pos h0, h1, h2,
    ← Real.rpow_intCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
  congr 2
  push_cast; ring

/-- **Equation (1) is a right action**: `π(gh) = π(h)π(g)`, at every point `x` where both sides are
defined by the formula. -/
theorem line_mul (s : ℂ) (m : ℤ) (g h : Mp) (f : ℝ → ℂ) {x : ℝ} (hx : h.lj x ≠ 0)
    (hx' : (g * h).lj x ≠ 0) : line s m (g * h) f x = line s m h (line s m g f) x := by
  rw [line, line, line, g.bd_mul h hx hx', g.mob_mul h hx hx', g.lj_mul h hx, mul_zpow, abs_mul,
    ofReal_mul, mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _)]
  ring

theorem line_one (s : ℂ) (m : ℤ) (f : ℝ → ℂ) : line s m 1 f = f := by
  funext x; simp [line]

/-! ### Unitarity for `Re s = 1/2` -/

lemma Mp.lj_inv_mob (g : Mp) {x : ℝ} (hx : g.lj x ≠ 0) :
    g⁻¹.lj (g.mob x) ≠ 0 ∧ g⁻¹.mob (g.mob x) = x := by
  have h1 := g⁻¹.lj_mul g hx
  rw [inv_mul_cancel, Mp.lj_one] at h1
  have h2 : g⁻¹.lj (g.mob x) ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact one_ne_zero h1
  refine ⟨h2, ?_⟩
  rw [← g⁻¹.mob_mul g hx (by rw [inv_mul_cancel, Mp.lj_one]; exact one_ne_zero), inv_mul_cancel,
    Mp.mob_one]

lemma Mp.injOn_mob (g : Mp) : InjOn g.mob {x | g.lj x ≠ 0} := fun x hx y hy h => by
  rw [← (g.lj_inv_mob hx).2, h, (g.lj_inv_mob hy).2]

lemma Mp.image_mob (g : Mp) : g.mob '' {x | g.lj x ≠ 0} = {x | g⁻¹.lj x ≠ 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (g.lj_inv_mob hx).1
  · intro hy
    have h := g⁻¹.lj_inv_mob hy
    rw [inv_inv] at h
    exact ⟨_, h.1, h.2⟩

lemma Mp.hasDerivAt_mob (g : Mp) {x : ℝ} (hx : g.lj x ≠ 0) :
    HasDerivAt g.mob ((g.lj x ^ 2)⁻¹) x := by
  have h1 : HasDerivAt (fun x : ℝ => g.mat 1 0 * x + g.mat 1 1) (g.mat 1 0) x := by
    simpa using ((hasDerivAt_id' x).const_mul (g.mat 1 0 : ℝ)).add_const (g.mat 1 1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => g.mat 0 0 * x + g.mat 0 1) (g.mat 0 0) x := by
    simpa using ((hasDerivAt_id' x).const_mul (g.mat 0 0 : ℝ)).add_const (g.mat 0 1 : ℝ)
  refine (h2.fun_div h1 hx).congr_deriv ?_
  have h3 := g.mat.det_coe
  rw [Matrix.det_fin_two] at h3
  change _ / g.lj x ^ 2 = _
  rw [div_eq_iff (pow_ne_zero 2 hx), inv_mul_cancel₀ (pow_ne_zero 2 hx)]
  linear_combination h3

lemma Mp.continuous_lj (g : Mp) : Continuous g.lj := by unfold Mp.lj; fun_prop

lemma Mp.measurableSet_lj (g : Mp) : MeasurableSet {x | g.lj x ≠ 0} :=
  (isOpen_ne_fun g.continuous_lj continuous_const).measurableSet

/-- The change of variables `y = g·x`, with `dy = (cx+d)^{-2} dx`. -/
lemma Mp.lintegral_mob (g : Mp) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x, ENNReal.ofReal ((g.lj x ^ 2)⁻¹) * F (g.mob x) = ∫⁻ y, F y := by
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul g.measurableSet_lj
    (fun x hx => (g.hasDerivAt_mob hx).hasDerivWithinAt) g.injOn_mob F
  rw [g.image_mob, Measure.restrict_eq_self_of_ae_mem (s := {x | g⁻¹.lj x ≠ 0}) g⁻¹.ae_lj,
    Measure.restrict_eq_self_of_ae_mem (s := {x | g.lj x ≠ 0}) g.ae_lj] at h1
  rw [h1]
  refine lintegral_congr fun x => ?_
  rw [abs_of_nonneg (by positivity)]

lemma Mp.measurable_mob (g : Mp) : Measurable g.mob := by
  unfold Mp.mob
  exact (by fun_prop : Continuous fun x : ℝ => g.mat 0 0 * x + g.mat 0 1).measurable.div
    g.continuous_lj.measurable

lemma Mp.qmp_mob (g : Mp) : QuasiMeasurePreserving g.mob := by
  refine ⟨g.measurable_mob, Measure.AbsolutelyContinuous.mk fun Z hZ h0 => ?_⟩
  rw [Measure.map_apply g.measurable_mob hZ]
  have h1 := g.lintegral_mob (Z.indicator 1)
  rw [lintegral_indicator_one hZ, h0, lintegral_eq_zero_iff (by
    exact ((g.continuous_lj.measurable.pow_const 2).inv.ennreal_ofReal).mul
      ((measurable_one.indicator hZ).comp g.measurable_mob))] at h1
  refine measure_mono_null (t := {x | ¬ _}) (fun x hx => ?_) (h1.and g.ae_lj)
  rintro ⟨h2, h3⟩
  simp only [Pi.zero_apply, indicator_of_mem (show g.mob x ∈ Z from hx), Pi.one_apply, mul_one,
    ENNReal.ofReal_eq_zero] at h2
  exact absurd h2 (not_le.2 (by positivity))

lemma Mp.continuousOn_bd (g : Mp) : ContinuousOn g.bd {x | g.lj x ≠ 0} := by
  have h1 : ContinuousOn (extendFrom {z : ℂ | 0 < z.im} (g.root ∘ ofComplex))
      (((↑) : ℝ → ℂ) '' {x | g.lj x ≠ 0}) := by
    refine continuousOn_extendFrom ?_ ?_
    · rintro _ ⟨x, -, rfl⟩; exact real_mem_closure x
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, g.tendsto_bd hx⟩
  exact h1.comp continuous_ofReal.continuousOn (mapsTo_image _ _)

lemma aesm_line (s : ℂ) (m : ℤ) (g : Mp) {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (line s m g f) volume := by
  have h1 : AEStronglyMeasurable (fun x => g.bd x ^ (-m) *
      ((|g.lj x| : ℝ) : ℂ) ^ (-2 * s + m / 2)) volume := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := {x | g.lj x ≠ 0}) g.ae_lj]
    refine ContinuousOn.aestronglyMeasurable ?_ g.measurableSet_lj
    refine (g.continuousOn_bd.zpow₀ _ fun x hx => Or.inl (g.bd_ne_zero hx)).mul ?_
    refine ContinuousOn.cpow_const ?_ fun x hx => ofReal_mem_slitPlane.2 (abs_pos.2 hx)
    exact (continuous_ofReal.comp g.continuous_lj.abs).continuousOn
  exact h1.mul (hf.comp_quasiMeasurePreserving g.qmp_mob)

/-- **Equation (1), unitarity**: for `Re s = 1/2` the operator `π(g)` preserves the `L²` norm. -/
theorem eLpNorm_line {s : ℂ} (hs : s.re = 1 / 2) (m : ℤ) (g : Mp) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (line s m g f) 2 volume = eLpNorm f 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (aesm_line s m g hf),
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← g.lintegral_mob fun y => ‖f y‖ₑ ^ (2 : ℝ≥0∞).toReal]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [g.ae_lj] with x hx
  have h0 : 0 < |g.lj x| := abs_pos.2 hx
  have h1 := norm_line s m g f hx
  rw [hs, show (-2 * (1 / 2) : ℝ) = -1 by norm_num, Real.rpow_neg_one] at h1
  rw [← ofReal_norm, h1, ENNReal.ofReal_mul (by positivity), ofReal_norm, ENNReal.toReal_ofNat,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.ofReal_rpow_of_nonneg (by positivity)
    zero_le_two, Real.rpow_two, inv_pow, sq_abs]

/-- **Equation (1), unitarity**: for `Re s = 1/2` the operator `π(g)` maps `L²(ℝ)` to itself and
preserves the norm. By `line_mul` and `line_one` it has the inverse `π(g^{-1})`. -/
theorem memLp_line {s : ℂ} (hs : s.re = 1 / 2) (m : ℤ) (g : Mp) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) :
    MemLp (line s m g f) 2 volume ∧ eLpNorm (line s m g f) 2 volume = eLpNorm f 2 volume :=
  have h := eLpNorm_line hs m g hf.aestronglyMeasurable
  ⟨lt_of_eq_of_lt h hf, h⟩

lemma line_congr (s : ℂ) (m : ℤ) (g : Mp) {f f' : ℝ → ℂ} (h : f =ᵐ[volume] f') :
    line s m g f =ᵐ[volume] line s m g f' := by
  filter_upwards [g.qmp_mob.ae_eq_comp h] with x hx
  simp only [Function.comp_apply] at hx
  rw [line, line, hx]

/-- **The unitary representation `π_{s,k}` on `L²(ℝ)`**, `Re s = 1/2`, `k = m/2`: the left action
that comes from (1) by replacing `g` by `g^{-1}`. A homomorphism from a group to the linear
isometries has invertible values, so the operators are unitary. -/
noncomputable def lineRep {s : ℂ} (hs : s.re = 1 / 2) (m : ℤ) : Mp →* (L2R →ₗᵢ[ℂ] L2R) where
  toFun g :=
    { toFun := fun f => (memLp_line hs m g⁻¹ (Lp.memLp f)).1.toLp _
      map_add' := fun f f' => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp (f + f'))).1,
          MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp f)).1,
          MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp f')).1,
          Lp.coeFn_add ((memLp_line hs m g⁻¹ (Lp.memLp f)).1.toLp _)
            ((memLp_line hs m g⁻¹ (Lp.memLp f')).1.toLp _),
          line_congr s m g⁻¹ (Lp.coeFn_add f f')] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5]
        simp only [line, Pi.add_apply]; ring
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp (c • f))).1,
          MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp f)).1,
          Lp.coeFn_smul c ((memLp_line hs m g⁻¹ (Lp.memLp f)).1.toLp _),
          line_congr s m g⁻¹ (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4]
        simp only [line, Pi.smul_apply, smul_eq_mul]; ring
      norm_map' := fun f => by
        change ‖(memLp_line hs m g⁻¹ (Lp.memLp f)).1.toLp _‖ = ‖f‖
        rw [Lp.norm_toLp, (memLp_line hs m g⁻¹ (Lp.memLp f)).2, Lp.norm_def] }
  map_one' := by
    ext f : 1
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_line hs m (1 : Mp)⁻¹ (Lp.memLp f)).1] with x h1
    refine h1.trans ?_
    rw [inv_one, line_one]; rfl
  map_mul' g h := by
    ext f : 1
    refine Lp.ext ?_
    have e := line_congr s m g⁻¹ (MemLp.coeFn_toLp (memLp_line hs m h⁻¹ (Lp.memLp f)).1)
    filter_upwards [MemLp.coeFn_toLp (memLp_line hs m (g * h)⁻¹ (Lp.memLp f)).1,
      MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp
        ((memLp_line hs m h⁻¹ (Lp.memLp f)).1.toLp _))).1, e, g⁻¹.ae_lj, (h⁻¹ * g⁻¹).ae_lj]
      with x h1 h2 h3 h4 h5
    refine h1.trans ?_
    rw [mul_inv_rev, line_mul s m _ _ _ h4 h5]
    exact (h2.trans h3).symm

/-- The formula for `lineRep`: `(π(g)f)(x)` is equation (1) for `g^{-1}`, for almost every `x`. -/
theorem lineRep_ae {s : ℂ} (hs : s.re = 1 / 2) (m : ℤ) (g : Mp) (f : L2R) :
    lineRep hs m g f =ᵐ[volume] line s m g⁻¹ f :=
  MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp f)).1

/-! ### The induced representation -/

/-- An element with `c = 0` has a constant square root. -/
lemma Mp.root_const {q : Mp} (h0 : q.mat 1 0 = 0) (τ : ℍ) : q.root τ = q.root 𝐢 := by
  have h1 : ∀ τ, jac q.mat τ = (q.mat 1 1 : ℝ) := fun τ => by rw [jac, h0]; simp
  let q' : Mp := ⟨q.mat, fun _ => q.root 𝐢, mdifferentiable_const, fun τ => by
    rw [q.sq, h1, h1]⟩
  have h2 : q = q' := Mp.ext_I rfl rfl
  exact congrFun (congrArg Mp.root h2) τ

lemma InPS.kUp_int {s : ℂ} {k : ℝ} {v : Mp → ℂ} (hv : InPS s k v) (n : ℤ) (g : Mp) :
    v (Mp.kUp (n * Real.pi) * g) = exp (Real.pi * k * I) ^ n * v g := by
  have hstep : ∀ n : ℤ, v (Mp.kUp ((n + 1 : ℤ) * Real.pi) * g) =
      exp (Real.pi * k * I) * v (Mp.kUp (n * Real.pi) * g) := fun n => by
    rw [← hv.2, ← mul_assoc, ← Mp.kUp_add]
    congr 3; push_cast; ring
  have he := exp_ne_zero (Real.pi * k * I)
  induction n with
  | zero =>
    have h1 : Mp.kUp 0 = 1 := by
      have := Mp.kUp_add 0 0
      rw [add_zero] at this
      exact left_eq_mul.1 this
    simp [h1]
  | succ n ih => rw [hstep, ih, zpow_add_one₀ he]; ring
  | pred n ih =>
    have h1 := hstep (-n - 1)
    rw [sub_add_cancel, ih] at h1
    rw [zpow_sub_one₀ he]
    field_simp
    linear_combination -h1

/-- **The parabolic subgroup acts on `π_{s,k}` by the character `χ_{s,k}`**, `k = m/2`: for an
element `q` with `c = 0`, `v(qg) = j̃(q)^{-2k} |d|^{-2s+k} v(g)`. -/
theorem InPS.parabolic {s : ℂ} {m : ℤ} {v : Mp → ℂ} (hv : InPS s (m / 2) v) {q : Mp}
    (h0 : q.mat 1 0 = 0) (g : Mp) : v (q * g) =
      q.root 𝐢 ^ (-m) * ((|q.mat 1 1| : ℝ) : ℂ) ^ (-2 * s + m / 2) * v g := by
  obtain ⟨θ, hθ⟩ := Mp.iwasawa q
  have hy := (q.mat • 𝐢 : ℍ).im_pos
  set x := (q.mat • 𝐢 : ℍ).re
  set y := (q.mat • 𝐢 : ℍ).im
  have hr : q.root 𝐢 = (y ^ (-1 / 4 : ℝ) : ℝ) * exp (-(θ / 2) * I) := by
    conv_lhs => rw [hθ]
    exact Mp.nak_root x hy θ
  have hy4 : 0 < y ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hy _
  have hy2 : (y ^ (-1 / 4 : ℝ)) ^ 2 = y ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  have hsq : ((y ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * exp (-θ * I) = (q.mat 1 1 : ℝ) := by
    have h1 := q.sq 𝐢
    rw [jac, h0, hr, mul_pow, ← ofReal_pow, hy2, ← exp_nat_mul] at h1
    rw [ofReal_zero, zero_mul, zero_add] at h1
    rw [← h1]; congr 2; push_cast; ring
  have hy2' : 0 < y ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hy _
  have hd : |q.mat 1 1| = y ^ (-1 / 2 : ℝ) := by
    have h1 := congrArg norm hsq
    rw [norm_mul, show (-θ * I : ℂ) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hy2'.le,
      Real.norm_eq_abs] at h1
    exact h1.symm
  have hsin : Real.sin θ = 0 := by
    have h1 := congrArg im hsq
    rw [show (-θ * I : ℂ) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, im_ofReal_mul,
      exp_ofReal_mul_I_im, ofReal_im, Real.sin_neg] at h1
    have := (mul_eq_zero.1 h1).resolve_left hy2'.ne'
    linarith
  obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 hsin
  conv_lhs => rw [hθ, mul_assoc]
  rw [hv.1 x y hy, hv.kUp_int, hr, hd, ofReal_rpow_cpow hy, mul_zpow, ← ofReal_zpow,
    ← Real.rpow_intCast, ← Real.rpow_mul hy.le, ← exp_int_mul, ← exp_int_mul,
    ofReal_cpow hy.le, mul_right_comm _ (exp _) _, ← cpow_add _ _ (ofReal_ne_zero.2 hy.ne')]
  rw [← mul_assoc]
  congr 3
  · push_cast; ring
  · push_cast; ring

/-- The element `flip(h^{-1})`: for `h = (a,b;c,d)` its matrix is `(d,b;c,a)`. The map is an
anti-automorphism. It is the identity on `Ñ` and `K̃`. -/
lemma Mp.mat_flip_inv (h : Mp) : ((Mp.flip h⁻¹).mat : Matrix (Fin 2) (Fin 2) ℝ) =
    !![h.mat 1 1, h.mat 0 1; h.mat 1 0, h.mat 0 0] := by
  change !![h.mat⁻¹ 0 0, -h.mat⁻¹ 0 1; -h.mat⁻¹ 1 0, h.mat⁻¹ 1 1] = _
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp

/-- **Equation (1) is the induced representation**: for `v` in the space of `π_{s,k}`, `k = m/2`,
let `f(x) = v(w̃ñ(x))`. The right translate of `v` by `h = (a,b;c,d)` has the function
`j̃(h',x)^{-2k} |cx+a|^{-2s+k} f((dx+b)/(cx+a))` on the line, which is `π(h')f` in (1) for the
element `h' = flip(h^{-1})` over the matrix `(d,b;c,a)`. As `h ↦ h'` reverses products, the right
action (1) becomes the left action by right translations. -/
theorem line_eq_induced {s : ℂ} {m : ℤ} {v : Mp → ℂ} (hv : InPS s (m / 2) v) (h : Mp) {x : ℝ}
    (hx : (Mp.flip h⁻¹).lj x ≠ 0) :
    v (Mp.wUp * Mp.nUp x * h) =
      line s m (Mp.flip h⁻¹) (fun u => v (Mp.wUp * Mp.nUp u)) x := by
  set H := Mp.flip h⁻¹ with hH
  set x' := H.mob x with hx'
  set q := Mp.wUp * Mp.nUp x * h * (Mp.wUp * Mp.nUp x')⁻¹ with hq
  have e1 : Mp.wUp * Mp.nUp x * h = q * (Mp.wUp * Mp.nUp x') := by rw [hq, inv_mul_cancel_right]
  have m00 : H.mat 0 0 = h.mat 1 1 := congrFun (congrFun h.mat_flip_inv 0) 0
  have m01 : H.mat 0 1 = h.mat 0 1 := congrFun (congrFun h.mat_flip_inv 0) 1
  have m10 : H.mat 1 0 = h.mat 1 0 := congrFun (congrFun h.mat_flip_inv 1) 0
  have m11 : H.mat 1 1 = h.mat 0 0 := congrFun (congrFun h.mat_flip_inv 1) 1
  have hα : H.lj x = h.mat 1 0 * x + h.mat 0 0 := by rw [Mp.lj, m10, m11]
  have hα' : x' * H.lj x = h.mat 1 1 * x + h.mat 0 1 := by
    rw [hx', Mp.mob, div_mul_cancel₀ _ hx, m00, m01]
  -- the matrix of `q`
  have mw : ∀ u : ℝ, ((Mp.wUp * Mp.nUp u).mat : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, u] := by
    intro u
    change (Mp.wUp.mat : Matrix (Fin 2) (Fin 2) ℝ) * !![1, u; 0, 1] = _
    rw [Mp.mat_wUp, Matrix.mul_fin_two]; simp
  have mq := congrArg (fun g => (g.mat : Matrix (Fin 2) (Fin 2) ℝ)) e1
  simp only [Mp.mat_mul q, Mp.mat_mul (Mp.wUp * Mp.nUp x), Matrix.SpecialLinearGroup.coe_mul,
    mw] at mq
  have q1 := congrFun (congrFun mq 1) 0
  have q2 := congrFun (congrFun mq 1) 1
  have q11 : q.mat 1 1 = H.lj x := by
    rw [hα]
    simp [Matrix.mul_apply, Fin.sum_univ_two] at q1
    linarith
  have q10 : q.mat 1 0 = 0 := by
    rw [← q11] at hα'
    simp [Matrix.mul_apply, Fin.sum_univ_two] at q2
    linarith
  -- the square root of `q`
  have key : q.root 𝐢 = H.bd x := by
    have hroot : ∀ (u : ℝ) (τ : ℍ), (Mp.wUp * Mp.nUp u).root τ = ((τ : ℂ) + u) ^ (1 / 2 : ℂ) :=
      fun u τ => by rw [Mp.root_mul, Mp.root_nUp, mul_one, Mp.root_wUp, Mp.nUp_act]
    have k1 : ∀ τ : ℍ, q.root 𝐢 =
        h.root τ * ((H.lj x : ℂ) / h.root τ ^ 2) ^ (1 / 2 : ℂ) := by
      intro τ
      have h1 := congrArg (fun g => g.root τ) e1
      simp only [Mp.root_mul q, Mp.root_mul (Mp.wUp * Mp.nUp x), hroot, Mp.root_const q10] at h1
      have i1 : 0 < ((τ : ℂ) + x').im := by simpa using τ.im_pos
      have i2 : 0 < (((h.mat • τ : ℍ) : ℂ) + x).im := by simpa using (h.mat • τ).im_pos
      have n1 : ((τ : ℂ) + x') ^ (1 / 2 : ℂ) ≠ 0 := fun h0 => by
        rw [cpow_eq_zero_iff] at h0; rw [h0.1] at i1; simp at i1
      have n1' : (τ : ℂ) + x' ≠ 0 := fun h0 => by rw [h0] at i1; simp at i1
      have h2 : (H.lj x : ℂ) / h.root τ ^ 2 = (((h.mat • τ : ℍ) : ℂ) + x) / ((τ : ℂ) + x') := by
        have hj := jac_ne_zero h.mat τ
        have c1 : (x' : ℂ) * H.lj x = h.mat 1 1 * x + h.mat 0 1 := by exact_mod_cast hα'
        have c2 : (H.lj x : ℂ) = h.mat 1 0 * x + h.mat 0 0 := by exact_mod_cast hα
        rw [h.sq, coe_act, div_eq_div_iff hj n1']
        field_simp
        rw [jac]
        linear_combination c1 + (τ : ℂ) * c2
      rw [h2, ← sqrt_div i2 i1]
      field_simp
      linear_combination -h1
    have hb0 := H.bd_ne_zero hx
    have hc0 : conj (H.bd x) ≠ 0 := (map_ne_zero _).2 hb0
    -- `h.root` at the points `h⁻¹(-x+it)`
    have k2 : ∀ σ : ℍ, h.root (h⁻¹.mat • refl σ) = (conj (H.root σ))⁻¹ := by
      intro σ
      have h1 := congrArg (fun g => g.root (refl σ)) (mul_inv_cancel h)
      simp only [Mp.root_mul, Mp.root_one] at h1
      rw [hH, Mp.flip_root, conj_conj]
      exact eq_inv_of_mul_eq_one_left h1
    have k3 : Tendsto (fun t => (conj (H.root (vert x t)))⁻¹) (𝓝[>] 0) (𝓝 (conj (H.bd x))⁻¹) :=
      ((continuous_conj.tendsto _).comp (H.tendsto_root hx (tendsto_vert x))).inv₀ hc0
    have hsq : (H.lj x : ℂ) / (conj (H.bd x))⁻¹ ^ 2 = ((|H.lj x| ^ 2 : ℝ) : ℂ) := by
      rw [inv_pow, div_inv_eq_mul, ← map_pow, H.bd_sq hx, conj_ofReal, sq_abs]; push_cast; ring
    have habs : 0 < |H.lj x| := abs_pos.2 hx
    have k4 : Tendsto (fun t => (conj (H.root (vert x t)))⁻¹ *
        ((H.lj x : ℂ) / (conj (H.root (vert x t)))⁻¹ ^ 2) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
        (𝓝 ((conj (H.bd x))⁻¹ * ((H.lj x : ℂ) / (conj (H.bd x))⁻¹ ^ 2) ^ (1 / 2 : ℂ))) := by
      refine k3.mul ((tendsto_const_nhds.div (k3.pow 2) (pow_ne_zero 2 (inv_ne_zero hc0))).cpow
        tendsto_const_nhds ?_)
      rw [hsq]
      exact ofReal_mem_slitPlane.2 (by positivity)
    have k5 := tendsto_nhds_unique (k4.congr fun t => by rw [← k2, ← k1]) tendsto_const_nhds
    rw [← k5, hsq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq habs.le,
      ← H.norm_bd hx, inv_mul_eq_iff_eq_mul₀ hc0]
    push_cast
    rw [mul_comm, mul_conj, normSq_eq_norm_sq]
    push_cast; rfl
  rw [e1, hv.parabolic q10, key, q11, line]

lemma Mp.flip_inv_kUp (θ : ℝ) : Mp.flip (Mp.kUp θ)⁻¹ = Mp.kUp θ := by
  have h1 : Mp.kUp (-θ) * Mp.kUp θ = 1 := by
    have h2 := Mp.kUp_add 0 0
    rw [add_zero] at h2
    rw [← Mp.kUp_add, neg_add_cancel]
    exact left_eq_mul.1 h2
  rw [← eq_inv_of_mul_eq_one_left h1, Mp.flip_kUp, neg_neg]

/-- **The `K̃`-types in (1)**: for `k' ≡ k` modulo `2`, `k' = m'/2`, the function
`f(x) = v_{s,k'}(w̃ñ(x))` satisfies `π(k̃(θ))f = e^{ik'θ} f` for the right action (1). For the left
action `f ↦ π(g^{-1})f` it has the type `-k'`. -/
theorem line_kUp (s : ℂ) {m m' : ℤ} (hm : ∃ j : ℤ, m' = m + 4 * j) (θ : ℝ) {x : ℝ}
    (hx : (Mp.kUp θ).lj x ≠ 0) :
    line s m (Mp.kUp θ) (fun u => vec s m' (Mp.wUp * Mp.nUp u)) x =
      exp (((m' / 2 : ℝ) : ℂ) * θ * I) * vec s m' (Mp.wUp * Mp.nUp x) := by
  have h := line_eq_induced ((vec_inPS_iff s m m').2 hm) (Mp.kUp θ) (x := x)
    (by rwa [Mp.flip_inv_kUp])
  rw [Mp.flip_inv_kUp] at h
  rw [← h, vec_right]

end ThreeModels
