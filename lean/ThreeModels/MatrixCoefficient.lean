/-
"Three Models, One Forcing", Theorem 5.9: the matrix coefficient of the dilations on the
lowest-weight vector `F_0(z) = (z+i)^{-k}` of the space `D_k`, `k > 1`, and the symbol `a_k` as its
spectral density.

The paper uses the reproducing kernel of `D_k`. Here the inner product `⟨U_r F_0, F_0⟩` is
computed: the integral over `x` is the integral `∫ (A+ix)^{-k} (B-ix)^{-k} dx` of the proof of
Theorem 3.4 with `A = y + 1`, `B = y + 1/r`, and the integral over `y` is a beta integral. This also
gives the norm of `F_0`.
-/
import ThreeModels.Recency
import ThreeModels.PairIntegral
import ThreeModels.SlashAction

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology ComplexConjugate EichlerKernel

/-! ### The space `D_k` -/

/-- The upper half-plane in the coordinates `(x,y)`. -/
def uhp : Set (ℝ × ℝ) := {p | 0 < p.2}

/-- The point `x + iy`. -/
noncomputable def pt (p : ℝ × ℝ) : ℂ := p.1 + p.2 * I

/-- The space `D_k` of Theorem 5.9: the holomorphic functions on the upper half-plane with
`∫ |F|² y^{k-2} dx dy < ∞`. -/
def InD (k : ℝ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F {z | 0 < z.im} ∧
    IntegrableOn (fun p => ‖F (pt p)‖ ^ 2 * p.2 ^ (k - 2)) uhp

/-- The inner product `∫ F conj(G) y^{k-2} dx dy` of `D_k`. -/
noncomputable def ipD (k : ℝ) (F G : ℂ → ℂ) : ℂ :=
  ∫ p in uhp, F (pt p) * conj (G (pt p)) * ((p.2 ^ (k - 2) : ℝ) : ℂ)

/-- The dilations `(U_r F)(z) = r^{k/2} F(rz)`. -/
noncomputable def dil (k r : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ((r ^ (k / 2) : ℝ) : ℂ) * F (r * z)

/-- The lowest-weight vector `F_0(z) = (z+i)^{-k}`. -/
noncomputable def lowF (k : ℝ) (z : ℂ) : ℂ := (z + I) ^ (-(k : ℂ))

lemma measurableSet_uhp : MeasurableSet uhp := measurableSet_lt measurable_const measurable_snd

lemma isOpen_uhp : IsOpen uhp := isOpen_lt continuous_const continuous_snd

lemma volume_uhp : (volume : Measure (ℝ × ℝ)).restrict uhp =
    (volume : Measure ℝ).prod (volume.restrict (Ioi 0)) := by
  have h : uhp = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by ext p; simp [uhp]
  rw [h, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

lemma pt_im (p : ℝ × ℝ) : (pt p).im = p.2 := by simp [pt]

lemma continuous_pt : Continuous pt := by unfold pt; fun_prop

lemma continuousOn_pt {k : ℝ} {F : ℂ → ℂ} (h : InD k F) : ContinuousOn (fun p => F (pt p)) uhp :=
  h.1.continuousOn.comp continuous_pt.continuousOn fun p hp =>
    show 0 < (pt p).im by rw [pt_im]; exact hp

lemma continuousOn_dens (k : ℝ) : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (k - 2)) uhp :=
  fun p hp => (ContinuousAt.rpow_const (by fun_prop) (Or.inl (ne_of_gt hp))).continuousWithinAt

/-- The integral of the inner product converges absolutely on `D_k`. -/
theorem integrable_ipD {k : ℝ} {F G : ℂ → ℂ} (hF : InD k F) (hG : InD k G) :
    IntegrableOn (fun p => F (pt p) * conj (G (pt p)) * ((p.2 ^ (k - 2) : ℝ) : ℂ)) uhp := by
  refine (hF.2.add hG.2).mono' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_uhp)
    exact ((continuousOn_pt hF).mul (continuous_conj.comp_continuousOn (continuousOn_pt hG))).mul
      (continuous_ofReal.comp_continuousOn (continuousOn_dens k))
  · filter_upwards [ae_restrict_mem measurableSet_uhp] with p hp
    have hp : 0 < p.2 := hp
    have h1 : 0 ≤ p.2 ^ (k - 2) := Real.rpow_nonneg hp.le _
    rw [norm_mul, norm_mul, norm_conj, norm_real, Real.norm_of_nonneg h1, Pi.add_apply, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ h1
    nlinarith [sq_nonneg (‖F (pt p)‖ - ‖G (pt p)‖), sq_nonneg ‖F (pt p)‖, sq_nonneg ‖G (pt p)‖]

/-- **The dilations act on `D_k`** and keep the norm. -/
theorem dil_inD {k r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} (hF : InD k F) :
    InD k (dil k r F) ∧ ∫ p in uhp, ‖dil k r F (pt p)‖ ^ 2 * p.2 ^ (k - 2) =
      ∫ p in uhp, ‖F (pt p)‖ ^ 2 * p.2 ^ (k - 2) := by
  set f : ℝ × ℝ → ℝ := fun p => ‖F (pt p)‖ ^ 2 * p.2 ^ (k - 2) with hf
  have h1 : ∀ p : ℝ × ℝ, uhp.indicator (fun p => ‖dil k r F (pt p)‖ ^ 2 * p.2 ^ (k - 2)) p =
      r ^ 2 * uhp.indicator f (r • p) := by
    intro p
    have h2 : r • p ∈ uhp ↔ p ∈ uhp := by
      change 0 < r * p.2 ↔ 0 < p.2
      exact mul_pos_iff_of_pos_left hr
    by_cases hp : p ∈ uhp
    · rw [indicator_of_mem hp, indicator_of_mem (h2.2 hp)]
      have hp' : 0 < p.2 := hp
      have h3 : pt (r • p) = r * pt p := by
        simp only [pt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring
      have h4 : (r • p).2 = r * p.2 := rfl
      have h5 : (r ^ (k / 2)) ^ 2 = r ^ 2 * r ^ (k - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 2,
          ← Real.rpow_add hr]
        congr 1; push_cast; ring
      rw [hf]
      simp only
      rw [h3, h4, dil, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
        mul_pow, h5, Real.mul_rpow hr.le hp'.le]
      ring
    · rw [indicator_of_notMem hp, indicator_of_notMem fun h => hp (h2.1 h), mul_zero]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine DifferentiableOn.const_mul (hF.1.comp (by fun_prop) fun z hz => ?_) _
    have hz : 0 < z.im := hz
    change 0 < ((r : ℂ) * z).im
    rw [im_ofReal_mul]; positivity
  · rw [← integrable_indicator_iff measurableSet_uhp]
    refine Integrable.congr ?_ (.of_forall fun p => (h1 p).symm)
    exact ((integrable_comp_smul_iff volume _ hr.ne').2
      ((integrable_indicator_iff measurableSet_uhp).2 hF.2)).const_mul _
  · rw [← integral_indicator measurableSet_uhp, ← integral_indicator measurableSet_uhp,
      integral_congr_ae (.of_forall h1), integral_const_mul, Measure.integral_comp_smul,
      Module.finrank_prod, Module.finrank_self, smul_eq_mul, abs_of_pos (by positivity),
      one_add_one_eq_two, mul_inv_cancel_left₀ (by positivity)]

/-! ### The lowest-weight vector -/

/-- `(iv)^c = i^c v^c` for `Re v > 0`. -/
lemma I_mul_cpow {v : ℂ} (hv : 0 < v.re) (c : ℂ) :
    (I * v) ^ c = exp (Real.pi / 2 * I * c) * v ^ c := by
  have h0 : v ≠ 0 := fun h => by simp [h] at hv
  have h1 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hv)
  have h2 := abs_lt.1 h1
  have h3 : log (I * v) = log I + log v := by
    refine (log_mul_eq_add_log_iff I_ne_zero h0).2 ?_
    rw [arg_I]
    constructor <;> linarith [h2.1, h2.2, Real.pi_pos]
  rw [cpow_def_of_ne_zero (mul_ne_zero I_ne_zero h0), h3, log_I, add_mul, exp_add,
    cpow_def_of_ne_zero h0]

/-- `F_0(rz) = i^{-k} r^{-k} (y+1/r-ix)^{-k}`. -/
lemma lowF_scaled (k : ℝ) {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ} (hp : 0 < p.2) :
    lowF k (r * pt p) = exp (Real.pi / 2 * I * (-(k : ℂ))) * ((r ^ (-k) : ℝ) : ℂ) *
      (((p.2 + r⁻¹ : ℝ) : ℂ) - p.1 * I) ^ (-(k : ℂ)) := by
  have h0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have h1 : (r * pt p + I : ℂ) = r * (I * (((p.2 + r⁻¹ : ℝ) : ℂ) - p.1 * I)) := by
    rw [pt]; push_cast
    field_simp
    linear_combination r * p.1 * I_sq
  have h2 : 0 < (((p.2 + r⁻¹ : ℝ) : ℂ) - p.1 * I).re := by
    rw [scale_re']; positivity
  have h3 : (((p.2 + r⁻¹ : ℝ) : ℂ) - p.1 * I) ≠ 0 := fun h => by
    rw [h, zero_re] at h2; exact lt_irrefl _ h2
  rw [lowF, h1, cpow_def_of_ne_zero (mul_ne_zero h0 (mul_ne_zero I_ne_zero h3)),
    log_ofReal_mul hr (mul_ne_zero I_ne_zero h3), add_mul, exp_add,
    ← cpow_def_of_ne_zero (mul_ne_zero I_ne_zero h3), I_mul_cpow h2, ofReal_cpow hr.le,
    cpow_def_of_ne_zero h0, ofReal_log hr.le, ofReal_neg]
  ring

/-- `F_0(rz) conj(F_0(z)) = r^{-k} (y+1+ix)^{-k} (y+1/r-ix)^{-k}`. -/
lemma lowF_mul_conj (k : ℝ) {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ} (hp : 0 < p.2) :
    lowF k (r * pt p) * conj (lowF k (pt p)) =
      ((r ^ (-k) : ℝ) : ℂ) * pairFn (p.2 + 1) (p.2 + r⁻¹) k k 0 p.1 := by
  have h1 := lowF_scaled k one_pos hp
  rw [Real.one_rpow, ofReal_one, one_mul, mul_one, inv_one] at h1
  have h2 : 0 < (((p.2 + 1 : ℝ) : ℂ) - p.1 * I).re := by rw [scale_re']; positivity
  have h3 : conj ((((p.2 + 1 : ℝ) : ℂ) - p.1 * I) ^ (-(k : ℂ))) =
      (((p.2 + 1 : ℝ) : ℂ) + p.1 * I) ^ (-(k : ℂ)) := by
    have harg : (((p.2 + 1 : ℝ) : ℂ) - p.1 * I).arg ≠ Real.pi := fun h => by
      have := abs_arg_lt_pi_div_two_iff.2 (Or.inl h2)
      rw [h, abs_of_pos Real.pi_pos] at this
      linarith [Real.pi_pos]
    have h4 := conj_cpow _ (-(k : ℂ)) harg
    rw [map_neg, conj_ofReal] at h4
    rw [← h4, map_sub, map_mul, conj_ofReal, conj_ofReal, conj_I]
    congr 1; ring
  have h5 : exp (Real.pi / 2 * I * (-(k : ℂ))) * conj (exp (Real.pi / 2 * I * (-(k : ℂ)))) = 1 := by
    rw [← exp_conj, ← exp_add, ← exp_zero]
    congr 1
    simp only [map_mul, map_neg, map_div₀, conj_ofReal, conj_I, map_ofNat]
    ring
  rw [h1, lowF_scaled k hr hp, map_mul, h3, pairFn, ofReal_zero, zero_mul, neg_zero, zero_mul,
    exp_zero, mul_one]
  linear_combination ((r ^ (-k) : ℝ) : ℂ) * (((p.2 + r⁻¹ : ℝ) : ℂ) - p.1 * I) ^ (-(k : ℂ)) *
    (((p.2 + 1 : ℝ) : ℂ) + p.1 * I) ^ (-(k : ℂ)) * h5

/-- The integral over `x`. -/
lemma pairInt_real {k : ℝ} (hk : 1 < k) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    pairInt A B k k 0 = ((2 * Real.pi * Real.Gamma (2 * k - 1) / Real.Gamma k ^ 2 *
      (A + B) ^ (1 - 2 * k) : ℝ) : ℂ) := by
  have h : 1 < ((k : ℂ) + k).re := by rw [add_re, ofReal_re]; linarith
  rw [pairInt_zero hA hB h, show ((k : ℂ) + k - 1) = ((2 * k - 1 : ℝ) : ℂ) by push_cast; ring,
    Gamma_ofReal, Gamma_ofReal, show (1 - (k : ℂ) - k) = ((1 - 2 * k : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by positivity)]
  push_cast
  ring

/-- The integral over `y`: `∫_0^∞ y^{k-2} (2y+c)^{1-2k} dy = 2^{1-k} c^{-k} Γ(k-1)Γ(k)/Γ(2k-1)`. -/
lemma integral_radial {k c : ℝ} (hk : 1 < k) (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => y ^ (k - 2) * (2 * y + c) ^ (1 - 2 * k)) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ), y ^ (k - 2) * (2 * y + c) ^ (1 - 2 * k) =
      2 ^ (1 - k) * c ^ (-k) * (Real.Gamma (k - 1) * Real.Gamma k / Real.Gamma (2 * k - 1)) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hp : 0 < ((k - 1 : ℝ) : ℂ).re := by rw [ofReal_re]; linarith
  have hq : 0 < ((k : ℝ) : ℂ).re := by rw [ofReal_re]; linarith
  have e1 : ∀ s ∈ Ioi (0 : ℝ), (s : ℂ) ^ (((k - 1 : ℝ) : ℂ) - 1) *
      ((1 + s : ℝ) : ℂ) ^ (-(((k - 1 : ℝ) : ℂ) + k)) =
      ((s ^ (k - 2) * (1 + s) ^ (1 - 2 * k) : ℝ) : ℂ) := by
    intro s hs
    have hs : 0 < s := hs
    rw [ofReal_mul, ofReal_cpow hs.le, ofReal_cpow (by positivity)]
    congr 2 <;> push_cast <;> ring
  have b1 := (integrableOn_beta hp hq).congr_fun e1 measurableSet_Ioi
  have b2 := integral_beta hp hq
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_complex_ofReal, Gamma_ofReal,
    Gamma_ofReal, show ((k - 1 : ℝ) : ℂ) + k = ((2 * k - 1 : ℝ) : ℂ) by push_cast; ring,
    Gamma_ofReal] at b2
  have b3 : ∫ s in Ioi (0 : ℝ), s ^ (k - 2) * (1 + s) ^ (1 - 2 * k) =
      Real.Gamma (k - 1) * Real.Gamma k / Real.Gamma (2 * k - 1) := by exact_mod_cast b2
  have b4 : IntegrableOn (fun s : ℝ => s ^ (k - 2) * (1 + s) ^ (1 - 2 * k)) (Ioi 0) := by
    have := b1.re
    simpa using this
  have e2 : ∀ s ∈ Ioi (0 : ℝ), (c / 2 * s) ^ (k - 2) * (2 * (c / 2 * s) + c) ^ (1 - 2 * k) =
      (c / 2) ^ (k - 2) * c ^ (1 - 2 * k) * (s ^ (k - 2) * (1 + s) ^ (1 - 2 * k)) := by
    intro s hs
    have hs : 0 < s := hs
    rw [Real.mul_rpow hc2.le hs.le, show 2 * (c / 2 * s) + c = c * (1 + s) by ring,
      Real.mul_rpow hc.le (by positivity)]
    ring
  constructor
  · have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ => y ^ (k - 2) * (2 * y + c) ^ (1 - 2 * k)) 0 hc2).1
      (IntegrableOn.congr_fun (b4.const_mul _) (fun s hs => (e2 s hs).symm) measurableSet_Ioi)
    rwa [mul_zero] at h
  · have h := integral_comp_mul_left_Ioi
      (fun y : ℝ => y ^ (k - 2) * (2 * y + c) ^ (1 - 2 * k)) 0 hc2
    rw [mul_zero, setIntegral_congr_fun measurableSet_Ioi e2, integral_const_mul, b3,
      smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hc2.ne'] at h
    rw [← h]
    have h2 : c / 2 * ((c / 2) ^ (k - 2) * c ^ (1 - 2 * k)) = 2 ^ (1 - k) * c ^ (-k) := by
      rw [← mul_assoc, ← Real.rpow_one_add' hc2.le (by linarith), Real.div_rpow hc.le two_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg two_pos.le, mul_right_comm, ← Real.rpow_add hc, mul_comm]
      congr 2 <;> ring
    rw [← h2]; ring

lemma differentiableOn_lowF (k : ℝ) : DifferentiableOn ℂ (lowF k) {z | 0 < z.im} := by
  intro z hz
  have hz : 0 < z.im := hz
  refine (DifferentiableAt.cpow (by fun_prop) (by fun_prop) (Or.inr ?_)).differentiableWithinAt
  rw [add_im, I_im]; positivity

/-- `F_0` is in `D_k` for `k > 1`. -/
theorem lowF_inD {k : ℝ} (hk : 1 < k) : InD k (lowF k) := by
  refine ⟨differentiableOn_lowF k, ?_⟩
  have hsl : ∀ (y : ℝ), 0 < y → ∀ x : ℝ, ‖lowF k (pt (x, y))‖ ^ 2 =
      (pairFn (y + 1) (y + 1) k k 0 x).re := by
    intro y hy x
    have h := lowF_mul_conj k one_pos (p := (x, y)) hy
    rw [Real.one_rpow, ofReal_one, one_mul, one_mul, inv_one] at h
    rw [← h, mul_conj, ofReal_re, normSq_eq_norm_sq]
  have hab : 1 < ((k : ℂ) + k).re := by rw [add_re, ofReal_re]; linarith
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => ‖lowF k (pt p)‖ ^ 2 * p.2 ^ (k - 2))
      ((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
    rw [← volume_uhp]
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_uhp)
    have h1 : ContinuousOn (fun p => lowF k (pt p)) uhp :=
      (differentiableOn_lowF k).continuousOn.comp continuous_pt.continuousOn fun p hp =>
        show 0 < (pt p).im by rw [pt_im]; exact hp
    exact (h1.norm.pow 2).mul (continuousOn_dens k)
  rw [IntegrableOn, volume_uhp, integrable_prod_iff' hm]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy : 0 < y := hy
    refine Integrable.mul_const ?_ _
    refine (integrable_pairFn (by positivity : 0 < y + 1) (by positivity : 0 < y + 1) hab
      0).re.congr (.of_forall fun x => ?_)
    exact (hsl y hy x).symm
  · refine IntegrableOn.congr_fun ((integral_radial hk two_pos).1.const_mul
      (2 * Real.pi * Real.Gamma (2 * k - 1) / Real.Gamma k ^ 2)) ?_ measurableSet_Ioi
    intro y hy
    have hy : 0 < y := hy
    have h1 : ∀ x : ℝ, ‖‖lowF k (pt (x, y))‖ ^ 2 * y ^ (k - 2)‖ =
        (pairFn (y + 1) (y + 1) k k 0 x).re * y ^ (k - 2) := by
      intro x
      rw [Real.norm_of_nonneg (by positivity), hsl y hy]
    simp only
    rw [integral_congr_ae (.of_forall h1), integral_mul_const]
    have h2 : ∫ x, (pairFn (y + 1) (y + 1) k k 0 x).re = (pairInt (y + 1) (y + 1) k k 0).re :=
      integral_re (integrable_pairFn (by positivity) (by positivity) hab 0)
    rw [h2, pairInt_real hk (by positivity) (by positivity), ofReal_re,
      show y + 1 + (y + 1) = 2 * y + 2 by ring]
    ring

/-- **The inner products of `F_0` with its dilations**: for `k > 1`,
`⟨U_{e^u} F_0, F_0⟩ = 2^{2-k} π/(k-1) · (2cosh(u/2))^{-k}`. -/
theorem ipD_dil_lowF {k : ℝ} (hk : 1 < k) (u : ℝ) :
    ipD k (dil k (Real.exp u) (lowF k)) (lowF k) =
      ((2 ^ (2 - k) * Real.pi / (k - 1) * ptFun k u : ℝ) : ℂ) := by
  set r := Real.exp u with hr
  have hr0 : 0 < r := Real.exp_pos u
  have hab : 1 < ((k : ℂ) + k).re := by rw [add_re, ofReal_re]; linarith
  have hint := integrable_ipD (dil_inD hr0 (lowF_inD hk)).1 (lowF_inD hk)
  rw [IntegrableOn, volume_uhp] at hint
  rw [ipD, volume_uhp, integral_prod_symm _ hint]
  have h1 : ∀ y ∈ Ioi (0 : ℝ), ∫ x : ℝ, dil k r (lowF k) (pt (x, y)) *
      conj (lowF k (pt (x, y))) * (((x, y) : ℝ × ℝ).2 ^ (k - 2) : ℝ) =
      ((r ^ (k / 2) * r ^ (-k) * (2 * Real.pi * Real.Gamma (2 * k - 1) / Real.Gamma k ^ 2) *
        (y ^ (k - 2) * (2 * y + (1 + r⁻¹)) ^ (1 - 2 * k)) : ℝ) : ℂ) := by
    intro y hy
    have hy : 0 < y := hy
    have h2 : ∀ x : ℝ, dil k r (lowF k) (pt (x, y)) * conj (lowF k (pt (x, y))) *
        (((x, y) : ℝ × ℝ).2 ^ (k - 2) : ℝ) =
        ((r ^ (k / 2) * r ^ (-k) * y ^ (k - 2) : ℝ) : ℂ) *
          pairFn (y + 1) (y + r⁻¹) k k 0 x := by
      intro x
      have h := lowF_mul_conj k hr0 (p := (x, y)) hy
      simp only at h ⊢
      rw [dil, mul_assoc ((r ^ (k / 2) : ℝ) : ℂ), h]
      push_cast; ring
    rw [integral_congr_ae (.of_forall h2), integral_const_mul]
    have h3 := pairInt_real hk (A := y + 1) (B := y + r⁻¹) (by positivity) (by positivity)
    rw [pairInt] at h3
    rw [h3, ← ofReal_mul, show y + 1 + (y + r⁻¹) = 2 * y + (1 + r⁻¹) by ring]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_complex_ofReal, integral_const_mul,
    (integral_radial hk (by positivity)).2]
  congr 1
  have g1 : Real.Gamma k = (k - 1) * Real.Gamma (k - 1) := by
    have := Real.Gamma_add_one (s := k - 1) (by linarith)
    rwa [sub_add_cancel] at this
  have g2 : 0 < Real.Gamma (k - 1) := Real.Gamma_pos_of_pos (by linarith)
  have g3 : 0 < Real.Gamma (2 * k - 1) := Real.Gamma_pos_of_pos (by linarith)
  have g4 : k - 1 ≠ 0 := by linarith
  have e1 : r ^ (k / 2) * r ^ (-k) * (1 + r⁻¹) ^ (-k) = ptFun k u := by
    have h4 : r ^ (k / 2) * r ^ (-k) = (r ^ (1 / 2 : ℝ)) ^ (-k) := by
      rw [← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]; congr 1; ring
    rw [h4, ← Real.mul_rpow (Real.rpow_nonneg hr0.le _) (by positivity), ptFun]
    congr 1
    rw [hr, ← Real.exp_mul, ← Real.exp_neg, Real.cosh_eq, mul_add, ← Real.exp_add]
    rw [show u * (1 / 2) + -u = -(u / 2) by ring, show u * (1 / 2) = u / 2 by ring]
    ring
  have e2 : (2 : ℝ) ^ (2 - k) = 2 * 2 ^ (1 - k) := by
    rw [show 2 - k = 1 + (1 - k) by ring, Real.rpow_add two_pos, Real.rpow_one]
  rw [← e1, e2, g1]
  generalize Real.Gamma (2 * k - 1) = G at g3 ⊢
  field_simp

/-- The norm of the lowest-weight vector: `⟨F_0, F_0⟩ = 4^{1-k} π/(k-1)`. -/
theorem ipD_lowF {k : ℝ} (hk : 1 < k) :
    ipD k (lowF k) (lowF k) = ((4 ^ (1 - k) * Real.pi / (k - 1) : ℝ) : ℂ) := by
  have h := ipD_dil_lowF hk 0
  have h1 : dil k (Real.exp 0) (lowF k) = lowF k := by
    funext z; simp [dil]
  rw [h1] at h
  rw [h]
  congr 1
  have e : (2 : ℝ) ^ (2 - k) * 2 ^ (-k) = 4 ^ (1 - k) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_add two_pos]
    congr 1; ring
  rw [ptFun, zero_div, Real.cosh_zero, mul_one, ← e]
  ring

/-- **Theorem 5.9, the first equality**: for `k > 1`,
`⟨U_{e^u} F_0, F_0⟩ / ⟨F_0, F_0⟩ = (cosh(u/2))^{-k}`. -/
theorem matrix_coefficient {k : ℝ} (hk : 1 < k) (u : ℝ) :
    ipD k (dil k (Real.exp u) (lowF k)) (lowF k) / ipD k (lowF k) (lowF k) =
      ((Real.cosh (u / 2) ^ (-k) : ℝ) : ℂ) := by
  have h1 : k - 1 ≠ 0 := by linarith
  have e : (2 : ℝ) ^ (2 - k) * 2 ^ (-k) = 4 ^ (1 - k) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_add two_pos]
    congr 1; ring
  have h4 : (0 : ℝ) < 4 ^ (1 - k) := by positivity
  rw [ipD_dil_lowF hk, ipD_lowF hk, ← ofReal_div, ptFun,
    Real.mul_rpow two_pos.le (Real.cosh_pos _).le]
  congr 1
  rw [div_eq_iff (by have := Real.pi_pos; positivity), ← e]
  ring

/-- **Theorem 5.9, the second equality**:
`(cosh(u/2))^{-k} = (2^k/2π) ∫ a_k(ξ) e^{iξu} dξ`, for `k > 0`. -/
theorem cosh_eq_integral {k : ℝ} (hk : 0 < k) (u : ℝ) :
    ((Real.cosh (u / 2) ^ (-k) : ℝ) : ℂ) =
      ((2 ^ k : ℝ) : ℂ) / (2 * Real.pi) * ∫ ξ : ℝ, (symb k ξ : ℂ) * exp (ξ * u * I) := by
  have h : Real.cosh (u / 2) ^ (-k) = 2 ^ k * ptFun k u := by
    rw [ptFun, Real.mul_rpow two_pos.le (Real.cosh_pos _).le, ← mul_assoc, ← Real.rpow_add two_pos,
      add_neg_cancel, Real.rpow_zero, one_mul]
  rw [h, ofReal_mul, ptFun_eq_integral hk]
  ring

/-- **Theorem 5.9, the spectral density**: `a_k(ξ) dξ` is, up to the constant
`2^{1-k}/(k-1)`, the spectral density of the dilations `e^u ↦ U_{e^u}` on `F_0`:
`⟨U_{e^u} F_0, F_0⟩ = 2^{1-k}/(k-1) ∫ a_k(ξ) e^{iξu} dξ`. -/
theorem spectral_density {k : ℝ} (hk : 1 < k) (u : ℝ) :
    ipD k (dil k (Real.exp u) (lowF k)) (lowF k) =
      ((2 ^ (1 - k) / (k - 1) : ℝ) : ℂ) * ∫ ξ : ℝ, (symb k ξ : ℂ) * exp (ξ * u * I) := by
  have e2 : (2 : ℝ) ^ (2 - k) = 2 * 2 ^ (1 - k) := by
    rw [show 2 - k = 1 + (1 - k) by ring, Real.rpow_add two_pos, Real.rpow_one]
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [ipD_dil_lowF hk, ofReal_mul, ptFun_eq_integral (by linarith), e2]
  generalize (∫ ξ : ℝ, (symb k ξ : ℂ) * exp (ξ * u * I)) = J
  push_cast
  field_simp

/-- **Theorem 5.9, the last statement**: for different weights `k, k' > 0` the symbols `a_k` and
`a_{k'}` are not proportional. The paper compares them for `|ξ| → ∞` by Stirling's formula. Here
the inverse transforms are compared: proportional symbols would give proportional powers of
`cosh(u/2)`. -/
theorem symb_not_proportional {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') (hne : k ≠ k') :
    ¬ ∃ C : ℝ, ∀ ξ, symb k ξ = C * symb k' ξ := by
  rintro ⟨C, hC⟩
  have h1 : ∀ u : ℝ, ptFun k u = C * ptFun k' u := by
    intro u
    have h2 : (ptFun k u : ℂ) = ((C * ptFun k' u : ℝ) : ℂ) := by
      have h3 : ∫ ξ : ℝ, (symb k ξ : ℂ) * exp (ξ * u * I) =
          C * ∫ ξ : ℝ, (symb k' ξ : ℂ) * exp (ξ * u * I) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ξ => ?_)
        simp only
        rw [hC]; push_cast; ring
      rw [ofReal_mul, ptFun_eq_integral hk, ptFun_eq_integral hk', h3]
      ring
    exact_mod_cast h2
  have h2 := h1 0
  have h3 := h1 2
  simp only [ptFun, zero_div, Real.cosh_zero, mul_one] at h2 h3
  rw [div_self two_ne_zero, Real.mul_rpow two_pos.le (Real.cosh_pos _).le,
    Real.mul_rpow two_pos.le (Real.cosh_pos _).le, h2] at h3
  have hC0 : C * 2 ^ (-k') ≠ 0 := by
    rw [← h2]; positivity
  have h4 : Real.cosh 1 ^ (-k) = Real.cosh 1 ^ (-k') :=
    mul_left_cancel₀ hC0 (by linear_combination h3)
  have h5 := (Real.rpow_right_inj (Real.cosh_pos 1) (Real.one_lt_cosh.2 one_ne_zero).ne').1 h4
  exact hne (neg_injective h5)

end ThreeModels
