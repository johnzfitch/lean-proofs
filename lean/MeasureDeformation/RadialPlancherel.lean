/-
"The Measure Deformation Bridge", Sections 1.1 and 1.2: `ξ tanh(πξ) = π⁻¹ |c(ξ)|^{-2}` is the
Plancherel density of `SL(2,ℝ)/SO(2)`. This file proves the Plancherel formula for functions that
depend only on the distance from `i`,

  `∫ |f(cosh d(z, i))|² dμ(z) = (1/4π) ∫ |(𝒮f)(ξ)|² ξ tanh(πξ) dξ`,

with `(𝒮f)(ξ) = ∫ f(cosh d(z, i)) y^{1/2+iξ} dμ(z)` and `μ = dx dy/y²`. The inversion formula is in
`MehlerFock.lean`.

Proof. Let `F(t) = (𝒜f)(cosh t)`, and `G` the same for `g`. The inversion of the Abel transform is
`f(c) = -(1/√2π) ∫_{cosh t > c} F'(t) (cosh t - c)^{-1/2} dt`, and

  `∫_1^{min} dc/√((cosh t - c)(cosh s - c)) = ℓ(t - s) - ℓ(t + s)`,  `ℓ(u) = -log tanh(|u|/4)`,

so that `2π ∫_1^∞ f g dc = (1/2π) ∬ F'(t) G'(s) ℓ(t - s) dt ds`. The Fourier transform of `ℓ` is
`π tanh(πξ)/ξ`, by the series `ℓ(u) = ∑ e^{-(n+½)|u|}/(n+½)`, and those of `F'`, `G'` are
`-iξ 𝒮f`, `-iξ 𝒮g`. The product of the three gives the density.
-/
import MeasureDeformation.MehlerFock
import ShadowTokens.LogTanh
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Arcosh

namespace MeasureDeformation

open MeasureTheory Filter Topology Set
open scoped ContDiff UpperHalfPlane

variable {f g : ℝ → ℂ}

/-! ### Integrals of even functions -/

lemma integrable_comp_abs {h : ℝ → ℂ} (hf : IntegrableOn h (Ioi 0)) :
    Integrable fun x => h |x| := by
  have h1 : IntegrableOn (fun x => h |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx => by simp only [abs_of_pos (mem_Ioi.1 hx)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun x ↦ h |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h1
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

lemma integral_comp_abs' {h : ℝ → ℂ} (hf : IntegrableOn h (Ioi 0)) :
    ∫ x, h |x| = 2 * ∫ x in Ioi (0 : ℝ), h x := by
  have h1 := integrable_comp_abs hf
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) h1, compl_Ioi, two_mul]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      simp only [abs_of_pos (mem_Ioi.1 hx)]
  · rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      simp only [abs_neg, abs_of_pos (mem_Ioi.1 hx)]

/-! ### The inversion of the Abel transform with the kernel `(cosh t - c)^{-1/2}` -/

/-- The kernel `(cosh t - c)^{-1/2}`; it is `0` when `cosh t ≤ c`. -/
noncomputable def invSqrt (c t : ℝ) : ℝ := (√(Real.cosh t - c))⁻¹

lemma invSqrt_nonneg (c t : ℝ) : 0 ≤ invSqrt c t := inv_nonneg.2 (Real.sqrt_nonneg _)

lemma invSqrt_abs (c t : ℝ) : invSqrt c |t| = invSqrt c t := by
  rw [invSqrt, Real.cosh_abs, invSqrt]

lemma invSqrt_eq_zero {c t : ℝ} (h : Real.cosh t ≤ c) : invSqrt c t = 0 := by
  rw [invSqrt, Real.sqrt_eq_zero_of_nonpos (by linarith), inv_zero]

/-- The substitution `x = √(2(cosh t - c))`. -/
lemma integral_subst {c : ℝ} (hc : 1 ≤ c) (φ : ℝ → ℂ) :
    ∫ x in Ioi (0 : ℝ), φ (c + x ^ 2 / 2) = ∫ t in Ioi (0 : ℝ),
      ((√2)⁻¹ * (Real.sinh t * invSqrt c t) : ℝ) • φ (Real.cosh t) ∧
    (IntegrableOn (fun x => φ (c + x ^ 2 / 2)) (Ioi 0) → IntegrableOn
      (fun t => ((√2)⁻¹ * (Real.sinh t * invSqrt c t) : ℝ) • φ (Real.cosh t)) (Ioi 0)) := by
  set s : Set ℝ := {t | 0 < t ∧ c < Real.cosh t} with hs
  have hsm : MeasurableSet s := (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_const Real.measurable_cosh)
  set h : ℝ → ℝ := fun t => √2 * √(Real.cosh t - c) with hh
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : ∀ t ∈ s, c + h t ^ 2 / 2 = Real.cosh t := fun t ht => by
    rw [hh, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt (by linarith [ht.2])]; ring
  have hd : ∀ t ∈ s, HasDerivWithinAt h ((√2)⁻¹ * (Real.sinh t * invSqrt c t)) s t :=
    fun t ht => by
      have h3 : Real.cosh t - c ≠ 0 := by linarith [ht.2]
      refine ((((Real.hasDerivAt_cosh t).sub_const c).sqrt h3).const_mul √2
        |>.congr_deriv ?_).hasDerivWithinAt
      have h4 : √(Real.cosh t - c) ≠ 0 := (Real.sqrt_pos.2 (by linarith [ht.2])).ne'
      rw [invSqrt]
      field_simp
      rw [Real.sq_sqrt two_pos.le, mul_comm]
  have hi : InjOn h s := fun t ht t' ht' e => by
    have h3 := hsq t ht
    rw [e, hsq t' ht'] at h3
    exact (Real.cosh_strictMonoOn.injOn (mem_Ici.2 ht'.1.le) (mem_Ici.2 ht.1.le) h3).symm
  have him : h '' s = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mul_pos h2 (Real.sqrt_pos.2 (by linarith [ht.2]))
    · intro hx
      have hx : 0 < x := hx
      have h3 : 1 < c + x ^ 2 / 2 := by nlinarith [sq_pos_of_pos hx]
      have h4 := Real.cosh_arcosh h3.le
      refine ⟨Real.arcosh (c + x ^ 2 / 2), ⟨Real.arcosh_pos h3, ?_⟩, ?_⟩
      · rw [h4]; linarith [sq_pos_of_pos hx]
      · simp only [hh]
        rw [h4, ← Real.sqrt_mul two_pos.le, show 2 * (c + x ^ 2 / 2 - c) = x ^ 2 by ring,
          Real.sqrt_sq hx.le]
  have hz : ∀ t ∈ Ioi (0 : ℝ) \ s,
      ((√2)⁻¹ * (Real.sinh t * invSqrt c t) : ℝ) • φ (Real.cosh t) = 0 := fun t ht => by
    have h3 : Real.cosh t ≤ c := le_of_not_gt fun h => ht.2 ⟨ht.1, h⟩
    rw [invSqrt_eq_zero h3, mul_zero, mul_zero, zero_smul]
  have hsub : s ⊆ Ioi 0 := fun t ht => ht.1
  have hab : ∀ t ∈ s, |(√2)⁻¹ * (Real.sinh t * invSqrt c t)| • φ (c + h t ^ 2 / 2) =
      ((√2)⁻¹ * (Real.sinh t * invSqrt c t) : ℝ) • φ (Real.cosh t) := fun t ht => by
    rw [hsq t ht, abs_of_nonneg (mul_nonneg (inv_nonneg.2 h2.le)
      (mul_nonneg (Real.sinh_nonneg_iff.2 ht.1.le) (invSqrt_nonneg _ _)))]
  constructor
  · rw [← him, integral_image_eq_integral_abs_deriv_smul hsm hd hi,
      setIntegral_congr_fun hsm hab, him]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hz).symm
  · intro h3
    rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul hsm hd hi] at h3
    exact (h3.congr_fun hab hsm).of_forall_sdiff_eq_zero measurableSet_Ioi hz

/-- `f(c) = -(1/(2√2 π)) ∫ F'(|t|) (cosh t - c)^{-1/2} dt` for `c ≥ 1`, where
`F(t) = (𝒜f)(cosh t)`. -/
lemma eq_integral_invSqrt (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {c : ℝ} (h1 : 1 ≤ c) :
    ∫ t : ℝ, deriv (abelF f) |t| * (invSqrt c t : ℂ) = -(2 * √2 * Real.pi : ℝ) * f c := by
  have h2 := abel_inversion (hf.of_le (by simp)) hc c
  have h3 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have h4 : Continuous fun x : ℝ => abelTr (deriv f) (c + x ^ 2 / 2) :=
    (continuous_abelTr h3.continuous hc.deriv).comp (by fun_prop)
  have h5 : IntegrableOn (fun x : ℝ => abelTr (deriv f) (c + x ^ 2 / 2)) (Ioi 0) := by
    obtain ⟨B, -, hB⟩ := exists_zero_of_le hc.deriv
    refine (h4.integrable_of_hasCompactSupport (.intro
      (isCompact_Icc (a := -(|B - c| + 1)) (b := |B - c| + 1)) fun x hx =>
        abelTr_eq_zero hB ?_)).integrableOn
    exact sq_large (lt_of_not_ge fun h => hx (abs_le.1 h))
  have h6 := integral_comp_abs' h5
  simp only [sq_abs] at h6
  obtain ⟨h7, h8⟩ := integral_subst h1 (abelTr (deriv f))
  replace h8 := h8 h5
  have h9 : ∀ t : ℝ, ((√2)⁻¹ * (Real.sinh t * invSqrt c t) : ℝ) • abelTr (deriv f) (Real.cosh t) =
      ((√2)⁻¹ : ℂ) * (deriv (abelF f) t * (invSqrt c t : ℂ)) := fun t => by
    rw [deriv_abelF hf hc, Complex.real_smul]; push_cast; ring
  simp_rw [h9] at h7 h8
  have h2' : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h10 : IntegrableOn (fun t => deriv (abelF f) t * (invSqrt c t : ℂ)) (Ioi 0) := by
    refine (h8.const_mul (√2 : ℂ)).congr (.of_forall fun t => ?_)
    simp only
    rw [← mul_assoc, mul_inv_cancel₀ h2', one_mul]
  have h11 := integral_comp_abs' h10
  simp only [invSqrt_abs] at h11
  rw [integral_const_mul] at h7
  rw [h11]
  rw [h6, h7] at h2
  have h12 : (√2 : ℂ) * (√2 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ h2'
  push_cast
  linear_combination (√2 : ℂ) * h2 - 2 * (∫ t in Ioi (0 : ℝ),
    deriv (abelF f) t * (invSqrt c t : ℂ)) * h12

/-! ### The kernel `ℓ(t - s) - ℓ(t + s)` -/

/-- `ℓ(u) = -log tanh(|u|/4)`. -/
noncomputable def ell (u : ℝ) : ℝ := ShadowTokens.logTanh (|u| / 2)

lemma ell_neg (u : ℝ) : ell (-u) = ell u := by rw [ell, abs_neg, ell]

lemma measurable_ell : Measurable ell :=
  ShadowTokens.measurable_logTanh.comp (by fun_prop)

lemma ell_eq {u : ℝ} (hu : u ≠ 0) : ell u = -Real.log (Real.tanh (|u| / 4)) := by
  rw [ell, ShadowTokens.logTanh_eq (by positivity)]; ring_nf

lemma integrableOn_logTanh_half :
    IntegrableOn (fun u : ℝ => ShadowTokens.logTanh (u / 2)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_right_iff ShadowTokens.logTanh 0 (a := 1 / 2)
    (by norm_num)).2 (by rw [zero_mul]; exact ShadowTokens.integrableOn_logTanh)
  simpa only [mul_one_div] using h

lemma integrable_ell : Integrable fun u => (ell u : ℂ) :=
  integrable_comp_abs (h := fun u => (ShadowTokens.logTanh (u / 2) : ℂ))
    integrableOn_logTanh_half.ofReal

/-- `∫_1^a dc/√((a-c)(b-c)) = 2 log(√(a-1) + √(b-1)) - log(b - a)` for `1 < a < b`. -/
lemma integral_two_sqrt {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    IntegrableOn (fun c => (√(a - c))⁻¹ * (√(b - c))⁻¹) (Ioi 1) ∧
    ∫ c in Ioi 1, (√(a - c))⁻¹ * (√(b - c))⁻¹ =
      2 * Real.log (√(a - 1) + √(b - 1)) - Real.log (b - a) := by
  set H : ℝ → ℝ := fun c => -(2 * Real.log (√(a - c) + √(b - c))) with hH
  have hpos : ∀ c ∈ Icc 1 a, 0 < √(a - c) + √(b - c) := fun c hc =>
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 (by linarith [hc.2]))
  have hcont : ContinuousOn H (Icc 1 a) :=
    ((ContinuousOn.log (by fun_prop) fun c hc => (hpos c hc).ne').const_mul 2).neg
  have hd : ∀ c ∈ Ioo 1 a, HasDerivAt H ((√(a - c))⁻¹ * (√(b - c))⁻¹) c := fun c hc => by
    have h1 : 0 < a - c := by linarith [hc.2]
    have h2 : 0 < b - c := by linarith
    have h3 := ((hasDerivAt_id c).const_sub a).sqrt h1.ne'
    have h4 := ((hasDerivAt_id c).const_sub b).sqrt h2.ne'
    refine (((h3.add h4).log (hpos c ⟨hc.1.le, hc.2.le⟩).ne').const_mul 2).neg.congr_deriv ?_
    have h5 := Real.sqrt_pos.2 h1
    have h6 := Real.sqrt_pos.2 h2
    simp only [id, Pi.add_apply]
    have h7 : √(a - c) + √(b - c) ≠ 0 := by positivity
    field_simp
    ring
  have hi : IntegrableOn (fun c => (√(a - c))⁻¹ * (√(b - c))⁻¹) (Ioc 1 a) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hd fun c _ => by positivity
  have hz : ∀ c ∈ Ioi 1 \ Ioc 1 a, (√(a - c))⁻¹ * (√(b - c))⁻¹ = 0 := fun c hc => by
    have h1 : a < c := lt_of_not_ge fun h => hc.2 ⟨hc.1, h⟩
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith), inv_zero, zero_mul]
  refine ⟨hi.of_forall_sdiff_eq_zero measurableSet_Ioi hz, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hz,
    ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      ha.le hcont hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2 hi)]
  simp only [hH]
  rw [sub_self, Real.sqrt_zero, zero_add, Real.log_sqrt (by linarith)]
  ring

lemma sqrt_cosh_sub_one {t : ℝ} (ht : 0 ≤ t) :
    √(Real.cosh t - 1) = √2 * Real.sinh (t / 2) := by
  have h : Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
    rw [← one_add_two_sinh t]; ring
  rw [h, Real.sqrt_mul two_pos.le, Real.sqrt_sq (Real.sinh_nonneg_iff.2 (by linarith))]

/-- The value of the last integral at `a = cosh s`, `b = cosh t`. -/
lemma log_eq_ell {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    2 * Real.log (√(Real.cosh s - 1) + √(Real.cosh t - 1)) - Real.log (Real.cosh t - Real.cosh s) =
      ell (t - s) - ell (t + s) := by
  have ht := hs.trans hst
  set p := (t + s) / 4 with hp
  set q := (t - s) / 4 with hq
  have hp0 : 0 < p := by rw [hp]; linarith
  have hq0 : 0 < q := by rw [hq]; linarith
  have h1 : Real.sinh (t / 2) = Real.sinh p * Real.cosh q + Real.cosh p * Real.sinh q := by
    rw [← Real.sinh_add]; congr 1; rw [hp, hq]; ring
  have h2 : Real.sinh (s / 2) = Real.sinh p * Real.cosh q - Real.cosh p * Real.sinh q := by
    rw [← Real.sinh_sub]; congr 1; rw [hp, hq]; ring
  have hsp := Real.sinh_pos_iff.2 hp0
  have hsq := Real.sinh_pos_iff.2 hq0
  have hcp := Real.cosh_pos p
  have hcq := Real.cosh_pos q
  have h3 : √(Real.cosh s - 1) + √(Real.cosh t - 1) = √2 * (2 * (Real.sinh p * Real.cosh q)) := by
    rw [sqrt_cosh_sub_one hs.le, sqrt_cosh_sub_one ht.le, h1, h2]; ring
  have h4 : Real.cosh t - Real.cosh s =
      2 * (2 * (Real.sinh p * Real.cosh q)) * (2 * (Real.cosh p * Real.sinh q)) := by
    rw [← one_add_two_sinh t, ← one_add_two_sinh s, h1, h2]; ring
  have h5 : ell (t - s) = Real.log (Real.cosh q) - Real.log (Real.sinh q) := by
    rw [ell_eq (by linarith), abs_of_pos (by linarith), Real.tanh_eq_sinh_div_cosh,
      Real.log_div hsq.ne' hcq.ne']; ring
  have h6 : ell (t + s) = Real.log (Real.cosh p) - Real.log (Real.sinh p) := by
    rw [ell_eq (by linarith), abs_of_pos (by linarith), Real.tanh_eq_sinh_div_cosh,
      Real.log_div hsp.ne' hcp.ne']; ring
  have h7 : ∀ {x y : ℝ}, 0 < x → 0 < y → Real.log (x * y) = Real.log x + Real.log y :=
    fun hx hy => Real.log_mul hx.ne' hy.ne'
  have h2p : (0 : ℝ) < 2 := two_pos
  have h8 := mul_pos hsp hcq
  have h9 := mul_pos hcp hsq
  rw [h3, h4, h5, h6, h7 (Real.sqrt_pos.2 h2p) (mul_pos h2p h8),
    h7 (mul_pos h2p (mul_pos h2p h8)) (mul_pos h2p h9), h7 h2p (mul_pos h2p h8), h7 h2p h8,
    h7 h2p h9, h7 hsp hcq, h7 hcp hsq, Real.log_sqrt h2p.le]
  ring

/-- `∫_1^∞ (cosh t - c)^{-1/2} (cosh s - c)^{-1/2} dc = ℓ(|t| - |s|) - ℓ(|t| + |s|)`. -/
lemma integral_invSqrt_mul {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) (hts : |t| ≠ |s|) :
    IntegrableOn (fun c => invSqrt c t * invSqrt c s) (Ioi 1) ∧
    ∫ c in Ioi 1, invSqrt c t * invSqrt c s = ell (|t| - |s|) - ell (|t| + |s|) := by
  have key : ∀ x y : ℝ, 0 < x → x < y →
      IntegrableOn (fun c => invSqrt c x * invSqrt c y) (Ioi 1) ∧
      ∫ c in Ioi 1, invSqrt c x * invSqrt c y = ell (y - x) - ell (y + x) := fun x y hx hxy => by
    have hy := hx.trans hxy
    have h1 := integral_two_sqrt (Real.one_lt_cosh.2 hx.ne') (b := Real.cosh y)
      (Real.cosh_lt_cosh.2 (by rwa [abs_of_pos hx, abs_of_pos hy]))
    rwa [log_eq_ell hx hxy] at h1
  simp_rw [← invSqrt_abs _ t, ← invSqrt_abs _ s]
  rcases lt_or_gt_of_ne hts with h | h
  · obtain ⟨h1, h2⟩ := key _ _ (abs_pos.2 ht) h
    refine ⟨h1, ?_⟩
    rw [h2, ← ell_neg, neg_sub, add_comm]
  · obtain ⟨h1, h2⟩ := key _ _ (abs_pos.2 hs) h
    simp_rw [mul_comm (invSqrt _ |t|)]
    exact ⟨h1, h2⟩

/-! ### The product formula -/

lemma deriv_abelF_neg (f : ℝ → ℂ) (t : ℝ) : deriv (abelF f) (-t) = -deriv (abelF f) t := by
  have h : (fun x => abelF f (-x)) = abelF f := funext fun x => abelF_neg f x
  have h1 := deriv_comp_neg (abelF f) (-t)
  rw [h, neg_neg] at h1
  exact h1

/-- `a(t) b(s) ℓ(t - s)` is integrable on the plane. -/
lemma integrable_ell_sub {a b : ℝ → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : Integrable b) :
    Integrable (fun p : ℝ × ℝ => a p.1 * (b p.2 * (ell (p.1 - p.2) : ℂ)))
      ((volume : Measure ℝ).prod volume) := by
  obtain ⟨M, hM⟩ := ha.bounded_above_of_compact_support hac
  exact (hb.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) integrable_ell).bdd_mul
    (ha.comp continuous_fst).aestronglyMeasurable (.of_forall fun p => hM p.1)

/-- The sum of the terms `ℓ(t + s)` is minus that of the terms `ℓ(t - s)` for odd `b`. -/
lemma integral_ell_add {a b : ℝ → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : Integrable b) (hodd : ∀ s, b (-s) = -b s) :
    Integrable (fun p : ℝ × ℝ => a p.1 * (b p.2 * (ell (p.1 + p.2) : ℂ)))
      ((volume : Measure ℝ).prod volume) ∧
    ∫ p : ℝ × ℝ, a p.1 * (b p.2 * (ell (p.1 + p.2) : ℂ)) ∂((volume : Measure ℝ).prod volume) =
      -∫ p : ℝ × ℝ, a p.1 * (b p.2 * (ell (p.1 - p.2) : ℂ))
        ∂((volume : Measure ℝ).prod volume) := by
  have hp : MeasurePreserving (Prod.map id fun s : ℝ => -s)
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have he : MeasurableEmbedding (Prod.map id fun s : ℝ => -s : ℝ × ℝ → ℝ × ℝ) :=
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)).measurableEmbedding
  have h1 : ∀ p : ℝ × ℝ, (fun p : ℝ × ℝ => a p.1 * (b p.2 * (ell (p.1 - p.2) : ℂ)))
      (Prod.map id (fun s : ℝ => -s) p) = -(a p.1 * (b p.2 * (ell (p.1 + p.2) : ℂ))) := fun p => by
    simp only [Prod.map_fst, Prod.map_snd, id, hodd, sub_neg_eq_add]; ring
  constructor
  · have h2 := (hp.integrable_comp_emb he).2 (integrable_ell_sub ha hac hb)
    refine h2.neg.congr (.of_forall fun p => ?_)
    have := h1 p
    simp only [Pi.neg_apply, Function.comp] at this ⊢
    rw [this, neg_neg]
  · have h2 := hp.integral_comp he fun p : ℝ × ℝ => a p.1 * (b p.2 * (ell (p.1 - p.2) : ℂ))
    simp_rw [h1] at h2
    rw [integral_neg] at h2
    rw [← h2, neg_neg]

lemma ae_generic : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ |p.1| ≠ |p.2| := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ |p.1| ≠ |p.2|} := by
    refine (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      ((measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl)
  refine (Measure.ae_prod_iff_ae_ae h1).2 ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)),
    compl_mem_ae_iff.2 (measure_singleton t), compl_mem_ae_iff.2 (measure_singleton (-t))]
    with s hs h2 h3
  refine ⟨ht, hs, fun h => ?_⟩
  rcases abs_eq_abs.1 h with h | h
  · exact h2 h.symm
  · exact h3 (by rw [h, neg_neg]; rfl)

/-- `2π ∫_1^∞ f g dc = (1/2π) ∬ F'(t) G'(s) ℓ(t - s) dt ds`. -/
theorem integral_mul_eq (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g)
    (hd : HasCompactSupport g) :
    (4 * Real.pi ^ 2 : ℂ) * ∫ c in Ioi (1 : ℝ), f c * g c =
      ∫ p : ℝ × ℝ, deriv (abelF f) p.1 * (deriv (abelF g) p.2 * (ell (p.1 - p.2) : ℂ))
        ∂((volume : Measure ℝ).prod volume) := by
  set F := deriv (abelF f) with hF
  set G := deriv (abelF g) with hG
  have hFc : Continuous F := (contDiff_abelF hf hc).continuous_deriv (by simp)
  have hGc : Continuous G := (contDiff_abelF hg hd).continuous_deriv (by simp)
  have hFs : HasCompactSupport F := (hasCompactSupport_abelTr_cosh hc).deriv
  have hGs : HasCompactSupport G := (hasCompactSupport_abelTr_cosh hd).deriv
  have hGi := hGc.integrable_of_hasCompactSupport (μ := volume) hGs
  have h1 := integrable_ell_sub hFc hFs hGi
  obtain ⟨h2, h3⟩ := integral_ell_add hFc hFs hGi (deriv_abelF_neg g)
  set Ψ : ℝ × ℝ → ℂ := fun p => F p.1 * (G p.2 * (ell (p.1 - p.2) : ℂ)) -
    F p.1 * (G p.2 * (ell (p.1 + p.2) : ℂ)) with hΨ
  have hΨi : Integrable Ψ ((volume : Measure ℝ).prod volume) := h1.sub h2
  have hsign : ∀ p : ℝ × ℝ, F |p.1| * G |p.2| *
      ((ell (|p.1| - |p.2|) - ell (|p.1| + |p.2|) : ℝ) : ℂ) = Ψ p := fun ⟨t, s⟩ => by
    have hF' : F (-t) = -F t := deriv_abelF_neg f t
    have hG' : G (-s) = -G s := deriv_abelF_neg g s
    simp only [hΨ]
    rcases abs_choice t with h | h <;> rcases abs_choice s with h' | h' <;> rw [h, h']
    · push_cast; ring
    · rw [hG', sub_neg_eq_add, ← sub_eq_add_neg]; push_cast; ring
    · rw [hF', ← ell_neg (-t - s), ← ell_neg (-t + s), show -(-t - s) = t + s by ring,
        show -(-t + s) = t - s by ring]; push_cast; ring
    · rw [hF', hG', ← ell_neg (-t - -s), ← ell_neg (-t + -s), show -(-t - -s) = t - s by ring,
        show -(-t + -s) = t + s by ring]; push_cast; ring
  set Φ : (ℝ × ℝ) × ℝ → ℂ := fun q => F |q.1.1| * G |q.1.2| *
    ((invSqrt q.2 q.1.1 * invSqrt q.2 q.1.2 : ℝ) : ℂ) with hΦ
  have hmeas : AEStronglyMeasurable Φ
      (((volume : Measure ℝ).prod volume).prod (volume.restrict (Ioi 1))) := by
    refine Measurable.aestronglyMeasurable ?_
    refine ((hFc.measurable.comp (by fun_prop)).mul (hGc.measurable.comp (by fun_prop))).mul ?_
    unfold invSqrt
    fun_prop
  have hint : Integrable Φ
      (((volume : Measure ℝ).prod volume).prod (volume.restrict (Ioi 1))) := by
    refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
    · filter_upwards [ae_generic] with p hp
      exact (integral_invSqrt_mul hp.1 hp.2.1 hp.2.2).1.ofReal.const_mul (F |p.1| * G |p.2|)
    · refine hΨi.norm.congr ?_
      filter_upwards [ae_generic] with p hp
      have h4 := (integral_invSqrt_mul hp.1 hp.2.1 hp.2.2).2
      have h5 : 0 ≤ ell (|p.1| - |p.2|) - ell (|p.1| + |p.2|) := by
        rw [← h4]
        exact integral_nonneg fun c => mul_nonneg (invSqrt_nonneg _ _) (invSqrt_nonneg _ _)
      rw [← hsign, norm_mul, Complex.norm_real, Real.norm_of_nonneg h5, ← h4, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun c => ?_)
      simp only [hΦ]
      rw [norm_mul (F |p.1| * G |p.2|), Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (invSqrt_nonneg _ _) (invSqrt_nonneg _ _))]
  have hswap := integral_integral_swap (f := fun p c => Φ (p, c)) hint
  have hL : ∫ p : ℝ × ℝ, (∫ c in Ioi (1 : ℝ), Φ (p, c)) ∂((volume : Measure ℝ).prod volume) =
      2 * ∫ p : ℝ × ℝ, F p.1 * (G p.2 * (ell (p.1 - p.2) : ℂ))
        ∂((volume : Measure ℝ).prod volume) := by
    have h4 : ∫ p : ℝ × ℝ, Ψ p ∂((volume : Measure ℝ).prod volume) = 2 * ∫ p : ℝ × ℝ,
        F p.1 * (G p.2 * (ell (p.1 - p.2) : ℂ)) ∂((volume : Measure ℝ).prod volume) := by
      rw [hΨ, integral_sub h1 h2, h3]; ring
    rw [← h4]
    refine integral_congr_ae ?_
    filter_upwards [ae_generic] with p hp
    rw [← hsign, ← (integral_invSqrt_mul hp.1 hp.2.1 hp.2.2).2]
    simp only [hΦ]
    rw [integral_const_mul, integral_complex_ofReal]
  have hR : ∫ c in Ioi (1 : ℝ), ∫ p : ℝ × ℝ, Φ (p, c) ∂((volume : Measure ℝ).prod volume) =
      (8 * Real.pi ^ 2 : ℂ) * ∫ c in Ioi (1 : ℝ), f c * g c := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun c hc' => ?_
    have hc1 : 1 ≤ c := (mem_Ioi.1 hc').le
    have h4 : ∀ p : ℝ × ℝ, Φ (p, c) =
        (F |p.1| * (invSqrt c p.1 : ℂ)) * (G |p.2| * (invSqrt c p.2 : ℂ)) := fun p => by
      simp only [hΦ]; push_cast; ring
    simp_rw [h4]
    rw [integral_prod_mul (fun t => F |t| * (invSqrt c t : ℂ))
      (fun s => G |s| * (invSqrt c s : ℂ)), hF, hG, eq_integral_invSqrt hf hc hc1,
      eq_integral_invSqrt hg hd hc1]
    have h5 : (√2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast congrArg Complex.ofReal (Real.sq_sqrt (two_pos (α := ℝ)).le)
    push_cast
    linear_combination (4 * Real.pi ^ 2 * f c * g c : ℂ) * h5
  rw [hL, hR] at hswap
  linear_combination (-1 / 2 : ℂ) * hswap

/-! ### The Fourier transform of `ℓ` -/

/-- `ℓ(t) = ∑ e^{-(n+½)t}/(n+½)` for `t > 0`. -/
lemma hasSum_logTanh {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => Real.exp (-(((n : ℝ) + 1 / 2) * t)) / ((n : ℝ) + 1 / 2))
      (ShadowTokens.logTanh (t / 2)) := by
  have h1 : |Real.exp (-(t / 2))| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by linarith)
  refine (Real.hasSum_log_sub_log_of_abs_lt_one h1).congr_fun fun n => ?_
  have h2 : Real.exp (-(t / 2)) ^ (2 * n + 1) = Real.exp (-(((n : ℝ) + 1 / 2) * t)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [h2]
  field_simp

/-- `ξ ∫_0^∞ ℓ(t) cos(ξt) dt = (π/2) tanh(πξ)`. -/
lemma integral_logTanh_cos (ξ : ℝ) :
    ξ * ∫ t in Ioi (0 : ℝ), ShadowTokens.logTanh (t / 2) * Real.cos (ξ * t) =
      Real.pi / 2 * Real.tanh (Real.pi * ξ) := by
  have ha : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 / 2 := fun n => by positivity
  set F : ℕ → ℝ → ℝ := fun n t =>
    ((n : ℝ) + 1 / 2)⁻¹ * (Real.exp (-(((n : ℝ) + 1 / 2) * t)) * Real.cos (ξ * t)) with hF
  have hi : ∀ n, IntegrableOn (F n) (Ioi 0) := fun n => by
    refine Integrable.const_mul ?_ _
    refine (integrableOn_exp_neg (ha n)).mono' (by fun_prop) (.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hs : Summable fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      summable_half_sq
    have h1 := (integral_exp_cos_sin (ha n) 0).1
    simp only [zero_mul, Real.cos_zero, mul_one] at h1
    have h2 : 1 / ((n : ℝ) + 1 / 2) ^ 2 = ((n : ℝ) + 1 / 2)⁻¹ *
        ∫ t in Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1 / 2) * t)) := by
      have := ha n
      rw [h1]; field_simp; ring
    rw [h2, ← integral_const_mul]
    refine setIntegral_mono_on (hi n).norm ((integrableOn_exp_neg (ha n)).const_mul _)
      measurableSet_Ioi fun t _ => ?_
    rw [hF, norm_mul, norm_mul, Real.norm_of_nonneg (inv_pos.2 (ha n)).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.abs_cos_le_one _)) (inv_pos.2 (ha n)).le
  have h1 := (hasSum_integral_of_summable_integral_norm hi hs).mul_left ξ
  have h2 : ∀ n, ξ * ∫ t in Ioi (0 : ℝ), F n t = ξ / (((n : ℝ) + 1 / 2) ^ 2 + ξ ^ 2) :=
    fun n => by
      have h3 := ha n
      have h4 : ((n : ℝ) + 1 / 2) ^ 2 + ξ ^ 2 ≠ 0 := by positivity
      rw [hF, integral_const_mul, (integral_exp_cos_sin (ha n) ξ).1]
      field_simp
  simp_rw [h2] at h1
  rw [← h1.unique (hasSum_tanh ξ)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h5 := (hasSum_logTanh (mem_Ioi.1 ht)).mul_right (Real.cos (ξ * t))
  refine h5.tsum_eq.symm.trans (tsum_congr fun n => ?_)
  simp only [hF]; ring

/-- **The Fourier transform of `ℓ`** is `π tanh(πξ)/ξ`. -/
lemma fhat_ell (ξ : ℝ) : ξ * fhat (fun u => (ell u : ℂ)) ξ =
    ((Real.pi * Real.tanh (Real.pi * ξ) : ℝ) : ℂ) := by
  have hi : ∀ η : ℝ, Integrable fun t : ℝ => (ell t : ℂ) * Complex.exp (η * t * Complex.I) :=
    fun η => by
      refine integrable_ell.mul_bdd (c := 1) (by fun_prop) (.of_forall fun t => ?_)
      rw [show (η * t * Complex.I : ℂ) = ((η * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  have h1 : fhat (fun u => (ell u : ℂ)) (-ξ) = fhat (fun u => (ell u : ℂ)) ξ := by
    rw [fhat, fhat, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only
    rw [ell_neg]; push_cast; congr 2; ring
  have h2 : fhat (fun u => (ell u : ℂ)) ξ =
      ∫ t : ℝ, ((ShadowTokens.logTanh (|t| / 2) * Real.cos (ξ * |t|) : ℝ) : ℂ) := by
    have h3 : fhat (fun u => (ell u : ℂ)) ξ = (1 / 2 : ℂ) *
        (fhat (fun u => (ell u : ℂ)) ξ + fhat (fun u => (ell u : ℂ)) (-ξ)) := by rw [h1]; ring
    rw [h3, fhat, fhat, ← integral_add (hi ξ) (hi (-ξ)), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only
    have h4 : Real.cos (ξ * |t|) = Real.cos (ξ * t) := by
      rcases abs_choice t with h | h <;> rw [h]
      rw [mul_neg, Real.cos_neg]
    rw [h4, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, ell]
    push_cast; ring_nf
  have h3 : IntegrableOn (fun t : ℝ =>
      ((ShadowTokens.logTanh (t / 2) * Real.cos (ξ * t) : ℝ) : ℂ)) (Ioi 0) := by
    refine Integrable.ofReal ?_
    exact integrableOn_logTanh_half.mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun t => Real.abs_cos_le_one _)
  rw [h2, integral_comp_abs' h3, integral_complex_ofReal]
  have h4 := integral_logTanh_cos ξ
  have h5 : ξ * (2 * ∫ t in Ioi (0 : ℝ), ShadowTokens.logTanh (t / 2) * Real.cos (ξ * t)) =
      Real.pi * Real.tanh (Real.pi * ξ) := by linear_combination 2 * h4
  exact_mod_cast h5

/-! ### Parseval's formula -/

/-- `∬ a(t) b(s) ℓ(t - s) dt ds = (1/2π) ∫ â(ξ) b̂(-ξ) ℓ̂(-ξ) dξ`. -/
lemma parseval_ell {a b : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hb : Integrable b) :
    (2 * Real.pi : ℂ) * ∫ p : ℝ × ℝ, a p.1 * (b p.2 * (ell (p.1 - p.2) : ℂ))
        ∂((volume : Measure ℝ).prod volume) =
      ∫ ξ : ℝ, fhat a ξ * (fhat b (-ξ) * fhat (fun u => (ell u : ℂ)) (-ξ)) := by
  set e : ℝ → ℝ → ℂ := fun ξ t => Complex.exp (ξ * t * Complex.I) with he
  have hn : ∀ ξ t : ℝ, ‖e ξ t‖ = 1 := fun ξ t => by
    rw [he]
    simp only
    rw [show (ξ * t * Complex.I : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hem : ∀ ξ : ℝ, Continuous (e ξ) := fun ξ => by simp only [he]; fun_prop
  have hadd : ∀ ξ s t : ℝ, e ξ s * e ξ t = e ξ (s + t) := fun ξ s t => by
    simp only [he]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  set I : ℝ → ℂ := fun t => ∫ s : ℝ, b s * (ell (t - s) : ℂ) with hI
  have hIi : Integrable I :=
    hb.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) integrable_ell
  have h1 : ∫ p : ℝ × ℝ, a p.1 * (b p.2 * (ell (p.1 - p.2) : ℂ))
      ∂((volume : Measure ℝ).prod volume) = ∫ t : ℝ, a t * I t := by
    rw [integral_prod _ (integrable_ell_sub ha.continuous hac hb)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [hI]
    rw [integral_const_mul]
  have h2 : ∀ ξ : ℝ, ∫ t : ℝ, e ξ t * I t = fhat b ξ * fhat (fun u => (ell u : ℂ)) ξ := fun ξ => by
    have hb' : Integrable fun s => b s * e ξ s :=
      hb.mul_bdd (c := 1) (hem ξ).aestronglyMeasurable (.of_forall fun s => (hn ξ s).le)
    have hl' : Integrable fun s => (ell s : ℂ) * e ξ s :=
      integrable_ell.mul_bdd (c := 1) (hem ξ).aestronglyMeasurable
        (.of_forall fun s => (hn ξ s).le)
    have h3 := integral_convolution (μ := volume) (ν := volume)
      (ContinuousLinearMap.mul ℝ ℂ) hb' hl'
    rw [ContinuousLinearMap.mul_apply'] at h3
    rw [fhat, fhat, ← h3]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [hI, convolution, ContinuousLinearMap.mul_apply']
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only
    rw [show e ξ t = e ξ s * e ξ (t - s) by rw [hadd]; congr 1; ring]
    ring
  have hfa : Integrable (fhat a) := by
    simpa using integrable_pow_fhat ha hac 0
  have hprod : Integrable (fun p : ℝ × ℝ => fhat a p.1 * e (-p.1) p.2 * I p.2)
      ((volume : Measure ℝ).prod volume) := by
    have h3 := hfa.mul_prod hIi
    refine (h3.mul_bdd (g := fun p : ℝ × ℝ => e (-p.1) p.2) (c := 1) ?_
      (.of_forall fun p => (hn _ _).le)).congr (.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [he]; fun_prop
    · simp only; ring
  rw [h1, ← integral_const_mul]
  have h4 : ∀ t : ℝ, (2 * Real.pi : ℂ) * (a t * I t) =
      ∫ ξ : ℝ, fhat a ξ * e (-ξ) t * I t := fun t => by
    rw [integral_mul_const, ← mul_assoc, fhat_inversion ha hac t]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [he]
    congr 2; push_cast; ring
  simp_rw [h4]
  rw [← integral_integral_swap (f := fun ξ t => fhat a ξ * e (-ξ) t * I t) hprod]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only
  rw [← h2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  ring

/-! ### The Plancherel formula -/

lemma integral_half_mul (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) :
    ∫ z : ℍ, f (Real.cosh (dist z UpperHalfPlane.I)) * g (Real.cosh (dist z UpperHalfPlane.I)) =
      2 * Real.pi * ∫ c in Ioi (1 : ℝ), f c * g c :=
  integral_half_radial (φ := fun c => f c * g c) (hf.mul hg).continuous hc.mul_right

/-- The Plancherel formula for two functions, without complex conjugation. -/
theorem radial_parseval (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g)
    (hd : HasCompactSupport g) :
    ∫ z : ℍ, f (Real.cosh (dist z UpperHalfPlane.I)) * g (Real.cosh (dist z UpperHalfPlane.I)) =
      (1 / (4 * Real.pi) : ℝ) * ∫ ξ : ℝ, selberg f ξ * selberg g ξ *
        ((ξ * Real.tanh (Real.pi * ξ) : ℝ) : ℂ) := by
  have h1 := integral_mul_eq hf hc hg hd
  have hF := contDiff_abelF hf hc
  have hG := contDiff_abelF hg hd
  have hFs : HasCompactSupport (abelF f) := hasCompactSupport_abelTr_cosh hc
  have hGs : HasCompactSupport (abelF g) := hasCompactSupport_abelTr_cosh hd
  have h2 := parseval_ell (contDiff_infty_iff_deriv.1 hF).2 hFs.deriv
    ((hG.continuous_deriv (by simp)).integrable_of_hasCompactSupport hGs.deriv)
  rw [← h1] at h2
  have h3 : ∫ ξ : ℝ, fhat (deriv (abelF f)) ξ * (fhat (deriv (abelF g)) (-ξ) *
      fhat (fun u => (ell u : ℂ)) (-ξ)) = (Real.pi : ℂ) * ∫ ξ : ℝ, selberg f ξ * selberg g ξ *
        ((ξ * Real.tanh (Real.pi * ξ) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only
    have h4 := fhat_ell (-ξ)
    rw [mul_neg, Real.tanh_neg] at h4
    rw [fhat_deriv hF hFs, fhat_deriv hG hGs, ← selberg_eq_fhat hf.continuous hc,
      ← selberg_eq_fhat hg.continuous hd, selberg_neg hg.continuous hd]
    push_cast at h4 ⊢
    linear_combination (-(ξ : ℂ) * selberg f ξ * selberg g ξ) * h4 +
      (ξ : ℂ) ^ 2 * selberg f ξ * selberg g ξ * fhat (fun u => (ell u : ℂ)) (-ξ) *
        (-Complex.I_sq)
  rw [h3] at h2
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h5 : 8 * (Real.pi : ℂ) ^ 2 * (∫ c in Ioi (1 : ℝ), f c * g c) = ∫ ξ : ℝ,
      selberg f ξ * selberg g ξ * ((ξ * Real.tanh (Real.pi * ξ) : ℝ) : ℂ) :=
    mul_left_cancel₀ hp (by linear_combination h2)
  rw [integral_half_mul hf hc hg, ← h5]
  push_cast
  field_simp
  ring

/-- `𝒮(conj f) = conj (𝒮f)`. -/
lemma selberg_conj (hf : Continuous f) (hc : HasCompactSupport f) (ξ : ℝ) :
    selberg (fun c => (starRingEnd ℂ) (f c)) ξ = (starRingEnd ℂ) (selberg f ξ) := by
  have hf' : Continuous fun c => (starRingEnd ℂ) (f c) := Complex.continuous_conj.comp hf
  have hc' : HasCompactSupport fun c => (starRingEnd ℂ) (f c) :=
    hc.comp_left (g := starRingEnd ℂ) (map_zero _)
  rw [← selberg_neg hf hc, selberg_eq hf' hc', selberg_eq hf hc, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [abelTr]
  rw [map_mul, ← integral_conj, ← Complex.exp_conj]
  congr 2
  simp

/-- **The Plancherel formula with the density `ξ tanh(πξ)`** (Section 1.2). For a smooth function
`f` with compact support, the square of the norm of the function `z ↦ f(cosh d(z, i))` in `L²` of
the hyperbolic plane is `(1/4π) ∫ |(𝒮f)(ξ)|² ξ tanh(πξ) dξ`, where
`(𝒮f)(ξ) = ∫ f(cosh d(z, i)) y^{1/2+iξ} dx dy/y²`. -/
theorem radial_plancherel (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ z : ℍ, ‖f (Real.cosh (dist z UpperHalfPlane.I))‖ ^ 2 =
      1 / (4 * Real.pi) * ∫ ξ : ℝ, ‖selberg f ξ‖ ^ 2 * (ξ * Real.tanh (Real.pi * ξ)) := by
  have h1 := radial_parseval hf hc (g := fun c => (starRingEnd ℂ) (f c))
    (Complex.conjCLE.contDiff.comp hf) (hc.comp_left (g := starRingEnd ℂ) (map_zero _))
  have h2 : ∀ w : ℂ, w * (starRingEnd ℂ) w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [selberg_conj hf.continuous hc, h2, ← Complex.ofReal_mul] at h1
  rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_mul] at h1
  exact Complex.ofReal_injective h1

/-- **The Plancherel formula with the density `|c(ξ)|^{-2}`**:
`∫ |f(cosh d(z, i))|² dμ = (1/4π²) ∫ |(𝒮f)(ξ)|² |c(ξ)|^{-2} dξ`, with
`c(ξ) = Γ(iξ)/(√π Γ(½+iξ))`. -/
theorem radial_plancherel_cFun (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ z : ℍ, ‖f (Real.cosh (dist z UpperHalfPlane.I))‖ ^ 2 =
      1 / (4 * Real.pi ^ 2) * ∫ ξ : ℝ, ‖selberg f ξ‖ ^ 2 * (‖cFun ξ‖ ^ 2)⁻¹ := by
  rw [radial_plancherel hf hc]
  have h1 : ∫ ξ : ℝ, ‖selberg f ξ‖ ^ 2 * (‖cFun ξ‖ ^ 2)⁻¹ = Real.pi *
      ∫ ξ : ℝ, ‖selberg f ξ‖ ^ 2 * (ξ * Real.tanh (Real.pi * ξ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with ξ hξ
    rw [plancherel_density hξ]; ring
  rw [h1, ← mul_assoc]
  congr 1
  have := Real.pi_ne_zero
  field_simp

end MeasureDeformation
