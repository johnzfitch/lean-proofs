/-
"Classical Foundations", Section 7: Theorem 7.1.

The product of the RoPE frequencies is `θ(z) = e^{iΩz}` with `Ω = Σ ω_ℓ`. It is holomorphic, of
modulus `1` on the real line and of modulus `e^{-Ωy}` on `Im z = y`. Mathlib has no Hardy space of
the half-plane; here `H²` is the set of holomorphic functions on the upper half-plane whose
`L²(ℝ)` norms on the lines `Im z = y` are bounded, and its norm is their supremum. The file proves
that multiplication by `θ` is an isometry of `H²` and that `θH²` is closed and invariant under
multiplication by `e^{isz}`, `s ≥ 0`.

For the isometry one needs that the norm on the line `Im z = y` does not increase with `y`. For
`y₁ < y₂` let `G(z) = ∫_{-R}^{R} F(x+z) conj(F(x+iy₂)) dx`. It is holomorphic and bounded for
`Im z ≥ y₁`, so by the principle of Phragmén and Lindelöf `|G(iy₂)|` is at most the supremum of
`|G|` on the line `Im z = y₁`, and `G(iy₂) = ∫_{-R}^{R} |F(x+iy₂)|² dx`.
-/
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace ClassicalFoundations

open Complex MeasureTheory Set Filter Topology ComplexConjugate
open scoped ENNReal
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### The Hardy space of the upper half-plane -/

/-- The norm of `F` in `L²(ℝ)` on the line `Im z = y`. -/
noncomputable def lineNorm (F : ℂ → ℂ) (y : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x : ℝ => F (x + y * I)) 2 volume

/-- The norm of `H²` of the upper half-plane, the supremum of the norms on the lines `Im z = y`,
`y > 0`. -/
noncomputable def hardyNorm (F : ℂ → ℂ) : ℝ≥0∞ := ⨆ y : Ioi (0 : ℝ), lineNorm F y

/-- `F ∈ H²(ℍ)`: `F` is holomorphic on the upper half-plane and `sup_{y>0} ∫ |F(x+iy)|² dx < ∞`. -/
def InHardy (F : ℂ → ℂ) : Prop := DifferentiableOn ℂ F upperHalfPlaneSet ∧ hardyNorm F < ⊤

lemma lineNorm_le_hardyNorm (F : ℂ → ℂ) {y : ℝ} (hy : 0 < y) : lineNorm F y ≤ hardyNorm F :=
  le_iSup (fun y : Ioi (0 : ℝ) => lineNorm F y) ⟨y, hy⟩

lemma line_im (x y : ℝ) : ((x : ℂ) + y * I).im = y := by simp

lemma continuous_line {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet) {z : ℂ}
    (hz : 0 < z.im) : Continuous fun x : ℝ => F (x + z) := by
  refine hF.continuousOn.comp_continuous (by fun_prop) fun x => ?_
  change 0 < ((x : ℂ) + z).im
  simpa using hz

lemma InHardy.memLp {F : ℂ → ℂ} (hF : InHardy F) {y : ℝ} (hy : 0 < y) :
    MemLp (fun x : ℝ => F (x + y * I)) 2 volume :=
  (lineNorm_le_hardyNorm F hy).trans_lt hF.2

lemma InHardy.integrable {F : ℂ → ℂ} (hF : InHardy F) {y : ℝ} (hy : 0 < y) :
    Integrable fun x : ℝ => ‖F (x + y * I)‖ ^ 2 := (hF.memLp hy).integrable_norm_pow two_ne_zero

lemma InHardy.integral_le {F : ℂ → ℂ} (hF : InHardy F) {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, ‖F (x + y * I)‖ ^ 2 = (lineNorm F y).toReal ^ 2 := by
  have h := (hF.memLp hy).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have h0 : 0 ≤ ∫ x : ℝ, ‖F (x + y * I)‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [lineNorm, h]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_mul_natCast h0]
  norm_num

/-- The auxiliary function `G(z) = ∫_{-R}^{R} F(x+z) conj(φ(x)) dx` is holomorphic. -/
lemma differentiableAt_corr {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (R : ℝ) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (fun z => ∫ x in (-R)..R, F (x + z) * conj (φ x)) z := by
  have hd : ∀ w : ℂ, 0 < w.im → HasDerivAt F (deriv F w) w := fun w hw =>
    (hF.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).hasDerivAt
  have hd' : DifferentiableOn ℂ (deriv F) upperHalfPlaneSet := hF.deriv isOpen_upperHalfPlaneSet
  set r := z.im / 2 with hr
  have hr0 : 0 < r := by positivity
  have him : ∀ w ∈ Metric.closedBall z r, r ≤ w.im := fun w hw => by
    rw [mem_closedBall_iff_norm] at hw
    have h1 := (abs_le.1 ((abs_im_le_norm (w - z)).trans hw)).1
    rw [sub_im] at h1
    rw [hr] at h1 ⊢
    linarith
  -- a bound of the derivative on the compact set `[-R, R] + ball`
  obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ uIcc (-R) R ×ˢ Metric.closedBall z r,
      ‖deriv F ((p.1 : ℂ) + p.2) * conj (φ p.1)‖ ≤ C := by
    refine (isCompact_uIcc.prod (isCompact_closedBall z r)).exists_bound_of_continuousOn ?_
    refine ContinuousOn.mul (hd'.continuousOn.comp (by fun_prop) fun p hp => ?_) (by fun_prop)
    change 0 < ((p.1 : ℂ) + p.2).im
    simpa using hr0.trans_le (him p.2 hp.2)
  have hc : ∀ w : ℂ, 0 < w.im → Continuous fun x : ℝ => F (x + w) * conj (φ x) := fun w hw =>
    (continuous_line hF hw).mul (by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun w (x : ℝ) => F (x + w) * conj (φ x))
    (F' := fun w (x : ℝ) => deriv F (x + w) * conj (φ x)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds z hr0) ?_ ((hc z hz).intervalIntegrable _ _) ?_ ?_ ?_
    ?_).2.differentiableAt
  · filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    exact (hc w hw).aestronglyMeasurable
  · exact ((continuous_line hd' hz).mul (by fun_prop)).aestronglyMeasurable
  · exact .of_forall fun x hx w hw => hC (x, w) ⟨uIoc_subset_uIcc hx, hw⟩
  · exact intervalIntegrable_const
  · refine .of_forall fun x _ w hw => ?_
    have h1 : 0 < ((x : ℂ) + w).im := by simpa using hr0.trans_le (him w hw)
    have h2 := (hd _ h1).comp w ((hasDerivAt_id w).const_add (x : ℂ))
    rw [mul_one] at h2
    exact h2.mul_const _

/-- **The means of a Hardy function decrease**: for `F ∈ H²(ℍ)` the `L²` norm on the line
`Im z = y` does not increase with `y`. -/
theorem InHardy.lineNorm_anti {F : ℂ → ℂ} (hF : InHardy F) {y₁ y₂ : ℝ} (h1 : 0 < y₁)
    (h12 : y₁ ≤ y₂) : lineNorm F y₂ ≤ lineNorm F y₁ := by
  have h2 : 0 < y₂ := h1.trans_le h12
  have hfin : ∀ y, 0 < y → lineNorm F y ≠ ⊤ := fun y hy => (hF.memLp hy).eLpNorm_ne_top
  set S : ℝ → ℝ := fun y => ∫ x : ℝ, ‖F (x + y * I)‖ ^ 2 with hS
  suffices h : S y₂ ≤ S y₁ by
    rw [hS] at h
    simp only at h
    rw [hF.integral_le h1, hF.integral_le h2] at h
    exact (ENNReal.toReal_le_toReal (hfin _ h2) (hfin _ h1)).1
      (le_of_sq_le_sq h ENNReal.toReal_nonneg)
  set φ : ℝ → ℂ := fun x => F (x + y₂ * I) with hφ
  have hφc : Continuous φ := continuous_line hF.1 (z := y₂ * I) (by simpa using h2)
  have key : ∀ R : ℝ, 0 ≤ R → ∫ x in (-R)..R, ‖φ x‖ ^ 2 ≤ S y₁ := by
    intro R hR
    set A := ∫ x in (-R)..R, ‖φ x‖ ^ 2 with hA
    set G : ℂ → ℂ := fun z => ∫ x in (-R)..R, F (x + z) * conj (φ x) with hG
    have hφ2 : Continuous fun x => ‖φ x‖ ^ 2 := hφc.norm.pow 2
    have hb : ∀ z : ℂ, 0 < z.im → ‖G z‖ ≤ (S z.im + A) / 2 := by
      intro z hz
      have hc : Continuous fun x : ℝ => ‖F (x + z)‖ ^ 2 := (continuous_line hF.1 hz).norm.pow 2
      have e1 : ∫ x in (-R)..R, ‖F (x + z)‖ ^ 2 ≤ S z.im := by
        have e2 : S z.im = ∫ x : ℝ, ‖F (x + z)‖ ^ 2 := by
          rw [hS]
          simp only
          rw [← integral_add_right_eq_self (fun x : ℝ => ‖F (x + z.im * I)‖ ^ 2) z.re]
          refine integral_congr_ae (.of_forall fun x => ?_)
          simp only
          congr 3
          conv_rhs => rw [← re_add_im z]
          push_cast; ring
        have e3 : Integrable fun x : ℝ => ‖F (x + z)‖ ^ 2 := by
          refine ((hF.integrable hz).comp_add_right z.re).congr (.of_forall fun x => ?_)
          simp only
          congr 3
          conv_rhs => rw [← re_add_im z]
          push_cast; ring
        rw [e2, intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_le_integral e3 (.of_forall fun x => sq_nonneg _)
      have e4 : ‖G z‖ ≤ ∫ x in (-R)..R, (‖F (x + z)‖ ^ 2 + ‖φ x‖ ^ 2) / 2 := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (.of_forall fun x _ => ?_) (((hc.add hφ2).div_const 2).intervalIntegrable _ _)
        rw [norm_mul, RCLike.norm_conj]
        nlinarith [sq_nonneg (‖F (x + z)‖ - ‖φ x‖)]
      refine e4.trans ?_
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        (hc.intervalIntegrable _ _) (hφ2.intervalIntegrable _ _)]
      linarith
    -- Phragmén–Lindelöf in the half-plane `Im z ≥ y₁`
    set f : ℂ → ℂ := fun w => G (I * w + y₁ * I) with hf
    have him : ∀ w : ℂ, (I * w + y₁ * I).im = w.re + y₁ := fun w => by simp
    have hSN : ∀ y, 0 < y → S y ≤ (hardyNorm F).toReal ^ 2 := fun y hy => by
      rw [hS]
      simp only
      rw [hF.integral_le hy]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hF.2.ne (lineNorm_le_hardyNorm F hy)) 2
    have hbd : ∀ w : ℂ, 0 ≤ w.re → ‖f w‖ ≤ ((hardyNorm F).toReal ^ 2 + A) / 2 := fun w hw => by
      have h3 : 0 < (I * w + y₁ * I).im := by rw [him]; linarith
      exact (hb _ h3).trans (by linarith [hSN _ h3])
    have hdiff : DiffContOnCl ℂ f {w | 0 < w.re} := by
      refine DifferentiableOn.diffContOnCl fun w hw => ?_
      have hw : 0 ≤ w.re := by
        rwa [closure_setOfPred_lt_re] at hw
      have h3 : 0 < (I * w + y₁ * I).im := by rw [him]; linarith
      have h4 : DifferentiableAt ℂ (fun w : ℂ => I * w + y₁ * I) w := by fun_prop
      exact (DifferentiableAt.comp (g := G) w (differentiableAt_corr hF.1 hφc R h3)
        h4).differentiableWithinAt
    have hPL := PhragmenLindelof.right_half_plane_of_bounded_on_real (f := f)
      (C := (S y₁ + A) / 2) (z := ((y₂ - y₁ : ℝ) : ℂ)) hdiff
      ⟨1, by norm_num, 0, by
        refine Asymptotics.IsBigO.of_bound (((hardyNorm F).toReal ^ 2 + A) / 2) ?_
        refine eventually_inf_principal.2 (.of_forall fun w hw => ?_)
        simpa using hbd w (le_of_lt hw)⟩
      (isBoundedUnder_of_eventually_le (a := ((hardyNorm F).toReal ^ 2 + A) / 2) (by
        filter_upwards [eventually_ge_atTop 0] with x hx using hbd x (by simpa using hx)))
      (fun x => by
        have h3 : (I * (x * I) + y₁ * I : ℂ).im = y₁ := by rw [him]; simp
        have h4 := hb (I * (x * I) + y₁ * I) (by rw [h3]; exact h1)
        rwa [h3] at h4)
      (by rw [ofReal_re]; linarith)
    have hval : f ((y₂ - y₁ : ℝ) : ℂ) = (A : ℂ) := by
      rw [hf, hG, hA]
      simp only
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hφ]
      rw [show I * ((y₂ - y₁ : ℝ) : ℂ) + y₁ * I = y₂ * I by push_cast; ring, mul_conj,
        normSq_eq_norm_sq]
    have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
    rw [hval, norm_real, Real.norm_of_nonneg hA0] at hPL
    linarith
  have hlim := intervalIntegral_tendsto_integral (hF.integrable h2) tendsto_neg_atTop_atBot
    tendsto_id
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 0] with R hR using key R hR

/-! ### Exponentials as multipliers -/

lemma norm_expI (Ω : ℝ) (z : ℂ) : ‖exp (I * Ω * z)‖ = Real.exp (-(Ω * z.im)) := by
  rw [norm_exp]; simp

lemma lineNorm_expI_mul {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (Ω : ℝ) {y : ℝ}
    (hy : 0 < y) : lineNorm (fun z => exp (I * Ω * z) * F z) y =
      ENNReal.ofReal (Real.exp (-(Ω * y))) * lineNorm F y := by
  have h1 := continuous_line hF (z := y * I) (by simpa using hy)
  have h2 : lineNorm (fun z => exp (I * Ω * z) * F z) y =
      eLpNorm ((Real.exp (-(Ω * y))) • fun x : ℝ => F (x + y * I)) 2 volume := by
    refine eLpNorm_congr_norm_ae ?_ ?_ (.of_forall fun x => ?_)
    · exact (Continuous.mul (by fun_prop) h1).aestronglyMeasurable
    · exact (h1.const_smul _).aestronglyMeasurable
    · rw [norm_mul, norm_expI, line_im, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [h2, eLpNorm_const_smul, Real.enorm_of_nonneg (Real.exp_pos _).le, lineNorm]

lemma differentiableOn_expI_mul {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (Ω : ℝ) : DifferentiableOn ℂ (fun z => exp (I * Ω * z) * F z) upperHalfPlaneSet :=
  DifferentiableOn.mul (by fun_prop) hF

lemma hardyNorm_expI_mul_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet) {Ω : ℝ}
    (hΩ : 0 ≤ Ω) : hardyNorm (fun z => exp (I * Ω * z) * F z) ≤ hardyNorm F := by
  refine iSup_le fun y => ?_
  have hy : 0 < (y : ℝ) := y.2
  rw [lineNorm_expI_mul hF Ω hy]
  refine (mul_le_of_le_one_left zero_le ?_).trans (lineNorm_le_hardyNorm F hy)
  exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by simpa using mul_nonneg hΩ hy.le))

/-- Multiplication by `e^{iΩz}`, `Ω ≥ 0`, is an isometry of `H²(ℍ)`. -/
theorem hardyNorm_expI_mul {F : ℂ → ℂ} (hF : InHardy F) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    hardyNorm (fun z => exp (I * Ω * z) * F z) = hardyNorm F := by
  refine le_antisymm (hardyNorm_expI_mul_le hF.1 hΩ) (iSup_le fun y => ?_)
  have hy : 0 < (y : ℝ) := y.2
  have h1 : Tendsto (fun s : ℝ => ENNReal.ofReal (Real.exp (-(Ω * s))) * lineNorm F y) (𝓝[>] 0)
      (𝓝 (1 * lineNorm F y)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have h2 : Tendsto (fun s : ℝ => Real.exp (-(Ω * s))) (𝓝[>] 0) (𝓝 1) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal h2
  rw [one_mul] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioc_mem_nhdsGT hy] with s hs
  refine (mul_le_mul_right (hF.lineNorm_anti hs.1 hs.2) _).trans ?_
  rw [← lineNorm_expI_mul hF.1 Ω hs.1]
  exact lineNorm_le_hardyNorm _ hs.1

/-! ### Theorem 7.1 -/

section Rope

variable {ι : Type*} [Fintype ι]

/-- `θ = ∏_ℓ θ_ℓ` with `θ_ℓ(z) = e^{iω_ℓz}`. In the paper `ω_ℓ = base^{-2ℓ/d}`, which is
positive. -/
noncomputable def rope (ω : ι → ℝ) (z : ℂ) : ℂ := ∏ l, exp (I * ω l * z)

lemma rope_eq (ω : ι → ℝ) (z : ℂ) : rope ω z = exp (I * ((∑ l, ω l : ℝ) : ℂ) * z) := by
  rw [rope, ← exp_sum]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

/-- **Theorem 7.1, the inner function.** For frequencies `ω_ℓ > 0` the product `θ = ∏_ℓ e^{iω_ℓz}`
is holomorphic, `|θ(x)| = 1` on the real line, and `|θ(z)| ≤ 1` for `Im z > 0`. More precisely
`|θ(x + iy)| = e^{-Ωy}` with `Ω = Σ ω_ℓ`: the modulus does not depend on `x`, and on the real line
`θ(x) = e^{iΩx}` is a pure phase, so `|θF| = |F|` there. -/
theorem rope_inner_product {ω : ι → ℝ} (hω : ∀ l, 0 < ω l) :
    Differentiable ℂ (rope ω) ∧ (∀ x : ℝ, ‖rope ω x‖ = 1) ∧
      (∀ z : ℂ, 0 < z.im → ‖rope ω z‖ ≤ 1) ∧
      (∀ z : ℂ, ‖rope ω z‖ = Real.exp (-((∑ l, ω l) * z.im))) ∧
      ∀ (F : ℂ → ℂ) (x : ℝ), ‖rope ω x * F x‖ = ‖F x‖ := by
  have h1 : ∀ z : ℂ, ‖rope ω z‖ = Real.exp (-((∑ l, ω l) * z.im)) := fun z => by
    rw [rope_eq, norm_expI]
  have h2 : ∀ x : ℝ, ‖rope ω x‖ = 1 := fun x => by rw [h1]; simp
  refine ⟨?_, h2, fun z hz => ?_, h1, fun F x => by rw [norm_mul, h2, one_mul]⟩
  · rw [show rope ω = _ from funext (rope_eq ω)]
    fun_prop
  · rw [h1, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (Finset.sum_nonneg fun l _ => (hω l).le) hz.le

/-- **Theorem 7.1(a), the subspace `θH²`.** Let `θ = ∏_ℓ e^{iω_ℓz}` with `ω_ℓ > 0`. Multiplication
by `θ` maps `H²(ℍ)` isometrically into itself; `θH²` is invariant under multiplication by `e^{isz}`,
`s ≥ 0`; and `θH²` is closed: if `F_n, G ∈ H²` and `θF_n → G` in `H²`, there is `F ∈ H²` with
`G = θF` on the upper half-plane. The converse, that every closed invariant subspace has this form
for some inner function, and the factorization of a function of `H²` in an inner and an outer one,
are the cited theorems of Beurling and Lax and are not proved here. -/
theorem rope_subspace {ω : ι → ℝ} (hω : ∀ l, 0 < ω l) :
    (∀ F, InHardy F → InHardy (fun z => rope ω z * F z) ∧
      hardyNorm (fun z => rope ω z * F z) = hardyNorm F) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ F, InHardy F → ∃ F₁, InHardy F₁ ∧
      ∀ z, exp (I * s * z) * (rope ω z * F z) = rope ω z * F₁ z) ∧
    ∀ (Fn : ℕ → ℂ → ℂ) (G : ℂ → ℂ), (∀ n, InHardy (Fn n)) → InHardy G →
      Tendsto (fun n => hardyNorm fun z => G z - rope ω z * Fn n z) atTop (𝓝 0) →
      ∃ F, InHardy F ∧ ∀ z, 0 < z.im → G z = rope ω z * F z := by
  set Ω := ∑ l, ω l with hΩ
  have hΩ0 : 0 ≤ Ω := Finset.sum_nonneg fun l _ => (hω l).le
  have h1 : ∀ {Ω : ℝ}, 0 ≤ Ω → ∀ F, InHardy F → InHardy (fun z => exp (I * Ω * z) * F z) :=
    fun h F hF => ⟨differentiableOn_expI_mul hF.1 _, (hardyNorm_expI_mul_le hF.1 h).trans_lt hF.2⟩
  simp only [rope_eq, ← hΩ]
  refine ⟨fun F hF => ⟨h1 hΩ0 F hF, hardyNorm_expI_mul hF hΩ0⟩, fun s hs F hF =>
    ⟨_, h1 hs F hF, fun z => by ring⟩, fun Fn G hFn hG hlim => ?_⟩
  set e : ℕ → ℝ≥0∞ := fun n => hardyNorm fun z => G z - exp (I * Ω * z) * Fn n z with he
  set F : ℂ → ℂ := fun z => exp (I * (-Ω : ℝ) * z) * G z with hF
  have hinv : ∀ z : ℂ, exp (I * Ω * z) * exp (I * (-Ω : ℝ) * z) = 1 := fun z => by
    rw [← exp_add, ofReal_neg, ← exp_zero]; congr 1; ring
  have hFd : DifferentiableOn ℂ F upperHalfPlaneSet := differentiableOn_expI_mul hG.1 _
  have hD : ∀ n, DifferentiableOn ℂ (fun z => G z - exp (I * Ω * z) * Fn n z)
      upperHalfPlaneSet := fun n => hG.1.sub (differentiableOn_expI_mul (hFn n).1 Ω)
  -- the norm of a sum of two functions on a line
  have hadd : ∀ {A B : ℂ → ℂ}, DifferentiableOn ℂ A upperHalfPlaneSet →
      DifferentiableOn ℂ B upperHalfPlaneSet → ∀ y : ℝ, 0 < y →
      lineNorm (fun z => A z + B z) y ≤ lineNorm A y + lineNorm B y := fun hA hB y hy =>
    eLpNorm_add_le one_le_two
  have hneg : ∀ (A : ℂ → ℂ) (y : ℝ), lineNorm (fun z => -A z) y = lineNorm A y := fun A y =>
    eLpNorm_neg _ _ _
  have hbound : ∀ n (y : ℝ), 0 < y → lineNorm F y ≤
      ENNReal.ofReal (Real.exp (Ω * y)) * e n + (e n + hardyNorm G) := by
    intro n y hy
    have a1 : lineNorm F y ≤ lineNorm (fun z => exp (I * (-Ω : ℝ) * z) *
        (G z - exp (I * Ω * z) * Fn n z)) y + lineNorm (Fn n) y := by
      refine le_trans (le_of_eq ?_) (hadd (differentiableOn_expI_mul (hD n) _) (hFn n).1 y hy)
      congr 1
      funext z
      rw [hF]
      linear_combination Fn n z * hinv z
    have a2 : lineNorm (Fn n) y ≤ e n + hardyNorm G := by
      refine (lineNorm_le_hardyNorm _ hy).trans ?_
      rw [← hardyNorm_expI_mul (hFn n) hΩ0]
      refine iSup_le fun s => ?_
      have hs : 0 < (s : ℝ) := s.2
      refine le_trans ?_ (add_le_add (lineNorm_le_hardyNorm _ hs) (lineNorm_le_hardyNorm G hs))
      rw [← hneg fun z => G z - exp (I * Ω * z) * Fn n z]
      refine le_trans (le_of_eq ?_) (hadd (hD n).neg hG.1 s hs)
      congr 1
      funext z
      simp only [Pi.neg_apply]
      ring
    refine a1.trans (add_le_add ?_ a2)
    rw [lineNorm_expI_mul (hD n) _ hy, neg_mul, neg_neg]
    exact mul_le_mul_right (lineNorm_le_hardyNorm _ hy) _
  refine ⟨F, ⟨hFd, (iSup_le fun y => ?_ : hardyNorm F ≤ hardyNorm G).trans_lt hG.2⟩,
    fun z _ => ?_⟩
  · have hy : 0 < (y : ℝ) := y.2
    have h2 : Tendsto (fun n => ENNReal.ofReal (Real.exp (Ω * y)) * e n + (e n + hardyNorm G))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (Ω * y)) * 0 + (0 + hardyNorm G))) :=
      (ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)).add
        (hlim.add tendsto_const_nhds)
    rw [mul_zero, zero_add, zero_add] at h2
    exact ge_of_tendsto' h2 fun n => hbound n y hy
  · rw [hF]
    linear_combination (-G z) * hinv z

end Rope

end ClassicalFoundations
