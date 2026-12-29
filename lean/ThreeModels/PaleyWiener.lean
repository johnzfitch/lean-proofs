/-
"Three Models, One Forcing", Theorem 7.3(3): every function in `D_k`, `k > 1`, is an integral
`F(z) = ∫_0^∞ φ(n) e^{2πinz} dn` with `∫_0^∞ |φ(n)|² n^{1-k} dn < ∞`. This is the theorem of Paley
and Wiener for the half-plane. With it the statements of `NormFormula` on the
Eichler operator and on the norm hold for every `F` in `D_{3/2}`.

For almost every height `y` the function `F(·+iy)` is in `L²(ℝ)`; let `g_y` be its Fourier
transform. Cauchy's theorem on rectangles, applied to `F(z) e^{-2πinz}/(1-iεz)`, and the limit
`ε → 0` in `L²` give `g_y(n) = φ(n) e^{-2πny}` with one function `φ`. The integral of `|F|² y^{k-2}`
is `∫∫ |φ(n)|² e^{-4πny} y^{k-2} dy dn`. The inner integral is infinite for `n < 0`, so `φ = 0`
there, and it is a Gamma integral for `n > 0`.
-/
import ThreeModels.NormFormula
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology
open scoped FourierTransform ENNReal

/-- An integrable function on `(a,∞)` is not eventually bounded below by a positive constant. -/
lemma not_eventually_ge {U : ℝ → ℝ} {a c : ℝ} (hU : IntegrableOn U (Ioi a)) (hc : 0 < c) :
    ¬ ∀ᶠ R in atTop, c ≤ U R := by
  intro h
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 h
  have h1 : IntegrableOn U (Ioi (max a R0)) := hU.mono_set (Ioi_subset_Ioi (le_max_left _ _))
  have h2 : IntegrableOn (fun _ : ℝ => c) (Ioi (max a R0)) := by
    refine Integrable.mono' h1 aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
    rw [Real.norm_of_nonneg hc.le]
    exact hR0 R ((le_max_right _ _).trans (le_of_lt hR))
  rw [integrableOn_const_iff] at h2
  rcases h2 with h2 | h2
  · exact hc.ne' (by simpa using h2)
  · simp at h2

/-- **The shift of a horizontal line of integration.** Let `H` be holomorphic on the upper
half-plane and integrable on the strip `y₁ < Im z < y₂` and on its two boundary lines. Then the
integrals over the two lines are equal. -/
lemma integral_line_shift {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H {z | 0 < z.im}) {y₁ y₂ : ℝ}
    (h1 : 0 < y₁) (h12 : y₁ < y₂) (i1 : Integrable fun x : ℝ => H (x + y₁ * I))
    (i2 : Integrable fun x : ℝ => H (x + y₂ * I))
    (hs : Integrable (fun p : ℝ × ℝ => H (p.1 + p.2 * I))
      ((volume : Measure ℝ).prod (volume.restrict (Ioc y₁ y₂)))) :
    ∫ x : ℝ, H (x + y₁ * I) = ∫ x : ℝ, H (x + y₂ * I) := by
  set V : ℝ → ℝ := fun R => ∫ y in Ioc y₁ y₂, ‖H (R + y * I)‖ with hV
  have hVi : Integrable V := hs.norm.integral_prod_left
  have hVn : Integrable fun R => V (-R) := hVi.comp_neg
  by_contra hne
  have hD : 0 < ‖(∫ x : ℝ, H (x + y₁ * I)) - ∫ x : ℝ, H (x + y₂ * I)‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 hne)
  refine not_eventually_ge (a := 0) (hVi.add hVn).integrableOn (half_pos hD) ?_
  have t1 := intervalIntegral_tendsto_integral i1 tendsto_neg_atTop_atBot tendsto_id
  have t2 := intervalIntegral_tendsto_integral i2 tendsto_neg_atTop_atBot tendsto_id
  have t3 := ((t1.sub t2).norm).eventually (lt_mem_nhds (half_lt_self hD))
  filter_upwards [t3] with R hR
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
    ((-R : ℝ) + y₁ * I) ((R : ℝ) + y₂ * I) (hH.mono ?_)
  · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hrect
    have e : ∀ S : ℝ, ‖I • ∫ y in y₁..y₂, H (S + y * I)‖ ≤ V S := fun S => by
      rw [norm_smul, norm_I, one_mul, intervalIntegral.integral_of_le h12.le]
      exact norm_integral_le_integral_norm _
    have h3 : (∫ x in (-R)..R, H (x + y₁ * I)) - ∫ x in (-R)..R, H (x + y₂ * I) =
        I • (∫ y in y₁..y₂, H ((-R : ℝ) + y * I)) - I • ∫ y in y₁..y₂, H ((R : ℝ) + y * I) := by
      linear_combination hrect
    simp only [id] at hR
    rw [h3] at hR
    have h4 := (norm_sub_le (I • (∫ y in y₁..y₂, H ((-R : ℝ) + y * I)))
      (I • ∫ y in y₁..y₂, H ((R : ℝ) + y * I))).trans (add_le_add (e (-R)) (e R))
    simp only [Pi.add_apply]
    linarith
  · intro z hz
    have hz2 : z.im ∈ uIcc y₁ y₂ := by
      have := hz.2
      simpa using this
    rw [uIcc_of_le h12.le] at hz2
    exact lt_of_lt_of_le h1 hz2.1

/-! ### Cauchy's theorem for the Fourier transforms -/

/-- The factor `1/(1-iεz)`. -/
noncomputable def damp (ε : ℝ) (z : ℂ) : ℂ := (1 - I * ε * z)⁻¹

lemma damp_re {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : 0 < z.im) : 1 ≤ (1 - I * ε * z).re := by
  have : (1 - I * ε * z).re = 1 + ε * z.im := by simp
  rw [this]; nlinarith [mul_nonneg hε hz.le]

lemma damp_ne {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : 0 < z.im) : 1 - I * ε * z ≠ 0 := fun h => by
  have := damp_re hε hz
  rw [h] at this
  norm_num at this

lemma norm_damp_le {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : 0 < z.im) : ‖damp ε z‖ ≤ 1 := by
  rw [damp, norm_inv]
  exact inv_le_one_of_one_le₀ ((damp_re hε hz).trans (re_le_norm _))

lemma differentiableOn_damp {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiableOn ℂ (damp ε) {z | 0 < z.im} := fun z hz =>
  (((differentiableAt_id.const_mul (I * ε)).const_sub 1).fun_inv
    (damp_ne (z := z) hε hz)).differentiableWithinAt

/-- `|1/(1-iεz)|² ≤ (1+(εx)²)^{-1}`. -/
lemma norm_damp_sq {ε : ℝ} (hε : 0 ≤ ε) {x y : ℝ} (hy : 0 < y) :
    ‖damp ε (x + y * I)‖ ^ 2 ≤ (1 + (ε * x) ^ 2)⁻¹ := by
  rw [damp, norm_inv, inv_pow, ← normSq_eq_norm_sq, normSq_apply]
  have h1 : (1 - I * ε * (x + y * I)).re = 1 + ε * y := by simp
  have h2 : (1 - I * ε * (x + y * I)).im = -(ε * x) := by simp
  rw [h1, h2]
  refine inv_anti₀ (by positivity) ?_
  nlinarith [mul_nonneg hε hy.le, sq_nonneg (ε * y)]

lemma integrable_damp_bound {ε : ℝ} (hε : 0 < ε) : Integrable fun x : ℝ => (1 + (ε * x) ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.comp_mul_left' hε.ne'

lemma continuous_line {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {z | 0 < z.im}) {y : ℝ} (hy : 0 < y) :
    Continuous fun x : ℝ => G (x + y * I) :=
  hG.continuousOn.comp_continuous (by fun_prop) fun x => by simpa using hy

/-- The damped function is integrable on a line on which `F` is square integrable. -/
lemma integrable_damped {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.im}) {ε y : ℝ}
    (hε : 0 < ε) (hy : 0 < y) (h2 : MemLp (fun x : ℝ => F (x + y * I)) 2 volume) :
    Integrable fun x : ℝ => F (x + y * I) * damp ε (x + y * I) := by
  have h3 := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
  refine (h3.add (integrable_damp_bound hε)).mono'
    ((continuous_line hF hy).mul (continuous_line (differentiableOn_damp hε.le) hy)
      ).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_mul, Pi.add_apply]
  have h4 := norm_damp_sq hε.le (x := x) hy
  nlinarith [sq_nonneg (‖F (x + y * I)‖ - ‖damp ε (x + y * I)‖),
    sq_nonneg (‖F (x + y * I)‖), sq_nonneg (‖damp ε (x + y * I)‖)]

/-- **Cauchy's theorem for the damped function**: the number
`e^{2πny} ∫ F(x+iy)/(1-iε(x+iy)) e^{-2πinx} dx` does not depend on `y`. -/
lemma fourier_damped {k : ℝ} {F : ℂ → ℂ} (hF : InD k F) {ε y₁ y₂ : ℝ} (hε : 0 < ε) (h1 : 0 < y₁)
    (h12 : y₁ < y₂) (m1 : MemLp (fun x : ℝ => F (x + y₁ * I)) 2 volume)
    (m2 : MemLp (fun x : ℝ => F (x + y₂ * I)) 2 volume) (n : ℝ) :
    𝓕 (fun x : ℝ => F (x + y₁ * I) * damp ε (x + y₁ * I)) n * exp (2 * Real.pi * n * y₁) =
      𝓕 (fun x : ℝ => F (x + y₂ * I) * damp ε (x + y₂ * I)) n * exp (2 * Real.pi * n * y₂) := by
  set H : ℂ → ℂ := fun z => F z * damp ε z * exp (-(2 * Real.pi * n) * I * z) with hH
  have hHd : DifferentiableOn ℂ H {z | 0 < z.im} :=
    (hF.1.fun_mul (differentiableOn_damp hε.le)).fun_mul (by fun_prop)
  have hexp : ∀ x y : ℝ, exp (-(2 * Real.pi * n) * I * (x + y * I)) =
      exp (((-(2 * Real.pi * (x * n)) : ℝ) : ℂ) * I) * exp (2 * Real.pi * n * y) := by
    intro x y
    rw [← exp_add]; congr 1; push_cast
    linear_combination -(2 * Real.pi * n * y : ℂ) * I_sq
  have hen : ∀ x y : ℝ, ‖exp (-(2 * Real.pi * n) * I * (x + y * I))‖ =
      Real.exp (2 * Real.pi * n * y) := by
    intro x y
    rw [hexp, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_exp]
    congr 1; simp
  have h2 : 0 < y₂ := h1.trans h12
  have e : ∀ y : ℝ, ∫ x : ℝ, H (x + y * I) =
      𝓕 (fun x : ℝ => F (x + y * I) * damp ε (x + y * I)) n * exp (2 * Real.pi * n * y) := by
    intro y
    rw [Real.fourier_eq', ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hH]
    rw [hexp, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      show (-2 * Real.pi * (n * x) : ℝ) = -(2 * Real.pi * (x * n)) by ring]
    ring
  have i : ∀ y : ℝ, 0 < y → MemLp (fun x : ℝ => F (x + y * I)) 2 volume →
      Integrable fun x : ℝ => H (x + y * I) := by
    intro y hy hm
    refine ((integrable_damped hF.1 hε hy hm).norm.mul_const
      (Real.exp (2 * Real.pi * n * y))).mono' (continuous_line hHd hy).aestronglyMeasurable
      (.of_forall fun x => ?_)
    simp only [hH]
    rw [norm_mul, hen]
  rw [← e, ← e]
  refine integral_line_shift hHd h1 h12 (i _ h1 m1) (i _ h2 m2) ?_
  have hσ : (volume : Measure ℝ).prod (volume.restrict (Ioc y₁ y₂)) =
      (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioc y₁ y₂) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hsub : (univ ×ˢ Ioc y₁ y₂ : Set (ℝ × ℝ)) ⊆ uhp := fun p hp => h1.trans hp.2.1
  have hms : MeasurableSet (univ ×ˢ Ioc y₁ y₂ : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioc
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := y₁) (b := y₂)).exists_bound_of_continuousOn
    (f := fun y : ℝ => y ^ (2 - k))
    (continuousOn_id.rpow_const fun y hy => Or.inl (h1.trans_le hy.1).ne')
  obtain ⟨M', hM'⟩ := (isCompact_Icc (a := y₁) (b := y₂)).exists_bound_of_continuousOn
    (f := fun y : ℝ => Real.exp (2 * Real.pi * n * y)) (by fun_prop)
  have hb1 : Integrable (fun p : ℝ × ℝ => ‖F (pt p)‖ ^ 2 * p.2 ^ (k - 2))
      ((volume : Measure ℝ).prod (volume.restrict (Ioc y₁ y₂))) := by
    rw [hσ]; exact hF.2.mono_set hsub
  have hb2 : Integrable (fun p : ℝ × ℝ => (1 + (ε * p.1) ^ 2)⁻¹)
      ((volume : Measure ℝ).prod (volume.restrict (Ioc y₁ y₂))) := by
    have := (integrable_damp_bound hε).mul_prod
      (integrable_const (μ := volume.restrict (Ioc y₁ y₂)) (1 : ℝ))
    simpa using this
  refine ((((hb1.const_mul M).add hb2).const_mul M')).mono' ?_ ?_
  · rw [hσ]
    refine ContinuousOn.aestronglyMeasurable ?_ hms
    exact hHd.continuousOn.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (p.1 : ℂ) + p.2 * I).continuousOn fun p hp => by
      have h5 : 0 < p.2 := hsub hp
      simpa using h5
  · rw [hσ]
    filter_upwards [ae_restrict_mem hms] with p hp
    have hp2 : 0 < p.2 := h1.trans hp.2.1
    have hpI : p.2 ∈ Icc y₁ y₂ := ⟨hp.2.1.le, hp.2.2⟩
    have a1 := hM _ hpI
    have a2 := hM' _ hpI
    have a3 : 0 < p.2 ^ (2 - k) := Real.rpow_pos_of_pos hp2 _
    have a4 : p.2 ^ (k - 2) * p.2 ^ (2 - k) = 1 := by
      rw [← Real.rpow_add hp2]; simp
    have a5 : 0 < p.2 ^ (k - 2) := Real.rpow_pos_of_pos hp2 _
    rw [Real.norm_of_nonneg a3.le] at a1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at a2
    have a6 := norm_damp_sq hε.le (x := p.1) hp2
    have a7 : ‖F (pt p)‖ ^ 2 ≤ M * (‖F (pt p)‖ ^ 2 * p.2 ^ (k - 2)) := by
      have : ‖F (pt p)‖ ^ 2 = p.2 ^ (2 - k) * (‖F (pt p)‖ ^ 2 * p.2 ^ (k - 2)) := by
        linear_combination -‖F (pt p)‖ ^ 2 * a4
      conv_lhs => rw [this]
      gcongr
    have a8 : ‖F (pt p)‖ * ‖damp ε (p.1 + p.2 * I)‖ ≤
        M * (‖F (pt p)‖ ^ 2 * p.2 ^ (k - 2)) + (1 + (ε * p.1) ^ 2)⁻¹ := by
      nlinarith [sq_nonneg (‖F (pt p)‖ - ‖damp ε (p.1 + p.2 * I)‖), sq_nonneg (‖F (pt p)‖),
        sq_nonneg (‖damp ε (p.1 + p.2 * I)‖)]
    simp only [hH, Pi.add_apply]
    rw [norm_mul, norm_mul, hen, mul_comm]
    exact mul_le_mul a2 a8 (by positivity) ((Real.exp_pos _).le.trans a2)

/-! ### The limit `ε → 0` -/

/-- The sequence `ε_j = 1/(j+1)`. -/
noncomputable def epsSeq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

lemma epsSeq_pos (j : ℕ) : 0 < epsSeq j := by rw [epsSeq]; positivity

lemma tendsto_damp (z : ℂ) : Tendsto (fun j => damp (epsSeq j) z) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j => ((epsSeq j : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun j => 1 - I * (epsSeq j : ℂ) * z) atTop (𝓝 1) := by
    have := ((h1.const_mul I).mul_const z).const_sub 1
    simpa using this
  have h3 := h2.inv₀ one_ne_zero
  rwa [inv_one] at h3

lemma memLp_damped {F : ℂ → ℂ} {ε y : ℝ} (hε : 0 ≤ ε) (hy : 0 < y)
    (h2 : MemLp (fun x : ℝ => F (x + y * I)) 2 volume) :
    MemLp (fun x : ℝ => F (x + y * I) * damp ε (x + y * I)) 2 volume := by
  refine h2.mono (h2.aestronglyMeasurable.mul
    (continuous_line (differentiableOn_damp hε) hy).aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_damp_le hε (by simpa using hy))

/-- `F(·+iy)/(1-iε_j(·+iy)) → F(·+iy)` in `L²(ℝ)`. -/
lemma tendsto_damped {F : ℂ → ℂ} {y : ℝ} (hy : 0 < y)
    (h2 : MemLp (fun x : ℝ => F (x + y * I)) 2 volume) :
    Tendsto (fun j => (memLp_damped (epsSeq_pos j).le hy h2).toLp _) atTop
      (𝓝 (h2.toLp fun x : ℝ => F (x + y * I))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
  have e : ∀ j, ‖(memLp_damped (epsSeq_pos j).le hy h2).toLp _ -
      h2.toLp (fun x : ℝ => F (x + y * I))‖ ^ 2 =
      ∫ x : ℝ, ‖F (x + y * I) * damp (epsSeq j) (x + y * I) - F (x + y * I)‖ ^ 2 := by
    intro j
    rw [← MemLp.toLp_sub, ← integral_norm_sq_L2]
    rfl
  have h4 : Tendsto (fun j => ∫ x : ℝ,
      ‖F (x + y * I) * damp (epsSeq j) (x + y * I) - F (x + y * I)‖ ^ 2) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 4 * ‖F (x + y * I)‖ ^ 2)
      (fun j => ?_) (h3.const_mul 4) (fun j => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · exact (((memLp_damped (epsSeq_pos j).le hy h2).sub h2).aestronglyMeasurable.norm.pow 2)
    · rw [Real.norm_of_nonneg (by positivity)]
      have h5 : ‖F (x + y * I) * damp (epsSeq j) (x + y * I) - F (x + y * I)‖ ≤
          2 * ‖F (x + y * I)‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        have := mul_le_of_le_one_right (norm_nonneg (F (x + y * I)))
          (norm_damp_le (epsSeq_pos j).le (z := x + y * I) (by simpa using hy))
        linarith
      calc _ ≤ (2 * ‖F (x + y * I)‖) ^ 2 := by gcongr
        _ = _ := by ring
    · have h5 := (((tendsto_damp (x + y * I)).const_mul (F (x + y * I))).sub_const
        (F (x + y * I))).norm.pow 2
      simpa using h5
  rw [integral_zero] at h4
  have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
  rw [Real.sqrt_zero] at h5
  refine h5.congr fun j => ?_
  rw [Function.comp_apply, ← e, Real.sqrt_sq (norm_nonneg _)]

/-- **The Fourier transforms at two heights**: `g_{y₁}(n) e^{2πny₁} = g_{y₂}(n) e^{2πny₂}` for
almost every `n`, where `g_y` is the Fourier transform of `F(·+iy)` in `L²(ℝ)`. -/
lemma ft_heights {k : ℝ} {F : ℂ → ℂ} (hF : InD k F) {y₁ y₂ : ℝ} (h1 : 0 < y₁)
    (h12 : y₁ < y₂) (m1 : MemLp (fun x : ℝ => F (x + y₁ * I)) 2 volume)
    (m2 : MemLp (fun x : ℝ => F (x + y₂ * I)) 2 volume) :
    ∀ᵐ n : ℝ, ft (m1.toLp _) n * exp (2 * Real.pi * n * y₁) =
      ft (m2.toLp _) n * exp (2 * Real.pi * n * y₂) := by
  have h2 : 0 < y₂ := h1.trans h12
  have t1 := (ft.continuous.tendsto _).comp (tendsto_damped h1 m1)
  have t2 := (ft.continuous.tendsto _).comp (tendsto_damped h2 m2)
  obtain ⟨ns, hns, a1⟩ := (tendstoInMeasure_of_tendsto_Lp t1).exists_seq_tendsto_ae
  obtain ⟨ms, hms, a2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (t2.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have b1 : ∀ᵐ n : ℝ, ∀ j, ft ((memLp_damped (epsSeq_pos j).le h1 m1).toLp _) n =
      𝓕 (fun x : ℝ => F (x + y₁ * I) * damp (epsSeq j) (x + y₁ * I)) n :=
    ae_all_iff.2 fun j => ft_toLp_ae (integrable_damped hF.1 (epsSeq_pos j) h1 m1) _
  have b2 : ∀ᵐ n : ℝ, ∀ j, ft ((memLp_damped (epsSeq_pos j).le h2 m2).toLp _) n =
      𝓕 (fun x : ℝ => F (x + y₂ * I) * damp (epsSeq j) (x + y₂ * I)) n :=
    ae_all_iff.2 fun j => ft_toLp_ae (integrable_damped hF.1 (epsSeq_pos j) h2 m2) _
  filter_upwards [a1, a2, b1, b2] with n c1 c2 c3 c4
  refine tendsto_nhds_unique ((c1.comp hms.tendsto_atTop).mul_const _)
    ((c2.mul_const (exp (2 * Real.pi * n * y₂))).congr fun j => ?_)
  simp only [Function.comp_apply]
  rw [c3, c4, fourier_damped hF (epsSeq_pos _) h1 h12 m1 m2]

/-! ### The theorem -/

/-- For almost every height `y` the function `F(·+iy)` is square integrable. -/
lemma ae_memLp {k : ℝ} {F : ℂ → ℂ} (hF : InD k F) :
    ∀ᵐ y : ℝ ∂(volume.restrict (Ioi 0)), MemLp (fun x : ℝ => F (x + y * I)) 2 volume := by
  have h := hF.2
  rw [IntegrableOn, volume_uhp] at h
  filter_upwards [h.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with y h1 hy
  have hy : 0 < y := hy
  rw [memLp_two_iff_integrable_sq_norm (continuous_line hF.1 hy).aestronglyMeasurable]
  refine (h1.mul_const ((y ^ (k - 2))⁻¹)).congr (.of_forall fun x => ?_)
  have h3 : y ^ (k - 2) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  simp only [pt]
  field_simp

/-- **The theorem of Paley and Wiener for `D_k`, `k > 1`** (Theorem 7.3(3)): every `F` in `D_k` is
`F(z) = ∫_0^∞ φ(n) e^{2πinz} dn` on the upper half-plane, with
`∫_0^∞ |φ(n)|² n^{1-k} dn < ∞`. -/
theorem paley_wiener {k : ℝ} (hk : 1 < k) {F : ℂ → ℂ} (hF : InD k F) :
    ∃ φ, InPhi k φ ∧ ∀ z : ℂ, 0 < z.im → F z = synth φ z := by
  have hk0 : 0 < k := by linarith
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  have hae := ae_memLp hF
  have hne : NeZero μ := ⟨by
    rw [hμ, Ne, Measure.restrict_eq_zero]; simp⟩
  obtain ⟨y₀, hy₀, m0⟩ : ∃ y₀ : ℝ, 0 < y₀ ∧ MemLp (fun x : ℝ => F (x + y₀ * I)) 2 volume := by
    obtain ⟨y, h1, h2⟩ := (hae.and (ae_restrict_mem measurableSet_Ioi)).exists
    exact ⟨y, h2, h1⟩
  set φ : ℝ → ℂ := fun n => ft (m0.toLp _) n * exp (2 * Real.pi * n * y₀) with hφ
  have hφm : AEStronglyMeasurable φ volume :=
    (Lp.aestronglyMeasurable _).mul (by fun_prop : Continuous fun n : ℝ =>
      exp (2 * Real.pi * n * y₀)).aestronglyMeasurable
  -- the Fourier transform at every admissible height
  have hg : ∀ y : ℝ, 0 < y → ∀ m : MemLp (fun x : ℝ => F (x + y * I)) 2 volume,
      ∀ᵐ n : ℝ, ft (m.toLp _) n = φ n * exp (2 * Real.pi * I * n * (y * I)) := by
    intro y hy m
    have h1 : ∀ᵐ n : ℝ, ft (m.toLp _) n * exp (2 * Real.pi * n * y) = φ n := by
      rcases lt_trichotomy y y₀ with h | h | h
      · exact ft_heights hF hy h m m0
      · subst h; exact .of_forall fun n => rfl
      · filter_upwards [ft_heights hF hy₀ h m0 m] with n h2
        exact h2.symm
    filter_upwards [h1] with n h2
    rw [← h2, mul_assoc, ← exp_add]
    have : (2 * Real.pi * n * y + 2 * Real.pi * I * n * (y * I) : ℂ) = 0 := by
      linear_combination (2 * Real.pi * n * y : ℂ) * I_sq
    rw [this, exp_zero, mul_one]
  set H : ℝ × ℝ → ℝ := fun p =>
    ‖φ p.1‖ ^ 2 * (p.2 ^ (k - 2) * Real.exp (-(4 * Real.pi * p.1 * p.2))) with hH
  have hHm : AEStronglyMeasurable H ((volume : Measure ℝ).prod μ) := by
    refine ((hφm.norm.pow 2).comp_fst).mul ?_
    have : Measurable fun p : ℝ × ℝ =>
      p.2 ^ (k - 2) * Real.exp (-(4 * Real.pi * p.1 * p.2)) := by fun_prop
    exact this.aestronglyMeasurable
  have hsq : ∀ y : ℝ, ∀ m : MemLp (fun x : ℝ => F (x + y * I)) 2 volume, 0 < y →
      (fun n => ‖ft (m.toLp _) n‖ ^ 2 * y ^ (k - 2)) =ᵐ[volume] fun n => H (n, y) := by
    intro y m hy
    filter_upwards [hg y hy m] with n h1
    simp only [hH]
    rw [h1, norm_mul, norm_mode, mul_pow, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * -(2 * Real.pi * ((y : ℂ) * I).im * n) = -(4 * Real.pi * n * y) := by
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      push_cast; ring
    rw [this]; ring
  have hHi : Integrable H ((volume : Measure ℝ).prod μ) := by
    rw [integrable_prod_iff' hHm]
    constructor
    · filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with y m hy
      have h1 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
        (Lp.memLp (ft (m.toLp _)))
      exact (h1.mul_const _).congr (hsq y m hy)
    · have h := hF.2
      rw [IntegrableOn, volume_uhp] at h
      refine h.integral_prod_right.congr ?_
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with y m hy
      have hy' : 0 < y := hy
      have h1 : ∫ n, ‖H (n, y)‖ = ∫ n, H (n, y) := integral_congr_ae (.of_forall fun n =>
        Real.norm_of_nonneg (by simp only [hH]; positivity))
      rw [h1, ← integral_congr_ae (hsq y m hy), integral_mul_const, integral_mul_const]
      congr 1
      have h2 := integral_norm_sq_L2 (Lp.memLp (ft (m.toLp fun x : ℝ => F (x + y * I))))
      rw [h2, Lp.toLp_coeFn, LinearIsometryEquiv.norm_map, ← integral_norm_sq_L2 m]
      rfl
  -- `φ` vanishes on the negative frequencies
  have hneg : ∀ᵐ n : ℝ, n ∉ Ioi (0 : ℝ) → φ n = 0 := by
    filter_upwards [hHi.prod_right_ae] with n h1 hn
    by_contra h0
    have hn : n ≤ 0 := not_lt.1 hn
    have hp : 0 < ‖φ n‖ ^ 2 := by have := norm_pos_iff.2 h0; positivity
    refine not_integrableOn_Ioi_rpow (k - 2) ?_
    refine (h1.const_mul ((‖φ n‖ ^ 2)⁻¹)).mono' ?_ ?_
    · exact (measurable_id.pow_const _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy : 0 < y := hy
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [hH]
      rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
      refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
      have : 0 ≤ Real.pi * (-n) * y := by
        have := neg_nonneg.2 hn
        positivity
      linarith
  have hφP : InPhi k φ := by
    refine ⟨hφm.restrict, ?_⟩
    have hG : 0 < Real.Gamma (k - 1) := Real.Gamma_pos_of_pos (by linarith)
    have h1 : IntegrableOn (fun n => ∫ y, H (n, y) ∂μ) (Ioi 0) :=
      hHi.integral_prod_left.integrableOn
    refine IntegrableOn.congr_fun
      (h1.const_mul ((Real.Gamma (k - 1) * (4 * Real.pi) ^ (1 - k))⁻¹)) ?_ measurableSet_Ioi
    intro n hn
    have hn : 0 < n := hn
    simp only [hH]
    rw [integral_const_mul, integral_height hk hn, Real.mul_rpow (by positivity) hn.le]
    have h2 : (4 * Real.pi) ^ (1 - k) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp
  refine ⟨φ, hφP, ?_⟩
  -- the two holomorphic functions agree on almost every horizontal line
  have hhol := differentiableOn_synth hk0 hφP
  have hline : ∀ᵐ y : ℝ ∂μ, ∀ x : ℝ, F (x + y * I) = synth φ (x + y * I) := by
    filter_upwards [hae, hHi.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with y m h2 hy
    have hy : 0 < y := hy
    have h3 : IntegrableOn (fun n => ‖φ n‖ ^ 2 * Real.exp (-(4 * Real.pi * y * n))) (Ioi 0) := by
      refine (h2.const_mul ((y ^ (k - 2))⁻¹)).integrableOn.congr (.of_forall fun n => ?_)
      have h3 : y ^ (k - 2) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
      simp only [hH]
      rw [show 4 * Real.pi * n * y = 4 * Real.pi * y * n by ring]
      field_simp
    obtain ⟨g2, h4⟩ := height_ae hk0 hφP hy h3
    have h5 : g2.toLp (heightFn φ y) = ft (m.toLp fun x : ℝ => F (x + y * I)) := by
      refine Lp.ext (g2.coeFn_toLp.trans ?_)
      filter_upwards [hg y hy m, hneg] with n h6 h7
      rw [h6, heightFn]
      by_cases hn : n ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hn]
      · rw [indicator_of_notMem hn, h7 hn, zero_mul]
    rw [h5, LinearIsometryEquiv.symm_apply_apply] at h4
    have h6 := m.coeFn_toLp.symm.trans h4
    exact congrFun (Continuous.ae_eq_iff_eq volume (continuous_line hF.1 hy)
      (continuous_line hhol hy) |>.1 h6)
  intro z hz
  have hc : ∀ {G : ℂ → ℂ}, DifferentiableOn ℂ G {z | 0 < z.im} →
      ContinuousOn (fun y : ℝ => G (z.re + y * I)) (Ioi 0) := fun hG =>
    hG.continuousOn.comp (by fun_prop : Continuous fun y : ℝ =>
      (z.re : ℂ) + y * I).continuousOn fun y hy => by
        have hy : 0 < y := hy
        simpa using hy
  have h7 := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) (U := Ioi 0)
    (hline.mono fun y h => h z.re) isOpen_Ioi (hc hF.1) (hc hhol) hz
  simpa only [re_add_im] using h7

end ThreeModels
