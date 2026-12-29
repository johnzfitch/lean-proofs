/-
"Every Context Casts a Shadow", Remark 4.10, the theorem that it cites: for a function that is
analytic in a strip of half-width `a` around the real axis the trapezoidal rule on the line with the
step `h` has an error of the order `e^{-2πa/h}` (Trefethen and Weideman, Theorem 5.1).

The proof is the one by Poisson's summation formula. The error is the sum of the values `f̂(n/h)`,
`n ≠ 0`, of the Fourier transform, and moving the line of integration to `Im z = ∓a` gives
`|f̂(ξ)| ≤ 2M e^{-2πa|ξ|}`. Here `f` is bounded by `M e^{-|Re z|}` in the closed strip, which is
what Remark 4.10 needs. The general theorem asks for bounded integrals over the horizontal lines.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate
open scoped FourierTransform

/-! ### Functions that are analytic in a strip -/

lemma integrable_exp_neg_abs : Integrable fun x : ℝ => Real.exp (-|x|) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Iic 0) :=
    (integrableOn_exp_Iic 0).congr_fun (fun x hx => by rw [abs_of_nonpos hx, neg_neg])
      measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

lemma integral_exp_neg_abs : ∫ x : ℝ, Real.exp (-|x|) = 2 := by
  rw [integral_comp_abs (f := fun x => Real.exp (-x)), integral_exp_neg_Ioi_zero, mul_one]

variable {f : ℂ → ℂ} {a M : ℝ}

/-- The hypothesis of the theorem of Trefethen and Weideman in the form used here: `f` is analytic
on the closed strip `|Im z| ≤ a` and `|f(z)| ≤ M e^{-|Re z|}` there. -/
structure StripDecay (f : ℂ → ℂ) (a M : ℝ) : Prop where
  holo : DifferentiableOn ℂ f {z | |z.im| ≤ a}
  bound : ∀ z : ℂ, |z.im| ≤ a → ‖f z‖ ≤ M * Real.exp (-|z.re|)

lemma StripDecay.nonneg (h : StripDecay f a M) (ha : 0 ≤ a) : 0 ≤ M := by
  have := (norm_nonneg _).trans (h.bound 0 (by simpa using ha))
  simpa using this

lemma StripDecay.integrable (h : StripDecay f a M) {b : ℝ} (hb : |b| ≤ a) :
    Integrable fun x : ℝ => f (x + b * I) := by
  have hc : Continuous fun x : ℝ => f (x + b * I) :=
    h.holo.continuousOn.comp_continuous (by fun_prop) fun x => by simpa using hb
  refine (integrable_exp_neg_abs.const_mul M).mono' hc.aestronglyMeasurable (.of_forall fun x => ?_)
  simpa using h.bound (x + b * I) (by simpa using hb)

/-- The line of integration may be moved inside the strip, also with a factor `e^{cz}`, `c`
imaginary. -/
lemma StripDecay.integral_shift (h : StripDecay f a M) {b : ℝ} (hb : |b| ≤ a) (ξ : ℝ) :
    ∫ x : ℝ, f x * exp (-(2 * Real.pi * ξ * x) * I) =
      ∫ x : ℝ, f (x + b * I) * exp (-(2 * Real.pi * ξ * (x + b * I)) * I) := by
  have ha : 0 ≤ a := (abs_nonneg b).trans hb
  have hM := h.nonneg ha
  set e : ℂ → ℂ := fun z => exp (-(2 * Real.pi * ξ * z) * I) with he
  have hen : ∀ z : ℂ, ‖e z‖ = Real.exp (2 * Real.pi * ξ * z.im) := fun z => by
    rw [he, norm_exp]
    congr 1
    simp
  set F : ℂ → ℂ := fun z => f z * e z with hF
  have hFd : DifferentiableOn ℂ F {z | |z.im| ≤ a} := h.holo.mul (by
    rw [he]; fun_prop)
  set E := Real.exp (2 * Real.pi * |ξ| * a) with hE
  have hFb : ∀ z : ℂ, |z.im| ≤ a → ‖F z‖ ≤ M * E * Real.exp (-|z.re|) := by
    intro z hz
    have h1 : ‖e z‖ ≤ E := by
      rw [hen, hE, Real.exp_le_exp]
      have h2 : ξ * z.im ≤ |ξ| * a := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _))
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Real.pi)
      linarith
    rw [hF, norm_mul]
    calc _ ≤ M * Real.exp (-|z.re|) * E :=
          mul_le_mul (h.bound z hz) h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hint : ∀ c : ℝ, |c| ≤ a → Integrable fun x : ℝ => F (x + c * I) := by
    intro c hc
    have hcont : Continuous fun x : ℝ => F (x + c * I) :=
      hFd.continuousOn.comp_continuous (by fun_prop) fun x => by simpa using hc
    refine (integrable_exp_neg_abs.const_mul (M * E)).mono' hcont.aestronglyMeasurable
      (.of_forall fun x => ?_)
    simpa using hFb (x + c * I) (by simpa using hc)
  have hmem : ∀ y ∈ uIcc 0 b, |y| ≤ a := fun y hy => by
    have := abs_sub_left_of_mem_uIcc hy
    rw [sub_zero, sub_zero] at this
    exact this.trans hb
  -- Cauchy's theorem on the rectangles
  have h1 : ∀ T : ℝ, (∫ x in (-T)..T, F x) - ∫ x in (-T)..T, F (x + b * I) =
      I * (∫ y in (0 : ℝ)..b, F (-T + y * I)) - I * ∫ y in (0 : ℝ)..b, F (T + y * I) := by
    intro T
    have h2 := integral_boundary_rect_eq_zero_of_differentiableOn F (-T : ℂ) (T + b * I)
      (hFd.mono fun z hz => ?_)
    · simp only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, add_re, mul_re, I_re, mul_zero,
        I_im, zero_mul, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add, ofReal_zero,
        smul_eq_mul, ofReal_neg] at h2
      linear_combination h2
    · rw [mem_reProdIm] at hz
      simpa using hmem z.im (by simpa using hz.2)
  -- the vertical sides tend to zero
  have h3 : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun T : ℝ => I * ∫ y in (0 : ℝ)..b, F (((s * T : ℝ) : ℂ) + y * I)) atTop (𝓝 0) := by
    intro s hs
    have h4 : Tendsto (fun T : ℝ => M * E * Real.exp (-T) * |b - 0|) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (M * E)).mul_const |b - 0|
      simpa using this
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [norm_mul, norm_I, one_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have h5 := hFb (((s * T : ℝ) : ℂ) + y * I)
      (by simpa using hmem y (uIoc_subset_uIcc hy))
    have h6 : |s * T| = T := by
      rcases hs with rfl | rfl <;> simp [abs_of_nonneg hT]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, h6] at h5
    exact h5
  have h5 := intervalIntegral_tendsto_integral (hint 0 (by simpa using ha)) tendsto_neg_atTop_atBot
    tendsto_id
  have h6 := intervalIntegral_tendsto_integral (hint b hb) tendsto_neg_atTop_atBot tendsto_id
  have h7 := h5.sub h6
  have h8 := (h3 (-1) (Or.inr rfl)).sub (h3 1 (Or.inl rfl))
  simp only [ofReal_zero, zero_mul, add_zero, id_eq] at h7
  have h9 := h8.congr fun T => by
    have := h1 T
    push_cast
    simp only [neg_mul, one_mul]
    exact this.symm
  have h10 := tendsto_nhds_unique h7 h9
  rw [sub_zero] at h10
  exact sub_eq_zero.1 h10

/-- The Fourier transform decays exponentially, with the width of the strip as the rate. -/
lemma StripDecay.norm_fourier_le (h : StripDecay f a M) (ha : 0 ≤ a) (ξ : ℝ) :
    ‖∫ x : ℝ, f x * exp (-(2 * Real.pi * ξ * x) * I)‖ ≤
      2 * M * Real.exp (-(2 * Real.pi * a * |ξ|)) := by
  obtain ⟨s, hs, hsξ⟩ : ∃ s : ℝ, |s| ≤ 1 ∧ ξ * s = -|ξ| := by
    rcases le_total 0 ξ with h0 | h0
    · exact ⟨-1, by simp, by rw [abs_of_nonneg h0]; ring⟩
    · exact ⟨1, by simp, by rw [abs_of_nonpos h0]; ring⟩
  have hb : |a * s| ≤ a := by
    rw [abs_mul, abs_of_nonneg ha]; exact mul_le_of_le_one_right ha hs
  rw [h.integral_shift hb ξ]
  have h1 : ∀ x : ℝ, ‖f (x + (a * s : ℝ) * I) *
      exp (-(2 * Real.pi * ξ * (x + (a * s : ℝ) * I)) * I)‖ ≤
        M * Real.exp (-(2 * Real.pi * a * |ξ|)) * Real.exp (-|x|) := by
    intro x
    have h2 := h.bound (x + (a * s : ℝ) * I) (by simpa using hb)
    have h3 : ‖exp (-(2 * Real.pi * ξ * (x + (a * s : ℝ) * I)) * I)‖ =
        Real.exp (-(2 * Real.pi * a * |ξ|)) := by
      rw [norm_exp]
      congr 1
      have : (-(2 * Real.pi * ξ * (x + (a * s : ℝ) * I)) * I : ℂ) =
          ((2 * Real.pi * a * (ξ * s) : ℝ) : ℂ) + ((-(2 * Real.pi * ξ * x) : ℝ) : ℂ) * I := by
        push_cast
        linear_combination (-(2 * Real.pi * ξ * a * s : ℂ)) * I_sq
      rw [this, hsξ]
      simp
    have h4 : ((x : ℂ) + (a * s : ℝ) * I).re = x := by simp
    rw [h4] at h2
    rw [norm_mul, h3]
    calc _ ≤ M * Real.exp (-|x|) * Real.exp (-(2 * Real.pi * a * |ξ|)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (integrable_exp_neg_abs.const_mul _)
    (.of_forall h1)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_neg_abs]
  ring

/-- **The trapezoidal rule on the line for a function that is analytic in a strip** (Trefethen and
Weideman): for the mesh `s + nh`, `n ∈ ℤ`, the error is at most `4M/(e^{2πa/h} - 1)`. -/
theorem StripDecay.trap_error (h : StripDecay f a M) (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    Summable (fun n : ℤ => f ((s + n * δ : ℝ) : ℂ)) ∧
      ‖δ * ∑' n : ℤ, f ((s + n * δ : ℝ) : ℂ) - ∫ x : ℝ, f x‖ ≤
        4 * M / (Real.exp (2 * Real.pi * a / δ) - 1) := by
  have hM := h.nonneg ha.le
  have hπ := Real.pi_pos
  set φ : ℝ → ℂ := fun x => δ * f ((δ * x : ℝ) : ℂ) with hφ
  have hfc : Continuous fun x : ℝ => f x :=
    h.holo.continuousOn.comp_continuous (by fun_prop) fun x => by simpa using ha.le
  have hφc : Continuous φ := continuous_const.mul (hfc.comp (by fun_prop : Continuous (δ * ·)))
  have hφb : ∀ x : ℝ, ‖φ x‖ ≤ δ * M * Real.exp (-(δ * |x|)) := by
    intro x
    have h1 := h.bound ((δ * x : ℝ) : ℂ) (by simpa using ha.le)
    rw [ofReal_re, abs_mul, abs_of_pos hδ] at h1
    rw [hφ, norm_mul, norm_real, Real.norm_of_nonneg hδ.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hδ.le
  -- the Fourier transform of `φ`
  have hF : ∀ ξ : ℝ, 𝓕 φ ξ = ∫ x : ℝ, f x * exp (-(2 * Real.pi * (ξ / δ) * x) * I) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h1 := Measure.integral_comp_mul_left
      (fun x : ℝ => f x * exp (-(2 * Real.pi * (ξ / δ) * x) * I)) δ
    rw [abs_of_pos (inv_pos.2 hδ)] at h1
    have h2 : ∫ x : ℝ, f x * exp (-(2 * Real.pi * (ξ / δ) * x) * I) = (δ : ℂ) *
        ∫ x : ℝ, f ((δ * x : ℝ) : ℂ) * exp (-(2 * Real.pi * (ξ / δ) * (δ * x : ℝ)) * I) := by
      rw [h1, real_smul, ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hδ.ne'),
        one_mul]
    rw [h2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hφ, smul_eq_mul]
    have h3 : ((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I =
        -(2 * Real.pi * (ξ / δ) * (δ * x : ℝ)) * I := by
      have : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
      push_cast
      field_simp
    rw [h3]
    ring
  have hF0 : 𝓕 φ 0 = ∫ x : ℝ, f x := by
    rw [hF]; simp
  set q := Real.exp (-(2 * Real.pi * a / δ)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < 2 * Real.pi * a / δ := by positivity
    linarith)
  have hFb : ∀ n : ℤ, ‖𝓕 φ n‖ ≤ 2 * M * q ^ n.natAbs := by
    intro n
    rw [hF]
    have h1 := h.norm_fourier_le ha.le (n / δ)
    push_cast at h1
    refine h1.trans (le_of_eq ?_)
    rw [hq, ← Real.exp_nat_mul, abs_div, abs_of_pos hδ, Nat.cast_natAbs, Int.cast_abs]
    congr 2
    ring
  have hgeo : Summable fun n : ℕ => 2 * M * q ^ n :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left _
  have hgeo1 : Summable fun n : ℕ => 2 * M * q ^ (n + 1) := (summable_nat_add_iff 1).2 hgeo
  have hsumF : Summable fun n : ℤ => ‖𝓕 φ n‖ := by
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeo
      simpa using hFb n
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeo1
      have h1 := hFb (-(n + 1 : ℤ))
      rwa [Int.natAbs_neg, show ((n : ℤ) + 1).natAbs = n + 1 by omega] at h1
  have hO : φ =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (δ * M * (2 / δ ^ 2)) ?_
    have h0 : ∀ᶠ x : ℝ in cocompact ℝ, x ≠ 0 := by
      have := (finite_singleton (0 : ℝ)).isCompact.compl_mem_cocompact
      filter_upwards [this] with x hx using hx
    filter_upwards [h0] with x hx
    have hx0 : 0 < |x| := abs_pos.2 hx
    have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ δ * |x|)
    have h2 : |x| ^ (-(2 : ℝ)) = (|x| ^ 2)⁻¹ := by
      rw [Real.rpow_neg hx0.le]; norm_num
    refine (hφb x).trans ?_
    rw [h2, Real.norm_of_nonneg (by positivity), mul_assoc (δ * M)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (2 / δ ^ 2 * (|x| ^ 2)⁻¹)⁻¹ = (δ * |x|) ^ 2 / 2 := by field_simp
      _ ≤ _ := le_trans (by have : 0 < δ * |x| := by positivity
                            linarith) h1
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hφc one_lt_two hO hsumF.of_norm
    (s / δ)
  have hval : ∀ n : ℤ, φ (s / δ + n) = δ * f ((s + n * δ : ℝ) : ℂ) := fun n => by
    simp only [hφ]
    congr 3
    field_simp
  simp_rw [hval] at hP
  rw [tsum_mul_left] at hP
  constructor
  · have h1 : Summable fun n : ℤ => (δ : ℂ) * f ((s + n * δ : ℝ) : ℂ) := by
      simp_rw [← hval]
      have h2 := (isBigO_norm_restrict_cocompact ⟨φ, hφc⟩ two_pos hO
        ⟨{s / δ}, isCompact_singleton⟩).comp_tendsto Int.tendsto_coe_cofinite
      refine Summable.of_norm_bounded (summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
        h2) fun n => ?_
      exact ContinuousMap.norm_coe_le_norm
        (((⟨φ, hφc⟩ : C(ℝ, ℂ)).comp (ContinuousMap.addRight (n : ℝ))).restrict {s / δ})
        ⟨s / δ, rfl⟩
    exact (summable_mul_left_iff (by exact_mod_cast hδ.ne')).1 h1
  · set c : ℤ → ℂ := fun n => 𝓕 φ n * fourier n ((s / δ : ℝ) : UnitAddCircle) with hc
    have hcn : ∀ n, ‖c n‖ = ‖𝓕 φ n‖ := fun n => by
      rw [hc, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    have hcs : Summable c := Summable.of_norm (hsumF.congr fun n => (hcn n).symm)
    have h1 : Summable fun n : ℕ => c n := hcs.comp_injective Nat.cast_injective
    have h2 : Summable fun n : ℕ => c (-(n + 1 : ℤ)) :=
      hcs.comp_injective fun m n hmn => by simpa using hmn
    have h3 : ∑' n : ℤ, c n = (c 0 + ∑' n : ℕ, c ((n : ℤ) + 1)) + ∑' n : ℕ, c (-(n + 1 : ℤ)) := by
      rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add]
      simp
    have h4 : c 0 = ∫ x : ℝ, f x := by
      rw [hc]; simp only [Int.cast_zero, hF0, fourier_zero, mul_one]
    have h5 : ∀ e : ℕ → ℤ, (∀ n, (e n).natAbs = n + 1) →
        ‖∑' n : ℕ, c (e n)‖ ≤ 2 * M * (q / (1 - q)) := by
      intro e he
      have h6 : HasSum (fun n : ℕ => 2 * M * q ^ (n + 1)) (2 * M * (q / (1 - q))) := by
        have := ((hasSum_geometric_of_lt_one hq0.le hq1).mul_left q).mul_left (2 * M)
        rw [← div_eq_mul_inv] at this
        exact this.congr_fun fun n => by rw [pow_succ']
      refine tsum_of_norm_bounded h6 fun n => ?_
      rw [hcn, ← he n]
      exact hFb (e n)
    have h6 := h5 (fun n => (n : ℤ) + 1) fun n => by omega
    have h7 := h5 (fun n => -(n + 1 : ℤ)) fun n => by omega
    rw [hP, h3, h4]
    have h8 : ∀ x y z : ℂ, x + y + z - x = y + z := fun x y z => by ring
    rw [h8]
    refine (norm_add_le _ _).trans ((add_le_add h6 h7).trans (le_of_eq ?_))
    have h9 : Real.exp (2 * Real.pi * a / δ) = q⁻¹ := by rw [hq, ← Real.exp_neg, neg_neg]
    have h10 : 1 - q ≠ 0 := by linarith
    have h11 : q⁻¹ - 1 ≠ 0 := by
      have := (one_lt_inv₀ hq0).2 hq1
      linarith
    rw [h9]
    field_simp
    ring

end ContextShadow
