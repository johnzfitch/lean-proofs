/-
"Two Apparatuses", Theorem 6.6 for the test function `e^{-t}`: a closed formula for the double
series `Σ_{m,n ≥ 1} sin(2πnθ) e^{-μmn}`.

The proof is Poisson summation, `Σ_k g(k) = Σ_m ĝ(m)`, for the even function

  `g(ξ) = (e^{-cθ|ξ|} - e^{-c(1-θ)|ξ|})/(1 - e^{-c|ξ|})`, `c = 4π²/μ`,

which is `Σ_{r ≥ 0} (e^{-c(r+θ)|ξ|} - e^{-c(r+1-θ)|ξ|})` for `ξ ≠ 0` and `1-2θ` for `ξ = 0`. The
integrals of the terms of this series converge absolutely, so `ĝ` can be computed term by term. The
result is `(1/c)(π cot πz + π cot πz̄)` with `z = θ + 2πix/c`, by the partial fractions of the
cotangent, and its values at the integers are the Lambert series, by the `q`-expansion of the
cotangent.
-/
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma

namespace TwoApparatuses

open Complex MeasureTheory Set Filter Topology ComplexConjugate FourierTransform
open scoped Real

/-! ### Integrals of functions of `|v|` -/

lemma integrable_of_abs {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (h : IntegrableOn f (Ioi 0)) (h' : IntegrableOn (fun x => f (-x)) (Ioi 0)) :
    Integrable f := by
  have h1 : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h'
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h

/-- The Fourier transform of `e^{-a|v|}`. -/
lemma fourier_exp_abs {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Integrable (fun v : ℝ => exp (((-2 * π * v * x : ℝ) : ℂ) * I) * exp ((-a * |v| : ℝ) : ℂ)) ∧
    ∫ v : ℝ, exp (((-2 * π * v * x : ℝ) : ℂ) * I) * exp ((-a * |v| : ℝ) : ℂ) =
      1 / (a + 2 * π * x * I) + 1 / (a - 2 * π * x * I) := by
  set f : ℝ → ℂ := fun v =>
    exp (((-2 * π * v * x : ℝ) : ℂ) * I) * exp ((-a * |v| : ℝ) : ℂ) with hf
  set p : ℂ := -(a + 2 * π * x * I) with hp
  set q : ℂ := a - 2 * π * x * I with hq
  have hpre : p.re < 0 := by simp [hp, ha]
  have hqre : 0 < q.re := by simp [hq, ha]
  have h1 : ∀ v ∈ Ioi (0 : ℝ), f v = exp (p * v) := by
    intro v hv
    have hv : 0 < v := hv
    simp only [hf, hp]
    rw [abs_of_pos hv, ← exp_add]
    congr 1; push_cast; ring
  have h2 : ∀ v ∈ Iic (0 : ℝ), f v = exp (q * v) := by
    intro v hv
    have hv : v ≤ 0 := hv
    simp only [hf, hq]
    rw [abs_of_nonpos hv, ← exp_add]
    congr 1; push_cast; ring
  have i1 : IntegrableOn f (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hpre 0).congr_fun (fun v hv => (h1 v hv).symm)
      measurableSet_Ioi
  have i2 : IntegrableOn f (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hqre 0).congr_fun (fun v hv => (h2 v hv).symm)
      measurableSet_Iic
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact i2.union i1
  · rw [← intervalIntegral.integral_Iic_add_Ioi i2 i1,
      setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_congr_fun measurableSet_Iic h2,
      integral_exp_mul_complex_Ioi hpre, integral_exp_mul_complex_Iic hqre]
    simp only [hp, ofReal_zero, mul_zero, exp_zero]
    rw [neg_div_neg_eq, add_comm]

/-! ### Partial fractions of the cotangent -/

lemma tendsto_inv_nat_add (z : ℂ) : Tendsto (fun N : ℕ => 1 / ((N : ℂ) + z)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ‖(N : ℂ) + z‖) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_)
      (tendsto_atTop_add_const_right _ (-‖z‖) tendsto_natCast_atTop_atTop)
    have := norm_sub_le ((N : ℂ) + z) z
    rw [add_sub_cancel_right, Complex.norm_natCast] at this
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine h1.inv_tendsto_atTop.congr fun N => ?_
  rw [one_div, norm_inv, Pi.inv_apply]

/-- `Σ_{r ≥ 0} (1/(r+z) - 1/(r+1-z)) = π cot πz`, as a limit of partial sums. -/
lemma tendsto_cot_partial {z : ℂ} (hz : z ∈ integerComplement) :
    Tendsto (fun N => ∑ r ∈ Finset.range N, (1 / ((r : ℂ) + z) - 1 / ((r : ℂ) + 1 - z))) atTop
      (𝓝 (π * cot (π * z))) := by
  have h1 : ∀ N : ℕ, ∑ r ∈ Finset.range N, (1 / ((r : ℂ) + z) - 1 / ((r : ℂ) + 1 - z)) =
      1 / z + (∑ r ∈ Finset.range N, (1 / (z - (r + 1)) + 1 / (z + (r + 1)))) -
        1 / ((N : ℂ) + z) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have e1 : z - ((N : ℂ) + 1) = -((N : ℂ) + 1 - z) := by ring
      have e2 : z + ((N : ℂ) + 1) = ((N + 1 : ℕ) : ℂ) + z := by push_cast; ring
      rw [e1, e2, one_div_neg_eq_neg_one_div]
      ring
  have h2 : Tendsto (fun N => ∑ r ∈ Finset.range N, (1 / (z - ((r : ℂ) + 1)) +
      1 / (z + ((r : ℂ) + 1)))) atTop (𝓝 (π * cot (π * z) - 1 / z)) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum.tendsto_sum_nat
  have h3 := (h2.const_add (1 / z)).sub (tendsto_inv_nat_add z)
  rw [sub_zero, add_sub_cancel] at h3
  exact h3.congr fun N => (h1 N).symm

/-! ### The function `g` -/

/-- The term `e^{-c(r+θ)|ξ|} - e^{-c(r+1-θ)|ξ|}`. -/
noncomputable def hTerm (θ c : ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-(c * (r + θ)) * s) - Real.exp (-(c * (r + 1 - θ)) * s)

/-- The function `g` as a quotient of difference quotients, which is continuous at `0`. -/
noncomputable def gFun (θ c ξ : ℝ) : ℝ :=
  dslope (fun s => Real.exp (-(c * θ) * s) - Real.exp (-(c * (1 - θ)) * s)) 0 |ξ| /
    dslope (fun s => 1 - Real.exp (-c * s)) 0 |ξ|

variable {θ c : ℝ}

lemma gFun_eq (θ c : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    gFun θ c ξ = (Real.exp (-(c * θ) * |ξ|) - Real.exp (-(c * (1 - θ)) * |ξ|)) /
      (1 - Real.exp (-c * |ξ|)) := by
  have h : |ξ| ≠ 0 := abs_ne_zero.2 hξ
  rw [gFun, dslope_of_ne _ h, dslope_of_ne _ h, slope_def_field, slope_def_field,
    div_div_div_cancel_right₀ (by simpa using h)]
  simp

lemma hasDerivAt_exp_lin (a s : ℝ) :
    HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * s)) s := by
  simpa [mul_comm] using ((hasDerivAt_id s).const_mul a).exp

lemma gFun_zero (θ : ℝ) (hc : 0 < c) : gFun θ c 0 = 1 - 2 * θ := by
  rw [gFun, abs_zero, dslope_same, dslope_same,
    ((hasDerivAt_exp_lin _ 0).fun_sub (hasDerivAt_exp_lin _ 0)).deriv,
    ((hasDerivAt_exp_lin (-c) 0).const_sub 1).deriv]
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp
  ring

lemma gFun_neg (θ c ξ : ℝ) : gFun θ c (-ξ) = gFun θ c ξ := by simp [gFun]

lemma continuous_gFun (θ : ℝ) (hc : 0 < c) : Continuous (gFun θ c) := by
  have h1 : ∀ f : ℝ → ℝ, Differentiable ℝ f → Continuous (dslope f 0) := fun f hf => by
    rw [← continuousOn_univ, continuousOn_dslope univ_mem]
    exact ⟨hf.continuous.continuousOn, hf 0⟩
  refine Continuous.div ?_ ?_ fun ξ => ?_
  · exact (h1 _ (by fun_prop)).comp continuous_abs
  · exact (h1 _ (by fun_prop)).comp continuous_abs
  · rcases eq_or_ne ξ 0 with rfl | h
    · rw [abs_zero, dslope_same, ((hasDerivAt_exp_lin (-c) 0).const_sub 1).deriv]
      simpa using hc.ne'
    · have h2 : 0 < |ξ| := abs_pos.2 h
      rw [dslope_of_ne _ h2.ne', slope_def_field]
      refine div_ne_zero ?_ (by simpa using h2.ne')
      have : Real.exp (-c * |ξ|) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
      simp only [mul_zero, Real.exp_zero]
      linarith

lemma hasSum_hTerm (θ : ℝ) (hc : 0 < c) {s : ℝ} (hs : 0 < s) :
    HasSum (fun r => hTerm θ c r s) ((Real.exp (-(c * θ) * s) - Real.exp (-(c * (1 - θ)) * s)) /
      (1 - Real.exp (-c * s))) := by
  have hq : Real.exp (-c * s) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h1 := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left
    (Real.exp (-(c * θ) * s) - Real.exp (-(c * (1 - θ)) * s))
  rw [div_eq_mul_inv]
  refine h1.congr_fun fun r => ?_
  rw [hTerm, ← Real.exp_nat_mul, sub_mul, ← Real.exp_add, ← Real.exp_add]
  congr 2 <;> ring

/-- `|e^{-as} - e^{-bs}| ≤ |b-a| s e^{-ms}` for `m ≤ a, b`. -/
lemma abs_exp_sub_le {a b m s : ℝ} (ha : m ≤ a) (hb : m ≤ b) (hs : 0 ≤ s) :
    |Real.exp (-a * s) - Real.exp (-b * s)| ≤ |b - a| * (s * Real.exp (-m * s)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm b a]
    exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b * s) ≤ Real.exp (-a * s) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-b * s) = Real.exp (-a * s) * Real.exp (-((b - a) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : 1 - (b - a) * s ≤ Real.exp (-((b - a) * s)) := by
    linarith [Real.add_one_le_exp (-((b - a) * s))]
  have h4 : Real.exp (-a * s) ≤ Real.exp (-m * s) := Real.exp_le_exp.2 (by nlinarith)
  have h5 := Real.exp_pos (-a * s)
  have h6 : 0 ≤ (b - a) * s := mul_nonneg (by linarith) hs
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), h2]
  nlinarith

lemma abs_hTerm_le (hc : 0 < c) (h0 : 0 < θ) (h1 : θ < 1) (r : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |hTerm θ c r s| ≤ c * (s ^ 1 * Real.exp (-(c * (r + min θ (1 - θ))) * s)) := by
  have hm1 := min_le_left θ (1 - θ)
  have hm2 := min_le_right θ (1 - θ)
  have h2 := abs_exp_sub_le (a := c * (r + θ)) (b := c * (r + 1 - θ))
    (m := c * (r + min θ (1 - θ))) (s := s) (by gcongr) (by
      refine mul_le_mul_of_nonneg_left ?_ hc.le; linarith) hs
  rw [hTerm, pow_one]
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hs (Real.exp_pos _).le))
  rw [← mul_sub, abs_mul, abs_of_pos hc]
  refine mul_le_of_le_one_right hc.le (abs_le.2 ⟨?_, ?_⟩) <;> linarith

/-- The integral of `s e^{-ms}` over the line, with `s = |v|`. -/
lemma integral_abs_mul_exp {m : ℝ} (hm : 0 < m) :
    Integrable (fun v : ℝ => |v| ^ 1 * Real.exp (-m * |v|)) ∧
      ∫ v : ℝ, |v| ^ 1 * Real.exp (-m * |v|) = 2 / m ^ 2 := by
  have h1 : IntegrableOn (fun v : ℝ => v ^ 1 * Real.exp (-m * v)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := m)
      (by norm_num) one_pos hm
    simpa using h
  have h2 : IntegrableOn (fun v : ℝ => |v| ^ 1 * Real.exp (-m * |v|)) (Ioi 0) :=
    h1.congr_fun (fun v hv => by rw [abs_of_pos (show 0 < v from hv)]) measurableSet_Ioi
  refine ⟨integrable_of_abs h2 (by simpa only [abs_neg] using h2), ?_⟩
  rw [integral_comp_abs (f := fun v => v ^ 1 * Real.exp (-m * v))]
  have h3 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := m) two_pos hm
  have h4 : ∫ v in Ioi (0 : ℝ), v ^ 1 * Real.exp (-m * v) = 1 / m ^ 2 := by
    have h5 : ∫ v in Ioi (0 : ℝ), v ^ ((2 : ℝ) - 1) * Real.exp (-(m * v)) =
        ∫ v in Ioi (0 : ℝ), v ^ 1 * Real.exp (-m * v) := by
      refine integral_congr_ae (.of_forall fun v => ?_)
      norm_num
    rw [← h5, h3, Real.Gamma_two, mul_one]
    norm_num
  rw [h4]
  ring

/-! ### The Fourier transform of `g` -/

/-- **The Fourier transform of `g`** is `(1/c)(π cot πz + π cot πz̄)`, `z = θ + 2πix/c`. -/
theorem fourier_gFun (hc : 0 < c) (h0 : 0 < θ) (h1 : θ < 1) (x : ℝ) :
    𝓕 (fun ξ => (gFun θ c ξ : ℂ)) x =
      (1 / c) * (π * cot (π * (θ + (2 * π * x / c : ℝ) * I)) +
        π * cot (π * (θ - (2 * π * x / c : ℝ) * I))) := by
  set δ : ℝ := min θ (1 - θ) with hδ
  have hδ0 : 0 < δ := lt_min h0 (by linarith)
  set F : ℕ → ℝ → ℂ := fun r v =>
    exp (((-2 * π * v * x : ℝ) : ℂ) * I) * (hTerm θ c r |v| : ℂ) with hF
  have hm : ∀ r : ℕ, 0 < c * (r + δ) := fun r => by positivity
  have hnorm : ∀ r v, ‖F r v‖ = |hTerm θ c r (|v|)| := fun r v => by
    simp only [hF]
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_eq_abs]
  have hle : ∀ r v, ‖F r v‖ ≤ c * (|v| ^ 1 * Real.exp (-(c * (r + δ)) * |v|)) := fun r v => by
    rw [hnorm]; exact abs_hTerm_le hc h0 h1 r (abs_nonneg v)
  have hcont : ∀ r, Continuous (F r) := fun r => by
    simp only [hF, hTerm]; fun_prop
  have hint : ∀ r, Integrable (F r) := fun r =>
    ((integral_abs_mul_exp (hm r)).1.const_mul c).mono' (hcont r).aestronglyMeasurable
      (.of_forall (hle r))
  have hsum : Summable fun r => ∫ v, ‖F r v‖ := by
    have h2 : ∀ r : ℕ, ∫ v, ‖F r v‖ ≤ 2 / c * (1 / |(r : ℝ) + δ| ^ (2 : ℝ)) := by
      intro r
      refine (integral_mono (hint r).norm ((integral_abs_mul_exp (hm r)).1.const_mul c)
        (hle r)).trans (le_of_eq ?_)
      rw [integral_const_mul, (integral_abs_mul_exp (hm r)).2, abs_of_pos (by positivity),
        Real.rpow_two]
      field_simp
    exact .of_nonneg_of_le (fun r => integral_nonneg fun v => norm_nonneg _) h2
      (((Real.summable_one_div_nat_add_rpow δ 2).2 one_lt_two).mul_left _)
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  -- the sum of the terms is the integrand of the Fourier integral
  have hG : ∫ v, ∑' r, F r v = 𝓕 (fun ξ => (gFun θ c ξ : ℂ)) x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hne : ∀ᵐ v : ℝ, v ≠ 0 := by
      rw [ae_iff]; simp
    refine integral_congr_ae (hne.mono fun v hv => ?_)
    simp only [hF, smul_eq_mul]
    rw [tsum_mul_left, ← ofReal_tsum, (hasSum_hTerm θ hc (abs_pos.2 hv)).tsum_eq, gFun_eq θ c hv]
  rw [hG] at hS
  set z : ℂ := θ + (2 * π * x / c : ℝ) * I with hz
  set z' : ℂ := θ - (2 * π * x / c : ℝ) * I with hz'
  have hre : z.re = θ ∧ z'.re = θ := by simp [hz, hz']
  have hmem : ∀ w : ℂ, w.re = θ → w ∈ integerComplement := by
    rintro w hw ⟨n, rfl⟩
    rw [intCast_re] at hw
    rw [← hw] at h0 h1
    have h2 : (0 : ℤ) < n := by exact_mod_cast h0
    have h3 : n < (1 : ℤ) := by exact_mod_cast h1
    omega
  -- the integrals of the terms
  have hval : ∀ r, ∫ v, F r v = (1 / c) * ((1 / ((r : ℂ) + z) - 1 / ((r : ℂ) + 1 - z)) +
      (1 / ((r : ℂ) + z') - 1 / ((r : ℂ) + 1 - z'))) := by
    intro r
    have hA : 0 < c * (r + θ) := by positivity
    have hB : 0 < c * (r + 1 - θ) := by
      have : (0 : ℝ) ≤ r := r.cast_nonneg
      refine mul_pos hc (by linarith)
    obtain ⟨iA, eA⟩ := fourier_exp_abs hA x
    obtain ⟨iB, eB⟩ := fourier_exp_abs hB x
    have h2 : F r = fun v => exp (((-2 * π * v * x : ℝ) : ℂ) * I) *
        exp ((-(c * (r + θ)) * |v| : ℝ) : ℂ) - exp (((-2 * π * v * x : ℝ) : ℂ) * I) *
        exp ((-(c * (r + 1 - θ)) * |v| : ℝ) : ℂ) := by
      funext v
      simp only [hF, hTerm]
      rw [ofReal_sub, ofReal_exp, ofReal_exp, mul_sub]
    rw [h2, integral_sub iA iB, eA, eB]
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have key : ∀ w : ℂ, 1 / (c * w) = 1 / c * (1 / w) := fun w => by
      rw [one_div_mul_one_div]
    have e1 : ((c * (r + θ) : ℝ) : ℂ) + 2 * π * x * I = c * (r + z) := by
      rw [hz]; push_cast; field_simp; ring
    have e2 : ((c * (r + θ) : ℝ) : ℂ) - 2 * π * x * I = c * (r + z') := by
      rw [hz']; push_cast; field_simp; ring
    have e3 : ((c * (r + 1 - θ) : ℝ) : ℂ) + 2 * π * x * I = c * (r + 1 - z') := by
      rw [hz']; push_cast; field_simp; ring
    have e4 : ((c * (r + 1 - θ) : ℝ) : ℂ) - 2 * π * x * I = c * (r + 1 - z) := by
      rw [hz]; push_cast; field_simp; ring
    rw [e1, e2, e3, e4, key, key, key, key]
    ring
  have h3 := hS.tendsto_sum_nat
  have h4 := ((tendsto_cot_partial (hmem z hre.1)).add
    (tendsto_cot_partial (hmem z' hre.2))).const_mul (1 / (c : ℂ))
  refine tendsto_nhds_unique h3 (h4.congr fun N => ?_)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => (hval r).symm

/-! ### The values at the integers -/

/-- `π cot πz + π cot πz̄ = 4π Σ_{n ≥ 1} sin(2πnθ) e^{-2πnt}` for `z = θ + it`, `t > 0`. -/
lemma cot_add_cot_eq_tsum (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    π * cot (π * (θ + (t : ℂ) * I)) + π * cot (π * (θ - (t : ℂ) * I)) =
      ((4 * π * ∑' n : ℕ+, Real.sin (2 * π * n * θ) * Real.exp (-(2 * π * t) * n) : ℝ) : ℂ) := by
  set z : ℂ := θ + (t : ℂ) * I with hz
  have hzim : 0 < z.im := by simp [hz, ht]
  have h1 : (θ : ℂ) - (t : ℂ) * I = conj z := by simp [hz, sub_eq_add_neg]
  have h2 := pi_mul_cot_pi_q_exp ⟨z, hzim⟩
  simp only at h2
  have h3 : (π : ℂ) * cot (π * conj z) = conj (π * cot (π * z)) := by
    rw [map_mul, conj_ofReal, ← cot_conj, map_mul, conj_ofReal]
  rw [h1, h3, add_conj]
  congr 1
  set q : ℂ := exp (2 * π * I * z) with hq
  have hqe : ∀ n : ℕ, q ^ n = exp ((-(2 * π * t) * n : ℝ) + (2 * π * n * θ : ℝ) * I) := by
    intro n
    rw [hq, ← exp_nat_mul]
    congr 1
    rw [hz]; push_cast
    linear_combination (2 * n * π * t : ℂ) * I_sq
  have hqn : ‖q‖ < 1 := by
    have h4 := hqe 1
    rw [pow_one] at h4
    rw [h4, norm_exp]
    have h5 : 0 < 2 * π * t := by positivity
    have h6 : ((((-(2 * π * t) * (1 : ℕ) : ℝ) : ℂ) + (2 * π * (1 : ℕ) * θ : ℝ) * I)).re =
        -(2 * π * t) := by simp
    rw [h6]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hsum : Summable fun n : ℕ => q ^ n := summable_geometric_of_norm_lt_one hqn
  have him : ∀ n : ℕ, (q ^ n).im = Real.sin (2 * π * n * θ) * Real.exp (-(2 * π * t) * n) := by
    intro n
    rw [hqe, exp_im]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    ring
  have h7 : (∑' n : ℕ, q ^ n).im =
      ∑' n : ℕ+, Real.sin (2 * π * n * θ) * Real.exp (-(2 * π * t) * n) := by
    rw [← (hasSum_im hsum.hasSum).tsum_eq]
    simp only [him]
    have h8 : Summable fun n : ℕ => Real.sin (2 * π * n * θ) * Real.exp (-(2 * π * t) * n) := by
      simpa only [him] using (hasSum_im hsum.hasSum).summable
    rw [tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ => Real.sin (2 * π * n * θ) * Real.exp (-(2 * π * t) * n)),
      h8.tsum_eq_zero_add]
    simp
  rw [h2, ← h7]
  set S := ∑' n : ℕ, q ^ n
  simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    re_ofNat, im_ofNat, zero_mul, mul_im, add_zero, sub_zero, zero_sub]
  ring

/-- `|cot πz + cot πz̄| ≤ 1/(πt)²` for `z = θ + it`. -/
lemma norm_cot_add_cot_le (θ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖π * cot (π * (θ + (t : ℂ) * I)) + π * cot (π * (θ - (t : ℂ) * I))‖ ≤ 1 / (π * t ^ 2) := by
  have hπ := Real.pi_pos
  set a : ℝ := π * θ with ha
  set b : ℝ := π * t with hb
  have hb0 : b ≠ 0 := mul_ne_zero hπ.ne' ht
  have e1 : (π : ℂ) * (θ + (t : ℂ) * I) = a + b * I := by rw [ha, hb]; push_cast; ring
  have e2 : (π : ℂ) * (θ - (t : ℂ) * I) = a - b * I := by rw [ha, hb]; push_cast; ring
  rw [e1, e2, ← mul_add, norm_mul, norm_real, Real.norm_of_nonneg hπ.le]
  have hsin : sin (a + b * I) * sin (a - b * I) =
      ((Real.sin a ^ 2 + Real.sinh b ^ 2 : ℝ) : ℂ) := by
    rw [sin_add, sin_sub, sin_mul_I, cos_mul_I]
    push_cast
    have h1 := Complex.cosh_sq_sub_sinh_sq b
    have h2 := Complex.sin_sq_add_cos_sq a
    linear_combination sin (a : ℂ) ^ 2 * h1 + sinh (b : ℂ) ^ 2 * h2 -
      cos (a : ℂ) ^ 2 * sinh (b : ℂ) ^ 2 * I_sq
  have hsh : b ^ 2 ≤ Real.sinh b ^ 2 := by
    rcases le_total 0 b with h | h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.2 h) 2
    · have h3 := Real.self_le_sinh_iff.2 (neg_nonneg.2 h)
      rw [Real.sinh_neg] at h3
      nlinarith
  have hpos : 0 < Real.sin a ^ 2 + Real.sinh b ^ 2 := by
    have : 0 < b ^ 2 := by positivity
    nlinarith [sq_nonneg (Real.sin a)]
  have hne : sin (a + b * I) * sin (a - b * I) ≠ 0 := by
    rw [hsin]; exact_mod_cast hpos.ne'
  have h4 : cot (a + b * I) + cot (a - b * I) =
      sin ((2 * a : ℝ) : ℂ) / ((Real.sin a ^ 2 + Real.sinh b ^ 2 : ℝ) : ℂ) := by
    rw [cot, cot, div_add_div _ _ (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), hsin]
    congr 1
    rw [show ((2 * a : ℝ) : ℂ) = (a + b * I) + (a - b * I) by push_cast; ring,
      sin_add (a + b * I : ℂ) (a - b * I)]
    ring
  rw [h4, norm_div, norm_real, ← ofReal_sin, norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg hpos.le]
  have hle : |Real.sin (2 * a)| / (Real.sin a ^ 2 + Real.sinh b ^ 2) ≤ 1 / b ^ 2 :=
    div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity)
      (by nlinarith [sq_nonneg (Real.sin a)])
  calc _ ≤ π * (1 / b ^ 2) := by gcongr
    _ = _ := by rw [hb]; field_simp

/-! ### Poisson summation -/

/-- The single series in the two sides of the formula: `T(m) = Σ_{n ≥ 1} sin(2πnθ) e^{-μmn}`. -/
noncomputable def sineLambert (θ μ : ℝ) (m : ℕ+) : ℝ :=
  ∑' n : ℕ+, Real.sin (2 * π * n * θ) * Real.exp (-(μ * m) * n)

/-- **The transformation formula of the Lambert series**, as Poisson summation gives it:
`Σ_{m ≥ 1} T(m) = (π/μ)(1/2-θ) - (1/4) cot πθ + (π/μ) Σ_{k ≥ 1} g(k)`, `c = 4π²/μ`. Both series
converge absolutely. -/
theorem lambert_poisson {μ : ℝ} (hμ : 0 < μ) (h0 : 0 < θ) (h1 : θ < 1) :
    Summable (sineLambert θ μ) ∧ Summable (fun k : ℕ+ => gFun θ (4 * π ^ 2 / μ) k) ∧
    ∑' m : ℕ+, sineLambert θ μ m = π / μ * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ) +
      π / μ * ∑' k : ℕ+, gFun θ (4 * π ^ 2 / μ) k := by
  have hπ := Real.pi_pos
  set c : ℝ := 4 * π ^ 2 / μ with hc
  have hc0 : 0 < c := by positivity
  set G : ℝ → ℂ := fun ξ => (gFun θ c ξ : ℂ) with hG
  have hGc : Continuous G := continuous_ofReal.comp (continuous_gFun θ hc0)
  -- decay of `g`
  have hdec : ∀ ξ : ℝ, 1 ≤ |ξ| → |gFun θ c ξ| ≤
      (4 / (c * min θ (1 - θ)) ^ 2 / (1 - Real.exp (-c))) * |ξ| ^ (-2 : ℝ) := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := fun h => by simp [h] at hξ; linarith
    have hδ : 0 < min θ (1 - θ) := lt_min h0 (by linarith)
    set δ := min θ (1 - θ)
    have hs : 0 < |ξ| := by linarith
    have h2 : ∀ x : ℝ, 0 < x → Real.exp (-x) ≤ 2 / x ^ 2 := fun x hx => by
      have h3 := Real.quadratic_le_exp_of_nonneg hx.le
      rw [Real.exp_neg, inv_eq_one_div]
      exact (div_le_div_iff₀ (Real.exp_pos x) (by positivity)).2 (by nlinarith)
    have h3 : Real.exp (-(c * θ) * |ξ|) ≤ 2 / (c * δ * |ξ|) ^ 2 := by
      refine (Real.exp_le_exp.2 ?_).trans (h2 (c * δ * |ξ|) (by positivity))
      have : c * δ * |ξ| ≤ c * θ * |ξ| := by gcongr; exact min_le_left _ _
      linarith
    have h4 : Real.exp (-(c * (1 - θ)) * |ξ|) ≤ 2 / (c * δ * |ξ|) ^ 2 := by
      refine (Real.exp_le_exp.2 ?_).trans (h2 (c * δ * |ξ|) (by positivity))
      have : c * δ * |ξ| ≤ c * (1 - θ) * |ξ| := by gcongr; exact min_le_right _ _
      linarith
    have h5 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h6 : Real.exp (-c * |ξ|) ≤ Real.exp (-c) := Real.exp_le_exp.2 (by nlinarith)
    have h7 := Real.exp_pos (-(c * θ) * |ξ|)
    have h8 := Real.exp_pos (-(c * (1 - θ)) * |ξ|)
    rw [gFun_eq θ c hξ0, abs_div, abs_of_pos (by linarith : 0 < 1 - Real.exp (-c * |ξ|))]
    have h9 : |Real.exp (-(c * θ) * |ξ|) - Real.exp (-(c * (1 - θ)) * |ξ|)| ≤
        4 / (c * δ * |ξ|) ^ 2 := by
      have : 4 / (c * δ * |ξ|) ^ 2 = 2 / (c * δ * |ξ|) ^ 2 + 2 / (c * δ * |ξ|) ^ 2 := by ring
      rw [this]
      exact abs_sub_le_iff.2 ⟨by linarith [div_nonneg zero_le_two (sq_nonneg (c * δ * |ξ|))],
        by linarith [div_nonneg zero_le_two (sq_nonneg (c * δ * |ξ|))]⟩
    have h10 : 0 < 1 - Real.exp (-c) := by linarith
    refine (div_le_div₀ (by positivity) h9 h10 (by linarith)).trans (le_of_eq ?_)
    rw [Real.rpow_neg hs.le, Real.rpow_two, mul_pow]
    field_simp
  have hO : G =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound
      (4 / (c * min θ (1 - θ)) ^ 2 / (1 - Real.exp (-c))) ?_
    have h2 : ∀ᶠ x : ℝ in cocompact ℝ, 1 ≤ |x| :=
      (tendsto_norm_cocompact_atTop (E := ℝ)).eventually (eventually_ge_atTop 1)
    filter_upwards [h2] with x hx
    rw [hG]
    simp only [norm_real]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hdec x hx
  -- the values of the Fourier transform
  have hval : ∀ m : ℕ+, 𝓕 G (m : ℝ) = ((μ / π * sineLambert θ μ m : ℝ) : ℂ) := by
    intro m
    have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
    rw [hG, fourier_gFun hc0 h0 h1, cot_add_cot_eq_tsum θ (by positivity), sineLambert]
    have h2 : 2 * π * (2 * π * (m : ℝ) / c) = μ * m := by rw [hc]; field_simp; ring
    rw [h2, ← ofReal_one, ← ofReal_div, ← ofReal_mul]
    congr 1
    set S := ∑' n : ℕ+, Real.sin (2 * π * n * θ) * Real.exp (-(μ * m) * n)
    rw [hc]; field_simp
  have hval0 : 𝓕 G 0 = ((μ / (2 * π) * Real.cot (π * θ) : ℝ) : ℂ) := by
    rw [hG, fourier_gFun hc0 h0 h1, hc]
    push_cast
    simp only [mul_zero, zero_div, zero_mul, add_zero, sub_zero]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    have : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    field_simp
    ring
  have hvaln : ∀ x : ℝ, 𝓕 G (-x) = 𝓕 G x := by
    intro x
    rw [hG, fourier_gFun hc0 h0 h1, fourier_gFun hc0 h0 h1]
    have h2 : ((2 * π * -x / c : ℝ) : ℂ) = -((2 * π * x / c : ℝ) : ℂ) := by push_cast; ring
    rw [h2, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  have hsumF : Summable fun n : ℤ => 𝓕 G n := by
    have h2 : Summable fun n : ℤ => c / (4 * π ^ 3) * (1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_int_pow.2 one_lt_two).mul_left _
    refine .of_norm_bounded_eventually h2 ?_
    refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
    by_contra hne
    refine hn ?_
    simp only [mem_ofPred_eq]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hne
    have ht : 2 * π * (n : ℝ) / c ≠ 0 := by positivity
    rw [hG, fourier_gFun hc0 h0 h1, norm_mul, ← ofReal_one, ← ofReal_div, norm_real,
      Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_cot_add_cot_le θ ht) (by positivity)).trans
      (le_of_eq ?_)
    field_simp
    ring
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hGc one_lt_two hO hsumF 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hP
  have hsumG : Summable fun n : ℤ => G n := by
    have h2 := (Real.summable_abs_int_rpow one_lt_two)
    exact summable_of_isBigO h2 (hO.comp_tendsto Int.tendsto_coe_cofinite)
  have hGe : (fun n : ℤ => G n).Even := fun n => by
    simp only [hG]; push_cast; rw [gFun_neg]
  have hFe : (fun n : ℤ => 𝓕 G n).Even := fun n => by
    push_cast; exact hvaln n
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hGe hsumG,
    tsum_int_eq_zero_add_two_mul_tsum_pnat hFe hsumF] at hP
  have hsG : Summable fun k : ℕ+ => gFun θ c k := by
    have h2 : Summable fun k : ℕ+ => G ((k : ℕ) : ℤ) :=
      (hsumG.comp_injective Nat.cast_injective).comp_injective PNat.coe_injective
    have h3 : Summable fun k : ℕ+ => ((gFun θ c k : ℝ) : ℂ) := by simpa [hG] using h2
    exact_mod_cast h3
  have hsT : Summable (sineLambert θ μ) := by
    have h2 : Summable fun k : ℕ+ => 𝓕 G (((k : ℕ) : ℤ) : ℝ) :=
      (hsumF.comp_injective Nat.cast_injective).comp_injective PNat.coe_injective
    have h3 : Summable fun k : ℕ+ => ((μ / π * sineLambert θ μ k : ℝ) : ℂ) := by
      refine h2.congr fun k => ?_
      rw [← hval k]; simp
    have h4 : Summable fun k : ℕ+ => μ / π * sineLambert θ μ k := by exact_mod_cast h3
    refine (h4.mul_left (π / μ)).congr fun k => ?_
    field_simp
  refine ⟨hsT, hsG, ?_⟩
  have e1 : ∑' k : ℕ+, G (((k : ℕ) : ℤ) : ℝ) = ((∑' k : ℕ+, gFun θ c k : ℝ) : ℂ) := by
    rw [ofReal_tsum]; simp [hG]
  have e2 : ∑' k : ℕ+, 𝓕 G (((k : ℕ) : ℤ) : ℝ) =
      ((μ / π * ∑' k : ℕ+, sineLambert θ μ k : ℝ) : ℂ) := by
    rw [← tsum_mul_left, ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [← hval k]; simp
  have e3 : G ((0 : ℤ) : ℝ) = ((1 - 2 * θ : ℝ) : ℂ) := by
    simp only [hG, Int.cast_zero]; rw [gFun_zero θ hc0]
  have e4 : 𝓕 G ((0 : ℤ) : ℝ) = ((μ / (2 * π) * Real.cot (π * θ) : ℝ) : ℂ) := by
    rw [Int.cast_zero]; exact hval0
  rw [e1, e2, e3, e4] at hP
  have hP' : (1 - 2 * θ) + 2 * ∑' k : ℕ+, gFun θ c k = μ / (2 * π) * Real.cot (π * θ) +
      2 * (μ / π * ∑' k : ℕ+, sineLambert θ μ k) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hP
    refine ofReal_injective ?_
    rw [ofReal_add, ofReal_add, ofReal_mul 2, ofReal_mul 2, ofReal_ofNat]
    exact hP
  field_simp at hP' ⊢
  linarith

end TwoApparatuses
