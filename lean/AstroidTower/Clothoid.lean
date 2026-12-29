/-
"The Astroid Tower", Lemma 8.3: on the imaginary axis the half-line Gaussian `J₊(b, iy)` is the
vector from the point `P(v)` of the clothoid to its asymptotic point, up to a factor of absolute
value `1/√(2y)`. The convergence of the clothoid to `(1 + i)/2` follows.

The paper rotates the path of integration. Here the formula
`e^{-πb²/4t} J₊(b, t) = 1/(2√t) - 1/(2t) ∫₀^b e^{-πβ²/4t} dβ` is proved for `Re t > 0` from the
differential equation of `J₊` in `b`, and `t` goes to `iy` by dominated convergence.
-/
import AstroidTower.Chamber
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace AstroidTower

open MeasureTheory Set Filter Topology Complex
open scoped Real

/-- The clothoid `P(v) = ∫₀^v e^{iπσ²/2} dσ`. -/
noncomputable def clothoid (v : ℝ) : ℂ := ∫ σ in (0 : ℝ)..v, cexp (I * π * σ ^ 2 / 2)

/-- The asymptotic point `P_∞ = (1 + i)/2` of the clothoid. -/
noncomputable def clothoidInf : ℂ := (1 + I) / 2

/-! ### The differential equation in `b` -/

lemma integrableOn_mul_kernel {t : ℂ} (ht : 0 < t.re) (b : ℝ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) * cexp (-π * t * x ^ 2 - π * b * x)) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_kernel (b := ((b - 1 / π : ℝ) : ℂ)) (Or.inl ht)).norm
    (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_))
  have hx : (0 : ℝ) < x := hx
  rw [norm_mul, norm_kernel, norm_kernel, Complex.norm_real, Real.norm_of_nonneg hx.le,
    Complex.ofReal_re, Complex.ofReal_re]
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc x * Real.exp (-π * t.re * x ^ 2 - π * b * x)
      ≤ Real.exp x * Real.exp (-π * t.re * x ^ 2 - π * b * x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-π * t.re * x ^ 2 - π * (b - 1 / π) * x) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring

/-- Integration by parts: `2πt ∫ x e^{-πtx²-πbx} dx = 1 - πb J₊(b, t)`. -/
lemma integral_mul_kernel {t : ℂ} (ht : 0 < t.re) (b : ℝ) :
    2 * π * t * ∫ x in Ioi (0 : ℝ), (x : ℂ) * cexp (-π * t * x ^ 2 - π * b * x) =
      1 - π * b * Jplus b t := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => cexp (-π * t * x ^ 2 - π * b * x))
      (-(2 * π * t) * (x * cexp (-π * t * x ^ 2 - π * b * x)) -
        π * b * cexp (-π * t * x ^ 2 - π * b * x)) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℂ => cexp (-π * t * z ^ 2 - π * b * z))
        (cexp (-π * t * (x : ℂ) ^ 2 - π * b * x) * (-π * t * (2 * (x : ℂ)) - π * b * 1)) x := by
      refine HasDerivAt.cexp (HasDerivAt.sub ?_ ((hasDerivAt_id _).const_mul _))
      simpa using (hasDerivAt_pow 2 (x : ℂ)).const_mul (-π * t)
    refine h1.comp_ofReal.congr_deriv ?_
    ring
  have i1 := (integrableOn_mul_kernel ht b).const_mul (-(2 * π * t))
  have i2 := (integrableOn_kernel (b := (b : ℂ)) (Or.inl ht))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) (i1.sub (i2.const_mul (π * b)))
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ => hd x)
      (i1.sub (i2.const_mul (π * b))) i2)
  rw [integral_sub i1 (i2.const_mul _), integral_const_mul, integral_const_mul] at h
  simp only [ofReal_zero, mul_zero, sub_zero, Complex.exp_zero, zero_sub, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  rw [Jplus]
  linear_combination -h

/-- `∂J₊/∂b = -π ∫ x e^{-πtx²-πbx} dx` for `Re t > 0` and real `b`. -/
lemma hasDerivAt_Jplus {t : ℂ} (ht : 0 < t.re) (b : ℝ) :
    HasDerivAt (fun b : ℝ => Jplus b t)
      (-π * ∫ x in Ioi (0 : ℝ), (x : ℂ) * cexp (-π * t * x ^ 2 - π * b * x)) b := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (b x : ℝ) => cexp (-π * t * x ^ 2 - π * b * x))
    (F' := fun (b x : ℝ) => -π * (x * cexp (-π * t * x ^ 2 - π * b * x)))
    (bound := fun x => π * ‖(x : ℂ) * cexp (-π * t * x ^ 2 - π * ((b - 1 : ℝ) : ℂ) * x)‖)
    (x₀ := b) (s := Ioi (b - 1)) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun b => by fun_prop) (integrableOn_kernel (Or.inl ht)) (by fun_prop)
    ?_ ((integrableOn_mul_kernel ht (b - 1)).norm.const_mul π) ?_
  · refine h.2.congr_deriv ?_
    rw [integral_const_mul]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx b' hb' => ?_)
    have hx : (0 : ℝ) < x := hx
    have hb' : b - 1 < b' := hb'
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_mul,
      norm_mul, norm_kernel, norm_kernel, Complex.ofReal_re, Complex.ofReal_re]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (norm_nonneg _)) Real.pi_pos.le
    have h1 : π * (b - 1) * x ≤ π * b' * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb'.le Real.pi_pos.le) hx.le
    linarith
  · refine ae_of_all _ fun x b' _ => ?_
    have h1 : HasDerivAt (fun z : ℂ => cexp (-π * t * x ^ 2 - π * z * x))
        (cexp (-π * t * (x : ℂ) ^ 2 - π * b' * x) * (-(π * 1 * x))) b' :=
      HasDerivAt.cexp ((((hasDerivAt_id _).const_mul _).mul_const _).const_sub _)
    refine h1.comp_ofReal.congr_deriv ?_
    ring

/-- For `Re t > 0` and real `b`:
`e^{-πb²/4t} J₊(b, t) = (1/t)^{1/2}/2 - 1/(2t) ∫₀^b e^{-πβ²/4t} dβ`. This is the formula
`J₊ = e^{z²} erfc(z)/(2√t)`, `z = b√π/(2√t)`, of the proof of Proposition 8.1. -/
theorem Jplus_closed {t : ℂ} (ht : 0 < t.re) (b : ℝ) :
    cexp (-π * b ^ 2 / (4 * t)) * Jplus b t =
      (1 / t) ^ (1 / 2 : ℂ) / 2 - 1 / (2 * t) * ∫ β in (0 : ℝ)..b, cexp (-π * β ^ 2 / (4 * t)) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd : ∀ b : ℝ, HasDerivAt (fun b : ℝ => cexp (-π * b ^ 2 / (4 * t)) * Jplus b t)
      (-(1 / (2 * t)) * cexp (-π * b ^ 2 / (4 * t))) b := by
    intro b
    have h1 : HasDerivAt (fun z : ℂ => cexp (-π * z ^ 2 / (4 * t)))
        (cexp (-π * (b : ℂ) ^ 2 / (4 * t)) * (-π * (2 * (b : ℂ)) / (4 * t))) b := by
      refine HasDerivAt.cexp (HasDerivAt.div_const ?_ _)
      simpa using (hasDerivAt_pow 2 (b : ℂ)).const_mul (-π : ℂ)
    refine (h1.comp_ofReal.mul (hasDerivAt_Jplus ht b)).congr_deriv ?_
    have h2 := integral_mul_kernel ht b
    have h3 : ∫ x in Ioi (0 : ℝ), (x : ℂ) * cexp (-π * t * x ^ 2 - π * b * x) =
        (1 - π * b * Jplus b t) / (2 * π * t) :=
      eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero two_ne_zero hπ) ht0) (by rw [mul_comm]; exact h2)
    rw [h3]; field_simp; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b) (fun x _ => hd x)
    ((by fun_prop : Continuous fun b : ℝ =>
      -(1 / (2 * t)) * cexp (-π * b ^ 2 / (4 * t))).intervalIntegrable _ _)
  have h0 : Jplus (0 : ℝ) t = (1 / t) ^ (1 / 2 : ℂ) / 2 := by
    have h1 := integral_gaussian_complex_Ioi (b := π * t)
      (by rw [Complex.re_ofReal_mul]; positivity)
    have h2 : (π / (π * t) : ℂ) = 1 / t := by field_simp
    rw [h2] at h1
    rw [← h1, Jplus]
    congr 1; ext x; congr 1; push_cast; ring
  rw [intervalIntegral.integral_const_mul, h0] at h
  simp only [ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, Complex.exp_zero, one_mul] at h
  linear_combination -h

/-! ### The imaginary axis -/

/-- The open half plane `Re t > 0`, on which `J₊(b, ·)` is defined for every `b`. -/
def halfPlane : Set ℂ := {t | 0 < t.re}

lemma neBot_halfPlane {y : ℝ} : (𝓝[halfPlane] (I * y)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, halfPlane, Complex.closure_setOfPred_lt_re]
  simp

/-- For `b > 0` the integral `J₊(b, iy)` converges absolutely, and it is the limit of `J₊(b, t)` as
`t → iy` in the half plane `Re t > 0`. -/
theorem Jplus_continuation {b : ℝ} (hb : 0 < b) (y : ℝ) :
    IntegrableOn (fun x : ℝ => cexp (-π * (I * y) * x ^ 2 - π * b * x)) (Ioi 0) ∧
      Tendsto (Jplus b) (𝓝[halfPlane] (I * y)) (𝓝 (Jplus b (I * y))) := by
  refine ⟨integrableOn_kernel (Or.inr ⟨by simp, by simpa using hb⟩), ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun x => Real.exp (-(π * b) * x))
    (Eventually.of_forall fun t => by fun_prop) ?_
    (exp_neg_integrableOn_Ioi 0 (mul_pos Real.pi_pos hb)) (ae_of_all _ fun x => ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun x => ?_
    have ht : 0 < t.re := ht
    rw [norm_kernel, Complex.ofReal_re]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ π * t.re * x ^ 2 := by positivity
    linarith
  · have h : Continuous fun t : ℂ => cexp (-π * t * x ^ 2 - π * b * x) := by fun_prop
    exact (h.tendsto _).mono_left nhdsWithin_le_nhds

lemma Jplus_closed_imag {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    cexp (-π * b ^ 2 / (4 * (I * y))) * Jplus b (I * y) =
      (1 / (I * y)) ^ (1 / 2 : ℂ) / 2 -
        1 / (2 * (I * y)) * ∫ β in (0 : ℝ)..b, cexp (-π * β ^ 2 / (4 * (I * y))) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h0 : (I * y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hy'
  have := neBot_halfPlane (y := y)
  have hc : ∀ x : ℝ, ContinuousAt (fun t : ℂ => cexp (-π * x ^ 2 / (4 * t))) (I * y) := fun x =>
    (ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (by norm_num) h0)).cexp
  have h1 : Tendsto (fun t => cexp (-π * b ^ 2 / (4 * t)) * Jplus b t) (𝓝[halfPlane] (I * y))
      (𝓝 (cexp (-π * b ^ 2 / (4 * (I * y))) * Jplus b (I * y))) :=
    ((hc b).tendsto.mono_left nhdsWithin_le_nhds).mul (Jplus_continuation hb y).2
  have h2 : Tendsto (fun t : ℂ => ∫ β in (0 : ℝ)..b, cexp (-π * β ^ 2 / (4 * t)))
      (𝓝[halfPlane] (I * y)) (𝓝 (∫ β in (0 : ℝ)..b, cexp (-π * β ^ 2 / (4 * (I * y))))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun t => (by fun_prop : Continuous fun β : ℝ =>
        cexp (-π * β ^ 2 / (4 * t))).aestronglyMeasurable) ?_ (by simp)
      (ae_of_all _ fun x _ => (hc x).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun x _ => ?_
    have ht : 0 < t.re := ht
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have e : (-π * x ^ 2 / (4 * t) : ℂ) = ((-(π * x ^ 2 / 4) : ℝ) : ℂ) * t⁻¹ := by
      push_cast; field_simp
    rw [e, Complex.re_ofReal_mul, Complex.inv_re]
    have : 0 ≤ π * x ^ 2 / 4 * (t.re / normSq t) :=
      mul_nonneg (by positivity) (div_nonneg ht.le (normSq_nonneg t))
    linarith
  have h3 : ContinuousAt (fun t : ℂ => (1 / t) ^ (1 / 2 : ℂ) / 2) (I * y) := by
    have hinv : ContinuousAt (fun t : ℂ => 1 / t) (I * y) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) h0
    refine ContinuousAt.div_const (hinv.cpow continuousAt_const (Or.inr ?_)) _
    have h4 : (I * y : ℂ).im = y := by simp
    rw [one_div, Complex.inv_im, h4]
    have : 0 < normSq (I * y : ℂ) := normSq_pos.2 h0
    exact div_ne_zero (neg_ne_zero.2 hy.ne') this.ne'
  have h4 : ContinuousAt (fun t : ℂ => 1 / (2 * t)) (I * y) :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero two_ne_zero h0)
  refine tendsto_nhds_unique (h1.congr' ?_) ((h3.tendsto.mono_left nhdsWithin_le_nhds).sub
    ((h4.tendsto.mono_left nhdsWithin_le_nhds).mul h2))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Jplus_closed ht b

/-- **Lemma 8.3** (clothoid kernel). For `b, y > 0` and `v = b/√(2y)`,
`J₊(b, iy) = (-i/√(2y)) e^{-iπv²/2} (P_∞ - P(v))`. The left side is the integral at `t = iy`, which
by `Jplus_continuation` converges absolutely and is the continuation of `J₊` to the imaginary
axis. -/
theorem clothoid_kernel {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    Jplus b (I * y) = -I / √(2 * y) * cexp (-I * π * (b / √(2 * y)) ^ 2 / 2) *
      (clothoidInf - clothoid (b / √(2 * y))) := by
  set s : ℝ := √(2 * y) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 2 * y := Real.sq_sqrt (by positivity)
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hsc : (2 * (I * y) : ℂ) = I * s ^ 2 := by
    have : ((s ^ 2 : ℝ) : ℂ) = ((2 * y : ℝ) : ℂ) := by rw [hs2]
    push_cast at this; rw [this]; ring
  have hexp : ∀ x : ℝ, (-π * x ^ 2 / (4 * (I * y)) : ℂ) = I * π * ((x / s : ℝ) : ℂ) ^ 2 / 2 := by
    intro x
    rw [show (4 * (I * y) : ℂ) = 2 * (I * s ^ 2) by rw [← hsc]; ring]
    push_cast
    field_simp
    linear_combination (-(x : ℂ) ^ 2) * I_sq
  have hroot : (1 / (I * y) : ℂ) ^ (1 / 2 : ℂ) = (1 - I) / s := by
    have h1 : (1 / (I * y) : ℂ) = ((1 - I) / s) ^ 2 := by
      have h2 : (I * y : ℂ) = I * s ^ 2 / 2 := by rw [← hsc]; ring
      rw [h2]
      field_simp
      linear_combination (2 - I) * I_sq
    have h3 : 0 < ((1 - I) / s : ℂ).re := by
      rw [Complex.div_ofReal_re]; simp [hs0]
    rw [h1, one_div]
    exact Complex.sq_cpow_two_inv h3
  have h := Jplus_closed_imag hb hy
  have hint : ∫ β in (0 : ℝ)..b, cexp (-π * β ^ 2 / (4 * (I * y))) = s * clothoid (b / s) := by
    simp only [hexp]
    rw [intervalIntegral.integral_comp_div (fun σ : ℝ => cexp (I * π * (σ : ℂ) ^ 2 / 2)) hs0.ne',
      zero_div, clothoid, Complex.real_smul]
  rw [hint, hexp, hroot, hsc] at h
  have hE : cexp (I * π * ((b / s : ℝ) : ℂ) ^ 2 / 2) ≠ 0 := Complex.exp_ne_zero _
  have hE' : cexp (-I * π * ((b : ℂ) / s) ^ 2 / 2) =
      (cexp (I * π * ((b / s : ℝ) : ℂ) ^ 2 / 2))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [hE', clothoidInf]
  field_simp
  field_simp at h
  linear_combination -I * h + (2 * cexp (I * π * ((b / s : ℝ) : ℂ) ^ 2 / 2) * Jplus b (I * y) * s +
    I) * I_sq

/-! ### The asymptotic point and the unit tangent -/

lemma norm_Jplus_le {b : ℝ} (hb : 0 < b) (y : ℝ) : ‖Jplus b (I * y)‖ ≤ 1 / (π * b) := by
  have hπb : 0 < π * b := by positivity
  calc ‖Jplus b (I * y)‖ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(π * b) * x) := by
        refine norm_integral_le_of_norm_le (exp_neg_integrableOn_Ioi 0 hπb)
          (ae_of_all _ fun x => ?_)
        rw [norm_kernel]
        refine Real.exp_le_exp.2 (le_of_eq ?_)
        simp
    _ = 1 / (π * b) := by
        have h := integral_exp_mul_Ioi (a := -(π * b)) (by linarith) 0
        rw [h]; simp

/-- The point `P_∞ = (1 + i)/2` is the limit of the clothoid `P(v)` as `v → ∞`. This is the value of
the Fresnel integrals, here a consequence of Lemma 8.3. -/
theorem tendsto_clothoid : Tendsto clothoid atTop (𝓝 clothoidInf) := by
  have h2 : ∀ v : ℝ, 0 < v → ‖clothoid v - clothoidInf‖ ≤ 1 / (π * v) := by
    intro v hv
    have h := clothoid_kernel hv (by norm_num : (0 : ℝ) < 1 / 2)
    have h3 : √(2 * (1 / 2) : ℝ) = 1 := by norm_num
    rw [h3, div_one, ofReal_one, div_one] at h
    have h4 := norm_Jplus_le hv (1 / 2)
    rw [h, norm_mul, norm_mul, norm_neg, norm_I, one_mul] at h4
    have h5 : ‖cexp (-I * π * (v : ℂ) ^ 2 / 2)‖ = 1 := by
      have : (-I * π * (v : ℂ) ^ 2 / 2) = ((-π * v ^ 2 / 2 : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rwa [div_one, h5, one_mul, norm_sub_rev] at h4
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun v => norm_nonneg _)
    ((eventually_gt_atTop 0).mono h2) ?_
  have h6 : Tendsto (fun v : ℝ => π * v) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  simp only [one_div]
  exact h6.inv_tendsto_atTop

/-- `e^{iπv²/2}` is the unit tangent of the clothoid at `P(v)`. -/
theorem hasDerivAt_clothoid (v : ℝ) :
    HasDerivAt clothoid (cexp (I * π * v ^ 2 / 2)) v ∧ ‖cexp (I * π * (v : ℂ) ^ 2 / 2)‖ = 1 := by
  have hc : Continuous fun σ : ℝ => cexp (I * π * σ ^ 2 / 2) := by fun_prop
  refine ⟨intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt, ?_⟩
  have : (I * π * (v : ℂ) ^ 2 / 2) = ((π * v ^ 2 / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

end AstroidTower
