/-
"Three Models, One Forcing": the integral `∫ (A+ix)^{-a} (B-ix)^{-b} e^{-ihx} dx`, `h ≥ 0`.

For `h = 0` it is the integral of the `c`-function (Theorem 3.4), for `h > 0` the radial part of a
Jacquet integral (Theorem 4.2), and with general scales `A, B > 0` it enters the matrix coefficient
of Theorem 5.9. For `Re a > 1` and `Re b > 0` it is computed from the Laplace integrals of the two
factors and Fourier inversion for the first. The other exponents with `Re (a+b) > 1` follow from two
recursions, `A+B = (A+ix) + (B-ix)` and an integration by parts, in place of the analytic
continuation in the paper.
-/
import ThreeModels.Tricomi
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology
open scoped FourierTransform

/-- The integrand `(A+ix)^{-a} (B-ix)^{-b} e^{-ihx}`. -/
noncomputable def pairFn (A B : ℝ) (a b : ℂ) (h x : ℝ) : ℂ :=
  (A + x * I) ^ (-a) * (B - x * I) ^ (-b) * exp (-(h * x) * I)

/-- The integral `∫ (A+ix)^{-a} (B-ix)^{-b} e^{-ihx} dx`. -/
noncomputable def pairInt (A B : ℝ) (a b : ℂ) (h : ℝ) : ℂ := ∫ x : ℝ, pairFn A B a b h x

variable {A B : ℝ}

lemma scale_re (A x : ℝ) : (A + x * I : ℂ).re = A := by simp

lemma scale_re' (B x : ℝ) : (B - x * I : ℂ).re = B := by simp

lemma scale_mem (hA : 0 < A) (x : ℝ) : (A + x * I : ℂ) ∈ slitPlane := Or.inl (by simpa)

lemma scale_mem' (hB : 0 < B) (x : ℝ) : (B - x * I : ℂ) ∈ slitPlane := Or.inl (by simpa)

lemma scale_ne (hA : 0 < A) (x : ℝ) : (A + x * I : ℂ) ≠ 0 := slitPlane_ne_zero (scale_mem hA x)

lemma scale_ne' (hB : 0 < B) (x : ℝ) : (B - x * I : ℂ) ≠ 0 := slitPlane_ne_zero (scale_mem' hB x)

lemma sub_eq_scale (B x : ℝ) : (B - x * I : ℂ) = B + (-x : ℝ) * I := by push_cast; ring

/-! ### Bounds -/

/-- `‖(A+ix)^{-a}‖ ≤ C (1+x²)^{-Re a / 2}`. -/
lemma scale_bound (hA : 0 < A) (a : ℂ) : ∃ C, 0 < C ∧ ∀ x : ℝ,
    ‖(A + x * I : ℂ) ^ (-a)‖ ≤ C * (1 + x ^ 2) ^ (-a.re / 2) := by
  set m := min (A ^ 2) 1 with hm
  set M := max (A ^ 2) 1 with hM
  have hm0 : 0 < m := lt_min (by positivity) one_pos
  have hM0 : 0 < M := lt_max_of_lt_right one_pos
  refine ⟨(m ^ (-a.re / 2) + M ^ (-a.re / 2)) * Real.exp (Real.pi * |a.im|), by positivity,
    fun x => ?_⟩
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have h2 : ‖(A + x * I : ℂ)‖ ^ 2 = A ^ 2 + x ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  have h3 : 0 < ‖(A + x * I : ℂ)‖ := norm_pos_iff.2 (scale_ne hA x)
  have h4 : ‖(A + x * I : ℂ)‖ ^ (-a.re) = (A ^ 2 + x ^ 2) ^ (-a.re / 2) := by
    rw [← h2, ← Real.rpow_natCast, ← Real.rpow_mul h3.le]
    congr 1; push_cast; ring
  have h5 : (A ^ 2 + x ^ 2) ^ (-a.re / 2) ≤
      (m ^ (-a.re / 2) + M ^ (-a.re / 2)) * (1 + x ^ 2) ^ (-a.re / 2) := by
    have k1 : m * (1 + x ^ 2) ≤ A ^ 2 + x ^ 2 := by
      nlinarith [min_le_left (A ^ 2) 1, min_le_right (A ^ 2) 1, sq_nonneg x,
        mul_le_mul_of_nonneg_right (min_le_right (A ^ 2) 1) (sq_nonneg x)]
    have k2 : A ^ 2 + x ^ 2 ≤ M * (1 + x ^ 2) := by
      nlinarith [le_max_left (A ^ 2) 1, le_max_right (A ^ 2) 1, sq_nonneg x,
        mul_le_mul_of_nonneg_right (le_max_right (A ^ 2) 1) (sq_nonneg x)]
    have k3 : 0 < A ^ 2 + x ^ 2 := by positivity
    rw [add_mul, ← Real.mul_rpow hm0.le h1.le, ← Real.mul_rpow hM0.le h1.le]
    rcases le_total 0 (-a.re / 2) with h | h
    · have := Real.rpow_le_rpow k3.le k2 h
      have : 0 ≤ (m * (1 + x ^ 2)) ^ (-a.re / 2) := by positivity
      linarith
    · have := Real.rpow_le_rpow_of_nonpos (by positivity) k1 h
      have : 0 ≤ (M * (1 + x ^ 2)) ^ (-a.re / 2) := by positivity
      linarith
  have h6 : ‖(A + x * I : ℂ) ^ (-a)‖ ≤
      ‖(A + x * I : ℂ)‖ ^ (-a.re) * Real.exp (Real.pi * |a.im|) := by
    rw [norm_cpow_of_ne_zero (scale_ne hA x), neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have k := abs_arg_le_pi (A + x * I : ℂ)
    calc -(arg (A + x * I : ℂ) * -a.im) ≤ |arg (A + x * I : ℂ) * a.im| := by
          rw [mul_neg, neg_neg]; exact le_abs_self _
      _ = |arg (A + x * I : ℂ)| * |a.im| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right k (abs_nonneg _)
  calc _ ≤ ‖(A + x * I : ℂ)‖ ^ (-a.re) * Real.exp (Real.pi * |a.im|) := h6
    _ ≤ ((m ^ (-a.re / 2) + M ^ (-a.re / 2)) * (1 + x ^ 2) ^ (-a.re / 2)) *
        Real.exp (Real.pi * |a.im|) := by rw [h4]; gcongr
    _ = _ := by ring

lemma pairFn_bound (hA : 0 < A) (hB : 0 < B) (a b : ℂ) : ∃ C, 0 < C ∧ ∀ h x : ℝ,
    ‖pairFn A B a b h x‖ ≤ C * (1 + x ^ 2) ^ (-(a + b).re / 2) := by
  obtain ⟨C, hC, h1⟩ := scale_bound hA a
  obtain ⟨D, hD, h2⟩ := scale_bound hB b
  refine ⟨C * D, by positivity, fun h x => ?_⟩
  have h3 := h2 (-x)
  rw [← sub_eq_scale, neg_sq] at h3
  have h4 : ‖exp (-(h * x) * I)‖ = 1 := by
    rw [show (-(h * x) * I : ℂ) = ((-(h * x) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have h5 : 0 < 1 + x ^ 2 := by positivity
  rw [pairFn, norm_mul, norm_mul, h4, mul_one]
  calc _ ≤ (C * (1 + x ^ 2) ^ (-a.re / 2)) * (D * (1 + x ^ 2) ^ (-b.re / 2)) :=
        mul_le_mul (h1 x) h3 (norm_nonneg _) (by positivity)
    _ = C * D * ((1 + x ^ 2) ^ (-a.re / 2) * (1 + x ^ 2) ^ (-b.re / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add h5, add_re]; congr 2; ring

lemma continuous_scale_cpow (hA : 0 < A) (a : ℂ) :
    Continuous fun x : ℝ => (A + x * I : ℂ) ^ (-a) :=
  Continuous.cpow (by fun_prop) continuous_const fun x => scale_mem hA x

lemma continuous_scale_cpow' (hB : 0 < B) (b : ℂ) :
    Continuous fun x : ℝ => (B - x * I : ℂ) ^ (-b) :=
  Continuous.cpow (by fun_prop) continuous_const fun x => scale_mem' hB x

lemma continuous_pairFn (hA : 0 < A) (hB : 0 < B) (a b : ℂ) (h : ℝ) :
    Continuous (pairFn A B a b h) :=
  ((continuous_scale_cpow hA a).mul (continuous_scale_cpow' hB b)).mul (by fun_prop)

lemma integrable_bracket {r : ℝ} (hr : 1 < r) :
    Integrable fun x : ℝ => (1 + x ^ 2) ^ (-r / 2) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := r) (by simpa)
  simpa using h

lemma integrable_pairFn (hA : 0 < A) (hB : 0 < B) {a b : ℂ} (hab : 1 < (a + b).re) (h : ℝ) :
    Integrable (pairFn A B a b h) := by
  obtain ⟨C, -, hC⟩ := pairFn_bound hA hB a b
  exact ((integrable_bracket hab).const_mul C).mono'
    (continuous_pairFn hA hB a b h).aestronglyMeasurable (Eventually.of_forall (hC h))

lemma integrable_scale_cpow (hA : 0 < A) {a : ℂ} (ha : 1 < a.re) :
    Integrable fun x : ℝ => (A + x * I : ℂ) ^ (-a) := by
  obtain ⟨C, -, hC⟩ := scale_bound hA a
  exact ((integrable_bracket ha).const_mul C).mono'
    (continuous_scale_cpow hA a).aestronglyMeasurable (Eventually.of_forall hC)

lemma tendsto_bracket {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ => (1 + x ^ 2) ^ (-r / 2)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => (1 + x ^ 2) ^ (-r / 2)) atBot (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => y ^ (-r / 2)) atTop (𝓝 0) := by
    rw [neg_div]; exact tendsto_rpow_neg_atTop (by positivity)
  have h1 : Tendsto (fun x : ℝ => 1 + x ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun x : ℝ => 1 + x ^ 2) atBot atTop := by
    refine tendsto_atTop_add_const_left _ _ ?_
    simpa [Function.comp_def] using
      (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop
  exact ⟨h.comp h1, h.comp h2⟩

/-! ### Two recursions -/

/-- `(A+B) = (A+ix) + (B-ix)`. -/
lemma pairInt_add (hA : 0 < A) (hB : 0 < B) {a b : ℂ} (hab : 0 < (a + b).re) (h : ℝ) :
    (A + B) * pairInt A B (a + 1) (b + 1) h =
      pairInt A B a (b + 1) h + pairInt A B (a + 1) b h := by
  have e1 : 1 < (a + (b + 1)).re := by simp only [add_re, one_re] at *; linarith
  have e2 : 1 < (a + 1 + b).re := by simp only [add_re, one_re] at *; linarith
  rw [pairInt, pairInt, pairInt, ← integral_const_mul,
    ← integral_add (integrable_pairFn hA hB e1 h) (integrable_pairFn hA hB e2 h)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [pairFn]
  rw [show -(a + 1) = -a - 1 by ring, show -(b + 1) = -b - 1 by ring,
    cpow_sub _ _ (scale_ne hA x), cpow_sub _ _ (scale_ne' hB x), cpow_one, cpow_one]
  have h1 := scale_ne hA x
  have h2 := scale_ne' hB x
  field_simp
  ring

lemma hasDerivAt_pairFn (hA : 0 < A) (hB : 0 < B) (a b : ℂ) (h x : ℝ) :
    HasDerivAt (pairFn A B a b h) (I * (b * pairFn A B a (b + 1) h x -
      a * pairFn A B (a + 1) b h x - h * pairFn A B a b h x)) x := by
  have d1 : HasDerivAt (fun x : ℝ => (A + x * I : ℂ)) I x := by
    simpa using ((hasDerivAt_id' x).ofReal_comp.mul_const I).const_add (A : ℂ)
  have d2 : HasDerivAt (fun x : ℝ => (B - x * I : ℂ)) (-I) x := by
    simpa using ((hasDerivAt_id' x).ofReal_comp.mul_const I).const_sub (B : ℂ)
  have d3 : HasDerivAt (fun x : ℝ => (-(h * x) * I : ℂ)) (-h * I) x := by
    simpa using (((hasDerivAt_id' x).ofReal_comp.const_mul (h : ℂ)).fun_neg).mul_const I
  have p1 := ((hasDerivAt_id (A + x * I : ℂ)).cpow_const (c := -a) (scale_mem hA x)).comp x d1
  have p2 := ((hasDerivAt_id (B - x * I : ℂ)).cpow_const (c := -b) (scale_mem' hB x)).comp x d2
  refine ((p1.mul p2).mul d3.cexp).congr_deriv ?_
  simp only [pairFn, Pi.mul_apply, Function.comp_apply, id]
  rw [show -(a + 1) = -a - 1 by ring, show -(b + 1) = -b - 1 by ring]
  ring

/-- Integration by parts. For `h = 0` it holds under the weaker condition `Re (a+b) > 0`. -/
lemma pairInt_parts (hA : 0 < A) (hB : 0 < B) {a b : ℂ} (hab : 0 < (a + b).re) {h : ℝ}
    (hh : h = 0 ∨ 1 < (a + b).re) :
    h * pairInt A B a b h = b * pairInt A B a (b + 1) h - a * pairInt A B (a + 1) b h := by
  have e1 : 1 < (a + (b + 1)).re := by simp only [add_re, one_re] at *; linarith
  have e2 : 1 < (a + 1 + b).re := by simp only [add_re, one_re] at *; linarith
  have i1 := (integrable_pairFn hA hB e1 h).const_mul b
  have i2 := (integrable_pairFn hA hB e2 h).const_mul a
  have i3 : Integrable fun x => (h : ℂ) * pairFn A B a b h x := by
    rcases hh with rfl | hh
    · simp
    · exact (integrable_pairFn hA hB hh h).const_mul _
  obtain ⟨C, -, hC⟩ := pairFn_bound hA hB a b
  have t := tendsto_bracket hab
  have t1 := squeeze_zero_norm (hC h) (by simpa using t.1.const_mul C)
  have t2 := squeeze_zero_norm (hC h) (by simpa using t.2.const_mul C)
  have k := integral_of_hasDerivAt_of_tendsto (hasDerivAt_pairFn hA hB a b h)
    (((i1.sub i2).sub i3).const_mul I) t2 t1
  rw [sub_zero, integral_const_mul, mul_eq_zero, or_iff_right I_ne_zero] at k
  have k2 : ∫ x, (b * pairFn A B a (b + 1) h x - a * pairFn A B (a + 1) b h x -
      h * pairFn A B a b h x) = (b * pairInt A B a (b + 1) h - a * pairInt A B (a + 1) b h) -
      h * pairInt A B a b h := by
    rw [pairInt, pairInt, pairInt, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_sub i1 i2]
    exact integral_sub (i1.sub i2) i3
  rw [k2] at k
  linear_combination -k

/-- Reflection `x ↦ -x` for `h = 0`. -/
lemma pairInt_symm (A B : ℝ) (a b : ℂ) : pairInt A B a b 0 = pairInt B A b a 0 := by
  rw [pairInt, pairInt, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [pairFn]
  push_cast
  rw [show (A + -x * I : ℂ) = A - x * I by ring, show (B - -x * I : ℂ) = B + x * I by ring]
  simp only [zero_mul, neg_zero, exp_zero]
  ring

/-! ### The case `Re a > 1`, `Re b > 0` -/

/-- The density `t^{a-1} e^{-At}` on the half-line. -/
noncomputable def gammaFn (A : ℝ) (a : ℂ) (t : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (a - 1) * exp (-(A * t))) t

lemma integrable_gammaFn (hA : 0 < A) {a : ℂ} (ha : 0 < a.re) : Integrable (gammaFn A a) :=
  (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_cpow_exp ha (by simpa))

lemma continuous_gammaFn (A : ℝ) {a : ℂ} (ha : 1 < a.re) : Continuous (gammaFn A a) := by
  have h1 : gammaFn A a = fun t : ℝ => ((max t 0 : ℝ) : ℂ) ^ (a - 1) * exp (-(A * t)) := by
    funext t
    rw [gammaFn]
    rcases lt_or_ge 0 t with ht | ht
    · rw [indicator_of_mem (mem_Ioi.2 ht), max_eq_left ht.le]
    · rw [indicator_of_notMem (by simpa using ht), max_eq_right ht, ofReal_zero, zero_cpow,
        zero_mul]
      intro h
      rw [sub_eq_zero.1 h] at ha
      simp at ha
  rw [h1]
  refine Continuous.mul ?_ (by fun_prop)
  exact (continuous_ofReal_cpow_const (by simpa using ha)).comp (by fun_prop)

lemma fourier_gammaFn (hA : 0 < A) {a : ℂ} (ha : 0 < a.re) (x : ℝ) :
    𝓕 (gammaFn A a) x = (A + (2 * Real.pi * x : ℝ) * I) ^ (-a) * Gamma a := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← laplace_cpow ha (by simpa),
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [gammaFn, indicator, smul_eq_mul]
  split_ifs
  · rw [mul_left_comm, ← exp_add]
    congr 2; push_cast; ring
  · rw [mul_zero]

/-- Fourier inversion: `∫ (A+ix)^{-a} e^{ixt} dx = 2π t^{a-1} e^{-At} / Γ(a)` for `t > 0`, and `0`
for `t ≤ 0`. -/
lemma integral_scale_exp (hA : 0 < A) {a : ℂ} (ha : 1 < a.re) (t : ℝ) :
    ∫ x : ℝ, (A + x * I : ℂ) ^ (-a) * exp (x * t * I) =
      2 * Real.pi * (Gamma a)⁻¹ * gammaFn A a t := by
  have ha0 : 0 < a.re := by linarith
  have hG : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha0
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : Integrable (𝓕 (gammaFn A a)) := by
    have h2 := (integrable_scale_cpow hA ha).comp_mul_left' (R := 2 * Real.pi) (by positivity)
    refine (h2.mul_const (Gamma a)).congr (Eventually.of_forall fun x => ?_)
    rw [fourier_gammaFn hA ha0]
  have h2 := congrFun ((continuous_gammaFn A ha).fourierInv_fourier_eq
    (integrable_gammaFn hA ha0) h1) t
  rw [Real.fourierInv_eq'] at h2
  have h3 := Measure.integral_comp_mul_left
    (fun x : ℝ => (A + x * I : ℂ) ^ (-a) * exp (x * t * I)) (2 * Real.pi)
  have h4 : ∫ x : ℝ, exp (((2 * Real.pi * x * t : ℝ) : ℂ) * I) • 𝓕 (gammaFn A a) x =
      Gamma a * ∫ x : ℝ, (A + ((2 * Real.pi * x : ℝ) : ℂ) * I : ℂ) ^ (-a) *
        exp (((2 * Real.pi * x : ℝ) : ℂ) * t * I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    rw [fourier_gammaFn hA ha0]
    push_cast
    ring
  rw [← h2]
  have h5 : (∫ v : ℝ, exp (((2 * Real.pi * inner ℝ v t : ℝ) : ℂ) * I) • 𝓕 (gammaFn A a) v) =
      ∫ x : ℝ, exp (((2 * Real.pi * x * t : ℝ) : ℂ) * I) • 𝓕 (gammaFn A a) x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    congr 3
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [h5, h4, h3, abs_of_pos (by positivity), real_smul]
  generalize (∫ x : ℝ, (A + x * I : ℂ) ^ (-a) * exp (x * t * I)) = J
  push_cast
  field_simp

lemma scale_cpow_eq (hB : 0 < B) {b : ℂ} (hb : 0 < b.re) (x : ℝ) :
    (B - x * I : ℂ) ^ (-b) = (Gamma b)⁻¹ * ∫ r : ℝ, gammaFn B b r * exp (x * r * I) := by
  have hG : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos hb
  have h := laplace_cpow hb (r := B - x * I) (by simpa)
  rw [eq_inv_mul_iff_mul_eq₀ hG, mul_comm, ← h, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [gammaFn, indicator]
  split_ifs
  · rw [mul_assoc, ← exp_add]
    congr 2; ring
  · rw [zero_mul]

/-- **The integral for `Re a > 1`, `Re b > 0`**, by Fubini's theorem and Fourier inversion. -/
theorem pairInt_base (hA : 0 < A) (hB : 0 < B) {a b : ℂ} (ha : 1 < a.re) (hb : 0 < b.re) {h : ℝ}
    (hh : 0 ≤ h) : pairInt A B a b h = 2 * Real.pi * (Gamma a)⁻¹ * (Gamma b)⁻¹ *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * ((t + h : ℝ) : ℂ) ^ (b - 1) *
        exp (-(A * t + B * (t + h))) := by
  have i1 : Integrable (Function.uncurry fun x r : ℝ =>
      ((A + x * I : ℂ) ^ (-a) * gammaFn B b r) * exp (x * (r - h) * I))
      (volume.prod volume) := by
    refine Integrable.mul_bdd (c := 1)
      ((integrable_scale_cpow hA ha).mul_prod (integrable_gammaFn hB hb)) (by fun_prop) ?_
    refine Eventually.of_forall fun z => ?_
    rw [show (z.1 * (z.2 - h) * I : ℂ) = ((z.1 * (z.2 - h) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have e1 : pairInt A B a b h = (Gamma b)⁻¹ * ∫ x : ℝ, ∫ r : ℝ,
      ((A + x * I : ℂ) ^ (-a) * gammaFn B b r) * exp (x * (r - h) * I) := by
    rw [pairInt, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [pairFn, scale_cpow_eq hB hb]
    have : ∀ r : ℝ, ((A + x * I : ℂ) ^ (-a) * gammaFn B b r) * exp (x * (r - h) * I) =
        ((A + x * I : ℂ) ^ (-a) * exp (-(h * x) * I)) * (gammaFn B b r * exp (x * r * I)) := by
      intro r
      rw [show (x * (r - h) * I : ℂ) = -(h * x) * I + x * r * I by ring, exp_add]
      ring
    simp_rw [this]
    rw [integral_const_mul]
    ring
  have e2 : ∀ r : ℝ, ∫ x : ℝ, ((A + x * I : ℂ) ^ (-a) * gammaFn B b r) *
      exp (x * (r - h) * I) =
      2 * Real.pi * (Gamma a)⁻¹ * (gammaFn B b r * gammaFn A a (r - h)) := by
    intro r
    have k := integral_scale_exp hA ha (r - h)
    calc _ = ∫ x : ℝ, gammaFn B b r *
          ((A + x * I : ℂ) ^ (-a) * exp (x * ((r - h : ℝ) : ℂ) * I)) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          push_cast; ring
      _ = _ := by rw [integral_const_mul, k]; ring
  rw [e1, integral_integral_swap i1]
  simp_rw [e2]
  rw [integral_const_mul, ← integral_add_right_eq_self
    (fun r => gammaFn B b r * gammaFn A a (r - h)) h, ← integral_indicator measurableSet_Ioi]
  have e3 : ∀ t : ℝ, gammaFn B b (t + h) * gammaFn A a (t + h - h) =
      (Ioi (0 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (a - 1) * ((t + h : ℝ) : ℂ) ^ (b - 1) *
        exp (-(A * t + B * (t + h)))) t := by
    intro t
    rw [add_sub_cancel_right]
    by_cases ht : 0 < t
    · have h1 : t + h ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
      rw [gammaFn, gammaFn, indicator_of_mem h1, indicator_of_mem (mem_Ioi.2 ht),
        indicator_of_mem (mem_Ioi.2 ht), neg_add, exp_add]
      push_cast
      ring
    · have h1 : t ∉ Ioi (0 : ℝ) := by simpa using ht
      rw [gammaFn, gammaFn, indicator_of_notMem h1, indicator_of_notMem h1, mul_zero]
  simp_rw [e3]
  ring

/-! ### The value for `h = 0` -/

lemma pairInt_zero_base (hA : 0 < A) (hB : 0 < B) {a b : ℂ} (ha : 1 < a.re) (hb : 0 < b.re) :
    pairInt A B a b 0 = 2 * Real.pi * Gamma (a + b - 1) * (Gamma a)⁻¹ * (Gamma b)⁻¹ *
      ((A + B : ℝ) : ℂ) ^ (1 - a - b) := by
  have hab : 0 < (a + b - 1).re := by simp only [add_re, sub_re, one_re]; linarith
  have h := laplace_cpow hab (r := ((A + B : ℝ) : ℂ)) (by rw [ofReal_re]; positivity)
  rw [show -(a + b - 1) = 1 - a - b by ring] at h
  rw [pairInt_base hA hB ha hb le_rfl]
  have e : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * ((t + 0 : ℝ) : ℂ) ^ (b - 1) *
      exp (-(A * t + B * (t + (0 : ℝ)))) = ((A + B : ℝ) : ℂ) ^ (1 - a - b) * Gamma (a + b - 1) := by
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    simp only [add_zero, ofReal_zero]
    rw [show a + b - 1 - 1 = (a - 1) + (b - 1) by ring, cpow_add _ _ ht]
    congr 2
    push_cast; ring
  rw [e]
  ring

lemma pairInt_zero_step (hA : 0 < A) (hB : 0 < B) {a b : ℂ} (hab : 1 < (a + b).re) :
    (a + b - 1) * pairInt A B a b 0 = a * (A + B) * pairInt A B (a + 1) b 0 := by
  have h0 : 0 < (a + (b - 1)).re := by simp only [add_re, sub_re, one_re] at *; linarith
  have h1 := pairInt_add hA hB h0 0
  have h2 := pairInt_parts hA hB h0 (Or.inl rfl)
  rw [sub_add_cancel] at h1 h2
  rw [ofReal_zero, zero_mul] at h2
  linear_combination -a * h1 - h2

lemma pairInt_zero_aux (hA : 0 < A) (hB : 0 < B) {a b : ℂ} (hab : 1 < (a + b).re)
    (h : pairInt A B (a + 1) b 0 = 2 * Real.pi * Gamma (a + 1 + b - 1) * (Gamma (a + 1))⁻¹ *
      (Gamma b)⁻¹ * ((A + B : ℝ) : ℂ) ^ (1 - (a + 1) - b)) :
    pairInt A B a b 0 = 2 * Real.pi * Gamma (a + b - 1) * (Gamma a)⁻¹ * (Gamma b)⁻¹ *
      ((A + B : ℝ) : ℂ) ^ (1 - a - b) := by
  have h0 : a + b - 1 ≠ 0 := fun k => by
    have := congrArg re k
    simp only [add_re, sub_re, one_re, zero_re] at *
    linarith
  have hs : ((A + B : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h1 := pairInt_zero_step hA hB hab
  rw [h, show a + 1 + b - 1 = (a + b - 1) + 1 by ring, Gamma_add_one _ h0,
    show 1 - (a + 1) - b = (1 - a - b) - 1 by ring, cpow_sub _ _ hs, cpow_one] at h1
  have h2 := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a
  rw [h2]
  refine mul_left_cancel₀ h0 (h1.trans ?_)
  have : (A + B : ℂ) = ((A + B : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  field_simp

/-- **The integral of the `c`-function, with scales**, for all exponents with `Re (a+b) > 1`:
`∫ (A+ix)^{-a} (B-ix)^{-b} dx = 2π Γ(a+b-1) (A+B)^{1-a-b} / (Γ(a) Γ(b))`. If `a` or `b` is a pole of
the Gamma function, the right side is `0`. -/
theorem pairInt_zero (hA : 0 < A) (hB : 0 < B) {a b : ℂ} (hab : 1 < (a + b).re) :
    pairInt A B a b 0 = 2 * Real.pi * Gamma (a + b - 1) * (Gamma a)⁻¹ * (Gamma b)⁻¹ *
      ((A + B : ℝ) : ℂ) ^ (1 - a - b) := by
  have s1 : ∀ (n : ℕ) {A B : ℝ} (_ : 0 < A) (_ : 0 < B) (a b : ℂ), 1 < (a + b).re → 0 < b.re →
      1 < a.re + n → pairInt A B a b 0 = 2 * Real.pi * Gamma (a + b - 1) * (Gamma a)⁻¹ *
        (Gamma b)⁻¹ * ((A + B : ℝ) : ℂ) ^ (1 - a - b) := by
    intro n
    induction n with
    | zero => intro A B hA hB a b _ hb ha; exact pairInt_zero_base hA hB (by simpa using ha) hb
    | succ n ih =>
      intro A B hA hB a b hab hb ha
      refine pairInt_zero_aux hA hB hab (ih hA hB _ _ ?_ hb ?_)
      · simp only [add_re, one_re] at *; linarith
      · push_cast at ha; simp only [add_re, one_re]; linarith
  have s2 : ∀ (n : ℕ) {A B : ℝ} (_ : 0 < A) (_ : 0 < B) (a b : ℂ), 1 < (a + b).re →
      0 < b.re + n → pairInt A B a b 0 = 2 * Real.pi * Gamma (a + b - 1) * (Gamma a)⁻¹ *
        (Gamma b)⁻¹ * ((A + B : ℝ) : ℂ) ^ (1 - a - b) := by
    intro n
    induction n with
    | zero =>
      intro A B hA hB a b hab hb
      obtain ⟨m, hm⟩ := exists_nat_gt (1 - a.re)
      exact s1 m hA hB a b hab (by simpa using hb) (by linarith)
    | succ n ih =>
      intro A B hA hB a b hab hb
      have h1 := ih hA hB a (b + 1) (by simp only [add_re, one_re] at *; linarith)
        (by push_cast at hb; simp only [add_re, one_re]; linarith)
      rw [pairInt_symm] at h1 ⊢
      have h2 := pairInt_zero_aux hB hA (a := b) (b := a) (by rwa [add_comm]) (by
        rw [h1, add_comm B A, show b + 1 + a - 1 = a + (b + 1) - 1 by ring,
          show 1 - (b + 1) - a = 1 - a - (b + 1) by ring]
        ring)
      rw [h2, add_comm B A, add_comm b a, show 1 - b - a = 1 - a - b by ring]
      ring
  obtain ⟨n, hn⟩ := exists_nat_gt (-b.re)
  exact s2 n hA hB a b hab (by linarith)

/-! ### The value for `h > 0` -/

/-- The value `2π h^{a+b-1} e^{-Bh} V(a, b-1, (A+B)h) / Γ(b)`. -/
noncomputable def pairVal (A B : ℝ) (a b : ℂ) (h : ℝ) : ℂ :=
  2 * Real.pi * (h : ℂ) ^ (a + b - 1) * exp (-(B * h)) * (Gamma b)⁻¹ *
    tricomi a (b - 1) ((A + B) * h)

lemma pairInt_pos_base (hA : 0 < A) (hB : 0 < B) {a b : ℂ} (ha : 1 < a.re) (hb : 0 < b.re)
    {h : ℝ} (hh : 0 < h) : pairInt A B a b h = pairVal A B a b h := by
  have h0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  rw [pairInt_base hA hB ha hb hh.le, pairVal, tricomi_of_pos _ (by positivity) (by linarith)]
  have k := integral_comp_mul_left_Ioi (fun t : ℝ => (t : ℂ) ^ (a - 1) *
    ((t + h : ℝ) : ℂ) ^ (b - 1) * exp (-(A * t + B * (t + h)))) 0 hh
  rw [mul_zero, real_smul, eq_comm, ofReal_inv, inv_mul_eq_iff_eq_mul₀ h0] at k
  have e : ∫ s in Ioi (0 : ℝ), ((h * s : ℝ) : ℂ) ^ (a - 1) * ((h * s + h : ℝ) : ℂ) ^ (b - 1) *
      exp (-(A * (h * s : ℝ) + B * ((h * s : ℝ) + h))) =
      ((h : ℂ) ^ (a - 1) * (h : ℂ) ^ (b - 1) * exp (-(B * h))) *
        ∫ s in Ioi (0 : ℝ), uInt a (b - 1) ((A + B) * h) s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs : 0 < s := hs
    rw [show h * s + h = h * (1 + s) by ring, ofReal_mul, ofReal_mul,
      mul_cpow_ofReal_nonneg hh.le hs.le, mul_cpow_ofReal_nonneg hh.le (by linarith), uInt,
      show (-(A * (h * s) + B * (h * s + h)) : ℂ) =
        -(B * h) + -((((A + B) * h : ℝ) : ℂ) * s) by push_cast; ring, exp_add]
    ring
  rw [k, e, show a + b - 1 = 1 + ((a - 1) + (b - 1)) by ring, cpow_add _ _ h0, cpow_add _ _ h0,
    cpow_one]
  ring

lemma pairVal_step (hA : 0 < A) (hB : 0 < B) (a b : ℂ) {h : ℝ} (hh : 0 < h) :
    h * pairVal A B a b h = (A + B) * b * pairVal A B (a + 1) (b + 1) h -
      (a + b) * pairVal A B (a + 1) b h := by
  have h0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have ht : 0 < (A + B) * h := by positivity
  have hG := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one b
  have e1 := tricomi_step a (b - 1) ht
  have e2 := tricomi_step' (a + 1) b ht
  have e3 := tricomi_step (a + 1) (b - 1) ht
  have e4 := tricomi_step' (a + 1) (b - 1) ht
  simp only [pairVal]
  have hp1 : (h : ℂ) ^ (a + b - 1 + 1) = (h : ℂ) ^ (a + b - 1) * h := by
    rw [cpow_add _ _ h0, cpow_one]
  have hp2 : (h : ℂ) ^ (a + b - 1 + 1 + 1) = (h : ℂ) ^ (a + b - 1) * h * h := by
    rw [cpow_add _ _ h0, hp1, cpow_one]
  rw [show a + 1 + (b + 1) - 1 = (a + b - 1) + 1 + 1 by ring,
    show a + 1 + b - 1 = (a + b - 1) + 1 by ring, hp1, hp2,
    show b + 1 - 1 = b by ring, hG]
  have key : tricomi a (b - 1) ((A + B) * h) = (((A + B) * h : ℝ) : ℂ) *
      tricomi (a + 1) b ((A + B) * h) - (a + b) * tricomi (a + 1) (b - 1) ((A + B) * h) := by
    linear_combination e1 - (((A + B) * h : ℝ) : ℂ) * e2 + (a + 1) * e3 + (b - 1) * e4
  rw [key]
  push_cast
  ring

lemma pairVal_step' (hA : 0 < A) (hB : 0 < B) (a b : ℂ) {h : ℝ} (hh : 0 < h) :
    h * pairVal A B a b h = (a + b) * pairVal A B a (b + 1) h -
      (A + B) * a * pairVal A B (a + 1) (b + 1) h := by
  have h0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have ht : 0 < (A + B) * h := by positivity
  have hG := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one b
  have e1 := tricomi_step a b ht
  have e2 := tricomi_step' a b ht
  simp only [pairVal]
  have hp1 : (h : ℂ) ^ (a + b - 1 + 1) = (h : ℂ) ^ (a + b - 1) * h := by
    rw [cpow_add _ _ h0, cpow_one]
  have hp2 : (h : ℂ) ^ (a + b - 1 + 1 + 1) = (h : ℂ) ^ (a + b - 1) * h * h := by
    rw [cpow_add _ _ h0, hp1, cpow_one]
  rw [show a + 1 + (b + 1) - 1 = (a + b - 1) + 1 + 1 by ring,
    show a + (b + 1) - 1 = (a + b - 1) + 1 by ring, hp1, hp2,
    show b + 1 - 1 = b by ring, hG]
  have key : b * tricomi a (b - 1) ((A + B) * h) = (a + b) * tricomi a b ((A + B) * h) -
      a * (((A + B) * h : ℝ) : ℂ) * tricomi (a + 1) b ((A + B) * h) := by
    linear_combination -a * e1 - b * e2
  push_cast at key ⊢
  linear_combination (2 * Real.pi * (h : ℂ) ^ (a + b - 1) * exp (-(B * h)) * h *
    (Gamma (b + 1))⁻¹) * key

/-- **The integral for `h > 0`**, for all exponents with `Re (a+b) > 1`:
`∫ (A+ix)^{-a} (B-ix)^{-b} e^{-ihx} dx = 2π h^{a+b-1} e^{-Bh} V(a, b-1, (A+B)h) / Γ(b)`. -/
theorem pairInt_pos (hA : 0 < A) (hB : 0 < B) {a b : ℂ} (hab : 1 < (a + b).re) {h : ℝ}
    (hh : 0 < h) : pairInt A B a b h = pairVal A B a b h := by
  have h0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have s1 : ∀ (n : ℕ) (a b : ℂ), 1 < (a + b).re → 0 < b.re → 1 < a.re + n →
      pairInt A B a b h = pairVal A B a b h := by
    intro n
    induction n with
    | zero => intro a b _ hb ha; exact pairInt_pos_base hA hB (by simpa using ha) hb hh
    | succ n ih =>
      intro a b hab hb ha
      have ha' : 1 < (a + 1).re + n := by push_cast at ha; simp only [add_re, one_re]; linarith
      have k1 := ih (a + 1) (b + 1) (by simp only [add_re, one_re] at *; linarith)
        (by simp only [add_re, one_re]; linarith) ha'
      have k2 := ih (a + 1) b (by simp only [add_re, one_re] at *; linarith) hb ha'
      have k3 := pairInt_add hA hB (by linarith : 0 < (a + b).re) h
      have k4 := pairInt_parts hA hB (h := h) (by linarith : 0 < (a + b).re)
        (Or.inr hab)
      have k5 := pairVal_step hA hB a b hh
      rw [k1, k2] at k3
      rw [k2] at k4
      refine mul_left_cancel₀ h0 ?_
      linear_combination k4 - b * k3 - k5
  have s2 : ∀ (n : ℕ) (a b : ℂ), 1 < (a + b).re → 0 < b.re + n →
      pairInt A B a b h = pairVal A B a b h := by
    intro n
    induction n with
    | zero =>
      intro a b hab hb
      obtain ⟨m, hm⟩ := exists_nat_gt (1 - a.re)
      exact s1 m a b hab (by simpa using hb) (by linarith)
    | succ n ih =>
      intro a b hab hb
      have hb' : 0 < (b + 1).re + n := by push_cast at hb; simp only [add_re, one_re]; linarith
      have k1 := ih (a + 1) (b + 1) (by simp only [add_re, one_re] at *; linarith) hb'
      have k2 := ih a (b + 1) (by simp only [add_re, one_re] at *; linarith) hb'
      have k3 := pairInt_add hA hB (by linarith : 0 < (a + b).re) h
      have k4 := pairInt_parts hA hB (h := h) (by linarith : 0 < (a + b).re)
        (Or.inr hab)
      have k5 := pairVal_step' hA hB a b hh
      rw [k1, k2] at k3
      rw [k2] at k4
      refine mul_left_cancel₀ h0 ?_
      linear_combination k4 + a * k3 - k5
  obtain ⟨n, hn⟩ := exists_nat_gt (-b.re)
  exact s2 n a b hab (by linarith)

end ThreeModels
