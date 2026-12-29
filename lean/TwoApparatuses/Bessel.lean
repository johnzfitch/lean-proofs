/-
"Two Apparatuses", Section 6.3: the Bessel functions `J₀` and `J₁` on the real line, the
Weyl-Hankel operator `(𝒲Φ)(y) = 2π ∫_0^∞ Φ(t) J₀(4π√(ty)) dt` of Definition 6.3, its value on the
exponentials (Lemma 6.9) and on the sharp cutoff (Remark 6.5), and the first form of the involution
(Proposition 6.4).

Mathlib defines `Complex.besselJ` by its power series and has no integral formula and no bound on
the real line. In the variable `a = x²/4` the two functions are `J₀(x) = bes a` and
`J₁(x) = (x/2) besOne a`, with `bes' = -besOne` and `(a besOne)' = bes`. Hence
`bes² + a besOne²` is decreasing for `a ≥ 0`, which gives `|J₀| ≤ 1`.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import ThreeModels.Laplace

namespace TwoApparatuses

open Complex MeasureTheory Set Filter Topology
open scoped Real

/-! ### Two power series -/

/-- A power series with coefficients at most `1/n!` can be differentiated term by term. -/
lemma hasDerivAt_series {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1 / n.factorial) (a : ℝ) :
    HasDerivAt (fun x => ∑' n, c n * x ^ n) (∑' n : ℕ, c (n + 1) * (n + 1) * a ^ n) a := by
  set R := |a| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  set u : ℕ → ℝ := fun n => (n : ℝ) * R ^ (n - 1) / n.factorial with hu
  have hus : Summable u := by
    refine (summable_nat_add_iff 1).1 ((Real.summable_pow_div_factorial R).congr fun n => ?_)
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [hu, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
  have hmem : a ∈ Metric.ball (0 : ℝ) R := by simp [hR]
  have h1 := hasDerivAt_tsum_of_isPreconnected (g := fun n x => c n * x ^ n)
    (g' := fun n x => c n * (n * x ^ (n - 1))) hus Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).const_mul (c n))
    (fun n y hy => by
      have h2 : |y| ≤ R := by simpa using (Metric.mem_ball.1 hy).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      calc |c n| * (n * |y| ^ (n - 1)) ≤ 1 / n.factorial * (n * R ^ (n - 1)) := by
            gcongr; exact hc n
        _ = u n := by simp only [hu]; ring)
    hmem (y₀ := a) (by
      refine .of_norm_bounded (Real.summable_pow_div_factorial |a|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc |c n| * |a| ^ n ≤ 1 / n.factorial * |a| ^ n := by gcongr; exact hc n
        _ = _ := by ring) hmem
  convert! h1 using 1
  have h3 : Summable fun n : ℕ => c n * (n * a ^ (n - 1)) := by
    refine .of_norm_bounded hus fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc |c n| * (n * |a| ^ (n - 1)) ≤ 1 / n.factorial * (n * R ^ (n - 1)) := by
          gcongr
          · exact hc n
          · rw [hR]; linarith
      _ = u n := by simp only [hu]; ring
  rw [h3.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, mul_assoc]

/-- `Σ_k (-a)^k / (k!)²`, so that `J₀(x) = bes (x²/4)`. -/
noncomputable def bes (a : ℝ) : ℝ := ∑' k : ℕ, (-1) ^ k / (k.factorial : ℝ) ^ 2 * a ^ k

/-- `Σ_k (-a)^k / (k! (k+1)!)`, so that `J₁(x) = (x/2) besOne (x²/4)`. -/
noncomputable def besOne (a : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k / ((k.factorial : ℝ) * (k + 1).factorial) * a ^ k

lemma one_le_fac (n : ℕ) : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos

lemma abs_coeff_bes (k : ℕ) : |(-1 : ℝ) ^ k / (k.factorial : ℝ) ^ 2| ≤ 1 / k.factorial := by
  have h := one_le_fac k
  rw [abs_div, abs_neg_one_pow, abs_of_pos (by positivity)]
  gcongr
  nlinarith

lemma abs_coeff_besOne (k : ℕ) :
    |(-1 : ℝ) ^ k / ((k.factorial : ℝ) * (k + 1).factorial)| ≤ 1 / k.factorial := by
  have h := one_le_fac k
  have h' := one_le_fac (k + 1)
  rw [abs_div, abs_neg_one_pow, abs_of_pos (by positivity)]
  gcongr
  nlinarith

lemma bes_zero : bes 0 = 1 := by
  rw [bes, tsum_eq_single 0 fun n hn => by simp [hn]]; simp

theorem hasDerivAt_bes (a : ℝ) : HasDerivAt bes (-besOne a) a := by
  have h := hasDerivAt_series abs_coeff_bes a
  have h2 : (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ^ 2 * (n + 1) * a ^ n) =
      -besOne a := by
    rw [besOne, ← tsum_neg]
    refine tsum_congr fun n => ?_
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  exact h2 ▸ h

theorem hasDerivAt_mul_besOne (a : ℝ) : HasDerivAt (fun x => x * besOne x) (bes a) a := by
  set c : ℕ → ℝ := fun n => if n = 0 then 0 else (-1) ^ (n - 1) /
    (((n - 1).factorial : ℝ) * n.factorial) with hc
  have hc1 : ∀ n, |c n| ≤ 1 / n.factorial := by
    rintro (_ | n)
    · simp [hc]
    · have h := one_le_fac n
      have h' := one_le_fac (n + 1)
      simp only [hc, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      rw [abs_div, abs_neg_one_pow, abs_of_pos (by positivity)]
      gcongr
      nlinarith
  have h := hasDerivAt_series hc1 a
  have h2 : (∑' n : ℕ, c (n + 1) * (n + 1) * a ^ n) = bes a := by
    refine tsum_congr fun n => ?_
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [hc, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have h3 : (fun x => ∑' n, c n * x ^ n) = fun x => x * besOne x := by
    funext x
    have hs : Summable fun n => c n * x ^ n := by
      refine .of_norm_bounded (Real.summable_pow_div_factorial |x|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc |c n| * |x| ^ n ≤ 1 / n.factorial * |x| ^ n := by gcongr; exact hc1 n
        _ = _ := by ring
    rw [hs.tsum_eq_zero_add, besOne, ← tsum_mul_left]
    simp only [hc, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
      ite_true, zero_mul, zero_add]
    refine tsum_congr fun n => ?_
    ring
  rw [h2, h3] at h
  exact h

lemma continuous_bes : Continuous bes :=
  continuous_iff_continuousAt.2 fun a => (hasDerivAt_bes a).continuousAt

lemma hasDerivAt_besOne {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt besOne ((bes a - besOne a) / a) a := by
  have h := (hasDerivAt_mul_besOne a).div (hasDerivAt_id a) ha
  have h1 : (fun x => x * besOne x) / id =ᶠ[𝓝 a] besOne := by
    filter_upwards [isOpen_ne.mem_nhds ha] with x hx
    simp only [Pi.div_apply, id]
    field_simp [show x ≠ 0 from hx]
  refine (h.congr_of_eventuallyEq h1.symm).congr_deriv ?_
  simp only [id]
  field_simp

lemma continuous_besOne : Continuous besOne := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  exact (hasDerivAt_series abs_coeff_besOne a).continuousAt

/-- `bes² + a besOne²` is at most `1` for `a ≥ 0`, since its derivative is `-besOne²`. -/
theorem bes_sq_add_le {a : ℝ} (ha : 0 ≤ a) : bes a ^ 2 + a * besOne a ^ 2 ≤ 1 := by
  set E : ℝ → ℝ := fun x => bes x ^ 2 + x * besOne x ^ 2 with hE
  have hc : ContinuousOn E (Ici 0) := by
    refine Continuous.continuousOn ?_
    exact (continuous_bes.pow 2).add (continuous_id.mul (continuous_besOne.pow 2))
  have h1 : AntitoneOn E (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => -besOne x ^ 2) (convex_Ici 0) hc
      (fun x hx => ?_) fun x _ => by nlinarith [sq_nonneg (besOne x)]
    rw [interior_Ici] at hx
    have hx : x ≠ 0 := ne_of_gt hx
    refine HasDerivAt.hasDerivWithinAt ?_
    have h2 := ((hasDerivAt_bes x).pow 2).add
      ((hasDerivAt_id x).mul ((hasDerivAt_besOne hx).pow 2))
    refine h2.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul, Pi.pow_apply]
    field_simp
    ring
  have h2 := h1 self_mem_Ici ha ha
  simpa [hE, bes_zero] using h2

theorem abs_bes_le {a : ℝ} (ha : 0 ≤ a) : |bes a| ≤ 1 := by
  have h1 := bes_sq_add_le ha
  have h2 := mul_nonneg ha (sq_nonneg (besOne a))
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

/-! ### The Bessel functions on the real line -/

/-- The Bessel function `J₀` on the real line, from Mathlib's `Complex.besselJ`. -/
noncomputable def J0 (x : ℝ) : ℝ := (besselJ 0 x).re

/-- The Bessel function `J₁` on the real line, from Mathlib's `Complex.besselJ`. -/
noncomputable def J1 (x : ℝ) : ℝ := (besselJ 1 x).re

lemma besselJ_nat (m : ℕ) (x : ℂ) : besselJ m x = (x / 2) ^ m *
    ∑' k : ℕ, (-1) ^ k / ((k.factorial : ℂ) * (m + k).factorial) * (x ^ 2 / 4) ^ k := by
  rw [besselJ, cpow_natCast, regularizedHGFun, FormalMultilinearSeries.sum]
  congr 1
  refine tsum_congr fun k => ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, regularizedHGFunSeries_coeff,
    regularizedHGFunCoeff]
  have h1 : (m : ℂ) + 1 + k = ((m + k : ℕ) : ℂ) + 1 := by push_cast; ring
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton,
    h1, Gamma_nat_eq_factorial, smul_eq_mul]
  rw [show -(x / 2) ^ 2 = (-1) * (x ^ 2 / 4) by ring, mul_pow]
  ring

theorem besselJ_zero_eq (x : ℝ) : besselJ 0 x = (bes (x ^ 2 / 4) : ℂ) := by
  have h := besselJ_nat 0 x
  rw [Nat.cast_zero, pow_zero, one_mul] at h
  rw [h, bes, ofReal_tsum]
  refine tsum_congr fun k => ?_
  push_cast
  rw [zero_add]
  ring

theorem besselJ_one_eq (x : ℝ) : besselJ 1 x = ((x / 2 * besOne (x ^ 2 / 4) : ℝ) : ℂ) := by
  have h := besselJ_nat 1 x
  rw [Nat.cast_one, pow_one] at h
  rw [h, besOne, ofReal_mul, ofReal_tsum]
  push_cast
  congr 1
  refine tsum_congr fun k => ?_
  rw [add_comm 1 k]

lemma J0_eq (x : ℝ) : J0 x = bes (x ^ 2 / 4) := by rw [J0, besselJ_zero_eq, ofReal_re]

lemma J1_eq (x : ℝ) : J1 x = x / 2 * besOne (x ^ 2 / 4) := by
  rw [J1, besselJ_one_eq, ofReal_re]

lemma ofReal_J0 (x : ℝ) : (J0 x : ℂ) = besselJ 0 x := by rw [J0_eq, besselJ_zero_eq]

lemma ofReal_J1 (x : ℝ) : (J1 x : ℂ) = besselJ 1 x := by rw [J1_eq, besselJ_one_eq]

theorem abs_J0_le (x : ℝ) : |J0 x| ≤ 1 := by rw [J0_eq]; exact abs_bes_le (by positivity)

lemma J0_kernel {t y : ℝ} (h : 0 ≤ t * y) : J0 (4 * π * √(t * y)) = bes (4 * π ^ 2 * y * t) := by
  rw [J0_eq, mul_pow, Real.sq_sqrt h]; congr 1; ring

/-! ### The Weyl-Hankel operator -/

/-- **Definition 6.3**, the Weyl-Hankel operator `(𝒲Φ)(y) = 2π ∫_0^∞ Φ(t) J₀(4π√(ty)) dt`. The
first form of the definition, by a Mellin-Barnes integral, is `weylHankel_eq_mellinBarnes`. -/
noncomputable def weylHankel (Φ : ℝ → ℂ) (y : ℝ) : ℂ :=
  2 * π * ∫ t in Ioi (0 : ℝ), Φ t * J0 (4 * π * √(t * y))

lemma weylHankel_eq {Φ : ℝ → ℂ} {y : ℝ} (hy : 0 ≤ y) :
    weylHankel Φ y = 2 * π * ∫ t in Ioi (0 : ℝ), Φ t * bes (4 * π ^ 2 * y * t) := by
  rw [weylHankel]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  rw [J0_kernel (by positivity)]

/-- `∫_0^∞ t^k e^{-λt} dt = k!/λ^{k+1}` for `Re λ > 0`. -/
lemma integral_pow_mul_exp {l : ℂ} (hl : 0 < l.re) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * exp (-l * t) = k.factorial / l ^ (k + 1) := by
  have h := ThreeModels.laplace_cpow (a := (k : ℂ) + 1) (r := l)
    (by simp only [add_re, natCast_re, one_re]; positivity) hl
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, show -((k : ℂ) + 1) = -((k + 1 : ℕ) : ℂ) by
    push_cast; ring, cpow_neg, cpow_natCast] at h
  calc _ = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (k : ℂ) * exp (-(l * t)) := by
        simp only [cpow_natCast, neg_mul]
    _ = _ := by rw [h, div_eq_inv_mul]

lemma integrableOn_pow_mul_exp {l : ℝ} (hl : 0 < l) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-l * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (b := l)
    (by have : (0 : ℝ) ≤ k := k.cast_nonneg
        linarith) one_pos hl
  simpa using h

lemma integral_pow_mul_exp_real {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-l * t) = k.factorial / l ^ (k + 1) := by
  have h := integral_pow_mul_exp (l := l) (by simpa using hl) k
  have h2 : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * exp (-l * t) =
      ((∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-l * t) : ℝ) : ℂ) := by
    refine Eq.trans ?_ integral_ofReal
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp
  rw [h2] at h
  exact_mod_cast h

/-- **Lemma 6.9** (Gaussian-Laplace Weyl kernel). For `G_λ(t) = e^{-λt}` with `Re λ > 0` and
`y ≥ 0`, `(𝒲G_λ)(y) = (2π/λ) e^{-4π²y/λ}`. -/
theorem weylHankel_exp {l : ℂ} (hl : 0 < l.re) {y : ℝ} (hy : 0 ≤ y) :
    weylHankel (fun t => exp (-l * t)) y = 2 * π / l * exp (-4 * π ^ 2 * y / l) := by
  have hl0 : l ≠ 0 := fun h => by simp [h] at hl
  set b : ℝ := 4 * π ^ 2 * y with hb
  have hb0 : 0 ≤ b := by positivity
  set F : ℕ → ℝ → ℂ := fun k t => ((-b) ^ k / (k.factorial : ℂ) ^ 2) * (t ^ k * exp (-l * t))
    with hF
  have hnorm : ∀ k : ℕ, ∀ t ∈ Ioi (0 : ℝ), ‖F k t‖ =
      b ^ k / (k.factorial : ℝ) ^ 2 * (t ^ k * Real.exp (-l.re * t)) := by
    intro k t ht
    have ht : 0 < t := ht
    simp only [hF, norm_mul, norm_div, norm_pow, norm_neg, norm_exp]
    rw [Complex.norm_of_nonneg hb0, Complex.norm_of_nonneg ht.le, Complex.norm_natCast]
    simp
  have hint : ∀ k, Integrable (F k) (volume.restrict (Ioi 0)) := by
    intro k
    refine Integrable.mono' ((integrableOn_pow_mul_exp hl k).const_mul
      (b ^ k / (k.factorial : ℝ) ^ 2)) (by fun_prop) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => (hnorm k t ht).le)
  have hsum : Summable fun k => ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
    refine ((Real.summable_pow_div_factorial (b / l.re)).mul_left (1 / l.re)).congr fun k => ?_
    rw [setIntegral_congr_fun measurableSet_Ioi (hnorm k), integral_const_mul,
      integral_pow_mul_exp_real hl, div_pow]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have h1 := integral_tsum_of_summable_integral_norm hint hsum
  have h2 : ∀ t : ℝ, ∑' k, F k t = exp (-l * t) * bes (4 * π ^ 2 * y * t) := by
    intro t
    rw [bes, ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [hF, ← hb]
    push_cast
    rw [neg_pow, mul_pow]
    ring
  rw [weylHankel_eq hy]
  rw [← integral_congr_ae (.of_forall h2), ← h1]
  have h3 : ∀ k, ∫ t in Ioi (0 : ℝ), F k t = 1 / l * ((-b / l) ^ k / k.factorial) := by
    intro k
    simp only [hF]
    rw [integral_const_mul, integral_pow_mul_exp hl, div_pow]
    have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
    ring
  rw [tsum_congr h3, tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp (-b / l : ℂ)).tsum_eq,
    ← exp_eq_exp_ℂ]
  rw [hb]
  push_cast
  ring_nf

/-- **Remark 6.5** (Sharp-cutoff kernel). For `Φ₀(t) = 1` on `(0,1]` and `0` elsewhere and `y > 0`,
`(𝒲Φ₀)(y) = J₁(4π√y)/√y`. -/
theorem weylHankel_cutoff {y : ℝ} (hy : 0 < y) :
    weylHankel ((Ioc 0 1).indicator 1) y = J1 (4 * π * √y) / √y := by
  have hs : 0 < √y := Real.sqrt_pos.2 hy
  set c : ℝ := 4 * π ^ 2 * y with hc
  have hc0 : c ≠ 0 := by positivity
  have h1 : ∫ t in (0 : ℝ)..1, bes (c * t) = besOne c := by
    have h2 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => c⁻¹ * ((c * t) * besOne (c * t)))
        (bes (c * t)) t := by
      intro t _
      have h3 := ((hasDerivAt_mul_besOne (c * t)).comp t
        ((hasDerivAt_id t).const_mul c)).const_mul c⁻¹
      refine h3.congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2
      ((continuous_bes.comp (by fun_prop)).intervalIntegrable _ _)]
    simp
    field_simp
  have h4 : ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator (1 : ℝ → ℂ) t * bes (c * t) =
      besOne c := by
    rw [← h1, ← intervalIntegral.integral_ofReal,
      intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp [indicator_of_mem ht, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht.1)]
    · by_cases ht' : t ∈ Ioi (0 : ℝ) <;> simp [indicator, ht]
  rw [weylHankel_eq hy.le, h4, J1_eq]
  rw [show (4 * π * √y) ^ 2 / 4 = c by rw [mul_pow, Real.sq_sqrt hy.le, hc]; ring]
  have : (√y : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp
  ring

/-! ### The symbol -/

/-- The Mellin symbol `W(s) = 2^{1-2s} π^{1-2s} Γ(s)/Γ(1-s)` of Proposition 6.4. -/
noncomputable def W (s : ℂ) : ℂ := 2 ^ (1 - 2 * s) * π ^ (1 - 2 * s) * Gamma s / Gamma (1 - s)

/-- **Proposition 6.4, the symbol.** `W(s) W(1-s) = 1` for every `s` that is not an integer. At an
integer one of the factors has a pole and the other a zero; the zero at `s = 1` is
`tendsto_W_one`. -/
theorem W_mul_W {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) : W s * W (1 - s) = 1 := by
  have h1 : Gamma s ≠ 0 := Gamma_ne_zero fun m h => hs (-m) (by push_cast; exact h)
  have h2 : Gamma (1 - s) ≠ 0 := Gamma_ne_zero fun m h => hs (1 + m) (by
    push_cast; linear_combination -h)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : (2 : ℂ) ^ (1 - 2 * s) * 2 ^ (1 - 2 * (1 - s)) = 1 := by
    rw [← cpow_add _ _ two_ne_zero, show 1 - 2 * s + (1 - 2 * (1 - s)) = 0 by ring, cpow_zero]
  have h4 : (π : ℂ) ^ (1 - 2 * s) * π ^ (1 - 2 * (1 - s)) = 1 := by
    rw [← cpow_add _ _ hπ, show 1 - 2 * s + (1 - 2 * (1 - s)) = 0 by ring, cpow_zero]
  rw [W, W, sub_sub_cancel]
  calc _ = (2 ^ (1 - 2 * s) * 2 ^ (1 - 2 * (1 - s))) * (π ^ (1 - 2 * s) * π ^ (1 - 2 * (1 - s))) *
        ((Gamma s / Gamma s) * (Gamma (1 - s) / Gamma (1 - s))) := by ring
    _ = 1 := by rw [h3, h4, div_self h1, div_self h2]; ring

/-- `W(s) → 0` for `s → 1`, so `W(1) = 0` also for the meromorphic function: the identity
`W(s) W(1-s) = 1` fails for `s = 1`. The paper states it for `s ∉ ℤ`. -/
theorem tendsto_W_one : Tendsto W (𝓝 1) (𝓝 0) ∧ W 1 = 0 ∧ W 0 * W 1 = 0 := by
  have hW1 : W 1 = 0 := by simp [W, Gamma_zero]
  refine ⟨?_, hW1, by rw [hW1, mul_zero]⟩
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : ContinuousAt (fun s : ℂ => 2 ^ (1 - 2 * s) * π ^ (1 - 2 * s) * Gamma s *
      (Gamma (1 - s))⁻¹) 1 := by
    refine ((ContinuousAt.mul ?_ ?_).mul ?_).mul ?_
    · exact ContinuousAt.const_cpow (by fun_prop) (.inl two_ne_zero)
    · exact ContinuousAt.const_cpow (by fun_prop) (.inl hπ)
    · refine (differentiableAt_Gamma _ fun m h => ?_).continuousAt
      have : (1 : ℝ) = -m := by simpa using congrArg re h
      have h2 : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
    · exact (differentiable_one_div_Gamma.continuous.comp (by fun_prop)).continuousAt
  have h2 := h1.tendsto
  rw [show (2 : ℂ) ^ (1 - 2 * (1 : ℂ)) * π ^ (1 - 2 * (1 : ℂ)) * Gamma 1 * (Gamma (1 - 1))⁻¹ = 0 by
    simp [Gamma_zero]] at h2
  exact h2.congr fun s => by rw [W, div_eq_mul_inv]

end TwoApparatuses
