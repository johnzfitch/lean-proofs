/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", proof of Theorem 2.3, Step 5: the
moments determine the measure `dν_{3/2}`.

The paper uses Carleman's criterion (`Moments.lean` has its formulas for the moments). Here the
exponential decay of the density is used directly. If `e^{t|x|}` is integrable for `μ` and `ν` has
the same moments, then `∫ cosh(tx) dν = ∫ cosh(tx) dμ`, because the series of `cosh` has positive
terms. So the integrals `∫ e^{zx} dμ` and `∫ e^{zx} dν` are analytic for `|Re z| < t`. They have the
same Taylor series at `0`, so they agree in the strip. On the imaginary axis they are the
characteristic functions, which determine the measures.
-/
import NAKFractions.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

namespace NAKFractions

open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped Real

section General

variable {μ ν : Measure ℝ}

/-- `∫⁻ cosh(tx) dμ = ∑ t^{2n}/(2n)! ∫⁻ x^{2n} dμ`. -/
lemma lintegral_cosh (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.cosh (t * x)) ∂μ =
      ∑' n : ℕ, ENNReal.ofReal (t ^ (2 * n) / (2 * n).factorial) *
        ∫⁻ x, ENNReal.ofReal (x ^ (2 * n)) ∂μ := by
  have h1 : ∀ x : ℝ, ENNReal.ofReal (Real.cosh (t * x)) =
      ∑' n : ℕ, ENNReal.ofReal (t ^ (2 * n) / (2 * n).factorial) *
        ENNReal.ofReal (x ^ (2 * n)) := by
    intro x
    have h2 := Real.hasSum_cosh (t * x)
    have h3 : ∀ n : ℕ, 0 ≤ (t * x) ^ (2 * n) / (2 * n).factorial := fun n =>
      div_nonneg (by rw [pow_mul]; positivity) (by positivity)
    rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h3 h2.summable]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (by rw [pow_mul]; positivity) (by positivity)), mul_pow,
      div_mul_eq_mul_div]
  simp_rw [h1]
  rw [lintegral_tsum fun n => by fun_prop]
  exact tsum_congr fun n => lintegral_const_mul _ (by fun_prop)

/-- If `cosh(tx)` is integrable and `|s| < t`, then `e^{ux}` is integrable for all `u` near `s`. -/
lemma mem_expSet_of_cosh {t : ℝ} (h : Integrable (fun x => Real.cosh (t * x)) μ) {s : ℝ}
    (hs : |s| < t) : s ∈ interior (integrableExpSet id μ) := by
  refine mem_interior.2 ⟨Ioo (-t) t, fun u hu => ?_, isOpen_Ioo, abs_lt.1 hs⟩
  refine (h.const_mul 2).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, id]
  have h1 : u * x ≤ |t * x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_lt.2 hu).le.trans (le_abs_self t)) (abs_nonneg x)
  refine (Real.exp_le_exp.2 h1).trans ?_
  rw [← Real.cosh_abs (t * x), Real.cosh_eq]
  linarith [Real.exp_pos (-|t * x|)]

/-- **A measure with an exponential moment is determined by its moments.** If `cosh(tx)` is
integrable for `μ` with some `t > 0`, and `ν` is a measure for which all powers are integrable and
`∫ xⁿ dν = ∫ xⁿ dμ` for all `n`, then `ν = μ`. The case `n = 0` says that `ν` is finite. -/
theorem ext_of_moments [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t)
    (hμ : Integrable (fun x => Real.cosh (t * x)) μ)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) ν)
    (h : ∀ n : ℕ, ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ) : ν = μ := by
  have hfin : IsFiniteMeasure ν := by
    have h0 := hν 0
    simp only [pow_zero, integrable_const_iff, one_ne_zero, false_or] at h0
    exact h0
  have hμ' : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ := fun n => by
    simpa using integrable_poly_mul_exp (mem_expSet_of_cosh hμ (s := 0) (by simpa using ht))
      (Polynomial.X ^ n)
  -- `cosh(tx)` is integrable for `ν` too
  have hν' : Integrable (fun x => Real.cosh (t * x)) ν := by
    have hc : ∀ (ρ : Measure ℝ), Integrable (fun x => Real.cosh (t * x)) ρ ↔
        ∫⁻ x, ENNReal.ofReal (Real.cosh (t * x)) ∂ρ < ⊤ := fun ρ => by
      rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (Real.cosh_pos _).le)]
      exact ⟨fun h => h.2, fun h => ⟨by fun_prop, h⟩⟩
    rw [hc, lintegral_cosh] at hμ ⊢
    refine lt_of_le_of_lt (le_of_eq (tsum_congr fun n => ?_)) hμ
    have hp : ∀ x : ℝ, 0 ≤ x ^ (2 * n) := fun x => by rw [pow_mul]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (hν _) (Eventually.of_forall hp),
      ← ofReal_integral_eq_lintegral_ofReal (hμ' _) (Eventually.of_forall hp), h]
  -- the two transforms are analytic in the strip and have the same Taylor series
  set S : Set ℂ := {z | |z.re| < t} with hS
  have hSconv : Convex ℝ S := by
    have : S = reLm ⁻¹' Ioo (-t) t := by ext z; simp [hS, abs_lt]
    rw [this]
    exact (convex_Ioo _ _).linear_preimage reLm
  have a1 : AnalyticOnNhd ℂ (complexMGF id μ) S := fun z hz =>
    analyticAt_complexMGF (mem_expSet_of_cosh hμ hz)
  have a2 : AnalyticOnNhd ℂ (complexMGF id ν) S := fun z hz =>
    analyticAt_complexMGF (mem_expSet_of_cosh hν' hz)
  have h0 : (0 : ℂ) ∈ S := by simpa [hS] using ht
  have hd : ∀ n, iteratedDeriv n (complexMGF id ν) 0 = iteratedDeriv n (complexMGF id μ) 0 := by
    intro n
    rw [iteratedDeriv_complexMGF (mem_expSet_of_cosh hν' h0),
      iteratedDeriv_complexMGF (mem_expSet_of_cosh hμ h0)]
    have e : ∀ (ρ : Measure ℝ), ∫ x, ((id x : ℝ) : ℂ) ^ n * cexp (0 * (id x : ℝ)) ∂ρ =
        ((∫ x, x ^ n ∂ρ : ℝ) : ℂ) := fun ρ => by
      rw [← integral_complex_ofReal]
      simp
    rw [e, e, h]
  have hev : complexMGF id ν =ᶠ[𝓝 0] complexMGF id μ := by
    have p1 := (a1 0 h0).hasFPowerSeriesAt
    have p2 := (a2 0 h0).hasFPowerSeriesAt
    simp_rw [hd] at p2
    filter_upwards [p1.eventually_hasSum_sub, p2.eventually_hasSum_sub] with z h1 h2
    exact h2.unique h1
  have heq := a2.eqOn_of_preconnected_of_eventuallyEq a1 hSconv.isPreconnected h0 hev
  refine Measure.ext_of_charFun ?_
  ext s
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact heq (by simpa [hS] using ht)

end General

/-- `cosh(tξ)` is integrable for `dν_{3/2}` when `|t| < π`. -/
lemma integrable_cosh_nuA {t : ℝ} (ht : |t| < π) :
    Integrable (fun ξ => Real.cosh (t * ξ)) nuA := by
  have h1 := interior_subset (mem_expSet (lam := 3 / 4) (by norm_num) ht)
  have h2 := interior_subset (mem_expSet (lam := 3 / 4) (by norm_num) (t := -t) (by rwa [abs_neg]))
  rw [← nuA_eq] at h1 h2
  refine ((Integrable.add h1 h2).div_const 2).congr (Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply, id]
  rw [Real.cosh_eq, neg_mul]

/-- **Theorem 2.3, Step 5**: the moment problem for `dν_{3/2}` is determinate. A measure on `ℝ` for
which all powers are integrable and which has the moments of `dν_{3/2}` is `dν_{3/2}`. -/
theorem nuA_determinate {ν : Measure ℝ} (hν : ∀ n : ℕ, Integrable (fun ξ : ℝ => ξ ^ n) ν)
    (h : ∀ n : ℕ, ∫ ξ, ξ ^ n ∂ν = ∫ ξ, ξ ^ n ∂nuA) : ν = nuA := by
  have : IsFiniteMeasure nuA := ⟨by rw [nuA_univ]; exact ENNReal.ofReal_lt_top⟩
  exact ext_of_moments one_pos (integrable_cosh_nuA (by
    rw [abs_one]; linarith [Real.two_le_pi])) hν h

end NAKFractions
