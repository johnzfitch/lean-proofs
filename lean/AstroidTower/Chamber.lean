/-
"The Astroid Tower", Section 8: the half-line Gaussian `J₊(b, t) = ∫₀^∞ e^{-πtx² - πbx} dx`, the sum
of the Mordell integral over the chambers and the expansion of `J₊` in `b` (first part of
Proposition 8.1).

The sum converges, but not absolutely, so it is stated for the partial sums. The proof is the
paper's: on `x > 0` the partial sums of `1/cosh πx` are `(1 - (-1)^N e^{-2πNx})/cosh πx`. The sum is
proved for `Re t > 0`, and for `Re t = 0` when `|Re u| < 1/2`, which is the remark after Lemma 8.3.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Gamma

namespace AstroidTower

open MeasureTheory Set Filter Topology Complex
open scoped Real

/-- The half-line Gaussian `J₊(b, t) = ∫₀^∞ e^{-πtx² - πbx} dx`. -/
noncomputable def Jplus (b t : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), cexp (-π * t * x ^ 2 - π * b * x)

lemma norm_kernel (b t : ℂ) (x : ℝ) : ‖cexp (-π * t * x ^ 2 - π * b * x)‖ =
    Real.exp (-π * t.re * x ^ 2 - π * b.re * x) := by
  rw [Complex.norm_exp]
  congr 1
  have : (-π * t * x ^ 2 - π * b * x : ℂ) =
      ((-π * x ^ 2 : ℝ) : ℂ) * t - ((π * x : ℝ) : ℂ) * b := by push_cast; ring
  rw [this, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

lemma integrableOn_kernel {b t : ℂ} (h : 0 < t.re ∨ 0 ≤ t.re ∧ 0 < b.re) :
    IntegrableOn (fun x : ℝ => cexp (-π * t * x ^ 2 - π * b * x)) (Ioi 0) := by
  rcases h with h | ⟨h, hb⟩
  · have h1 : 0 < (π * t : ℂ).re := by rw [Complex.re_ofReal_mul]; positivity
    refine ((integrable_cexp_quadratic h1 (-π * b) 0).congr (ae_of_all _ fun x => ?_)).integrableOn
    simp only
    congr 1; ring
  · refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 (mul_pos Real.pi_pos hb))
      (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_))
    rw [norm_kernel]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ π * t.re * x ^ 2 := by positivity
    linarith

/-! ### The Mordell integral as a sum over the chambers -/

/-- The integrand of the Mordell integral. -/
noncomputable def mordell (t u : ℂ) (x : ℝ) : ℂ :=
  cexp (-π * t * x ^ 2 - 2 * π * u * x) / Complex.cosh (π * x)

lemma cosh_ne (x : ℝ) : Complex.cosh (π * x) ≠ 0 := by
  have h : Complex.cosh (π * x) = ((Real.cosh (π * x) : ℝ) : ℂ) := by push_cast; rfl
  rw [h]; exact_mod_cast (Real.cosh_pos _).ne'

lemma norm_mordell_le (t u : ℂ) (x : ℝ) :
    ‖mordell t u x‖ ≤ 2 * ‖cexp (-π * t * x ^ 2 - π * (1 + 2 * u) * x)‖ := by
  have h : Complex.cosh (π * x) = ((Real.cosh (π * x) : ℝ) : ℂ) := by push_cast; rfl
  have h1 : cexp (-π * t * x ^ 2 - 2 * π * u * x) =
      cexp (-π * t * x ^ 2 - π * (1 + 2 * u) * x) * ((Real.exp (π * x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [mordell, h, norm_div, h1, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.cosh_pos _).le,
    div_le_iff₀ (Real.cosh_pos _)]
  have h2 : Real.exp (π * x) ≤ 2 * Real.cosh (π * x) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(π * x))]
  calc _ ≤ ‖cexp (-π * t * x ^ 2 - π * (1 + 2 * u) * x)‖ * (2 * Real.cosh (π * x)) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

lemma continuous_mordell (t u : ℂ) : Continuous (mordell t u) :=
  Continuous.div (by fun_prop) (by fun_prop) cosh_ne

/-- The convergence condition: `Re t > 0`, or `Re t = 0` and `|Re u| < 1/2`. -/
def Admissible (t u : ℂ) : Prop := 0 < t.re ∨ 0 ≤ t.re ∧ |u.re| < 1 / 2

lemma Admissible.neg {t u : ℂ} (h : Admissible t u) : Admissible t (-u) := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [Complex.neg_re, abs_neg]⟩

lemma Admissible.kernel {t u : ℂ} (h : Admissible t u) (n : ℕ) :
    0 < t.re ∨ 0 ≤ t.re ∧ 0 < (2 * n + 1 + 2 * u).re := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have e : (2 * n + 1 + 2 * u : ℂ).re = 2 * n + 1 + 2 * u.re := by simp
    have := (abs_lt.1 h').1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [e]; linarith

lemma integrableOn_mordell {t u : ℂ} (h : Admissible t u) : IntegrableOn (mordell t u) (Ioi 0) := by
  have h1 := h.kernel 0
  simp only [Nat.cast_zero, mul_zero, zero_add] at h1
  refine Integrable.mono' ((integrableOn_kernel h1).norm.const_mul 2)
    (continuous_mordell t u).aestronglyMeasurable (ae_of_all _ fun x => norm_mordell_le t u x)

/-- The partial sums of the expansion of `1/cosh πx`, times the Gaussian. -/
lemma partial_sum (t u : ℂ) (x : ℝ) (N : ℕ) :
    2 * ∑ n ∈ Finset.range N, (-1) ^ n * cexp (-π * t * x ^ 2 - π * (2 * n + 1 + 2 * u) * x) =
      mordell t u x * (1 - (-1) ^ N * cexp (-2 * π * x) ^ N) := by
  have hc := cosh_ne x
  rw [mordell, div_mul_eq_mul_div, eq_div_iff hc]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, add_mul, ih]
    have e1 : cexp (-π * t * x ^ 2 - π * (2 * N + 1 + 2 * u) * x) =
        cexp (-π * t * x ^ 2 - 2 * π * u * x) * cexp (-2 * π * x) ^ N * cexp (-(π * x)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have e2 : cexp (-2 * π * x) = cexp (-(π * x)) * cexp (-(π * x)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e3 : cexp (-(π * x)) * cexp (π * x) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [e1, Complex.cosh, pow_succ (cexp (-2 * π * x)) N]
    set E := cexp (-2 * π * x) ^ N
    set G := cexp (-π * t * x ^ 2 - 2 * π * u * x)
    rw [e2]
    linear_combination (-1) ^ N * G * E * e3

lemma half_chamber_sum {t u : ℂ} (h : Admissible t u) :
    Tendsto (fun N : ℕ => 2 * ∑ n ∈ Finset.range N, (-1) ^ n * Jplus (2 * n + 1 + 2 * u) t) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), mordell t u x)) := by
  have e : ∀ N : ℕ, 2 * ∑ n ∈ Finset.range N, (-1) ^ n * Jplus (2 * n + 1 + 2 * u) t =
      ∫ x in Ioi (0 : ℝ), mordell t u x * (1 - (-1) ^ N * cexp (-2 * π * x) ^ N) := by
    intro N
    simp only [← partial_sum]
    rw [integral_const_mul, integral_finsetSum _ fun n _ =>
      (integrableOn_kernel (h.kernel n)).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, Jplus]
  simp only [e]
  have hn : ∀ x : ℝ, 0 < x → ‖cexp (-2 * π * x)‖ < 1 := fun x hx => by
    have e : (-2 * π * x : ℂ) = ((-2 * π * x : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_lt_one_iff]
    have := mul_pos Real.pi_pos hx
    linarith
  refine tendsto_integral_of_dominated_convergence (fun x => ‖mordell t u x‖ * 2)
    (fun N => ((continuous_mordell t u).mul (by fun_prop)).aestronglyMeasurable)
    ((integrableOn_mordell h).norm.mul_const 2) (fun N => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖1 - (-1) ^ N * cexp (-2 * π * x) ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖(-1) ^ N * cexp (-2 * π * x) ^ N‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
          linarith [pow_le_one₀ (n := N) (norm_nonneg _) (hn x hx).le]
      _ = 2 := by norm_num
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have h1 : Tendsto (fun N : ℕ => (-1 : ℂ) ^ N * cexp (-2 * π * x) ^ N) atTop (𝓝 0) := by
      simp only [← mul_pow]
      refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
      rw [norm_mul, norm_neg, norm_one, one_mul]; exact hn x hx
    simpa using (h1.const_sub 1).const_mul (mordell t u x)

lemma mordell_neg (t u : ℂ) (x : ℝ) : mordell t u (-x) = mordell t (-u) x := by
  rw [mordell, mordell]
  push_cast
  rw [mul_neg (π : ℂ), Complex.cosh_neg]
  congr 2; ring

lemma integrable_mordell {t u : ℂ} (h : Admissible t u) : Integrable (mordell t u) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, integrableOn_mordell h⟩
  have h1 := integrableOn_mordell h.neg
  have e : mordell t u ∘ Neg.neg = mordell t (-u) := funext fun x => mordell_neg t u x
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding, e, Set.neg_preimage, neg_Iic, neg_zero,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact h1

/-- **Proposition 8.1**, the sum over the chambers: for `Re t > 0`, and also for `Re t = 0` when
`|Re u| < 1/2`,
`∫ e^{-πtx² - 2πux}/cosh πx dx = 2 ∑_{n≥0} (-1)ⁿ (J₊(2n+1+2u, t) + J₊(2n+1-2u, t))`,
the sum being the limit of its partial sums. -/
theorem chamber_sum {t u : ℂ} (h : Admissible t u) :
    Tendsto (fun N : ℕ => 2 * ∑ n ∈ Finset.range N,
      (-1) ^ n * (Jplus (2 * n + 1 + 2 * u) t + Jplus (2 * n + 1 - 2 * u) t)) atTop
      (𝓝 (∫ x : ℝ, cexp (-π * t * x ^ 2 - 2 * π * u * x) / Complex.cosh (π * x))) := by
  have h1 := half_chamber_sum h
  have h2 := half_chamber_sum h.neg
  have e1 : ∫ x : ℝ, cexp (-π * t * x ^ 2 - 2 * π * u * x) / Complex.cosh (π * x) =
      (∫ x in Ioi (0 : ℝ), mordell t u x) + ∫ x in Ioi (0 : ℝ), mordell t (-u) x := by
    have h3 := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (integrable_mordell h)
    rw [compl_Ioi] at h3
    have h4 := integral_comp_neg_Ioi 0 (mordell t u)
    rw [neg_zero] at h4
    simp only [mordell_neg] at h4
    rw [h4]; exact h3.symm
  rw [e1]
  refine (h1.add h2).congr fun N => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_add, mul_neg, ← sub_eq_add_neg]

end AstroidTower
