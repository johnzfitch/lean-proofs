/-
"The Astroid Tower", Proposition 8.1, second part: the expansion of the half-line Gaussian
`J₊(b, t)` in `b`, the arithmetic of its coefficients for algebraic `t`, the rationality of the cusp
expansion of the astroid, and the separation of the two. The transcendence of `π`, which the paper
uses without proof, is proved in `Pi.lean`.
-/
import AstroidTower.Chamber
import AstroidTower.Pi
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.PowerSeries.Basic

namespace AstroidTower

open MeasureTheory Set Filter Topology
open scoped Real Nat

/-! ### The expansion in `b` -/

/-- The coefficient of `bⁿ` in the expansion of `J₊(b, t)`:
`1/(2√t) · (-1)ⁿ/Γ(n/2 + 1) · (√π/(2√t))ⁿ`. -/
noncomputable def chamberCoeff (t : ℝ) (n : ℕ) : ℝ :=
  1 / (2 * √t) * ((-1) ^ n / Real.Gamma (n / 2 + 1) * (√π / (2 * √t)) ^ n)

/-- The moments of the half-line Gaussian. -/
lemma integral_pow_gaussian {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(π * t) * x ^ 2) =
      1 / 2 * Real.Gamma ((n + 1) / 2) / √(π * t) ^ (n + 1) := by
  have hπt : 0 < π * t := by positivity
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := n) two_pos
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hπt
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  have e : (π * t) ^ (-((n : ℝ) + 1) / 2) = (√(π * t) ^ (n + 1))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hπt.le, ← Real.rpow_neg hπt.le]
    congr 1; push_cast; ring
  rw [h, e]; ring

/-- The duplication formula, in the form needed: `Γ((n+1)/2) Γ(n/2+1) = n! √π / 2ⁿ`. -/
lemma gamma_half_mul (n : ℕ) :
    Real.Gamma ((n + 1) / 2) * Real.Gamma (n / 2 + 1) = n ! * √π / 2 ^ n := by
  have h := Real.Gamma_mul_Gamma_add_half ((n + 1) / 2)
  have e1 : ((n : ℝ) + 1) / 2 + 1 / 2 = n / 2 + 1 := by ring
  have e2 : 2 * (((n : ℝ) + 1) / 2) = n + 1 := by ring
  have e3 : (2 : ℝ) ^ (1 - ((n : ℝ) + 1)) = (2 ^ n)⁻¹ := by
    rw [show 1 - ((n : ℝ) + 1) = -(n : ℝ) by ring, Real.rpow_neg two_pos.le, Real.rpow_natCast]
  rw [e1, e2, e3, Real.Gamma_nat_eq_factorial] at h
  rw [h]; ring

/-- The term of the expansion: `∫ (-πbx)ⁿ/n! e^{-πtx²} dx` is the coefficient times `bⁿ`. -/
lemma term_eq {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (-π) ^ n / n ! * (1 / 2 * Real.Gamma ((n + 1) / 2) / √(π * t) ^ (n + 1)) =
      chamberCoeff t n := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have e1 : Real.Gamma (((n : ℝ) + 1) / 2) = n ! * √π / 2 ^ n / Real.Gamma (n / 2 + 1) :=
    eq_div_of_mul_eq hG.ne' (gamma_half_mul n)
  have e2 : (-π) ^ n = (-1) ^ n * (√π ^ n * √π ^ n) := by
    rw [← mul_pow, ← mul_pow, Real.mul_self_sqrt Real.pi_pos.le]; ring
  rw [e1, e2, Real.sqrt_mul Real.pi_pos.le, chamberCoeff, mul_pow, pow_succ (√π), pow_succ (√t),
    div_pow, mul_pow]
  field_simp

/-- **Proposition 8.1**, the expansion of `J₊(b, t)` in `b`, for `t > 0` and every complex `b`:
`J₊(b, t) = 1/(2√t) ∑ (-1)ⁿ/Γ(n/2+1) (√π/(2√t))ⁿ bⁿ`. -/
theorem Jplus_hasSum {t : ℝ} (ht : 0 < t) (b : ℂ) :
    HasSum (fun n => (chamberCoeff t n : ℂ) * b ^ n) (Jplus b t) := by
  have hf : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), (-π * b * x) ^ n / n ! * Complex.exp (-(π * t) * x ^ 2) =
      chamberCoeff t n * b ^ n := by
    intro n
    have e : ∀ x : ℝ, (-π * b * x : ℂ) ^ n / n ! * Complex.exp (-(π * t) * x ^ 2) =
        (((-π) ^ n / n ! : ℝ) : ℂ) * b ^ n * ((x ^ n * Real.exp (-(π * t) * x ^ 2) : ℝ) : ℂ) := by
      intro x; push_cast; ring
    simp only [e]
    rw [integral_const_mul, integral_complex_ofReal, integral_pow_gaussian ht, ← term_eq ht]
    push_cast; ring
  simp only [← hf]
  refine hasSum_integral_of_dominated_convergence
    (fun n x => (π * ‖b‖ * x) ^ n / n ! * Real.exp (-(π * t) * x ^ 2)) (fun n => by fun_prop)
    (fun n => ?_) (ae_of_all _ fun x => (Real.summable_pow_div_factorial _).mul_right _) ?_ ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have hx : (0 : ℝ) < x := hx
    have e : (-(π * t) * x ^ 2 : ℂ) = ((-(π * t) * x ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_mul, norm_div, norm_pow, norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hx.le,
      Complex.norm_natCast, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  · have e : ∀ x : ℝ, ∑' n : ℕ, (π * ‖b‖ * x) ^ n / n ! * Real.exp (-(π * t) * x ^ 2) =
        ‖Complex.exp (-π * (t : ℂ) * x ^ 2 - π * ((-‖b‖ : ℝ) : ℂ) * x)‖ := by
      intro x
      have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (π * ‖b‖ * x)).tsum_eq
      rw [← Real.exp_eq_exp_ℝ] at h
      rw [tsum_mul_right, norm_kernel, Complex.ofReal_re, Complex.ofReal_re, h, ← Real.exp_add]
      congr 1; ring
    simp only [e]
    exact (integrableOn_kernel (b := ((-‖b‖ : ℝ) : ℂ)) (Or.inl (by simpa using ht))).norm
  · refine ae_of_all _ fun x => ?_
    have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-π * b * x)).mul_right
      (Complex.exp (-(π * t) * x ^ 2))
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at h
    convert h using 2
    ring

/-! ### The arithmetic of the coefficients -/

/-- **Proposition 8.1**: for algebraic `t > 0` the coefficient of `bⁿ` is a nonzero algebraic
multiple of `π^⌊n/2⌋`. -/
theorem chamberCoeff_algebraic {t : ℝ} (ht : 0 < t) (halg : IsAlgebraic ℚ t) (n : ℕ) :
    ∃ a : ℝ, IsAlgebraic ℚ a ∧ a ≠ 0 ∧ chamberCoeff t n = a * π ^ (n / 2) := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hsa : IsAlgebraic ℚ (√t) := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rwa [Real.sq_sqrt ht.le]
  have hnat : ∀ m : ℕ, IsAlgebraic ℚ (m : ℝ) := fun m => isAlgebraic_natCast m
  have hdiv : ∀ {a b : ℝ}, IsAlgebraic ℚ a → IsAlgebraic ℚ b → IsAlgebraic ℚ (a / b) :=
    fun ha hb => by rw [div_eq_mul_inv]; exact ha.mul hb.inv
  have h2 : IsAlgebraic ℚ (2 * √t) := by simpa using (hnat 2).mul hsa
  have hsign : IsAlgebraic ℚ ((-1 : ℝ) ^ n) := (isAlgebraic_one.neg).pow n
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · refine ⟨1 / (2 * √t) * ((-1) ^ (2 * j) / j ! * (1 / (2 * √t)) ^ (2 * j)), ?_, by positivity, ?_⟩
    · exact (hdiv isAlgebraic_one h2).mul ((hdiv hsign (hnat _)).mul
        ((hdiv isAlgebraic_one h2).pow _))
    · have e : (((2 * j : ℕ) : ℝ) / 2 + 1) = j + 1 := by push_cast; ring
      have e2 : √π ^ (2 * j) = π ^ j := by rw [pow_mul, Real.sq_sqrt Real.pi_pos.le]
      rw [chamberCoeff, e, Real.Gamma_nat_eq_factorial, div_pow, e2,
        Nat.mul_div_cancel_left j two_pos, div_pow]
      ring
  · refine ⟨1 / (2 * √t) * ((-1) ^ (2 * j + 1) * (2 ^ (j + 1) / (2 * j + 1)‼) *
      (1 / (2 * √t)) ^ (2 * j + 1)), ?_, ?_, ?_⟩
    · have h3 : IsAlgebraic ℚ ((2 : ℝ) ^ (j + 1)) := by simpa using (hnat 2).pow (j + 1)
      exact (hdiv isAlgebraic_one h2).mul ((hsign.mul (hdiv h3 (hnat _))).mul
        ((hdiv isAlgebraic_one h2).pow _))
    · have : (0 : ℝ) < (2 * j + 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
      have h4 : ((-1 : ℝ)) ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      positivity
    · have e : (((2 * j + 1 : ℕ) : ℝ) / 2 + 1) = j + 1 + 1 / 2 := by push_cast; ring
      have e2 : √π ^ (2 * j + 1) = π ^ j * √π := by
        rw [pow_succ, pow_mul, Real.sq_sqrt Real.pi_pos.le]
      have e3 : (2 * j + 1) / 2 = j := by omega
      have : (0 : ℝ) < (2 * j + 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
      rw [chamberCoeff, e, Real.Gamma_nat_add_one_add_half, div_pow, e2, e3, div_pow, one_pow]
      field_simp

/-- **Proposition 8.1**: for algebraic `t` the coefficients of `b⁰` and `b¹` are algebraic. -/
theorem chamberCoeff_low {t : ℝ} (ht : 0 < t) (halg : IsAlgebraic ℚ t) :
    IsAlgebraic ℚ (chamberCoeff t 0) ∧ IsAlgebraic ℚ (chamberCoeff t 1) := by
  constructor
  · obtain ⟨a, h1, -, h2⟩ := chamberCoeff_algebraic ht halg 0
    rw [h2]; simpa using h1
  · obtain ⟨a, h1, -, h2⟩ := chamberCoeff_algebraic ht halg 1
    rw [h2]; simpa using h1

/-- A nonzero algebraic multiple of `π^m`, `m ≥ 1`, is transcendental, because `π` is. -/
lemma transcendental_mul_pi_pow {a : ℝ} (ha : IsAlgebraic ℚ a)
    (ha0 : a ≠ 0) {m : ℕ} (hm : m ≠ 0) : Transcendental ℚ (a * π ^ m) := by
  intro h
  have h1 : IsAlgebraic ℚ (π ^ m) := by
    have : π ^ m = a⁻¹ * (a * π ^ m) := by field_simp
    rw [this]; exact ha.inv.mul h
  exact transcendental_pi (h1.of_pow (Nat.pos_of_ne_zero hm))

/-- **Proposition 8.1**: for algebraic `t` the coefficients of `bⁿ` with `n ≥ 2` are
transcendental. -/
theorem chamberCoeff_transcendental {t : ℝ} (ht : 0 < t)
    (halg : IsAlgebraic ℚ t) {n : ℕ} (hn : 2 ≤ n) : Transcendental ℚ (chamberCoeff t n) := by
  obtain ⟨a, h1, h2, h3⟩ := chamberCoeff_algebraic ht halg n
  rw [h3]
  exact transcendental_mul_pi_pow h1 h2 (by omega)

/-! ### The cusp expansion of the astroid -/

/-- The cusp expansion of the astroid as a formal power series over `ℚ`: the cube of
`1 - (1 - δ)^(2/3)`, with the binomial coefficients of `2/3`. -/
noncomputable def cuspSeries : PowerSeries ℚ :=
  (1 - PowerSeries.mk fun n => (-1) ^ n * Ring.choose (2 / 3 : ℚ) n) ^ 3

/-- The series `f` over `ℚ` sums to `s` at `δ`. -/
def SumsTo (f : PowerSeries ℚ) (δ s : ℝ) : Prop :=
  HasSum (fun n => ((PowerSeries.coeff n f : ℚ) : ℝ) * δ ^ n) s

lemma SumsTo.mul {f g : PowerSeries ℚ} {δ s r : ℝ} (hf : SumsTo f δ s) (hg : SumsTo g δ r) :
    SumsTo (f * g) δ (s * r) := by
  have h1 := hf.summable.norm
  have h2 := hg.summable.norm
  have e : ∀ n, ((PowerSeries.coeff n (f * g) : ℚ) : ℝ) * δ ^ n =
      ∑ kl ∈ Finset.antidiagonal n, ((PowerSeries.coeff kl.1 f : ℚ) : ℝ) * δ ^ kl.1 *
        (((PowerSeries.coeff kl.2 g : ℚ) : ℝ) * δ ^ kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.mem_antidiagonal.1 hkl, pow_add]
    push_cast; ring
  rw [SumsTo]
  simp only [e]
  rw [← hf.tsum_eq, ← hg.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2).of_norm.hasSum

lemma sumsTo_one (δ : ℝ) : SumsTo 1 δ 1 := by
  have h := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  refine h.congr_fun fun n => ?_
  rw [PowerSeries.coeff_one]
  split_ifs with hn
  · rw [hn]; simp
  · simp

lemma SumsTo.sub {f g : PowerSeries ℚ} {δ s r : ℝ} (hf : SumsTo f δ s) (hg : SumsTo g δ r) :
    SumsTo (f - g) δ (s - r) := by
  refine (HasSum.sub hf hg).congr_fun fun n => ?_
  rw [map_sub]; push_cast; ring

/-- **Proposition 8.1**: the cusp expansion of the astroid lies in `ℚ⟦δ⟧`. For `|δ| < 1` the series
`cuspSeries`, with rational coefficients, sums to `(1 - (1 - δ)^(2/3))³`. -/
theorem cuspSeries_hasSum {δ : ℝ} (hδ : |δ| < 1) :
    HasSum (fun n => ((PowerSeries.coeff n cuspSeries : ℚ) : ℝ) * δ ^ n)
      ((1 - (1 - δ) ^ (2 / 3 : ℝ)) ^ 3) := by
  have h1 : SumsTo (PowerSeries.mk fun n => (-1) ^ n * Ring.choose (2 / 3 : ℚ) n) δ
      ((1 - δ) ^ (2 / 3 : ℝ)) := by
    have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 2 / 3)).hasSum (y := -δ) (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_neg, Real.norm_eq_abs]
      exact ENNReal.ofReal_lt_one.2 hδ)
    rw [zero_add, ← sub_eq_add_neg] at h
    refine h.congr_fun fun n => ?_
    rw [binomialSeries_apply, PowerSeries.coeff_mk, List.ofFn_const, List.prod_replicate,
      smul_eq_mul]
    have e : (Ring.choose (2 / 3 : ℝ) n) = ((Ring.choose (2 / 3 : ℚ) n : ℚ) : ℝ) := by
      have := Ring.map_choose (algebraMap ℚ ℝ) (2 / 3 : ℚ) n
      rw [show (algebraMap ℚ ℝ) (2 / 3 : ℚ) = 2 / 3 by simp] at this
      exact this.symm
    rw [e, neg_pow]; push_cast; ring
  have h2 := (sumsTo_one δ).sub h1
  have h3 := (h2.mul h2).mul h2
  rw [← pow_two, ← pow_succ, ← pow_two, ← pow_succ] at h3
  exact h3

/-- The first coefficients of the cusp series: `⁸⁄₂₇ δ³ + ⁴⁄₂₇ δ⁴ + ⋯`. -/
theorem cuspSeries_coeff : PowerSeries.coeff 0 cuspSeries = 0 ∧ PowerSeries.coeff 1 cuspSeries = 0 ∧
    PowerSeries.coeff 2 cuspSeries = 0 ∧ PowerSeries.coeff 3 cuspSeries = 8 / 27 ∧
    PowerSeries.coeff 4 cuspSeries = 4 / 27 := by
  have h2 : Ring.choose (2 / 3 : ℚ) 2 = -1 / 9 := by
    have h := Ring.descPochhammer_eq_factorial_smul_choose (2 / 3 : ℚ) 2
    simp [descPochhammer_succ_right, Polynomial.smeval_sub, Polynomial.smeval_mul] at h
    linarith
  set g : PowerSeries ℚ := PowerSeries.mk fun n => -((-1) ^ (n + 1) *
    Ring.choose (2 / 3 : ℚ) (n + 1)) with hg
  have e : cuspSeries = PowerSeries.X ^ 3 * g ^ 3 := by
    rw [cuspSeries, ← mul_pow]
    congr 1
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [mul_comm, PowerSeries.coeff_succ_mul_X, map_sub, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_one]
      simp
  have g0 : PowerSeries.coeff 0 g = 2 / 3 := by
    rw [hg, PowerSeries.coeff_mk]; simp
  have g1 : PowerSeries.coeff 1 g = 1 / 9 := by
    rw [hg, PowerSeries.coeff_mk, h2]; norm_num
  have a0 : PowerSeries.coeff 0 (g ^ 3) = 8 / 27 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      g0]; norm_num
  have a1 : PowerSeries.coeff 1 (g ^ 3) = 4 / 27 := by
    have hm : ∀ a b : PowerSeries ℚ, PowerSeries.coeff 1 (a * b) =
        PowerSeries.coeff 0 a * PowerSeries.coeff 1 b +
          PowerSeries.coeff 1 a * PowerSeries.coeff 0 b := fun a b => by
      have h : Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := rfl
      rw [PowerSeries.coeff_mul, h, Finset.sum_pair (by decide)]
    have h0 : PowerSeries.coeff 0 (g * g) = 2 / 3 * (2 / 3) := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, g0]
    rw [pow_three, hm, hm, h0, g0, g1]; norm_num
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_X_pow_mul']; rfl
  · rw [PowerSeries.coeff_X_pow_mul']; rfl
  · rw [PowerSeries.coeff_X_pow_mul']; rfl
  · rw [PowerSeries.coeff_X_pow_mul']; simpa using a0
  · rw [PowerSeries.coeff_X_pow_mul']; simpa using a1

/-- **Proposition 8.1**: for algebraic `t` no coefficient of the cusp expansion of the astroid is
equal to a coefficient of `J₊(b, t)` of order at least 2. -/
theorem separation {t : ℝ} (ht : 0 < t) (halg : IsAlgebraic ℚ t) (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    ((PowerSeries.coeff m cuspSeries : ℚ) : ℝ) ≠ chamberCoeff t n := by
  intro h
  refine chamberCoeff_transcendental ht halg hn ?_
  rw [← h]
  exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) _

end AstroidTower
