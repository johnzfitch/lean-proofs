/-
"Two Apparatuses", Theorem 3.2, the computations in the proof of (iii) and (v): the Hermite
functions, the operators `dω(H₀)`, `dω(E)`, `dω(F)` of the oscillator representation and their
bracket relations, the eigenvalues `-i(n+1/2)` of `dω(J) = dω(E) - dω(F)`, the parity, the
orthonormality, and the integrals of Hermite functions against Gaussians that the global theorem
needs.

The representation depends on `h > 0` through the number `a = 2πh`. The Hermite functions are taken
in the variable `√a t`, as in the paper.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Topology.Algebra.Polynomial

namespace TwoApparatuses

open Complex MeasureTheory Polynomial Filter Topology
open scoped Real

/-! ### Hermite polynomials -/

/-- The Hermite polynomial `He_n` (leading coefficient `1`) with real coefficients. -/
noncomputable def He (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

lemma He_zero : He 0 = 1 := by simp [He]

lemma He_succ (n : ℕ) : He (n + 1) = X * He n - derivative (He n) := by
  simp [He, hermite_succ, derivative_map]

lemma derivative_He (n : ℕ) : derivative (He (n + 1)) = ((n + 1 : ℕ) : ℝ[X]) * He n := by
  induction n with
  | zero => simp [He_succ, He_zero]
  | succ n ih =>
    rw [He_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih, derivative_mul,
      derivative_natCast, He_succ n]
    push_cast
    ring

/-- Hermite's differential equation `He_n'' = x He_n' - n He_n`. -/
lemma He_ode (n : ℕ) :
    derivative (derivative (He n)) = X * derivative (He n) - (n : ℝ[X]) * He n := by
  have h := derivative_He n
  rw [He_succ, derivative_sub, derivative_mul, derivative_X] at h
  push_cast at h
  linear_combination -h

lemma He_neg (n : ℕ) (x : ℝ) : (He n).eval (-x) = (-1) ^ n * (He n).eval x := by
  induction n generalizing x with
  | zero => simp [He_zero]
  | succ n ih =>
    have h1 : (derivative (He n)).eval (-x) = -((-1) ^ n * (derivative (He n)).eval x) := by
      have h2 : HasDerivAt (fun x => (He n).eval (-x)) ((derivative (He n)).eval (-x) * -1) x :=
        ((He n).hasDerivAt (-x)).comp x (hasDerivAt_neg x)
      have h3 : HasDerivAt (fun x => (He n).eval (-x))
          ((-1) ^ n * (derivative (He n)).eval x) x := by
        rw [funext ih]; exact ((He n).hasDerivAt x).const_mul _
      linarith [h2.unique h3]
    rw [He_succ, eval_sub, eval_mul, eval_X, eval_sub, eval_mul, eval_X, ih, h1]
    ring

lemma iterate_derivative_He (n : ℕ) : derivative^[n] (He n) = (n.factorial : ℝ[X]) := by
  induction n with
  | zero => simp [He_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply, derivative_He, ← nsmul_eq_mul, iterate_derivative_smul, ih,
      nsmul_eq_mul, Nat.factorial_succ]
    push_cast; ring

/-! ### Gaussian integrals of polynomials -/

/-- The weight `e^{-x²/2 + λx}`. -/
noncomputable def gw (l : ℂ) (x : ℝ) : ℂ := exp (-(x : ℂ) ^ 2 / 2 + l * x)

lemma continuous_gw (l : ℂ) : Continuous (gw l) := by unfold gw; fun_prop

lemma integrable_poly_gw (p : ℝ[X]) (l : ℂ) :
    Integrable fun x : ℝ => ((p.eval x : ℝ) : ℂ) * gw l x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, eval_add]
    push_cast; ring
  | monomial n r =>
    set m : ℝ := |l.re| + 1 with hm
    have hi : ∀ c : ℝ, Integrable fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2 + c * x) := fun c => by
      have h := (integrable_cexp_quadratic (b := (1 / 2 : ℂ)) (by norm_num) c 0).norm
      refine h.congr (.of_forall fun x => ?_)
      simp only
      rw [norm_exp]
      congr 1
      have : (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + (c : ℂ) * x + 0) =
          ((-(1 / 2) * x ^ 2 + c * x : ℝ) : ℂ) := by push_cast; ring
      rw [this, ofReal_re]
    refine (((hi m).add (hi (-m))).const_mul (|r| * n.factorial)).mono'
      ((continuous_ofReal.comp (Polynomial.continuous _)).mul
        (continuous_gw l)).aestronglyMeasurable (.of_forall fun x => ?_)
    have h1 : |x| ^ n ≤ n.factorial * Real.exp |x| := by
      have := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) n
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    have h2 : ‖gw l x‖ = Real.exp (-(1 / 2) * x ^ 2 + l.re * x) := by
      rw [gw, norm_exp]
      congr 1
      have : (-(x : ℂ) ^ 2 / 2 + l * x) = ((-(1 / 2) * x ^ 2 : ℝ) : ℂ) + (x : ℝ) * l := by
        push_cast; ring
      rw [this, add_re, ofReal_re, re_ofReal_mul]; ring
    have h3 : Real.exp |x| * Real.exp (-(1 / 2) * x ^ 2 + l.re * x) ≤
        Real.exp (-(1 / 2) * x ^ 2 + m * x) + Real.exp (-(1 / 2) * x ^ 2 + -m * x) := by
      rw [← Real.exp_add]
      have h4 : l.re * x ≤ |l.re| * |x| := by rw [← abs_mul]; exact le_abs_self _
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx] at h4 ⊢
        have : Real.exp (x + (-(1 / 2) * x ^ 2 + l.re * x)) ≤ Real.exp (-(1 / 2) * x ^ 2 + m * x) :=
          Real.exp_le_exp.2 (by rw [hm]; linarith)
        linarith [Real.exp_pos (-(1 / 2) * x ^ 2 + -m * x)]
      · rw [abs_of_nonpos hx] at h4 ⊢
        have : Real.exp (-x + (-(1 / 2) * x ^ 2 + l.re * x)) ≤
            Real.exp (-(1 / 2) * x ^ 2 + -m * x) :=
          Real.exp_le_exp.2 (by rw [hm]; linarith)
        linarith [Real.exp_pos (-(1 / 2) * x ^ 2 + m * x)]
    rw [norm_mul, norm_real, Real.norm_eq_abs, eval_monomial, abs_mul, abs_pow, h2]
    calc |r| * |x| ^ n * Real.exp (-(1 / 2) * x ^ 2 + l.re * x) ≤
          |r| * (n.factorial * Real.exp |x|) * Real.exp (-(1 / 2) * x ^ 2 + l.re * x) := by gcongr
      _ = |r| * n.factorial * (Real.exp |x| * Real.exp (-(1 / 2) * x ^ 2 + l.re * x)) := by ring
      _ ≤ _ := by
          simp only [Pi.add_apply]
          gcongr

lemma hasDerivAt_gw (l : ℂ) (x : ℝ) : HasDerivAt (gw l) ((l - x) * gw l x) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => -(x : ℂ) ^ 2 / 2 + l * x) (l - x) x := by
    refine ((((h1.fun_pow 2).fun_neg).div_const 2).fun_add (h1.const_mul l)).congr_deriv ?_
    push_cast; ring
  exact h2.cexp.congr_deriv (by rw [gw]; ring)

/-- Integration by parts: `∫ He_{n+1} p e^{-x²/2+λx} = ∫ He_n (p' + λp) e^{-x²/2+λx}`. -/
lemma integral_He_succ (n : ℕ) (p : ℝ[X]) (l : ℂ) :
    ∫ x : ℝ, (((He (n + 1) * p).eval x : ℝ) : ℂ) * gw l x =
      (∫ x : ℝ, (((He n * derivative p).eval x : ℝ) : ℂ) * gw l x) +
        l * ∫ x : ℝ, (((He n * p).eval x : ℝ) : ℂ) * gw l x := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (((He n * p).eval x : ℝ) : ℂ) * gw l x)
      ((((He n * derivative p).eval x : ℝ) : ℂ) * gw l x +
        l * ((((He n * p).eval x : ℝ) : ℂ) * gw l x) -
          (((He (n + 1) * p).eval x : ℝ) : ℂ) * gw l x) x := fun x => by
    refine (((He n * p).hasDerivAt x).ofReal_comp.mul (hasDerivAt_gw l x)).congr_deriv ?_
    rw [derivative_mul, He_succ]
    simp only [eval_mul, eval_add, eval_sub, eval_X]
    push_cast; ring
  have i1 := integrable_poly_gw (He n * derivative p) l
  have i2 := integrable_poly_gw (He n * p) l
  have i3 := integrable_poly_gw (He (n + 1) * p) l
  have h2 := integral_eq_zero_of_hasDerivAt_of_integrable h1
    ((i1.add (i2.const_mul l)).sub i3) i2
  have h3 : ∫ x : ℝ, ((((He n * derivative p).eval x : ℝ) : ℂ) * gw l x +
        l * ((((He n * p).eval x : ℝ) : ℂ) * gw l x) -
          (((He (n + 1) * p).eval x : ℝ) : ℂ) * gw l x) =
      (∫ x : ℝ, (((He n * derivative p).eval x : ℝ) : ℂ) * gw l x) +
        l * (∫ x : ℝ, (((He n * p).eval x : ℝ) : ℂ) * gw l x) -
          ∫ x : ℝ, (((He (n + 1) * p).eval x : ℝ) : ℂ) * gw l x := by
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul l), ← integral_sub]
    · exact i1.add (i2.const_mul l)
    · exact i3
  rw [h3] at h2
  linear_combination -h2

/-- `∫ e^{-x²/2+λx} dx = √(2π) e^{λ²/2}`. -/
lemma integral_gw (l : ℂ) : ∫ x : ℝ, gw l x = (√(2 * π) : ℝ) * exp (l ^ 2 / 2) := by
  have h1 : ∀ x : ℝ, gw l x = exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + l * x + 0) := fun x => by
    rw [gw]; congr 1; ring
  simp only [h1]
  rw [integral_cexp_quadratic (by norm_num)]
  have h2 : (π : ℂ) / -(-(1 / 2)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  rw [h2, Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
  congr 1
  · norm_num
  · congr 1; ring

/-- `∫ He_n(x) e^{-x²/2+λx} dx = √(2π) λ^n e^{λ²/2}`. -/
lemma integral_He_gw (n : ℕ) (l : ℂ) : ∫ x : ℝ, (((He n).eval x : ℝ) : ℂ) * gw l x =
    (√(2 * π) : ℝ) * l ^ n * exp (l ^ 2 / 2) := by
  induction n with
  | zero => simp [He_zero, integral_gw]
  | succ n ih =>
    have h := integral_He_succ n 1 l
    simp only [mul_one, derivative_one, mul_zero, eval_zero, ofReal_zero, zero_mul,
      integral_zero, zero_add] at h
    rw [h, ih]; ring

lemma integral_He_mul (n : ℕ) (p : ℝ[X]) : ∫ x : ℝ, (((He n * p).eval x : ℝ) : ℂ) * gw 0 x =
    ∫ x : ℝ, (((derivative^[n] p).eval x : ℝ) : ℂ) * gw 0 x := by
  induction n generalizing p with
  | zero => simp [He_zero]
  | succ n ih =>
    rw [integral_He_succ, zero_mul, add_zero, ih, Function.iterate_succ_apply]

/-- **Orthogonality**: `∫ He_m He_n e^{-x²/2} dx = √(2π) n! δ_{mn}`. -/
lemma integral_He_He (m n : ℕ) : ∫ x : ℝ, (((He m * He n).eval x : ℝ) : ℂ) * gw 0 x =
    if m = n then ((√(2 * π) * n.factorial : ℝ) : ℂ) else 0 := by
  have h0 : ∀ m n : ℕ, m < n → ∫ x : ℝ, (((He m * He n).eval x : ℝ) : ℂ) * gw 0 x = 0 := by
    intro m n h
    rw [mul_comm, integral_He_mul, iterate_derivative_eq_zero]
    · simp
    · rw [He]
      exact (natDegree_map_le).trans_lt (by rwa [natDegree_hermite])
  rcases lt_trichotomy m n with h | h | h
  · rw [h0 m n h, ite_eq_right h.ne]
  · subst h
    rw [integral_He_mul, iterate_derivative_He, ite_eq_left rfl]
    simp only [eval_natCast]
    rw [integral_const_mul, integral_gw]
    push_cast
    simp [mul_comm]
  · rw [mul_comm, h0 n m h, ite_eq_right h.ne']

/-! ### Hermite functions -/

/-- The physicists' Hermite polynomial `H_n(s) = 2^{n/2} He_n(√2 s)`. -/
noncomputable def physHermite (n : ℕ) (s : ℝ) : ℝ := √2 ^ n * (He n).eval (√2 * s)

/-- `H_0 = 1` and `H_{n+1} = 2s H_n - H_n'`, the recursion of the physicists' polynomials. -/
theorem physHermite_succ (n : ℕ) (s : ℝ) : physHermite 0 s = 1 ∧
    ∃ d, HasDerivAt (physHermite n) d s ∧ physHermite (n + 1) s = 2 * s * physHermite n s - d := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hl : HasDerivAt (fun s : ℝ => √2 * s) √2 s := by
    simpa using (hasDerivAt_id s).const_mul √2
  refine ⟨by simp [physHermite, He_zero], _, (((He n).hasDerivAt (√2 * s)).comp s hl).const_mul _,
    ?_⟩
  simp only [physHermite, He_succ, eval_sub, eval_mul, eval_X]
  rw [pow_succ]
  linear_combination (√2 ^ n * (s * (He n).eval (√2 * s))) * h2

/-- The normalized Hermite function `h_n(s) = (2^n n! √π)^{-1/2} H_n(s) e^{-s²/2}`. -/
noncomputable def hermiteFn (n : ℕ) (s : ℝ) : ℝ :=
  (√(2 ^ n * n.factorial * √π))⁻¹ * physHermite n s * Real.exp (-s ^ 2 / 2)

/-- The Hermite function in the variable `√a t`, normalized in `L²(dt)`: `a^{1/4} h_n(√a t)`. -/
noncomputable def herm (a : ℝ) (n : ℕ) (t : ℝ) : ℝ := a ^ (1 / 4 : ℝ) * hermiteFn n (√a * t)

/-- The constant in `herm a n t = N He_n(√(2a) t) e^{-at²/2}`. -/
noncomputable def hermConst (a : ℝ) (n : ℕ) : ℝ := a ^ (1 / 4 : ℝ) * (√(n.factorial * √π))⁻¹

variable {a : ℝ}

lemma hermConst_pos (ha : 0 < a) (n : ℕ) : 0 < hermConst a n := by
  have := Real.pi_pos
  unfold hermConst; positivity

lemma hermConst_sq (ha : 0 < a) (n : ℕ) : hermConst a n ^ 2 = √a / (n.factorial * √π) := by
  have := Real.pi_pos
  rw [hermConst, mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul ha.le, Real.sqrt_eq_rpow a, div_eq_mul_inv]
  congr 2
  norm_num

lemma herm_eq (ha : 0 < a) (n : ℕ) (t : ℝ) : herm a n t =
    hermConst a n * (He n).eval (√(2 * a) * t) * Real.exp (-(a / 2) * t ^ 2) := by
  have h1 : √2 * (√a * t) = √(2 * a) * t := by rw [Real.sqrt_mul zero_le_two]; ring
  have h2 : -(√a * t) ^ 2 / 2 = -(a / 2) * t ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]; ring
  have h3 : √(2 ^ n * n.factorial * √π) = √2 ^ n * √(n.factorial * √π) := by
    rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (2 ^ n), Real.sqrt_eq_rpow 2,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ)]
  have h4 : √2 ^ n ≠ 0 := by positivity
  rw [herm, hermiteFn, physHermite, hermConst, h1, h2, h3, mul_inv]
  field_simp

lemma continuous_herm (ha : 0 < a) (n : ℕ) : Continuous (herm a n) := by
  rw [funext (herm_eq ha n)]
  fun_prop

/-- **Theorem 3.2(v), the parity**: `h_n(-t) = (-1)^n h_n(t)`. -/
theorem herm_neg (ha : 0 < a) (n : ℕ) (t : ℝ) : herm a n (-t) = (-1) ^ n * herm a n t := by
  rw [herm_eq ha, herm_eq ha, mul_neg, He_neg, neg_sq]
  ring

/-- `∫ h_n(t) e^{-at²/2+wt} dt`. -/
lemma integral_herm_exp (ha : 0 < a) (n : ℕ) (w : ℂ) :
    Integrable (fun t : ℝ => (herm a n t : ℂ) * exp (-(a / 2) * t ^ 2 + w * t)) ∧
    ∫ t : ℝ, (herm a n t : ℂ) * exp (-(a / 2) * t ^ 2 + w * t) =
      hermConst a n * (√(π / a) : ℝ) * (w / (√(2 * a) : ℝ)) ^ n * exp (w ^ 2 / (4 * a)) := by
  set b := √(2 * a) with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hb2' : (b : ℂ) ^ 2 = 2 * a := by exact_mod_cast hb2
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 : ∀ t : ℝ, (herm a n t : ℂ) * exp (-(a / 2) * t ^ 2 + w * t) =
      hermConst a n * ((((He n).eval (b * t) : ℝ) : ℂ) * gw (w / b) (b * t : ℝ)) := by
    intro t
    have e : -(((b * t : ℝ) : ℂ)) ^ 2 / 2 + w / b * ((b * t : ℝ) : ℂ) =
        ((-(a / 2) * t ^ 2 : ℝ) : ℂ) + (-(a / 2) * t ^ 2 + w * t) := by
      push_cast
      field_simp
      linear_combination (-(t : ℂ) ^ 2 : ℂ) * hb2'
    rw [herm_eq ha, gw, e, exp_add (((-(a / 2) * t ^ 2 : ℝ) : ℂ))]
    push_cast; ring
  have i1 := integrable_poly_gw (He n) (w / b)
  refine ⟨?_, ?_⟩
  · simp only [h1]
    exact (i1.comp_mul_left' hb0.ne').const_mul _
  · simp only [h1]
    rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun x : ℝ => (((He n).eval x : ℝ) : ℂ) * gw (w / b) x) b, integral_He_gw, real_smul,
      abs_of_pos (inv_pos.2 hb0)]
    have h2 : √(2 * π) = b * √(π / a) := by
      rw [hb, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    have h3 : (w / b) ^ 2 / 2 = w ^ 2 / (4 * a) := by
      rw [div_pow, hb2']; field_simp; ring
    rw [h2, h3]
    push_cast
    field_simp

/-- **Theorem 3.2(iii), the orthonormality** `∫ h_m h_n dt = δ_{mn}`. -/
theorem integral_herm_herm (ha : 0 < a) (m n : ℕ) :
    Integrable (fun t : ℝ => (herm a m t : ℂ) * herm a n t) ∧
    ∫ t : ℝ, (herm a m t : ℂ) * herm a n t = if m = n then 1 else 0 := by
  have hπ := Real.pi_pos
  set b := √(2 * a) with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hb2' : (b : ℂ) ^ 2 = 2 * a := by exact_mod_cast hb2
  have h1 : ∀ t : ℝ, (herm a m t : ℂ) * herm a n t = hermConst a m * hermConst a n *
      ((((He m * He n).eval (b * t) : ℝ) : ℂ) * gw 0 (b * t : ℝ)) := by
    intro t
    have e : -(((b * t : ℝ) : ℂ)) ^ 2 / 2 + 0 * ((b * t : ℝ) : ℂ) =
        ((-(a / 2) * t ^ 2 : ℝ) : ℂ) + ((-(a / 2) * t ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(t : ℂ) ^ 2 / 2 : ℂ) * hb2'
    rw [herm_eq ha, herm_eq ha, gw, e, exp_add, eval_mul]
    push_cast; ring
  have i1 := integrable_poly_gw (He m * He n) 0
  refine ⟨?_, ?_⟩
  · simp only [h1]
    exact (i1.comp_mul_left' hb0.ne').const_mul _
  · simp only [h1]
    rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun x : ℝ => (((He m * He n).eval x : ℝ) : ℂ) * gw 0 x) b, integral_He_He, real_smul,
      abs_of_pos (inv_pos.2 hb0)]
    split_ifs with h
    · subst h
      have h2 : hermConst a m * hermConst a m * (b⁻¹ * (√(2 * π) * m.factorial)) = 1 := by
        have h3 : √(2 * π) = √2 * √π := Real.sqrt_mul zero_le_two _
        have h4 : b = √2 * √a := Real.sqrt_mul zero_le_two _
        have h5 : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
        have h6 : √π ≠ 0 := (Real.sqrt_pos.2 hπ).ne'
        rw [← pow_two, hermConst_sq ha, h3, h4]
        field_simp
      exact_mod_cast h2
    · simp

/-! ### The operators of the oscillator representation -/

/-- `dω(H₀) = t ∂_t + 1/2`. -/
noncomputable def dH (f : ℝ → ℂ) (t : ℝ) : ℂ := t * deriv f t + f t / 2

/-- `dω(E) = -(i/2) a t²`, `a = 2πh`. -/
noncomputable def dE (a : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ := -(I / 2) * a * t ^ 2 * f t

/-- `dω(F) = -(i/2) (1/a) ∂_t²`, `a = 2πh`. -/
noncomputable def dF (a : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ := -(I / 2) * (1 / a) * deriv (deriv f) t

/-- `dω(J) = dω(E) - dω(F)`, where `J = E - F` generates `SO(2)`. -/
noncomputable def dJ (a : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ := dE a f t - dF a f t

/-- **Theorem 3.2, the bracket relations** `[H₀,E] = 2E`, `[H₀,F] = -2F`, `[E,F] = H₀` for the
operators `dω(H₀)`, `dω(E)`, `dω(F)`, on smooth functions. -/
theorem oscillator_brackets (ha : a ≠ 0) {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) (t : ℝ) :
    dH (dE a f) t - dE a (dH f) t = 2 * dE a f t ∧
    dH (dF a f) t - dF a (dH f) t = -2 * dF a f t ∧
    dE a (dF a f) t - dF a (dE a f) t = dH f t := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have o : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t => (hasDerivAt_id t).ofReal_comp
  have hf2 : ContDiff ℝ 2 (deriv f) := by
    have : ContDiff ℝ (2 + 1) f := by simpa [two_add_one_eq_three] using hf
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have hf1 : ContDiff ℝ 1 (deriv (deriv f)) := by
    have : ContDiff ℝ (1 + 1) (deriv f) := by simpa [one_add_one_eq_two] using hf2
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have d0 : ∀ t, HasDerivAt f (deriv f t) t := fun t =>
    (hf.differentiable (by norm_num) t).hasDerivAt
  have d1 : ∀ t, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t =>
    (hf2.differentiable (by norm_num) t).hasDerivAt
  have d2 : ∀ t, HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) t) t := fun t =>
    (hf1.differentiable (by norm_num) t).hasDerivAt
  -- derivatives of the images
  have e1 : ∀ t, HasDerivAt (dE a f)
      (-(I / 2) * a * (2 * t) * f t + -(I / 2) * a * t ^ 2 * deriv f t) t := fun t => by
    refine ((((o t).fun_pow 2).const_mul (-(I / 2) * a)).mul (d0 t)).congr_deriv ?_
    push_cast; ring
  have e2 : ∀ t, HasDerivAt
      (fun t => -(I / 2) * a * (2 * t) * f t + -(I / 2) * a * t ^ 2 * deriv f t)
      (-(I / 2) * a * (2 * f t + 4 * t * deriv f t + t ^ 2 * deriv (deriv f) t)) t := fun t => by
    refine ((((o t).const_mul 2).const_mul (-(I / 2) * a)).mul (d0 t)).add
      ((((o t).fun_pow 2).const_mul (-(I / 2) * a)).mul (d1 t)) |>.congr_deriv ?_
    push_cast; ring
  have h1 : ∀ t, HasDerivAt (dH f) (3 / 2 * deriv f t + t * deriv (deriv f) t) t := fun t => by
    refine (((o t).mul (d1 t)).add ((d0 t).div_const 2)).congr_deriv ?_
    ring
  have h2 : ∀ t, HasDerivAt (fun t => 3 / 2 * deriv f t + t * deriv (deriv f) t)
      (5 / 2 * deriv (deriv f) t + t * deriv (deriv (deriv f)) t) t := fun t => by
    refine (((d1 t).const_mul (3 / 2)).add ((o t).mul (d2 t))).congr_deriv ?_
    ring
  have g1 : deriv (dE a f) = fun t : ℝ =>
      -(I / 2) * a * (2 * t) * f t + -(I / 2) * a * t ^ 2 * deriv f t :=
    funext fun t => (e1 t).deriv
  have g2 : deriv (dH f) = fun t : ℝ => 3 / 2 * deriv f t + t * deriv (deriv f) t :=
    funext fun t => (h1 t).deriv
  have g3 : deriv (dF a f) t = -(I / 2) * (1 / a) * deriv (deriv (deriv f)) t :=
    ((d2 t).const_mul _).deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [dH, g1, dE, dE, dH]; ring
  · rw [dH, g3, dF, dF, g2, (h2 t).deriv]; ring
  · rw [dE, dF, dF, g1, (e2 t).deriv, dH]
    field_simp
    linear_combination (-(4 * t * deriv f t + 2 * f t) : ℂ) * I_sq

/-- The second derivative of a Hermite function: `h_n'' = (a²t² - a(2n+1)) h_n`. -/
lemma herm_deriv2 (ha : 0 < a) (n : ℕ) : ∃ d : ℝ → ℝ, (∀ t, HasDerivAt (herm a n) (d t) t) ∧
    ∀ t, HasDerivAt d ((a ^ 2 * t ^ 2 - a * (2 * n + 1)) * herm a n t) t := by
  set b := √(2 * a) with hb
  have hb2 : b ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  set N := hermConst a n
  set p := He n with hp
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => b * t) b t := fun t => by
    simpa using (hasDerivAt_id t).const_mul b
  have hP : ∀ (q : ℝ[X]) (t : ℝ), HasDerivAt (fun t : ℝ => q.eval (b * t))
      ((derivative q).eval (b * t) * b) t := fun q t => (q.hasDerivAt (b * t)).comp t (hl t)
  have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2))
      (-(a * t) * Real.exp (-(a / 2) * t ^ 2)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -(a / 2) * t ^ 2) (-(a * t)) t := by
      refine (((hasDerivAt_id t).fun_pow 2).const_mul (-(a / 2))).congr_deriv ?_
      simp only [id]; push_cast; ring
    exact h1.exp.congr_deriv (by ring)
  refine ⟨fun t => N * ((derivative p).eval (b * t) * b - a * t * p.eval (b * t)) *
    Real.exp (-(a / 2) * t ^ 2), fun t => ?_, fun t => ?_⟩
  · rw [funext (herm_eq ha n)]
    refine (((hP p t).const_mul N).mul (hE t)).congr_deriv ?_
    ring
  · have h1 := (hP (derivative p) t).mul_const b
    have h2 : HasDerivAt (fun t : ℝ => a * t * p.eval (b * t))
        (a * p.eval (b * t) + a * t * ((derivative p).eval (b * t) * b)) t := by
      refine (((hasDerivAt_id t).const_mul a).mul (hP p t)).congr_deriv ?_
      simp only [id]; ring
    refine (((h1.fun_sub h2).const_mul N).mul (hE t)).congr_deriv ?_
    have h3 := congrArg (eval (b * t)) (He_ode n)
    rw [← hp] at h3
    simp only [eval_sub, eval_mul, eval_X, eval_natCast] at h3
    rw [h3, herm_eq ha]
    linear_combination (N * Real.exp (-(a / 2) * t ^ 2) *
      ((derivative p).eval (b * t) * b * t - n * p.eval (b * t))) * hb2

/-- **Theorem 3.2(iii), infinitesimal form.** The harmonic oscillator `-(1/a)∂_t² + a t²` has the
eigenfunction `h_n` with the eigenvalue `2n+1`, and `dω(J) h_n = -i(n + 1/2) h_n`. -/
theorem dJ_herm (ha : 0 < a) (n : ℕ) (t : ℝ) :
    -(1 / a) * deriv (deriv (herm a n)) t + a * t ^ 2 * herm a n t = (2 * n + 1) * herm a n t ∧
      dJ a (fun t => (herm a n t : ℂ)) t = -I * (n + 1 / 2) * herm a n t := by
  obtain ⟨d, h1, h2⟩ := herm_deriv2 ha n
  have e1 : deriv (herm a n) = d := funext fun t => (h1 t).deriv
  have e2 : deriv (fun t => (herm a n t : ℂ)) = fun t => (d t : ℂ) :=
    funext fun t => (h1 t).ofReal_comp.deriv
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨?_, ?_⟩
  · rw [e1, (h2 t).deriv]
    field_simp
    ring
  · rw [dJ, dE, dF, e2, ((h2 t).ofReal_comp).deriv]
    push_cast
    field_simp
    ring

/-- **Theorem 3.2(iii), the obstruction to `SO(2)`**: `e^{-iθ(n+1/2)} = -1` at `θ = 2π`. -/
theorem exp_two_pi_half (n : ℕ) : exp (-I * (2 * π) * (n + 1 / 2)) = -1 := by
  have h : -I * (2 * π) * (n + 1 / 2) = ((-n : ℤ) : ℂ) * (2 * π * I) + -(π * I) := by
    push_cast; ring
  rw [h, exp_add, exp_int_mul_two_pi_mul_I, one_mul, exp_neg, exp_pi_mul_I]
  norm_num

end TwoApparatuses
