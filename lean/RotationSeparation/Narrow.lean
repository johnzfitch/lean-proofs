/-
"How many points can a rotation separate?", Lemma 6.3 (Narrow measures): the least eigenvalue of
the Toeplitz matrix of a symmetric measure of width `s` is `s^{2m} κ_m(μ) / C(2m, m)` up to a
relative error `O(s²)`, uniformly in the measure.

The proof is not the paper's. It does not use orthogonal polynomials, Hankel determinants or
Heine's formula. A coefficient vector `c` is a polynomial `P` of degree at most `m`, and
`F(P) = ∫ |P(e^{isx})|² dμ`.
* Moving the root `ζ` of a linear factor to the point `e^{isy}`, where `y` is the point of
  `[-1, 1]` nearest to `arg ζ / s`, makes `|e^{isx} - ζ|` smaller, up to `O(s²)`. So `F(P)` is at
  least `(1 - O(s²)) s^{2m} κ_m(μ)` times the square of the leading coefficient, and, by reversal,
  of the constant coefficient.
* Written in powers of `X - 1`, the coefficients `b_j` of `P` satisfy
  `|b_j|² s^{2j} κ_m(μ) ≤ 64^m F(P)`.
* The form `|c|² - C(2m, m) (|c_0|² + |c_m|²) / 2` has no term in `b_m²` and none in `b_m b_{m-1}`
  (Vandermonde), so it is `O(s²) F(P) / (s^{2m} κ_m(μ))`.
The first and third facts give the lower bound. The upper bound uses the polynomial with the roots
`e^{i s y_i}`, for the optimal `y_i` in `κ_m(μ)`, and the third fact again.
-/
import RotationSeparation.LamMin
import RotationSeparation.Extremal
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Central

namespace RotationSeparation

open MeasureTheory Polynomial Finset

/-! ### Distances on the circle -/

lemma normSq_circ_sub (a : ℝ) (ζ : ℂ) :
    ‖circ a - ζ‖ ^ 2 = 1 + ‖ζ‖ ^ 2 - 2 * ‖ζ‖ * Real.cos (ζ.arg - a) := by
  have h1 : ζ.re = ‖ζ‖ * Real.cos ζ.arg := (Complex.norm_mul_cos_arg ζ).symm
  have h2 : ζ.im = ‖ζ‖ * Real.sin ζ.arg := (Complex.norm_mul_sin_arg ζ).symm
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, circ_re,
    circ_im, h1, h2, Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq ζ.arg]

/-- Moving `ζ` to the nearest point of the arc `{e^{isy} : |y| ≤ 1}`. -/
lemma abs_sin_le_dist {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) (ζ : ℂ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.sin (s * (x - clamp (ζ.arg / s)))| ≤ ‖circ (s * x) - ζ‖ := by
  set f := ζ.arg - s * x with hf
  set f0 := s * (x - clamp (ζ.arg / s)) with hf0
  have h0 : |f0| ≤ |f| := by
    have h := abs_sub_clamp_le hx (ζ.arg / s)
    have : f = -(s * (x - ζ.arg / s)) := by rw [hf]; field_simp; ring
    rw [this, abs_neg, hf0, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg s)
  have hfb : |f| ≤ Real.pi + 1 / 2 := by
    have h1 := Complex.abs_arg_le_pi ζ
    have h2 : |s * x| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hs]
      have : |x| ≤ 1 := abs_le.2 hx
      nlinarith [abs_nonneg x]
    calc |f| ≤ |ζ.arg| + |s * x| := abs_sub _ _
      _ ≤ _ := by linarith
  have hpi := Real.pi_gt_three
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [normSq_circ_sub, ← hf]
  have hr := norm_nonneg ζ
  rcases le_or_gt (Real.cos f) 0 with hc | hc
  · nlinarith [Real.sin_sq_le_one f0, mul_nonneg hr (neg_nonneg.2 hc)]
  · have hfp : |f| ≤ Real.pi := by
      by_contra hcon
      push Not at hcon
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := |f|) (by linarith) (by linarith)
      rw [Real.cos_abs] at this; linarith
    have hcos : Real.cos f ≤ Real.cos f0 := by
      rw [← Real.cos_abs f, ← Real.cos_abs f0]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hfp h0
    nlinarith [Real.sin_sq_add_cos_sq f0, sq_nonneg (‖ζ‖ - Real.cos f)]

lemma abs_mul_le_abs_sin (v : ℝ) : |v| * (1 - v ^ 2 / 6) ≤ |Real.sin v| := by
  rcases lt_trichotomy v 0 with h | h | h
  · have h1 := Real.sin_gt_sub_cube (x := -v) (by linarith)
    rw [Real.sin_neg] at h1
    rw [abs_of_neg h]
    refine le_trans ?_ (neg_le_abs _)
    nlinarith
  · simp [h]
  · have h1 := Real.sin_gt_sub_cube h
    rw [abs_of_pos h]
    refine le_trans ?_ (le_abs_self _)
    nlinarith

lemma dist_lower {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) (ζ : ℂ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    s * (1 - s ^ 2) * |x - clamp (ζ.arg / s)| ≤ ‖circ (s * x) - ζ‖ := by
  refine le_trans ?_ (abs_sin_le_dist hs hs2 ζ hx)
  refine le_trans ?_ (abs_mul_le_abs_sin _)
  set y := clamp (ζ.arg / s)
  have hy : y ∈ Set.Icc (-1 : ℝ) 1 := clamp_mem _
  have h1 : (x - y) ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  rw [abs_mul, abs_of_pos hs, mul_pow]
  have h2 : 1 - s ^ 2 ≤ 1 - s ^ 2 * (x - y) ^ 2 / 6 := by nlinarith [sq_nonneg s]
  have h3 : 0 ≤ s * |x - y| := by positivity
  nlinarith

lemma dist_circ_le (a b : ℝ) : ‖circ a - circ b‖ ≤ |a - b| := by
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, circ_re,
    circ_re, circ_im, circ_im, sq_abs]
  have h := Real.one_sub_sq_div_two_le_cos (x := a - b)
  rw [Real.cos_sub] at h
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

/-! ### The mean square of `P` on the narrow measure -/

/-- `F(P) = ∫ |P(e^{isx})|² dμ`. -/
noncomputable def meanSq (μ : Measure ℝ) (s : ℝ) (P : ℂ[X]) : ℝ :=
  ∫ x, ‖P.eval (circ (s * x))‖ ^ 2 ∂μ

variable {μ : Measure ℝ} {m : ℕ} {s : ℝ}

lemma continuous_meanSq_integrand (s : ℝ) (P : ℂ[X]) :
    Continuous fun x : ℝ => ‖P.eval (circ (s * x))‖ ^ 2 :=
  (continuous_eval_circ P).comp (continuous_const.mul continuous_id)

lemma meanSq_nonneg (μ : Measure ℝ) (s : ℝ) (P : ℂ[X]) : 0 ≤ meanSq μ s P :=
  integral_nonneg fun _ => by positivity

lemma le_meanSq [IsFiniteMeasure μ] (h : OnUnit μ) {n : ℕ} (P : ℂ[X]) (a : ℝ) (ha : 0 ≤ a)
    (y : Fin n → ℝ) (hy : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      a * |∏ i, (x - y i)| ≤ ‖P.eval (circ (s * x))‖) :
    a ^ 2 * kappa n μ ≤ meanSq μ s P := by
  refine (mul_le_mul_of_nonneg_left (kappa_le_prod y) (sq_nonneg a)).trans ?_
  rw [← integral_const_mul]
  refine h.integral_mono (by fun_prop) (continuous_meanSq_integrand s P) fun x hx => ?_
  rw [← sq_abs (∏ i, (x - y i)), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hy x hx) 2

/-- The bound for the leading coefficient. -/
lemma top_coeff_bound [IsFiniteMeasure μ] (h : OnUnit μ) (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (P : ℂ[X]) (hP : P.natDegree ≤ m) :
    ‖P.coeff m‖ ^ 2 * (s * (1 - s ^ 2)) ^ (2 * m) * kappa m μ ≤ meanSq μ s P := by
  rcases eq_or_ne (P.coeff m) 0 with h0 | h0
  · rw [h0, norm_zero]; simpa using meanSq_nonneg μ s P
  have hdeg : P.natDegree = m := le_antisymm hP (le_natDegree_of_ne_zero h0)
  have hlead : P.leadingCoeff = P.coeff m := by rw [leadingCoeff, hdeg]
  obtain ⟨z, hz⟩ := exists_fin_prod P hdeg
  have hpos : 0 ≤ s * (1 - s ^ 2) := mul_nonneg hs.le (by nlinarith)
  have := le_meanSq (s := s) h P (‖P.coeff m‖ * (s * (1 - s ^ 2)) ^ m) (by positivity)
    (fun i => clamp ((z i).arg / s)) fun x hx => ?_
  · exact le_trans (le_of_eq (by ring)) this
  · conv_rhs => rw [hz]
    rw [eval_mul, eval_C, eval_prod, norm_mul, norm_prod, hlead, mul_assoc, abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have : (s * (1 - s ^ 2)) ^ m = ∏ _i : Fin m, (s * (1 - s ^ 2)) := by simp
    rw [this, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [eval_sub, eval_X, eval_C]
    exact dist_lower hs hs2 (z i) hx

/-- The polynomial with the reversed and conjugated coefficients. -/
noncomputable def conjRev (m : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ range (m + 1), C ((starRingEnd ℂ) (P.coeff (m - j))) * X ^ j

lemma conjRev_eval (P : ℂ[X]) (hP : P.natDegree ≤ m) (x : ℝ) :
    ‖(conjRev m P).eval (circ x)‖ = ‖P.eval (circ x)‖ := by
  have h : (conjRev m P).eval (circ x) = circ (m * x) * (starRingEnd ℂ) (P.eval (circ x)) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), conjRev, eval_finsetSum, map_sum, mul_sum,
      ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show m + 1 - 1 - j = m - j by omega, Nat.sub_sub_self hj', eval_mul, eval_C, eval_pow,
      eval_X, map_mul, map_pow, conj_circ, circ_pow, circ_pow]
    have : circ (((m - j : ℕ) : ℝ) * x) = circ (m * x) * circ (j * -x) := by
      rw [← circ_add, Nat.cast_sub hj']; ring_nf
    rw [this]; ring
  rw [h, norm_mul, norm_circ, one_mul, Complex.norm_conj]

/-- The bound for the constant coefficient. -/
lemma bot_coeff_bound [IsFiniteMeasure μ] (h : OnUnit μ) (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (P : ℂ[X]) (hP : P.natDegree ≤ m) :
    ‖P.coeff 0‖ ^ 2 * (s * (1 - s ^ 2)) ^ (2 * m) * kappa m μ ≤ meanSq μ s P := by
  have hd : (conjRev m P).natDegree ≤ m := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have hc : (conjRev m P).coeff m = (starRingEnd ℂ) (P.coeff 0) := by
    simp [conjRev, coeff_X_pow]
  have := top_coeff_bound h hs hs2 (conjRev m P) hd
  rw [hc, Complex.norm_conj] at this
  refine this.trans (le_of_eq ?_)
  simp only [meanSq, conjRev_eval P hP]

/-! ### The coefficients at the point `1` -/

lemma norm_coeff_prod_le {n : ℕ} (z : Fin n → ℂ) (j : ℕ) :
    ‖(∏ i, (X - C (z i)) : ℂ[X]).coeff j‖ ≤ ∏ i, (1 + ‖z i‖) := by
  induction n generalizing j with
  | zero => simp only [univ_eq_empty, prod_empty, coeff_one]; split_ifs <;> simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    set Q : ℂ[X] := ∏ i : Fin n, (X - C (z i.succ)) with hQ
    set B : ℝ := ∏ i : Fin n, (1 + ‖z i.succ‖) with hB
    have hB0 : 0 ≤ B := prod_nonneg fun i _ => by positivity
    have hQB : ∀ j, ‖Q.coeff j‖ ≤ B := fun j => ih (fun i => z i.succ) j
    have hz := norm_nonneg (z 0)
    cases j with
    | zero =>
      rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, norm_neg, norm_mul]
      nlinarith [hQB 0, norm_nonneg (Q.coeff 0)]
    | succ j =>
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [hQB j, hQB (j + 1), norm_nonneg (Q.coeff (j + 1))]

/-- In powers of `X - 1`, the `j`-th coefficient `b_j` of `P` satisfies
`|b_j|² s^{2j} κ_m(μ) ≤ 64^m F(P)`. -/
lemma taylor_coeff_bound [IsFiniteMeasure μ] (h : OnUnit μ) (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (P : ℂ[X]) (hP : P.natDegree ≤ m) (j : ℕ) :
    ‖(taylor 1 P).coeff j‖ ^ 2 * s ^ (2 * j) * kappa m μ ≤ 64 ^ m * meanSq μ s P := by
  set R : ℂ[X] := (taylor 1 P).comp (C (s : ℂ) * X) with hR
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hRc : R.coeff j = (taylor 1 P).coeff j * (s : ℂ) ^ j := by
    rw [hR, comp_C_mul_X_coeff]
  have hRe : ∀ w : ℂ, R.eval w = P.eval (1 + s * w) := by
    intro w
    rw [hR, eval_comp, taylor_eval, eval_mul, eval_C, eval_X, add_comm]
  have hRd : R.natDegree ≤ m := by
    refine natDegree_comp_le.trans ?_
    rw [natDegree_taylor]
    have := (natDegree_C_mul_le (s : ℂ) X).trans natDegree_X_le
    calc P.natDegree * (C (s : ℂ) * X).natDegree ≤ m * 1 := Nat.mul_le_mul hP this
      _ = m := mul_one m
  set n := R.natDegree with hn
  obtain ⟨z, hz⟩ := exists_fin_prod R (n := n) rfl
  set A : ℝ := ‖R.leadingCoeff‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  -- each linear factor
  have key : ∀ i, ∃ y : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (1 + ‖z i‖) / 8 * |x - y| ≤ ‖(circ (s * x) - 1) / s - z i‖ := by
    intro i
    have hzi := norm_nonneg (z i)
    rcases le_or_gt 2 ‖z i‖ with hbig | hsmall
    · refine ⟨0, fun x hx => ?_⟩
      have h1 : ‖(circ (s * x) - 1) / s‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_one hs]
        have := dist_circ_le (s * x) 0
        rw [circ_zero, sub_zero, abs_mul, abs_of_pos hs] at this
        have hx1 : |x| ≤ 1 := abs_le.2 hx
        nlinarith
      have h2 : ‖z i‖ - 1 ≤ ‖(circ (s * x) - 1) / s - z i‖ := by
        have := norm_sub_norm_le (z i) ((circ (s * x) - 1) / s)
        rw [norm_sub_rev] at this; linarith
      have hx1 : |x - 0| ≤ 1 := by rw [sub_zero]; exact abs_le.2 hx
      refine le_trans ?_ h2
      nlinarith [abs_nonneg (x - 0)]
    · refine ⟨clamp ((1 + s * z i).arg / s), fun x hx => ?_⟩
      have h1 := dist_lower hs hs2 (1 + s * z i) hx
      set y := clamp ((1 + s * z i).arg / s)
      have h2 : ‖circ (s * x) - (1 + s * z i)‖ = s * ‖(circ (s * x) - 1) / s - z i‖ := by
        rw [show circ (s * x) - (1 + s * z i) = s * ((circ (s * x) - 1) / s - z i) by
          field_simp; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      rw [h2, mul_assoc] at h1
      have h3 := le_of_mul_le_mul_left h1 hs
      refine le_trans ?_ h3
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      nlinarith
  choose y hy using key
  have h1 := le_meanSq (s := s) h P (A * ∏ i, ((1 + ‖z i‖) / 8))
    (mul_nonneg hA0 (prod_nonneg fun i _ => by positivity)) y fun x hx => ?_
  · have h2 : ‖R.coeff j‖ ≤ A * ∏ i, (1 + ‖z i‖) := by
      rw [hz, coeff_C_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_coeff_prod_le z j) hA0
    have h3 : ∏ i, ((1 + ‖z i‖) / 8) = (∏ i, (1 + ‖z i‖)) / 8 ^ n := by
      rw [prod_div_distrib]; simp
    have h4 : ‖R.coeff j‖ ^ 2 = ‖(taylor 1 P).coeff j‖ ^ 2 * s ^ (2 * j) := by
      rw [hRc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow,
        ← pow_mul, mul_comm j 2]
    have h5 : ‖R.coeff j‖ ^ 2 ≤ 64 ^ n * (A * ∏ i, ((1 + ‖z i‖) / 8)) ^ 2 := by
      rw [h3, show (64 : ℝ) = 8 ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul, ← mul_pow,
        show (8 : ℝ) ^ n * (A * ((∏ i, (1 + ‖z i‖)) / 8 ^ n)) = A * ∏ i, (1 + ‖z i‖) by
          field_simp]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h6 : (64 : ℝ) ^ n ≤ 64 ^ m := pow_le_pow_right₀ (by norm_num) hRd
    have hF := meanSq_nonneg μ s P
    have hk := kappa_nonneg n μ
    calc ‖(taylor 1 P).coeff j‖ ^ 2 * s ^ (2 * j) * kappa m μ
        ≤ ‖R.coeff j‖ ^ 2 * kappa n μ := by
          rw [h4]; exact mul_le_mul_of_nonneg_left (kappa_anti h hRd) (by positivity)
      _ ≤ 64 ^ n * (A * ∏ i, ((1 + ‖z i‖) / 8)) ^ 2 * kappa n μ :=
          mul_le_mul_of_nonneg_right h5 hk
      _ = 64 ^ n * ((A * ∏ i, ((1 + ‖z i‖) / 8)) ^ 2 * kappa n μ) := by ring
      _ ≤ 64 ^ n * meanSq μ s P := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 64 ^ m * meanSq μ s P := mul_le_mul_of_nonneg_right h6 hF
  · have h2 : P.eval (circ (s * x)) = R.eval ((circ (s * x) - 1) / s) := by
      rw [hRe]; congr 1; field_simp; ring
    rw [h2]
    conv_rhs => rw [hz]
    rw [eval_mul, eval_C, eval_prod, norm_mul, norm_prod, mul_assoc, abs_prod, ← prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left ?_ hA0
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [eval_sub, eval_X, eval_C]
    exact hy i x hx

/-! ### The norm in the basis of the powers of `X - 1` -/

/-- The coefficient of `X^l` in `(X - 1)^j`. -/
noncomputable def pc (j l : ℕ) : ℝ := (-1) ^ (j - l) * (j.choose l : ℝ)

lemma coeff_sub_one_pow (j l : ℕ) : ((X - 1 : ℂ[X]) ^ j).coeff l = (pc j l : ℂ) := by
  have := coeff_X_add_C_pow (-1 : ℂ) j l
  rw [C_neg, C_1, ← sub_eq_add_neg] at this
  rw [this, pc]; simp

/-- The Gram matrix of the powers of `X - 1` for the form
`|c|² - C(2m, m) (|c_0|² + |c_m|²) / 2`. -/
noncomputable def dform (m i j : ℕ) : ℝ :=
  ∑ l ∈ range (m + 1), pc i l * pc j l -
    (m.centralBinom : ℝ) / 2 * (pc i 0 * pc j 0 + pc i m * pc j m)

lemma sum_choose_sq (m : ℕ) :
    ∑ l ∈ range (m + 1), (m.choose l : ℝ) * m.choose l = m.centralBinom := by
  have := Nat.sum_range_choose_sq m
  rw [Nat.centralBinom, ← this]; push_cast
  exact sum_congr rfl fun l _ => by ring

lemma dform_top (m : ℕ) : dform m m m = 0 := by
  have h1 : ∀ l, pc m l * pc m l = (m.choose l : ℝ) * m.choose l := fun l => by
    rw [pc, mul_mul_mul_comm, ← mul_pow]; norm_num
  simp only [dform, h1, sum_choose_sq]; simp; ring

lemma dform_top_pred (m : ℕ) : dform (m + 1) (m + 1) m = 0 := by
  have h1 : ∀ l ∈ range (m + 1), pc (m + 1) l * pc m l =
      -(((m + 1).choose (m + 1 - l) : ℝ) * m.choose l) := fun l hl => by
    have hl' : l ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hl)
    have h0 : ((-1 : ℝ) ^ (m - l)) * (-1) ^ (m - l) = 1 := by rw [← mul_pow]; norm_num
    rw [Nat.choose_symm (by omega : l ≤ m + 1), pc, pc, Nat.sub_add_comm hl', pow_succ]
    linear_combination (-((m + 1).choose l : ℝ) * m.choose l) * h0
  have h2 : ∑ l ∈ range (m + 1), ((m + 1).choose (m + 1 - l) : ℝ) * m.choose l =
      ((2 * m + 1).choose (m + 1) : ℝ) := by
    have := Nat.add_choose_eq m (m + 1) (m + 1)
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * (m + 1).choose j),
      sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero,
      show m + (m + 1) = 2 * m + 1 by ring] at this
    rw [this]; push_cast
    exact sum_congr rfl fun l _ => by ring
  have h3 : ((m + 1).centralBinom : ℝ) = 2 * ((2 * m + 1).choose (m + 1) : ℝ) := by
    have h := Nat.choose_succ_succ (2 * m + 1) m
    have h' : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
      rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]; congr 1; omega
    rw [Nat.centralBinom, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, h, h']; push_cast; ring
  have h4 : pc m (m + 1) = 0 := by rw [pc, Nat.choose_succ_self]; simp
  have h5 : pc (m + 1) 0 * pc m 0 = -1 := by
    simp only [pc, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [pow_succ, mul_assoc, mul_comm (-1 : ℝ), ← mul_assoc, ← mul_pow]; norm_num
  rw [dform, sum_range_succ, h4, mul_zero, add_zero, sum_congr rfl h1, sum_neg_distrib, h2, h3, h5]
  ring

lemma dform_comm (m i j : ℕ) : dform m i j = dform m j i := by
  simp only [dform]
  congr 1
  · exact sum_congr rfl fun l _ => mul_comm _ _
  · ring

lemma dform_eq_zero {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (h : 2 * m < i + j + 2) :
    dform m i j = 0 := by
  rcases (by omega : (i = m ∧ j = m) ∨ (i = m ∧ m = j + 1) ∨ (j = m ∧ m = i + 1)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact dform_top _
  · exact dform_top_pred _
  · rw [dform_comm]; exact dform_top_pred _

/-- `|c|² - C(2m, m) (|c_0|² + |c_m|²) / 2` for the coefficients `c` of `P`. -/
noncomputable def defectNorm (m : ℕ) (P : ℂ[X]) : ℝ :=
  ∑ l ∈ range (m + 1), ‖P.coeff l‖ ^ 2 -
    (m.centralBinom : ℝ) / 2 * (‖P.coeff 0‖ ^ 2 + ‖P.coeff m‖ ^ 2)

lemma coeff_eq_taylor (P : ℂ[X]) (hP : P.natDegree ≤ m) (l : ℕ) :
    P.coeff l = ∑ j ∈ range (m + 1), (taylor 1 P).coeff j * (pc j l : ℂ) := by
  have h := sum_taylor_eq P (1 : ℂ)
  rw [sum_over_range' _ (by simp) (m + 1) (by rw [natDegree_taylor]; omega)] at h
  conv_lhs => rw [← h]
  rw [finsetSum_coeff]
  exact sum_congr rfl fun j _ => by rw [coeff_C_mul, C_1, coeff_sub_one_pow]

lemma normSq_sum_mul (b : ℕ → ℂ) (e : ℕ → ℝ) (n : ℕ) :
    ‖∑ j ∈ range n, b j * (e j : ℂ)‖ ^ 2 =
      ∑ i ∈ range n, ∑ j ∈ range n, (b i * (starRingEnd ℂ) (b j)).re * (e i * e j) := by
  have h : ((‖∑ j ∈ range n, b j * (e j : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (∑ j ∈ range n, b j * (e j : ℂ)) * (starRingEnd ℂ) (∑ j ∈ range n, b j * (e j : ℂ)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_re (‖_‖ ^ 2), h, map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal, show b i * (e i : ℂ) * ((starRingEnd ℂ) (b j) * (e j : ℂ)) =
    b i * (starRingEnd ℂ) (b j) * ((e i * e j : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal]

lemma defectNorm_eq (P : ℂ[X]) (hP : P.natDegree ≤ m) :
    defectNorm m P = ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
      ((taylor 1 P).coeff i * (starRingEnd ℂ) ((taylor 1 P).coeff j)).re * dform m i j := by
  set b := (taylor 1 P).coeff
  have h : ∀ l, ‖P.coeff l‖ ^ 2 = ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
      (b i * (starRingEnd ℂ) (b j)).re * (pc i l * pc j l) := fun l => by
    rw [coeff_eq_taylor P hP l, normSq_sum_mul b (fun j => pc j l)]
  rw [defectNorm, h 0, h m, sum_congr rfl fun l _ => h l, sum_comm, ← sum_add_distrib, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [dform, ← mul_sum]; ring

/-- The constant of the third step. -/
noncomputable def dconst (m : ℕ) : ℝ :=
  64 ^ m * ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), |dform m i j|

lemma dconst_nonneg (m : ℕ) : 0 ≤ dconst m :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

lemma defectNorm_bound [IsFiniteMeasure μ] (h : OnUnit μ) (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (P : ℂ[X]) (hP : P.natDegree ≤ m) :
    |defectNorm m P| * (s ^ (2 * m) * kappa m μ) ≤ dconst m * s ^ 2 * meanSq μ s P := by
  set b := (taylor 1 P).coeff with hb
  have hk := kappa_nonneg m μ
  have hF := meanSq_nonneg μ s P
  have hterm : ∀ i ∈ range (m + 1), ∀ j ∈ range (m + 1),
      |(b i * (starRingEnd ℂ) (b j)).re * dform m i j| * (s ^ (2 * m) * kappa m μ) ≤
        |dform m i j| * (64 ^ m * s ^ 2 * meanSq μ s P) := by
    intro i hi j hj
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rcases lt_or_ge (2 * m) (i + j + 2) with hij | hij
    · rw [dform_eq_zero hi' hj' hij]; simp
    have h1 := taylor_coeff_bound h hs hs2 P hP i
    have h2 := taylor_coeff_bound h hs hs2 P hP j
    have h3 : |(b i * (starRingEnd ℂ) (b j)).re| ≤ ‖b i‖ * ‖b j‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
    have h4 : s ^ (2 * m) ≤ s ^ i * s ^ j * s ^ 2 := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_of_le_one hs.le (by linarith) hij
    have h5 : (‖b i‖ * s ^ i) * (‖b j‖ * s ^ j) * kappa m μ ≤ 64 ^ m * meanSq μ s P := by
      have h6 : (‖b i‖ * s ^ i) * (‖b j‖ * s ^ j) ≤
          ((‖b i‖ * s ^ i) ^ 2 + (‖b j‖ * s ^ j) ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖b i‖ * s ^ i - ‖b j‖ * s ^ j)]
      have h7 : ∀ i, (‖b i‖ * s ^ i) ^ 2 = ‖b i‖ ^ 2 * s ^ (2 * i) := fun i => by ring
      rw [h7, h7] at h6
      nlinarith [mul_le_mul_of_nonneg_right h6 hk]
    rw [abs_mul]
    calc |(b i * (starRingEnd ℂ) (b j)).re| * |dform m i j| * (s ^ (2 * m) * kappa m μ)
        ≤ ‖b i‖ * ‖b j‖ * |dform m i j| * (s ^ i * s ^ j * s ^ 2 * kappa m μ) := by gcongr
      _ = |dform m i j| * s ^ 2 * ((‖b i‖ * s ^ i) * (‖b j‖ * s ^ j) * kappa m μ) := by ring
      _ ≤ |dform m i j| * s ^ 2 * (64 ^ m * meanSq μ s P) := by gcongr
      _ = _ := by ring
  rw [defectNorm_eq P hP]
  have hpos : 0 ≤ s ^ (2 * m) * kappa m μ := by positivity
  calc |∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), (b i * (starRingEnd ℂ) (b j)).re * dform m i j| *
        (s ^ (2 * m) * kappa m μ)
      ≤ (∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
          |(b i * (starRingEnd ℂ) (b j)).re * dform m i j|) * (s ^ (2 * m) * kappa m μ) := by
        refine mul_le_mul_of_nonneg_right ?_ hpos
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
          |dform m i j| * (64 ^ m * s ^ 2 * meanSq μ s P) := by
        rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        rw [sum_mul]
        exact sum_le_sum fun j hj => hterm i hi j hj
    _ = _ := by rw [dconst]; simp_rw [← sum_mul]; ring

/-! ### Lemma 6.3 -/

/-- The image of `μ` under `x ↦ s x`. -/
noncomputable def scale (μ : Measure ℝ) (s : ℝ) : Measure ℝ := μ.map fun x => s * x

lemma integral_scale (μ : Measure ℝ) (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(scale μ s) = ∫ x, f (s * x) ∂μ :=
  integral_map (by fun_prop) hf.aestronglyMeasurable

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (scale μ s) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

lemma IsSymm.scale (h : IsSymm μ) (s : ℝ) : IsSymm (scale μ s) := by
  have hn : Measurable (Neg.neg : ℝ → ℝ) := measurable_neg
  have hm : Measurable fun x : ℝ => s * x := by fun_prop
  rw [IsSymm, RotationSeparation.scale, Measure.map_map hn hm]
  conv_rhs => rw [← h, Measure.map_map hm hn]
  congr 1; ext x; simp

/-- The width below which `narrow_bounds` holds. -/
noncomputable def narrowS (m : ℕ) : ℝ := 1 / (2 * (m + 1 + dconst m))

/-- The constant of the relative error in `narrow_bounds`. -/
noncomputable def narrowC (m : ℕ) : ℝ := 2 * m + 2 * dconst m

lemma narrowS_pos (m : ℕ) : 0 < narrowS m := by
  have := dconst_nonneg m
  unfold narrowS; positivity

lemma narrowC_nonneg (m : ℕ) : 0 ≤ narrowC m := by
  have := dconst_nonneg m
  unfold narrowC; positivity

lemma narrowS_bounds (hs : 0 < s) (hs0 : s ≤ narrowS m) :
    s ≤ 1 / 2 ∧ 2 * m * s ^ 2 ≤ 1 / 2 ∧ dconst m * s ^ 2 ≤ 1 / 4 := by
  have hK := dconst_nonneg m
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : s * (2 * (m + 1 + dconst m)) ≤ 1 := by
    rwa [narrowS, le_div_iff₀ (by positivity)] at hs0
  have h2 : s ≤ 1 / 2 := by nlinarith [mul_nonneg hs.le hm, mul_nonneg hs.le hK]
  refine ⟨h2, ?_, ?_⟩
  · have : m * s ≤ 1 / 2 := by nlinarith [mul_nonneg hs.le hm, mul_nonneg hs.le hK]
    nlinarith
  · have : dconst m * s ≤ 1 / 2 := by nlinarith [mul_nonneg hs.le hm, mul_nonneg hs.le hK]
    nlinarith

lemma one_le_centralBinom (m : ℕ) : (1 : ℝ) ≤ m.centralBinom := by
  exact_mod_cast Nat.succ_le_of_lt (Nat.centralBinom_pos m)

lemma meanSq_eq_scale (μ : Measure ℝ) (s : ℝ) (P : ℂ[X]) :
    ∫ x, ‖P.eval (circ x)‖ ^ 2 ∂(scale μ s) = meanSq μ s P :=
  integral_scale μ s (continuous_eval_circ P)

lemma narrow_lower [IsProbabilityMeasure μ] (h : OnUnit μ) (hs : 0 < s) (hs0 : s ≤ narrowS m) :
    s ^ (2 * m) / m.centralBinom * kappa m μ * (1 - narrowC m * s ^ 2) ≤
      lamMin (toep (m + 1) (scale μ s)) := by
  obtain ⟨hs2, hs3, hs4⟩ := narrowS_bounds hs hs0
  have hK := dconst_nonneg m
  have hN := one_le_centralBinom m
  have hk := kappa_nonneg m μ
  set N : ℝ := (m.centralBinom : ℝ)
  set K := dconst m
  rcases le_or_gt (1 - narrowC m * s ^ 2) 0 with hneg | hpos
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)
      (lamMin_toep_nonneg _ m.succ_pos)
  rw [le_lamMin_iff (isHermitian_toep _ _) m.succ_pos]
  intro c
  rw [quad_toep]
  simp_rw [← polyOf_eval]
  rw [meanSq_eq_scale]
  set P := polyOf c with hP
  have hdeg : P.natDegree ≤ m := polyOf_natDegree c
  have hQ : ∑ l ∈ range (m + 1), ‖P.coeff l‖ ^ 2 = c ⬝ᵥ c := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => ‖P.coeff l‖ ^ 2), dotProduct]
    refine sum_congr rfl fun l _ => ?_
    rw [hP, polyOf_coeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  have hD := defectNorm_bound h hs hs2 P hdeg
  have hD' : defectNorm m P * (s ^ (2 * m) * kappa m μ) ≤ K * s ^ 2 * meanSq μ s P :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans hD
  have ht := top_coeff_bound h hs hs2 P hdeg
  have hb := bot_coeff_bound h hs hs2 P hdeg
  have hF := meanSq_nonneg μ s P
  have hcc : 0 ≤ c ⬝ᵥ c := by rw [← hQ]; positivity
  rw [defectNorm, hQ] at hD'
  set F := meanSq μ s P
  set A := s ^ (2 * m) * kappa m μ with hA
  have hA0 : 0 ≤ A := by positivity
  have hbern : 1 - 2 * m * s ^ 2 ≤ (1 - s ^ 2) ^ (2 * m) := by
    have := one_add_mul_le_pow (a := -s ^ 2) (by nlinarith) (2 * m)
    push_cast at this
    calc 1 - 2 * m * s ^ 2 = 1 + 2 * m * -s ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  rw [mul_pow, mul_assoc, mul_right_comm, ← hA] at ht hb
  have ht' : ‖P.coeff m‖ ^ 2 * A * (1 - 2 * m * s ^ 2) ≤ F := by
    refine le_trans ?_ ht
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbern hA0) (by positivity)
  have hb' : ‖P.coeff 0‖ ^ 2 * A * (1 - 2 * m * s ^ 2) ≤ F := by
    refine le_trans ?_ hb
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbern hA0) (by positivity)
  set G := c ⬝ᵥ c
  set e := 1 - 2 * m * s ^ 2 with he
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 1 := by rw [he]; have : (0 : ℝ) ≤ 2 * m * s ^ 2 := by positivity
                         linarith
  -- the two parts of `|c|²`
  have h1 : e * (A * G) ≤ (N + K * s ^ 2) * F := by
    have h2 : e * (A * G) = e * ((G - N / 2 * (‖P.coeff 0‖ ^ 2 + ‖P.coeff m‖ ^ 2)) * A) +
        N / 2 * (‖P.coeff 0‖ ^ 2 * A * e + ‖P.coeff m‖ ^ 2 * A * e) := by ring
    have h3 : e * ((G - N / 2 * (‖P.coeff 0‖ ^ 2 + ‖P.coeff m‖ ^ 2)) * A) ≤ K * s ^ 2 * F := by
      refine (mul_le_mul_of_nonneg_left hD' he0).trans ?_
      exact mul_le_of_le_one_left (by positivity) he1
    rw [h2]; nlinarith
  have h4 : (1 - narrowC m * s ^ 2) * (N + K * s ^ 2) ≤ N * e := by
    have hKN : K ≤ K * N := le_mul_of_one_le_right hK hN
    have h5 : 0 ≤ s ^ 2 := sq_nonneg s
    have h6 : 0 ≤ K * s ^ 2 * (narrowC m * s ^ 2) := by have := narrowC_nonneg m; positivity
    have h7 : narrowC m = 2 * m + 2 * K := rfl
    have h8 : (1 - narrowC m * s ^ 2) * (N + K * s ^ 2) =
        N * e + (K - K * N) * s ^ 2 - K * N * s ^ 2 - K * s ^ 2 * (narrowC m * s ^ 2) := by
      rw [he, h7]; ring
    have h9 : 0 ≤ K * N * s ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hKN h5]
  have hpos2 : 0 < N + K * s ^ 2 := by positivity
  have h5 : (1 - narrowC m * s ^ 2) * (A * G) * (N + K * s ^ 2) ≤ N * F * (N + K * s ^ 2) := by
    have hAG : 0 ≤ A * G := by positivity
    calc (1 - narrowC m * s ^ 2) * (A * G) * (N + K * s ^ 2)
        = (1 - narrowC m * s ^ 2) * (N + K * s ^ 2) * (A * G) := by ring
      _ ≤ N * e * (A * G) := mul_le_mul_of_nonneg_right h4 hAG
      _ = N * (e * (A * G)) := by ring
      _ ≤ N * ((N + K * s ^ 2) * F) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = _ := by ring
  have h6 := le_of_mul_le_mul_right h5 hpos2
  have hN0 : 0 < N := by linarith
  calc s ^ (2 * m) / N * kappa m μ * (1 - narrowC m * s ^ 2) * G
      = (1 - narrowC m * s ^ 2) * (A * G) / N := by rw [hA]; ring
    _ ≤ F := by rw [div_le_iff₀ hN0]; linarith

lemma narrow_upper [IsProbabilityMeasure μ] (h : OnUnit μ) (hsym : IsSymm μ) (hs : 0 < s)
    (hs0 : s ≤ narrowS m) :
    lamMin (toep (m + 1) (scale μ s)) ≤
      s ^ (2 * m) / m.centralBinom * kappa m μ * (1 + narrowC m * s ^ 2) := by
  obtain ⟨hs2, hs3, hs4⟩ := narrowS_bounds hs hs0
  have hK := dconst_nonneg m
  have hN := one_le_centralBinom m
  have hk := kappa_nonneg m μ
  obtain ⟨y, hy, hopt⟩ := exists_opt h m
  set P : ℂ[X] := ∏ i, (X - C (circ (s * y i))) with hP
  have hmon : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdeg : P.natDegree = m := by
    rw [hP, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp
  have hFle : meanSq μ s P ≤ s ^ (2 * m) * kappa m μ := by
    rw [hopt, ← integral_const_mul]
    refine h.integral_mono (continuous_meanSq_integrand s P) (by fun_prop) fun x _ => ?_
    have h1 : ‖P.eval (circ (s * x))‖ ≤ s ^ m * |∏ i, (x - y i)| := by
      have h2 : s ^ m = ∏ _i : Fin m, s := by simp
      rw [hP, eval_prod, norm_prod, abs_prod, h2, ← prod_mul_distrib]
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [eval_sub, eval_X, eval_C]
      refine (dist_circ_le _ _).trans (le_of_eq ?_)
      rw [← mul_sub, abs_mul, abs_of_pos hs]
    calc ‖P.eval (circ (s * x))‖ ^ 2 ≤ (s ^ m * |∏ i, (x - y i)|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by rw [mul_pow, sq_abs, ← pow_mul, mul_comm m 2]
  have hcm : ‖P.coeff m‖ = 1 := by
    have := hmon.coeff_natDegree
    rw [hdeg] at this; rw [this, norm_one]
  have hc0 : ‖P.coeff 0‖ = 1 := by
    rw [coeff_zero_eq_eval_zero, hP, eval_prod, norm_prod]
    refine prod_eq_one fun i _ => ?_
    rw [eval_sub, eval_X, eval_C, zero_sub, norm_neg, norm_circ]
  have hD := defectNorm_bound h hs hs2 P hdeg.le
  have hlam := lamMin_mul_coeff_le (hsym.scale s) P hdeg.le
  rw [meanSq_eq_scale] at hlam
  have hl0 := lamMin_toep_nonneg (scale μ s) m.succ_pos
  have hF := meanSq_nonneg μ s P
  have hDd : defectNorm m P = ∑ l ∈ range (m + 1), ‖P.coeff l‖ ^ 2 - m.centralBinom := by
    rw [defectNorm, hc0, hcm]; ring
  have hQ1 : 1 ≤ ∑ l ∈ range (m + 1), ‖P.coeff l‖ ^ 2 := by
    have := single_le_sum (f := fun l => ‖P.coeff l‖ ^ 2) (fun l _ => by positivity)
      (self_mem_range_succ m)
    simpa [hcm] using this
  set Q := ∑ l ∈ range (m + 1), ‖P.coeff l‖ ^ 2
  set lam := lamMin (toep (m + 1) (scale μ s))
  set F := meanSq μ s P
  set N : ℝ := (m.centralBinom : ℝ)
  set K := dconst m
  set A := s ^ (2 * m) * kappa m μ with hA
  have hA0 : 0 ≤ A := by positivity
  have hN0 : 0 < N := by linarith
  have hC : narrowC m = 2 * m + 2 * K := rfl
  have goal' : N * lam ≤ A * (1 + narrowC m * s ^ 2) := by
    rcases hA0.eq_or_lt with h0 | hApos
    · rw [← h0] at hFle ⊢
      nlinarith
    · have h1 : |defectNorm m P| ≤ K * s ^ 2 := by
        refine le_of_mul_le_mul_right (hD.trans ?_) hApos
        exact mul_le_mul_of_nonneg_left hFle (by positivity)
      have h2 : N - K * s ^ 2 ≤ Q := by
        rw [hDd] at h1
        linarith [neg_le_of_abs_le h1]
      have h3 : 0 < N - K * s ^ 2 := by linarith
      have h4 : lam * (N - K * s ^ 2) ≤ A :=
        (mul_le_mul_of_nonneg_left h2 hl0).trans (hlam.trans hFle)
      have h5 : N ≤ (1 + narrowC m * s ^ 2) * (N - K * s ^ 2) := by
        rw [hC]
        have h6 : 0 ≤ K * s ^ 2 := by positivity
        have h7 : 0 ≤ (2 * m * s ^ 2) * (N - K * s ^ 2) := by positivity
        nlinarith
      have h8 : N * lam * (N - K * s ^ 2) ≤ A * (1 + narrowC m * s ^ 2) * (N - K * s ^ 2) := by
        calc N * lam * (N - K * s ^ 2) = N * (lam * (N - K * s ^ 2)) := by ring
          _ ≤ N * A := mul_le_mul_of_nonneg_left h4 hN0.le
          _ = A * N := mul_comm _ _
          _ ≤ A * ((1 + narrowC m * s ^ 2) * (N - K * s ^ 2)) :=
              mul_le_mul_of_nonneg_left h5 hA0
          _ = _ := by ring
      exact le_of_mul_le_mul_right h8 h3
  calc lam = N * lam / N := by field_simp
    _ ≤ A * (1 + narrowC m * s ^ 2) / N := div_le_div_of_nonneg_right goal' hN0.le
    _ = _ := by rw [hA]; ring

/-- **Lemma 6.3 (Narrow measures)**. For every `m` there are `s₀ > 0` and `C` such that for every
symmetric probability measure `μ` on `[-1, 1]` and every `0 < s ≤ s₀`, the image `ν_s` of `μ` under
`x ↦ s x` satisfies `λ_min Toep_{m+1}(ν_s) = s^{2m} / C(2m, m) · κ_m(μ) (1 + η)` with
`|η| ≤ C s²`. -/
theorem narrow (m : ℕ) : ∃ s₀ > 0, ∃ C : ℝ, ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    OnUnit μ → IsSymm μ → ∀ s, 0 < s → s ≤ s₀ → ∃ η : ℝ, |η| ≤ C * s ^ 2 ∧
      lamMin (toep (m + 1) (μ.map fun x => s * x)) =
        s ^ (2 * m) / m.centralBinom * kappa m μ * (1 + η) := by
  refine ⟨narrowS m, narrowS_pos m, narrowC m, fun μ _ h hsym s hs hs0 => ?_⟩
  have h1 := narrow_lower (m := m) h hs hs0
  have h2 := narrow_upper (m := m) h hsym hs hs0
  have hk := kappa_nonneg m μ
  have hN := one_le_centralBinom m
  have hC : 0 ≤ narrowC m * s ^ 2 := by have := narrowC_nonneg m; positivity
  change _ ≤ lamMin (toep (m + 1) (μ.map fun x => s * x)) at h1
  change lamMin (toep (m + 1) (μ.map fun x => s * x)) ≤ _ at h2
  set A := s ^ (2 * m) / m.centralBinom * kappa m μ
  have hA0 : 0 ≤ A := by positivity
  rcases hA0.eq_or_lt with h0 | hApos
  · exact ⟨0, by simpa using hC, by rw [← h0] at h1 h2 ⊢; linarith⟩
  · refine ⟨lamMin (toep (m + 1) (μ.map fun x => s * x)) / A - 1, ?_, by field_simp; ring⟩
    rw [abs_le]
    constructor
    · have : 1 - narrowC m * s ^ 2 ≤ lamMin (toep (m + 1) (μ.map fun x => s * x)) / A := by
        rw [le_div_iff₀ hApos]; linarith
      linarith
    · rw [sub_le_iff_le_add', div_le_iff₀ hApos]; linarith

end RotationSeparation
