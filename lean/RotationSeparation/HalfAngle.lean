/-
"How many points can a rotation separate?", Section 4: the half-angle coordinate `sin (θ / 2)`, the
Chebyshev bound `B_k` with its closed forms, and the part of Lemma 4.1 that the bound needs.

The passage from a polynomial `Q` of parity `m` to coefficients is explicit: `halfPoly m Q` is the
real polynomial with `P(e^{2ia}) = (i e^{ia})^m Q(sin a)`. Lemma 4.1 in full is in
`HalfAngleForm.lean`.
-/
import RotationSeparation.LamMin
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace RotationSeparation

open MeasureTheory Polynomial Finset Filter Topology

/-- The mean `⟨f⟩ = π⁻¹ ∫₀^π f`. -/
noncomputable def avg (f : ℝ → ℝ) : ℝ := Real.pi⁻¹ * ∫ a in (0)..Real.pi, f a

/-- The real polynomials of degree at most `m` all of whose terms have a degree of the parity of
`m`. -/
def parityPoly (m : ℕ) : Submodule ℝ ℝ[X] where
  carrier := {Q | ∀ j, ¬(j ≤ m ∧ j % 2 = m % 2) → Q.coeff j = 0}
  add_mem' hp hq j hj := by rw [coeff_add, hp j hj, hq j hj, add_zero]
  zero_mem' j _ := coeff_zero j
  smul_mem' c p hp j hj := by rw [coeff_smul, hp j hj, smul_zero]

variable {m : ℕ} {Q : ℝ[X]}

lemma mem_parityPoly : Q ∈ parityPoly m ↔ ∀ j, ¬(j ≤ m ∧ j % 2 = m % 2) → Q.coeff j = 0 := Iff.rfl

lemma parityPoly_natDegree (hQ : Q ∈ parityPoly m) : Q.natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => hQ j fun h => by omega

lemma parityPoly_eval (hQ : Q ∈ parityPoly m) (y : ℝ) :
    Q.eval y = ∑ j ∈ range (m + 1), Q.coeff j * y ^ j :=
  eval_eq_sum_range' (Nat.lt_succ_of_le (parityPoly_natDegree hQ)) y

/-- Parity in terms of values. -/
lemma mem_parityPoly_of_eval (hd : Q.natDegree ≤ m) (h : ∀ x, Q.eval (-x) = (-1) ^ m * Q.eval x) :
    Q ∈ parityPoly m := by
  intro j hj
  by_cases hjm : j ≤ m
  · have hpar : j % 2 ≠ m % 2 := fun h => hj ⟨hjm, h⟩
    have h1 : Q.comp (C (-1) * X) = C ((-1) ^ m) * Q := by
      refine Polynomial.funext fun x => ?_
      rw [eval_comp, eval_mul, eval_mul, eval_C, eval_C, eval_X, neg_one_mul, h]
    have h2 := congrArg (fun p => coeff p j) h1
    simp only [comp_C_mul_X_coeff, coeff_C_mul] at h2
    rcases Nat.even_or_odd j with hj' | hj' <;> rcases Nat.even_or_odd m with hm' | hm'
    · exact absurd (by rw [Nat.even_iff.1 hj', Nat.even_iff.1 hm']) hpar
    · rw [hj'.neg_one_pow, hm'.neg_one_pow] at h2; linarith
    · rw [hj'.neg_one_pow, hm'.neg_one_pow] at h2; linarith
    · exact absurd (by rw [Nat.odd_iff.1 hj', Nat.odd_iff.1 hm']) hpar
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-! ### From `Q` to coefficients -/

/-- The real polynomial `P` with `P(e^{2ia}) = (i e^{ia})^m Q(sin a)`. -/
noncomputable def halfPoly (m : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ range (m + 1), C (Q.coeff j / 2 ^ j * (-1) ^ ((m - j) / 2)) *
    (X ^ ((m - j) / 2) * (X - 1) ^ j)

lemma halfPoly_natDegree (m : ℕ) (Q : ℝ[X]) : (halfPoly m Q).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h1 : (X ^ ((m - j) / 2) : ℝ[X]).natDegree ≤ (m - j) / 2 := natDegree_X_pow_le _
  have h2 : ((X - 1 : ℝ[X]) ^ j).natDegree ≤ j := by
    have := natDegree_pow_le_of_le j (natDegree_X_sub_C_le (1 : ℝ))
    simpa using this
  omega

lemma circ_two_mul_sub_one (a : ℝ) : circ (2 * a) - 1 = 2 * Complex.I * Real.sin a * circ a := by
  apply Complex.ext
  · simp only [Complex.sub_re, circ_re, Complex.one_re, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, circ_im]
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq a]
  · simp only [Complex.sub_im, circ_im, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, circ_re]
    rw [Real.sin_two_mul]; ring

lemma halfPoly_eval (hQ : Q ∈ parityPoly m) (a : ℝ) :
    ((halfPoly m Q).map Complex.ofRealHom).eval (circ (2 * a)) =
      (Complex.I * circ a) ^ m * ((Q.eval (Real.sin a) : ℝ) : ℂ) := by
  rw [parityPoly_eval hQ, halfPoly, Polynomial.map_sum, eval_finsetSum]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  by_cases hjm : j % 2 = m % 2
  · obtain ⟨k, rfl⟩ : ∃ k, m = j + 2 * k := ⟨(m - j) / 2, by
      have := Nat.lt_succ_iff.1 (mem_range.1 hj); omega⟩
    have hk : (j + 2 * k - j) / 2 = k := by omega
    have h2 : circ (2 * a) = circ a ^ 2 := by rw [circ_pow]; norm_num
    simp only [hk, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, Polynomial.map_sub,
      Polynomial.map_one, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one,
      circ_two_mul_sub_one]
    rw [h2]
    have hI : (Complex.I) ^ (2 * k) = (-1) ^ k := by rw [pow_mul, Complex.I_sq]
    have h4 : (Complex.I * circ a) ^ (j + 2 * k) =
        Complex.I ^ j * (-1) ^ k * circ a ^ j * circ a ^ (2 * k) := by
      rw [mul_pow, pow_add, pow_add, hI]; ring
    rw [h4]
    simp only [Complex.ofRealHom_eq_coe]
    push_cast
    have h5 : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
    ring
  · have h0 : Q.coeff j = 0 := hQ j fun h => hjm h.2
    simp [h0]

lemma avg_eq_circle (P : ℂ[X]) :
    Real.circleAverage (fun z => ‖P.eval z‖ ^ 2) 0 1 =
      avg fun a => ‖P.eval (circ (2 * a))‖ ^ 2 := by
  rw [Real.circleAverage_def, avg]
  have h1 : ∀ θ, circleMap 0 1 θ = circ θ := fun θ => by simp [circleMap, circ]
  simp only [h1]
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := Real.pi)
    (fun x => ‖P.eval (circ x)‖ ^ 2) (two_ne_zero (α := ℝ))
  rw [h2, mul_zero, smul_eq_mul, smul_eq_mul]
  have := Real.pi_pos.ne'
  field_simp

/-- Parseval: `|c|²` is the mean of `|P_c(e^{2ia})|²`. -/
lemma sum_coeff_sq_eq_avg (P : ℂ[X]) (hP : P.natDegree ≤ m) :
    ∑ l ∈ range (m + 1), ‖P.coeff l‖ ^ 2 = avg fun a => ‖P.eval (circ (2 * a))‖ ^ 2 := by
  rw [← avg_eq_circle, ← sum_sq_norm_coeff_eq_circleAverage]
  symm
  refine sum_subset (fun l hl => ?_) fun l _ hl => ?_
  · exact mem_range.2 (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp l hl).trans hP))
  · rw [notMem_support_iff.1 hl]; simp

lemma norm_halfPoly_eval (hQ : Q ∈ parityPoly m) (a : ℝ) :
    ‖((halfPoly m Q).map Complex.ofRealHom).eval (circ (2 * a))‖ ^ 2 =
      Q.eval (Real.sin a) ^ 2 := by
  rw [halfPoly_eval hQ, norm_mul, norm_pow, norm_mul, Complex.norm_I, norm_circ, one_mul, one_pow,
    one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma sum_halfPoly_coeff_sq (hQ : Q ∈ parityPoly m) :
    ∑ l ∈ range (m + 1), (halfPoly m Q).coeff l ^ 2 = avg fun a => Q.eval (Real.sin a) ^ 2 := by
  have h := sum_coeff_sq_eq_avg ((halfPoly m Q).map Complex.ofRealHom) (m := m)
    (natDegree_map_le.trans (halfPoly_natDegree m Q))
  simp only [norm_halfPoly_eval hQ, coeff_map] at h
  rw [← h]
  refine sum_congr rfl fun l _ => ?_
  simp

/-- The half-angle form of the bound for the least eigenvalue: for every `Q` of parity `m`,
`λ_min ⟨Q(sin α)²⟩ ≤ ∫ Q(sin (θ / 2))² dν`. -/
theorem lamMin_mul_avg_le {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : IsSymm ν)
    (hQ : Q ∈ parityPoly m) :
    lamMin (toep (m + 1) ν) * avg (fun a => Q.eval (Real.sin a) ^ 2) ≤
      ∫ x, Q.eval (Real.sin (x / 2)) ^ 2 ∂ν := by
  have h := lamMin_mul_coeff_le hν ((halfPoly m Q).map Complex.ofRealHom) (m := m)
    (natDegree_map_le.trans (halfPoly_natDegree m Q))
  have h1 : ∀ x, ‖((halfPoly m Q).map Complex.ofRealHom).eval (circ x)‖ ^ 2 =
      Q.eval (Real.sin (x / 2)) ^ 2 := fun x => by
    rw [← norm_halfPoly_eval hQ, mul_div_cancel₀ x two_ne_zero]
  simp only [h1] at h
  rw [← sum_halfPoly_coeff_sq hQ]
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp

lemma avg_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  mul_nonneg (inv_nonneg.2 Real.pi_pos.le)
    (intervalIntegral.integral_nonneg Real.pi_pos.le fun x _ => hf x)

/-- A polynomial that vanishes at all `sin a` is `0`. -/
lemma eq_zero_of_eval_sin (h : ∀ a, Q.eval (Real.sin a) = 0) : Q = 0 := by
  refine eq_zero_of_infinite_isRoot Q ((Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono ?_)
  intro y hy
  have := h (Real.arcsin y)
  rwa [Real.sin_arcsin hy.1 hy.2] at this

lemma avg_sq_pos (hQ : Q ∈ parityPoly m) (h0 : Q ≠ 0) :
    0 < avg fun a => Q.eval (Real.sin a) ^ 2 := by
  refine lt_of_le_of_ne (avg_nonneg fun x => sq_nonneg _) fun h => h0 ?_
  rw [← sum_halfPoly_coeff_sq hQ, eq_comm, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h
  have h1 : halfPoly m Q = 0 := by
    ext l
    by_cases hl : l < m + 1
    · simpa using h l (mem_range.2 hl)
    · exact coeff_eq_zero_of_natDegree_lt ((halfPoly_natDegree m Q).trans_lt (by omega))
  refine eq_zero_of_eval_sin fun a => ?_
  have := norm_halfPoly_eval hQ a
  rw [h1] at this
  simpa using this.symm

/-! ### The Chebyshev bound -/

/-- `T_m(y / σ)` as a polynomial in `y`. -/
noncomputable def scaledT (m : ℕ) (σ : ℝ) : ℝ[X] := (Chebyshev.T ℝ m).comp (C σ⁻¹ * X)

lemma scaledT_eval (m : ℕ) (σ y : ℝ) : (scaledT m σ).eval y = (Chebyshev.T ℝ m).eval (y / σ) := by
  rw [scaledT, eval_comp, eval_mul, eval_C, eval_X, div_eq_inv_mul]

lemma T_eval_neg_nat (m : ℕ) (x : ℝ) :
    (Chebyshev.T ℝ m).eval (-x) = (-1) ^ m * (Chebyshev.T ℝ m).eval x := by
  rw [Chebyshev.T_eval_neg, Int.cast_negOnePow]; simp

lemma scaledT_mem (m : ℕ) (σ : ℝ) : scaledT m σ ∈ parityPoly m := by
  refine mem_parityPoly_of_eval ?_ fun x => ?_
  · refine natDegree_comp_le.trans ?_
    have h1 := (natDegree_C_mul_le (σ⁻¹) X).trans natDegree_X_le
    have h2 : (Chebyshev.T ℝ m).natDegree = m := by simp
    calc _ ≤ m * 1 := Nat.mul_le_mul h2.le h1
      _ = m := mul_one m
  · rw [scaledT_eval, scaledT_eval, neg_div, T_eval_neg_nat]

lemma scaledT_ne_zero (m : ℕ) {σ : ℝ} (hσ : σ ≠ 0) : scaledT m σ ≠ 0 := by
  intro h
  have := scaledT_eval m σ σ
  rw [h, div_self hσ, Chebyshev.T_eval_one] at this
  simp at this

/-- The bound `B_k` of Theorem 1.3, for `k = m + 1`, as a function of the angle `φ = φ_L`. The
value at `φ = 0` is the paper's convention `B_k(0) = 0`. -/
noncomputable def B (m : ℕ) (φ : ℝ) : ℝ :=
  if φ = 0 then 0 else
    (avg fun a => (Chebyshev.T ℝ m).eval (Real.sin a / Real.sin φ) ^ 2)⁻¹

lemma B_zero (m : ℕ) : B m 0 = 0 := ite_eq_left rfl

lemma B_of_ne {φ : ℝ} (h : φ ≠ 0) :
    B m φ = (avg fun a => (scaledT m (Real.sin φ)).eval (Real.sin a) ^ 2)⁻¹ := by
  rw [B, ite_eq_right h]; simp only [scaledT_eval]

lemma avg_T_pos (m : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    0 < avg fun a => (scaledT m σ).eval (Real.sin a) ^ 2 :=
  avg_sq_pos (scaledT_mem m σ) (scaledT_ne_zero m hσ)

lemma B_pos {φ : ℝ} (h0 : 0 < φ) (h1 : φ < Real.pi) : 0 < B m φ := by
  rw [B_of_ne h0.ne']
  exact inv_pos.2 (avg_T_pos m (Real.sin_pos_of_pos_of_lt_pi h0 h1).ne')

/-- The Chebyshev bound for one measure: if `ν` is symmetric, has total mass `1` and lives where
`|sin (θ / 2)| ≤ sin φ`, then `λ_min Toep_{m+1}(ν) ≤ ⟨T_m(sin α / sin φ)²⟩⁻¹`. -/
theorem lamMin_le_B {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : IsSymm ν) {φ : ℝ}
    (h0 : 0 < φ) (h1 : φ < Real.pi) (hφ : ∀ᵐ x ∂ν, |Real.sin (x / 2)| ≤ Real.sin φ) :
    lamMin (toep (m + 1) ν) ≤ B m φ := by
  have hσ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  rw [B_of_ne h0.ne', ← one_div, le_div_iff₀ (avg_T_pos m hσ.ne')]
  refine (lamMin_mul_avg_le hν (scaledT_mem m _)).trans ?_
  have h2 : ∀ᵐ x ∂ν, (scaledT m (Real.sin φ)).eval (Real.sin (x / 2)) ^ 2 ≤ 1 := by
    refine hφ.mono fun x hx => ?_
    rw [scaledT_eval, ← sq_abs]
    refine pow_le_one₀ (abs_nonneg _) (Chebyshev.abs_eval_T_real_le_one m ?_)
    rw [abs_div, abs_of_pos hσ, div_le_one hσ]; exact hx
  calc ∫ x, (scaledT m (Real.sin φ)).eval (Real.sin (x / 2)) ^ 2 ∂ν ≤ ∫ _x, (1 : ℝ) ∂ν := by
        refine integral_mono_ae ?_ (integrable_const _) h2
        refine Integrable.of_bound (by fun_prop) 1 (h2.mono fun x hx => ?_)
        rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    _ = 1 := by simp

lemma one_le_centralBinom_real (m : ℕ) : (1 : ℝ) ≤ m.centralBinom := by
  exact_mod_cast Nat.succ_le_of_lt (Nat.centralBinom_pos m)

/-! ### The closed forms of `B_2`, `B_3`, `B_4` -/

lemma avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun a => f a + g a) = avg f + avg g := by
  rw [avg, intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  simp only [avg]; ring

lemma avg_const_mul (c : ℝ) (f : ℝ → ℝ) : avg (fun a => c * f a) = c * avg f := by
  rw [avg, intervalIntegral.integral_const_mul, avg]; ring

/-- `⟨sin^{2m}⟩ = C(2m, m) / 4^m`. -/
lemma avg_sin_pow (m : ℕ) :
    avg (fun a => Real.sin a ^ (2 * m)) = m.centralBinom / 4 ^ m := by
  rw [avg, integral_sin_pow_even, inv_mul_cancel_left₀ Real.pi_pos.ne']
  induction m with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    have h := Nat.succ_mul_centralBinom_succ n
    have h' : ((n : ℝ) + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
      exact_mod_cast h
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity), pow_succ]
    linear_combination (-2 * 4 ^ n : ℝ) * h'

lemma avg_sin_sq : avg (fun a => Real.sin a ^ 2) = 1 / 2 := by
  have := avg_sin_pow 1
  norm_num [Nat.centralBinom, Nat.choose] at this ⊢; exact this

lemma avg_sin_four : avg (fun a => Real.sin a ^ 4) = 3 / 8 := by
  have := avg_sin_pow 2
  norm_num [Nat.centralBinom, Nat.choose] at this ⊢; exact this

lemma avg_sin_six : avg (fun a => Real.sin a ^ 6) = 5 / 16 := by
  have := avg_sin_pow 3
  norm_num [Nat.centralBinom, Nat.choose] at this ⊢; exact this

lemma avg_const (c : ℝ) : avg (fun _ => c) = c := by
  rw [avg]; simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [Real.pi_pos.ne']

lemma sin_pos_of_mem {φ : ℝ} (h : φ ∈ Set.Icc 0 (Real.pi / 2)) (h0 : φ ≠ 0) :
    0 < Real.sin φ :=
  Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h.1 h0.symm) (by linarith [h.2, Real.pi_pos])

/-- `B_2 = 2 sin² φ`. -/
theorem B_one (φ : ℝ) : B 1 φ = 2 * Real.sin φ ^ 2 := by
  rcases eq_or_ne φ 0 with rfl | h
  · simp [B_zero]
  rw [B, ite_eq_right h]
  have h1 : (fun a => (Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval (Real.sin a / Real.sin φ) ^ 2) =
      fun a => (Real.sin φ ^ 2)⁻¹ * Real.sin a ^ 2 := by
    ext a; simp only [Nat.cast_one, Chebyshev.T_one, eval_X]; rw [div_pow]; ring
  rw [h1, avg_const_mul, avg_sin_sq, mul_inv, inv_inv]; norm_num; ring

/-- `B_3 = 2 sin⁴ φ / (1 + 2 cos⁴ φ)`. -/
theorem B_two {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    B 2 φ = 2 * Real.sin φ ^ 4 / (1 + 2 * Real.cos φ ^ 4) := by
  rcases eq_or_ne φ 0 with rfl | h
  · simp [B_zero]
  have hσ := sin_pos_of_mem hφ h
  rw [B, ite_eq_right h]
  have h2 : Real.cos φ ^ 4 = (1 - Real.sin φ ^ 2) ^ 2 := by rw [← Real.cos_sq']; ring
  rw [h2]
  set σ := Real.sin φ
  have h1 : (fun a => (Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval (Real.sin a / σ) ^ 2) =
      fun a => (4 / σ ^ 4 * Real.sin a ^ 4 + -(4 / σ ^ 2) * Real.sin a ^ 2) + 1 := by
    ext a
    simp only [Nat.cast_ofNat, Chebyshev.T_two, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X,
      eval_one]
    field_simp; ring
  rw [h1, avg_add (by fun_prop) (by fun_prop), avg_add (by fun_prop) (by fun_prop), avg_const_mul,
    avg_const_mul, avg_sin_sq, avg_sin_four, avg_const, inv_eq_iff_eq_inv, inv_div]
  field_simp; ring

/-- `B_4 = 2 sin⁶ φ / (1 + 9 cos⁴ φ)`. -/
theorem B_three {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    B 3 φ = 2 * Real.sin φ ^ 6 / (1 + 9 * Real.cos φ ^ 4) := by
  rcases eq_or_ne φ 0 with rfl | h
  · simp [B_zero]
  have hσ := sin_pos_of_mem hφ h
  rw [B, ite_eq_right h]
  have h2 : Real.cos φ ^ 4 = (1 - Real.sin φ ^ 2) ^ 2 := by rw [← Real.cos_sq']; ring
  rw [h2]
  set σ := Real.sin φ
  have hT : (Chebyshev.T ℝ ((3 : ℕ) : ℤ)) = 2 * X * (2 * X ^ 2 - 1) - X := by
    have := Chebyshev.T_add_two ℝ 1
    simpa [Chebyshev.T_two] using this
  have h1 : (fun a => (Chebyshev.T ℝ ((3 : ℕ) : ℤ)).eval (Real.sin a / σ) ^ 2) =
      fun a => (16 / σ ^ 6 * Real.sin a ^ 6 + -(24 / σ ^ 4) * Real.sin a ^ 4) +
        9 / σ ^ 2 * Real.sin a ^ 2 := by
    ext a
    simp only [hT, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one]
    field_simp; ring
  rw [h1, avg_add (by fun_prop) (by fun_prop), avg_add (by fun_prop) (by fun_prop), avg_const_mul,
    avg_const_mul, avg_const_mul, avg_sin_sq, avg_sin_four, avg_sin_six, inv_eq_iff_eq_inv,
    inv_div]
  field_simp; ring

/-! ### The bound at a small angle -/

/-- `σ^m T_m(y / σ)` as a polynomial in `σ` and `y`: its value at `σ = 0` is `2^{m-1} y^m`. -/
lemma pow_mul_scaledT (m : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (y : ℝ) :
    σ ^ m * (scaledT m σ).eval y =
      ∑ j ∈ range (m + 1), (Chebyshev.T ℝ m).coeff j * σ ^ (m - j) * y ^ j := by
  rw [scaledT_eval, eval_eq_sum_range' (n := m + 1) (by simp), mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have : σ ^ m = σ ^ (m - j) * σ ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
  rw [this, div_pow]; field_simp

/-- Equation (4) as a limit: `B_k / sin^{2m} φ → 4 / C(2m, m)` as `φ → 0`. The printed form with
the error `O(sin² φ)` is `B_small`. -/
theorem tendsto_B (hm : 1 ≤ m) :
    Tendsto (fun φ => B m φ / Real.sin φ ^ (2 * m)) (𝓝[>] 0) (𝓝 (4 / m.centralBinom)) := by
  set H : ℝ → ℝ := fun σ => avg fun a =>
    (∑ j ∈ range (m + 1), (Chebyshev.T ℝ m).coeff j * σ ^ (m - j) * Real.sin a ^ j) ^ 2 with hH
  have hHc : Continuous H := by
    refine continuous_const.mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => (∑ j ∈ range (m + 1),
      (Chebyshev.T ℝ m).coeff j * p.1 ^ (m - j) * Real.sin p.2 ^ j) ^ 2)
  have hH0 : H 0 = m.centralBinom / 4 := by
    have h1 : ∀ a, (∑ j ∈ range (m + 1), (Chebyshev.T ℝ m).coeff j * (0 : ℝ) ^ (m - j) *
        Real.sin a ^ j) ^ 2 = (4 ^ (m - 1)) * Real.sin a ^ (2 * m) := fun a => by
      rw [sum_eq_single m]
      · have : (Chebyshev.T ℝ m).coeff m = 2 ^ (m - 1) := by
          have := Chebyshev.leadingCoeff_T ℝ m
          rwa [leadingCoeff, Chebyshev.natDegree_T, Int.natAbs_natCast] at this
        rw [this, Nat.sub_self, pow_zero, mul_one, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2,
          mul_comm _ 2, pow_mul]
        norm_num
      · intro j hj hjm
        have : m - j ≠ 0 := by have := Nat.lt_succ_iff.1 (mem_range.1 hj); omega
        rw [zero_pow this]; ring
      · simp
    have h2 : H 0 = avg fun a => 4 ^ (m - 1) * Real.sin a ^ (2 * m) := congrArg avg (funext h1)
    rw [h2, avg_const_mul, avg_sin_pow]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel, pow_succ]; field_simp
  have hN := one_le_centralBinom_real m
  have hlim : Tendsto (fun φ => (H (Real.sin φ))⁻¹) (𝓝[>] 0) (𝓝 (4 / m.centralBinom)) := by
    have h1 : Tendsto (fun φ => H (Real.sin φ)) (𝓝 0) (𝓝 (H (Real.sin 0))) :=
      (hHc.comp Real.continuous_sin).tendsto 0
    rw [Real.sin_zero, hH0] at h1
    have h2 := h1.inv₀ (by positivity)
    rw [inv_div] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) Real.pi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT Real.pi_pos
  filter_upwards [hmem] with φ hφ
  have hσ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have h1 : H (Real.sin φ) =
      Real.sin φ ^ (2 * m) * avg fun a => (scaledT m (Real.sin φ)).eval (Real.sin a) ^ 2 := by
    rw [hH, ← avg_const_mul]
    refine congrArg avg (funext fun a => ?_)
    rw [← pow_mul_scaledT m hσ.ne', mul_pow, ← pow_mul, mul_comm m 2]
  rw [B_of_ne hφ.1.ne', h1, mul_inv, div_eq_mul_inv, mul_comm]

/-- `|⟨f⟩| ≤ C` when `|f| ≤ C`. -/
lemma abs_avg_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ a, |f a| ≤ C) : |avg f| ≤ C := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (f := f)
    (C := C) fun x _ => h x
  rw [sub_zero, abs_of_pos Real.pi_pos, Real.norm_eq_abs] at h1
  rw [avg, abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos), inv_mul_le_iff₀ Real.pi_pos]
  linarith

/-- **Equation (4)**: `B_k = 4 sin^{2m} φ / C(2m, m) · (1 + O(sin² φ))`, with a constant that
depends on `m` only, for all `φ ∈ (0, π/2]`. -/
theorem B_small (hm : 1 ≤ m) : ∃ C : ℝ, ∀ φ ∈ Set.Ioc 0 (Real.pi / 2), ∃ η : ℝ,
    |η| ≤ C * Real.sin φ ^ 2 ∧
      B m φ = 4 * Real.sin φ ^ (2 * m) / m.centralBinom * (1 + η) := by
  set c : ℕ → ℝ := fun j => (Chebyshev.T ℝ m).coeff j with hc
  set f : ℝ → ℝ → ℝ := fun σ s => ∑ j ∈ range (m + 1), c j * σ ^ (m - j) * s ^ j with hf
  set H : ℝ → ℝ := fun σ => avg fun a => f σ (Real.sin a) ^ 2 with hH
  set A : ℝ := ∑ j ∈ range (m + 1), |c j| with hA
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have hN := one_le_centralBinom_real m
  have hHc : Continuous H := by
    refine continuous_const.mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => (∑ j ∈ range (m + 1),
      c j * p.1 ^ (m - j) * Real.sin p.2 ^ j) ^ 2)
  have hcm : c m = 2 ^ (m - 1) := by
    have := Chebyshev.leadingCoeff_T ℝ m
    rwa [leadingCoeff, Chebyshev.natDegree_T, Int.natAbs_natCast] at this
  have hpar : ∀ j ∈ range (m + 1), m - j = 1 → c j = 0 := fun j hj h1 => by
    have h2 := mem_parityPoly.1 (scaledT_mem m 1) j (by
      have := Nat.lt_succ_iff.1 (mem_range.1 hj); omega)
    simpa [scaledT] using h2
  have hf0 : ∀ s, f 0 s = c m * s ^ m := fun s => by
    rw [hf]; dsimp only
    rw [sum_eq_single m]
    · simp
    · intro j hj hjm
      have : m - j ≠ 0 := by have := Nat.lt_succ_iff.1 (mem_range.1 hj); omega
      rw [zero_pow this]; ring
    · simp
  have hH0 : H 0 = m.centralBinom / 4 := by
    have h2 : H 0 = avg fun a => 4 ^ (m - 1) * Real.sin a ^ (2 * m) :=
      congrArg avg (funext fun a => by
        rw [hf0, hcm, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm _ 2, pow_mul]
        norm_num)
    rw [h2, avg_const_mul, avg_sin_pow]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel, pow_succ]; field_simp
  have hbd : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ s, |s| ≤ 1 → |f σ s| ≤ A := fun σ hσ s hs => by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hσ.1, mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (by have := hσ.1; positivity) (pow_le_one₀ (abs_nonneg s) hs)).trans
        (pow_le_one₀ hσ.1 hσ.2))
  have hdiff : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ s, |s| ≤ 1 → |f σ s - f 0 s| ≤ A * σ ^ 2 := by
    intro σ hσ s hs
    rw [hf]; dsimp only
    rw [← sum_sub_distrib, hA, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rcases Nat.lt_or_ge (m - j) 2 with h | h
    · rcases Nat.eq_zero_or_pos (m - j) with h0 | h0
      · rw [h0]; simp only [pow_zero, mul_one, sub_self, abs_zero]; positivity
      · rw [hpar j hj (by omega)]; simp
    · rw [zero_pow (by omega), mul_zero, zero_mul, sub_zero, abs_mul, abs_mul, abs_pow, abs_pow,
        abs_of_nonneg hσ.1, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (mul_le_of_le_one_right (by have := hσ.1; positivity)
        (pow_le_one₀ (abs_nonneg s) hs)).trans (pow_le_pow_of_le_one hσ.1 hσ.2 h)
  have hHd : ∀ σ ∈ Set.Icc (0 : ℝ) 1, |H σ - H 0| ≤ 2 * A ^ 2 * σ ^ 2 := by
    intro σ hσ
    have h1 : H σ - H 0 =
        avg fun a => f σ (Real.sin a) ^ 2 + (-1) * f 0 (Real.sin a) ^ 2 := by
      rw [avg_add (by fun_prop) (by fun_prop), avg_const_mul]; simp only [hH]; ring
    rw [h1]
    refine abs_avg_le fun a => ?_
    have hs := Real.abs_sin_le_one a
    have h2 := hbd σ hσ _ hs
    have h3 := hbd 0 ⟨le_rfl, zero_le_one⟩ _ hs
    have h4 := hdiff σ hσ _ hs
    have h5 : f σ (Real.sin a) ^ 2 + (-1) * f 0 (Real.sin a) ^ 2 =
        (f σ (Real.sin a) - f 0 (Real.sin a)) * (f σ (Real.sin a) + f 0 (Real.sin a)) := by ring
    rw [h5, abs_mul]
    calc _ ≤ A * σ ^ 2 * (A + A) :=
          mul_le_mul h4 ((abs_add_le _ _).trans (add_le_add h2 h3)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hHB : ∀ φ ∈ Set.Ioc 0 (Real.pi / 2), H (Real.sin φ) * B m φ = Real.sin φ ^ (2 * m) ∧
      0 < H (Real.sin φ) := by
    intro φ hφ
    have hσ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have h1 : H (Real.sin φ) =
        Real.sin φ ^ (2 * m) * avg fun a => (scaledT m (Real.sin φ)).eval (Real.sin a) ^ 2 := by
      rw [hH, ← avg_const_mul]
      refine congrArg avg (funext fun a => ?_)
      rw [hf]; dsimp only
      rw [← pow_mul_scaledT m hσ.ne', mul_pow, ← pow_mul, mul_comm m 2]
    have h2 := avg_T_pos m hσ.ne'
    rw [B_of_ne hφ.1.ne', h1]
    exact ⟨by field_simp, by positivity⟩
  obtain ⟨σ₀, hσ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (⟨0, by simp⟩ :
    (Set.Icc (0 : ℝ) 1).Nonempty) hHc.continuousOn
  have hpos : 0 < H σ₀ := by
    rcases hσ₀.1.eq_or_lt with h | h
    · rw [← h, hH0]; positivity
    · have h1 := hHB (Real.arcsin σ₀) ⟨Real.arcsin_pos.2 h, Real.arcsin_le_pi_div_two _⟩
      rw [Real.sin_arcsin (by linarith [hσ₀.1]) hσ₀.2] at h1
      exact h1.2
  refine ⟨2 * A ^ 2 / H σ₀, fun φ hφ => ⟨H 0 / H (Real.sin φ) - 1, ?_, ?_⟩⟩
  · obtain ⟨-, hp⟩ := hHB φ hφ
    have hmem : Real.sin φ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])).le, Real.sin_le_one φ⟩
    have h1 : H σ₀ ≤ H (Real.sin φ) := hmin hmem
    have h2 := hHd _ hmem
    rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, abs_sub_comm, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) h2 hpos h1
  · obtain ⟨h1, hp⟩ := hHB φ hφ
    rw [add_sub_cancel, hH0, ← h1]; field_simp

end RotationSeparation
