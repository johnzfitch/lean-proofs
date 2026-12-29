/-
"Every Context Casts a Shadow", Proposition 4.11, continued from `AxisConditioning.lean`: a cusp
form for which `|F''|` is larger off the axis than on it.

The shadow is `η(24τ) = q - q^25 - q^49 + q^121 + …` with `q = e^{2πiτ}`. On the axis, near
`t = 1/25`, the terms `q` and `q^25` have opposite signs in `F''`, and about the same size. At
`x = 1/48` the factor `e^{2πi·24x} = -1` turns the difference into a sum. The terms from `q^121` on
are bounded by a geometric series, and the first three are evaluated with
`0.77776 ≤ e^{-2π/25} ≤ 0.77778`.
-/
import ContextShadow.AxisEta
import Mathlib.Analysis.Real.Pi.Bounds

namespace ContextShadow

open Complex hiding eta
open MeasureTheory Set Filter Topology ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### The terms of `F''` -/

variable {k : ℝ} {b : ℕ → ℂ} {g : ℂ → ℂ}

/-- Finitely many terms can be split off. -/
lemma IsQSeries.split (h : IsQSeries b g) (S : Finset ℕ) :
    IsQSeries (fun n => if n ∈ S then 0 else b n)
      (fun τ => g τ - ∑ n ∈ S, b n * exp (2 * Real.pi * I * (n + 1 : ℕ) * τ)) := by
  intro τ hτ
  have h1 := (h τ hτ).sub (hasSum_sum_of_ne_finset_zero (s := S)
    (f := fun n => if n ∈ S then b n * exp (2 * Real.pi * I * (n + 1 : ℕ) * τ) else 0)
    fun n hn => by simp [hn])
  rw [Finset.sum_ite_mem, Finset.inter_self] at h1
  refine h1.congr_fun fun n => ?_
  by_cases hn : n ∈ S <;> simp [hn]

lemma iteratedDeriv_exp_mul (c : ℂ) (j : ℕ) (z : ℂ) :
    iteratedDeriv j (fun z => exp (c * z)) z = c ^ j * exp (c * z) := by
  rw [iteratedDeriv_cexp_const_mul]

/-- `F''` for one term, with `z = x + i(t+y)` and `ω = 2π(n+1)`:
`e^{iωx} e^{-ωt} z^{-k} (ω² + 2kω (i/z) + k(k+1) (i/z)²)`. -/
lemma second_deriv_term (k : ℝ) (n : ℕ) (x : ℝ) {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    iteratedDeriv 2 (vertIntegrand k (fun τ => exp (2 * Real.pi * I * (n + 1 : ℕ) * τ)) y x) t =
      exp ((2 * Real.pi * (n + 1 : ℕ) * x : ℝ) * I) *
        (Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * t)) : ℝ) *
        ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ)) *
        ((2 * Real.pi * (n + 1 : ℕ)) ^ 2 + 2 * k * (2 * Real.pi * (n + 1 : ℕ)) *
          (I / ((x : ℂ) + ((t + y : ℝ) : ℂ) * I)) +
          k * (k + 1) * (I / ((x : ℂ) + ((t + y : ℝ) : ℂ) * I)) ^ 2) := by
  have hz : (x : ℂ) + ((t + y : ℝ) : ℂ) * I ≠ 0 := fun h => by
    have := congrArg im h
    simp at this
    linarith
  have e1 : ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ) - 1) =
      ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ)) / ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) := by
    rw [cpow_sub _ _ hz, cpow_one]
  rw [iteratedDeriv_vertIntegrand k (by fun_prop) x ht hy, iteratedDeriv_exp_mul,
    iteratedDeriv_exp_mul, iteratedDeriv_exp_mul, cpow_sub (-(k : ℂ) - 1) 1 hz, cpow_one, e1]
  have h1 : conj (exp (2 * Real.pi * I * (n + 1 : ℕ) * (((-x : ℝ) : ℂ) + t * I))) =
      exp ((2 * Real.pi * (n + 1 : ℕ) * x : ℝ) * I) *
        (Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * t)) : ℝ) := by
    rw [ofReal_exp, ← exp_add, ← exp_conj]
    congr 1
    simp only [map_mul, map_add, map_ofNat, conj_ofReal, conj_I, map_natCast]
    push_cast
    linear_combination (2 * Real.pi * (n + 1) * t : ℂ) * I_mul_I
  set Z := (x : ℂ) + ((t + y : ℝ) : ℂ) * I
  set W := Z ^ (-(k : ℂ))
  simp only [map_mul, map_pow, h1, map_ofNat, conj_ofReal, conj_I, map_natCast]
  set E := exp ((2 * Real.pi * (n + 1 : ℕ) * x : ℝ) * I) *
    ((Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * t)) : ℝ) : ℂ)
  simp only [div_eq_mul_inv]
  linear_combination (-E * W * ((2 * Real.pi * (n + 1 : ℕ)) ^ 2 + k * (k + 1) * Z⁻¹ ^ 2)) * I_mul_I

lemma q_bounds : (0.77776 : ℝ) ≤ Real.exp (-(2 * Real.pi / 25)) ∧
    Real.exp (-(2 * Real.pi / 25)) ≤ 0.77778 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · have h3 := Real.exp_bound (x := -0.25133) (by norm_num [abs_le]) (n := 6) (by norm_num)
    have h4 : Real.exp (-0.25133) ≤ Real.exp (-(2 * Real.pi / 25)) :=
      Real.exp_le_exp.2 (by linarith)
    refine le_trans ?_ h4
    rw [abs_le] at h3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h3 ⊢
    linarith [h3.1]
  · have h3 := Real.exp_bound (x := -0.25132) (by norm_num [abs_le]) (n := 6) (by norm_num)
    have h4 : Real.exp (-(2 * Real.pi / 25)) ≤ Real.exp (-0.25132) :=
      Real.exp_le_exp.2 (by linarith)
    refine h4.trans ?_
    rw [abs_le] at h3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h3 ⊢
    linarith [h3.2]

/-- The terms from `n = 121` on. -/
lemma absSecond_far {b : ℕ → ℂ} {g : ℂ → ℂ} (h : IsQSeries b g) (hb1 : ∀ n, ‖b n‖ ≤ 1)
    (hb0 : ∀ n < 120, b n = 0) {t r : ℝ} (ht : 1 / 25 ≤ t) (hr : 1 ≤ r) :
    absSecond (3 / 2) b t r ≤ 0.1 := by
  have hπ := Real.pi_gt_d6
  have hπ0 := Real.pi_pos
  have ht0 : 0 < t := by linarith
  set p : ℝ := Real.exp (-(Real.pi / 25)) with hp
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p ≤ 0.88192 := by
    have h1 : p ^ 2 ≤ 0.88192 ^ 2 := by
      have h2 : p ^ 2 = Real.exp (-(2 * Real.pi / 25)) := by
        rw [hp, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h2]
      exact q_bounds.2.trans (by norm_num)
    exact (pow_le_pow_iff_left₀ hp0.le (by norm_num) two_ne_zero).1 h1
  have hs : ∀ j ≤ 2, absSeries b j t ≤ 0.0106 := by
    intro j hj
    have hterm : ∀ n : ℕ, ‖b (n + 120)‖ * (2 * Real.pi * (n + 120 + 1 : ℕ)) ^ j *
        Real.exp (-(2 * Real.pi * (n + 120 + 1 : ℕ) * t)) ≤ 5000 * p ^ 121 * p ^ n := by
      intro n
      set ω : ℝ := 2 * Real.pi * (n + 120 + 1 : ℕ) with hω
      have hω1 : 1 ≤ ω := by
        have : (1 : ℝ) ≤ (n + 120 + 1 : ℕ) := by exact_mod_cast Nat.le_add_left _ _
        rw [hω]; nlinarith
      have e1 : ω ^ j ≤ ω ^ 2 := pow_le_pow_right₀ hω1 hj
      have e2 : Real.exp (-(ω * t)) ≤ Real.exp (-(ω / 50)) * Real.exp (-(ω / 50)) := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      have e3 : ω ^ 2 * Real.exp (-(ω / 50)) ≤ 5000 := by
        have e4 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ ω / 50)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        nlinarith
      have e5 : Real.exp (-(ω / 50)) = p ^ 121 * p ^ n := by
        rw [← pow_add, hp, ← Real.exp_nat_mul, hω]; congr 1; push_cast; ring
      calc ‖b (n + 120)‖ * ω ^ j * Real.exp (-(ω * t))
          ≤ 1 * ω ^ 2 * (Real.exp (-(ω / 50)) * Real.exp (-(ω / 50))) := by
            gcongr; exact hb1 _
        _ = ω ^ 2 * Real.exp (-(ω / 50)) * Real.exp (-(ω / 50)) := by ring
        _ ≤ 5000 * Real.exp (-(ω / 50)) := by gcongr
        _ = _ := by rw [e5]; ring
    have hsum := h.summable_abs j ht0
    have hp1' : p < 1 := by linarith
    have h1 := hsum.sum_add_tsum_nat_add 120
    rw [Finset.sum_eq_zero (fun n hn => by simp [hb0 n (Finset.mem_range.1 hn)]), zero_add] at h1
    rw [absSeries, ← h1]
    refine (((summable_nat_add_iff 120).2 hsum).tsum_le_tsum hterm
      ((summable_geometric_of_lt_one hp0.le hp1').mul_left _)).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hp0.le hp1']
    have h2 : p ^ 121 ≤ 0.88192 ^ 121 := pow_le_pow_left₀ hp0.le hp1 _
    have h3 : (1 - p)⁻¹ ≤ (1 - 0.88192)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    calc 5000 * p ^ 121 * (1 - p)⁻¹ ≤ 5000 * 0.88192 ^ 121 * (1 - 0.88192)⁻¹ := by
          have : 0 < 1 - p := by linarith
          gcongr
      _ ≤ 0.0106 := by norm_num
  have hr' : ∀ e : ℝ, e ≤ 0 → r ^ e ≤ 1 := fun e he => Real.rpow_le_one_of_one_le_of_nonpos hr he
  have hr0 : ∀ e : ℝ, 0 ≤ r ^ e := fun e => Real.rpow_nonneg (by linarith) e
  have m : ∀ j ≤ 2, ∀ e : ℝ, e ≤ 0 → absSeries b j t * r ^ e ≤ 0.0106 := fun j hj e he =>
    (mul_le_of_le_one_right (absSeries_nonneg b j t) (hr' e he)).trans (hs j hj)
  rw [absSecond]
  have m2 := m 2 le_rfl (-(3 / 2)) (by norm_num)
  have m1 := m 1 (by norm_num) (-(3 / 2) - 1) (by norm_num)
  have m0 := m 0 (by norm_num) (-(3 / 2) - 1 - 1) (by norm_num)
  linarith

lemma etaCoeff_small : etaCoeff 0 = 1 ∧ etaCoeff 24 = -1 ∧ etaCoeff 48 = -1 ∧
    ∀ n < 120, n ≠ 0 → n ≠ 24 → n ≠ 48 → etaCoeff n = 0 := by
  refine ⟨by simpa using etaCoeff_apply 0, by simpa using etaCoeff_apply 1,
    by simpa using etaCoeff_apply (-1), fun n hn h0 h1 h2 => etaCoeff_eq_zero fun k hk => ?_⟩
  by_cases h3 : 11 ≤ (6 * k - 1).natAbs
  · have := Nat.pow_le_pow_left h3 2
    omega
  · have h4 : k = 0 ∨ k = 1 ∨ k = -1 := by omega
    rcases h4 with rfl | rfl | rfl
    · exact h0 (by simpa using hk.symm)
    · exact h1 (by simpa using hk.symm)
    · exact h2 (by simpa using hk.symm)

/-- `F''` of `η(24τ)` is that of `q - q^25 - q^49`, up to `1/10`. -/
lemma eta_second_deriv (x : ℝ) {t : ℝ} (ht : 1 / 25 ≤ t) :
    ‖iteratedDeriv 2 (vertIntegrand (3 / 2) (fun τ => ModularForm.eta (24 * τ)) 1 x) t -
      (iteratedDeriv 2 (vertIntegrand (3 / 2)
          (fun τ => exp (2 * Real.pi * I * (0 + 1 : ℕ) * τ)) 1 x) t -
        iteratedDeriv 2 (vertIntegrand (3 / 2)
          (fun τ => exp (2 * Real.pi * I * (24 + 1 : ℕ) * τ)) 1 x) t -
        iteratedDeriv 2 (vertIntegrand (3 / 2)
          (fun τ => exp (2 * Real.pi * I * (48 + 1 : ℕ) * τ)) 1 x) t)‖ ≤ 0.1 := by
  have ht0 : 0 < t := by linarith
  obtain ⟨c0, c1, c2, c3⟩ := etaCoeff_small
  have h1 := eta_isQSeries.split {0, 24, 48}
  set g' : ℂ → ℂ := fun τ => ModularForm.eta (24 * τ) - ∑ n ∈ ({0, 24, 48} : Finset ℕ),
    etaCoeff n * exp (2 * Real.pi * I * (n + 1 : ℕ) * τ) with hg'
  have h2 : (fun τ => ModularForm.eta (24 * τ)) = fun τ =>
      1 * exp (2 * Real.pi * I * (0 + 1 : ℕ) * τ) +
        ((-1) * exp (2 * Real.pi * I * (24 + 1 : ℕ) * τ) +
          ((-1) * exp (2 * Real.pi * I * (48 + 1 : ℕ) * τ) + g' τ)) := by
    funext τ
    rw [hg']
    simp only
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, c0, c1, c2]
    ring
  have hd := h1.holo
  rw [h2, iteratedDeriv_vert_add _ (by fun_prop) (by fun_prop) 1 x ht0 zero_le_one,
    iteratedDeriv_vert_add _ (by fun_prop) (by fun_prop) (-1) x ht0 zero_le_one,
    iteratedDeriv_vert_add _ (by fun_prop) hd (-1) x ht0 zero_le_one]
  have h3 := norm_second_deriv_le (k := 3 / 2) (by norm_num) hd h1 x ht0 zero_le_one
  have h4 := absSecond_far h1 (fun n => by
      by_cases hn : n ∈ ({0, 24, 48} : Finset ℕ)
      · simp [hn]
      · simpa [hn] using norm_etaCoeff_le n) (fun n hn => by
      by_cases hn' : n ∈ ({0, 24, 48} : Finset ℕ)
      · simp only [hn', ite_true]
      · simp only [hn', ite_false]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn'
        exact c3 n hn hn'.1 hn'.2.1 hn'.2.2) ht
    (r := ‖(x : ℂ) + ((t + 1 : ℝ) : ℂ) * I‖) (by
      have := (norm_vert x (t + 1)).1; linarith)
  refine le_trans (le_of_eq ?_) (h3.trans h4)
  congr 1
  simp only [map_neg, map_one]
  ring

/-- **Beyond Proposition 4.11: for a whole cusp form the size of `F''` can be larger off the axis.**
For the shadow `g(τ) = η(24τ)`, `k = 3/2` and `y = 1` one has `|F''(t)| ≤ 45` on the axis for all
`t ≥ 1/25`, and `|F''(1/25)| ≥ 88` on the path `x + it` with `x = 1/48`. So on `[1/25, Y]` the
constant `‖F''‖_∞` in the error bound of the trapezoidal rule is smaller on the axis, and
`second_deriv_axis_larger_eventually` does not hold for all `t`. -/
theorem second_deriv_axis_smaller :
    (∀ t : ℝ, 1 / 25 ≤ t → ‖iteratedDeriv 2 (vertIntegrand (3 / 2)
      (fun τ => ModularForm.eta (24 * τ)) 1 0) t‖ ≤ 45) ∧
    88 ≤ ‖iteratedDeriv 2 (vertIntegrand (3 / 2)
      (fun τ => ModularForm.eta (24 * τ)) 1 (1 / 48)) (1 / 25)‖ := by
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  have hπ0 := Real.pi_pos
  obtain ⟨q1, q2⟩ := q_bounds
  set q := Real.exp (-(2 * Real.pi / 25)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hpow : ∀ N : ℕ, q ^ N = Real.exp (-(2 * Real.pi * N * (1 / 25))) := fun N => by
    rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  constructor
  · intro t ht
    have ht0 : 0 < t := by linarith
    have hr : 0 < t + 1 := by linarith
    -- the three terms on the axis
    set v : ℝ := (t + 1)⁻¹ with hv
    have hv0 : 0 < v := inv_pos.2 hr
    have hv1 : v ≤ 25 / 26 := by
      rw [hv, inv_le_comm₀ hr (by norm_num)]; norm_num; linarith
    set W : ℂ := (((0 : ℝ) : ℂ) + ((t + 1 : ℝ) : ℂ) * I) ^ (-((3 / 2 : ℝ) : ℂ)) with hW
    have hWn : ‖W‖ ≤ 0.943 := by
      have e1 : ‖((0 : ℝ) : ℂ) + ((t + 1 : ℝ) : ℂ) * I‖ = t + 1 := by
        rw [ofReal_zero, zero_add, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
      rw [hW, ← ofReal_neg, norm_cpow_real, e1]
      have e2 : 0 ≤ (t + 1) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hr.le _
      refine (pow_le_pow_iff_left₀ e2 (by norm_num) two_ne_zero).1 ?_
      have e3 : ((t + 1) ^ (-(3 / 2) : ℝ)) ^ 2 = v ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, hv, inv_pow, ← Real.rpow_natCast (t + 1) 3,
          ← Real.rpow_neg hr.le]
        congr 1; norm_num
      rw [e3]
      exact (pow_le_pow_left₀ hv0.le hv1 3).trans (by norm_num)
    set P : ℕ → ℝ := fun n => Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * t)) *
      ((2 * Real.pi * (n + 1 : ℕ)) ^ 2 + 3 * (2 * Real.pi * (n + 1 : ℕ)) * v + 15 / 4 * v ^ 2)
      with hP
    have hterm : ∀ n : ℕ, iteratedDeriv 2 (vertIntegrand (3 / 2)
        (fun τ => exp (2 * Real.pi * I * (n + 1 : ℕ) * τ)) 1 0) t = W * (P n : ℂ) := fun n => by
      have e1 : I / (((0 : ℝ) : ℂ) + ((t + 1 : ℝ) : ℂ) * I) = (v : ℂ) := by
        have : ((t + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        rw [hv, ofReal_zero, zero_add, ofReal_inv]
        field_simp
      rw [second_deriv_term _ n 0 ht0 zero_le_one, e1, ← hW, hP]
      push_cast
      simp only [mul_zero, zero_mul, exp_zero, one_mul]
      ring
    have hP0 : ∀ n, 0 ≤ P n := fun n => by positivity
    have hexp : ∀ N : ℕ, Real.exp (-(2 * Real.pi * N * t)) ≤ q ^ N := fun N => by
      rw [hpow, Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    have hPle : ∀ n, P n ≤ q ^ (n + 1) * ((2 * Real.pi * (n + 1 : ℕ)) ^ 2 +
        3 * (2 * Real.pi * (n + 1 : ℕ)) * (25 / 26) + 15 / 4 * (25 / 26) ^ 2) := fun n => by
      have := hexp (n + 1)
      simp only [hP]
      gcongr
    have hP1 : P 0 ≤ 47.51 := by
      refine (hPle 0).trans ?_
      calc _ ≤ (0.77778 : ℝ) ^ (0 + 1) * ((2 * 3.141593 * (0 + 1 : ℕ)) ^ 2 +
            3 * (2 * 3.141593 * (0 + 1 : ℕ)) * (25 / 26) + 15 / 4 * (25 / 26) ^ 2) := by gcongr
        _ ≤ _ := by norm_num
    have hP2 : P 24 + P 48 ≤ 47.51 := by
      refine (add_le_add (hPle 24) (hPle 48)).trans ?_
      calc _ ≤ (0.77778 : ℝ) ^ (24 + 1) * ((2 * 3.141593 * (24 + 1 : ℕ)) ^ 2 +
            3 * (2 * 3.141593 * (24 + 1 : ℕ)) * (25 / 26) + 15 / 4 * (25 / 26) ^ 2) +
            (0.77778 : ℝ) ^ (48 + 1) * ((2 * 3.141593 * (48 + 1 : ℕ)) ^ 2 +
            3 * (2 * 3.141593 * (48 + 1 : ℕ)) * (25 / 26) + 15 / 4 * (25 / 26) ^ 2) := by gcongr
        _ ≤ _ := by norm_num
    have h1 := eta_second_deriv 0 ht
    rw [hterm 0, hterm 24, hterm 48] at h1
    have h2 : W * (P 0 : ℂ) - W * (P 24 : ℂ) - W * (P 48 : ℂ) =
        W * ((P 0 - (P 24 + P 48) : ℝ) : ℂ) := by push_cast; ring
    rw [h2] at h1
    have h3 : ‖W * ((P 0 - (P 24 + P 48) : ℝ) : ℂ)‖ ≤ 0.943 * 47.51 := by
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      refine mul_le_mul hWn (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (by norm_num) <;>
      linarith [hP0 0, hP0 24, hP0 48]
    have h4 := norm_le_norm_add_norm_sub' (iteratedDeriv 2 (vertIntegrand (3 / 2)
      (fun τ => ModularForm.eta (24 * τ)) 1 0) t) (W * ((P 0 - (P 24 + P 48) : ℝ) : ℂ))
    refine h4.trans ((add_le_add h3 h1).trans (by norm_num))
  · -- the three terms at `x = 1/48`
    set z : ℂ := ((1 / 48 : ℝ) : ℂ) + ((1 / 25 + 1 : ℝ) : ℂ) * I with hz
    set W : ℂ := z ^ (-((3 / 2 : ℝ) : ℂ)) with hW
    set w : ℂ := I / z with hw
    have hz0 : z ≠ 0 := fun h => by
      have := congrArg re h
      simp [hz] at this
    have hWn : 0.9424 ≤ ‖W‖ := by
      rw [hW, ← ofReal_neg, norm_cpow_real]
      have e1 : ‖z‖ ^ 2 = 1558129 / 1440000 := by
        rw [hz, norm_add_mul_I, Real.sq_sqrt (by positivity)]; norm_num
      have e2 : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have e3 : 0 ≤ ‖z‖ ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg e2.le _
      refine (pow_le_pow_iff_left₀ (by norm_num) e3 (four_ne_zero)).1 ?_
      have e4 : (‖z‖ ^ (-(3 / 2) : ℝ)) ^ 4 = ((‖z‖ ^ 2) ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul e2.le, ← pow_mul,
          ← Real.rpow_natCast ‖z‖ (2 * 3), ← Real.rpow_neg e2.le]
        congr 1; norm_num
      rw [e4, e1]; norm_num
    have hwe : w = ((1497600 / 1558129 : ℝ) : ℂ) + ((30000 / 1558129 : ℝ) : ℂ) * I := by
      rw [hw, div_eq_iff hz0, hz]
      apply Complex.ext <;>
      simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im] <;> norm_num
    set Q : ℕ → ℂ := fun n => (q ^ (n + 1) : ℝ) * ((2 * Real.pi * (n + 1 : ℕ)) ^ 2 +
      3 * (2 * Real.pi * (n + 1 : ℕ)) * w + 15 / 4 * w ^ 2) with hQ
    have hterm : ∀ n : ℕ, iteratedDeriv 2 (vertIntegrand (3 / 2)
        (fun τ => exp (2 * Real.pi * I * (n + 1 : ℕ) * τ)) 1 (1 / 48)) (1 / 25) =
        exp ((2 * Real.pi * (n + 1 : ℕ) * (1 / 48) : ℝ) * I) * (W * Q n) := fun n => by
      rw [second_deriv_term _ n (1 / 48) (by norm_num) zero_le_one, ← hz, ← hW, ← hw]
      simp only [hQ]
      rw [hpow]
      push_cast
      ring
    set u : ℂ := exp ((2 * Real.pi * (0 + 1 : ℕ) * (1 / 48) : ℝ) * I) with hu
    have hu1 : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
    have hu24 : exp ((2 * Real.pi * (24 + 1 : ℕ) * (1 / 48) : ℝ) * I) = -u := by
      rw [hu, ← mul_neg_one, ← exp_pi_mul_I, ← exp_add]
      congr 1; push_cast; ring
    have hu48 : exp ((2 * Real.pi * (48 + 1 : ℕ) * (1 / 48) : ℝ) * I) = u := by
      rw [hu, ← mul_one (exp ((2 * Real.pi * (0 + 1 : ℕ) * (1 / 48) : ℝ) * I)),
        ← exp_two_pi_mul_I, ← exp_add]
      congr 1; push_cast; ring
    have hQre : ∀ n : ℕ, (Q n).re = q ^ (n + 1) * ((2 * Real.pi * (n + 1 : ℕ)) ^ 2 +
        3 * (2 * Real.pi * (n + 1 : ℕ)) * (1497600 / 1558129) +
          15 / 4 * ((1497600 / 1558129) ^ 2 - (30000 / 1558129) ^ 2)) := fun n => by
      have e1 : (2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 +
          3 * (2 * Real.pi * ((n + 1 : ℕ) : ℂ)) * w + 15 / 4 * w ^ 2 =
          (((2 * Real.pi * (n + 1 : ℕ)) ^ 2 + 3 * (2 * Real.pi * (n + 1 : ℕ)) *
            (1497600 / 1558129) + 15 / 4 * ((1497600 / 1558129) ^ 2 -
              (30000 / 1558129) ^ 2) : ℝ) : ℂ) + ((3 * (2 * Real.pi * (n + 1 : ℕ)) *
            (30000 / 1558129) + 15 / 4 * (2 * (1497600 / 1558129) *
              (30000 / 1558129)) : ℝ) : ℂ) * I := by
        rw [hwe]
        push_cast
        linear_combination (15 / 4 * (30000 / 1558129) ^ 2 : ℂ) * I_mul_I
      rw [hQ]
      simp only
      rw [e1, re_ofReal_mul, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    have hQ0 : 47.488 ≤ (Q 0).re := by
      rw [hQre]
      refine le_trans (b := (0.77776 : ℝ) ^ (0 + 1) * ((2 * 3.141592 * (0 + 1 : ℕ)) ^ 2 +
        3 * (2 * 3.141592 * (0 + 1 : ℕ)) * (1497600 / 1558129) +
          15 / 4 * ((1497600 / 1558129) ^ 2 - (30000 / 1558129) ^ 2))) (by norm_num) ?_
      have : (0 : ℝ) ≤ (1497600 / 1558129) ^ 2 - (30000 / 1558129) ^ 2 := by norm_num
      gcongr
    have hQ24 : 46.91 ≤ (Q 24).re := by
      rw [hQre]
      refine le_trans (b := (0.77776 : ℝ) ^ (24 + 1) * ((2 * 3.141592 * (24 + 1 : ℕ)) ^ 2 +
        3 * (2 * 3.141592 * (24 + 1 : ℕ)) * (1497600 / 1558129) +
          15 / 4 * ((1497600 / 1558129) ^ 2 - (30000 / 1558129) ^ 2))) (by norm_num) ?_
      have : (0 : ℝ) ≤ (1497600 / 1558129) ^ 2 - (30000 / 1558129) ^ 2 := by norm_num
      gcongr
    have hQ48 : (Q 48).re ≤ 0.44 := by
      rw [hQre]
      refine le_trans (b := (0.77778 : ℝ) ^ (48 + 1) * ((2 * 3.141593 * (48 + 1 : ℕ)) ^ 2 +
        3 * (2 * 3.141593 * (48 + 1 : ℕ)) * (1497600 / 1558129) +
          15 / 4 * ((1497600 / 1558129) ^ 2 - (30000 / 1558129) ^ 2))) ?_ (by norm_num)
      have : (0 : ℝ) ≤ (1497600 / 1558129) ^ 2 - (30000 / 1558129) ^ 2 := by norm_num
      gcongr
    have h1 := eta_second_deriv (1 / 48) (t := 1 / 25) le_rfl
    rw [hterm 0, hterm 24, hterm 48, hu24, hu48, ← hu] at h1
    have h2 : u * (W * Q 0) - -u * (W * Q 24) - u * (W * Q 48) =
        u * (W * (Q 0 + Q 24 - Q 48)) := by ring
    rw [h2] at h1
    have h3 : 0.9424 * 93.958 ≤ ‖u * (W * (Q 0 + Q 24 - Q 48))‖ := by
      rw [norm_mul, hu1, one_mul, norm_mul]
      refine mul_le_mul hWn ?_ (by norm_num) (norm_nonneg _)
      refine le_trans ?_ (re_le_norm _)
      rw [sub_re, add_re]
      linarith
    have h4 := norm_le_norm_add_norm_sub (iteratedDeriv 2 (vertIntegrand (3 / 2)
      (fun τ => ModularForm.eta (24 * τ)) 1 (1 / 48)) (1 / 25)) (u * (W * (Q 0 + Q 24 - Q 48)))
    norm_num at h1 h3 h4 ⊢
    linarith

end ContextShadow
