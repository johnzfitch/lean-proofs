/-
"Three Models, One Forcing", Remarks 3.6, 3.8 and 4.11: the real parts of the arguments of the Gamma
function on the unitary axis, the pole of the `c`-function at `ξ = 0`, and the decimals.

For `|c(1/2+iξ,3/2)|` the closed form is `|c|² = π / (ξ tanh 2πξ)`. The bounds come from bounds for
`e^π`. The values agree with the third column of the table in Remark 3.8, except for the last digit
at `ξ = 1/4`.
-/
import ThreeModels.CFunction
import ThreeModels.EichlerSymbol
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace ThreeModels

open Complex Set Filter Topology

/-! ### Remark 3.6 -/

/-- **Remark 3.6**: for `k = m/2` the real parts of `1/2 ± k/2 + iξ` are in `½ℤ` when `k` is an
integer, and in `¼ + ½ℤ` when it is not. -/
theorem gamma_args (m : ℤ) (ξ : ℝ) :
    (Even m → (∃ j : ℤ, (1 / 2 + ((m / 2 : ℝ) : ℂ) / 2 + ξ * I : ℂ).re = j / 2) ∧
      ∃ j : ℤ, (1 / 2 - ((m / 2 : ℝ) : ℂ) / 2 + ξ * I : ℂ).re = j / 2) ∧
    (Odd m → (∃ j : ℤ, (1 / 2 + ((m / 2 : ℝ) : ℂ) / 2 + ξ * I : ℂ).re = 1 / 4 + j / 2) ∧
      ∃ j : ℤ, (1 / 2 - ((m / 2 : ℝ) : ℂ) / 2 + ξ * I : ℂ).re = 1 / 4 + j / 2) := by
  have h1 : (1 / 2 + ((m / 2 : ℝ) : ℂ) / 2 + ξ * I : ℂ).re = 1 / 2 + m / 4 := by
    rw [show (1 / 2 + ((m / 2 : ℝ) : ℂ) / 2 + ξ * I : ℂ) =
      ((1 / 2 + m / 4 : ℝ) : ℂ) + ξ * I by push_cast; ring]
    simp
  have h2 : (1 / 2 - ((m / 2 : ℝ) : ℂ) / 2 + ξ * I : ℂ).re = 1 / 2 - m / 4 := by
    rw [show (1 / 2 - ((m / 2 : ℝ) : ℂ) / 2 + ξ * I : ℂ) =
      ((1 / 2 - m / 4 : ℝ) : ℂ) + ξ * I by push_cast; ring]
    simp
  rw [h1, h2]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨1 + j, by push_cast; ring⟩, ⟨1 - j, by push_cast; ring⟩⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨1 + j, by push_cast; ring⟩, ⟨-j, by push_cast; ring⟩⟩

/-! ### Remark 3.8, the pole -/

/-- **Remark 3.8, the pole at `ξ = 0`**: `c(s,3/2)` has a simple pole at `s = 1/2`, with the residue
`-1/√2`. -/
theorem residue_cStd : Tendsto (fun s : ℂ => (s - 1 / 2) * cStd s (3 / 2)) (𝓝[≠] (1 / 2))
    (𝓝 (-(1 / √2 : ℝ))) := by
  have g0 : Tendsto (fun s : ℂ => (2 * s - 1) * Gamma (2 * s - 1)) (𝓝[≠] (1 / 2)) (𝓝 1) := by
    refine tendsto_self_mul_Gamma_nhds_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h : ContinuousAt (fun s : ℂ => 2 * s - 1) (1 / 2) := by fun_prop
      have h1 := h.tendsto
      norm_num at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs h
      exact hs (by
        have h : 2 * s - 1 = 0 := h
        change s = 1 / 2
        linear_combination h / 2)
  have hG : ∀ a : ℂ, (∀ n : ℕ, a ≠ -n) → ∀ b : ℂ, 1 / 2 + b = a →
      Tendsto (fun s : ℂ => Gamma (s + b)) (𝓝[≠] (1 / 2)) (𝓝 (Gamma a)) := by
    intro a ha b hb
    have h1 : ContinuousAt (fun s : ℂ => Gamma (s + b)) (1 / 2) := by
      refine ContinuousAt.comp (g := Gamma) (f := fun s => s + b) ?_ (by fun_prop)
      rw [hb]; exact (differentiableAt_Gamma _ ha).continuousAt
    have h2 := h1.tendsto
    rw [hb] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have n1 : ∀ n : ℕ, (5 / 4 : ℂ) ≠ -n := fun n h => by
    have := congrArg re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (by norm_num : (0 : ℝ) < 5 / 4)]
  have n2 : ∀ n : ℕ, (-1 / 4 : ℂ) ≠ -n := fun n h => by
    have h3 : ((4 * n : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by push_cast; linear_combination 4 * h
    have h4 : 4 * n = 1 := Nat.cast_injective h3
    omega
  have g1 := hG _ n1 (3 / 4) (by norm_num)
  have g2 := hG _ n2 (-(3 / 4)) (by norm_num)
  have hprod : Gamma (5 / 4 : ℂ) * Gamma (-1 / 4) = -(Real.pi * (√2 : ℝ)) := by
    have e1 : Gamma (5 / 4 : ℂ) = 1 / 4 * Gamma (1 / 4) := by
      rw [← Gamma_add_one _ (by norm_num)]; norm_num
    have e2 : Gamma (3 / 4 : ℂ) = -1 / 4 * Gamma (-1 / 4) := by
      rw [← Gamma_add_one _ (by norm_num)]; norm_num
    have e3 := Gamma_mul_Gamma_one_sub (1 / 4 : ℂ)
    have e4 : sin (Real.pi * (1 / 4) : ℂ) = ((√2 / 2 : ℝ) : ℂ) := by
      rw [← Real.sin_pi_div_four, ofReal_sin]; congr 1; push_cast; ring
    have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
    rw [e4, show (1 - 1 / 4 : ℂ) = 3 / 4 by norm_num, e2] at e3
    rw [e1]
    push_cast at e3 ⊢
    field_simp at e3 ⊢
    linear_combination -(((√2 : ℝ) : ℂ) / 2) * e3 - (Gamma (1 / 4) * Gamma (-(1 / 4)) / 2) * h2
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  have g3 : Tendsto (fun s : ℂ => (2 : ℂ) ^ (2 - 2 * s)) (𝓝[≠] (1 / 2)) (𝓝 2) := by
    have h : ContinuousAt (fun s : ℂ => (2 : ℂ) ^ (2 - 2 * s)) (1 / 2) :=
      ContinuousAt.const_cpow (by fun_prop) (Or.inl two_ne_zero)
    have h1 := h.tendsto
    rw [show (2 - 2 * (1 / 2) : ℂ) = 1 by norm_num, cpow_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have key := (((g3.const_mul (Real.pi / 2 : ℂ)).mul g0).div (g1.mul g2)
    (by rw [hprod]; exact neg_ne_zero.2 (mul_ne_zero hp h2)))
  rw [hprod] at key
  have e : (Real.pi / 2 * 2 * 1 / -(Real.pi * (√2 : ℝ)) : ℂ) = -(1 / √2 : ℝ) := by
    push_cast; field_simp
  rw [e] at key
  refine key.congr fun s => ?_
  simp only [Pi.div_apply]
  rw [cStd, show s + ((3 / 2 : ℝ) : ℂ) / 2 = s + 3 / 4 by push_cast; ring,
    show s - ((3 / 2 : ℝ) : ℂ) / 2 = s + -(3 / 4) by push_cast; ring]
  ring

/-! ### Remark 3.8, the decimals of `|c|` -/

/-- `|c(1/2+iξ,3/2)|² = π (e^{4πξ}+1) / (ξ (e^{4πξ}-1))`. -/
lemma normSq_exp {ξ : ℝ} (hξ : 0 < ξ) : ‖cStd (1 / 2 + ξ * I) (3 / 2)‖ ^ 2 *
    (ξ * (Real.exp (4 * Real.pi * ξ) - 1)) = Real.pi * (Real.exp (4 * Real.pi * ξ) + 1) := by
  have h := density_half hξ.ne' 1
  rw [show (((1 : ℤ) : ℝ) + 1 / 2) = 3 / 2 by norm_num] at h
  have hx : 0 < 2 * Real.pi * ξ := by have := Real.pi_pos; positivity
  have h1 : Real.tanh (2 * Real.pi * ξ) * (Real.exp (4 * Real.pi * ξ) + 1) =
      Real.exp (4 * Real.pi * ξ) - 1 := by
    have e : Real.exp (4 * Real.pi * ξ) = Real.exp (2 * Real.pi * ξ) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hE := Real.exp_pos (2 * Real.pi * ξ)
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, e]
    field_simp
  have ht : 0 < Real.tanh (2 * Real.pi * ξ) := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos _)
  have h0 : ‖cStd (1 / 2 + ξ * I) (3 / 2)‖ ^ 2 ≠ 0 := fun h0 => by
    rw [h0, div_zero, mul_zero] at h
    exact (mul_pos hξ ht).ne h
  have h2 : ‖cStd (1 / 2 + ξ * I) (3 / 2)‖ ^ 2 * (ξ * Real.tanh (2 * Real.pi * ξ)) = Real.pi := by
    rw [← h, mul_left_comm, mul_one_div_cancel h0, mul_one]
  rw [← h1]
  linear_combination (Real.exp (4 * Real.pi * ξ) + 1) * h2

/-- `e^π = 23.140692…`. -/
lemma exp_pi_bounds : 23.1406923 < Real.exp Real.pi ∧ Real.exp Real.pi < 23.1406930 := by
  have e3 : Real.exp Real.pi = Real.exp 1 ^ 3 * Real.exp (Real.pi - 3) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have a1 : (20.0855369 : ℝ) < Real.exp 1 ^ 3 :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3)
  have a2 : Real.exp 1 ^ 3 < 20.0855370 :=
    lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3) (by norm_num)
  have b1 : (1.15210724 : ℝ) < Real.exp (Real.pi - 3) := by
    have h1 := Real.sum_le_exp_of_nonneg (x := 0.1415926535) (by norm_num) 7
    have h2 : Real.exp 0.1415926535 ≤ Real.exp (Real.pi - 3) := Real.exp_le_exp.2 (by linarith)
    refine lt_of_lt_of_le ?_ (h1.trans h2)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have b2 : Real.exp (Real.pi - 3) < 1.15210725 := by
    have h1 := Real.exp_bound' (x := 0.1415926536) (by norm_num) (by norm_num) (n := 7)
      (by norm_num)
    have h2 : Real.exp (Real.pi - 3) ≤ Real.exp 0.1415926536 := Real.exp_le_exp.2 (by linarith)
    refine lt_of_le_of_lt (h2.trans h1) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [e3]
  constructor
  · calc (23.1406923 : ℝ) < 20.0855369 * 1.15210724 := by norm_num
      _ ≤ _ := by gcongr
  · calc _ ≤ (20.0855370 : ℝ) * 1.15210725 := by gcongr
      _ < _ := by norm_num

/-- Bounds for `|c(1/2+iξ,3/2)|` from bounds for `e^{4πξ}`. -/
lemma norm_cStd_bounds {ξ a b L U : ℝ} (hξ : 0 < ξ) (hb : 0 ≤ b) (hL : 1 < L)
    (h1 : L ≤ Real.exp (4 * Real.pi * ξ)) (h2 : Real.exp (4 * Real.pi * ξ) ≤ U)
    (h3 : a ^ 2 * ξ * (U - 1) < 3.14159265358979 * (U + 1))
    (h4 : 3.14159265358980 * (L + 1) < b ^ 2 * ξ * (L - 1)) :
    a < ‖cStd (1 / 2 + ξ * I) (3 / 2)‖ ∧ ‖cStd (1 / 2 + ξ * I) (3 / 2)‖ < b := by
  have h := normSq_exp hξ
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  set E := Real.exp (4 * Real.pi * ξ)
  set N := ‖cStd (1 / 2 + ξ * I) (3 / 2)‖
  have hE : 0 < ξ * (E - 1) := mul_pos hξ (by linarith)
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (lt_of_mul_lt_mul_right ?_ hE.le)
    rw [h]
    have h5 : 3.14159265358979 * (E + 1) ≤ Real.pi * (E + 1) := by gcongr; linarith
    rcases le_or_gt (a ^ 2 * ξ) 3.14159265358979 with h6 | h6
    · nlinarith
    · nlinarith
  · refine lt_of_pow_lt_pow_left₀ 2 hb (lt_of_mul_lt_mul_right ?_ hE.le)
    rw [h]
    have h5 : Real.pi * (E + 1) ≤ 3.14159265358980 * (E + 1) := by gcongr; linarith
    have h6 : 3.14159265358980 < b ^ 2 * ξ := by
      by_contra h7
      nlinarith [not_lt.1 h7]
    nlinarith

/-- **Remark 3.8, the values of `|c(1/2+iξ,3/2)|`** at `ξ = 1/4, 1/2, 1, 2`. The first is smaller
than `3.701555`, so to five decimals it is `3.70155`. The rounded real and imaginary parts would
give `3.70156`. -/
theorem norm_cStd_values :
    (3.7015548 < ‖cStd (1 / 2 + ((1 / 4 : ℝ) : ℂ) * I) (3 / 2)‖ ∧
      ‖cStd (1 / 2 + ((1 / 4 : ℝ) : ℂ) * I) (3 / 2)‖ < 3.7015550) ∧
    (2.511313 < ‖cStd (1 / 2 + ((1 / 2 : ℝ) : ℂ) * I) (3 / 2)‖ ∧
      ‖cStd (1 / 2 + ((1 / 2 : ℝ) : ℂ) * I) (3 / 2)‖ < 2.511314) ∧
    (1.772459 < ‖cStd (1 / 2 + ((1 : ℝ) : ℂ) * I) (3 / 2)‖ ∧
      ‖cStd (1 / 2 + ((1 : ℝ) : ℂ) * I) (3 / 2)‖ < 1.772461) ∧
    (1.253314 < ‖cStd (1 / 2 + ((2 : ℝ) : ℂ) * I) (3 / 2)‖ ∧
      ‖cStd (1 / 2 + ((2 : ℝ) : ℂ) * I) (3 / 2)‖ < 1.253315) := by
  obtain ⟨h1, h2⟩ := exp_pi_bounds
  have e : ∀ n : ℕ, 23.1406923 ^ n ≤ Real.exp Real.pi ^ n ∧
      Real.exp Real.pi ^ n ≤ 23.1406930 ^ n := fun n =>
    ⟨pow_le_pow_left₀ (by norm_num) h1.le n, pow_le_pow_left₀ (Real.exp_pos _).le h2.le n⟩
  have q : ∀ (n : ℕ) (ξ : ℝ), 4 * ξ = n →
      Real.exp (4 * Real.pi * ξ) = Real.exp Real.pi ^ n := fun n ξ h => by
    rw [← Real.exp_nat_mul, ← h]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact norm_cStd_bounds (L := 23.1406923 ^ 1) (U := 23.1406930 ^ 1) (by norm_num) (by norm_num)
      (by norm_num) (by rw [q 1 _ (by norm_num)]; exact (e 1).1)
      (by rw [q 1 _ (by norm_num)]; exact (e 1).2) (by norm_num) (by norm_num)
  · exact norm_cStd_bounds (L := 23.1406923 ^ 2) (U := 23.1406930 ^ 2) (by norm_num) (by norm_num)
      (by norm_num) (by rw [q 2 _ (by norm_num)]; exact (e 2).1)
      (by rw [q 2 _ (by norm_num)]; exact (e 2).2) (by norm_num) (by norm_num)
  · exact norm_cStd_bounds (L := 23.1406923 ^ 4) (U := 23.1406930 ^ 4) (by norm_num) (by norm_num)
      (by norm_num) (by rw [q 4 _ (by norm_num)]; exact (e 4).1)
      (by rw [q 4 _ (by norm_num)]; exact (e 4).2) (by norm_num) (by norm_num)
  · exact norm_cStd_bounds (L := 23.1406923 ^ 8) (U := 23.1406930 ^ 8) (by norm_num) (by norm_num)
      (by norm_num) (by rw [q 8 _ (by norm_num)]; exact (e 8).1)
      (by rw [q 8 _ (by norm_num)]; exact (e 8).2) (by norm_num) (by norm_num)

/-! ### Remark 4.11 -/

/-- **Remark 4.11**: `σ(3/2,n) = (1+i)/(2√n)`, and the four decimals of the table: `1/2`, `0.35355`,
`0.28868` and `1/4` for `n = 1, 2, 3, 4`. -/
theorem sigma_values : (∀ n : ℝ, 0 < n → sigma (3 / 2) n = ((1 / (2 * √n) : ℝ) : ℂ) * (1 + I)) ∧
    1 / (2 * √1) = 1 / 2 ∧ |1 / (2 * √2) - 0.35355| < 0.000005 ∧
    |1 / (2 * √3) - 0.28868| < 0.000005 ∧ 1 / (2 * √4) = 1 / 4 := by
  have bd : ∀ n a b : ℝ, 0 < n → 0 < a → 0 < b → 4 * n * a ^ 2 < 1 → 1 < 4 * n * b ^ 2 →
      a < 1 / (2 * √n) ∧ 1 / (2 * √n) < b := by
    intro n a b hn ha hb h1 h2
    have hs := Real.sqrt_pos.2 hn
    have hq := Real.sq_sqrt hn.le
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
      calc _ = 4 * √n ^ 2 * a ^ 2 := by ring
        _ < _ := by rw [hq]; linarith
    · rw [div_lt_iff₀ (by positivity)]
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      calc _ < 4 * √n ^ 2 * b ^ 2 := by rw [hq]; linarith
        _ = _ := by ring
  refine ⟨fun n hn => ?_, by norm_num, ?_, ?_, ?_⟩
  · have h1 : exp (Real.pi / 4 * I) = ((√2 / 2 : ℝ) : ℂ) * (1 + I) := by
      rw [show (Real.pi / 4 * I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
        ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    have h2 : (√2 / 2 / √(2 * n) : ℝ) = 1 / (2 * √n) := by
      rw [Real.sqrt_mul zero_le_two]
      have := (Real.sqrt_pos.2 two_pos).ne'
      field_simp
    rw [(sigma_three_halves hn).2, h1, ← h2]
    push_cast; ring
  · obtain ⟨h1, h2⟩ := bd 2 0.353553 0.353554 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    rw [abs_lt]; constructor <;> linarith
  · obtain ⟨h1, h2⟩ := bd 3 0.288675 0.288676 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    rw [abs_lt]; constructor <;> linarith
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num

end ThreeModels
