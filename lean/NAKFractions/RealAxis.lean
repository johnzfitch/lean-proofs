/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Theorem 5.1, last claim: on the
real axis the convergents `A_n(ξ)` of the A-side fraction, with the value `∞` at the poles, have no
finite limit.

The paper bounds the polynomials `P_n(ξ)` through their generating function. Here the bound
`n p_n² = O(1)` for the normalized solutions of the recurrence comes from the quadratic form
`F_n = b_n (p_n² + p_{n-1}²) - ξ p_n p_{n-1} - p_{n-1}²/2`, which changes by a factor `1 + O(1/n²)`
in one step. It holds for the denominators and for the numerators. So consecutive convergents, and
consecutive reciprocals of convergents, stay apart, and the sequence has no limit in `ℝ ∪ {∞}`.
-/
import NAKFractions.Approx
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Compactification.OnePoint.Basic

namespace NAKFractions

open Finset Filter Topology

/-- `β_n = n(2n+1)/8`, the coefficients of the A-side fraction. -/
noncomputable def betaA (n : ℕ) : ℝ := n * (2 * n + 1) / 8

lemma betaA_pos (n : ℕ) : 0 < betaA (n + 1) := by rw [betaA]; positivity

/-! ### Bounds for the square roots of the coefficients -/

lemma sqrt_betaA_le (n : ℕ) : √(betaA (n + 1)) ≤ ((n : ℝ) + 1 + 1 / 4) / 2 := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [betaA]; push_cast
  nlinarith

lemma le_sqrt_betaA (n : ℕ) :
    ((n : ℝ) + 1 + 1 / 4) / 2 - 1 / (32 * (n + 1)) ≤ √(betaA (n + 1)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [betaA]; push_cast
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 1 / (32 * ((n : ℝ) + 1)) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : 0 < 1 / (32 * ((n : ℝ) + 1)) := by positivity
  have h3 : 1 / (32 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 / 32 := by field_simp
  nlinarith

/-! ### One step of the quadratic form -/

/-- `b (v² + u²) - ξ u v - u²/2`. -/
noncomputable def energy (ξ b u v : ℝ) : ℝ := b * (v ^ 2 + u ^ 2) - ξ * u * v - u ^ 2 / 2

lemma energy_ge {ξ b u v m : ℝ} (hb : m / 2 ≤ b) (hm : 2 * (1 + |ξ|) ≤ m) :
    m / 4 * (u ^ 2 + v ^ 2) ≤ energy ξ b u v := by
  have h1 : ξ * u * v ≤ |ξ| * ((u ^ 2 + v ^ 2) / 2) := by
    calc ξ * u * v ≤ |ξ * (u * v)| := by rw [mul_assoc]; exact le_abs_self _
      _ = |ξ| * |u * v| := abs_mul _ _
      _ ≤ |ξ| * ((u ^ 2 + v ^ 2) / 2) := by
          gcongr
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]
  have h2 : m / 2 * (v ^ 2 + u ^ 2) ≤ b * (v ^ 2 + u ^ 2) := by gcongr
  have h3 : 0 ≤ (m - 2 * (1 + |ξ|)) * (u ^ 2 + v ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  rw [energy]
  nlinarith [sq_nonneg v]

lemma energy_step {ξ b1 b2 u v w m : ℝ} (hm : 1 ≤ m) (h1 : b1 ≤ (m + 1 / 4) / 2)
    (h1' : (m + 1 / 4) / 2 - 1 / (32 * m) ≤ b1) (h2 : b2 ≤ (m + 5 / 4) / 2)
    (h2' : (m + 5 / 4) / 2 - 1 / (32 * m) ≤ b2) (hw : b2 * w = ξ * v - b1 * u) :
    energy ξ b2 v w - energy ξ b1 u v ≤ 2 * (1 + |ξ|) / m * (u ^ 2 + v ^ 2) := by
  have hm0 : 0 < m := by linarith
  have hε : 1 / (32 * m) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb1 : 0 ≤ b1 := by linarith
  have hb2 : m / 2 ≤ b2 := by linarith
  have hb2' : 0 < b2 := by linarith
  have hδ1 : |b2 - b1 - 1 / 2| ≤ 1 / (32 * m) := by rw [abs_le]; constructor <;> linarith
  have hδ2 : 0 ≤ b2 - b1 := by linarith
  have hδ3 : b2 - b1 ≤ 1 := by linarith
  set S := u ^ 2 + v ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have huv : |u| * |v| ≤ S / 2 := by nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
  have hξ := abs_nonneg ξ
  -- the change of the form
  have key : energy ξ b2 v w - energy ξ b1 u v =
      (b2 - b1 - 1 / 2) * (v ^ 2 + u * w) + u * (ξ * v + (b2 - b1) * u) / b2 / 2 := by
    have e : w = (ξ * v - b1 * u) / b2 := by rw [eq_div_iff hb2'.ne']; linarith
    rw [energy, energy, e]
    field_simp
    ring
  have hw' : |w| ≤ 2 * |ξ| * |v| + |u| := by
    have e1 : b2 * |w| ≤ |ξ| * |v| + b1 * |u| := by
      calc b2 * |w| = |b2 * w| := by rw [abs_mul, abs_of_pos hb2']
        _ = |ξ * v - b1 * u| := by rw [hw]
        _ ≤ |ξ * v| + |b1 * u| := abs_sub _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hb1]
    have e2 : b1 * |u| ≤ b2 * |u| := by gcongr; linarith
    have e3 : |ξ| * |v| ≤ b2 * (2 * |ξ| * |v|) := by
      have h3 : 0 ≤ |ξ| * |v| := by positivity
      have h4 := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ b2 * 2) h3
      linarith
    have e4 : b2 * |w| ≤ b2 * (2 * |ξ| * |v| + |u|) := by linarith
    exact le_of_mul_le_mul_left e4 hb2'
  have t1 : (b2 - b1 - 1 / 2) * (v ^ 2 + u * w) ≤ 1 / (32 * m) * ((1 + |ξ|) * S) := by
    have e1 : |v ^ 2 + u * w| ≤ (1 + |ξ|) * S := by
      have e2 : |u * w| ≤ |u| * (2 * |ξ| * |v| + |u|) := by rw [abs_mul]; gcongr
      have e3 : |v ^ 2 + u * w| ≤ v ^ 2 + |u * w| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_of_nonneg (sq_nonneg v)]
      have e4 := mul_le_mul_of_nonneg_left huv hξ
      have e5 : |u| * (2 * |ξ| * |v| + |u|) = 2 * (|ξ| * (|u| * |v|)) + u ^ 2 := by
        rw [← sq_abs u]; ring
      have e6 : (1 + |ξ|) * S = u ^ 2 + v ^ 2 + |ξ| * S := by rw [hS]; ring
      linarith
    calc _ ≤ |(b2 - b1 - 1 / 2) * (v ^ 2 + u * w)| := le_abs_self _
      _ = |b2 - b1 - 1 / 2| * |v ^ 2 + u * w| := abs_mul _ _
      _ ≤ _ := mul_le_mul hδ1 e1 (abs_nonneg _) (by positivity)
  have t2 : u * (ξ * v + (b2 - b1) * u) / b2 / 2 ≤ (1 + |ξ|) * S / m := by
    have e1 : u * (ξ * v + (b2 - b1) * u) ≤ (1 + |ξ|) * S := by
      have e2 : u * (ξ * v) ≤ |ξ| * (|u| * |v|) := by
        calc u * (ξ * v) ≤ |u * (ξ * v)| := le_abs_self _
          _ = _ := by rw [abs_mul, abs_mul]; ring
      have e3 : (b2 - b1) * u ^ 2 ≤ u ^ 2 := mul_le_of_le_one_left (sq_nonneg u) hδ3
      have e4 := mul_le_mul_of_nonneg_left huv hξ
      have e5 : (1 + |ξ|) * S = u ^ 2 + v ^ 2 + |ξ| * S := by rw [hS]; ring
      have e6 : 0 ≤ |ξ| * S := by positivity
      have e7 : u * (ξ * v + (b2 - b1) * u) = u * (ξ * v) + (b2 - b1) * u ^ 2 := by ring
      linarith [sq_nonneg v]
    rw [div_div, div_le_div_iff₀ (by positivity) hm0]
    have e4 : 0 ≤ (1 + |ξ|) * S := by positivity
    calc _ ≤ (1 + |ξ|) * S * m := mul_le_mul_of_nonneg_right e1 hm0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) e4
  have t3 : 1 / (32 * m) * ((1 + |ξ|) * S) ≤ (1 + |ξ|) * S / m := by
    have e4 : 0 ≤ (1 + |ξ|) * S := by positivity
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hm0]
    exact mul_le_mul_of_nonneg_left (by linarith) e4
  rw [key]
  calc _ ≤ (1 + |ξ|) * S / m + (1 + |ξ|) * S / m := by linarith
    _ = _ := by ring

/-! ### The bound for solutions of the recurrence -/

/-- A real solution of `y_{n+2} = ξ y_{n+1} - β_{n+1} y_n` satisfies
`n y_n² ≤ C β₁ ⋯ β_n` for large `n`. -/
lemma solution_bound (ξ : ℝ) {y : ℕ → ℝ}
    (hy : ∀ n, y (n + 2) = ξ * y (n + 1) - betaA (n + 1) * y n) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, n * y n ^ 2 ≤ C * ∏ i ∈ range n, betaA (i + 1) := by
  set π : ℕ → ℝ := fun n => ∏ i ∈ range n, betaA (i + 1) with hπ
  have hπ0 : ∀ n, 0 < π n := fun n => prod_pos fun i _ => betaA_pos i
  have hπs : ∀ n, π (n + 1) = π n * betaA (n + 1) := fun n => prod_range_succ _ _
  set p : ℕ → ℝ := fun n => y n / √(π n) with hp
  set b : ℕ → ℝ := fun n => √(betaA (n + 1)) with hb
  have hb0 : ∀ n, 0 < b n := fun n => Real.sqrt_pos.2 (betaA_pos n)
  have hsq : ∀ n, √(π (n + 1)) = √(π n) * b n := fun n => by
    rw [hπs, Real.sqrt_mul (hπ0 n).le]
  have hrec : ∀ n, b (n + 1) * p (n + 2) = ξ * p (n + 1) - b n * p n := by
    intro n
    have h1 := (Real.sqrt_pos.2 (hπ0 n)).ne'
    have h2 := (hb0 n).ne'
    have h3 := (hb0 (n + 1)).ne'
    have h4 : betaA (n + 1) = b n ^ 2 := (Real.sq_sqrt (betaA_pos n).le).symm
    simp only [hp]
    rw [hy, h4, hsq (n + 1), hsq n]
    field_simp
  set E : ℕ → ℝ := fun n => energy ξ (b n) (p n) (p (n + 1)) with hE
  set K : ℝ := 8 * (1 + |ξ|) with hK
  have hξ := abs_nonneg ξ
  have hK0 : 0 < K := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * K + 1)
  have hbm : ∀ n : ℕ, ((n : ℝ) + 1) / 2 ≤ b n := fun n => by
    have h1 := le_sqrt_betaA n
    have h2 : 1 / (32 * ((n : ℝ) + 1)) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [n.cast_nonneg (α := ℝ)]
    simp only [hb]; linarith
  have hge : ∀ n : ℕ, M ≤ n → ((n : ℝ) + 1) / 4 * (p n ^ 2 + p (n + 1) ^ 2) ≤ E n := by
    intro n hn
    have : (M : ℝ) ≤ n := by exact_mod_cast hn
    exact energy_ge (hbm n) (by linarith)
  -- the form times `1 + 2K/(n+1)` does not increase
  set G : ℕ → ℝ := fun n => E n * (1 + 2 * K / (n + 1)) with hG
  have hstep : ∀ n : ℕ, M ≤ n → G (n + 1) ≤ G n := by
    intro n hn
    have hnM : (M : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 := energy_step (ξ := ξ) (b1 := b n) (b2 := b (n + 1)) (u := p n) (v := p (n + 1))
      (w := p (n + 2)) (m := (n : ℝ) + 1) (by linarith) (sqrt_betaA_le n) (le_sqrt_betaA n)
      (by have := sqrt_betaA_le (n + 1); push_cast at this; linarith)
      (by
        have h2 := le_sqrt_betaA (n + 1)
        have h3 : 1 / (32 * ((n : ℝ) + 1 + 1)) ≤ 1 / (32 * ((n : ℝ) + 1)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        push_cast at h2; linarith) (hrec n)
    have h2 := hge n hn
    set m : ℝ := (n : ℝ) + 1 with hm
    have hm0 : 0 < m := by positivity
    have hS : 0 ≤ p n ^ 2 + p (n + 1) ^ 2 := by positivity
    have hE0 : 0 ≤ E n := le_trans (by positivity) h2
    have h3 : E (n + 1) ≤ E n * (1 + K / m ^ 2) := by
      have h4 : 2 * (1 + |ξ|) / m * (p n ^ 2 + p (n + 1) ^ 2) ≤ K / m ^ 2 * E n := by
        have h5 : 2 * (1 + |ξ|) / m * (p n ^ 2 + p (n + 1) ^ 2) =
            K / m ^ 2 * (m / 4 * (p n ^ 2 + p (n + 1) ^ 2)) := by
          rw [hK]; field_simp; ring
        rw [h5]
        gcongr
      have h6 : E (n + 1) - E n ≤ 2 * (1 + |ξ|) / m * (p n ^ 2 + p (n + 1) ^ 2) := h1
      linarith
    have h4 : (1 + K / m ^ 2) * (1 + 2 * K / (m + 1)) ≤ 1 + 2 * K / m := by
      have h5 : 2 * K + 2 ≤ m := by linarith
      rw [← sub_nonneg]
      have h6 : 1 + 2 * K / m - (1 + K / m ^ 2) * (1 + 2 * K / (m + 1)) =
          K * (m - 1 - 2 * K) / (m ^ 2 * (m + 1)) := by field_simp; ring
      rw [h6]
      exact div_nonneg (mul_nonneg hK0.le (by linarith)) (by positivity)
    simp only [hG]
    push_cast
    rw [← hm]
    calc E (n + 1) * (1 + 2 * K / (m + 1))
        ≤ E n * (1 + K / m ^ 2) * (1 + 2 * K / (m + 1)) := by gcongr
      _ = E n * ((1 + K / m ^ 2) * (1 + 2 * K / (m + 1))) := by ring
      _ ≤ _ := by gcongr
  have hbound : ∀ n : ℕ, M ≤ n → G n ≤ G M := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hstep n hn).trans ih
  refine ⟨4 * |G M| + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop M] with n hn
  have h1 := hge n hn
  have h2 := hbound n hn
  have hE0 : 0 ≤ E n := le_trans (by positivity) h1
  have h3 : E n ≤ G n := by
    simp only [hG]
    have : 0 ≤ 2 * K / ((n : ℝ) + 1) := by positivity
    linarith [mul_nonneg hE0 this]
  have h4 : y n ^ 2 = p n ^ 2 * π n := by
    simp only [hp]
    rw [div_pow, Real.sq_sqrt (hπ0 n).le, div_mul_cancel₀ _ (hπ0 n).ne']
  rw [h4, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hπ0 n).le
  have h5 := le_abs_self (G M)
  have h6 : (n : ℝ) * p n ^ 2 ≤ ((n : ℝ) + 1) * (p n ^ 2 + p (n + 1) ^ 2) := by
    have := n.cast_nonneg (α := ℝ)
    gcongr
    · linarith
    · nlinarith [sq_nonneg (p (n + 1))]
  linarith

/-! ### The convergents on the real axis -/

/-- The numerators `h₀⁻¹ p_n(ξ)` of the convergents of the A-side fraction at a real point. -/
noncomputable def numA (ξ : ℝ) (n : ℕ) : ℝ := num (fun _ => ξ) (fun i => -betaA (i + 1)) n

/-- The denominators `P̂_n(ξ)` of the convergents of the A-side fraction at a real point. -/
noncomputable def denA (ξ : ℝ) (n : ℕ) : ℝ := den (fun _ => ξ) (fun i => -betaA (i + 1)) n

/-- The `n`-th convergent `A_n(ξ) = h₀ p_n(ξ)/P̂_n(ξ)` at a real point, with the value `∞` at the
poles, that is at the zeros of `P̂_n`. -/
noncomputable def convA (ξ : ℝ) (n : ℕ) : OnePoint ℝ :=
  if denA ξ n = 0 then OnePoint.infty else ((1 / (2 * √2) * (numA ξ n / denA ξ n) : ℝ) : OnePoint ℝ)

lemma numA_rec (ξ : ℝ) (n : ℕ) :
    numA ξ (n + 2) = ξ * numA ξ (n + 1) - betaA (n + 1) * numA ξ n := by
  rw [numA, numA, numA, num_add_two]; ring

lemma denA_rec (ξ : ℝ) (n : ℕ) :
    denA ξ (n + 2) = ξ * denA ξ (n + 1) - betaA (n + 1) * denA ξ n := by
  rw [denA, denA, denA, den_add_two]; ring

lemma numA_denA_det (ξ : ℝ) (n : ℕ) :
    numA ξ (n + 1) * denA ξ n - numA ξ n * denA ξ (n + 1) = ∏ i ∈ range n, betaA (i + 1) := by
  rw [numA, numA, denA, denA, num_den_det, prod_neg, ← mul_assoc, card_range, ← mul_pow]
  norm_num

/-- `P̂_n(ξ)` and the numerator of `A_n(ξ)` have no common zero, so the zeros of `P̂_n` are poles of
the rational function `A_n`. -/
lemma numA_ne_zero {ξ : ℝ} {n : ℕ} (h : denA ξ n = 0) : numA ξ n ≠ 0 := fun h' => by
  have h1 := numA_denA_det ξ n
  have h2 : 0 < ∏ i ∈ range n, betaA (i + 1) := prod_pos fun i _ => betaA_pos i
  rw [h, h', mul_zero, zero_mul, sub_zero] at h1
  linarith

/-- Consecutive values of a solution: `|y_n y_{n+1}| ≤ C β₁ ⋯ β_n` for large `n`. -/
lemma solution_mul_bound (ξ : ℝ) {y : ℕ → ℝ}
    (hy : ∀ n, y (n + 2) = ξ * y (n + 1) - betaA (n + 1) * y n) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, |y n * y (n + 1)| ≤ C * ∏ i ∈ range n, betaA (i + 1) := by
  obtain ⟨C, hC, h⟩ := solution_bound ξ hy
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h, eventually_ge_atTop 1] with n h1 h2 hn
  have hπ : 0 < ∏ i ∈ range n, betaA (i + 1) := prod_pos fun i _ => betaA_pos i
  rw [prod_range_succ, betaA] at h2
  set π := ∏ i ∈ range n, betaA (i + 1)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  push_cast at h2
  have h3 : y (n + 1) ^ 2 ≤ C * π * ((2 * n + 3) / 8) := by
    have h4 : ((n : ℝ) + 1) * y (n + 1) ^ 2 ≤ ((n : ℝ) + 1) * (C * π * ((2 * n + 3) / 8)) := by
      refine h2.trans (le_of_eq ?_); ring
    exact le_of_mul_le_mul_left h4 (by positivity)
  have h5 : (n : ℝ) * (y n * y (n + 1)) ^ 2 ≤ n * (C * π) ^ 2 := by
    calc (n : ℝ) * (y n * y (n + 1)) ^ 2 = n * y n ^ 2 * y (n + 1) ^ 2 := by ring
      _ ≤ C * π * (C * π * ((2 * n + 3) / 8)) := by gcongr
      _ = (C * π) ^ 2 * ((2 * n + 3) / 8) := by ring
      _ ≤ (C * π) ^ 2 * n := by gcongr; linarith
      _ = _ := by ring
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_left h5 hn0) (by positivity)

/-- If the products of consecutive terms of `v` are `O(π_n)` and `u_{n+1} v_n - u_n v_{n+1} = ±π_n`,
the quotients `u_n/v_n` do not converge. -/
lemma not_tendsto_quot {u v π : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hdet : ∀ n, |u (n + 1) * v n - u n * v (n + 1)| = π n)
    (hv : ∀ᶠ n in atTop, |v n * v (n + 1)| ≤ C * π n) (h0 : ∀ᶠ n in atTop, v n ≠ 0) (L : ℝ) :
    ¬ Tendsto (fun n => u n / v n) atTop (𝓝 L) := by
  intro h
  have h1 := ((h.comp (tendsto_add_atTop_nat 1)).sub h).abs
  rw [sub_self, abs_zero] at h1
  have h2 := h1.eventually (gt_mem_nhds (show 0 < 1 / C by positivity))
  obtain ⟨n, h3, h4, h5, h6⟩ :=
    (h2.and (hv.and (h0.and ((tendsto_add_atTop_nat 1).eventually h0)))).exists
  simp only [Function.comp] at h3
  have h7 : 0 < |v n * v (n + 1)| := abs_pos.2 (mul_ne_zero h5 h6)
  have h8 : u (n + 1) / v (n + 1) - u n / v n =
      (u (n + 1) * v n - u n * v (n + 1)) / (v n * v (n + 1)) := by
    field_simp
  rw [h8, abs_div, hdet, div_lt_div_iff₀ h7 hC] at h3
  linarith

/-- **Theorem 5.1**, last claim: for real `ξ` the sequence `A_n(ξ)` does not converge, not even in
`ℝ ∪ {∞}` with the value `∞` at the poles. -/
theorem convA_not_tendsto (ξ : ℝ) : ¬ ∃ L : OnePoint ℝ, Tendsto (convA ξ) atTop (𝓝 L) := by
  have hh : (0 : ℝ) < 1 / (2 * √2) := by positivity
  set h0 := 1 / (2 * √2) with hh0
  have hπ : ∀ n, 0 < ∏ i ∈ range n, betaA (i + 1) := fun n => prod_pos fun i _ => betaA_pos i
  rintro ⟨L, hL⟩
  induction L using OnePoint.rec with
  | infty =>
    -- the reciprocals tend to zero
    obtain ⟨C, hC, hb⟩ := solution_mul_bound ξ (numA_rec ξ)
    have h1 : ∀ᶠ n in atTop, convA ξ n ≠ ((0 : ℝ) : OnePoint ℝ) :=
      hL.eventually_ne (OnePoint.infty_ne_coe 0)
    have h2 : ∀ᶠ n in atTop, numA ξ n ≠ 0 := by
      filter_upwards [h1] with n hn h
      have hd : denA ξ n ≠ 0 := fun hd => by
        have := numA_denA_det ξ n
        rw [h, hd] at this
        have := hπ n
        linarith
      exact hn (by rw [convA, ite_eq_right hd, h, zero_div, mul_zero])
    refine not_tendsto_quot (u := denA ξ) (v := numA ξ) hC (fun n => ?_) hb h2 0 ?_
    · rw [abs_sub_comm, mul_comm (denA ξ n), mul_comm (denA ξ (n + 1)), numA_denA_det,
        abs_of_pos (hπ n)]
    · rw [Metric.tendsto_nhds]
      intro ε hε
      have h3 : ∀ᶠ n in atTop, convA ξ n ∈
          ((↑) '' Metric.closedBall (0 : ℝ) (h0 / ε) : Set (OnePoint ℝ))ᶜ :=
        hL.eventually ((OnePoint.isOpen_compl_image_coe.2
          ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩).mem_nhds (by simp))
      filter_upwards [h2, h3] with n h4 h5
      rw [dist_zero_right, Real.norm_eq_abs]
      by_cases hd : denA ξ n = 0
      · simpa [hd] using hε
      · rw [convA, ite_eq_right hd] at h5
        have h6 : h0 / ε < |h0 * (numA ξ n / denA ξ n)| := by
          by_contra h7
          exact h5 ⟨_, mem_closedBall_zero_iff.2 (not_lt.1 h7), rfl⟩
        rw [abs_mul, abs_of_pos hh, div_lt_iff₀ hε, mul_assoc] at h6
        have h7 : 1 < |numA ξ n / denA ξ n| * ε := by
          by_contra h8
          have := mul_le_mul_of_nonneg_left (not_lt.1 h8) hh.le
          linarith
        have h8 : |denA ξ n / numA ξ n| = |numA ξ n / denA ξ n|⁻¹ := by
          rw [← abs_inv, inv_div]
        have h9 : 0 < |numA ξ n / denA ξ n| := abs_pos.2 (div_ne_zero h4 hd)
        rw [h8, inv_lt_iff_one_lt_mul₀ h9]
        linarith
  | coe L =>
    obtain ⟨C, hC, hb⟩ := solution_mul_bound ξ (denA_rec ξ)
    have h1 : ∀ᶠ n in atTop, denA ξ n ≠ 0 := by
      filter_upwards [hL.eventually_ne (OnePoint.coe_ne_infty L)] with n hn h
      exact hn (by rw [convA, ite_eq_left h])
    refine not_tendsto_quot (u := numA ξ) (v := denA ξ) hC (fun n => ?_) hb h1 (h0⁻¹ * L) ?_
    · rw [numA_denA_det, abs_of_pos (hπ n)]
    · have h2 : Tendsto (fun n => ((h0 * (numA ξ n / denA ξ n) : ℝ) : OnePoint ℝ)) atTop
          (𝓝 (L : OnePoint ℝ)) := by
        refine hL.congr' ?_
        filter_upwards [h1] with n hn
        rw [convA, ite_eq_right hn]
      have h3 := (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 h2).const_mul h0⁻¹
      refine h3.congr fun n => ?_
      rw [inv_mul_cancel_left₀ hh.ne']

/-- At `ξ = 0` every second denominator vanishes, `P̂_{2m+1}(0) = 0`, and the convergents of even
index are all `0`. So the lower bound for `|A_{n+1}(ξ) - A_n(ξ)|` in the paper's proof, which holds
"away from the poles", says nothing at `ξ = 0`: one of any two consecutive convergents is a pole.
This is why the theorem gives the poles the value `∞`. -/
theorem convA_zero (m : ℕ) :
    denA 0 (2 * m + 1) = 0 ∧ convA 0 (2 * m + 1) = OnePoint.infty ∧
      denA 0 (2 * m) ≠ 0 ∧ convA 0 (2 * m) = ((0 : ℝ) : OnePoint ℝ) := by
  have h1 : denA 0 (2 * m + 1) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, denA_rec, ih]; simp
  have h2 : numA 0 (2 * m) = 0 := by
    clear h1
    induction m with
    | zero => rfl
    | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by ring, numA_rec, ih]; simp
  have h3 : denA 0 (2 * m) ≠ 0 := fun h => by
    have := numA_denA_det 0 (2 * m)
    rw [h1, h] at this
    have h4 : 0 < ∏ i ∈ range (2 * m), betaA (i + 1) := prod_pos fun i _ => betaA_pos i
    linarith
  exact ⟨h1, by rw [convA, ite_eq_left h1], h3,
    by rw [convA, ite_eq_right h3, h2, zero_div, mul_zero]⟩

/-- For `ξ ≠ 0`, of any three consecutive denominators at most one vanishes. -/
lemma denA_pair {ξ : ℝ} (hξ : ξ ≠ 0) (n : ℕ) :
    ∃ m, n ≤ m ∧ denA ξ m ≠ 0 ∧ denA ξ (m + 1) ≠ 0 := by
  have hc : ∀ k, denA ξ k = 0 → denA ξ (k + 1) ≠ 0 := fun k h h' => by
    have h1 := numA_denA_det ξ k
    have h2 : 0 < ∏ i ∈ range k, betaA (i + 1) := prod_pos fun i _ => betaA_pos i
    rw [h, h', mul_zero, mul_zero, sub_zero] at h1
    linarith
  by_cases h0 : denA ξ n = 0
  · refine ⟨n + 1, by omega, hc n h0, fun h2 => ?_⟩
    rw [denA_rec, h0, mul_zero, sub_zero] at h2
    exact (mul_ne_zero hξ (hc n h0)) h2
  · by_cases h1 : denA ξ (n + 1) = 0
    · refine ⟨n + 2, by omega, hc _ h1, fun h3 => ?_⟩
      rw [denA_rec, h1, mul_zero, sub_zero] at h3
      exact (mul_ne_zero hξ (hc _ h1)) h3
    · exact ⟨n, le_rfl, h0, h1⟩

/-- **Theorem 5.1**, last claim, when the poles are left out: the finite values of `A_n(ξ)`, those
with `P̂_n(ξ) ≠ 0`, converge exactly for `ξ = 0`, where they are all `0`. So at `ξ = 0` the claim
needs the value `∞` at the poles, as in the paper. -/
theorem finite_convergents_iff (ξ : ℝ) :
    (∃ L : ℝ, Tendsto (fun n => 1 / (2 * √2) * (numA ξ n / denA ξ n))
      (atTop ⊓ 𝓟 {n | denA ξ n ≠ 0}) (𝓝 L)) ↔ ξ = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra hξ
    have hh : (0 : ℝ) < 1 / (2 * √2) := by positivity
    set h0 := 1 / (2 * √2)
    have hπ : ∀ n, 0 < ∏ i ∈ range n, betaA (i + 1) := fun n => prod_pos fun i _ => betaA_pos i
    obtain ⟨C, hC, hb⟩ := solution_mul_bound ξ (denA_rec ξ)
    have h1 := (Metric.tendsto_nhds.1 hL) (h0 / (2 * C)) (by positivity)
    rw [eventually_inf_principal] at h1
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and hb)
    obtain ⟨m, hm, e0, e1⟩ := denA_pair hξ N
    have h2 := (hN m hm).1 e0
    have h3 := (hN (m + 1) (by omega)).1 e1
    have h4 := (hN m hm).2
    have h5 := dist_triangle_right (h0 * (numA ξ (m + 1) / denA ξ (m + 1)))
      (h0 * (numA ξ m / denA ξ m)) L
    have h6 : 0 < |denA ξ m * denA ξ (m + 1)| := abs_pos.2 (mul_ne_zero e0 e1)
    have h7 : h0 * (numA ξ (m + 1) / denA ξ (m + 1)) - h0 * (numA ξ m / denA ξ m) =
        h0 * ((∏ i ∈ range m, betaA (i + 1)) / (denA ξ m * denA ξ (m + 1))) := by
      rw [← numA_denA_det]; field_simp
    rw [Real.dist_eq, h7, abs_mul h0, abs_of_pos hh, abs_div, abs_of_pos (hπ m)] at h5
    have h8 : 1 / C ≤ (∏ i ∈ range m, betaA (i + 1)) / |denA ξ m * denA ξ (m + 1)| := by
      rw [div_le_div_iff₀ hC h6]; linarith
    have h9 := mul_le_mul_of_nonneg_left h8 hh.le
    have h10 : h0 * (1 / C) = h0 / (2 * C) + h0 / (2 * C) := by field_simp; ring
    linarith
  · rintro rfl
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    rw [EventuallyEq, eventually_inf_principal]
    refine Eventually.of_forall fun n hn => ?_
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · obtain ⟨-, -, h3, h4⟩ := convA_zero m
      rw [convA, ite_eq_right h3] at h4
      exact (OnePoint.coe_injective h4).symm
    · exact absurd (convA_zero m).1 hn

end NAKFractions
