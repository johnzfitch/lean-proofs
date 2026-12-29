/-
"Two Apparatuses", Lemma 6.1 and Remark 6.2: the sum `Σ F(x/n) sin(2πnθ)` with the half-weighted
floor function `F` is the summatory function of the divisor sums `a_θ(N) = Σ_{d ∣ N} sin(2πdθ)`,
where the term `N = x` has weight `1/2`. For `θ = 1/4` the divisor sum is `Σ_{d ∣ N} χ₄(d)`.

The proof is the paper's: `F(y)` counts the integers `1 ≤ m ≤ y` with weight `1/2` at `m = y`, and
the double sum over `mn ≤ x` is grouped by `N = mn`. Jacobi's formula for `r₂(N)`, which Remark 6.2
uses, is proved in `TwoSquares.lean`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace TwoApparatuses

open Finset Real

/-- The half-weighted floor of Lemma 6.1: `F(y) = ⌊y⌋` for `y ∉ ℤ` and `F(y) = y - 1/2` for
`y ∈ ℤ`. -/
noncomputable def hfloor (y : ℝ) : ℝ := if (⌊y⌋ : ℝ) = y then y - 1 / 2 else ⌊y⌋

/-- The divisor coefficient `a_θ(N) = Σ_{d ∣ N} sin(2πdθ)`. -/
noncomputable def divisorSin (θ : ℝ) (N : ℕ) : ℝ := ∑ d ∈ N.divisors, sin (2 * π * d * θ)

/-- `A_θ(x) = Σ_{n ≥ 1} F(x/n) sin(2πnθ)`. For `x > 0` only the terms with `n ≤ x` are not zero. -/
noncomputable def lambertSum (θ x : ℝ) : ℝ := ∑' n : ℕ+, hfloor (x / n) * sin (2 * π * n * θ)

/-- The weight of the starred sums: `1` for `N < x`, `1/2` for `N = x`, and `0` for `N > x`. -/
noncomputable def starWeight (x : ℝ) (N : ℕ) : ℝ :=
  if (N : ℝ) < x then 1 else if (N : ℝ) = x then 1 / 2 else 0

/-- `F(y) = Σ*_{1 ≤ m ≤ y} 1`. -/
lemma hfloor_eq_sum {y : ℝ} (hy : 0 < y) {M : ℕ} (hM : ⌊y⌋₊ ≤ M) :
    hfloor y = ∑ m ∈ Icc 1 M, starWeight y m := by
  have h1 : ∑ m ∈ Icc 1 M, starWeight y m = ∑ m ∈ Icc 1 ⌊y⌋₊, starWeight y m := by
    refine (sum_subset (Icc_subset_Icc_right hM) fun m hm hm' => ?_).symm
    have h2 : ⌊y⌋₊ < m := by
      by_contra h
      exact hm' (mem_Icc.2 ⟨(mem_Icc.1 hm).1, not_lt.1 h⟩)
    have h3 : y < m := (Nat.floor_lt hy.le).1 h2
    rw [starWeight, ite_eq_right (not_lt.2 h3.le), ite_eq_right h3.ne']
  have hfl : ((⌊y⌋ : ℤ) : ℝ) = (⌊y⌋₊ : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hy.le]; norm_num
  rw [h1, hfloor, hfl]
  split_ifs with h
  · have hpos : 1 ≤ ⌊y⌋₊ := by
      by_contra h0
      have : ⌊y⌋₊ = 0 := by omega
      rw [this] at h
      simp only [Nat.cast_zero] at h
      linarith
    obtain ⟨n, hn⟩ : ∃ n, ⌊y⌋₊ = n + 1 := ⟨⌊y⌋₊ - 1, by omega⟩
    rw [hn] at h ⊢
    rw [sum_Icc_succ_top (by omega)]
    have h4 : ∀ m ∈ Icc 1 n, starWeight y m = 1 := fun m hm => by
      have : (m : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le (mem_Icc.1 hm).2
      rw [starWeight, ite_eq_left (h ▸ this)]
    rw [sum_congr rfl h4, starWeight, ite_eq_right h.not_lt, ite_eq_left h, sum_const, Nat.card_Icc]
    rw [← h]
    push_cast
    simp
    ring
  · have h4 : ∀ m ∈ Icc 1 ⌊y⌋₊, starWeight y m = 1 := fun m hm => by
      have h5 : (⌊y⌋₊ : ℝ) < y := lt_of_le_of_ne (Nat.floor_le hy.le) h
      have h6 : (m : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast (mem_Icc.1 hm).2
      rw [starWeight, ite_eq_left (h6.trans_lt h5)]
    rw [sum_congr rfl h4]
    simp

lemma hfloor_eq_zero {y : ℝ} (hy : 0 < y) (hy1 : y < 1) : hfloor y = 0 := by
  rw [hfloor_eq_sum hy (M := 0) (by simp [Nat.floor_eq_zero.2 hy1])]
  simp

lemma starWeight_div {x : ℝ} {n : ℕ} (hn : 0 < n) (m : ℕ) :
    starWeight (x / n) m = starWeight x (n * m) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [starWeight, Nat.cast_mul, lt_div_iff₀ hn', eq_div_iff hn'.ne', mul_comm (n : ℝ)]

/-- Only finitely many terms of `A_θ(x)` are not zero. -/
lemma lambertSum_eq_sum {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    lambertSum θ x = ∑ n ∈ Icc 1 ⌊x⌋₊, hfloor (x / n) * sin (2 * π * n * θ) := by
  rw [lambertSum, tsum_pnat_eq_tsum_succ (f := fun n : ℕ => hfloor (x / n) * sin (2 * π * n * θ)),
    tsum_eq_sum (s := range ⌊x⌋₊)]
  · rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [add_comm]
  · intro n hn
    have h1 : ⌊x⌋₊ ≤ n := by simpa using hn
    have h2 : x < (n + 1 : ℕ) := (Nat.floor_lt hx.le).1 (Nat.lt_succ_of_le h1)
    have h3 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [hfloor_eq_zero (div_pos hx h3) ((div_lt_one h3).2 h2), zero_mul]

/-- **Lemma 6.1** (Lambert coefficient identity). For `x > 0`,
`Σ_{n ≥ 1} F(x/n) sin(2πnθ) = Σ*_{N ≤ x} Σ_{d ∣ N} sin(2πdθ)`, where the term `N = x` has weight
`1/2`. The paper has `0 < θ < 1`; the identity holds for every real `θ`. -/
theorem lambertSum_eq {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    lambertSum θ x =
      ∑ N ∈ Icc 1 ⌊x⌋₊, (if (N : ℝ) = x then 1 / 2 else 1) * divisorSin θ N := by
  set K := ⌊x⌋₊ with hK
  have h1 : lambertSum θ x =
      ∑ n ∈ Icc 1 K, ∑ m ∈ Icc 1 K, starWeight x (n * m) * sin (2 * π * n * θ) := by
    rw [lambertSum_eq_sum hx]
    refine sum_congr rfl fun n hn => ?_
    have hn1 : 0 < n := (mem_Icc.1 hn).1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [hfloor_eq_sum (M := K) (div_pos hx (by linarith))
      (Nat.floor_le_floor (div_le_self hx.le hn')), sum_mul]
    exact sum_congr rfl fun m _ => by rw [starWeight_div hn1]
  have h2 : ∀ N ∈ Icc 1 K, (if (N : ℝ) = x then 1 / 2 else 1) * divisorSin θ N =
      ∑ p ∈ N.divisorsAntidiagonal, starWeight x (p.1 * p.2) * sin (2 * π * p.1 * θ) := by
    intro N hN
    have h3 : starWeight x N = if (N : ℝ) = x then 1 / 2 else 1 := by
      have h4 : (N : ℝ) ≤ x := (Nat.le_floor_iff hx.le).1 (mem_Icc.1 hN).2
      rw [starWeight]
      split_ifs with h5 h6 h6
      · exact absurd h6 h5.ne
      · rfl
      · rfl
      · exact absurd (lt_of_le_of_ne h4 h6) h5
    rw [divisorSin, ← h3, mul_sum, ← Nat.sum_divisorsAntidiagonal
      (fun d _ => starWeight x N * sin (2 * π * d * θ))]
    refine sum_congr rfl fun p hp => ?_
    rw [(Nat.mem_divisorsAntidiagonal.1 hp).1]
  rw [h1, sum_congr rfl h2, ← sum_product', sum_sigma']
  refine sum_bij_ne_zero (fun p _ _ => ⟨p.1 * p.2, p⟩) ?_ ?_ ?_ ?_
  · intro p hp hne
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    have h3 := (mem_Icc.1 hp1).1
    have h4 := (mem_Icc.1 hp2).1
    refine mem_sigma.2 ⟨mem_Icc.2 ⟨Nat.mul_pos h3 h4, ?_⟩, ?_⟩
    · by_contra h5
      have h6 : x < ((p.1 * p.2 : ℕ) : ℝ) := (Nat.floor_lt hx.le).1 (not_le.1 h5)
      refine hne ?_
      rw [starWeight, ite_eq_right (not_lt.2 h6.le), ite_eq_right h6.ne', zero_mul]
    · exact Nat.mem_divisorsAntidiagonal.2 ⟨rfl, (Nat.mul_pos h3 h4).ne'⟩
  · intro p _ _ q _ _ h
    exact eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨N, p⟩ hp hne
    obtain ⟨h3, h4⟩ := mem_sigma.1 hp
    obtain ⟨h5, h6⟩ := Nat.mem_divisorsAntidiagonal.1 h4
    have h7 := (mem_Icc.1 h3).2
    simp only at h5 h6 h7
    subst h5
    have h8 : p.1 ≠ 0 := fun h => h6 (by rw [h, zero_mul])
    have h9 : p.2 ≠ 0 := fun h => h6 (by rw [h, mul_zero])
    refine ⟨p, mem_product.2 ⟨mem_Icc.2 ⟨by omega, ?_⟩, mem_Icc.2 ⟨by omega, ?_⟩⟩, hne, rfl⟩
    · exact (Nat.le_mul_of_pos_right _ (by omega)).trans h7
    · exact (Nat.le_mul_of_pos_left _ (by omega)).trans h7
  · intro p _ _
    rfl

/-! ### Remark 6.2 -/

/-- `sin(πd/2) = χ₄(d)`. -/
theorem sin_quarter (d : ℕ) : sin (2 * π * d * (1 / 4)) = ((ZMod.χ₄ d : ℤ) : ℝ) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 4 ∧ d = r + 4 * k :=
    ⟨d / 4, d % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have h1 : 2 * π * ((r + 4 * k : ℕ) : ℝ) * (1 / 4) = π / 2 * r + k * (2 * π) := by
    push_cast; ring
  have h2 : ZMod.χ₄ ((r + 4 * k : ℕ) : ZMod 4) = ZMod.χ₄ ((r : ℕ) : ZMod 4) := by
    congr 1
    push_cast
    rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, add_zero]
  rw [h1, sin_add_nat_mul_two_pi, h2]
  interval_cases r
  · simp
  · rw [show ZMod.χ₄ ((1 : ℕ) : ZMod 4) = 1 from rfl]; simp
  · rw [show ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 from rfl]
    rw [show π / 2 * ((2 : ℕ) : ℝ) = π by push_cast; ring]; simp
  · rw [show ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 from rfl]
    rw [show π / 2 * ((3 : ℕ) : ℝ) = π / 2 + π by push_cast; ring, sin_add_pi]; simp

/-- **Remark 6.2**, before the use of Jacobi's formula: `4 A_{1/4}(x)` is the starred sum over
`1 ≤ N ≤ x` of `4 Σ_{d ∣ N} χ₄(d)`. With Jacobi's formula it is `lambertSum_circle`. -/
theorem lambertSum_quarter {x : ℝ} (hx : 0 < x) :
    4 * lambertSum (1 / 4) x = ∑ N ∈ Icc 1 ⌊x⌋₊, (if (N : ℝ) = x then 1 / 2 else 1) *
      ((4 * ∑ d ∈ N.divisors, ZMod.χ₄ d : ℤ) : ℝ) := by
  rw [lambertSum_eq hx, mul_sum]
  refine sum_congr rfl fun N _ => ?_
  rw [divisorSin, sum_congr rfl fun d _ => sin_quarter d]
  push_cast
  ring

end TwoApparatuses
