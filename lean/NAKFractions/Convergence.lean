/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity": the convergence theorem behind the
fractions on the A-axis, the fractions of Ramanujan and the fractions on the N-axis.

The fraction is `1/(x₀ + β₀/(x₁ + β₁/(…)))` with `β_n > 0`, `Re x_n ≥ r > 0` and `∑ 1/√β_n = ∞`.
`norm_approx_sub_le` bounds the distance of two truncations by a sequence that tends to zero and
depends only on `β` and `r`, so the fraction converges, and uniformly in `x`. `tendsto_approx` finds
the value: if `Y` solves the recurrence of the fraction and `∑ β₀⋯β_{n-1} |Y_n|²` is finite, the
value is `Y₀/(x₀ Y₀ + β₀ Y₁)`. This replaces the theory of the moment problem that the paper cites.
-/
import NAKFractions.Approx
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries

namespace NAKFractions

open Finset Filter Topology Complex

/-- `β₀ ⋯ β_{n-1}`. -/
def bprod (β : ℕ → ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, β i

variable {β : ℕ → ℝ} {x Y : ℕ → ℂ} {r : ℝ}

@[simp] lemma bprod_zero : bprod β 0 = 1 := rfl

lemma bprod_succ (n : ℕ) : bprod β (n + 1) = bprod β n * β n := prod_range_succ _ _

lemma bprod_pos (hβ : ∀ n, 0 < β n) (n : ℕ) : 0 < bprod β n := prod_pos fun i _ => hβ i

/-! ### No denominator vanishes -/

lemma tail_re (hβ : ∀ n, 0 < β n) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) (n k : ℕ) :
    r ≤ (tail x (fun n => (β n : ℂ)) n k).re := by
  induction k generalizing n with
  | zero => exact hx n
  | succ k ih =>
    rw [tail_succ, add_re, div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
    have h1 := ih (n + 1)
    have h2 : 0 ≤ β n * (tail x (fun n => (β n : ℂ)) (n + 1) k).re /
        normSq (tail x (fun n => (β n : ℂ)) (n + 1) k) :=
      div_nonneg (mul_nonneg (hβ n).le (hr.le.trans h1)) (normSq_nonneg _)
    linarith [hx n]

lemma tail_ne_zero (hβ : ∀ n, 0 < β n) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) (n k : ℕ) :
    tail x (fun n => (β n : ℂ)) n k ≠ 0 := by
  intro h
  have := tail_re hβ hr hx n k
  rw [h, zero_re] at this
  linarith

/-! ### The growth of the denominators -/

/-- `Re (B_{n+1} · conj B_n) / (β₀ ⋯ β_{n-1})`. -/
noncomputable def growth (β : ℕ → ℝ) (x : ℕ → ℂ) (n : ℕ) : ℝ :=
  (den x (fun n => (β n : ℂ)) (n + 1) * (starRingEnd ℂ) (den x (fun n => (β n : ℂ)) n)).re /
    bprod β n

/-- `|B_n|² / (β₀ ⋯ β_{n-1})`. -/
noncomputable def mass (β : ℕ → ℝ) (x : ℕ → ℂ) (n : ℕ) : ℝ :=
  ‖den x (fun n => (β n : ℂ)) n‖ ^ 2 / bprod β n

lemma mass_nonneg (hβ : ∀ n, 0 < β n) (n : ℕ) : 0 ≤ mass β x n :=
  div_nonneg (sq_nonneg _) (bprod_pos hβ n).le

lemma growth_zero : growth β x 0 = (x 0).re := by simp [growth]

lemma re_mul_conj_self (z : ℂ) : (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2 := by
  rw [mul_conj, ofReal_re, normSq_eq_norm_sq]

lemma re_mul_conj_comm (z w : ℂ) : (z * (starRingEnd ℂ) w).re = (w * (starRingEnd ℂ) z).re := by
  simp only [mul_re, conj_re, conj_im]; ring

lemma growth_succ (hβ : ∀ n, 0 < β n) (n : ℕ) :
    growth β x (n + 1) = growth β x n + (x (n + 1)).re * mass β x (n + 1) := by
  have h1 := (bprod_pos hβ n).ne'
  have h2 := (hβ n).ne'
  have key : (den x (fun n => (β n : ℂ)) (n + 2) *
      (starRingEnd ℂ) (den x (fun n => (β n : ℂ)) (n + 1))).re =
      (x (n + 1)).re * ‖den x (fun n => (β n : ℂ)) (n + 1)‖ ^ 2 +
        β n * (den x (fun n => (β n : ℂ)) (n + 1) *
          (starRingEnd ℂ) (den x (fun n => (β n : ℂ)) n)).re := by
    rw [den_add_two, add_mul, add_re, mul_assoc, mul_conj, re_mul_ofReal, normSq_eq_norm_sq,
      mul_assoc, re_ofReal_mul, re_mul_conj_comm]
  rw [growth, growth, mass, key, bprod_succ]
  field_simp
  ring

lemma mul_le_sqrt (P Q : ℝ) {b : ℝ} (hb : 0 < b) : P * Q ≤ √b * (P ^ 2 + Q ^ 2 / b) / 2 := by
  have h := Real.sqrt_pos.2 hb
  have h2 : Q ^ 2 / b = (Q / √b) ^ 2 := by rw [div_pow, Real.sq_sqrt hb.le]
  have h3 : P * Q = √b * (P * (Q / √b)) := by field_simp
  rw [h2, h3, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h.le
  nlinarith [sq_nonneg (P - Q / √b)]

lemma growth_le (hβ : ∀ n, 0 < β n) (n : ℕ) :
    growth β x n / √(β n) ≤ (mass β x n + mass β x (n + 1)) / 2 := by
  have h1 := bprod_pos hβ n
  have h := Real.sqrt_pos.2 (hβ n)
  rw [div_le_iff₀ h]
  have h2 := mul_le_sqrt ‖den x (fun n => (β n : ℂ)) n‖ ‖den x (fun n => (β n : ℂ)) (n + 1)‖ (hβ n)
  have h3 := (re_le_norm (den x (fun n => (β n : ℂ)) (n + 1) *
    (starRingEnd ℂ) (den x (fun n => (β n : ℂ)) n)))
  rw [norm_mul, norm_conj, mul_comm ‖den _ _ (n + 1)‖] at h3
  calc growth β x n ≤ (√(β n) * (‖den x (fun n => (β n : ℂ)) n‖ ^ 2 +
        ‖den x (fun n => (β n : ℂ)) (n + 1)‖ ^ 2 / β n) / 2) / bprod β n :=
        div_le_div_of_nonneg_right (h3.trans h2) h1.le
    _ = (mass β x n + mass β x (n + 1)) / 2 * √(β n) := by
        have h4 := (hβ n).ne'
        rw [mass, mass, bprod_succ]
        field_simp

lemma growth_ge (hβ : ∀ n, 0 < β n) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) (n : ℕ) :
    r ≤ growth β x n := by
  induction n with
  | zero => rw [growth_zero]; exact hx 0
  | succ n ih =>
    rw [growth_succ hβ]
    have := mul_nonneg (hr.le.trans (hx (n + 1))) (mass_nonneg (x := x) hβ (n + 1))
    linarith

lemma den_ne_zero (hβ : ∀ n, 0 < β n) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) (n : ℕ) :
    den x (fun n => (β n : ℂ)) n ≠ 0 := by
  intro h
  have := growth_ge hβ hr hx n
  rw [growth, h] at this
  simp at this
  linarith

/-- A lower bound for the growth, which depends only on `β` and `r`. -/
noncomputable def lower (β : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  (r + r * (r * ∑ i ∈ range n, 1 / √(β i))) / 2

lemma lower_pos (hr : 0 < r) (n : ℕ) : 0 < lower β r n := by
  have : 0 ≤ ∑ i ∈ range n, 1 / √(β i) := sum_nonneg fun i _ => by positivity
  rw [lower]; positivity

lemma tendsto_lower (hdiv : ¬ Summable fun n => 1 / √(β n)) (hr : 0 < r) :
    Tendsto (lower β r) atTop atTop := by
  have h1 : Tendsto (fun n => ∑ i ∈ range n, 1 / √(β i)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => by positivity).1 hdiv
  exact (tendsto_atTop_add_const_left _ r
    ((h1.const_mul_atTop hr).const_mul_atTop hr)).atTop_div_const two_pos

lemma lower_le_growth (hβ : ∀ n, 0 < β n) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) (n : ℕ) :
    lower β r n ≤ growth β x n := by
  have h0 : mass β x 0 = 1 := by simp [mass]
  have h1 : ∀ n, r * ∑ k ∈ range (n + 1), mass β x k ≤ growth β x n := by
    intro n
    induction n with
    | zero => rw [zero_add, sum_range_one, h0, growth_zero, mul_one]; exact hx 0
    | succ n ih =>
      rw [sum_range_succ, mul_add, growth_succ hβ]
      exact add_le_add ih (mul_le_mul_of_nonneg_right (hx _) (mass_nonneg hβ _))
  have h2 : r * ∑ i ∈ range n, 1 / √(β i) ≤ ∑ k ∈ range (n + 1), mass β x k := by
    have h3 : ∀ i ∈ range n, r * (1 / √(β i)) ≤ (mass β x i + mass β x (i + 1)) / 2 := by
      intro i _
      rw [mul_one_div]
      exact (div_le_div_of_nonneg_right (growth_ge hβ hr hx i) (Real.sqrt_nonneg _)).trans
        (growth_le hβ i)
    rw [mul_sum]
    refine (sum_le_sum h3).trans ?_
    rw [← Finset.sum_div, sum_add_distrib]
    have h4 := sum_range_succ (mass β x) n
    have h5 := sum_range_succ' (mass β x) n
    have h6 := mass_nonneg (x := x) hβ 0
    have h7 := mass_nonneg (x := x) hβ n
    linarith
  have h3 := growth_ge hβ hr hx n
  have h4 := (mul_le_mul_of_nonneg_left h2 hr.le).trans (h1 n)
  rw [lower]
  linarith

/-! ### Convergence -/

lemma norm_approx_sub_quot_le (hβ : ∀ n, 0 < β n) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re)
    (n k : ℕ) :
    ‖approx x (fun n => (β n : ℂ)) (n + 1 + k) -
        num x (fun n => (β n : ℂ)) (n + 1) / den x (fun n => (β n : ℂ)) (n + 1)‖ ≤
      1 / growth β x n := by
  rw [approx_eq_tail n k fun j _ => tail_ne_zero hβ hr hx _ _]
  set t := tail x (fun n => (β n : ℂ)) (n + 1) k
  set a' := num x (fun n => (β n : ℂ)) (n + 1)
  set a := num x (fun n => (β n : ℂ)) n
  set b' := den x (fun n => (β n : ℂ)) (n + 1) with hb'
  set b := den x (fun n => (β n : ℂ)) n with hb
  have ht : 0 < t.re := hr.trans_le (tail_re hβ hr hx _ _)
  have hπ := bprod_pos hβ n
  have hβn := hβ n
  have hg : 0 < growth β x n := hr.trans_le (growth_ge hβ hr hx n)
  have hb0 : b' ≠ 0 := den_ne_zero hβ hr hx _
  have h1 : β n * bprod β n * growth β x n ≤ ‖b'‖ * ‖t * b' + β n * b‖ := by
    have h2 : ((t * b' + β n * b) * (starRingEnd ℂ) b').re =
        t.re * ‖b'‖ ^ 2 + β n * (bprod β n * growth β x n) := by
      rw [add_mul, add_re, mul_assoc, mul_conj, re_mul_ofReal, normSq_eq_norm_sq, mul_assoc,
        re_ofReal_mul, re_mul_conj_comm, growth, mul_div_cancel₀ _ hπ.ne']
    have h3 := re_le_norm ((t * b' + β n * b) * (starRingEnd ℂ) b')
    rw [h2, norm_mul, norm_conj, mul_comm ‖t * b' + β n * b‖] at h3
    have := mul_nonneg ht.le (sq_nonneg ‖b'‖)
    linarith
  have h4 : t * b' + β n * b ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at h1
    have : 0 < β n * bprod β n * growth β x n := by positivity
    linarith
  have h5 : (t * a' + β n * a) / (t * b' + β n * b) - a' / b' =
      -((-1) ^ n * ((β n * bprod β n : ℝ) : ℂ)) / (b' * (t * b' + β n * b)) := by
    have h6 := num_den_det (x := x) (β := fun n => (β n : ℂ)) n
    have h7 : ((bprod β n : ℝ) : ℂ) = ∏ i ∈ range n, (β i : ℂ) := by simp [bprod]
    rw [← h7] at h6
    rw [div_sub_div _ _ h4 hb0, div_eq_div_iff (mul_ne_zero h4 hb0) (mul_ne_zero hb0 h4)]
    push_cast
    linear_combination (-β n * b' * (t * b' + β n * b)) * h6
  rw [h5, norm_div, norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
    norm_real, Real.norm_of_nonneg (by positivity)]
  have h8 : 0 < ‖b'‖ * ‖t * b' + β n * b‖ := by positivity
  rw [div_le_div_iff₀ h8 hg, one_mul]
  exact h1

/-- Two truncations with at least `n + 1` levels differ by at most `2 / lower β r n`, a sequence
that depends only on `β` and on the lower bound `r` for `Re x_n`. -/
theorem norm_approx_sub_le (hβ : ∀ n, 0 < β n) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) {n N M : ℕ}
    (hN : n + 1 ≤ N) (hM : n + 1 ≤ M) :
    ‖approx x (fun n => (β n : ℂ)) N - approx x (fun n => (β n : ℂ)) M‖ ≤ 2 / lower β r n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hM
  have h1 := norm_approx_sub_quot_le hβ hr hx n k
  have h2 := norm_approx_sub_quot_le hβ hr hx n l
  have h3 : 1 / growth β x n ≤ 1 / lower β r n :=
    one_div_le_one_div_of_le (lower_pos hr n) (lower_le_growth hβ hr hx n)
  have h4 := norm_sub_le_norm_sub_add_norm_sub (approx x (fun n => (β n : ℂ)) (n + 1 + k))
    (num x (fun n => (β n : ℂ)) (n + 1) / den x (fun n => (β n : ℂ)) (n + 1))
    (approx x (fun n => (β n : ℂ)) (n + 1 + l))
  rw [norm_sub_rev (_ / _)] at h4
  calc _ ≤ _ := h4
    _ ≤ 1 / lower β r n + 1 / lower β r n := add_le_add (h1.trans h3) (h2.trans h3)
    _ = 2 / lower β r n := by ring

lemma tendsto_two_div_lower (hdiv : ¬ Summable fun n => 1 / √(β n)) (hr : 0 < r) :
    Tendsto (fun n => 2 / lower β r n) atTop (𝓝 0) :=
  (tendsto_lower hdiv hr).const_div_atTop 2

/-- The fraction `1/(x₀ + β₀/(x₁ + β₁/(…)))` converges when `β_n > 0`, `∑ 1/√β_n = ∞` and
`Re x_n ≥ r > 0`. -/
theorem exists_tendsto_approx (hβ : ∀ n, 0 < β n) (hdiv : ¬ Summable fun n => 1 / √(β n))
    (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) :
    ∃ L, Tendsto (approx x fun n => (β n : ℂ)) atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨n, hn⟩ := ((tendsto_two_div_lower hdiv hr).eventually (gt_mem_nhds hε)).exists
  refine ⟨n + 1, fun m hm => ?_⟩
  rw [dist_eq_norm]
  exact (norm_approx_sub_le hβ hr hx hm le_rfl).trans_lt hn

/-! ### The value -/

section Value

variable (hY : ∀ n, Y n = x (n + 1) * Y (n + 1) + β (n + 1) * Y (n + 2))
include hY

/-- `B_{n+1} Y_n + β_n B_n Y_{n+1}` does not depend on `n`. -/
lemma casoratian (n : ℕ) :
    den x (fun n => (β n : ℂ)) (n + 1) * Y n + β n * den x (fun n => (β n : ℂ)) n * Y (n + 1) =
      x 0 * Y 0 + β 0 * Y 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, den_add_two]
    linear_combination (-den x (fun n => (β n : ℂ)) (n + 1)) * hY n

lemma num_den_value (n : ℕ) :
    den x (fun n => (β n : ℂ)) n * Y 0 -
        (x 0 * Y 0 + β 0 * Y 1) * num x (fun n => (β n : ℂ)) n = (-1) ^ n * bprod β n * Y n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [bprod]
  | more n h1 h2 =>
    rw [den_add_two, num_add_two, bprod_succ, bprod_succ]
    rw [bprod_succ] at h2
    push_cast at h2 ⊢
    linear_combination x (n + 1) * h2 + β n * h1 + (-1) ^ n * bprod β n * β n * hY n

/-- A solution with `∑ β₀⋯β_{n-1} |Y_n|² < ∞` has `Re (Y_{n+1} · conj Y_n) ≥ 0`. -/
lemma re_solution_nonneg (hβ : ∀ n, 0 < β n) (hdiv : ¬ Summable fun n => 1 / √(β n)) (hr : 0 < r)
    (hx : ∀ n, r ≤ (x n).re) (hs : Summable fun n => bprod β n * ‖Y n‖ ^ 2) (n : ℕ) :
    0 ≤ (Y (n + 1) * (starRingEnd ℂ) (Y n)).re := by
  set G : ℕ → ℝ := fun n => bprod β (n + 1) * (Y (n + 1) * (starRingEnd ℂ) (Y n)).re with hG
  have h1 : ∀ n, G (n + 1) ≤ G n := by
    intro n
    have h2 : (Y (n + 1) * (starRingEnd ℂ) (Y n)).re = (x (n + 1)).re * ‖Y (n + 1)‖ ^ 2 +
        β (n + 1) * (Y (n + 2) * (starRingEnd ℂ) (Y (n + 1))).re := by
      rw [re_mul_conj_comm, hY n, add_mul, add_re, mul_assoc, mul_conj, re_mul_ofReal,
        normSq_eq_norm_sq, mul_assoc, re_ofReal_mul]
    have h3 := mul_nonneg (bprod_pos hβ (n + 1)).le
      (mul_nonneg (hr.le.trans (hx (n + 1))) (sq_nonneg ‖Y (n + 1)‖))
    simp only [hG]
    rw [h2, bprod_succ (n + 1)]
    linarith
  have h2 : Antitone G := antitone_nat_of_succ_le h1
  by_contra hneg
  push Not at hneg
  have hGn : G n < 0 := mul_neg_of_pos_of_neg (bprod_pos hβ _) hneg
  apply hdiv
  have h3 : ∀ m, n ≤ m → -G n * (1 / √(β m)) ≤
      (bprod β m * ‖Y m‖ ^ 2 + bprod β (m + 1) * ‖Y (m + 1)‖ ^ 2) / 2 := by
    intro m hm
    have h := Real.sqrt_pos.2 (hβ m)
    have h4 : -G m ≤ bprod β (m + 1) * (‖Y (m + 1)‖ * ‖Y m‖) := by
      simp only [hG]
      rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (bprod_pos hβ _).le
      have := neg_le_of_abs_le (abs_re_le_norm (Y (m + 1) * (starRingEnd ℂ) (Y m)))
      rw [norm_mul, norm_conj] at this
      linarith
    have h5 := mul_le_sqrt ‖Y (m + 1)‖ ‖Y m‖ (hβ m)
    have h6 := h2 hm
    rw [mul_one_div, div_le_iff₀ h]
    have h7 := mul_le_mul_of_nonneg_left h5 (bprod_pos hβ (m + 1)).le
    have h8 : bprod β (m + 1) * (√(β m) * (‖Y (m + 1)‖ ^ 2 + ‖Y m‖ ^ 2 / β m) / 2) =
        (bprod β m * ‖Y m‖ ^ 2 + bprod β (m + 1) * ‖Y (m + 1)‖ ^ 2) / 2 * √(β m) := by
      have := (hβ m).ne'
      rw [bprod_succ]; field_simp; ring
    linarith
  have h4 : Summable fun m => -G n * (1 / √(β (m + n))) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => h3 (m + n) (Nat.le_add_left _ _))
      ((((summable_nat_add_iff n).2 hs).add ((summable_nat_add_iff (n + 1)).2 hs)).div_const 2)
    have : 0 < -G n := by linarith
    positivity
  have h5 := h4.mul_left (-G n)⁻¹
  have h6 : (-G n) ≠ 0 := by linarith
  simp only [inv_mul_cancel_left₀ h6] at h5
  exact (summable_nat_add_iff n).1 h5

/-- **The value of the fraction.** Let `β_n > 0`, `∑ 1/√β_n = ∞`, `Re x_n ≥ r > 0`, and let `Y`
solve `Y_n = x_{n+1} Y_{n+1} + β_{n+1} Y_{n+2}` with `∑ β₀⋯β_{n-1} |Y_n|² < ∞`. Then
`1/(x₀ + β₀/(x₁ + β₁/(…))) = Y₀/(x₀ Y₀ + β₀ Y₁)`. -/
theorem tendsto_approx (hβ : ∀ n, 0 < β n) (hdiv : ¬ Summable fun n => 1 / √(β n)) (hr : 0 < r)
    (hx : ∀ n, r ≤ (x n).re) (hs : Summable fun n => bprod β n * ‖Y n‖ ^ 2)
    (h0 : x 0 * Y 0 + β 0 * Y 1 ≠ 0) :
    Tendsto (approx x fun n => (β n : ℂ)) atTop (𝓝 (Y 0 / (x 0 * Y 0 + β 0 * Y 1))) := by
  set c := x 0 * Y 0 + β 0 * Y 1 with hc
  set B := den x (fun n => (β n : ℂ)) with hB
  have hB0 : ∀ n, B n ≠ 0 := den_ne_zero hβ hr hx
  -- `β₀⋯β_{n-1} |Y_n| / |B_n| ≤ |c| / lower n`
  have h1 : ∀ n, ‖(-1 : ℂ) ^ n * bprod β n * Y n / B n‖ ≤ ‖c‖ / lower β r n := by
    intro n
    have hπ := bprod_pos hβ n
    have hBn : 0 < ‖B n‖ := norm_pos_iff.2 (hB0 n)
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_real,
      Real.norm_of_nonneg hπ.le]
    rcases eq_or_ne (Y n) 0 with h | h
    · rw [h, norm_zero, mul_zero, zero_div]
      exact div_nonneg (norm_nonneg _) (lower_pos hr n).le
    have hYn : 0 < ‖Y n‖ := norm_pos_iff.2 h
    have h2 := congr_arg (fun w => (w * (starRingEnd ℂ) (B n * Y n)).re) (casoratian hY n)
    have h3 : ((B (n + 1) * Y n + β n * B n * Y (n + 1)) * (starRingEnd ℂ) (B n * Y n)).re =
        bprod β n * growth β x n * ‖Y n‖ ^ 2 +
          β n * ‖B n‖ ^ 2 * (Y (n + 1) * (starRingEnd ℂ) (Y n)).re := by
      have e : (B (n + 1) * Y n + β n * B n * Y (n + 1)) * (starRingEnd ℂ) (B n * Y n) =
          (B (n + 1) * (starRingEnd ℂ) (B n)) * (Y n * (starRingEnd ℂ) (Y n)) +
          β n * ((B n * (starRingEnd ℂ) (B n)) * (Y (n + 1) * (starRingEnd ℂ) (Y n))) := by
        rw [map_mul]; ring
      rw [e, mul_conj, mul_conj, add_re, re_mul_ofReal, re_ofReal_mul, re_ofReal_mul,
        normSq_eq_norm_sq, normSq_eq_norm_sq, growth, mul_div_cancel₀ _ hπ.ne']
      ring
    rw [h3, ← hc] at h2
    have h4 := re_le_norm (c * (starRingEnd ℂ) (B n * Y n))
    rw [← h2, norm_mul, norm_conj, norm_mul] at h4
    have h5 := mul_nonneg (mul_nonneg (hβ n).le (sq_nonneg ‖B n‖))
      (re_solution_nonneg hY hβ hdiv hr hx hs n)
    have h6 : lower β r n ≤ growth β x n := lower_le_growth hβ hr hx n
    have h7 : bprod β n * lower β r n * ‖Y n‖ ^ 2 ≤ bprod β n * growth β x n * ‖Y n‖ ^ 2 := by
      gcongr
    rw [div_le_div_iff₀ hBn (lower_pos hr n)]
    refine le_of_mul_le_mul_right ?_ hYn
    nlinarith
  have h2 : Tendsto (fun n => (-1 : ℂ) ^ n * bprod β n * Y n / B n) atTop (𝓝 0) :=
    squeeze_zero_norm h1 ((tendsto_lower hdiv hr).const_div_atTop _)
  have h3 : ∀ N, approx x (fun n => (β n : ℂ)) N =
      (Y 0 - (-1 : ℂ) ^ (N + 1) * bprod β (N + 1) * Y (N + 1) / B (N + 1)) / c := by
    intro N
    have h4 := num_den_value hY (N + 1)
    rw [← hc, ← hB] at h4
    rw [approx_eq N fun j _ => tail_ne_zero hβ hr hx _ _, ← h4, eq_div_iff h0, ← hB]
    have := hB0 (N + 1)
    field_simp
    ring
  have h4 : Tendsto (fun N => (Y 0 - (-1 : ℂ) ^ (N + 1) * bprod β (N + 1) * Y (N + 1) /
      B (N + 1)) / c) atTop (𝓝 ((Y 0 - 0) / c)) :=
    ((h2.comp (tendsto_add_atTop_nat 1)).const_sub (Y 0)).div_const c
  rw [sub_zero] at h4
  exact h4.congr fun N => (h3 N).symm

end Value

/-- The same for a recurrence `P_n J_n = x_{n+1} J_{n+1} + Q_{n+1} J_{n+2}` with `P_n Q_n = β_n`. -/
theorem tendsto_approx_of_rec {P Q J : ℕ → ℂ} (hβ : ∀ n, 0 < β n)
    (hdiv : ¬ Summable fun n => 1 / √(β n)) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re)
    (hPQ : ∀ n, P n * Q n = β n)
    (hJ : ∀ n, P n * J n = x (n + 1) * J (n + 1) + Q (n + 1) * J (n + 2))
    (hs : Summable fun n => (∏ i ∈ range n, ‖Q i‖ / ‖P i‖) * ‖J n‖ ^ 2)
    (h0 : x 0 * J 0 + Q 0 * J 1 ≠ 0) :
    Tendsto (approx x fun n => (β n : ℂ)) atTop (𝓝 (J 0 / (x 0 * J 0 + Q 0 * J 1))) := by
  have hP : ∀ n, P n ≠ 0 := fun n h => by
    have := hPQ n
    rw [h, zero_mul] at this
    exact (hβ n).ne (by exact_mod_cast this)
  have hP' : ∀ n, ∏ i ∈ range n, P i ≠ 0 := fun n => prod_ne_zero_iff.2 fun i _ => hP i
  set Y : ℕ → ℂ := fun n => J n / ∏ i ∈ range n, P i with hYdef
  have hY : ∀ n, Y n = x (n + 1) * Y (n + 1) + β (n + 1) * Y (n + 2) := by
    intro n
    simp only [hYdef, prod_range_succ]
    have h1 := hP n
    have h2 := hP (n + 1)
    have h3 := hP' n
    rw [← hPQ (n + 1)]
    field_simp
    linear_combination hJ n
  have hc : x 0 * Y 0 + β 0 * Y 1 = x 0 * J 0 + Q 0 * J 1 := by
    have := hP 0
    simp only [hYdef, range_zero, prod_empty, div_one, prod_range_one, ← hPQ 0]
    field_simp
  have hs' : Summable fun n => bprod β n * ‖Y n‖ ^ 2 := by
    refine hs.congr fun n => ?_
    have h1 : bprod β n = (∏ i ∈ range n, ‖P i‖) * ∏ i ∈ range n, ‖Q i‖ := by
      rw [bprod, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← norm_mul, hPQ, norm_real, Real.norm_of_nonneg (hβ i).le]
    have h2 : ∏ i ∈ range n, ‖P i‖ ≠ 0 := prod_ne_zero_iff.2 fun i _ => norm_ne_zero_iff.2 (hP i)
    simp only [hYdef]
    rw [h1, norm_div, norm_prod, prod_div_distrib]
    field_simp
  have := tendsto_approx hY hβ hdiv hr hx hs' (hc ▸ h0)
  rw [hc] at this
  simpa [hYdef] using this

end NAKFractions
