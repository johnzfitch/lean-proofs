/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity": two convergence tools for the
N-axis.

* `norm_approx_sub_le_near`: the estimate of `Convergence.lean` for complex `β_n` that are close to
  positive numbers, `|β_n - |β_n|| ≤ (r/4) √|β_n|`. It is uniform in the partial denominators.
* `dominated`: if `|x_{n+1}| ≥ b_n + b_{n+1} + δ` with `b_n = √|β_n|`, `∑ 1/b_n = ∞`, a solution `S`
  of the recurrence with `S_n/(b₀ ⋯ b_{n-1}) → 0` is minimal: `S_n/B_n → 0` for every solution `B`
  that is not proportional to `S`.
-/
import NAKFractions.Convergence

namespace NAKFractions

open Finset Filter Topology Complex

/-! ### Coefficients close to positive numbers -/

section Near

variable {x β : ℕ → ℂ} {r : ℝ}

/-- `|β_n - |β_n|| ≤ (r/4) √|β_n|`. -/
def NearPos (r : ℝ) (β : ℕ → ℂ) : Prop := ∀ n, ‖β n - (‖β n‖ : ℂ)‖ ≤ r / 4 * √‖β n‖

lemma re_mul_ge (hβ : NearPos r β) (n : ℕ) (w : ℂ) :
    ‖β n‖ * w.re - r / 4 * √‖β n‖ * ‖w‖ ≤ (β n * w).re := by
  have h1 : (β n * w).re = ‖β n‖ * w.re + ((β n - (‖β n‖ : ℂ)) * w).re := by
    rw [sub_mul, sub_re, re_ofReal_mul]; ring
  have h2 := neg_abs_le ((β n - (‖β n‖ : ℂ)) * w).re
  have h3 := abs_re_le_norm ((β n - (‖β n‖ : ℂ)) * w)
  rw [norm_mul] at h3
  have h4 := mul_le_mul_of_nonneg_right (hβ n) (norm_nonneg w)
  linarith

lemma tail_re_near (hβ : NearPos r β) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) (n k : ℕ) :
    r / 2 ≤ (tail x β n k).re := by
  induction k generalizing n with
  | zero => rw [tail_zero]; linarith [hx n]
  | succ k ih =>
    rw [tail_succ, add_re]
    have h1 := ih (n + 1)
    set t := tail x β (n + 1) k
    have ht : 0 < ‖t‖ := lt_of_lt_of_le (by linarith) (h1.trans (re_le_norm t))
    have h2 := re_mul_ge hβ n ((starRingEnd ℂ) t)
    rw [conj_re, norm_conj] at h2
    have h3 : (β n / t).re = (β n * (starRingEnd ℂ) t).re / ‖t‖ ^ 2 := by
      rw [div_eq_mul_inv, inv_def, ← mul_assoc, re_mul_ofReal, normSq_eq_norm_sq, div_eq_mul_inv]
    have h4 : -(r / 2) ≤ (β n / t).re := by
      rw [h3, le_div_iff₀ (by positivity)]
      set q := √‖β n‖ with hq
      have h5 : ‖β n‖ = q ^ 2 := (Real.sq_sqrt (norm_nonneg _)).symm
      rw [h5] at h2
      have h6 : q ^ 2 * (r / 2) ≤ q ^ 2 * t.re := mul_le_mul_of_nonneg_left h1 (sq_nonneg q)
      have h7 : 0 ≤ r * (q - ‖t‖ / 4) ^ 2 := by positivity
      have h8 : 0 ≤ r * ‖t‖ ^ 2 := by positivity
      linarith
    linarith [hx n]

lemma tail_ne_zero_near (hβ : NearPos r β) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) (n k : ℕ) :
    tail x β n k ≠ 0 := by
  intro h
  have := tail_re_near hβ hr hx n k
  rw [h, zero_re] at this
  linarith

/-- `|B_n|² / |β₀ ⋯ β_{n-1}|`. -/
noncomputable def massN (x β : ℕ → ℂ) (n : ℕ) : ℝ :=
  ‖den x β n‖ ^ 2 / bprod (fun n => ‖β n‖) n

/-- `(Re (B_{n+1} · conj B_n) - (r/4) |B_n|²) / |β₀ ⋯ β_{n-1}|`. -/
noncomputable def growthN (r : ℝ) (x β : ℕ → ℂ) (n : ℕ) : ℝ :=
  (den x β (n + 1) * (starRingEnd ℂ) (den x β n)).re / bprod (fun n => ‖β n‖) n -
    r / 4 * massN x β n

variable (hβ0 : ∀ n, 0 < ‖β n‖)
include hβ0

lemma massN_nonneg (n : ℕ) : 0 ≤ massN x β n :=
  div_nonneg (sq_nonneg _) (bprod_pos hβ0 n).le

omit hβ0 in
lemma massN_zero : massN x β 0 = 1 := by simp [massN]

/-- `|B_n B_{n+1}| / |β₀ ⋯ β_{n-1}| ≤ √|β_n| (m_n + m_{n+1})/2`. -/
lemma cross_le (n : ℕ) :
    ‖den x β n‖ * ‖den x β (n + 1)‖ / bprod (fun n => ‖β n‖) n ≤
      √‖β n‖ * ((massN x β n + massN x β (n + 1)) / 2) := by
  have h1 := bprod_pos hβ0 n
  have h2 := mul_le_sqrt ‖den x β n‖ ‖den x β (n + 1)‖ (hβ0 n)
  refine (div_le_div_of_nonneg_right h2 h1.le).trans (le_of_eq ?_)
  have h4 := (hβ0 n).ne'
  rw [massN, massN, bprod_succ]
  field_simp

/-- A lower bound for the real part of `(t B_{n+1} + β_n B_n) conj B_{n+1}`. -/
lemma re_step (hβ : NearPos r β) (hr : 0 < r) (n : ℕ) (t : ℂ) :
    ‖β n‖ * bprod (fun n => ‖β n‖) n *
        (growthN r x β n + (t.re - r / 8) * massN x β (n + 1) + r / 8 * massN x β n) ≤
      ((t * den x β (n + 1) + β n * den x β n) * (starRingEnd ℂ) (den x β (n + 1))).re := by
  have h1 := bprod_pos hβ0 n
  have h2 := hβ0 n
  set P := bprod (fun n => ‖β n‖) n with hP
  have e1 : ((t * den x β (n + 1) + β n * den x β n) * (starRingEnd ℂ) (den x β (n + 1))).re =
      t.re * ‖den x β (n + 1)‖ ^ 2 +
        (β n * (den x β n * (starRingEnd ℂ) (den x β (n + 1)))).re := by
    rw [add_mul, add_re, mul_assoc, mul_conj, re_mul_ofReal, normSq_eq_norm_sq, mul_assoc]
  have h3 := re_mul_ge hβ n (den x β n * (starRingEnd ℂ) (den x β (n + 1)))
  rw [norm_mul, norm_conj, re_mul_conj_comm] at h3
  have h4 := cross_le (x := x) hβ0 n
  rw [div_le_iff₀ h1] at h4
  have h5 : ‖den x β (n + 1)‖ ^ 2 = ‖β n‖ * P * massN x β (n + 1) := by
    rw [massN, bprod_succ, ← hP]; field_simp
  have h6 : (den x β (n + 1) * (starRingEnd ℂ) (den x β n)).re =
      P * (growthN r x β n + r / 4 * massN x β n) := by
    rw [growthN, ← hP]; field_simp; ring
  have h7 : r / 4 * √‖β n‖ * (‖den x β n‖ * ‖den x β (n + 1)‖) ≤
      ‖β n‖ * P * (r / 8 * (massN x β n + massN x β (n + 1))) := by
    have h8 : r / 4 * √‖β n‖ * (‖den x β n‖ * ‖den x β (n + 1)‖) ≤
        r / 4 * √‖β n‖ * (√‖β n‖ * ((massN x β n + massN x β (n + 1)) / 2) * P) := by gcongr
    refine h8.trans (le_of_eq ?_)
    have h9 : √‖β n‖ * √‖β n‖ = ‖β n‖ := Real.mul_self_sqrt (norm_nonneg _)
    linear_combination (r / 4 * ((massN x β n + massN x β (n + 1)) / 2) * P) * h9
  rw [e1, h5]
  rw [h6] at h3
  linarith

lemma growthN_succ (hβ : NearPos r β) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) (n : ℕ) :
    growthN r x β n + r / 2 * massN x β (n + 1) ≤ growthN r x β (n + 1) := by
  have h1 := bprod_pos hβ0 n
  have h2 := hβ0 n
  have h3 := re_step (x := x) hβ0 hβ hr n (x (n + 1))
  have m0 := massN_nonneg (x := x) hβ0 n
  have m1 := massN_nonneg (x := x) hβ0 (n + 1)
  have h4 : growthN r x β (n + 1) =
      ((x (n + 1) * den x β (n + 1) + β n * den x β n) *
        (starRingEnd ℂ) (den x β (n + 1))).re / (‖β n‖ * bprod (fun n => ‖β n‖) n) -
        r / 4 * massN x β (n + 1) := by
    rw [growthN, den_add_two, bprod_succ, mul_comm (bprod _ _)]
  rw [mul_comm, ← le_div_iff₀ (by positivity)] at h3
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_right (hx (n + 1)) m1
  have h6 := mul_nonneg hr.le m0
  have h7 := mul_nonneg hr.le m1
  linarith

lemma sum_massN_le (hβ : NearPos r β) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) (n : ℕ) :
    r / 2 * ∑ k ∈ range (n + 1), massN x β k ≤ growthN r x β n := by
  induction n with
  | zero =>
    rw [zero_add, sum_range_one, growthN, massN_zero]
    simp only [zero_add, den_one, den_zero, map_one, mul_one, bprod_zero, div_one]
    linarith [hx 0]
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    linarith [growthN_succ hβ0 hβ hr hx n]

lemma lower_le_growthN (hβ : NearPos r β) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) (n : ℕ) :
    lower (fun n => ‖β n‖) (r / 2) n ≤ growthN r x β n := by
  have h1 := sum_massN_le hβ0 hβ hr hx
  have hm : ∀ n, 0 ≤ massN x β n := massN_nonneg hβ0
  have h0 : ∀ n, r / 2 ≤ growthN r x β n := fun n => by
    refine le_trans ?_ (h1 n)
    have : massN x β 0 ≤ ∑ k ∈ range (n + 1), massN x β k :=
      single_le_sum (f := massN x β) (fun i _ => hm i) (mem_range.2 (Nat.succ_pos n))
    rw [massN_zero] at this
    nlinarith
  have h2 : r / 2 * ∑ i ∈ range n, 1 / √‖β i‖ ≤ ∑ k ∈ range (n + 1), massN x β k := by
    have h3 : ∀ i ∈ range n, r / 2 * (1 / √‖β i‖) ≤ (massN x β i + massN x β (i + 1)) / 2 := by
      intro i _
      have h4 := Real.sqrt_pos.2 (hβ0 i)
      have h5 := bprod_pos hβ0 i
      rw [mul_one_div, div_le_iff₀ h4, mul_comm _ (√‖β i‖)]
      refine le_trans ?_ (cross_le hβ0 i)
      refine (h0 i).trans ?_
      have h6 := re_le_norm (den x β (i + 1) * (starRingEnd ℂ) (den x β i))
      rw [norm_mul, norm_conj, mul_comm ‖den x β (i + 1)‖] at h6
      have h7 := div_le_div_of_nonneg_right h6 h5.le
      have h8 : 0 ≤ r / 4 * massN x β i := mul_nonneg (by linarith) (hm i)
      rw [growthN]
      linarith
    rw [mul_sum]
    refine (sum_le_sum h3).trans ?_
    rw [← Finset.sum_div, sum_add_distrib]
    have h4 := sum_range_succ (massN x β) n
    have h5 := sum_range_succ' (massN x β) n
    have h6 := hm 0
    have h7 := hm n
    linarith
  have h3 := h0 n
  have h4 := (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ r / 2)).trans (h1 n)
  rw [lower]
  linarith

lemma den_ne_zero_near (hβ : NearPos r β) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re) (n : ℕ) :
    den x β n ≠ 0 := by
  intro h
  have h1 := lower_le_growthN hβ0 hβ hr hx n
  have h2 := lower_pos (β := fun n => ‖β n‖) (half_pos hr) n
  rw [growthN, massN, h] at h1
  simp at h1
  linarith

lemma norm_approx_sub_quot_le_near (hβ : NearPos r β) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re)
    (n k : ℕ) :
    ‖approx x β (n + 1 + k) - num x β (n + 1) / den x β (n + 1)‖ ≤
      1 / lower (fun n => ‖β n‖) (r / 2) n := by
  rw [approx_eq_tail n k fun j _ => tail_ne_zero_near hβ hr hx _ _]
  set t := tail x β (n + 1) k
  have ht : r / 2 ≤ t.re := tail_re_near hβ hr hx _ _
  have hπ := bprod_pos hβ0 n
  have hβn := hβ0 n
  have hl := lower_pos (β := fun n => ‖β n‖) (half_pos hr) n
  have hb0 : den x β (n + 1) ≠ 0 := den_ne_zero_near hβ0 hβ hr hx _
  have h1 : ‖β n‖ * bprod (fun n => ‖β n‖) n * lower (fun n => ‖β n‖) (r / 2) n ≤
      ‖den x β (n + 1)‖ * ‖t * den x β (n + 1) + β n * den x β n‖ := by
    have h2 := re_step (x := x) hβ0 hβ hr n t
    have h3 := re_le_norm ((t * den x β (n + 1) + β n * den x β n) *
      (starRingEnd ℂ) (den x β (n + 1)))
    rw [norm_mul, norm_conj, mul_comm ‖t * den x β (n + 1) + β n * den x β n‖] at h3
    refine le_trans ?_ (h2.trans h3)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 := lower_le_growthN hβ0 hβ hr hx n
    have h5 := mul_nonneg (by linarith : 0 ≤ t.re - r / 8) (massN_nonneg (x := x) hβ0 (n + 1))
    have h6 := mul_nonneg (by linarith : 0 ≤ r / 8) (massN_nonneg (x := x) hβ0 n)
    linarith
  have h4 : t * den x β (n + 1) + β n * den x β n ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at h1
    have : 0 < ‖β n‖ * bprod (fun n => ‖β n‖) n * lower (fun n => ‖β n‖) (r / 2) n := by
      positivity
    linarith
  have h5 : (t * num x β (n + 1) + β n * num x β n) / (t * den x β (n + 1) + β n * den x β n) -
      num x β (n + 1) / den x β (n + 1) =
      -((-1) ^ n * (β n * ∏ i ∈ range n, β i)) /
        (den x β (n + 1) * (t * den x β (n + 1) + β n * den x β n)) := by
    have h6 := num_den_det (x := x) (β := β) n
    rw [div_sub_div _ _ h4 hb0, div_eq_div_iff (mul_ne_zero h4 hb0) (mul_ne_zero hb0 h4)]
    linear_combination
      (-β n * den x β (n + 1) * (t * den x β (n + 1) + β n * den x β n)) * h6
  have h6 : ‖∏ i ∈ range n, β i‖ = bprod (fun n => ‖β n‖) n := norm_prod _ _
  rw [h5, norm_div, norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
    norm_mul, h6]
  have h8 : 0 < ‖den x β (n + 1)‖ * ‖t * den x β (n + 1) + β n * den x β n‖ := by positivity
  rw [div_le_div_iff₀ h8 hl, one_mul]
  exact h1

/-- Two truncations with at least `n + 1` levels differ by at most `2 / lower |β| (r/2) n`, a
sequence that depends only on `β` and on the lower bound `r` for `Re x_n`. -/
theorem norm_approx_sub_le_near (hβ : NearPos r β) (hr : 0 < r) (hx : ∀ n, r ≤ (x n).re)
    {n N M : ℕ} (hN : n + 1 ≤ N) (hM : n + 1 ≤ M) :
    ‖approx x β N - approx x β M‖ ≤ 2 / lower (fun n => ‖β n‖) (r / 2) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hM
  have h1 := norm_approx_sub_quot_le_near hβ0 hβ hr hx n k
  have h2 := norm_approx_sub_quot_le_near hβ0 hβ hr hx n l
  have h4 := norm_sub_le_norm_sub_add_norm_sub (approx x β (n + 1 + k))
    (num x β (n + 1) / den x β (n + 1)) (approx x β (n + 1 + l))
  rw [norm_sub_rev (_ / _)] at h4
  calc _ ≤ _ := h4
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

end Near

/-! ### Dominated partial denominators -/

section Dominated

variable {x β S B : ℕ → ℂ} {b : ℕ → ℝ}

/-- If `|x_{n+1}| ≥ b_n + b_{n+1} + δ` for large `n`, where `|β_n| = b_n²` and `∑ 1/b_n = ∞`, and if
a solution `S` of `y_{n+2} = x_{n+1} y_{n+1} + β_n y_n` satisfies `S_n/(b₀ ⋯ b_{n-1}) → 0`, then
`B_n ≠ 0` for large `n` and `S_n/B_n → 0` for every solution `B` that is not proportional to `S`. -/
theorem dominated (hb : ∀ n, 0 < b n) (hβ : ∀ n, ‖β n‖ = b n ^ 2) {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ᶠ n in atTop, b n + b (n + 1) + δ ≤ ‖x (n + 1)‖)
    (hdiv : ¬ Summable fun n => 1 / b n)
    (hS : ∀ n, S (n + 2) = x (n + 1) * S (n + 1) + β n * S n)
    (hB : ∀ n, B (n + 2) = x (n + 1) * B (n + 1) + β n * B n)
    (hw : S 1 * B 0 - S 0 * B 1 ≠ 0)
    (hs : Tendsto (fun n => ‖S n‖ / bprod b n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, B n ≠ 0) ∧ Tendsto (fun n => S n / B n) atTop (𝓝 0) := by
  have hq : ∀ n, 0 < bprod b n := bprod_pos hb
  set p : ℕ → ℝ := fun n => ‖B n‖ / bprod b n with hp
  set s : ℕ → ℝ := fun n => ‖S n‖ / bprod b n with hsdef
  have hp0 : ∀ n, 0 ≤ p n := fun n => div_nonneg (norm_nonneg _) (hq n).le
  have hs0 : ∀ n, 0 ≤ s n := fun n => div_nonneg (norm_nonneg _) (hq n).le
  have eB : ∀ n, ‖B n‖ = p n * bprod b n := fun n => (div_mul_cancel₀ _ (hq n).ne').symm
  have eS : ∀ n, ‖S n‖ = s n * bprod b n := fun n => (div_mul_cancel₀ _ (hq n).ne').symm
  -- the Casoratian
  set c := ‖S 1 * B 0 - S 0 * B 1‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 hw
  have cas : ∀ n, ‖S (n + 1) * B n - S n * B (n + 1)‖ = c * bprod b n ^ 2 := by
    intro n
    induction n with
    | zero => simp [hc]
    | succ n ih =>
      have e : S (n + 1 + 1) * B (n + 1) - S (n + 1) * B (n + 1 + 1) =
          -β n * (S (n + 1) * B n - S n * B (n + 1)) := by
        rw [show n + 1 + 1 = n + 2 by ring, hS, hB]; ring
      rw [e, norm_mul, norm_neg, ih, hβ, bprod_succ]; ring
  have cas2 : ∀ n, c / b n ≤ s (n + 1) * p n + s n * p (n + 1) := by
    intro n
    have h1 := norm_sub_le (S (n + 1) * B n) (S n * B (n + 1))
    rw [cas, norm_mul, norm_mul, eB, eB, eS, eS, bprod_succ] at h1
    have h2 : 0 < bprod b n ^ 2 := pow_pos (hq n) 2
    rw [div_le_iff₀ (hb n)]
    refine le_of_mul_le_mul_right ?_ h2
    linarith
  obtain ⟨K, hK⟩ := eventually_atTop.1 hx
  -- the differences `b_n (p_{n+1} - p_n)` increase
  set D : ℕ → ℝ := fun n => b n * (p (n + 1) - p n) with hD
  have hstep : ∀ n, K ≤ n → D n + δ * p (n + 1) ≤ D (n + 1) := by
    intro n hn
    have h1 : ‖x (n + 1)‖ * ‖B (n + 1)‖ ≤ ‖B (n + 2)‖ + b n ^ 2 * ‖B n‖ := by
      rw [← norm_mul, ← hβ, ← norm_mul]
      have : x (n + 1) * B (n + 1) = B (n + 2) - β n * B n := by rw [hB]; ring
      rw [this]
      exact norm_sub_le _ _
    have h2 := (mul_le_mul_of_nonneg_right (hK n hn) (norm_nonneg (B (n + 1)))).trans h1
    rw [eB, eB, eB, show n + 2 = n + 1 + 1 by ring, bprod_succ (n + 1), bprod_succ n] at h2
    have h3 : 0 < bprod b n * b n := mul_pos (hq n) (hb n)
    have h4 : (b n + b (n + 1) + δ) * p (n + 1) ≤ b (n + 1) * p (n + 1 + 1) + b n * p n := by
      refine le_of_mul_le_mul_right ?_ h3
      linarith
    simp only [hD]
    linarith
  by_cases hcase : ∃ n, K ≤ n ∧ 0 ≤ D n
  · -- `|B_n|/(b₀ ⋯ b_{n-1})` does not decrease from some index on
    obtain ⟨m, hm, hm0⟩ := hcase
    have h1 : ∀ n, m ≤ n → 0 ≤ D n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hm0
      | succ n hn ih =>
        have := hstep n (hm.trans hn)
        have := mul_nonneg hδ.le (hp0 (n + 1))
        linarith
    have h2 : ∀ n, m ≤ n → p n ≤ p (n + 1) := fun n hn => by
      have := nonneg_of_mul_nonneg_right (h1 n hn) (hb n)
      linarith
    have h3 : 0 < p (m + 1) := by
      refine lt_of_le_of_ne (hp0 _) fun h => ?_
      have h4 := cas2 m
      have h5 : p m = 0 := le_antisymm (h ▸ h2 m le_rfl) (hp0 m)
      rw [← h, h5, mul_zero, mul_zero, add_zero] at h4
      have : 0 < c / b m := div_pos hc0 (hb m)
      linarith
    have h4 : ∀ n, m + 1 ≤ n → p (m + 1) ≤ p n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact ih.trans (h2 n (by omega))
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_ge_atTop (m + 1)] with n hn h
      have := h4 n hn
      have h5 : p n = 0 := by simp [hp, h]
      linarith
    · have h5 := hs.div_const (p (m + 1))
      rw [zero_div] at h5
      refine squeeze_zero_norm' ?_ h5
      filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      rw [norm_div, eS, eB, mul_div_mul_right _ _ (hq n).ne']
      exact div_le_div_of_nonneg_left (hs0 n) h3 (h4 n hn)
  · -- otherwise `|B_n|/(b₀ ⋯ b_{n-1})` is summable, against the Casoratian
    exfalso
    push Not at hcase
    have h1 : ∀ n, δ * ∑ k ∈ range n, p (K + k + 1) ≤ D (K + n) - D K := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, mul_add]
        have := hstep (K + n) (by omega)
        rw [show K + (n + 1) = K + n + 1 by ring]
        linarith
    have h2 : Summable fun k => p (K + k + 1) := by
      refine summable_of_sum_range_le (c := -D K / δ) (fun k => hp0 _) fun n => ?_
      rw [le_div_iff₀ hδ, mul_comm]
      have := hcase (K + n) (by omega)
      linarith [h1 n]
    have h3 : Summable p := by
      refine (summable_nat_add_iff (K + 1)).1 (h2.congr fun k => ?_)
      congr 1; ring
    obtain ⟨M, hM⟩ := hs.bddAbove_range
    have h4 : ∀ n, s n ≤ M := fun n => hM ⟨n, rfl⟩
    have h5 : Summable fun n => M * p n + M * p (n + 1) :=
      (h3.mul_left M).add (((summable_nat_add_iff 1).2 h3).mul_left M)
    have h6 : Summable fun n => c / b n := by
      refine Summable.of_nonneg_of_le (fun n => (div_pos hc0 (hb n)).le) (fun n => ?_) h5
      exact (cas2 n).trans (add_le_add (mul_le_mul_of_nonneg_right (h4 _) (hp0 _))
        (mul_le_mul_of_nonneg_right (h4 _) (hp0 _)))
    refine hdiv ((h6.mul_left (1 / c)).congr fun n => ?_)
    field_simp

end Dominated

end NAKFractions
