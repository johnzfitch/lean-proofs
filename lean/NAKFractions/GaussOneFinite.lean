/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", equation (13) at `z = 1`, when the
fraction is finite and `₂F₁(a,b+1;c+1;1) = 0`.

`gauss_fraction_one_finite` says that a finite fraction has the value of the ratio in (13). At
`z = 1` both hypergeometric values can be `0`; this happens when `c - b` or `c - a + 1` is one of
`0, -1, -2, …`. Then the ratio is not defined, which the paper excludes with the words "none of the
values involved vanishes". Here the value of the fraction is computed in this case: it is `c/b`. The
proof uses a closed form at `z = 1`, `c B_n - b A_n = c ∏_{i<n} e_i/(c+i)` with
`e_{2k} = c-b+k`, `e_{2k+1} = c-a+1+k` (`gauss_one_closed`).
-/
import NAKFractions.GaussOne

namespace NAKFractions

open Finset Complex

variable {a b c : ℂ}

/-- The factors `c-b, c-a+1, c-b+1, c-a+2, …` of `gauss_one_closed`. -/
noncomputable def oneFac (a b c : ℂ) (i : ℕ) : ℂ :=
  if i % 2 = 0 then c - b + (i / 2 : ℕ) else c - a + 1 + (i / 2 : ℕ)

lemma oneFac_even (a b c : ℂ) (m : ℕ) : oneFac a b c (2 * m) = c - b + m := by
  rw [oneFac, ite_eq_left (by omega), show 2 * m / 2 = m by omega]

lemma oneFac_odd (a b c : ℂ) (m : ℕ) : oneFac a b c (2 * m + 1) = c - a + 1 + m := by
  rw [oneFac, ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega]

/-- `e_i e_{i+1}/((c+i)(c+i+1)) = e_i/(c+i) - α_{i+1}` for the factors `e_i`. -/
lemma oneFac_step (hc : ∀ k : ℕ, c ≠ -k) (i : ℕ) :
    oneFac a b c i / (c + i) * (oneFac a b c (i + 1) / (c + (i + 1 : ℕ))) =
      oneFac a b c i / (c + i) - gaussCoeff a b c (i + 1) := by
  have h1 := add_nat_ne hc i
  have h2 := add_nat_ne hc (i + 1)
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [oneFac_even, oneFac_odd, gaussCoeff_odd]
    push_cast at h1 h2 ⊢
    rw [← add_assoc] at h2 ⊢
    rw [div_mul_div_comm, eq_sub_iff_add_eq, ← add_div, div_eq_div_iff (mul_ne_zero h1 h2) h1]
    ring
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, oneFac_even, oneFac_odd,
      show 2 * (m + 1) = 2 * m + 2 by ring, gaussCoeff_even]
    push_cast at h1 h2 ⊢
    rw [show c + (2 * m + 1 + 1 : ℂ) = c + 2 * m + 2 by ring] at h2
    rw [← add_assoc] at h1
    rw [show c + (2 * m + 1 : ℂ) = c + 2 * m + 1 by ring,
      show c + (2 * m + 2 : ℂ) = c + 2 * m + 2 by ring, div_mul_div_comm, eq_sub_iff_add_eq,
      ← add_div, div_eq_div_iff (mul_ne_zero h1 h2) h1]
    ring

/-- At `z = 1`, for all complex `a`, `b`:
`c B_n - b A_n = c ∏_{i<n} e_i/(c+i)` with `e_{2k} = c-b+k` and `e_{2k+1} = c-a+1+k`. -/
lemma gauss_one_closed (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    c * gaussDen a b c 1 n - b * gaussNum a b c 1 n =
      c * ∏ i ∈ range n, oneFac a b c i / (c + i) := by
  rw [gaussNum, gaussDen]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h0 : c ≠ 0 := by simpa using hc 0
    have := oneFac_even a b c 0
    simp only [mul_zero, Nat.cast_zero, add_zero] at this
    simp only [prod_range_one, num_one, den_one, Nat.cast_zero, add_zero, this]
    field_simp
  | more n h1 h2 =>
    have h3 := oneFac_step (a := a) (b := b) hc n
    rw [num_add_two, den_add_two, prod_range_succ, prod_range_succ, mul_assoc (∏ _ ∈ _, _), h3]
    rw [prod_range_succ] at h2
    linear_combination h2 - gaussCoeff a b c (n + 1) * h1

/-- The case `₂F₁(a,b+1;c+1;1) = 0` of `gauss_fraction_one_finite`. It occurs when `c - b` or
`c - a + 1` is one of `0, -1, -2, …`. Then `₂F₁(a,b;c;1)` is `0` too, so the ratio in (13) is not
defined at `z = 1`, and the value of the finite fraction is `c/b`. An example is `c = b`, where the
fraction is `1` and `₂F₁(a,b;b;1) = 0` for `Re a < 0`. -/
theorem gauss_fraction_one_finite_zero (hc : ∀ k : ℕ, c ≠ -k) (h : a.re + b.re < c.re) {n : ℕ}
    (h0 : gaussCoeff a b c (n + 1) = 0) (hα : ∀ i < n, gaussCoeff a b c (i + 1) ≠ 0)
    (h1 : ₂F₁ a (b + 1) (c + 1) (1 : ℂ) = 0) :
    ₂F₁ a b c (1 : ℂ) = 0 ∧ gaussDen a b c 1 (n + 1) ≠ 0 ∧
      gaussNum a b c 1 (n + 1) / gaussDen a b c 1 (n + 1) = c / b := by
  have hd : 0 < (c - a - b).re := by rw [sub_re, sub_re]; linarith
  have gd := Gamma_ne_zero_of_re_pos hd
  have c0 : c ≠ 0 := by simpa using hc 0
  -- one of `c - b`, `c - a + 1` is a pole of the Gamma function
  have hp : ∃ k : ℕ, c - b = -k ∨ c - a + 1 = -k := by
    rw [gauss_sum_general (add_one_ne hc) (by simp only [add_re, one_re]; linarith),
      show c + 1 - a - (b + 1) = c - a - b by ring, show c + 1 - (b + 1) = c - b by ring,
      show c + 1 - a = c - a + 1 by ring, div_eq_zero_iff, mul_eq_zero, mul_eq_zero] at h1
    rcases h1 with (h1 | h1) | h1 | h1
    · obtain ⟨k, hk⟩ := (Gamma_eq_zero_iff _).1 h1
      exact absurd hk (add_one_ne hc k)
    · exact absurd h1 gd
    · obtain ⟨k, hk⟩ := (Gamma_eq_zero_iff _).1 h1
      exact ⟨k, Or.inr hk⟩
    · obtain ⟨k, hk⟩ := (Gamma_eq_zero_iff _).1 h1
      exact ⟨k, Or.inl hk⟩
  have hF0 : ₂F₁ a b c (1 : ℂ) = 0 := by
    rw [gauss_sum_general hc h]
    obtain ⟨k, hk | hk⟩ := hp
    · rw [hk, Gamma_neg_nat_eq_zero, mul_zero, div_zero]
    · rw [show c - a = -(k + 1 : ℕ) by push_cast; linear_combination hk, Gamma_neg_nat_eq_zero,
        zero_mul, div_zero]
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk | hk⟩ := hp
    · exact hc k (by linear_combination hk)
    · have h2 := congr_arg re hk
      simp only [add_re, sub_re, one_re, neg_re, natCast_re, zero_re] at h2 h
      linarith [k.cast_nonneg (α := ℝ)]
  -- one of the factors `e_0, …, e_n` is zero
  have he : ∃ i ≤ n, oneFac a b c i = 0 := by
    obtain ⟨k, hk⟩ := hp
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [gaussCoeff_odd, div_eq_zero_iff, mul_eq_zero] at h0
      have n1 := add_nat_ne hc (2 * m)
      have n2 := add_nat_ne hc (2 * m + 1)
      push_cast at n1 n2
      rw [← add_assoc] at n2
      rcases h0 with (h0 | h0) | h0
      · have ha : a = -m := by linear_combination h0
        rcases hk with hk | hk
        · refine ⟨2 * k, ?_, by rw [oneFac_even, hk]; ring⟩
          have h2 := congr_arg re hk
          have h3 := congr_arg re ha
          simp only [sub_re, neg_re, natCast_re] at h2 h3
          have : (k : ℝ) < m := by linarith
          have : k < m := by exact_mod_cast this
          omega
        · exact absurd (show c = -((m + k + 1 : ℕ) : ℂ) by push_cast; linear_combination hk + ha)
            (hc _)
      · exact ⟨2 * m, le_rfl, by rw [oneFac_even, h0]⟩
      · exact absurd h0 (mul_ne_zero n1 n2)
    · rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, gaussCoeff_even, div_eq_zero_iff,
        mul_eq_zero] at h0
      have n1 := add_nat_ne hc (2 * m + 1)
      have n2 := add_nat_ne hc (2 * m + 2)
      push_cast at n1 n2
      rw [← add_assoc] at n1 n2
      rcases h0 with (h0 | h0) | h0
      · have ha : b = -(m + 1) := by linear_combination h0
        rcases hk with hk | hk
        · exact absurd (show c = -((m + k + 1 : ℕ) : ℂ) by push_cast; linear_combination hk + ha)
            (hc _)
        · refine ⟨2 * k + 1, ?_, by rw [oneFac_odd, hk]; ring⟩
          have h2 := congr_arg re hk
          have h3 := congr_arg re ha
          simp only [add_re, sub_re, neg_re, natCast_re, one_re] at h2 h3
          have : (k : ℝ) < m := by linarith
          have : k < m := by exact_mod_cast this
          omega
      · exact ⟨2 * m + 1, le_rfl, by rw [oneFac_odd]; linear_combination h0⟩
      · exact absurd h0 (mul_ne_zero n1 n2)
  have key : c * gaussDen a b c 1 (n + 1) = b * gaussNum a b c 1 (n + 1) := by
    obtain ⟨i, hi, hi0⟩ := he
    have h2 := gauss_one_closed a b hc (n + 1)
    rw [prod_eq_zero (i := i) (mem_range.2 (by omega)) (by rw [hi0, zero_div]), mul_zero] at h2
    linear_combination h2
  have hB : gaussDen a b c 1 (n + 1) ≠ 0 := by
    intro hB
    rw [hB, mul_zero] at key
    exact (gauss_fraction_one_finite hc h h0 hα).2.elim
      (fun hA => hA ((mul_eq_zero.1 key.symm).resolve_left hb)) fun hB' => hB' hB
  exact ⟨hF0, hB, by rw [div_eq_div_iff hB hb]; linear_combination -key⟩

end NAKFractions
