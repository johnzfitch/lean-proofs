/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", equation (13): tools for Gauss's
continued fraction in the cut plane.

* `worpitzky`: the fraction `1/(1 - c₀/(1 - c₁/(1 - ⋯)))` converges when `|c_n| ≤ q/4`, `q < 1`,
  with an error bound that depends on `q` only.
* The functions `F_{2m} = ₂F₁(a+m,b+m;c+2m;z)`, `F_{2m+1} = ₂F₁(a+m,b+m+1;c+2m+1;z)` of the paper's
  proof of Theorem 3.2, for `z` in the cut plane (`gaussFam`), their recurrence, and the identity
  `F₁ B_n - F₀ A_n = α₁⋯α_n zⁿ F_{n+1}` (`gauss_identity`).
* `α_n → 1/4`, and a condition for `α_n ≠ 0`.
-/
import NAKFractions.HyperCut
import NAKFractions.KAxis

namespace NAKFractions

open Finset Filter Topology Complex

/-! ### Worpitzky's theorem -/

section Worpitzky

variable {c : ℕ → ℂ} {q : ℝ}

/-- For `|c_n| ≤ q/4 ≤ 1/4` the denominators of `1/(1 - c₀/(1 - c₁/(1 - ⋯)))` satisfy
`|B_{n+1}| ≥ |B_n|/2 > 0`. -/
lemma worpitzky_den (hq : q ≤ 1) (hc : ∀ n, ‖c n‖ ≤ q / 4) (n : ℕ) :
    0 < ‖den (fun _ => 1) (fun n => -c n) n‖ ∧ ‖den (fun _ => 1) (fun n => -c n) n‖ / 2 ≤
      ‖den (fun _ => 1) (fun n => -c n) (n + 1)‖ := by
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by linarith, ?_⟩
    rw [show n + 1 + 1 = n + 2 by ring, den_add_two, one_mul, neg_mul, ← sub_eq_add_neg]
    have h3 := norm_sub_norm_le (den (fun _ => 1) (fun n => -c n) (n + 1))
      (c n * den (fun _ => 1) (fun n => -c n) n)
    rw [norm_mul] at h3
    have h4 : ‖c n‖ ≤ 1 / 4 := (hc n).trans (by linarith)
    have h5 := mul_le_mul_of_nonneg_right h4 h1.le
    linarith

/-- **Worpitzky's theorem**, with an error bound: for `|c_n| ≤ q/4`, `q < 1`, two convergents of
`1/(1 - c₀/(1 - c₁/(1 - ⋯)))` with index at least `m` differ by at most `4q^m/(1-q)`. -/
theorem worpitzky (hq0 : 0 ≤ q) (hq : q < 1) (hc : ∀ n, ‖c n‖ ≤ q / 4) {m N M : ℕ} (hN : m ≤ N)
    (hM : m ≤ M) :
    ‖num (fun _ => 1) (fun n => -c n) N / den (fun _ => 1) (fun n => -c n) N -
      num (fun _ => 1) (fun n => -c n) M / den (fun _ => 1) (fun n => -c n) M‖ ≤
        4 * q ^ m / (1 - q) := by
  set A := num (fun _ => (1 : ℂ)) (fun n => -c n) with hA
  set B := den (fun _ => (1 : ℂ)) (fun n => -c n) with hB
  have hB0 : ∀ n, 0 < ‖B n‖ := fun n => (worpitzky_den hq.le hc n).1
  have hB1 : ∀ n, ‖B n‖ / 2 ≤ ‖B (n + 1)‖ := fun n => (worpitzky_den hq.le hc n).2
  have hB2 : ∀ n, (1 / 2 : ℝ) ^ n ≤ ‖B n‖ := by
    intro n
    induction n with
    | zero => simp [hB]
    | succ n ih => rw [pow_succ]; linarith [hB1 n]
  have h1q : 0 < 1 - q := sub_pos.2 hq
  have step : ∀ n, ‖A (n + 1) / B (n + 1) - A n / B n‖ ≤ 2 * q ^ n := by
    intro n
    have e : A (n + 1) / B (n + 1) - A n / B n =
        ((-1) ^ n * ∏ i ∈ range n, -c i) / (B (n + 1) * B n) := by
      rw [← num_den_det (x := fun _ => (1 : ℂ)) (β := fun n => -c n) n,
        div_sub_div _ _ (norm_pos_iff.1 (hB0 _)) (norm_pos_iff.1 (hB0 _))]
      ring
    have h2 : ‖∏ i ∈ range n, -c i‖ ≤ (q / 4) ^ n := by
      rw [norm_prod]
      calc ∏ i ∈ range n, ‖-c i‖ ≤ ∏ _i ∈ range n, q / 4 :=
            prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
              rw [norm_neg]; exact hc i
        _ = _ := by rw [prod_const, card_range]
    have h3 : (1 / 4 : ℝ) ^ n / 2 ≤ ‖B (n + 1)‖ * ‖B n‖ := by
      have h4 : (1 / 2 : ℝ) ^ n / 2 ≤ ‖B (n + 1)‖ := by
        have := hB2 (n + 1); rw [pow_succ] at this; linarith
      calc (1 / 4 : ℝ) ^ n / 2 = (1 / 2) ^ n / 2 * (1 / 2) ^ n := by
            rw [div_mul_eq_mul_div, ← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul h4 (hB2 n) (by positivity) (norm_nonneg _)
    rw [e, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      div_le_iff₀ (mul_pos (hB0 _) (hB0 _))]
    refine h2.trans ?_
    calc (q / 4) ^ n = 2 * q ^ n * ((1 / 4) ^ n / 2) := by
          rw [div_eq_mul_one_div, mul_pow]; ring
      _ ≤ _ := by gcongr
  have tel : ∀ k, ‖A (m + k) / B (m + k) - A m / B m‖ ≤ 2 * q ^ m * (1 - q ^ k) / (1 - q) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := norm_add_le (A (m + k + 1) / B (m + k + 1) - A (m + k) / B (m + k))
        (A (m + k) / B (m + k) - A m / B m)
      rw [sub_add_sub_cancel] at h2
      refine (h2.trans (add_le_add (step _) ih)).trans (le_of_eq ?_)
      field_simp
      ring
  have tel' : ∀ N, m ≤ N → ‖A N / B N - A m / B m‖ ≤ 2 * q ^ m / (1 - q) := by
    intro N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    refine (tel k).trans (div_le_div_of_nonneg_right ?_ h1q.le)
    have := pow_nonneg hq0 k
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (A N / B N) (A m / B m) (A M / B M)
  rw [norm_sub_rev (A m / B m)] at h2
  refine (h2.trans (add_le_add (tel' N hN) (tel' M hM))).trans (le_of_eq ?_)
  ring

end Worpitzky

/-! ### The functions `F_n` and the convergents -/

/-- The numerators `A_n` of `1/(1 - α₁z/(1 - α₂z/(1 - ⋯)))`, with `A₀ = 0`, `A₁ = 1`. -/
noncomputable def gaussNum (a b c z : ℂ) (n : ℕ) : ℂ :=
  num (fun _ => 1) (fun n => -(gaussCoeff a b c (n + 1) * z)) n

/-- The denominators `B_n` of `1/(1 - α₁z/(1 - α₂z/(1 - ⋯)))`, with `B₀ = B₁ = 1`. -/
noncomputable def gaussDen (a b c z : ℂ) (n : ℕ) : ℂ :=
  den (fun _ => 1) (fun n => -(gaussCoeff a b c (n + 1) * z)) n

/-- `F_{2m} = ₂F₁(a+m, b+m; c+2m; z)` and `F_{2m+1} = ₂F₁(a+m, b+m+1; c+2m+1; z)`. -/
noncomputable def gaussFam (a b c : ℂ) (n : ℕ) : ℂ → ℂ :=
  hyperF (a + (n / 2 : ℕ)) (b + ((n + 1) / 2 : ℕ)) (c + n)

section Gauss

variable {a b c : ℂ}

lemma shift_ne (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) : ∀ k : ℕ, c + n ≠ -k := fun k h =>
  hc (n + k) (by push_cast; linear_combination h)

lemma gaussFam_zero (a b c : ℂ) : gaussFam a b c 0 = hyperF a b c := by
  simp [gaussFam]

lemma gaussFam_one (a b c : ℂ) : gaussFam a b c 1 = hyperF a (b + 1) (c + 1) := by
  simp [gaussFam]

/-- `F_n = F_{n+1} - α_{n+1} z F_{n+2}` on the cut plane. -/
lemma gaussFam_rec (hc : ∀ k : ℕ, c ≠ -k) {z : ℂ} (hz : z ∈ cutPlane) (n : ℕ) :
    gaussFam a b c n z = gaussFam a b c (n + 1) z -
      gaussCoeff a b c (n + 1) * z * gaussFam a b c (n + 2) z := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := hyperF_rec (a + m) (b + m) (shift_ne hc (2 * m)) hz
    rw [gaussFam, gaussFam, gaussFam, show 2 * m / 2 = m by omega,
      show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 2 + 1) / 2 = m + 1 by omega, h,
      gaussCoeff_odd]
    push_cast
    rw [show c + (2 * m + 1 : ℂ) = c + 2 * m + 1 by ring,
      show c + (2 * m + 2 : ℂ) = c + 2 * m + 2 by ring, ← add_assoc, ← add_assoc,
      show c + 2 * m - (b + m) = c - b + m by ring]
  · have hc1 := shift_ne hc (2 * m + 1)
    have h := hyperF_rec (b + (m + 1 : ℕ)) (a + m) hc1 hz
    have hc2 := add_one_ne hc1
    have hc3 := add_one_ne hc2
    rw [show c + ((2 * m + 1 : ℕ) : ℂ) + 1 + 1 = c + ((2 * m + 1 : ℕ) : ℂ) + 2 by ring] at hc3
    rw [hyperF_symm _ _ hc1 hz, hyperF_symm _ _ hc2 hz, hyperF_symm _ _ hc3 hz] at h
    rw [gaussFam, gaussFam, gaussFam, show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 2 + 1) / 2 = m + 1 + 1 by omega,
      h, show 2 * m + 1 + 1 = 2 * m + 2 by ring, gaussCoeff_even]
    push_cast
    rw [show c + (2 * m + 1 : ℂ) = c + 2 * m + 1 by ring,
      show c + (2 * m + 2 : ℂ) = c + 2 * m + 1 + 1 by ring,
      show c + (2 * m + 1 + 2 : ℂ) = c + 2 * m + 1 + 2 by ring, ← add_assoc, ← add_assoc,
      ← add_assoc, ← add_assoc, show c + 2 * m + 1 - (a + m) = c - a + m + 1 by ring,
      show c + 2 * m + 1 + 1 = c + 2 * m + 2 by ring]

/-- `F₁ B_n - F₀ A_n = α₁ ⋯ α_n zⁿ F_{n+1}`, the identity of the paper's proof. -/
lemma gauss_identity (hc : ∀ k : ℕ, c ≠ -k) {z : ℂ} (hz : z ∈ cutPlane) (n : ℕ) :
    hyperF a (b + 1) (c + 1) z * gaussDen a b c z n - hyperF a b c z * gaussNum a b c z n =
      (∏ i ∈ range n, gaussCoeff a b c (i + 1)) * z ^ n * gaussFam a b c (n + 1) z := by
  rw [← gaussFam_zero a b c, ← gaussFam_one, gaussNum, gaussDen]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have := gaussFam_rec (a := a) (b := b) hc hz 0
    simp only [zero_add, num_one, den_one, prod_range_one] at this ⊢
    linear_combination -this
  | more n h1 h2 =>
    have h3 := gaussFam_rec (a := a) (b := b) hc hz (n + 1)
    rw [num_add_two, den_add_two, prod_range_succ, prod_range_succ]
    rw [prod_range_succ] at h2
    simp only [show n + 2 + 1 = n + 1 + 2 by ring]
    linear_combination h2 - gaussCoeff a b c (n + 1) * z * h1 -
      (∏ i ∈ range n, gaussCoeff a b c (i + 1)) * gaussCoeff a b c (n + 1) * z ^ (n + 1) * h3

/-- `α_n → 1/4`. -/
lemma tendsto_gaussCoeff (a b c : ℂ) : Tendsto (gaussCoeff a b c) atTop (𝓝 (1 / 4)) := by
  have t : Tendsto (fun n : ℕ => n / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  have h0 : Tendsto (fun m : ℕ => ((m : ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have lin : ∀ p q u v : ℂ, Tendsto (fun m : ℕ => (p + m) * (q + m) / ((u + 2 * m) * (v + 2 * m)))
      atTop (𝓝 (1 / 4)) := by
    intro p q u v
    have e : ∀ s l : ℂ, Tendsto (fun m : ℕ => s * (m : ℂ)⁻¹ + l) atTop (𝓝 l) := fun s l => by
      simpa using (h0.const_mul s).add_const l
    have h := ((e p 1).mul (e q 1)).div ((e u 2).mul (e v 2)) (by norm_num)
    rw [show (1 * 1 : ℂ) / (2 * 2) = 1 / 4 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [Pi.div_apply]
    rw [← mul_div_mul_right _ _ (pow_ne_zero 2 hm')]
    congr 1 <;> field_simp
  have h1 := (lin a (c - b) c (c + 1)).comp t
  have h2 := (lin b (c - a) (c - 1) c).comp t
  rw [tendsto_nhds] at h1 h2 ⊢
  intro U hU hm
  filter_upwards [h1 U hU hm, h2 U hU hm] with n n1 n2
  rw [Set.mem_preimage] at n1 n2 ⊢
  simp only [Function.comp] at n1 n2
  rw [gaussCoeff]
  split_ifs
  · rwa [show c + 2 * ((n / 2 : ℕ) : ℂ) + 1 = c + 1 + 2 * ((n / 2 : ℕ) : ℂ) by ring]
  · rwa [show c + 2 * ((n / 2 : ℕ) : ℂ) - 1 = c - 1 + 2 * ((n / 2 : ℕ) : ℂ) by ring]

/-- The coefficients (14) are not zero when none of `a`, `c - b`, `b + 1`, `c - a + 1` is one of
`0, -1, -2, …`. -/
lemma gaussCoeff_ne (hc : ∀ k : ℕ, c ≠ -k) (ha : ∀ k : ℕ, a ≠ -k) (hcb : ∀ k : ℕ, c - b ≠ -k)
    (hb : ∀ k : ℕ, b + 1 ≠ -k) (hca : ∀ k : ℕ, c - a + 1 ≠ -k) (n : ℕ) :
    gaussCoeff a b c (n + 1) ≠ 0 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 := add_nat_ne hc (2 * m)
    have h2 := add_nat_ne hc (2 * m + 1)
    push_cast at h1 h2
    rw [← add_assoc] at h2
    rw [gaussCoeff_odd]
    exact div_ne_zero (mul_ne_zero (add_nat_ne ha m) (add_nat_ne hcb m)) (mul_ne_zero h1 h2)
  · have h1 := add_nat_ne hc (2 * m + 1)
    have h2 := add_nat_ne hc (2 * m + 2)
    push_cast at h1 h2
    rw [← add_assoc] at h1 h2
    have h3 := add_nat_ne hb m
    have h4 := add_nat_ne hca m
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, gaussCoeff_even]
    exact div_ne_zero (mul_ne_zero (by rwa [add_right_comm]) (by rwa [add_right_comm]))
      (mul_ne_zero h1 h2)

end Gauss

end NAKFractions
