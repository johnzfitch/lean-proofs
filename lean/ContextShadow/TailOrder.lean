/-
"Every Context Casts a Shadow", the text after Theorem 5.6: for `R(y) = y` one has `|c_n|² ∼ n⁻⁴`,
so the tail `Σ_{λ_n > Λ} |c_n|²` is of the order `Λ^{-3/2}`.

The upper bound `|c_n| ≤ C/λ_n` is Corollary 5.8(i), and for odd `n` the coefficient is at least a
constant times `n⁻²` (`coef_id_odd`). The eigenvalues are between two multiples of `n²`. For the
lower bound the odd indices suffice. (For `k = -1` the coefficients with even `n` are of smaller
order.)
-/
import ContextShadow.ErrorHierarchy

namespace ContextShadow

open MeasureTheory Set RecencyOperator Real

variable {k ε Y : ℝ}

/-- `Σ_{m < n < N} n⁻⁴ ≤ m⁻³`. -/
lemma sum_tail_four {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ∑ n ∈ Finset.range N, {n : ℕ | m < n}.indicator (fun n => ((n : ℝ) ^ 4)⁻¹) n ≤
      ((m : ℝ) ^ 3)⁻¹ - (((max (N - 1) m : ℕ) : ℝ) ^ 3)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hN : m < N
    · obtain ⟨x, rfl⟩ : ∃ x, N = x + 1 := ⟨N - 1, by omega⟩
      have hx : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
      rw [indicator_of_mem (show x + 1 ∈ {n : ℕ | m < n} from hN)]
      rw [show max (x + 1 - 1) m = x by omega] at ih
      rw [show max (x + 1 + 1 - 1) m = x + 1 by omega]
      have h1 : (((x + 1 : ℕ) : ℝ) ^ 4)⁻¹ ≤ ((x : ℝ) ^ 3)⁻¹ - (((x + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
        push_cast
        rw [inv_sub_inv (by positivity) (by positivity), inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : ((x : ℝ) + 1) ^ 3 * (x ^ 3) ≤
            (x + 1) ^ 3 * ((x + 1) * (3 * x ^ 2 + 3 * x + 1)) := by
          gcongr
          nlinarith [pow_nonneg (zero_le_one.trans hx) 3]
        nlinarith
      linarith
    · rw [indicator_of_notMem (show N ∉ {n : ℕ | m < n} from hN), add_zero]
      rw [show max (N - 1) m = m by omega] at ih
      rw [show max (N + 1 - 1) m = m by omega]
      exact ih

/-- **The text after Theorem 5.6.** For `R(y) = y`, which lies in `H²` but does not satisfy the
Neumann conditions, the tail `Σ_{λ_n > Λ} |c_n|²` lies between two multiples of `Λ^{-3/2}` for all
`Λ ≥ λ_1`. -/
theorem identity_tail_order (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    ∃ c > 0, ∃ C > 0, ∀ Λ, lam k (log (Y / ε)) 1 ≤ Λ →
      let S := ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator
        (fun n => ‖coef k ε Y (fun y : ℝ => y) n‖ ^ 2) n
      c * Λ ^ (-(3 / 2) : ℝ) ≤ S ∧ S ≤ C * Λ ^ (-(3 / 2) : ℝ) := by
  obtain ⟨h, -⟩ := h2Dom_id (k := k) hε hY
  obtain ⟨A, hA, hodd⟩ := coef_id_odd k hε hY
  set L := log (Y / ε) with hLdef
  have hL : 0 < L := span_pos hε hY
  have hπ := pi_pos
  set a := π ^ 2 / L ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set D := (k - 1) ^ 2 / 4 + a with hD
  have hD0 : 0 < D := by positivity
  -- the eigenvalues grow quadratically
  have hl : ∀ n : ℕ, 1 ≤ n → a * (n : ℝ) ^ 2 ≤ lam k L n ∧ lam k L n ≤ D * (n : ℝ) ^ 2 := by
    intro n hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
    have h2 : 0 ≤ (k - 1) ^ 2 / 4 := by positivity
    have e : (n : ℝ) ^ 2 * π ^ 2 / L ^ 2 = a * n ^ 2 := by rw [ha]; ring
    rw [lam_of_ne_zero k L (by omega), e]
    constructor
    · linarith
    · rw [hD, add_mul]; nlinarith
  set K := modeC k ε Y * √(graphNormSq k ε Y (fun y : ℝ => y) (fun _ => (1 : ℝ))) with hK
  have hc : ∀ n : ℕ, 1 ≤ n → ‖coef k ε Y (fun y : ℝ => y) n‖ ^ 2 ≤
      (K ^ 2 / a ^ 2 + 1) * ((n : ℝ) ^ 4)⁻¹ := fun n hn => by
    have h1 := mode_decay hε hY h le_rfl (n := n) (by omega)
    have h2 := (hl n hn).1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : 0 < lam k L n := lt_of_lt_of_le (by positivity) h2
    have h4 : modeC k ε Y * (lam k L n)⁻¹ *
        √(graphNormSq k ε Y (fun y : ℝ => y) (fun _ => (1 : ℝ))) = K / lam k L n := by
      rw [hK]; ring
    rw [h4] at h1
    calc _ ≤ (K / lam k L n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = K ^ 2 / lam k L n ^ 2 := div_pow _ _ _
      _ ≤ K ^ 2 / (a * n ^ 2) ^ 2 := by gcongr
      _ = K ^ 2 / a ^ 2 * ((n : ℝ) ^ 4)⁻¹ := by field_simp
      _ ≤ _ := by gcongr; linarith
  set P := K ^ 2 / a ^ 2 + 1 with hP
  have hP0 : 0 < P := by positivity
  set B := 25 * (D + |k|) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨A ^ 2 / B ^ 2 * (a ^ (-(3 / 2) : ℝ))⁻¹, by positivity,
    P * ((4 * D) ^ (-(3 / 2) : ℝ))⁻¹, by positivity, fun Λ hΛ => ?_⟩
  have hΛ0 : 0 < Λ := (lam_pos k hL one_ne_zero).trans_le hΛ
  -- the largest `m` with `λ_m ≤ Λ`
  have hex : ∃ n : ℕ, Λ < lam k L (n + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Λ / a)
    refine ⟨n, lt_of_lt_of_le ?_ (hl (n + 1) (by omega)).1⟩
    rw [div_lt_iff₀ ha0] at hn
    push_cast
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg ha0.le this, mul_nonneg ha0.le (sq_nonneg (n : ℝ))]
  classical
  set m := Nat.find hex with hm
  have hm2 : Λ < lam k L (m + 1) := Nat.find_spec hex
  have hm1 : 1 ≤ m := by
    by_contra! h0
    have : m = 0 := by omega
    rw [this] at hm2
    exact absurd hm2 (not_lt.2 hΛ)
  have hm3 : lam k L m ≤ Λ := by
    have := Nat.find_min hex (m := m - 1) (by omega)
    rw [Nat.sub_add_cancel hm1] at this
    exact not_lt.1 this
  have hset : {n | Λ < lam k L n} = {n | m < n} := by
    ext n
    simp only [mem_ofPred_eq]
    constructor
    · intro h1
      exact (lam_strictMono k hL).lt_iff_lt.1 (hm3.trans_lt h1)
    · intro h1
      exact hm2.trans_le ((lam_strictMono k hL).monotone h1)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  -- `m⁻³` as a power of `m²`
  have hpow : ((m : ℝ) ^ 3)⁻¹ = ((m : ℝ) ^ 2) ^ (-(3 / 2) : ℝ) := by
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul hm0.le, ← rpow_neg hm0.le]
    norm_num
  intro S
  have hS : S = ∑' n, {n | m < n}.indicator
      (fun n => ‖coef k ε Y (fun y : ℝ => y) n‖ ^ 2) n := by rw [← hset]
  have hsum : Summable ({n | m < n}.indicator
      (fun n => ‖coef k ε Y (fun y : ℝ => y) n‖ ^ 2)) := by
    rw [← hset]
    exact (spectral_tail hε hY (h.formDom hε hY).1 hΛ0).1
  constructor
  · -- the lower bound
    have h1 : ∀ j ∈ Finset.range m, A ^ 2 / (B * (m : ℝ) ^ 2) ^ 2 ≤ {n | m < n}.indicator
        (fun n => ‖coef k ε Y (fun y : ℝ => y) n‖ ^ 2) (2 * (m + j) + 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [indicator_of_mem (show 2 * (m + j) + 1 ∈ {n | m < n} by simp only [mem_ofPred_eq]; omega),
        Real.norm_eq_abs, ← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_le_iff₀' (by positivity)]
      refine (hodd _ ⟨_, rfl⟩).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      have h2 := (hl (2 * (m + j) + 1) (by omega)).2
      have h3 : ((2 * (m + j) + 1 : ℕ) : ℝ) ≤ 5 * m := by exact_mod_cast (by omega)
      have h4 : ((2 * (m + j) + 1 : ℕ) : ℝ) ^ 2 ≤ 25 * (m : ℝ) ^ 2 := by
        calc _ ≤ (5 * (m : ℝ)) ^ 2 := by gcongr
          _ = _ := by ring
      have h5 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm1)
      have h6 := (hl (2 * (m + j) + 1) (by omega)).1
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (le_trans (by positivity) h6), hB]
      have h7 := mul_le_mul_of_nonneg_left h4 hD0.le
      have h8 := mul_le_mul_of_nonneg_left h5 (abs_nonneg k)
      have h9 := mul_nonneg (abs_nonneg k) (sq_nonneg (m : ℝ))
      linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 := hsum.sum_le_tsum
      ((Finset.range m).map ⟨fun j => 2 * (m + j) + 1, fun a b hab => by simpa using hab⟩)
      fun n _ => indicator_nonneg (fun _ _ => sq_nonneg _) n
    rw [Finset.sum_map] at h3
    have h4 := h2.trans h3
    rw [← hS] at h4
    refine le_trans ?_ h4
    have h5 : (m : ℝ) * (A ^ 2 / (B * (m : ℝ) ^ 2) ^ 2) = A ^ 2 / B ^ 2 * ((m : ℝ) ^ 3)⁻¹ := by
      field_simp
    rw [h5, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hpow, inv_mul_le_iff₀ (by positivity), ← mul_rpow ha0.le (by positivity)]
    exact rpow_le_rpow_of_nonpos (by positivity) ((hl m hm1).1.trans hm3) (by norm_num)
  · -- the upper bound
    have h1 : S ≤ P * ((m : ℝ) ^ 3)⁻¹ := by
      rw [hS]
      refine Real.tsum_le_of_sum_range_le (fun n => indicator_nonneg (fun _ _ => sq_nonneg _) n)
        fun N => ?_
      calc _ ≤ ∑ n ∈ Finset.range N, P * {n : ℕ | m < n}.indicator
            (fun n => ((n : ℝ) ^ 4)⁻¹) n := Finset.sum_le_sum fun n _ => by
              by_cases hn : m < n
              · rw [indicator_of_mem (show n ∈ {n | m < n} from hn),
                  indicator_of_mem (show n ∈ {n : ℕ | m < n} from hn)]
                exact hc n (by omega)
              · rw [indicator_of_notMem (show n ∉ {n | m < n} from hn),
                  indicator_of_notMem (show n ∉ {n : ℕ | m < n} from hn), mul_zero]
        _ ≤ P * ((m : ℝ) ^ 3)⁻¹ := by
            rw [← Finset.mul_sum]
            have h2 := sum_tail_four hm1 N
            have h3 : 0 ≤ (((max (N - 1) m : ℕ) : ℝ) ^ 3)⁻¹ := by positivity
            gcongr
            linarith
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hP0.le
    rw [hpow, le_inv_mul_iff₀ (by positivity), ← mul_rpow (by positivity) (by positivity)]
    refine rpow_le_rpow_of_nonpos hΛ0 ?_ (by norm_num)
    have h2 := hm2.le.trans (hl (m + 1) (by omega)).2
    have h3 : ((m + 1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast (by omega)
    calc Λ ≤ D * ((m + 1 : ℕ) : ℝ) ^ 2 := h2
      _ ≤ D * (2 * (m : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring

end ContextShadow
