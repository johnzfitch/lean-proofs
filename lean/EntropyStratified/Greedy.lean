/-
"Entropy-Stratified Filesystem Reconstruction", the theorem of Nemhauser, Wolsey and Fisher that
the proof of Theorem 4.2 cites: for a monotone submodular set function with value `0` at the empty
set, the greedy choice of `L` elements reaches `1 - (1 - 1/L)^L ≥ 1 - 1/e` of the largest value of
any `L` elements.

The proof is the usual one: the gap to the best value shrinks by the factor `1 - 1/L` in each step.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

namespace EntropyStratified

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- A set function is submodular when marginal values can only fall as the set grows. -/
def Submodular (f : Finset ι → ℝ) : Prop :=
  ∀ S T, S ⊆ T → ∀ k ∉ T, f (insert k T) - f T ≤ f (insert k S) - f S

/-- `S 0 = ∅`, and each of the first `L` steps adds an element of the highest marginal value. -/
structure IsGreedy (f : Finset ι → ℝ) (S : ℕ → Finset ι) (L : ℕ) : Prop where
  zero : S 0 = ∅
  step : ∀ i < L, ∃ k, S (i + 1) = insert k (S i) ∧ ∀ j, f (insert j (S i)) ≤ f (insert k (S i))

/-- A set `O` raises the value of `A` by at most the sum of the marginal values of its elements. -/
lemma Submodular.union_le {f : Finset ι → ℝ} (hs : Submodular f) (hm : Monotone f)
    (A O : Finset ι) : f (A ∪ O) ≤ f A + ∑ j ∈ O, (f (insert j A) - f A) := by
  induction O using Finset.induction_on with
  | empty => simp
  | insert k O hk ih =>
    rw [sum_insert hk, union_insert]
    by_cases h : k ∈ A ∪ O
    · rw [insert_eq_of_mem h]
      have := hm (subset_insert k A)
      linarith
    · have := hs A (A ∪ O) subset_union_left k h
      linarith

/-- The greedy bound with the exact factor: after `L` steps at least `1 - (1 - 1/L)^L` of the value
of any set of at most `L` elements is reached. -/
theorem greedy_bound {f : Finset ι → ℝ} (h0 : f ∅ = 0) (hm : Monotone f) (hs : Submodular f)
    {S : ℕ → Finset ι} {L : ℕ} (hS : IsGreedy f S L) (O : Finset ι) (hO : #O ≤ L) :
    (1 - (1 - 1 / (L : ℝ)) ^ L) * f O ≤ f (S L) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [card_eq_zero.1 (Nat.le_zero.1 hO), h0, hS.zero, h0]; simp
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hq : 0 ≤ 1 - 1 / (L : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hL'
  have key : ∀ i ≤ L, f O - f (S i) ≤ (1 - 1 / (L : ℝ)) ^ i * f O := by
    intro i
    induction i with
    | zero => intro _; simp [hS.zero, h0]
    | succ i ih =>
      intro hi
      obtain ⟨k, hk, hmax⟩ := hS.step i hi
      have hstep : f O - f (S i) ≤ L * (f (S (i + 1)) - f (S i)) := by
        have h1 : f O ≤ f (S i ∪ O) := hm subset_union_right
        have h2 := hs.union_le hm (S i) O
        have h3 : ∑ j ∈ O, (f (insert j (S i)) - f (S i)) ≤
            #O • (f (S (i + 1)) - f (S i)) :=
          sum_le_card_nsmul _ _ _ fun j _ => by rw [hk]; linarith [hmax j]
        have h4 : 0 ≤ f (S (i + 1)) - f (S i) := by
          rw [hk]; linarith [hm (subset_insert k (S i))]
        have h5 : (#O : ℝ) * (f (S (i + 1)) - f (S i)) ≤ L * (f (S (i + 1)) - f (S i)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hO) h4
        rw [nsmul_eq_mul] at h3
        linarith
      have h6 : f O - f (S (i + 1)) ≤ (1 - 1 / (L : ℝ)) * (f O - f (S i)) := by
        have : (1 / (L : ℝ)) * (f O - f (S i)) ≤ f (S (i + 1)) - f (S i) := by
          rw [one_div, inv_mul_le_iff₀ (by linarith)]; exact hstep
        linarith
      calc f O - f (S (i + 1)) ≤ (1 - 1 / (L : ℝ)) * (f O - f (S i)) := h6
        _ ≤ (1 - 1 / (L : ℝ)) * ((1 - 1 / (L : ℝ)) ^ i * f O) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hq
        _ = _ := by ring
  linarith [key L le_rfl]

/-- The theorem of Nemhauser, Wolsey and Fisher: the greedy choice of `L` elements reaches at least
`1 - 1/e` of the value of any set of at most `L` elements. -/
theorem greedy_ratio {f : Finset ι → ℝ} (h0 : f ∅ = 0) (hm : Monotone f) (hs : Submodular f)
    {S : ℕ → Finset ι} {L : ℕ} (hS : IsGreedy f S L) (O : Finset ι) (hO : #O ≤ L) :
    (1 - Real.exp (-1)) * f O ≤ f (S L) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [card_eq_zero.1 (Nat.le_zero.1 hO), h0, hS.zero, h0]; simp
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (greedy_bound h0 hm hs hS O hO)
  · have := Real.one_sub_div_pow_le_exp_neg (n := L) (t := 1) (by exact_mod_cast hL)
    linarith
  · rw [← h0]; exact hm (empty_subset O)

/-- `1 - 1/e ≈ 63.2 %`. -/
theorem one_sub_exp_neg_one_bounds : 0.632 < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 0.6322 := by
  constructor
  · linarith [Real.exp_neg_one_lt_d9]
  · linarith [Real.exp_neg_one_gt_d9]

end EntropyStratified
