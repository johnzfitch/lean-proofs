/-
"The Weight-Four Datum", Lemma 2.1, last sentence: "The other 1053-dimensional irreducible is
`V_{2ω₁}`."

Weyl's dimension formula is the definition of the number `Weyl.weylDim` in the library
`WeightFourDatum`. Proved here is that this number is 1053 for exactly two dominant weights,
`ω₁ + ω₄` and `2ω₁`. The number grows with the coordinates of the weight, and it is larger than 1053
for `3ω₁`, `ω₂`, `2ω₃` and `3ω₄`, so only 18 weights are left. That the number is the dimension of
the irreducible module with this highest weight is not proved in general. For the modules in this
library it is `weylDim_summands`.
-/
import WeightFourDatum.Weyl
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.FinCases
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

namespace AlbertModules

open WeightFourDatum

lemma cr_nonneg : ∀ a ∈ Weyl.posRoots, (∀ i, 0 ≤ Weyl.cr a i) ∧ 0 < Weyl.pair Weyl.rho a := by
  decide +kernel

/-- Weyl's dimension formula is monotone in the coordinates of a dominant weight. -/
lemma weylDim_mono {m n : Fin 4 → ℤ} (hm : ∀ i, 0 ≤ m i) (h : ∀ i, m i ≤ n i) :
    Weyl.weylDim m ≤ Weyl.weylDim n := by
  have h1 : ∀ (x y : Fin 4 → ℤ), (∀ i, x i ≤ y i) → ∀ a ∈ Weyl.posRoots,
      Weyl.pair (x + Weyl.rho) a ≤ Weyl.pair (y + Weyl.rho) a := fun x y hxy a ha =>
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (add_le_add_left (hxy i) _) ((cr_nonneg a ha).1 i)
  refine List.prod_map_le_prod_map₀ _ _ (fun a ha => ?_) fun a ha => ?_
  · have h2 := h1 0 m hm a ha
    rw [zero_add] at h2
    have h3 := (cr_nonneg a ha).2
    exact div_nonneg (Int.cast_nonneg (h3.le.trans h2)) (Int.cast_nonneg h3.le)
  · exact div_le_div_of_nonneg_right (Int.cast_le.2 (h1 m n h a ha))
      (Int.cast_nonneg (cr_nonneg a ha).2.le)

/-- Lemma 2.1, the word "other" in the last sentence, for the numbers of Weyl's dimension formula:
among the dominant weights `n₁ω₁ + … + n₄ω₄` the formula gives 1053 exactly for `ω₁ + ω₄` and
`2ω₁`. -/
theorem weylDim_eq_1053 {n : Fin 4 → ℤ} (hn : ∀ i, 0 ≤ n i) :
    Weyl.weylDim n = 1053 ↔ n = ![1, 0, 0, 1] ∨ n = ![2, 0, 0, 0] := by
  refine ⟨fun h => ?_, ?_⟩
  · have key : ∀ m : Fin 4 → ℤ, (∀ i, 0 ≤ m i) → 1053 < Weyl.weylDim m → ¬∀ i, m i ≤ n i :=
      fun m hm h1 h2 => absurd (weylDim_mono hm h2) (by rw [h]; exact not_le.2 h1)
    have h0 : n 0 < 3 := by
      by_contra hc
      exact key ![3, 0, 0, 0] (by decide) (by decide +kernel)
        fun i => by fin_cases i; exacts [not_lt.1 hc, hn 1, hn 2, hn 3]
    have h1 : n 1 < 1 := by
      by_contra hc
      exact key ![0, 1, 0, 0] (by decide) (by decide +kernel)
        fun i => by fin_cases i; exacts [hn 0, not_lt.1 hc, hn 2, hn 3]
    have h2 : n 2 < 2 := by
      by_contra hc
      exact key ![0, 0, 2, 0] (by decide) (by decide +kernel)
        fun i => by fin_cases i; exacts [hn 0, hn 1, not_lt.1 hc, hn 3]
    have h3 : n 3 < 3 := by
      by_contra hc
      exact key ![0, 0, 0, 3] (by decide) (by decide +kernel)
        fun i => by fin_cases i; exacts [hn 0, hn 1, hn 2, not_lt.1 hc]
    have hbox : ∀ a ∈ Finset.Ico (0 : ℤ) 3, ∀ b ∈ Finset.Ico (0 : ℤ) 1, ∀ c ∈ Finset.Ico (0 : ℤ) 2,
        ∀ d ∈ Finset.Ico (0 : ℤ) 3, Weyl.weylDim ![a, b, c, d] = 1053 →
          ![a, b, c, d] = ![1, 0, 0, 1] ∨ ![a, b, c, d] = ![2, 0, 0, 0] := by decide +kernel
    have hv : n = ![n 0, n 1, n 2, n 3] := funext fun i => by fin_cases i <;> rfl
    rw [hv] at h ⊢
    exact hbox _ (Finset.mem_Ico.2 ⟨hn 0, h0⟩) _ (Finset.mem_Ico.2 ⟨hn 1, h1⟩)
      _ (Finset.mem_Ico.2 ⟨hn 2, h2⟩) _ (Finset.mem_Ico.2 ⟨hn 3, h3⟩) h
  · rintro (rfl | rfl)
    · exact Weyl.dimensions.2.2.2.2.2.1
    · exact Weyl.dimensions.2.2.2.2.2.2.1

end AlbertModules
