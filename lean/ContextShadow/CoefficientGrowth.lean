/-
"Every Context Casts a Shadow", Section 2.2, the text after Hypothesis 2.4, and Section 8.2: what
the growth of the coefficients of the attention `q`-series can and cannot be.

A coefficient `a_ℓ = softmax(…) V` is a convex combination of the value vectors. If these are
bounded, the sum `Σ_{ℓ ≤ X} ‖a_ℓ‖²` is `O(X)`, so it is not asymptotic to `C X^k` with `C > 0` and
`k > 1`, which is the rate (5) of Hypothesis 2.4 for a cusp form of weight `k`. That cusp forms
have this rate is the theorem of Rankin and Selberg, which the paper cites and which is not proved
here.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

namespace ContextShadow

open Filter Asymptotics Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex combination of the value vectors is at most as long as the longest of them. -/
theorem softmax_norm_le {ι : Type*} [Fintype ι] {p : ι → ℝ} {v : ι → E} {B : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (hv : ∀ j, ‖v j‖ ≤ B) : ‖∑ j, p j • v j‖ ≤ B := by
  calc ‖∑ j, p j • v j‖ ≤ ∑ j, p j * B := norm_sum_le_of_le _ fun j _ => by
        rw [norm_smul, Real.norm_of_nonneg (hp j)]
        exact mul_le_mul_of_nonneg_left (hv j) (hp j)
    _ = B := by rw [← Finset.sum_mul, hp1, one_mul]

/-- `X^p = o(X^k)` for `p < k`. -/
lemma natCast_rpow_isLittleO {p k : ℝ} (h : p < k) :
    (fun X : ℕ => (X : ℝ) ^ p) =o[atTop] fun X : ℕ => (X : ℝ) ^ k := by
  have h1 : ∀ᶠ X : ℕ in atTop, (0 : ℝ) < X :=
    (eventually_ge_atTop 1).mono fun X hX => by exact_mod_cast hX
  refine isLittleO_of_tendsto' (h1.mono fun X hX h0 => ?_) ?_
  · exact absurd h0 (Real.rpow_pos_of_pos hX _).ne'
  · refine ((tendsto_rpow_neg_atTop (sub_pos.2 h)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [h1] with X hX
    rw [Function.comp_apply, ← Real.rpow_sub hX, neg_sub]

omit [NormedSpace ℝ E] in
/-- **Section 2.2: bounded value vectors do not meet Hypothesis 2.4 for `k > 1`.** If `‖a_ℓ‖ ≤ B`
for all `ℓ ≥ 1`, then `Σ_{ℓ ≤ X} ‖a_ℓ‖² ≤ B² X`, and this sum is not asymptotic to `C X^k` for any
`C > 0` and `k > 1`. -/
theorem bounded_values_growth {a : ℕ → E} {B : ℝ} (ha : ∀ l, 1 ≤ l → ‖a l‖ ≤ B) :
    (∀ X : ℕ, ∑ l ∈ Finset.Icc 1 X, ‖a l‖ ^ 2 ≤ B ^ 2 * X) ∧
      ∀ C k : ℝ, 0 < C → 1 < k → ¬ (fun X : ℕ => ∑ l ∈ Finset.Icc 1 X, ‖a l‖ ^ 2) ~[atTop]
        fun X => C * (X : ℝ) ^ k := by
  have h1 : ∀ X : ℕ, ∑ l ∈ Finset.Icc 1 X, ‖a l‖ ^ 2 ≤ B ^ 2 * X := fun X => by
    calc ∑ l ∈ Finset.Icc 1 X, ‖a l‖ ^ 2 ≤ ∑ l ∈ Finset.Icc 1 X, B ^ 2 :=
          Finset.sum_le_sum fun l hl =>
            pow_le_pow_left₀ (norm_nonneg _) (ha l (Finset.mem_Icc.1 hl).1) 2
      _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]; simp
  refine ⟨h1, fun C k hC hk h => ?_⟩
  -- `X^k = O(X)` is false for `k > 1`
  have h2 : (fun X : ℕ => C * (X : ℝ) ^ k) =O[atTop] fun X : ℕ => (X : ℝ) := by
    refine h.symm.isBigO.trans (IsBigO.of_bound (B ^ 2) (.of_forall fun X => ?_))
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg X)]
    exact h1 X
  have h3 : (fun X : ℕ => (X : ℝ)) =o[atTop] fun X : ℕ => (X : ℝ) ^ k := by
    simpa using natCast_rpow_isLittleO hk
  have h4 := h3.trans_isBigO ((isBigO_const_mul_self C⁻¹ _ _).congr_left (f₁ := fun X : ℕ =>
    C⁻¹ * (C * (X : ℝ) ^ k)) (f₂ := fun X : ℕ => (X : ℝ) ^ k) fun X => by field_simp)
  have h5 := h4.trans_isBigO h2
  exact isLittleO_irrefl ((eventually_ge_atTop 1).frequently.mono fun X hX => by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX
    positivity) h5

/-- **Section 8.2.** The exponent of the growth is determined by the sums: if `S(X) ~ C X^p` and
`S(X) ~ C' X^k` with `C, C' > 0`, then `k = p`. So if `Σ_{ℓ ≤ X} ‖a_ℓ‖² ~ C X^{1+2α}`, a cusp form
with these coefficients, for which (5) holds, has the weight `k = 1 + 2α`. -/
theorem growth_exponent_unique {S : ℕ → ℝ} {C C' p k : ℝ} (hC : 0 < C) (hC' : 0 < C')
    (h : S ~[atTop] fun X : ℕ => C * (X : ℝ) ^ p) (h' : S ~[atTop] fun X : ℕ => C' * (X : ℝ) ^ k) :
    k = p := by
  have key : ∀ {C C' p k : ℝ}, 0 < C → 0 < C' →
      ((fun X : ℕ => C * (X : ℝ) ^ p) ~[atTop] fun X : ℕ => C' * (X : ℝ) ^ k) → k ≤ p := by
    intro C C' p k hC hC' h
    by_contra! hlt
    have h4 : (fun X : ℕ => C * (X : ℝ) ^ p) =o[atTop] fun X : ℕ => C' * (X : ℝ) ^ k :=
      ((natCast_rpow_isLittleO hlt).const_mul_left C).const_mul_right hC'.ne'
    have h5 := h.symm.isBigO.trans_isLittleO h4
    exact isLittleO_irrefl ((eventually_ge_atTop 1).frequently.mono fun X hX => by
      have : (1 : ℝ) ≤ X := by exact_mod_cast hX
      positivity) h5
  exact le_antisymm (key hC hC' (h.symm.trans h')) (key hC' hC (h'.symm.trans h))

end ContextShadow
