/-
"The Triple Coincidence at c = 26": the numerical statements.

* The dimensions in Theorem 8.2 by Weyl's formula, and their sum `27560` (`weyl_dimensions`,
  `dimension_count`). The formula is taken as the definition of `weylDim`; that the irreducible
  representations have these dimensions, and that the space of weight 3 has these constituents, is
  not proved. The multiplicity zero of the `26` is proved in `AffineVacuum` and `AffineField`.
* The number `26` is the smallest value of Weyl's formula at a nonzero dominant weight, and only
  the weight `(0, 0, 0, 1)` has it (`weylDim_ge`). The paper uses this for Proposition 2.2. The
  proof of Proposition 2.2 in `Homomorphisms` does not use Weyl's formula.
* The central charges of Sections 8 and 9 (`sugawara_F4`, `sugawara_fermions`, `sibling_E6`,
  `sibling_F4`, `bridge_E6`). That the vertex algebra in Theorem 9.1 is quasi-lisse is not proved.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum.BigOperators

namespace TripleCoincidence

/-! ### Weyl's dimension formula for `F₄` -/

/-- The coordinates of the 24 positive roots of `F₄` in the simple roots `α₁, α₂, α₃, α₄` of the
appendix. -/
def posRoot : Fin 24 → Fin 4 → ℕ :=
  ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 1, 0],
    ![1, 1, 0, 0], ![0, 1, 1, 1], ![0, 1, 2, 0], ![1, 1, 1, 0], ![0, 1, 2, 1], ![1, 1, 1, 1],
    ![1, 1, 2, 0], ![0, 1, 2, 2], ![1, 1, 2, 1], ![1, 2, 2, 0], ![1, 1, 2, 2], ![1, 2, 2, 1],
    ![1, 2, 2, 2], ![1, 2, 3, 1], ![1, 2, 3, 2], ![1, 2, 4, 2], ![1, 3, 4, 2], ![2, 3, 4, 2]]

/-- The simple roots of the appendix, multiplied by `2`: `α₁ = e₂ - e₃`, `α₂ = e₃ - e₄`, `α₃ = e₄`,
`α₄ = (e₁ - e₂ - e₃ - e₄) / 2`. -/
def simpleRoot : Fin 4 → Fin 4 → ℤ :=
  ![![0, 2, -2, 0], ![0, 0, 2, -2], ![0, 0, 0, 2], ![1, -1, -1, -1]]

/-- The vectors `e_i`, `e_i ± e_j` with `i < j` and `(e₁ ± e₂ ± e₃ ± e₄) / 2`, multiplied by
`2`. -/
def posVec : List (Fin 4 → ℤ) :=
  [![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2], ![2, 2, 0, 0], ![2, -2, 0, 0],
    ![2, 0, 2, 0], ![2, 0, -2, 0], ![2, 0, 0, 2], ![2, 0, 0, -2], ![0, 2, 2, 0], ![0, 2, -2, 0],
    ![0, 2, 0, 2], ![0, 2, 0, -2], ![0, 0, 2, 2], ![0, 0, 2, -2], ![1, 1, 1, 1], ![1, 1, 1, -1],
    ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1],
    ![1, -1, -1, -1]]

/-- The table `posRoot` lists the usual positive roots of `F₄`. -/
theorem posRoot_eq (v : Fin 4 → ℤ) :
    (∃ k, ∀ j, ∑ i, (posRoot k i : ℤ) * simpleRoot i j = v j) ↔ v ∈ posVec := by
  have h1 : ∀ k, (fun j => ∑ i, (posRoot k i : ℤ) * simpleRoot i j) ∈ posVec := by decide +kernel
  have h2 : ∀ v ∈ posVec, ∃ k, ∀ j, ∑ i, (posRoot k i : ℤ) * simpleRoot i j = v j := by
    decide +kernel
  refine ⟨fun ⟨k, hk⟩ => ?_, h2 v⟩
  rw [← show (fun j => ∑ i, (posRoot k i : ℤ) * simpleRoot i j) = v from funext hk]
  exact h1 k

/-- The squared lengths of the simple roots. -/
def len : Fin 4 → ℕ := ![2, 2, 1, 1]

/-- The product `∏ (l + ρ, α)` over the positive roots `α`, for the weight with the Dynkin label
`l`, up to a factor that does not depend on `l`. -/
def num (l : Fin 4 → ℕ) : ℕ := ∏ k, ∑ i, posRoot k i * len i * (l i + 1)

/-- The dimension of the irreducible representation with the Dynkin label `l` by Weyl's formula
`∏ (l + ρ, α) / (ρ, α)`. -/
def weylDim (l : Fin 4 → ℕ) : ℚ := num l / num 0

lemma num_eq (l : Fin 4 → ℕ) {n : ℕ} (h : num l = n * num 0) : weylDim l = n := by
  have h0 : (num 0 : ℚ) ≠ 0 := by
    have : num 0 ≠ 0 := by decide +kernel
    exact_mod_cast this
  rw [weylDim, h, Nat.cast_mul, mul_div_assoc, div_self h0, mul_one]

/-- The dimensions in **Theorem 8.2** and in the table of the appendix, by Weyl's formula. -/
theorem weyl_dimensions : weylDim ![0, 0, 0, 0] = 1 ∧ weylDim ![0, 0, 1, 0] = 273 ∧
    weylDim ![0, 1, 0, 0] = 1274 ∧ weylDim ![1, 0, 0, 0] = 52 ∧ weylDim ![0, 0, 0, 2] = 324 ∧
    weylDim ![2, 0, 0, 0] = 1053 ∧ weylDim ![1, 0, 0, 2] = 10829 ∧
    weylDim ![3, 0, 0, 0] = 12376 ∧ weylDim ![0, 0, 0, 1] = 26 :=
  ⟨num_eq _ (by decide +kernel), num_eq _ (by decide +kernel), num_eq _ (by decide +kernel),
    num_eq _ (by decide +kernel), num_eq _ (by decide +kernel), num_eq _ (by decide +kernel),
    num_eq _ (by decide +kernel), num_eq _ (by decide +kernel), num_eq _ (by decide +kernel)⟩

/-- The count of dimensions in **Theorem 8.2**: with the stated multiplicities the dimensions add up
to `27560`, the dimension of `Sym³ 𝔣₄ ⊕ (𝔣₄ ⊗ 𝔣₄) ⊕ 𝔣₄`. -/
theorem dimension_count :
    1 + 273 + 2 * 1274 + 3 * 52 + 324 + 1053 + 10829 + 12376 = 27560 ∧
    (52 + 2).choose 3 = 24804 ∧ 52 ^ 2 = 2704 ∧ 24804 + 2704 + 52 = 27560 := by
  refine ⟨by norm_num, by decide +kernel, by norm_num, by norm_num⟩

lemma num_pos (l : Fin 4 → ℕ) (k : Fin 24) : 0 < ∑ i, posRoot k i * len i * (l i + 1) := by
  have h : 0 < ∑ i, posRoot k i * len i := by revert k; decide +kernel
  refine h.trans_le (Finset.sum_le_sum fun i _ => ?_)
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

lemma num_le {l m : Fin 4 → ℕ} (h : ∀ i, l i ≤ m i) : num l ≤ num m :=
  Finset.prod_le_prod fun _ _ => Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (h i))

lemma num_lt {l m : Fin 4 → ℕ} (h : ∀ i, l i ≤ m i) {j : Fin 4} (hj : l j < m j) :
    num l < num m := by
  refine Finset.prod_lt_prod₀ (fun k _ => num_pos l k) (fun k _ => Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (h i))) ⟨23, Finset.mem_univ _, ?_⟩
  refine Finset.sum_lt_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.succ_le_succ (h i)))
    ⟨j, Finset.mem_univ _, ?_⟩
  have h1 : ∀ j, 0 < posRoot 23 j * len j := by decide
  exact Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hj) (h1 j)

/-- The number behind **Proposition 2.2**: by Weyl's formula a nonzero dominant weight of `F₄` gives
at least the dimension `26`, and only the weight `(0, 0, 0, 1)` gives `26`. -/
theorem weylDim_ge {l : Fin 4 → ℕ} (hl : l ≠ 0) :
    26 ≤ weylDim l ∧ (weylDim l = 26 ↔ l = ![0, 0, 0, 1]) := by
  have h0 : (0 : ℚ) < num 0 := by
    have : 0 < num 0 := by decide +kernel
    exact_mod_cast this
  have key : ∀ m : Fin 4 → ℕ, num m ≤ num l → weylDim m ≤ weylDim l := fun m h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) h0.le
  have key' : ∀ m : Fin 4 → ℕ, num m < num l → weylDim m < weylDim l := fun m h =>
    div_lt_div_of_pos_right (by exact_mod_cast h) h0
  have d4 := weyl_dimensions.2.2.2.2.2.2.2.2
  by_cases h : l = ![0, 0, 0, 1]
  · subst h; exact ⟨d4.ge, by simp [d4]⟩
  suffices H : 26 < weylDim l from ⟨H.le, by simp [h, H.ne']⟩
  by_cases h3 : 1 ≤ l 3
  · rw [← d4]
    have hle : ∀ i, (![0, 0, 0, 1] : Fin 4 → ℕ) i ≤ l i := by
      intro i; fin_cases i <;> simp [h3]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact key' _ (num_lt hle (lt_of_le_of_ne (hle j) (Ne.symm hj)))
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hl
    have hj' : 1 ≤ l j := Nat.one_le_iff_ne_zero.2 hj
    fin_cases j
    · refine lt_of_lt_of_le ?_ (key ![1, 0, 0, 0] (num_le fun i => ?_))
      · rw [weyl_dimensions.2.2.2.1]; norm_num
      · fin_cases i <;> simp_all
    · refine lt_of_lt_of_le ?_ (key ![0, 1, 0, 0] (num_le fun i => ?_))
      · rw [weyl_dimensions.2.2.1]; norm_num
      · fin_cases i <;> simp_all
    · refine lt_of_lt_of_le ?_ (key ![0, 0, 1, 0] (num_le fun i => ?_))
      · rw [weyl_dimensions.2.1]; norm_num
      · fin_cases i <;> simp_all
    · exact absurd hj' h3

/-! ### Central charges -/

/-- The Sugawara central charge `k dim / (k + h)`. -/
def sugawara (dim h k : ℚ) : ℚ := k * dim / (k + h)

/-- **Section 8.3**, equation (8): `c_9(F₄) = 26`, and `9` is the only level with this central
charge. -/
theorem sugawara_F4 : sugawara 52 9 9 = 26 ∧
    ∀ k : ℚ, k + 9 ≠ 0 → (sugawara 52 9 k = 26 ↔ k = 9) := by
  refine ⟨by norm_num [sugawara], fun k hk => ?_⟩
  rw [sugawara, div_eq_iff hk]
  constructor <;> intro h <;> linarith

/-- The central charge `52 · 3 / 12 = 13` of `L₃(𝔣₄)` in **Section 8.6**. -/
theorem sugawara_fermions : sugawara 52 9 3 = 13 := by norm_num [sugawara]

/-- The arithmetic in **Theorem 9.1**: for `E₆`, with dimension `78` and dual Coxeter number `12`,
the level `-h/6 - 1` is `-3`, and the central charge is `-26 = -2 h - 2`. -/
theorem sibling_E6 : (-12 / 6 - 1 : ℚ) = -3 ∧ sugawara 78 12 (-3) = -26 ∧
    (-2 * 12 - 2 : ℚ) = -26 := by norm_num [sugawara]

/-- The arithmetic in **Remark 9.1**: for `F₄`, with dimension `52` and dual Coxeter number `9`, the
level `-h/6 - 1` is `-5/2`, with the central charge `-20 = -2 h - 2`, and the central charge at the
level `-3` is `-26`. -/
theorem sibling_F4 : (-9 / 6 - 1 : ℚ) = -5 / 2 ∧ sugawara 52 9 (-5 / 2) = -20 ∧
    (-2 * 9 - 2 : ℚ) = -20 ∧ sugawara 52 9 (-3) = -26 := by norm_num [sugawara]

/-- The arithmetic in **Section 9.2**: `c_2d = -12 c_4d` and `k_2d = -½ k_4d` hold for `c_2d = -26`,
`k_2d = -3`, `c_4d = 13/6` and `k_4d = 6`. -/
theorem bridge_E6 : (-26 : ℚ) = -12 * (13 / 6) ∧ (-3 : ℚ) = -(1 / 2) * 6 := by norm_num

end TripleCoincidence
