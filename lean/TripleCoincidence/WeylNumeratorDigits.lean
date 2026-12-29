/-
"The Triple Coincidence at c = 26": Theorem 8.2, counting weights with the digits of a number.

The sum `weylMult` of `WeylNumerator` counts pairs of a weight `μ` of the space of weight 3 and a
vector `wρ` with `μ + wρ = λ + ρ`. This file turns such counts into arithmetic of natural
numbers, which the kernel does fast. A weight `μ` gets a natural number `cd 3 μ`, and a list of
weights gets the number `genL B L = ∑ B ^ cd 3 μ`. If the list has fewer than `B` entries, the
digit of `genL B L` at the place `j` in base `B` is the number of entries with the code `j`
(`digit_sum`). The code is additive, so the number of a tensor product is a product
(`gen_tensor`), the number of a symmetric power obeys the recursion `fastSym` (`sym_gen`), and the
pairs above are counted by a digit of a product of two numbers (`sum_count_eq_digit`).
-/
import TripleCoincidence.WeylNumerator
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

namespace TripleCoincidence

/-! ### Boxes -/

/-- All four coordinates of `μ` have absolute value at most `n`. -/
def Box (n : ℤ) (μ : Wt) : Prop :=
  (-n ≤ μ.1 ∧ μ.1 ≤ n) ∧ (-n ≤ μ.2.1 ∧ μ.2.1 ≤ n) ∧ (-n ≤ μ.2.2.1 ∧ μ.2.2.1 ≤ n) ∧
    -n ≤ μ.2.2.2 ∧ μ.2.2.2 ≤ n

instance (n : ℤ) : DecidablePred (Box n) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The vectors `wρ` that can contribute to the multiplicity of a dominant weight: the first
coordinate is at least `5`. -/
def TopWt (v : Wt) : Prop := 5 ≤ v.1 ∧ Box 11 v

instance : DecidablePred TopWt := fun _ => inferInstanceAs (Decidable (_ ∧ _))

lemma box_mono {m n : ℤ} {μ : Wt} (h : Box m μ) (hmn : m ≤ n) : Box n μ := by
  simp only [Box] at *; omega

lemma box_add {m n : ℤ} {a b : Wt} (ha : Box m a) (hb : Box n b) : Box (m + n) (a + b) := by
  simp only [Box, Prod.fst_add, Prod.snd_add] at *; omega

lemma box_symStep {a : Wt} (ha : Box 2 a) {f : ℕ → List Wt}
    (hf : ∀ k : ℕ, ∀ μ ∈ f k, Box (2 * k) μ) (k : ℕ) : ∀ μ ∈ symStep a f k, Box (2 * k) μ := by
  induction k with
  | zero => exact hf 0
  | succ k ih =>
    intro μ hμ
    simp only [symStep, List.mem_append, List.mem_map] at hμ
    rcases hμ with ⟨b, hb, rfl⟩ | hμ
    · exact box_mono (box_add ha (ih b hb)) (by push_cast; omega)
    · exact hf (k + 1) μ hμ

/-- The weights of the `k`-th symmetric power lie in the box of size `2 k`, if the weights of the
module lie in the box of size `2`. -/
lemma box_symWeights {l : List Wt} (hl : ∀ a ∈ l, Box 2 a) (k : ℕ) :
    ∀ μ ∈ symWeights l k, Box (2 * k) μ := by
  induction l generalizing k with
  | nil =>
    intro μ hμ
    by_cases hk : k = 0
    · subst hk
      simp only [symWeights, ↓reduceIte, List.mem_singleton] at hμ
      subst hμ
      simp [Box]
    · simp [symWeights, hk] at hμ
  | cons a l ih =>
    exact box_symStep (hl a (List.mem_cons_self ..))
      (fun k => ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) k) k

/-! ### Codes -/

/-- An additive map from the weights to the integers. It is injective on the box of size `17`. -/
def code (μ : Wt) : ℤ := 42875 * μ.1 + 1225 * μ.2.1 + 35 * μ.2.2.1 + μ.2.2.2

/-- The code of a weight of a module of degree `k` in `𝔣₄`, as a natural number. -/
def cd (k : ℕ) (μ : Wt) : ℕ := (code μ + k * 88272).toNat

/-- The code of a vector `wρ` with the first coordinate at least `5`, as a natural number. -/
def cv (v : Wt) : ℕ := (code v - 200504).toNat

/-- The code of a weight `λ + ρ`, as a natural number: `cd 3 μ + cv v = cq (μ + v)`. -/
def cq (ν : Wt) : ℕ := (code ν + 64312).toNat

lemma code_add (a b : Wt) : code (a + b) = code a + code b := by
  simp only [code, Prod.fst_add, Prod.snd_add]; ring

lemma cd_add {j k : ℕ} {a b : Wt} (ha : 0 ≤ code a + j * 88272) (hb : 0 ≤ code b + k * 88272) :
    cd (j + k) (a + b) = cd j a + cd k b := by
  simp only [cd, code_add]; push_cast; omega

lemma low_of_box {a : Wt} (ha : Box 2 a) : 0 ≤ code a + 88272 := by
  simp only [Box, code] at *; omega

lemma cd_three_add {a b : Wt} (ha : Box 2 a) (hb : Box 2 b) :
    cd 3 (a + b) = 88272 + cd 1 a + cd 1 b := by
  have := low_of_box ha
  have := low_of_box hb
  simp only [cd, code_add]; push_cast; omega

lemma cd_three {a : Wt} (ha : Box 2 a) : cd 3 a = 176544 + cd 1 a := by
  have := low_of_box ha
  simp only [cd]; push_cast; omega

lemma code_inj {μ v ν : Wt} (hμ : Box 6 μ) (hv : TopWt v) (hν : Box 17 ν) (h11 : 11 ≤ ν.1) :
    cd 3 μ + cv v = cq ν ↔ μ = ν - v := by
  obtain ⟨μ1, μ2, μ3, μ4⟩ := μ
  obtain ⟨v1, v2, v3, v4⟩ := v
  obtain ⟨ν1, ν2, ν3, ν4⟩ := ν
  simp only [TopWt, Box, cd, cv, cq, code, Prod.mk_sub_mk, Prod.mk.injEq, Nat.cast_ofNat] at *
  constructor
  · intro h
    have h1 : μ1 = ν1 - v1 := by omega
    have h2 : μ2 = ν2 - v2 := by omega
    have h3 : μ3 = ν3 - v3 := by omega
    exact ⟨h1, h2, h3, by omega⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; omega

/-! ### The number of a list of weights -/

/-- The number `∑ B ^ cd 3 μ` of a list of weights of degree `3`. -/
def genL (B : ℕ) (L : List Wt) : ℕ := (L.map fun μ => B ^ cd 3 μ).sum

/-- The number `∑ B ^ cv v` of a list of vectors `wρ`. -/
def genO (B : ℕ) (O : List Wt) : ℕ := (O.map fun v => B ^ cv v).sum

/-- One step of `fastSym`, as `symStep`. -/
def fastStep (m : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k + 1 => m * fastStep m f k + f (k + 1)

/-- The number `∑ B ^ c` over the codes `c` of the weights of the `k`-th symmetric power of a
module whose weights have the codes `l`. -/
def fastSym (B : ℕ) : List ℕ → ℕ → ℕ
  | [] => fun k => if k = 0 then 1 else 0
  | c :: l => fastStep (B ^ c) (fastSym B l)

lemma symStep_gen (B : ℕ) {a : Wt} (ha : 0 ≤ code a + 88272) {f : ℕ → List Wt} {g : ℕ → ℕ}
    (hf : ∀ k, (∀ μ ∈ f k, 0 ≤ code μ + k * 88272) ∧ ((f k).map fun μ => B ^ cd k μ).sum = g k)
    (k : ℕ) : (∀ μ ∈ symStep a f k, 0 ≤ code μ + k * 88272) ∧
      ((symStep a f k).map fun μ => B ^ cd k μ).sum = fastStep (B ^ cd 1 a) g k := by
  induction k with
  | zero => exact hf 0
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hf (k + 1)
    refine ⟨fun μ hμ => ?_, ?_⟩
    · simp only [symStep, List.mem_append, List.mem_map] at hμ
      rcases hμ with ⟨b, hb, rfl⟩ | hμ
      · have := h1 b hb
        rw [code_add]; push_cast; linarith
      · exact h3 μ hμ
    · have key : ∀ b ∈ symStep a f k, B ^ cd (k + 1) (a + b) = B ^ cd 1 a * B ^ cd k b := by
        intro b hb
        rw [← pow_add, add_comm k 1, cd_add (by simpa using ha) (h1 b hb)]
      simp only [symStep, fastStep, List.map_append, List.sum_append, List.map_map, h4,
        Function.comp_def]
      rw [List.map_congr_left key, List.sum_map_mul_left, h2]

/-- The number of the weights of a symmetric power is given by `fastSym`. -/
lemma sym_gen (B : ℕ) (l : List Wt) (hl : ∀ a ∈ l, 0 ≤ code a + 88272) (k : ℕ) :
    (∀ μ ∈ symWeights l k, 0 ≤ code μ + k * 88272) ∧
      ((symWeights l k).map fun μ => B ^ cd k μ).sum = fastSym B (l.map (cd 1)) k := by
  induction l generalizing k with
  | nil =>
    by_cases hk : k = 0
    · subst hk; simp [symWeights, fastSym, cd, code]
    · simp [symWeights, fastSym, hk]
  | cons a l ih =>
    exact symStep_gen B (hl a (List.mem_cons_self ..))
      (fun k => ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) k) k

/-- The number of the weights of a tensor product is a product. -/
lemma gen_tensor (B : ℕ) {l m : List Wt} (hl : ∀ a ∈ l, Box 2 a) (hm : ∀ b ∈ m, Box 2 b) :
    genL B (tensorWeights l m) =
      B ^ 88272 * (((l.map (cd 1)).map (B ^ ·)).sum * ((m.map (cd 1)).map (B ^ ·)).sum) := by
  induction l with
  | nil => simp [genL, tensorWeights]
  | cons a l ih =>
    have key : ∀ b ∈ m, B ^ cd 3 (a + b) = B ^ 88272 * B ^ cd 1 a * B ^ cd 1 b := fun b hb => by
      rw [cd_three_add (hl a (List.mem_cons_self ..)) (hm b hb), pow_add, pow_add]
    have ih' := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    simp only [genL, tensorWeights, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', List.map_congr_left key, List.sum_map_mul_left]; ring

/-! ### Digits -/

/-- The digit of `N` at the place `j` in base `B`. -/
def digit (B N j : ℕ) : ℕ := N / B ^ j % B

lemma digit_aux (B j : ℕ) (hB : 0 < B) (M : List ℕ) :
    ∃ lo hi, (M.map (B ^ ·)).sum = lo + B ^ j * (M.count j + B * hi) ∧
      B * lo ≤ M.length * B ^ j := by
  induction M with
  | nil => exact ⟨0, 0, by simp, by simp⟩
  | cons n M ih =>
    obtain ⟨lo, hi, h1, h2⟩ := ih
    rcases lt_trichotomy n j with h | h | h
    · refine ⟨lo + B ^ n, hi, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, List.count_cons_of_ne h.ne, h1]; ring
      · have : B * B ^ n ≤ B ^ j := by rw [← pow_succ']; exact Nat.pow_le_pow_right hB h
        simp only [List.length_cons]; nlinarith
    · subst h
      refine ⟨lo, hi, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, List.count_cons_self, h1]; ring
      · simp only [List.length_cons]; nlinarith [Nat.zero_le (B ^ n)]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      refine ⟨lo, hi + B ^ d, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, List.count_cons_of_ne (by omega), h1]; ring
      · simp only [List.length_cons]; nlinarith [Nat.zero_le (B ^ j)]

/-- If a list of natural numbers has fewer than `B` entries, the digit of `∑ B ^ n` at the place
`j` is the number of entries equal to `j`. -/
theorem digit_sum {B : ℕ} (M : List ℕ) (hM : M.length < B) (j : ℕ) :
    digit B (M.map (B ^ ·)).sum j = M.count j := by
  have hB : 0 < B := by omega
  obtain ⟨lo, hi, h1, h2⟩ := digit_aux B j hB M
  have hlo : lo < B ^ j := by
    have : B * lo < B * B ^ j :=
      lt_of_le_of_lt h2 (Nat.mul_lt_mul_of_pos_right hM (pow_pos hB j))
    exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
  have hc : M.count j < B := lt_of_le_of_lt List.count_le_length hM
  rw [digit, h1, Nat.add_mul_div_left _ _ (pow_pos hB j), Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-! ### Counting pairs -/

lemma pairs_sum (B : ℕ) (L O : List Wt) :
    ((O.flatMap fun v => L.map fun μ => cd 3 μ + cv v).map (B ^ ·)).sum =
      genL B L * genO B O := by
  induction O with
  | nil => simp [genO]
  | cons v O ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, genO, genL, List.map_cons,
      List.sum_cons, List.map_map, Function.comp_def, pow_add, List.sum_map_mul_right]
    ring

lemma pairs_count {L O : List Wt} (hL : ∀ μ ∈ L, Box 6 μ) (hO : ∀ v ∈ O, TopWt v) {ν : Wt}
    (hν : Box 17 ν) (h11 : 11 ≤ ν.1) :
    (O.flatMap fun v => L.map fun μ => cd 3 μ + cv v).count (cq ν) =
      (O.map fun v => L.count (ν - v)).sum := by
  induction O with
  | nil => simp
  | cons v O ih =>
    rw [List.flatMap_cons, List.count_append, ih fun v hv => hO v (List.mem_cons_of_mem _ hv),
      List.map_cons, List.sum_cons]
    congr 1
    rw [List.count_eq_countP, List.countP_map, List.count_eq_countP]
    apply List.countP_congr
    intro μ hμ
    simp [code_inj (hL μ hμ) (hO v (List.mem_cons_self ..)) hν h11]

lemma pairs_length (L O : List Wt) :
    (O.flatMap fun v => L.map fun μ => cd 3 μ + cv v).length = O.length * L.length := by
  induction O with
  | nil => simp
  | cons v O ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons]
    ring

/-- The number of pairs of a weight `μ` in `L` and a vector `v` in `O` with `μ + v = ν` is a
digit of the product of the numbers of the two lists. -/
theorem sum_count_eq_digit {B : ℕ} {L O : List Wt} (hL : ∀ μ ∈ L, Box 6 μ)
    (hO : ∀ v ∈ O, TopWt v) (hB : O.length * L.length < B) {ν : Wt} (hν : Box 17 ν)
    (h11 : 11 ≤ ν.1) :
    (O.map fun v => L.count (ν - v)).sum = digit B (genL B L * genO B O) (cq ν) := by
  rw [← pairs_count hL hO hν h11, ← pairs_sum, digit_sum _ (by rwa [pairs_length])]

/-- A sum with signs `±1` is the difference of two sums. The entries with the first coordinate
below `5` are left out, if their terms vanish. -/
lemma sum_signed (O : List (Wt × ℤ)) (hO : ∀ p ∈ O, p.2 = 1 ∨ p.2 = -1) (f : Wt → ℕ)
    (hf : ∀ p ∈ O, ¬ 5 ≤ p.1.1 → f p.1 = 0) :
    (O.map fun p => p.2 * (f p.1 : ℤ)).sum =
      ((((O.filter fun p => p.2 = 1 ∧ 5 ≤ p.1.1).map Prod.fst).map f).sum : ℤ) -
        (((O.filter fun p => p.2 = -1 ∧ 5 ≤ p.1.1).map Prod.fst).map f).sum := by
  induction O with
  | nil => simp
  | cons p O ih =>
    have ih' := ih (fun q hq => hO q (List.mem_cons_of_mem _ hq))
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    have h0 := hf p (List.mem_cons_self ..)
    rcases hO p (List.mem_cons_self ..) with h | h <;> by_cases ht : 5 ≤ p.1.1
    · simp [h, ht, ih']; ring
    · simp [h, ht, ih', h0 ht]
    · simp [h, ht, ih']; ring
    · simp [h, ht, ih', h0 ht]

end TripleCoincidence
