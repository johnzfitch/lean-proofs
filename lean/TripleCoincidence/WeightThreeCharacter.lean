/-
"The Triple Coincidence at c = 26": Theorem 8.2, the decomposition of the space of weight 3 at
the level of characters.

Theorem 8.2 states that the space of weight 3 of the universal affine vertex algebra of `𝔣₄` is
`1 ⊕ V(0,0,1,0) ⊕ 2 V(0,1,0,0) ⊕ 3 V(1,0,0,0) ⊕ V(0,0,0,2) ⊕ V(2,0,0,0) ⊕ V(1,0,0,2) ⊕ V(3,0,0,0)`
and that `V(0,0,0,1)` has the multiplicity `0`. The paper proves it with the Weyl numerator
`∑_{w ∈ W} sgn(w) · m(λ + ρ - wρ)`, computed by a script. This file proves that this sum, the
function `weylMult` of `WeylNumerator`, has the values of the theorem for every dominant weight
`λ` (`weight_three_decomposition`). The weights are counted with the digits of natural numbers
(`WeylNumeratorDigits`), and the kernel does the arithmetic. `WeylOrbit` proves that the list
`weylOrbit` in the sum is the orbit of `ρ` with the signs of the Weyl group elements.

Two steps of the paper's proof are not formalized: that the space of weight 3 is
`Sym³ 𝔣₄ ⊕ 𝔣₄ ⊗ 𝔣₄ ⊕ 𝔣₄` (the theorem of Poincaré, Birkhoff and Witt), and that the sum is the
multiplicity of `V_λ` (complete reducibility and Weyl's character formula).
-/
import TripleCoincidence.WeylOrbit

namespace TripleCoincidence

/-! ### The number of the space of weight 3 -/

lemma box_ad : ∀ a ∈ adWeights, Box 2 a := by decide +kernel

/-- The weights of the space of weight 3 have coordinates of absolute value at most `3`. -/
lemma box_weightThree : ∀ μ ∈ weightThree, Box 6 μ := by
  intro μ hμ
  simp only [weightThree, List.mem_append, tensorWeights, List.mem_flatMap, List.mem_map] at hμ
  rcases hμ with (h | ⟨a, ha, b, hb, rfl⟩) | h
  · exact box_mono (box_symWeights box_ad 3 μ h) (by norm_num)
  · exact box_mono (box_add (box_ad a ha) (box_ad b hb)) (by norm_num)
  · exact box_mono (box_ad μ h) (by norm_num)

/-- The codes of the weights of `𝔣₄`. -/
def adCodes : List ℕ := adWeights.map (cd 1)

/-- The number of the weights of `𝔣₄`. -/
def genAd (B : ℕ) : ℕ := (adCodes.map (B ^ ·)).sum

/-- The number of the weights of `Sym³ 𝔣₄ ⊕ 𝔣₄ ⊗ 𝔣₄ ⊕ 𝔣₄`. -/
def genThree (B : ℕ) : ℕ :=
  fastSym B adCodes 3 + B ^ 88272 * (genAd B * genAd B) + B ^ 176544 * genAd B

theorem gen_weightThree (B : ℕ) : genL B weightThree = genThree B := by
  have h1 : ((symWeights adWeights 3).map fun μ => B ^ cd 3 μ).sum = fastSym B adCodes 3 :=
    (sym_gen B adWeights (fun a ha => low_of_box (box_ad a ha)) 3).2
  have h2 := gen_tensor B box_ad box_ad
  have h3 : (adWeights.map fun μ => B ^ cd 3 μ).sum = B ^ 176544 * genAd B := by
    simp only [genAd, adCodes, List.map_map, Function.comp_def]
    rw [List.map_congr_left fun a ha => by rw [cd_three (box_ad a ha), pow_add],
      List.sum_map_mul_left]
  rw [genL] at h2
  rw [weightThree, genL, List.map_append, List.map_append, List.sum_append, List.sum_append, h1,
    h2, h3]
  rfl

set_option maxRecDepth 100000 in
/-- The list of the weights has `27560` entries, the dimension of the space of weight 3 in the
paper. -/
theorem length_weightThree : weightThree.length = 27560 := by
  have h := gen_weightThree 1
  have h2 : genThree 1 = 27560 := by decide +kernel
  simpa [genL, h2] using h

/-! ### The orbit of `ρ` -/

/-- The vectors `wρ` with `w` of sign `1` and the first coordinate at least `5`. -/
def topEven : List Wt := (weylOrbit.filter fun p => p.2 = 1 ∧ 5 ≤ p.1.1).map Prod.fst

/-- The vectors `wρ` with `w` of sign `-1` and the first coordinate at least `5`. -/
def topOdd : List Wt := (weylOrbit.filter fun p => p.2 = -1 ∧ 5 ≤ p.1.1).map Prod.fst

set_option maxRecDepth 100000 in
lemma top_topEven : ∀ v ∈ topEven, TopWt v := by decide +kernel

set_option maxRecDepth 100000 in
lemma top_topOdd : ∀ v ∈ topOdd, TopWt v := by decide +kernel

set_option maxRecDepth 100000 in
lemma length_topEven : topEven.length = 168 := by decide +kernel

set_option maxRecDepth 100000 in
lemma length_topOdd : topOdd.length = 168 := by decide +kernel

/-! ### The Weyl numerator -/

/-- The product of the numbers of the space of weight 3 and of the vectors `wρ` of sign `1`. -/
def prodEven : ℕ := genThree (2 ^ 24) * genO (2 ^ 24) topEven

/-- The product of the numbers of the space of weight 3 and of the vectors `wρ` of sign `-1`. -/
def prodOdd : ℕ := genThree (2 ^ 24) * genO (2 ^ 24) topOdd

/-- The Weyl numerator at `ν = λ + ρ` is a difference of two digits. -/
theorem weylSum_eq {ν : Wt} (hν : Box 17 ν) (h11 : 11 ≤ ν.1) :
    (weylOrbit.map fun p => p.2 * (weightThree.count (ν - p.1) : ℤ)).sum =
      (digit (2 ^ 24) prodEven (cq ν) : ℤ) - digit (2 ^ 24) prodOdd (cq ν) := by
  have hf : ∀ p ∈ weylOrbit, ¬ 5 ≤ p.1.1 → weightThree.count (ν - p.1) = 0 := by
    intro p _ hp
    refine List.count_eq_zero_of_not_mem fun hmem => ?_
    have := box_weightThree _ hmem
    simp only [Box, Prod.fst_sub] at this
    omega
  rw [sum_signed weylOrbit sign_weylOrbit (fun v => weightThree.count (ν - v)) hf]
  have he := sum_count_eq_digit (B := 2 ^ 24) box_weightThree top_topEven
    (by rw [length_topEven, length_weightThree]; norm_num) hν h11
  have ho := sum_count_eq_digit (B := 2 ^ 24) box_weightThree top_topOdd
    (by rw [length_topOdd, length_weightThree]; norm_num) hν h11
  rw [gen_weightThree] at he ho
  change (((topEven.map fun v => weightThree.count (ν - v)).sum : ℕ) : ℤ) -
    ((topOdd.map fun v => weightThree.count (ν - v)).sum : ℕ) = _
  rw [he, ho]; rfl

/-- The difference of digits that gives the Weyl numerator at the weight with the Dynkin label
`(a, b, c, d)`. -/
def fastMult (a b c d : ℕ) : ℤ :=
  digit (2 ^ 24) prodEven (cq (highestWt ![a, b, c, d] + rho)) -
    digit (2 ^ 24) prodOdd (cq (highestWt ![a, b, c, d] + rho))

set_option maxRecDepth 100000 in
lemma fastMult_eq : ∀ a < 4, ∀ b < 2, ∀ c < 3, ∀ d < 4, 2 * a + 4 * b + 3 * c + 2 * d ≤ 6 →
    fastMult a b c d = tableMult ![a, b, c, d] := by decide +kernel

/-- **Theorem 8.2**, the decomposition, at the level of characters. For every dominant weight
`λ` of `F₄`, with the Dynkin label `l`, the sum `∑_{w ∈ W} sgn(w) · m(λ + ρ - wρ)` over the Weyl
group, where `m` is the multiplicity of a weight in `Sym³ 𝔣₄ ⊕ 𝔣₄ ⊗ 𝔣₄ ⊕ 𝔣₄`, has the value that
the theorem gives as the multiplicity of `V_λ`: `1` for `(0,0,0,0)`, `(0,0,1,0)`, `(0,0,0,2)`,
`(2,0,0,0)`, `(1,0,0,2)` and `(3,0,0,0)`, `2` for `(0,1,0,0)`, `3` for `(1,0,0,0)`, and `0` for
every other label. That the sum is the multiplicity of a module is not proved here; see the
header. -/
theorem weight_three_decomposition (l : Fin 4 → ℕ) : weylMult l = tableMult l := by
  by_cases h : 2 * l 0 + 4 * l 1 + 3 * l 2 + 2 * l 3 ≤ 6
  · have hl : l = ![l 0, l 1, l 2, l 3] := by funext i; fin_cases i <;> rfl
    have hν : Box 17 (highestWt l + rho) := by
      simp only [Box, highestWt, rho, Prod.fst_add, Prod.snd_add]; omega
    have h11 : 11 ≤ (highestWt l + rho).1 := by
      simp only [highestWt, rho, Prod.fst_add]; omega
    rw [weylMult, weylSum_eq hν h11]
    have key := fastMult_eq (l 0) (by omega) (l 1) (by omega) (l 2) (by omega) (l 3) (by omega) h
    rw [fastMult, ← hl] at key
    exact key
  · have h0 : tableMult l = 0 := by
      unfold tableMult
      split <;> first | rfl | omega
    rw [h0, weylMult]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have hb := box_weylOrbit p hp
    rw [List.count_eq_zero_of_not_mem, Nat.cast_zero, mul_zero]
    intro hmem
    have := box_weightThree _ hmem
    simp only [Box, highestWt, rho, Prod.fst_add, Prod.fst_sub] at this hb
    omega

/-- **Theorem 8.2**: the values of the Weyl numerator at the labels of the eight constituents and
at `(0,0,0,1)`, the label of the `26`. -/
theorem weight_three_multiplicities : weylMult ![0, 0, 0, 0] = 1 ∧ weylMult ![0, 0, 1, 0] = 1 ∧
    weylMult ![0, 1, 0, 0] = 2 ∧ weylMult ![1, 0, 0, 0] = 3 ∧ weylMult ![0, 0, 0, 2] = 1 ∧
    weylMult ![2, 0, 0, 0] = 1 ∧ weylMult ![1, 0, 0, 2] = 1 ∧ weylMult ![3, 0, 0, 0] = 1 ∧
    weylMult ![0, 0, 0, 1] = 0 := by
  simp only [weight_three_decomposition]
  decide

end TripleCoincidence
