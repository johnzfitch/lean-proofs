/-
"Entropy-Stratified Filesystem Reconstruction", Section 4.1: the value of a set of questions, and
Theorem 4.2 on submodularity and the greedy batch.

The placements `X k` are measurable functions with finitely many values on an arbitrary probability
space. The theorem of Nemhauser, Wolsey and Fisher, which the paper cites, is proved in `Greedy`.
-/
import EntropyStratified.Entropy
import EntropyStratified.Greedy
import Mathlib.Data.Finset.Interval

namespace EntropyStratified

open Finset MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] {α : ι → Type*} [∀ k, Fintype (α k)]

/-! ### Definition 4.1 -/

/-- The joint variable `X_S = (X_k)_{k ∈ S}`. -/
def joint (X : ∀ k, Ω → α k) (S : Finset ι) (ω : Ω) : ∀ k : S, α k := fun k => X k ω

/-- Definition 4.1, the value of asking about component `k` when the questions in `S` have been
asked: `V(C_k | S) = |C_k| + μ H(X_k | X_S)`. Here `size k` is the number of files in component `k`,
and `μ` is the number of files one bit is worth. -/
noncomputable def questionValue (size : ι → ℕ) (μ : ℝ) (P : Measure Ω) (X : ∀ k, Ω → α k) (k : ι)
    (S : Finset ι) : ℝ :=
  size k + μ * condEntropy P (X k) (joint X S)

/-- What is gained in all by asking the questions of the list one after another, when the questions
in `S` have been asked before. -/
noncomputable def cumulative (size : ι → ℕ) (μ : ℝ) (P : Measure Ω) (X : ∀ k, Ω → α k) :
    Finset ι → List ι → ℝ
  | _, [] => 0
  | S, k :: l => questionValue size μ P X k S + cumulative size μ P X (insert k S) l

/-- `V(S) = ∑_{k ∈ S} |C_k| + μ H(X_S)`. -/
noncomputable def value (size : ι → ℕ) (μ : ℝ) (P : Measure Ω) (X : ∀ k, Ω → α k)
    (S : Finset ι) : ℝ :=
  ∑ k ∈ S, (size k : ℝ) + μ * entropy P (joint X S)

/-- The greedy strategy of Theorem 4.2: start with no question, and in each of `L` steps add a
question of the highest value among those not yet asked. -/
structure IsGreedyBatch (size : ι → ℕ) (μ : ℝ) (P : Measure Ω) (X : ∀ k, Ω → α k)
    (S : ℕ → Finset ι) (L : ℕ) : Prop where
  zero : S 0 = ∅
  step : ∀ i < L, ∃ k ∉ S i, S (i + 1) = insert k (S i) ∧
    ∀ j ∉ S i, questionValue size μ P X j (S i) ≤ questionValue size μ P X k (S i)

variable [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ k, Ω → α k}

omit [DecidableEq ι] [∀ k, Fintype (α k)] [∀ k, MeasurableSingletonClass (α k)] in
lemma measurable_joint (hX : ∀ k, Measurable (X k)) (S : Finset ι) : Measurable (joint X S) :=
  measurable_pi_iff.2 fun k => hX k

omit [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
  [IsProbabilityMeasure P] in
/-- `X_{S ∪ {k}}` and the pair `(X_k, X_S)` determine each other. -/
lemma entropy_joint_insert (k : ι) (S : Finset ι) :
    entropy P (joint X (insert k S)) = entropy P (fun ω => (X k ω, joint X S ω)) := by
  let φ : α k × (∀ i : S, α i) → ∀ i : (insert k S : Finset ι), α i := fun p i =>
    if h : (i : ι) ∈ S then p.2 ⟨i, h⟩ else
      cast (congrArg α ((mem_insert.1 i.2).resolve_right h).symm) p.1
  let ψ : (∀ i : (insert k S : Finset ι), α i) → α k × (∀ i : S, α i) := fun x =>
    (x ⟨k, mem_insert_self k S⟩, fun i => x ⟨i, mem_insert_of_mem i.2⟩)
  have h1 : joint X (insert k S) = φ ∘ fun ω => (X k ω, joint X S ω) := by
    funext ω i
    obtain ⟨i, hi⟩ := i
    by_cases h : i ∈ S
    · simp [joint, φ, h]
    · obtain rfl := (mem_insert.1 hi).resolve_right h
      simp [joint, φ, h]
  have h2 : (fun ω => (X k ω, joint X S ω)) = ψ ∘ joint X (insert k S) := rfl
  exact entropy_eq_of_comp P φ ψ h1 h2

/-- The chain rule for one more question. -/
lemma entropy_insert (hX : ∀ k, Measurable (X k)) (k : ι) (S : Finset ι) :
    entropy P (joint X (insert k S)) =
      entropy P (joint X S) + condEntropy P (X k) (joint X S) := by
  rw [entropy_joint_insert, chain_rule (hX k) (measurable_joint hX S)]

/-- Conditioning on more questions reduces entropy: `H(X_k | X_T) ≤ H(X_k | X_S)` for `S ⊆ T`. -/
lemma condEntropy_anti (hX : ∀ k, Measurable (X k)) (k : ι) {S T : Finset ι} (h : S ⊆ T) :
    condEntropy P (X k) (joint X T) ≤ condEntropy P (X k) (joint X S) :=
  condEntropy_le_comp (hX k) (measurable_joint hX T) fun (x : ∀ i : T, α i) (i : S) => x ⟨i, h i.2⟩

/-- The text after Definition 4.1: the answer about component `k` lowers the entropy of the whole
reconstruction `X = (X_1, …, X_K)` by `H(X_k | X_S)`. -/
theorem information_gain [Fintype ι] (hX : ∀ k, Measurable (X k)) (k : ι) (S : Finset ι) :
    condEntropy P (fun ω i => X i ω) (joint X S) -
      condEntropy P (fun ω i => X i ω) (fun ω => (joint X S ω, X k ω)) =
      condEntropy P (X k) (joint X S) := by
  have hall : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX
  have hS := measurable_joint hX S
  have h1 := chain_rule (P := P) hall hS
  have h2 := chain_rule (P := P) hall (hS.prodMk (hX k))
  have h3 := chain_rule (P := P) (hX k) hS
  have e1 : entropy P (fun ω => ((fun i => X i ω), joint X S ω)) =
      entropy P (fun ω i => X i ω) :=
    entropy_comp_injective P (fun ω i => X i ω)
      (e := fun x : ∀ i, α i => (x, fun i : S => x i)) fun a b h => (Prod.ext_iff.1 h).1
  have e2 : entropy P (fun ω => ((fun i => X i ω), (joint X S ω, X k ω))) =
      entropy P (fun ω i => X i ω) :=
    entropy_comp_injective P (fun ω i => X i ω)
      (e := fun x : ∀ i, α i => (x, (fun i : S => x i, x k))) fun a b h => (Prod.ext_iff.1 h).1
  have e3 : entropy P (fun ω => (joint X S ω, X k ω)) =
      entropy P (fun ω => (X k ω, joint X S ω)) :=
    entropy_comp_injective P (fun ω => (X k ω, joint X S ω)) (e := Prod.swap)
      Prod.swap_injective
  linarith

/-- The text after Definition 4.1: a component whose placement follows from the earlier answers
contributes no information. -/
theorem no_information (hX : ∀ k, Measurable (X k)) (k : ι) (S : Finset ι)
    (φ : (∀ i : S, α i) → α k) (h : ∀ ω, X k ω = φ (joint X S ω)) :
    condEntropy P (X k) (joint X S) = 0 := by
  rw [show X k = φ ∘ joint X S from funext h]
  exact condEntropy_comp_self (measurable_joint hX S) φ

/-! ### Theorem 4.2 -/

variable {size : ι → ℕ} {μ : ℝ}

omit [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)] in
lemma entropy_joint_empty (P : Measure Ω) [IsProbabilityMeasure P] (X : ∀ k, Ω → α k) :
    entropy P (joint X (∅ : Finset ι)) = 0 := by
  have h : ∀ b, joint X (∅ : Finset ι) ⁻¹' {b} = Set.univ := by
    intro b; ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact funext fun i => absurd i.2 (notMem_empty _)
  simp [entropy, h]

omit [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)] in
lemma value_empty : value size μ P X ∅ = 0 := by
  simp [value, entropy_joint_empty]

/-- The marginal value of a question that has not been asked is its value of Definition 4.1. -/
theorem value_insert (hX : ∀ k, Measurable (X k)) {k : ι} {S : Finset ι} (hk : k ∉ S) :
    value size μ P X (insert k S) - value size μ P X S = questionValue size μ P X k S := by
  rw [value, value, questionValue, sum_insert hk, entropy_insert hX]; ring

/-- Theorem 4.2, first part: asking the questions of a set in any order gains
`V(S) = ∑_{k ∈ S} |C_k| + μ H(X_S)`. -/
theorem cumulative_eq_value (hX : ∀ k, Measurable (X k)) {l : List ι} (hl : l.Nodup) :
    cumulative size μ P X ∅ l = value size μ P X l.toFinset := by
  have key : ∀ (l : List ι) (S : Finset ι), l.Nodup → (∀ k ∈ l, k ∉ S) →
      cumulative size μ P X S l = value size μ P X (S ∪ l.toFinset) - value size μ P X S := by
    intro l
    induction l with
    | nil => intro S _ _; simp [cumulative]
    | cons k l ih =>
      intro S hl hS
      rw [List.nodup_cons] at hl
      rw [cumulative, ih (insert k S) hl.2, ← value_insert hX (hS k List.mem_cons_self),
        List.toFinset_cons, insert_union, union_insert]
      · ring
      · intro j hj
        rw [mem_insert, not_or]
        exact ⟨fun h => hl.1 (h ▸ hj), hS j (List.mem_cons_of_mem _ hj)⟩
  rw [key l ∅ hl fun k _ => notMem_empty k, value_empty, empty_union, sub_zero]

lemma questionValue_nonneg (hX : ∀ k, Measurable (X k)) (hμ : 0 ≤ μ) (k : ι) (S : Finset ι) :
    0 ≤ questionValue size μ P X k S :=
  add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg hμ (condEntropy_nonneg (measurable_joint hX S) (X k)))

/-- Theorem 4.2, second part: `V` is monotone. -/
theorem value_monotone (hX : ∀ k, Measurable (X k)) (hμ : 0 ≤ μ) :
    Monotone (value size μ P X) := by
  rw [monotone_iff_forall_le_insert]
  intro S k hk
  linarith [value_insert (size := size) (μ := μ) (P := P) hX hk,
    questionValue_nonneg (size := size) (μ := μ) (P := P) hX hμ k S]

/-- Theorem 4.2, second part: `V` is submodular. -/
theorem value_submodular (hX : ∀ k, Measurable (X k)) (hμ : 0 ≤ μ) :
    Submodular (value size μ P X) := by
  intro S T hST k hk
  rw [value_insert hX hk, value_insert hX fun h => hk (hST h), questionValue, questionValue]
  linarith [mul_le_mul_of_nonneg_left (condEntropy_anti (P := P) hX k hST) hμ]

/-- The greedy strategy of the paper is the greedy choice for the set function `V`. -/
lemma IsGreedyBatch.isGreedy (hX : ∀ k, Measurable (X k)) (hμ : 0 ≤ μ) {S : ℕ → Finset ι} {L : ℕ}
    (h : IsGreedyBatch size μ P X S L) : IsGreedy (value size μ P X) S L := by
  refine ⟨h.zero, fun i hi => ?_⟩
  obtain ⟨k, hk, hk1, hk2⟩ := h.step i hi
  refine ⟨k, hk1, fun j => ?_⟩
  have h1 := value_insert (size := size) (μ := μ) (P := P) hX hk
  by_cases hj : j ∈ S i
  · rw [insert_eq_of_mem hj]
    linarith [questionValue_nonneg (size := size) (μ := μ) (P := P) hX hμ k (S i)]
  · linarith [value_insert (size := size) (μ := μ) (P := P) hX hj, hk2 j hj]

omit [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
  [IsProbabilityMeasure P] in
lemma IsGreedyBatch.card {S : ℕ → Finset ι} {L : ℕ} (h : IsGreedyBatch size μ P X S L) :
    ∀ i ≤ L, #(S i) = i := by
  intro i
  induction i with
  | zero => intro _; rw [h.zero, card_empty]
  | succ i ih =>
    intro hi
    obtain ⟨k, hk, hk1, -⟩ := h.step i hi
    rw [hk1, card_insert_of_notMem hk, ih (by omega)]

/-- Theorem 4.2, third part: the greedy strategy gives a set of `L` questions whose value is at
least `1 - 1/e` of the value of any set `O` of `L` questions, so of the largest such value. The
batch is chosen from the model, before any answer comes in. -/
theorem greedy_batch (hX : ∀ k, Measurable (X k)) (hμ : 0 ≤ μ) {S : ℕ → Finset ι} {L : ℕ}
    (h : IsGreedyBatch size μ P X S L) :
    #(S L) = L ∧ ∀ O : Finset ι, #O = L →
      (1 - Real.exp (-1)) * value size μ P X O ≤ value size μ P X (S L) :=
  ⟨h.card L le_rfl, fun O hO => greedy_ratio value_empty (value_monotone hX hμ)
    (value_submodular hX hμ) (h.isGreedy hX hμ) O hO.le⟩

omit [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
  [IsProbabilityMeasure P] in
/-- The greedy strategy can be carried out for every number `L` of questions up to the number of
components. -/
theorem exists_greedyBatch [Fintype ι] (size : ι → ℕ) (μ : ℝ) (P : Measure Ω)
    (X : ∀ k, Ω → α k) {L : ℕ} (hL : L ≤ Fintype.card ι) :
    ∃ S, IsGreedyBatch size μ P X S L := by
  have hstep : ∀ S : Finset ι, ∃ T : Finset ι, S ≠ univ → ∃ k ∉ S, T = insert k S ∧
      ∀ j ∉ S, questionValue size μ P X j S ≤ questionValue size μ P X k S := by
    intro S
    by_cases hS : S = univ
    · exact ⟨S, fun h => absurd hS h⟩
    · obtain ⟨k, hk, hmax⟩ := exists_max_image Sᶜ (fun k => questionValue size μ P X k S)
        (nonempty_iff_ne_empty.2 fun h => hS (by simpa using h))
      exact ⟨insert k S, fun _ => ⟨k, mem_compl.1 hk, rfl, fun j hj => hmax j (mem_compl.2 hj)⟩⟩
  choose next hnext using hstep
  obtain ⟨S, h0, hS⟩ : ∃ S : ℕ → Finset ι, S 0 = ∅ ∧ ∀ i, S (i + 1) = next (S i) :=
    ⟨fun n => Nat.rec ∅ (fun _ T => next T) n, rfl, fun _ => rfl⟩
  have hcard : ∀ i, #(S i) ≤ i := by
    intro i
    induction i with
    | zero => rw [h0, card_empty]
    | succ i ih =>
      rw [hS]
      by_cases h : S i = univ
      · have h1 : Fintype.card ι ≤ i := by rw [← card_univ, ← h]; exact ih
        exact (card_le_univ _).trans (by omega)
      · obtain ⟨k, hk, h1, -⟩ := hnext (S i) h
        rw [h1, card_insert_of_notMem hk]; omega
  refine ⟨S, h0, fun i hi => hS i ▸ hnext (S i) fun h => ?_⟩
  have := hcard i
  rw [h, card_univ] at this
  omega

end EntropyStratified
