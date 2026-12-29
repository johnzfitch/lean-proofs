/-
"On the Eliminability of Isomorphic Intermediate Representations in Polyglot Runtime Boundaries",
Section 4: representation chains, the Minimum-Cost Boundary Factorization (Theorem 4.2), the
copy hypothesis, and Corollary 4.4. The decomposition of a chain into runs (Corollary 4.5) is in
`Decomposition.lean`.

A chain `T₀ → T₁ → ⋯ → Tₙ` is Mathlib's `ComposableArrows Rep n`, a functor from `{0, …, n}`. Its
factors are indexed by `k : Fin n`, and `factor S k : T_k → T_{k+1}` is the paper's `φ_{k+1}`. The
paper's subsequence `φ_i, …, φ_j` goes from `T_{i-1}` to `T_j`; here it is given by its two ends
`a = i - 1` and `b = j`, and `j > i` reads `a + 1 < b`.
-/
import Eliminability.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Finset.Lattice.Fold

namespace Eliminability

open CategoryTheory

universe v u

variable {Rep : Type u} [Category.{v} Rep] {n : ℕ}

/-! ### Chains -/

/-- The `k`-th factor `T_k → T_{k+1}` of a chain. -/
def factor (S : ComposableArrows Rep n) (k : Fin n) : S.obj k.castSucc ⟶ S.obj k.succ :=
  S.map (homOfLE k.castSucc_lt_succ.le)

/-- The composite `T_a → T_b` of the factors between two places of a chain. -/
def between (S : ComposableArrows Rep n) {a b : Fin (n + 1)} (h : a ≤ b) : S.obj a ⟶ S.obj b :=
  S.map (homOfLE h)

/-- The indices of the factors between the places `a` and `b`. -/
def steps (a b : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun k => a ≤ k.castSucc ∧ k.succ ≤ b

@[simp] lemma mem_steps {a b : Fin (n + 1)} {k : Fin n} :
    k ∈ steps a b ↔ a ≤ k.castSucc ∧ k.succ ≤ b := by simp [steps]

lemma steps_nonempty {a b : Fin (n + 1)} (h : a < b) : (steps a b).Nonempty := by
  have hb := b.2
  rw [Fin.lt_def] at h
  exact ⟨⟨a, by omega⟩, mem_steps.2 ⟨by simp, by simp [Fin.le_def]; omega⟩⟩

lemma steps_self (a : Fin (n + 1)) : steps a a = ∅ := by
  ext k
  simp only [mem_steps, Finset.notMem_empty, iff_false, not_and, Fin.le_def, Fin.val_castSucc,
    Fin.val_succ]
  omega

lemma steps_succ {a : Fin (n + 1)} {k : Fin n} (h : a ≤ k.castSucc) :
    steps a k.succ = insert k (steps a k.castSucc) := by
  ext i
  simp only [mem_steps, Finset.mem_insert, Fin.le_def, Fin.val_castSucc, Fin.val_succ,
    Fin.ext_iff] at *
  omega

lemma notMem_steps {a : Fin (n + 1)} {k : Fin n} : k ∉ steps a k.castSucc := by
  simp only [mem_steps, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
  omega

lemma card_steps {a b : Fin (n + 1)} : (steps a b).card = (b : ℕ) - a := by
  induction b using Fin.induction with
  | zero =>
    have : steps a 0 = ∅ := by
      ext k; simp
    simp [this]
  | succ k ih =>
    by_cases h : a ≤ k.castSucc
    · rw [steps_succ h, Finset.card_insert_of_notMem notMem_steps, ih]
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *
      omega
    · have : steps a k.succ = ∅ := by
        ext i
        simp only [mem_steps, Finset.notMem_empty, iff_false, Fin.le_def, Fin.val_castSucc,
          Fin.val_succ] at *
        omega
      rw [this]
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Finset.card_empty] at *
      omega

lemma between_self (S : ComposableArrows Rep n) (a : Fin (n + 1)) :
    between S (le_refl a) = 𝟙 _ := S.map_id a

lemma between_comp (S : ComposableArrows Rep n) {a b c : Fin (n + 1)} (h : a ≤ b) (h' : b ≤ c) :
    between S h ≫ between S h' = between S (h.trans h') := (S.map_comp _ _).symm

lemma between_succ (S : ComposableArrows Rep n) {a : Fin (n + 1)} {k : Fin n}
    (h : a ≤ k.castSucc) (h' : a ≤ k.succ) :
    between S h' = between S h ≫ factor S k :=
  (between_comp S h k.castSucc_lt_succ.le).symm

/-- A property that holds for identities and is kept by composition with the factors between `a`
and `b` holds for the composite. -/
lemma between_induction (S : ComposableArrows Rep n) {a : Fin (n + 1)}
    {P : ∀ b, (S.obj a ⟶ S.obj b) → Prop} (one : P a (𝟙 _)) :
    ∀ {b : Fin (n + 1)} (h : a ≤ b), (∀ k ∈ steps a b, ∀ f : S.obj a ⟶ S.obj k.castSucc,
      P _ f → P _ (f ≫ factor S k)) → P b (between S h) := by
  intro b
  induction b using Fin.induction with
  | zero =>
    intro h _
    obtain rfl : a = 0 := le_antisymm h (Fin.zero_le _)
    rw [between_self]; exact one
  | succ k ih =>
    intro h step
    rcases h.lt_or_eq with h' | rfl
    · have h1 : a ≤ k.castSucc := Fin.le_castSucc_iff.2 h'
      rw [between_succ S h1 h]
      have hk : k ∈ steps a k.succ := mem_steps.2 ⟨h1, le_rfl⟩
      refine step k hk _ (ih h1 fun i hi => step i ?_)
      rw [steps_succ h1]; exact Finset.mem_insert_of_mem hi
    · rw [between_self]; exact one

section CostModel

variable (M : CostModel Rep)

/-- Definition 4.1: every factor of a representation chain has nontrivial cost. -/
def CostModel.IsChain (S : ComposableArrows Rep n) : Prop := ∀ k, M.IsNontrivial (factor S k)

/-- Definition 4.1: the factors between `a` and `b` are payload isomorphisms. -/
def CostModel.IsRun (S : ComposableArrows Rep n) (a b : Fin (n + 1)) : Prop :=
  ∀ k ∈ steps a b, M.PayloadIso (factor S k)

/-- The componentwise minimum `min_k R(φ_k)` over the factors between `a` and `b`. -/
def CostModel.minCost (S : ComposableArrows Rep n) {a b : Fin (n + 1)} (h : a < b) : Cost :=
  (steps a b).inf' (steps_nonempty h) fun k => M.cost (factor S k)

/-- Additivity of `R` along a chain. -/
lemma CostModel.cost_between (S : ComposableArrows Rep n) {a b : Fin (n + 1)} (h : a ≤ b) :
    M.cost (between S h) = ∑ k ∈ steps a b, M.cost (factor S k) := by
  revert h
  induction b using Fin.induction with
  | zero =>
    intro h
    obtain rfl : a = 0 := le_antisymm h (Fin.zero_le _)
    rw [between_self, M.cost_id, steps_self, Finset.sum_empty]
  | succ k ih =>
    intro h
    rcases h.lt_or_eq with h' | rfl
    · have h1 : a ≤ k.castSucc := Fin.le_castSucc_iff.2 h'
      rw [between_succ S h1 h, M.cost_comp, ih h1, steps_succ h1,
        Finset.sum_insert notMem_steps, add_comm]
    · rw [between_self, M.cost_id, steps_self, Finset.sum_empty]

variable {M}

/-- The composite of a run of payload isomorphisms is one. -/
lemma CostModel.IsRun.payloadIso {S : ComposableArrows Rep n} {a b : Fin (n + 1)}
    (hU : M.IsRun S a b) (h : a ≤ b) : M.PayloadIso (between S h) :=
  between_induction S (P := fun _ f => M.PayloadIso f) (PayloadIso.id _) h
    fun k hk _ hf => hf.comp (hU k hk)

/-! ### The factorization theorem -/

/-- `(1,0,0) ≤ min_k R(φ_k)` holds exactly when every factor copies (text after Theorem 4.2). -/
theorem CostModel.oneCopy_le_minCost_iff {S : ComposableArrows Rep n} {a b : Fin (n + 1)}
    (h : a < b) : ![1, 0, 0] ≤ M.minCost S h ↔ ∀ k ∈ steps a b, 1 ≤ M.cost (factor S k) 0 := by
  simp only [minCost, Finset.le_inf'_iff, oneCopy_le_iff]

/-- If every factor copies and there are at least two, the componentwise minimum is less than the
sum, and the composite makes at least `b - a` copies. -/
lemma CostModel.minCost_lt {S : ComposableArrows Rep n} {a b : Fin (n + 1)} (hab : (a : ℕ) + 1 < b)
    (h : a < b) (hcopy : ∀ k ∈ steps a b, 1 ≤ M.cost (factor S k) 0) :
    M.minCost S h < ∑ k ∈ steps a b, M.cost (factor S k) := by
  obtain ⟨i, hi⟩ := steps_nonempty h
  have hcard : 1 < (steps a b).card := by rw [card_steps]; omega
  obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne hcard i
  have h1 : M.cost (factor S i) + M.cost (factor S j) ≤
      ∑ k ∈ steps a b, M.cost (factor S k) :=
    Finset.add_le_sum (f := fun k => M.cost (factor S k)) (fun _ _ => zero_le) hi hj hne.symm
  refine lt_of_lt_of_le ?_ h1
  refine Pi.lt_def.2 ⟨(Finset.inf'_le _ hi).trans le_self_add, 0, ?_⟩
  have h2 : M.minCost S h 0 ≤ M.cost (factor S i) 0 := Finset.inf'_le (f := fun k =>
    M.cost (factor S k)) hi 0
  have h3 := hcopy j hj
  rw [Pi.add_apply]; omega

/-- Theorem 4.2 with the weaker hypothesis named after it: only the composite of the run has to
preserve the payload. `δ` is the direct transfer. The number of factors is `b - a`, so
`b - a - 1` is the paper's `j - i`. -/
theorem CostModel.factorization_of_composite (S : ComposableArrows Rep n) {a b : Fin (n + 1)}
    (h : a < b) (hab : (a : ℕ) + 1 < b) (hU : M.PayloadIso (between S h.le))
    (hcopy : ∀ k ∈ steps a b, 1 ≤ M.cost (factor S k) 0)
    (δ : S.obj a ⟶ S.obj b) (hδU : M.PayloadIso δ) (hδ : M.cost δ = ![1, 0, 0]) :
    M.U.map δ = M.U.map (between S h.le) ∧
    (M.cost δ ≤ M.minCost S h ∧ M.minCost S h < ∑ k ∈ steps a b, M.cost (factor S k)) ∧
    M.cost (between S h.le) = ∑ k ∈ steps a b, M.cost (factor S k) ∧
    M.cost δ 0 + (b - a - 1) ≤ M.cost (between S h.le) 0 := by
  refine ⟨hδU.map_eq hU, ⟨?_, minCost_lt hab h hcopy⟩, M.cost_between S h.le, ?_⟩
  · rw [hδ]; exact (oneCopy_le_minCost_iff h).2 hcopy
  · rw [M.cost_between, Finset.sum_apply, hδ]
    have := Finset.card_nsmul_le_sum (steps a b) (fun k => M.cost (factor S k) 0) 1 hcopy
    rw [card_steps, smul_eq_mul, mul_one] at this
    simp only [Matrix.cons_val_zero]
    omega

/-- **Theorem 4.2 (Minimum-Cost Boundary Factorization), (a) and (b).** Let the factors between `a`
and `b` be payload isomorphisms, at least two of them, each making at least one copy, and let
`δ : T_a → T_b` be a direct transfer with `U(δ) = id` and `R(δ) = (1,0,0)`. Then `U(δ)` is `U` of
the composite, `R(δ) ≤ min_k R(φ_k) < ∑_k R(φ_k)`, the sum is the cost of the composite, and the
replacement saves at least `b - a - 1` copies, which is the paper's `j - i`.

The run need not be maximal. The nontrivial costs of Definition 4.1 follow from the copy
hypothesis for the factors that matter. -/
theorem CostModel.factorization (S : ComposableArrows Rep n) {a b : Fin (n + 1)}
    (h : a < b) (hab : (a : ℕ) + 1 < b) (hU : M.IsRun S a b)
    (hcopy : ∀ k ∈ steps a b, 1 ≤ M.cost (factor S k) 0)
    (δ : S.obj a ⟶ S.obj b) (hδU : M.PayloadIso δ) (hδ : M.cost δ = ![1, 0, 0]) :
    M.U.map δ = M.U.map (between S h.le) ∧
    (M.cost δ ≤ M.minCost S h ∧ M.minCost S h < ∑ k ∈ steps a b, M.cost (factor S k)) ∧
    M.cost (between S h.le) = ∑ k ∈ steps a b, M.cost (factor S k) ∧
    M.cost δ 0 + (b - a - 1) ≤ M.cost (between S h.le) 0 :=
  factorization_of_composite S h hab (hU.payloadIso h.le) hcopy δ hδU hδ

/-- **Theorem 4.2 (c).** If every payload isomorphism `A → B` makes at least one copy, then a
direct transfer of cost `(1,0,0)` has the least cost among them. -/
theorem CostModel.direct_least {A B : Rep} (δ : A ⟶ B) (hδU : M.PayloadIso δ)
    (hδ : M.cost δ = ![1, 0, 0]) (h : ∀ ψ : A ⟶ B, M.PayloadIso ψ → 1 ≤ M.cost ψ 0) :
    IsLeast {c | ∃ ψ : A ⟶ B, M.PayloadIso ψ ∧ M.cost ψ = c} (M.cost δ) := by
  refine ⟨⟨δ, hδU, rfl⟩, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [hδ]
  exact oneCopy_le_iff.2 (h ψ hψ)

end CostModel

/-! ### The copy hypothesis is needed -/

/-- A model with one space, in which every cost vector is the cost of one morphism and every
morphism is a payload isomorphism. -/
def uniformModel : CostModel (SingleObj (Multiplicative Cost)) where
  U := (Functor.const _).obj allBytes
  cost φ := Multiplicative.toAdd φ
  cost_id _ := rfl
  cost_comp f g := add_comm (Multiplicative.toAdd g) (Multiplicative.toAdd f)

/-- The morphism of `uniformModel` with a given cost. -/
def ofCost (c : Cost) : SingleObj.star (Multiplicative Cost) ⟶ SingleObj.star _ :=
  Multiplicative.ofAdd c

lemma uniformModel_payloadIso {A B : SingleObj (Multiplicative Cost)} (φ : A ⟶ B) :
    uniformModel.PayloadIso φ := ⟨rfl, rfl⟩

/-- The copy hypothesis of Theorem 4.2 is needed (text after the theorem). In a chain of one bare
call `(0,0,1)` and one bare allocation `(0,1,0)` both factors and the direct transfer are payload
isomorphisms, but `(1,0,0)` is neither below the componentwise minimum nor below the cost of the
chain: the `memcpy` adds a copy. -/
theorem copy_hypothesis_needed :
    let S := ComposableArrows.mk₂ (ofCost ![0, 0, 1]) (ofCost ![0, 1, 0])
    uniformModel.IsChain S ∧ uniformModel.IsRun S 0 2 ∧
    uniformModel.PayloadIso (ofCost ![1, 0, 0]) ∧
    ¬ uniformModel.cost (ofCost ![1, 0, 0]) ≤ uniformModel.minCost S (a := 0) (b := 2) (by decide) ∧
    ¬ uniformModel.cost (ofCost ![1, 0, 0]) ≤
      uniformModel.cost (between S (a := 0) (b := 2) (by decide)) := by
  intro S
  have h0 : uniformModel.cost (factor S 0) = ![0, 0, 1] := rfl
  have h1 : uniformModel.cost (factor S 1) = ![0, 1, 0] := rfl
  refine ⟨?_, fun k _ => uniformModel_payloadIso _, uniformModel_payloadIso _, ?_, ?_⟩
  · intro k
    change 0 < uniformModel.cost (factor S k)
    fin_cases k
    · exact h0 ▸ lt_iff_le_not_ge.2 (by decide)
    · exact h1 ▸ lt_iff_le_not_ge.2 (by decide)
  · intro h
    have := (CostModel.oneCopy_le_minCost_iff _).1 h 0 (by decide)
    rw [h0] at this
    exact absurd this (by decide)
  · intro h
    rw [CostModel.cost_between, show steps (0 : Fin 3) 2 = {0, 1} by decide,
      Finset.sum_pair (by decide), h0, h1] at h
    exact absurd h (by decide)

/-! ### Extism -/

/-- **Corollary 4.4 (Extism elimination).** `φ₂ : T_C → T_Go` and `φ₃ : T_Go → T_Wasm` are payload
isomorphisms with `R(φ₂) = (1,1,1)` and `R(φ₃) ≥ (2,1,4)`. These are statements of Section 3 about
the code, and enter as hypotheses. Then the componentwise minimum is `(1,1,1)`, the chain costs at
least `(3,2,5)`, and every direct payload isomorphism `δ : T_C → T_Wasm` of cost at most `(1,1,1)`
has the payload of the chain, satisfies the bound in (b), and saves a copy. The cost `(1,0,0)` of
Theorem 4.2 and the cost `(1,1,1)`, with one allocation and one call, are both covered. -/
theorem extism {M : CostModel Rep} {TC TGo TWasm : Rep} (φ₂ : TC ⟶ TGo) (φ₃ : TGo ⟶ TWasm)
    (h₂ : M.PayloadIso φ₂) (h₃ : M.PayloadIso φ₃) (c₂ : M.cost φ₂ = ![1, 1, 1])
    (c₃ : ![2, 1, 4] ≤ M.cost φ₃) :
    M.cost φ₂ ⊓ M.cost φ₃ = ![1, 1, 1] ∧ ![3, 2, 5] ≤ M.cost (φ₂ ≫ φ₃) ∧
    ∀ δ : TC ⟶ TWasm, M.PayloadIso δ → M.cost δ ≤ ![1, 1, 1] →
      M.U.map δ = M.U.map (φ₂ ≫ φ₃) ∧
      M.cost δ ≤ M.cost φ₂ ⊓ M.cost φ₃ ∧ M.cost φ₂ ⊓ M.cost φ₃ < M.cost φ₂ + M.cost φ₃ ∧
      M.cost δ 0 + 1 ≤ M.cost (φ₂ ≫ φ₃) 0 := by
  have e1 : M.cost φ₂ ⊓ M.cost φ₃ = ![1, 1, 1] := by
    rw [c₂, inf_eq_left]
    exact le_trans (by decide) c₃
  have e2 : (![3, 2, 5] : Cost) ≤ M.cost φ₂ + M.cost φ₃ := by
    rw [c₂]
    exact le_trans (by decide) (add_le_add_right c₃ _)
  refine ⟨e1, by rwa [M.cost_comp], fun δ hδ cδ => ⟨hδ.map_eq (h₂.comp h₃), by rwa [e1], ?_, ?_⟩⟩
  · rw [e1]; exact lt_of_lt_of_le (lt_iff_le_not_ge.2 (by decide)) e2
  · rw [M.cost_comp]
    have h1 := cδ 0
    have h2 := e2 0
    simp only [Matrix.cons_val_zero] at h1 h2
    omega

end Eliminability
