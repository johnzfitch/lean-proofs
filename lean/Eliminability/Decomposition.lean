/-
"On the Eliminability of Isomorphic Intermediate Representations in Polyglot Runtime Boundaries",
Corollary 4.5: a representation chain partitions into the factors that are not payload
isomorphisms and maximal runs of consecutive payload isomorphisms, and the factorization of
Theorem 4.2 collapses each run of length at least two that satisfies its hypotheses.

The partition is given by its cut places `0 = c₀ < c₁ < ⋯ < c_m = n`. A place is a cut unless the
factors on both sides of it are payload isomorphisms. `collapse` is the new chain
`T_{c₀} → T_{c₁} → ⋯ → T_{c_m}`, in which each run that satisfies the hypotheses is replaced by a
direct transfer and every other piece keeps its composite.
-/
import Eliminability.Factorization
import Mathlib.Data.Finset.Sort

namespace Eliminability

open CategoryTheory

universe v u

variable {n : ℕ}

/-! ### Runs and cuts -/

/-- The factors between `a` and `b` are a maximal run of factors with the property `p`: there is at
least one, all have `p`, and the factors just before `a` and just after `b`, if any, do not. -/
structure IsMaximalRun (p : Fin n → Prop) (a b : Fin (n + 1)) : Prop where
  lt : a < b
  all : ∀ k ∈ steps a b, p k
  left : ∀ k : Fin n, k.succ = a → ¬ p k
  right : ∀ k : Fin n, k.castSucc = b → ¬ p k

/-- The places `0 = c₀ < ⋯ < c_m = n` cut the factors into pieces, each of which is a single factor
without the property `p` or a maximal run of factors with it. -/
structure IsPartition (p : Fin n → Prop) {m : ℕ} (c : Fin (m + 1) → Fin (n + 1)) : Prop where
  strictMono : StrictMono c
  zero : c 0 = 0
  last : c (Fin.last m) = Fin.last n
  piece : ∀ i : Fin m,
    (∃ k : Fin n, c i.castSucc = k.castSucc ∧ c i.succ = k.succ ∧ ¬ p k) ∨
      IsMaximalRun p (c i.castSucc) (c i.succ)

/-- A place is a cut unless the factors on both sides of it have the property `p`. -/
def IsCut (p : Fin n → Prop) (x : Fin (n + 1)) : Prop :=
  ∀ k k' : Fin n, k.succ = x → k'.castSucc = x → ¬ (p k ∧ p k')

lemma isCut_zero (p : Fin n → Prop) : IsCut p 0 := fun k _ h => absurd h (Fin.succ_ne_zero k)

lemma isCut_last (p : Fin n → Prop) : IsCut p (Fin.last n) :=
  fun _ k' _ h => absurd h (Fin.castSucc_lt_last k').ne

/-- If no place strictly between `a` and `b` is a cut, and `a` and `b` are cuts, then `a` and `b`
bound a single factor without `p` or a maximal run. -/
lemma piece_of_cuts {p : Fin n → Prop} {a b : Fin (n + 1)} (hab : a < b) (ha : IsCut p a)
    (hb : IsCut p b) (h : ∀ x, a < x → x < b → ¬ IsCut p x) :
    (∃ k : Fin n, a = k.castSucc ∧ b = k.succ ∧ ¬ p k) ∨ IsMaximalRun p a b := by
  have hb' := b.2
  have hab' : (a : ℕ) < b := hab
  obtain ⟨k, hk⟩ : ∃ k : Fin n, a = k.castSucc := ⟨⟨a, by omega⟩, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin n, b = l.succ :=
    ⟨⟨b - 1, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
  rcases (show (b : ℕ) = a + 1 ∨ (a : ℕ) + 1 < b by omega) with h1 | h1
  · obtain rfl : l = k := Fin.ext (by
      have := congrArg Fin.val hk; have := congrArg Fin.val hl
      simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
    by_cases hp : p l
    · refine Or.inr ⟨hab, fun i hi => ?_, fun i hi hpi => ha i l hi hk.symm ⟨hpi, hp⟩,
        fun i hi hpi => hb l i hl.symm hi ⟨hp, hpi⟩⟩
      obtain rfl : i = l := by
        subst hk
        have := mem_steps.1 hi
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at this h1
        exact Fin.ext (by omega)
      exact hp
    · exact Or.inl ⟨l, hk, hl, hp⟩
  · have key : ∀ i ∈ steps a b, p i := by
      intro i hi
      obtain ⟨h2, h3⟩ := mem_steps.1 hi
      rcases h2.lt_or_eq with h4 | h4
      · have h5 := h _ h4 (lt_of_lt_of_le i.castSucc_lt_succ h3)
        simp only [IsCut, not_forall, not_not] at h5
        obtain ⟨_, k', _, h6, _, h7⟩ := h5
        rwa [← Fin.castSucc_injective n h6]
      · have h5 := h i.succ (h4 ▸ i.castSucc_lt_succ) (lt_of_le_of_ne h3 fun e => by
          rw [h4, ← e] at h1
          simp only [Fin.val_castSucc, Fin.val_succ] at h1
          omega)
        simp only [IsCut, not_forall, not_not] at h5
        obtain ⟨k', _, h6, _, h7, _⟩ := h5
        rwa [← Fin.succ_injective n h6]
    refine Or.inr ⟨hab, key, fun i hi hpi => ha i k hi hk.symm ⟨hpi, key k ?_⟩,
      fun i hi hpi => hb l i hl.symm hi ⟨key l ?_, hpi⟩⟩
    · rw [mem_steps, ← hk]
      refine ⟨le_rfl, ?_⟩
      rw [Fin.le_def, Fin.val_succ]
      have := congrArg Fin.val hk
      simp only [Fin.val_castSucc] at this
      omega
    · rw [mem_steps, ← hl]
      refine ⟨?_, le_rfl⟩
      rw [Fin.le_def, Fin.val_castSucc]
      have := congrArg Fin.val hl
      simp only [Fin.val_succ] at this
      omega

/-- **Corollary 4.5, the partition.** For every property `p` of the factors of a chain, the chain
partitions into the single factors without `p` and the maximal runs of factors with `p`. -/
theorem exists_partition (p : Fin n → Prop) :
    ∃ (m : ℕ) (c : Fin (m + 1) → Fin (n + 1)), IsPartition p c := by
  classical
  let C : Finset (Fin (n + 1)) := Finset.univ.filter (IsCut p)
  have h0 : 0 ∈ C := by simp [C, isCut_zero]
  have hl : Fin.last n ∈ C := by simp [C, isCut_last]
  obtain ⟨m, hm⟩ : ∃ m, C.card = m + 1 :=
    ⟨C.card - 1, by have := Finset.card_pos.2 ⟨_, h0⟩; omega⟩
  have hmem : ∀ i, IsCut p (C.orderEmbOfFin hm i) := fun i =>
    (Finset.mem_filter.1 (C.orderEmbOfFin_mem hm i)).2
  have hrange : ∀ x, IsCut p x → ∃ i, C.orderEmbOfFin hm i = x := fun x hx => by
    have : x ∈ Set.range (C.orderEmbOfFin hm) := by
      rw [Finset.range_orderEmbOfFin]; simpa [C] using hx
    exact this
  have mono := (C.orderEmbOfFin hm).strictMono
  refine ⟨m, C.orderEmbOfFin hm, mono, ?_, ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := hrange 0 (isCut_zero p)
    exact le_antisymm (hi ▸ mono.monotone (Fin.zero_le i)) (Fin.zero_le _)
  · obtain ⟨i, hi⟩ := hrange _ (isCut_last p)
    exact le_antisymm (Fin.le_last _) (hi ▸ mono.monotone (Fin.le_last i))
  · refine piece_of_cuts (mono i.castSucc_lt_succ) (hmem _) (hmem _) fun x hx hx' hcut => ?_
    obtain ⟨j, rfl⟩ := hrange x hcut
    have h1 := mono.lt_iff_lt.1 hx
    have h2 := mono.lt_iff_lt.1 hx'
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega

/-- Every factor lies in exactly one piece of a partition. -/
theorem existsUnique_piece {m : ℕ} {c : Fin (m + 1) → Fin (n + 1)} (hc : StrictMono c)
    (h0 : c 0 = 0) (hl : c (Fin.last m) = Fin.last n) (k : Fin n) :
    ∃! i : Fin m, k ∈ steps (c i.castSucc) (c i.succ) := by
  have ex : ∀ j : Fin (m + 1), k.succ ≤ c j → ∃ i : Fin m, k ∈ steps (c i.castSucc) (c i.succ) := by
    intro j
    induction j using Fin.induction with
    | zero => intro h; rw [h0] at h; exact absurd h (not_le_of_gt (Fin.succ_pos k))
    | succ i ih =>
      intro h
      by_cases h' : k.succ ≤ c i.castSucc
      · exact ih h'
      · refine ⟨i, mem_steps.2 ⟨?_, h⟩⟩
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *
        omega
  obtain ⟨i, hi⟩ := ex (Fin.last m) (hl ▸ Fin.le_last _)
  refine ⟨i, hi, fun i' hi' => ?_⟩
  have aux : ∀ i i' : Fin m, k ∈ steps (c i.castSucc) (c i.succ) →
      k ∈ steps (c i'.castSucc) (c i'.succ) → ¬ i < i' := by
    intro i i' hi hi' hlt
    have h1 : c i.succ ≤ c i'.castSucc := hc.monotone (Fin.succ_le_castSucc_iff.2 hlt)
    have h2 := (mem_steps.1 hi).2.trans (h1.trans (mem_steps.1 hi').1)
    exact absurd h2 (not_le_of_gt k.castSucc_lt_succ)
  exact le_antisymm (not_lt.1 (aux i i' hi hi')) (not_lt.1 (aux i' i hi' hi))

/-- The partition is determined by `p`: the places `c_i` are exactly the cuts. -/
theorem IsPartition.range_eq {p : Fin n → Prop} {m : ℕ} {c : Fin (m + 1) → Fin (n + 1)}
    (h : IsPartition p c) : Set.range c = {x | IsCut p x} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩ k k' hk hk' ⟨hp, hp'⟩
    obtain ⟨i, hi, -⟩ := existsUnique_piece h.strictMono h.zero h.last k
    obtain ⟨h1, h2⟩ := mem_steps.1 hi
    have h3 := h.strictMono.lt_iff_lt.1 (hk ▸ lt_of_le_of_lt h1 k.castSucc_lt_succ)
    have h4 := h.strictMono.le_iff_le.1 (hk ▸ h2)
    obtain rfl : j = i.succ := by
      simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h3 h4
      exact Fin.ext (by simp only [Fin.val_succ]; omega)
    rcases h.piece i with ⟨l, _, hl, hpl⟩ | hr
    · rw [hl] at hk
      exact hpl (Fin.succ_injective n hk ▸ hp)
    · exact hr.right k' hk' hp'
  · intro hx
    by_contra hne
    have hx0 : x ≠ 0 := fun e => hne ⟨0, h.zero.trans e.symm⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hx0
    obtain ⟨i, hi, -⟩ := existsUnique_piece h.strictMono h.zero h.last k
    obtain ⟨h1, h2⟩ := mem_steps.1 hi
    have h3 : k.succ < c i.succ := lt_of_le_of_ne h2 fun e => hne ⟨_, e.symm⟩
    rcases h.piece i with ⟨l, hl, hl', _⟩ | hr
    · rw [hl] at h1
      rw [hl'] at h3
      simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h1 h3
      omega
    · have h4 := (c i.succ).2
      have h5 : (k : ℕ) + 1 < c i.succ := by simpa [Fin.lt_def] using h3
      let k' : Fin n := ⟨k + 1, by omega⟩
      have hk' : k'.castSucc = k.succ := rfl
      refine hx k k' rfl hk' ⟨hr.all k hi, hr.all k' (mem_steps.2 ⟨?_, ?_⟩)⟩
      · exact h1.trans k.castSucc_lt_succ.le
      · rw [Fin.le_def, Fin.val_succ]; exact h5

/-! ### Collapsing the runs -/

/-- The composite of a whole chain. -/
abbrev total {Rep : Type u} [Category.{v} Rep] (S : ComposableArrows Rep n) :
    S.obj 0 ⟶ S.obj (Fin.last n) := between S (Fin.zero_le _)

lemma steps_total : steps (0 : Fin (n + 1)) (Fin.last n) = Finset.univ := by
  ext k; simp [Fin.le_last]

section CostModel

variable {Rep : Type u} [Category.{v} Rep] (M : CostModel Rep)

/-- The hypotheses of Theorem 4.2 for the factors between `a` and `b`: at least two factors, all
payload isomorphisms, each with a copy, and there is a direct transfer. -/
def CostModel.Collapsible (S : ComposableArrows Rep n) (a b : Fin (n + 1)) : Prop :=
  (a : ℕ) + 1 < b ∧ M.IsRun S a b ∧ (∀ k ∈ steps a b, 1 ≤ M.cost (factor S k) 0) ∧
    ∃ δ : S.obj a ⟶ S.obj b, M.PayloadIso δ ∧ M.cost δ = ![1, 0, 0]

open Classical in
/-- What the factorization puts between two places of a chain: a direct transfer if the hypotheses
of Theorem 4.2 hold there, and the composite of the chain otherwise. -/
noncomputable def CostModel.replacement (S : ComposableArrows Rep n) {a b : Fin (n + 1)}
    (h : a ≤ b) : S.obj a ⟶ S.obj b :=
  if hc : M.Collapsible S a b then hc.2.2.2.choose else between S h

variable {M}

lemma CostModel.replacement_of_not {S : ComposableArrows Rep n} {a b : Fin (n + 1)} (h : a ≤ b)
    (hc : ¬ M.Collapsible S a b) : M.replacement S h = between S h := by
  rw [replacement, dite_eq_right hc]

lemma CostModel.replacement_spec {S : ComposableArrows Rep n} {a b : Fin (n + 1)} (h : a ≤ b)
    (hc : M.Collapsible S a b) :
    M.PayloadIso (M.replacement S h) ∧ M.cost (M.replacement S h) = ![1, 0, 0] := by
  rw [replacement, dite_eq_left hc]
  exact hc.2.2.2.choose_spec

/-- Theorem 4.2 for the replacement of a run. -/
lemma CostModel.replacement_bound {S : ComposableArrows Rep n} {a b : Fin (n + 1)} (h : a ≤ b)
    (hc : M.Collapsible S a b) :
    M.U.map (M.replacement S h) = M.U.map (between S h) ∧
    M.cost (M.replacement S h) < M.cost (between S h) ∧
    M.cost (M.replacement S h) 0 + (b - a - 1) ≤ M.cost (between S h) 0 := by
  have hab : a < b := Fin.lt_def.2 (by have := hc.1; omega)
  obtain ⟨h1, h2⟩ := replacement_spec h hc
  obtain ⟨e1, ⟨e2, e3⟩, e4, e5⟩ := factorization S hab hc.1 hc.2.1 hc.2.2.1 _ h1 h2
  exact ⟨e1, e4 ▸ lt_of_le_of_lt e2 e3, e5⟩

variable (M)

/-- **Corollary 4.5, the new chain.** The chain `T_{c₀} → ⋯ → T_{c_m}` whose `i`-th factor is a
direct transfer if the hypotheses of Theorem 4.2 hold between `c_i` and `c_{i+1}`, and the
composite of the old factors otherwise. -/
noncomputable def CostModel.collapse (S : ComposableArrows Rep n) {m : ℕ}
    {c : Fin (m + 1) → Fin (n + 1)} (hc : Monotone c) : ComposableArrows Rep m :=
  ComposableArrows.mkOfObjOfMapSucc (fun i => S.obj (c i))
    fun i => M.replacement S (hc i.castSucc_lt_succ.le)

variable {M}

lemma CostModel.factor_collapse (S : ComposableArrows Rep n) {m : ℕ} {c : Fin (m + 1) → Fin (n + 1)}
    (hc : Monotone c) (i : Fin m) :
    factor (M.collapse S hc) i = M.replacement S (hc i.castSucc_lt_succ.le) :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ (fun i => S.obj (c i))
    (fun i => M.replacement S (hc i.castSucc_lt_succ.le)) i i.2

/-- **Corollary 4.5, piece by piece.** Let `c` be the partition of a chain into factors that are not
payload isomorphisms and maximal runs. The new chain keeps the former, keeps runs of length one, and
replaces each longer run that satisfies the hypotheses of Theorem 4.2 by a payload isomorphism of
cost `(1,0,0)`. A longer run that does not satisfy them keeps its composite. -/
theorem CostModel.collapse_factor (S : ComposableArrows Rep n) {m : ℕ}
    {c : Fin (m + 1) → Fin (n + 1)}
    (hp : IsPartition (fun k => M.PayloadIso (factor S k)) c) (i : Fin m) :
    let hc := hp.strictMono.monotone
    let h := hc i.castSucc_lt_succ.le
    ((∃ k : Fin n, c i.castSucc = k.castSucc ∧ c i.succ = k.succ ∧ ¬ M.PayloadIso (factor S k)) →
      factor (M.collapse S hc) i = between S h) ∧
    ((c i.succ : ℕ) = c i.castSucc + 1 → factor (M.collapse S hc) i = between S h) ∧
    (¬ M.Collapsible S (c i.castSucc) (c i.succ) → factor (M.collapse S hc) i = between S h) ∧
    (M.Collapsible S (c i.castSucc) (c i.succ) →
      M.PayloadIso (factor (M.collapse S hc) i) ∧
        M.cost (factor (M.collapse S hc) i) = ![1, 0, 0]) := by
  intro hc h
  have e := factor_collapse (M := M) S hc i
  have one : (c i.succ : ℕ) = c i.castSucc + 1 → factor (M.collapse S hc) i = between S h :=
    fun h1 => e.trans (replacement_of_not h fun h2 => by have := h2.1; omega)
  refine ⟨?_, one, fun h1 => e.trans (replacement_of_not h h1), fun h1 => ?_⟩
  · rintro ⟨k, h1, h2, -⟩
    exact one (by rw [h1, h2]; rfl)
  · rw [e]; exact replacement_spec h h1

open Classical in
/-- **Corollary 4.5, the whole chain.** Collapsing all runs that satisfy the hypotheses of
Theorem 4.2 keeps the payload map of the composite and does not raise its cost. It saves at least
`length - 1` copies for each collapsed run, and lowers the cost if at least one run is collapsed.
The payload maps are compared with `HEq`, because the ends of the new chain are the places `c₀ = 0`
and `c_m = n` of the old one. -/
theorem CostModel.collapse_total (S : ComposableArrows Rep n) {m : ℕ}
    {c : Fin (m + 1) → Fin (n + 1)}
    (hp : IsPartition (fun k => M.PayloadIso (factor S k)) c) :
    let T := M.collapse S hp.strictMono.monotone
    HEq (M.U.map (total T)) (M.U.map (total S)) ∧
    M.cost (total T) ≤ M.cost (total S) ∧
    (M.cost (total T) 0 + ∑ i with M.Collapsible S (c (Fin.castSucc i)) (c i.succ),
      ((c i.succ : ℕ) - c i.castSucc - 1) ≤ M.cost (total S) 0) ∧
    ((∃ i : Fin m, M.Collapsible S (c i.castSucc) (c i.succ)) →
      M.cost (total T) < M.cost (total S)) := by
  intro T
  have hc := hp.strictMono.monotone
  have hle : ∀ i : Fin m, c i.castSucc ≤ c i.succ := fun i => hc i.castSucc_lt_succ.le
  have hT : ∀ i, factor T i = M.replacement S (hle i) := factor_collapse S hc
  -- the old chain, cut at the same places
  let S' : ComposableArrows Rep m := hc.functor ⋙ S
  have hS' : ∀ {i j : Fin (m + 1)} (h : i ≤ j), between S' h = between S (hc h) := fun _ => rfl
  have hf : ∀ i, factor S' i = between S (hle i) := fun _ => rfl
  have hU : ∀ j : Fin (m + 1), M.U.map (between T (Fin.zero_le j)) =
      M.U.map (between S' (Fin.zero_le j)) := by
    intro j
    induction j using Fin.induction with
    | zero => rw [between_self, between_self, M.U.map_id, M.U.map_id]; rfl
    | succ i ih =>
      rw [between_succ T (Fin.zero_le _), between_succ S' (Fin.zero_le _), M.U.map_comp,
        M.U.map_comp, ih]
      have : M.U.map (factor T i) = M.U.map (factor S' i) := by
        rw [hT, hf]
        by_cases h : M.Collapsible S (c i.castSucc) (c i.succ)
        · exact (replacement_bound (hle i) h).1
        · rw [replacement_of_not _ h]; rfl
      rw [this]; rfl
  have hends : ∀ (x y : Fin (n + 1)) (h : x ≤ y), x = 0 → y = Fin.last n →
      HEq (M.U.map (between S h)) (M.U.map (total S)) ∧
        M.cost (between S h) = M.cost (total S) := by
    rintro x y h rfl rfl; exact ⟨HEq.rfl, rfl⟩
  obtain ⟨hU', hcost⟩ := hends _ _ (hc (Fin.zero_le (Fin.last m))) hp.zero hp.last
  have cT : M.cost (total T) = ∑ i, M.cost (factor T i) := by
    rw [M.cost_between, steps_total]
  have cS : M.cost (total S) = ∑ i, M.cost (between S (hle i)) := by
    have := M.cost_between S' (Fin.zero_le (Fin.last m))
    rw [steps_total] at this
    exact hcost.symm.trans this
  have hi : ∀ i, M.cost (factor T i) ≤ M.cost (between S (hle i)) := fun i => by
    rw [hT]
    by_cases h : M.Collapsible S (c i.castSucc) (c i.succ)
    · exact (replacement_bound (hle i) h).2.1.le
    · rw [replacement_of_not _ h]; exact le_rfl
  refine ⟨(heq_of_eq (hU (Fin.last m))).trans hU', ?_, ?_, ?_⟩
  · rw [cT, cS]; exact Finset.sum_le_sum fun i _ => hi i
  · rw [cT, cS, Finset.sum_apply, Finset.sum_apply, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · rw [hT]; exact (replacement_bound (hle i) h).2.2
    · exact hi i 0
  · rintro ⟨i, h⟩
    rw [cT, cS]
    refine Finset.sum_lt_sum (fun i _ => hi i) ⟨i, Finset.mem_univ _, ?_⟩
    rw [hT]; exact (replacement_bound (hle i) h).2.1

end CostModel

end Eliminability
