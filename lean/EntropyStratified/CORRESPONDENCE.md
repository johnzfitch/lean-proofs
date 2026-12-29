# Entropy-Stratified Filesystem Reconstruction: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`entropy-stratified-reconstruction`](https://github.com/johnzfitch/entropy-stratified-reconstruction). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Definition 2.1 (placement function)

A placement is a function from the files to the nodes of the tree. Without constraints there are `|Nodes|^N` of them.

```lean
-- Graph.lean
theorem card_placements_all (F X : Type*) [Finite F] (N : Set X) :
    Nat.card (F → N) = Nat.card N ^ Nat.card F
```

## Definition 2.2 (reference graph)

A directed labeled graph on the files. An edge `(f_i, f_j, r_ij)` means that `f_i` references `f_j` via the relative path `r_ij`.

```lean
-- Graph.lean
structure RefGraph (F X : Type*) where
  edge : Set (F × Equiv.Perm X × F)

def relPath (g : FreeGroup Name) : Equiv.Perm (FreeGroup Name) := Equiv.mulRight g

lemma relPath_mul (g h : FreeGroup Name) : relPath h * relPath g = relPath (g * h)

lemma relPath_injective : Function.Injective (relPath (Name := Name))

def word (p : List Name) : FreeGroup Name := FreeGroup.mk (p.map (·, true))

lemma word_append (p q : List Name) : word (p ++ q) = word p * word q

lemma word_injective : Function.Injective (word (Name := Name))

theorem relPath_down_iff (w p q : List Name) :
    relPath (word w) (word p) = word q ↔ q = p ++ w

theorem relPath_up_iff (u p q : List Name) :
    relPath (word u)⁻¹ (word p) = word q ↔ p = q ++ u
```

## Definition 2.3 (rigid component)

A connected component, with edge directions ignored, is rigid if each label fixes the position of either endpoint given the other (reversibility), and the composed relative path between two files is the same along every path (consistency). An isolated file is a rigid component of size one. A label with `..` is not reversible unless the name of the directory it leaves is known.

```lean
-- Graph.lean
inductive RefGraph.Walk (G : RefGraph F X) (a : F) : F → Equiv.Perm X → Prop
  | nil : G.Walk a a 1
  | fwd {i j : F} {σ r : Equiv.Perm X} : G.Walk a i σ → (i, r, j) ∈ G.edge → G.Walk a j (r * σ)
  | bwd {i j : F} {σ r : Equiv.Perm X} : G.Walk a i σ → (j, r, i) ∈ G.edge → G.Walk a j (r⁻¹ * σ)

def RefGraph.conn (G : RefGraph F X) : Setoid F where
  r a b := ∃ σ, G.Walk a b σ
  iseqv := ⟨fun _ => ⟨1, .nil⟩, fun ⟨_, h⟩ => ⟨_, h.symm⟩, fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩⟩

def RefGraph.Comp (G : RefGraph F X) : Type _ := Quotient G.conn

def RefGraph.comp (G : RefGraph F X) (f : F) : G.Comp := Quotient.mk G.conn f

def RefGraph.Rigid (G : RefGraph F X) (c : G.Comp) : Prop :=
  ∀ a b, G.comp a = c → G.comp b = c → ∀ σ τ, G.Walk a b σ → G.Walk a b τ → σ = τ

theorem rigid_of_isolated {f : F} (h : ∀ r j, (f, r, j) ∉ G.edge ∧ (j, r, f) ∉ G.edge) :
    G.Rigid (G.comp f) ∧ ∀ g, G.comp g = G.comp f → g = f

theorem rigid_of_original {G : RefGraph F (FreeGroup Name)} (g : F → FreeGroup Name)
    (h : ∀ i r j, (i, r, j) ∈ G.edge → r = relPath ((g i)⁻¹ * g j)) (c : G.Comp) : G.Rigid c

def resolveUp (w p : List Name) : List Name := p.dropLast ++ w

theorem resolveUp_not_injective {a b : Name} (hab : a ≠ b) (w : List Name) :
    ¬ Function.Injective (resolveUp w)

theorem resolveUp_eq_iff (w p q : List Name) :
    resolveUp w p = resolveUp w q ↔ p.dropLast = q.dropLast
```

## Theorem 2.4 (dimensionality reduction)

If every connected component `C_1, …, C_K` is rigid, the placements that satisfy every label are the product of the sets `Pos(C_k)` of anchor positions from which every file of `C_k` resolves to a node. So their number is `∏ |Pos(C_k)| ≤ |Nodes|^K`.

```lean
-- Graph.lean
def RefGraph.Satisfies (G : RefGraph F X) (N : Set X) (π : F → X) : Prop :=
  (∀ f, π f ∈ N) ∧ ∀ i r j, (i, r, j) ∈ G.edge → r (π i) = π j

def RefGraph.Pos (G : RefGraph F X) (N : Set X) (f₀ : F) : Set X :=
  {p | ∀ f σ, G.Walk f₀ f σ → σ p ∈ N}

lemma mem_Pos_iff {f₀ : F} (h : G.Rigid (G.comp f₀)) {N : Set X} {p : X} :
    p ∈ G.Pos N f₀ ↔ ∀ f, G.comp f = G.comp f₀ → ∃ σ, G.Walk f₀ f σ ∧ σ p ∈ N

theorem satisfies_apply_walk {N : Set X} {π : F → X} (hπ : G.Satisfies N π) {a b : F}
    {σ : Equiv.Perm X} (h : G.Walk a b σ) : π b = σ (π a)

def anchorPositions (N : Set X) (anchor : G.Comp → F) (π : {π : F → X // G.Satisfies N π})
    (c : G.Comp) : G.Pos N (anchor c) :=
  ⟨π.1 (anchor c), fun f σ h => by rw [← satisfies_apply_walk π.2 h]; exact π.2.1 f⟩

theorem placements_bijective (hG : ∀ c, G.Rigid c) (N : Set X) {anchor : G.Comp → F}
    (ha : ∀ c, G.comp (anchor c) = c) :
    Function.Bijective (anchorPositions (G := G) N anchor)

theorem card_placements [Fintype G.Comp] (hG : ∀ c, G.Rigid c) (N : Set X) [Finite N]
    {anchor : G.Comp → F} (ha : ∀ c, G.comp (anchor c) = c) :
    Nat.card {π : F → X // G.Satisfies N π} = ∏ c, Nat.card (G.Pos N (anchor c)) ∧
      ∏ c, Nat.card (G.Pos N (anchor c)) ≤ Nat.card N ^ Fintype.card G.Comp

lemma card_comp_le [Finite F] (G : RefGraph F X) : Nat.card G.Comp ≤ Nat.card F

lemma exists_anchors (G : RefGraph F X) : ∃ anchor : G.Comp → F, ∀ c, G.comp (anchor c) = c
```

## Definition 2.6 (organizational entropy)

`e(f) = σ(-α deg(f) - β depth(f) - γ 1[manifest-listed] - δ 1[log-verified])` with positive weights. Then `0 < e(f) ≤ 1/2`, with `e(f) = 1/2` exactly when `f` has no structural information.

```lean
-- Score.lean
structure FileInfo where
  deg : ℕ
  depth : ℕ
  manifest : Bool
  logged : Bool

def FileInfo.none : FileInfo := ⟨0, 0, false, false⟩

noncomputable def score (α β γ δ : ℝ) (i : FileInfo) : ℝ :=
  Real.sigmoid (-α * i.deg - β * i.depth - γ * (if i.manifest then 1 else 0) -
    δ * (if i.logged then 1 else 0))

lemma score_arg_nonpos (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (i : FileInfo) :
    -α * i.deg - β * i.depth - γ * (if i.manifest then 1 else 0) -
      δ * (if i.logged then 1 else 0) ≤ 0

theorem score_mem (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (i : FileInfo) :
    0 < score α β γ δ i ∧ score α β γ δ i ≤ 1 / 2

theorem score_eq_half_iff (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (i : FileInfo) :
    score α β γ δ i = 1 / 2 ↔ i = FileInfo.none
```

## Definition 2.7 (entropy stratification)

For `0 < τ₁ < τ₂ ≤ 1/2` the files are the disjoint union of three strata.

```lean
-- Score.lean
def rigidStratum (e : F → ℝ) (τ₁ : ℝ) : Set F := {f | e f < τ₁}

def semiStratum (e : F → ℝ) (τ₁ τ₂ : ℝ) : Set F := {f | τ₁ ≤ e f ∧ e f < τ₂}

def stochStratum (e : F → ℝ) (τ₂ : ℝ) : Set F := {f | τ₂ ≤ e f}

theorem strata_partition (e : F → ℝ) {τ₁ τ₂ : ℝ} (h : τ₁ < τ₂) :
    rigidStratum e τ₁ ∪ semiStratum e τ₁ τ₂ ∪ stochStratum e τ₂ = Set.univ ∧
      Disjoint (rigidStratum e τ₁) (semiStratum e τ₁ τ₂) ∧
      Disjoint (rigidStratum e τ₁) (stochStratum e τ₂) ∧
      Disjoint (semiStratum e τ₁ τ₂) (stochStratum e τ₂)

theorem no_information_stochastic (info : F → FileInfo) {τ₂ : ℝ} (h : τ₂ ≤ 1 / 2) {f : F}
    (hf : info f = FileInfo.none) :
    f ∈ stochStratum (fun f => score α β γ δ (info f)) τ₂

theorem stochStratum_eq_empty (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (info : F → FileInfo) {τ₂ : ℝ} (h : 1 / 2 < τ₂) :
    stochStratum (fun f => score α β γ δ (info f)) τ₂ = ∅
```

## Definition 2.9 (burst)

The files are ordered by sector offset, and `Δ_i = off(f_{i+1}) - off(f_i) - ⌈size(f_i)/s⌉`. A burst is a maximal run of files with `Δ_i ≤ θ`. The last statement is not in the paper: every file lies in exactly one burst.

```lean
-- Burst.lean
def gap (off size : ℕ → ℕ) (s i : ℕ) : ℤ := off (i + 1) - off i - ⌈(size i : ℚ) / s⌉

structure IsRun (Δ : ℕ → ℤ) (θ : ℤ) (n a b : ℕ) : Prop where
  le : a ≤ b
  lt : b < n
  gap_le : ∀ i, a ≤ i → i < b → Δ i ≤ θ

structure IsBurst (Δ : ℕ → ℤ) (θ : ℤ) (n a b : ℕ) : Prop where
  run : IsRun Δ θ n a b
  maximal : ∀ a' b', IsRun Δ θ n a' b' → a' ≤ a → b ≤ b' → a' = a ∧ b' = b

theorem existsUnique_burst {i : ℕ} (hi : i < n) :
    ∃! p : ℕ × ℕ, IsBurst Δ θ n p.1 p.2 ∧ p.1 ≤ i ∧ i ≤ p.2
```

## Definition 3.1 (log oracle)

A partial function from the files to their original paths.

```lean
-- Oracle.lean
abbrev Oracle (F P : Type*) := F → Option P

def Oracle.dom (L : Oracle F P) : Set F := {f | (L f).isSome}

def Oracle.Correct (L : Oracle F P) (truth : F → P) : Prop := ∀ f x, L f = some x → x = truth f
```

## Definition 3.3 (conflict set, consistency score)

`𝒦 = {f ∈ dom ℒ : π(f) ≠ ℒ(f)}` and `κ = 1 - |𝒦| / |dom ℒ|`, with `κ = 1` if the oracle covers no file.

```lean
-- Oracle.lean
def conflicts (π : F → P) (L : Oracle F P) : Set F := {f | ∃ x, L f = some x ∧ π f ≠ x}

noncomputable def consistencyScore (π : F → P) (L : Oracle F P) : ℝ :=
  1 - (conflicts π L).ncard / L.dom.ncard

theorem consistencyScore_mem [Finite F] (π : F → P) (L : Oracle F P) :
    0 ≤ consistencyScore π L ∧ consistencyScore π L ≤ 1

theorem consistencyScore_eq_one_iff [Finite F] (π : F → P) (L : Oracle F P) :
    consistencyScore π L = 1 ↔ conflicts π L = ∅
```

## Theorem 3.4 (error detection)

The oracle is correct where it is defined, each file is covered independently with probability `p`, and the reconstruction does not depend on which files are covered. (a) If `M` files are misplaced, at least one is in the conflict set with probability `1 - (1-p)^M ≥ 1 - e^{-pM}`. (b) If there are `w` wrong answers, each misplacing at least `c` files, every one is exposed with probability at least `1 - w(1-p)^c`. With `m` answers, error rate `ε` and an average of `c̄` files in the `m` components asked about, the expected value of `M` is about `mεc̄`. In Lean the reconstruction is a fixed function. `detect_one_dependent` shows that (a) fails if it may depend on which files are covered.

```lean
-- Oracle.lean
structure IsRandomOracle (μ : Measure Ω) (L : Ω → Oracle F P) (truth : F → P) (p : F → ℝ) :
    Prop where
  correct : ∀ ω, (L ω).Correct truth
  meas : ∀ f, MeasurableSet {ω | f ∈ (L ω).dom}
  indep : iIndepSet (fun f => {ω | f ∈ (L ω).dom}) μ
  prob : ∀ f, μ.real {ω | f ∈ (L ω).dom} = p f

def misplaced (π truth : F → P) : Finset F := univ.filter fun f => π f ≠ truth f

-- assumes [MeasureTheory.IsProbabilityMeasure μ]
theorem prob_exposed (h : IsRandomOracle μ L truth p) {S : Finset F}
    (hS : ∀ f ∈ S, π f ≠ truth f) :
    μ.real {ω | ∃ f ∈ S, f ∈ conflicts π (L ω)} = 1 - ∏ f ∈ S, (1 - p f)

-- assumes [MeasureTheory.IsProbabilityMeasure μ]
theorem detect_one {p : ℝ} (h : IsRandomOracle μ L truth fun _ => p) :
    μ.real {ω | (conflicts π (L ω)).Nonempty} = 1 - (1 - p) ^ #(misplaced π truth) ∧
      1 - Real.exp (-(p * #(misplaced π truth))) ≤ 1 - (1 - p) ^ #(misplaced π truth)

-- assumes [MeasureTheory.IsProbabilityMeasure μ]
theorem detect_all {p : ℝ} (h : IsRandomOracle μ L truth fun _ => p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w c : ℕ} (C : Fin w → Finset F) (hC : ∀ i, C i ⊆ misplaced π truth) (hc : ∀ i, c ≤ #(C i)) :
    1 - w * (1 - p) ^ c ≤ μ.real {ω | ∀ i, ∃ f ∈ C i, f ∈ conflicts π (L ω)}

theorem exists_randomOracle [Finite F] (truth : F → P) {p : F → ℝ} (hp0 : ∀ f, 0 ≤ p f)
    (hp1 : ∀ f, p f ≤ 1) :
    ∃ (μ : Measure (F → Bool)) (L : (F → Bool) → Oracle F P),
      IsProbabilityMeasure μ ∧ IsRandomOracle μ L truth p

theorem detect_one_dependent : ∃ (μ : Measure (Bool → Bool)) (L : (Bool → Bool) → Oracle Bool Bool)
    (truth : Bool → Bool) (π : (Bool → Bool) → Bool → Bool), IsProbabilityMeasure μ ∧
      IsRandomOracle μ L truth (fun _ => 1 / 2) ∧ (∀ ω, #(misplaced (π ω) truth) = 1) ∧
      μ.real {ω | (conflicts (π ω) (L ω)).Nonempty} = 1 / 4 ∧
      (1 : ℝ) - (1 - 1 / 2) ^ 1 = 1 / 2

-- assumes [MeasureTheory.IsProbabilityMeasure μ]
theorem expected_misplaced_eq {m : ℕ} {W : Fin m → Set Ω} (hW : ∀ i, MeasurableSet (W i)) {ε : ℝ}
    (hε : ∀ i, μ.real (W i) = ε) {C : Fin m → Finset F}
    (hC : Pairwise fun i j => Disjoint (C i) (C j)) {π : Ω → F → P}
    (hπ : ∀ ω f, π ω f ≠ truth f ↔ ∃ i, ω ∈ W i ∧ f ∈ C i) :
    ∫ ω, (#(misplaced (π ω) truth) : ℝ) ∂μ = ε * ∑ i, (#(C i) : ℝ)

-- assumes [MeasureTheory.IsProbabilityMeasure μ]
theorem expected_misplaced {m : ℕ} {W : Fin m → Set Ω} (hW : ∀ i, MeasurableSet (W i)) {ε : ℝ}
    (hε : ∀ i, μ.real (W i) = ε) {C : Fin m → Finset F}
    (hC : Pairwise fun i j => Disjoint (C i) (C j)) {π : Ω → F → P}
    (hπ : ∀ ω f, π ω f ≠ truth f ↔ ∃ i, ω ∈ W i ∧ f ∈ C i) {K : ℕ}
    (hs : (∑ i, (#(C i) : ℝ)) / m = Fintype.card F / K) :
    ∫ ω, (#(misplaced (π ω) truth) : ℝ) ∂μ = m * ε * Fintype.card F / K
```

## Remark 3.2 (oracle coverage), last sentence

If the coverage varies from file to file, the lower bounds of Theorem 3.4 hold with `p` replaced by the least coverage probability among the misplaced files. The equality in (a) becomes an inequality.

```lean
-- Oracle.lean
-- assumes [MeasureTheory.IsProbabilityMeasure μ]
theorem detect_one_of_le (h : IsRandomOracle μ L truth p) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : ∀ f ∈ misplaced π truth, q ≤ p f) :
    1 - (1 - q) ^ #(misplaced π truth) ≤ μ.real {ω | (conflicts π (L ω)).Nonempty} ∧
      1 - Real.exp (-(q * #(misplaced π truth))) ≤ 1 - (1 - q) ^ #(misplaced π truth)

-- assumes [MeasureTheory.IsProbabilityMeasure μ]
theorem detect_all_of_le (h : IsRandomOracle μ L truth p) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : ∀ f ∈ misplaced π truth, q ≤ p f) {w c : ℕ} (C : Fin w → Finset F)
    (hC : ∀ i, C i ⊆ misplaced π truth) (hc : ∀ i, c ≤ #(C i)) :
    1 - w * (1 - q) ^ c ≤ μ.real {ω | ∀ i, ∃ f ∈ C i, f ∈ conflicts π (L ω)}

theorem detect_one_min_not_eq : ∃ (μ : Measure (Bool → Bool)) (L : (Bool → Bool) → Oracle Bool Bool)
    (truth π : Bool → Bool) (p : Bool → ℝ), IsProbabilityMeasure μ ∧ IsRandomOracle μ L truth p ∧
      (∀ f, 0.1 ≤ p f) ∧ p true = 0.1 ∧ #(misplaced π truth) = 2 ∧
      μ.real {ω | (conflicts π (L ω)).Nonempty} = 0.55 ∧ (1 : ℝ) - (1 - 0.1) ^ 2 = 0.19
```

## Definition 4.1 (question value)

`V(C_k | S) = |C_k| + μ H(X_k | X_S)` with Shannon entropy in bits. The answer about `C_k` lowers the entropy of the whole reconstruction by `H(X_k | X_S)`, which is zero if the placement of `C_k` follows from earlier answers.

```lean
-- Entropy.lean
noncomputable def entropy (P : Measure Ω) (f : Ω → β) : ℝ :=
  -∑ b, P.real (f ⁻¹' {b}) * Real.logb 2 (P.real (f ⁻¹' {b}))

noncomputable def condEntropy (P : Measure Ω) (f : Ω → β) (g : Ω → γ) : ℝ :=
  ∑ c, P.real (g ⁻¹' {c}) * entropy P[|g ⁻¹' {c}] f

-- assumes [MeasureTheory.IsProbabilityMeasure P]; [MeasurableSingletonClass β];
--   [MeasurableSingletonClass γ]
theorem chain_rule {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g) :
    entropy P (fun ω => (f ω, g ω)) = entropy P g + condEntropy P f g

-- assumes [MeasureTheory.IsProbabilityMeasure P]; [MeasurableSingletonClass γ]
theorem condEntropy_nonneg {g : Ω → γ} (hg : Measurable g) (f : Ω → β) :
    0 ≤ condEntropy P f g

-- assumes [MeasureTheory.IsProbabilityMeasure P]; [MeasurableSingletonClass β];
--   [MeasurableSingletonClass γ]; [MeasurableSingletonClass δ]
theorem condEntropy_le_comp {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g)
    (h : γ → δ) : condEntropy P f g ≤ condEntropy P f (h ∘ g)
```

```lean
-- Questions.lean
def joint (X : ∀ k, Ω → α k) (S : Finset ι) (ω : Ω) : ∀ k : S, α k := fun k => X k ω

noncomputable def questionValue (size : ι → ℕ) (μ : ℝ) (P : Measure Ω) (X : ∀ k, Ω → α k) (k : ι)
    (S : Finset ι) : ℝ :=
  size k + μ * condEntropy P (X k) (joint X S)

-- assumes [∀ (k : ι), MeasurableSingletonClass (α k)]; [MeasureTheory.IsProbabilityMeasure P]
theorem information_gain [Fintype ι] (hX : ∀ k, Measurable (X k)) (k : ι) (S : Finset ι) :
    condEntropy P (fun ω i => X i ω) (joint X S) -
      condEntropy P (fun ω i => X i ω) (fun ω => (joint X S ω, X k ω)) =
      condEntropy P (X k) (joint X S)

-- assumes [∀ (k : ι), MeasurableSingletonClass (α k)]; [MeasureTheory.IsProbabilityMeasure P]
theorem no_information (hX : ∀ k, Measurable (X k)) (k : ι) (S : Finset ι)
    (φ : (∀ i : S, α i) → α k) (h : ∀ ω, X k ω = φ (joint X S ω)) :
    condEntropy P (X k) (joint X S) = 0
```

## Theorem 4.2 (submodularity)

The value of a set `S` of questions, asked in any order, is `V(S) = ∑_{k ∈ S} |C_k| + μ H(X_S)`, and `V` is monotone submodular. For any `L`, the greedy strategy gives `L` questions with at least `1 - 1/e ≈ 63.2 %` of the largest value of any `L` questions.

```lean
-- Questions.lean
noncomputable def cumulative (size : ι → ℕ) (μ : ℝ) (P : Measure Ω) (X : ∀ k, Ω → α k) :
    Finset ι → List ι → ℝ
  | _, [] => 0
  | S, k :: l => questionValue size μ P X k S + cumulative size μ P X (insert k S) l

noncomputable def value (size : ι → ℕ) (μ : ℝ) (P : Measure Ω) (X : ∀ k, Ω → α k)
    (S : Finset ι) : ℝ :=
  ∑ k ∈ S, (size k : ℝ) + μ * entropy P (joint X S)

-- assumes [∀ (k : ι), MeasurableSingletonClass (α k)]; [MeasureTheory.IsProbabilityMeasure P]
theorem cumulative_eq_value (hX : ∀ k, Measurable (X k)) {l : List ι} (hl : l.Nodup) :
    cumulative size μ P X ∅ l = value size μ P X l.toFinset

-- assumes [∀ (k : ι), MeasurableSingletonClass (α k)]; [MeasureTheory.IsProbabilityMeasure P]
theorem value_insert (hX : ∀ k, Measurable (X k)) {k : ι} {S : Finset ι} (hk : k ∉ S) :
    value size μ P X (insert k S) - value size μ P X S = questionValue size μ P X k S

-- assumes [∀ (k : ι), MeasurableSingletonClass (α k)]; [MeasureTheory.IsProbabilityMeasure P]
theorem value_monotone (hX : ∀ k, Measurable (X k)) (hμ : 0 ≤ μ) :
    Monotone (value size μ P X)
```

```lean
-- Greedy.lean
def Submodular (f : Finset ι → ℝ) : Prop :=
  ∀ S T, S ⊆ T → ∀ k ∉ T, f (insert k T) - f T ≤ f (insert k S) - f S
```

```lean
-- Questions.lean
-- assumes [∀ (k : ι), MeasurableSingletonClass (α k)]; [MeasureTheory.IsProbabilityMeasure P]
theorem value_submodular (hX : ∀ k, Measurable (X k)) (hμ : 0 ≤ μ) :
    Submodular (value size μ P X)

structure IsGreedyBatch (size : ι → ℕ) (μ : ℝ) (P : Measure Ω) (X : ∀ k, Ω → α k)
    (S : ℕ → Finset ι) (L : ℕ) : Prop where
  zero : S 0 = ∅
  step : ∀ i < L, ∃ k ∉ S i, S (i + 1) = insert k (S i) ∧
    ∀ j ∉ S i, questionValue size μ P X j (S i) ≤ questionValue size μ P X k (S i)

-- assumes [∀ (k : ι), MeasurableSingletonClass (α k)]; [MeasureTheory.IsProbabilityMeasure P]
theorem greedy_batch (hX : ∀ k, Measurable (X k)) (hμ : 0 ≤ μ) {S : ℕ → Finset ι} {L : ℕ}
    (h : IsGreedyBatch size μ P X S L) :
    #(S L) = L ∧ ∀ O : Finset ι, #O = L →
      (1 - Real.exp (-1)) * value size μ P X O ≤ value size μ P X (S L)

theorem exists_greedyBatch [Fintype ι] (size : ι → ℕ) (μ : ℝ) (P : Measure Ω)
    (X : ∀ k, Ω → α k) {L : ℕ} (hL : L ≤ Fintype.card ι) :
    ∃ S, IsGreedyBatch size μ P X S L
```

```lean
-- Greedy.lean
theorem one_sub_exp_neg_one_bounds : 0.632 < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 0.6322
```

## The theorem of Nemhauser, Wolsey and Fisher

The paper cites it. For a monotone submodular `f` with `f(∅) = 0`, the greedy choice of `L` elements reaches `1 - (1 - 1/L)^L ≥ 1 - 1/e` of the value of any `L` elements.

```lean
-- Greedy.lean
structure IsGreedy (f : Finset ι → ℝ) (S : ℕ → Finset ι) (L : ℕ) : Prop where
  zero : S 0 = ∅
  step : ∀ i < L, ∃ k, S (i + 1) = insert k (S i) ∧ ∀ j, f (insert j (S i)) ≤ f (insert k (S i))

theorem greedy_bound {f : Finset ι → ℝ} (h0 : f ∅ = 0) (hm : Monotone f) (hs : Submodular f)
    {S : ℕ → Finset ι} {L : ℕ} (hS : IsGreedy f S L) (O : Finset ι) (hO : #O ≤ L) :
    (1 - (1 - 1 / (L : ℝ)) ^ L) * f O ≤ f (S L)

theorem greedy_ratio {f : Finset ι → ℝ} (h0 : f ∅ = 0) (hm : Monotone f) (hs : Submodular f)
    {S : ℕ → Finset ι} {L : ℕ} (hS : IsGreedy f S L) (O : Finset ι) (hO : #O ≤ L) :
    (1 - Real.exp (-1)) * f O ≤ f (S L)
```

## Definition 4.3 (propagation operator)

The answer about `C_k` changes the distribution of `C_j` to `(1 - w_{jk}) q_j + w_{jk} q_j(· | consistent with the answer)` with `w_{jk} = exp(-λ d(φ(C_j), φ(C_k)))`, and leaves it unchanged if the condition has probability zero. The operator has the entries `w_{jk}` off the diagonal and `0` on it. A factor that multiplies `q_j` cancels when the distribution is normalized.

```lean
-- Stability.lean
noncomputable def weight (φ : K → E) (lam : ℝ) (j k : K) : ℝ :=
  Real.exp (-(lam * dist (φ j) (φ k)))

noncomputable def propagation (φ : K → E) (lam : ℝ) : Matrix K K ℝ :=
  Matrix.of fun j k => if j = k then 0 else weight φ lam j k

structure IsDist (q : Path → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ q p
  sum_one : ∑ p, q p = 1

noncomputable def condOn (q : Path → ℝ) (A : Finset Path) : Path → ℝ :=
  if ∑ p ∈ A, q p = 0 then q else fun p => if p ∈ A then q p / ∑ p ∈ A, q p else 0

noncomputable def update (w : ℝ) (q : Path → ℝ) (A : Finset Path) : Path → ℝ :=
  fun p => (1 - w) * q p + w * condOn q A p

lemma update_isDist {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {q : Path → ℝ} (hq : IsDist q)
    (A : Finset Path) : IsDist (update w q A)

lemma update_eq_self {q : Path → ℝ} (hq : IsDist q) {A : Finset Path} (h : ∀ p ∈ A, ¬ 0 < q p)
    (w : ℝ) : update w q A = q

theorem factor_cancels {c : ℝ} (hc : c ≠ 0) (q : Path → ℝ) (p : Path) :
    c * q p / ∑ p', c * q p' = q p / ∑ p', q p'
```

## Theorem 4.4 (stability under oracle regularization)

Let `r₀ = max_j ∑_{k ≠ j} exp(-λ₀ d(φ(C_j), φ(C_k))) < 1`, `κ_t ∈ (0, 1]` and `λ_t = λ₀ / κ_t²`. (a) `ρ(P_t) ≤ r₀^{1/κ_t²} ≤ r₀ < 1`. (b) One answer changes the distributions of the other components by at most `r₀^{1/κ_t²}`, summed over components in total variation distance. (c) If the errors satisfy `e_{t+1} ≤ P_t e_t` entrywise, then `‖e_T‖_∞ ≤ r₀^{∑_{t<T} 1/κ_t²} ‖e₀‖_∞ ≤ r₀^T ‖e₀‖_∞`.

```lean
-- Stability.lean
noncomputable def rowBound (φ : K → E) (lam : ℝ) : ℝ := ⨆ j, ∑ k with k ≠ j, weight φ lam j k

noncomputable def bandwidth (lam₀ κ : ℝ) : ℝ := lam₀ / κ ^ 2

noncomputable def tv (p q : Path → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

theorem tv_isGreatest {p q : Path → ℝ} (hp : IsDist p) (hq : IsDist q) :
    IsGreatest (Set.range fun A : Finset Path => |∑ x ∈ A, p x - ∑ x ∈ A, q x|) (tv p q)

theorem spectralRadius_propagation_le (h : rowBound φ lam₀ < 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    spectralRadius ℂ ((propagation φ (bandwidth lam₀ κ)).map Complex.ofReal) ≤
        ENNReal.ofReal (rowBound φ lam₀ ^ (1 / κ ^ 2)) ∧
      rowBound φ lam₀ ^ (1 / κ ^ 2) ≤ rowBound φ lam₀ ∧ rowBound φ lam₀ < 1

theorem total_change_le {Path : Type*} [Fintype Path] [DecidableEq Path] (φ : K → E) (lam₀ : ℝ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {q : K → Path → ℝ} (hq : ∀ j, IsDist (q j)) (k : K)
    (A : K → Finset Path) :
    ∑ j with j ≠ k, tv (update (weight φ (bandwidth lam₀ κ) j k) (q j) (A j)) (q j) ≤
      rowBound φ lam₀ ^ (1 / κ ^ 2)

theorem norm_contraction (h : rowBound φ lam₀ < 1) {κ : ℕ → ℝ} (hκ : ∀ t, 0 < κ t)
    (hκ1 : ∀ t, κ t ≤ 1) {e : ℕ → K → ℝ} (he : ∀ t j, 0 ≤ e t j)
    (hstep : ∀ t j, e (t + 1) j ≤ (propagation φ (bandwidth lam₀ (κ t))).mulVec (e t) j) (T : ℕ) :
    ‖e T‖ ≤ rowBound φ lam₀ ^ (∑ t ∈ range T, 1 / κ t ^ 2) * ‖e 0‖ ∧
      rowBound φ lam₀ ^ (∑ t ∈ range T, 1 / κ t ^ 2) * ‖e 0‖ ≤ rowBound φ lam₀ ^ T * ‖e 0‖

theorem injective_of_rowBound_lt_one {E : Type*} [MetricSpace E] {φ : K → E} {lam₀ : ℝ}
    (h : rowBound φ lam₀ < 1) : Function.Injective φ

theorem l1_change_example : ∃ q : Bool → ℝ, IsDist q ∧ ∀ w : ℝ, 0 ≤ w →
    ∑ p, |update w q {true} p - q p| = 1.98 * w
```

## Text after Theorem 4.4 (the choice of the bandwidth)

`r₀ ≤ (K-1) e^{-λ₀ d_min}`, which is below `1` for `λ₀ > log(K-1)/d_min`, so a suitable `λ₀` exists. At `κ = 1/2` the bound becomes `r₀⁴`.

```lean
-- Stability.lean
theorem rowBound_le [Nonempty K] {lam₀ dmin : ℝ} (h0 : 0 ≤ lam₀)
    (hd : ∀ j k, j ≠ k → dmin ≤ dist (φ j) (φ k)) :
    rowBound φ lam₀ ≤ (Fintype.card K - 1) * Real.exp (-(lam₀ * dmin))

theorem rowBound_lt_one [Nontrivial K] {lam₀ dmin : ℝ} (hdmin : 0 < dmin)
    (hd : ∀ j k, j ≠ k → dmin ≤ dist (φ j) (φ k))
    (hlam : Real.log (Fintype.card K - 1) / dmin < lam₀) : rowBound φ lam₀ < 1

theorem exists_rowBound_lt_one {E : Type*} [MetricSpace E] {φ : K → E}
    (hφ : Function.Injective φ) : ∃ lam₀ > 0, rowBound φ lam₀ < 1

theorem rpow_at_half (r : ℝ) : r ^ (1 / (1 / 2 : ℝ) ^ 2) = r ^ 4
```

## Section 4.3 (step size of the kernel update)

For a positive definite kernel `K` (the paper writes `Σ`), the matrix `K - η u uᵀ` is positive definite exactly when `η < 1 / (uᵀ K⁻¹ u)`. This is also the first statement of Proposition 4.5.

```lean
-- StepSize.lean
theorem posDef_update_iff {K : Matrix n n ℝ} (hK : K.PosDef) {u : n → ℝ} (hu : u ≠ 0) (η : ℝ) :
    (K - η • vecMulVec u u).PosDef ↔ η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)
```

## Section 4.3 (the kernel after a correction)

After the update `K_new = K - η u uᵀ` the inverse is given by the formula of Sherman and Morrison. With `y` for the difference of two points, `kernelUpdate_inv_form` is formula (8) of Proposition 4.5. The bound `1 / (uᵀ K⁻¹ u)` on the next step for the same direction is smaller by `η`, so the bound has to be taken with the current kernel: `k` corrections with one fixed step `η` leave the kernel positive definite exactly when `k η < 1 / (uᵀ K⁻¹ u)`.

```lean
-- Correction.lean
def kernelUpdate (K : Matrix n n ℝ) (u : n → ℝ) (η : ℝ) : Matrix n n ℝ := K - η • vecMulVec u u

theorem kernelUpdate_inv {K : Matrix n n ℝ} (hK : K.PosDef) {u : n → ℝ} {η : ℝ}
    (h : η * (u ⬝ᵥ K⁻¹ *ᵥ u) < 1) (y : n → ℝ) :
    (kernelUpdate K u η)⁻¹ *ᵥ y =
      K⁻¹ *ᵥ y + (η / (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) * (u ⬝ᵥ K⁻¹ *ᵥ y)) • K⁻¹ *ᵥ u

theorem kernelUpdate_det {K : Matrix n n ℝ} (hK : K.PosDef) (u : n → ℝ) (η : ℝ) :
    (kernelUpdate K u η).det = (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) * K.det

theorem kernelUpdate_inv_form {K : Matrix n n ℝ} (hK : K.PosDef) {u : n → ℝ} {η : ℝ}
    (h : η * (u ⬝ᵥ K⁻¹ *ᵥ u) < 1) (y : n → ℝ) :
    y ⬝ᵥ (kernelUpdate K u η)⁻¹ *ᵥ y =
      y ⬝ᵥ K⁻¹ *ᵥ y + η / (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) * (u ⬝ᵥ K⁻¹ *ᵥ y) ^ 2

theorem step_bound_update {K : Matrix n n ℝ} (hK : K.PosDef) {u : n → ℝ} (hu : u ≠ 0) {η : ℝ}
    (h : η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)) :
    u ⬝ᵥ (kernelUpdate K u η)⁻¹ *ᵥ u =
        (u ⬝ᵥ K⁻¹ *ᵥ u) / (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) ∧
      1 / (u ⬝ᵥ (kernelUpdate K u η)⁻¹ *ᵥ u) = 1 / (u ⬝ᵥ K⁻¹ *ᵥ u) - η

theorem repeated_update_posDef_iff {K : Matrix n n ℝ} (hK : K.PosDef) {u : n → ℝ} (hu : u ≠ 0)
    (η : ℝ) (k : ℕ) :
    ((fun M => kernelUpdate M u η)^[k] K).PosDef ↔ k * η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)
```

## Proposition 4.5 (The kernel update shortens no distance)

Let `Σ` be positive definite, `u ≠ 0`, `0 < η < 1/(uᵀ Σ⁻¹ u)` and `Σ' = Σ - η u uᵀ`. Then `Σ'` is positive definite, and `d_Σ'(x,y)² = d_Σ(x,y)² + η (uᵀ Σ⁻¹ (x-y))² / (1 - η uᵀ Σ⁻¹ u) ≥ d_Σ(x,y)²`. So for fixed `λ` no weight `w_jk` gets larger, and if `r₀ < 1` in Theorem 4.4 for `d_Σ`, then its bounds hold for `d_Σ'` with the same `r₀`. In Lean `K` stands for `Σ`. `KernelSpace hK` is `ℝⁿ` with the metric `d_K`, so the definitions of Theorem 4.4, which are for any metric space, are used for the same feature vectors with the two metrics. `kernelDist_kernelUpdate` is the first statement, `weight_kernelUpdate_le` the second, and `stability_kernelUpdate` the third, with all three parts of Theorem 4.4. `kernelUpdate_example` is the example before the proposition: `Σ = I`, `u = (2,0)`, `η = 0.1`.

```lean
-- KernelWeights.lean
noncomputable def kernelDist (K : Matrix n n ℝ) (x y : n → ℝ) : ℝ :=
  √((x - y) ⬝ᵥ K⁻¹ *ᵥ (x - y))

def KernelSpace {K : Matrix n n ℝ} (_ : K.PosDef) : Type _ := n → ℝ

theorem kernelDist_sq {K : Matrix n n ℝ} (hK : K.PosDef) (x y : n → ℝ) :
    kernelDist K x y ^ 2 = (x - y) ⬝ᵥ K⁻¹ *ᵥ (x - y)

theorem dist_kernelSpace {K : Matrix n n ℝ} (hK : K.PosDef) (x y : KernelSpace hK) :
    dist x y = kernelDist K x y

theorem weight_kernelSpace {ι : Type*} {K : Matrix n n ℝ} (hK : K.PosDef) (φ : ι → n → ℝ)
    (lam : ℝ) (j k : ι) :
    weight (E := KernelSpace hK) φ lam j k = Real.exp (-(lam * kernelDist K (φ j) (φ k)))

theorem kernelUpdate_posDef (hK : K.PosDef) (hu : u ≠ 0) (hη : η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)) :
    (kernelUpdate K u η).PosDef

theorem kernelDist_kernelUpdate (hK : K.PosDef) (hu : u ≠ 0) (h0 : 0 < η)
    (hη : η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)) :
    (kernelUpdate K u η).PosDef ∧ ∀ x y : n → ℝ,
      kernelDist (kernelUpdate K u η) x y ^ 2 = kernelDist K x y ^ 2 +
          η * (u ⬝ᵥ K⁻¹ *ᵥ (x - y)) ^ 2 / (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) ∧
        kernelDist K x y ^ 2 ≤ kernelDist (kernelUpdate K u η) x y ^ 2 ∧
        kernelDist K x y ≤ kernelDist (kernelUpdate K u η) x y

theorem weight_kernelUpdate_le (hK : K.PosDef) (hu : u ≠ 0) (h0 : 0 < η)
    (hη : η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)) {lam : ℝ} (hlam : 0 ≤ lam) (j k : ι) :
    weight (E := KernelSpace (kernelUpdate_posDef hK hu hη)) φ lam j k ≤
      weight (E := KernelSpace hK) φ lam j k

theorem rowBound_kernelUpdate_le (hK : K.PosDef) (hu : u ≠ 0) (h0 : 0 < η)
    (hη : η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)) {lam : ℝ} (hlam : 0 ≤ lam) :
    rowBound (E := KernelSpace (kernelUpdate_posDef hK hu hη)) φ lam ≤
      rowBound (E := KernelSpace hK) φ lam

theorem stability_kernelUpdate (hK : K.PosDef) (hu : u ≠ 0) (h0 : 0 < η)
    (hη : η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)) {lam₀ r₀ : ℝ} (hlam : 0 ≤ lam₀)
    (hr₀ : r₀ = rowBound (E := KernelSpace hK) φ lam₀) (hr : r₀ < 1)
    {κ : ℕ → ℝ} (hκ : ∀ t, 0 < κ t) (hκ1 : ∀ t, κ t ≤ 1) :
    (∀ t, spectralRadius ℂ ((propagation (E := KernelSpace (kernelUpdate_posDef hK hu hη)) φ
          (bandwidth lam₀ (κ t))).map Complex.ofReal) ≤ ENNReal.ofReal (r₀ ^ (1 / κ t ^ 2)) ∧
        r₀ ^ (1 / κ t ^ 2) ≤ r₀ ∧ r₀ < 1) ∧
      (∀ (Path : Type*) [Fintype Path] [DecidableEq Path] (q : ι → Path → ℝ), (∀ j, IsDist (q j)) →
        ∀ (k : ι) (A : ι → Finset Path) (t : ℕ),
          ∑ j with j ≠ k, tv (update (weight (E := KernelSpace (kernelUpdate_posDef hK hu hη)) φ
            (bandwidth lam₀ (κ t)) j k) (q j) (A j)) (q j) ≤ r₀ ^ (1 / κ t ^ 2)) ∧
      ∀ e : ℕ → ι → ℝ, (∀ t j, 0 ≤ e t j) →
        (∀ t j, e (t + 1) j ≤ (propagation (E := KernelSpace (kernelUpdate_posDef hK hu hη)) φ
          (bandwidth lam₀ (κ t)) *ᵥ e t) j) →
        ∀ T, ‖e T‖ ≤ r₀ ^ (∑ t ∈ range T, 1 / κ t ^ 2) * ‖e 0‖ ∧
          r₀ ^ (∑ t ∈ range T, 1 / κ t ^ 2) * ‖e 0‖ ≤ r₀ ^ T * ‖e 0‖

theorem kernelUpdate_example (x : Fin 2 → ℝ) :
    1 / (![2, 0] ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ ![2, 0]) = (1 / 4 : ℝ) ∧
    kernelUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, 0] 0.1 = diagonal ![0.6, 1] ∧
    kernelDist 1 (x + ![2, 0]) x = 2 ∧
    kernelDist (kernelUpdate 1 ![2, 0] 0.1) (x + ![2, 0]) x = 2 / √0.6 ∧
    |2 / √0.6 - 2.58| < (0.005 : ℝ) ∧
    kernelDist 1 (x + ![0, 2]) x = 2 ∧
    kernelDist (kernelUpdate 1 ![2, 0] 0.1) (x + ![0, 2]) x = 2
```

## Section 4.3 (retraction and re-propagation)

The placements are derived from the list of the answers and the kernel. A correction removes one answer, updates the kernel, and derives the placements again from the remaining answers with the new kernel. The kernel stays positive definite through any sequence of corrections, the derived data are distributions, and they are those of a session in which the retracted answer was never given. Taking back one update is possible for a weight below `1` and not for the weight `1`, and the order of the answers matters.

```lean
-- Correction.lean
noncomputable def answerStep (W : J → J → ℝ) (cons : J → J → Path → Finset Path)
    (q : J → Path → ℝ) (a : J × Path) : J → Path → ℝ := fun j =>
  if j = a.1 then Pi.single a.2 1 else update (W j a.1) (q j) (cons j a.1 a.2)

noncomputable def propagate (W : J → J → ℝ) (cons : J → J → Path → Finset Path)
    (q₀ : J → Path → ℝ) (l : List (J × Path)) : J → Path → ℝ := l.foldl (answerStep W cons) q₀

theorem propagate_isDist {W : J → J → ℝ} (hW : ∀ j k, 0 ≤ W j k ∧ W j k ≤ 1)
    (cons : J → J → Path → Finset Path) {q₀ : J → Path → ℝ} (h₀ : ∀ j, IsDist (q₀ j))
    (l : List (J × Path)) (j : J) : IsDist (propagate W cons q₀ l j)

theorem propagate_answered (W : J → J → ℝ) (cons : J → J → Path → Finset Path)
    (q₀ : J → Path → ℝ) (l : List (J × Path)) (a : J × Path) :
    propagate W cons q₀ (l ++ [a]) a.1 = Pi.single a.2 1

theorem propagate_append (W : J → J → ℝ) (cons : J → J → Path → Finset Path)
    (q₀ : J → Path → ℝ) (l₁ l₂ : List (J × Path)) :
    propagate W cons q₀ (l₁ ++ l₂) = propagate W cons (propagate W cons q₀ l₁) l₂

structure Session (n J Path : Type*) where
  /-- the kernel `K` -/
  kernel : Matrix n n ℝ
  /-- the answers `(k, p)`, "component `k` has the path `p`" -/
  answers : List (J × Path)

noncomputable def Session.dist (W : Matrix n n ℝ → J → J → ℝ) (cons : J → J → Path → Finset Path)
    (q₀ : J → Path → ℝ) (S : Session n J Path) : J → Path → ℝ :=
  propagate (W S.kernel) cons q₀ S.answers

def Session.correct (S : Session n J Path) (a : J × Path) (u : n → ℝ) (η : ℝ) :
    Session n J Path := ⟨kernelUpdate S.kernel u η, S.answers.filter (· ≠ a)⟩

def Session.IsCorrection (S S' : Session n J Path) : Prop :=
  ∃ a ∈ S.answers, ∃ u ≠ 0, ∃ η, 0 < η ∧ η < 1 / (u ⬝ᵥ S.kernel⁻¹ *ᵥ u) ∧ S' = S.correct a u η

theorem Session.IsCorrection.step {S S' : Session n J Path} (h : S.IsCorrection S')
    (hK : S.kernel.PosDef) :
    S'.kernel.PosDef ∧ S'.answers.length < S.answers.length ∧ S'.answers.Sublist S.answers

theorem corrections_posDef {S : ℕ → Session n J Path} {T : ℕ} (h0 : (S 0).kernel.PosDef)
    (h : ∀ t < T, (S t).IsCorrection (S (t + 1))) :
    (S T).kernel.PosDef ∧ (S T).answers.length + T ≤ (S 0).answers.length ∧
      (S T).answers.Sublist (S 0).answers

theorem correct_isDist {W : Matrix n n ℝ → J → J → ℝ} (hW : ∀ K j k, 0 ≤ W K j k ∧ W K j k ≤ 1)
    (cons : J → J → Path → Finset Path) {q₀ : J → Path → ℝ} (h₀ : ∀ j, IsDist (q₀ j))
    (S : Session n J Path) (a : J × Path) (u : n → ℝ) (η : ℝ) (j : J) :
    IsDist ((S.correct a u η).dist W cons q₀ j)

theorem correct_dist (W : Matrix n n ℝ → J → J → ℝ) (cons : J → J → Path → Finset Path)
    (q₀ : J → Path → ℝ) (K : Matrix n n ℝ) (l₁ l₂ : List (J × Path)) (a : J × Path)
    (h₁ : a ∉ l₁) (h₂ : a ∉ l₂) (u : n → ℝ) (η : ℝ) :
    (Session.correct ⟨K, l₁ ++ a :: l₂⟩ a u η).dist W cons q₀ =
      propagate (W (kernelUpdate K u η)) cons q₀ (l₁ ++ l₂)

theorem update_injective {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) {q q' : Path → ℝ} (hq : IsDist q)
    (hq' : IsDist q') {A : Finset Path} (hA : 0 < ∑ p ∈ A, q p) (hA' : 0 < ∑ p ∈ A, q' p)
    (h : update w q A = update w q' A) : q = q'

theorem update_one_not_injective : ∃ (q q' : Fin 2 → ℝ) (A : Finset (Fin 2)), IsDist q ∧
    IsDist q' ∧ q ≠ q' ∧ update 1 q A = update 1 q' A

theorem update_order : ∃ (q : Fin 3 → ℝ) (A B : Finset (Fin 3)), IsDist q ∧
    update (1 / 2) (update (1 / 2) q A) B 0 = 5 / 24 ∧
      update (1 / 2) (update (1 / 2) q B) A 0 = 19 / 84
```

## Section 4.3 (conflict check)

Let `π` be the placement before a correction and `π'` the placement after it, two arbitrary placements in Lean. For a correct oracle the new conflicts are the covered files that were right before and are misplaced now. There is no conflict exactly when `κ = 1`, that is, when every covered file is in its place.

```lean
-- Correction.lean
theorem new_conflicts {truth π π' : F → P} {L : Oracle F P} (h : L.Correct truth) :
    conflicts π' L \ conflicts π L = {f | f ∈ L.dom ∧ π f = truth f ∧ π' f ≠ truth f}

theorem no_conflict_iff [Finite F] {truth π' : F → P} {L : Oracle F P} (h : L.Correct truth) :
    (conflicts π' L = ∅ ↔ consistencyScore π' L = 1) ∧
      (conflicts π' L = ∅ ↔ ∀ f ∈ L.dom, π' f = truth f)
```

## Lemma A.1 (path independence)

If the composed relative path around every cycle at `f₀` is the identity, the placement of `f` does not depend on the path from `f₀` to `f`.

```lean
-- Graph.lean
theorem path_independence {f₀ : F} (h : ∀ σ, G.Walk f₀ f₀ σ → σ = 1) {f : F}
    {σ τ : Equiv.Perm X} (hσ : G.Walk f₀ f σ) (hτ : G.Walk f₀ f τ) : ∀ p, σ p = τ p

theorem rigid_iff_cycles (f₀ : F) :
    G.Rigid (G.comp f₀) ↔ ∀ σ, G.Walk f₀ f₀ σ → σ = 1
```

## Appendix A.2 (the entropy term in Theorem 4.2)

For independent fair bits `X₁`, `X₂` and `X₃ = X₁ ⊕ X₂`, `I(X₃; X₂) = 0` but `I(X₃; X₂ | X₁) = 1`. So `∑_j |C_j| I(X_j; X_S)` is monotone but not submodular. If question `k` reveals the independent fair bits with indices in `U_k`, then `H(X_S) = |⋃_{k ∈ S} U_k|`.

```lean
-- Information.lean
noncomputable def mutualInfo (P : Measure Ω) (f : Ω → β) (g : Ω → γ) : ℝ :=
  entropy P f - condEntropy P f g

noncomputable def condMutualInfo (P : Measure Ω) (f : Ω → β) (g : Ω → γ) (h : Ω → δ) : ℝ :=
  condEntropy P f h - condEntropy P f (fun ω => (g ω, h ω))

structure IsFairPair (P : Measure Ω) (X₁ X₂ : Ω → Bool) : Prop where
  meas₁ : Measurable X₁
  meas₂ : Measurable X₂
  indep : IndepFun X₁ X₂ P
  fair₁ : ∀ b, P.real (X₁ ⁻¹' {b}) = 1 / 2
  fair₂ : ∀ b, P.real (X₂ ⁻¹' {b}) = 1 / 2

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem xor_information (h : IsFairPair P X₁ X₂) :
    mutualInfo P (fun ω => xor (X₁ ω) (X₂ ω)) X₂ = 0 ∧
      condMutualInfo P (fun ω => xor (X₁ ω) (X₂ ω)) X₂ X₁ = 1

noncomputable def sumInfo {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] (size : ι → ℕ) (P : Measure Ω) (X : ∀ k, Ω → α k) (S : Finset ι) : ℝ :=
  ∑ j, size j * mutualInfo P (X j) (joint X S)

theorem sumInfo_monotone {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ k, Ω → α k} (hX : ∀ k, Measurable (X k))
    (size : ι → ℕ) : Monotone (sumInfo size P X)

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem not_submodular_sumInfo (h : IsFairPair P X₁ X₂) (size : Fin 3 → ℕ) (hs : 0 < size 2) :
    ¬ Submodular (sumInfo size P ![X₁, X₂, fun ω => xor (X₁ ω) (X₂ ω)])

structure IsFairBits {I : Type*} (P : Measure Ω) (B : I → Ω → Bool) : Prop where
  meas : ∀ i, Measurable (B i)
  indep : iIndepFun B P
  fair : ∀ i b, P.real (B i ⁻¹' {b}) = 1 / 2

theorem exists_fairBits (I : Type*) [Finite I] :
    ∃ P : Measure (I → Bool), IsProbabilityMeasure P ∧ IsFairBits P fun i ω => ω i

lemma IsFairBits.pair (h : IsFairBits P B) {i j : I} (hij : i ≠ j) :
    IsFairPair P (B i) (B j)

theorem entropy_coverage {ι : Type*} [DecidableEq ι] [DecidableEq I] (h : IsFairBits P B)
    (U : ι → Finset I) (S : Finset ι) :
    entropy P (joint (fun k ω => joint B (U k) ω) S) = #(S.biUnion U)
```

## Proposition A.2 (Cartesian tree recovery)

Let `T` be a rooted ordered tree with `n` nodes and `D[1..2n-1]` the depth sequence of its Euler tour. Contracting every edge of the Cartesian tree of `D` that joins two equal values gives `T`, in `O(n)` time.

```lean
-- CartesianTree.lean
inductive OTree : Type
  | node : List OTree → OTree

def size : OTree → ℕ
  | .node ts => sizeL ts + 1

def sizeL : List OTree → ℕ
  | [] => 0
  | t :: ts => size t + sizeL ts

def euler (d : ℕ) : OTree → List ℕ
  | .node ts => d :: eulerL d ts

def eulerL (d : ℕ) : List OTree → List ℕ
  | [] => []
  | t :: ts => euler (d + 1) t ++ d :: eulerL d ts

theorem length_euler (d : ℕ) : ∀ T : OTree, (euler d T).length + 1 = 2 * size T

def inorder : BinaryTree ℕ → List ℕ
  | .nil => []
  | .node v l r => inorder l ++ v :: inorder r

def MinAtRoot : BinaryTree ℕ → Prop
  | .nil => True
  | .node v l r => (∀ x ∈ inorder l, v < x) ∧ (∀ x ∈ inorder r, v ≤ x) ∧ MinAtRoot l ∧ MinAtRoot r

def IsCartesian (c : BinaryTree ℕ) (D : List ℕ) : Prop := inorder c = D ∧ MinAtRoot c

theorem IsCartesian.unique : ∀ {c c' : BinaryTree ℕ} {D : List ℕ},
    IsCartesian c D → IsCartesian c' D → c = c'

def children (v : ℕ) : BinaryTree ℕ → List OTree
  | .nil => []
  | .node w l r => if w = v then children v l ++ children v r else
      [.node (children w l ++ children w r)]

def contract : BinaryTree ℕ → Option OTree
  | .nil => none
  | .node v l r => some (.node (children v l ++ children v r))

theorem contract_cartesian (T : OTree) {c : BinaryTree ℕ} (h : IsCartesian c (euler 0 T)) :
    contract c = some T

def equalEdge (v : ℕ) : BinaryTree ℕ → ℕ
  | .nil => 0
  | .node w _ _ => if w = v then 1 else 0

def equalEdges : BinaryTree ℕ → ℕ
  | .nil => 0
  | .node v l r => equalEdge v l + equalEdge v r + equalEdges l + equalEdges r

theorem size_contract {c : BinaryTree ℕ} {T : OTree} (h : contract c = some T) :
    size T + equalEdges c = c.numNodes

theorem euler_injective : Function.Injective (euler 0)
```

```lean
-- CartesianTime.lean
theorem existsUnique_cartesian (D : List ℕ) : ∃! c, IsCartesian c D

def pop (x : ℕ) : BinaryTree ℕ → Spine → Spine × BinaryTree ℕ × ℕ
  | acc, [] => ([], acc, 1)
  | acc, (v, l) :: st =>
    if x < v then
      let r := pop x (.node v l acc) st
      (r.1, r.2.1, r.2.2 + 1)
    else ((v, l) :: st, acc, 1)

def close : BinaryTree ℕ → Spine → BinaryTree ℕ × ℕ
  | acc, [] => (acc, 1)
  | acc, (v, l) :: st =>
    let r := close (.node v l acc) st
    (r.1, r.2 + 1)

def build : Spine → List ℕ → BinaryTree ℕ × ℕ
  | st, [] =>
    let r := close .nil st
    (r.1, r.2 + 1)
  | st, x :: xs =>
    let p := pop x .nil st
    let r := build ((x, p.2.1) :: p.1) xs
    (r.1, p.2.2 + r.2 + 1)

def collect (v : ℕ) : BinaryTree ℕ → List OTree → List OTree × ℕ
  | .nil, acc => (acc, 1)
  | .node w l r, acc =>
    if w = v then
      let a := collect v r acc
      let b := collect v l a.1
      (b.1, a.2 + b.2 + 1)
    else
      let a := collect w r []
      let b := collect w l a.1
      (.node b.1 :: acc, a.2 + b.2 + 1)

def reconstruct (D : List ℕ) : Option OTree × ℕ :=
  let c := build [] D
  match c.1 with
  | .nil => (none, c.2 + 1)
  | .node v l r =>
    let a := collect v r []
    let b := collect v l a.1
    (some (.node b.1), c.2 + a.2 + b.2 + 1)

theorem reconstruct_fst {D : List ℕ} {c : BinaryTree ℕ} (h : IsCartesian c D) :
    (reconstruct D).1 = contract c

theorem steps_reconstruct (D : List ℕ) : (reconstruct D).2 ≤ 5 * D.length + 3

theorem cartesian_recovery (T : OTree) :
    (reconstruct (euler 0 T)).1 = some T ∧ (reconstruct (euler 0 T)).2 ≤ 10 * size T
```
