/-
"Entropy-Stratified Filesystem Reconstruction", Section 2.2: the organizational entropy score of
Definition 2.6 with its range and its equality case, and the three strata of Definition 2.7.
-/
import Mathlib.Analysis.SpecialFunctions.Sigmoid

namespace EntropyStratified

/-- What the score of Definition 2.6 uses of a file: its degree in the reference graph, its depth in
the internal tree of its component, and whether a manifest and the log oracle list it. -/
structure FileInfo where
  deg : ℕ
  depth : ℕ
  manifest : Bool
  logged : Bool

/-- A file without structural information. -/
def FileInfo.none : FileInfo := ⟨0, 0, false, false⟩

/-- Definition 2.6, the organizational entropy
`e(f) = σ(-α deg(f) - β depth(f) - γ 1[manifest-listed] - δ 1[log-verified])`. -/
noncomputable def score (α β γ δ : ℝ) (i : FileInfo) : ℝ :=
  Real.sigmoid (-α * i.deg - β * i.depth - γ * (if i.manifest then 1 else 0) -
    δ * (if i.logged then 1 else 0))

lemma sigmoid_zero_eq : Real.sigmoid 0 = 1 / 2 := by
  rw [Real.sigmoid_def]; norm_num

variable {α β γ δ : ℝ}

/-- The argument of the logistic function in Definition 2.6 is never positive. -/
lemma score_arg_nonpos (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (i : FileInfo) :
    -α * i.deg - β * i.depth - γ * (if i.manifest then 1 else 0) -
      δ * (if i.logged then 1 else 0) ≤ 0 := by
  have h1 : 0 ≤ α * i.deg := by positivity
  have h2 : 0 ≤ β * i.depth := by positivity
  split_ifs <;> linarith

/-- Definition 2.6: `0 < e(f) ≤ 1/2`. -/
theorem score_mem (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (i : FileInfo) :
    0 < score α β γ δ i ∧ score α β γ δ i ≤ 1 / 2 := by
  refine ⟨Real.sigmoid_pos _, ?_⟩
  rw [← sigmoid_zero_eq]
  exact Real.sigmoid_le_iff.2 (score_arg_nonpos hα hβ hγ hδ i)

/-- Definition 2.6: `e(f) = 1/2` exactly when `f` has no structural information. -/
theorem score_eq_half_iff (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (i : FileInfo) :
    score α β γ δ i = 1 / 2 ↔ i = FileInfo.none := by
  constructor
  · intro h
    rw [score, ← sigmoid_zero_eq] at h
    have h0 := Real.sigmoid_injective h
    obtain ⟨a, b, m, l⟩ := i
    dsimp only at h0
    have h1 : 0 ≤ α * a := by positivity
    have h2 : 0 ≤ β * b := by positivity
    have hm : m = false := by
      by_contra h3
      rw [Bool.not_eq_false] at h3
      rw [ite_eq_left h3] at h0
      split_ifs at h0 <;> linarith
    have hl : l = false := by
      by_contra h3
      rw [Bool.not_eq_false] at h3
      rw [ite_eq_left h3] at h0
      split_ifs at h0 <;> linarith
    subst hm hl
    simp only [Bool.false_eq_true, ite_false, mul_zero, sub_zero] at h0
    have ha : (a : ℝ) = 0 := by
      rcases mul_eq_zero.1 (show α * a = 0 by linarith) with h | h
      exacts [absurd h hα.ne', h]
    have hb : (b : ℝ) = 0 := by
      rcases mul_eq_zero.1 (show β * b = 0 by linarith) with h | h
      exacts [absurd h hβ.ne', h]
    rw [Nat.cast_eq_zero.1 ha, Nat.cast_eq_zero.1 hb, FileInfo.none]
  · rintro rfl
    rw [← sigmoid_zero_eq]
    simp [score, FileInfo.none]

/-! ### Definition 2.7 -/

section strata
variable {F : Type*}

/-- Definition 2.7, the stratum `F_rigid`. -/
def rigidStratum (e : F → ℝ) (τ₁ : ℝ) : Set F := {f | e f < τ₁}

/-- Definition 2.7, the stratum `F_semi`. -/
def semiStratum (e : F → ℝ) (τ₁ τ₂ : ℝ) : Set F := {f | τ₁ ≤ e f ∧ e f < τ₂}

/-- Definition 2.7, the stratum `F_stoch`. -/
def stochStratum (e : F → ℝ) (τ₂ : ℝ) : Set F := {f | τ₂ ≤ e f}

/-- Definition 2.7: for `τ₁ < τ₂` the files are the disjoint union of the three strata. -/
theorem strata_partition (e : F → ℝ) {τ₁ τ₂ : ℝ} (h : τ₁ < τ₂) :
    rigidStratum e τ₁ ∪ semiStratum e τ₁ τ₂ ∪ stochStratum e τ₂ = Set.univ ∧
      Disjoint (rigidStratum e τ₁) (semiStratum e τ₁ τ₂) ∧
      Disjoint (rigidStratum e τ₁) (stochStratum e τ₂) ∧
      Disjoint (semiStratum e τ₁ τ₂) (stochStratum e τ₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext f
    simp only [rigidStratum, semiStratum, stochStratum, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true]
    rcases lt_or_ge (e f) τ₁ with h1 | h1
    · exact .inl (.inl h1)
    · rcases lt_or_ge (e f) τ₂ with h2 | h2
      exacts [.inl (.inr ⟨h1, h2⟩), .inr h2]
  · exact Set.disjoint_left.2 fun f h1 h2 => absurd h1 (not_lt.2 h2.1)
  · exact Set.disjoint_left.2 fun f h1 h2 => absurd (lt_trans h1 h) (not_lt.2 h2)
  · exact Set.disjoint_left.2 fun f h1 h2 => absurd h1.2 (not_lt.2 h2)

/-- The bound `τ₂ ≤ 1/2` of Definition 2.7 is what places a file without structural information in
the stochastic stratum. -/
theorem no_information_stochastic (info : F → FileInfo) {τ₂ : ℝ} (h : τ₂ ≤ 1 / 2) {f : F}
    (hf : info f = FileInfo.none) :
    f ∈ stochStratum (fun f => score α β γ δ (info f)) τ₂ := by
  change τ₂ ≤ score α β γ δ (info f)
  rw [hf, show score α β γ δ FileInfo.none = 1 / 2 by
    rw [← sigmoid_zero_eq]; simp [score, FileInfo.none]]
  exact h

/-- For `τ₂ > 1/2` the stochastic stratum is empty. -/
theorem stochStratum_eq_empty (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (info : F → FileInfo) {τ₂ : ℝ} (h : 1 / 2 < τ₂) :
    stochStratum (fun f => score α β γ δ (info f)) τ₂ = ∅ :=
  Set.eq_empty_of_forall_notMem fun f hf =>
    absurd (h.trans_le hf) (not_lt.2 (score_mem hα hβ hγ hδ (info f)).2)

end strata

end EntropyStratified
