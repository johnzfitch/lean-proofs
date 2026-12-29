/-
"Entropy-Stratified Filesystem Reconstruction", Section 3: the log oracle, the conflict set, the
consistency score, and Theorem 3.4 on error detection, first for coverage probabilities that vary
from file to file (Remark 3.2).

The oracle is a random partial function. The only randomness that matters is which files lie in its
domain, and the events that they do are independent. The reconstruction is fixed: it does not depend
on which files the oracle covers. `detect_one_dependent` shows that Theorem 3.4 needs this.
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic

namespace EntropyStratified

open Finset MeasureTheory ProbabilityTheory

variable {Ω F P : Type*}

/-! ### Definitions 3.1 and 3.3 -/

/-- Definition 3.1: a log oracle is a partial function from the files to the paths. -/
abbrev Oracle (F P : Type*) := F → Option P

/-- The domain of the oracle. -/
def Oracle.dom (L : Oracle F P) : Set F := {f | (L f).isSome}

/-- The oracle is correct where it is defined; `truth` gives the original paths. -/
def Oracle.Correct (L : Oracle F P) (truth : F → P) : Prop := ∀ f x, L f = some x → x = truth f

/-- Definition 3.3, the conflict set: the files in the domain of the oracle at which it differs from
the reconstruction `π`. A node of the tree and the path to it are identified. -/
def conflicts (π : F → P) (L : Oracle F P) : Set F := {f | ∃ x, L f = some x ∧ π f ≠ x}

/-- Definition 3.3, the consistency score `κ = 1 - |𝒦| / |dom ℒ|`. In Lean `0 / 0 = 0`, so an
oracle with empty domain gets the score `1`, as in the paper. -/
noncomputable def consistencyScore (π : F → P) (L : Oracle F P) : ℝ :=
  1 - (conflicts π L).ncard / L.dom.ncard

lemma conflicts_subset_dom (π : F → P) (L : Oracle F P) : conflicts π L ⊆ L.dom := by
  rintro f ⟨x, hx, -⟩
  simp [Oracle.dom, hx]

/-- `0 ≤ κ ≤ 1`. -/
theorem consistencyScore_mem [Finite F] (π : F → P) (L : Oracle F P) :
    0 ≤ consistencyScore π L ∧ consistencyScore π L ≤ 1 := by
  have h : ((conflicts π L).ncard : ℝ) ≤ L.dom.ncard := by
    exact_mod_cast Set.ncard_le_ncard (conflicts_subset_dom π L)
  constructor
  · rw [consistencyScore, sub_nonneg]
    exact div_le_one_of_le₀ h (Nat.cast_nonneg _)
  · rw [consistencyScore, sub_le_self_iff]
    positivity

/-- `κ = 1` exactly when there is no conflict. -/
theorem consistencyScore_eq_one_iff [Finite F] (π : F → P) (L : Oracle F P) :
    consistencyScore π L = 1 ↔ conflicts π L = ∅ := by
  rw [consistencyScore, sub_eq_self, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero,
    Set.ncard_eq_zero, Set.ncard_eq_zero]
  exact ⟨fun h => h.elim id fun h => Set.subset_empty_iff.1 (h ▸ conflicts_subset_dom π L), .inl⟩

/-- A file is in the conflict set of a correct oracle exactly when the oracle covers it and the
reconstruction misplaces it. -/
lemma mem_conflicts_iff {π truth : F → P} {L : Oracle F P} (h : L.Correct truth) (f : F) :
    f ∈ conflicts π L ↔ f ∈ L.dom ∧ π f ≠ truth f := by
  constructor
  · rintro ⟨x, hx, hne⟩
    exact ⟨by simp [Oracle.dom, hx], h f x hx ▸ hne⟩
  · rintro ⟨hd, hne⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hd
    exact ⟨x, hx, by rwa [h f x hx]⟩

/-! ### Theorem 3.4 -/

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The hypothesis of Theorem 3.4 and of Remark 3.2: the random oracle `L` is correct where it is
defined, and each file `f` lies in its domain with probability `p f`, independently of the other
files. -/
structure IsRandomOracle (μ : Measure Ω) (L : Ω → Oracle F P) (truth : F → P) (p : F → ℝ) :
    Prop where
  correct : ∀ ω, (L ω).Correct truth
  meas : ∀ f, MeasurableSet {ω | f ∈ (L ω).dom}
  indep : iIndepSet (fun f => {ω | f ∈ (L ω).dom}) μ
  prob : ∀ f, μ.real {ω | f ∈ (L ω).dom} = p f

variable {L : Ω → Oracle F P} {truth π : F → P} {p : F → ℝ}

lemma IsRandomOracle.mem_Icc (h : IsRandomOracle μ L truth p) (f : F) : 0 ≤ p f ∧ p f ≤ 1 := by
  rw [← h.prob f]; exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The files of a set `S` all miss the domain with probability `∏ (1 - p f)`. -/
lemma IsRandomOracle.prob_miss (h : IsRandomOracle μ L truth p) (S : Finset F) :
    μ.real {ω | ∀ f ∈ S, f ∉ (L ω).dom} = ∏ f ∈ S, (1 - p f) := by
  have e : {ω | ∀ f ∈ S, f ∉ (L ω).dom} = ⋂ f ∈ S, {ω | f ∈ (L ω).dom}ᶜ := by
    ext ω; simp
  rw [e, measureReal_def, (iIndepSet_iff _ _).1 h.indep S fun f _ =>
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl, ENNReal.toReal_prod]
  refine prod_congr rfl fun f _ => ?_
  rw [← measureReal_def, probReal_compl_eq_one_sub (h.meas f), h.prob]

omit [IsProbabilityMeasure μ] in
lemma IsRandomOracle.measurableSet_miss (h : IsRandomOracle μ L truth p) (S : Finset F) :
    MeasurableSet {ω | ∀ f ∈ S, f ∉ (L ω).dom} := by
  have e : {ω | ∀ f ∈ S, f ∉ (L ω).dom} = ⋂ f ∈ S, {ω | f ∈ (L ω).dom}ᶜ := by
    ext ω; simp
  rw [e]
  exact .biInter S.countable_toSet fun f _ => (h.meas f).compl

omit [IsProbabilityMeasure μ] in
/-- No file of a set `S` of misplaced files is in the conflict set exactly when they all miss the
domain of the oracle. -/
lemma IsRandomOracle.unexposed_eq (h : IsRandomOracle μ L truth p) {S : Finset F}
    (hS : ∀ f ∈ S, π f ≠ truth f) :
    {ω | ∃ f ∈ S, f ∈ conflicts π (L ω)} = {ω | ∀ f ∈ S, f ∉ (L ω).dom}ᶜ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_not, exists_prop]
  refine exists_congr fun f => and_congr_right fun hf => ?_
  rw [mem_conflicts_iff (h.correct ω)]
  exact ⟨And.left, fun hd => ⟨hd, hS f hf⟩⟩

/-- For coverage probabilities that vary from file to file: a set `S` of misplaced files contains a
conflict with probability `1 - ∏ (1 - p f)`. -/
theorem prob_exposed (h : IsRandomOracle μ L truth p) {S : Finset F}
    (hS : ∀ f ∈ S, π f ≠ truth f) :
    μ.real {ω | ∃ f ∈ S, f ∈ conflicts π (L ω)} = 1 - ∏ f ∈ S, (1 - p f) := by
  rw [h.unexposed_eq hS, probReal_compl_eq_one_sub (h.measurableSet_miss S), h.prob_miss]

/-- If every file of `S` is covered with probability at least `q`, then `∏ (1 - p f) ≤ (1 - q)^c`
for `c ≤ |S|`. -/
lemma IsRandomOracle.prod_le (h : IsRandomOracle μ L truth p) {S : Finset F} {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hq : ∀ f ∈ S, q ≤ p f) {c : ℕ} (hc : c ≤ #S) :
    ∏ f ∈ S, (1 - p f) ≤ (1 - q) ^ c := by
  calc ∏ f ∈ S, (1 - p f) ≤ ∏ _f ∈ S, (1 - q) :=
        prod_le_prod₀ (fun f _ => by linarith [(h.mem_Icc f).2]) fun f hf => by linarith [hq f hf]
    _ = (1 - q) ^ #S := prod_const _
    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) hc

/-- The union bound of Theorem 3.4(b), with coverage probabilities that are at least `q`. -/
theorem all_exposed_of_le (h : IsRandomOracle μ L truth p) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {w c : ℕ} (C : Fin w → Finset F) (hC : ∀ i, ∀ f ∈ C i, π f ≠ truth f) (hc : ∀ i, c ≤ #(C i))
    (hq : ∀ i, ∀ f ∈ C i, q ≤ p f) :
    1 - w * (1 - q) ^ c ≤ μ.real {ω | ∀ i, ∃ f ∈ C i, f ∈ conflicts π (L ω)} := by
  have e : {ω | ∀ i, ∃ f ∈ C i, f ∈ conflicts π (L ω)} =
      (⋃ i ∈ (univ : Finset (Fin w)), {ω | ∀ f ∈ C i, f ∉ (L ω).dom})ᶜ := by
    have : {ω | ∀ i, ∃ f ∈ C i, f ∈ conflicts π (L ω)} =
        ⋂ i, {ω | ∃ f ∈ C i, f ∈ conflicts π (L ω)} := by ext ω; simp
    rw [this]
    simp_rw [fun i => h.unexposed_eq (hC i)]
    simp [Set.compl_iUnion]
  have hm : MeasurableSet (⋃ i ∈ (univ : Finset (Fin w)), {ω | ∀ f ∈ C i, f ∉ (L ω).dom}) :=
    .biUnion (Finset.countable_toSet _) fun i _ => h.measurableSet_miss (C i)
  rw [e, probReal_compl_eq_one_sub hm]
  refine sub_le_sub_left ?_ 1
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc ∑ i : Fin w, μ.real {ω | ∀ f ∈ C i, f ∉ (L ω).dom} ≤ ∑ _i : Fin w, (1 - q) ^ c :=
        sum_le_sum fun i _ => by rw [h.prob_miss]; exact h.prod_le hq0 hq1 (hq i) (hc i)
    _ = _ := by simp

/-! ### Theorem 3.4 -/

section detection
variable [Fintype F] [DecidableEq P]

/-- The files that `π` misplaces. Their number is the `M` of Theorem 3.4. -/
def misplaced (π truth : F → P) : Finset F := univ.filter fun f => π f ≠ truth f

lemma mem_misplaced {f : F} : f ∈ misplaced π truth ↔ π f ≠ truth f := by simp [misplaced]

omit [IsProbabilityMeasure μ] in
lemma IsRandomOracle.nonempty_eq (h : IsRandomOracle μ L truth p) :
    {ω | (conflicts π (L ω)).Nonempty} =
      {ω | ∃ f ∈ misplaced π truth, f ∈ conflicts π (L ω)} := by
  ext ω
  refine exists_congr fun f => ⟨fun hf => ⟨?_, hf⟩, And.right⟩
  exact mem_misplaced.2 ((mem_conflicts_iff (h.correct ω) f).1 hf).2

/-- Theorem 3.4(a), error detection. If each file is covered independently with probability `p`, and
`π` misplaces `M` files, then at least one of them is in the conflict set with probability
`1 - (1 - p)^M ≥ 1 - e^{-pM}`. -/
theorem detect_one {p : ℝ} (h : IsRandomOracle μ L truth fun _ => p) :
    μ.real {ω | (conflicts π (L ω)).Nonempty} = 1 - (1 - p) ^ #(misplaced π truth) ∧
      1 - Real.exp (-(p * #(misplaced π truth))) ≤ 1 - (1 - p) ^ #(misplaced π truth) := by
  constructor
  · rw [h.nonempty_eq, prob_exposed h fun f hf => mem_misplaced.1 hf, prod_const]
  · refine sub_le_sub_left ?_ 1
    rcases (misplaced π truth).eq_empty_or_nonempty with h0 | ⟨f, -⟩
    · simp [h0]
    · calc (1 - p) ^ #(misplaced π truth) ≤ Real.exp (-p) ^ #(misplaced π truth) :=
            pow_le_pow_left₀ (by linarith [(h.mem_Icc f).2]) (Real.one_sub_le_exp_neg p) _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Theorem 3.4(b), error detection. If `π` contains `w` wrong answers, and the `i`-th misplaces the
set `C i` of at least `c` files, then every wrong answer is exposed by at least one conflict with
probability at least `1 - w (1 - p)^c`. -/
theorem detect_all {p : ℝ} (h : IsRandomOracle μ L truth fun _ => p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w c : ℕ} (C : Fin w → Finset F) (hC : ∀ i, C i ⊆ misplaced π truth) (hc : ∀ i, c ≤ #(C i)) :
    1 - w * (1 - p) ^ c ≤ μ.real {ω | ∀ i, ∃ f ∈ C i, f ∈ conflicts π (L ω)} :=
  all_exposed_of_le h hp0 hp1 C (fun i _ hf => mem_misplaced.1 (hC i hf)) hc fun _ _ _ => le_rfl

/-- Remark 3.2, for part (a) of Theorem 3.4: if the coverage varies from file to file, and `q` is at
most the coverage probability of every misplaced file, a conflict appears with probability at least
`1 - (1 - q)^M ≥ 1 - e^{-qM}`. The equality of Theorem 3.4(a) becomes an inequality. -/
theorem detect_one_of_le (h : IsRandomOracle μ L truth p) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : ∀ f ∈ misplaced π truth, q ≤ p f) :
    1 - (1 - q) ^ #(misplaced π truth) ≤ μ.real {ω | (conflicts π (L ω)).Nonempty} ∧
      1 - Real.exp (-(q * #(misplaced π truth))) ≤ 1 - (1 - q) ^ #(misplaced π truth) := by
  constructor
  · rw [h.nonempty_eq, prob_exposed h fun f hf => mem_misplaced.1 hf]
    exact sub_le_sub_left (h.prod_le hq0 hq1 hq le_rfl) 1
  · refine sub_le_sub_left ?_ 1
    calc (1 - q) ^ #(misplaced π truth) ≤ Real.exp (-q) ^ #(misplaced π truth) :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg q) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Remark 3.2, for part (b) of Theorem 3.4. -/
theorem detect_all_of_le (h : IsRandomOracle μ L truth p) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : ∀ f ∈ misplaced π truth, q ≤ p f) {w c : ℕ} (C : Fin w → Finset F)
    (hC : ∀ i, C i ⊆ misplaced π truth) (hc : ∀ i, c ≤ #(C i)) :
    1 - w * (1 - q) ^ c ≤ μ.real {ω | ∀ i, ∃ f ∈ C i, f ∈ conflicts π (L ω)} :=
  all_exposed_of_le h hq0 hq1 C (fun i _ hf => mem_misplaced.1 (hC i hf)) hc
    fun i f hf => hq f (hC i hf)

end detection

/-! ### Random oracles exist -/

/-- A coin on `Bool` that shows `true` with probability `q`. -/
noncomputable def coin (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

lemma isProbabilityMeasure_coin {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    IsProbabilityMeasure (coin q) := ⟨by
  simp only [coin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]; simp⟩

/-- The hypotheses of Theorem 3.4 can be met: for all coverage probabilities there is a random
oracle that is correct and covers the files independently. -/
theorem exists_randomOracle [Finite F] (truth : F → P) {p : F → ℝ} (hp0 : ∀ f, 0 ≤ p f)
    (hp1 : ∀ f, p f ≤ 1) :
    ∃ (μ : Measure (F → Bool)) (L : (F → Bool) → Oracle F P),
      IsProbabilityMeasure μ ∧ IsRandomOracle μ L truth p := by
  have := Fintype.ofFinite F
  have hc := fun f => isProbabilityMeasure_coin (hp0 f) (hp1 f)
  have hdom : ∀ f, {ω : F → Bool | f ∈ Oracle.dom
      (fun g => if ω g then some (truth g) else none)} = (fun ω => ω f) ⁻¹' {true} := by
    intro f; ext ω
    by_cases h : ω f <;> simp [Oracle.dom, h]
  have hms : ∀ f, MeasurableSet ((fun ω : F → Bool => ω f) ⁻¹' {true}) := fun f =>
    measurable_pi_apply f (measurableSet_singleton _)
  refine ⟨Measure.pi fun f => coin (p f),
    fun ω f => if ω f then some (truth f) else none, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro ω f x hx
    dsimp only at hx
    split_ifs at hx
    exact (Option.some.inj hx).symm
  · intro f; rw [hdom]; exact hms f
  · simp_rw [hdom]
    rw [iIndepSet_iff_meas_biInter hms]
    intro S
    exact (iIndepFun_pi (X := fun _ b => b) (μ := fun f => coin (p f))
      fun _ => aemeasurable_id).measure_inter_preimage_eq_mul S fun _ _ => measurableSet_singleton _
  · intro f
    rw [hdom, measureReal_def, (measurePreserving_eval (fun f => coin (p f)) f).measure_preimage
      (measurableSet_singleton true).nullMeasurableSet]
    simp [coin, hp0 f]

/-- In Remark 3.2 the equality in Theorem 3.4(a) does not survive: with two misplaced files that are
covered with probabilities `0.1` and `0.5`, a conflict appears with probability `0.55`, and the
formula with the least probability gives `1 - 0.9² = 0.19`. -/
theorem detect_one_min_not_eq : ∃ (μ : Measure (Bool → Bool)) (L : (Bool → Bool) → Oracle Bool Bool)
    (truth π : Bool → Bool) (p : Bool → ℝ), IsProbabilityMeasure μ ∧ IsRandomOracle μ L truth p ∧
      (∀ f, 0.1 ≤ p f) ∧ p true = 0.1 ∧ #(misplaced π truth) = 2 ∧
      μ.real {ω | (conflicts π (L ω)).Nonempty} = 0.55 ∧ (1 : ℝ) - (1 - 0.1) ^ 2 = 0.19 := by
  obtain ⟨μ, L, hμ, h⟩ := exists_randomOracle (F := Bool) (P := Bool) (fun _ => true)
    (p := fun b => if b then 0.1 else 0.5) (fun b => by cases b <;> norm_num)
    (fun b => by cases b <;> norm_num)
  have hm : misplaced (fun _ : Bool => false) (fun _ => true) = univ := by decide
  refine ⟨μ, L, _, fun _ => false, _, hμ, h, fun b => by cases b <;> norm_num, by norm_num,
    by rw [hm]; rfl, ?_, by norm_num⟩
  rw [h.nonempty_eq, prob_exposed h fun f hf => mem_misplaced.1 hf, hm]
  norm_num

/-- Theorem 3.4(a) needs a reconstruction that does not depend on the domain of the oracle. Let the
oracle cover each of two files with probability `1/2`, and let the reconstruction misplace one file:
the first if the oracle misses it, and otherwise the second. Then exactly one file is misplaced in
every case, but a conflict appears with probability `1/4` and not `1 - (1 - 1/2) = 1/2`. -/
theorem detect_one_dependent : ∃ (μ : Measure (Bool → Bool)) (L : (Bool → Bool) → Oracle Bool Bool)
    (truth : Bool → Bool) (π : (Bool → Bool) → Bool → Bool), IsProbabilityMeasure μ ∧
      IsRandomOracle μ L truth (fun _ => 1 / 2) ∧ (∀ ω, #(misplaced (π ω) truth) = 1) ∧
      μ.real {ω | (conflicts (π ω) (L ω)).Nonempty} = 1 / 4 ∧
      (1 : ℝ) - (1 - 1 / 2) ^ 1 = 1 / 2 := by
  classical
  obtain ⟨μ, L, hμ, h⟩ := exists_randomOracle (F := Bool) (P := Bool) (fun _ => true)
    (p := fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num)
  let π : (Bool → Bool) → Bool → Bool := fun ω f => decide (f = decide (true ∈ (L ω).dom))
  have hπ : ∀ ω f, π ω f ≠ true ↔ f = !decide (true ∈ (L ω).dom) := by
    intro ω f
    by_cases ht : true ∈ (L ω).dom <;> cases f <;> simp [π, ht]
  refine ⟨μ, L, _, π, hμ, h, fun ω => ?_, ?_, by norm_num⟩
  · rw [card_eq_one]
    refine ⟨!decide (true ∈ (L ω).dom), ?_⟩
    ext f
    rw [mem_misplaced, hπ, mem_singleton]
  · have e : {ω | (conflicts (π ω) (L ω)).Nonempty} =
        ⋂ f ∈ (univ : Finset Bool), {ω | f ∈ (L ω).dom} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.Nonempty, mem_conflicts_iff (h.correct ω), hπ,
        Set.mem_iInter, mem_univ, true_implies, exists_eq_right, Bool.forall_bool]
      by_cases ht : true ∈ (L ω).dom <;> simp [ht]
    rw [e, measureReal_def, h.indep.meas_biInter univ, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, h.prob]
    norm_num

/-! ### The expected number of misplaced files -/

section expectation
variable [Fintype F] [DecidableEq P]

/-- The last sentence of Theorem 3.4, the expected number `M` of misplaced files. There are `m`
answers, about different components `C i`. Answer `i` is wrong on the event `W i`, with probability
`ε`, and a wrong answer misplaces just its own component. Then `M` has the expected value
`ε ∑ |C i|`, which is `m ε c̄` for the average size `c̄` of these components. -/
theorem expected_misplaced_eq {m : ℕ} {W : Fin m → Set Ω} (hW : ∀ i, MeasurableSet (W i)) {ε : ℝ}
    (hε : ∀ i, μ.real (W i) = ε) {C : Fin m → Finset F}
    (hC : Pairwise fun i j => Disjoint (C i) (C j)) {π : Ω → F → P}
    (hπ : ∀ ω f, π ω f ≠ truth f ↔ ∃ i, ω ∈ W i ∧ f ∈ C i) :
    ∫ ω, (#(misplaced (π ω) truth) : ℝ) ∂μ = ε * ∑ i, (#(C i) : ℝ) := by
  classical
  have h : ∀ ω, (#(misplaced (π ω) truth) : ℝ) =
      ∑ i, (W i).indicator (fun _ => (#(C i) : ℝ)) ω := by
    intro ω
    have e : misplaced (π ω) truth = univ.biUnion fun i => if ω ∈ W i then C i else ∅ := by
      ext f
      rw [mem_misplaced, hπ, mem_biUnion]
      refine exists_congr fun i => ?_
      by_cases hi : ω ∈ W i <;> simp [hi]
    rw [e, card_biUnion, Nat.cast_sum]
    · refine sum_congr rfl fun i _ => ?_
      by_cases hi : ω ∈ W i <;> simp [hi]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      split_ifs
      exacts [hC hij, disjoint_empty_right _, disjoint_empty_left _, disjoint_empty_left _]
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator (hW i)]
  simp_rw [integral_indicator_const _ (hW _), hε, smul_eq_mul]
  rw [mul_sum]

/-- The last sentence of Theorem 3.4 in a special case: if the `m` components that the answers are
about have the average size `N / K`, where `N` is the number of files, then the expected value of
`M` is `m ε N / K`. -/
theorem expected_misplaced {m : ℕ} {W : Fin m → Set Ω} (hW : ∀ i, MeasurableSet (W i)) {ε : ℝ}
    (hε : ∀ i, μ.real (W i) = ε) {C : Fin m → Finset F}
    (hC : Pairwise fun i j => Disjoint (C i) (C j)) {π : Ω → F → P}
    (hπ : ∀ ω f, π ω f ≠ truth f ↔ ∃ i, ω ∈ W i ∧ f ∈ C i) {K : ℕ}
    (hs : (∑ i, (#(C i) : ℝ)) / m = Fintype.card F / K) :
    ∫ ω, (#(misplaced (π ω) truth) : ℝ) ∂μ = m * ε * Fintype.card F / K := by
  rw [expected_misplaced_eq hW hε hC hπ]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : (m : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff this] at hs
    rw [hs]; ring

end expectation

end EntropyStratified
