/-
"Scoped Spectral Memory", Section 5.5, "Token Budget Allocation". The tokens of a budget are given
to the levels mode by mode, and every mode costs the same. The rule of the paper first keeps the
resolved modes, those with a fidelity of at least `1/2`. Then it gives each further token to the
level whose next mode is closest to the threshold `1/2`. The paper says that this is optimal: it
makes the sum of the retained fidelities largest, for a budget that covers the resolved modes.

Proved here is more: for such a budget the allocations of the rule are exactly the optimal
choices, among all sets of modes and not only among those that keep the first modes of every level
(`optimal_iff_rule`). A level with `λ = ∞`, the model level of the paper, gets no token. The idea
is that both sides say the same: no mode that is left out has a higher fidelity than a mode that
is kept.

The first part is about the word "closest". The derivative of the fidelity with respect to `-log
λ` is `F (1 - F)`. It is largest, `1/4`, at `σ = λ`, and it falls as `|log (σ/λ)|` grows. So the
distance of `F` from `1/2`, the size of `log (σ/λ)` and this derivative give the same order of the
modes. The paper does not state this part.
-/
import ScopedMemory.Level
import EichlerKernel.Thresholds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ScopedMemory

open EichlerKernel Finset Filter Topology

/-! ### The fidelity as a function of `log λ` -/

lemma fid_mul_one_sub {σ l : ℝ} (hσ : 0 < σ) (hl : 0 < l) :
    fid σ l * (1 - fid σ l) = σ * l / (σ + l) ^ 2 := by
  have : σ + l ≠ 0 := by positivity
  rw [fid]
  field_simp
  ring

/-- `F (1 - F) = 1/4 - (F - 1/2)²`. -/
lemma mul_one_sub_eq (F : ℝ) : F * (1 - F) = 1 / 4 - |F - 1 / 2| ^ 2 := by
  rw [sq_abs]; ring

/-- **The derivative of the fidelity with respect to `-log λ` is `F (1 - F)`.** Here `λ = e^{-x}`,
and the derivative is taken at `x = -log λ`. -/
theorem hasDerivAt_fid {σ l : ℝ} (hσ : 0 < σ) (hl : 0 < l) :
    HasDerivAt (fun x => fid σ (Real.exp (-x))) (fid σ l * (1 - fid σ l)) (-Real.log l) := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-l) (-Real.log l) := by
    have := (hasDerivAt_neg (-Real.log l)).exp
    rwa [neg_neg, Real.exp_log hl, mul_neg_one] at this
  have h2 : σ + Real.exp (- -Real.log l) = σ + l := by rw [neg_neg, Real.exp_log hl]
  have h3 := (hasDerivAt_const (-Real.log l) σ).div (h1.const_add σ) (by rw [h2]; positivity)
  rw [h2] at h3
  refine h3.congr_deriv ?_
  rw [fid_mul_one_sub hσ hl]
  ring

/-- **The derivative is at most `1/4`, with equality exactly for `σ = λ`.** -/
theorem fid_mul_le {σ l : ℝ} (hσ : 0 < σ) (hl : 0 < l) :
    fid σ l * (1 - fid σ l) ≤ 1 / 4 ∧ (fid σ l * (1 - fid σ l) = 1 / 4 ↔ σ = l) := by
  have h : 0 < (σ + l) ^ 2 := by positivity
  rw [fid_mul_one_sub hσ hl, div_le_iff₀ h, div_eq_iff h.ne']
  refine ⟨by nlinarith [sq_nonneg (σ - l)], fun e => ?_, fun e => by rw [e]; ring⟩
  have : (σ - l) ^ 2 = 0 := by linarith
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- `F (1 - F) = 1 / (2 (cosh u + 1))` with `u = log (σ/λ)`. -/
lemma fid_mul_eq_cosh {σ l : ℝ} (hσ : 0 < σ) (hl : 0 < l) :
    fid σ l * (1 - fid σ l) = 1 / (2 * (Real.cosh (Real.log (σ / l)) + 1)) := by
  have h : 0 < σ / l := div_pos hσ hl
  rw [fid_mul_one_sub hσ hl, Real.cosh_eq, Real.exp_neg, Real.exp_log h]
  field_simp
  ring

/-- **The derivative falls strictly as `|log (σ/λ)|` grows.** -/
theorem fid_mul_lt_iff {σ l σ' l' : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hσ' : 0 < σ') (hl' : 0 < l') :
    fid σ' l' * (1 - fid σ' l') < fid σ l * (1 - fid σ l) ↔
      |Real.log (σ / l)| < |Real.log (σ' / l')| := by
  have h1 := Real.cosh_pos (Real.log (σ / l))
  have h2 := Real.cosh_pos (Real.log (σ' / l'))
  rw [fid_mul_eq_cosh hσ hl, fid_mul_eq_cosh hσ' hl', ← Real.cosh_lt_cosh,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

/-- The fidelity `F` is closer to `1/2` than `F'` exactly if `F (1 - F)` is larger than
`F' (1 - F')`. So the mode closest to the threshold is the one whose fidelity reacts most to
`log λ`. -/
theorem closer_iff (F F' : ℝ) : |F - 1 / 2| < |F' - 1 / 2| ↔ F' * (1 - F') < F * (1 - F) := by
  rw [mul_one_sub_eq, mul_one_sub_eq, sub_lt_sub_iff_left,
    pow_lt_pow_iff_left₀ (abs_nonneg _) (abs_nonneg _) two_ne_zero]

/-- **The next mode closest to the threshold has the highest fidelity of those left**: of two
fidelities below `1/2` the one closer to `1/2` is the higher one. -/
theorem closest_iff {F F' : ℝ} (h : F < 1 / 2) (h' : F' < 1 / 2) :
    |F - 1 / 2| ≤ |F' - 1 / 2| ↔ F' ≤ F := by
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
  constructor <;> intro <;> linarith

/-! ### Levels, budgets and the rule -/

/-- The fidelities of a level. `none` is a level with `λ = ∞`, as the model level of the paper:
all its fidelities are `0`. -/
noncomputable def levelF : Option Scope → ℕ → ℝ
  | none, _ => 0
  | some s, n => s.F n

/-- The number of resolved modes of a level, those with `F_n ≥ 1/2`. -/
noncomputable def resolved (l : Option Scope) : ℕ := {n | 1 / 2 ≤ levelF l n}.ncard

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The modes that an allocation keeps: the first `m i` modes of level `i`. The pair `⟨i, n⟩` stands
for mode `n` of level `i`. -/
def modes (m : ι → ℕ) : Finset (Σ _ : ι, ℕ) := univ.sigma fun i => range (m i)

/-- The sum of the retained fidelities. -/
noncomputable def retained (F : ι → ℕ → ℝ) (S : Finset (Σ _ : ι, ℕ)) : ℝ := ∑ p ∈ S, F p.1 p.2

/-- `S` is an optimal choice for the budget `B`: it has at most `B` modes, and no other set of at
most `B` modes has a larger sum of retained fidelities. -/
def IsOptimal (F : ι → ℕ → ℝ) (B : ℕ) (S : Finset (Σ _ : ι, ℕ)) : Prop :=
  #S ≤ B ∧ ∀ S', #S' ≤ B → retained F S' ≤ retained F S

/-- **The rule of Section 5.5.** `Rule F r m` says that the rule can arrive at the allocation `m`.
It starts with the `r i` resolved modes of every level `i`. A further token goes to a level `i`
whose next mode, the one with the number `m i`, is closest to the threshold `1/2`. -/
inductive Rule (F : ι → ℕ → ℝ) (r : ι → ℕ) : (ι → ℕ) → Prop
  | start : Rule F r r
  | next {m : ι → ℕ} (i : ι) (h : Rule F r m)
      (hi : ∀ j, |F i (m i) - 1 / 2| ≤ |F j (m j) - 1 / 2|) :
      Rule F r (Function.update m i (m i + 1))

omit [DecidableEq ι] in
lemma mem_modes {m : ι → ℕ} {p : Σ _ : ι, ℕ} : p ∈ modes m ↔ p.2 < m p.1 := by
  simp [modes]

omit [DecidableEq ι] in
lemma card_modes (m : ι → ℕ) : #(modes m) = ∑ i, m i := by simp [modes]

lemma sum_update (m : ι → ℕ) (i : ι) :
    ∑ j, Function.update m i (m i + 1) j = ∑ j, m j + 1 := by
  rw [sum_update_of_mem (mem_univ i), ← add_sum_erase _ _ (mem_univ i), sdiff_singleton_eq_erase]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- A finite set does not contain all modes of a level. -/
lemma exists_notMem (S : Finset (Σ _ : ι, ℕ)) (i : ι) : ∃ n, (⟨i, n⟩ : Σ _ : ι, ℕ) ∉ S := by
  by_contra! hall
  refine Set.infinite_range_of_injective (f := fun n : ℕ => (⟨i, n⟩ : Σ _ : ι, ℕ))
    (fun a b hab => by simpa using hab) (S.finite_toSet.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact hall n

/-! ### A threshold set is optimal -/

/-- `S` is a threshold set: no mode outside `S` has a higher fidelity than a mode in `S`. -/
def IsThreshold (F : ι → ℕ → ℝ) (S : Finset (Σ _ : ι, ℕ)) : Prop :=
  ∀ p ∈ S, ∀ q ∉ S, F q.1 q.2 ≤ F p.1 p.2

omit [Fintype ι] [DecidableEq ι] in
/-- A threshold set is an optimal choice for the budget that it spends. -/
lemma IsThreshold.isOptimal {F : ι → ℕ → ℝ} {S : Finset (Σ _ : ι, ℕ)} (h : IsThreshold F S)
    (h0 : ∀ i n, 0 ≤ F i n) : IsOptimal F #S S := by
  classical
  refine ⟨le_rfl, fun S' hS' => ?_⟩
  have hc : #(S' \ S) ≤ #(S \ S') := by
    have h1 := card_sdiff_add_card_inter S' S
    have h2 := card_sdiff_add_card_inter S S'
    rw [inter_comm] at h2
    omega
  have key : ∑ p ∈ S' \ S, F p.1 p.2 ≤ ∑ p ∈ S \ S', F p.1 p.2 := by
    rcases (S \ S').eq_empty_or_nonempty with he | hne
    · rw [he, card_empty, Nat.le_zero, card_eq_zero] at hc
      rw [hc, he]
    · obtain ⟨p, hp, hmin⟩ := exists_min_image _ (fun p => F p.1 p.2) hne
      calc ∑ q ∈ S' \ S, F q.1 q.2 ≤ #(S' \ S) • F p.1 p.2 := sum_le_card_nsmul _ _ _ fun q hq =>
            h p (mem_sdiff.1 hp).1 q (mem_sdiff.1 hq).2
        _ ≤ #(S \ S') • F p.1 p.2 := nsmul_le_nsmul_left (h0 _ _) hc
        _ ≤ _ := card_nsmul_le_sum _ _ _ hmin
  have e1 := sum_inter_add_sum_sdiff S' S fun p => F p.1 p.2
  have e2 := sum_inter_add_sum_sdiff S S' fun p => F p.1 p.2
  rw [inter_comm] at e2
  rw [retained, retained]
  linarith

/-- What the rule and its optimality use of the fidelities: at every level they are positive and
strictly decreasing, or all `0`, and the first `r i` of them are the resolved ones. -/
structure IsHierarchy (F : ι → ℕ → ℝ) (r : ι → ℕ) : Prop where
  level : ∀ i, (StrictAnti (F i) ∧ ∀ n, 0 < F i n) ∨ ∀ n, F i n = 0
  resolved_iff : ∀ i n, 1 / 2 ≤ F i n ↔ n < r i

namespace IsHierarchy

variable {F : ι → ℕ → ℝ} {r : ι → ℕ}

omit [Fintype ι] [DecidableEq ι] in
lemma nonneg (h : IsHierarchy F r) (i : ι) (n : ℕ) : 0 ≤ F i n := by
  rcases h.level i with h1 | h1
  exacts [(h1.2 n).le, (h1 n).ge]

omit [Fintype ι] [DecidableEq ι] in
lemma antitone (h : IsHierarchy F r) (i : ι) : Antitone (F i) := by
  rcases h.level i with h1 | h1
  · exact h1.1.antitone
  · intro a b _; rw [h1, h1]

omit [Fintype ι] [DecidableEq ι] in
lemma lt_half (h : IsHierarchy F r) {i : ι} {n : ℕ} (hn : r i ≤ n) : F i n < 1 / 2 :=
  not_le.1 fun h1 => absurd ((h.resolved_iff i n).1 h1) (not_lt.2 hn)

omit [Fintype ι] [DecidableEq ι] in
lemma strict (h : IsHierarchy F r) {i : ι} {n : ℕ} (hn : 0 < F i n) : StrictAnti (F i) := by
  rcases h.level i with h1 | h1
  · exact h1.1
  · exact absurd (h1 n) hn.ne'

omit [Fintype ι] in
/-- The rule keeps all resolved modes. -/
lemma le_of_rule {m : ι → ℕ} (hm : Rule F r m) : ∀ i, r i ≤ m i := by
  induction hm with
  | start => exact fun _ => le_rfl
  | @next m i _ _ ih =>
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]; exact (ih j).trans (Nat.le_succ _)
    · rw [Function.update_of_ne hj]; exact ih j

omit [Fintype ι] in
/-- The rule gives no token to a level whose fidelities are all `0`, if another level has positive
fidelities. -/
lemma zero_of_rule (h : IsHierarchy F r) {m : ι → ℕ} (hm : Rule F r m) {i i₀ : ι}
    (h0 : 0 < F i₀ 0) (hi : ∀ n, F i n = 0) : m i = 0 := by
  induction hm with
  | start =>
    by_contra hr
    have h1 := (h.resolved_iff i 0).2 (Nat.pos_of_ne_zero hr)
    rw [hi] at h1
    norm_num at h1
  | @next m j hm hj ih =>
    rcases eq_or_ne i j with rfl | hij
    · have h1 : 0 < F i₀ (m i₀) := by
        rcases h.level i₀ with h1 | h1
        exacts [h1.2 _, absurd (h1 0) h0.ne']
      have hr := le_of_rule hm
      have h2 := (closest_iff (h.lt_half (hr i)) (h.lt_half (hr i₀))).1 (hj i₀)
      rw [hi] at h2
      exact absurd h2 (not_le.2 h1)
    · rw [Function.update_of_ne hij]; exact ih

/-- The modes that the rule keeps are a threshold set. -/
lemma threshold_of_rule (h : IsHierarchy F r) {m : ι → ℕ} (hm : Rule F r m) :
    IsThreshold F (modes m) := by
  induction hm with
  | start =>
    intro p hp q hq
    rw [mem_modes] at hp hq
    exact (h.lt_half (not_lt.1 hq)).le.trans ((h.resolved_iff _ _).2 hp)
  | @next m i hm hi ih =>
    have hr := le_of_rule hm
    intro p hp q hq
    rw [mem_modes] at hp hq
    have hq' : m q.1 ≤ q.2 := by
      rcases eq_or_ne q.1 i with e | e
      · rw [e, Function.update_self] at hq; rw [e]; omega
      · rw [Function.update_of_ne e] at hq; omega
    by_cases hp' : p ∈ modes m
    · exact ih p hp' q fun hq2 => absurd (mem_modes.1 hq2) (not_lt.2 hq')
    · rw [mem_modes] at hp'
      have e : p.1 = i := by
        by_contra e
        rw [Function.update_of_ne e] at hp
        exact hp' hp
      have e2 : p.2 = m i := by
        rw [e, Function.update_self] at hp; rw [e] at hp'; omega
      rw [e, e2]
      exact (h.antitone _ hq').trans
        ((closest_iff (h.lt_half (hr _)) (h.lt_half (hr _))).1 (hi q.1))

/-- A threshold set that is an allocation, contains the resolved modes and has no mode of fidelity
`0` can be reached by the rule. -/
lemma rule_of_threshold (h : IsHierarchy F r) {m : ι → ℕ} (hr : ∀ i, r i ≤ m i)
    (hpos : ∀ p ∈ modes m, 0 < F p.1 p.2) (ht : IsThreshold F (modes m)) : Rule F r m := by
  obtain ⟨t, hsum⟩ : ∃ t, ∑ i, m i = ∑ i, r i + t :=
    Nat.exists_eq_add_of_le (sum_le_sum fun i _ => hr i)
  induction t generalizing m with
  | zero =>
    have : r = m := funext fun i => by
      have h1 := (sum_eq_sum_iff_of_le fun i (_ : i ∈ univ) => hr i).1 (by omega) i (mem_univ i)
      exact h1
    rw [← this]
    exact .start
  | succ t ih =>
    have hne : (modes m \ modes r).Nonempty := by
      rw [sdiff_nonempty]
      intro h1
      have h2 := card_le_card h1
      rw [card_modes, card_modes] at h2
      omega
    obtain ⟨p, hp, hmin⟩ := exists_min_image _ (fun p => F p.1 p.2) hne
    obtain ⟨i, n⟩ := p
    have hin : n < m i ∧ r i ≤ n :=
      ⟨mem_modes.1 (mem_sdiff.1 hp).1, not_lt.1 fun h1 => (mem_sdiff.1 hp).2 (mem_modes.2 h1)⟩
    replace hmin : ∀ q : Σ _ : ι, ℕ, q.2 < m q.1 → r q.1 ≤ q.2 → F i n ≤ F q.1 q.2 :=
      fun q h1 h2 => hmin q (mem_sdiff.2
        ⟨mem_modes.2 h1, fun h3 => absurd (mem_modes.1 h3) (not_lt.2 h2)⟩)
    -- the mode with the lowest fidelity is the last one of its level
    obtain ⟨a, ha⟩ : ∃ a, m i = a + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hna : n = a := by
      have h1 := hmin ⟨i, a⟩ (by simp only; omega) (by simp only; omega)
      have h2 : a ≤ n := (h.strict (hpos ⟨i, n⟩ (mem_modes.2 hin.1))).le_iff_ge.1 h1
      omega
    subst hna
    set m' := Function.update m i n with hm'
    have hle : ∀ j, m' j ≤ m j := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [hm', Function.update_self]; omega
      · rw [hm', Function.update_of_ne hj]
    have hr' : ∀ j, r j ≤ m' j := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [hm', Function.update_self]; exact hin.2
      · rw [hm', Function.update_of_ne hj]; exact hr j
    have hsub : modes m' ⊆ modes m := fun p hp => mem_modes.2 ((mem_modes.1 hp).trans_le (hle _))
    have hmm : Function.update m' i (m' i + 1) = m := by
      rw [hm', Function.update_self, Function.update_idem, ← ha, Function.update_eq_self]
    have hsum' : ∑ j, m' j = ∑ j, r j + t := by
      have := sum_update m' i
      rw [hmm] at this
      omega
    have hrule : Rule F r m' := by
      refine ih hr' (fun p hp => hpos p (hsub hp)) (fun p hp q hq => ?_) hsum'
      by_cases hq' : q ∈ modes m
      · obtain ⟨j, b⟩ := q
        rw [mem_modes] at hq hq'
        have e : j = i := by
          by_contra e
          rw [hm', Function.update_of_ne e] at hq
          exact hq hq'
        subst e
        have e2 : b = n := by
          rw [hm', Function.update_self] at hq; simp only at hq hq'; omega
        subst e2
        by_cases hpr : p.2 < r p.1
        · exact (h.lt_half hin.2).le.trans ((h.resolved_iff _ _).2 hpr)
        · exact hmin p (mem_modes.1 (hsub hp)) (not_lt.1 hpr)
      · exact ht p (hsub hp) q hq'
    have hstep := Rule.next i hrule fun j => by
      refine (closest_iff (h.lt_half (hr' i)) (h.lt_half (hr' j))).2 ?_
      rcases eq_or_ne j i with rfl | hj
      · exact le_rfl
      · have e1 : m' i = n := by rw [hm', Function.update_self]
        have e2 : m' j = m j := by rw [hm', Function.update_of_ne hj]
        rw [e1, e2]
        exact ht ⟨i, n⟩ (mem_modes.2 hin.1) ⟨j, m j⟩ (by simp [mem_modes])
    rwa [hmm] at hstep

omit [Fintype ι] [DecidableEq ι] in
/-- An optimal choice has no mode of fidelity `0`, if one level has positive fidelities. -/
lemma pos_of_isOptimal (h : IsHierarchy F r) {B : ℕ} {S : Finset (Σ _ : ι, ℕ)}
    (hS : IsOptimal F B S) {i₀ : ι} (h0 : 0 < F i₀ 0) : ∀ p ∈ S, 0 < F p.1 p.2 := by
  classical
  intro p hp
  by_contra hp0
  obtain ⟨n, hn⟩ := exists_notMem S i₀
  have hn0 : 0 < F i₀ n := by
    rcases h.level i₀ with h1 | h1
    exacts [h1.2 n, absurd (h1 0) h0.ne']
  have hn' : (⟨i₀, n⟩ : Σ _ : ι, ℕ) ∉ S.erase p := fun h1 => hn (mem_of_mem_erase h1)
  have hcard : #(insert (⟨i₀, n⟩ : Σ _ : ι, ℕ) (S.erase p)) ≤ B := by
    rw [card_insert_of_notMem hn', card_erase_add_one hp]; exact hS.1
  have h1 := hS.2 _ hcard
  rw [retained, retained, sum_insert hn', ← add_sum_erase S _ hp] at h1
  simp only at h1
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- An optimal choice uses the whole budget, if one level has positive fidelities. -/
lemma card_of_isOptimal (h : IsHierarchy F r) {B : ℕ} {S : Finset (Σ _ : ι, ℕ)}
    (hS : IsOptimal F B S) {i₀ : ι} (h0 : 0 < F i₀ 0) : #S = B := by
  classical
  by_contra hB
  obtain ⟨n, hn⟩ := exists_notMem S i₀
  have hn0 : 0 < F i₀ n := by
    rcases h.level i₀ with h1 | h1
    exacts [h1.2 n, absurd (h1 0) h0.ne']
  have h1 := hS.2 (insert ⟨i₀, n⟩ S) (by
    rw [card_insert_of_notMem hn]; exact lt_of_le_of_ne hS.1 hB)
  rw [retained, retained, sum_insert hn] at h1
  simp only at h1
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- An optimal choice is a threshold set. -/
lemma threshold_of_isOptimal {B : ℕ} {S : Finset (Σ _ : ι, ℕ)} (hS : IsOptimal F B S) :
    IsThreshold F S := by
  classical
  intro p hp q hq
  have hq' : q ∉ S.erase p := fun h1 => hq (mem_of_mem_erase h1)
  have hcard : #(insert q (S.erase p)) ≤ B := by
    rw [card_insert_of_notMem hq', card_erase_add_one hp]; exact hS.1
  have h1 := hS.2 _ hcard
  rw [retained, retained, sum_insert hq', ← add_sum_erase S _ hp] at h1
  linarith

omit [DecidableEq ι] in
/-- A threshold set of modes of positive fidelity consists of the first modes of every level. -/
lemma exists_eq_modes (h : IsHierarchy F r) {S : Finset (Σ _ : ι, ℕ)}
    (hS : IsThreshold F S) (hpos : ∀ p ∈ S, 0 < F p.1 p.2) : ∃ m, S = modes m := by
  have hdown : ∀ i a b, a < b → (⟨i, b⟩ : Σ _ : ι, ℕ) ∈ S → (⟨i, a⟩ : Σ _ : ι, ℕ) ∈ S := by
    intro i a b hab hb
    by_contra ha
    exact absurd (hS _ hb _ ha) (not_le.2 (h.strict (hpos _ hb) hab))
  have hex := exists_notMem S
  classical
  refine ⟨fun i => Nat.find (hex i), ?_⟩
  ext ⟨i, n⟩
  rw [mem_modes]
  refine ⟨fun hn => ?_, fun hn => not_not.1 (Nat.find_min (hex i) hn)⟩
  by_contra! hle
  rcases hle.eq_or_lt with e | hlt
  · exact Nat.find_spec (hex i) (by rw [e]; exact hn)
  · exact Nat.find_spec (hex i) (hdown i _ _ hlt hn)

/-- **The rule and the optimal choices.** The budget `B` covers the resolved modes, and at least
one level has positive fidelities. Then a set `S` of modes is an optimal choice for `B` if and
only if it is the set of modes of an allocation of `B` tokens at which the rule can arrive. -/
theorem isOptimal_iff (h : IsHierarchy F r) {B : ℕ} (hB : ∑ i, r i ≤ B) {i₀ : ι}
    (h0 : 0 < F i₀ 0) (S : Finset (Σ _ : ι, ℕ)) :
    IsOptimal F B S ↔ ∃ m, Rule F r m ∧ ∑ i, m i = B ∧ S = modes m := by
  constructor
  · intro hS
    have hpos := h.pos_of_isOptimal hS h0
    have ht := threshold_of_isOptimal hS
    obtain ⟨m, rfl⟩ := h.exists_eq_modes ht hpos
    have hc := h.card_of_isOptimal hS h0
    rw [card_modes] at hc
    refine ⟨m, h.rule_of_threshold (fun i => ?_) hpos ht, hc, rfl⟩
    by_contra! hi
    obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, r j < m j := by
      by_contra! hall
      have := sum_lt_sum hall ⟨i, mem_univ i, hi⟩
      omega
    have h1 := ht ⟨j, r j⟩ (mem_modes.2 hj) ⟨i, m i⟩ (by simp [mem_modes])
    exact absurd (((h.resolved_iff i (m i)).2 hi).trans h1) (not_le.2 (h.lt_half le_rfl))
  · rintro ⟨m, hm, hc, rfl⟩
    have := (h.threshold_of_rule hm).isOptimal h.nonneg
    rwa [card_modes, hc] at this

/-- The rule never stops: it can spend every budget that covers the resolved modes. -/
lemma exists_rule [Nonempty ι] (F : ι → ℕ → ℝ) (r : ι → ℕ) {B : ℕ}
    (hB : ∑ i, r i ≤ B) : ∃ m, Rule F r m ∧ ∑ i, m i = B := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hB
  induction t with
  | zero => exact ⟨r, .start, rfl⟩
  | succ t ih =>
    obtain ⟨m, hm, hs⟩ := ih (by omega)
    obtain ⟨i, -, hi⟩ := exists_min_image univ (fun i => |F i (m i) - 1 / 2|) univ_nonempty
    exact ⟨_, .next i hm fun j => hi j (mem_univ j), by rw [sum_update, hs, add_assoc]⟩

end IsHierarchy

/-! ### The levels of the paper -/

lemma Scope.F_tendsto_zero (s : Scope) : Tendsto s.F atTop (𝓝 0) := by
  have h1 : Tendsto s.σ atTop (𝓝 0) := sigma_tendsto_zero s.k_pos s.neg_L_lt 0
  have h2 := h1.div (h1.add_const s.lam) (by rw [zero_add]; exact s.lam_pos.ne')
  rwa [zero_div] at h2

/-- The resolved modes of a level are its first `resolved l` modes. -/
theorem half_le_levelF_iff (l : Option Scope) (n : ℕ) : 1 / 2 ≤ levelF l n ↔ n < resolved l := by
  cases l with
  | none =>
    have h : ¬ (1 / 2 : ℝ) ≤ 0 := by norm_num
    simp only [levelF, resolved, h, Set.ofPred_false, Set.ncard_empty, not_lt_zero]
  | some s =>
    have hex : ∃ n, s.F n < 1 / 2 :=
      ((s.F_tendsto_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).exists)
    classical
    have h1 : ∀ n, 1 / 2 ≤ s.F n ↔ n < Nat.find hex := fun n => by
      refine ⟨fun h => ?_, fun h => not_lt.1 (Nat.find_min hex h)⟩
      by_contra! hn
      exact absurd ((s.fidelity_order.antitone hn).trans_lt (Nat.find_spec hex)) (not_lt.2 h)
    have h2 : resolved (some s) = Nat.find hex := by
      have : {n | 1 / 2 ≤ levelF (some s) n} = ↑(range (Nat.find hex)) := by
        ext n; simp only [levelF, Set.mem_ofPred_eq, coe_range, Set.mem_Iio, h1]
      rw [resolved, this, Set.ncard_coe_finset, card_range]
    rw [h2]
    exact h1 n

omit [Fintype ι] [DecidableEq ι] in
/-- The fidelities of any levels form a hierarchy in the sense of `IsHierarchy`. -/
theorem isHierarchy_levelF (l : ι → Option Scope) :
    IsHierarchy (fun i => levelF (l i)) fun i => resolved (l i) where
  level i := by
    show (StrictAnti (levelF (l i)) ∧ ∀ n, 0 < levelF (l i) n) ∨ ∀ n, levelF (l i) n = 0
    cases l i with
    | none => exact .inr fun _ => rfl
    | some s => exact .inl ⟨s.fidelity_order, s.F_pos⟩
  resolved_iff i n := half_le_levelF_iff (l i) n

/-- The rule of Section 5.5 for the levels `l i`. -/
def AllocationRule (l : ι → Option Scope) : (ι → ℕ) → Prop :=
  Rule (fun i => levelF (l i)) fun i => resolved (l i)

/-- **Section 5.5, the optimal allocation.** The levels `l i` have any parameters `(k, λ, L)` with
`0 < λ ≤ ∞`, and at least one of them has `λ < ∞`. The budget `B` covers the resolved modes of all
levels. Then the sets of at most `B` modes with the largest sum of retained fidelities are exactly
the allocations of `B` tokens at which the rule arrives: first the resolved modes, then each time
the next mode closest to the threshold `1/2`. -/
theorem optimal_iff_rule (l : ι → Option Scope) (hl : ∃ i, l i ≠ none) {B : ℕ}
    (hB : ∑ i, resolved (l i) ≤ B) (S : Finset (Σ _ : ι, ℕ)) :
    IsOptimal (fun i => levelF (l i)) B S ↔
      ∃ m, AllocationRule l m ∧ ∑ i, m i = B ∧ S = modes m := by
  obtain ⟨i₀, hi₀⟩ := hl
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hi₀
  exact (isHierarchy_levelF l).isOptimal_iff hB (i₀ := i₀) (by rw [hs]; exact s.F_pos 0) S

/-- For every budget that covers the resolved modes the rule arrives at an allocation that spends
it, and this allocation is optimal. -/
theorem exists_optimal [Nonempty ι] (l : ι → Option Scope) {B : ℕ}
    (hB : ∑ i, resolved (l i) ≤ B) :
    ∃ m, AllocationRule l m ∧ ∑ i, m i = B ∧
      IsOptimal (fun i => levelF (l i)) B (modes m) := by
  obtain ⟨m, hm, hs⟩ := IsHierarchy.exists_rule (fun i => levelF (l i))
    (fun i => resolved (l i)) hB
  refine ⟨m, hm, hs, ?_⟩
  have := ((isHierarchy_levelF l).threshold_of_rule hm).isOptimal (isHierarchy_levelF l).nonneg
  rwa [card_modes, hs] at this

omit [Fintype ι] in
/-- **"The model level gets no tokens."** A level with `λ = ∞` has no resolved mode, and the rule
gives it no token as long as another level has `λ < ∞`. -/
theorem no_tokens (l : ι → Option Scope) (hl : ∃ i, l i ≠ none) {m : ι → ℕ}
    (hm : AllocationRule l m) {i : ι} (hi : l i = none) : m i = 0 := by
  obtain ⟨i₀, hi₀⟩ := hl
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hi₀
  exact (isHierarchy_levelF l).zero_of_rule hm (i₀ := i₀) (by rw [hs]; exact s.F_pos 0)
    fun n => by rw [hi]; rfl

end ScopedMemory
