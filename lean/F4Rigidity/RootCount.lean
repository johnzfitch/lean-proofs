/-
The root count behind Lemma 11.1 of "Eiconal Algebras in Dimension Twenty-Six": without the list of
simple Lie algebras, an irreducible root system of rank `r` with `N` roots cannot have `r + N`
equal to 49, 50 or 51, and `r + N = 52` forces `r = 4` and `N = 48`. The paper reads this off the
list.

This file has the geometry: a `RootSet` is a finite irreducible root system in a Euclidean space,
not of type `G₂`, scaled so that its roots have squared length 1 or 2 and some root has squared
length 2. Let `L` and `S` be the sets of the roots of squared length 2 and 1. Then:
* `∑_{β ∈ L} ⟪β,v⟫² = c_L |v|²` and `∑_{β ∈ S} ⟪β,v⟫² = c_S |v|²`, because the sums are invariant
  under the reflections, so that `r c_L = 2 |L|` and `r c_S = |S|`;
* with `v` a root of squared length 2, `c_L = 4 + 2p` and `c_S = 2q` for natural numbers `p`, `q`,
  because the roots `β` with `⟪β,α⟫ = 1` come in pairs `β`, `α - β`;
* `r ≤ 1 + p + q`, because `α` and one root from each pair span;
* `|L| (10 - r) ≤ 6 r (r + 2)` and `|S| (10 - r) ≤ 6 r (r + 2)`, from the fourth moments.
These relations and the fact that `|L| + |S|` is even leave nothing for 49, 50, 51 and only `r = 4`,
`|L| = |S| = 24` for 52. (Without the parity `r = 5`, `|L| = 15`, `|S| = 30` would remain for 50.)
-/
import F4Rigidity.FourthMoment

namespace F4Rigidity

open Finset
open scoped RealInnerProductSpace

/-- A finite irreducible crystallographic root system in a Euclidean space, scaled so that every
root has squared length 1 or 2 and some root has squared length 2. Every irreducible root system but
`G₂` can be scaled in this way (`exists_rootSet` in `RootSets.lean`). `n i j` is the integer
`2⟪x i, x j⟫/⟪x j, x j⟫` and `s j` is the reflection in `x j`. -/
structure RootSet (ι E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- the roots -/
  x : ι → E
  /-- the integers `2⟪x i, x j⟫/⟪x j, x j⟫` -/
  n : ι → ι → ℤ
  /-- the reflections -/
  s : ι → ι → ι
  inj : Function.Injective x
  span_eq_top : Submodule.span ℝ (Set.range x) = ⊤
  n_mul : ∀ i j, (n i j : ℝ) * ⟪x j, x j⟫ = 2 * ⟪x i, x j⟫
  x_s : ∀ i j, x (s j i) = x i - (n i j : ℝ) • x j
  norm_eq : ∀ i, ⟪x i, x i⟫ = 1 ∨ ⟪x i, x i⟫ = 2
  exists_long : ∃ i, ⟪x i, x i⟫ = 2
  irred : ∀ A : Set ι, A.Nonempty → (∀ i ∈ A, ∀ j ∉ A, ⟪x i, x j⟫ = 0) → A = Set.univ

/-- A finite set with an involution without fixed points is the union of a set of half its size and
the image of that set. -/
lemma exists_half {ι : Type*} (F : Finset ι) (σ : ι → ι) (h1 : ∀ i ∈ F, σ i ∈ F)
    (h2 : ∀ i ∈ F, σ (σ i) = i) (h3 : ∀ i ∈ F, σ i ≠ i) :
    ∃ T ⊆ F, 2 * T.card = F.card ∧ ∀ i ∈ F, i ∈ T ∨ σ i ∈ T := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO (WellOrderingRel (α := ι))
  refine ⟨F.filter fun i => i < σ i, filter_subset _ _, ?_, fun i hi => ?_⟩
  · have h : (F.filter fun i => ¬ i < σ i).card = (F.filter fun i => i < σ i).card := by
      refine card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i hi j hj h => ?_) fun i hi => ?_
      · rw [mem_filter] at hi ⊢
        rw [h2 i hi.1]
        exact ⟨h1 i hi.1, lt_of_le_of_ne (not_lt.1 hi.2) (h3 i hi.1)⟩
      · rw [mem_filter] at hi hj
        rw [← h2 i hi.1, h, h2 j hj.1]
      · rw [mem_filter] at hi
        refine ⟨σ i, ?_, h2 i hi.1⟩
        rw [mem_filter, h2 i hi.1]
        exact ⟨h1 i hi.1, not_lt.2 hi.2.le⟩
    have := card_filter_add_card_filter_not (s := F) (fun i => i < σ i)
    omega
  · rcases lt_or_gt_of_ne (h3 i hi) with h | h
    · right
      rw [mem_filter, h2 i hi]
      exact ⟨h1 i hi, h⟩
    · exact Or.inl (mem_filter.2 ⟨hi, h⟩)

namespace RootSet

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : RootSet ι E)

lemma norm_pos (i : ι) : 0 < ⟪R.x i, R.x i⟫ := by
  rcases R.norm_eq i with h | h <;> rw [h] <;> norm_num

lemma x_ne_zero (i : ι) : R.x i ≠ 0 := fun h => by
  have := R.norm_pos i
  rw [h, inner_zero_left] at this
  exact lt_irrefl _ this

lemma n_self (i : ι) : R.n i i = 2 := by
  have h := R.n_mul i i
  exact_mod_cast mul_right_cancel₀ (R.norm_pos i).ne' h

/-- The negative of a root. -/
def neg (i : ι) : ι := R.s i i

lemma x_neg (i : ι) : R.x (R.neg i) = -R.x i := by
  rw [neg, x_s, n_self]
  module

lemma neg_ne (i : ι) : R.neg i ≠ i := fun h => by
  have h1 := R.x_neg i
  rw [h, eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h1
  exact R.x_ne_zero i (h1.resolve_left two_ne_zero)

lemma neg_neg (i : ι) : R.neg (R.neg i) = i := R.inj (by rw [x_neg, x_neg, _root_.neg_neg])

lemma n_neg_left (i j : ι) : R.n (R.neg i) j = -R.n i j := by
  have h := R.n_mul (R.neg i) j
  rw [x_neg, inner_neg_left, mul_neg, ← R.n_mul i j, ← neg_mul] at h
  exact_mod_cast mul_right_cancel₀ (R.norm_pos j).ne' h

lemma norm_s (i j : ι) : ⟪R.x (R.s j i), R.x (R.s j i)⟫ = ⟪R.x i, R.x i⟫ := by
  have h := R.n_mul i j
  rw [x_s, inner_sub_sub_self, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (R.x i) (R.x j)]
  linear_combination (R.n i j : ℝ) * h

lemma s_s (i j : ι) : R.s j (R.s j i) = i := by
  refine R.inj ?_
  have h : R.n (R.s j i) j = -R.n i j := by
    have h := R.n_mul (R.s j i) j
    have h1 := R.n_mul i j
    rw [x_s, inner_sub_left, real_inner_smul_left] at h
    have h2 : (R.n (R.s j i) j : ℝ) * ⟪R.x j, R.x j⟫ = (-R.n i j : ℝ) * ⟪R.x j, R.x j⟫ := by
      linear_combination h - h1
    exact_mod_cast mul_right_cancel₀ (R.norm_pos j).ne' h2
  rw [x_s, x_s, h]
  push_cast
  module

lemma inner_eq {i j : ι} (hj : ⟪R.x j, R.x j⟫ = 2) : ⟪R.x i, R.x j⟫ = R.n i j := by
  have h := R.n_mul i j
  rw [hj] at h
  linarith

lemma inner_eq' {i j : ι} (hj : ⟪R.x j, R.x j⟫ = 1) : ⟪R.x i, R.x j⟫ = R.n i j / 2 := by
  have h := R.n_mul i j
  rw [hj] at h
  linarith

lemma eq_of_inner {i j : ι} (h : ⟪R.x i, R.x i⟫ = ⟪R.x j, R.x j⟫)
    (h' : ⟪R.x i, R.x j⟫ = ⟪R.x j, R.x j⟫) : i = j := by
  refine R.inj (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_))
  rw [inner_sub_sub_self, real_inner_comm (R.x i) (R.x j)]
  linarith

/-! ### Sets of roots of one length -/

/-- The set of the roots of squared length `c`. -/
noncomputable def ofNorm [Fintype ι] (c : ℝ) : Finset ι :=
  open Classical in univ.filter fun i => ⟪R.x i, R.x i⟫ = c

variable [Fintype ι]

lemma mem_ofNorm {c : ℝ} {i : ι} : i ∈ R.ofNorm c ↔ ⟪R.x i, R.x i⟫ = c := by
  simp [ofNorm]

lemma s_mem {c : ℝ} {i : ι} (j : ι) (h : i ∈ R.ofNorm c) : R.s j i ∈ R.ofNorm c := by
  rw [mem_ofNorm] at *
  rw [norm_s, h]

lemma neg_mem {c : ℝ} {i : ι} (h : i ∈ R.ofNorm c) : R.neg i ∈ R.ofNorm c := R.s_mem i h

lemma card_add_card : (R.ofNorm 2).card + (R.ofNorm 1).card = Fintype.card ι := by
  classical
  rw [← card_union_of_disjoint, ← card_univ]
  · congr 1
    ext i
    simp only [mem_union, mem_ofNorm, mem_univ, iff_true]
    exact (R.norm_eq i).symm
  · rw [Finset.disjoint_left]
    intro i h h'
    rw [mem_ofNorm] at h h'
    rw [h] at h'
    norm_num at h'

/-! ### The second moments -/

/-- The form `∑ ⟪β,v⟫⟪β,w⟫`, summed over the roots `β` of one length. -/
noncomputable def moment (c : ℝ) (v w : E) : ℝ := ∑ i ∈ R.ofNorm c, ⟪R.x i, v⟫ * ⟪R.x i, w⟫

/-- The form is invariant under the reflections. -/
lemma moment_root (c : ℝ) (j : ι) (v : E) :
    R.moment c (R.x j) v * ⟪R.x j, R.x j⟫ = ⟪R.x j, v⟫ * R.moment c (R.x j) (R.x j) := by
  have h : ∑ i ∈ R.ofNorm c, ⟪R.x (R.s j i), R.x j⟫ * ⟪R.x (R.s j i), v⟫ = R.moment c (R.x j) v :=
    sum_nbij' (R.s j) (R.s j) (fun i hi => R.s_mem j hi) (fun i hi => R.s_mem j hi)
      (fun i _ => R.s_s i j) (fun i _ => R.s_s i j) fun i _ => rfl
  have h1 : ∀ i, ⟪R.x (R.s j i), R.x j⟫ * ⟪R.x (R.s j i), v⟫ * ⟪R.x j, R.x j⟫ =
      -(⟪R.x i, R.x j⟫ * ⟪R.x i, v⟫ * ⟪R.x j, R.x j⟫) +
        2 * (⟪R.x j, v⟫ * (⟪R.x i, R.x j⟫ * ⟪R.x i, R.x j⟫)) := by
    intro i
    have h2 := R.n_mul i j
    rw [x_s, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    linear_combination (-⟪R.x i, v⟫ * ⟪R.x j, R.x j⟫ + ⟪R.x i, R.x j⟫ * ⟪R.x j, v⟫ +
      (R.n i j : ℝ) * ⟪R.x j, v⟫ * ⟪R.x j, R.x j⟫) * h2
  have h2 : R.moment c (R.x j) v * ⟪R.x j, R.x j⟫ = -(R.moment c (R.x j) v * ⟪R.x j, R.x j⟫) +
      2 * (⟪R.x j, v⟫ * R.moment c (R.x j) (R.x j)) := by
    conv_lhs => rw [← h, sum_mul, sum_congr rfl fun i _ => h1 i]
    rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
    rfl
  linarith

/-- `∑ ⟪β,v⟫⟪β,w⟫ = c' ⟪v,w⟫`, where `β` runs over the roots of one length. -/
theorem exists_moment (c : ℝ) : ∃ c' : ℝ, ∀ v w, R.moment c v w = c' * ⟪v, w⟫ := by
  obtain ⟨j, -⟩ := R.exists_long
  let f : ι → ℝ := fun i => R.moment c (R.x i) (R.x i) / ⟪R.x i, R.x i⟫
  have hf : ∀ i v, R.moment c (R.x i) v = f i * ⟪R.x i, v⟫ := fun i v => by
    have := R.moment_root c i v
    have h0 := (R.norm_pos i).ne'
    simp only [f]
    field_simp
    linarith
  have hsymm : ∀ v w, R.moment c v w = R.moment c w v := fun v w =>
    sum_congr rfl fun i _ => mul_comm _ _
  have hc : ∀ i, f i = f j := by
    have h := R.irred {i | f i = f j} ⟨j, rfl⟩ fun i hi i' hi' => by
      have h1 := hf i (R.x i')
      rw [hsymm, hf i', real_inner_comm, hi] at h1
      have h2 : (f i' - f j) * ⟪R.x i, R.x i'⟫ = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hi')
    intro i
    have : i ∈ {i | f i = f j} := by rw [h]; trivial
    exact this
  refine ⟨f j, fun v w => ?_⟩
  have hv : v ∈ Submodule.span ℝ (Set.range R.x) := by rw [R.span_eq_top]; trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    rw [hf, hc]
  | zero => simp [moment]
  | add v v' _ _ h h' =>
    rw [inner_add_left, mul_add, ← h, ← h', moment, moment, moment, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [inner_add_right]; ring
  | smul a v _ h =>
    rw [real_inner_smul_left, mul_left_comm, ← h, moment, moment, mul_sum]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_right]; ring

/-- The constant of `exists_moment` from the number of roots: the trace of both sides. -/
lemma moment_const [FiniteDimensional ℝ E] {c c' : ℝ} (h : ∀ v w, R.moment c v w = c' * ⟪v, w⟫) :
    c' * Module.finrank ℝ E = c * (R.ofNorm c).card := by
  let b := stdOrthonormalBasis ℝ E
  have h1 : ∑ i, R.moment c (b i) (b i) = c' * Module.finrank ℝ E := by
    simp only [h, real_inner_self_eq_norm_sq, b.norm_eq_one]
    simp [mul_comm]
  rw [← h1]
  simp only [moment]
  rw [sum_comm, mul_comm c, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_ofNorm] at hi
  rw [← hi, ← b.sum_inner_mul_inner (R.x i) (R.x i)]
  exact sum_congr rfl fun j _ => by rw [real_inner_comm (R.x i)]

/-! ### Counting the roots by their products with one root -/

omit [Fintype ι] in
lemma n_sq_le {i j : ι} (h : ⟪R.x i, R.x i⟫ ≤ ⟪R.x j, R.x j⟫) : R.n i j ^ 2 ≤ 4 := by
  have h1 := R.n_mul i j
  have h2 := real_inner_mul_inner_self_le (R.x i) (R.x j)
  have h3 := R.norm_pos j
  have h4 : ((R.n i j : ℝ) ^ 2) * ⟪R.x j, R.x j⟫ ^ 2 ≤ 4 * ⟪R.x j, R.x j⟫ ^ 2 := by
    have : ((R.n i j : ℝ) ^ 2) * ⟪R.x j, R.x j⟫ ^ 2 = 4 * (⟪R.x i, R.x j⟫ * ⟪R.x i, R.x j⟫) := by
      linear_combination ((R.n i j : ℝ) * ⟪R.x j, R.x j⟫ + 2 * ⟪R.x i, R.x j⟫) * h1
    rw [this]
    nlinarith
  exact_mod_cast le_of_mul_le_mul_right h4 (by positivity)

omit [Fintype ι] in
lemma eq_of_n {i j : ι} (h : ⟪R.x i, R.x i⟫ ≤ ⟪R.x j, R.x j⟫) (h2 : R.n i j = 2) : i = j := by
  have h1 := R.n_mul i j
  have h3 := R.norm_pos j
  rw [h2] at h1
  push_cast at h1
  have h4 : ⟪R.x i, R.x j⟫ = ⟪R.x j, R.x j⟫ := by linarith
  refine R.eq_of_inner (le_antisymm h ?_) h4
  have h5 := real_inner_mul_inner_self_le (R.x i) (R.x j)
  rw [h4] at h5
  exact le_of_mul_le_mul_right h5 h3

/-- The number of roots `β` of squared length `c` with `2⟪β,α⟫/⟪α,α⟫ = z`. -/
noncomputable def cnt (c : ℝ) (j : ι) (z : ℤ) : ℕ := ((R.ofNorm c).filter fun i => R.n i j = z).card

lemma cnt_neg (c : ℝ) (j : ι) (z : ℤ) : R.cnt c j (-z) = R.cnt c j z := by
  refine card_bij' (fun i _ => R.neg i) (fun i _ => R.neg i) ?_ ?_ (fun i _ => R.neg_neg i)
    fun i _ => R.neg_neg i <;>
  · intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨R.neg_mem hi.1, by rw [n_neg_left]; omega⟩

/-- A sum over the roots of squared length `c`, for `c` at most the squared length of `x j`, of an
even function of `2⟪β,x j⟫/⟪x j,x j⟫` that vanishes at 0. -/
lemma sum_even {c : ℝ} {j : ι} (hc : c ≤ ⟪R.x j, R.x j⟫) (f : ℤ → ℝ) (h0 : f 0 = 0)
    (hf : ∀ z, f (-z) = f z) :
    ∑ i ∈ R.ofNorm c, f (R.n i j) = 2 * R.cnt c j 2 * f 2 + 2 * R.cnt c j 1 * f 1 := by
  have h : ∀ i ∈ R.ofNorm c, R.n i j ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := fun i hi => by
    rw [mem_ofNorm] at hi
    have := R.n_sq_le (hi.trans_le hc)
    have h1 : -2 ≤ R.n i j := by nlinarith
    have h2 : R.n i j ≤ 2 := by nlinarith
    generalize R.n i j = m at h1 h2
    interval_cases m <;> decide
  rw [← sum_fiberwise_of_maps_to h]
  have h1 : ∀ z : ℤ, ∑ i ∈ (R.ofNorm c).filter (fun i => R.n i j = z), f (R.n i j) =
      R.cnt c j z * f z := fun z => by
    rw [cnt, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  simp only [h1]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton, cnt_neg R c j 2, cnt_neg R c j 1, hf, hf, h0]
  ring

lemma cnt_two_self {j : ι} : R.cnt ⟪R.x j, R.x j⟫ j 2 = 1 := by
  rw [cnt, card_eq_one]
  refine ⟨j, ?_⟩
  ext i
  rw [mem_filter, mem_singleton, mem_ofNorm]
  refine ⟨fun h => R.eq_of_n h.1.le h.2, ?_⟩
  rintro rfl
  exact ⟨rfl, R.n_self i⟩

lemma cnt_two_of_lt {c : ℝ} {j : ι} (hc : c < ⟪R.x j, R.x j⟫) : R.cnt c j 2 = 0 := by
  rw [cnt, card_eq_zero, filter_eq_empty_iff]
  intro i hi h
  rw [mem_ofNorm] at hi
  have := R.eq_of_n (hi.trans_le hc.le) h
  rw [this] at hi
  exact hc.ne' hi

/-- The roots `β` with `⟪β,α⟫ = 1`, for a root `α` of squared length 2, come in pairs `β`, `α - β`:
half of them, together with `α`, span all of them. -/
lemma exists_half_cnt (c : ℝ) {j : ι} (hj : ⟪R.x j, R.x j⟫ = 2) :
    ∃ T : Finset ι, 2 * T.card = R.cnt c j 1 ∧
      ∀ i ∈ R.ofNorm c, R.n i j = 1 → i ∈ T ∨ ∃ i' ∈ T, R.x i = R.x j - R.x i' := by
  have hx : ∀ i, R.n i j = 1 → R.x (R.neg (R.s j i)) = R.x j - R.x i := fun i h => by
    rw [x_neg, x_s, h]; push_cast; module
  have hn : ∀ i, R.n i j = 1 → R.n (R.neg (R.s j i)) j = 1 := fun i h => by
    have h1 := R.inner_eq (i := R.neg (R.s j i)) hj
    rw [hx i h, inner_sub_left, hj, R.inner_eq hj, h] at h1
    have : (R.n (R.neg (R.s j i)) j : ℝ) = 1 := by rw [← h1]; norm_num
    exact_mod_cast this
  obtain ⟨T, -, h1, h2⟩ := exists_half ((R.ofNorm c).filter fun i => R.n i j = 1)
    (fun i => R.neg (R.s j i))
    (fun i hi => by
      rw [mem_filter] at hi ⊢
      exact ⟨R.neg_mem (R.s_mem j hi.1), hn i hi.2⟩)
    (fun i hi => by
      rw [mem_filter] at hi
      exact R.inj (by rw [hx _ (hn i hi.2), hx i hi.2]; module))
    (fun i hi h => by
      rw [mem_filter] at hi
      have h3 := hx i hi.2
      have h4 := R.inner_eq (i := i) hj
      have h5 := R.norm_eq i
      have h6 : ⟪R.x (R.neg (R.s j i)), R.x i⟫ = ⟪R.x j - R.x i, R.x i⟫ := by rw [h3]
      rw [h, inner_sub_left, real_inner_comm (R.x i) (R.x j), h4, hi.2] at h6
      push_cast at h6
      rcases h5 with h5 | h5 <;> rw [h5] at h6 <;> norm_num at h6)
  refine ⟨T, h1, fun i hi hi' => (h2 i (mem_filter.2 ⟨hi, hi'⟩)).imp id fun h => ⟨_, h, ?_⟩⟩
  rw [hx i hi']
  module

/-! ### The number of roots -/

omit [Fintype ι] in
/-- The roots that are not orthogonal to a given root span. -/
lemma span_not_orthogonal (j : ι) :
    Submodule.span ℝ (R.x '' {i | ⟪R.x i, R.x j⟫ ≠ 0}) = ⊤ := by
  set U := Submodule.span ℝ (R.x '' {i | ⟪R.x i, R.x j⟫ ≠ 0}) with hU
  have key : ∀ g, R.x g ∉ U → ∀ i, ⟪R.x i, R.x j⟫ ≠ 0 → ⟪R.x i, R.x g⟫ = 0 := by
    intro g hg i hi
    by_contra h
    have hgj : ⟪R.x g, R.x j⟫ = 0 := by
      by_contra h'
      exact hg (Submodule.subset_span ⟨g, h', rfl⟩)
    have hi' : R.x i ∈ U := Submodule.subset_span ⟨i, hi, rfl⟩
    have hs : R.x (R.s g i) ∈ U := by
      refine Submodule.subset_span ⟨_, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, x_s, inner_sub_left, real_inner_smul_left, hgj, mul_zero, sub_zero]
      exact hi
    have hn : (R.n i g : ℝ) ≠ 0 := fun h0 => by
      have := R.n_mul i g
      rw [h0, zero_mul] at this
      exact h (by linarith)
    have h1 : (R.n i g : ℝ) • R.x g ∈ U := by
      have := U.sub_mem hi' hs
      rwa [x_s, sub_sub_cancel] at this
    exact hg ((U.smul_mem_iff hn).1 h1)
  have h := R.irred {i | R.x i ∈ U} ⟨j, Submodule.subset_span ⟨j, (R.norm_pos j).ne', rfl⟩⟩
    fun i hi g hg => by
      have hle : U ≤ (ℝ ∙ R.x g)ᗮ := by
        rw [hU, Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact key g hg i hi
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hi)
  rw [eq_top_iff, ← R.span_eq_top, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have : i ∈ {i | R.x i ∈ U} := by rw [h]; trivial
  exact this

variable [FiniteDimensional ℝ E]

include R in
omit [Fintype ι] in
lemma finrank_pos : 0 < Module.finrank ℝ E := by
  obtain ⟨j, -⟩ := R.exists_long
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, R.x_ne_zero j⟩

/-- For a root `α` of squared length 2 let `2p` and `2q` be the numbers of roots `β` of squared
length 2 and 1 with `⟪β,α⟫ = 1`. Then there are `r (2 + p)` roots of squared length 2 and `2 r q`
roots of squared length 1, and `r ≤ 1 + p + q`. -/
theorem exists_counts : ∃ p q : ℕ,
    (∀ j, ⟪R.x j, R.x j⟫ = 2 → R.cnt 2 j 1 = 2 * p ∧ R.cnt 1 j 1 = 2 * q) ∧
    (R.ofNorm 2).card = Module.finrank ℝ E * (2 + p) ∧
    (R.ofNorm 1).card = 2 * Module.finrank ℝ E * q ∧
    Module.finrank ℝ E ≤ 1 + p + q := by
  obtain ⟨cL, hL⟩ := R.exists_moment 2
  obtain ⟨cS, hS⟩ := R.exists_moment 1
  have hL' := R.moment_const hL
  have hS' := R.moment_const hS
  have eL : ∀ j, ⟪R.x j, R.x j⟫ = 2 → cL = 4 + R.cnt 2 j 1 := fun j hj => by
    have h := hL (R.x j) (R.x j)
    have h1 := R.sum_even (c := 2) hj.ge (fun z => (z : ℝ) ^ 2) (by simp) (by simp)
    have h2 : R.cnt 2 j 2 = 1 := by rw [← hj]; exact R.cnt_two_self
    rw [moment, hj, sum_congr rfl fun i _ => by rw [R.inner_eq hj, ← sq], h1, h2] at h
    push_cast at h
    linarith
  have eS : ∀ j, ⟪R.x j, R.x j⟫ = 2 → cS = R.cnt 1 j 1 := fun j hj => by
    have h := hS (R.x j) (R.x j)
    have h1 := R.sum_even (c := 1) (by rw [hj]; norm_num) (fun z => (z : ℝ) ^ 2)
      (j := j) (by simp) (by simp)
    have h2 : R.cnt 1 j 2 = 0 := R.cnt_two_of_lt (by rw [hj]; norm_num)
    rw [moment, hj, sum_congr rfl fun i _ => by rw [R.inner_eq hj, ← sq], h1, h2] at h
    push_cast at h
    linarith
  obtain ⟨j, hj⟩ := R.exists_long
  obtain ⟨T, hT, hT'⟩ := R.exists_half_cnt 2 hj
  obtain ⟨T', hU, hU'⟩ := R.exists_half_cnt 1 hj
  refine ⟨T.card, T'.card, fun j' hj' => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h := (eL j' hj').symm.trans (eL j hj)
    rw [← hT] at h
    exact_mod_cast add_left_cancel h
  · have h := (eS j' hj').symm.trans (eS j hj)
    rw [← hU] at h
    exact_mod_cast h
  · rw [eL j hj, ← hT] at hL'
    push_cast at hL'
    have : ((R.ofNorm 2).card : ℝ) = Module.finrank ℝ E * (2 + T.card) := by linarith
    exact_mod_cast this
  · rw [eS j hj, ← hU] at hS'
    push_cast at hS'
    have : ((R.ofNorm 1).card : ℝ) = 2 * Module.finrank ℝ E * T'.card := by linarith
    exact_mod_cast this
  · classical
    let F : Finset E := insert (R.x j) ((T ∪ T').image R.x)
    have hF : Submodule.span ℝ (F : Set E) = ⊤ := by
      rw [eq_top_iff, ← R.span_not_orthogonal j, Submodule.span_le]
      have hjF : R.x j ∈ Submodule.span ℝ (F : Set E) :=
        Submodule.subset_span (mem_coe.2 (mem_insert_self _ _))
      have hTF : ∀ i ∈ T ∪ T', R.x i ∈ Submodule.span ℝ (F : Set E) := fun i hi =>
        Submodule.subset_span (mem_coe.2 (mem_insert_of_mem (mem_image_of_mem _ hi)))
      have h1 : ∀ i, R.n i j = 1 → R.x i ∈ Submodule.span ℝ (F : Set E) := fun i hi => by
        rcases R.norm_eq i with h | h
        · rcases hU' i (R.mem_ofNorm.2 h) hi with h' | ⟨i', h', h''⟩
          · exact hTF i (mem_union_right _ h')
          · rw [h'']
            exact Submodule.sub_mem _ hjF (hTF i' (mem_union_right _ h'))
        · rcases hT' i (R.mem_ofNorm.2 h) hi with h' | ⟨i', h', h''⟩
          · exact hTF i (mem_union_left _ h')
          · rw [h'']
            exact Submodule.sub_mem _ hjF (hTF i' (mem_union_left _ h'))
      have hle : ∀ i, ⟪R.x i, R.x i⟫ ≤ ⟪R.x j, R.x j⟫ := fun i => by
        rw [hj]; rcases R.norm_eq i with h | h <;> rw [h]
        norm_num
      have h2 : ∀ i, 0 < R.n i j → R.x i ∈ Submodule.span ℝ (F : Set E) := fun i hi => by
        have h3 := R.n_sq_le (hle i)
        have h4 : R.n i j ≤ 2 := by nlinarith
        obtain h5 | h5 : R.n i j = 1 ∨ R.n i j = 2 := by omega
        · exact h1 i h5
        · rw [R.eq_of_n (hle i) h5]; exact hjF
      rintro _ ⟨i, hi, rfl⟩
      rw [Set.mem_ofPred_eq, R.inner_eq hj] at hi
      have hi' : R.n i j ≠ 0 := by exact_mod_cast hi
      rcases lt_or_gt_of_ne hi' with h | h
      · have := h2 (R.neg i) (by rw [n_neg_left]; omega)
        rw [x_neg] at this
        exact (Submodule.neg_mem_iff _).1 this
      · exact h2 i h
    have h1 : Module.finrank ℝ E ≤ F.card := by
      rw [← finrank_top ℝ E, ← hF]
      exact finrank_span_finset_le_card F
    have h2 : F.card ≤ (T.card + T'.card) + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (card_union_le _ _)) 1)
    omega

/-- The bounds from the fourth moments. -/
theorem card_le : ((R.ofNorm 2).card : ℤ) * (10 - Module.finrank ℝ E) ≤
      6 * Module.finrank ℝ E * (Module.finrank ℝ E + 2) ∧
    ((R.ofNorm 1).card : ℤ) * (10 - Module.finrank ℝ E) ≤
      6 * Module.finrank ℝ E * (Module.finrank ℝ E + 2) := by
  have hr : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast R.finrank_pos
  set r : ℝ := (Module.finrank ℝ E : ℝ) with hrdef
  have sub : ∀ (c t : ℝ), 0 ≤ (∑ a ∈ R.ofNorm c, ∑ b ∈ R.ofNorm c, ⟪R.x b, R.x a⟫ ^ 4) -
      6 * t * (c ^ 2 * (R.ofNorm c).card) + t ^ 2 * (3 * r ^ 2 + 6 * r) := by
    intro c t
    have h := fourth_moment (fun i : R.ofNorm c => R.x i) t
    have h1 : ∑ a : R.ofNorm c, ⟪R.x a, R.x a⟫ ^ 2 = c ^ 2 * (R.ofNorm c).card := by
      rw [sum_congr rfl fun a _ => by rw [R.mem_ofNorm.1 a.2], sum_const, nsmul_eq_mul, mul_comm]
      simp
    have h2 : ∑ a : R.ofNorm c, ∑ b : R.ofNorm c, ⟪R.x a, R.x b⟫ ^ 4 =
        ∑ a ∈ R.ofNorm c, ∑ b ∈ R.ofNorm c, ⟪R.x b, R.x a⟫ ^ 4 := by
      rw [← sum_coe_sort (R.ofNorm c) fun a => ∑ b ∈ R.ofNorm c, ⟪R.x b, R.x a⟫ ^ 4]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_coe_sort (R.ofNorm c) fun b => ⟪R.x b, R.x a⟫ ^ 4]
      exact sum_congr rfl fun b _ => by rw [real_inner_comm]
    rwa [h1, h2] at h
  constructor
  · obtain ⟨cL, hL⟩ := R.exists_moment 2
    have hL' := R.moment_const hL
    have h : ∀ j ∈ R.ofNorm 2, ∑ i ∈ R.ofNorm 2, ⟪R.x i, R.x j⟫ ^ 4 = 24 + 2 * cL := by
      intro j hj
      rw [mem_ofNorm] at hj
      have h := hL (R.x j) (R.x j)
      have h1 := R.sum_even (c := 2) hj.ge (fun z => (z : ℝ) ^ 2) (by simp) (by simp)
      have h2 := R.sum_even (c := 2) hj.ge (fun z => (z : ℝ) ^ 4) (by simp)
        (fun z => by push_cast; ring)
      have h3 : R.cnt 2 j 2 = 1 := by rw [← hj]; exact R.cnt_two_self
      rw [moment, hj, sum_congr rfl fun i _ => by rw [R.inner_eq hj, ← sq], h1, h3] at h
      rw [sum_congr rfl fun i _ => by rw [R.inner_eq hj], h2, h3]
      push_cast at h ⊢
      linarith
    set N : ℝ := ((R.ofNorm 2).card : ℝ) with hN
    have h4 := sub 2 (4 * N / (r ^ 2 + 2 * r))
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul, ← hN] at h4
    have hcL : cL = 2 * N / r := by rw [eq_div_iff hr.ne']; exact hL'
    have h5 : 0 ≤ N * (6 * r * (r + 2) - N * (10 - r)) := by
      rw [hcL] at h4
      have h6 : N * (24 + 2 * (2 * N / r)) - 6 * (4 * N / (r ^ 2 + 2 * r)) * (2 ^ 2 * N) +
          (4 * N / (r ^ 2 + 2 * r)) ^ 2 * (3 * r ^ 2 + 6 * r) =
          N * (6 * r * (r + 2) - N * (10 - r)) * (4 / (r * (r + 2))) := by
        field_simp
        ring
      rw [h6] at h4
      exact nonneg_of_mul_nonneg_left h4 (by positivity)
    have h7 : N * (10 - r) ≤ 6 * r * (r + 2) := by
      rcases (Nat.cast_nonneg (α := ℝ) (R.ofNorm 2).card).eq_or_lt with h0 | h0
      · rw [← hN] at h0
        rw [← h0, zero_mul]; positivity
      · linarith [nonneg_of_mul_nonneg_right h5 h0]
    rw [hN, hrdef] at h7
    exact_mod_cast h7
  · obtain ⟨cS, hS⟩ := R.exists_moment 1
    have hS' := R.moment_const hS
    have h : ∀ j ∈ R.ofNorm 1, ∑ i ∈ R.ofNorm 1, ⟪R.x i, R.x j⟫ ^ 4 = 3 / 2 + cS / 4 := by
      intro j hj
      rw [mem_ofNorm] at hj
      have h := hS (R.x j) (R.x j)
      have h1 := R.sum_even (c := 1) hj.ge (fun z => ((z : ℝ) / 2) ^ 2) (by simp)
        (fun z => by push_cast; ring)
      have h2 := R.sum_even (c := 1) hj.ge (fun z => ((z : ℝ) / 2) ^ 4) (by simp)
        (fun z => by push_cast; ring)
      have h3 : R.cnt 1 j 2 = 1 := by rw [← hj]; exact R.cnt_two_self
      rw [moment, hj, sum_congr rfl fun i _ => by rw [R.inner_eq' hj, ← sq], h1, h3] at h
      rw [sum_congr rfl fun i _ => by rw [R.inner_eq' hj], h2, h3]
      push_cast at h ⊢
      linarith
    set N : ℝ := ((R.ofNorm 1).card : ℝ) with hN
    have h4 := sub 1 (N / (r ^ 2 + 2 * r))
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul, ← hN] at h4
    have hcS : cS = N / r := by rw [eq_div_iff hr.ne', ← one_mul N]; exact hS'
    have h5 : 0 ≤ N * (6 * r * (r + 2) - N * (10 - r)) := by
      rw [hcS] at h4
      have h6 : N * (3 / 2 + N / r / 4) - 6 * (N / (r ^ 2 + 2 * r)) * (1 ^ 2 * N) +
          (N / (r ^ 2 + 2 * r)) ^ 2 * (3 * r ^ 2 + 6 * r) =
          N * (6 * r * (r + 2) - N * (10 - r)) * (1 / (4 * (r * (r + 2)))) := by
        field_simp
        ring
      rw [h6] at h4
      exact nonneg_of_mul_nonneg_left h4 (by positivity)
    have h7 : N * (10 - r) ≤ 6 * r * (r + 2) := by
      rcases (Nat.cast_nonneg (α := ℝ) (R.ofNorm 1).card).eq_or_lt with h0 | h0
      · rw [← hN] at h0
        rw [← h0, zero_mul]; positivity
      · linarith [nonneg_of_mul_nonneg_right h5 h0]
    rw [hN, hrdef] at h7
    exact_mod_cast h7

include R in
omit [FiniteDimensional ℝ E] in
/-- The number of roots is even. -/
lemma even_card : ∃ m, 2 * m = Fintype.card ι := by
  obtain ⟨T, -, h, -⟩ := exists_half (univ : Finset ι) R.neg (fun _ _ => mem_univ _)
    (fun i _ => R.neg_neg i) fun i _ => R.neg_ne i
  exact ⟨T.card, h⟩

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- The arithmetic of the root count. -/
lemma arith {r p q m NL NS : ℕ} (hr : 0 < r) (hm : 2 * m = NL + NS)
    (h1 : NL = r * (2 + p)) (h2 : NS = 2 * r * q)
    (h3 : r ≤ 1 + p + q) (h4 : (NL : ℤ) * (10 - r) ≤ 6 * r * (r + 2))
    (h5 : (NS : ℤ) * (10 - r) ≤ 6 * r * (r + 2)) (h : 49 ≤ r + (NL + NS))
    (h' : r + (NL + NS) ≤ 52) :
    r = 4 ∧ p = 4 ∧ q = 3 := by
  have h6 : r + (NL + NS) = r * (3 + p + 2 * q) := by rw [h1, h2]; ring
  have h7 : r ≤ 7 := by
    by_contra hc
    push Not at hc
    have : 8 * (3 + p + 2 * q) ≤ r * (3 + p + 2 * q) := Nat.mul_le_mul_right _ hc
    omega
  subst h1 h2
  push_cast at h4 h5
  interval_cases r <;> omega

end RootSet

/-- The root count: an irreducible root system of rank `r` with `N` roots that is not of type `G₂`
does not have `r + N` equal to 49, 50 or 51, and if `r + N = 52`, then `r = 4` and there are 24
roots of each length. For a root `α` of squared length 2 there are then 8 roots `β` of squared
length 2 and 6 roots `β` of squared length 1 with `⟪β,α⟫ = 1`. -/
theorem RootSet.count {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : RootSet ι E)
    [Fintype ι] [FiniteDimensional ℝ E] (h : 49 ≤ Module.finrank ℝ E + Fintype.card ι)
    (h' : Module.finrank ℝ E + Fintype.card ι ≤ 52) :
    Module.finrank ℝ E = 4 ∧ (R.ofNorm 2).card = 24 ∧ (R.ofNorm 1).card = 24 ∧
      (∀ j, ⟪R.x j, R.x j⟫ = 2 → R.cnt 2 j 1 = 8 ∧ R.cnt 1 j 1 = 6) := by
  obtain ⟨p, q, h0, h1, h2, h3⟩ := R.exists_counts
  obtain ⟨m, hm⟩ := R.even_card
  rw [← R.card_add_card] at h h' hm
  obtain ⟨h4, rfl, rfl⟩ := arith R.finrank_pos hm h1 h2 h3 R.card_le.1 R.card_le.2 h h'
  rw [h4] at h1 h2
  exact ⟨h4, h1, h2, h0⟩

end F4Rigidity
