/-
"Reading the Residual", Section 4.3, last point: every matrix of the odd sector is a sum of at most
`min(m(m-1)/2, n(n-1)/2)` products `A ⊗ B` of antisymmetric matrices, and some need that many.

The entries with rows `(i, k)` and columns `(j, l)` are read as a table with a row for every pair
`i < j` and a column for every pair `k < l`. A sum of `r` products has a table of rank at most `r`,
and there is an odd matrix whose table contains the identity matrix of the largest possible size.
-/
import ReadingTheResidual.Parity
import Mathlib.LinearAlgebra.Matrix.Rank

namespace ReadingTheResidual

open Matrix
open scoped Kronecker

section Pairs

variable (ι : Type*) [LinearOrder ι]

/-- The pairs `i < j`. -/
abbrev Pairs : Type _ := {p : ι × ι // p.1 < p.2}

variable {ι}

/-- The antisymmetric matrix with entry `1` at `(i, j)` and `-1` at `(j, i)`. -/
def skewUnit (p : Pairs ι) : Matrix ι ι ℝ := single p.1.1 p.1.2 1 - single p.1.2 p.1.1 1

lemma skewUnit_transpose (p : Pairs ι) : (skewUnit p)ᵀ = -skewUnit p := by
  simp [skewUnit]

lemma skewUnit_apply_pair (p q : Pairs ι) :
    skewUnit p q.1.1 q.1.2 = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, hp⟩ := p
  obtain ⟨⟨k, l⟩, hq⟩ := q
  simp only at hp hq
  have h : ¬ (j = k ∧ i = l) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hp hq
  simp only [skewUnit, Matrix.sub_apply, single_apply, Subtype.mk.injEq, Prod.mk.injEq, h,
    ite_false, sub_zero]

/-- The number of pairs is `m(m-1)/2`. -/
lemma card_pairs [Fintype ι] : Fintype.card (Pairs ι) = (Fintype.card ι).choose 2 := by
  classical
  rw [← Sym2.card_subtype_not_diag]
  refine Fintype.card_of_bijective (f := fun p : Pairs ι =>
    (⟨s(p.1.1, p.1.2), by simpa using p.2.ne⟩ : {a : Sym2 ι // ¬ a.IsDiag})) ⟨?_, ?_⟩
  · rintro ⟨⟨i, j⟩, hp⟩ ⟨⟨k, l⟩, hq⟩ h
    simp only [Subtype.mk.injEq, Sym2.eq_iff] at h
    simp only at hp hq
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp (lt_asymm hq)
  · rintro ⟨a, ha⟩
    induction a with
    | _ i j =>
      have h : i ≠ j := by simpa using ha
      rcases h.lt_or_gt with h | h
      · exact ⟨⟨(i, j), h⟩, rfl⟩
      · exact ⟨⟨(j, i), h⟩, Subtype.ext Sym2.eq_swap⟩

/-- An antisymmetric function of two indices is a combination of the units. -/
lemma skew_expand [Fintype ι] {G : ι → ι → ℝ} (hG : ∀ i j, G j i = -G i j) (i j : ι) :
    G i j = ∑ p : Pairs ι, skewUnit p i j * G p.1.1 p.1.2 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [Finset.sum_eq_single ⟨(i, j), h⟩]
    · rw [skewUnit_apply_pair ⟨(i, j), h⟩ ⟨(i, j), h⟩]; simp
    · intro q _ hq
      rw [skewUnit_apply_pair q ⟨(i, j), h⟩]; simp [hq]
    · simp
  · subst h
    rw [Finset.sum_eq_zero fun p _ => ?_]
    · linarith [hG i i]
    · have h1 := congrFun (congrFun (skewUnit_transpose p) i) i
      rw [transpose_apply, neg_apply] at h1
      rw [show skewUnit p i i = 0 by linarith, zero_mul]
  · have h2 : ∀ q : Pairs ι, skewUnit q i j = -skewUnit q j i := fun q =>
      congrFun (congrFun (skewUnit_transpose q) j) i
    rw [Finset.sum_eq_single ⟨(j, i), h⟩]
    · rw [h2, skewUnit_apply_pair ⟨(j, i), h⟩ ⟨(j, i), h⟩, hG]; simp
    · intro q _ hq
      rw [h2, skewUnit_apply_pair q ⟨(j, i), h⟩]; simp [hq]
    · simp

end Pairs

variable {m n : Type*}

/-- `M` is a sum of `r` products of antisymmetric matrices. -/
def IsSkewSum (r : ℕ) (M : Matrix (m × n) (m × n) ℝ) : Prop :=
  ∃ (A : Fin r → Matrix m m ℝ) (B : Fin r → Matrix n n ℝ),
    (∀ k, (A k)ᵀ = -A k) ∧ (∀ k, (B k)ᵀ = -B k) ∧ M = ∑ k, A k ⊗ₖ B k

variable [LinearOrder m] [LinearOrder n] [Fintype m] [Fintype n]

/-- Section 4.3: every odd matrix is a sum of `min(m(m-1)/2, n(n-1)/2)` products of antisymmetric
matrices. -/
theorem isSkewSum_of_mem_oddSpan {M : Matrix (m × n) (m × n) ℝ} (hM : M ∈ oddSpan m n) :
    IsSkewSum (min ((Fintype.card m).choose 2) ((Fintype.card n).choose 2)) M := by
  obtain ⟨hs, hp⟩ := mem_oddSpan_iff.1 hM
  have h1 : ∀ i j k l, M (j, k) (i, l) = -M (i, k) (j, l) := fun i j k l =>
    congrFun (congrFun hp (i, k)) (j, l)
  have h2 : ∀ i j k l, M (i, l) (j, k) = -M (i, k) (j, l) := fun i j k l => by
    rw [← h1, hs.apply]
  rcases le_total ((Fintype.card m).choose 2) ((Fintype.card n).choose 2) with h | h
  · rw [min_eq_left h, ← card_pairs]
    set e := (Fintype.equivFin (Pairs m)).symm
    refine ⟨fun x => skewUnit (e x), fun x => Matrix.of fun k l =>
      M ((e x).1.1, k) ((e x).1.2, l), fun x => skewUnit_transpose _, fun x => ?_, ?_⟩
    · ext k l; exact h2 _ _ _ _
    · ext ⟨i, k⟩ ⟨j, l⟩
      rw [e.sum_comp fun p => skewUnit p ⊗ₖ Matrix.of fun k l => M (p.1.1, k) (p.1.2, l),
        Matrix.sum_apply]
      exact skew_expand (G := fun i j => M (i, k) (j, l)) (fun i j => h1 _ _ _ _) i j
  · rw [min_eq_right h, ← card_pairs]
    set e := (Fintype.equivFin (Pairs n)).symm
    refine ⟨fun x => Matrix.of fun i j => M (i, (e x).1.1) (j, (e x).1.2),
      fun x => skewUnit (e x), fun x => ?_, fun x => skewUnit_transpose _, ?_⟩
    · ext i j; exact h1 _ _ _ _
    · ext ⟨i, k⟩ ⟨j, l⟩
      rw [e.sum_comp fun p => (Matrix.of fun i j => M (i, p.1.1) (j, p.1.2)) ⊗ₖ skewUnit p,
        Matrix.sum_apply]
      refine (skew_expand (G := fun k l => M (i, k) (j, l)) (fun k l => h2 _ _ _ _) k l).trans ?_
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _

/-- The table of a matrix on pairs `i < j` and `k < l`. -/
def pairTable (M : Matrix (m × n) (m × n) ℝ) : Matrix (Pairs m) (Pairs n) ℝ :=
  Matrix.of fun p q => M (p.1.1, q.1.1) (p.1.2, q.1.2)

omit [Fintype m] in
lemma rank_pairTable_le [Finite m] {r : ℕ} (A : Fin r → Matrix m m ℝ) (B : Fin r → Matrix n n ℝ) :
    (pairTable (∑ k, A k ⊗ₖ B k)).rank ≤ r := by
  have h : pairTable (∑ k, A k ⊗ₖ B k) =
      (Matrix.of fun (p : Pairs m) (k : Fin r) => A k p.1.1 p.1.2) *
        Matrix.of fun (k : Fin r) (q : Pairs n) => B k q.1.1 q.1.2 := by
    ext p q
    simp [pairTable, Matrix.sum_apply, Matrix.mul_apply]
  rw [h]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
  rw [Fintype.card_fin]

/-- Section 4.3: some odd matrix is not a sum of fewer than `min(m(m-1)/2, n(n-1)/2)` Kronecker
products, whatever the factors. -/
theorem exists_odd_many_terms : ∃ M ∈ oddSpan m n, ∀ (r : ℕ) (A : Fin r → Matrix m m ℝ)
    (B : Fin r → Matrix n n ℝ), M = ∑ k, A k ⊗ₖ B k →
      min ((Fintype.card m).choose 2) ((Fintype.card n).choose 2) ≤ r := by
  set s := min ((Fintype.card m).choose 2) ((Fintype.card n).choose 2) with hs
  obtain ⟨f⟩ : Nonempty (Fin s ↪ Pairs m) :=
    Function.Embedding.nonempty_of_card_le (by simp [card_pairs, hs])
  obtain ⟨g⟩ : Nonempty (Fin s ↪ Pairs n) :=
    Function.Embedding.nonempty_of_card_le (by simp [card_pairs, hs])
  refine ⟨∑ k, skewUnit (f k) ⊗ₖ skewUnit (g k), Submodule.sum_mem _ fun k _ =>
    Submodule.subset_span ⟨_, _, skewUnit_transpose _, skewUnit_transpose _, rfl⟩,
    fun r A B h => ?_⟩
  have h1 := rank_pairTable_le A B
  rw [← h] at h1
  have h2 : (pairTable (∑ k, skewUnit (f k) ⊗ₖ skewUnit (g k))).submatrix f g = 1 := by
    ext a b
    simp only [submatrix_apply, pairTable, of_apply, Matrix.sum_apply, kroneckerMap_apply,
      skewUnit_apply_pair, f.injective.eq_iff, g.injective.eq_iff, one_apply]
    simp [eq_comm]
  have h3 := rank_submatrix_le (pairTable (∑ k, skewUnit (f k) ⊗ₖ skewUnit (g k))) f g
  rw [h2, rank_one, Fintype.card_fin] at h3
  exact h3.trans h1

end ReadingTheResidual
