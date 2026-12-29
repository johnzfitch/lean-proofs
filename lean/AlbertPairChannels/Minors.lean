/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Lemma 6.23, (c) ⟺ (d): a real matrix has rank at least `k` exactly if one of its `k × k` minors
is not zero, that is, if the sum of the squares of these minors is not zero.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Real.Basic

namespace AlbertPairChannels

open Finset Matrix

/-- A matrix of rank at least `k` has `k` linearly independent rows. -/
lemma exists_rows {m n : Type*} [Finite m] [Fintype n] (A : Matrix m n ℝ) {k : ℕ}
    (h : k ≤ A.rank) : ∃ I : Finset m, #I = k ∧ LinearIndependent ℝ fun i : I => A i := by
  classical
  obtain ⟨κ, a, ha, h1, h2⟩ := exists_linearIndependent' ℝ (fun i => A i)
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have h3 : k ≤ Fintype.card κ := by
    refine h.trans (le_of_eq ?_)
    rw [rank_eq_finrank_span_row, ← finrank_span_eq_card h2, h1]
    rfl
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset κ)) (n := k)
    (by rwa [card_univ])
  refine ⟨S.map ⟨a, ha⟩, by rw [card_map, hS], ?_⟩
  have h5 : ∀ i : (S.map ⟨a, ha⟩ : Finset m), ∃ s : κ, a s = i := fun i => by
    obtain ⟨s, -, hs⟩ := mem_map.1 i.2
    exact ⟨s, hs⟩
  choose b hb using h5
  have h6 : (fun i : (S.map ⟨a, ha⟩ : Finset m) => A i) = ((fun i => A i) ∘ a) ∘ b :=
    funext fun i => congrArg A (hb i).symm
  rw [h6]
  exact h2.comp b fun i i' h => Subtype.ext (by rw [← hb, ← hb, h])

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The `k × k` minor of a square matrix with the rows `I` and the columns `L`. -/
noncomputable def minorOf (M : Matrix n n ℝ) (k : ℕ) (I L : {I : Finset n // #I = k}) : ℝ :=
  (M.submatrix (I.1.orderEmbOfFin I.2) (L.1.orderEmbOfFin L.2)).det

/-- A matrix has rank at least `k` exactly if one of its `k × k` minors is not zero. -/
theorem le_rank_iff_minor (M : Matrix n n ℝ) (k : ℕ) :
    k ≤ M.rank ↔ ∃ I L, minorOf M k I L ≠ 0 := by
  constructor
  · intro h
    obtain ⟨I, hI, h1⟩ := exists_rows M h
    have h2 : LinearIndependent ℝ fun i : Fin k => M (I.orderEmbOfFin hI i) :=
      h1.comp (fun i => ⟨I.orderEmbOfFin hI i, I.orderEmbOfFin_mem hI i⟩) fun i j h => by
        exact (I.orderEmbOfFin hI).injective (congrArg Subtype.val h)
    have h3 : (M.submatrix (I.orderEmbOfFin hI) id).rank = k := by
      have := LinearIndependent.rank_matrix (M := M.submatrix (I.orderEmbOfFin hI) id) h2
      rwa [Fintype.card_fin] at this
    rw [← rank_transpose] at h3
    obtain ⟨L, hL, h4⟩ := exists_rows (M.submatrix (I.orderEmbOfFin hI) id)ᵀ h3.ge
    refine ⟨⟨I, hI⟩, ⟨L, hL⟩, ?_⟩
    have h5 : LinearIndependent ℝ fun i : Fin k =>
        (M.submatrix (I.orderEmbOfFin hI) (L.orderEmbOfFin hL))ᵀ i :=
      h4.comp (fun i => ⟨L.orderEmbOfFin hL i, L.orderEmbOfFin_mem hL i⟩) fun i j h => by
        exact (L.orderEmbOfFin hL).injective (congrArg Subtype.val h)
    have h6 := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 h5)
    intro h7
    refine h6.ne_zero ?_
    rw [← h7]
    exact det_transpose _
  · rintro ⟨I, L, h⟩
    have h1 := rank_of_det_ne_zero (A := M.submatrix (I.1.orderEmbOfFin I.2)
      (L.1.orderEmbOfFin L.2)) h
    have h2 := eRank_submatrix_le M (I.1.orderEmbOfFin I.2) (L.1.orderEmbOfFin L.2)
    have h3 := ENat.toNat_le_toNat h2 (by
      exact ((eRank_le_card_width M).trans_lt (by simp)).ne)
    rwa [eRank_toNat_eq_rank, eRank_toNat_eq_rank, h1, Fintype.card_fin] at h3

/-- The sum of the squares of the `k × k` minors. -/
noncomputable def minorSum (M : Matrix n n ℝ) (k : ℕ) : ℝ := ∑ I, ∑ L, minorOf M k I L ^ 2

theorem le_rank_iff_minorSum (M : Matrix n n ℝ) (k : ℕ) : k ≤ M.rank ↔ minorSum M k ≠ 0 := by
  rw [le_rank_iff_minor, minorSum, ne_eq,
    sum_eq_zero_iff_of_nonneg fun I _ => sum_nonneg fun L _ => sq_nonneg _]
  constructor
  · rintro ⟨I, L, h⟩ h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun L _ => sq_nonneg _).1 (h1 I (mem_univ I))
      L (mem_univ L)
    exact h (pow_eq_zero_iff two_ne_zero |>.1 h2)
  · intro h
    by_contra h1
    push Not at h1
    exact h fun I _ => sum_eq_zero fun L _ => by rw [h1]; norm_num

end AlbertPairChannels
