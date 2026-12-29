/-
"The Weight-Four Datum", Section 2.1: the eight unit octonions, their multiplication table and
their orthonormality. The table is the one used in `Table.lean`.
-/
import WeightFourDatum.Octonions
import WeightFourDatum.Table
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

namespace WeightFourDatum

noncomputable section

namespace Oct

open Quaternion

/-- An octonion as a pair of quaternions. -/
def mk (a b : ℍ[ℝ]) : Oct := (a, b)

lemma mk_fst (a b : ℍ[ℝ]) : (mk a b).1 = a := rfl
lemma mk_snd (a b : ℍ[ℝ]) : (mk a b).2 = b := rfl
lemma neg_fst (x : Oct) : (-x).1 = -x.1 := rfl
lemma neg_snd (x : Oct) : (-x).2 = -x.2 := rfl

/-- The eight unit octonions. -/
def u : Fin 8 → Oct :=
  ![mk 1 0, mk ⟨0, 1, 0, 0⟩ 0, mk ⟨0, 0, 1, 0⟩ 0, mk ⟨0, 0, 0, 1⟩ 0,
    mk 0 1, mk 0 ⟨0, 1, 0, 0⟩, mk 0 ⟨0, 0, 1, 0⟩, mk 0 ⟨0, 0, 0, 1⟩]

lemma u_mul_u (i j : Fin 8) : u i * u j = (Table.sg i j : ℝ) • u (Table.xr i j) := by
  fin_cases i <;> fin_cases j <;>
    (simp only [u, Table.sg, Table.sgT, Table.xr]
     refine Oct.ext ?_ ?_ <;> ext <;> simp [mk_fst, mk_snd, neg_fst, neg_snd, mul_fst, mul_snd])

lemma star_u (i : Fin 8) : star (u i) = (Table.cs i : ℝ) • u i := by
  fin_cases i <;> (simp only [u, Table.cs]
                   refine Oct.ext ?_ ?_ <;> ext <;>
                     simp [mk_fst, mk_snd, neg_fst, neg_snd, star_fst, star_snd])

lemma inner_u_u (i j : Fin 8) : (inner ℝ (u i) (u j) : ℝ) = if i = j then 1 else 0 := by
  rw [inner_def]
  fin_cases i <;> fin_cases j <;> simp [u, ip, qip, mk_fst, mk_snd]

lemma orthonormal_u : Orthonormal ℝ u := orthonormal_iff_ite.2 inner_u_u

/-- The unit octonions as an orthonormal basis. -/
def uBasis : OrthonormalBasis (Fin 8) ℝ Oct :=
  OrthonormalBasis.mk orthonormal_u (by
    rw [orthonormal_u.linearIndependent.span_eq_top_of_card_eq_finrank (by
      rw [finrank_eq, Fintype.card_fin])])

@[simp] lemma uBasis_apply (i : Fin 8) : uBasis i = u i := by simp [uBasis]

end Oct

end

end WeightFourDatum
