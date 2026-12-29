/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6: the derivation rule for the part `(3, 6)` of the derivations of `J`, second half.
The two identities of this file involve the cofactor matrix; they are checked entry by entry.
-/
import AlbertPairChannels.CopyDerRule

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate

variable {S : Fin 3 → M3} (hS : ∀ l, S l ∈ Sym3)
include hS

set_option maxHeartbeats 1000000 in
-- the entries are polynomials with many terms
lemma mact_my {y : M3} (hy : y.IsHermitian) (m : M3) :
    mN S (hat y * m) = hat y * mN S m - ccof2 m (mM S y) := by
  obtain ⟨a, b, c, u, v, w, rfl⟩ := herm_eq hy
  obtain ⟨s0, s1, s2, s3, s4, s5, h0⟩ := sym_eq (hS 0)
  obtain ⟨p0, p1, p2, p3, p4, p5, h1⟩ := sym_eq (hS 1)
  obtain ⟨q0, q1, q2, q3, q4, q5, h2⟩ := sym_eq (hS 2)
  rw [ccof2, ccof, ccof, ccof, adjugate_fin_three, adjugate_fin_three, adjugate_fin_three]
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [mN, mM, h0, h1, h2, axv, hat, cj, Fin.sum_univ_three, Matrix.trace, Matrix.mul_apply,
      Matrix.one_apply] <;> ring

set_option maxHeartbeats 1000000 in
-- the entries are polynomials with many terms
lemma mact_mm' (m : M3) :
    mM S (hat (m * mᴴ)) - mN S (ccof m) = hat (mY S m) * m - ccof2 m (mN S m) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, h0⟩ := sym_eq (hS 0)
  obtain ⟨p0, p1, p2, p3, p4, p5, h1⟩ := sym_eq (hS 1)
  obtain ⟨q0, q1, q2, q3, q4, q5, h2⟩ := sym_eq (hS 2)
  rw [ccof2, ccof, ccof, ccof, adjugate_fin_three, adjugate_fin_three, adjugate_fin_three]
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [mY, mQ, mN, mM, skw, h0, h1, h2, axv, hat, cj, Fin.sum_univ_three, Matrix.trace,
      Matrix.mul_apply, Matrix.one_apply] <;> ring

omit hS in
lemma mY_neg (m : M3) : mY S (-m) = -mY S m := by
  have h := mY_smul S m (-1)
  rwa [neg_one_smul, neg_one_smul] at h

omit hS in
lemma mN_neg (m : M3) : mN S (-m) = -mN S m := by
  have h := mN_smul S m (-1)
  rwa [neg_one_smul, neg_one_smul] at h

/-- The triples of symmetric matrices act by derivations. -/
theorem mactL_mem : mactL S ∈ DerJ := by
  refine mem_DerJ_of_coord (A := fun _ m => mY S m) (B := fun y m => mM S y + mN S m)
    (fun y m _ => mY_herm S m) (fun y m hy => mactL_coord S hy m) (fun y m hy => ?_)
    fun y m hy => ?_
  · rw [sqM_eq, sub_eq_add_neg, mY_add, mY_neg, mact_ym hS hy, mact_mm hS, hf_add_right]
    abel
  · have h1 := mact_mm' hS m
    rw [sqY_eq, sqM_eq, mM_add, sub_eq_add_neg, mN_add, mN_neg, mact_yy hS hy, mact_my hS hy,
      ccof2_add_right, mul_add]
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]; abel

end AlbertPairChannels
