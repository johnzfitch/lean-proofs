/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6: the derivation rule for the part `(3, 6)` of the derivations of `J`, first half.

The action of a triple `S` of symmetric matrices on `J = H₃(ℂ) ⊕ M₃(ℂ)` consists of three maps
`mM S`, `mY S` and `mN S`. The rule `D(x²) = 2 x (D x)` splits into five polynomial identities for
complex matrices, by the degrees in the two parts of `x`. They are checked entry by entry.
-/
import AlbertPairChannels.CopyDer

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate

lemma hf_add_right (m a b : M3) : hf m (a + b) = hf m a + hf m b := by
  rw [hf, hf, hf, conjTranspose_add, mul_add, add_mul, ← hat_add]; congr 1; abel

lemma sum_single (S : Fin 3 → M3) :
    S = Pi.single 0 (S 0) + Pi.single 1 (S 1) + Pi.single 2 (S 2) := by
  funext j; fin_cases j <;> simp

/-- The hermitian matrix `v w* + w v*` of two vectors. -/
def outer (v w : Fin 3 → ℂ) : M3 := Matrix.of fun i j => v i * conj (w j) + w i * conj (v j)

set_option maxHeartbeats 1000000 in
-- the entries are polynomials with many terms
lemma ym_vec {y T : M3} (hy : y.IsHermitian) (hT : T ∈ Sym3) (v : Fin 3 → ℂ) :
    T * skw (fun k => conj ((hat y *ᵥ v) k)) + (T * skw (fun k => conj ((hat y *ᵥ v) k)))ᴴ =
      y * (T * skw fun k => conj (v k)) + y * (T * skw fun k => conj (v k))ᴴ +
      ((T * skw fun k => conj (v k)) * y + (T * skw fun k => conj (v k))ᴴ * y) -
      hat (outer v (axv (T * yᵀ))) := by
  obtain ⟨a, b, c, u, v', w, rfl⟩ := herm_eq hy
  obtain ⟨s0, s1, s2, s3, s4, s5, rfl⟩ := sym_eq hT
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [skw, axv, hat, outer, Fin.sum_univ_three, Matrix.trace,
      Matrix.mul_apply, mulVec, vecMul, dotProduct, vecHead, vecTail, Matrix.diag_apply] <;> ring

set_option maxHeartbeats 1000000 in
-- the entries are polynomials with many terms
lemma mm_single {T : M3} (hT : T ∈ Sym3) (m : M3) (j : Fin 3) :
    mY (Pi.single j T) (ccof m) = -hf m (mN (Pi.single j T) m) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, rfl⟩ := sym_eq hT
  rw [ccof, adjugate_fin_three]
  fin_cases j <;> ext i l <;>
  fin_cases i <;> fin_cases l <;>
    simp [mY, mQ, mN, hf, skw, axv, hat, cj, Fin.sum_univ_three, Matrix.trace,
      Matrix.mul_apply] <;> ring

variable {S : Fin 3 → M3} (hS : ∀ l, S l ∈ Sym3)
include hS

lemma mact_ym {y : M3} (hy : y.IsHermitian) (m : M3) :
    mY S (hat y * m) = y * mY S m + mY S m * y + hf m (mM S y) := by
  have h : ∀ m : M3, mQ S m = ∑ l, S l * skw fun k => conj (m k l) := fun m => rfl
  have h1 : hf m (mM S y) = ∑ l, hat (outer (fun k => m k l) (axv (S l * yᵀ))) := by
    have h2 : ∀ f : Fin 3 → M3, ∑ l, hat (f l) = hat (∑ l, f l) := fun f => by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, hat_add, hat_add]
    rw [h2, hf]
    congr 1
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_three, mM, outer]; ring
  rw [mY, mY, h1, h, h, conjTranspose_sum, conjTranspose_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h3 := ym_vec hy (hS l) fun k => m k l
  have h4 : ∀ k, (hat y *ᵥ fun k => m k l) k = (hat y * m) k l := fun k => rfl
  simp only [h4] at h3
  rw [h3]
  simp only [mul_neg, neg_mul, mul_add, add_mul]
  abel

lemma mact_mm (m : M3) : mY S (ccof m) = -hf m (mN S m) := by
  rw [sum_single S]
  simp only [mY_add_left, mN_add_left, hf_add_right, mm_single (hS _)]
  abel

end AlbertPairChannels
