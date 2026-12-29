/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition D.1: the saturated sparse Jacobian certificate.

At the sparse witness `(p, q, r)` of Appendix D the block of the Jacobian that belongs to the eleven
words of `p` and to the variables of `p` becomes an integer matrix `satA` of size `11 × 27` when the
four mixed cubic rows are multiplied by `3`. Unimodular matrices `satU`, `satV` with
`U A V = diag(1³, 2⁸)` are given with their inverses, and the products are checked in the kernel.
The cokernel, the index and the rank over fields of characteristic different from `2` follow.
-/
import AlbertPairChannels.Witness
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-! ### The sparse witness -/

/-- The point `p` of the sparse witness. -/
def zps : JZ := ⟨0, 0, -1, ⟨0, 0, 1, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 0, 0, 1, 0⟩, ⟨0, 0, 1, -1, 0, 0, 0, 0⟩⟩

/-- The point `q` of the sparse witness. -/
def zqs : JZ := ⟨0, 0, 0, ⟨0, 1, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 0, -1⟩, ⟨0, -1, 0, 1, 0, 0, 0, 0⟩⟩

/-- The point `r` of the sparse witness. -/
def zrs : JZ := ⟨0, 0, 0, ⟨0, 1, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, -1, 0, 0, 0, 0, 0⟩, ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- The zero-based columns `54, 58, 59` of the paper's `C_r`, as coordinates of `r`. -/
def colR : Fin 3 → ℕ := ![0, 4, 5]
/-- The columns `C_{q|r}`, as zero-based coordinates of `q`. -/
def colQ : Fin 7 → ℕ := ![0, 1, 2, 3, 4, 5, 13]
/-- The saturated columns, as zero-based coordinates of `p`. -/
def colS : Fin 11 → ℕ := ![0, 1, 2, 4, 5, 6, 7, 8, 9, 13, 24]
/-- The columns `C_{p|q,r}` of the first sparse minor, as zero-based coordinates of `p`. -/
def colP : Fin 11 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13]

lemma det_S_r : (blockZ (gz3 zrs)
    colR).det = 4 := det_cert' (A' :=
    !![1, 0, 0; 0, -2, 0; -1, 0, -2])
  (T :=
    !![1, 0, 0; 0, 1, 0; 1, 0, 1])
  (S := 1)
  (U :=
    !![1, 0, 0; 0, -2, 0; 0, 0, -2])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma det_S_q : (blockZ (gz7 zqs zrs)
    colQ).det = 32 := det_cert' (A' :=
    !![1, 1, 1, 0, 0, 0, 0; 0, 0, 0, 0, -2, 0, 0; -1, -1, -2, 0, 0, 0, -2; 0, 0, 0, 0, 2, 0, -2; -2,
      0, 0, 0, 2, 0, -2; -1, -1, -1, 0, 0, -2, 0; 0, 0, -2, 2, 2, 2, -2])
  (T :=
    !![1, 0, 0, 0, 0, 0, 0; 2, 1, 0, 0, 0, 0, 0; 1, 0, 1, 0, 0, 0, 0; 0, 1, 0, 1, 0, 0, 0; 0, -1, 0,
      -1, 1, 0, 0; 3, -3, 2, -3, 0, 1, 0; 3, 1, 0, -2, 2, 1, 1])
  (S := 
    !![1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 1, -1, 0, 1, 0, 0, 0; 1, 0, 0,
      0, 1, 0, 0; 0, 0, -1, 1, 0, 1, 0; 0, 0, 0, 1, 0, 0, 1])
  (U :=
    !![1, 1, 1, 0, 0, 0, 0; 0, 2, 2, 0, -2, 0, 0; 0, 0, -1, -2, 0, 0, -2; 0, 0, 0, -2, 0, 0, -2; 0,
      0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, -2, 2; 0, 0, 0, 0, 0, 0, -2])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma det_S_p : (blockZ (gz11 zps zqs zrs)
    colS).det = 256 := det_cert' (A' :=
    !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0; -1, -1, 0, 0, -2, 0, 0, 0, 0, 0, 0; -1, -2, -2, 2, 0, 0, -2,
      -2, 0, 0, 0; 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0; 0, 0, 2, 0, 2, 0, -2, 4, 0, 2, -2; -1, -1, -2,
      0, 0, 0, 2, 0, 2, -2, 0; 1, 1, 0, -2, 0, 2, 0, -2, 0, 0, 2; 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0;
      0, 0, 0, -2, 0, 2, 0, 0, 2, 4, 0; -1, -1, -1, 0, -2, 0, 0, 0, 0, 0, 0; 3, 1, 2, 0, 0, -2, 0,
      2, 0, 0, 0])
  (T :=
    !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, -1, 1, 0, 0, 0, 0, 0, 0,
      0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 14, -2, 8, -8, 1, 0, 0, 0, 0, 0, 0; 2, 0, 0, 0, 1, 2,
      0, 0, 0, 0, 0; -16, 1, -10, 11, 0, 2, 1, 0, 0, 0, 0; -8, -1, -2, -5, 0, -2, -1, 6, 0, 0, 0;
      -8, -3, -2, -5, -4, -6, -3, 8, 4, 0, 0; 9, 4, 2, 7, 7, 9, 5, -11, -7, 1, 0; -28, -8, -4, -24,
      -9, -13, -10, 32, 14, -2, 5])
  (S := 
    !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0, 0, 0,
      0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 1, 0,
      0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0; -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0; 0, 0, 0, 0, 1, -1, 0, 1, 1, 0, 1])
  (U :=
    !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, -2, 0, 0, 0, 0, 0, 0; 0, 0, -1, 2, 2, 0, -2,
      -2, 0, 0, 0; 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 4, 2, -18, -12, -2, 2, -2; 0, 0, 0,
      0, 0, 2, 2, 0, 2, -2, -2; 0, 0, 0, 0, 0, 0, 24, 16, 6, -4, 2; 0, 0, 0, 0, 0, 0, 0, -4, -6, -8,
      -2; 0, 0, 0, 0, 0, 0, 0, 0, -2, 4, 2; 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, -4; 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, -2])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma det_S_o : (blockZ (gz11 zps zqs zrs)
    colP).det = 1792 := det_cert' (A' :=
    !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0; -1, -1, 0, 0, 0, -2, 0, 0, 0, 0, 0; -1, -2, -2, 2, 2, 0, 0,
      -2, -2, 0, 0; 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0; 0, 0, 2, -2, 0, 2, 0, -2, 4, 0, 2; -1, -1, -2,
      0, 0, 0, 0, 2, 0, 2, -2; 1, 1, 0, 0, -2, 0, 2, 0, -2, 0, 0; 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2;
      0, 0, 0, 2, -2, 0, 2, 0, 0, 2, 4; -1, -1, -1, 0, 0, -2, 0, 0, 0, 0, 0; 3, 1, 2, -2, 0, 0, -2,
      0, 2, 0, 0])
  (T :=
    !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0; 11, 6, 4, 0, 0, 0, 0, 0, 0,
      0, 0; -22, -12, -8, 19, 0, 0, 0, 0, 0, 0, 0; 14, 12, 8, -7, 8, 0, 0, 0, 0, 0, 0; 8, 5, 4, -4,
      4, 1, 0, 0, 0, 0, 0; -8, -4, -4, 5, -4, -1, 1, 0, 0, 0, 0; -6, -2, -2, 1, -2, -2, 0, 1, 0, 0,
      0; -78, -16, -18, -7, -16, -34, -2, 25, 2, 0, 0; 30, -8, 6, 1, 4, 10, 2, -7, -2, 12, 0; -10,
      -32, -2, -11, -4, -6, 2, 21, 6, 28, 8])
  (S := 
    !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 1, 1, 0, 0, 0, 0, 0, 0,
      0, 0; 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 1, 0,
      0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; -1, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1])
  (U :=
    !![2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 4, 3, 0, 0, -4, 0, 0, 0, 0, 0; 0, 0, 19, 8, 8, -12, 0,
      -8, -8, 0, 0; 0, 0, 0, -16, 22, 24, 0, 16, 16, 0, 0; 0, 0, 0, 0, 2, -8, 0, -32, 16, 0, 16; 0,
      0, 0, 0, 0, -2, 0, -14, 8, 2, 6; 0, 0, 0, 0, 0, 0, 2, 14, -10, -2, -6; 0, 0, 0, 0, 0, 0, 0, 4,
      -4, -4, -2; 0, 0, 0, 0, 0, 0, 0, 0, -24, -64, -6; 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, -6; 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, -14])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma det_S_q2 : (blockZ (gz3 zqs)
    ![0, 2, 4]).det = -2 := det_cert' (A' :=
    !![1, 1, 0; 0, 0, -2; -1, -2, 0])
  (T :=
    !![1, 0, 0; 0, 1, 0; 2, -1, 2])
  (S := 
    !![1, 0, 0; 0, 1, 0; 0, 1, 1])
  (U :=
    !![1, 1, 0; 0, -2, -2; 0, 0, 2])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma det_S_p2 : (blockZ (gz7 zps zqs)
    (fun i => i)).det = -16 := det_cert' (A' :=
    !![1, 1, 1, 0, 0, 0, 0; -1, -1, 0, 0, 0, -2, 0; -1, -2, -2, 2, 2, 0, 0; 0, 0, 0, 0, 2, 0, 0; 0,
      0, 2, -2, 0, 2, 0; -1, -1, -2, 0, 0, 0, 0; 1, 1, 0, 0, -2, 0, 2])
  (T :=
    !![1, 0, 0, 0, 0, 0, 0; 2, 1, 0, 0, 0, 0, 0; 7, 3, 1, 0, 0, 0, 0; -8, -2, -4, 5, 0, 0, 0; 2, -4,
      4, -5, 3, 0, 0; 2, 1, 0, 0, 0, 1, 0; 2, 1, 2, -2, 1, 0, 1])
  (S := 
    !![1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, -1,
      0, 1, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 1, 0, 0, 0, 1, 0, 1])
  (U :=
    !![1, 1, 1, 0, 0, 0, 0; 0, 1, 2, 0, 0, -2, 0; 0, 0, 5, 4, 2, -6, 0; 0, 0, 0, -6, 2, 4, 0; 0, 0,
      0, 0, -2, 14, 0; 0, 0, 0, 0, 0, -2, 0; 0, 0, 0, 0, 0, 0, 2])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The conditional block `A_{p|q,r}` with the four mixed cubic rows multiplied by `3`. -/
def satA : Matrix (Fin 11) (Fin 27) ℤ :=
  !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -1, -1, 0, 0,
    0, -2, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, 0, 0, -2, 2, 0, 0, 0, 0; -1, -2, -2, 2, 2, 0, 0,
    -2, -2, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, -2, 2, -2, 2, 0, 0, 0; 0, 0, 0, 0, 2, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 0, 0, 0; 0, 0, 2, -2, 0, 2, 0, -2, 4, 0, 2, 0, 2, 2,
    4, 0, 0, 0, 0, 0, -2, 2, 2, 0, -2, 0, 2; -1, -1, -2, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, -2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0; 1, 1, 0, 0, -2, 0, 2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0,
    0, -4, 0, 2, 2, 2; 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0,
    0, 0; 0, 0, 0, 2, -2, 0, 2, 0, 0, 2, 0, 0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2; -1, -1,
    -1, 0, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0; 3, 1, 2, -2, 0, 0,
    -2, 0, 2, 0, 0, 2, 4, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, -2, 0, 0, 0]

lemma satA_eq : blockZ (gz11 zps zqs zrs) (fun j : Fin 27 => (j : ℕ)) = satA := by decide +kernel

/-- `satA` is the block of the Jacobian: `satA i j` times the factor `1/3` of the mixed cubic rows
is the derivative of the word number `i` in the direction of the packed coordinate `j` of `p`. -/
theorem satA_jacobian (i : Fin 11) (j : Fin 27) :
    dTriple (zps.toJ, zqs.toJ, zrs.toJ) (.inr (.inr i)) (pb j, 0, 0) = s11 i * (satA i j : ℝ) := by
  rw [dTriple_inr, toJ_g11, ← satA_eq]
  change inner ℝ (s11 i • (gz11 zps zqs zrs i).toJ) (pb j) + inner ℝ _ (0 : J) +
    inner ℝ _ (0 : J) = s11 i * (((gz11 zps zqs zrs i).dot (JZ.unit j) : ℤ) : ℝ)
  rw [inner_zero_right, inner_zero_right, add_zero, add_zero, inner_smul_left, pb, JZ.inner_toJ]
  rfl

/-! ### The Smith normal form -/

/-- The elementary divisors `1, 1, 1, 2, …, 2`. -/
def satd (i : Fin 11) : ℤ := if i.1 < 3 then 1 else 2

/-- The matrix `diag(1³, 2⁸)` of size `11 × 27`. -/
def satD : Matrix (Fin 11) (Fin 27) ℤ := Matrix.of fun i j => if i.1 = j.1 then satd i else 0

/-- The unimodular matrix that acts on the rows. -/
def satU : Matrix (Fin 11) (Fin 11) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 2, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    0; 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0,
    0, -1, 0; -2, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0; 3, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0; 4, 0, 2, 0, 0, -1, 0, 0, 0, 0, -1; -1, -1, 0, 0, 0, -1, 0, 0, 0, 1, 0]

/-- The inverse of `satU`. -/
def satU' : Matrix (Fin 11) (Fin 11) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, -1; -2, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0; 2, -2, 0, 0, 0, 1, 0, 1, 0, 0, 0; -2, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0; 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0; -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0; 2, -1, 2, 0, 0, 0, 0, 0, 0, -1, 0]

/-- The unimodular matrix that acts on the columns. -/
def satV : Matrix (Fin 27) (Fin 27) ℤ :=
  !![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, -2, -2, 2, -2, 2, -2, 0, 0, 2; 0, 1, -1,
    0, 0, 0, 0, 0, 0, 0, 2, -2, -4, -2, -2, 0, 0, -2, 2, 2, -2, 0, -2, 2, 0, 0, -2; 1, -1, 0, 0, 0,
    0, 0, 0, 0, 0, -2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 3, 5, 2, 2, 0, 0, 2, -2, -3, 3, 0, 3, -3,
    0, 0, 3; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 2, 4,
    0, 4, -2, 0, 2, -1, -3, -1, 4, -3, 1, -3, 1, 1, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, 0, 1, -1, 0, 0, 0, -1, 0, 0,
    0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1,
    0, -1, 0, 1, 2, -1, 2, -1, 0, 3, -1, -1, 1, 1, 0, 1, 0, -1, 1, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, 0, -1, 1,
    1, 0, 0, 1, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -5, -3, -4, -1, 0, -3, 0, 3,
    2, -3, 1, -3, 3, 0, -2, -3]

/-- The inverse of `satV`. -/
def satV' : Matrix (Fin 27) (Fin 27) ℤ :=
  !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0,
    0, 0, 2, 0, 2, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0; 1, 0, 0, 2, 2, 0, 0, -2, -2,
    0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, -2, 2, -2, 2, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 1, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, -1, 0, 1, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0,
    1, 0, 1; 0, 0, 0, -1, 0, 0, 0, 1, 2, 2, 1, 2, 2, -1, 2, 0, 0, 0, 0, 0, -1, 1, 2, 0, -1, 2, 1; 0,
    0, 0, 1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1; 0, 0, 0, 3, 2, 0,
    1, -3, -3, -1, 0, -4, -4, 1, -1, 0, 0, -1, 0, 0, -3, 1, -3, 3, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0,
    -1, 0, -1, 0, -1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]

lemma satU_mul : satU * satU' = 1 := by decide +kernel
lemma satV_mul : satV * satV' = 1 := by decide +kernel
lemma satUAV : satU * satA * satV = satD := by decide +kernel

lemma satU_mul' : satU' * satU = 1 := mul_eq_one_comm.1 satU_mul
lemma satV_mul' : satV' * satV = 1 := mul_eq_one_comm.1 satV_mul

lemma satUA : satU * satA = satD * satV' := by
  rw [← satUAV, Matrix.mul_assoc, satV_mul, Matrix.mul_one]

lemma satD_mulVec (y : Fin 27 → ℤ) (i : Fin 11) :
    satD.mulVec y i = satd i * y (Fin.castLE (by norm_num) i) := by
  change ∑ j, (if i.1 = j.1 then satd i else 0) * y j = _
  rw [sum_eq_single (Fin.castLE (by norm_num) i)]
  · congr 1; exact ite_eq_left rfl
  · intro j _ hj
    rw [ite_eq_right fun h => hj (Fin.ext h.symm), zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- The reduction of the last eight coordinates of `U x` modulo `2`. -/
def satf : (Fin 11 → ℤ) →ₗ[ℤ] (Fin 8 → ZMod 2) where
  toFun x k := ((satU.mulVec x (Fin.natAdd 3 k) : ℤ) : ZMod 2)
  map_add' x y := funext fun k => by
    change ((satU.mulVec (x + y) _ : ℤ) : ZMod 2) = _
    rw [Matrix.mulVec_add, Pi.add_apply, Int.cast_add]; rfl
  map_smul' r x := funext fun k => by
    change ((satU.mulVec (r • x) _ : ℤ) : ZMod 2) = r • _
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]

lemma satf_surjective : Function.Surjective satf := by
  intro y
  refine ⟨satU'.mulVec (Fin.append (0 : Fin 3 → ℤ) fun k => ((y k).val : ℤ)), funext fun k => ?_⟩
  change ((satU.mulVec (satU'.mulVec _) (Fin.natAdd 3 k) : ℤ) : ZMod 2) = y k
  rw [Matrix.mulVec_mulVec, satU_mul, Matrix.one_mulVec, Fin.append_right]
  push_cast
  exact ZMod.natCast_zmod_val (y k)

lemma satf_ker : LinearMap.ker satf = LinearMap.range satA.mulVecLin := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have h1 : ∀ i : Fin 11, satd i ∣ satU.mulVec x i := by
      intro i
      refine Fin.addCases (m := 3) (n := 8) (fun i => ?_) (fun k => ?_) i
      · have : satd (Fin.castAdd 8 i) = 1 := ite_eq_left i.2
        rw [this]; exact one_dvd _
      · have h2 : satd (Fin.natAdd 3 k) = 2 := ite_eq_right (by simp)
        rw [h2]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (congrFun h k)
    choose c hc using h1
    let y : Fin 27 → ℤ := fun j => if hj : j.1 < 11 then c ⟨j, hj⟩ else 0
    refine ⟨satV.mulVec y, ?_⟩
    have h2 : satU.mulVec (satA.mulVec (satV.mulVec y)) = satU.mulVec x := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, satUAV]
      funext i
      rw [satD_mulVec, hc]
      congr 1
      exact dite_eq_left i.2
    have h4 : ∀ v, satU'.mulVec (satU.mulVec v) = v := fun v => by
      rw [Matrix.mulVec_mulVec, satU_mul', Matrix.one_mulVec]
    have h3 := congrArg satU'.mulVec h2
    rwa [h4, h4] at h3
  · rintro ⟨y, rfl⟩
    funext k
    change ((satU.mulVec (satA.mulVec y) (Fin.natAdd 3 k) : ℤ) : ZMod 2) = 0
    have h2 : satd (Fin.natAdd 3 k) = 2 := ite_eq_right (by simp)
    rw [Matrix.mulVec_mulVec, satUA, ← Matrix.mulVec_mulVec, satD_mulVec, h2, Int.cast_mul]
    exact zero_mul _

/-- The cokernel of the conditional block is `(ℤ/2)⁸`. -/
noncomputable def satCoker :
    ((Fin 11 → ℤ) ⧸ LinearMap.range satA.mulVecLin) ≃ₗ[ℤ] (Fin 8 → ZMod 2) :=
  (Submodule.quotEquivOfEq _ _ satf_ker.symm).trans
    (satf.quotKerEquivOfSurjective satf_surjective)

/-- The conditional block has independent rows over every field in which `2 ≠ 0`. -/
lemma satA_rows {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    LinearIndependent F (satA.map (Int.cast : ℤ → F)).row := by
  have hm : ∀ {l m n : ℕ} (M : Matrix (Fin l) (Fin m) ℤ) (N : Matrix (Fin m) (Fin n) ℤ),
      (M * N).map (Int.cast : ℤ → F) = M.map Int.cast * N.map Int.cast :=
    fun M N => Matrix.map_mul (f := Int.castRingHom F)
  have h1 : ∀ n : ℕ, (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → F) = 1 := fun n =>
    Matrix.map_one (Int.castRingHom F) (map_zero _) (map_one _)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hA : Matrix.vecMul c (satA.map (Int.cast : ℤ → F)) = 0 := by
    rw [← hc]; funext j
    simp [Matrix.vecMul, dotProduct, Matrix.row]
  obtain ⟨b, hb⟩ : ∃ b, b = Matrix.vecMul c (satU'.map (Int.cast : ℤ → F)) := ⟨_, rfl⟩
  have hcb : c = Matrix.vecMul b (satU.map (Int.cast : ℤ → F)) := by
    rw [hb, Matrix.vecMul_vecMul, ← hm, satU_mul', h1, Matrix.vecMul_one]
  have hD : Matrix.vecMul b (satD.map (Int.cast : ℤ → F)) = 0 := by
    rw [← satUAV, hm, hm, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← hcb, hA,
      Matrix.zero_vecMul]
  have hb0 : b = 0 := by
    funext i
    have h3 := congrFun hD (Fin.castLE (by norm_num) i)
    change ∑ k, b k * ((if k.1 = i.1 then satd k else 0 : ℤ) : F) = 0 at h3
    rw [sum_eq_single i (fun k _ hk => by
      rw [ite_eq_right fun h => hk (Fin.ext h), Int.cast_zero, mul_zero])
      (fun h => absurd (mem_univ _) h), ite_eq_left rfl] at h3
    refine (mul_eq_zero.1 h3).resolve_right ?_
    rw [satd]
    split_ifs
    · rw [Int.cast_one]; exact one_ne_zero
    · push_cast; exact h2
  rw [hcb, hb0, Matrix.zero_vecMul]
  exact fun _ => rfl

/-- **Proposition D.1**: at the sparse triple witness the conditional block `A_{p|q,r}` with its
four mixed cubic rows multiplied by `3` is the integer matrix `satA` (`satA_jacobian`). There are
unimodular `U`, `V` with `U A V = diag(1³, 2⁸)`; the cokernel is `(ℤ/2)⁸`, so the image has the
index `2⁸`; the rows are independent over every field of characteristic different from `2`. The
`11 × 11` minor at the one-based columns `1, 2, 3, 5, 6, 7, 8, 9, 10, 14, 25` is `256`; with the
factors of the cubic polarization it is `256/81`; and the support-ordered `21 × 21` minor of the
Jacobian of the triple words is `4 · 32/9 · 256/81 = 32768/729`. -/
theorem saturated :
    (∃ U V, IsUnit U.det ∧ IsUnit V.det ∧ U * satA * V = satD) ∧
    Nonempty (((Fin 11 → ℤ) ⧸ LinearMap.range satA.mulVecLin) ≃ₗ[ℤ] (Fin 8 → ZMod 2)) ∧
    Nat.card ((Fin 11 → ℤ) ⧸ LinearMap.range satA.mulVecLin) = 2 ^ 8 ∧
    (∀ (F : Type) [Field F], ringChar F ≠ 2 →
      LinearIndependent F (satA.map (Int.cast : ℤ → F)).row) ∧
    (satA.submatrix id ![0, 1, 2, 4, 5, 6, 7, 8, 9, 13, 24]).det = 256 ∧
    (blockR (g11 zps.toJ zqs.toJ zrs.toJ) colS).det = 256 / 81 ∧
    (tripleMinor (zps.toJ, zqs.toJ, zrs.toJ) colR colQ colS).det = 4 * (32 / 9) * (256 / 81) ∧
    (tripleMinor (zps.toJ, zqs.toJ, zrs.toJ) colR colQ colS).det = 32768 / 729 := by
  have h1 : (tripleMinor (zps.toJ, zqs.toJ, zrs.toJ) colR colQ colS).det =
      4 * (32 / 9) * (256 / 81) := by
    rw [det_tripleMinor, det_g3, det_g7, det_g11, det_S_r, det_S_q, det_S_p]; norm_num
  refine ⟨⟨satU, satV, ?_, ?_, satUAV⟩, ⟨satCoker⟩, ?_, fun F _ h => satA_rows ?_, ?_, ?_, h1, ?_⟩
  · exact IsUnit.of_mul_eq_one satU'.det (by rw [← Matrix.det_mul, satU_mul, Matrix.det_one])
  · exact IsUnit.of_mul_eq_one satV'.det (by rw [← Matrix.det_mul, satV_mul, Matrix.det_one])
  · rw [Nat.card_congr satCoker.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  · exact Ring.two_ne_zero h
  · rw [← det_S_p]
    congr 1
    rw [← satA_eq]
    ext i j
    fin_cases j <;> rfl
  · rw [det_g11, det_S_p]; norm_num
  · rw [h1]; norm_num

/-- Appendix D, the sparse witness: its certificates `(tr, σ₂, N)` are `(-1, -5, 2)`, `(0, -4, 0)`
and `(0, -3, 0)`, so it is not in the cone; the minor with the columns `1, …, 10, 14` of `p` is
`1792/81 = 7 · 256/81`, and the `21 × 21` minor is `229376/729`. For the pair `(p, q)` the ten rows
with the one-based columns `1, …, 7, 28, 30, 32` give `32/9`. -/
theorem sparse_witness :
    (tr zps.toJ = -1 ∧ sig zps.toJ = -5 ∧ nrm zps.toJ = 2) ∧
    (tr zqs.toJ = 0 ∧ sig zqs.toJ = -4 ∧ nrm zqs.toJ = 0) ∧
    (tr zrs.toJ = 0 ∧ sig zrs.toJ = -3 ∧ nrm zrs.toJ = 0) ∧
    (blockR (g11 zps.toJ zqs.toJ zrs.toJ) colP).det = 1792 / 81 ∧
    (tripleMinor (zps.toJ, zqs.toJ, zrs.toJ) colR colQ colP).det = 229376 / 729 ∧
    (pairMinor (zps.toJ, zqs.toJ) ![0, 2, 4] (fun i => i)).det = 32 / 9 := by
  have h1 := JZ.coeffs (x := zps) (a := -1) (b := -5) (c := 2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h2 := JZ.coeffs (x := zqs) (a := 0) (b := -4) (c := 0) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h3 := JZ.coeffs (x := zrs) (a := 0) (b := -3) (c := 0) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, ?_, ?_, ?_⟩
  · rw [det_g11, det_S_o]; norm_num
  · rw [det_tripleMinor, det_g3, det_g7, det_g11, det_S_r, det_S_q, det_S_o]; norm_num
  · rw [det_pairMinor, det_g3, det_g7, det_S_q2, det_S_p2]; norm_num

end AlbertPairChannels
