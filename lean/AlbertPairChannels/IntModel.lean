/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Appendix D: exact witnesses. Points of the Albert algebra with integer packed coordinates
`(a₁, a₂, a₃, a, b, c)`, and the operations `x#`, `x × y`, `⟨x, y⟩` on them as computable functions
over `ℤ`. The octonion basis is `1, i, j, k, l, il, jl, kl`; its oriented Fano cycles are
`(123), (145), (176), (246), (257), (347), (365)`, as in the paper.

The file also contains the certificate that is used for integer determinants: if `T * A = U` with a
lower triangular `T` and an upper triangular `U`, then `∏ Tᵢᵢ · det A = ∏ Uᵢᵢ`.
-/
import AlbertPairChannels.Identities
import Mathlib.LinearAlgebra.Matrix.Block

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-! ### Integer octonions -/

/-- An octonion with integer coordinates. -/
@[ext] structure OZ where
  /-- the coordinate of `1` -/
  a0 : ℤ
  /-- the coordinate of `i` -/
  a1 : ℤ
  /-- the coordinate of `j` -/
  a2 : ℤ
  /-- the coordinate of `k` -/
  a3 : ℤ
  /-- the coordinate of `l` -/
  a4 : ℤ
  /-- the coordinate of `i l` -/
  a5 : ℤ
  /-- the coordinate of `j l` -/
  a6 : ℤ
  /-- the coordinate of `k l` -/
  a7 : ℤ
  deriving DecidableEq

namespace OZ

/-- The octonion with the given coordinates. -/
def toO (x : OZ) : Oct := Oct.mk ⟨x.a0, x.a1, x.a2, x.a3⟩ ⟨x.a4, x.a5, x.a6, x.a7⟩

/-- The sum. -/
def add (x y : OZ) : OZ := ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3, x.a4 + y.a4,
  x.a5 + y.a5, x.a6 + y.a6, x.a7 + y.a7⟩

/-- An integer multiple. -/
def smul (r : ℤ) (x : OZ) : OZ := ⟨r * x.a0, r * x.a1, r * x.a2, r * x.a3, r * x.a4, r * x.a5,
  r * x.a6, r * x.a7⟩

/-- The conjugate of the product. -/
def smulc (x y : OZ) : OZ :=
  ⟨x.a0 * y.a0 - x.a1 * y.a1 - x.a2 * y.a2 - x.a3 * y.a3 - x.a4 * y.a4 - x.a5 * y.a5 -
      x.a6 * y.a6 - x.a7 * y.a7,
    -(x.a0 * y.a1 + x.a1 * y.a0 + x.a2 * y.a3 - x.a3 * y.a2 + x.a4 * y.a5 - x.a5 * y.a4 -
      x.a6 * y.a7 + x.a7 * y.a6),
    -(x.a0 * y.a2 - x.a1 * y.a3 + x.a2 * y.a0 + x.a3 * y.a1 + x.a4 * y.a6 + x.a5 * y.a7 -
      x.a6 * y.a4 - x.a7 * y.a5),
    -(x.a0 * y.a3 + x.a1 * y.a2 - x.a2 * y.a1 + x.a3 * y.a0 + x.a4 * y.a7 - x.a5 * y.a6 +
      x.a6 * y.a5 - x.a7 * y.a4),
    -(x.a0 * y.a4 - x.a1 * y.a5 - x.a2 * y.a6 - x.a3 * y.a7 + x.a4 * y.a0 + x.a5 * y.a1 +
      x.a6 * y.a2 + x.a7 * y.a3),
    -(x.a0 * y.a5 + x.a1 * y.a4 - x.a2 * y.a7 + x.a3 * y.a6 - x.a4 * y.a1 + x.a5 * y.a0 -
      x.a6 * y.a3 + x.a7 * y.a2),
    -(x.a0 * y.a6 + x.a1 * y.a7 + x.a2 * y.a4 - x.a3 * y.a5 - x.a4 * y.a2 + x.a5 * y.a3 +
      x.a6 * y.a0 - x.a7 * y.a1),
    -(x.a0 * y.a7 - x.a1 * y.a6 + x.a2 * y.a5 + x.a3 * y.a4 - x.a4 * y.a3 - x.a5 * y.a2 +
      x.a6 * y.a1 + x.a7 * y.a0)⟩

/-- The inner product. -/
def dot (x y : OZ) : ℤ := x.a0 * y.a0 + x.a1 * y.a1 + x.a2 * y.a2 + x.a3 * y.a3 + x.a4 * y.a4 +
  x.a5 * y.a5 + x.a6 * y.a6 + x.a7 * y.a7

lemma oct_ext {x y : Oct} (h0 : x.fst.re = y.fst.re) (h1 : x.fst.imI = y.fst.imI)
    (h2 : x.fst.imJ = y.fst.imJ) (h3 : x.fst.imK = y.fst.imK) (h4 : x.snd.re = y.snd.re)
    (h5 : x.snd.imI = y.snd.imI) (h6 : x.snd.imJ = y.snd.imJ) (h7 : x.snd.imK = y.snd.imK) :
    x = y :=
  Oct.ext (QuaternionAlgebra.ext h0 h1 h2 h3) (QuaternionAlgebra.ext h4 h5 h6 h7)

lemma toO_add (x y : OZ) : (x.add y).toO = x.toO + y.toO := by
  apply oct_ext <;> simp [toO, add]

lemma toO_smul (r : ℤ) (x : OZ) : (x.smul r).toO = (r : ℝ) • x.toO := by
  apply oct_ext <;> simp [toO, smul]

lemma toO_smulc (x y : OZ) : (x.smulc y).toO = star (x.toO * y.toO) := by
  apply oct_ext <;> simp [toO, smulc] <;> ring

lemma normSq_toO (x : OZ) : Oct.normSq x.toO = (x.dot x : ℤ) := by
  simp only [Oct.normSq, toO, Oct.fst_mk, Oct.snd_mk, Quaternion.normSq_def', dot]
  push_cast; ring

lemma inn_toO (x y : OZ) : inn x.toO y.toO = (x.dot y : ℤ) := by
  have h := normSq_toO (x.add y)
  rw [toO_add, ← inn_self, inn_add_left, inn_add_right, inn_add_right, inn_self, inn_self,
    normSq_toO, normSq_toO, inn_comm y.toO] at h
  have h1 : ((x.add y).dot (x.add y) : ℝ) = x.dot x + y.dot y + 2 * x.dot y := by
    simp only [dot, add]; push_cast; ring
  linarith

end OZ

/-! ### Integer points of `J` -/

/-- A point of the Albert algebra with integer packed coordinates. -/
@[ext] structure JZ where
  /-- the diagonal entry `a₁` -/
  d0 : ℤ
  /-- the diagonal entry `a₂` -/
  d1 : ℤ
  /-- the diagonal entry `a₃` -/
  d2 : ℤ
  /-- the entry `a` -/
  o0 : OZ
  /-- the entry `b` -/
  o1 : OZ
  /-- the entry `c` -/
  o2 : OZ
  deriving DecidableEq

namespace JZ

/-- The point of `J` with the given coordinates. -/
noncomputable def toJ (x : JZ) : J := J.mk ![x.d0, x.d1, x.d2] ![x.o0.toO, x.o1.toO, x.o2.toO]

@[simp] lemma dg_toJ (x : JZ) : (toJ x).dg = ![(x.d0 : ℝ), x.d1, x.d2] := dg_mk _ _
@[simp] lemma en_toJ (x : JZ) (k : Fin 3) : (toJ x).en k = ![x.o0.toO, x.o1.toO, x.o2.toO] k :=
  en_mk _ _ k

/-- The sum. -/
def add (x y : JZ) : JZ := ⟨x.d0 + y.d0, x.d1 + y.d1, x.d2 + y.d2, x.o0.add y.o0, x.o1.add y.o1,
  x.o2.add y.o2⟩

/-- An integer multiple. -/
def smul (r : ℤ) (x : JZ) : JZ := ⟨r * x.d0, r * x.d1, r * x.d2, x.o0.smul r, x.o1.smul r,
  x.o2.smul r⟩

/-- The adjoint `x#`. -/
def sharp (x : JZ) : JZ := ⟨x.d1 * x.d2 - x.o0.dot x.o0, x.d2 * x.d0 - x.o1.dot x.o1,
  x.d0 * x.d1 - x.o2.dot x.o2, (x.o1.smulc x.o2).add (x.o0.smul (-x.d0)),
  (x.o2.smulc x.o0).add (x.o1.smul (-x.d1)), (x.o0.smulc x.o1).add (x.o2.smul (-x.d2))⟩

/-- The polarization `x × y`. -/
def cross (x y : JZ) : JZ := ((x.add y).sharp.add (x.sharp.smul (-1))).add (y.sharp.smul (-1))

/-- The trace form. -/
def dot (x y : JZ) : ℤ := x.d0 * y.d0 + x.d1 * y.d1 + x.d2 * y.d2 +
  2 * (x.o0.dot y.o0 + x.o1.dot y.o1 + x.o2.dot y.o2)

/-- The trace. -/
def tr (x : JZ) : ℤ := x.d0 + x.d1 + x.d2

/-- The unit. -/
def one : JZ := ⟨1, 1, 1, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩

lemma toJ_ext {y : J} {x : JZ} (h0 : (x.d0 : ℝ) = y.dg 0) (h1 : (x.d1 : ℝ) = y.dg 1)
    (h2 : (x.d2 : ℝ) = y.dg 2) (e0 : x.o0.toO = y.en 0) (e1 : x.o1.toO = y.en 1)
    (e2 : x.o2.toO = y.en 2) : toJ x = y := by
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [dg_toJ]; fin_cases k <;> assumption
  · rw [en_toJ]; fin_cases k <;> assumption

lemma toJ_add (x y : JZ) : toJ (x.add y) = toJ x + toJ y :=
  toJ_ext (by simp [add]) (by simp [add]) (by simp [add]) (by simp [add, OZ.toO_add])
    (by simp [add, OZ.toO_add]) (by simp [add, OZ.toO_add])

lemma toJ_smul (r : ℤ) (x : JZ) : toJ (x.smul r) = (r : ℝ) • toJ x :=
  toJ_ext (by simp [smul]) (by simp [smul]) (by simp [smul]) (by simp [smul, OZ.toO_smul])
    (by simp [smul, OZ.toO_smul]) (by simp [smul, OZ.toO_smul])

lemma toJ_sharp (x : JZ) : toJ x.sharp = AlbertPairChannels.sharp (toJ x) := by
  refine toJ_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rw [dg_sharp] | rw [en_sharp]
  all_goals simp [sharp, OZ.toO_add, OZ.toO_smul, OZ.toO_smulc, OZ.normSq_toO, sub_eq_add_neg,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]

lemma toJ_cross (x y : JZ) : toJ (x.cross y) = AlbertPairChannels.cross (toJ x) (toJ y) := by
  rw [cross, toJ_add, toJ_add, toJ_smul, toJ_smul, toJ_sharp, toJ_sharp, toJ_sharp, toJ_add,
    AlbertPairChannels.cross]
  push_cast; module

lemma toJ_one : toJ one = 1 := by
  have h : (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : OZ).toO = 0 := by apply OZ.oct_ext <;> simp [OZ.toO]
  refine toJ_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [one, h]

lemma tr_toJ (x : JZ) : AlbertPairChannels.tr (toJ x) = (x.tr : ℤ) := by
  rw [tr_eq, dg_toJ, tr]; push_cast; rfl

lemma inner_toJ (x y : JZ) : inner ℝ (toJ x) (toJ y) = (x.dot y : ℤ) := by
  rw [inner_coord, Fin.sum_univ_three, Fin.sum_univ_three, dg_toJ, dg_toJ]
  simp only [en_toJ]
  change (x.d0 : ℝ) * y.d0 + x.d1 * y.d1 + x.d2 * y.d2 +
    2 * (inn x.o0.toO y.o0.toO + inn x.o1.toO y.o1.toO + inn x.o2.toO y.o2.toO) = _
  rw [OZ.inn_toO, OZ.inn_toO, OZ.inn_toO, dot]
  push_cast; ring

lemma sig_toJ (x : JZ) : 2 * sig (toJ x) = (x.tr * x.tr - x.dot x : ℤ) := by
  have h : sig (toJ x) = (AlbertPairChannels.tr (toJ x) ^ 2 - inner ℝ (toJ x) (toJ x)) / 2 := rfl
  rw [h, tr_toJ, inner_toJ]; push_cast; ring

lemma nrm_toJ (x : JZ) : 3 * nrm (toJ x) = (x.sharp.dot x : ℤ) := by
  rw [← inner_sharp_self, ← toJ_sharp, inner_toJ]

/-- The packed coordinates of `x`, in the order of the paper. -/
def coord (x : JZ) : Fin 27 → ℤ :=
  ![x.d0, x.d1, x.d2,
    x.o0.a0, x.o0.a1, x.o0.a2, x.o0.a3, x.o0.a4, x.o0.a5, x.o0.a6, x.o0.a7,
    x.o1.a0, x.o1.a1, x.o1.a2, x.o1.a3, x.o1.a4, x.o1.a5, x.o1.a6, x.o1.a7,
    x.o2.a0, x.o2.a1, x.o2.a2, x.o2.a3, x.o2.a4, x.o2.a5, x.o2.a6, x.o2.a7]

/-- The octonion unit with the number `n`. -/
def unitO (n : ℕ) : OZ := ⟨if n = 0 then 1 else 0, if n = 1 then 1 else 0, if n = 2 then 1 else 0,
  if n = 3 then 1 else 0, if n = 4 then 1 else 0, if n = 5 then 1 else 0, if n = 6 then 1 else 0,
  if n = 7 then 1 else 0⟩

/-- The vector number `n` of the packed basis. -/
def unit (n : ℕ) : JZ := ⟨if n = 0 then 1 else 0, if n = 1 then 1 else 0, if n = 2 then 1 else 0,
  unitO (n - 3 + (if n < 3 then 8 else 0)), unitO (n - 11 + (if n < 11 then 8 else 0)),
  unitO (n - 19 + (if n < 19 then 8 else 0))⟩

lemma coord_unit : ∀ m n : Fin 27, (unit m).coord n = if m = n then 1 else 0 := by decide +kernel

end JZ

/-! ### A certificate for integer determinants -/

/-- If `T * A = U` with a lower triangular `T` and an upper triangular `U`, then
`∏ Tᵢᵢ · det A = ∏ Uᵢᵢ`. -/
lemma det_cert {n : ℕ} {T A U : Matrix (Fin n) (Fin n) ℤ} (h : T * A = U)
    (hT : ∀ i j, i < j → T i j = 0) (hU : ∀ i j, j < i → U i j = 0) :
    (∏ i, T i i) * A.det = ∏ i, U i i := by
  rw [← Matrix.det_of_isLowerTriangular T fun i j hij => hT i j hij,
    ← Matrix.det_of_isUpperTriangular (M := U) fun i j hij => hU i j hij, ← h, Matrix.det_mul]

end AlbertPairChannels
