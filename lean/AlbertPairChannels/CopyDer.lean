/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6: the derivations of `J` in the coordinates `J = H₃(ℂ) ⊕ M₃(ℂ)`.

The Lie algebra of the derivations is the sum of three parts. A pair `(Z, X)` of elements of
`su(3)` acts by `y ↦ [Z, y]`, `m ↦ conj(Z) m - m X`; this is the subalgebra `h' ⊕ h` of the
subgroup `SU(3) × SU(3)`. The third part consists of three symmetric complex matrices
`S⁰, S¹, S²`; it is the space `(3, 6)` of Proposition 6.12, and the element `(W, 1)` of the group
acts on it by `S ↦ W S Wᵀ`. The dimensions are `8 + 8 + 36 = 52`.
-/
import AlbertPairChannels.GenericPairs
import AlbertPairChannels.Projectors

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate

/-! ### The product in coordinates -/

/-- The part `tr y - yᵀ` of the product of `H₃(ℂ)` and `M₃(ℂ)`. -/
def hat (y : M3) : M3 := y.trace • (1 : M3) - yᵀ

/-- The conjugate of the cofactor matrix. -/
def ccof (m : M3) : M3 := cj (adjugate m)ᵀ

/-- The polar form of `ccof`. -/
def ccof2 (m m' : M3) : M3 := ccof (m + m') - ccof m - ccof m'

/-- The hermitian form of the squares of the complement, polarized. -/
def hf (m m' : M3) : M3 := hat (m * m'ᴴ + m' * mᴴ)

lemma hat_add (y y' : M3) : hat (y + y') = hat y + hat y' := by
  rw [hat, hat, hat, trace_add, add_smul, transpose_add]; abel

lemma hat_herm {y : M3} (hy : y.IsHermitian) : (hat y).IsHermitian :=
  (herm_trace_smul hy herm_one).sub hy.transpose

lemma ccof2_self (m : M3) : ccof2 m m = (2 : ℝ) • ccof m := by
  rw [ccof2, ccof, ccof, adjugate_fin_three, adjugate_fin_three]
  ext i j; fin_cases i <;> fin_cases j <;> simp [cj] <;> ring

lemma sqY_eq (y m : M3) : sqY y m = y * y + hat (m * mᴴ) := rfl
lemma sqM_eq (y m : M3) : sqM y m = hat y * m - ccof m := rfl

lemma sqY_herm {y : M3} (hy : y.IsHermitian) (m : M3) : (sqY y m).IsHermitian :=
  (herm_sq hy).add (hat_herm (herm_mul_conjTranspose m))

/-- Twice the product of two elements in coordinates. -/
theorem two_mul_eq {y y' : M3} (hy : y.IsHermitian) (hy' : y'.IsHermitian) (m m' : M3) :
    (2 : ℝ) • ((phi y + psi m) * (phi y' + psi m')) =
      phi (y * y' + y' * y + hf m m') + psi (hat y * m' + hat y' * m - ccof2 m m') := by
  have h1 := sq_eq (hy.add hy') (m + m')
  have h2 := sq_eq hy m
  have h3 := sq_eq hy' m'
  have h4 : phi (y + y') + psi (m + m') = (phi y + psi m) + (phi y' + psi m') := by
    rw [map_add, map_add]; abel
  rw [h4] at h1
  have h5 : (2 : ℝ) • ((phi y + psi m) * (phi y' + psi m')) =
      ((phi y + psi m) + (phi y' + psi m')) * ((phi y + psi m) + (phi y' + psi m')) -
        (phi y + psi m) * (phi y + psi m) - (phi y' + psi m') * (phi y' + psi m') := by
    generalize phi y + psi m = a
    generalize phi y' + psi m' = b
    rw [add_mul, mul_add, mul_add, mul_comm b a, two_smul]; abel
  rw [h5, h1, h2, h3]
  have e1 : y * y' + y' * y + hf m m' = sqY (y + y') (m + m') - sqY y m - sqY y' m' := by
    rw [sqY_eq, sqY_eq, sqY_eq, hf, conjTranspose_add, add_mul, mul_add, mul_add, add_mul, mul_add,
      mul_add, hat_add, hat_add, hat_add, hat_add]
    abel
  have e2 : hat y * m' + hat y' * m - ccof2 m m' =
      sqM (y + y') (m + m') - sqM y m - sqM y' m' := by
    rw [sqM_eq, sqM_eq, sqM_eq, ccof2, hat_add, add_mul, mul_add, mul_add]
    abel
  rw [e1, e2, map_sub, map_sub, map_sub, map_sub]
  abel

/-- A linear map that satisfies the derivation rule for squares is a derivation. -/
lemma mem_DerJ_of_sq {D : Module.End ℝ J} (h : ∀ x, D (x * x) = (2 : ℝ) • (x * D x)) :
    D ∈ DerJ := fun x y => by
  have h1 := h (x + y)
  simp only [add_mul, mul_add, map_add, h, smul_add, mul_comm y x] at h1
  have h2 : (2 : ℝ) • D (x * y) = (2 : ℝ) • (D x * y + x * D y) := by
    rw [two_smul, smul_add, mul_comm (D x) y]
    have h3 := sub_eq_zero.2 h1
    rw [← sub_eq_zero, ← h3]; abel
  exact smul_right_injective J two_ne_zero h2

/-- The derivation rule in coordinates. -/
lemma mem_DerJ_of_coord {D : Module.End ℝ J} {A B : M3 → M3 → M3}
    (hA : ∀ y m, y.IsHermitian → (A y m).IsHermitian)
    (hD : ∀ y m, y.IsHermitian → D (phi y + psi m) = phi (A y m) + psi (B y m))
    (h1 : ∀ y m, y.IsHermitian → A (sqY y m) (sqM y m) = y * A y m + A y m * y + hf m (B y m))
    (h2 : ∀ y m, y.IsHermitian →
      B (sqY y m) (sqM y m) = hat y * B y m + hat (A y m) * m - ccof2 m (B y m)) :
    D ∈ DerJ := by
  refine mem_DerJ_of_sq fun x => ?_
  obtain ⟨y, m, hy, rfl⟩ : ∃ y m, y.IsHermitian ∧ x = phi y + psi m :=
    ⟨yp x, mp x, yp_herm x, (phi_add_psi x).symm⟩
  rw [sq_eq hy, hD _ _ (sqY_herm hy m), hD _ _ hy, two_mul_eq hy (hA y m hy), h1 y m hy,
    h2 y m hy]

/-! ### The subalgebra `su(3) × su(3)` -/

/-- The Lie algebra `su(3)`: the skew hermitian matrices with trace zero. -/
def su3 : Submodule ℝ M3 where
  carrier := {Z | Zᴴ = -Z ∧ Z.trace = 0}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {a b} ha hb := ⟨by rw [conjTranspose_add, ha.1, hb.1]; abel,
    by rw [trace_add, ha.2, hb.2, add_zero]⟩
  smul_mem' r a ha := ⟨by rw [conjTranspose_smul, ha.1, star_trivial, smul_neg],
    by rw [trace_smul, ha.2, smul_zero]⟩

lemma mem_su3 {Z : M3} : Z ∈ su3 ↔ Zᴴ = -Z ∧ Z.trace = 0 := Iff.rfl

/-- The action of `(Z, X)`: `y ↦ Z y + y Z*`, `m ↦ conj(Z) m + m X*`. -/
noncomputable def dactL (Z X : M3) : Module.End ℝ J where
  toFun x := phi (Z * yp x + yp x * Zᴴ) + psi (cj Z * mp x + mp x * Xᴴ)
  map_add' x y := by
    simp only [map_add, mul_add, add_mul]; abel
  map_smul' r x := by
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_add, map_add, RingHom.id_apply]

lemma herm_ad (Z : M3) {y : M3} (hy : y.IsHermitian) : (Z * y + y * Zᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hy.eq, add_comm]

lemma dactL_coord (Z X : M3) {y : M3} (hy : y.IsHermitian) (m : M3) :
    dactL Z X (phi y + psi m) = phi (Z * y + y * Zᴴ) + psi (cj Z * m + m * Xᴴ) := by
  change phi (Z * yp (phi y + psi m) + yp (phi y + psi m) * Zᴴ) +
    psi (cj Z * mp (phi y + psi m) + mp (phi y + psi m) * Xᴴ) = _
  rw [yp_add_psi hy, mp_add_psi]

lemma ccof2_left (A m : M3) (hA : A.trace = 0) : ccof2 m (A * m) = -(cj A)ᵀ * ccof m := by
  have h : A 2 2 = -A 0 0 - A 1 1 := by
    rw [Matrix.trace, Fin.sum_univ_three] at hA
    change A 0 0 + A 1 1 + A 2 2 = 0 at hA
    linear_combination hA
  rw [ccof2, ccof, ccof, ccof, adjugate_fin_three, adjugate_fin_three, adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cj, Matrix.mul_apply, Fin.sum_univ_three, h] <;> ring

lemma ccof2_right (A m : M3) (hA : A.trace = 0) : ccof2 m (m * A) = -ccof m * (cj A)ᵀ := by
  have h : A 2 2 = -A 0 0 - A 1 1 := by
    rw [Matrix.trace, Fin.sum_univ_three] at hA
    change A 0 0 + A 1 1 + A 2 2 = 0 at hA
    linear_combination hA
  rw [ccof2, ccof, ccof, ccof, adjugate_fin_three, adjugate_fin_three, adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cj, Matrix.mul_apply, Fin.sum_univ_three, h] <;> ring

lemma ccof2_add_right (m a b : M3) : ccof2 m (a + b) = ccof2 m a + ccof2 m b := by
  simp only [ccof2, ccof, adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cj] <;> ring

/-- The elements of `su(3) × su(3)` act by derivations. -/
theorem dactL_mem {Z X : M3} (hZ : Z ∈ su3) (hX : X ∈ su3) : dactL Z X ∈ DerJ := by
  have z1 : cj Z = -Zᵀ := by rw [← cj_conjTranspose, hZ.1]; ext i j; simp [cj]
  have z2 : (cj Z).trace = 0 := by rw [z1, trace_neg, trace_transpose, hZ.2, neg_zero]
  have x2 : (Xᴴ).trace = 0 := by rw [hX.1, trace_neg, hX.2, neg_zero]
  refine mem_DerJ_of_coord (A := fun y _ => Z * y + y * Zᴴ) (B := fun _ m => cj Z * m + m * Xᴴ)
    (fun y m hy => herm_ad Z hy) (fun y m hy => dactL_coord Z X hy m) (fun y m _ => ?_)
    fun y m _ => ?_
  · have e : m * (cj Z * m + m * Xᴴ)ᴴ + (cj Z * m + m * Xᴴ) * mᴴ =
        -(m * mᴴ * cj Z) + cj Z * (m * mᴴ) := by
      rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_cj, hX.1, z1]
      noncomm_ring
    rw [hf, e, sqY_eq, hat, hat, trace_add, trace_neg, trace_mul_comm (m * mᴴ), neg_add_cancel,
      zero_smul, transpose_add, transpose_neg, transpose_mul _ (cj Z), transpose_mul (cj Z),
      transpose_cj, hZ.1]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      mul_neg, neg_mul, mul_assoc]
    abel
  · have e : hat (Z * y + y * Zᴴ) = yᵀ * cj Z - cj Z * yᵀ := by
      rw [hat, hZ.1, trace_add, mul_neg, trace_neg, trace_mul_comm Z, add_neg_cancel, zero_smul,
        transpose_add, transpose_neg, transpose_mul, transpose_mul, z1]
      noncomm_ring
    rw [e, ccof2_add_right, ccof2_left _ _ z2, ccof2_right _ _ x2, cj_cj, cj_conjTranspose,
      transpose_transpose, sqM_eq, hX.1, hat]
    have e2 : Zᵀ = -cj Z := by rw [z1, neg_neg]
    rw [e2]
    simp only [mul_add, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul]
    noncomm_ring

/-! ### The part `(3, 6)` -/

/-- The symmetric matrices. -/
def Sym3 : Submodule ℝ M3 where
  carrier := {S | Sᵀ = S}
  zero_mem' := transpose_zero
  add_mem' {a b} ha hb := by
    change (a + b)ᵀ = _
    rw [transpose_add, ha, hb]
  smul_mem' r a ha := by
    change (r • a)ᵀ = _
    rw [transpose_smul, ha]

lemma mem_Sym3 {S : M3} : S ∈ Sym3 ↔ Sᵀ = S := Iff.rfl

lemma sym_eq {S : M3} (hS : S ∈ Sym3) : ∃ a b c d e f : ℂ, S = !![a, b, c; b, d, e; c, e, f] := by
  refine ⟨S 0 0, S 0 1, S 0 2, S 1 1, S 1 2, S 2 2, ?_⟩
  have h : ∀ i j, S i j = S j i := fun i j => congrFun (congrFun hS j) i
  ext i j; fin_cases i <;> fin_cases j
  exacts [rfl, rfl, rfl, h 1 0, rfl, rfl, h 2 0, h 2 1, rfl]

/-- The skew part of a matrix as a vector. -/
def axv (A : M3) : Fin 3 → ℂ := ![A 1 2 - A 2 1, A 2 0 - A 0 2, A 0 1 - A 1 0]

/-- The skew matrix of a vector. -/
def skw (v : Fin 3 → ℂ) : M3 := !![0, v 2, -v 1; -v 2, 0, v 0; v 1, -v 0, 0]

/-- The map `H₃(ℂ) → M₃(ℂ)` of the triple `S`. -/
def mM (S : Fin 3 → M3) (y : M3) : M3 := fun k l => axv (S l * yᵀ) k

/-- The map `M₃(ℂ) → H₃(ℂ)` of the triple `S`, before the hermitian part is taken. -/
def mQ (S : Fin 3 → M3) (m : M3) : M3 := ∑ l, S l * skw fun k => conj (m k l)

/-- The map `M₃(ℂ) → H₃(ℂ)` of the triple `S`. -/
def mY (S : Fin 3 → M3) (m : M3) : M3 := -(mQ S m + (mQ S m)ᴴ)

/-- The map `M₃(ℂ) → M₃(ℂ)` of the triple `S`. -/
def mN (S : Fin 3 → M3) (m : M3) : M3 :=
  fun k l => -axv (fun p q => ∑ a, conj (S p k a) * conj (m a q)) l

lemma mY_herm (S : Fin 3 → M3) (m : M3) : (mY S m).IsHermitian := by
  rw [Matrix.IsHermitian, mY, conjTranspose_neg, conjTranspose_add, conjTranspose_conjTranspose,
    add_comm]

section linear
variable (S S' : Fin 3 → M3) (m m' : M3) (r : ℝ)

lemma mQ_add : mQ S (m + m') = mQ S m + mQ S m' := by
  rw [mQ, mQ, mQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_add]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [skw] <;> ring

lemma mQ_smul : mQ S (r • m) = r • mQ S m := by
  rw [mQ, mQ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_smul_comm]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [skw]

lemma mQ_add_left : mQ (S + S') m = mQ S m + mQ S' m := by
  rw [mQ, mQ, mQ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [Pi.add_apply, add_mul]

lemma mQ_smul_left : mQ (r • S) m = r • mQ S m := by
  rw [mQ, mQ, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, smul_mul_assoc]

lemma mY_add : mY S (m + m') = mY S m + mY S m' := by
  rw [mY, mY, mY, mQ_add, conjTranspose_add]; abel
lemma mY_smul : mY S (r • m) = r • mY S m := by
  rw [mY, mY, mQ_smul, conjTranspose_smul, star_trivial, smul_neg, smul_add]
lemma mY_add_left : mY (S + S') m = mY S m + mY S' m := by
  rw [mY, mY, mY, mQ_add_left, conjTranspose_add]; abel
lemma mY_smul_left : mY (r • S) m = r • mY S m := by
  rw [mY, mY, mQ_smul_left, conjTranspose_smul, star_trivial, smul_neg, smul_add]

lemma mM_add : mM S (m + m') = mM S m + mM S m' := by
  ext i j; fin_cases i <;> simp [mM, axv, mul_add] <;> ring
lemma mM_smul : mM S (r • m) = r • mM S m := by
  ext i j; fin_cases i <;> simp [mM, axv] <;> ring
lemma mM_add_left : mM (S + S') m = mM S m + mM S' m := by
  ext i j; fin_cases i <;> simp [mM, axv, add_mul] <;> ring
lemma mM_smul_left : mM (r • S) m = r • mM S m := by
  ext i j; fin_cases i <;> simp [mM, axv] <;> ring

lemma mN_add : mN S (m + m') = mN S m + mN S m' := by
  ext i j; fin_cases j <;> simp [mN, axv, mul_add, Fin.sum_univ_three] <;> ring
lemma mN_smul : mN S (r • m) = r • mN S m := by
  ext i j; fin_cases j <;> simp [mN, axv, Fin.sum_univ_three] <;> ring
lemma mN_add_left : mN (S + S') m = mN S m + mN S' m := by
  ext i j; fin_cases j <;> simp [mN, axv, add_mul, Fin.sum_univ_three] <;> ring
lemma mN_smul_left : mN (r • S) m = r • mN S m := by
  ext i j; fin_cases j <;> simp [mN, axv, Fin.sum_univ_three] <;> ring

end linear

/-- The action of the triple `S` on `J`. -/
noncomputable def mactL : (Fin 3 → M3) →ₗ[ℝ] Module.End ℝ J :=
  LinearMap.mk₂ ℝ (fun S x => phi (mY S (mp x)) + psi (mM S (yp x) + mN S (mp x)))
    (fun S S' x => by
      simp only [mY_add_left, mM_add_left, mN_add_left, map_add]; abel)
    (fun r S x => by
      simp only [mY_smul_left, mM_smul_left, mN_smul_left, map_add, map_smul, smul_add])
    (fun S x y => by
      simp only [mY_add, mM_add, mN_add, map_add]; abel)
    (fun r S x => by
      simp only [mY_smul, mM_smul, mN_smul, map_add, map_smul, smul_add])

lemma mactL_coord (S : Fin 3 → M3) {y : M3} (hy : y.IsHermitian) (m : M3) :
    mactL S (phi y + psi m) = phi (mY S m) + psi (mM S y + mN S m) := by
  change phi (mY S (mp (phi y + psi m))) +
    psi (mM S (yp (phi y + psi m)) + mN S (mp (phi y + psi m))) = _
  rw [yp_add_psi hy, mp_add_psi]

section leibniz
variable {S : Fin 3 → M3} (hS : ∀ l, S l ∈ Sym3)
include hS

/-- The five parts of the derivation rule. -/
lemma mact_yy {y : M3} (hy : y.IsHermitian) : mM S (y * y) = hat y * mM S y := by
  obtain ⟨a, b, c, u, v, w, rfl⟩ := herm_eq hy
  ext i l
  obtain ⟨s0, s1, s2, s3, s4, s5, h⟩ := sym_eq (hS l)
  simp only [mM, h, Matrix.mul_apply, hat]
  fin_cases i <;>
    simp [axv, Fin.sum_univ_three, Matrix.trace, Matrix.mul_apply, Matrix.one_apply] <;> ring

end leibniz

end AlbertPairChannels
