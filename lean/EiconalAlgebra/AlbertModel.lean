/-
"Eiconal Algebras in Dimension Twenty-Six", Example 5.1 (Both branches are realized), first model:
the Jordan algebra `H₃(𝕆)` of hermitian `3 × 3` matrices over the octonions, with the product
`½(XY + YX)`, is isomorphic to the unitization of a nondegenerate eiconal algebra of dimension 26
with `ρ = 0`. It is an Albert algebra, so the first branch of Theorem 5.1 occurs. The rows
`n = 5, 8, 14, 26` of Remark 10.3 occur too.

The paper takes `k = ℚ`; the statements here hold over every field of characteristic zero.
-/
import EiconalAlgebra.Octonions
import EiconalAlgebra.Dichotomy
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation

namespace EiconalAlgebra

open Module (finrank)
open MetricAlgebra
open Quaternion

universe u

variable (k : Type u) [Field k]

/-! ### The algebra of hermitian matrices -/

/-- `H₃(𝕆)`: the hermitian `3 × 3` matrices with entries in the octonions, as a subspace of the
space of all matrices. -/
def Herm3 : Submodule k (Matrix (Fin 3) (Fin 3) (Oct k)) where
  carrier := {M | M.IsHermitian}
  add_mem' h h' := Matrix.IsHermitian.add h h'
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' a M h := by
    refine Matrix.ext fun i j => ?_
    have h1 : star (M j i) = M i j := congrFun (congrFun h i) j
    change star (a • M j i) = a • M i j
    rw [Oct.star_smul', h1]

variable {k}

namespace Herm3

lemma star_apply (X : Herm3 k) (i j : Fin 3) : star (X.1 j i) = X.1 i j :=
  congrFun (congrFun X.2 i) j

/-- The Jordan product `½(XY + YX)`. -/
instance : Mul (Herm3 k) := ⟨fun X Y => ⟨(2⁻¹ : k) • (X.1 * Y.1 + Y.1 * X.1), by
  refine (Herm3 k).smul_mem _ (?_ : Matrix.IsHermitian _)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, X.2, Y.2, add_comm]⟩⟩

lemma mul_val (X Y : Herm3 k) : (X * Y).1 = (2⁻¹ : k) • (X.1 * Y.1 + Y.1 * X.1) := rfl

instance : NonUnitalNonAssocRing (Herm3 k) :=
  { (inferInstance : AddCommGroup (Herm3 k)), (inferInstance : Mul (Herm3 k)) with
    left_distrib := fun X Y Z => Subtype.ext (by
      change _ = (X * Y).1 + (X * Z).1
      rw [mul_val, mul_val, mul_val, ← smul_add]
      congr 1
      change X.1 * (Y.1 + Z.1) + (Y.1 + Z.1) * X.1 = _
      rw [mul_add, add_mul]; abel)
    right_distrib := fun X Y Z => Subtype.ext (by
      change _ = (X * Z).1 + (Y * Z).1
      rw [mul_val, mul_val, mul_val, ← smul_add]
      congr 1
      change (X.1 + Y.1) * Z.1 + Z.1 * (X.1 + Y.1) = _
      rw [mul_add, add_mul]; abel)
    zero_mul := fun X => Subtype.ext (by
      rw [mul_val]
      change (2⁻¹ : k) • (0 * X.1 + X.1 * 0) = 0
      rw [zero_mul, mul_zero, add_zero, smul_zero])
    mul_zero := fun X => Subtype.ext (by
      rw [mul_val]
      change (2⁻¹ : k) • (X.1 * 0 + 0 * X.1) = 0
      rw [zero_mul, mul_zero, add_zero, smul_zero]) }

/-- Two hermitian matrices are equal if the entries `(0,0), (1,1), (2,2), (1,2), (2,0), (0,1)`
agree. -/
lemma ext6 {X Y : Herm3 k} (h0 : X.1 0 0 = Y.1 0 0) (h1 : X.1 1 1 = Y.1 1 1)
    (h2 : X.1 2 2 = Y.1 2 2) (h3 : X.1 1 2 = Y.1 1 2) (h4 : X.1 2 0 = Y.1 2 0)
    (h5 : X.1 0 1 = Y.1 0 1) : X = Y := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have h : ∀ i j, X.1 i j = Y.1 i j → X.1 j i = Y.1 j i := fun i j h => by
    rw [← star_apply X, ← star_apply Y, h]
  fin_cases i <;> fin_cases j
  exacts [h0, h5, h _ _ h4, h _ _ h5, h1, h3, h4, h _ _ h3, h2]

/-- The hermitian matrix with diagonal `α, β, γ` and rows `(α, x₃, x̄₂)`, `(x̄₃, β, x₁)`,
`(x₂, x̄₁, γ)`. -/
def of (α β γ : k) (x₁ x₂ x₃ : Oct k) : Herm3 k :=
  ⟨!![α • 1, x₃, star x₂; star x₃, β • 1, x₁; x₂, star x₁, γ • 1], by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, Oct.star_smul', Oct.star_one']⟩

section Entries

variable (α β γ : k) (x₁ x₂ x₃ : Oct k)

lemma of_00 : (of α β γ x₁ x₂ x₃).1 0 0 = α • (1 : Oct k) := rfl
lemma of_11 : (of α β γ x₁ x₂ x₃).1 1 1 = β • (1 : Oct k) := rfl
lemma of_22 : (of α β γ x₁ x₂ x₃).1 2 2 = γ • (1 : Oct k) := rfl
lemma of_12 : (of α β γ x₁ x₂ x₃).1 1 2 = x₁ := rfl
lemma of_20 : (of α β γ x₁ x₂ x₃).1 2 0 = x₂ := rfl
lemma of_01 : (of α β γ x₁ x₂ x₃).1 0 1 = x₃ := rfl
lemma of_21 : (of α β γ x₁ x₂ x₃).1 2 1 = star x₁ := rfl
lemma of_02 : (of α β γ x₁ x₂ x₃).1 0 2 = star x₂ := rfl
lemma of_10 : (of α β γ x₁ x₂ x₃).1 1 0 = star x₃ := rfl

end Entries

lemma of_add (α β γ α' β' γ' : k) (x₁ x₂ x₃ y₁ y₂ y₃ : Oct k) :
    of α β γ x₁ x₂ x₃ + of α' β' γ' y₁ y₂ y₃ =
      of (α + α') (β + β') (γ + γ') (x₁ + y₁) (x₂ + y₂) (x₃ + y₃) :=
  ext6 (add_smul α α' (1 : Oct k)).symm (add_smul β β' (1 : Oct k)).symm
    (add_smul γ γ' (1 : Oct k)).symm rfl rfl rfl

lemma smul_of (a α β γ : k) (x₁ x₂ x₃ : Oct k) :
    a • of α β γ x₁ x₂ x₃ = of (a * α) (a * β) (a * γ) (a • x₁) (a • x₂) (a • x₃) :=
  ext6 (smul_smul a α (1 : Oct k)) (smul_smul a β (1 : Oct k)) (smul_smul a γ (1 : Oct k))
    rfl rfl rfl

lemma mul_entry (X Y : Herm3 k) (i j : Fin 3) : (X * Y).1 i j = (2⁻¹ : k) •
    ((X.1 i 0 * Y.1 0 j + X.1 i 1 * Y.1 1 j + X.1 i 2 * Y.1 2 j) +
      (Y.1 i 0 * X.1 0 j + Y.1 i 1 * X.1 1 j + Y.1 i 2 * X.1 2 j)) := by
  rw [mul_val]
  change (2⁻¹ : k) • ((X.1 * Y.1) i j + (Y.1 * X.1) i j) = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]

/-- The Jordan product of hermitian matrices in coordinates. -/
lemma of_mul_of [NeZero (2 : k)] (α β γ α' β' γ' : k) (x₁ x₂ x₃ y₁ y₂ y₃ : Oct k) :
    of α β γ x₁ x₂ x₃ * of α' β' γ' y₁ y₂ y₃ =
      of (α * α' + Oct.form k x₂ y₂ + Oct.form k x₃ y₃)
        (β * β' + Oct.form k x₁ y₁ + Oct.form k x₃ y₃)
        (γ * γ' + Oct.form k x₁ y₁ + Oct.form k x₂ y₂)
        ((2⁻¹ : k) • (star (x₂ * y₃) + star (y₂ * x₃) + (β + γ) • y₁ + (β' + γ') • x₁))
        ((2⁻¹ : k) • (star (x₃ * y₁) + star (y₃ * x₁) + (α + γ) • y₂ + (α' + γ') • x₂))
        ((2⁻¹ : k) • (star (x₁ * y₂) + star (y₁ * x₂) + (α + β) • y₃ + (α' + β') • x₃)) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  have key : ∀ (a b c : k), (2⁻¹ : k) • ((2 * a) • (1 : Oct k) + (2 * b) • (1 : Oct k) +
      (2 * c) • (1 : Oct k)) = (a + b + c) • (1 : Oct k) := by
    intro a b c
    rw [← add_smul, ← add_smul, smul_smul]
    congr 1; field_simp
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mul_entry, of_00, of_11, of_22, of_12, of_20, of_01, of_21, of_02, of_10,
      Oct.smul_mul, Oct.mul_smul, Oct.one_mul', Oct.mul_one', Oct.star_mul']
  · rw [← key]
    congr 1
    linear_combination (norm := module) Oct.mul_star_add x₃ y₃ + Oct.star_mul_add x₂ y₂
  · rw [← key]
    congr 1
    linear_combination (norm := module) Oct.mul_star_add x₁ y₁ + Oct.star_mul_add x₃ y₃
  · rw [← key]
    congr 1
    linear_combination (norm := module) Oct.mul_star_add x₂ y₂ + Oct.star_mul_add x₁ y₁
  all_goals module

/-- A diagonal entry of a hermitian matrix is a scalar. -/
lemma diag [NeZero (2 : k)] (X : Herm3 k) (i : Fin 3) :
    X.1 i i = (Oct.form k (X.1 i i) 1) • (1 : Oct k) := by
  have h := star_apply X i i
  have h1 := Oct.mul_star_add (X.1 i i) 1
  rw [Oct.star_one', Oct.mul_one', h, Oct.one_mul', mul_smul, ← two_smul k] at h1
  exact smul_right_injective _ (NeZero.ne (2 : k)) h1

lemma form_one_one : Oct.form k 1 1 = 1 := by
  simp [Oct.form_apply, Oct.one_fst, Oct.one_snd, quatForm_apply]

lemma form_smul_one (a : k) : Oct.form k (a • 1) 1 = a := by
  rw [map_smul, LinearMap.smul_apply, form_one_one, smul_eq_mul, mul_one]

end Herm3

variable [CharZero k]

variable (k) in
/-- The eiconal algebra of dimension 26 of Example 5.1, first model. -/
def albertModel : EiconalAlgebra k (k × k × Oct k × Oct k × Oct k) := hermModel (compEight k)

/-- The coordinates of a hermitian matrix in the unitization of `albertModel`. -/
noncomputable def Herm3.toJ (X : Herm3 k) : (albertModel k).J :=
  ⟨3⁻¹ * (Oct.form k (X.1 0 0) 1 + Oct.form k (X.1 1 1) 1 + Oct.form k (X.1 2 2) 1),
    (Oct.form k (X.1 0 0) 1 -
      3⁻¹ * (Oct.form k (X.1 0 0) 1 + Oct.form k (X.1 1 1) 1 + Oct.form k (X.1 2 2) 1),
    Oct.form k (X.1 1 1) 1 -
      3⁻¹ * (Oct.form k (X.1 0 0) 1 + Oct.form k (X.1 1 1) 1 + Oct.form k (X.1 2 2) 1),
    X.1 1 2, X.1 2 0, X.1 0 1)⟩

variable (k) in
/-- Example 5.1, first model: the unitization of `albertModel` is `H₃(𝕆)` with the product
`½(XY + YX)`. The isomorphism sends `r e + (a, b, x₁, x₂, x₃)` to the hermitian matrix with diagonal
`r + a, r + b, r - a - b` and off-diagonal entries `x₁, x₂, x₃`. -/
noncomputable def albertModelEquiv : JordanEquiv k (albertModel k).J (Herm3 k) where
  toFun z := Herm3.of (z.re + z.im.1) (z.re + z.im.2.1) (z.re - z.im.1 - z.im.2.1)
    z.im.2.2.1 z.im.2.2.2.1 z.im.2.2.2.2
  map_add' z w := by
    rw [Herm3.of_add]
    congr 1 <;> simp only [J.add_re, J.add_im, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' a z := by
    rw [RingHom.id_apply, Herm3.smul_of]
    congr 1 <;> simp only [J.smul_re, J.smul_im, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring
  invFun X := Herm3.toJ X
  left_inv z := by
    simp only [Herm3.toJ, Herm3.of_00, Herm3.of_11, Herm3.of_22, Herm3.of_12, Herm3.of_20,
      Herm3.of_01, Herm3.form_smul_one]
    refine J.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only; ring
    · simp only; ring
    · simp only; ring
  right_inv X := by
    have h2 : NeZero (2 : k) := ⟨two_ne⟩
    refine Herm3.ext6 ?_ ?_ ?_ rfl rfl rfl
    · rw [Herm3.diag X 0, Herm3.of_00]
      congr 1; simp only [Herm3.toJ]; ring
    · rw [Herm3.diag X 1, Herm3.of_11]
      congr 1; simp only [Herm3.toJ]; ring
    · rw [Herm3.diag X 2, Herm3.of_22]
      congr 1; simp only [Herm3.toJ]; ring
  map_mul' z w := by
    have h2 : NeZero (2 : k) := ⟨two_ne⟩
    rw [Herm3.of_mul_of]
    have hB : ∀ x y, (albertModel k).B x y = hermForm (compEight k) x y := fun x y => rfl
    have hm : ∀ x y, (albertModel k).mul x y = hermMul (compEight k) x y := fun x y => rfl
    have hn : ∀ x y, (compEight k).n x y = Oct.form k x y := fun x y => rfl
    congr 1 <;> simp only [J.mul_re, J.mul_im, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, hB, hm, hermMul_apply, compEight_P]
    · rw [hermForm_apply]; simp only [hn]; ring
    · rw [hermForm_apply]; simp only [hn]; ring
    · rw [hermForm_apply]; simp only [hn]; ring
    all_goals module

variable (k) in
theorem albertModel_nondegenerate : (albertModel k).B.Nondegenerate :=
  hermModel_nondegenerate _ Oct.form_nondegenerate

variable (k) in
omit [CharZero k] in
theorem finrank_albertModel : finrank k (k × k × Oct k × Oct k × Oct k) = 26 := by
  rw [finrank_hermModel, Oct.finrank_eq]

variable (k) in
theorem albertModel_rho : (albertModel k).rho (albertModel_nondegenerate k) = 0 :=
  hermModel_rho _ Oct.form_nondegenerate

variable (k) in
/-- Example 5.1, first branch: `albertModel` is a nondegenerate eiconal algebra of dimension 26 and
its unitization, which is `H₃(𝕆)`, is an Albert algebra. The paper takes `k = ℚ`. -/
theorem albert_branch_occurs :
    (albertModel k).B.Nondegenerate ∧ finrank k (k × k × Oct k × Oct k × Oct k) = 26 ∧
      IsAlbert k (albertModel k).J ∧ Nonempty (JordanEquiv k (albertModel k).J (Herm3 k)) :=
  ⟨albertModel_nondegenerate k, finrank_albertModel k,
    (isAlbert_iff_rho (albertModel_nondegenerate k) (finrank_albertModel k)).2 (albertModel_rho k),
    ⟨albertModelEquiv k⟩⟩

variable (k) in
/-- Theorem 5.1, last sentence, and Example 5.1: both branches occur, over every field of
characteristic zero, for the models `H₃(𝕆)` and `k ⊕ J_spin(25)` with the sum of 25 squares. -/
theorem both_branches_occur :
    ((albertModel k).B.Nondegenerate ∧ finrank k (k × k × Oct k × Oct k × Oct k) = 26 ∧
      IsAlbert k (albertModel k).J) ∧
    ((spinModel (sumSquares k 25)).B.Nondegenerate ∧ finrank k (k × (Fin 25 → k)) = 26 ∧
      IsSpinBranch.{u, u} k (spinModel (sumSquares k 25)).J 25) :=
  ⟨⟨(albert_branch_occurs k).1, (albert_branch_occurs k).2.1, (albert_branch_occurs k).2.2.1⟩,
    spin_branch_occurs k⟩

/-! ### The four rows of Remark 10.3 -/

/-- The derivation algebra of the hermitian model on a composition of dimension `d` has the
dimension given by Theorem 10.7 (i). -/
lemma finrank_Der_hermModel {C : Type*} [AddCommGroup C] [Module k C] [FiniteDimensional k C]
    [Nontrivial C] (S : SymComp k C) (hn : S.n.Nondegenerate) :
    (finrank k C = 1 → finrank k (Der k (hermModel S).J) = 3) ∧
      (finrank k C = 2 → finrank k (Der k (hermModel S).J) = 8) ∧
      (finrank k C = 4 → finrank k (Der k (hermModel S).J) = 21) ∧
      (finrank k C = 8 → finrank k (Der k (hermModel S).J) = 52) := by
  obtain ⟨h1, h2, h3, h4⟩ := four_rows (hermModel_nondegenerate S hn) (hermModel_rho S hn)
  have h := finrank_hermModel (k := k) (C := C)
  exact ⟨fun hC => (h1 (by omega)).1, fun hC => (h2 (by omega)).1, fun hC => (h3 (by omega)).1,
    fun hC => (h4 (by omega)).1⟩

omit [CharZero k] in
lemma compOne_nondegenerate : (compOne k).n.Nondegenerate := by
  have key : ∀ x : k, (∀ y, (compOne k).n x y = 0) → x = 0 := fun x h => by
    have h1 : x * 1 = 0 := h 1
    rwa [mul_one] at h1
  exact ⟨key, fun y h => key y fun x => by rw [(compOne k).symm]; exact h x⟩

omit [CharZero k] in
lemma compTwo_nondegenerate : (compTwo k).n.Nondegenerate := by
  have key : ∀ x : k × k, (∀ y, (compTwo k).n x y = 0) → x = 0 := fun x h => by
    have h1 : x.1 * 1 + x.2 * 0 = 0 := h (1, 0)
    have h2 : x.1 * 0 + x.2 * 1 = 0 := h (0, 1)
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  exact ⟨key, fun y h => key y fun x => by rw [(compTwo k).symm]; exact h x⟩

variable (k) in
/-- Remark 10.3 (The four `ρ = 0` rows), existence: over every field of characteristic zero the
hermitian models over `k`, `k[i]`, the quaternions and the octonions are nondegenerate eiconal
algebras with `ρ = 0`, of dimensions `5, 8, 14, 26`, and their derivation algebras have dimensions
`3, 8, 21, 52`. No other dimension `n ≥ 3` occurs with `ρ = 0`, by `dimensions`. -/
theorem four_rows_occur :
    ((hermModel (compOne k)).rho (hermModel_nondegenerate _ compOne_nondegenerate) = 0 ∧
      finrank k (k × k × k × k × k) = 5 ∧ finrank k (Der k (hermModel (compOne k)).J) = 3) ∧
    ((hermModel (compTwo k)).rho (hermModel_nondegenerate _ compTwo_nondegenerate) = 0 ∧
      finrank k (k × k × (k × k) × (k × k) × (k × k)) = 8 ∧
      finrank k (Der k (hermModel (compTwo k)).J) = 8) ∧
    ((hermModel (compFour k)).rho (hermModel_nondegenerate _ quatForm_nondegenerate) = 0 ∧
      finrank k (k × k × ℍ[k] × ℍ[k] × ℍ[k]) = 14 ∧
      finrank k (Der k (hermModel (compFour k)).J) = 21) ∧
    ((hermModel (compEight k)).rho (hermModel_nondegenerate _ Oct.form_nondegenerate) = 0 ∧
      finrank k (k × k × Oct k × Oct k × Oct k) = 26 ∧
      finrank k (Der k (hermModel (compEight k)).J) = 52) := by
  have h2 : finrank k (k × k) = 2 := by simp
  have h4 : finrank k ℍ[k] = 4 := Quaternion.finrank_eq_four
  have : Nontrivial ℍ[k] := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  refine ⟨⟨hermModel_rho _ compOne_nondegenerate, by rw [finrank_hermModel, Module.finrank_self],
      (finrank_Der_hermModel _ compOne_nondegenerate).1 (Module.finrank_self k)⟩,
    ⟨hermModel_rho _ compTwo_nondegenerate, by rw [finrank_hermModel, h2],
      (finrank_Der_hermModel _ compTwo_nondegenerate).2.1 h2⟩,
    ⟨hermModel_rho _ quatForm_nondegenerate, by rw [finrank_hermModel, h4],
      (finrank_Der_hermModel _ quatForm_nondegenerate).2.2.1 h4⟩,
    ⟨hermModel_rho _ Oct.form_nondegenerate, finrank_albertModel k,
      (finrank_Der_hermModel _ Oct.form_nondegenerate).2.2.2 (Oct.finrank_eq k)⟩⟩

end EiconalAlgebra
