/-
"Albert 27", Section 3: the carriers for `ℝ`, `ℂ` and `ℍ` are the trace-zero Hermitian matrices.

`Carrier.lean` gives the four carriers in coordinates: two diagonal entries and three off-diagonal
entries. For the octonions the library EiconalAlgebra proves that the Jordan algebra `carrierO.J` is
the algebra `Herm3 ℝ` of the Hermitian `3 × 3` matrices with the product `½(XY + YX)`
(`albertModelEquiv`). This file proves the same for `carrierR`, `carrierC` and `carrierH` with the
matrices over `ℝ`, `ℂ` and `ℍ`. The isomorphism sends `r e + (a, b, x₁, x₂, x₃)` to the matrix with
diagonal `r + a`, `r + b`, `r - a - b` and rows `(·, x₃, x̄₂)`, `(x̄₃, ·, x₁)`, `(x₂, x̄₁, ·)`.
-/
import Albert27.Carrier
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open scoped Quaternion

noncomputable section

/-! ### The Jordan algebra of Hermitian matrices -/

section Herm

variable (D : Type*) [Ring D] [StarRing D] [Algebra ℝ D] [StarModule ℝ D]

/-- `H₃(D)`: the Hermitian `3 × 3` matrices with entries in `D`. -/
def HermD : Submodule ℝ (Matrix (Fin 3) (Fin 3) D) where
  carrier := {M | M.IsHermitian}
  add_mem' h h' := Matrix.IsHermitian.add h h'
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' a M h := by
    change (a • M).conjTranspose = a • M
    rw [Matrix.conjTranspose_smul, star_trivial, show M.conjTranspose = M from h]

variable {D}

namespace HermD

lemma star_apply (X : HermD D) (i j : Fin 3) : star (X.1 j i) = X.1 i j :=
  congrFun (congrFun X.2 i) j

/-- The Jordan product `½(XY + YX)`. -/
instance : Mul (HermD D) := ⟨fun X Y => ⟨(2⁻¹ : ℝ) • (X.1 * Y.1 + Y.1 * X.1), by
  refine (HermD D).smul_mem _ (?_ : Matrix.IsHermitian _)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, X.2, Y.2, add_comm]⟩⟩

lemma mul_val (X Y : HermD D) : (X * Y).1 = (2⁻¹ : ℝ) • (X.1 * Y.1 + Y.1 * X.1) := rfl

instance : NonUnitalNonAssocRing (HermD D) :=
  { (inferInstance : AddCommGroup (HermD D)), (inferInstance : Mul (HermD D)) with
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
      change (2⁻¹ : ℝ) • (0 * X.1 + X.1 * 0) = 0
      rw [zero_mul, mul_zero, add_zero, smul_zero])
    mul_zero := fun X => Subtype.ext (by
      rw [mul_val]
      change (2⁻¹ : ℝ) • (X.1 * 0 + 0 * X.1) = 0
      rw [zero_mul, mul_zero, add_zero, smul_zero]) }

/-- Two Hermitian matrices are equal if six of the entries agree. -/
lemma ext6 {X Y : HermD D} (h0 : X.1 0 0 = Y.1 0 0) (h1 : X.1 1 1 = Y.1 1 1)
    (h2 : X.1 2 2 = Y.1 2 2) (h3 : X.1 1 2 = Y.1 1 2) (h4 : X.1 2 0 = Y.1 2 0)
    (h5 : X.1 0 1 = Y.1 0 1) : X = Y := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have h : ∀ i j, X.1 i j = Y.1 i j → X.1 j i = Y.1 j i := fun i j h => by
    rw [← star_apply X, ← star_apply Y, h]
  fin_cases i <;> fin_cases j
  exacts [h0, h5, h _ _ h4, h _ _ h5, h1, h3, h4, h _ _ h3, h2]

/-- The Hermitian matrix with diagonal `α, β, γ` and rows `(α, x₃, x̄₂)`, `(x̄₃, β, x₁)`,
`(x₂, x̄₁, γ)`. -/
def of (α β γ : ℝ) (x₁ x₂ x₃ : D) : HermD D :=
  ⟨!![α • 1, x₃, star x₂; star x₃, β • 1, x₁; x₂, star x₁, γ • 1], by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]⟩

lemma mul_entry (X Y : HermD D) (i j : Fin 3) : (X * Y).1 i j = (2⁻¹ : ℝ) •
    ((X.1 i 0 * Y.1 0 j + X.1 i 1 * Y.1 1 j + X.1 i 2 * Y.1 2 j) +
      (Y.1 i 0 * X.1 0 j + Y.1 i 1 * X.1 1 j + Y.1 i 2 * X.1 2 j)) := by
  rw [mul_val]
  change (2⁻¹ : ℝ) • ((X.1 * Y.1) i j + (Y.1 * X.1) i j) = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]

section Entries

variable (α β γ : ℝ) (x₁ x₂ x₃ : D)

lemma of_00 : (of α β γ x₁ x₂ x₃).1 0 0 = α • (1 : D) := rfl
lemma of_11 : (of α β γ x₁ x₂ x₃).1 1 1 = β • (1 : D) := rfl
lemma of_22 : (of α β γ x₁ x₂ x₃).1 2 2 = γ • (1 : D) := rfl
lemma of_12 : (of α β γ x₁ x₂ x₃).1 1 2 = x₁ := rfl
lemma of_20 : (of α β γ x₁ x₂ x₃).1 2 0 = x₂ := rfl
lemma of_01 : (of α β γ x₁ x₂ x₃).1 0 1 = x₃ := rfl
lemma of_21 : (of α β γ x₁ x₂ x₃).1 2 1 = star x₁ := rfl
lemma of_02 : (of α β γ x₁ x₂ x₃).1 0 2 = star x₂ := rfl
lemma of_10 : (of α β γ x₁ x₂ x₃).1 1 0 = star x₃ := rfl

end Entries

lemma of_add (α β γ α' β' γ' : ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ : D) :
    of α β γ x₁ x₂ x₃ + of α' β' γ' y₁ y₂ y₃ =
      of (α + α') (β + β') (γ + γ') (x₁ + y₁) (x₂ + y₂) (x₃ + y₃) :=
  ext6 (add_smul α α' (1 : D)).symm (add_smul β β' (1 : D)).symm (add_smul γ γ' (1 : D)).symm
    rfl rfl rfl

lemma smul_of (a α β γ : ℝ) (x₁ x₂ x₃ : D) :
    a • of α β γ x₁ x₂ x₃ = of (a * α) (a * β) (a * γ) (a • x₁) (a • x₂) (a • x₃) :=
  ext6 (smul_smul a α (1 : D)) (smul_smul a β (1 : D)) (smul_smul a γ (1 : D)) rfl rfl rfl

end HermD

variable {C : Type*} [AddCommGroup C] [Module ℝ C] (S : SymComp ℝ C) (e : C ≃ₗ[ℝ] D)
  (hP : ∀ x y, e (S.P x y) = star (e x * e y))
  (h1 : ∀ x y, star (e x) * e y + star (e y) * e x = (2 * S.n x y) • (1 : D))
  (h2 : ∀ x y, e x * star (e y) + e y * star (e x) = (2 * S.n x y) • (1 : D))
  (re : D →ₗ[ℝ] ℝ) (hre : re 1 = 1) (hsa : ∀ d : D, star d = d → d = re d • (1 : D))

/-- The Jordan algebra `ℝ1 ⊕ V` of the Hermitian model over `C` is `H₃(D)` with the product
`½(XY + YX)`, if `C` is `D` with the product `P(x,y) = conj(xy)` and the norm `n(x,x) = x x̄`. -/
def hermEquiv : JordanEquiv ℝ (hermModel S).J (HermD D) where
  toFun z := HermD.of (z.re + z.im.1) (z.re + z.im.2.1) (z.re - z.im.1 - z.im.2.1)
    (e z.im.2.2.1) (e z.im.2.2.2.1) (e z.im.2.2.2.2)
  map_add' z w := by
    rw [HermD.of_add]
    congr 1 <;> simp only [J.add_re, J.add_im, Prod.fst_add, Prod.snd_add, map_add] <;> ring
  map_smul' a z := by
    rw [RingHom.id_apply, HermD.smul_of]
    congr 1 <;> simp only [J.smul_re, J.smul_im, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      map_smul] <;> ring
  invFun X := ⟨3⁻¹ * (re (X.1 0 0) + re (X.1 1 1) + re (X.1 2 2)),
    (re (X.1 0 0) - 3⁻¹ * (re (X.1 0 0) + re (X.1 1 1) + re (X.1 2 2)),
      re (X.1 1 1) - 3⁻¹ * (re (X.1 0 0) + re (X.1 1 1) + re (X.1 2 2)),
      e.symm (X.1 1 2), e.symm (X.1 2 0), e.symm (X.1 0 1))⟩
  left_inv z := by
    have hr : ∀ r : ℝ, re (r • (1 : D)) = r := fun r => by
      rw [map_smul, hre, smul_eq_mul, mul_one]
    simp only [HermD.of_00, HermD.of_11, HermD.of_22, HermD.of_12, HermD.of_20, HermD.of_01, hr,
      e.symm_apply_apply]
    refine J.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only; ring
    · simp only; ring
    · simp only; ring
  right_inv X := by
    have hd : ∀ i, X.1 i i = re (X.1 i i) • (1 : D) := fun i => hsa _ (HermD.star_apply X i i)
    refine HermD.ext6 ?_ ?_ ?_ (e.apply_symm_apply _) (e.apply_symm_apply _)
      (e.apply_symm_apply _)
    · rw [hd 0, HermD.of_00]; congr 1; simp only; ring
    · rw [hd 1, HermD.of_11]; congr 1; simp only; ring
    · rw [hd 2, HermD.of_22]; congr 1; simp only; ring
  map_mul' z w := by
    have hB : ∀ x y, (hermModel S).B x y = hermForm S x y := fun x y => rfl
    have hm : ∀ x y, (hermModel S).mul x y = hermMul S x y := fun x y => rfl
    refine HermD.ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [HermD.mul_entry, HermD.of_00, HermD.of_11, HermD.of_22, HermD.of_12, HermD.of_20,
        HermD.of_01, HermD.of_21, HermD.of_02, HermD.of_10, J.mul_re, J.mul_im, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hB, hm, hermMul_apply,
        hermForm_apply, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_add, map_sub,
        map_smul, hP, star_mul]
    · linear_combination (norm := module) (-2⁻¹ : ℝ) • h2 z.im.2.2.2.2 w.im.2.2.2.2 -
        (2⁻¹ : ℝ) • h1 z.im.2.2.2.1 w.im.2.2.2.1
    · linear_combination (norm := module) (-2⁻¹ : ℝ) • h2 z.im.2.2.1 w.im.2.2.1 -
        (2⁻¹ : ℝ) • h1 z.im.2.2.2.2 w.im.2.2.2.2
    · linear_combination (norm := module) (-2⁻¹ : ℝ) • h2 z.im.2.2.2.1 w.im.2.2.2.1 -
        (2⁻¹ : ℝ) • h1 z.im.2.2.1 w.im.2.2.1
    all_goals module

end Herm

/-! ### The three rows -/

/-- `carrierR.J` is the Jordan algebra of the symmetric real `3 × 3` matrices. -/
def equivR : JordanEquiv ℝ carrierR.J (HermD ℝ) :=
  hermEquiv (compOne ℝ) (LinearEquiv.refl ℝ ℝ)
    (fun x y => by change x * y = star (x * y); rw [star_trivial])
    (fun x y => by
      change star x * y + star y * x = (2 * (x * y)) * 1; simp only [star_trivial]; ring)
    (fun x y => by
      change x * star y + y * star x = (2 * (x * y)) * 1; simp only [star_trivial]; ring)
    LinearMap.id rfl fun d _ => by simp

/-- `carrierC.J` is the Jordan algebra of the Hermitian complex `3 × 3` matrices. -/
def equivC : JordanEquiv ℝ carrierC.J (HermD ℂ) :=
  hermEquiv (compTwo ℝ) Complex.equivRealProdLm.symm
    (fun x y => by
      refine Complex.ext ?_ ?_
      · simp [compTwo]
      · simp [compTwo]; ring)
    (fun x y => by
      refine Complex.ext ?_ ?_ <;> simp [compTwo] <;> ring)
    (fun x y => by
      refine Complex.ext ?_ ?_ <;> simp [compTwo] <;> ring)
    Complex.reLm rfl fun d hd => by
      have h : d.im = 0 := by
        have := congrArg Complex.im hd
        simp at this
        linarith
      refine Complex.ext ?_ ?_ <;> simp [h]

private instance : StarModule ℝ ℍ[ℝ] :=
  ⟨fun r x => by rw [star_trivial r]; exact Quaternion.star_smul r x⟩

/-- `carrierH.J` is the Jordan algebra of the Hermitian quaternionic `3 × 3` matrices. -/
def equivH : JordanEquiv ℝ carrierH.J (HermD ℍ[ℝ]) :=
  hermEquiv (compFour ℝ) (LinearEquiv.refl ℝ ℍ[ℝ]) (fun _ _ => rfl)
    (fun x y => by
      change star x * y + star y * x = (2 * quatForm ℝ x y) • 1
      ext <;> simp [quatForm_apply] <;> ring)
    (fun x y => by
      change x * star y + y * star x = (2 * quatForm ℝ x y) • 1
      ext <;> simp [quatForm_apply] <;> ring)
    { toFun := fun x => x.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } rfl
    fun d hd => by
      have h1 := congrArg QuaternionAlgebra.imI hd
      have h2 := congrArg QuaternionAlgebra.imJ hd
      have h3 := congrArg QuaternionAlgebra.imK hd
      simp at h1 h2 h3
      ext <;> simp <;> linarith

end

end Albert27
