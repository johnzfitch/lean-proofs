/-
"How many points can a rotation separate?", Section 1 (Lemma 1.2, Reference rotation): the maps
`r_φ : x ↦ R x Rᵀ` with the rotation `R` by the angle `φ` in the coordinates `1, 2`, for all three
algebras `H₃(K)`, `K = ℂ, ℍ, 𝕆`.

`conjR` is the action of the orthogonal group `O(3)` on `H₃(K)`; real numbers commute and associate
with every octonion, so these maps are automorphisms. The reference rotation is conjugate to the
torus element `exp(φ, -φ, 0)`: the conjugation by `R(π/4) · exp(π/4, -π/4, 0)` is checked in
coordinates, for all three algebras at once.
-/
import Mathlib.LinearAlgebra.UnitaryGroup
import RotationSeparation.EigenAngle

namespace RotationSeparation

open Finset Oct

variable {K : Alg}

/-! ### Real matrices acting on `H₃(K)` -/

lemma smul_mul_oct (r : ℝ) (x y : Oct) : (r • x) * y = r • (x * y) := by
  ext1 <;> simp [smul_sub]

lemma mul_smul_oct (r : ℝ) (x y : Oct) : x * (r • y) = r • (x * y) := by
  ext1 <;> simp [smul_sub]

/-- A real matrix as a matrix of octonions. -/
noncomputable def realM (A : Matrix (Fin 3) (Fin 3) ℝ) : M3O := A.map ofR

lemma realM_mul_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (x : M3O) (i j : Fin 3) :
    (realM A * x) i j = ∑ a, A i a • x a j := by
  rw [Matrix.mul_apply]; exact sum_congr rfl fun a _ => ofR_mul _ _

lemma mul_realM_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (x : M3O) (i j : Fin 3) :
    (x * realM A) i j = ∑ a, A a j • x i a := by
  rw [Matrix.mul_apply]; exact sum_congr rfl fun a _ => mul_ofR _ _

lemma realM_assoc (A : Matrix (Fin 3) (Fin 3) ℝ) (x y : M3O) :
    realM A * x * y = realM A * (x * y) := by
  refine Matrix.ext fun i j => ?_
  rw [realM_mul_apply, Matrix.mul_apply]
  simp only [realM_mul_apply]
  simp only [Matrix.mul_apply, sum_mul, smul_sum, smul_mul_oct]
  exact sum_comm

lemma assoc_realM (A : Matrix (Fin 3) (Fin 3) ℝ) (x y : M3O) :
    x * y * realM A = x * (y * realM A) := by
  refine Matrix.ext fun i j => ?_
  rw [mul_realM_apply, Matrix.mul_apply]
  simp only [mul_realM_apply]
  simp only [Matrix.mul_apply, mul_sum, smul_sum, mul_smul_oct]
  exact sum_comm

lemma mid_realM (A : Matrix (Fin 3) (Fin 3) ℝ) (x y : M3O) :
    x * realM A * y = x * (realM A * y) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_realM_apply, realM_mul_apply, mul_sum, sum_mul, mul_smul_oct, smul_mul_oct]
  exact sum_comm

lemma realM_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) : realM A * realM B = realM (A * B) := by
  refine Matrix.ext fun i j => ?_
  rw [realM_mul_apply]
  simp only [realM, Matrix.map_apply, ofR_smul, Matrix.mul_apply, Fin.sum_univ_three, ofR_add]

lemma realM_one : realM 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  have h1 : ofR 1 = 1 := by ext1 <;> simp
  have h0 : ofR 0 = 0 := by ext1 <;> simp
  rw [realM, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
  split <;> assumption

lemma one_mul_M3O (x : M3O) : 1 * x = x := by
  rw [← realM_one]
  refine Matrix.ext fun i j => ?_
  rw [realM_mul_apply]; simp [Matrix.one_apply]

lemma mul_one_M3O (x : M3O) : x * 1 = x := by
  rw [← realM_one]
  refine Matrix.ext fun i j => ?_
  rw [mul_realM_apply]; simp [Matrix.one_apply]

lemma realM_star (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (realM A).conjTranspose = realM A.transpose := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.conjTranspose_apply, realM, realM, Matrix.map_apply, Matrix.map_apply, star_ofR,
    Matrix.transpose_apply]

/-- The map `x ↦ A x Aᵀ` for a real matrix `A`. -/
noncomputable def rotR (A : Matrix (Fin 3) (Fin 3) ℝ) (x : M3O) : M3O :=
  realM A * x * realM A.transpose

lemma rotR_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (x : M3O) (i j : Fin 3) :
    rotR A x i j = ∑ b, ∑ a, (A i a * A j b) • x a b := by
  rw [rotR, mul_realM_apply]
  refine sum_congr rfl fun b _ => ?_
  rw [realM_mul_apply, smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [smul_smul, Matrix.transpose_apply, mul_comm]

lemma rotR_mem (A : Matrix (Fin 3) (Fin 3) ℝ) {x : M3O} (hx : x ∈ H3 K) : rotR A x ∈ H3 K := by
  constructor
  · rw [rotR, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, realM_star, realM_star, hx.1,
      Matrix.transpose_transpose, realM_assoc]
  · intro i j
    rw [rotR_apply]
    exact K.sub.sum_mem fun b _ => K.sub.sum_mem fun a _ => K.sub.smul_mem _ (hx.2 _ _)

lemma rotR_mul_apply (A B : Matrix (Fin 3) (Fin 3) ℝ) (x : M3O) :
    rotR (A * B) x = rotR A (rotR B x) := by
  rw [rotR, rotR, rotR, Matrix.transpose_mul, ← realM_mul, ← realM_mul, assoc_realM (B.transpose),
    ← realM_assoc A, realM_assoc A, assoc_realM, assoc_realM, realM_assoc, realM_assoc,
    realM_assoc]

lemma rotR_one (x : M3O) : rotR 1 x = x := by
  rw [rotR, Matrix.transpose_one, realM_one, one_mul_M3O, mul_one_M3O]

/-- `(A x Aᵀ)(A y Aᵀ) = A (x y) Aᵀ` for an orthogonal matrix `A`. -/
lemma rotR_mul {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose * A = 1) (x y : M3O) :
    rotR A x * rotR A y = rotR A (x * y) := by
  have h : realM A.transpose * (realM A * y * realM A.transpose) = y * realM A.transpose := by
    rw [realM_assoc, ← realM_assoc, realM_mul, hA, realM_one, one_mul_M3O]
  rw [rotR, mid_realM, rotR, h, realM_assoc, rotR, ← assoc_realM, realM_assoc]

lemma rotR_add (A : Matrix (Fin 3) (Fin 3) ℝ) (x y : M3O) :
    rotR A (x + y) = rotR A x + rotR A y := by rw [rotR, mul_add, add_mul]; rfl

lemma rotR_smul (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (x : M3O) :
    rotR A (r • x) = r • rotR A x := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.smul_apply, rotR_apply, rotR_apply, smul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [smul_sum]
  exact sum_congr rfl fun a _ => smul_comm (A i a * A j b) r (x a b)

/-- `x ↦ A x Aᵀ` as a linear map of `H₃(K)`. -/
noncomputable def rotL (K : Alg) (A : Matrix (Fin 3) (Fin 3) ℝ) : H3 K →ₗ[ℝ] H3 K where
  toFun x := ⟨rotR A x.1, rotR_mem A x.2⟩
  map_add' _ _ := Subtype.ext (rotR_add _ _ _)
  map_smul' _ _ := Subtype.ext (rotR_smul _ _ _)

/-- The automorphism `x ↦ A x Aᵀ` of `H₃(K)` for an orthogonal matrix `A`. -/
noncomputable def conjR (K : Alg) (A : Matrix.orthogonalGroup (Fin 3) ℝ) : AutJ K :=
  ⟨LinearEquiv.ofLinearMap (rotL K A.1) (rotL K A.1.transpose)
    (LinearMap.ext fun x => Subtype.ext (by
      change rotR A.1 (rotR A.1.transpose x.1) = x.1
      rw [← rotR_mul_apply, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 A.2, rotR_one]))
    (LinearMap.ext fun x => Subtype.ext (by
      change rotR A.1.transpose (rotR A.1 x.1) = x.1
      rw [← rotR_mul_apply, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 A.2, rotR_one])),
    fun x y => Subtype.ext (by
      have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 A.2
      change rotR A.1 (jmul x.1 y.1) = jmul (rotR A.1 x.1) (rotR A.1 y.1)
      rw [jmul, rotR_smul, rotR_add, jmul, rotR_mul h, rotR_mul h])⟩

lemma conjR_apply (A : Matrix.orthogonalGroup (Fin 3) ℝ) (x : H3 K) :
    (conjR K A x).1 = rotR A.1 x.1 := rfl

lemma conjR_mul (A B : Matrix.orthogonalGroup (Fin 3) ℝ) :
    conjR K (A * B) = conjR K A * conjR K B :=
  Subtype.ext (LinearEquiv.ext fun x => Subtype.ext (rotR_mul_apply A.1 B.1 x.1))

/-! ### The reference rotation -/

/-- The rotation `R` of `ℝ³` by the angle `φ` in the coordinates `1, 2`. -/
noncomputable def Rmat (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, 1]

lemma Rmat_mul (φ ψ : ℝ) : Rmat φ * Rmat ψ = Rmat (φ + ψ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [Rmat, Real.cos_add, Real.sin_add] <;> ring

lemma Rmat_transpose (φ : ℝ) : (Rmat φ).transpose = Rmat (-φ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rmat]

lemma Rmat_zero : Rmat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rmat]

/-- `Rmat φ` as an element of the orthogonal group. -/
noncomputable def Rorth (φ : ℝ) : Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨Rmat φ, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 (by
    change Rmat φ * (Rmat φ).transpose = 1
    rw [Rmat_transpose, Rmat_mul, add_neg_cancel, Rmat_zero])⟩

/-- The reference rotation `r_φ : x ↦ R x Rᵀ` of `H₃(K)`. -/
noncomputable def refRot (K : Alg) (φ : ℝ) : AutJ K := conjR K (Rorth φ)

lemma refRot_apply (φ : ℝ) (x : H3 K) :
    (refRot K φ x).1 = realM (Rmat φ) * x.1 * realM (Rmat φ).transpose := rfl

lemma refRot_add (φ ψ : ℝ) : refRot K (φ + ψ) = refRot K φ * refRot K ψ := by
  rw [refRot, refRot, refRot, ← conjR_mul]
  congr 1
  exact Subtype.ext (Rmat_mul φ ψ).symm

lemma refRot_zero : refRot K 0 = 1 := by
  refine Subtype.ext (LinearEquiv.ext fun x => Subtype.ext ?_)
  change rotR (Rmat 0) x.1 = x.1
  rw [Rmat_zero, rotR_one]

lemma refRot_pow (φ : ℝ) (n : ℕ) : refRot K φ ^ n = refRot K (n * φ) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, refRot_zero]
  | succ n ih => rw [pow_succ, ih, ← refRot_add]; congr 1; push_cast; ring

/-- `r_φ` in the entries of a matrix. -/
lemma rotR_Rmat (φ : ℝ) (x : M3O) :
    rotR (Rmat φ) x 0 0 = (Real.cos φ * Real.cos φ) • x 0 0 - (Real.cos φ * Real.sin φ) • x 0 1 -
      (Real.sin φ * Real.cos φ) • x 1 0 + (Real.sin φ * Real.sin φ) • x 1 1 ∧
    rotR (Rmat φ) x 1 1 = (Real.sin φ * Real.sin φ) • x 0 0 + (Real.sin φ * Real.cos φ) • x 0 1 +
      (Real.cos φ * Real.sin φ) • x 1 0 + (Real.cos φ * Real.cos φ) • x 1 1 ∧
    rotR (Rmat φ) x 2 2 = x 2 2 ∧
    rotR (Rmat φ) x 0 1 = (Real.cos φ * Real.sin φ) • x 0 0 + (Real.cos φ * Real.cos φ) • x 0 1 -
      (Real.sin φ * Real.sin φ) • x 1 0 - (Real.sin φ * Real.cos φ) • x 1 1 ∧
    rotR (Rmat φ) x 1 0 = (Real.cos φ * Real.sin φ) • x 0 0 - (Real.sin φ * Real.sin φ) • x 0 1 +
      (Real.cos φ * Real.cos φ) • x 1 0 - (Real.sin φ * Real.cos φ) • x 1 1 ∧
    rotR (Rmat φ) x 1 2 = Real.sin φ • x 0 2 + Real.cos φ • x 1 2 ∧
    rotR (Rmat φ) x 2 1 = Real.sin φ • x 2 0 + Real.cos φ • x 2 1 ∧
    rotR (Rmat φ) x 0 2 = Real.cos φ • x 0 2 - Real.sin φ • x 1 2 ∧
    rotR (Rmat φ) x 2 0 = Real.cos φ • x 2 0 - Real.sin φ • x 2 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [rotR_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three] <;>
    simp only [Rmat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.cons_val_fin_one, mul_zero, zero_mul, zero_smul, mul_one, one_mul,
      one_smul, neg_mul, mul_neg, neg_neg, neg_smul, add_zero, zero_add] <;>
    module

/-! ### The three spaces of Lemma 1.2 -/

/-- The matrix with the `(1,2)` entry `a` and the `(2,1)` entry `ā`. -/
noncomputable def X12 (a : Oct) : M3O := !![0, a, 0; star a, 0, 0; 0, 0, 0]

/-- The matrix with the `(1,3)` entry `a` and the `(3,1)` entry `ā`. -/
noncomputable def X13 (a : Oct) : M3O := !![0, 0, a; 0, 0, 0; star a, 0, 0]

/-- The matrix with the `(2,3)` entry `a` and the `(3,2)` entry `ā`. -/
noncomputable def X23 (a : Oct) : M3O := !![0, 0, 0; 0, 0, a; 0, star a, 0]

lemma rotR_Rmat_ext (φ : ℝ) (x y : M3O)
    (h00 : (Real.cos φ * Real.cos φ) • x 0 0 - (Real.cos φ * Real.sin φ) • x 0 1 -
      (Real.sin φ * Real.cos φ) • x 1 0 + (Real.sin φ * Real.sin φ) • x 1 1 = y 0 0)
    (h11 : (Real.sin φ * Real.sin φ) • x 0 0 + (Real.sin φ * Real.cos φ) • x 0 1 +
      (Real.cos φ * Real.sin φ) • x 1 0 + (Real.cos φ * Real.cos φ) • x 1 1 = y 1 1)
    (h22 : x 2 2 = y 2 2)
    (h01 : (Real.cos φ * Real.sin φ) • x 0 0 + (Real.cos φ * Real.cos φ) • x 0 1 -
      (Real.sin φ * Real.sin φ) • x 1 0 - (Real.sin φ * Real.cos φ) • x 1 1 = y 0 1)
    (h10 : (Real.cos φ * Real.sin φ) • x 0 0 - (Real.sin φ * Real.sin φ) • x 0 1 +
      (Real.cos φ * Real.cos φ) • x 1 0 - (Real.sin φ * Real.cos φ) • x 1 1 = y 1 0)
    (h12 : Real.sin φ • x 0 2 + Real.cos φ • x 1 2 = y 1 2)
    (h21 : Real.sin φ • x 2 0 + Real.cos φ • x 2 1 = y 2 1)
    (h02 : Real.cos φ • x 0 2 - Real.sin φ • x 1 2 = y 0 2)
    (h20 : Real.cos φ • x 2 0 - Real.sin φ • x 2 1 = y 2 0) :
    realM (Rmat φ) * x * realM (Rmat φ).transpose = y := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := rotR_Rmat φ x
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact k1.trans h00
  · exact k4.trans h01
  · exact k8.trans h02
  · exact k5.trans h10
  · exact k2.trans h11
  · exact k6.trans h12
  · exact k9.trans h20
  · exact k7.trans h21
  · exact k3.trans h22

lemma ofR_zero : ofR 0 = 0 := by ext1 <;> simp

/-- **Lemma 1.2 (Reference rotation)**, the fixed space: `r_φ` fixes `E₁₁ + E₂₂ - 2 E₃₃` and the
matrices whose only entries are an imaginary `a` at `(1,2)` and `ā` at `(2,1)`. Together they span
a space of dimension `1 + (d - 1) = d`. -/
theorem refRot_fixed (φ : ℝ) :
    realM (Rmat φ) * realM !![1, 0, 0; 0, 1, 0; 0, 0, -2] * realM (Rmat φ).transpose =
      realM !![1, 0, 0; 0, 1, 0; 0, 0, -2] ∧
    ∀ a : Oct, a.re = 0 → realM (Rmat φ) * X12 a * realM (Rmat φ).transpose = X12 a := by
  have h := Real.cos_sq_add_sin_sq φ
  constructor
  · refine rotR_Rmat_ext φ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [realM, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one, ofR_zero, smul_zero,
        sub_zero, add_zero, sub_self, ofR_smul, mul_one, ofR_add]
    · congr 1; linarith
    · congr 1; linarith
    · rw [mul_comm]; exact sub_self _
    · rw [mul_comm]; exact sub_self _
  · intro a ha
    have hs : star a = -a := by
      ext1
      · rw [fst_star, fst_neg, Quaternion.star_eq_neg.2 ha]
      · simp
    have h1 : (Real.cos φ * Real.cos φ) • a + (Real.sin φ * Real.sin φ) • a = a := by
      rw [← add_smul, ← sq, ← sq, h, one_smul]
    refine rotR_Rmat_ext φ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [X12, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one, smul_zero, sub_zero,
        add_zero, zero_add, zero_sub, hs, smul_neg]
    · module
    · module
    · rw [sub_neg_eq_add]; exact h1
    · rw [← neg_add, add_comm]; exact congrArg _ h1

/-- Lemma 1.2, the space of the `(1,3)` and `(2,3)` entries: for every `a` the reference rotation
turns the plane of `X13 a` and `X23 a` by `φ`. An orthonormal basis of `K` gives `d` planes. -/
theorem refRot_turn_one (φ : ℝ) (a : Oct) :
    realM (Rmat φ) * X13 a * realM (Rmat φ).transpose =
      Real.cos φ • X13 a + Real.sin φ • X23 a ∧
    realM (Rmat φ) * X23 a * realM (Rmat φ).transpose =
      -Real.sin φ • X13 a + Real.cos φ • X23 a := by
  constructor <;>
    (refine rotR_Rmat_ext φ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [X13, X23])

/-- Lemma 1.2, the plane of `E₁₁ - E₂₂` and `E₁₂ + E₂₁`: the reference rotation turns it by `2φ`. -/
theorem refRot_turn_two (φ : ℝ) :
    realM (Rmat φ) * realM !![1, 0, 0; 0, -1, 0; 0, 0, 0] * realM (Rmat φ).transpose =
      Real.cos (2 * φ) • realM !![1, 0, 0; 0, -1, 0; 0, 0, 0] +
        Real.sin (2 * φ) • realM !![0, 1, 0; 1, 0, 0; 0, 0, 0] ∧
    realM (Rmat φ) * realM !![0, 1, 0; 1, 0, 0; 0, 0, 0] * realM (Rmat φ).transpose =
      -Real.sin (2 * φ) • realM !![1, 0, 0; 0, -1, 0; 0, 0, 0] +
        Real.cos (2 * φ) • realM !![0, 1, 0; 1, 0, 0; 0, 0, 0] := by
  have h1 := Real.cos_two_mul' φ
  have h2 := Real.sin_two_mul φ
  have key : ∀ A B C : Matrix (Fin 3) (Fin 3) ℝ, ∀ r s : ℝ,
      Rmat φ * A * (Rmat φ).transpose = r • B + s • C →
      realM (Rmat φ) * realM A * realM (Rmat φ).transpose = r • realM B + s • realM C := by
    intro A B C r s h
    rw [realM_mul, realM_mul, h]
    refine Matrix.ext fun i j => ?_
    simp only [realM, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, ofR_smul, ofR_add,
      smul_eq_mul]
  constructor <;> refine key _ _ _ _ _ ?_ <;> ext i j <;> rw [h1, h2] <;>
    fin_cases i <;> fin_cases j <;>
    simp [Rmat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-! ### The reference rotation is conjugate to a torus element -/

lemma cpt_star (s : Fin 4) (x : Oct) :
    cpt s (star x) = if s = 0 then (starRingEnd ℂ) (cpt 0 x) else -cpt s x := by
  fin_cases s <;> refine Complex.ext ?_ ?_ <;> simp [cpt]

lemma cpt_ofR (s : Fin 4) (r : ℝ) : cpt s (ofR r) = if s = 0 then (r : ℂ) else 0 := by
  fin_cases s <;> refine Complex.ext ?_ ?_ <;> simp [cpt, ofR]

lemma herm_entry (x : H3 K) (i j : Fin 3) : x.1 i j = star (x.1 j i) :=
  (congrFun (congrFun x.2.1 i) j).symm

lemma herm_diag (x : H3 K) (i : Fin 3) : x.1 i i = ofR (dg x.1 i) :=
  star_eq_self (herm_entry x i i).symm

lemma re_smul_oct (r : ℝ) (x : Oct) : (r • x).re = r * x.re := by simp
lemma re_sub_oct (x y : Oct) : (x - y).re = x.re - y.re := by simp
lemma re_star_oct (x : Oct) : (star x).re = x.re := by simp
lemma re_cpt (x : Oct) : x.re = (cpt 0 x).re := rfl
lemma cpt_sub (s : Fin 4) (x y : Oct) : cpt s (x - y) = cpt s x - cpt s y := by
  fin_cases s <;> rfl

/-- `r_φ` in coordinates, the diagonal. -/
lemma dg_refRot (φ : ℝ) (x : H3 K) :
    dg (refRot K φ x).1 0 = Real.cos φ ^ 2 * dg x.1 0 -
      2 * (Real.cos φ * Real.sin φ) * (co (2, 0) x.1).re + Real.sin φ ^ 2 * dg x.1 1 ∧
    dg (refRot K φ x).1 1 = Real.sin φ ^ 2 * dg x.1 0 +
      2 * (Real.cos φ * Real.sin φ) * (co (2, 0) x.1).re + Real.cos φ ^ 2 * dg x.1 1 ∧
    dg (refRot K φ x).1 2 = dg x.1 2 := by
  obtain ⟨k1, k2, k3, -⟩ := rotR_Rmat φ x.1
  have h10 := herm_entry x 1 0
  have hco : (co (2, 0) x.1).re = (x.1 0 1).re := rfl
  rw [hco]
  refine ⟨?_, ?_, ?_⟩
  · refine (congrArg Oct.re k1).trans ?_
    rw [h10]
    simp only [re_add, re_sub_oct, re_smul_oct, re_star_oct, dg]; ring
  · refine (congrArg Oct.re k2).trans ?_
    rw [h10]
    simp only [re_add, re_smul_oct, re_star_oct, dg]; ring
  · exact congrArg Oct.re k3

/-- `r_φ` in coordinates, the entries outside the diagonal. -/
lemma co_refRot (φ : ℝ) (x : H3 K) :
    co (0, 0) (refRot K φ x).1 = Real.sin φ • (starRingEnd ℂ) (co (1, 0) x.1) +
      Real.cos φ • co (0, 0) x.1 ∧
    co (1, 0) (refRot K φ x).1 = Real.cos φ • co (1, 0) x.1 -
      Real.sin φ • (starRingEnd ℂ) (co (0, 0) x.1) ∧
    co (2, 0) (refRot K φ x).1 = ((Real.cos φ * Real.sin φ * (dg x.1 0 - dg x.1 1) : ℝ) : ℂ) +
      Real.cos φ ^ 2 • co (2, 0) x.1 - Real.sin φ ^ 2 • (starRingEnd ℂ) (co (2, 0) x.1) ∧
    ∀ s : Fin 4, s ≠ 0 →
      co (0, s) (refRot K φ x).1 = Real.cos φ • co (0, s) x.1 - Real.sin φ • co (1, s) x.1 ∧
      co (1, s) (refRot K φ x).1 = Real.cos φ • co (1, s) x.1 + Real.sin φ • co (0, s) x.1 ∧
      co (2, s) (refRot K φ x).1 = co (2, s) x.1 := by
  obtain ⟨-, -, -, k4, -, k6, -, -, k9⟩ := rotR_Rmat φ x.1
  rw [herm_entry x 0 2] at k6
  rw [herm_entry x 2 1] at k9
  rw [herm_entry x 1 0, herm_diag x 0, herm_diag x 1] at k4
  have e0 : ∀ s, co (0, s) (refRot K φ x).1 = cpt s (rotR (Rmat φ) x.1 1 2) := fun _ => rfl
  have e1 : ∀ s, co (1, s) (refRot K φ x).1 = cpt s (rotR (Rmat φ) x.1 2 0) := fun _ => rfl
  have e2 : ∀ s, co (2, s) (refRot K φ x).1 = cpt s (rotR (Rmat φ) x.1 0 1) := fun _ => rfl
  have f0 : ∀ s, co (0, s) x.1 = cpt s (x.1 1 2) := fun _ => rfl
  have f1 : ∀ s, co (1, s) x.1 = cpt s (x.1 2 0) := fun _ => rfl
  have f2 : ∀ s, co (2, s) x.1 = cpt s (x.1 0 1) := fun _ => rfl
  refine ⟨?_, ?_, ?_, fun s hs => ⟨?_, ?_, ?_⟩⟩
  · rw [e0, k6, cpt_add, cpt_smul, cpt_smul, cpt_star, f0, f1]; rfl
  · rw [e1, k9, cpt_sub, cpt_smul, cpt_smul, cpt_star, f0, f1]; rfl
  · rw [e2, k4, cpt_sub, cpt_sub, cpt_add, cpt_smul, cpt_smul, cpt_smul, cpt_smul, cpt_star,
      cpt_ofR, cpt_ofR, f2]
    simp only [ite_true, Complex.real_smul]
    push_cast; ring
  · rw [e0, k6, cpt_add, cpt_smul, cpt_smul, cpt_star, f0, f1, ite_eq_right hs, smul_neg]
    abel
  · rw [e1, k9, cpt_sub, cpt_smul, cpt_smul, cpt_star, f0, f1, ite_eq_right hs, smul_neg,
      sub_neg_eq_add]
  · rw [e2, k4, cpt_sub, cpt_sub, cpt_add, cpt_smul, cpt_smul, cpt_smul, cpt_smul, cpt_star,
      cpt_ofR, cpt_ofR, f2, ite_eq_right hs, ite_eq_right hs, ite_eq_right hs]
    have h := Real.cos_sq_add_sin_sq φ
    have h' : ((Real.cos φ * Real.cos φ : ℝ) : ℂ) + ((Real.sin φ * Real.sin φ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add, ← sq, ← sq, h, Complex.ofReal_one]
    simp only [Complex.real_smul]
    linear_combination (cpt s (x.1 0 1)) * h'

lemma ang_tref_all (s : Fin 4) (hs : s ≠ 0) :
    (∀ φ, ang (2, s) (tref φ) = 0) ∧
      ((∀ φ, ang (0, s) (tref φ) = -φ ∧ ang (1, s) (tref φ) = φ) ∨
        ∀ φ, ang (0, s) (tref φ) = φ ∧ ang (1, s) (tref φ) = -φ) := by
  have h := fun φ => ang_values (tref φ)
  fin_cases s
  · exact absurd rfl hs
  · refine ⟨fun φ => (h φ).2.2.2.2.2.1.trans ?_, Or.inl fun φ => ⟨(h φ).2.2.2.1.trans ?_,
      (h φ).2.2.2.2.1.trans ?_⟩⟩ <;> simp [tref]
  · refine ⟨fun φ => (h φ).2.2.2.2.2.2.2.2.1.trans ?_, Or.inl fun φ =>
      ⟨(h φ).2.2.2.2.2.2.1.trans ?_, (h φ).2.2.2.2.2.2.2.1.trans ?_⟩⟩ <;> simp [tref]
  · refine ⟨fun φ => (h φ).2.2.2.2.2.2.2.2.2.2.2.trans ?_, Or.inr fun φ =>
      ⟨(h φ).2.2.2.2.2.2.2.2.2.1.trans ?_, (h φ).2.2.2.2.2.2.2.2.2.2.1.trans ?_⟩⟩ <;> simp [tref]

/-- The conjugating automorphism `R(π/4) · exp(π/4, -π/4, 0)`. -/
noncomputable def refConj (K : Alg) : AutJ K :=
  refRot K (Real.pi / 4) * torAut K (tref (Real.pi / 4))

/-- `h r_φ = exp(φ, -φ, 0) h` for `h = R(π/4) · exp(π/4, -π/4, 0)`. -/
lemma refConj_mul (K : Alg) (φ : ℝ) :
    refConj K * refRot K φ = torAut K (tref φ) * refConj K := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  change refRot K (Real.pi / 4) (torAut K (tref (Real.pi / 4)) (refRot K φ x)) =
    torAut K (tref φ) (refRot K (Real.pi / 4) (torAut K (tref (Real.pi / 4)) x))
  have hc : ∀ (t : Fin 4 → ℝ) (y : H3 K) (w : Pl),
      co w (torAut K t y).1 = circ (ang w t) * co w y.1 := co_torM
  have hd : ∀ (t : Fin 4 → ℝ) (y : H3 K) (i : Fin 3), dg (torAut K t y).1 i = dg y.1 i :=
    fun t y i => congrFun (dg_torM t y) i
  obtain ⟨p0, p1, p2⟩ := dg_refRot φ x
  obtain ⟨q0, q1, q2, q3⟩ := co_refRot φ x
  obtain ⟨p0', p1', p2'⟩ := dg_refRot (Real.pi / 4) (torAut K (tref (Real.pi / 4)) (refRot K φ x))
  obtain ⟨q0', q1', q2', q3'⟩ :=
    co_refRot (Real.pi / 4) (torAut K (tref (Real.pi / 4)) (refRot K φ x))
  obtain ⟨r0, r1, r2⟩ := dg_refRot (Real.pi / 4) (torAut K (tref (Real.pi / 4)) x)
  obtain ⟨s0, s1, s2, s3⟩ := co_refRot (Real.pi / 4) (torAut K (tref (Real.pi / 4)) x)
  obtain ⟨a0, a1, a2⟩ := ang_tref φ
  obtain ⟨b0, b1, b2⟩ := ang_tref (Real.pi / 4)
  have hπ : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  have hcs := Real.cos_sq_add_sin_sq φ
  have h2c := Real.cos_two_mul' φ
  have h2s := Real.sin_two_mul φ
  simp only [hc, hd, b0, b1, b2, hπ, p0, p1, p2, q0, q1, q2, Real.cos_pi_div_four,
    Real.sin_pi_div_four] at p0' p1' p2' q0' q1' q2' r0 r1 r2 s0 s1 s2
  refine H3.ext_coord (funext fun i => ?_) fun w => ?_
  · rw [hd]
    fin_cases i
    · refine p0'.trans (Eq.trans ?_ r0.symm)
      generalize √2 / 2 = r
      simp only [circ_re, circ_im, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im,
        Complex.sub_im, Complex.smul_re, Complex.smul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Real.cos_pi_div_two, Real.sin_pi_div_two, smul_eq_mul]
      linear_combination (r ^ 2 * (dg x.1 0 + dg x.1 1) + 2 * r ^ 2 * (co (2, 0) x.1).im) * hcs
    · refine p1'.trans (Eq.trans ?_ r1.symm)
      generalize √2 / 2 = r
      simp only [circ_re, circ_im, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im,
        Complex.sub_im, Complex.smul_re, Complex.smul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Real.cos_pi_div_two, Real.sin_pi_div_two, smul_eq_mul]
      linear_combination (r ^ 2 * (dg x.1 0 + dg x.1 1) - 2 * r ^ 2 * (co (2, 0) x.1).im) * hcs
    · exact p2'.trans r2.symm
  · rw [hc]
    obtain ⟨k, s⟩ := w
    by_cases h0 : s = 0
    · subst h0
      fin_cases k
      · refine q0'.trans (Eq.trans ?_ (congrArg _ s0.symm))
        change _ = circ (ang (0, 0) (tref φ)) * _
        rw [a0]
        generalize √2 / 2 = r
        refine Complex.ext ?_ ?_ <;>
          simp only [circ_re, circ_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
            Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.smul_re, Complex.smul_im,
            Complex.conj_re, Complex.conj_im, Real.cos_neg, Real.sin_neg, smul_eq_mul,
            Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring
      · refine q1'.trans (Eq.trans ?_ (congrArg _ s1.symm))
        change _ = circ (ang (1, 0) (tref φ)) * _
        rw [a1]
        generalize √2 / 2 = r
        refine Complex.ext ?_ ?_ <;>
          simp only [circ_re, circ_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
            Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.smul_re, Complex.smul_im,
            Complex.conj_re, Complex.conj_im, Real.cos_neg, Real.sin_neg, smul_eq_mul,
            Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring
      · refine q2'.trans (Eq.trans ?_ (congrArg _ s2.symm))
        change _ = circ (ang (2, 0) (tref φ)) * _
        rw [a2]
        generalize √2 / 2 = r
        refine Complex.ext ?_ ?_ <;>
          simp only [circ_re, circ_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
            Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.smul_re, Complex.smul_im,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul,
            Real.cos_pi_div_two, Real.sin_pi_div_two, h2c, h2s] <;> ring
    · obtain ⟨u0, u1, u2⟩ := q3 s h0
      obtain ⟨v0, v1, v2⟩ := q3' s h0
      obtain ⟨w0, w1, w2⟩ := s3 s h0
      obtain ⟨c2, c1⟩ := ang_tref_all s h0
      simp only [hc, u0, u1, u2, c2, circ_zero, one_mul] at v0 v1 v2 w0 w1 w2
      fin_cases k
      · refine v0.trans (Eq.trans ?_ (congrArg _ w0.symm))
        change _ = circ (ang (0, s) (tref φ)) * _
        rcases c1 with c1 | c1 <;> rw [(c1 φ).1, (c1 _).1, (c1 _).2] <;>
          refine Complex.ext ?_ ?_ <;>
          simp only [circ_re, circ_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
            Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.smul_re, Complex.smul_im,
            Real.cos_neg, Real.sin_neg, smul_eq_mul, Real.cos_pi_div_four,
            Real.sin_pi_div_four] <;> ring
      · refine v1.trans (Eq.trans ?_ (congrArg _ w1.symm))
        change _ = circ (ang (1, s) (tref φ)) * _
        rcases c1 with c1 | c1 <;> rw [(c1 φ).2, (c1 _).1, (c1 _).2] <;>
          refine Complex.ext ?_ ?_ <;>
          simp only [circ_re, circ_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
            Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.smul_re, Complex.smul_im,
            Real.cos_neg, Real.sin_neg, smul_eq_mul, Real.cos_pi_div_four,
            Real.sin_pi_div_four] <;> ring
      · refine v2.trans (Eq.trans ?_ (congrArg _ w2.symm))
        change _ = circ (ang (2, s) (tref φ)) * _
        rw [c2, circ_zero, one_mul]

/-- `r_φ` is conjugate to `exp(φ, -φ, 0)`. -/
lemma refRot_eq (K : Alg) (φ : ℝ) :
    refRot K φ = (refConj K)⁻¹ * torAut K (tref φ) * (refConj K)⁻¹⁻¹ := by
  rw [inv_inv, mul_assoc, ← refConj_mul, inv_mul_cancel_left]

/-- **Lemma 1.2 (Reference rotation)**: for every `K` and `φ` the map `r_φ` is a rotation, and it is
joined to the identity by the path `s ↦ r_{sφ}` of automorphisms. -/
theorem isRot_refRot (K : Alg) (φ : ℝ) : IsRot (refRot K φ) ∧ InIdentityComponent (refRot K φ) :=
  have h : IsRot (refRot K φ) := ⟨(refConj K)⁻¹, tref φ, tref_mem K φ, refRot_eq K φ⟩
  ⟨h, h.path⟩

/-- Lemma 1.2, the defect (equation (2)):
`Δ(r_φ) = (2d (1 - cos φ) + 2 (1 - cos 2φ)) / (3d + 2)`. -/
theorem defectJ_refRot (K : Alg) (φ : ℝ) : defectJ (refRot K φ) = Dref K.d φ := by
  rw [refRot_eq, defectJ_conj, defectJ_torAut, defT_tref]

/-- Lemma 1.2, the trace: `tr (r_φ|_V) = d + 2 d cos φ + 2 cos 2φ`. -/
theorem trace_refRot (K : Alg) (φ : ℝ) : LinearMap.trace ℝ (VJ K) (onV (refRot K φ)) =
    K.d + 2 * K.d * Real.cos φ + 2 * Real.cos (2 * φ) := by
  have hn := n_pos K
  have hn' : (K.n : ℝ) = 3 * K.d + 2 := by rw [Alg.n]; push_cast; ring
  rw [trace_onV, defectJ_refRot, Dref, ← hn', mul_sub, mul_div_cancel₀ _ hn.ne', hn']; ring

/-- Lemma 1.2: the derivative of `φ ↦ Δ_φ` is `(2 d sin φ + 4 sin 2φ) / n`; `Δ_φ` increases on
`[0, π/2]`. -/
theorem deriv_Dref (d : ℕ) : (∀ φ, HasDerivAt (Dref d)
    ((2 * d * Real.sin φ + 4 * Real.sin (2 * φ)) / (3 * d + 2)) φ) ∧
    StrictMonoOn (Dref d) (Set.Icc 0 (Real.pi / 2)) := by
  refine ⟨fun φ => ?_, strictMonoOn_Dref d⟩
  have h1 := ((Real.hasDerivAt_cos φ).const_sub 1).const_mul (2 * (d : ℝ))
  have h2 : HasDerivAt (fun x => 2 * (1 - Real.cos (2 * x))) (4 * Real.sin (2 * φ)) φ := by
    have h3 : HasDerivAt (fun x : ℝ => 2 * x) 2 φ := by
      simpa using (hasDerivAt_id φ).const_mul (2 : ℝ)
    have h4 := (((Real.hasDerivAt_cos (2 * φ)).comp φ h3).const_sub 1).const_mul (2 : ℝ)
    have h5 : HasDerivAt (fun x => 2 * (1 - Real.cos (2 * x))) _ φ := h4
    exact h5.congr_deriv (by ring)
  have h5 : HasDerivAt (Dref d) _ φ := (h1.add h2).div_const (3 * (d : ℝ) + 2)
  exact h5.congr_deriv (by ring)

end RotationSeparation
