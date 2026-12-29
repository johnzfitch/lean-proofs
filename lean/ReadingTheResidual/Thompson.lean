/-
"Reading the Residual", Section 2.1: the Thompson metric (1) on positive definite matrices, its
characterisation by the order, congruence invariance (2), and the metric axioms.

Everything follows from one fact: `d_T(A, B) ≤ η` iff `e^{-η} A ≤ B ≤ e^{η} A`, in the Loewner
order. The square root is monotone and the inverse antitone for this order; both are proved here
for real matrices, since Mathlib states them for complex C⋆-algebras.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

namespace ReadingTheResidual

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Thompson metric (1), `d_T(A, B) = ‖log(A^{-1/2} B A^{-1/2})‖_op`. The logarithm and the
square root are taken in the functional calculus, that is, on the eigenvalues, and the norm is the
operator norm for the Euclidean norm. -/
noncomputable def thompson (A B : Matrix n n ℝ) : ℝ :=
  ‖CFC.log ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)‖

variable {A B C M G : Matrix n n ℝ}

/-! ### Square roots, inverses and the order -/

open scoped Classical in
lemma posDef_sqrt {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef :=
  isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.sqrt A hA.isStrictlyPositive)

open scoped Classical in
lemma sqrt_mul_sqrt {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg

lemma inv_mul_cancel_of_posDef (hA : A.PosDef) : A⁻¹ * A = 1 :=
  nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA.isUnit)

lemma mul_inv_cancel_of_posDef (hA : A.PosDef) : A * A⁻¹ = 1 :=
  mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA.isUnit)

lemma inv_inv_of_posDef (hA : A.PosDef) : A⁻¹⁻¹ = A :=
  nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA.isUnit)

/-- Congruence by an invertible matrix preserves the order in both directions. -/
lemma conj_le_conj_iff (hG : IsUnit G) : G * A * Gᵀ ≤ G * B * Gᵀ ↔ A ≤ B := by
  rw [le_iff, le_iff, ← sub_mul, ← mul_sub]
  exact IsUnit.posSemidef_star_right_conjugate_iff hG

omit [Fintype n] [DecidableEq n] in
lemma transpose_eq_of_posDef (hA : A.PosDef) : Aᵀ = A := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian.eq

omit [DecidableEq n] in
/-- Congruence by a positive definite matrix. -/
lemma conj_le_conj_iff' (hG : G.PosDef) : G * A * G ≤ G * B * G ↔ A ≤ B := by
  classical
  have h := conj_le_conj_iff (A := A) (B := B) hG.isUnit
  rwa [transpose_eq_of_posDef hG] at h

lemma posDef_conj (hA : A.PosDef) (hG : IsUnit G) : (G * A * Gᵀ).PosDef :=
  (IsUnit.posDef_star_right_conjugate_iff hG).2 hA

omit [DecidableEq n] in
lemma posDef_conj' (hA : A.PosDef) (hG : G.PosDef) : (G * A * G).PosDef := by
  classical
  have h := posDef_conj hA hG.isUnit
  rwa [transpose_eq_of_posDef hG] at h

/-- The inverse reverses the order: both sides say that `[[A⁻¹, 1], [1, B]]` is positive
semidefinite. -/
lemma inv_le_inv_of_le (hA : A.PosDef) (hB : B.PosDef) (h : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have := hA.inv.isUnit.invertible
  have := hB.isUnit.invertible
  have h1 := hA.inv.fromBlocks₁₁ 1 B
  have h2 := PosDef.fromBlocks₂₂ A⁻¹ 1 hB
  rw [inv_inv_of_posDef hA] at h1
  simp only [conjTranspose_one, one_mul, mul_one] at h1 h2
  exact h2.1 (h1.2 h)

omit [DecidableEq n] in
/-- The square root is monotone, in the form that is used here. If `B - A` had an eigenvector `v`
with a negative eigenvalue `μ`, then `⟨(B² - A²) v, v⟩ = μ ⟨(A + B) v, v⟩` would be negative. -/
lemma le_of_mul_self_le (hA : A.PosSemidef) (hB : B.PosDef) (h : A * A ≤ B * B) : A ≤ B := by
  classical
  have hD : (B - A).IsHermitian := hB.isHermitian.sub hA.isHermitian
  rw [le_iff, hD.posSemidef_iff_eigenvalues_nonneg]
  intro i
  set μ := hD.eigenvalues i
  set v : n → ℝ := (hD.eigenvectorBasis i).ofLp
  have hv : (B - A) *ᵥ v = μ • v := hD.mulVec_eigenvectorBasis i
  have hv0 : v ≠ 0 := by
    intro h0
    exact hD.eigenvectorBasis.toBasis.ne_zero i (by ext j; simpa [v] using congrFun h0 j)
  have hAB : (A + B).PosDef := PosDef.posSemidef_add hA hB
  have h1 : 0 < v ⬝ᵥ ((A + B) *ᵥ v) := by simpa using hAB.dotProduct_mulVec_pos hv0
  have h2 : 0 ≤ v ⬝ᵥ ((B * B - A * A) *ᵥ v) := by
    simpa using (le_iff.1 h).dotProduct_mulVec_nonneg v
  have hs : v ᵥ* (B - A) = μ • v := by
    rw [← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, hD.eq, hv]
  have h3 : B * B - A * A = B * (B - A) + (B - A) * A := by noncomm_ring
  have h4 : v ⬝ᵥ ((B * B - A * A) *ᵥ v) = μ * (v ⬝ᵥ ((A + B) *ᵥ v)) := by
    rw [h3, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv, dotProduct_add,
      dotProduct_mulVec v _ (A *ᵥ v), hs, mulVec_smul, dotProduct_smul, smul_dotProduct,
      add_mulVec, dotProduct_add]
    simp only [smul_eq_mul]; ring
  rw [h4] at h2
  exact nonneg_of_mul_nonneg_left h2 h1

/-! ### The metric and the order -/

lemma spectrum_pos (hM : M.PosDef) {x : ℝ} (hx : x ∈ spectrum ℝ M) : 0 < x :=
  hM.isStrictlyPositive.spectrum_pos hx

/-- For a positive definite `M`, `‖log M‖ ≤ η` says that `e^{-η} ≤ M ≤ e^{η}`. -/
lemma norm_log_le_iff (hM : M.PosDef) {η : ℝ} (hη : 0 ≤ η) :
    ‖CFC.log M‖ ≤ η ↔ Real.exp (-η) • 1 ≤ M ∧ M ≤ Real.exp η • 1 := by
  have hsa : IsSelfAdjoint M := hM.isHermitian
  have hc : ContinuousOn Real.log (spectrum ℝ M) :=
    Real.continuousOn_log.mono fun x hx => (spectrum_pos hM hx).ne'
  rw [CFC.log, norm_cfc_le_iff Real.log M hη hc hsa, ← Algebra.algebraMap_eq_smul_one,
    ← Algebra.algebraMap_eq_smul_one, algebraMap_le_iff_le_spectrum hsa,
    le_algebraMap_iff_spectrum_le hsa, ← forall₂_and]
  refine forall₂_congr fun x hx => ?_
  have hx0 := spectrum_pos hM hx
  rw [Real.norm_eq_abs, abs_le, Real.le_log_iff_exp_le hx0, Real.log_le_iff_le_exp hx0]

lemma sqrt_mul_smul_mul_sqrt (hA : A.PosDef) (c : ℝ) :
    CFC.sqrt A * (c • 1) * CFC.sqrt A = c • A := by
  rw [mul_smul_comm, mul_one, smul_mul_assoc, sqrt_mul_sqrt hA]

lemma sqrt_mul_inv_conj (hA : A.PosDef) (B : Matrix n n ℝ) :
    CFC.sqrt A * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A = B := by
  have h := posDef_sqrt hA
  calc _ = (CFC.sqrt A * (CFC.sqrt A)⁻¹) * B * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := by
        simp only [mul_assoc]
    _ = B := by rw [mul_inv_cancel_of_posDef h, inv_mul_cancel_of_posDef h, one_mul, mul_one]

/-- The description of the metric that the paper uses in the proof of Theorem 2.1:
`d_T(A, B) ≤ η` iff `e^{-η} A ≤ B ≤ e^{η} A`. -/
theorem thompson_le_iff (hA : A.PosDef) (hB : B.PosDef) {η : ℝ} (hη : 0 ≤ η) :
    thompson A B ≤ η ↔ Real.exp (-η) • A ≤ B ∧ B ≤ Real.exp η • A := by
  have h := posDef_sqrt hA
  rw [thompson, norm_log_le_iff (posDef_conj' hB h.inv) hη, ← conj_le_conj_iff' h,
    ← conj_le_conj_iff' h (B := Real.exp η • 1), sqrt_mul_smul_mul_sqrt hA,
    sqrt_mul_smul_mul_sqrt hA, sqrt_mul_inv_conj hA]

lemma thompson_nonneg (A B : Matrix n n ℝ) : 0 ≤ thompson A B := norm_nonneg _

lemma eq_of_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ∀ η, 0 ≤ η → (x ≤ η ↔ y ≤ η)) :
    x = y := le_antisymm ((h y hy).2 le_rfl) ((h x hx).1 le_rfl)

/-- The two bounds at the distance itself, `e^{-d} A ≤ B ≤ e^{d} A`. -/
lemma le_of_thompson (hA : A.PosDef) (hB : B.PosDef) :
    Real.exp (-thompson A B) • A ≤ B ∧ B ≤ Real.exp (thompson A B) • A :=
  (thompson_le_iff hA hB (thompson_nonneg A B)).1 le_rfl

/-- Equation (2): `d_T(G A Gᵀ, G B Gᵀ) = d_T(A, B)` for every invertible `G`. -/
theorem thompson_congruence (hA : A.PosDef) (hB : B.PosDef) (hG : IsUnit G) :
    thompson (G * A * Gᵀ) (G * B * Gᵀ) = thompson A B := by
  refine eq_of_le_iff (thompson_nonneg _ _) (thompson_nonneg _ _) fun η hη => ?_
  rw [thompson_le_iff (posDef_conj hA hG) (posDef_conj hB hG) hη, thompson_le_iff hA hB hη,
    ← smul_mul_assoc, ← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm, conj_le_conj_iff hG,
    conj_le_conj_iff hG]

omit [Fintype n] [DecidableEq n] in
lemma smul_le_iff_le_inv_smul {c : ℝ} (hc : 0 < c) : c • A ≤ B ↔ A ≤ c⁻¹ • B := by
  have h1 : B - c • A = c • (c⁻¹ • B - A) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have h2 : c⁻¹ • B - A = c⁻¹ • (B - c • A) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [le_iff, le_iff]
  exact ⟨fun h => h2 ▸ h.smul (inv_pos.2 hc).le, fun h => h1 ▸ h.smul hc.le⟩

/-- The metric is symmetric. -/
theorem thompson_comm (hA : A.PosDef) (hB : B.PosDef) : thompson A B = thompson B A := by
  refine eq_of_le_iff (thompson_nonneg _ _) (thompson_nonneg _ _) fun η hη => ?_
  rw [thompson_le_iff hA hB hη, thompson_le_iff hB hA hη, smul_le_iff_le_inv_smul (Real.exp_pos _),
    ← Real.exp_neg, neg_neg, smul_le_iff_le_inv_smul (Real.exp_pos _), ← Real.exp_neg, neg_neg,
    and_comm]

/-- The distance is zero only for equal matrices. -/
theorem thompson_eq_zero_iff (hA : A.PosDef) (hB : B.PosDef) : thompson A B = 0 ↔ A = B := by
  have h : thompson A B = 0 ↔ thompson A B ≤ 0 :=
    ⟨fun h => h.le, fun h => le_antisymm h (thompson_nonneg A B)⟩
  rw [h, thompson_le_iff hA hB le_rfl, neg_zero, Real.exp_zero, one_smul]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
lemma smul_le_smul_of_pos {c : ℝ} (hc : 0 < c) (h : A ≤ B) : c • A ≤ c • B := by
  rw [le_iff, ← smul_sub]
  exact (le_iff.1 h).smul hc.le

/-- The triangle inequality. -/
theorem thompson_triangle (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    thompson A C ≤ thompson A B + thompson B C := by
  rw [thompson_le_iff hA hC (add_nonneg (thompson_nonneg _ _) (thompson_nonneg _ _))]
  obtain ⟨h1, h2⟩ := le_of_thompson hA hB
  obtain ⟨h3, h4⟩ := le_of_thompson hB hC
  constructor
  · rw [neg_add_rev, Real.exp_add, ← smul_smul]
    exact (smul_le_smul_of_pos (Real.exp_pos _) h1).trans h3
  · rw [add_comm, Real.exp_add, ← smul_smul]
    exact h4.trans (smul_le_smul_of_pos (Real.exp_pos _) h2)

/-- `d_T(M, I) = ‖log M‖`. -/
theorem thompson_one_right (hM : M.PosDef) : thompson M 1 = ‖CFC.log M‖ := by
  rw [thompson_comm hM PosDef.one, thompson, CFC.sqrt_one, inv_one, one_mul, mul_one]

/-- The metric does not change when both matrices are inverted. -/
theorem thompson_inv (hA : A.PosDef) (hB : B.PosDef) : thompson A⁻¹ B⁻¹ = thompson A B := by
  have key : ∀ {A B : Matrix n n ℝ}, A.PosDef → B.PosDef → thompson A⁻¹ B⁻¹ ≤ thompson A B := by
    intro A B hA hB
    rw [thompson_le_iff hA.inv hB.inv (thompson_nonneg A B)]
    obtain ⟨h1, h2⟩ := le_of_thompson hA hB
    have hs : ∀ c : ℝ, 0 < c → (c • A)⁻¹ = c⁻¹ • A⁻¹ := fun c hc =>
      inv_smul A (Units.mk0 c hc.ne') ((isUnit_iff_isUnit_det A).1 hA.isUnit)
    have h3 := inv_le_inv_of_le (hA.smul (Real.exp_pos _)) hB h1
    have h4 := inv_le_inv_of_le hB (hA.smul (Real.exp_pos _)) h2
    rw [hs _ (Real.exp_pos _), ← Real.exp_neg] at h3 h4
    rw [neg_neg] at h3
    exact ⟨h4, h3⟩
  refine le_antisymm (key hA hB) ?_
  have h := key hA.inv hB.inv
  rwa [inv_inv_of_posDef hA, inv_inv_of_posDef hB] at h

/-- The norm of the logarithm is the largest `|log λ|` over the eigenvalues, as the text after (1)
says. -/
theorem isGreatest_norm_log [Nonempty n] (hM : M.PosDef) :
    IsGreatest ((fun x => |Real.log x|) '' spectrum ℝ M) ‖CFC.log M‖ := by
  have hsa : IsSelfAdjoint M := hM.isHermitian
  have hc : ContinuousOn Real.log (spectrum ℝ M) :=
    Real.continuousOn_log.mono fun x hx => (spectrum_pos hM hx).ne'
  exact IsGreatest.norm_cfc Real.log M hc hsa

/-- "The worst relative discrepancy over all directions": every quadratic form of `B` is within a
factor `e^{±d}` of that of `A`, where `d = d_T(A, B)`. -/
theorem thompson_directions (hA : A.PosDef) (hB : B.PosDef) (v : n → ℝ) :
    Real.exp (-thompson A B) * (v ⬝ᵥ A *ᵥ v) ≤ v ⬝ᵥ B *ᵥ v ∧
      v ⬝ᵥ B *ᵥ v ≤ Real.exp (thompson A B) * (v ⬝ᵥ A *ᵥ v) := by
  obtain ⟨h1, h2⟩ := le_of_thompson hA hB
  have h1 := (le_iff.1 h1).dotProduct_mulVec_nonneg v
  have h2 := (le_iff.1 h2).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg] at h1 h2
  exact ⟨h1, h2⟩

end ReadingTheResidual
