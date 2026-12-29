/-
"Beyond the Communication Map", Definition 4.2 and the polar decomposition behind Theorem 4.1(d).

Every square matrix is `M = (M Mᵀ)^{1/2} V` with a partial isometry `V` whose final space is the
range of `M Mᵀ`, and `V` is unique. `V` is written down: it is the pseudoinverse of `(M Mᵀ)^{1/2}`
times `M`. The Gram determines the final space of `V` and nothing else: every partial isometry with
that final space occurs. For orthogonal matrices `W` one has `M = (M Mᵀ)^{1/2} W` exactly when `W`
extends `V` from `(ker M)^⊥`.
-/
import CommunicationTransport.Grams
import Mathlib.LinearAlgebra.UnitaryGroup

namespace CommunicationTransport

open Matrix Finset
open scoped MatrixOrder

variable {n : Type*} [Fintype n] {M H V W : Matrix n n ℝ}

/-- `V` is a partial isometry: `V Vᵀ V = V`. -/
def IsPartialIsometry (V : Matrix n n ℝ) : Prop := V * Vᵀ * V = V

section
variable [DecidableEq n]

/-! ### The pseudoinverse of the square root -/

/-- The pseudoinverse of `H^{1/2}`: the function `x ↦ 1/√x`, with value `0` at `0`, applied to
`H`. -/
noncomputable def rootPinv (H : Matrix n n ℝ) : Matrix n n ℝ := cfc (fun x : ℝ => (√x)⁻¹) H

/-- The operator-fiber orientation of `M` (Definition 4.2). -/
noncomputable def orientation (M : Matrix n n ℝ) : Matrix n n ℝ := rootPinv (M * Mᵀ) * M

lemma exists_frame_nonneg (hH : H.PosSemidef) : ∃ (U : Matrix n n ℝ) (d : n → ℝ), Uᵀ * U = 1 ∧
    (∀ i, 0 ≤ d i) ∧ H = U * diagonal d * Uᵀ := by
  obtain ⟨U, d, hU, h⟩ := exists_frame (transpose_of_posSemidef hH)
  refine ⟨U, d, hU, fun i => ?_, h⟩
  have h1 := (posSemidef_conj hH Uᵀ).diag_nonneg (i := i)
  have h2 : Uᵀ * H * Uᵀᵀ = diagonal d := by
    rw [h, transpose_transpose]
    calc _ = (Uᵀ * U) * diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  rw [h2] at h1
  simpa using h1

lemma root_frame {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    root (U * diagonal d * Uᵀ) = U * diagonal (fun i => √(d i)) * Uᵀ := by
  refine root_eq (posSemidef_conj (posSemidef_diagonal_iff.2 fun i => Real.sqrt_nonneg _) U) ?_
  rw [frame_mul hU]
  simp only [Real.mul_self_sqrt (hd _)]

lemma rootPinv_transpose (hH : H.PosSemidef) : (rootPinv H)ᵀ = rootPinv H := by
  obtain ⟨U, d, hU, -, rfl⟩ := exists_frame_nonneg hH
  rw [rootPinv, cfc_frame hU, frame_transpose]

lemma support_frame {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (d : n → ℝ) :
    support (U * diagonal d * Uᵀ) = U * diagonal (fun i => if d i = 0 then 0 else 1) * Uᵀ := by
  rw [support, specProj_frame hU, sub_eq_iff_eq_add, ← Matrix.add_mul, ← Matrix.mul_add,
    diagonal_add]
  have h2 : (fun i => (if d i = 0 then (0 : ℝ) else 1) + if d i = 0 then (1 : ℝ) else 0) =
      fun _ => 1 := by
    ext i; by_cases h : d i = 0 <;> simp [h]
  rw [h2, diagonal_one, Matrix.mul_one, mul_eq_one_comm.1 hU]

lemma rootPinv_mul_root (hH : H.PosSemidef) : rootPinv H * root H = support H := by
  obtain ⟨U, d, hU, hd, rfl⟩ := exists_frame_nonneg hH
  rw [rootPinv, cfc_frame hU, root_frame hU hd, frame_mul hU, support_frame hU]
  congr 3 with i
  by_cases h : d i = 0
  · simp [h]
  · have : √(d i) ≠ 0 := Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (hd i) (Ne.symm h))
    simp [h, inv_mul_cancel₀ this]

lemma root_mul_rootPinv (hH : H.PosSemidef) : root H * rootPinv H = support H := by
  have h := congrArg transpose (rootPinv_mul_root hH)
  rwa [transpose_mul, root_transpose, rootPinv_transpose hH,
    support_transpose (transpose_of_posSemidef hH)] at h

lemma support_mul_rootPinv (hH : H.PosSemidef) : support H * rootPinv H = rootPinv H := by
  obtain ⟨U, d, hU, hd, rfl⟩ := exists_frame_nonneg hH
  rw [rootPinv, cfc_frame hU, support_frame hU, frame_mul hU]
  congr 3 with i
  by_cases h : d i = 0 <;> simp [h]

lemma support_mul_root (hH : H.PosSemidef) : support H * root H = root H := by
  obtain ⟨U, d, hU, hd, rfl⟩ := exists_frame_nonneg hH
  rw [root_frame hU hd, support_frame hU, frame_mul hU]
  congr 3 with i
  by_cases h : d i = 0 <;> simp [h]

/-- The support idempotent of `M Mᵀ` fixes `M`. -/
lemma support_mul_of_gram (M : Matrix n n ℝ) : support (M * Mᵀ) * M = M := by
  have hH : (M * Mᵀ)ᵀ = M * Mᵀ := by simp
  have h : (M - support (M * Mᵀ) * M) * (M - support (M * Mᵀ) * M)ᵀ = 0 := by
    have h1 : M - support (M * Mᵀ) * M = (1 - support (M * Mᵀ)) * M := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    rw [h1, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M, ← Matrix.mul_assoc,
      Matrix.sub_mul 1, Matrix.one_mul, support_mul hH, sub_self, Matrix.zero_mul]
  exact (sub_eq_zero.1 (mul_transpose_self_eq_zero.1 h)).symm

/-! ### Definition 4.2 -/

omit [DecidableEq n] in
lemma gram_posSemidef (M : Matrix n n ℝ) : (M * Mᵀ).PosSemidef := writerGram_posSemidef M

/-- `M = H^{1/2} V`. -/
lemma root_mul_orientation (M : Matrix n n ℝ) : root (M * Mᵀ) * orientation M = M := by
  rw [orientation, ← Matrix.mul_assoc, root_mul_rootPinv (gram_posSemidef M),
    support_mul_of_gram]

/-- `V Vᵀ` is the support idempotent of the Gram. -/
lemma orientation_mul_transpose (M : Matrix n n ℝ) :
    orientation M * (orientation M)ᵀ = support (M * Mᵀ) := by
  have hH := gram_posSemidef M
  rw [orientation, transpose_mul, rootPinv_transpose hH]
  calc rootPinv (M * Mᵀ) * M * (Mᵀ * rootPinv (M * Mᵀ))
      = rootPinv (M * Mᵀ) * (M * Mᵀ) * rootPinv (M * Mᵀ) := by simp only [Matrix.mul_assoc]
    _ = rootPinv (M * Mᵀ) * (root (M * Mᵀ) * root (M * Mᵀ)) * rootPinv (M * Mᵀ) := by
        rw [root_mul_root hH]
    _ = (rootPinv (M * Mᵀ) * root (M * Mᵀ)) * (root (M * Mᵀ) * rootPinv (M * Mᵀ)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [rootPinv_mul_root hH, root_mul_rootPinv hH,
          support_mul_self (transpose_of_posSemidef hH)]

lemma support_mul_orientation (M : Matrix n n ℝ) :
    support (M * Mᵀ) * orientation M = orientation M := by
  rw [orientation, ← Matrix.mul_assoc, support_mul_rootPinv (gram_posSemidef M)]

lemma orientation_isPartialIsometry (M : Matrix n n ℝ) : IsPartialIsometry (orientation M) := by
  rw [IsPartialIsometry, orientation_mul_transpose, support_mul_orientation]

lemma range_support (hH : Hᵀ = H) :
    LinearMap.range (support H).mulVecLin = LinearMap.range H.mulVecLin := by
  ext v
  rw [← support_mulVec_eq_iff hH]
  constructor
  · rintro ⟨w, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, support_mul_self hH]
  · exact fun h => ⟨v, h⟩

/-- A matrix whose columns lie in the range of `H` is fixed by the support idempotent of `H`. -/
lemma support_mul_eq_of_range (hH : Hᵀ = H)
    (hV : LinearMap.range V.mulVecLin ≤ LinearMap.range H.mulVecLin) : support H * V = V := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec]
  exact (support_mulVec_eq_iff hH _).2 (hV ⟨Pi.single i 1, rfl⟩)

lemma range_orientation (M : Matrix n n ℝ) :
    LinearMap.range (orientation M).mulVecLin = LinearMap.range (M * Mᵀ).mulVecLin := by
  have hH := transpose_of_posSemidef (gram_posSemidef M)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [mulVecLin_apply, ← support_mulVec_eq_iff hH, mulVec_mulVec, support_mul_orientation]
  · rw [← range_support hH, ← orientation_mul_transpose]
    rintro _ ⟨w, rfl⟩
    exact ⟨(orientation M)ᵀ *ᵥ w, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec]⟩

/-- Uniqueness. Only the final space of `V` is needed. -/
lemma eq_orientation (h : M = root (M * Mᵀ) * V)
    (hV : LinearMap.range V.mulVecLin ≤ LinearMap.range (M * Mᵀ).mulVecLin) :
    V = orientation M := by
  have hH := gram_posSemidef M
  have h1 := support_mul_eq_of_range (transpose_of_posSemidef hH) hV
  rw [← rootPinv_mul_root hH, Matrix.mul_assoc, ← h] at h1
  exact h1.symm

omit [DecidableEq n] in
/-- Definition 4.2: `M = H^{1/2} V` with `H = M Mᵀ` and a unique partial isometry `V` whose final
space is the range of `H`. -/
theorem exists_unique_orientation (M : Matrix n n ℝ) :
    ∃! V : Matrix n n ℝ, M = root (writerGram M) * V ∧ IsPartialIsometry V ∧
      LinearMap.range V.mulVecLin = LinearMap.range (writerGram M).mulVecLin := by
  classical
  exact ⟨orientation M, ⟨(root_mul_orientation M).symm, orientation_isPartialIsometry M,
    range_orientation M⟩, fun _ hV => eq_orientation hV.1 hV.2.2.le⟩

/-- For a partial isometry `V` with final space `ran H`, `V Vᵀ` is the support idempotent of `H`. -/
lemma mul_transpose_eq_support (hH : Hᵀ = H) (hV : IsPartialIsometry V)
    (hr : LinearMap.range V.mulVecLin = LinearMap.range H.mulVecLin) : V * Vᵀ = support H := by
  have h1 : support H * (V * Vᵀ) = V * Vᵀ := by
    rw [← Matrix.mul_assoc, support_mul_eq_of_range hH hr.le]
  have h2 : V * Vᵀ * support H = support H := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec]
    have h3 : support H *ᵥ Pi.single i 1 ∈ LinearMap.range V.mulVecLin := by
      rw [hr, ← range_support hH]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := h3
    rw [← hw, mulVecLin_apply, mulVec_mulVec, hV]
  have h3 := congrArg transpose h2
  rw [transpose_mul, transpose_mul, transpose_transpose, support_transpose hH, h1] at h3
  exact h3

/-- Definition 4.2, "the Gram determines that final space and nothing else about `V`": for every
partial isometry `V` with final space `ran H`, the operator `H^{1/2} V` has the Gram `H` and the
orientation `V`. -/
theorem orientation_arbitrary (hH : H.PosSemidef) (hV : IsPartialIsometry V)
    (hr : LinearMap.range V.mulVecLin = LinearMap.range H.mulVecLin) :
    writerGram (root H * V) = H ∧ orientation (root H * V) = V := by
  have h0 := transpose_of_posSemidef hH
  have h1 : root H * V * (root H * V)ᵀ = H := by
    rw [transpose_mul, root_transpose]
    calc root H * V * (Vᵀ * root H) = root H * (V * Vᵀ * root H) := by
          simp only [Matrix.mul_assoc]
      _ = H := by
          rw [mul_transpose_eq_support h0 hV hr, support_mul_root hH, root_mul_root hH]
  refine ⟨h1, (eq_orientation ?_ ?_).symm⟩
  · rw [h1]
  · rw [h1, hr]

lemma support_of_posDef (hH : H.PosDef) : support H = 1 := by
  have h := support_mul (transpose_of_posDef hH)
  calc support H = support H * H * H⁻¹ := by
        rw [Matrix.mul_assoc, mul_inv_of_posDef hH, Matrix.mul_one]
    _ = 1 := by rw [h, mul_inv_of_posDef hH]

/-- Definition 4.2: if the Gram is invertible, `V` is orthogonal. -/
theorem orientation_mem_orthogonalGroup (h : (writerGram M).PosDef) :
    orientation M ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff, orientation_mul_transpose]
  exact support_of_posDef h

/-- Definition 4.2: the sign flip `M ↦ -M` negates the orientation, in every case. -/
theorem orientation_neg (M : Matrix n n ℝ) : orientation (-M) = -orientation M := by
  simp [orientation]

omit [DecidableEq n] in
/-- The reader's orientation is defined symmetrically: `M = U G^{1/2}` with `G = Mᵀ M`, where `U` is
the unique partial isometry with initial space `ran G`. -/
theorem exists_unique_reader_orientation (M : Matrix n n ℝ) :
    ∃! U : Matrix n n ℝ, M = U * root (readerGram M) ∧ IsPartialIsometry U ∧
      LinearMap.range Uᵀ.mulVecLin = LinearMap.range (readerGram M).mulVecLin := by
  have hG : writerGram Mᵀ = readerGram M := by simp [writerGram, readerGram]
  have key : ∀ U : Matrix n n ℝ, (M = U * root (readerGram M) ∧ IsPartialIsometry U ∧
      LinearMap.range Uᵀ.mulVecLin = LinearMap.range (readerGram M).mulVecLin) ↔
      (Mᵀ = root (writerGram Mᵀ) * Uᵀ ∧ IsPartialIsometry Uᵀ ∧
      LinearMap.range Uᵀ.mulVecLin = LinearMap.range (writerGram Mᵀ).mulVecLin) := by
    intro U
    rw [hG]
    refine and_congr ?_ (and_congr ?_ Iff.rfl)
    · rw [← transpose_inj, transpose_mul, root_transpose]
    · rw [IsPartialIsometry, IsPartialIsometry, ← transpose_inj]
      simp [Matrix.mul_assoc]
  obtain ⟨V, hV, huniq⟩ := exists_unique_orientation Mᵀ
  refine ⟨Vᵀ, (key _).2 (by simpa using hV), fun U hU => ?_⟩
  rw [← huniq Uᵀ ((key U).1 hU), transpose_transpose]

/-! ### The initial space, and orthogonal extensions -/

/-- `Vᵀ V` fixes the orthogonal complement of the kernel of `M`, and `M Vᵀ V = M`. -/
lemma orientation_initial (M : Matrix n n ℝ) (x : n → ℝ)
    (hx : ∀ y, M *ᵥ y = 0 → y ⬝ᵥ x = 0) :
    (orientation M)ᵀ *ᵥ (orientation M *ᵥ x) = x := by
  set V := orientation M
  set p := Vᵀ * V
  have hp : pᵀ = p := by simp [p]
  have hpp : p * p = p := by
    calc p * p = Vᵀ * (V * Vᵀ * V) := by simp only [p, Matrix.mul_assoc]
      _ = p := by rw [orientation_isPartialIsometry M]
  have hMp : M * p = M := by
    calc M * p = root (M * Mᵀ) * V * (Vᵀ * V) := by rw [root_mul_orientation]
      _ = root (M * Mᵀ) * (V * Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [orientation_isPartialIsometry M]; exact root_mul_orientation M
  have h1 : M *ᵥ (x - p *ᵥ x) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, hMp, sub_self]
  have h2 := hx _ h1
  have h3 : (x - p *ᵥ x) ⬝ᵥ (p *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hp, mulVec_sub, mulVec_mulVec, hpp, sub_self,
      zero_dotProduct]
  have h4 : (x - p *ᵥ x) ⬝ᵥ (x - p *ᵥ x) = 0 := by rw [dotProduct_sub, h2, h3, sub_zero]
  rw [mulVec_mulVec]
  exact (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h4)).symm

/-- The orientation is isometric on `(ker M)^⊥`. -/
theorem orientation_isometry (M : Matrix n n ℝ) {x y : n → ℝ}
    (hx : ∀ z, M *ᵥ z = 0 → z ⬝ᵥ x = 0) :
    (orientation M *ᵥ x) ⬝ᵥ (orientation M *ᵥ y) = x ⬝ᵥ y := by
  conv_rhs => rw [← orientation_initial M x hx]
  rw [← vecMul_transpose, vecMul_transpose, mulVec_transpose, ← dotProduct_mulVec]

/-- Theorem 4.1(d), "whose partial isometry is determined on `ker(·)^⊥` and whose extension to the
complement is arbitrary": an orthogonal `W` satisfies `M = (M Mᵀ)^{1/2} W` exactly when it agrees
with the partial isometry `V` of the polar decomposition on `(ker M)^⊥`. -/
theorem extension_iff (hW : W ∈ orthogonalGroup n ℝ) : M = root (M * Mᵀ) * W ↔
    ∀ x, (∀ y, M *ᵥ y = 0 → y ⬝ᵥ x = 0) → W *ᵥ x = orientation M *ᵥ x := by
  have hH := gram_posSemidef M
  have hW1 : W * Wᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hW
  have hW2 : Wᵀ * W = 1 := mul_eq_one_comm.1 hW1
  set V := orientation M
  constructor
  · intro h x hx
    have h1 : support (M * Mᵀ) * W = V := by
      rw [← rootPinv_mul_root hH, Matrix.mul_assoc, ← h]; rfl
    -- `Wᵀ V = Vᵀ V`, and `Vᵀ V` fixes `x`
    have h2 : Wᵀ * V = Vᵀ * V := by
      calc Wᵀ * V = Wᵀ * (support (M * Mᵀ) * support (M * Mᵀ)) * W := by
            rw [support_mul_self (transpose_of_posSemidef hH), Matrix.mul_assoc, h1]
        _ = (support (M * Mᵀ) * W)ᵀ * (support (M * Mᵀ) * W) := by
            rw [transpose_mul, support_transpose (transpose_of_posSemidef hH)]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1]
    have h3 := orientation_initial M x hx
    rw [mulVec_mulVec, ← h2] at h3
    calc W *ᵥ x = W *ᵥ ((Wᵀ * V) *ᵥ x) := by rw [h3]
      _ = V *ᵥ x := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hW1, Matrix.one_mul]
  · intro h
    have h1 : W * (Vᵀ * V) = V := by
      refine ext_of_mulVec_single fun i => ?_
      rw [← mulVec_mulVec, h, mulVec_mulVec, ← Matrix.mul_assoc]
      · rw [orientation_isPartialIsometry M]
      · intro y hy
        have h2 : V *ᵥ y = 0 := by
          change (rootPinv (M * Mᵀ) * M) *ᵥ y = 0
          rw [← mulVec_mulVec, hy, mulVec_zero]
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, h2, zero_dotProduct]
    have h2 : V * Wᵀ = support (M * Mᵀ) := by
      rw [← orientation_mul_transpose]
      have h3 := congrArg transpose h1
      simp only [transpose_mul, transpose_transpose] at h3
      calc V * Wᵀ = V * Vᵀ * V * Wᵀ := by rw [orientation_isPartialIsometry M]
        _ = V * (Vᵀ * V * Wᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h3]
    calc M = root (M * Mᵀ) * V := (root_mul_orientation M).symm
      _ = root (M * Mᵀ) * (V * Wᵀ) * W := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc V, hW2, Matrix.mul_one]
      _ = root (M * Mᵀ) * W := by
          rw [h2]
          have h4 := congrArg transpose (support_mul_root hH)
          rw [transpose_mul, root_transpose, support_transpose (transpose_of_posSemidef hH)] at h4
          rw [h4]

/-- The orthogonal extensions form one orbit: if `W` is one, the others are `W R` with `R`
orthogonal and equal to the identity on `(ker M)^⊥`. -/
theorem extension_orbit {W' : Matrix n n ℝ} (hW : W ∈ orthogonalGroup n ℝ)
    (h : M = root (M * Mᵀ) * W) :
    (W' ∈ orthogonalGroup n ℝ ∧ M = root (M * Mᵀ) * W') ↔ ∃ R ∈ orthogonalGroup n ℝ,
      (∀ x, (∀ y, M *ᵥ y = 0 → y ⬝ᵥ x = 0) → R *ᵥ x = x) ∧ W' = W * R := by
  have hW1 : W * Wᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hW
  have hW2 : Wᵀ * W = 1 := mul_eq_one_comm.1 hW1
  have hWt : Wᵀ ∈ orthogonalGroup n ℝ := by
    rwa [mem_orthogonalGroup_iff, transpose_transpose]
  have h0 := (extension_iff hW).1 h
  constructor
  · rintro ⟨hW', h'⟩
    refine ⟨Wᵀ * W', mul_mem hWt hW', fun x hx => ?_, ?_⟩
    · rw [← mulVec_mulVec, (extension_iff hW').1 h' x hx, ← h0 x hx, mulVec_mulVec, hW2,
        one_mulVec]
    · rw [← Matrix.mul_assoc, hW1, Matrix.one_mul]
  · rintro ⟨R, hR, hfix, rfl⟩
    refine ⟨mul_mem hW hR, (extension_iff (mul_mem hW hR)).2 fun x hx => ?_⟩
    rw [← mulVec_mulVec, hfix x hx, h0 x hx]

end

end CommunicationTransport
