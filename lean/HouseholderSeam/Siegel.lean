/-
"The Householder Seam is the Self-Cup of the Tautological Class", preparation for Proposition 3.1(2)
and Corollary 8.2: the action of the real symplectic group on the Siegel upper half space.

`siegel n` is the set of symmetric complex matrices `Z` with positive definite imaginary part. For a
real symplectic matrix `M` with blocks `A, B, C, D` the file proves that `CZ + D` is invertible
(`isUnit_den`), that `M • Z = (AZ + B)(CZ + D)⁻¹` is again in the half space (`act`), and the
cocycle law of the factor `CZ + D` (`den_mul`). The half space is convex, so it is simply connected.
-/
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Module.LocallyConvex

namespace HouseholderSeam

open Matrix Complex

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The Siegel upper half space: symmetric complex matrices with positive definite imaginary
part. -/
def siegel (n : Type) [Fintype n] : Set (Matrix n n ℂ) :=
  {Z | Zᵀ = Z ∧ (Z.map Complex.im).PosDef}

omit [DecidableEq n] in
/-- For symmetric `Z = X + iY` and `v = a + ib`, `Im(v^* Z v) = aᵀYa + bᵀYb`. -/
lemma im_quad {Z : Matrix n n ℂ} (hZ : Zᵀ = Z) (v : n → ℂ) : (star v ⬝ᵥ Z *ᵥ v).im =
    (fun i => (v i).re) ⬝ᵥ (Z.map Complex.im) *ᵥ (fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ (Z.map Complex.im) *ᵥ fun i => (v i).im := by
  have hs : ∀ i j, Z j i = Z i j := fun i j => congrFun (congrFun hZ i) j
  have h0 : ∑ i, ∑ j, (Z i j).re * ((v i).re * (v j).im - (v i).im * (v j).re) = 0 := by
    have h1 : ∑ i, ∑ j, (Z i j).re * ((v i).re * (v j).im - (v i).im * (v j).re) =
        -∑ i, ∑ j, (Z i j).re * ((v i).re * (v j).im - (v i).im * (v j).re) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hs i j]; ring
    linarith
  simp only [dotProduct, mulVec, Pi.star_apply, map_apply, Finset.mul_sum, Complex.im_sum]
  rw [← add_zero (∑ i, ∑ j, _ + _), ← h0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im, Complex.mul_re]; ring

omit [DecidableEq n] in
lemma mem_siegel_iff {Z : Matrix n n ℂ} :
    Z ∈ siegel n ↔ Zᵀ = Z ∧ ∀ v ≠ 0, 0 < (star v ⬝ᵥ Z *ᵥ v).im := by
  refine and_congr_right fun hZ => ?_
  constructor
  · intro h v hv
    rw [im_quad hZ]
    have h1 : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (Z.map Complex.im) *ᵥ x := fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · exact (h.dotProduct_mulVec_pos hx).le
    by_cases hr : (fun i => (v i).re) = 0
    · have hi : (fun i => (v i).im) ≠ 0 := fun hi =>
        hv (funext fun i => Complex.ext (congrFun hr i) (congrFun hi i))
      exact add_pos_of_nonneg_of_pos (h1 _) (h.dotProduct_mulVec_pos hi)
    · exact add_pos_of_pos_of_nonneg (h.dotProduct_mulVec_pos hr) (h1 _)
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      have := congrFun (congrFun hZ i) j
      simp only [transpose_apply] at this
      simp [this]
    · have h1 := h (fun i => (x i : ℂ)) fun h0 => hx (funext fun i =>
        Complex.ofReal_eq_zero.1 (congrFun h0 i))
      rw [im_quad hZ] at h1
      simpa using h1

/-! ### The factor `CZ + D` -/

/-- The complex matrix with the same entries as a real symplectic matrix. -/
def cx (M : symplecticGroup n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := M.1.map Complex.ofReal

/-- `AZ + B`. -/
def num (M : symplecticGroup n ℝ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  (cx M).toBlocks₁₁ * Z + (cx M).toBlocks₁₂

/-- `CZ + D`. -/
def den (M : symplecticGroup n ℝ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  (cx M).toBlocks₂₁ * Z + (cx M).toBlocks₂₂

lemma cx_mem (M : symplecticGroup n ℝ) : cx M ∈ symplecticGroup n ℂ :=
  SymplecticGroup.map_mem M.2 Complex.ofRealHom

lemma cx_mul (M N : symplecticGroup n ℝ) : cx (M * N) = cx M * cx N :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma cx_one : cx (1 : symplecticGroup n ℝ) = 1 := by
  rw [cx, Submonoid.coe_one, Matrix.map_one _ ofReal_zero ofReal_one]

/-- The symplectic relations give `(PCᵀ + Dᵀ)(AZ + B) - (PAᵀ + Bᵀ)(CZ + D) = Z - P`. -/
lemma num_den (M : symplecticGroup n ℝ) (P Z : Matrix n n ℂ) :
    (P * (cx M).toBlocks₂₁ᵀ + (cx M).toBlocks₂₂ᵀ) * num M Z -
      (P * (cx M).toBlocks₁₁ᵀ + (cx M).toBlocks₁₂ᵀ) * den M Z = Z - P := by
  have h := cx_mem M
  rw [← fromBlocks_toBlocks (cx M), SymplecticGroup.fromBlocks_mem_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := congrArg transpose h3
  rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    transpose_one] at h4
  rw [num, den]
  generalize (cx M).toBlocks₁₁ = A at *; generalize (cx M).toBlocks₁₂ = B at *
  generalize (cx M).toBlocks₂₁ = C at *; generalize (cx M).toBlocks₂₂ = D at *
  calc (P * Cᵀ + Dᵀ) * (A * Z + B) - (P * Aᵀ + Bᵀ) * (C * Z + D)
      = P * (Cᵀ * A - Aᵀ * C) * Z - P * (Aᵀ * D - Cᵀ * B) + (Dᵀ * A - Bᵀ * C) * Z +
        (Dᵀ * B - Bᵀ * D) := by noncomm_ring
    _ = Z - P := by rw [h1, h2, h3, h4]; noncomm_ring

omit [Fintype n] [DecidableEq n] in
lemma conjTranspose_ofReal (A : Matrix n n ℝ) : (A.map ofReal)ᴴ = (A.map ofReal)ᵀ := by
  ext i j; simp

lemma den_conjTranspose (M : symplecticGroup n ℝ) (Z : Matrix n n ℂ) :
    (den M Z)ᴴ = Zᴴ * (cx M).toBlocks₂₁ᵀ + (cx M).toBlocks₂₂ᵀ := by
  rw [den, conjTranspose_add, conjTranspose_mul]
  exact congrArg₂ (· + ·) (congrArg _ (conjTranspose_ofReal _)) (conjTranspose_ofReal _)

lemma num_conjTranspose (M : symplecticGroup n ℝ) (Z : Matrix n n ℂ) :
    (num M Z)ᴴ = Zᴴ * (cx M).toBlocks₁₁ᵀ + (cx M).toBlocks₁₂ᵀ := by
  rw [num, conjTranspose_add, conjTranspose_mul]
  exact congrArg₂ (· + ·) (congrArg _ (conjTranspose_ofReal _)) (conjTranspose_ofReal _)

/-- `(CZ + D)^* (AZ + B) - (AZ + B)^* (CZ + D) = Z - Z^*`. -/
lemma den_conj_num (M : symplecticGroup n ℝ) (Z : Matrix n n ℂ) :
    (den M Z)ᴴ * num M Z - (num M Z)ᴴ * den M Z = Z - Zᴴ := by
  rw [den_conjTranspose, num_conjTranspose, num_den]

omit [DecidableEq n] in
/-- `v^* (P - P^*) v = 2i Im(v^* P v)`. -/
lemma quad_sub_conj (P : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (P - Pᴴ) *ᵥ v = 2 * I * ((star v ⬝ᵥ P *ᵥ v).im : ℂ) := by
  have h : star v ⬝ᵥ Pᴴ *ᵥ v = star (star v ⬝ᵥ P *ᵥ v) := by
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  rw [sub_mulVec, dotProduct_sub, h]
  apply Complex.ext <;> simp; ring

/-- `CZ + D` is invertible for `Z` in the half space. -/
theorem isUnit_den (M : symplecticGroup n ℝ) {Z : Matrix n n ℂ} (hZ : Z ∈ siegel n) :
    IsUnit (den M Z).det := by
  by_contra h
  obtain ⟨v, hv, h0⟩ :=
    exists_mulVec_eq_zero_iff.2 (not_not.1 fun h' => h (isUnit_iff_ne_zero.2 h'))
  have h1 := quad_sub_conj Z v
  rw [← den_conj_num M Z, sub_mulVec, ← mulVec_mulVec v (num M Z)ᴴ, h0, mulVec_zero, sub_zero,
    ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, h0, star_zero, zero_dotProduct] at h1
  have h2 := ((mem_siegel_iff.1 hZ).2 v hv).ne'
  simp [h2] at h1

/-- `num = (M • Z) den`. -/
lemma num_eq (M : symplecticGroup n ℝ) {Z : Matrix n n ℂ} (hZ : Z ∈ siegel n) :
    num M Z = num M Z * (den M Z)⁻¹ * den M Z := by
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_den M hZ), Matrix.mul_one]

/-- `M • Z = (AZ + B)(CZ + D)⁻¹` is in the half space. -/
theorem act_mem (M : symplecticGroup n ℝ) {Z : Matrix n n ℂ} (hZ : Z ∈ siegel n) :
    num M Z * (den M Z)⁻¹ ∈ siegel n := by
  have hu := isUnit_den M hZ
  have hN := num_eq M hZ
  set W := num M Z * (den M Z)⁻¹
  have hsymm : Wᵀ = W := by
    have h1 := num_den M Zᵀ Z
    have e1 : Zᵀ * (cx M).toBlocks₂₁ᵀ + (cx M).toBlocks₂₂ᵀ = (den M Z)ᵀ := by
      rw [den, transpose_add, transpose_mul]
    have e2 : Zᵀ * (cx M).toBlocks₁₁ᵀ + (cx M).toBlocks₁₂ᵀ = (num M Z)ᵀ := by
      rw [num, transpose_add, transpose_mul]
    rw [e1, e2, hZ.1, sub_self, sub_eq_zero, hN, transpose_mul, ← Matrix.mul_assoc] at h1
    have hu' : IsUnit (den M Z)ᵀ.det := by rwa [det_transpose]
    have h2 := congrArg (fun P => (den M Z)ᵀ⁻¹ * (P * (den M Z)⁻¹)) h1
    simp only [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one] at h2
    rw [← Matrix.mul_assoc _ _ Wᵀ, ← Matrix.mul_assoc _ _ W, nonsing_inv_mul _ hu', Matrix.one_mul,
      Matrix.one_mul] at h2
    exact h2.symm
  refine mem_siegel_iff.2 ⟨hsymm, fun v hv => ?_⟩
  -- `v = (CZ + D) w`
  obtain ⟨w, rfl⟩ : ∃ w, den M Z *ᵥ w = v :=
    ⟨(den M Z)⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]⟩
  have hw : w ≠ 0 := fun h => hv (by rw [h, mulVec_zero])
  have e1 : star (den M Z *ᵥ w) ⬝ᵥ W *ᵥ den M Z *ᵥ w =
      star w ⬝ᵥ ((den M Z)ᴴ * num M Z) *ᵥ w := by
    rw [mulVec_mulVec, ← hN, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have h1 := quad_sub_conj ((den M Z)ᴴ * num M Z) w
  rw [conjTranspose_mul, conjTranspose_conjTranspose, den_conj_num, quad_sub_conj] at h1
  have h2 : (star w ⬝ᵥ Z *ᵥ w).im = (star w ⬝ᵥ ((den M Z)ᴴ * num M Z) *ᵥ w).im := by
    have := mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) h1
    exact_mod_cast this
  rw [e1, ← h2]
  exact (mem_siegel_iff.1 hZ).2 w hw

/-- The action of the real symplectic group on the half space. -/
noncomputable def act (M : symplecticGroup n ℝ) (Z : siegel n) : siegel n :=
  ⟨num M Z * (den M Z)⁻¹, act_mem M Z.2⟩

lemma num_den_mul (M N : symplecticGroup n ℝ) (Z : siegel n) :
    num (M * N) Z = num M (act N Z) * den N Z ∧ den (M * N) Z = den M (act N Z) * den N Z := by
  have h : num N Z = (act N Z).1 * den N Z := num_eq N Z.2
  have h1 : cx (M * N) = fromBlocks
      ((cx M).toBlocks₁₁ * (cx N).toBlocks₁₁ + (cx M).toBlocks₁₂ * (cx N).toBlocks₂₁)
      ((cx M).toBlocks₁₁ * (cx N).toBlocks₁₂ + (cx M).toBlocks₁₂ * (cx N).toBlocks₂₂)
      ((cx M).toBlocks₂₁ * (cx N).toBlocks₁₁ + (cx M).toBlocks₂₂ * (cx N).toBlocks₂₁)
      ((cx M).toBlocks₂₁ * (cx N).toBlocks₁₂ + (cx M).toBlocks₂₂ * (cx N).toBlocks₂₂) := by
    rw [cx_mul, ← fromBlocks_multiply, fromBlocks_toBlocks, fromBlocks_toBlocks]
  constructor
  · rw [num, h1, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, num, Matrix.add_mul _ _ (den N Z),
      Matrix.mul_assoc _ (act N Z).1, ← h, num, den]
    noncomm_ring
  · rw [den, h1, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, den, Matrix.add_mul _ _ (den N Z),
      Matrix.mul_assoc _ (act N Z).1, ← h, num, den]
    noncomm_ring

/-- The cocycle law `j(MN, Z) = j(M, N • Z) j(N, Z)` for `j(M, Z) = CZ + D`. -/
theorem den_mul (M N : symplecticGroup n ℝ) (Z : siegel n) :
    den (M * N) Z = den M (act N Z) * den N Z := (num_den_mul M N Z).2

theorem act_mul (M N : symplecticGroup n ℝ) (Z : siegel n) :
    act (M * N) Z = act M (act N Z) := by
  apply Subtype.ext
  change num (M * N) Z * (den (M * N) Z)⁻¹ = num M (act N Z) * (den M (act N Z))⁻¹
  rw [(num_den_mul M N Z).1, den_mul,
    Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (den N Z),
    mul_nonsing_inv _ (isUnit_den N Z.2), Matrix.one_mul]

lemma den_one (Z : Matrix n n ℂ) : den 1 Z = 1 := by
  rw [den, cx_one, ← fromBlocks_one, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.zero_mul,
    zero_add]

theorem act_one (Z : siegel n) : act 1 Z = Z := by
  apply Subtype.ext
  change num 1 Z * (den 1 Z)⁻¹ = Z.1
  rw [den_one, num, cx_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, inv_one,
    Matrix.one_mul, add_zero, Matrix.mul_one]

lemma continuous_den (M : symplecticGroup n ℝ) : Continuous fun Z : siegel n => den M Z :=
  (continuous_const.matrix_mul continuous_subtype_val).add continuous_const

lemma continuous_act (M : symplecticGroup n ℝ) : Continuous (act M) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun Z : siegel n => num M Z :=
    (continuous_const.matrix_mul continuous_subtype_val).add continuous_const
  have h2 : Continuous fun Z : siegel n => (den M Z)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun Z => ?_
    refine (continuousAt_matrix_inv _ ?_).comp (continuous_den M).continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_den M Z.2).ne_zero
  exact h1.matrix_mul h2

/-! ### The half space is convex -/

omit [DecidableEq n] in
lemma convex_siegel : Convex ℝ (siegel n) := by
  intro Z hZ W hW a b ha hb hab
  refine ⟨by rw [transpose_add, transpose_smul, transpose_smul, hZ.1, hW.1], ?_⟩
  have h : (a • Z + b • W).map Complex.im = a • Z.map Complex.im + b • W.map Complex.im := by
    ext i j; simp
  rw [h]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using hW.2
  · rcases hb.eq_or_lt with rfl | hb
    · obtain rfl : a = 1 := by linarith
      simpa using hZ.2
    · exact (hZ.2.smul ha).add (hW.2.smul hb)

/-- The base point `i I`. -/
def basePt (n : Type) [Fintype n] [DecidableEq n] : siegel n := ⟨I • 1, by simp, by
  have h : ((I • 1 : Matrix n n ℂ).map Complex.im) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h]; exact PosDef.one⟩

omit [DecidableEq n] in
lemma siegel_nonempty : (siegel n).Nonempty := by classical exact ⟨_, (basePt n).2⟩

omit [DecidableEq n] in
instance : Nonempty (siegel n) := siegel_nonempty.to_subtype

instance {l : Type} : LocallyConvexSpace ℝ (Matrix l l ℂ) :=
  inferInstanceAs (LocallyConvexSpace ℝ (l → l → ℂ))

omit [DecidableEq n] in
instance : LocallyPathConnectedSpace (siegel n) := convex_siegel.locallyPathConnectedSpace

omit [DecidableEq n] in
instance : ContractibleSpace (siegel n) := convex_siegel.contractibleSpace siegel_nonempty

omit [DecidableEq n] in
instance : ConnectedSpace (siegel n) := inferInstance

end HouseholderSeam
