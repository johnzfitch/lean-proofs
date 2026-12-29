/-
"Beyond the Communication Map", Definition B.1: the dominant plane, the angle `φ_model`, the
envelope and the occupancy.

A rotation `Q` with `det Q = 1` has invariant two-planes, on which it is a rotation by an angle
`θ ∈ [0, π]`. The singular values of the skew matrix `log Q` are these angles, each of them twice,
so the plane of the largest singular pair is the invariant plane with the largest angle. It exists:
the least eigenvalue of `Q + Qᵀ` is `2 cos θ`, and an eigenvector `a` and `Qa` span the plane,
except for `θ = 0`, where `Q = I`, and for `θ = π`, where `det Q = 1` gives a second vector `b` with
`Qb = -b`.
-/
import CommunicationTransport.Boosts

namespace CommunicationTransport

open Matrix Finset
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Definition B.1: `E` is an orthonormal basis of a dominant plane of `Q`. The plane is invariant,
`Q` is the rotation by `θ ∈ [0, π]` on it, and no invariant plane has a larger angle. -/
def IsDominantPlane (Q : Matrix n n ℝ) (E : Matrix n (Fin 2) ℝ) (θ : ℝ) : Prop :=
  Eᵀ * E = 1 ∧ Q * E = E * rot θ ∧ θ ∈ Set.Icc 0 Real.pi ∧
    ∀ (E' : Matrix n (Fin 2) ℝ) (θ' : ℝ), E'ᵀ * E' = 1 → Q * E' = E' * rot θ' →
      θ' ∈ Set.Icc 0 Real.pi → θ' ≤ θ

/-- The matrix with the columns `a` and `b`. -/
def twoCols (a b : n → ℝ) : Matrix n (Fin 2) ℝ := Matrix.of fun i k => ![a i, b i] k

omit [DecidableEq n] in
lemma twoCols_gram {a b : n → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    (twoCols a b)ᵀ * twoCols a b = 1 := by
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm, hab]
  ext i j
  change (fun k => twoCols a b k i) ⬝ᵥ (fun k => twoCols a b k j) = _
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hab
  · exact hba
  · exact hb

omit [DecidableEq n] in
lemma mul_twoCols {Q : Matrix n n ℝ} {a b : n → ℝ} {θ : ℝ}
    (ha : Q *ᵥ a = Real.cos θ • a + Real.sin θ • b)
    (hb : Q *ᵥ b = -Real.sin θ • a + Real.cos θ • b) : Q * twoCols a b = twoCols a b * rot θ := by
  ext i j
  have h0 := congrFun ha i
  have h1 := congrFun hb i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [Matrix.mul_apply (M := twoCols a b), Fin.sum_univ_two]
  fin_cases j
  · refine h0.trans ?_
    simp [twoCols, rot]; ring
  · refine h1.trans ?_
    simp [twoCols, rot]; ring

section

variable {Q : Matrix n n ℝ}

omit [DecidableEq n] in
lemma dot_self_nonneg (x : n → ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma rotation_dot (hQ : Qᵀ * Q = 1) (x y : n → ℝ) : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, hQ, one_mulVec]

/-- A rotation with `det Q = 1` and an eigenvector `a` for `-1` has a second one, orthogonal to
`a`. -/
lemma exists_second (hQ : Qᵀ * Q = 1) (hdet : Q.det = 1) {a : n → ℝ} (ha : a ⬝ᵥ a = 1)
    (hQa : Q *ᵥ a = -a) : ∃ b, b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 ∧ Q *ᵥ b = -b := by
  set H : Matrix n n ℝ := 1 - (2 : ℝ) • vecMulVec a a with hH
  have hHx : ∀ x, H *ᵥ x = x - (2 * (a ⬝ᵥ x)) • a := by
    intro x
    rw [hH, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
    ext i; simp; ring
  have hdH : H.det = -1 := by
    have h1 : H = 1 + replicateCol Unit (-(2 : ℝ) • a) * replicateRow Unit a := by
      ext i j
      simp [hH, Matrix.mul_apply, vecMulVec_apply, sub_eq_add_neg, mul_assoc]
    rw [h1, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, ha]
    norm_num
  have hHH : Hᵀ * H = 1 := by
    refine ext_of_mulVec_single fun i => ?_
    have h1 : Hᵀ = H := by
      rw [hH, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
    rw [h1, ← mulVec_mulVec, hHx, hHx, one_mulVec, dotProduct_sub, dotProduct_smul, ha]
    ext j; simp; ring
  have hR : (Q * H)ᵀ * (Q * H) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul, hHH]
  have hz : (1 + Q * H).det = 0 := by
    have h1 : (1 + Q * H).det = -(1 + Q * H).det := by
      calc (1 + Q * H).det = ((Q * H) * (1 + Q * H)ᵀ).det := by
            rw [transpose_add, transpose_one, Matrix.mul_add, Matrix.mul_one,
              mul_eq_one_comm.1 hR, add_comm]
        _ = -(1 + Q * H).det := by
            rw [det_mul, det_transpose, det_mul, hdet, hdH]; ring
    linarith
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.2 hz
  have h1 : Q *ᵥ x + (2 * (a ⬝ᵥ x)) • a = -x := by
    rw [add_mulVec, one_mulVec, ← mulVec_mulVec, hHx, mulVec_sub, mulVec_smul, hQa] at hx
    ext i
    have := congrFun hx i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Pi.zero_apply] at this ⊢
    linarith
  have h2 : a ⬝ᵥ (Q *ᵥ x) = -(a ⬝ᵥ x) := by
    have h3 := rotation_dot hQ a x
    rw [hQa, neg_dotProduct] at h3
    linarith
  have h3 : a ⬝ᵥ x = 0 := by
    have h4 := congrArg (a ⬝ᵥ ·) h1
    simp only [dotProduct_add, dotProduct_smul, dotProduct_neg, ha, h2, smul_eq_mul] at h4
    linarith
  rw [h3, mul_zero, zero_smul, add_zero] at h1
  have h4 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dot_self_nonneg x) fun h =>
    hx0 (dotProduct_self_eq_zero.1 h.symm)
  have h5 : √(x ⬝ᵥ x) ≠ 0 := (Real.sqrt_pos.2 h4).ne'
  refine ⟨(√(x ⬝ᵥ x))⁻¹ • x, ?_, ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    nth_rw 3 [← Real.mul_self_sqrt h4.le]
    field_simp
  · rw [dotProduct_smul, h3, smul_zero]
  · rw [mulVec_smul, h1, smul_neg]

/-- Definition B.1: a rotation of a space of dimension at least two has a dominant plane. -/
theorem exists_dominantPlane_of_rotation [Nontrivial n] (hQ : Qᵀ * Q = 1) (hdet : Q.det = 1) :
    ∃ E θ, IsDominantPlane Q E θ := by
  have hA : (Q + Qᵀ)ᵀ = Q + Qᵀ := by rw [transpose_add, transpose_transpose, add_comm]
  obtain ⟨U, d, hU, hUd⟩ := exists_frame hA
  obtain ⟨i, -, hi⟩ := exists_min_image univ d univ_nonempty
  set a : n → ℝ := U.col i with haU
  have ha : a ⬝ᵥ a = 1 := by
    have h1 := congrFun (congrFun hU i) i
    rwa [one_apply_eq] at h1
  have hQt : ∀ x, x ⬝ᵥ (Q + Qᵀ) *ᵥ x = 2 * (x ⬝ᵥ Q *ᵥ x) := by
    intro x
    rw [add_mulVec, dotProduct_add, dotProduct_mulVec x Qᵀ, vecMul_transpose, dotProduct_comm _ x]
    ring
  have hray : ∀ x, d i * (x ⬝ᵥ x) ≤ 2 * (x ⬝ᵥ Q *ᵥ x) := by
    intro x
    have h1 : x ⬝ᵥ (Q + Qᵀ) *ᵥ x = ∑ j, d j * (Uᵀ *ᵥ x) j ^ 2 := by
      rw [hUd, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      refine sum_congr rfl fun j _ => ?_
      rw [mulVec_diagonal]; ring
    have h2 : x ⬝ᵥ x = ∑ j, (Uᵀ *ᵥ x) j ^ 2 := by
      have h3 := rotation_dot (Q := Uᵀ) (by rw [transpose_transpose, mul_eq_one_comm.1 hU]) x x
      rw [← h3]
      exact sum_congr rfl fun j _ => (sq _).symm
    rw [← hQt, h1, h2, mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j (mem_univ j)) (sq_nonneg _)
  have hAa : Q *ᵥ a + Qᵀ *ᵥ a = d i • a := by
    rw [← add_mulVec, hUd]
    have h1 : Uᵀ *ᵥ a = Pi.single i 1 := by
      ext j
      have h2 := congrFun (congrFun hU j) i
      rw [one_apply] at h2
      rw [Pi.single_apply]
      exact h2
    rw [← mulVec_mulVec, ← mulVec_mulVec, h1]
    ext j
    simp [mulVec_single, haU, mul_comm]
  set c := a ⬝ᵥ Q *ᵥ a with hc
  have hdi : d i = 2 * c := by
    have h1 := congrArg (a ⬝ᵥ ·) hAa
    simp only [← add_mulVec, hQt, dotProduct_smul, ha, smul_eq_mul, mul_one] at h1
    exact h1.symm
  have hQQ : (Q *ᵥ a) ⬝ᵥ (Q *ᵥ a) = 1 := by rw [rotation_dot hQ, ha]
  have hsq : ∀ s : ℝ, (Q *ᵥ a - s • a) ⬝ᵥ (Q *ᵥ a - s • a) = 1 - 2 * s * c + s ^ 2 := by
    intro s
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, hQQ, dotProduct_comm _ a, ha, ← hc]
    simp only [smul_eq_mul]; ring
  have hc1 : c ≤ 1 := by
    have := dot_self_nonneg (Q *ᵥ a - (1 : ℝ) • a); rw [hsq] at this; linarith
  have hc2 : -1 ≤ c := by
    have := dot_self_nonneg (Q *ᵥ a - (-1 : ℝ) • a); rw [hsq] at this; linarith
  -- no invariant plane has an angle with a smaller cosine
  have hmax : ∀ (E' : Matrix n (Fin 2) ℝ) (θ' : ℝ), E'ᵀ * E' = 1 → Q * E' = E' * rot θ' →
      θ' ∈ Set.Icc 0 Real.pi → θ' ≤ Real.arccos c := by
    intro E' θ' h1 h2 h3
    have h4 : E'.col 0 ⬝ᵥ E'.col 0 = 1 := by
      have := congrFun (congrFun h1 0) 0
      rwa [one_apply_eq] at this
    have h5 : E'.col 0 ⬝ᵥ Q *ᵥ E'.col 0 = Real.cos θ' := by
      have h6 : E'ᵀ * (Q * E') = rot θ' := by rw [h2, ← Matrix.mul_assoc, h1, Matrix.one_mul]
      have h7 := congrFun (congrFun h6 0) 0
      rw [show rot θ' 0 0 = Real.cos θ' by simp [rot]] at h7
      exact h7
    have h6 := hray (E'.col 0)
    rw [h4, h5, hdi] at h6
    rw [← Real.arccos_cos h3.1 h3.2]
    exact Real.arccos_le_arccos (by linarith)
  have hcos := Real.cos_arccos hc2 hc1
  have hsin := Real.sin_arccos c
  suffices h : ∃ a b : n → ℝ, a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 ∧
      Q *ᵥ a = c • a + √(1 - c ^ 2) • b ∧ Q *ᵥ b = -√(1 - c ^ 2) • a + c • b by
    obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h
    exact ⟨twoCols a b, Real.arccos c, twoCols_gram h1 h2 h3,
      mul_twoCols (by rw [hcos, hsin]; exact h4) (by rw [hcos, hsin]; exact h5),
      ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩, hmax⟩
  rcases eq_or_lt_of_le hc1 with h1 | h1
  · -- `Q = I`
    have hfix : ∀ x, Q *ᵥ x = x := by
      intro x
      have h2 := hray x
      have h3 : (Q *ᵥ x - x) ⬝ᵥ (Q *ᵥ x - x) = 2 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ Q *ᵥ x) := by
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, rotation_dot hQ,
          dotProduct_comm (Q *ᵥ x) x]; ring
      rw [hdi, h1] at h2
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1
        (le_antisymm (by rw [h3]; linarith) (dot_self_nonneg _)))
    obtain ⟨j, k, hjk⟩ := exists_pair_ne n
    refine ⟨Pi.single j 1, Pi.single k 1, by simp, by simp, by simp [hjk], ?_, ?_⟩ <;>
      rw [hfix, h1] <;> simp
  rcases eq_or_lt_of_le hc2 with h2 | h2
  · -- `-1` is an eigenvalue
    have hQa : Q *ᵥ a = -a := by
      have h3 := hsq (-1)
      rw [← h2] at h3
      have h4 := dotProduct_self_eq_zero.1 (h3.trans (by norm_num))
      rw [sub_eq_zero.1 h4, neg_one_smul]
    obtain ⟨b, hb, hab, hQb⟩ := exists_second hQ hdet ha hQa
    refine ⟨a, b, ha, hb, hab, ?_, ?_⟩
    · rw [← h2, hQa]; simp
    · rw [← h2, hQb]; simp
  · set s := √(1 - c ^ 2) with hs
    have hs1 : 0 < 1 - c ^ 2 := by nlinarith
    have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hs1).ne'
    have hss : s * s = 1 - c ^ 2 := Real.mul_self_sqrt hs1.le
    have hQ2 : Q *ᵥ (Q *ᵥ a) = (2 * c) • Q *ᵥ a - a := by
      have h3 := congrArg (Q *ᵥ ·) hAa
      simp only [mulVec_add, mulVec_smul, hdi] at h3
      rw [mulVec_mulVec a Q Qᵀ, mul_eq_one_comm.1 hQ, one_mulVec] at h3
      rw [← h3, add_sub_cancel_right]
    refine ⟨a, s⁻¹ • (Q *ᵥ a - c • a), ha, ?_, ?_, ?_, ?_⟩
    · rw [dotProduct_smul, smul_dotProduct, hsq, smul_eq_mul, smul_eq_mul,
        show 1 - 2 * c * c + c ^ 2 = s * s by rw [hss]; ring]
      field_simp
    · rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, ha, ← hc]; simp
    · rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]; module
    · rw [mulVec_smul, mulVec_sub, mulVec_smul, hQ2]
      have h3 : s = s⁻¹ * (1 - c ^ 2) := by rw [← hss]; field_simp
      ext j
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      nth_rw 2 [h3]; ring

end

/-- Definition B.1: the rotation `Q(q, K)` of two states in the open cone has a dominant plane. -/
theorem exists_dominantPlane [Nontrivial n] {q K : Matrix n n ℝ} (hq : q.PosDef) (hK : K.PosDef) :
    ∃ E θ, IsDominantPlane (polarQ q K) E θ := by
  have h1 := polarQ_mem hq hK
  refine exists_dominantPlane_of_rotation ((mem_orthogonalGroup_iff' _ _).1 h1) ?_
  have h2 := congrArg det (root_mul_polarQ hq hK)
  have h3 : 0 < (polarQ q K).det := by
    rw [det_mul, det_mul] at h2
    refine pos_of_mul_pos_right (a := (root (interaction q K)).det) ?_
      (root_posDef (interaction_posDef hq hK)).det_pos.le
    rw [h2]
    exact mul_pos (root_posDef hq).det_pos (root_posDef hK).det_pos
  have h4 := congrArg det ((mem_orthogonalGroup_iff _ _).1 h1)
  rw [det_mul, det_transpose, det_one] at h4
  nlinarith

/-! ### The angles, the envelope and the occupancy -/

/-- Definition B.1: `φ_pair`, the compact angle of `A_E B_E`. -/
noncomputable def pairAngle (E : Matrix n (Fin 2) ℝ) (q K : Matrix n n ℝ) : ℝ :=
  compactAngle (planeBoost E (root q) * planeBoost E (root K))

omit [DecidableEq n] in
/-- Definition B.1: `φ_model`, the compact angle of `Eᵀ M_r M_w E`. It is the angle of the
orthogonal polar factor if the determinant is positive (`compactAngle_spec`,
`compactAngle_needs_det`). -/
noncomputable def modelAngle (E : Matrix n (Fin 2) ℝ) (Mr Mw : Matrix n n ℝ) : ℝ :=
  compactAngle (Eᵀ * Mr * Mw * E)

/-- Definition B.1: the envelope `|tanh t tanh s|` of two rapidities. -/
noncomputable def envelope (t s : ℝ) : ℝ := |Real.tanh t * Real.tanh s|

/-- Definition B.1: the occupancy `|sin φ| / |tanh t tanh s|`, for `φ = φ_model`. -/
noncomputable def occupancy (φ t s : ℝ) : ℝ := |Real.sin φ| / envelope t s

/-- For the pair angle the occupancy is at most one, by Proposition B.1. A model angle with a larger
occupancy is not the compact angle of the two boosts. -/
theorem occupancy_pair_le_one (t s θ₁ θ₂ : ℝ) :
    occupancy (compactAngle (boost t θ₁ * boost s θ₂)) t s ≤ 1 :=
  div_le_one_of_le₀ (sin_compactAngle_le t s θ₁ θ₂).1 (abs_nonneg _)

end CommunicationTransport
