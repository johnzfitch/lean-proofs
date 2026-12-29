/-
"Beyond the Communication Map", Definition B.2: the support regimes of a pair of Gram states, and
what Theorem 4.1 gives in regime R1.

The supports of the states are their ranges `𝒮_q`, `𝒮_K`, and `ι = dim(𝒮_q ∩ 𝒮_K)`,
`υ = dim(𝒮_q + 𝒮_K)`. For nonzero states exactly one of the three regimes holds. In R1 the two
supports are equal, and the partial isometry of the polar decomposition
`q^{1/2} K^{1/2} = S^{1/2} V'` is orthogonal on the common support: `V' V'ᵀ = V'ᵀ V' = F` with the
support idempotent `F`. It is the only such matrix, the canonical compact factor of the definition.
-/
import CommunicationTransport.Singular

namespace CommunicationTransport

open Matrix
open scoped MatrixOrder

variable {n : Type*} [Fintype n] {q K : Matrix n n ℝ}

/-- `ι = dim(𝒮_q ∩ 𝒮_K)`. -/
noncomputable def supportInter (q K : Matrix n n ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range q.mulVecLin ⊓ LinearMap.range K.mulVecLin : Submodule ℝ (n → ℝ))

/-- `υ = dim(𝒮_q + 𝒮_K)`. -/
noncomputable def supportUnion (q K : Matrix n n ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range q.mulVecLin ⊔ LinearMap.range K.mulVecLin : Submodule ℝ (n → ℝ))

/-- Definition B.2, R1, exact common support: `ι = υ`. -/
def RegimeOne (q K : Matrix n n ℝ) : Prop := supportInter q K = supportUnion q K

/-- Definition B.2, R2, partial common support: `0 < ι < υ`. -/
def RegimeTwo (q K : Matrix n n ℝ) : Prop :=
  0 < supportInter q K ∧ supportInter q K < supportUnion q K

/-- Definition B.2, R3, no common support: `ι = 0`. -/
def RegimeThree (q K : Matrix n n ℝ) : Prop := supportInter q K = 0

lemma supportInter_le (q K : Matrix n n ℝ) : supportInter q K ≤ supportUnion q K :=
  Submodule.finrank_mono (inf_le_left.trans le_sup_left)

/-- Exactly one of the three regimes holds for a pair of states, if `q ≠ 0`. -/
theorem regime_trichotomy (hq : q ≠ 0) (K : Matrix n n ℝ) :
    (RegimeOne q K ∨ RegimeTwo q K ∨ RegimeThree q K) ∧ ¬(RegimeOne q K ∧ RegimeTwo q K) ∧
      ¬(RegimeOne q K ∧ RegimeThree q K) ∧ ¬(RegimeTwo q K ∧ RegimeThree q K) := by
  classical
  have h1 := supportInter_le q K
  have h2 : 0 < supportUnion q K := by
    refine Nat.pos_of_ne_zero fun h => hq ?_
    have h3 := Submodule.finrank_eq_zero.1 h
    have h4 : LinearMap.range q.mulVecLin = ⊥ := le_bot_iff.1 (le_sup_left.trans h3.le)
    rw [LinearMap.range_eq_bot] at h4
    ext i j
    simpa using congrFun (LinearMap.congr_fun h4 (Pi.single j 1)) i
  unfold RegimeOne RegimeTwo RegimeThree
  omega

/-- R1 says that the two supports are equal. -/
theorem regimeOne_iff : RegimeOne q K ↔
    LinearMap.range q.mulVecLin = LinearMap.range K.mulVecLin := by
  constructor
  · intro h
    have h1 := Submodule.eq_of_le_of_finrank_eq
      ((inf_le_left (a := LinearMap.range q.mulVecLin) (b := LinearMap.range K.mulVecLin)).trans
        le_sup_left) h
    exact le_antisymm ((le_sup_left.trans h1.ge).trans inf_le_right)
      ((le_sup_right.trans h1.ge).trans inf_le_left)
  · intro h
    rw [RegimeOne, supportInter, supportUnion, h, inf_idem, sup_idem]

variable [DecidableEq n]

/-- Two symmetric matrices with the same range have the same support idempotent. -/
lemma support_congr {A B : Matrix n n ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin) : support A = support B := by
  have h1 : support A * support B = support B :=
    support_mul_eq_of_range hA (by rw [range_support hB, h])
  have h2 : support B * support A = support A :=
    support_mul_eq_of_range hB (by rw [range_support hA, h])
  have h3 := congrArg transpose h2
  rw [transpose_mul, support_transpose hA, support_transpose hB, h1] at h3
  exact h3.symm

lemma root_mul_support {A : Matrix n n ℝ} (hA : A.PosSemidef) : root A * support A = root A := by
  have h := congrArg transpose (support_mul_root hA)
  rwa [transpose_mul, support_transpose (transpose_of_posSemidef hA), root_transpose] at h

/-- Definition B.2, regime R1: "Theorem 4.1(c) applies inside the common face and the compact factor
is canonical". For states with a common support, with the support idempotent `F`, there is exactly
one `V` with `q^{1/2} K^{1/2} = S^{1/2} V` that is orthogonal on the common support,
`V Vᵀ = Vᵀ V = F`. -/
theorem regimeOne_polar (hq : q.PosSemidef) (hK : K.PosSemidef) (h : RegimeOne q K) :
    support q = support K ∧ ∃! V : Matrix n n ℝ, root q * root K = root (interaction q K) * V ∧
      V * Vᵀ = support q ∧ Vᵀ * V = support q := by
  have hqt := transpose_of_posSemidef hq
  have hKt := transpose_of_posSemidef hK
  have hqK := support_congr hqt hKt (regimeOne_iff.1 h)
  refine ⟨hqK, ?_⟩
  set F := support q with hF
  set M := root q * root K with hM
  have hS : M * Mᵀ = interaction q K := root_mul_root_gram hK
  have hSt : (interaction q K)ᵀ = interaction q K := by rw [← hS]; simp
  set Pr := support (interaction q K) with hPr
  have hFt : Fᵀ = F := support_transpose hqt
  have hPt : Prᵀ = Pr := support_transpose hSt
  have hFF : F * F = F := support_mul_self hqt
  have inv : ∀ A : Matrix n n ℝ, Aᵀ = A → ∀ X : Matrix n n ℝ, X * A = 0 → X * support A = 0 := by
    intro A hA X hX
    refine ext_of_mulVec_single fun i => ?_
    obtain ⟨y, hy⟩ : support A *ᵥ Pi.single i 1 ∈ LinearMap.range A.mulVecLin := by
      rw [← range_support hA]; exact ⟨_, rfl⟩
    rw [← mulVec_mulVec, ← hy, mulVecLin_apply, mulVec_mulVec, hX, zero_mulVec, zero_mulVec]
  -- the support of `S` is the common support
  have hPF : Pr * F = F := by
    have h1 : (1 - Pr) * root q * root K = 0 := by
      rw [Matrix.mul_assoc, ← hM, Matrix.sub_mul, Matrix.one_mul, hPr, ← hS, support_mul_of_gram,
        sub_self]
    have h2 : (1 - Pr) * root q * support K = 0 := inv K hKt _ (by
      rw [← root_mul_root hK, ← Matrix.mul_assoc, h1, Matrix.zero_mul])
    rw [← hqK, Matrix.mul_assoc, root_mul_support hq] at h2
    have h3 : (1 - Pr) * F = 0 := inv q hqt _ (by
      rw [← root_mul_root hq, ← Matrix.mul_assoc, h2, Matrix.zero_mul])
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h3
    exact h3.symm
  have hFP : F * Pr = Pr := by
    have h1 : (1 - F) * interaction q K = 0 := by
      rw [interaction, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hF,
        support_mul_root hq, sub_self, Matrix.zero_mul, Matrix.zero_mul]
    have h2 := inv _ hSt _ h1
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h2
    exact h2.symm
  have hPeq : Pr = F := by
    have h1 := congrArg transpose hFP
    rw [transpose_mul, hFt, hPt, hPF] at h1
    exact h1.symm
  set V := orientation M with hV
  have h1 : V * Vᵀ = F := by rw [hV, orientation_mul_transpose, hS, ← hPr, hPeq]
  have hVF : V * F = V := by
    have h2 : M * F = M := by
      rw [hM, Matrix.mul_assoc, hqK, root_mul_support hK]
    rw [hV, orientation, Matrix.mul_assoc, h2]
  have h2 : Vᵀ * V = F := by
    have e1 : Vᵀ * V * F = Vᵀ * V := by rw [Matrix.mul_assoc, hVF]
    have e2 : F * (Vᵀ * V) = Vᵀ * V := by
      have := congrArg transpose e1
      rwa [transpose_mul, transpose_mul, transpose_transpose, hFt] at this
    have e3 : Vᵀ * V * (Vᵀ * V) = Vᵀ * V := by
      have h3 : V * Vᵀ * V = V := orientation_isPartialIsometry M
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, h3]
    have e4 : (F - Vᵀ * V) * (F - Vᵀ * V)ᵀ = F - Vᵀ * V := by
      rw [transpose_sub, transpose_mul, transpose_transpose, hFt, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, hFF, e1, e2, e3, sub_self, sub_zero]
    have e5 : trace ((F - Vᵀ * V) * (F - Vᵀ * V)ᵀ) = 0 := by
      rw [e4, trace_sub, trace_mul_comm Vᵀ, h1, sub_self]
    exact (sub_eq_zero.1 (trace_mul_transpose_self_eq_zero.1 e5)).symm
  refine ⟨V, ⟨by rw [← hS]; exact (root_mul_orientation M).symm, h1, h2⟩, ?_⟩
  rintro W ⟨w1, w2, w3⟩
  refine eq_orientation (by rw [hS]; exact w1) ?_
  have h3 : F * W = W := by
    have e1 : (W - F * W) * (W - F * W)ᵀ = 0 := by
      have e2 : W - F * W = (1 - F) * W := by rw [Matrix.sub_mul, Matrix.one_mul]
      rw [e2, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, w2, ← Matrix.mul_assoc,
        Matrix.sub_mul, Matrix.one_mul, hFF, sub_self, Matrix.zero_mul]
    exact (sub_eq_zero.1 (mul_transpose_self_eq_zero.1 e1)).symm
  rw [hS, ← range_support hSt, ← hPr, hPeq, ← h3, mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

end CommunicationTransport
