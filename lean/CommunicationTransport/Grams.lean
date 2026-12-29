/-
"Beyond the Communication Map", Section 4: the Grams of a writer and a reader, the
coupling coefficient `C`, and the trace identity `C² = tr S` on the closed cone (Definition 4.1 and
Theorem 4.1(a)). Also here, because they only use the Grams: the range of `C` and Wang's formula
with the squared cosines (equations (1) and (2) of the paper), the rank count of Remark 4.1, and the
deletion of a subspace (Proposition 4.5).

The carrier is `Sym(d)`: symmetric real matrices with the trace form `⟨x, y⟩ = tr(xy)`, where
`P(a) x = a x a`. The index type `n` is any finite type; `d` is its cardinality.
-/
import CommunicationTransport.Spectral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank

namespace CommunicationTransport

open Matrix Finset
open scoped MatrixOrder

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-! ### Definition 4.1 -/

/-- The writer Gram `H_w = M_w M_wᵀ`. -/
def writerGram (M : Matrix n m ℝ) : Matrix n n ℝ := M * Mᵀ

/-- The reader Gram `G_r = M_rᵀ M_r`. -/
def readerGram (M : Matrix l n ℝ) : Matrix n n ℝ := Mᵀ * M

/-- The Gram state: the normalization to unit trace. -/
noncomputable def state (H : Matrix n n ℝ) : Matrix n n ℝ := (trace H)⁻¹ • H

/-- The interaction element `S = P(q^{1/2}) K = q^{1/2} K q^{1/2}`. -/
noncomputable def interaction (q K : Matrix n n ℝ) : Matrix n n ℝ := root q * K * root q

/-- The square of the Frobenius norm. -/
def frobSq (M : Matrix l m ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- Equation (1), the coupling coefficient `C = ‖RW‖_F / (‖R‖_F ‖W‖_F)`. -/
noncomputable def coupling (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) : ℝ :=
  √(frobSq (Mr * Mw)) / (√(frobSq Mr) * √(frobSq Mw))

open scoped Matrix.Norms.Frobenius in
/-- `frobSq` is the square of Mathlib's Frobenius norm. -/
lemma frobSq_eq_norm_sq (M : Matrix l m ℝ) : frobSq M = ‖M‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  simp [frobSq]

variable {q K : Matrix n n ℝ}

omit [Fintype n] in
lemma writerGram_posSemidef [Finite n] (M : Matrix n m ℝ) : (writerGram M).PosSemidef := by
  simpa [writerGram] using posSemidef_self_mul_conjTranspose M

omit [Fintype n] in
lemma readerGram_posSemidef [Finite n] (M : Matrix l n ℝ) : (readerGram M).PosSemidef := by
  simpa [readerGram] using posSemidef_conjTranspose_mul_self M

lemma trace_writerGram (M : Matrix n m ℝ) : trace (writerGram M) = frobSq M :=
  trace_mul_transpose_self M

lemma trace_readerGram (M : Matrix l n ℝ) : trace (readerGram M) = frobSq M := by
  rw [readerGram, trace_mul_comm, trace_mul_transpose_self]; rfl

lemma frobSq_nonneg (M : Matrix l m ℝ) : 0 ≤ frobSq M := by rw [frobSq]; positivity

lemma frobSq_eq_zero {M : Matrix l m ℝ} : frobSq M = 0 ↔ M = 0 := by
  rw [← trace_writerGram]; exact trace_mul_transpose_self_eq_zero

lemma state_posSemidef (hK : K.PosSemidef) : (state K).PosSemidef :=
  hK.smul (inv_nonneg.2 hK.trace_nonneg)

lemma trace_state (hK : trace K ≠ 0) : trace (state K) = 1 := by
  rw [state, trace_smul, smul_eq_mul, inv_mul_cancel₀ hK]

/-- The Gram state of a nonzero writer has unit trace. -/
lemma trace_state_writerGram {M : Matrix n m ℝ} (hM : M ≠ 0) :
    trace (state (writerGram M)) = 1 :=
  trace_state (by rw [trace_writerGram]; exact fun h => hM (frobSq_eq_zero.1 h))

/-- The Gram state of a nonzero reader has unit trace. -/
lemma trace_state_readerGram {M : Matrix l n ℝ} (hM : M ≠ 0) :
    trace (state (readerGram M)) = 1 :=
  trace_state (by rw [trace_readerGram]; exact fun h => hM (frobSq_eq_zero.1 h))

lemma interaction_posSemidef (hK : K.PosSemidef) : (interaction q K).PosSemidef :=
  posSemidef_conj_symm hK (root_transpose q)

/-! ### Theorem 4.1(a) -/

/-- Theorem 4.1(a), first part: `tr S = ⟨q, K⟩` for every `q` in the closed cone. No invertibility
and no normalization is needed. -/
theorem trace_interaction (hq : q.PosSemidef) (K : Matrix n n ℝ) :
    trace (interaction q K) = trace (q * K) := by
  rw [interaction, trace_mul_comm, ← Matrix.mul_assoc, root_mul_root hq]

/-- `‖M_r M_w‖_F² = tr S` for the raw interaction element `S = P(G^{1/2}) H`. -/
theorem frobSq_mul (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) :
    frobSq (Mr * Mw) = trace (interaction (readerGram Mr) (writerGram Mw)) := by
  rw [trace_interaction (readerGram_posSemidef Mr), ← trace_writerGram, writerGram, readerGram,
    writerGram, transpose_mul, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma coupling_sq_eq_div (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) :
    coupling Mr Mw ^ 2 = frobSq (Mr * Mw) / (frobSq Mr * frobSq Mw) := by
  rw [coupling, div_pow, mul_pow, Real.sq_sqrt (frobSq_nonneg _), Real.sq_sqrt (frobSq_nonneg _),
    Real.sq_sqrt (frobSq_nonneg _)]

/-- Theorem 4.1(a), before normalization: `C² = tr S / (tr G tr H)` with `S = P(G^{1/2}) H`. -/
theorem coupling_sq_raw (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) :
    coupling Mr Mw ^ 2 = trace (interaction (readerGram Mr) (writerGram Mw)) /
      (trace (readerGram Mr) * trace (writerGram Mw)) := by
  rw [coupling_sq_eq_div, frobSq_mul, trace_writerGram, trace_readerGram]

/-- Theorem 4.1(a), the trace identity `C² = tr S` with the unit-trace Gram states. If one of the
operators is zero, both sides are zero. -/
theorem coupling_sq (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) :
    coupling Mr Mw ^ 2 =
      trace (interaction (state (readerGram Mr)) (state (writerGram Mw))) := by
  rw [coupling_sq_raw, trace_interaction (readerGram_posSemidef Mr),
    trace_interaction (state_posSemidef (readerGram_posSemidef Mr)), state, state,
    smul_mul_smul_comm, trace_smul, smul_eq_mul, div_eq_inv_mul, mul_inv]

/-- `C² = ⟨q, K⟩` for the Gram states. -/
theorem coupling_sq_eq_inner (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) :
    coupling Mr Mw ^ 2 = trace (state (readerGram Mr) * state (writerGram Mw)) := by
  rw [coupling_sq, trace_interaction (state_posSemidef (readerGram_posSemidef Mr))]

lemma coupling_nonneg (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) : 0 ≤ coupling Mr Mw := by
  rw [coupling]; positivity

/-- The range in equation (1): `C ∈ [0, 1]`. -/
theorem coupling_mem_Icc (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) :
    coupling Mr Mw ∈ Set.Icc 0 1 := by
  refine ⟨coupling_nonneg _ _, ?_⟩
  open scoped Matrix.Norms.Frobenius in
  rw [coupling, frobSq_eq_norm_sq, frobSq_eq_norm_sq, frobSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact div_le_one_of_le₀ (frobenius_norm_mul Mr Mw) (by positivity)

/-- Equation (2), Wang's formula. If the columns `u_k` of `U` and `v_l` of `V` diagonalize the two
Grams, then `C² = ∑ p_k q_l ⟨u_k, v_l⟩²`, where `p_k = c_k / tr G` and `q_l = d_l / tr H`. For
orthogonal `U` and `V`, the case of the paper, `⟨u_k, v_l⟩` is the cosine of the angle between the
two directions, and `p_k`, `q_l` are the fractions of the trace that they carry. The formula itself
does not need orthogonality. -/
theorem coupling_sq_eq_sum_cos [DecidableEq n] (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ)
    {U V : Matrix n n ℝ} {c d : n → ℝ} (hG : readerGram Mr = U * diagonal c * Uᵀ)
    (hH : writerGram Mw = V * diagonal d * Vᵀ) :
    coupling Mr Mw ^ 2 = ∑ k, ∑ l, (c k / trace (readerGram Mr)) *
      (d l / trace (writerGram Mw)) * (U.col k ⬝ᵥ V.col l) ^ 2 := by
  have key : trace (readerGram Mr * writerGram Mw) =
      ∑ k, ∑ l, c k * d l * (U.col k ⬝ᵥ V.col l) ^ 2 := by
    have h1 : trace (readerGram Mr * writerGram Mw) =
        trace (diagonal c * (Uᵀ * V) * diagonal d * (Uᵀ * V)ᵀ) := by
      rw [hG, hH, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h1, trace]
    refine sum_congr rfl fun k _ => ?_
    rw [diag_apply, mul_apply]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_diagonal, diagonal_mul, transpose_apply]
    have h2 : (Uᵀ * V) k l = U.col k ⬝ᵥ V.col l := rfl
    rw [h2]; ring
  rw [coupling_sq_raw, trace_interaction (readerGram_posSemidef Mr), key, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun l _ => by rw [div_mul_div_comm, div_mul_eq_mul_div]

/-! ### Remark 4.1: the Grams of heads are singular -/

/-- The rank count of Remark 4.1: a writer `M = W_O W_Vᵀ` with `d_head` columns has a Gram of rank
at most `d_head`. -/
theorem rank_writerGram_le (WO : Matrix n m ℝ) (WV : Matrix l m ℝ) :
    (writerGram (WO * WVᵀ)).rank ≤ Fintype.card m := by
  rw [writerGram, Matrix.mul_assoc]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width WO)

theorem rank_readerGram_le (WQ : Matrix l m ℝ) (WK : Matrix n m ℝ) :
    (readerGram (WQ * WKᵀ)).rank ≤ Fintype.card m := by
  have h : readerGram (WQ * WKᵀ) = writerGram (WK * WQᵀ) := by
    simp [readerGram, writerGram]
  rw [h]; exact rank_writerGram_le _ _

/-- Remark 4.1: with fewer columns than `d` the Gram is not in the open cone, and its kernel has
dimension at least `d - d_head`. -/
theorem writerGram_singular (WO : Matrix n m ℝ) (WV : Matrix l m ℝ)
    (h : Fintype.card m < Fintype.card n) : ¬(writerGram (WO * WVᵀ)).PosDef ∧
      Fintype.card n - Fintype.card m ≤
        Module.finrank ℝ (LinearMap.ker (writerGram (WO * WVᵀ)).mulVecLin) := by
  classical
  have h1 := rank_writerGram_le WO WV
  constructor
  · intro hp
    have := rank_of_isUnit _ hp.isUnit
    omega
  · have h2 := LinearMap.finrank_range_add_finrank_ker (writerGram (WO * WVᵀ)).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h2
    change (writerGram (WO * WVᵀ)).rank + _ = _ at h2
    omega

/-- If the state `K` is not invertible, then `K^{1/2} X K^{1/2} = 0` for some symmetric `X ≠ 0`. -/
lemma exists_conj_root_eq_zero (hK : K.PosSemidef) (hK' : ¬K.PosDef) :
    ∃ X : Matrix n n ℝ, Xᵀ = X ∧ X ≠ 0 ∧ root K * X * root K = 0 := by
  classical
  have h1 : ¬IsUnit K := fun h => hK' (hK.posDef_iff_isUnit.2 h)
  have h2 : (root K).det = 0 := by
    by_contra h
    refine h1 ?_
    rw [isUnit_iff_isUnit_det, ← root_mul_root hK, det_mul]
    exact (Ne.isUnit h).mul (Ne.isUnit h)
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h2
  refine ⟨vecMulVec v v, by ext i j; simp [vecMulVec_apply, mul_comm], fun h => hv ?_, by
    rw [mul_vecMulVec, hv0]; simp⟩
  ext i
  simpa [vecMulVec_apply] using congrFun (congrFun h i) i

/-! ### Proposition 4.5: deletion is a Peirce compression -/

/-- Proposition 4.5: deleting a subspace with orthogonal projector `Π` from a writer,
`M ↦ E' M` with `E' = 1 - Π`, replaces the writer Gram `H` by `E' H E' = P(E') H`. Only the
symmetry of `Π` is used. -/
theorem writerGram_deletion [DecidableEq n] {Pr : Matrix n n ℝ} (hP : Prᵀ = Pr)
    (M : Matrix n m ℝ) :
    writerGram ((1 - Pr) * M) = (1 - Pr) * writerGram M * (1 - Pr) := by
  rw [writerGram, writerGram, transpose_mul, transpose_sub, transpose_one, hP]
  simp only [Matrix.mul_assoc]

/-- Proposition 4.5: `P(E')` is the Peirce projection onto `V₁(E') = V₀(E)`. For an orthogonal
projector `E` and `E' = 1 - E`, a symmetric `x` satisfies `E' ∘ x = x` iff `E ∘ x = 0` iff it is
fixed by `P(E')`; and the image of `P(E')` lies there. Here `a ∘ b = ½(ab + ba)`. -/
theorem compression_peirce [DecidableEq n] {E x : Matrix n n ℝ} (hE : E * E = E) :
    ((1 / 2 : ℝ) • ((1 - E) * x + x * (1 - E)) = x ↔ (1 / 2 : ℝ) • (E * x + x * E) = 0) ∧
    ((1 / 2 : ℝ) • (E * x + x * E) = 0 ↔ (1 - E) * x * (1 - E) = x) ∧
    (1 - E) * ((1 - E) * x * (1 - E)) * (1 - E) = (1 - E) * x * (1 - E) := by
  have hE' : (1 - E) * (1 - E) = 1 - E := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hE]; simp
  have h0 : E * (1 - E) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hE, sub_self]
  have h0' : (1 - E) * E = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hE, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · have h : (1 / 2 : ℝ) • ((1 - E) * x + x * (1 - E)) = x - (1 / 2 : ℝ) • (E * x + x * E) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; module
    rw [h, sub_eq_self]
  · constructor
    · intro h
      have h1 : E * x + x * E = 0 := (smul_eq_zero.1 h).resolve_left (by norm_num)
      have h2 : E * x = -(x * E) := eq_neg_of_add_eq_zero_left h1
      have h3 : E * x = -(E * x * E) := by
        conv_lhs => rw [← hE, Matrix.mul_assoc, h2, Matrix.mul_neg, ← Matrix.mul_assoc]
      have h4 : E * x * E = 0 := by
        have h5 : E * x * E = -(E * x * E) := by
          conv_lhs => rw [h3, Matrix.neg_mul, Matrix.mul_assoc, hE]
        have h6 : (2 : ℝ) • (E * x * E) = 0 := by linear_combination (norm := module) h5
        exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
      have h6 : E * x = 0 := by rw [h3, h4, neg_zero]
      have h7 : x * E = 0 := by rw [h6] at h2; exact neg_eq_zero.1 h2.symm
      rw [Matrix.sub_mul, h6, Matrix.one_mul, sub_zero, Matrix.mul_sub, h7, Matrix.mul_one,
        sub_zero]
    · intro h
      have h1 : E * x = 0 := by
        rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h0, Matrix.zero_mul, Matrix.zero_mul]
      have h2 : x * E = 0 := by rw [← h, Matrix.mul_assoc, h0', Matrix.mul_zero]
      rw [h1, h2, add_zero, smul_zero]
  · calc _ = ((1 - E) * (1 - E)) * x * ((1 - E) * (1 - E)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE']

/-- The support idempotent `e_w` of `H`: the orthogonal projector onto the range of `H`, that is,
the sum of the spectral idempotents of the nonzero eigenvalues. -/
noncomputable def support [DecidableEq n] (H : Matrix n n ℝ) : Matrix n n ℝ :=
  1 - specProj H 0

lemma support_transpose [DecidableEq n] {H : Matrix n n ℝ} (hH : Hᵀ = H) :
    (support H)ᵀ = support H := by
  rw [support, transpose_sub, transpose_one, specProj_transpose hH]

lemma support_mul_self [DecidableEq n] {H : Matrix n n ℝ} (hH : Hᵀ = H) :
    support H * support H = support H := by
  rw [support, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    specProj_mul_self hH, sub_self, sub_zero]

lemma support_mul [DecidableEq n] {H : Matrix n n ℝ} (hH : Hᵀ = H) : support H * H = H := by
  rw [support, Matrix.sub_mul, Matrix.one_mul, specProj_mul hH, zero_smul, sub_zero]

lemma mul_support [DecidableEq n] {H : Matrix n n ℝ} (hH : Hᵀ = H) : H * support H = H := by
  rw [support, Matrix.mul_sub, Matrix.mul_one, mul_specProj hH, zero_smul, sub_zero]

/-- The support idempotent fixes exactly the range of `H`. -/
lemma support_mulVec_eq_iff [DecidableEq n] {H : Matrix n n ℝ} (hH : Hᵀ = H) (v : n → ℝ) :
    support H *ᵥ v = v ↔ v ∈ LinearMap.range H.mulVecLin := by
  constructor
  · intro h
    have h1 : support H = H * cfc (fun x : ℝ => x⁻¹) H := by
      obtain ⟨U, d, hU, rfl⟩ := exists_frame hH
      rw [support, specProj_frame hU, cfc_frame hU, frame_mul hU, sub_eq_iff_eq_add,
        ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
      have h2 : (fun i => d i * (d i)⁻¹ + if d i = 0 then (1 : ℝ) else 0) = fun _ => 1 := by
        ext i
        by_cases h : d i = 0
        · simp [h]
        · simp [h]
      rw [h2, diagonal_one, Matrix.mul_one, mul_eq_one_comm.1 hU]
    refine ⟨cfc (fun x : ℝ => x⁻¹) H *ᵥ v, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, ← h1, h]
  · rintro ⟨w, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, support_mul hH]

/-- Proposition 4.5, last sentence: deleting the head itself, `E = e_w`, sends its Gram to zero. -/
theorem deletion_support [DecidableEq n] {H : Matrix n n ℝ} (hH : Hᵀ = H) :
    (1 - support H) * H * (1 - support H) = 0 := by
  rw [Matrix.sub_mul 1, Matrix.one_mul, support_mul hH, sub_self, Matrix.zero_mul]

end CommunicationTransport
