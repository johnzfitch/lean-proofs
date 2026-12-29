/-
"Reading the Residual", Section 2: Theorem 2.1, the residual that the coupled iteration already
holds, and the surrogate bounds (8) with the two remarks on how tight they are. The last theorem is
about the absolute perturbation in Remark 3.1.

The proof of Theorem 2.1 is the paper's: congruence invariance for (3), inversion and the monotone
square root for (4). For commuting `W` and `S` the residual is the square of `W S^{1/2}`, which
gives the equality case.
-/
import ReadingTheResidual.Frobenius
import ReadingTheResidual.Iteration
import ReadingTheResidual.Thompson
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ReadingTheResidual

open Matrix Filter Topology Asymptotics
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {S W R : Matrix n n ℝ}

/-! ### Theorem 2.1 -/

lemma posDef_sq (hW : W.PosDef) : (W ^ 2).PosDef := by
  have h := posDef_conj' PosDef.one hW
  rwa [mul_one, ← sq] at h

/-- Theorem 2.1, first sentence: `W` is the exact inverse square root of `S̃ = W^{-2}`. -/
theorem isInvSqrt (hW : W.PosDef) : (CFC.sqrt (W ^ 2)⁻¹)⁻¹ = W := by
  have h : CFC.sqrt (W ^ 2)⁻¹ = W⁻¹ := by
    refine CFC.sqrt_unique ?_ hW.inv.posSemidef.nonneg
    rw [sq, Matrix.mul_inv_rev]
  rw [h, inv_inv_of_posDef hW]

omit [DecidableEq n] in
lemma posDef_residual (hS : S.PosDef) (hW : W.PosDef) : (W * S * W).PosDef := posDef_conj' hS hW

/-- Theorem 2.1, equation (3): `d_T(S, W^{-2}) = ‖log(W S W)‖`. -/
theorem thompson_backward (hS : S.PosDef) (hW : W.PosDef) :
    thompson S (W ^ 2)⁻¹ = ‖CFC.log (W * S * W)‖ := by
  have h1 : W * (W ^ 2)⁻¹ * W = 1 := by
    rw [sq, Matrix.mul_inv_rev, ← mul_assoc, mul_inv_cancel_of_posDef hW, one_mul,
      inv_mul_cancel_of_posDef hW]
  have h2 := thompson_congruence hS (posDef_sq hW).inv hW.isUnit
  rw [transpose_eq_of_posDef hW, h1, thompson_one_right (posDef_residual hS hW)] at h2
  exact h2.symm

/-- Theorem 2.1, inequality (4): `d_T(W, S^{-1/2}) ≤ ½ ‖log(W S W)‖`. -/
theorem thompson_forward (hS : S.PosDef) (hW : W.PosDef) :
    thompson W (CFC.sqrt S)⁻¹ ≤ 1 / 2 * ‖CFC.log (W * S * W)‖ := by
  have hR := posDef_sqrt hS
  have hW2 := posDef_sq hW
  set η := ‖CFC.log (W * S * W)‖ with hη
  have h0 : 0 ≤ η := norm_nonneg _
  -- `e^{-η} S⁻¹ ≤ W² ≤ e^{η} S⁻¹`, that is `d_T(S⁻¹, W²) ≤ η`
  have h1 : thompson S⁻¹ (W ^ 2) ≤ η := by
    have h := thompson_inv hS hW2.inv
    rw [inv_inv_of_posDef hW2, thompson_backward hS hW] at h
    exact h.le
  obtain ⟨h2, h3⟩ := (thompson_le_iff hS.inv hW2 h0).1 h1
  have hsq : ∀ c : ℝ, (Real.exp (c / 2) • (CFC.sqrt S)⁻¹) * (Real.exp (c / 2) • (CFC.sqrt S)⁻¹) =
      Real.exp c • S⁻¹ := by
    intro c
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add, add_halves, ← Matrix.mul_inv_rev,
      sqrt_mul_sqrt hS]
  rw [thompson_comm hW hR.inv, thompson_le_iff hR.inv hW (by positivity)]
  constructor
  · refine le_of_mul_self_le ((hR.inv.smul (Real.exp_pos _)).posSemidef) hW ?_
    rw [show -(1 / 2 * η) = -η / 2 by ring, hsq, ← sq]
    exact h2
  · refine le_of_mul_self_le hW.posSemidef (hR.inv.smul (Real.exp_pos _)) ?_
    rw [show 1 / 2 * η = η / 2 by ring, hsq, ← sq]
    exact h3

open scoped Classical in
lemma commute_sqrt {m : Type*} [Fintype m] {S W : Matrix m m ℝ} (h : Commute W S) :
    Commute W (CFC.sqrt S) := (h.symm.cfcₙ_nnreal NNReal.sqrt).symm

open scoped Classical in
lemma posDef_mul_of_commute {m : Type*} [Fintype m] {A B : Matrix m m ℝ} (hA : A.PosDef)
    (hB : B.PosDef) (h : Commute A B) : (A * B).PosDef := by
  have h1 := posDef_conj' hB (posDef_sqrt hA)
  rwa [mul_assoc, (commute_sqrt h.symm).eq, ← mul_assoc, sqrt_mul_sqrt hA] at h1

/-- Theorem 2.1, the equality case: (4) is an equality when `W` commutes with `S`. -/
theorem thompson_forward_eq (hS : S.PosDef) (hW : W.PosDef) (h : Commute W S) :
    thompson W (CFC.sqrt S)⁻¹ = 1 / 2 * ‖CFC.log (W * S * W)‖ := by
  have hR := posDef_sqrt hS
  have hWR : Commute W (CFC.sqrt S) := commute_sqrt h
  have hP : (W * CFC.sqrt S).PosDef := posDef_mul_of_commute hW hR hWR
  -- the residual is a square
  have h1 : W * S * W = (W * CFC.sqrt S) ^ 2 := by
    rw [sq, mul_assoc W, mul_assoc W, h.symm.eq]
    nth_rewrite 1 [← sqrt_mul_sqrt hS]
    rw [← mul_assoc W, ← mul_assoc W, ← mul_assoc, ← mul_assoc, mul_assoc W _ W, hWR.symm.eq,
      ← mul_assoc W]
  have h2 : CFC.log (W * S * W) = (2 : ℕ) • CFC.log (W * CFC.sqrt S) := by
    rw [h1, CFC.log_pow 2 _ (fun x hx => (spectrum_pos hP hx).ne') hP.isHermitian]
  -- congruence by `S^{1/4}`
  have hG := posDef_sqrt hR
  have hWG : Commute W (CFC.sqrt (CFC.sqrt S)) := commute_sqrt hWR
  have h3 := thompson_congruence hW hR.inv hG.isUnit
  have h4 : CFC.sqrt (CFC.sqrt S) * W * CFC.sqrt (CFC.sqrt S) = W * CFC.sqrt S := by
    rw [← hWG.eq, mul_assoc, sqrt_mul_sqrt hR]
  have h5 : CFC.sqrt (CFC.sqrt S) * (CFC.sqrt S)⁻¹ * CFC.sqrt (CFC.sqrt S) = 1 := by
    nth_rewrite 2 [← sqrt_mul_sqrt hR]
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_inv_cancel_of_posDef hG, one_mul,
      inv_mul_cancel_of_posDef hG]
  rw [transpose_eq_of_posDef hG, h4, h5, thompson_one_right hP] at h3
  rw [← h3, h2, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num)]
  push_cast; ring

/-- After Lemma 2.2: `P_k` is the residual of Theorem 2.1. If `W_k = Z_k/√L` is positive definite,
the backward error of `W_k` is `‖log P_k‖`, and its forward error is at most half of that. -/
theorem thompson_coupled (hS : S.PosDef) {L : ℝ} (hL : 0 < L) (a b : ℕ → ℝ) (k : ℕ)
    (hW : (iterW S L a b k).PosDef) :
    thompson S (iterW S L a b k ^ 2)⁻¹ = ‖CFC.log (iterP S L a b k)‖ ∧
      thompson (iterW S L a b k) (CFC.sqrt S)⁻¹ = 1 / 2 * ‖CFC.log (iterP S L a b k)‖ := by
  rw [iterP_eq_residual S L a b k hL]
  exact ⟨thompson_backward hS hW, thompson_forward_eq hS hW
    ((commute_iterZ S L a b k).symm.smul_left _)⟩

/-- A remark on the proof of Theorem 2.1. For commuting `W` and `S` the chain
`e^{-η} S ≤ W^{-2} ≤ e^η S` with `η = d_T(S, W^{-2})` does not consist of equalities on each
eigenvalue: for `S = 1` and `W = 2` in one dimension the right one is strict. The equality case
itself is `thompson_forward_eq`. -/
theorem chain_not_equality : ∃ S W : Matrix (Fin 1) (Fin 1) ℝ,
    S.PosDef ∧ W.PosDef ∧ Commute W S ∧ (W ^ 2)⁻¹ ≠ Real.exp (thompson S (W ^ 2)⁻¹) • S := by
  refine ⟨1, (2 : ℝ) • 1, PosDef.one, PosDef.one.smul two_pos, Commute.one_right _, fun h => ?_⟩
  have h1 : (((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2)⁻¹ = (1 / 4 : ℝ) • 1 := by
    refine inv_eq_right_inv ?_
    rw [smul_pow, one_pow, smul_mul_smul_comm, mul_one]
    norm_num
  have h2 := congrFun (congrFun h 0) 0
  nth_rewrite 1 [h1] at h2
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h2
  have h3 := Real.one_le_exp (thompson_nonneg (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2)⁻¹)
  linarith

/-- `W_k` is positive definite as long as the factors `Q_0, …, Q_{k-1}` are, so that the
certificate applies to it. -/
theorem posDef_iterW (S : Matrix n n ℝ) {L : ℝ} (hL : 0 < L) (a b : ℕ → ℝ) (k : ℕ)
    (hQ : ∀ j < k, (iterQ S L a b j).PosDef) : (iterW S L a b k).PosDef := by
  have h : ∀ k, (∀ j < k, (iterQ S L a b j).PosDef) → (iterZ S L a b k).PosDef := by
    intro k
    induction k with
    | zero => exact fun _ => by rw [iterZ_zero]; exact PosDef.one
    | succ k ih =>
      intro hQ
      rw [iterZ_succ]
      exact posDef_mul_of_commute (hQ k (Nat.lt_succ_self k))
        (ih fun j hj => hQ j (hj.trans (Nat.lt_succ_self k))) (commute_iterZ_iterQ S L a b k).symm
  exact (h k hQ).smul (inv_pos.2 (Real.sqrt_pos.2 hL))

/-- `a I + b P` is positive definite iff `a + b p > 0` for every eigenvalue `p` of `P`. -/
lemma posDef_smul_one_add {P : Matrix n n ℝ} (hP : P.IsHermitian) (a b : ℝ) :
    (a • 1 + b • P).PosDef ↔ ∀ p ∈ spectrum ℝ P, 0 < a + b * p := by
  have hsa : IsSelfAdjoint P := hP
  have h : cfc (fun p : ℝ => a + b * p) P = a • 1 + b • P := by
    rw [cfc_const_add a (fun p => b * p) P, cfc_const_mul_id b P, Algebra.algebraMap_eq_smul_one]
  rw [← isStrictlyPositive_iff_posDef, ← h,
    cfc_isStrictlyPositive_iff (fun p : ℝ => a + b * p) P (by fun_prop) hsa]

/-! ### The surrogate (8) -/

lemma cfc_one_sub (hR : R.IsHermitian) : cfc (fun x : ℝ => 1 - x) R = 1 - R := by
  have hsa : IsSelfAdjoint R := hR
  rw [cfc_sub (fun _ => 1) (fun x => x) R, cfc_const_one ℝ R, cfc_id' ℝ R]

lemma abs_one_sub_le (hR : R.IsHermitian) {x : ℝ} (hx : x ∈ spectrum ℝ R) :
    |1 - x| ≤ ‖1 - R‖ := by
  have hsa : IsSelfAdjoint R := hR
  have h := norm_apply_le_norm_cfc (fun x : ℝ => 1 - x) R hx (by fun_prop) hsa
  rwa [cfc_one_sub hR] at h

/-- The bound (8), first half: if `δ = ‖I - R‖_op < 1`, then `‖log R‖_op ≤ -log(1 - δ)`. The matrix
`R` is only assumed symmetric; it is positive definite because `δ < 1`. -/
theorem norm_log_le_surrogate (hR : R.IsHermitian) (h : ‖1 - R‖ < 1) :
    ‖CFC.log R‖ ≤ -Real.log (1 - ‖1 - R‖) := by
  set δ := ‖1 - R‖ with hδ
  have h0 : 0 ≤ δ := norm_nonneg _
  have h1 : 0 < 1 - δ := by linarith
  have h2 : 0 ≤ -Real.log (1 - δ) := by
    have := Real.log_nonpos h1.le (by linarith)
    linarith
  refine norm_cfc_le h2 fun x hx => ?_
  have h3 := abs_le.1 (abs_one_sub_le hR hx)
  have hx0 : 0 < x := by linarith [h3.2]
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rw [neg_neg]
    exact Real.log_le_log h1 (by linarith [h3.2])
  · rw [← Real.log_inv]
    refine Real.log_le_log hx0 ?_
    rw [le_inv_comm₀ hx0 h1, inv_eq_one_div, le_div_iff₀ hx0]
    nlinarith [h3.1, h3.2]

/-- The surrogate is nearly tight: the true value is at least `log(1 + δ)`, since some eigenvalue of
`R` is `1 + δ` or `1 - δ`. -/
theorem log_le_norm_log (hR : R.IsHermitian) (h : ‖1 - R‖ < 1) :
    Real.log (1 + ‖1 - R‖) ≤ ‖CFC.log R‖ := by
  have hsa : IsSelfAdjoint R := hR
  cases isEmpty_or_nonempty n
  · rw [Subsingleton.elim (1 - R) 0]; simp
  have h1 := IsGreatest.norm_cfc (fun x : ℝ => 1 - x) R (by fun_prop) hsa
  rw [cfc_one_sub hR] at h1
  obtain ⟨x, hx, hδ⟩ := h1.1
  have h0 : 0 ≤ ‖1 - R‖ := norm_nonneg _
  have hc : ContinuousOn Real.log (spectrum ℝ R) := by
    refine Real.continuousOn_log.mono fun y hy => ?_
    have := (abs_le.1 (abs_one_sub_le hR hy)).2
    exact (show 0 < y by linarith).ne'
  refine le_trans ?_ (norm_apply_le_norm_cfc Real.log R hx hc hsa)
  simp only [Real.norm_eq_abs] at hδ ⊢
  rcases abs_cases (1 - x) with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have hx1 : x = 1 - ‖1 - R‖ := by linarith
    have hx0 : 0 < x := by linarith
    have h4 : 1 + ‖1 - R‖ ≤ x⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hx0, hx1]
      nlinarith
    have h5 := Real.log_le_log (by linarith) h4
    rw [Real.log_inv] at h5
    exact h5.trans (neg_le_abs _)
  · have hx1 : 1 + ‖1 - R‖ = x := by linarith
    rw [hx1]
    exact le_abs_self _

/-- Section 2.4: the bound `-log(1 - δ)` exceeds `‖log R‖` by at most the factor
`-log(1 - δ)/log(1 + δ)`. -/
theorem surrogate_le_factor_mul (hR : R.IsHermitian) (h : ‖1 - R‖ < 1) (h0 : 1 ≠ R) :
    -Real.log (1 - ‖1 - R‖) ≤
      -Real.log (1 - ‖1 - R‖) / Real.log (1 + ‖1 - R‖) * ‖CFC.log R‖ := by
  have hδ : 0 < ‖1 - R‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
  have h1 : 0 < Real.log (1 + ‖1 - R‖) := Real.log_pos (by linarith)
  have h2 : 0 ≤ -Real.log (1 - ‖1 - R‖) := by
    linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - ‖1 - R‖) (by linarith)]
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  exact mul_le_mul_of_nonneg_left (log_le_norm_log hR h) h2

/-- The factor between the two bounds is `-log(1 - δ)/log(1 + δ) = 1 + δ + O(δ²)`. -/
theorem surrogate_factor :
    (fun δ : ℝ => -Real.log (1 - δ) / Real.log (1 + δ) - (1 + δ)) =O[𝓝[>] 0] fun δ => δ ^ 2 := by
  refine IsBigO.of_bound 8 ?_
  have hmem : Set.Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hmem] with δ hδ
  obtain ⟨h0, h1⟩ := hδ
  have hb : δ ^ 3 / (1 - δ) ≤ 2 * δ ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_pos h0 3]
  have e1 := Real.abs_log_sub_add_sum_range_le (x := δ) (by rw [abs_of_pos h0]; linarith) 2
  have e2 := Real.abs_log_sub_add_sum_range_le (x := -δ)
    (by rw [abs_neg, abs_of_pos h0]; linarith) 2
  rw [abs_neg] at e2
  rw [abs_of_pos h0] at e1 e2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add] at e1 e2
  have e1 := abs_le.1 (e1.trans hb)
  have e2 := abs_le.1 (e2.trans hb)
  norm_num at e1 e2
  have h3 : 0 < δ ^ 3 := pow_pos h0 3
  have h2 : δ ^ 2 ≤ δ / 4 := by nlinarith
  have h4 : δ ^ 3 ≤ δ / 16 := by nlinarith
  have hl : 3 / 4 * δ ≤ Real.log (1 + δ) := by linarith [e2.1]
  have hl0 : 0 < Real.log (1 + δ) := by linarith
  have hN : |-Real.log (1 - δ) - (1 + δ) * Real.log (1 + δ)| ≤ 6 * δ ^ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]
  rw [div_sub' hl0.ne', norm_div, Real.norm_of_nonneg hl0.le, div_le_iff₀ hl0, Real.norm_eq_abs,
    mul_comm _ (1 + δ), Real.norm_of_nonneg (sq_nonneg δ)]
  refine hN.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg δ)]

/-- The bound (8), second half: the operator norm is at most the Frobenius norm. -/
theorem norm_le_frob (M : Matrix n n ℝ) : ‖M‖ ≤ frob M := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frob_nonneg M) fun x => ?_
  rw [frob, EuclideanSpace.norm_eq x, ← Real.sqrt_mul (frobSq_nonneg M), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) x
  simpa [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs] using h

/-- The Frobenius norm is at most `√d` times the operator norm. -/
theorem frob_le_sqrt_card_mul_norm (M : Matrix n n ℝ) :
    frob M ≤ √(Fintype.card n) * ‖M‖ := by
  have h : frobSq M ≤ Fintype.card n * ‖M‖ ^ 2 := by
    rw [frobSq, Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul Finset.univ _ (‖M‖ ^ 2) fun j _ => ?_).trans_eq (by simp)
    have h1 := l2_opNorm_mulVec M (EuclideanSpace.single j 1)
    rw [PiLp.norm_single, norm_one, mul_one] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  rw [frob, ← Real.sqrt_sq (norm_nonneg M), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt h

/-- The factor `√d` is reached, for example at the identity. -/
theorem frob_one : frob (1 : Matrix n n ℝ) = √(Fintype.card n) := by
  rw [frob, frobSq_eq_trace, transpose_one, mul_one, trace_one]

/-- The two halves of (8) together: the Frobenius residual certifies a bound when it is below
`1`. -/
theorem norm_log_le_frob (hR : R.IsHermitian) (h : frob (1 - R) < 1) :
    ‖CFC.log R‖ ≤ -Real.log (1 - frob (1 - R)) := by
  have h1 := norm_le_frob (1 - R)
  refine (norm_log_le_surrogate hR (h1.trans_lt h)).trans ?_
  have := Real.log_le_log (by linarith) (sub_le_sub_left h1 1)
  linarith

/-- Remark 3.1, the absolute perturbation: relative to the smallest eigenvalue `lo` of a positive
definite `P` with largest eigenvalue `hi`, a perturbation of size `‖P‖_F` has a size between
`κ(P) = hi/lo` and `√d κ(P)`. -/
theorem relative_size_frob {P : Matrix n n ℝ} (hP : P.PosDef) {lo hi : ℝ}
    (hlo : IsLeast (spectrum ℝ P) lo) (hhi : IsGreatest (spectrum ℝ P) hi) :
    hi / lo ≤ frob P / lo ∧ frob P / lo ≤ √(Fintype.card n) * (hi / lo) := by
  have hsa : IsSelfAdjoint P := hP.isHermitian
  have h0 : 0 < lo := spectrum_pos hP hlo.1
  have h1 : 0 < hi := spectrum_pos hP hhi.1
  have h2 : ‖P‖ = hi := by
    apply le_antisymm
    · conv_lhs => rw [← cfc_id' ℝ P]
      refine norm_cfc_le h1.le fun x hx => ?_
      rw [Real.norm_of_nonneg (spectrum_pos hP hx).le]
      exact hhi.2 hx
    · have h := norm_apply_le_norm_cfc (fun x : ℝ => x) P hhi.1
      rwa [cfc_id' ℝ P, Real.norm_of_nonneg h1.le] at h
  rw [← mul_div_assoc, ← h2]
  exact ⟨div_le_div_of_nonneg_right (norm_le_frob P) h0.le,
    div_le_div_of_nonneg_right (frob_le_sqrt_card_mul_norm P) h0.le⟩

end ReadingTheResidual
