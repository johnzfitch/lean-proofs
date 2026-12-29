/-
"Reading the Residual", Sections 5.1 and 5.2: congruence invariance of the log-determinant
divergence (18), the gauge (19) as the kernel of `(S_a, S_b) ↦ S_b ⊗ S_a`, what the ridge does to
it, the symmetric point of a gauge class, Remark 5.1, and the positivity condition at the end of
Section 4.3.
-/
import ReadingTheResidual.Thompson
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace ReadingTheResidual

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-! ### The log-determinant divergence -/

/-- The right side of (18), `tr(K⁻¹ Σ) - log det(K⁻¹ Σ) - d`, the log-determinant or Burg
divergence. -/
noncomputable def burg (M K : Matrix n n ℝ) : ℝ :=
  (K⁻¹ * M).trace - Real.log (K⁻¹ * M).det - Fintype.card n

/-- Under a simultaneous congruence `K⁻¹ Σ` changes by a similarity. -/
theorem congruence_similarity {G : Matrix n n ℝ} (hG : IsUnit G) (M K : Matrix n n ℝ) :
    (G * K * Gᵀ)⁻¹ * (G * M * Gᵀ) = (Gᵀ)⁻¹ * (K⁻¹ * M) * Gᵀ := by
  have h : IsUnit G.det := (isUnit_iff_isUnit_det G).1 hG
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [mul_assoc]
  rw [← mul_assoc G⁻¹ G, nonsing_inv_mul G h, one_mul]

/-- The defining property of the divergence (18): it does not change under
`(Σ, K) ↦ (G Σ Gᵀ, G K Gᵀ)` with an invertible `G`. -/
theorem burg_congruence {G : Matrix n n ℝ} (hG : IsUnit G) (M K : Matrix n n ℝ) :
    burg (G * M * Gᵀ) (G * K * Gᵀ) = burg M K := by
  have h : IsUnit (Gᵀ).det := by rw [det_transpose]; exact (isUnit_iff_isUnit_det G).1 hG
  rw [burg, congruence_similarity hG, trace_mul_comm, ← mul_assoc, mul_nonsing_inv _ h, one_mul,
    det_mul, det_mul, mul_right_comm, ← det_mul, nonsing_inv_mul _ h, det_one, one_mul, burg]

/-! ### The gauge -/

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- Equation (19): for positive definite factors, `S_b ⊗ S_a = S_b' ⊗ S_a'` exactly when
`(S_a', S_b') = (c S_a, c⁻¹ S_b)` for some `c > 0`. -/
theorem kronecker_eq_iff [Nonempty m] [Nonempty n] {Sa Sa' : Matrix m m ℝ} {Sb Sb' : Matrix n n ℝ}
    (ha : Sa.PosDef) (hb : Sb.PosDef) (ha' : Sa'.PosDef) :
    Sb ⊗ₖ Sa = Sb' ⊗ₖ Sa' ↔ ∃ c : ℝ, 0 < c ∧ Sa' = c • Sa ∧ Sb' = c⁻¹ • Sb := by
  constructor
  · intro h
    have e : ∀ k l i j, Sb k l * Sa i j = Sb' k l * Sa' i j := fun k l i j =>
      congrFun (congrFun h (k, i)) (l, j)
    obtain ⟨k⟩ := ‹Nonempty n›
    obtain ⟨i⟩ := ‹Nonempty m›
    have h1 : 0 < Sb k k := hb.diag_pos
    have h2 : 0 < Sa i i := ha.diag_pos
    have h3 : 0 < Sa' i i := ha'.diag_pos
    have h4 : 0 < Sb' k k := by
      have := mul_pos h1 h2
      rw [e] at this
      exact (pos_iff_pos_of_mul_pos this).2 h3
    refine ⟨Sb k k / Sb' k k, div_pos h1 h4, ?_, ?_⟩
    · ext r s
      rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h4.ne', e, mul_comm]
    · ext r s
      have h5 := e r s i i
      have h6 := e k k i i
      rw [Matrix.smul_apply, smul_eq_mul, inv_div, div_mul_eq_mul_div, eq_div_iff h1.ne']
      have h7 : (Sb' r s * Sb k k - Sb' k k * Sb r s) * (Sa i i * Sa' i i) = 0 := by
        linear_combination (Sb' r s * Sa' i i) * h6 - (Sb' k k * Sa' i i) * h5
      rcases mul_eq_zero.1 h7 with h8 | h8
      · linarith
      · exact absurd h8 (mul_pos h2 h3).ne'
  · rintro ⟨c, hc, rfl, rfl⟩
    rw [kronecker_smul, smul_kronecker, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

open scoped Classical in
lemma sqrt_smul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    CFC.sqrt (c • A) = √c • CFC.sqrt A := by
  refine CFC.sqrt_unique ?_ ((posDef_sqrt hA).smul (Real.sqrt_pos.2 hc)).posSemidef.nonneg
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt hc.le, sqrt_mul_sqrt hA]

lemma inv_sqrt_smul {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (CFC.sqrt (c • A))⁻¹ = (√c)⁻¹ • (CFC.sqrt A)⁻¹ := by
  rw [sqrt_smul hA hc]
  exact inv_smul (CFC.sqrt A) (Units.mk0 (√c) (Real.sqrt_pos.2 hc).ne')
    ((isUnit_iff_isUnit_det _).1 (posDef_sqrt hA).isUnit)

/-- The update `U = S_a^{-1/2} N S_b^{-1/2}` is invariant under the gauge: the two factors pick up
`c^{-1/2}` and `c^{1/2}`. -/
theorem update_gauge {Sa : Matrix m m ℝ} {Sb : Matrix n n ℝ} (ha : Sa.PosDef) (hb : Sb.PosDef)
    (N : Matrix m n ℝ) {c : ℝ} (hc : 0 < c) :
    (CFC.sqrt (c • Sa))⁻¹ * N * (CFC.sqrt (c⁻¹ • Sb))⁻¹ =
      (CFC.sqrt Sa)⁻¹ * N * (CFC.sqrt Sb)⁻¹ := by
  rw [inv_sqrt_smul ha hc, inv_sqrt_smul hb (inv_pos.2 hc), Real.sqrt_inv, inv_inv]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 hc).ne', one_smul]

omit [Fintype m] in
/-- The ridge does not scale with a factor: `c S + ε I` is the rescaled `c (S + ε I)` only for
`ε = 0` or `c = 1`. -/
theorem ridge_factor_iff [Nonempty m] (S : Matrix m m ℝ) (c ε : ℝ) :
    c • S + ε • (1 : Matrix m m ℝ) = c • (S + ε • 1) ↔ ε = 0 ∨ c = 1 := by
  obtain ⟨i⟩ := ‹Nonempty m›
  constructor
  · intro h
    have h1 := congrFun (congrFun h i) i
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h1
    have h2 : ε * (c - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · simp
    · simp

omit [Fintype n] in
lemma posDef_add_ridge {S : Matrix n n ℝ} (hS : S.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    (S + ε • (1 : Matrix n n ℝ)).PosDef :=
  hS.add_posSemidef (PosSemidef.one.smul hε)

lemma eq_smul_of_inv_sqrt {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) {d : ℝ}
    (h : (CFC.sqrt A)⁻¹ = d • (CFC.sqrt B)⁻¹) : B = (d * d) • A := by
  have h1 : A⁻¹ = (d * d) • B⁻¹ := by
    have e : ∀ {X : Matrix n n ℝ}, X.PosDef → (CFC.sqrt X)⁻¹ * (CFC.sqrt X)⁻¹ = X⁻¹ := fun hX => by
      rw [← Matrix.mul_inv_rev, sqrt_mul_sqrt hX]
    rw [← e hA, h, smul_mul_smul_comm, e hB]
  have hA' := (isUnit_iff_isUnit_det A).1 hA.isUnit
  have hB' := (isUnit_iff_isUnit_det B).1 hB.isUnit
  calc B = A * A⁻¹ * B := by rw [mul_nonsing_inv _ hA', one_mul]
    _ = (d * d) • A := by
      rw [h1, mul_smul_comm, smul_mul_assoc, mul_assoc, nonsing_inv_mul _ hB', mul_one]

/-- Section 5.2: the ridge breaks the gauge. If `S_a` is not a multiple of the identity, the update
with ridge, `N ↦ (S_a + ε I)^{-1/2} N (S_b + ε I)^{-1/2}`, is unchanged under
`(S_a, S_b) ↦ (c S_a, c⁻¹ S_b)` only for `ε = 0` or `c = 1`. -/
theorem ridge_gauge_iff [Nonempty n] {Sa : Matrix m m ℝ} {Sb : Matrix n n ℝ} (ha : Sa.PosDef)
    (hb : Sb.PosDef) (hs : ∀ a : ℝ, Sa ≠ a • 1) {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) :
    (∀ N : Matrix m n ℝ, (CFC.sqrt (c • Sa + ε • 1))⁻¹ * N * (CFC.sqrt (c⁻¹ • Sb + ε • 1))⁻¹ =
      (CFC.sqrt (Sa + ε • 1))⁻¹ * N * (CFC.sqrt (Sb + ε • 1))⁻¹) ↔ ε = 0 ∨ c = 1 := by
  constructor
  · intro h
    have : Nonempty m := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      exact hs 0 (Matrix.ext fun i => isEmptyElim i)
    have pa := posDef_add_ridge ha hε
    have pb := posDef_add_ridge hb hε
    have pa' := posDef_add_ridge (ha.smul hc) hε
    have pb' := posDef_add_ridge (hb.smul (inv_pos.2 hc)) hε
    have h1 : (CFC.sqrt (c⁻¹ • Sb + ε • 1))⁻¹ ⊗ₖ (CFC.sqrt (c • Sa + ε • 1))⁻¹ =
        (CFC.sqrt (Sb + ε • 1))⁻¹ ⊗ₖ (CFC.sqrt (Sa + ε • 1))⁻¹ := by
      ext ⟨k, i⟩ ⟨l, j⟩
      have h2 := congrFun (congrFun (h (single j k 1)) i) l
      have e : ∀ (X : Matrix m m ℝ) (Y : Matrix n n ℝ),
          (X * single j k (1 : ℝ) * Y) i l = X i j * Y k l := by
        intro X Y
        rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single j]
        · simp
        · intro b _ hbj
          simp [single_mul_apply_of_ne _ _ _ _ _ hbj]
        · simp
      rw [e, e] at h2
      simp only [kroneckerMap_apply]
      linarith
    obtain ⟨d, -, h2, -⟩ := (kronecker_eq_iff (posDef_sqrt pa').inv (posDef_sqrt pb').inv
      (posDef_sqrt pa).inv).1 h1
    have h3 := eq_smul_of_inv_sqrt pa pa' h2
    -- `c S_a + ε I = d² (S_a + ε I)`, so `S_a` is a multiple of `I` unless `c = d²`
    have h4 : (c - d * d) • Sa = ((d * d - 1) * ε) • (1 : Matrix m m ℝ) := by
      rw [sub_smul, sub_eq_iff_eq_add, eq_sub_of_add_eq h3]
      module
    have h5 : c = d * d := by
      by_contra hne
      refine hs ((c - d * d)⁻¹ * ((d * d - 1) * ε)) ?_
      rw [mul_smul, ← h4, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
    rw [← h5] at h3
    exact (ridge_factor_iff Sa c ε).1 h3
  · rintro (rfl | rfl) N
    · simp only [zero_smul, add_zero]
      exact update_gauge ha hb N hc
    · simp

/-- The condition on `S_a` in `ridge_gauge_iff` is needed: for `S_a = a I` and `S_b = b I` the gauge
transformation with `c = b/a` exchanges the two scalars, and the update with ridge does not
change. -/
theorem ridge_gauge_scalar {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε)
    (N : Matrix m n ℝ) :
    (CFC.sqrt ((b / a) • a • (1 : Matrix m m ℝ) + ε • 1))⁻¹ * N *
        (CFC.sqrt ((b / a)⁻¹ • b • (1 : Matrix n n ℝ) + ε • 1))⁻¹ =
      (CFC.sqrt (a • (1 : Matrix m m ℝ) + ε • 1))⁻¹ * N *
        (CFC.sqrt (b • (1 : Matrix n n ℝ) + ε • 1))⁻¹ := by
  have h1 : (b / a)⁻¹ * b = a := by field_simp
  have h2 : b / a * a = b := by field_simp
  have ha' : 0 < a + ε := by linarith
  have hb' : 0 < b + ε := by linarith
  rw [smul_smul, smul_smul, h1, h2]
  simp only [← add_smul, inv_sqrt_smul PosDef.one ha', inv_sqrt_smul PosDef.one hb', CFC.sqrt_one,
    inv_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [smul_comm]

omit [DecidableEq m] [DecidableEq n] in
/-- Section 5.2, the symmetric point: in every gauge class there is exactly one representative with
`tr S_a / m = tr S_b / n`. So the warm start fixes the gauge. -/
theorem symmetric_gauge [Nonempty m] [Nonempty n] {Sa : Matrix m m ℝ} {Sb : Matrix n n ℝ}
    (ha : Sa.PosDef) (hb : Sb.PosDef) :
    ∃! c : ℝ, 0 < c ∧ (c • Sa).trace / Fintype.card m = (c⁻¹ • Sb).trace / Fintype.card n := by
  set x := Sa.trace / Fintype.card m with hx
  set y := Sb.trace / Fintype.card n with hy
  have hx0 : 0 < x := div_pos ha.trace_pos (Nat.cast_pos.2 Fintype.card_pos)
  have hy0 : 0 < y := div_pos hb.trace_pos (Nat.cast_pos.2 Fintype.card_pos)
  have key : ∀ c : ℝ, 0 < c → ((c • Sa).trace / Fintype.card m =
      (c⁻¹ • Sb).trace / Fintype.card n ↔ c ^ 2 = y / x) := by
    intro c hc
    rw [trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, mul_div_assoc, mul_div_assoc, ← hx, ← hy,
      eq_div_iff hx0.ne', inv_mul_eq_div, eq_div_iff hc.ne']
    constructor <;> intro h <;> linarith
  refine ⟨√(y / x), ⟨Real.sqrt_pos.2 (div_pos hy0 hx0), ?_⟩, ?_⟩
  · exact (key _ (Real.sqrt_pos.2 (div_pos hy0 hx0))).2 (Real.sq_sqrt (div_pos hy0 hx0).le)
  · rintro c ⟨hc, h⟩
    rw [← (key c hc).1 h, Real.sqrt_sq hc.le]

/-! ### Remark 5.1 -/

/-- The power `S^α` in the spectral functional calculus: `x ↦ x^α` applied to the eigenvalues. -/
noncomputable def spectralPow (S : Matrix n n ℝ) (α : ℝ) : Matrix n n ℝ :=
  cfc (fun x : ℝ => x ^ α) S

/-- The functional calculus of a diagonal matrix acts on the diagonal entries. -/
lemma cfc_diagonal (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f (diagonal d) = diagonal fun i => f (d i) := by
  set p := Lagrange.interpolate (Finset.univ.image d) id f with hp
  have h1 : ∀ i, p.eval (d i) = f (d i) := fun i =>
    Lagrange.eval_interpolate_at_node (v := id) f Function.injective_id.injOn
      (Finset.mem_image_of_mem d (Finset.mem_univ i))
  have hsa : IsSelfAdjoint (diagonal d) := isHermitian_diagonal d
  have h2 : cfc f (diagonal d) = cfc p.eval (diagonal d) := by
    refine cfc_congr fun x hx => ?_
    rw [spectrum_diagonal] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (h1 i).symm
  have h3 : Polynomial.aeval (diagonal d) p = diagonalAlgHom ℝ (Polynomial.aeval d p) :=
    Polynomial.aeval_algHom_apply (diagonalAlgHom ℝ) d p
  rw [h2, cfc_polynomial p (diagonal d) hsa, h3]
  change diagonal (Polynomial.aeval d p) = _
  congr 1
  ext i
  have h4 := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : n => ℝ) i) d p
  rw [← h1 i, ← Polynomial.coe_aeval_eq_eval]
  exact h4.symm

lemma continuousOn_spectrum (f : ℝ → ℝ) (S : Matrix n n ℝ) : ContinuousOn f (spectrum ℝ S) :=
  (Matrix.finite_real_spectrum).continuousOn f

/-- `S^{-1/2}` in this sense is the inverse of the square root. -/
theorem spectralPow_neg_half {S : Matrix n n ℝ} (hS : S.PosDef) :
    spectralPow S (-(1 / 2)) = (CFC.sqrt S)⁻¹ := by
  have hsa : IsSelfAdjoint S := hS.isHermitian
  have h1 : spectralPow S (-(1 / 2)) * spectralPow S (-(1 / 2)) = cfc (fun x : ℝ => x⁻¹) S := by
    rw [spectralPow, ← cfc_mul _ _ S (continuousOn_spectrum _ S) (continuousOn_spectrum _ S)]
    refine cfc_congr fun x hx => ?_
    have hx0 := spectrum_pos hS hx
    rw [← Real.rpow_add hx0, ← Real.rpow_neg_one]
    norm_num
  have h2 : S * cfc (fun x : ℝ => x⁻¹) S = 1 := by
    nth_rewrite 1 [← cfc_id' ℝ S]
    rw [← cfc_mul _ _ S (continuousOn_spectrum _ S) (continuousOn_spectrum _ S),
      ← cfc_const_one ℝ S]
    exact cfc_congr fun x hx => mul_inv_cancel₀ (spectrum_pos hS hx).ne'
  have h3 : 0 ≤ spectralPow S (-(1 / 2)) :=
    cfc_nonneg fun x hx => Real.rpow_nonneg (spectrum_pos hS hx).le _
  rw [hS.posSemidef.inv_sqrt, ← CFC.sqrt_unique (h1.trans (inv_eq_right_inv h2).symm) h3]

/-- Remark 5.1, the example: for `S_a = diag(1, 16)` the powers are `S_a^{-1/2} = diag(1, 1/4)` and
`S_a^{-1/4} = diag(1, 1/2)`. For `c S_a^{-1/2} = S_a^{-1/4}` the first diagonal entry demands
`c = 1` and the second `c = 2`, so no `c` satisfies both. -/
theorem exponent_not_gauge_example :
    spectralPow (diagonal ![1, 16]) (-(1 / 2)) = diagonal ![1, 1 / 4] ∧
    spectralPow (diagonal ![1, 16]) (-(1 / 4)) = diagonal ![1, 1 / 2] ∧
    (∀ c : ℝ, ((c • spectralPow (diagonal ![1, 16]) (-(1 / 2))) 0 0 =
        spectralPow (diagonal ![1, 16]) (-(1 / 4)) 0 0 ↔ c = 1) ∧
      ((c • spectralPow (diagonal ![1, 16]) (-(1 / 2))) 1 1 =
        spectralPow (diagonal ![1, 16]) (-(1 / 4)) 1 1 ↔ c = 2)) ∧
    ¬ ∃ c : ℝ, c • spectralPow (diagonal ![1, 16]) (-(1 / 2)) =
      spectralPow (diagonal ![1, 16]) (-(1 / 4)) := by
  have e2 : (16 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 4 := by
    rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have e4 : (16 : ℝ) ^ (-(1 / 4) : ℝ) = 1 / 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have h2 : spectralPow (diagonal ![(1 : ℝ), 16]) (-(1 / 2)) = diagonal ![1, 1 / 4] := by
    rw [spectralPow, cfc_diagonal]
    congr 1
    ext i
    fin_cases i
    · simp
    · exact e2
  have h4 : spectralPow (diagonal ![(1 : ℝ), 16]) (-(1 / 4)) = diagonal ![1, 1 / 2] := by
    rw [spectralPow, cfc_diagonal]
    congr 1
    ext i
    fin_cases i
    · simp
    · exact e4
  have key : ∀ c : ℝ, ((c • spectralPow (diagonal ![1, 16]) (-(1 / 2))) 0 0 =
        spectralPow (diagonal ![1, 16]) (-(1 / 4)) 0 0 ↔ c = 1) ∧
      ((c • spectralPow (diagonal ![1, 16]) (-(1 / 2))) 1 1 =
        spectralPow (diagonal ![1, 16]) (-(1 / 4)) 1 1 ↔ c = 2) := by
    intro c
    rw [h2, h4]
    simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, cons_val_zero, cons_val_one]
    constructor <;> constructor <;> intro h <;> linarith
  refine ⟨h2, h4, key, ?_⟩
  rintro ⟨c, hc⟩
  have h5 := (key c).1.1 (congrFun (congrFun hc 0) 0)
  have h6 := (key c).2.1 (congrFun (congrFun hc 1) 1)
  linarith

/-- Remark 5.1 in general: if `S` has two different eigenvalues, two different powers of `S` are
never multiples of each other. -/
theorem exponent_not_gauge {S : Matrix n n ℝ} (hS : S.PosDef) {x y : ℝ} (hx : x ∈ spectrum ℝ S)
    (hy : y ∈ spectrum ℝ S) (hxy : x ≠ y) {α β : ℝ} (hαβ : α ≠ β) (c : ℝ) :
    c • spectralPow S α ≠ spectralPow S β := by
  intro h
  have hsa : IsSelfAdjoint S := hS.isHermitian
  have h1 : cfc (fun x : ℝ => c * x ^ α) S = cfc (fun x : ℝ => x ^ β) S := by
    rw [cfc_const_mul c _ S (continuousOn_spectrum _ S)]
    exact h
  have h2 := eqOn_of_cfc_eq_cfc h1 (continuousOn_spectrum _ S) (continuousOn_spectrum _ S) hsa
  have key : ∀ z ∈ spectrum ℝ S, c = z ^ (β - α) := by
    intro z hz
    have hz0 := spectrum_pos hS hz
    have h3 : c * z ^ α = z ^ β := h2 hz
    rw [Real.rpow_sub hz0, eq_div_iff (Real.rpow_pos_of_pos hz0 α).ne', h3]
  have h4 : x ^ (β - α) = y ^ (β - α) := (key x hx).symm.trans (key y hy)
  exact hxy (Real.rpow_left_injOn (sub_ne_zero.2 hαβ.symm) (spectrum_pos hS hx).le
    (spectrum_pos hS hy).le h4)

/-! ### Positivity of a corrected model -/

/-- Section 4.3, last point: `K₀ + η H` is positive definite iff `η λ > -1` for every eigenvalue
`λ` of `K₀^{-1/2} H K₀^{-1/2}`. For `η > 0` this is the paper's condition on `λ_min`. -/
theorem posDef_correction_iff {K₀ H : Matrix n n ℝ} (hK : K₀.PosDef) (hH : H.IsHermitian)
    (η : ℝ) : (K₀ + η • H).PosDef ↔
      ∀ x ∈ spectrum ℝ ((CFC.sqrt K₀)⁻¹ * H * (CFC.sqrt K₀)⁻¹), -1 < η * x := by
  have hR := posDef_sqrt hK
  set T := (CFC.sqrt K₀)⁻¹ * H * (CFC.sqrt K₀)⁻¹ with hT
  have hTh : T.IsHermitian := by
    have h := isHermitian_mul_mul_conjTranspose (CFC.sqrt K₀)⁻¹ hH
    rwa [hR.inv.isHermitian.eq] at h
  have hsa : IsSelfAdjoint T := hTh
  have h1 : K₀ + η • H = CFC.sqrt K₀ * (1 + η • T) * (CFC.sqrt K₀)ᵀ := by
    rw [transpose_eq_of_posDef hR, mul_add, add_mul, mul_one, sqrt_mul_sqrt hK, mul_smul_comm,
      smul_mul_assoc, hT, sqrt_mul_inv_conj hK]
  have h2 : (K₀ + η • H).PosDef ↔ (1 + η • T).PosDef := by
    rw [h1]
    exact IsUnit.posDef_star_right_conjugate_iff hR.isUnit
  have h3 : cfc (fun x : ℝ => 1 + η * x) T = 1 + η • T := by
    rw [cfc_const_add 1 (fun x => η * x) T, cfc_const_mul_id η T, map_one]
  rw [h2, ← isStrictlyPositive_iff_posDef, ← h3,
    cfc_isStrictlyPositive_iff (fun x : ℝ => 1 + η * x) T (continuousOn_spectrum _ T) hsa]
  exact forall₂_congr fun x _ => by constructor <;> intro h <;> linarith

end ReadingTheResidual
