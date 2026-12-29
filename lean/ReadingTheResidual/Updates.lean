/-
"Reading the Residual", Section 5.2: "These EMA updates are equivariant under the same
transformation", the conserved coordinate `c`, and the warm start.

The paper names the two whitened gradients. Section 5.3 gives the form of the update with its
constant, `S ← β S + ((1 - β)/n) A Aᵀ`. The paper's script `r5_gauge_burg.py` has both equations:

  `S_a ← β S_a + ((1 - β)/n) A Aᵀ`,  `A = G S_b^{-1/2}`,
  `S_b ← β S_b + ((1 - β)/m) Bᵀ B`,  `B = S_a^{-1/2} G`,

both computed from the old pair. The statements of this file are about this rule (`emaPair`). It is
equivariant. The rule in which `A` is given data that does not depend on the other factor is not
(`one_sided_gauge_iff`), so the statement needs the whitening. The warm start is the one of
the same script without its ridge.
-/
import ReadingTheResidual.Frobenius
import ReadingTheResidual.Gauge
import ReadingTheResidual.MovingAverage

namespace ReadingTheResidual

open Matrix
open scoped MatrixOrder Kronecker

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-! ### The two-sided moving average -/

/-- One step of the two-sided moving average with the gradient `G`: the pair `(S_a, S_b)` becomes
`(β S_a + ((1-β)/n) A Aᵀ, β S_b + ((1-β)/m) Bᵀ B)` with the whitened gradients `A = G S_b^{-1/2}`
and `B = S_a^{-1/2} G`. -/
noncomputable def emaPair (β : ℝ) (G : Matrix m n ℝ) (S : Matrix m m ℝ × Matrix n n ℝ) :
    Matrix m m ℝ × Matrix n n ℝ :=
  (β • S.1 + ((1 - β) / Fintype.card n) • ((G * (CFC.sqrt S.2)⁻¹) * (G * (CFC.sqrt S.2)⁻¹)ᵀ),
   β • S.2 + ((1 - β) / Fintype.card m) • (((CFC.sqrt S.1)⁻¹ * G)ᵀ * ((CFC.sqrt S.1)⁻¹ * G)))

omit [Fintype m] [DecidableEq m] in
lemma inv_sqrt_mul_inv_sqrt {X : Matrix n n ℝ} (hX : X.PosDef) :
    (CFC.sqrt X)⁻¹ * (CFC.sqrt X)⁻¹ = X⁻¹ := by
  rw [← Matrix.mul_inv_rev, sqrt_mul_sqrt hX]

/-- The same step with the inverses of the factors: `A Aᵀ = G S_b⁻¹ Gᵀ` and `Bᵀ B = Gᵀ S_a⁻¹ G`. -/
theorem emaPair_eq (β : ℝ) (G : Matrix m n ℝ) {S : Matrix m m ℝ × Matrix n n ℝ}
    (h1 : S.1.PosDef) (h2 : S.2.PosDef) :
    emaPair β G S = (β • S.1 + ((1 - β) / Fintype.card n) • (G * S.2⁻¹ * Gᵀ),
      β • S.2 + ((1 - β) / Fintype.card m) • (Gᵀ * S.1⁻¹ * G)) := by
  rw [emaPair, transpose_mul, transpose_mul, transpose_eq_of_posDef (posDef_sqrt h1).inv,
    transpose_eq_of_posDef (posDef_sqrt h2).inv, ← inv_sqrt_mul_inv_sqrt h1,
    ← inv_sqrt_mul_inv_sqrt h2]
  simp only [Matrix.mul_assoc]

/-- The new factors are again positive definite, for `0 < β ≤ 1`. -/
theorem emaPair_posDef {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (G : Matrix m n ℝ)
    {S : Matrix m m ℝ × Matrix n n ℝ} (ha : S.1.PosDef) (hb : S.2.PosDef) :
    (emaPair β G S).1.PosDef ∧ (emaPair β G S).2.PosDef := by
  have h2 : ∀ k : ℕ, 0 ≤ (1 - β) / k := fun k => div_nonneg (by linarith) (Nat.cast_nonneg k)
  constructor
  · refine (ha.smul h0).add_posSemidef (PosSemidef.smul ?_ (h2 _))
    simpa using posSemidef_self_mul_conjTranspose (G * (CFC.sqrt S.2)⁻¹)
  · refine (hb.smul h0).add_posSemidef (PosSemidef.smul ?_ (h2 _))
    simpa using posSemidef_conjTranspose_mul_self ((CFC.sqrt S.1)⁻¹ * G)

/-- Section 5.2, "these EMA updates are equivariant": one step from the pair
`(c S_a, c⁻¹ S_b)` gives `(c S_a', c⁻¹ S_b')`, where `(S_a', S_b')` is one step from
`(S_a, S_b)`. -/
theorem emaPair_gauge (β : ℝ) (G : Matrix m n ℝ) {S : Matrix m m ℝ × Matrix n n ℝ}
    (ha : S.1.PosDef) (hb : S.2.PosDef) {c : ℝ} (hc : 0 < c) :
    emaPair β G (c • S.1, c⁻¹ • S.2) = (c • (emaPair β G S).1, c⁻¹ • (emaPair β G S).2) := by
  have hs : (√c)⁻¹ * (√c)⁻¹ = c⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hc.le]
  have hs' : √c * √c = c := Real.mul_self_sqrt hc.le
  simp only [emaPair, inv_sqrt_smul ha hc, inv_sqrt_smul hb (inv_pos.2 hc), Real.sqrt_inv, inv_inv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, transpose_smul, smul_smul, smul_add, hs, hs']
  refine Prod.ext ?_ ?_
  · rw [mul_comm c β, mul_comm c]
  · rw [mul_comm c⁻¹ β, mul_comm c⁻¹]

/-- The pair of factors after `t` steps with the gradients `G_0, G_1, …`, from the start `S₀`. -/
noncomputable def emaRun (β : ℝ) (G : ℕ → Matrix m n ℝ) (S₀ : Matrix m m ℝ × Matrix n n ℝ) :
    ℕ → Matrix m m ℝ × Matrix n n ℝ
  | 0 => S₀
  | t + 1 => emaPair β (G t) (emaRun β G S₀ t)

theorem emaRun_posDef {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (G : ℕ → Matrix m n ℝ)
    {S₀ : Matrix m m ℝ × Matrix n n ℝ} (ha : S₀.1.PosDef) (hb : S₀.2.PosDef) (t : ℕ) :
    (emaRun β G S₀ t).1.PosDef ∧ (emaRun β G S₀ t).2.PosDef := by
  induction t with
  | zero => exact ⟨ha, hb⟩
  | succ t ih => exact emaPair_posDef h0 h1 (G t) ih.1 ih.2

/-- Section 5.2, "`c` is a conserved fibre coordinate": the run from `(c S_a, c⁻¹ S_b)` is
`(c S_{a,t}, c⁻¹ S_{b,t})` at every step `t`, with the same `c`. -/
theorem emaRun_gauge {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (G : ℕ → Matrix m n ℝ)
    {S₀ : Matrix m m ℝ × Matrix n n ℝ} (ha : S₀.1.PosDef) (hb : S₀.2.PosDef) {c : ℝ} (hc : 0 < c)
    (t : ℕ) : emaRun β G (c • S₀.1, c⁻¹ • S₀.2) t =
      (c • (emaRun β G S₀ t).1, c⁻¹ • (emaRun β G S₀ t).2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h2 := emaRun_posDef h0 h1 G ha hb t
    rw [emaRun, ih, emaPair_gauge β (G t) h2.1 h2.2 hc, emaRun]

/-- Without a ridge the coordinate `c` of the start has no effect: at every step the Kronecker
product `S_b ⊗ S_a` and the update `S_a^{-1/2} N S_b^{-1/2}` are the same for all `c > 0`. -/
theorem emaRun_update {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (G : ℕ → Matrix m n ℝ)
    {S₀ : Matrix m m ℝ × Matrix n n ℝ} (ha : S₀.1.PosDef) (hb : S₀.2.PosDef) {c : ℝ} (hc : 0 < c)
    (t : ℕ) :
    (emaRun β G (c • S₀.1, c⁻¹ • S₀.2) t).2 ⊗ₖ (emaRun β G (c • S₀.1, c⁻¹ • S₀.2) t).1 =
        (emaRun β G S₀ t).2 ⊗ₖ (emaRun β G S₀ t).1 ∧
      ∀ N : Matrix m n ℝ,
        (CFC.sqrt (emaRun β G (c • S₀.1, c⁻¹ • S₀.2) t).1)⁻¹ * N *
            (CFC.sqrt (emaRun β G (c • S₀.1, c⁻¹ • S₀.2) t).2)⁻¹ =
          (CFC.sqrt (emaRun β G S₀ t).1)⁻¹ * N * (CFC.sqrt (emaRun β G S₀ t).2)⁻¹ := by
  have h2 := emaRun_posDef h0 h1 G ha hb t
  rw [emaRun_gauge h0 h1 G ha hb hc t]
  refine ⟨?_, fun N => update_gauge h2.1 h2.2 N hc⟩
  rw [kronecker_smul, smul_kronecker, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-! ### The ridge -/

/-- The step with a ridge: `ε I` is added to both new factors. -/
noncomputable def emaRidge (β ε : ℝ) (G : Matrix m n ℝ) (S : Matrix m m ℝ × Matrix n n ℝ) :
    Matrix m m ℝ × Matrix n n ℝ :=
  ((emaPair β G S).1 + ε • 1, (emaPair β G S).2 + ε • 1)

/-- Section 5.2, "the ridge breaks the gauge", for the step itself: the step with ridge is
equivariant under `(S_a, S_b) ↦ (c S_a, c⁻¹ S_b)` only for `ε = 0` or `c = 1`. -/
theorem emaRidge_gauge_iff [Nonempty m] (β ε : ℝ) (G : Matrix m n ℝ)
    {S : Matrix m m ℝ × Matrix n n ℝ} (ha : S.1.PosDef) (hb : S.2.PosDef) {c : ℝ} (hc : 0 < c) :
    emaRidge β ε G (c • S.1, c⁻¹ • S.2) = (c • (emaRidge β ε G S).1, c⁻¹ • (emaRidge β ε G S).2) ↔
      ε = 0 ∨ c = 1 := by
  simp only [emaRidge, emaPair_gauge β G ha hb hc]
  constructor
  · intro h
    exact (ridge_factor_iff _ c ε).1 (Prod.ext_iff.1 h).1
  · rintro (rfl | rfl)
    · simp
    · simp

/-- With a ridge the step does not even keep the gauge class: if the new factor `S_a'` before the
ridge is not a multiple of `I`, the Kronecker product after one step with ridge depends on `c`. -/
theorem emaRidge_kronecker_iff [Nonempty m] [Nonempty n] {β ε : ℝ} (h0 : 0 < β) (h1 : β ≤ 1)
    (hε : 0 ≤ ε) (G : Matrix m n ℝ) {S : Matrix m m ℝ × Matrix n n ℝ} (ha : S.1.PosDef)
    (hb : S.2.PosDef) (hs : ∀ a : ℝ, (emaPair β G S).1 ≠ a • 1) {c : ℝ} (hc : 0 < c) :
    (emaRidge β ε G (c • S.1, c⁻¹ • S.2)).2 ⊗ₖ (emaRidge β ε G (c • S.1, c⁻¹ • S.2)).1 =
        (emaRidge β ε G S).2 ⊗ₖ (emaRidge β ε G S).1 ↔ ε = 0 ∨ c = 1 := by
  obtain ⟨pa, pb⟩ := emaPair_posDef h0 h1 G ha hb
  simp only [emaRidge, emaPair_gauge β G ha hb hc]
  set X := (emaPair β G S).1
  set Y := (emaPair β G S).2
  constructor
  · intro h
    obtain ⟨d, -, h2, -⟩ := (kronecker_eq_iff (posDef_add_ridge pa hε) (posDef_add_ridge pb hε)
      (posDef_add_ridge (pa.smul hc) hε)).1 h.symm
    -- `c X + ε I = d (X + ε I)`, so `X` is a multiple of `I` unless `c = d`
    have h3 : (c - d) • X = ((d - 1) * ε) • (1 : Matrix m m ℝ) := by
      rw [sub_smul, sub_eq_iff_eq_add, eq_sub_of_add_eq h2]
      module
    have h4 : c = d := by
      by_contra hne
      refine hs ((c - d)⁻¹ * ((d - 1) * ε)) ?_
      rw [mul_smul, ← h3, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
    rw [← h4] at h2
    exact (ridge_factor_iff X c ε).1 h2
  · rintro (rfl | rfl)
    · simp only [zero_smul, add_zero]
      rw [kronecker_smul, smul_kronecker, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    · simp

/-! ### The one-sided rule -/

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- The rule `S ← β S + ((1 - β)/n) A Aᵀ` of Section 5.3 with data `A` that does not depend on the
other factor (`emaRec`) is not equivariant under `S ↦ c S`: with `β ≠ 1` and `A ≠ 0` one step from
`c S` is `c` times one step from `S` only for `c = 1`. -/
theorem one_sided_gauge_iff [Nonempty n] {β : ℝ} (hβ : β ≠ 1) {A : Matrix m n ℝ} (hA : A ≠ 0)
    (S : Matrix m m ℝ) (c : ℝ) :
    emaRec β (c • S) (fun _ => A) 1 = c • emaRec β S (fun _ => A) 1 ↔ c = 1 := by
  simp only [emaRec]
  constructor
  · intro h
    have h1 : ((1 - c) * ((1 - β) / Fintype.card n)) • (A * Aᵀ) = 0 := by
      rw [smul_add, smul_comm c β S, add_right_inj] at h
      rw [sub_mul, one_mul, sub_smul, mul_smul, ← h, sub_self]
    have h2 : A * Aᵀ ≠ 0 := by
      have := (Matrix.self_mul_conjTranspose_eq_zero (A := A)).not.2 hA
      simpa using this
    have h3 : (1 - β) / (Fintype.card n : ℝ) ≠ 0 :=
      div_ne_zero (sub_ne_zero.2 hβ.symm) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have h4 := (smul_eq_zero.1 h1).resolve_right h2
    linarith [(mul_eq_zero.1 h4).resolve_right h3]
  · rintro rfl
    simp

/-! ### The warm start -/

section WarmStart

omit [DecidableEq m] [DecidableEq n]

/-- The warm start from the first gradient `G`, without the ridge:
`S_a = √(m/n) G Gᵀ / ‖G‖_F` and `S_b = √(n/m) Gᵀ G / ‖G‖_F`. -/
noncomputable def warmStart (G : Matrix m n ℝ) : Matrix m m ℝ × Matrix n n ℝ :=
  ((√(Fintype.card m / Fintype.card n) / frob G) • (G * Gᵀ),
   (√(Fintype.card n / Fintype.card m) / frob G) • (Gᵀ * G))

lemma trace_warmStart_aux {a b f : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(a / b) / f * f ^ 2 / a = f / √(a * b) := by
  have h1 : √a ^ 2 = a := Real.sq_sqrt ha.le
  have h2 : 0 < √a := Real.sqrt_pos.2 ha
  have h3 : 0 < √b := Real.sqrt_pos.2 hb
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
  field_simp
  rw [h1]

/-- Section 5.2: the warm start has `tr S_a / m = tr S_b / n = ‖G‖_F / √(mn)`. -/
theorem trace_warmStart [Nonempty m] [Nonempty n] (G : Matrix m n ℝ) :
    (warmStart G).1.trace / Fintype.card m =
        frob G / √((Fintype.card m : ℝ) * Fintype.card n) ∧
      (warmStart G).2.trace / Fintype.card n =
        frob G / √((Fintype.card m : ℝ) * Fintype.card n) := by
  have hm : (0 : ℝ) < Fintype.card m := Nat.cast_pos.2 Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h1 : (G * Gᵀ).trace = frob G ^ 2 := by
    rw [frob, Real.sq_sqrt (frobSq_nonneg G), frobSq_eq_trace]
  have h2 : (Gᵀ * G).trace = frob G ^ 2 := by rw [trace_mul_comm, h1]
  simp only [warmStart, trace_smul, smul_eq_mul, h1, h2]
  exact ⟨trace_warmStart_aux hm hn, by rw [trace_warmStart_aux hn hm, mul_comm]⟩

/-- Section 5.2, "the warm start fixes the gauge": among the pairs `(c S_a, c⁻¹ S_b)`, `c > 0`, only
the warm start itself, `c = 1`, has equal normalized traces. The warm start is only positive
semidefinite, so this is not a case of `symmetric_gauge`. -/
theorem warmStart_gauge_iff {G : Matrix m n ℝ} (hG : G ≠ 0) {c : ℝ} (hc : 0 < c) :
    (c • (warmStart G).1).trace / Fintype.card m = (c⁻¹ • (warmStart G).2).trace / Fintype.card n ↔
      c = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hG
  obtain ⟨j, -⟩ := Function.ne_iff.1 hi
  have : Nonempty m := ⟨i⟩
  have : Nonempty n := ⟨j⟩
  obtain ⟨h1, h2⟩ := trace_warmStart G
  have hm : (0 : ℝ) < Fintype.card m := Nat.cast_pos.2 Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hf : 0 < frob G := (frob_nonneg G).lt_of_ne' (frob_eq_zero_iff.not.2 hG)
  have h3 : 0 < frob G / √((Fintype.card m : ℝ) * Fintype.card n) := by positivity
  rw [trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, mul_div_assoc, mul_div_assoc, h1, h2,
    mul_left_inj' h3.ne']
  constructor
  · intro h
    have h4 : c * c = 1 := by
      nth_rewrite 2 [h]
      exact mul_inv_cancel₀ hc.ne'
    nlinarith
  · rintro rfl
    simp

end WarmStart

end ReadingTheResidual
