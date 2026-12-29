/-
"Beyond the Communication Map", Remark 4.2 (the pair operator, not the pair), the last sentence of
Definition 4.2, and the part of Corollary 4.3 that concerns `C`, `S` and `Q`.

`g = P(q^{1/2}) P(K^{1/2})` and its polar data `(S, 𝒰)` determine each other. The ordered pair
`(q, K)` is not determined: scaling, exchange of commuting states, and in general a family with `d`
parameters, which is written down when `q^{1/2} K^{1/2}` has distinct eigenvalues.
-/
import CommunicationTransport.PolarLift

namespace CommunicationTransport

open Matrix Finset
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {q K q' K' A B : Matrix n n ℝ}

/-- The pair operator `g = P(q^{1/2}) P(K^{1/2})`. -/
noncomputable def pairOp (q K : Matrix n n ℝ) : Module.End ℝ (Sym n) :=
  Jordan.P (symRoot q) * Jordan.P (symRoot K)

/-- On `Sym(d)` the pair operator is `x ↦ M x Mᵀ` with `M = q^{1/2} K^{1/2}`. -/
lemma pairOp_eq_Ad (q K : Matrix n n ℝ) : pairOp q K = Ad (root q * root K) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [pairOp, Module.End.mul_apply, Sym.coe_P, Sym.coe_P, coe_Ad, transpose_mul, root_transpose,
    root_transpose]
  change root q * (root K * x.1 * root K) * root q = _
  simp only [Matrix.mul_assoc]

/-- Remark 4.2: the pair operator fixes `M = q^{1/2} K^{1/2}`. A priori only `±M` is fixed; the sign
is settled because `tr M > 0`. -/
theorem pairOp_eq_iff [Nonempty n] (hq : q.PosDef) (hK : K.PosDef) (hq' : q'.PosDef)
    (hK' : K'.PosDef) : pairOp q K = pairOp q' K' ↔ root q * root K = root q' * root K' := by
  rw [pairOp_eq_Ad, pairOp_eq_Ad, Ad_eq_iff, or_iff_left]
  intro h
  have h1 := trace_root_mul_root_pos hq hK
  have h2 := trace_root_mul_root_pos hq' hK'
  rw [h, trace_neg] at h1
  linarith

/-- Remark 4.2, "only the polar arrow is invertible": the pair operator and the polar data
`(S, 𝒰(q, K))` determine each other. -/
theorem pairOp_iff_polar (hq : q.PosDef) (hK : K.PosDef) (hq' : q'.PosDef) (hK' : K'.PosDef) :
    pairOp q K = pairOp q' K' ↔
      interaction q K = interaction q' K' ∧ transporter q K = transporter q' K' := by
  have key : ∀ {q K : Matrix n n ℝ}, K.PosDef →
      ((pairOp q K 1 : Sym n) : Matrix n n ℝ) = interaction q K := by
    intro q K hK
    rw [pairOp_eq_Ad, coe_Ad, Sym.coe_one, Matrix.mul_one, root_mul_root_gram hK.posSemidef]
  constructor
  · intro h
    have h1 : interaction q K = interaction q' K' := by rw [← key hK, ← key hK', h]
    refine ⟨h1, ?_⟩
    have e1 : transporter q K = Jordan.P (symRootInv (interaction q K)) * pairOp q K := by
      rw [transporter, pairOp, mul_assoc]
    have e2 : transporter q' K' = Jordan.P (symRootInv (interaction q' K')) * pairOp q' K' := by
      rw [transporter, pairOp, mul_assoc]
    rw [e1, e2, h1, h]
  · rintro ⟨h1, h2⟩
    rw [pairOp, pairOp, (transporter_spec hq hK).2.1, (transporter_spec hq' hK').2.1, h1, h2]

/-- Equation (5): the triple `(S/tr S, log tr S, 𝒰(q, K)|_{J₀})` and the pair operator determine
each other. -/
theorem triple_iff [Nonempty n] (hq : q.PosDef) (hK : K.PosDef) (hq' : q'.PosDef)
    (hK' : K'.PosDef) :
    (state (interaction q K) = state (interaction q' K') ∧
      Real.log (trace (interaction q K)) = Real.log (trace (interaction q' K')) ∧
      ∀ x ∈ LinearMap.ker Sym.tr, transporter q K x = transporter q' K' x) ↔
    pairOp q K = pairOp q' K' := by
  rw [pairOp_iff_polar hq hK hq' hK']
  have hS := (interaction_posDef hq hK).trace_pos
  have hS' := (interaction_posDef hq' hK').trace_pos
  constructor
  · rintro ⟨h1, h2, h3⟩
    have ht := Real.log_injOn_pos hS hS' h2
    refine ⟨?_, ?_⟩
    · have h4 := congrArg (trace (interaction q K) • ·) h1
      simp only [state] at h4
      rwa [ht, smul_smul, smul_smul, mul_inv_cancel₀ hS'.ne', one_smul, one_smul] at h4
    · -- both automorphisms fix the unit, and `J = J₀ ⊕ ℝ e`
      have hone : ∀ {q K : Matrix n n ℝ}, q.PosDef → K.PosDef → transporter q K 1 = 1 := by
        intro q K hq hK
        obtain ⟨⟨hb, hm⟩, -, -⟩ := transporter_spec hq hK
        obtain ⟨x, hx⟩ := hb.2 1
        have := hm 1 x
        rwa [one_mul, hx, mul_one, eq_comm] at this
      refine LinearMap.ext fun x => ?_
      have hd : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have h4 := h3 (x - (Sym.tr x / Fintype.card n) • 1) (by
        rw [LinearMap.mem_ker, map_sub, map_smul, Sym.tr_one, smul_eq_mul, div_mul_cancel₀ _ hd,
          sub_self])
      rw [map_sub, map_sub, map_smul, map_smul, hone hq hK, hone hq' hK'] at h4
      exact sub_left_injective h4
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-! ### What `C²` and the Grams do not determine -/

/-- Definition 4.2, last sentence: `Q` is not a function of the trace pairing. Two pairs of
positive definite states of unit trace have the same `tr(qK)`, hence the same `C²`, but one has
`Q = I` and the other has not. -/
theorem polarQ_not_function_of_trace :
    ∃ q K K' : Matrix (Fin 2) (Fin 2) ℝ, q.PosDef ∧ K.PosDef ∧ K'.PosDef ∧ trace q = 1 ∧
      trace K = 1 ∧ trace K' = 1 ∧ trace (interaction q K) = trace (interaction q K') ∧
      polarQ q K = 1 ∧ polarQ q K' ≠ 1 := by
  have hq : (diagonal ![3 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    posDef_diagonal_iff.2 fun i => by fin_cases i <;> norm_num
  have hK : (diagonal ![1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    posDef_diagonal_iff.2 fun i => by fin_cases i <;> norm_num
  have hK' : (!![1 / 2, 1 / 4; 1 / 4, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine posDef_iff_dotProduct_mulVec.2 ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, ?_⟩
    intro x hx
    have h1 : star x ⬝ᵥ (!![1 / 2, 1 / 4; 1 / 4, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x =
        ((x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2) / 4 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [h1]
    have h2 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (by ext i; fin_cases i <;> simp [h.1, h.2])
    rcases h2 with h2 | h2 <;> positivity
  refine ⟨_, _, _, hq, hK, hK', by norm_num [trace_diagonal, Fin.sum_univ_two],
    by norm_num [trace_diagonal, Fin.sum_univ_two], by norm_num [trace_fin_two], ?_, ?_, ?_⟩
  · rw [trace_interaction hq.posSemidef, trace_interaction hq.posSemidef]
    norm_num [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
  · exact (polarQ_eq_one_iff hq hK).2 (commute_diagonal _ _)
  · rw [Ne, polarQ_eq_one_iff hq hK']
    intro h
    have h1 := congrFun (congrFun h.eq 0) 1
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] at h1

/-- Corollary 4.3: under `M_w ↦ M_w R` and `M_r ↦ R' M_r` with orthogonal `R`, `R'` the Grams, and
with them `C`, `S` and `Q`, are unchanged. For the Gibbs coordinates and the metric see
`energy_gram_invariance`. -/
theorem gram_invariance {R R' : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ)
    (hR' : R' ∈ orthogonalGroup n ℝ) (Mr Mw : Matrix n n ℝ) :
    writerGram (Mw * R) = writerGram Mw ∧ readerGram (R' * Mr) = readerGram Mr ∧
    coupling (R' * Mr) (Mw * R) = coupling Mr Mw ∧
    interaction (state (readerGram (R' * Mr))) (state (writerGram (Mw * R))) =
      interaction (state (readerGram Mr)) (state (writerGram Mw)) ∧
    polarQ (state (readerGram (R' * Mr))) (state (writerGram (Mw * R))) =
      polarQ (state (readerGram Mr)) (state (writerGram Mw)) := by
  have h1 : writerGram (Mw * R) = writerGram Mw := by
    rw [writerGram, transpose_mul]
    calc _ = Mw * (R * Rᵀ) * Mwᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [(mem_orthogonalGroup_iff _ _).1 hR, Matrix.mul_one, writerGram]
  have h2 : readerGram (R' * Mr) = readerGram Mr := by
    rw [readerGram, transpose_mul]
    calc _ = Mrᵀ * (R'ᵀ * R') * Mr := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hR'), Matrix.mul_one, readerGram]
  refine ⟨h1, h2, ?_, by rw [h1, h2], by rw [h1, h2]⟩
  have h3 : coupling (R' * Mr) (Mw * R) ^ 2 = coupling Mr Mw ^ 2 := by
    rw [coupling_sq, coupling_sq, h1, h2]
  exact (pow_left_inj₀ (coupling_nonneg _ _) (coupling_nonneg _ _) two_ne_zero).1 h3

/-- What `M_w ↦ M_w R` does change is the fiber orientation, `V ↦ V R`. For `R = -I` this is the
sign flip of Corollary 4.3. -/
theorem orientation_mul {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) (M : Matrix n n ℝ) :
    orientation (M * R) = orientation M * R := by
  have h1 : M * R * (M * R)ᵀ = M * Mᵀ := by
    rw [transpose_mul]
    calc _ = M * (R * Rᵀ) * Mᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [(mem_orthogonalGroup_iff _ _).1 hR, Matrix.mul_one]
  rw [orientation, orientation, h1, Matrix.mul_assoc]

/-- Corollary 4.3, the sign flip `M_w ↦ -M_w`: `C`, `S` and `Q` are unchanged with the Gram, and the
fiber orientation is negated. For the Gibbs coordinates and the metric see
`energy_gram_invariance`. -/
theorem sign_flip (Mr Mw : Matrix n n ℝ) :
    writerGram (-Mw) = writerGram Mw ∧ coupling Mr (-Mw) = coupling Mr Mw ∧
    interaction (state (readerGram Mr)) (state (writerGram (-Mw))) =
      interaction (state (readerGram Mr)) (state (writerGram Mw)) ∧
    polarQ (state (readerGram Mr)) (state (writerGram (-Mw))) =
      polarQ (state (readerGram Mr)) (state (writerGram Mw)) ∧
    orientation (-Mw) = -orientation Mw := by
  have h1 : (-1 : Matrix n n ℝ) ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff]; simp
  have h2 := gram_invariance h1 (one_mem _) Mr Mw
  simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul] at h2
  exact ⟨h2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, orientation_neg Mw⟩

/-- Remark 6.1: for an invertible reader and writer the flip `M_w ↦ -M_w` maps the composite
`M_r M_w = U S^{1/2} Q V` to `-U S^{1/2} Q V`, with the same `U`, `S`, `Q` and `V`. The rotation
`Q`, and with it `𝒰(q, K)`, is unchanged, and the orthogonal factor of the composite is negated. -/
theorem flip_composite {Mr Mw : Matrix n n ℝ} (hr : IsUnit Mr) (hw : IsUnit Mw) :
    Mr * -Mw = -(readerOrientation Mr * root (interaction (readerGram Mr) (writerGram Mw)) *
      polarQ (readerGram Mr) (writerGram Mw) * orientation Mw) ∧
    polarQ (readerGram Mr) (writerGram (-Mw)) = polarQ (readerGram Mr) (writerGram Mw) ∧
    transporter (readerGram Mr) (writerGram (-Mw)) =
      transporter (readerGram Mr) (writerGram Mw) ∧
    orientation (Mr * -Mw) = -orientation (Mr * Mw) := by
  have h1 : writerGram (-Mw) = writerGram Mw := by simp [writerGram]
  refine ⟨?_, by rw [h1], by rw [h1], by rw [Matrix.mul_neg, orientation_neg]⟩
  rw [Matrix.mul_neg, ← (composite_factorization hr hw).1]

/-! ### The pair is not determined -/

/-- Remark 4.2, scaling: `(μq, μ⁻¹K)` has the same interaction element and the same pair operator as
`(q, K)`. -/
theorem pair_scaling (hq : q.PosSemidef) (hK : K.PosSemidef) {μ : ℝ} (hμ : 0 < μ) :
    interaction (μ • q) (μ⁻¹ • K) = interaction q K ∧ pairOp (μ • q) (μ⁻¹ • K) = pairOp q K := by
  constructor
  · rw [interaction_smul hμ.le hq, mul_inv_cancel₀ hμ.ne', one_smul]
  · rw [pairOp_eq_Ad, pairOp_eq_Ad, root_smul hq hμ.le, root_smul hK (inv_nonneg.2 hμ.le),
      smul_mul_smul_comm, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hμ), one_smul]

/-- Remark 4.2, exchange: commuting states have the same polar data in both orders,
`q^{1/2} K q^{1/2} = K^{1/2} q K^{1/2}` and `Q = I`. -/
theorem pair_exchange (hq : q.PosDef) (hK : K.PosDef) (h : Commute q K) :
    interaction q K = interaction K q ∧ polarQ q K = 1 ∧ polarQ K q = 1 ∧
      pairOp q K = pairOp K q := by
  have h1 := (commute_root_iff hq.posSemidef hK.posSemidef).2 h
  refine ⟨?_, (polarQ_eq_one_iff hq hK).2 h, (polarQ_eq_one_iff hK hq).2 h.symm, ?_⟩
  · rw [← root_mul_root_gram hK.posSemidef, ← root_mul_root_gram hq.posSemidef, h1.eq]
  · rw [pairOp_eq_Ad, pairOp_eq_Ad, h1.eq]

/-- Two different unit-trace states on `Sym(2)` that commute: the pair and its exchange have the
same polar data, and the same `C²`. -/
theorem pair_exchange_example :
    let q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 3, 2 / 3]
    let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2 / 3, 1 / 3]
    q.PosDef ∧ K.PosDef ∧ trace q = 1 ∧ trace K = 1 ∧ (q, K) ≠ (K, q) ∧
      pairOp q K = pairOp K q := by
  intro q K
  have hq : q.PosDef := posDef_diagonal_iff.2 fun i => by fin_cases i <;> norm_num
  have hK : K.PosDef := posDef_diagonal_iff.2 fun i => by fin_cases i <;> norm_num
  refine ⟨hq, hK, by norm_num [q, trace_diagonal, Fin.sum_univ_two],
    by norm_num [K, trace_diagonal, Fin.sum_univ_two], fun h => ?_,
    (pair_exchange hq hK (commute_diagonal _ _)).2.2.2⟩
  have h1 := congrFun (congrFun (congrArg Prod.fst h) 0) 0
  norm_num [q, K] at h1

/-- Remark 4.2, the fiber over `M = X Λ X⁻¹` with distinct positive eigenvalues: the factorizations
`M = A B` into positive definite `A` and `B` are exactly `A = X D Xᵀ`, `B = X⁻ᵀ D⁻¹ Λ X⁻¹` with `D`
diagonal and positive, and different `D` give different pairs. With `A = q^{1/2}` and `B = K^{1/2}`
this is a family of pairs of states with `d` parameters. -/
theorem fiber_parametrization {X : Matrix n n ℝ} (hX : IsUnit X) {Λ : n → ℝ}
    (hΛ : ∀ i, 0 < Λ i) (hinj : Function.Injective Λ) :
    (∀ A B : Matrix n n ℝ, (A.PosDef ∧ B.PosDef ∧ X * diagonal Λ * X⁻¹ = A * B) ↔
      ∃ D : n → ℝ, (∀ i, 0 < D i) ∧ A = X * diagonal D * Xᵀ ∧
        B = X⁻¹ᵀ * diagonal (fun i => (D i)⁻¹ * Λ i) * X⁻¹) ∧
    Function.Injective fun D : n → ℝ => X * diagonal D * Xᵀ := by
  have hdet := (isUnit_iff_isUnit_det X).1 hX
  have h1 : X⁻¹ * X = 1 := nonsing_inv_mul X hdet
  have h2 : X * X⁻¹ = 1 := mul_nonsing_inv X hdet
  have h3 : Xᵀ * X⁻¹ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  have h4 : X⁻¹ᵀ * Xᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have hXi : IsUnit X⁻¹ := IsUnit.of_mul_eq_one _ h1
  have hXit : IsUnit X⁻¹ᵀ := (isUnit_transpose _).2 hXi
  constructor
  · intro A B
    constructor
    · rintro ⟨hA, hB, hAB⟩
      -- `Y = X⁻¹ A X⁻ᵀ` commutes with `Λ`
      set Y := X⁻¹ * A * X⁻¹ᵀ with hY
      have hYpos : Y.PosDef := posDef_conj hA hXi
      have hA' : A = X * Y * Xᵀ := by
        calc A = (X * X⁻¹) * A * (X⁻¹ᵀ * Xᵀ) := by rw [h2, h4, Matrix.one_mul, Matrix.mul_one]
          _ = _ := by simp only [hY, Matrix.mul_assoc]
      have hMA : X * diagonal Λ * X⁻¹ * A = A * (X * diagonal Λ * X⁻¹)ᵀ := by
        rw [hAB, transpose_mul, transpose_of_posDef hA, transpose_of_posDef hB]
        simp only [Matrix.mul_assoc]
      have hYΛ : diagonal Λ * Y = Y * diagonal Λ := by
        have e1 : X⁻¹ * (X * diagonal Λ * X⁻¹ * A) * X⁻¹ᵀ = diagonal Λ * Y := by
          calc _ = (X⁻¹ * X) * diagonal Λ * (X⁻¹ * A * X⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [h1, Matrix.one_mul]
        have e2 : X⁻¹ * (A * (X * diagonal Λ * X⁻¹)ᵀ) * X⁻¹ᵀ = Y * diagonal Λ := by
          rw [transpose_mul, transpose_mul, diagonal_transpose]
          calc _ = (X⁻¹ * A * X⁻¹ᵀ) * diagonal Λ * (Xᵀ * X⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [h3, Matrix.mul_one]
        rw [← e1, hMA, e2]
      have hYd : Y = diagonal fun i => Y i i := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · rw [diagonal_apply_ne _ hij]
          have e := congrFun (congrFun hYΛ i) j
          rw [diagonal_mul, mul_diagonal] at e
          have : (Λ i - Λ j) * Y i j = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun h => hij (hinj h))
      have hD : ∀ i, 0 < Y i i := fun i => hYpos.diag_pos
      refine ⟨fun i => Y i i, hD, by rw [← hYd]; exact hA', ?_⟩
      -- `B = A⁻¹ M`
      have hAdd : X * diagonal (fun i => Y i i) * Xᵀ *
          (X⁻¹ᵀ * diagonal (fun i => (Y i i)⁻¹ * Λ i) * X⁻¹) = X * diagonal Λ * X⁻¹ := by
        calc _ = X * diagonal (fun i => Y i i) * (Xᵀ * X⁻¹ᵀ) *
              diagonal (fun i => (Y i i)⁻¹ * Λ i) * X⁻¹ := by simp only [Matrix.mul_assoc]
          _ = X * (diagonal (fun i => Y i i) * diagonal (fun i => (Y i i)⁻¹ * Λ i)) * X⁻¹ := by
              rw [h3, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [diagonal_mul_diagonal]
              congr 3 with i
              rw [← mul_assoc, mul_inv_cancel₀ (hD i).ne', one_mul]
      rw [← hYd, ← hA', hAB] at hAdd
      have e := congrArg (fun Z => A⁻¹ * Z) hAdd
      simp only [← Matrix.mul_assoc, inv_mul_of_posDef hA, Matrix.one_mul] at e
      exact e.symm
    · rintro ⟨D, hD, rfl, rfl⟩
      refine ⟨posDef_conj (posDef_diagonal_iff.2 hD) hX, ?_, ?_⟩
      · have h5 := posDef_conj (R := X⁻¹ᵀ) (A := diagonal fun i => (D i)⁻¹ * Λ i)
          (posDef_diagonal_iff.2 fun i => mul_pos (inv_pos.2 (hD i)) (hΛ i)) hXit
        rwa [transpose_transpose] at h5
      · symm
        calc _ = X * diagonal D * (Xᵀ * X⁻¹ᵀ) * diagonal (fun i => (D i)⁻¹ * Λ i) * X⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = X * (diagonal D * diagonal (fun i => (D i)⁻¹ * Λ i)) * X⁻¹ := by
              rw [h3, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [diagonal_mul_diagonal]
              congr 3 with i
              rw [← mul_assoc, mul_inv_cancel₀ (hD i).ne', one_mul]
  · intro D D' h
    have e : ∀ D : n → ℝ, X⁻¹ * (X * diagonal D * Xᵀ) * X⁻¹ᵀ = diagonal D := by
      intro D
      calc _ = (X⁻¹ * X) * diagonal D * (Xᵀ * X⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h3, Matrix.one_mul, Matrix.mul_one]
    have h5 : diagonal D = diagonal D' := by rw [← e D, ← e D']; exact congrArg (X⁻¹ * · * X⁻¹ᵀ) h
    exact diagonal_injective h5

/-- For any two positive definite matrices, `q^{1/2} K^{1/2}` has the form `X Λ X⁻¹` with positive
`Λ`, so that `fiber_parametrization` applies whenever the eigenvalues are distinct. -/
theorem root_mul_root_diagonalizable (hq : q.PosDef) (hK : K.PosDef) :
    ∃ (X : Matrix n n ℝ) (Λ : n → ℝ), IsUnit X ∧ (∀ i, 0 < Λ i) ∧
      root q * root K = X * diagonal Λ * X⁻¹ := by
  -- `q^{1/2} K^{1/2}` is similar to `q^{1/4} K^{1/2} q^{1/4}`
  set r := root (root q)
  have hr : r.PosDef := root_posDef (root_posDef hq)
  have hrr : r * r = root q := root_mul_root (root_posSemidef q)
  have hpos : (r * root K * r).PosDef := posDef_conj_root (root_posDef hq) (root_posDef hK)
  obtain ⟨U, d, hU, hd⟩ := exists_frame (transpose_of_posDef hpos)
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hUu : IsUnit U := IsUnit.of_mul_eq_one _ hU'
  have hd0 : ∀ i, 0 < d i := by
    have h1 := posDef_conj hpos ((isUnit_transpose U).2 hUu)
    have h2 : Uᵀ * (r * root K * r) * Uᵀᵀ = diagonal d := by
      rw [hd, transpose_transpose]
      calc _ = (Uᵀ * U) * diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    rw [h2] at h1
    exact posDef_diagonal_iff.1 h1
  refine ⟨r * U, d, hr.isUnit.mul hUu, hd0, ?_⟩
  have h3 : (r * U)⁻¹ = Uᵀ * r⁻¹ := by
    refine inv_eq_right_inv ?_
    calc r * U * (Uᵀ * r⁻¹) = r * (U * Uᵀ) * r⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU', Matrix.mul_one, mul_inv_of_posDef hr]
  rw [h3]
  calc root q * root K = r * (r * root K * r) * r⁻¹ := by
        rw [← hrr]
        simp only [Matrix.mul_assoc]
        rw [mul_inv_of_posDef hr, Matrix.mul_one]
    _ = _ := by rw [hd]; simp only [Matrix.mul_assoc]

end CommunicationTransport
