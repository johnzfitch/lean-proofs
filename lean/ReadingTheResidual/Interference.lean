/-
"Reading the Residual", Sections 4.2 and 4.3: what fills the odd sector. The wedge identity (14),
its expectation for independent tokens, the special case (15) of a common law, the rank criterion
(16) with two examples that show that the common law is needed, and the odd part (17) of the inverse
of an even matrix.

Identities (14) and (15) are checked entry by entry. In (17) the inverse is expanded to second
order, `K⁻¹ = I - tX + t²X² - t³ K⁻¹ X³`, and only the square of `X` has an odd part.
-/
import ReadingTheResidual.Parity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration

namespace ReadingTheResidual

open Matrix Finset Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped Kronecker

variable {m n τ : Type*} [Fintype τ]

/-! ### The wedge identity -/

/-- The gradient of a layer, `G = ∑_t u_t v_tᵀ`. -/
def layerGrad (u : τ → m → ℝ) (v : τ → n → ℝ) : Matrix m n ℝ := ∑ t, vecMulVec (u t) (v t)

/-- `vec G` with the convention of Section 4: the entry at `(i, k)` is `G i k`, so that
`vec (∑ u_t v_tᵀ) = ∑ u_t ⊗ v_t`. -/
def vecRow (G : Matrix m n ℝ) : m × n → ℝ := fun p => G p.1 p.2

/-- `u ∧ u' = u u'ᵀ - u' uᵀ`. -/
def wedge (u u' : m → ℝ) : Matrix m m ℝ := vecMulVec u u' - vecMulVec u' u

lemma vecRow_layerGrad (u : τ → m → ℝ) (v : τ → n → ℝ) (p : m × n) :
    vecRow (layerGrad u v) p = ∑ t, u t p.1 * v t p.2 := by
  simp [vecRow, layerGrad, Matrix.sum_apply, vecMulVec_apply]

/-- `(A ⊗ B) vec(N) = vec(A N Bᵀ)` for this convention (Section 4.3). -/
theorem kronecker_mulVec_vecRow [Fintype m] [Fintype n] (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    (N : Matrix m n ℝ) : (A ⊗ₖ B) *ᵥ vecRow N = vecRow (A * N * Bᵀ) := by
  ext ⟨i, k⟩
  simp only [mulVec, dotProduct, vecRow, kroneckerMap_apply, Matrix.mul_apply, transpose_apply,
    Fintype.sum_prod_type, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A double sum split into the diagonal and the pairs `t < s`. -/
lemma sum_sum_eq_diag_add_lt [LinearOrder τ] (f : τ → τ → ℝ) :
    ∑ t, ∑ s, f t s = ∑ t, f t t + ∑ x : τ × τ with x.1 < x.2, (f x.1 x.2 + f x.2 x.1) := by
  have h1 : ∑ x : τ × τ, (if x.2 < x.1 then f x.1 x.2 else 0) =
      ∑ x : τ × τ, if x.1 < x.2 then f x.2 x.1 else 0 :=
    Equiv.sum_comp (Equiv.prodComm τ τ) fun x => if x.1 < x.2 then f x.2 x.1 else 0
  have h2 : ∑ t, f t t = ∑ x : τ × τ, if x.1 = x.2 then f x.1 x.2 else 0 := by
    rw [Fintype.sum_prod_type]
    simp
  rw [← Fintype.sum_prod_type', sum_filter, h2]
  simp only [ite_add_zero, sum_add_distrib]
  rw [← h1, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases lt_trichotomy x.1 x.2 with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

/-- Equation (14): for `g = vec(∑_t u_t v_tᵀ)`,
`Π₋(g gᵀ) = ½ ∑_{t<s} (u_t ∧ u_s) ⊗ (v_t ∧ v_s)`. -/
theorem oddPart_wedge [LinearOrder τ] (u : τ → m → ℝ) (v : τ → n → ℝ) :
    oddPart (vecMulVec (vecRow (layerGrad u v)) (vecRow (layerGrad u v))) =
      (1 / 2 : ℝ) • ∑ x : τ × τ with x.1 < x.2,
        wedge (u x.1) (u x.2) ⊗ₖ wedge (v x.1) (v x.2) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [oddPart, Matrix.smul_apply, Matrix.sub_apply, pt1_apply, vecMulVec_apply,
    vecRow_layerGrad, Matrix.sum_apply, kroneckerMap_apply, wedge, smul_eq_mul]
  congr 1
  rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  rw [sum_sum_eq_diag_add_lt]
  rw [sum_eq_zero fun t _ => by ring, zero_add]
  exact sum_congr rfl fun x _ => by ring

/-- Equation (14) for a single token: the odd part vanishes. -/
theorem oddPart_single_token [Subsingleton τ] (u : τ → m → ℝ) (v : τ → n → ℝ) :
    oddPart (vecMulVec (vecRow (layerGrad u v)) (vecRow (layerGrad u v))) = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [oddPart, Matrix.smul_apply, Matrix.sub_apply, pt1_apply, vecMulVec_apply,
    vecRow_layerGrad, smul_eq_mul, sum_mul_sum, Matrix.zero_apply]
  rw [sub_eq_zero.2, mul_zero]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  rw [Subsingleton.elim s t]
  ring

/-! ### The expectation -/

/-- `Λ² C`: the matrix of `2 × 2` minors of `C`, with entry `C_{ik} C_{jl} - C_{il} C_{jk}` in row
`(i, k)` and column `(j, l)`. -/
def compound2 (C : Matrix m n ℝ) : Matrix (m × n) (m × n) ℝ :=
  Matrix.of fun p q => C p.1 p.2 * C q.1 q.2 - C p.1 q.2 * C q.1 p.2

/-- The entrywise expectation of a random matrix. -/
noncomputable def expect {ι κ Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Matrix ι κ ℝ) : Matrix ι κ ℝ := Matrix.of fun i j => ∫ ω, X ω i j ∂P

/-- The second-moment matrix `Σ = E[vec(G) vec(G)ᵀ]` of the layer gradient. -/
noncomputable def gradCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : τ → Ω → m → ℝ)
    (v : τ → Ω → n → ℝ) : Matrix (m × n) (m × n) ℝ :=
  expect P fun ω => vecMulVec (vecRow (layerGrad (fun t => u t ω) fun t => v t ω))
    (vecRow (layerGrad (fun t => u t ω) fun t => v t ω))

section Expectation

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} {u : τ → Ω → m → ℝ} {v : τ → Ω → n → ℝ}
  {U : Ω' → m → ℝ} {V : Ω' → n → ℝ}

/-- The entries of `Σ` for independent tokens: with `C_t = E[u_t v_tᵀ]` the entry in row `(i, k)`
and column `(j, l)` is `(∑_t C_t)_{ik} (∑_t C_t)_{jl}` plus, for each token, the covariance of
`u_i v_k` and `u_j v_l`. -/
lemma gradCov_apply
    (hind : Pairwise fun t s => IndepFun (fun ω => (u t ω, v t ω)) (fun ω => (u s ω, v s ω)) P)
    (hL : ∀ t i k, MemLp (fun ω => u t ω i * v t ω k) 2 P) (i : m) (k : n) (j : m) (l : n) :
    gradCov P u v (i, k) (j, l) =
      (∑ t, ∫ ω, u t ω i * v t ω k ∂P) * (∑ t, ∫ ω, u t ω j * v t ω l ∂P) +
        ∑ t, (∫ ω, u t ω i * v t ω k * (u t ω j * v t ω l) ∂P -
          (∫ ω, u t ω i * v t ω k ∂P) * ∫ ω, u t ω j * v t ω l ∂P) := by
  classical
  have hm : ∀ i k, Measurable fun x : (m → ℝ) × (n → ℝ) => x.1 i * x.2 k := fun i k => by
    fun_prop
  have hint : ∀ t s i k j l, Integrable (fun ω => u t ω i * v t ω k * (u s ω j * v s ω l)) P :=
    fun t s i k j l => (hL t i k).integrable_mul (hL s j l)
  set D : τ → ℝ := fun t => ∫ ω, u t ω i * v t ω k * (u t ω j * v t ω l) ∂P -
    (∫ ω, u t ω i * v t ω k ∂P) * ∫ ω, u t ω j * v t ω l ∂P with hD
  have h1 : ∀ t s, ∫ ω, u t ω i * v t ω k * (u s ω j * v s ω l) ∂P =
      (∫ ω, u t ω i * v t ω k ∂P) * (∫ ω, u s ω j * v s ω l ∂P) + if t = s then D t else 0 := by
    intro t s
    split_ifs with h
    · subst h
      simp only [hD]
      ring
    · have h2 : IndepFun (fun ω => u t ω i * v t ω k) (fun ω => u s ω j * v s ω l) P :=
        (hind h).comp (hm i k) (hm j l)
      rw [h2.integral_fun_mul_eq_mul_integral (hL t i k).aestronglyMeasurable
        (hL s j l).aestronglyMeasurable, add_zero]
  simp only [gradCov, expect, Matrix.of_apply, vecMulVec_apply, vecRow_layerGrad, sum_mul_sum]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun s _ => hint t s i k j l]
  simp_rw [integral_finsetSum _ fun s _ => hint _ s i k j l, h1, sum_add_distrib, sum_ite_eq,
    mem_univ, ite_true]

/-- The odd part of `Σ` for independent tokens whose laws may differ: with `C_t = E[u_t v_tᵀ]` it is
`Π₋ Σ = ½ (Λ²(∑_t C_t) - ∑_t Λ² C_t)`. Pairwise independence is enough. The products `u_i v_k` are
assumed to have a second moment, which is what the existence of `Σ` needs. -/
theorem oddPart_gradCov_indep
    (hind : Pairwise fun t s => IndepFun (fun ω => (u t ω, v t ω)) (fun ω => (u s ω, v s ω)) P)
    (hL : ∀ t i k, MemLp (fun ω => u t ω i * v t ω k) 2 P) :
    oddPart (gradCov P u v) = (1 / 2 : ℝ) •
      (compound2 (∑ t, expect P fun ω => vecMulVec (u t ω) (v t ω)) -
        ∑ t, compound2 (expect P fun ω => vecMulVec (u t ω) (v t ω))) := by
  -- `C t i k` is the mean of the token product `u_t i · v_t k`
  set C : τ → m → n → ℝ := fun t i k => ∫ ω, u t ω i * v t ω k ∂P with hC
  have hDs : ∀ t i k j l, ∫ ω, u t ω j * v t ω k * (u t ω i * v t ω l) ∂P =
      ∫ ω, u t ω i * v t ω k * (u t ω j * v t ω l) ∂P := by
    intro t i k j l
    congr 1
    ext ω; ring
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [oddPart, Matrix.smul_apply, Matrix.sub_apply, pt1_apply, gradCov_apply hind hL,
    compound2, Matrix.of_apply, smul_eq_mul, Matrix.sum_apply, expect, vecMulVec_apply,
    sum_sub_distrib]
  have hc := sum_congr rfl fun t (_ : t ∈ univ) => mul_comm (C t j k) (C t i l)
  have hd := sum_congr rfl fun t (_ : t ∈ univ) => hDs t i k j l
  simp only [hC] at hc ⊢
  linear_combination (1 / 2) * hc - (1 / 2) * hd

/-- Equation (15): if the `B` token pairs `(u_t, v_t)` are independent with the law of `(U, V)`,
then `Π₋ Σ = ½ B (B - 1) Λ² C` with `C = E[U Vᵀ]`. -/
theorem oddPart_gradCov
    (hind : iIndepFun (fun t ω => (u t ω, v t ω)) P)
    (hid : ∀ t, IdentDistrib (fun ω => (u t ω, v t ω)) (fun ω => (U ω, V ω)) P P')
    (hL : ∀ i k, MemLp (fun ω => U ω i * V ω k) 2 P') :
    oddPart (gradCov P u v) = ((Fintype.card τ : ℝ) * (Fintype.card τ - 1) / 2) •
      compound2 (expect P' fun ω => vecMulVec (U ω) (V ω)) := by
  have hX : ∀ t i k, IdentDistrib (fun ω => u t ω i * v t ω k) (fun ω => U ω i * V ω k) P P' :=
    fun t i k => (hid t).comp (u := fun x : (m → ℝ) × (n → ℝ) => x.1 i * x.2 k) (by fun_prop)
  have hC : ∀ t, (expect P fun ω => vecMulVec (u t ω) (v t ω)) =
      expect P' fun ω => vecMulVec (U ω) (V ω) := fun t => by
    ext i k
    exact (hX t i k).integral_eq
  rw [oddPart_gradCov_indep (fun t s h => hind.indepFun h) fun t i k => (hX t i k).memLp_iff.2
    (hL i k)]
  simp only [hC, sum_const, card_univ]
  ext p q
  simp only [compound2, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
    nsmul_eq_mul]
  ring

end Expectation

/-! ### The rank criterion -/

/-- The `2 × 2` minors of `C` all vanish exactly when `C` has rank at most one. -/
theorem compound2_eq_zero_iff [Fintype n] (C : Matrix m n ℝ) : compound2 C = 0 ↔ C.rank ≤ 1 := by
  classical
  constructor
  · intro h
    have hC : ∀ i k j l, C i k * C j l = C i l * C j k := fun i k j l =>
      sub_eq_zero.1 (congrFun (congrFun h (i, k)) (j, l))
    by_cases h0 : C = 0
    · rw [h0, rank_zero]; exact Nat.zero_le _
    · obtain ⟨i, k, hik⟩ : ∃ i k, C i k ≠ 0 := by
        by_contra hne
        push Not at hne
        exact h0 (Matrix.ext hne)
      have h1 : C = vecMulVec (fun j => C j k) fun l => C i l / C i k := by
        ext j l
        rw [vecMulVec_apply, ← mul_div_assoc, eq_div_iff hik, mul_comm (C j k), ← hC]
        ring
      rw [h1]
      exact rank_vecMulVec_le _ _
  · intro h
    have := Module.Finite.span_of_finite ℝ (Set.finite_range C.col)
    rw [rank_eq_finrank_span_cols, finrank_le_one_iff] at h
    obtain ⟨⟨a, ha⟩, hw⟩ := h
    have h1 : ∀ k, ∃ c : ℝ, ∀ i, C i k = c * a i := by
      intro k
      obtain ⟨c, hc⟩ := hw ⟨C.col k, Submodule.subset_span ⟨k, rfl⟩⟩
      exact ⟨c, fun i => (congrFun (congrArg Subtype.val hc) i).symm⟩
    choose c hc using h1
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [compound2, Matrix.of_apply, Matrix.zero_apply, hc]
    ring

/-- Equation (16): under the hypotheses of (15), `Π₋ Σ = 0` iff `rank C ≤ 1` or there is only one
token. -/
theorem oddPart_gradCov_eq_zero_iff [Fintype n] [Nonempty τ] {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {u : τ → Ω → m → ℝ} {v : τ → Ω → n → ℝ} {U : Ω' → m → ℝ} {V : Ω' → n → ℝ}
    (hind : iIndepFun (fun t ω => (u t ω, v t ω)) P)
    (hid : ∀ t, IdentDistrib (fun ω => (u t ω, v t ω)) (fun ω => (U ω, V ω)) P P')
    (hL : ∀ i k, MemLp (fun ω => U ω i * V ω k) 2 P') :
    oddPart (gradCov P u v) = 0 ↔
      (expect P' fun ω => vecMulVec (U ω) (V ω)).rank ≤ 1 ∨ Fintype.card τ = 1 := by
  rw [oddPart_gradCov hind hid hL, smul_eq_zero, compound2_eq_zero_iff, or_comm]
  refine or_congr Iff.rfl ?_
  have h0 : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  rw [div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact absurd h h0.ne'
    · exact_mod_cast h
    · norm_num at h
  · exact fun h => Or.inl (Or.inr (by exact_mod_cast h))

/-- The criterion (16) needs tokens with one common law. There are two independent tokens, the
second one identically zero, such that `E[u_t v_tᵀ]` has rank two for the first token,
`∑_t E[u_t v_tᵀ]` has rank two as well, and still `Π₋ Σ = 0`. -/
theorem rank_criterion_needs_identical_laws :
    ∃ (P : Measure (Fin 2)) (u v : Fin 2 → Fin 2 → Fin 2 → ℝ), IsProbabilityMeasure P ∧
      IndepFun (fun ω => (u 0 ω, v 0 ω)) (fun ω => (u 1 ω, v 1 ω)) P ∧
      (expect P fun ω => vecMulVec (u 0 ω) (v 0 ω)).rank = 2 ∧
      (∑ t, expect P fun ω => vecMulVec (u t ω) (v t ω)).rank = 2 ∧
      oddPart (gradCov P u v) = 0 := by
  classical
  have h0 : IsProbabilityMeasure ((2⁻¹ : ENNReal) • (Measure.count : Measure (Fin 2))) :=
    ⟨by simp [ENNReal.inv_mul_cancel]⟩
  have hP : ∀ f : Fin 2 → ℝ, ∫ ω, f ω ∂((2⁻¹ : ENNReal) • (Measure.count : Measure (Fin 2))) =
      (f 0 + f 1) / 2 := fun f => by
    rw [integral_smul_measure, integral_fintype .of_finite, Fin.sum_univ_two]
    simp [measureReal_def]
    ring
  have hr : (expect ((2⁻¹ : ENNReal) • (Measure.count : Measure (Fin 2))) fun ω =>
      vecMulVec (Pi.single ω 1) (Pi.single ω 1)) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i k
    simp only [expect, Matrix.of_apply, vecMulVec_apply, hP]
    fin_cases i <;> fin_cases k <;> simp
  have hr2 : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 2 := by
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
      rank_one, Fintype.card_fin]
  refine ⟨(2⁻¹ : ENNReal) • Measure.count, fun t ω => if t = 0 then Pi.single ω 1 else 0,
    fun t ω => if t = 0 then Pi.single ω 1 else 0, h0, ?_, ?_, ?_, ?_⟩
  · simp only [one_ne_zero, ite_false]
    exact indepFun_const_right _ _
  · simpa only [ite_true, hr] using hr2
  · rw [Fin.sum_univ_two]
    simp only [ite_true, one_ne_zero, ite_false, hr]
    convert hr2 using 2
    ext i k
    simp [expect]
  · rw [oddPart_eq_zero_iff]
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [gradCov, expect, pt1_apply, Matrix.of_apply, vecMulVec_apply, vecRow_layerGrad,
      Fin.sum_univ_two]
    congr 1
    ext ω
    simp only [ite_true, one_ne_zero, ite_false, Pi.zero_apply]
    ring

/-- The criterion (16) fails in the other direction too without a common law. Two tokens that are
constant, `u_0 = v_0 = e_0` and `u_1 = v_1 = e_1`, are independent, every `E[u_t v_tᵀ]` has rank at
most one, and `Π₋ Σ ≠ 0`. -/
theorem rank_criterion_needs_identical_laws' :
    ∃ (P : Measure Unit) (u v : Fin 2 → Unit → Fin 2 → ℝ), IsProbabilityMeasure P ∧
      IndepFun (fun ω => (u 0 ω, v 0 ω)) (fun ω => (u 1 ω, v 1 ω)) P ∧
      (∀ t, (expect P fun ω => vecMulVec (u t ω) (v t ω)).rank ≤ 1) ∧
      oddPart (gradCov P u v) ≠ 0 := by
  refine ⟨Measure.dirac (), fun t _ => Pi.single t 1, fun t _ => Pi.single t 1, inferInstance,
    indepFun_const_right _ _, fun t => ?_, fun h => ?_⟩
  · have h1 : (expect (Measure.dirac ()) fun _ : Unit =>
        vecMulVec (Pi.single t (1 : ℝ)) (Pi.single t (1 : ℝ))) =
          vecMulVec (Pi.single t 1) (Pi.single t 1) := by
      ext i k
      simp [expect]
    rw [h1]
    exact rank_vecMulVec_le _ _
  · have h1 := congrFun (congrFun h (0, 0)) (1, 1)
    simp [oddPart, gradCov, expect, vecMulVec_apply, vecRow_layerGrad, Fin.sum_univ_two] at h1

/-- Independent `u` and `v` with `E u = 0` give `C = 0`, the case usually quoted. -/
theorem expect_eq_zero_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → m → ℝ}
    {V : Ω → n → ℝ} (h : IndepFun U V P) (hU : AEStronglyMeasurable U P)
    (hV : AEStronglyMeasurable V P) (h0 : ∀ i, ∫ ω, U ω i ∂P = 0) :
    (expect P fun ω => vecMulVec (U ω) (V ω)) = 0 := by
  ext i k
  have h1 : IndepFun (fun ω => U ω i) (fun ω => V ω k) P :=
    h.comp (measurable_pi_apply i) (measurable_pi_apply k)
  simp only [expect, Matrix.of_apply, vecMulVec_apply, Matrix.zero_apply]
  rw [h1.integral_fun_mul_eq_mul_integral
    ((continuous_apply i).comp_aestronglyMeasurable hU)
    ((continuous_apply k).comp_aestronglyMeasurable hV), h0, zero_mul]

/-! ### Inversion -/

section Inversion

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

open scoped Matrix.Norms.Frobenius

/-- The commutator `[A, C] = AC - CA`. -/
def comm {ι : Type*} [Fintype ι] (A C : Matrix ι ι ℝ) : Matrix ι ι ℝ := A * C - C * A

/-- The even model `K(t) = I + t (A ⊗ B + C ⊗ D)` of (17). -/
def evenModel (A C : Matrix m m ℝ) (B D : Matrix n n ℝ) (t : ℝ) : Matrix (m × n) (m × n) ℝ :=
  1 + t • (A ⊗ₖ B + C ⊗ₖ D)

omit [Fintype m] [Fintype n] in
lemma oddPart_one : oddPart (1 : Matrix (m × n) (m × n) ℝ) = 0 := by
  rw [oddPart_eq_zero_iff, ← one_kronecker_one, pt1_kronecker, transpose_one]

variable {A C : Matrix m m ℝ} {B D : Matrix n n ℝ}

omit [Fintype m] [Fintype n] in
/-- The model is even. -/
lemma oddPart_evenModel (hA : A.IsSymm) (hC : C.IsSymm) (t : ℝ) :
    oddPart (evenModel A C B D t) = 0 := by
  have h : oddPart (A ⊗ₖ B + C ⊗ₖ D) = 0 := by
    rw [oddPart_eq_zero_iff, pt1_add, pt1_kronecker, pt1_kronecker, hA.eq, hC.eq]
  rw [evenModel, oddPart_add, oddPart_smul, h, oddPart_one, smul_zero, add_zero]

omit [DecidableEq m] [DecidableEq n] in
/-- The square of an even matrix need not be even. -/
lemma oddPart_sq (hA : A.IsSymm) (hC : C.IsSymm) :
    oddPart ((A ⊗ₖ B + C ⊗ₖ D) * (A ⊗ₖ B + C ⊗ₖ D)) = (1 / 2 : ℝ) • (comm A C ⊗ₖ comm B D) := by
  have h1 : (A ⊗ₖ B + C ⊗ₖ D) * (A ⊗ₖ B + C ⊗ₖ D) = (A * A) ⊗ₖ (B * B) + (A * C) ⊗ₖ (B * D) +
      ((C * A) ⊗ₖ (D * B) + (C * C) ⊗ₖ (D * D)) := by
    simp only [add_mul, mul_add, mul_kronecker_mul]
    abel
  rw [oddPart, h1]
  congr 1
  simp only [pt1_add, pt1_kronecker, transpose_mul, hA.eq, hC.eq]
  ext p q
  simp only [comm, Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply]
  ring

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma continuous_oddPart : Continuous (oddPart : Matrix (m × n) (m × n) ℝ → _) := by
  have h : Continuous (pt1 : Matrix (m × n) (m × n) ℝ → Matrix (m × n) (m × n) ℝ) :=
    continuous_matrix fun p q => continuous_id.matrix_elem (q.1, p.2) (p.1, q.2)
  exact (continuous_id.sub h).const_smul (1 / 2 : ℝ)

/-- Equation (17): `Π₋ K(t)⁻¹ = (t²/2) [A, C] ⊗ [B, D] + O(t³)` for `K(t) = I + t(A ⊗ B + C ⊗ D)`.
Only `A` and `C` need to be symmetric. -/
theorem oddPart_inv_evenModel (hA : A.IsSymm) (hC : C.IsSymm) :
    (fun t : ℝ => oddPart (evenModel A C B D t)⁻¹ - (t ^ 2 / 2) • (comm A C ⊗ₖ comm B D))
      =O[𝓝 0] fun t => t ^ 3 := by
  set X := A ⊗ₖ B + C ⊗ₖ D with hX
  have hK0 : evenModel A C B D 0 = 1 := by rw [evenModel, zero_smul, add_zero]
  have hK : Continuous (evenModel A C B D) := by unfold evenModel; fun_prop
  -- the inverse is continuous at `t = 0`
  have hc : ContinuousAt (fun t => (evenModel A C B D t)⁻¹) 0 := by
    have h1 : ContinuousAt (Ring.inverse : Matrix (m × n) (m × n) ℝ → _) (evenModel A C B D 0) := by
      rw [hK0]
      exact NormedRing.inverse_continuousAt 1
    simp only [nonsing_inv_eq_ringInverse]
    exact ContinuousAt.comp h1 hK.continuousAt
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), (evenModel A C B D t).det ≠ 0 := by
    have h1 : ContinuousAt (fun t => (evenModel A C B D t).det) 0 :=
      (Continuous.matrix_det hK).continuousAt
    refine h1.eventually_ne ?_
    rw [hK0, det_one]; norm_num
  -- the remainder is `t³` times a bounded matrix
  have hb : (fun t => oddPart ((evenModel A C B D t)⁻¹ * (X * (X * X)))) =O[𝓝 0]
      fun _ => (1 : ℝ) := by
    have h1 : ContinuousAt (fun t => oddPart ((evenModel A C B D t)⁻¹ * (X * (X * X)))) 0 := by
      exact continuous_oddPart.continuousAt.comp (hc.mul continuousAt_const)
    exact h1.tendsto.isBigO_one ℝ
  have hm := (isBigO_refl (fun t : ℝ => t ^ 3) (𝓝 0)).smul hb
  simp only [smul_eq_mul, mul_one] at hm
  refine (hm.neg_left).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [hdet] with t ht
  have hu : IsUnit (evenModel A C B D t).det := isUnit_iff_ne_zero.2 ht
  have h1 : evenModel A C B D t * (1 - t • X + t ^ 2 • (X * X)) = 1 + t ^ 3 • (X * (X * X)) := by
    rw [evenModel, ← hX]
    simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have h2 : (evenModel A C B D t)⁻¹ = 1 - t • X + t ^ 2 • (X * X) -
      t ^ 3 • ((evenModel A C B D t)⁻¹ * (X * (X * X))) := by
    have h3 := congrArg (fun N => (evenModel A C B D t)⁻¹ * N) h1
    simp only [← mul_assoc, nonsing_inv_mul _ hu, one_mul] at h3
    rw [h3, mul_add, mul_one, mul_smul_comm]
    simp only [mul_assoc]
    abel
  have hX0 : oddPart X = 0 := by
    rw [oddPart_eq_zero_iff, hX, pt1_add, pt1_kronecker, pt1_kronecker, hA.eq, hC.eq]
  conv_rhs =>
    rw [h2, oddPart_sub, oddPart_add, oddPart_sub, oddPart_one, oddPart_smul, oddPart_smul,
      oddPart_smul, hX0, hX, oddPart_sq hA hC]
  module

/-- "Evenness is not preserved by inversion": if neither commutator vanishes, the inverse of the
even matrix `K(t)` has a nonzero odd part for every small `t ≠ 0`. -/
theorem oddPart_inv_evenModel_ne_zero (hA : A.IsSymm) (hC : C.IsSymm) (h1 : comm A C ≠ 0)
    (h2 : comm B D ≠ 0) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), oddPart (evenModel A C B D t)⁻¹ ≠ 0 := by
  have hL : comm A C ⊗ₖ comm B D ≠ 0 := by
    intro h
    obtain ⟨i, j, hij⟩ : ∃ i j, comm A C i j ≠ 0 := by
      by_contra hne; push Not at hne; exact h1 (Matrix.ext hne)
    obtain ⟨k, l, hkl⟩ : ∃ k l, comm B D k l ≠ 0 := by
      by_contra hne; push Not at hne; exact h2 (Matrix.ext hne)
    exact mul_ne_zero hij hkl (congrFun (congrFun h (i, k)) (j, l))
  obtain ⟨c, hc⟩ := (oddPart_inv_evenModel (B := B) (D := D) hA hC).bound
  have hn : 0 < ‖comm A C ⊗ₖ comm B D‖ := norm_pos_iff.2 hL
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), c * |t| < ‖comm A C ⊗ₖ comm B D‖ / 2 := by
    have h3 : ContinuousAt (fun t : ℝ => c * |t|) 0 := by fun_prop
    refine h3.eventually_lt continuousAt_const ?_
    simpa using hn
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds, hs.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hst ht0 h0
  have ht0 : 0 < |t| := abs_pos.2 ht0
  rw [h0, zero_sub, norm_neg, norm_smul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_pow, abs_two] at ht
  have h4 : |t| ^ 2 * (‖comm A C ⊗ₖ comm B D‖ / 2) ≤ |t| ^ 2 * (c * |t|) := by
    calc _ = |t| ^ 2 / 2 * ‖comm A C ⊗ₖ comm B D‖ := by ring
      _ ≤ c * |t| ^ 3 := ht
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_left h4 (pow_pos ht0 2)
  linarith

end Inversion

end ReadingTheResidual
