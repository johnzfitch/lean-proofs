/-
"Every Context Casts a Shadow", Proposition 8.3: the bad events for the null baseline.

For two independent `d × d` matrices `A`, `B` with independent standardized entries, the squared
norms of `A`, `B`, `AB`, `BA` are close to `d²`, `d²`, `d³`, `d³`, and the Frobenius inner products
of different ones among them are small, each outside an event of probability at most `C / (δ² d)`.
Each quantity is a linear or a quadratic form in the entries of one matrix when the other is fixed.
-/
import ContextShadow.RandomMatrix
import Mathlib.LinearAlgebra.Matrix.Trace

namespace ContextShadow

open MeasureTheory Finset Matrix

/-! ### Probabilities -/

section prob

variable {ν : Measure ℝ} {P : Type*} [Fintype P]

/-- Markov's inequality for a function of two independent families, with the second moment taken
over the second family first. -/
lemma prob_le [IsProbabilityMeasure ν] {F : (P → ℝ) → (P → ℝ) → ℝ} {g : (P → ℝ) → ℝ} {K δ : ℝ}
    (hF : Measurable fun z : (P → ℝ) × (P → ℝ) => F z.1 z.2) (hg : Integrable g (iidLaw ν P))
    (h1 : ∀ x, Integrable (fun y => F x y ^ 2) (iidLaw ν P) ∧
      ∫ y, F x y ^ 2 ∂(iidLaw ν P) ≤ g x)
    (h2 : ∫ x, g x ∂(iidLaw ν P) ≤ K) (hδ : 0 < δ) :
    ((iidLaw ν P).prod (iidLaw ν P)) {z | δ ≤ |F z.1 z.2|} ≤ ENNReal.ofReal (K / δ ^ 2) := by
  have h3 : {z : (P → ℝ) × (P → ℝ) | δ ≤ |F z.1 z.2|} =
      {z | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (F z.1 z.2 ^ 2)} := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
      ← sq_abs (F z.1 z.2), sq_le_sq₀ hδ.le (abs_nonneg _)]
  have h4 : 0 < δ ^ 2 := by positivity
  have hm : Measurable fun z : (P → ℝ) × (P → ℝ) => ENNReal.ofReal (F z.1 z.2 ^ 2) :=
    (hF.pow_const 2).ennreal_ofReal
  rw [h3, ENNReal.ofReal_div_of_pos h4]
  refine (meas_ge_le_lintegral_div hm.aemeasurable (by simpa using h4.ne') (by simp)).trans ?_
  gcongr
  rw [lintegral_prod _ hm.aemeasurable]
  have hg0 : ∀ x, 0 ≤ g x := fun x => (integral_nonneg fun y => sq_nonneg _).trans (h1 x).2
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F x y ^ 2) ∂(iidLaw ν P) ∂(iidLaw ν P)
      ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂(iidLaw ν P) := lintegral_mono fun x => by
        rw [← ofReal_integral_eq_lintegral_ofReal (h1 x).1 (.of_forall fun y => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (h1 x).2
    _ = ENNReal.ofReal (∫ x, g x ∂(iidLaw ν P)) :=
        (ofReal_integral_eq_lintegral_ofReal hg (.of_forall hg0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h2

/-- An event and its image under the exchange of the two families have the same probability. -/
lemma prob_swap [IsProbabilityMeasure ν] (s : (P → ℝ) → (P → ℝ) → Prop) :
    ((iidLaw ν P).prod (iidLaw ν P)) {z | s z.2 z.1} =
      ((iidLaw ν P).prod (iidLaw ν P)) {z | s z.1 z.2} :=
  Measure.measurePreserving_swap.measure_preimage_equiv
    (f := MeasurableEquiv.prodComm (α := P → ℝ) (β := P → ℝ)) {z | s z.1 z.2}

end prob

/-! ### Traces of products -/

section traces

variable {d : ℕ}

/-- The Frobenius inner product. -/
def fip (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

lemma fip_comm (A B : Matrix (Fin d) (Fin d) ℝ) : fip A B = fip B A := by
  simp only [fip, mul_comm]

/-- The matrix with given entries. -/
def mat (x : Fin d × Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := fun i j => x (i, j)

lemma fip_self (x : Fin d × Fin d → ℝ) : fip (mat x) (mat x) = ∑ p, x p ^ 2 := by
  simp only [fip, mat, Fintype.sum_prod_type, sq]

lemma fip_eq_trace (A B : Matrix (Fin d) (Fin d) ℝ) : fip A B = trace (Aᵀ * B) := by
  rw [fip, sum_comm]
  simp [trace, mul_apply]

variable (A : Matrix (Fin d) (Fin d) ℝ) (y : Fin d × Fin d → ℝ)

lemma fip_linear : fip A (mat y) = ∑ p : Fin d × Fin d, A p.1 p.2 * y p := by
  simp only [fip, mat, Fintype.sum_prod_type]

lemma fip_A_AB : fip A (A * mat y) = fip (Aᵀ * A) (mat y) := by
  rw [fip_eq_trace, fip_eq_trace, transpose_mul, transpose_transpose, Matrix.mul_assoc]

lemma fip_A_BA : fip A (mat y * A) = fip (A * Aᵀ) (mat y) := by
  rw [fip_eq_trace, fip_eq_trace, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
    trace_mul_comm, Matrix.mul_assoc]

lemma trace_linear : trace (mat y) = ∑ p : Fin d × Fin d, (if p.1 = p.2 then 1 else 0) * y p := by
  simp only [trace, diag_apply, mat, Fintype.sum_prod_type]
  simp

/-- The coefficients of `‖AB‖²` as a quadratic form in `B`. -/
def coefAB (p q : Fin d × Fin d) : ℝ := if p.2 = q.2 then (Aᵀ * A) p.1 q.1 else 0

lemma fip_AB_AB : fip (A * mat y) (A * mat y) = ∑ p, ∑ q, coefAB A p q * (y p * y q) := by
  have h1 : fip (A * mat y) (A * mat y) = fip (mat y) (Aᵀ * A * mat y) := by
    rw [fip_eq_trace, fip_eq_trace, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1, fip, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  rw [mul_apply, mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun l' _ => ?_
  simp only [coefAB, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mat]
  ring

/-- The coefficients of `⟨AB, BA⟩` as a quadratic form in `B`. -/
def coefC (p q : Fin d × Fin d) : ℝ := A q.1 p.1 * A q.2 p.2

lemma fip_AB_BA : fip (A * mat y) (mat y * A) = ∑ p, ∑ q, coefC A p q * (y p * y q) := by
  have h1 : fip (A * mat y) (mat y * A) = fip (mat y) (Aᵀ * (mat y * A)) := by
    rw [fip_eq_trace, fip_eq_trace, transpose_mul, Matrix.mul_assoc]
  rw [h1, fip, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  rw [mul_apply, mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_apply, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [coefC, mat, transpose_apply]
  ring

lemma sq_norm_nonneg : 0 ≤ fip A A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

/-- `‖AᵀA‖ ≤ ‖A‖²`. -/
lemma fip_AtA_le : fip (Aᵀ * A) (Aᵀ * A) ≤ fip A A ^ 2 := by
  have h1 : fip A A = ∑ j, ∑ i, A i j ^ 2 := by
    rw [fip, sum_comm]; simp only [sq]
  rw [h1, sq (∑ j, ∑ i, A i j ^ 2), sum_mul_sum, fip]
  refine sum_le_sum fun j _ => sum_le_sum fun j' _ => ?_
  rw [← sq, mul_apply]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- `‖AAᵀ‖ ≤ ‖A‖²`. -/
lemma fip_AAt_le : fip (A * Aᵀ) (A * Aᵀ) ≤ fip A A ^ 2 := by
  have h1 := fip_AtA_le Aᵀ
  have h2 : fip Aᵀ Aᵀ = fip A A := by
    rw [fip_eq_trace, fip_eq_trace, transpose_transpose, trace_mul_comm]
  rwa [transpose_transpose, h2] at h1

lemma trace_coefAB : ∑ p, coefAB A p p = d * fip A A := by
  rw [Fintype.sum_prod_type]
  simp only [coefAB, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [fip_eq_trace, trace]
  simp

lemma sq_coefAB_le : ∑ p, ∑ q, coefAB A p q ^ 2 ≤ d * fip A A ^ 2 := by
  have h1 : ∑ p, ∑ q, coefAB A p q ^ 2 = d * fip (Aᵀ * A) (Aᵀ * A) := by
    simp only [Fintype.sum_prod_type, coefAB, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_ite_eq, mem_univ, ite_true, fip, ← sq]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (fip_AtA_le A) (Nat.cast_nonneg d)

lemma trace_coefC : ∑ p, coefC A p p = trace A ^ 2 := by
  rw [Fintype.sum_prod_type, sq, trace, sum_mul_sum]
  rfl

lemma sq_coefC : ∑ p, ∑ q, coefC A p q ^ 2 = fip A A ^ 2 := by
  have h1 : fip A A = ∑ j, ∑ i, A i j ^ 2 := by
    rw [fip, sum_comm]; simp only [sq]
  rw [sq (fip A A), h1, sum_mul_sum]
  simp only [Fintype.sum_prod_type, coefC, mul_pow]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  rw [sum_mul_sum]

end traces

/-! ### The probability of the bad events -/

section events

variable {ν : Measure ℝ} {d : ℕ} {δ : ℝ}

/-- The constant in the bounds for the bad events. -/
noncomputable def nullConst (ν : Measure ℝ) : ℝ :=
  (2 * (∫ t, t ^ 4 ∂ν + 1) + 1) * (4 * (∫ t, t ^ 4 ∂ν + 1) + 2)

/-- The joint distribution of the entries of two independent `d × d` matrices. -/
noncomputable abbrev pairLaw (ν : Measure ℝ) (d : ℕ) :
    Measure ((Fin d × Fin d → ℝ) × (Fin d × Fin d → ℝ)) :=
  (iidLaw ν (Fin d × Fin d)).prod (iidLaw ν (Fin d × Fin d))

/-- The common bound for the probabilities. -/
noncomputable def nullBound (ν : Measure ℝ) (d : ℕ) (δ : ℝ) : ENNReal :=
  ENNReal.ofReal (nullConst ν / (δ ^ 2 * d))

lemma le_nullBound {K t : ℝ} (hd : 0 < d) (hδ : 0 < δ) (ht : 0 < t)
    (hK : K * d ≤ nullConst ν * t ^ 2) :
    ENNReal.ofReal (K / (δ * t) ^ 2) ≤ nullBound ν d δ := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc K * (δ ^ 2 * d) = δ ^ 2 * (K * d) := by ring
    _ ≤ δ ^ 2 * (nullConst ν * t ^ 2) := by gcongr
    _ = _ := by ring

variable (hν : Standardized ν) (hd : 0 < d) (hδ : 0 < δ)
include hν hd hδ

omit hν hδ in
lemma const_facts : 0 ≤ ∫ t, t ^ 4 ∂ν ∧ (1 : ℝ) ≤ d :=
  ⟨integral_nonneg fun t => by positivity, by exact_mod_cast hd⟩

/-- `‖B‖²` is close to `d²`. -/
lemma event_norm : (pairLaw ν d) {z | δ * (d : ℝ) ^ 2 ≤ |fip (mat z.2) (mat z.2) - (d : ℝ) ^ 2|} ≤
    nullBound ν d δ := by
  have := hν.prob
  obtain ⟨hc, hd1⟩ := const_facts (ν := ν) hd
  set c := ∫ t, t ^ 4 ∂ν
  let M : Fin d × Fin d → Fin d × Fin d → ℝ := fun p q => if p = q then 1 else 0
  have h1 : ∀ y : Fin d × Fin d → ℝ, fip (mat y) (mat y) - (d : ℝ) ^ 2 =
      ∑ p, ∑ q, M p q * (y p * y q) - ∑ p, M p p := fun y => by
    rw [fip_self]; simp [M, sq]
  have h2 : ∑ p, ∑ q, M p q ^ 2 = (d : ℝ) ^ 2 := by simp [M, sq]
  refine (prob_le (F := fun _ y => fip (mat y) (mat y) - (d : ℝ) ^ 2)
    (g := fun _ => 2 * (c + 1) * (d : ℝ) ^ 2) (K := 2 * (c + 1) * (d : ℝ) ^ 2) ?_
    (integrable_const _) (fun x => ?_) (le_of_eq (by simp)) (by positivity)).trans
      (le_nullBound hd hδ (by positivity) ?_)
  · simp only [fip, mat]; fun_prop
  · simp_rw [h1, ← h2]
    exact quadratic_form hν M
  · have h3 : (0 : ℝ) ≤ (c + 1) * (d : ℝ) ^ 2 := by positivity
    have h4 : (d : ℝ) ^ 2 * d ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ 2 := by
      gcongr; nlinarith
    calc 2 * (c + 1) * (d : ℝ) ^ 2 * d = 2 * (c + 1) * ((d : ℝ) ^ 2 * d) := by ring
      _ ≤ 2 * (c + 1) * ((d : ℝ) ^ 2 * (d : ℝ) ^ 2) := by gcongr
      _ ≤ nullConst ν * ((d : ℝ) ^ 2 * (d : ℝ) ^ 2) := by
          gcongr
          change _ ≤ (2 * (c + 1) + 1) * (4 * (c + 1) + 2)
          nlinarith
      _ = _ := by ring

/-- `tr B` is at most `δd`. -/
lemma event_trace : (pairLaw ν d) {z | δ * (d : ℝ) ≤ |trace (mat z.2)|} ≤ nullBound ν d δ := by
  have := hν.prob
  obtain ⟨hc, hd1⟩ := const_facts (ν := ν) hd
  set c := ∫ t, t ^ 4 ∂ν
  let m : Fin d × Fin d → ℝ := fun p => if p.1 = p.2 then 1 else 0
  have h2 : ∑ p, m p ^ 2 = (d : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [m]
  refine (prob_le (F := fun _ y => trace (mat y)) (g := fun _ => (d : ℝ)) (K := d) ?_
    (integrable_const _) (fun x => ?_) (le_of_eq (by simp)) (by positivity)).trans
      (le_nullBound hd hδ (by positivity) ?_)
  · simp only [trace, Matrix.diag, mat]; fun_prop
  · simp_rw [trace_linear]
    have h3 := linear_form hν m
    exact ⟨h3.1, h3.2.le.trans h2.le⟩
  · rw [← sq]
    refine le_mul_of_one_le_left (by positivity) ?_
    change 1 ≤ (2 * (c + 1) + 1) * (4 * (c + 1) + 2)
    nlinarith

/-- `‖AB‖²` is close to `d ‖A‖²`. -/
lemma event_AB : (pairLaw ν d) {z | δ * (d : ℝ) ^ 3 ≤ |fip (mat z.1 * mat z.2) (mat z.1 * mat z.2) -
    d * fip (mat z.1) (mat z.1)|} ≤ nullBound ν d δ := by
  have := hν.prob
  obtain ⟨hc, hd1⟩ := const_facts (ν := ν) hd
  obtain ⟨-, h1, h2⟩ := norm_moments (P := Fin d × Fin d) hν
  set c := ∫ t, t ^ 4 ∂ν
  refine (prob_le (F := fun x y => fip (mat x * mat y) (mat x * mat y) - d * fip (mat x) (mat x))
    (g := fun x => 2 * (c + 1) * (d * (∑ p, x p ^ 2) ^ 2)) ?_ ((h1.const_mul _).const_mul _)
    (fun x => ?_) (K := 2 * (c + 1) * (d * ((4 * (c + 1) + 2) * ((d : ℝ) ^ 2) ^ 2))) ?_
    (by positivity)).trans (le_nullBound hd hδ (by positivity) ?_)
  · simp only [fip, mat, mul_apply]; fun_prop
  · simp_rw [fip_AB_AB, ← trace_coefAB, ← fip_self]
    have h3 := quadratic_form hν (coefAB (mat x))
    refine ⟨h3.1, h3.2.trans ?_⟩
    have := sq_coefAB_le (mat x)
    gcongr
  · rw [integral_const_mul, integral_const_mul]
    have h4 : ((Fintype.card (Fin d × Fin d) : ℕ) : ℝ) = (d : ℝ) ^ 2 := by simp [sq]
    rw [h4] at h2
    gcongr
  · have h5 : nullConst ν = (2 * (c + 1) + 1) * (4 * (c + 1) + 2) := rfl
    have h6 : (0 : ℝ) ≤ (4 * (c + 1) + 2) * (d : ℝ) ^ 6 := by positivity
    rw [h5]
    nlinarith

/-- `⟨AB, BA⟩` is close to `(tr A)²`. -/
lemma event_AB_BA : (pairLaw ν d) {z | δ * (d : ℝ) ^ 3 ≤
    |fip (mat z.1 * mat z.2) (mat z.2 * mat z.1) - trace (mat z.1) ^ 2|} ≤ nullBound ν d δ := by
  have := hν.prob
  obtain ⟨hc, hd1⟩ := const_facts (ν := ν) hd
  obtain ⟨-, h1, h2⟩ := norm_moments (P := Fin d × Fin d) hν
  set c := ∫ t, t ^ 4 ∂ν
  refine (prob_le (F := fun x y => fip (mat x * mat y) (mat y * mat x) - trace (mat x) ^ 2)
    (g := fun x => 2 * (c + 1) * (∑ p, x p ^ 2) ^ 2) ?_ (h1.const_mul _)
    (fun x => ?_) (K := 2 * (c + 1) * ((4 * (c + 1) + 2) * ((d : ℝ) ^ 2) ^ 2)) ?_
    (by positivity)).trans (le_nullBound hd hδ (by positivity) ?_)
  · simp only [fip, mat, mul_apply, trace, Matrix.diag]; fun_prop
  · simp_rw [fip_AB_BA, ← trace_coefC, ← fip_self, ← sq_coefC]
    exact quadratic_form hν (coefC (mat x))
  · rw [integral_const_mul]
    have h4 : ((Fintype.card (Fin d × Fin d) : ℕ) : ℝ) = (d : ℝ) ^ 2 := by simp [sq]
    rw [h4] at h2
    gcongr
  · have h5 : nullConst ν = (2 * (c + 1) + 1) * (4 * (c + 1) + 2) := rfl
    have h6 : (d : ℝ) ^ 5 ≤ (d : ℝ) ^ 6 := pow_le_pow_right₀ hd1 (by norm_num)
    have h7 : (0 : ℝ) ≤ (4 * (c + 1) + 2) * (d : ℝ) ^ 6 := by positivity
    calc 2 * (c + 1) * ((4 * (c + 1) + 2) * ((d : ℝ) ^ 2) ^ 2) * d =
        2 * (c + 1) * (4 * (c + 1) + 2) * (d : ℝ) ^ 5 := by ring
      _ ≤ 2 * (c + 1) * (4 * (c + 1) + 2) * (d : ℝ) ^ 6 := by gcongr
      _ ≤ _ := by rw [h5]; nlinarith

/-- `⟨A, B⟩` is at most `δd²`. -/
lemma event_A_B : (pairLaw ν d) {z | δ * (d : ℝ) ^ 2 ≤ |fip (mat z.1) (mat z.2)|} ≤
    nullBound ν d δ := by
  have := hν.prob
  obtain ⟨hc, hd1⟩ := const_facts (ν := ν) hd
  obtain ⟨⟨h1, h2⟩, -⟩ := norm_moments (P := Fin d × Fin d) hν
  set c := ∫ t, t ^ 4 ∂ν
  refine (prob_le (F := fun x y => fip (mat x) (mat y)) (g := fun x => ∑ p, x p ^ 2) ?_ h1
    (fun x => ?_) h2.le (by positivity)).trans (le_nullBound hd hδ (by positivity) ?_)
  · simp only [fip, mat]; fun_prop
  · simp_rw [fip_linear]
    have h3 := linear_form hν x
    exact ⟨h3.1, h3.2.le⟩
  · have h5 : nullConst ν = (2 * (c + 1) + 1) * (4 * (c + 1) + 2) := rfl
    have h4 : ((Fintype.card (Fin d × Fin d) : ℕ) : ℝ) = (d : ℝ) ^ 2 := by simp [sq]
    have h6 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
    have h7 : (0 : ℝ) ≤ (d : ℝ) ^ 4 := by positivity
    rw [h4, h5]
    have h8 : 1 ≤ (2 * (c + 1) + 1) * (4 * (c + 1) + 2) := by nlinarith
    nlinarith

/-- A linear form in `B` with coefficients of size `‖A‖²` is at most `δ d^{5/2}`. -/
lemma event_linear {T : (Fin d × Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hT : ∀ x, fip (T x) (T x) ≤ fip (mat x) (mat x) ^ 2)
    (hm : Measurable fun z : (Fin d × Fin d → ℝ) × (Fin d × Fin d → ℝ) => fip (T z.1) (mat z.2)) :
    (pairLaw ν d) {z | δ * ((d : ℝ) ^ 2 * √d) ≤ |fip (T z.1) (mat z.2)|} ≤ nullBound ν d δ := by
  have := hν.prob
  obtain ⟨hc, hd1⟩ := const_facts (ν := ν) hd
  obtain ⟨-, h1, h2⟩ := norm_moments (P := Fin d × Fin d) hν
  set c := ∫ t, t ^ 4 ∂ν
  refine (prob_le (F := fun x y => fip (T x) (mat y)) (g := fun x => (∑ p, x p ^ 2) ^ 2) hm h1
    (fun x => ?_) h2 (by positivity)).trans (le_nullBound hd hδ (by positivity) ?_)
  · simp_rw [fip_linear]
    have h3 := linear_form hν fun p : Fin d × Fin d => T x p.1 p.2
    refine ⟨h3.1, h3.2.le.trans ?_⟩
    have h4 := hT x
    rw [fip_self] at h4
    simpa only [fip, ← sq, ← Fintype.sum_prod_type'] using h4
  · have h5 : nullConst ν = (2 * (c + 1) + 1) * (4 * (c + 1) + 2) := rfl
    have h4 : ((Fintype.card (Fin d × Fin d) : ℕ) : ℝ) = (d : ℝ) ^ 2 := by simp [sq]
    have h7 : (0 : ℝ) ≤ (4 * (c + 1) + 2) * (d : ℝ) ^ 5 := by positivity
    rw [h4, h5, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    nlinarith

end events

end ContextShadow
