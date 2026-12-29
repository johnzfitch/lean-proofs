/-
"Every Context Casts a Shadow", Proposition 8.3: moments of random matrices with independent
entries.

Preparation for the null baseline. The entries `x_p` are independent with a common distribution `ν`
that has mean zero, variance one and a finite fourth moment `c`. For fixed coefficients the linear
form `Σ m_p x_p` has second moment `Σ m_p²`, and the quadratic form `Σ M_{pq} x_p x_q` differs from
its mean `Σ M_{pp}` by a quantity of second moment at most `2(c+1) Σ M_{pq}²`. The traces of
products of two independent matrices are such forms in the entries of the second matrix once the
first is fixed, and Markov's inequality gives the probabilities that they are large.
-/
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ContextShadow

open MeasureTheory Finset Matrix

/-- A distribution with mean zero, variance one and a finite fourth moment. -/
structure Standardized (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  mean : ∫ t, t ∂ν = 0
  var : ∫ t, t ^ 2 ∂ν = 1
  fourth : Integrable (fun t => t ^ 4) ν

variable {ν : Measure ℝ} {P : Type*} [Fintype P]

/-- The distribution of a family of independent entries. -/
noncomputable abbrev iidLaw (ν : Measure ℝ) (P : Type*) [Fintype P] : Measure (P → ℝ) :=
  Measure.pi fun _ => ν

section moments

variable (hν : Standardized ν)
include hν

lemma Standardized.integrable_pow {n : ℕ} (hn : n ≤ 4) : Integrable (fun t => t ^ n) ν := by
  have := hν.prob
  refine ((integrable_const (1 : ℝ)).add hν.fourth).mono' (by fun_prop) (.of_forall fun t => ?_)
  have h1 : |t| ^ 4 = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, abs_pow, Pi.add_apply, ← h1]
  rcases le_total |t| 1 with h | h
  · exact (pow_le_one₀ (abs_nonneg t) h).trans (by simp)
  · exact (pow_le_pow_right₀ h hn).trans (by simp)

/-- The product of entries with exponents at most `4`. -/
lemma integral_monomial (n : P → ℕ) (hn : ∀ i, n i ≤ 4) :
    Integrable (fun x : P → ℝ => ∏ i, x i ^ n i) (iidLaw ν P) ∧
      ∫ x, ∏ i, x i ^ n i ∂(iidLaw ν P) = ∏ i, ∫ t, t ^ n i ∂ν := by
  have := hν.prob
  exact ⟨Integrable.fintype_prod (f := fun i t => t ^ n i) fun i => hν.integrable_pow (hn i),
    integral_fintype_prod_eq_prod (fun i t => t ^ n i)⟩

variable [DecidableEq P]

omit hν in
lemma prod_single (x : P → ℝ) (p : P) : ∏ i, x i ^ (if i = p then 1 else 0) = x p := by
  simp [pow_ite]

lemma moment_four (p q r s : P) : Integrable (fun x => x p * x q * (x r * x s)) (iidLaw ν P) ∧
    |∫ x, x p * x q * (x r * x s) ∂(iidLaw ν P) - (if p = q then 1 else 0) * if r = s then 1 else 0|
      ≤ (∫ t, t ^ 4 ∂ν + 1) *
        ((if p = r ∧ q = s then 1 else 0) + if p = s ∧ q = r then 1 else 0) := by
  have := hν.prob
  set n : P → ℕ := fun i => (if i = p then 1 else 0) + (if i = q then 1 else 0) +
    ((if i = r then 1 else 0) + if i = s then 1 else 0) with hn
  have h1 : ∀ x : P → ℝ, x p * x q * (x r * x s) = ∏ i, x i ^ n i := fun x => by
    simp only [hn, pow_add, prod_mul_distrib, prod_single]
  have h2 : ∀ i, n i ≤ 4 := fun i => by
    simp only [hn]; split_ifs <;> norm_num
  have h3 := integral_monomial hν n h2
  simp_rw [h1]
  refine ⟨h3.1, ?_⟩
  rw [h3.2]
  have hc : 0 ≤ ∫ t, t ^ 4 ∂ν := integral_nonneg fun t => by positivity
  have hzero : ∀ i, n i = 1 → ∏ i, ∫ t, t ^ n i ∂ν = 0 := fun i hi =>
    prod_eq_zero (mem_univ i) (by rw [hi]; simpa using hν.mean)
  have hone : (∀ i, n i = 0 ∨ n i = 2) → ∏ i, ∫ t, t ^ n i ∂ν = 1 := fun h =>
    prod_eq_one fun i _ => by
      rcases h i with h | h
      · simp [h]
      · rw [h, hν.var]
  by_cases hpq : p = q
  · subst hpq
    by_cases hrs : r = s
    · subst hrs
      by_cases hpr : p = r
      · subst hpr
        have h4 : ∏ i, ∫ t, t ^ n i ∂ν = ∫ t, t ^ 4 ∂ν := by
          rw [prod_eq_single p (fun i _ hi => by simp [hn, hi]) (by simp)]
          simp [hn]
        rw [h4]
        simp only [ite_true, and_self]
        rw [abs_le]
        constructor <;> linarith
      · rw [hone fun i => ?_]
        · simp [hpr]
        · by_cases h5 : i = p
          · subst h5; simp [hn, hpr]
          · by_cases h6 : i = r
            · subst h6; simp [hn, h5]
            · simp [hn, h5, h6]
    · have h4 : ∏ i, ∫ t, t ^ n i ∂ν = 0 := by
        by_cases hpr : p = r
        · subst hpr
          exact hzero s (by simp [hn, Ne.symm hrs])
        · exact hzero r (by simp [hn, Ne.symm hpr, hrs])
      rw [h4]
      simp only [hrs, ite_false, mul_zero, sub_zero, abs_zero]
      positivity
  · simp only [hpq, ite_false, zero_mul, sub_zero]
    by_cases ha : p = r ∧ q = s
    · obtain ⟨rfl, rfl⟩ := ha
      rw [hone fun i => ?_]
      · simp only [and_self, ite_true, abs_one]
        split_ifs <;> linarith
      · by_cases h5 : i = p
        · subst h5; simp [hn, hpq]
        · by_cases h6 : i = q
          · subst h6; simp [hn, h5]
          · simp [hn, h5, h6]
    · by_cases hb : p = s ∧ q = r
      · obtain ⟨rfl, rfl⟩ := hb
        rw [hone fun i => ?_]
        · simp only [and_self, ite_true, abs_one]
          split_ifs
          linarith
        · by_cases h5 : i = p
          · subst h5; simp [hn, hpq]
          · by_cases h6 : i = q
            · subst h6; simp [hn, h5]
            · simp [hn, h5, h6]
      · have h4 : ∏ i, ∫ t, t ^ n i ∂ν = 0 := by
          by_cases hpr : p = r
          · have h5 : q ≠ s := fun h => ha ⟨hpr, h⟩
            have h6 : q ≠ r := fun h => hpq (hpr.trans h.symm)
            exact hzero q (by simp [hn, Ne.symm hpq, h5, h6])
          · by_cases hps : p = s
            · have h5 : q ≠ r := fun h => hb ⟨hps, h⟩
              have h6 : q ≠ s := fun h => hpq (hps.trans h.symm)
              exact hzero q (by simp [hn, Ne.symm hpq, h5, h6])
            · exact hzero p (by simp [hn, hpq, hpr, hps])
        rw [h4, abs_zero]
        positivity

lemma moment_two (p q : P) : Integrable (fun x => x p * x q) (iidLaw ν P) ∧
    ∫ x, x p * x q ∂(iidLaw ν P) = if p = q then 1 else 0 := by
  have := hν.prob
  set n : P → ℕ := fun i => (if i = p then 1 else 0) + (if i = q then 1 else 0) with hn
  have h1 : ∀ x : P → ℝ, x p * x q = ∏ i, x i ^ n i := fun x => by
    simp only [hn, pow_add, prod_mul_distrib, prod_single]
  have h2 : ∀ i, n i ≤ 4 := fun i => by
    simp only [hn]; split_ifs <;> norm_num
  have h3 := integral_monomial hν n h2
  simp_rw [h1]
  refine ⟨h3.1, ?_⟩
  rw [h3.2]
  by_cases hpq : p = q
  · subst hpq
    rw [prod_eq_single p (fun i _ hi => by simp [hn, hi]) (by simp)]
    simp [hn, hν.var]
  · rw [prod_eq_zero (mem_univ p) (by simpa [hn, hpq] using hν.mean), ite_eq_right hpq]

omit [DecidableEq P] in
/-- The second moment of a linear form. -/
theorem linear_form (m : P → ℝ) :
    Integrable (fun x => (∑ p, m p * x p) ^ 2) (iidLaw ν P) ∧
      ∫ x, (∑ p, m p * x p) ^ 2 ∂(iidLaw ν P) = ∑ p, m p ^ 2 := by
  classical
  have h1 : ∀ x : P → ℝ, (∑ p, m p * x p) ^ 2 = ∑ p, ∑ q, m p * m q * (x p * x q) := fun x => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have h2 : ∀ p q, Integrable (fun x => m p * m q * (x p * x q)) (iidLaw ν P) := fun p q =>
    (moment_two hν p q).1.const_mul _
  simp_rw [h1]
  refine ⟨integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => h2 p q, ?_⟩
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => h2 p q]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => h2 p q]
  simp [integral_const_mul, (moment_two hν p _).2, sq]

omit [DecidableEq P] in
/-- The second moment of a quadratic form about its mean. -/
theorem quadratic_form (M : P → P → ℝ) :
    Integrable (fun x => (∑ p, ∑ q, M p q * (x p * x q) - ∑ p, M p p) ^ 2) (iidLaw ν P) ∧
      ∫ x, (∑ p, ∑ q, M p q * (x p * x q) - ∑ p, M p p) ^ 2 ∂(iidLaw ν P) ≤
        2 * (∫ t, t ^ 4 ∂ν + 1) * ∑ p, ∑ q, M p q ^ 2 := by
  classical
  have := hν.prob
  set c := ∫ t, t ^ 4 ∂ν + 1 with hc
  have hc0 : 0 ≤ c := add_nonneg (integral_nonneg fun t => by positivity) zero_le_one
  let δ : P × P → ℝ := fun u => if u.1 = u.2 then 1 else 0
  let z : P × P → (P → ℝ) → ℝ := fun u x => x u.1 * x u.2 - δ u
  let m : P × P → ℝ := fun u => M u.1 u.2
  have h1 : ∀ x : P → ℝ, (∑ p, ∑ q, M p q * (x p * x q) - ∑ p, M p p) ^ 2 =
      ∑ u, ∑ v, m u * m v * (z u x * z v x) := fun x => by
    have h2 : ∑ p, ∑ q, M p q * (x p * x q) - ∑ p, M p p = ∑ u, m u * z u x := by
      simp only [Fintype.sum_prod_type, m, z, δ, mul_sub, sum_sub_distrib]
      simp
    rw [h2, sq, sum_mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have h2 : ∀ u v, Integrable (fun x => z u x * z v x) (iidLaw ν P) ∧
      |∫ x, z u x * z v x ∂(iidLaw ν P)| ≤
        c * ((if v = u then 1 else 0) + if v = u.swap then 1 else 0) := by
    rintro ⟨p, q⟩ ⟨r, s⟩
    obtain ⟨h3, h4⟩ := moment_four hν p q r s
    obtain ⟨h5, h6⟩ := moment_two hν p q
    obtain ⟨h7, h8⟩ := moment_two hν r s
    have h9 : ∀ x : P → ℝ, z (p, q) x * z (r, s) x = x p * x q * (x r * x s) -
        δ (r, s) * (x p * x q) - (δ (p, q) * (x r * x s) - δ (p, q) * δ (r, s)) := fun x => by
      simp only [z]; ring
    simp_rw [h9]
    have i1 := h3.sub (h5.const_mul (δ (r, s)))
    have i2 := (h7.const_mul (δ (p, q))).sub (integrable_const (δ (p, q) * δ (r, s)))
    refine ⟨i1.sub i2, ?_⟩
    have h10 : ∫ x, x p * x q * (x r * x s) - δ (r, s) * (x p * x q) -
        (δ (p, q) * (x r * x s) - δ (p, q) * δ (r, s)) ∂(iidLaw ν P) =
        ∫ x, x p * x q * (x r * x s) ∂(iidLaw ν P) - δ (p, q) * δ (r, s) := by
      have e1 := integral_sub i1 i2
      have e2 := integral_sub h3 (h5.const_mul (δ (r, s)))
      have e3 := integral_sub (h7.const_mul (δ (p, q)))
        (integrable_const (μ := iidLaw ν P) (δ (p, q) * δ (r, s)))
      simp only [Pi.sub_apply] at e1 e2 e3
      rw [e1, e2, e3, integral_const_mul, integral_const_mul, h6, h8, integral_const,
        probReal_univ, one_smul]
      simp only [δ]
      ring
    rw [h10]
    refine h4.trans (le_of_eq ?_)
    simp only [Prod.mk.injEq, Prod.swap_prod_mk, eq_comm]
    congr 3
    simp only [and_comm]
  have h3 : ∀ u v, Integrable (fun x => m u * m v * (z u x * z v x)) (iidLaw ν P) := fun u v =>
    (h2 u v).1.const_mul _
  simp_rw [h1]
  refine ⟨integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => h3 u v, ?_⟩
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => h3 u v]
  simp_rw [integral_finsetSum _ fun v _ => h3 _ v, integral_const_mul]
  have h4 : ∀ u v, m u * m v * ∫ x, z u x * z v x ∂(iidLaw ν P) ≤
      c * ((if v = u then |m u| * |m v| else 0) + if v = u.swap then |m u| * |m v| else 0) :=
    fun u v => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_left (h2 u v).2 (by positivity)).trans (le_of_eq ?_)
      split_ifs <;> ring
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ => h4 u v).trans ?_
  have h5 : ∀ u, ∑ v, c * ((if v = u then |m u| * |m v| else 0) +
      if v = u.swap then |m u| * |m v| else 0) = c * (|m u| * |m u| + |m u| * |m u.swap|) :=
    fun u => by rw [← mul_sum, sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp
  simp_rw [h5]
  have h6 : ∑ u : P × P, m u.swap ^ 2 = ∑ u, m u ^ 2 :=
    (Equiv.prodComm P P).sum_comp fun u => m u ^ 2
  have h7 : ∀ u, |m u| * |m u| + |m u| * |m u.swap| ≤ 3 / 2 * m u ^ 2 + 1 / 2 * m u.swap ^ 2 :=
    fun u => by nlinarith [sq_nonneg (|m u| - |m u.swap|), sq_abs (m u), sq_abs (m u.swap)]
  calc ∑ u, c * (|m u| * |m u| + |m u| * |m u.swap|)
      ≤ ∑ u, c * (3 / 2 * m u ^ 2 + 1 / 2 * m u.swap ^ 2) :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h7 u) hc0
    _ = 2 * c * ∑ u, m u ^ 2 := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, h6]; ring
    _ = _ := by rw [Fintype.sum_prod_type]

omit [DecidableEq P] in
/-- The square norm of the entries: `E ‖x‖² = n` and `E ‖x‖⁴ ≤ (4(c+1) + 2) n²`. -/
theorem norm_moments :
    (Integrable (fun x : P → ℝ => ∑ p, x p ^ 2) (iidLaw ν P) ∧
      ∫ x : P → ℝ, ∑ p, x p ^ 2 ∂(iidLaw ν P) = Fintype.card P) ∧
    Integrable (fun x : P → ℝ => (∑ p, x p ^ 2) ^ 2) (iidLaw ν P) ∧
      ∫ x : P → ℝ, (∑ p, x p ^ 2) ^ 2 ∂(iidLaw ν P) ≤
        (4 * (∫ t, t ^ 4 ∂ν + 1) + 2) * (Fintype.card P : ℝ) ^ 2 := by
  classical
  have := hν.prob
  set c := ∫ t, t ^ 4 ∂ν + 1 with hc
  have hc0 : 0 ≤ c := add_nonneg (integral_nonneg fun t => by positivity) zero_le_one
  have h1 : ∀ p : P, Integrable (fun x : P → ℝ => x p ^ 2) (iidLaw ν P) := fun p => by
    simpa [sq] using (moment_two hν p p).1
  have h2 : ∫ x : P → ℝ, ∑ p, x p ^ 2 ∂(iidLaw ν P) = Fintype.card P := by
    rw [integral_finsetSum _ fun p _ => h1 p]
    have h3 : ∀ p : P, ∫ x : P → ℝ, x p ^ 2 ∂(iidLaw ν P) = 1 := fun p => by
      simpa [sq] using (moment_two hν p p).2
    simp [h3]
  have i1 : Integrable (fun x : P → ℝ => ∑ p, x p ^ 2) (iidLaw ν P) :=
    integrable_finsetSum _ fun p _ => h1 p
  refine ⟨⟨i1, h2⟩, ?_⟩
  let M : P → P → ℝ := fun p q => if p = q then 1 else 0
  obtain ⟨h4, h5⟩ := quadratic_form (P := P) hν M
  have h6 : ∀ x : P → ℝ, ∑ p, ∑ q, M p q * (x p * x q) - ∑ p : P, M p p =
      ∑ p, x p ^ 2 - Fintype.card P := fun x => by
    simp [sq, M]
  have h7 : ∑ p : P, ∑ q : P, M p q ^ 2 = Fintype.card P := by
    simp [M]
  simp_rw [h6] at h4 h5
  rw [h7] at h5
  set N : ℝ := ((Fintype.card P : ℕ) : ℝ) with hN
  have i2 : Integrable (fun x : P → ℝ => (∑ p, x p ^ 2 - N) ^ 2 + (2 * N * ∑ p, x p ^ 2 - N ^ 2))
      (iidLaw ν P) := h4.add ((i1.const_mul _).sub (integrable_const _))
  have h8 : ∀ x : P → ℝ, (∑ p, x p ^ 2) ^ 2 =
      (∑ p, x p ^ 2 - N) ^ 2 + (2 * N * ∑ p, x p ^ 2 - N ^ 2) := fun x => by ring
  simp_rw [h8]
  refine ⟨i2, ?_⟩
  have e1 := integral_add h4 ((i1.const_mul (2 * N)).sub (integrable_const (N ^ 2)))
  have e2 := integral_sub (i1.const_mul (2 * N)) (integrable_const (μ := iidLaw ν P) (N ^ 2))
  simp only [Pi.sub_apply] at e1 e2
  rw [e1, e2, integral_const_mul, h2, integral_const, probReal_univ, one_smul]
  have h9 : N ≤ N ^ 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card P) with h | h
    · simp [hN, h]
    · have : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast h
      nlinarith
  have h10 : 0 ≤ N := Nat.cast_nonneg _
  have h11 := mul_le_mul_of_nonneg_left h9 hc0
  nlinarith [mul_nonneg hc0 (sq_nonneg N)]

end moments

end ContextShadow
