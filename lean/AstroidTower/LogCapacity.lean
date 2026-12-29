/-
"The Astroid Tower", Proposition 5.2 for the logarithmic capacity itself: the capacity of the
`ν`-cusped hypocycloid is `(ν-1)/ν`, that of the astroid `3/4`. The capacity of a compact set `K` is
the supremum of `exp ∬ log |z - w| dμ(z) dμ(w)` over the probability measures `μ` on `K`.

The paper reads the capacity off the exterior map. Here the lower bound comes from the image of the
uniform measure of the unit circle under `w_ν`. For `|y| = 1` the polynomial
`z^{ν-1}(w_ν(z) - w_ν(y))` has the leading coefficient `(ν-1)/ν` and no root outside the unit disc,
because `w_ν` is univalent there; by Jensen's formula the mean of its logarithm over the circle is
`log ((ν-1)/ν)`. For the upper bound take `n` independent points with the distribution `μ`. The sum
of the logarithms of their distances is `log |V|` for the Vandermonde determinant `V`, and
`|V| ≤ n! ∏_{k<n} max_K |p_k|` for monic polynomials `p_k` of degree `k`. With the polynomials of
`Capacity.lean` and `n → ∞` this gives the energy at most `log ((ν-1)/ν)`.
-/
import AstroidTower.Capacity
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Probability.Independence.Basic

namespace AstroidTower

open Complex Filter Topology Set MeasureTheory
open scoped Real

/-- The energy integral `∬ log |z - w| dμ(z) dμ(w)`. -/
noncomputable def logEnergy (μ : Measure ℂ) : ℝ := ∫ q : ℂ × ℂ, Real.log ‖q.1 - q.2‖ ∂μ.prod μ

/-- The measures that enter the logarithmic capacity of `K`: the probability measures on `K` for
which `∬ log |z - w| dμ dμ` is finite. Such a measure has no atoms; this is a separate clause here,
because `Real.log 0 = 0` in Mathlib. -/
structure FiniteEnergy (K : Set ℂ) (μ : Measure ℂ) : Prop where
  prob : IsProbabilityMeasure μ
  compl : μ Kᶜ = 0
  singleton : ∀ z, μ {z} = 0
  integrable : Integrable (fun q : ℂ × ℂ => Real.log ‖q.1 - q.2‖) (μ.prod μ)

/-- The logarithmic capacity of `K`: the supremum of `exp ∬ log |z - w| dμ(z) dμ(w)` over the
probability measures on `K`. Measures with the energy `-∞` contribute `0`, so they are left out. -/
noncomputable def logCapacity (K : Set ℂ) : ℝ :=
  sSup {x | ∃ μ, FiniteEnergy K μ ∧ x = Real.exp (logEnergy μ)}

/-! ### The upper bound -/

lemma norm_vandermonde_le {n : ℕ} {p : ℕ → Polynomial ℂ} (hp : ∀ k, (p k).Monic)
    (hd : ∀ k, (p k).natDegree = k) {M : ℕ → ℝ} {v : Fin n → ℂ}
    (hb : ∀ k i, ‖(p k).eval (v i)‖ ≤ M k) :
    ‖(Matrix.vandermonde v).det‖ ≤ n.factorial * ∏ k ∈ Finset.range n, M k := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v (fun k : Fin n => p k)
    (fun k => hd k) fun k => hp k, Matrix.det_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (∏ k ∈ Finset.range n, M k)
    fun σ _ => ?_).trans ?_)
  · rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod, ← Fin.prod_univ_eq_prod_range]
    have : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [this, one_mul]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
    rw [Matrix.of_apply]; exact hb _ _
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma sum_card_Ioi (n : ℕ) : (∑ i : Fin n, ((Finset.Ioi i).card : ℝ)) = n * (n - 1) / 2 := by
  have h : ∀ i : Fin n, ((Finset.Ioi i).card : ℝ) = n - 1 - (i : ℕ) := fun i => by
    rw [Fin.card_Ioi, Nat.sub_sub, Nat.cast_sub (by have := i.2; omega)]
    push_cast; ring
  rw [Finset.sum_congr rfl fun i _ => h i, Fin.sum_univ_eq_sum_range (fun i => (n : ℝ) - 1 - i) n,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have := Finset.sum_range_id_mul_two n
  have h2 : (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = n * (n - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [← Nat.cast_sum, show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub hn, Nat.cast_one]]
      exact_mod_cast this
  linarith

/-- The mean of `∑ log |z_i - z_j|` over `n` independent points is `n(n-1)/2` times the energy, and
it is at most the logarithm of a bound for the Vandermonde determinant. -/
lemma energy_le_of_bound {K : Set ℂ} {μ : Measure ℂ} (h : FiniteEnergy K μ) {p : ℕ → Polynomial ℂ}
    (hp : ∀ k, (p k).Monic) (hd : ∀ k, (p k).natDegree = k) {M : ℕ → ℝ}
    (hb : ∀ k, ∀ z ∈ K, ‖(p k).eval z‖ ≤ M k) (n : ℕ) :
    n * (n - 1) / 2 * logEnergy μ ≤ Real.log (n.factorial * ∏ k ∈ Finset.range n, M k) := by
  have := h.prob
  set P : Measure (Fin n → ℂ) := Measure.pi fun _ => μ with hP
  have hmap : ∀ i j : Fin n, i ≠ j → P.map (fun v => (v j, v i)) = μ.prod μ := by
    intro i j hij
    have h1 := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => id)
      fun _ => aemeasurable_id).indepFun hij.symm
    have h2 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply j).aemeasurable (measurable_pi_apply i).aemeasurable).1 h1
    have e : ∀ i : Fin n, P.map (fun v => v i) = μ := fun i =>
      (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq
    exact h2.trans (by rw [e, e])
  have hmeas : ∀ i j : Fin n, Measurable fun v : Fin n → ℂ => (v j, v i) := fun i j =>
    (measurable_pi_apply j).prodMk (measurable_pi_apply i)
  have hint : ∀ i j : Fin n, i ≠ j → Integrable (fun v => Real.log ‖v j - v i‖) P := by
    intro i j hij
    have h1 := h.integrable
    rw [← hmap i j hij] at h1
    exact h1.comp_measurable (hmeas i j)
  have hval : ∀ i j : Fin n, i ≠ j → ∫ v, Real.log ‖v j - v i‖ ∂P = logEnergy μ := by
    intro i j hij
    rw [logEnergy, ← hmap i j hij, integral_map (hmeas i j).aemeasurable]
    rw [hmap i j hij]; exact h.integrable.aestronglyMeasurable
  have hdiag : ∀ᵐ v ∂P, ∀ i j : Fin n, i ≠ j → v j - v i ≠ 0 := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun v h => absurd hij h
    have h1 : ∀ᵐ q ∂μ.prod μ, q.1 - q.2 ≠ 0 := by
      have hm : MeasurableSet {q : ℂ × ℂ | ¬ q.1 - q.2 ≠ 0} := by
        have : IsClosed {q : ℂ × ℂ | q.1 - q.2 = 0} := isClosed_eq (by fun_prop) (by fun_prop)
        simpa only [not_not] using this.measurableSet
      rw [ae_iff, Measure.measure_prod_null hm]
      refine Eventually.of_forall fun z => ?_
      have : Prod.mk z ⁻¹' {q : ℂ × ℂ | ¬ q.1 - q.2 ≠ 0} = {z} := by
        ext w; simp [sub_eq_zero, eq_comm]
      change μ (Prod.mk z ⁻¹' _) = 0
      rw [this, h.singleton]
    rw [← hmap i j hij] at h1
    exact (ae_of_ae_map (hmeas i j).aemeasurable h1).mono fun v hv _ => hv
  have hK : ∀ᵐ v ∂P, ∀ i : Fin n, v i ∈ K := by
    refine ae_all_iff.2 fun i => ?_
    have h1 : ∀ᵐ z ∂μ, z ∈ K := h.compl
    rw [← (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq] at h1
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h1
  have hle : ∀ᵐ v ∂P, ∑ i, ∑ j ∈ Finset.Ioi i, Real.log ‖v j - v i‖ ≤
      Real.log (n.factorial * ∏ k ∈ Finset.range n, M k) := by
    filter_upwards [hdiag, hK] with v h1 h2
    have h3 : ∀ i, ∀ j ∈ Finset.Ioi i, ‖v j - v i‖ ≠ 0 := fun i j hj =>
      norm_ne_zero_iff.2 (h1 i j (Finset.mem_Ioi.1 hj).ne)
    have h4 : ∑ i, ∑ j ∈ Finset.Ioi i, Real.log ‖v j - v i‖ =
        Real.log ‖(Matrix.vandermonde v).det‖ := by
      rw [Matrix.det_vandermonde, norm_prod, Real.log_prod fun i _ => by
        rw [norm_prod]; exact Finset.prod_ne_zero_iff.2 (h3 i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_prod, Real.log_prod (h3 i)]
    rw [h4]
    refine Real.log_le_log (norm_pos_iff.2 ?_) (norm_vandermonde_le hp hd fun k i => hb k _ (h2 i))
    rw [Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
      norm_ne_zero_iff.1 (h3 i j hj)
  have hI : ∀ i : Fin n, Integrable (fun v => ∑ j ∈ Finset.Ioi i, Real.log ‖v j - v i‖) P :=
    fun i => integrable_finsetSum _ fun j hj => hint i j (Finset.mem_Ioi.1 hj).ne
  have h5 := integral_mono_ae (integrable_finsetSum _ fun i _ => hI i) (integrable_const _) hle
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun i _ => hI i] at h5
  refine le_trans (le_of_eq ?_) h5
  rw [← sum_card_Ioi, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j hj => hint i j (Finset.mem_Ioi.1 hj).ne,
    Finset.sum_congr rfl fun j hj => hval i j (Finset.mem_Ioi.1 hj).ne, Finset.sum_const,
    nsmul_eq_mul]

/-- The energy of a measure on the `ν`-cusped hypocycloid is at most `log ((ν-1)/ν)`. -/
lemma energy_le {ν : ℕ} (hν : 2 ≤ ν) {μ : Measure ℂ} (h : FiniteEnergy (hypocycloid ν) μ) :
    logEnergy μ ≤ Real.log (((ν : ℝ) - 1) / ν) := by
  have h2 : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  set c : ℝ := ((ν : ℝ) - 1) / ν with hc
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  choose p hp hd hb using upper_bound hν
  have key : ∀ n : ℕ, 2 ≤ n →
      logEnergy μ ≤ Real.log c + 2 * (1 + ν) * (Real.log n ^ 1 / (1 * n + -1)) := by
    intro n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := energy_le_of_bound h hp hd hb n
    have h3 : Real.log (n.factorial * ∏ k ∈ Finset.range n, (c ^ k * ((k : ℝ) + 1) ^ ν)) =
        (1 + ν) * Real.log n.factorial + n * (n - 1) / 2 * Real.log c := by
      have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      rw [Real.log_mul hf (Finset.prod_ne_zero_iff.2 fun k _ => by positivity),
        Real.log_prod fun k _ => by positivity]
      have : ∀ k ∈ Finset.range n, Real.log (c ^ k * ((k : ℝ) + 1) ^ ν) =
          k * Real.log c + ν * Real.log (k + 1) := fun k _ => by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Real.sum_log_add_one_eq_log_factorial]
      have h4 : (∑ i ∈ Finset.range n, (i : ℝ)) = n * (n - 1) / 2 := by
        have := Finset.sum_range_id_mul_two n
        have h5 : (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = n * (n - 1) := by
          rw [← Nat.cast_sum, show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega), Nat.cast_one]]
          exact_mod_cast this
        linarith
      rw [h4]; ring
    have h4 : Real.log n.factorial ≤ n * Real.log n := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast n.factorial_pos)
        (by exact_mod_cast Nat.factorial_le_pow n)
    rw [h3] at h1
    have h5 : n * ((n - 1) / 2 * (logEnergy μ - Real.log c)) ≤ n * ((1 + ν) * Real.log n) := by
      nlinarith
    have h6 := le_of_mul_le_mul_left h5 (by linarith)
    rw [pow_one, one_mul, ← sub_eq_add_neg, ← sub_le_iff_le_add', ← mul_div_assoc,
      le_div_iff₀ (by linarith)]
    linarith
  have h1 : Tendsto (fun n : ℕ => Real.log c + 2 * (1 + ν) * (Real.log n ^ 1 / (1 * n + -1))) atTop
      (𝓝 (Real.log c + 2 * (1 + ν) * 0)) :=
    (((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).const_mul _).const_add _
  rw [mul_zero, add_zero] at h1
  exact ge_of_tendsto h1 ((eventually_ge_atTop 2).mono key)


/-! ### The lower bound -/

lemma laurent_exterior {ν : ℕ} (hν : 2 ≤ ν) {z y : ℂ} (hz : 1 < ‖z‖) (hy : ‖y‖ = 1) :
    laurent ν z ≠ laurent ν y := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  intro h
  have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; linarith
  have hy0 : y ≠ 0 := by rintro rfl; rw [norm_zero] at hy; linarith
  have hzi : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hyi : ‖y⁻¹‖ = 1 := by rw [norm_inv, hy, inv_one]
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [← inv_inv z, ← inv_inv y, laurent_inv (inv_ne_zero hz0), laurent_inv (inv_ne_zero hy0),
    div_eq_div_iff (mul_ne_zero hm (inv_ne_zero hz0)) (mul_ne_zero hm (inv_ne_zero hy0))] at h
  have h1 : z⁻¹ = y⁻¹ := eq_of_two_mode (m := m) (by omega) hzi.le hyi.le
    (by rw [norm_mul, hyi, mul_one]; exact hzi) (mul_left_cancel₀ hm (by
      linear_combination -h))
  rw [h1, hyi] at hzi
  exact lt_irrefl _ hzi

/-- The potential of the uniform measure of the circle, carried over to the hypocycloid by `w_ν`, is
constant on the hypocycloid. -/
lemma circleAverage_log_laurent {ν : ℕ} (hν : 2 ≤ ν) {y : ℂ} (hy : ‖y‖ = 1) :
    CircleIntegrable (fun z => Real.log ‖laurent ν z - laurent ν y‖) 0 1 ∧
      Real.circleAverage (fun z => Real.log ‖laurent ν z - laurent ν y‖) 0 1 =
        Real.log (((ν : ℝ) - 1) / ν) := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  have hm1 : m ≠ 0 := by omega
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm1
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  set b := laurent (m + 1) y with hb
  set Q : Polynomial ℂ := Polynomial.C ((m : ℂ) / (m + 1)) * Polynomial.X ^ (m + 1) +
    (Polynomial.C (-b) * Polynomial.X ^ m + Polynomial.C (1 / ((m : ℂ) + 1))) with hQ
  have hQe : ∀ z ≠ 0, Q.eval z = z ^ m * (laurent (m + 1) z - b) := by
    intro z hz
    have h : (1 - ((m + 1 : ℕ) : ℤ)) = -(m : ℤ) := by push_cast; ring
    rw [hQ, laurent, h, zpow_neg, zpow_natCast]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    push_cast
    field_simp
    ring
  have hdeg : (Polynomial.C (-b) * Polynomial.X ^ m +
      Polynomial.C (1 / ((m : ℂ) + 1))).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_self m)
    · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos m)
  have hc : (m : ℂ) / (m + 1) ≠ 0 := div_ne_zero hmC hm
  have hlead : Q.leadingCoeff = (m : ℂ) / (m + 1) := by
    rw [hQ, Polynomial.leadingCoeff_add_of_degree_lt', Polynomial.leadingCoeff_C_mul_X_pow]
    rw [Polynomial.degree_C_mul_X_pow _ hc]; exact hdeg
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h, Polynomial.leadingCoeff_zero] at hlead; exact hc hlead.symm
  have hroots : ∀ z ∈ Q.roots, ‖z‖ ≤ 1 := by
    intro z hz
    have h1 : Q.eval z = 0 := (Polynomial.mem_roots hQ0).1 hz
    by_contra hz1
    have hz1 := not_le.1 hz1
    have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz1; linarith
    rw [hQe z hz0] at h1
    exact laurent_exterior hν hz1 hy
      (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hz0)))
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ‖laurent (m + 1) z - b‖ = ‖Q.eval z‖ := by
    intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; linarith
    rw [hQe z hz0, norm_mul, norm_pow, hz, one_pow, one_mul]
  have hS : Set.EqOn (fun z => Real.log ‖laurent (m + 1) z - b‖) (fun z => Real.log ‖Q.eval z‖)
      (Metric.sphere 0 |1|) := fun z hz => by
    rw [abs_one, mem_sphere_zero_iff_norm] at hz
    simp only [hcirc z hz]
  constructor
  · exact (circleIntegrable_congr hS).2 Q.intervalIntegrable_mahlerMeasure
  · rw [Real.circleAverage_congr_sphere hS, ← Polynomial.logMahlerMeasure_def,
      Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, hlead,
      Multiset.sum_eq_zero, add_zero]
    · congr 1
      rw [norm_div, Complex.norm_natCast, show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast]
      push_cast; ring
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      exact (Real.posLog_eq_zero_iff _).2 (by rw [abs_norm]; exact hroots z hz)

/-- The uniform probability measure on the interval `(0, 2π]`. -/
noncomputable def angleMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π))

instance : IsProbabilityMeasure angleMeasure := by
  constructor
  rw [angleMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

lemma integral_angleMeasure (f : ℂ → ℝ) :
    ∫ t, f (circleMap 0 1 t) ∂angleMeasure = Real.circleAverage f 0 1 := by
  rw [angleMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity)]

/-- The map `t ↦ w_ν(e^{it})` takes every value finitely often in a period. -/
lemma finite_level {ν : ℕ} (hν : 2 ≤ ν) (b : ℂ) :
    ((fun t => laurent ν (circleMap 0 1 t)) ⁻¹' {b} ∩ Ioc 0 (2 * π)).Finite := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  have hm1 : m ≠ 0 := by omega
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  set R : Polynomial ℂ := Polynomial.C (m : ℂ) * Polynomial.X ^ (m + 1) -
    Polynomial.C ((m + 1) * b) * Polynomial.X ^ m + 1 with hR
  have hR0 : R ≠ 0 := fun h => by
    have : R.eval 0 = 1 := by simp [hR, hm1]
    rw [h, Polynomial.eval_zero] at this
    exact zero_ne_one this
  have hfin : (circleMap 0 1 ⁻¹' (R.roots.toFinset : Set ℂ) ∩ Ioc 0 (2 * π)).Finite := by
    rw [inter_comm]
    refine Set.Finite.of_finite_image (f := circleMap 0 1)
      (R.roots.toFinset.finite_toSet.subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩; exact ht.2
    · refine (injOn_circleMap_of_abs_sub_le one_ne_zero (a := 0) (b := 2 * π) ?_).mono
        fun t ht => ?_
      · rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
      · rw [Set.uIoc_of_le (by positivity)]; exact ht.1
  refine hfin.subset fun t ht => ⟨?_, ht.2⟩
  have h1 : laurent (m + 1) (circleMap 0 1 t) = b := ht.1
  have hz : circleMap 0 1 t ≠ 0 := norm_ne_zero_iff.1 (by simp)
  rw [mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR0,
    Polynomial.IsRoot, hR, ← h1]
  set z := circleMap 0 1 t
  have h : (1 - ((m + 1 : ℕ) : ℤ)) = -(m : ℤ) := by push_cast; ring
  rw [laurent, h, zpow_neg, zpow_natCast]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  push_cast
  field_simp
  ring

/-- The image of the uniform measure of the circle has the energy `log ((ν-1)/ν)`. -/
lemma exists_energy {ν : ℕ} (hν : 2 ≤ ν) :
    ∃ μ, FiniteEnergy (hypocycloid ν) μ ∧ logEnergy μ = Real.log (((ν : ℝ) - 1) / ν) := by
  have hν0 : ν ≠ 0 := by omega
  have h2 : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  have hn : ∀ t : ℝ, ‖circleMap 0 1 t‖ = 1 := fun t => by simp
  have hcont : Continuous fun t : ℝ => laurent ν (circleMap 0 1 t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h0 : circleMap 0 1 t ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
    exact ((continuousAt_const.mul (continuous_circleMap 0 1).continuousAt).add
      ((continuousAt_zpow₀ _ _ (Or.inl h0)).comp
        (continuous_circleMap 0 1).continuousAt)).div_const _
  set W : ℝ → ℂ := fun t => laurent ν (circleMap 0 1 t) with hW
  set F : ℝ × ℝ → ℝ := fun q => Real.log ‖W q.1 - W q.2‖ with hF
  have hWm : Measurable W := hcont.measurable
  have hFm : Measurable F := Real.measurable_log.comp
    ((hWm.comp measurable_fst).sub (hWm.comp measurable_snd)).norm
  have hWn : ∀ t, ‖W t‖ ≤ 1 := fun t => by
    have hνr : (0 : ℝ) < ν := by linarith
    rw [hW]
    simp only [laurent]
    rw [norm_div, Complex.norm_natCast, div_le_one hνr]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_zpow, hn, one_zpow, mul_one,
      show (ν : ℂ) - 1 = (((ν : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    ring
  have hFle : ∀ q, F q ≤ Real.log 2 := by
    intro q
    by_cases h : ‖W q.1 - W q.2‖ = 0
    · simp only [hF]; rw [h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
    · refine Real.log_le_log ((norm_nonneg _).lt_of_ne' h) ((norm_sub_le _ _).trans ?_)
      linarith [hWn q.1, hWn q.2]
  have hsec : ∀ s, Integrable (fun t => F (s, t)) angleMeasure ∧
      ∫ t, F (s, t) ∂angleMeasure = Real.log (((ν : ℝ) - 1) / ν) := by
    intro s
    have h1 := circleAverage_log_laurent hν (hn s)
    have e : (fun t => F (s, t)) = fun t => (fun z => Real.log ‖laurent ν z -
        laurent ν (circleMap 0 1 s)‖) (circleMap 0 1 t) := by
      funext t; simp only [hF, hW]; rw [norm_sub_rev]
    rw [e]
    refine ⟨?_, (integral_angleMeasure _).trans h1.2⟩
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    have h3 := h1.1
    rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at h3
    exact h3
  have hFi : Integrable F (angleMeasure.prod angleMeasure) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s => (hsec s).1, ?_⟩
    refine Integrable.of_bound hFm.aestronglyMeasurable.norm.integral_prod_right'
      (2 * Real.log 2 - Real.log (((ν : ℝ) - 1) / ν)) (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun t => norm_nonneg _), ← (hsec s).2]
    have h1 : ∫ t, (2 * Real.log 2 - F (s, t)) ∂angleMeasure =
        2 * Real.log 2 - ∫ t, F (s, t) ∂angleMeasure := by
      rw [integral_sub (integrable_const _) (hsec s).1, integral_const, probReal_univ, one_smul]
    rw [← h1]
    refine integral_mono (hsec s).1.norm ((integrable_const _).sub (hsec s).1) fun t => ?_
    have h3 := hFle (s, t)
    have h4 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    simp only [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hprod : (angleMeasure.map W).prod (angleMeasure.map W) =
      (angleMeasure.prod angleMeasure).map (Prod.map W W) := Measure.map_prod_map _ _ hWm hWm
  have hG : Measurable fun q : ℂ × ℂ => Real.log ‖q.1 - q.2‖ :=
    Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm
  refine ⟨angleMeasure.map W,
    ⟨(Measure.isProbabilityMeasure_map_iff hWm.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩, ?_⟩
  · have h1 : W ⁻¹' (hypocycloid ν)ᶜ = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun t ht => ht ?_
      rw [← laurent_image hν0]
      exact ⟨_, by rw [mem_sphere_zero_iff_norm]; exact hn t, rfl⟩
    rw [Measure.map_apply hWm (isCompact_hypocycloid hν0).measurableSet.compl, h1, measure_empty]
  · intro z
    rw [Measure.map_apply hWm (measurableSet_singleton z), angleMeasure, Measure.smul_apply,
      Measure.restrict_apply (hWm (measurableSet_singleton z)), (finite_level hν z).measure_zero,
      smul_zero]
  · rw [hprod, integrable_map_measure hG.aestronglyMeasurable (hWm.prodMap hWm).aemeasurable]
    exact hFi
  · rw [logEnergy, hprod, integral_map (hWm.prodMap hWm).aemeasurable hG.aestronglyMeasurable]
    change ∫ q, F q ∂_ = _
    rw [integral_prod _ hFi, integral_congr_ae (Eventually.of_forall fun s => (hsec s).2),
      integral_const, probReal_univ, one_smul]

/-- **Proposition 5.2**, the capacity: the logarithmic capacity of the `ν`-cusped hypocycloid,
`ν ≥ 2`, is the leading coefficient `(ν-1)/ν` of the exterior map. -/
theorem logCapacity_hypocycloid {ν : ℕ} (hν : 2 ≤ ν) :
    logCapacity (hypocycloid ν) = ((ν : ℝ) - 1) / ν := by
  have h2 : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  have hc0 : 0 < ((ν : ℝ) - 1) / ν := div_pos (by linarith) (by linarith)
  obtain ⟨μ, hμ, he⟩ := exists_energy hν
  refine IsGreatest.csSup_eq ⟨⟨μ, hμ, by rw [he, Real.exp_log hc0]⟩, ?_⟩
  rintro x ⟨μ', hμ', rfl⟩
  rw [← Real.le_log_iff_exp_le hc0]
  exact energy_le hν hμ'

/-- For the hypocycloids the logarithmic capacity and Chebyshev's constant agree. -/
theorem logCapacity_eq_chebyshevConstant {ν : ℕ} (hν : 2 ≤ ν) :
    logCapacity (hypocycloid ν) = chebyshevConstant (hypocycloid ν) := by
  rw [logCapacity_hypocycloid hν, capacity_hypocycloid hν]

/-- **Proposition 5.2**: the logarithmic capacity of the astroid is `3/4`. -/
theorem logCapacity_astroid : logCapacity astroid = 3 / 4 := by
  rw [astroid_eq_hypocycloid, logCapacity_hypocycloid (by norm_num)]; norm_num

end AstroidTower
