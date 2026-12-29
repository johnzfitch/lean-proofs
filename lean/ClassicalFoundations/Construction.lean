/-
"Classical Foundations", Section 4: the statements that differ from those of the first paper.

* Theorem 4.1, the paragraph on sessions that are uniform in time.
* Corollary 4.4, the effect of a dilation on the quadratic form of the kernel operator on `(0, ∞)`.
* Theorem 4.6 for the vectors `w_j h_j`, with the normalized weights `w_j` and `y_0 = 0`.
* Theorem 4.8, divided by `|c_k|`.
* Proposition 4.11, the relative condition number of the trapezoidal sum if all `b_n ≥ 0`, and that
  a nonzero cusp form never has all `b_n ≥ 0`.
* Theorem 4.16 with matrices.

The other statements of the section are in the library `ContextShadow`.
-/
import ContextShadow.Convergence
import ContextShadow.Weights
import ContextShadow.Sessions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Hermitian

namespace ClassicalFoundations

open MeasureTheory ProbabilityTheory Set Filter Topology ContextShadow
open scoped MatrixGroups

/-! ### Theorem 4.1: sessions that are uniform in time -/

/-- **Theorem 4.1, the text of the proof on sessions uniform in time.** Let the recencies
`y_0, y_1, …` be independent, each with the normalized law of `dy/y` on `[ε, Y]`. With the weights
`y_j^p / Σ y_i^p` the sums `Σ_{j<n} w_j φ(y_j)` converge almost surely to
`∫ φ(y) y^{p-1} dy / ∫ y^{p-1} dy` over `[ε, Y]`. For the weights `p = 2 - k` of the theorem this is
the mean of `φ` for `y^{1-k} dy`. For `p = k - 1` it is the mean for the Petersson measure
`y^{k-2} dy`. The two exponents agree exactly for `k = 3/2` (`ContextShadow.weights_agree_iff`). -/
theorem uniform_time_weights {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ε Y : ℝ}
    (hε : 0 < ε) (hY : ε < Y)
    {y : ℕ → Ω → ℝ} (hmeas : ∀ j, Measurable (y j))
    (hindep : Pairwise fun i j => IndepFun (y i) (y j) P)
    (hlaw : ∀ j, P.map (y j) = petLaw 1 ε Y) (p : ℝ) {φ : ℝ → E} (hφ : Continuous φ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      (y j ω ^ p / ∑ i ∈ Finset.range n, y i ω ^ p) • φ (y j ω)) atTop
      (𝓝 ((∫ t in Ioc ε Y, t ^ (p - 1))⁻¹ • ∫ t in Ioc ε Y, t ^ (p - 1) • φ t)) := by
  obtain ⟨hz0, hz1⟩ := petM_univ (k := 1) hε hY
  have hzpos : 0 < (petM 1 ε Y univ)⁻¹.toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hz1) (ENNReal.inv_ne_top.2 hz0)
  set z : ℝ := (petM 1 ε Y univ)⁻¹.toReal with hz
  -- a continuous positive function that is `t^(p-1)` on `[ε, Y]`
  set q : ℝ → ℝ := fun t => max t ε ^ (p - 1) with hq
  have hqc : Continuous q := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ContinuousAt.rpow_const (f := fun t : ℝ => max t ε) (by fun_prop)
      (Or.inl (lt_max_of_lt_right hε).ne')
  have hqe : ∀ t, ε ≤ t → q t = t ^ (p - 1) := fun t ht => by simp only [hq]; rw [max_eq_left ht]
  have hsupp : ∀ᵐ ω ∂P, ∀ j, y j ω ∈ Ioc ε Y := by
    refine ae_all_iff.2 fun j => ?_
    have h1 : ∀ᵐ x ∂petLaw 1 ε Y, x ∈ Ioc ε Y := by
      rw [petLaw]
      refine Measure.ae_smul_measure ?_ _
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    rw [← hlaw j] at h1
    exact ae_of_ae_map (hmeas j).aemeasurable h1
  have hS : 0 < ∫ t in Ioc ε Y, t ^ (p - 1) := by
    rw [← intervalIntegral.integral_of_le hY.le]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht =>
      Real.rpow_pos_of_pos (hε.trans ht.1) _) hY
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hY.le]; exact continuousOn_rpow_Icc hε _
  have e1 : ∫ t in Ioc ε Y, q t = ∫ t in Ioc ε Y, t ^ (p - 1) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => hqe t ht.1.le
  have e2 : ∫ t in Ioc ε Y, q t • φ t = ∫ t in Ioc ε Y, t ^ (p - 1) • φ t :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [hqe t ht.1.le]
  have e3 : ∀ t, t ∈ Ioc ε Y → t ^ ((2 : ℝ) - 1) * q t = t ^ p := fun t ht => by
    rw [hqe t ht.1.le, ← Real.rpow_add (hε.trans ht.1)]; congr 1; ring
  filter_upwards [strong_law_petLaw hε hY hmeas hindep hlaw (hqc.smul hφ),
    strong_law_petLaw hε hY hmeas hindep hlaw hqc, hsupp] with ω h1 h2 h3
  have e4 : ∀ t, (q • φ) t = q t • φ t := fun t => rfl
  simp only [e4, smul_smul, e3 _ (h3 _), smul_eq_mul, e1, e2, ← hz] at h1 h2
  have h4 := (h2.inv₀ (by positivity)).smul h1
  rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hzpos.ne', mul_one] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_inv, inv_inv, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

/-! ### Corollary 4.4: dilations -/

/-- **Corollary 4.4, the remark in brackets.** The dilation `f_c(y) = c^{(k-1)/2} f(cy)` of a
function on `(0, ∞)` has the same norm as `f` in `L²(y^{k-2} dy)`, and the quadratic form
`∬ (y+y')^{-k} f(y) f(y') dμ_k(y) dμ_k(y')` of `f_c` is `c` times the form of `f`. So the kernel
operator on the whole half-line is not bounded. Without the factor `c^{(k-1)/2}` the norm is
multiplied by `c^{1-k}` and the form by `c^{2-k}`. -/
theorem dilation_form (k : ℝ) (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ y in Ioi (0 : ℝ), (c ^ ((k - 1) / 2) * f (c * y)) ^ 2 * y ^ (k - 2)) =
      ∫ y in Ioi (0 : ℝ), f y ^ 2 * y ^ (k - 2) ∧
    (∫ y in Ioi (0 : ℝ), (∫ y' in Ioi (0 : ℝ), (y + y') ^ (-k) *
        (c ^ ((k - 1) / 2) * f (c * y')) * y' ^ (k - 2)) *
          (c ^ ((k - 1) / 2) * f (c * y)) * y ^ (k - 2)) =
      c * ∫ y in Ioi (0 : ℝ), (∫ y' in Ioi (0 : ℝ), (y + y') ^ (-k) * f y' * y' ^ (k - 2)) *
        f y * y ^ (k - 2) := by
  have hsub : ∀ g : ℝ → ℝ, ∫ y in Ioi (0 : ℝ), g (c * y) = c⁻¹ * ∫ y in Ioi (0 : ℝ), g y :=
    fun g => by
      have := integral_comp_mul_left_Ioi g 0 hc
      rwa [mul_zero, smul_eq_mul] at this
  have hsq : c ^ ((k - 1) / 2) * c ^ ((k - 1) / 2) = c ^ (k - 1) := by
    rw [← Real.rpow_add hc]; congr 1; ring
  have hpow : ∀ y : ℝ, 0 < y → c ^ (k - 1) * y ^ (k - 2) = c * (c * y) ^ (k - 2) := by
    intro y hy
    rw [Real.mul_rpow hc.le hy.le, ← mul_assoc]
    congr 1
    nth_rewrite 2 [← Real.rpow_one c]
    rw [← Real.rpow_add hc]; congr 1; ring
  constructor
  · have h1 : ∀ y ∈ Ioi (0 : ℝ), (c ^ ((k - 1) / 2) * f (c * y)) ^ 2 * y ^ (k - 2) =
        c * (fun y => f y ^ 2 * y ^ (k - 2)) (c * y) := fun y hy => by
      simp only
      linear_combination (f (c * y) ^ 2 * y ^ (k - 2)) * hsq + f (c * y) ^ 2 * hpow y hy
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
      hsub (fun y => f y ^ 2 * y ^ (k - 2)), ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  · set Q : ℝ → ℝ := fun y => ∫ y' in Ioi (0 : ℝ), (y + y') ^ (-k) * f y' * y' ^ (k - 2) with hQ
    have h2 : ∀ y ∈ Ioi (0 : ℝ), ∫ y' in Ioi (0 : ℝ), (y + y') ^ (-k) *
        (c ^ ((k - 1) / 2) * f (c * y')) * y' ^ (k - 2) = c ^ ((k + 1) / 2) * Q (c * y) := by
      intro y hy
      have hy : 0 < y := hy
      have h3 : ∀ y' ∈ Ioi (0 : ℝ), (y + y') ^ (-k) * (c ^ ((k - 1) / 2) * f (c * y')) *
          y' ^ (k - 2) = c ^ ((k - 1) / 2) * c ^ (2 : ℝ) *
            (fun y' => (c * y + y') ^ (-k) * f y' * y' ^ (k - 2)) (c * y') := by
        intro y' hy'
        have hy' : 0 < y' := hy'
        simp only
        rw [← mul_add, Real.mul_rpow hc.le (by positivity), Real.mul_rpow hc.le hy'.le]
        have e : c ^ (2 : ℝ) * c ^ (-k) * c ^ (k - 2) = 1 := by
          rw [← Real.rpow_add hc, ← Real.rpow_add hc, ← Real.rpow_zero c]; congr 1; ring
        linear_combination (-(c ^ ((k - 1) / 2) * (y + y') ^ (-k) * f (c * y') *
          y' ^ (k - 2))) * e
      rw [setIntegral_congr_fun measurableSet_Ioi h3, integral_const_mul,
        hsub (fun y' => (c * y + y') ^ (-k) * f y' * y' ^ (k - 2)), ← mul_assoc]
      congr 1
      have e : c ^ (2 : ℝ) = c * c := by rw [Real.rpow_two, sq]
      have e' : c ^ ((k + 1) / 2) = c ^ ((k - 1) / 2) * c := by
        nth_rewrite 3 [← Real.rpow_one c]
        rw [← Real.rpow_add hc]; congr 1; ring
      rw [e, e']; field_simp
    have h4 : ∀ y ∈ Ioi (0 : ℝ), (∫ y' in Ioi (0 : ℝ), (y + y') ^ (-k) *
        (c ^ ((k - 1) / 2) * f (c * y')) * y' ^ (k - 2)) *
          (c ^ ((k - 1) / 2) * f (c * y)) * y ^ (k - 2) =
        c ^ (2 : ℝ) * (fun y => Q y * f y * y ^ (k - 2)) (c * y) := by
      intro y hy
      have hy' : 0 < y := hy
      rw [h2 y hy]
      simp only
      have e : c ^ ((k + 1) / 2) * c ^ ((k - 1) / 2) = c * c ^ (k - 1) := by
        nth_rewrite 3 [← Real.rpow_one c]
        rw [← Real.rpow_add hc, ← Real.rpow_add hc]; congr 1; ring
      have e2 : c ^ (2 : ℝ) = c * c := by rw [Real.rpow_two, sq]
      rw [e2]
      linear_combination (Q (c * y) * f (c * y) * y ^ (k - 2)) * e +
        (c * Q (c * y) * f (c * y)) * hpow y hy'
    rw [setIntegral_congr_fun measurableSet_Ioi h4, integral_const_mul,
      hsub (fun y => Q y * f y * y ^ (k - 2)), ← mul_assoc]
    congr 1
    rw [Real.rpow_two]; field_simp

/-! ### Theorem 4.6 -/

section Sessions

open Complex ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- The Petersson weight `w_j = y_j^{2-k} / Σ_{j'=1}^N y_{j'}^{2-k}` of the session `j`. -/
noncomputable def storeWeight (k : ℝ) (N : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  petWeight (Finset.Icc 1 N) k r j

/-- The session period integral of equation (16) for the vectors `w_j h_j`,
`c_k Σ_{j=1}^N w_j conj(h_j) ∫_{y_{j-1}}^{y_j} [i(t+y)]^{-k} i dt`. The sum runs over `j - 1`. The
paper has embeddings `h_j` in `ℝ^d`; here they are vectors with complex entries. -/
noncomputable def storeIntegral (k : ℝ) (N : ℕ) (r : ℕ → ℝ) (h : ℕ → EuclideanSpace ℂ ι) (y : ℝ) :
    EuclideanSpace ℂ ι :=
  ck k • ∑ j ∈ Finset.range N, ((storeWeight k N r (j + 1) : ℂ) *
    ∫ t in r j..r (j + 1), (I * ((t + y : ℝ) : ℂ)) ^ (-(k : ℂ)) * I) • conjVec (h (j + 1))

lemma storeWeight_mem {k : ℝ} {N : ℕ} {r : ℕ → ℝ} (h : ∀ j ∈ Finset.Icc 1 N, 0 < r j) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 N) : 0 < storeWeight k N r j ∧ storeWeight k N r j ≤ 1 := by
  have h1 : ∀ i ∈ Finset.Icc 1 N, 0 < r i ^ (2 - k) := fun i hi => Real.rpow_pos_of_pos (h i hi) _
  have h2 : r j ^ (2 - k) ≤ ∑ i ∈ Finset.Icc 1 N, r i ^ (2 - k) :=
    Finset.single_le_sum (fun i hi => (h1 i hi).le) hj
  have h3 := (h1 j hj).trans_le h2
  exact ⟨div_pos (h1 j hj) h3, (div_le_one h3).2 h2⟩

omit [Fintype ι] in
/-- The weighted integral is the integral of the library `ContextShadow` for the weighted
vectors `w_j h_j`. -/
lemma storeIntegral_eq {k : ℝ} {N : ℕ} {r : ℕ → ℝ} (h0 : 0 ≤ r 0) (hr : StrictMonoOn r (Iic N))
    (h : ℕ → EuclideanSpace ℂ ι) {y : ℝ} (hy : 0 < y) :
    storeIntegral k N r h y =
      sessionIntegral k N r (fun j => (storeWeight k N r j : ℂ) • h j) y := by
  rw [storeIntegral, sessionIntegral, mul_smul, Finset.smul_sum (r := I ^ (1 - (k : ℂ)))]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j < N := Finset.mem_range.1 hj
  have h1 : 0 ≤ r j := partition_nonneg h0 hr hj.le
  have h2 : r j ≤ r (j + 1) :=
    (hr (mem_Iic.2 hj.le) (mem_Iic.2 hj) (Nat.lt_succ_self j)).le
  have h3 : ∫ t in r j..r (j + 1), (I * ((t + y : ℝ) : ℂ)) ^ (-(k : ℂ)) * I =
      I ^ (1 - (k : ℂ)) * ((∫ t in r j..r (j + 1), (t + y) ^ (-k) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h2] at ht
    have h4 : 0 < t + y := by linarith [ht.1]
    rw [mul_comm I, ofReal_mul_cpow h4 I_ne_zero, ofReal_cpow h4.le, ofReal_neg,
      show (1 - (k : ℂ)) = -(k : ℂ) + 1 by ring, cpow_add _ _ I_ne_zero, cpow_one]
    ring
  have h5 : conjVec ((storeWeight k N r (j + 1) : ℂ) • h (j + 1)) =
      (storeWeight k N r (j + 1) : ℂ) • conjVec (h (j + 1)) := by
    ext i; simp [conjVec]
  rw [h3, h5, smul_smul, smul_smul]
  congr 1
  ring

/-- **Theorem 4.6 for the vectors `w_j h_j`.** Let `0 = y_0 < y_1 < ⋯ < y_N = 1`, `N ≥ 1` and
`k ≥ 0`. For every `y > 0` the integrals that define the session period integral exist, and
`|G(y)| ≤ |c_k| max_j ‖h_j‖ y^{-k}`. The last part is a sharper bound, with the additional factor
`max_j w_j`. The theorem for the vectors `h_j` is `session_bound` in `ContextShadow`. The bounds
need `k ≥ 0`, see `session_period_integral_fails`. -/
theorem session_period_integral {k : ℝ} (hk : 0 ≤ k) {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} (h0 : r 0 = 0)
    (hr : StrictMonoOn r (Iic N)) (h1 : r N = 1) (h : ℕ → EuclideanSpace ℂ ι) {y : ℝ}
    (hy : 0 < y) :
    (∀ j < N, IntervalIntegrable (fun t : ℝ => (I * ((t + y : ℝ) : ℂ)) ^ (-(k : ℂ)) * I) volume
      (r j) (r (j + 1))) ∧
    ‖storeIntegral k N r h y‖ ≤ ‖ck k‖ *
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.2 hN) (fun j => ‖h j‖) * y ^ (-k) ∧
    ‖storeIntegral k N r h y‖ ≤ ‖ck k‖ *
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.2 hN) (fun j => ‖h j‖) *
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.2 hN) (fun j => storeWeight k N r j) *
        y ^ (-k) := by
  have hpos : ∀ j ∈ Finset.Icc 1 N, 0 < r j := fun j hj => by
    obtain ⟨a, b⟩ := Finset.mem_Icc.1 hj
    rw [← h0]
    exact hr (mem_Iic.2 (Nat.zero_le N)) (mem_Iic.2 b) (by omega)
  obtain ⟨-, h3⟩ := session_bound (fun j => (storeWeight k N r j : ℂ) • h j) hk hN h0.ge hr h1 hy
  rw [← storeIntegral_eq h0.ge hr h hy] at h3
  set H := (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.2 hN) (fun j => ‖h j‖) with hH
  set W := (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.2 hN) (fun j => storeWeight k N r j) with hW
  have hH0 : 0 ≤ H := (norm_nonneg (h 1)).trans
    (Finset.le_sup' (fun j => ‖h j‖) (Finset.mem_Icc.2 ⟨le_rfl, hN⟩))
  have hW1 : W ≤ 1 := Finset.sup'_le _ _ fun j hj => (storeWeight_mem hpos hj).2
  have h4 : (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.2 hN)
      (fun j => ‖(storeWeight k N r j : ℂ) • h j‖) ≤ H * W := by
    refine Finset.sup'_le _ _ fun j hj => ?_
    rw [norm_smul, norm_real, Real.norm_of_nonneg (storeWeight_mem hpos hj).1.le, mul_comm]
    exact mul_le_mul (Finset.le_sup' (fun j => ‖h j‖) hj)
      (Finset.le_sup' (fun j => storeWeight k N r j) hj) (storeWeight_mem hpos hj).1.le hH0
  have h5 : ‖storeIntegral k N r h y‖ ≤ ‖ck k‖ * H * W * y ^ (-k) := by
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy.le _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
  refine ⟨fun j hj => ?_, h5.trans ?_, h5⟩
  · refine ContinuousOn.intervalIntegrable fun t ht => ?_
    have h6 : 0 ≤ r j := partition_nonneg h0.ge hr hj.le
    rw [uIcc_of_le (hr (mem_Iic.2 hj.le) (mem_Iic.2 hj) (Nat.lt_succ_self j)).le] at ht
    have h7 : 0 < t + y := by linarith [ht.1]
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (ContinuousAt.cpow (by fun_prop) (by fun_prop) (Or.inr ?_))
      continuousAt_const
    rw [mul_comm, im_ofReal_mul, I_im, mul_one]
    exact h7.ne'
  · refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy.le _)
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hH0) hW1

/-- **Theorem 4.6 needs `k ≥ 0`.** For `k = -1`, one session with `h_1 = 1`, `y_0 = 0`, `y_1 = 1`
and `y = 1/10`, the left side is `0.6 |c_k|` and the bound is `0.1 |c_k|`. -/
theorem session_period_integral_fails : ∃ (r : ℕ → ℝ) (h : ℕ → EuclideanSpace ℂ (Fin 1)),
    r 0 = 0 ∧ StrictMonoOn r (Iic 1) ∧ r 1 = 1 ∧ ‖h 1‖ = 1 ∧
      ‖storeIntegral (-1) 1 r h (1 / 10)‖ = 3 / 5 * ‖ck (-1)‖ ∧
      ‖ck (-1)‖ * ‖h 1‖ * (1 / 10 : ℝ) ^ (-(-1) : ℝ) < ‖storeIntegral (-1) 1 r h (1 / 10)‖ := by
  set r : ℕ → ℝ := fun j => j with hr
  set h : ℕ → EuclideanSpace ℂ (Fin 1) := fun _ => WithLp.toLp 2 fun _ => 1 with hh
  have hmono : StrictMonoOn r (Iic 1) := fun a _ b _ hab => by simpa [hr] using hab
  have hn : ‖h 1‖ = 1 := by simp [hh, EuclideanSpace.norm_eq]
  have hck : 0 < ‖ck (-1)‖ := by
    rw [norm_pos_iff, ck, cpow_def_of_ne_zero (by simp)]
    exact exp_ne_zero _
  have hw : storeWeight (-1) 1 r (0 + 1) = 1 := by simp [storeWeight, petWeight, hr]
  have hint : ∫ t in ((0 : ℕ) : ℝ)..((0 + 1 : ℕ) : ℝ), (t + 1 / 10) ^ (-(-1) : ℝ) = 3 / 5 := by
    simp only [neg_neg, Real.rpow_one]
    rw [intervalIntegral.integral_add (by simp) (by simp)]
    norm_num
  have hval : ‖storeIntegral (-1) 1 r h (1 / 10)‖ = 3 / 5 * ‖ck (-1)‖ := by
    rw [storeIntegral_eq (by simp [hr]) hmono h (by norm_num), sessionIntegral,
      Finset.sum_range_one, hint, hw, norm_smul, norm_mul, norm_I_cpow_one_sub, mul_one, norm_smul,
      norm_conjVec, norm_smul, norm_real]
    rw [zero_add, hn]
    norm_num
    ring
  refine ⟨r, h, by simp [hr], hmono, by simp [hr], hn, hval, ?_⟩
  rw [hval, hn]
  norm_num
  linarith

end Sessions

/-! ### Theorem 4.8 -/

/-- **Theorem 4.8**, in the normalization of the paper. Let `k ≥ 0` and let `g` be a cusp form of
weight `2-k` for `Γ₀(N)` whose multiplier is trivial at `(1,1;0,1)` and `(1,0;-N,1)`. For every
`y > 0` there is a constant `C'` such that for every partition of `[ε, Y] ⊂ (0,∞)` with steps at
most `δ`
`|c_k|⁻¹ |𝒢_M(y) - 𝒢(y)| ≤ (Y-ε)/12 ‖F''‖_∞ δ² + C' (e^{-2πY} + e^{-2π/(Nε)})`.
Here `‖F''‖_∞` is any bound of `|F''|` on `[ε, Y]`. The condition `k ≥ 0` is needed: for `k = -10`
and `g = Δ` the statement is false (`ContextShadow.trapezoid_convergence_fails`). -/
theorem trapezoid_normalized {k : ℝ} (hk : 0 ≤ k) {N : ℕ} (hN : 0 < N)
    {ν : Matrix.SpecialLinearGroup (Fin 2) ℤ → ℂ} {g : ℂ → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) {y : ℝ} (hy : 0 < y) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (ε Y δ ζ : ℝ) (M : ℕ) (r : ℕ → ℝ), 0 < ε → IsMesh M r ε Y δ →
      (∀ t ∈ Icc ε Y, ‖iteratedDeriv 2 (eF k k g y) t‖ ≤ ζ) →
      ‖ck k‖⁻¹ * ‖ck k * trapSum M r (eF k k g y) - axisIntegral k g 0 y‖ ≤
        (Y - ε) / 12 * ζ * δ ^ 2 + C' * (Real.exp (-(2 * Real.pi * Y)) +
          Real.exp (-(2 * Real.pi / (N * ε)))) := by
  obtain ⟨C, hC, hb⟩ := trapezoid_convergence hk hN h hνT hνL
  have hp := Real.rpow_nonneg hy.le (-k)
  have hck : 0 < ‖ck k‖ := by
    rw [norm_pos_iff, ck, Complex.cpow_def_of_ne_zero (by simp)]
    exact Complex.exp_ne_zero _
  refine ⟨C * (y ^ (-k) + 1), by positivity, fun ε Y δ ζ M r hε hr hζ => ?_⟩
  have h1 := (hb y hy).2 ε Y δ ζ M r hε hr hζ
  rw [inv_mul_le_iff₀ hck]
  refine h1.trans ?_
  rw [mul_assoc ‖ck k‖ C, ← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hck.le
  rw [mul_assoc C (y ^ (-k) + 1)]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have e1 := (Real.exp_pos (-(2 * Real.pi * Y))).le
  have e2 := (Real.exp_pos (-(2 * Real.pi / (N * ε)))).le
  nlinarith [mul_nonneg hp e2]

/-! ### Proposition 4.11 -/

/-- The relative condition number `Σ_j |F(y_j)| Δy_j / |Σ_j F(y_j) Δy_j|` of the trapezoidal sum. -/
noncomputable def condNumber (M : ℕ) (r : ℕ → ℝ) (F : ℝ → ℂ) : ℝ :=
  (∑ j ∈ Finset.range (M + 1), trapWeight M r j * ‖F (r j)‖) / ‖trapSum M r F‖

/-- The values on the imaginary axis of a form with the Fourier coefficients `b_n`:
`g(it) = Σ_n b_n e^{-2πnt}`. -/
noncomputable def axisSeries (b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n, b n * Real.exp (-(2 * Real.pi * n * t))

lemma trapWeight_nonneg {M : ℕ} {r : ℕ → ℝ} (hr : ∀ j < M, r j < r (j + 1)) {j : ℕ} (hj : j ≤ M) :
    0 ≤ trapWeight M r j := by
  have h1 : 0 ≤ if j < M then r (j + 1) - r j else 0 := by
    split_ifs with h
    · linarith [hr j h]
    · exact le_rfl
  have h2 : 0 ≤ if 0 < j then r j - r (j - 1) else 0 := by
    split_ifs with h
    · have := hr (j - 1) (by omega)
      rw [Nat.sub_add_cancel h] at this
      linarith
    · exact le_rfl
  rw [trapWeight]; linarith

/-- **Proposition 4.11.** The relative condition number is at least `1` for every integrand, if the
sum is not zero. -/
theorem one_le_condNumber {M : ℕ} {r : ℕ → ℝ} (hr : ∀ j < M, r j < r (j + 1)) {F : ℝ → ℂ}
    (h : trapSum M r F ≠ 0) : 1 ≤ condNumber M r F := by
  have h0 : ∀ j ∈ Finset.range (M + 1), 0 ≤ trapWeight M r j := fun j hj =>
    trapWeight_nonneg hr (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  rw [condNumber, one_le_div (norm_pos_iff.2 h)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_smul, Real.norm_of_nonneg (h0 j hj)]

lemma axisSeries_term_nonneg {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (n : ℕ) (t : ℝ) :
    0 ≤ b n * Real.exp (-(2 * Real.pi * n * t)) := mul_nonneg (hb n) (Real.exp_pos _).le

/-- **Proposition 4.11, the factor `g(it)`.** If all `b_n ≥ 0` and `b_n > 0` for some `n ≥ 1`,
then `g(it) = Σ_n b_n e^{-2πnt}` is positive and strictly decreasing in `t > 0`. -/
theorem axisSeries_pos_strictAnti {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ t : ℝ, 0 < t → Summable fun n : ℕ => b n * Real.exp (-(2 * Real.pi * n * t)))
    {m : ℕ} (hm : 1 ≤ m) (hbm : 0 < b m) :
    (∀ t, 0 < t → 0 < axisSeries b t) ∧ StrictAntiOn (axisSeries b) (Ioi 0) := by
  refine ⟨fun t ht => (hs t ht).tsum_pos (axisSeries_term_nonneg hb · t) m
    (mul_pos hbm (Real.exp_pos _)), fun s hs' t ht hst => ?_⟩
  have hπ := Real.pi_pos
  refine Summable.tsum_lt_tsum (i := m) (fun n => ?_) ?_ (hs t ht) (hs s hs')
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (hb n)
    exact mul_le_mul_of_nonneg_left hst.le (by positivity)
  · refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg ?_)) hbm
    have : (0 : ℝ) < m := by exact_mod_cast hm
    exact mul_lt_mul_of_pos_left hst (by positivity)

/-- **Proposition 4.11.** Let the shadow be `g(it) = Σ_n b_n e^{-2πnt}` with all `b_n ≥ 0`. The
integrand `F(t) = conj(g(it)) i^{1-k} (t+y)^{-k}` has the constant phase `i^{1-k}`, and if the
trapezoidal sum is not zero its relative condition number is `1`, the least possible value. The sum
is not zero if some `b_n` is positive. -/
theorem condNumber_imaginary_axis (k : ℝ) {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ t : ℝ, 0 < t → Summable fun n : ℕ => b n * Real.exp (-(2 * Real.pi * n * t)))
    {g : ℂ → ℂ} (hg : ∀ t : ℝ, 0 < t → g (t * Complex.I) = axisSeries b t) {y : ℝ} (hy : 0 ≤ y)
    {M : ℕ} {r : ℕ → ℝ} (h0 : 0 < r 0) (hr : ∀ j < M, r j < r (j + 1)) :
    (∀ t : ℝ, 0 < t → ∃ x : ℝ, 0 ≤ x ∧ eF k k g y t = x * Complex.I ^ (1 - (k : ℂ))) ∧
    (trapSum M r (eF k k g y) ≠ 0 → condNumber M r (eF k k g y) = 1) ∧
    ((∃ m, 0 < b m) → 0 < M → trapSum M r (eF k k g y) ≠ 0) := by
  have hpos : ∀ j ≤ M, 0 < r j := by
    intro j
    induction j with
    | zero => exact fun _ => h0
    | succ j ih => exact fun hj => (ih (by omega)).trans (hr j (by omega))
  have hF : ∀ t : ℝ, 0 < t →
      eF k k g y t = ((axisSeries b t * (t + y) ^ (-k) : ℝ) : ℂ) * Complex.I ^ (1 - (k : ℂ)) := by
    intro t ht
    rw [eF, hg t ht, Complex.conj_ofReal]
    push_cast; ring
  have hx : ∀ t : ℝ, 0 < t → 0 ≤ axisSeries b t * (t + y) ^ (-k) := fun t ht =>
    mul_nonneg (tsum_nonneg (axisSeries_term_nonneg hb · t)) (Real.rpow_nonneg (by linarith) _)
  have hw : ∀ j ∈ Finset.range (M + 1), 0 ≤ trapWeight M r j := fun j hj =>
    trapWeight_nonneg hr (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hsum : trapSum M r (eF k k g y) = ((∑ j ∈ Finset.range (M + 1),
      trapWeight M r j * (axisSeries b (r j) * (r j + y) ^ (-k)) : ℝ) : ℂ) *
        Complex.I ^ (1 - (k : ℂ)) := by
    rw [trapSum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hF _ (hpos j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))), Complex.real_smul]
    push_cast; ring
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range (M + 1),
      trapWeight M r j * (axisSeries b (r j) * (r j + y) ^ (-k)) :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj)
      (hx _ (hpos j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))
  refine ⟨fun t ht => ⟨_, hx t ht, hF t ht⟩, fun h => ?_, fun ⟨m, hm⟩ hM => ?_⟩
  · rw [condNumber, div_eq_one_iff_eq (norm_ne_zero_iff.2 h), hsum, norm_mul,
      norm_I_cpow_one_sub, mul_one, Complex.norm_real, Real.norm_of_nonneg hsum0]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := hpos j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [hF _ h1, norm_mul, norm_I_cpow_one_sub, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hx _ h1)]
  · rw [hsum]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) fun h => ?_
    · refine Finset.sum_pos' (fun j hj => mul_nonneg (hw j hj)
        (hx _ (hpos j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))) ⟨0, by simp, ?_⟩
      refine mul_pos ?_ (mul_pos ((hs _ h0).tsum_pos (axisSeries_term_nonneg hb · _) m
        (mul_pos hm (Real.exp_pos _))) (Real.rpow_pos_of_pos (by linarith) _))
      have := hr 0 hM
      simp [trapWeight, hM]; linarith
    · have := norm_I_cpow_one_sub k
      rw [h] at this; simp at this

/-- **Proposition 4.11, for cusp forms the condition `b_n ≥ 0` is never satisfied.** If `g` is a
cusp form of any real weight for a subgroup of finite index, and `g(it) = Σ_n b_n e^{-2πnt}` with
all `b_n ≥ 0`, then all `b_n` are zero: a series with nonnegative coefficients increases as
`t → 0`, and a cusp form tends to zero there. The condition is met by modular forms that do not
vanish at the cusp `0`, for example by the theta series `Σ_n e^{2πin²τ}`. -/
theorem cuspForm_coeff_eq_zero {w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {g : ℂ → ℂ} (h : IsCuspForm w ν Γ g) {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ t : ℝ, 0 < t → Summable fun n : ℕ => b n * Real.exp (-(2 * Real.pi * n * t)))
    (hg : ∀ t : ℝ, 0 < t → g (t * Complex.I) = axisSeries b t) (n : ℕ) : b n = 0 := by
  obtain ⟨C, c, hC, hc, hd⟩ := h.exp_decay ModularGroup.S one_pos
  -- the values near the cusp `0`
  have h1 : ∀ u : ℝ, 1 ≤ u → axisSeries b u⁻¹ ≤ C * (u ^ w * Real.exp (-c * u)) := by
    intro u hu
    have hu0 : 0 < u := one_pos.trans_le hu
    have h2 := hd (u * Complex.I) (by simpa using hu)
    have h3 : act ModularGroup.S (u * Complex.I) = (u⁻¹ : ℝ) * Complex.I := by
      have : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
      simp only [act, den, ModularGroup.S]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      push_cast
      field_simp
      linear_combination (-(u : ℂ)) * Complex.I_sq
    have h4 : den ModularGroup.S (u * Complex.I) = u * Complex.I := by
      simp [den, ModularGroup.S]
    have h5 : ‖(u * Complex.I : ℂ)‖ = u := by simp [abs_of_pos hu0]
    have h6 : 0 ≤ axisSeries b u⁻¹ := tsum_nonneg (axisSeries_term_nonneg hb · _)
    rw [atCusp, h3, h4, hg _ (inv_pos.2 hu0), norm_mul, ← Complex.ofReal_neg,
      Complex.norm_cpow_real, h5, Complex.norm_real, Real.norm_of_nonneg h6,
      Real.rpow_neg hu0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hu0 _)] at h2
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at h2
    linarith
  have h2 : Tendsto (fun u : ℝ => C * (u ^ w * Real.exp (-c * u))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero w c hc).const_mul C
  have h3 : b n * Real.exp (-(2 * Real.pi * n)) ≤ 0 := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop 1] with u hu
    have hu0 : 0 < u := one_pos.trans_le hu
    refine le_trans ?_ (h1 u hu)
    refine le_trans ?_ ((hs _ (inv_pos.2 hu0)).le_tsum n fun m _ => axisSeries_term_nonneg hb m _)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (hb n)
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hu)
  exact le_antisymm (nonpos_of_mul_nonpos_left h3 (Real.exp_pos _)) (hb n)

/-! ### Theorem 4.16 -/

lemma dot_self_nonneg {p : Type*} [Fintype p] (v : p → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

open Matrix in
/-- **Theorem 4.16**, with matrices. For `λ > 0`, a real matrix `A` and a vector `b` the objective
`‖A s - b‖² + λ ‖s‖²` is strictly convex on `ℝ^n`, the matrix `AᵀA + λ I` is invertible, and
`s* = (AᵀA + λ I)⁻¹ Aᵀ b` is the unique minimizer. -/
theorem tikhonov_matrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) {l : ℝ} (hl : 0 < l) :
    StrictConvexOn ℝ univ (fun s : n → ℝ =>
      (A *ᵥ s - b) ⬝ᵥ (A *ᵥ s - b) + l * (s ⬝ᵥ s)) ∧
    IsUnit (Aᵀ * A + l • (1 : Matrix n n ℝ)) ∧
    ∀ s : n → ℝ, (∀ t : n → ℝ, (A *ᵥ s - b) ⬝ᵥ (A *ᵥ s - b) + l * (s ⬝ᵥ s) ≤
        (A *ᵥ t - b) ⬝ᵥ (A *ᵥ t - b) + l * (t ⬝ᵥ t)) ↔
      s = (Aᵀ * A + l • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Aᵀ *ᵥ b) := by
  have hpos : ∀ s : n → ℝ, s ≠ 0 → 0 < s ⬝ᵥ s := fun s hs =>
    lt_of_le_of_ne (dot_self_nonneg s) fun h => hs (dotProduct_self_eq_zero.1 h.symm)
  set B : Matrix n n ℝ := Aᵀ * A + l • (1 : Matrix n n ℝ) with hB
  have hform : ∀ s : n → ℝ, s ⬝ᵥ B *ᵥ s = (A *ᵥ s) ⬝ᵥ (A *ᵥ s) + l * (s ⬝ᵥ s) := fun s => by
    rw [hB, add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hunit : IsUnit B := by
    refine Matrix.isUnit_iff_isUnit_det _ |>.2 (isUnit_iff_ne_zero.2 fun h => ?_)
    obtain ⟨v, hv, hv2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have h1 := hform v
    rw [hv2, dotProduct_zero] at h1
    nlinarith [dot_self_nonneg (A *ᵥ v), hpos v hv]
  set s₀ := B⁻¹ *ᵥ (Aᵀ *ᵥ b) with hs₀
  have hs₀' : B *ᵥ s₀ = Aᵀ *ᵥ b := by
    rw [hs₀, mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
      one_mulVec]
  -- the objective is a square completed at `s₀`
  have key : ∀ t : n → ℝ, (A *ᵥ t - b) ⬝ᵥ (A *ᵥ t - b) + l * (t ⬝ᵥ t) =
      (A *ᵥ s₀ - b) ⬝ᵥ (A *ᵥ s₀ - b) + l * (s₀ ⬝ᵥ s₀) + (t - s₀) ⬝ᵥ B *ᵥ (t - s₀) := by
    intro t
    set d := t - s₀ with hd
    have ht : t = s₀ + d := by rw [hd]; abel
    have h1 : d ⬝ᵥ B *ᵥ s₀ = (A *ᵥ d) ⬝ᵥ (A *ᵥ s₀) + l * (d ⬝ᵥ s₀) := by
      rw [hB, add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
        smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have h2 : d ⬝ᵥ (Aᵀ *ᵥ b) = (A *ᵥ d) ⬝ᵥ b := by rw [dotProduct_mulVec, vecMul_transpose]
    rw [hs₀', h2] at h1
    rw [hform, ht, mulVec_add]
    have c1 := dotProduct_comm (A *ᵥ d) (A *ᵥ s₀)
    have c2 := dotProduct_comm (A *ᵥ d) b
    have c3 := dotProduct_comm d s₀
    have c4 := dotProduct_comm (A *ᵥ s₀) b
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub]
    linear_combination (-2) * h1 - c1 + c2 - l * c3
  have hBpos : ∀ d : n → ℝ, d ≠ 0 → 0 < d ⬝ᵥ B *ᵥ d := fun d hd => by
    rw [hform]
    exact add_pos_of_nonneg_of_pos (dot_self_nonneg _) (mul_pos hl (hpos d hd))
  refine ⟨⟨convex_univ, fun x _ z _ hxz a c ha hc hac => ?_⟩, hunit, fun s => ⟨fun h => ?_, ?_⟩⟩
  · obtain rfl : c = 1 - a := by linarith
    have h1 := hBpos (x - z) (sub_ne_zero.2 hxz)
    have h2 : a • x + (1 - a) • z - s₀ = a • (x - s₀) + (1 - a) • (z - s₀) := by
      ext i; simp; ring
    simp only [smul_eq_mul]
    rw [key x, key z, key (a • x + (1 - a) • z), h2]
    have h3 : x - z = (x - s₀) - (z - s₀) := by abel
    rw [h3] at h1
    simp only [mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, dotProduct_add, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1 ⊢
    nlinarith [mul_pos (mul_pos ha hc) h1]
  · by_contra hne
    have h1 := h s₀
    rw [key s] at h1
    linarith [hBpos (s - s₀) (sub_ne_zero.2 hne)]
  · rintro rfl t
    rw [key t]
    have : 0 ≤ (t - s₀) ⬝ᵥ B *ᵥ (t - s₀) := by
      by_cases h : t - s₀ = 0
      · rw [h]; simp
      · exact (hBpos _ h).le
    linarith

end ClassicalFoundations
