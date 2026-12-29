/-
"The Triple Coincidence at c = 26", Propositions 2.2 and 5.2, first part: one-parameter groups in a
Banach algebra.

The paper speaks of homomorphisms of Lie groups. To pass from a continuous homomorphism to a
homomorphism of Lie algebras two facts are needed that are not in Mathlib. A continuous
one-parameter group is `t ↦ e^{tY}` (`exists_eq_exp`): the integral of the group over a short
interval is invertible, so the group is differentiable. And `(e^{X/n} e^{Y/n})^n` tends to
`e^{X+Y}`, the product formula of Lie (`tendsto_mul_pow`).
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace TripleCoincidence

open NormedSpace (exp)
open Filter Topology MeasureTheory

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- A continuous one-parameter group in a Banach algebra is `t ↦ e^{tY}`. -/
theorem exists_eq_exp {f : ℝ → B} (hf : Continuous f) (h0 : f 0 = 1)
    (hadd : ∀ s t, f (s + t) = f s * f t) : ∃ Y : B, ∀ t : ℝ, f t = exp (t • Y) := by
  let G : ℝ → B := fun t => ∫ s in (0 : ℝ)..t, f s
  have hG : ∀ t, HasDerivAt G (f t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  -- `h⁻¹ G(h)` is a unit for a small `h ≠ 0`
  obtain ⟨h, hh0, u, hu⟩ : ∃ h : ℝ, h ≠ 0 ∧ IsUnit (h⁻¹ • G h) := by
    have h1 : Tendsto (fun t : ℝ => t⁻¹ • (G (0 + t) - G 0)) (𝓝[≠] 0) (𝓝 (f 0)) :=
      hasDerivAt_iff_tendsto_slope_zero.1 (hG 0)
    rw [h0] at h1
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsUnit (t⁻¹ • (G (0 + t) - G 0)) :=
      h1.eventually (Units.isOpen.mem_nhds isUnit_one)
    obtain ⟨t, ht, ht0⟩ := (h2.and self_mem_nhdsWithin).exists
    refine ⟨t, ht0, ?_⟩
    have h3 : G 0 = 0 := intervalIntegral.integral_same
    rwa [zero_add, h3, sub_zero] at ht
  have key : ∀ t, f t * G h = G (t + h) - G t := fun t => by
    have h1 : f t * G h = ∫ s in (0 : ℝ)..h, f t * f s :=
      ((ContinuousLinearMap.mul ℝ B (f t)).intervalIntegral_comp_comm
        (hf.intervalIntegrable _ _)).symm
    have h2 : ∀ s, f t * f s = f (t + s) := fun s => (hadd t s).symm
    simp only [h2] at h1
    rw [h1, intervalIntegral.integral_comp_add_left (fun s => f s), add_zero]
    exact (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have hd : ∃ Y, HasDerivAt f Y 0 := by
    have h1 : f = fun t => (h⁻¹ • (G (t + h) - G t)) * ↑u⁻¹ := funext fun t => by
      rw [← key, ← mul_smul_comm, ← hu, mul_assoc, Units.mul_inv, mul_one]
    have h2 : HasDerivAt (fun t => G (t + h) - G t) (f (0 + h) - f 0) 0 :=
      (HasDerivAt.comp_add_const 0 h (hG (0 + h))).sub (hG 0)
    have h3 := (h2.const_smul h⁻¹).mul_const (↑u⁻¹ : B)
    exact ⟨_, h3.congr_of_eventuallyEq (Eventually.of_forall fun t => congrFun h1 t)⟩
  obtain ⟨Y, hY⟩ := hd
  have hf' : ∀ t, HasDerivAt f (f t * Y) t := fun t => by
    have h1 : HasDerivAt (fun s => f t * f (-t + s)) (f t * Y) t := by
      have h2 : HasDerivAt f Y (-t + t) := by rwa [neg_add_cancel]
      exact (HasDerivAt.comp_const_add (-t) t h2).const_mul (f t)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change f s = f t * f (-t + s)
    rw [← hadd, add_neg_cancel_left]
  refine ⟨Y, fun t => ?_⟩
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f t * exp (t • -Y)) 0 t := fun t => by
    refine ((hf' t).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Y) t)).congr_deriv ?_
    rw [neg_mul, mul_neg, ← mul_assoc, add_neg_cancel]
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t 0
  simp only [zero_smul, NormedSpace.exp_zero, mul_one, h0] at h2
  let _ := NormedAlgebra.restrictScalars ℚ ℝ B
  have h3 : exp (t • -Y) * exp (t • Y) = 1 := by
    rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, NormedSpace.exp_zero]
  calc f t = f t * (exp (t • -Y) * exp (t • Y)) := by rw [h3, mul_one]
    _ = exp (t • Y) := by rw [← mul_assoc, h2, one_mul]

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
lemma norm_pow_sub_pow {a b : B} {M : ℝ} (h1 : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * M ^ n * ‖a - b‖ := by
  have hM : 0 ≤ M := zero_le_one.trans h1
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [zero_add, pow_one, Nat.cast_one, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) h1
    have h2 : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have h3 : ‖a ^ n‖ ≤ M ^ (n + 1) := (norm_pow_le' a hn).trans
      ((pow_le_pow_left₀ (norm_nonneg _) ha n).trans (pow_le_pow_right₀ h1 n.le_succ))
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    have h4 := (norm_mul_le (a ^ n) (a - b)).trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have h5 := (norm_mul_le (a ^ n - b ^ n) b).trans
      (mul_le_mul ih hb (norm_nonneg _) (by positivity))
    refine (add_le_add h4 h5).trans (le_of_eq ?_)
    push_cast; ring

/-- If a curve has the value `1` and the velocity `Z` at `0`, then `c(1/n)^n → e^Z`. -/
theorem tendsto_pow_exp (hB : ‖(1 : B)‖ ≤ 1) {c : ℝ → B} {Z : B} (h0 : c 0 = 1)
    (hc : HasDerivAt c Z 0) :
    Tendsto (fun n : ℕ => c ((n : ℝ) + 1)⁻¹ ^ (n + 1)) atTop (𝓝 (exp Z)) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ B
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · exact inv_ne_zero (by positivity : ((n : ℝ) + 1) ≠ 0)
  have he : HasDerivAt (fun t : ℝ => exp (t • Z)) Z 0 := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z 0
    rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h
  -- slopes
  have hs : ∀ {f : ℝ → B}, f 0 = 1 → HasDerivAt f Z 0 →
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) • (f ((n : ℝ) + 1)⁻¹ - 1)) atTop (𝓝 Z) :=
    fun {f} hf1 hf => by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 hf).comp hinv
      refine h1.congr fun n => ?_
      simp only [Function.comp_apply, inv_inv, zero_add, hf1]
  have hcs := hs h0 hc
  have hes := hs (f := fun t : ℝ => exp (t • Z)) (by simp) he
  set K : ℝ := ‖Z‖ + 1 with hK
  have hbd : ∀ {f : ℝ → B},
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) • (f ((n : ℝ) + 1)⁻¹ - 1)) atTop (𝓝 Z) →
      ∀ᶠ n : ℕ in atTop, ‖f ((n : ℝ) + 1)⁻¹ - 1‖ ≤ K / ((n : ℝ) + 1) := fun {f} hf => by
    have h1 := hf.norm.eventually (gt_mem_nhds (lt_add_one ‖Z‖))
    filter_upwards [h1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_smul, Real.norm_of_nonneg hn0.le] at hn
    rw [le_div_iff₀ hn0, mul_comm]
    exact hn.le
  have hdiff : Tendsto (fun n : ℕ => ((n : ℝ) + 1) •
      (c ((n : ℝ) + 1)⁻¹ - exp (((n : ℝ) + 1)⁻¹ • Z))) atTop (𝓝 0) := by
    have h1 := hcs.sub hes
    rw [sub_self] at h1
    refine h1.congr fun n => ?_
    rw [← smul_sub, sub_sub_sub_cancel_right]
  have hK0 : 0 < K := by positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (hdiff.norm).const_mul (Real.exp K)
  rw [norm_zero, mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [hbd hcs, hbd (f := fun t : ℝ => exp (t • Z)) hes] with n h1 h2
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : ∀ {a : B}, ‖a - 1‖ ≤ K / ((n : ℝ) + 1) →
      ‖a‖ ≤ 1 + K / ((n : ℝ) + 1) := fun {a} h => by
    have h3 := norm_add_le (a - 1) 1
    rw [sub_add_cancel] at h3
    linarith
  have hM : (1 : ℝ) ≤ 1 + K / ((n : ℝ) + 1) := by
    have : 0 ≤ K / ((n : ℝ) + 1) := by positivity
    linarith
  have hpow : exp (((n : ℝ) + 1)⁻¹ • Z) ^ (n + 1) = exp Z := by
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hn0.ne', one_smul]
  have h3 := norm_pow_sub_pow hM (hle h1) (hle h2) (n + 1)
  rw [hpow] at h3
  have h4 : (1 + K / ((n : ℝ) + 1)) ^ (n + 1) ≤ Real.exp K := by
    have h5 : 1 + K / ((n : ℝ) + 1) ≤ Real.exp (K / ((n : ℝ) + 1)) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) h5 (n + 1)).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  refine h3.trans ?_
  rw [norm_smul, Real.norm_of_nonneg hn0.le]
  push_cast
  calc ((n : ℝ) + 1) * (1 + K / ((n : ℝ) + 1)) ^ (n + 1) * ‖c ((n : ℝ) + 1)⁻¹ - _‖
      ≤ ((n : ℝ) + 1) * Real.exp K * ‖c ((n : ℝ) + 1)⁻¹ - exp (((n : ℝ) + 1)⁻¹ • Z)‖ := by gcongr
    _ = _ := by ring

/-- The product formula of Lie: `(e^{X/n} e^{Y/n})^n → e^{X+Y}`. -/
theorem tendsto_mul_pow (hB : ‖(1 : B)‖ ≤ 1) (X Y : B) :
    Tendsto (fun n : ℕ => (exp (((n : ℝ) + 1)⁻¹ • X) * exp (((n : ℝ) + 1)⁻¹ • Y)) ^ (n + 1))
      atTop (𝓝 (exp (X + Y))) := by
  refine tendsto_pow_exp hB (c := fun t : ℝ => exp (t • X) * exp (t • Y)) (by simp) ?_
  have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X 0).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y 0)
  refine h1.congr_deriv ?_
  simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul]

/-- The one-parameter group determines its generator. -/
theorem eq_of_exp_smul_eq {X Y : B} (h : ∀ t : ℝ, exp (t • X) = exp (t • Y)) : X = Y := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h1 h2
  rw [funext h] at h1
  exact h1.unique h2

/-- The velocity of `e^{tX} Y e^{-tX}` at `t = 0` is the commutator of `X` and `Y`. -/
lemma hasDerivAt_conj (X Y : B) :
    HasDerivAt (fun t : ℝ => exp (t • X) * Y * exp (t • -X)) (X * Y - Y * X) 0 := by
  have h := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).mul_const Y).mul
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) 0)
  refine h.congr_deriv ?_
  simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul, mul_neg]
  rw [sub_eq_add_neg]

end TripleCoincidence
