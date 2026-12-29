/-
The functions `sin (n π t / L)`, `n ≥ 1`, are complete on `[0, L]`.

If `g` is orthogonal to all of them, then it is orthogonal to `sin θ · p(cos θ)` for every
polynomial `p`, with `θ = π t / L`, because `2 cos θ sin nθ = sin (n+1)θ + sin (n-1)θ`. By the
theorem of Weierstrass it is orthogonal to `sin θ · h` for every continuous `h`, so `g sin θ = 0`.
No theorem on Fourier series is used.
-/
import RecencyOperator.Modes
import RecencyOperator.Parseval
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace RecencyOperator

open Real Set MeasureTheory

/-- The interval `(0, L]` with Lebesgue measure. The end points do not matter. -/
noncomputable abbrev lebI (L : ℝ) : Measure ℝ := volume.restrict (Ioc 0 L)

lemma freq_succ_mul (L : ℝ) (n : ℕ) (t : ℝ) :
    freq L (n + 1) * t = (n + 1) * (freq L 1 * t) := by
  simp only [freq]; push_cast; ring

lemma integrable_mul_of_continuous {L : ℝ} {g f : ℝ → ℝ} (hg : Integrable g (lebI L))
    (hf : Continuous f) : Integrable (fun t => g t * f t) (lebI L) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn hf.continuousOn
  refine hg.mul_bdd (c := C) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t (Ioc_subset_Icc_self ht)

/-- A function orthogonal to every `sin (n π t / L)` is orthogonal to `sin (n π t / L)` times every
power of `cos (π t / L)`. -/
lemma integral_sin_mul_cos_pow {L : ℝ} {g : ℝ → ℝ} (hg : Integrable g (lebI L))
    (h : ∀ n, ∫ t, g t * sin (freq L (n + 1) * t) ∂lebI L = 0) (j n : ℕ) :
    ∫ t, g t * (sin (freq L (n + 1) * t) * cos (freq L 1 * t) ^ j) ∂lebI L = 0 := by
  induction j generalizing n with
  | zero => simpa using h n
  | succ j ih =>
    cases n with
    | zero =>
      have e : ∀ t, g t * (sin (freq L (0 + 1) * t) * cos (freq L 1 * t) ^ (j + 1)) =
          1 / 2 * (g t * (sin (freq L (1 + 1) * t) * cos (freq L 1 * t) ^ j)) := fun t => by
        have : freq L (1 + 1) * t = 2 * (freq L 1 * t) := by rw [freq_succ_mul]; push_cast; ring
        rw [this, sin_two_mul]; ring
      simp_rw [e]
      rw [integral_const_mul, ih 1, mul_zero]
    | succ n =>
      have e : ∀ t, g t * (sin (freq L (n + 1 + 1) * t) * cos (freq L 1 * t) ^ (j + 1)) =
          1 / 2 * (g t * (sin (freq L (n + 1 + 1 + 1) * t) * cos (freq L 1 * t) ^ j)) +
          1 / 2 * (g t * (sin (freq L (n + 1) * t) * cos (freq L 1 * t) ^ j)) := fun t => by
        have h1 : freq L (n + 1 + 1 + 1) * t = freq L (n + 1 + 1) * t + freq L 1 * t := by
          simp only [freq]; push_cast; ring
        have h2 : freq L (n + 1) * t = freq L (n + 1 + 1) * t - freq L 1 * t := by
          simp only [freq]; push_cast; ring
        rw [h1, h2, sin_add, sin_sub]; ring
      simp_rw [e]
      rw [integral_add, integral_const_mul, integral_const_mul, ih, ih, mul_zero, add_zero]
      · exact (integrable_mul_of_continuous hg (by fun_prop)).const_mul _
      · exact (integrable_mul_of_continuous hg (by fun_prop)).const_mul _

/-- A function orthogonal to every `sin (n π t / L)` is orthogonal to `sin (π t / L) h(t)` for every
continuous `h`. -/
lemma integral_sin_mul_continuous {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hg : Integrable g (lebI L))
    (h : ∀ n, ∫ t, g t * sin (freq L (n + 1) * t) ∂lebI L = 0) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ t, g t * (sin (freq L 1 * t) * f t) ∂lebI L = 0 := by
  have hp : ∀ p : Polynomial ℝ,
      ∫ t, g t * (sin (freq L 1 * t) * p.eval (cos (freq L 1 * t))) ∂lebI L = 0 := fun p => by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_mul_of_continuous hg (by fun_prop)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := integral_sin_mul_cos_pow hg h i 0
    rw [← mul_zero (p.coeff i), ← this, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun t => by simp only [zero_add]; ring)
  by_contra hne
  set I := ∫ t, g t * (sin (freq L 1 * t) * f t) ∂lebI L with hI
  have hI0 : 0 < |I| := abs_pos.2 hne
  set C := ∫ t, |g t| ∂lebI L with hC
  have hC0 : 0 ≤ C := integral_nonneg fun t => abs_nonneg _
  have hq : 0 < |I| / (C + 1) := by positivity
  obtain ⟨p, hp1⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun x => f (arccos x / freq L 1)) (hf.comp (continuous_arccos.div_const _)).continuousOn _ hq
  have hμ := freq_pos hL 0
  have key : ∀ᵐ t ∂lebI L, ‖g t * (sin (freq L 1 * t) * f t) -
      g t * (sin (freq L 1 * t) * p.eval (cos (freq L 1 * t)))‖ ≤ |I| / (C + 1) * |g t| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 := hp1 (cos (freq L 1 * t)) ⟨neg_one_le_cos _, cos_le_one _⟩
    have h2 : freq L 1 * t ≤ π := by
      have := freq_mul_length hL.ne' 1
      simp only [Nat.cast_one, one_mul] at this
      rw [← this]
      exact mul_le_mul_of_nonneg_left ht.2 hμ.le
    rw [arccos_cos (mul_nonneg hμ.le ht.1.le) h2, mul_div_cancel_left₀ _ hμ.ne'] at h1
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_comm (|I| / (C + 1))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_sub_comm]
    calc _ ≤ 1 * |p.eval (cos (freq L 1 * t)) - f t| :=
          mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1.le
  have h1 := norm_integral_le_of_norm_le (hg.abs.const_mul (|I| / (C + 1))) key
  rw [integral_sub (integrable_mul_of_continuous hg (by fun_prop))
    (integrable_mul_of_continuous hg (by fun_prop)), hp p, sub_zero, ← hI, integral_const_mul,
    ← hC, Real.norm_eq_abs] at h1
  have h2 : |I| / (C + 1) * C < |I| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The functions `sin (n π t / L)`, `n ≥ 1`, are complete on `[0, L]`. -/
theorem ae_eq_zero_of_integral_sin {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hg : Integrable g (lebI L))
    (h : ∀ n, ∫ t, g t * sin (freq L (n + 1) * t) ∂lebI L = 0) : g =ᵐ[lebI L] 0 := by
  have h1 : Integrable (fun t => g t * sin (freq L 1 * t)) (lebI L) :=
    integrable_mul_of_continuous hg (by fun_prop)
  have h2 := ae_eq_zero_of_integral_contDiff_smul_eq_zero h1.locallyIntegrable fun f hf _ => by
    rw [← integral_sin_mul_continuous hL hg h hf.continuous]
    exact integral_congr_ae (.of_forall fun t => by simp only [smul_eq_mul]; ring)
  filter_upwards [h2, ae_restrict_mem measurableSet_Ioc,
    (ae_restrict_of_ae (Measure.ae_ne volume L) : ∀ᵐ t ∂lebI L, t ≠ L)] with t h3 h4 h5
  refine (mul_eq_zero.1 h3).resolve_right (sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
  · exact mul_pos (freq_pos hL 0) h4.1
  · have := freq_mul_length hL.ne' 1
    simp only [Nat.cast_one, one_mul] at this
    rw [← this]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_ne h4.2 h5) (freq_pos hL 0)

/-- The normalized sine functions `√(2/L) sin (n π t / L)`, indexed from `n = 1`. -/
noncomputable def nsin (L : ℝ) (n : ℕ) (t : ℝ) : ℝ := √(2 / L) * sin (freq L (n + 1) * t)

@[fun_prop] lemma continuous_nsin (L : ℝ) (n : ℕ) : Continuous (nsin L n) := by
  unfold nsin; fun_prop

lemma memLp_of_continuous {L : ℝ} {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 (lebI L) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t (Ioc_subset_Icc_self ht)

/-- The normalized sine functions are an orthonormal basis of `L²(0, L)`. -/
theorem isL2Basis_nsin {L : ℝ} (hL : 0 < L) : IsL2Basis (lebI L) (nsin L) where
  memLp n := memLp_of_continuous (continuous_nsin L n)
  ortho m n := by
    rw [← intervalIntegral.integral_of_le hL.le]
    have e : ∀ t, nsin L m t * nsin L n t =
        2 / L * (sin (freq L (m + 1) * t) * sin (freq L (n + 1) * t)) := fun t => by
      rw [nsin, nsin, mul_mul_mul_comm, mul_self_sqrt (by positivity)]
    simp_rw [e, intervalIntegral.integral_const_mul]
    split_ifs with hmn
    · subst hmn
      have hμ := (freq_pos hL m).ne'
      have := intervalIntegral.integral_comp_mul_left (a := 0) (b := L) (fun x => sin x ^ 2) hμ
      simp_rw [← sq]
      rw [this, integral_sin_sq, sin_freq_mul_length hL, freq_mul_length hL.ne', freq]
      simp
      field_simp
    · have hd : ∀ (n : ℕ) (t : ℝ), HasDerivAt (fun t => sin (freq L (n + 1) * t))
          (freq L (n + 1) * cos (freq L (n + 1) * t)) t := fun n t => by
        have := ((hasDerivAt_id t).const_mul (freq L (n + 1))).sin
        convert! this using 1; simp only [id]; ring
      have hd' : ∀ (n : ℕ) (t : ℝ), HasDerivAt (fun t => freq L (n + 1) * cos (freq L (n + 1) * t))
          (-freq L (n + 1) ^ 2 * sin (freq L (n + 1) * t)) t := fun n t => by
        have := (((hasDerivAt_id t).const_mul (freq L (n + 1))).cos).const_mul (freq L (n + 1))
        convert! this using 1; simp only [id]; ring
      rw [integral_mul_eq_zero (a := -freq L (m + 1) ^ 2) (b := -freq L (n + 1) ^ 2) ?_
        (hd m) (hd' m) (hd n) (hd' n) (by simp) (by simp [sin_freq_mul_length hL]), mul_zero]
      intro h
      have h1 := (pow_left_inj₀ (freq_pos hL m).le (freq_pos hL n).le two_ne_zero).1
        (neg_injective h)
      exact hmn (by simpa using (freq_strictMono hL).injective h1)
  complete f hf h := by
    refine ae_eq_zero_of_integral_sin hL (hf.integrable one_le_two) fun n => ?_
    have h1 : √(2 / L) ≠ 0 := by positivity
    have h2 := h n
    have e : ∀ t, f t * nsin L n t = √(2 / L) * (f t * sin (freq L (n + 1) * t)) := fun t => by
      rw [nsin]; ring
    simp_rw [e, integral_const_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left h1

end RecencyOperator
