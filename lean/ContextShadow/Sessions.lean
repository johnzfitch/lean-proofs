/-
"Every Context Casts a Shadow", Definition 4.5, Theorem 4.6, Proposition 4.11 and Theorem 4.16: the
session shadow, its Eichler integral, the constant phase on the imaginary axis, and the regularized
least-squares problem of the shadow tokens.

Theorem 4.6 needs `k ≥ 0`: `session_bound_fails` shows that the bound is false for `k = -1`. Two
statements on Proposition 4.11 are proved here: for coefficients `b_n ≥ 0` the terms of the
quadrature sum have a common phase at `x = 0`, and `x = 0` is the only value at which the phase of
the kernel is constant. The case of arbitrary coefficients and the comparison of the second
derivatives are in `AxisPhase.lean`.
-/
import ContextShadow.Maass
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate Real

/-! ### The session shadow and its Eichler integral -/

variable {ι : Type*} [Fintype ι]

/-- The complex conjugate of a vector, coordinate by coordinate. -/
noncomputable def conjVec (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => conj (v i)

lemma norm_conjVec (v : EuclideanSpace ℂ ι) : ‖conjVec v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, conjVec]

/-- **Definition 4.5.** The session shadow: the step function `Σ_j h_j 1_{[y_{j-1}, y_j)}` with
values `h_1, …, h_N` on the intervals between `y_0 < y_1 < ⋯ < y_N`. -/
noncomputable def sessionShadow (N : ℕ) (r : ℕ → ℝ) (h : ℕ → EuclideanSpace ℂ ι) (t : ℝ) :
    EuclideanSpace ℂ ι :=
  ∑ j ∈ Finset.range N, (Ico (r j) (r (j + 1))).indicator (fun _ => h (j + 1)) t

/-- The session period integral of equation (19),
`c_k i^{1-k} Σ_j conj(h_j) ∫_{y_{j-1}}^{y_j} (t+y)^{-k} dt`. -/
noncomputable def sessionIntegral (k : ℝ) (N : ℕ) (r : ℕ → ℝ) (h : ℕ → EuclideanSpace ℂ ι)
    (y : ℝ) : EuclideanSpace ℂ ι :=
  (ck k * I ^ (1 - (k : ℂ))) •
    ∑ j ∈ Finset.range N, ((∫ t in r j..r (j + 1), (t + y) ^ (-k) : ℝ) : ℂ) • conjVec (h (j + 1))

lemma intervalIntegrable_shift_rpow (p : ℝ) {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 < y) :
    IntervalIntegrable (fun t : ℝ => (t + y) ^ p) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  have h1 : 0 ≤ t := (le_min ha hb).trans ht.1
  have h2 : t + y ≠ 0 := by positivity
  exact (ContinuousAt.rpow_const (f := fun t : ℝ => t + y) (by fun_prop)
    (Or.inl h2)).continuousWithinAt

section

variable {k : ℝ} {N : ℕ} {r : ℕ → ℝ} (h : ℕ → EuclideanSpace ℂ ι)

lemma partition_nonneg (h0 : 0 ≤ r 0) (hr : StrictMonoOn r (Iic N)) {j : ℕ} (hj : j ≤ N) :
    0 ≤ r j :=
  h0.trans (hr.monotoneOn (mem_Iic.2 (Nat.zero_le N)) (mem_Iic.2 hj) (Nat.zero_le j))

/-- **Theorem 4.6.** Let `0 ≤ y_0 < y_1 < ⋯ < y_N = 1` and `k ≥ 0`. For every `y > 0` the integrals
that define the session period integral exist, and
`‖G(iy)‖ ≤ |c_k| max_j ‖h_j‖ y^{-k}`. -/
theorem session_bound (hk : 0 ≤ k) (hN : 1 ≤ N) (h0 : 0 ≤ r 0) (hr : StrictMonoOn r (Iic N))
    (h1 : r N = 1) {y : ℝ} (hy : 0 < y) :
    (∀ j < N, IntervalIntegrable (fun t : ℝ => (t + y) ^ (-k)) volume (r j) (r (j + 1))) ∧
    ‖sessionIntegral k N r h y‖ ≤ ‖ck k‖ *
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.2 hN) (fun j => ‖h j‖) * y ^ (-k) := by
  have hint : ∀ j < N,
      IntervalIntegrable (fun t : ℝ => (t + y) ^ (-k)) volume (r j) (r (j + 1)) := fun j hj =>
    intervalIntegrable_shift_rpow _ (partition_nonneg h0 hr hj.le) (partition_nonneg h0 hr hj) hy
  refine ⟨hint, ?_⟩
  set H := (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.2 hN) (fun j => ‖h j‖) with hH
  have hHj : ∀ j < N, ‖h (j + 1)‖ ≤ H := fun j hj =>
    Finset.le_sup' (fun j => ‖h j‖) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hHj 0 (by omega))
  have hI : ‖I ^ (1 - (k : ℂ))‖ = 1 := by
    have : (1 - (k : ℂ)) = ((1 - k : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_cpow_real, norm_I, Real.one_rpow]
  have hstep : ∀ j < N, r j ≤ r (j + 1) := fun j hj =>
    (hr (mem_Iic.2 hj.le) (mem_Iic.2 hj) (Nat.lt_succ_self j)).le
  have hterm : ∀ j ∈ Finset.range N,
      ‖((∫ t in r j..r (j + 1), (t + y) ^ (-k) : ℝ) : ℂ) • conjVec (h (j + 1))‖ ≤
        (r (j + 1) - r j) * (y ^ (-k) * H) := by
    intro j hj
    have hj : j < N := Finset.mem_range.1 hj
    rw [norm_smul, norm_conjVec, norm_real]
    have h2 : ‖∫ t in r j..r (j + 1), (t + y) ^ (-k)‖ ≤ y ^ (-k) * |r (j + 1) - r j| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le (hstep j hj)] at ht
      have h3 : 0 ≤ t := (partition_nonneg h0 hr hj.le).trans ht.1.le
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos hy (by linarith) (by linarith)
    rw [abs_of_nonneg (sub_nonneg.2 (hstep j hj))] at h2
    calc _ ≤ (y ^ (-k) * (r (j + 1) - r j)) * H :=
          mul_le_mul h2 (hHj j hj) (norm_nonneg _)
            (mul_nonneg (by positivity) (sub_nonneg.2 (hstep j hj)))
      _ = _ := by ring
  rw [sessionIntegral, norm_smul, norm_mul, hI, mul_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc _ ≤ ∑ j ∈ Finset.range N, (r (j + 1) - r j) * (y ^ (-k) * H) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (r N - r 0) * (y ^ (-k) * H) := by rw [← Finset.sum_mul, Finset.sum_range_sub]
    _ ≤ 1 * (y ^ (-k) * H) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = H * y ^ (-k) := by ring

/-- The session period integral is the Eichler integral of the step function of Definition 4.5 over
the whole axis: `c_k i^{1-k} ∫_0^∞ (t+y)^{-k} conj(g(it)) dt`. -/
theorem sessionIntegral_eq (h0 : 0 ≤ r 0) (hr : StrictMonoOn r (Iic N)) {y : ℝ} (hy : 0 < y) :
    sessionIntegral k N r h y = (ck k * I ^ (1 - (k : ℂ))) •
      ∫ t in Ioi (0 : ℝ), (((t + y) ^ (-k) : ℝ) : ℂ) • conjVec (sessionShadow N r h t) := by
  have hstep : ∀ j < N, r j ≤ r (j + 1) := fun j hj =>
    (hr (mem_Iic.2 hj.le) (mem_Iic.2 hj) (Nat.lt_succ_self j)).le
  have hsum : ∀ t, conjVec (sessionShadow N r h t) = ∑ j ∈ Finset.range N,
      (Ico (r j) (r (j + 1))).indicator (fun _ => conjVec (h (j + 1))) t := by
    intro t
    ext i
    simp only [conjVec, sessionShadow, WithLp.ofLp_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ht : t ∈ Ico (r j) (r (j + 1))
    · simp [indicator_of_mem ht]
    · simp [indicator_of_notMem ht]
  have hterm : ∀ j : ℕ, ∀ t, (((t + y) ^ (-k) : ℝ) : ℂ) •
      (Ico (r j) (r (j + 1))).indicator (fun _ => conjVec (h (j + 1))) t =
      (Ico (r j) (r (j + 1))).indicator
        (fun t => (((t + y) ^ (-k) : ℝ) : ℂ) • conjVec (h (j + 1))) t := by
    intro j t
    by_cases ht : t ∈ Ico (r j) (r (j + 1))
    · simp [indicator_of_mem ht]
    · simp [indicator_of_notMem ht]
  have hint : ∀ j < N, IntegrableOn
      (fun t : ℝ => (((t + y) ^ (-k) : ℝ) : ℂ) • conjVec (h (j + 1))) (Ico (r j) (r (j + 1))) := by
    intro j hj
    have h1 := (intervalIntegrable_iff_integrableOn_Ico_of_le (hstep j hj)).1
      (intervalIntegrable_shift_rpow (-k) (partition_nonneg h0 hr hj.le)
        (partition_nonneg h0 hr hj) hy)
    exact (h1.ofReal (𝕜 := ℂ)).smul_const _
  rw [sessionIntegral]
  congr 1
  simp_rw [hsum, Finset.smul_sum, hterm]
  rw [integral_finsetSum _ fun j hj => ((integrable_indicator_iff measurableSet_Ico).2
    (hint j (Finset.mem_range.1 hj))).integrableOn]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j < N := Finset.mem_range.1 hj
  have hsub : Ico (r j) (r (j + 1)) ⊆ Ici 0 := fun t ht =>
    (partition_nonneg h0 hr hj.le).trans ht.1
  rw [← integral_Ici_eq_integral_Ioi, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.2 hsub, integral_smul_const, intervalIntegral.integral_of_le (hstep j hj),
    ← integral_Ico_eq_integral_Ioc]
  congr 1
  exact (integral_ofReal (𝕜 := ℂ)).symm

end

/-- **Theorem 4.6 needs `k ≥ 0`.** For `k = -1`, one session `h_1 = 1` on `[0, 1)` and `y = 1/10`,
the left side is `0.6 |c_k|` and the bound is `0.1 |c_k|`. -/
theorem session_bound_fails : ∃ (r : ℕ → ℝ) (h : ℕ → EuclideanSpace ℂ (Fin 1)) (y : ℝ), 0 < y ∧
    0 ≤ r 0 ∧ StrictMonoOn r (Iic 1) ∧ r 1 = 1 ∧ ‖sessionIntegral (-1) 1 r h y‖ =
      3 / 5 * ‖ck (-1)‖ ∧ ‖ck (-1)‖ * ‖h 1‖ * y ^ (-(-1) : ℝ) = 1 / 10 * ‖ck (-1)‖ ∧
    ‖ck (-1)‖ * ‖h 1‖ * y ^ (-(-1) : ℝ) < ‖sessionIntegral (-1) 1 r h y‖ := by
  have hnorm : ∀ v : EuclideanSpace ℂ (Fin 1), ‖v‖ = ‖v 0‖ := by
    intro v
    simp [EuclideanSpace.norm_eq]
  have hI : ‖I ^ (1 - ((-1 : ℝ) : ℂ))‖ = 1 := by
    rw [show (1 - ((-1 : ℝ) : ℂ)) = ((2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, norm_I,
      Real.one_rpow]
  have hint : ∫ t in ((0 : ℕ) : ℝ)..((0 + 1 : ℕ) : ℝ), (t + 1 / 10) ^ (-(-1) : ℝ) = 3 / 5 := by
    simp only [neg_neg, Real.rpow_one]
    rw [intervalIntegral.integral_add (by simp) (by simp)]
    norm_num
  have hval : ‖sessionIntegral (ι := Fin 1) (-1) 1 (fun j => (j : ℝ))
      (fun _ => WithLp.toLp 2 fun _ => 1) (1 / 10)‖ = 3 / 5 * ‖ck (-1)‖ := by
    rw [sessionIntegral, Finset.sum_range_one, hint, norm_smul, norm_mul, hI, mul_one, norm_smul,
      norm_conjVec, hnorm, norm_real]
    norm_num
    ring
  have hck : 0 < ‖ck (-1)‖ := by
    rw [norm_pos_iff, ck, cpow_def_of_ne_zero (by simp)]
    exact exp_ne_zero _
  have hval2 : ‖ck (-1)‖ * ‖(WithLp.toLp 2 fun _ => 1 : EuclideanSpace ℂ (Fin 1))‖ *
      (1 / 10 : ℝ) ^ (-(-1) : ℝ) = 1 / 10 * ‖ck (-1)‖ := by
    rw [hnorm]
    norm_num
    ring
  refine ⟨fun j => j, fun _ => WithLp.toLp 2 fun _ => 1, 1 / 10, by norm_num, by simp,
    Nat.strictMono_cast.strictMonoOn _, by simp, hval, hval2, ?_⟩
  rw [hval, hval2]
  linarith

/-! ### Proposition 4.11 -/

/-- **Proposition 4.11, the cusp-form factor.** Let `g(it) = Σ_n b_n e^{-2πnt}` with `b_n ≥ 0`. On
the imaginary axis the terms `F(y_j) Δ_j`, `F(t) = conj(g(it)) i^{1-k} (t+y)^{-k}`, of the
quadrature sum have one common phase, so nothing cancels: `|Σ_j F(y_j) Δ_j| = Σ_j |F(y_j)| Δ_j`.
The condition `b_n ≥ 0` is an assumption that the paper does not make. It holds for the theta series
`Σ_n e^{2πin²τ}`. It is known, and not proved here, that a nonzero cusp form for a congruence
subgroup never satisfies it. For cusp forms only the statement for the single terms applies
(`axis_expansion` in `AxisPhase.lean`). -/
theorem same_phase {J : Type*} (s : Finset J) (k : ℝ) {g : ℂ → ℂ} {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hg : ∀ t : ℝ, 0 < t → g (t * I) = ((∑' n, b n * Real.exp (-(2 * π * n * t)) : ℝ) : ℂ))
    {t Δ : J → ℝ} (ht : ∀ j ∈ s, 0 < t j) (hΔ : ∀ j ∈ s, 0 ≤ Δ j) {y : ℝ} (hy : 0 < y) :
    ‖∑ j ∈ s, conj (g (t j * I)) * I ^ (1 - (k : ℂ)) * (((t j + y) ^ (-k) : ℝ) : ℂ) * Δ j‖ =
      ∑ j ∈ s, ‖conj (g (t j * I)) * I ^ (1 - (k : ℂ)) * (((t j + y) ^ (-k) : ℝ) : ℂ)‖ * Δ j := by
  have hI : ‖I ^ (1 - (k : ℂ))‖ = 1 := by
    have : (1 - (k : ℂ)) = ((1 - k : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_cpow_real, norm_I, Real.one_rpow]
  set G : ℝ → ℝ := fun t => ∑' n, b n * Real.exp (-(2 * π * n * t)) with hG
  have hG0 : ∀ t, 0 ≤ G t := fun t => tsum_nonneg fun n => mul_nonneg (hb n) (Real.exp_pos _).le
  have h1 : ∀ j ∈ s, conj (g (t j * I)) * I ^ (1 - (k : ℂ)) * (((t j + y) ^ (-k) : ℝ) : ℂ) =
      I ^ (1 - (k : ℂ)) * ((G (t j) * (t j + y) ^ (-k) : ℝ) : ℂ) := by
    intro j hj
    rw [hg _ (ht j hj), conj_ofReal, ofReal_mul]
    ring
  have h2 : ∀ j ∈ s, 0 ≤ G (t j) * (t j + y) ^ (-k) := fun j hj =>
    mul_nonneg (hG0 _) (Real.rpow_nonneg (add_nonneg (ht j hj).le hy.le) _)
  have h3 : ∑ j ∈ s, conj (g (t j * I)) * I ^ (1 - (k : ℂ)) * (((t j + y) ^ (-k) : ℝ) : ℂ) * Δ j =
      I ^ (1 - (k : ℂ)) * ((∑ j ∈ s, G (t j) * (t j + y) ^ (-k) * Δ j : ℝ) : ℂ) := by
    rw [ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h1 j hj, ofReal_mul _ (Δ j)]
    ring
  rw [h3, norm_mul, hI, one_mul, norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun j hj => mul_nonneg (h2 j hj) (hΔ j hj))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h1 j hj, norm_mul, hI, one_mul, norm_real, Real.norm_of_nonneg (h2 j hj)]

/-- **Proposition 4.11, the kernel.** For `k ≠ 0` and `y ≥ 0` the kernel `(x+i(t+y))^{-k}` has a
phase that does not depend on `t > 0` exactly when `x = 0`. -/
theorem kernel_phase_const_iff {k : ℝ} (hk : k ≠ 0) {y : ℝ} (hy : 0 ≤ y) (x : ℝ) :
    (∃ u : ℂ, ∀ t : ℝ, 0 < t → ∃ r : ℝ, 0 < r ∧
      ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ)) = r * u) ↔ x = 0 := by
  constructor
  · rintro ⟨u, hu⟩
    by_contra hx
    -- the argument of the base is continuous in `t`
    set z : ℝ → ℂ := fun t => (x : ℂ) + ((t + y : ℝ) : ℂ) * I with hz
    have hre : ∀ t, (z t).re = x := fun t => by simp [hz]
    have him : ∀ t, (z t).im = t + y := fun t => by simp [hz]
    have hslit : ∀ t, 0 < t → z t ∈ slitPlane := fun t ht =>
      Or.inr (by rw [him]; linarith)
    have hz0 : ∀ t, 0 < t → z t ≠ 0 := fun t ht => slitPlane_ne_zero (hslit t ht)
    have hcont : ContinuousAt (fun t => arg (z t)) 1 :=
      (continuousAt_arg (hslit 1 one_pos)).comp (by fun_prop)
    -- two values of the phase give an integer
    have hint : ∀ t, 0 < t → ∃ n : ℤ, k * (arg (z t) - arg (z 1)) = n * (2 * π) := by
      intro t ht
      obtain ⟨r, hr, h1⟩ := hu t ht
      obtain ⟨r₁, hr₁, h2⟩ := hu 1 one_pos
      have h3 : ∀ s, 0 < s → z s ^ (-(k : ℂ)) =
          ((‖z s‖ ^ (-k) : ℝ) : ℂ) * exp (-(k * arg (z s) : ℝ) * I) := by
        intro s hs
        rw [cpow_def_of_ne_zero (hz0 s hs), Real.rpow_def_of_pos (norm_pos_iff.2 (hz0 s hs)),
          ofReal_exp, ← Complex.exp_add]
        congr 1
        rw [Complex.log]
        push_cast
        ring
      have h4 : exp (-(k * arg (z t) : ℝ) * I) = exp (-(k * arg (z 1) : ℝ) * I) := by
        have key : ∀ s r : ℝ, 0 < s → 0 < r → z s ^ (-(k : ℂ)) = r * u →
            exp (-(k * arg (z s) : ℝ) * I) = ((‖u‖⁻¹ : ℝ) : ℂ) * u := by
          intro s r hs hr h
          rw [h3 s hs] at h
          have hn : 0 < ‖z s‖ ^ (-k) := Real.rpow_pos_of_pos (norm_pos_iff.2 (hz0 s hs)) _
          have h4 : ‖exp (-(k * arg (z s) : ℝ) * I)‖ = 1 := by
            rw [← ofReal_neg, norm_exp_ofReal_mul_I]
          have h5 := congrArg norm h
          rw [norm_mul, norm_mul, h4, mul_one, norm_real, norm_real, Real.norm_of_nonneg hn.le,
            Real.norm_of_nonneg hr.le] at h5
          rw [h5, ofReal_mul, mul_assoc] at h
          have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
          have hu0 : ‖u‖ ≠ 0 := fun h0 => by rw [h0, mul_zero] at h5; exact hn.ne' h5
          have h6 := mul_left_cancel₀ hr' h
          have h7 : ((‖u‖⁻¹ : ℝ) : ℂ) * u =
              ((‖u‖⁻¹ * ‖u‖ : ℝ) : ℂ) * exp (-(k * arg (z s) : ℝ) * I) := by
            rw [ofReal_mul, mul_assoc, h6]
          rw [h7, inv_mul_cancel₀ hu0, ofReal_one, one_mul]
        rw [key t r ht hr h1, key 1 r₁ one_pos hr₁ h2]
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
      refine ⟨-n, ?_⟩
      have h5 : ((k * arg (z t) : ℝ) : ℂ) = ((k * arg (z 1) - n * (2 * π) : ℝ) : ℂ) := by
        have := mul_right_cancel₀ I_ne_zero
          (show -((k * arg (z t) : ℝ) : ℂ) * I = (-((k * arg (z 1) : ℝ) : ℂ) + n * (2 * π)) * I by
            rw [hn]; ring)
        push_cast at this ⊢
        linear_combination -this
      have h6 := ofReal_injective h5
      push_cast
      linarith
    -- so the argument is constant near `t = 1`
    have hsmall : ∀ᶠ t in 𝓝 (1 : ℝ), |k * (arg (z t) - arg (z 1))| < 2 * π := by
      have h1 : Tendsto (fun t => |k * (arg (z t) - arg (z 1))|) (𝓝 1) (𝓝 0) := by
        have := ((hcont.tendsto.sub_const (arg (z 1))).const_mul k).abs
        simpa using this
      exact h1.eventually (gt_mem_nhds (by positivity))
    have hev : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t ∧ arg (z t) = arg (z 1) := by
      filter_upwards [hsmall, lt_mem_nhds one_pos] with t h1 ht
      refine ⟨ht, ?_⟩
      obtain ⟨n, hn⟩ := hint t ht
      rw [hn, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h1
      have h2 : |(n : ℝ)| < 1 := by
        by_contra h
        have := mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity : 0 ≤ 2 * π)
        linarith
      have h3 : n = 0 := by
        have : |n| < 1 := by exact_mod_cast h2
        exact Int.abs_lt_one_iff.1 this
      rw [h3, Int.cast_zero, zero_mul] at hn
      have := (mul_eq_zero.1 hn).resolve_left hk
      linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨ht, harg⟩ := @hball (1 + δ / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
    -- equal arguments and equal real parts `x ≠ 0` give equal imaginary parts
    rw [Complex.arg_eq_arg_iff (hz0 _ ht) (hz0 1 one_pos)] at harg
    have h1 := congrArg re harg
    have h2 := congrArg im harg
    rw [← ofReal_div, re_ofReal_mul, hre, hre] at h1
    rw [← ofReal_div, im_ofReal_mul, him, him] at h2
    have h3 : ‖z 1‖ / ‖z (1 + δ / 2)‖ = 1 := mul_right_cancel₀ hx (by rw [h1, one_mul])
    rw [h3] at h2
    linarith
  · rintro rfl
    refine ⟨I ^ (-(k : ℂ)), fun t ht => ⟨(t + y) ^ (-k), Real.rpow_pos_of_pos (by linarith) _, ?_⟩⟩
    have h1 : 0 < t + y := by linarith
    rw [ofReal_zero, zero_add, ofReal_mul_cpow h1 I_ne_zero, ofReal_cpow h1.le]
    push_cast
    rfl

/-! ### Theorem 4.16 -/

section Tikhonov

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The objective of equation (23): `‖A σ - G‖² + λ ‖σ‖²`. -/
def tokenObjective (A : E →L[ℝ] F) (G : F) (l : ℝ) (σ : E) : ℝ := ‖A σ - G‖ ^ 2 + l * ‖σ‖ ^ 2

/-- The operator `AᵀA + λ I`. -/
noncomputable def normalOp (A : E →L[ℝ] F) (l : ℝ) : E →L[ℝ] E :=
  (ContinuousLinearMap.adjoint A).comp A + l • ContinuousLinearMap.id ℝ E

open scoped InnerProductSpace

lemma inner_normalOp (A : E →L[ℝ] F) (l : ℝ) (x : E) :
    ⟪normalOp A l x, x⟫_ℝ = ‖A x‖ ^ 2 + l * ‖x‖ ^ 2 := by
  simp only [normalOp, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp

/-- `AᵀA + λ I` is invertible for `λ > 0`. -/
theorem isUnit_normalOp (A : E →L[ℝ] F) {l : ℝ} (hl : 0 < l) : IsUnit (normalOp A l) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨l, hl.le⟩) hl fun x => ?_
  rw [inner_normalOp, Real.norm_of_nonneg (by positivity)]
  have : (0 : ℝ) ≤ ‖A x‖ ^ 2 := by positivity
  change ‖x‖ ^ 2 * l ≤ _
  linarith

/-- The minimizer `(AᵀA + λ I)^{-1} Aᵀ G`. -/
noncomputable def tokenMin (A : E →L[ℝ] F) (G : F) (l : ℝ) : E :=
  Ring.inverse (normalOp A l) (ContinuousLinearMap.adjoint A G)

lemma normalOp_tokenMin (A : E →L[ℝ] F) (G : F) {l : ℝ} (hl : 0 < l) :
    normalOp A l (tokenMin A G l) = ContinuousLinearMap.adjoint A G := by
  have h := Ring.mul_inverse_cancel _ (isUnit_normalOp A hl)
  exact congrArg (fun T : E →L[ℝ] E => T (ContinuousLinearMap.adjoint A G)) h

lemma tokenObjective_eq (A : E →L[ℝ] F) (G : F) {l : ℝ} (hl : 0 < l) (σ : E) :
    tokenObjective A G l σ = tokenObjective A G l (tokenMin A G l) +
      (‖A (σ - tokenMin A G l)‖ ^ 2 + l * ‖σ - tokenMin A G l‖ ^ 2) := by
  set s := tokenMin A G l with hs
  set d := σ - s with hd
  have hσ : σ = s + d := by rw [hd]; abel
  have h1 : ⟪A s, A d⟫_ℝ + l * ⟪s, d⟫_ℝ = ⟪G, A d⟫_ℝ := by
    have := congrArg (fun v => ⟪v, d⟫_ℝ) (normalOp_tokenMin A G hl)
    simp only [normalOp, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      inner_smul_left] at this
    simpa using this
  rw [hσ, tokenObjective, tokenObjective, map_add, add_sub_right_comm, norm_add_sq_real,
    norm_add_sq_real, inner_sub_left]
  linear_combination 2 * h1

/-- **Theorem 4.16.** For `λ > 0` and a bounded linear map `A` between real Hilbert spaces (in the
paper `A` maps the stacked tokens `σ ∈ ℝ^{rd}` to `Σ_c σ_c ∈ ℝ^d`) the objective
`‖A σ - G‖² + λ ‖σ‖²` is strictly convex, `AᵀA + λ I` is invertible, and
`s* = (AᵀA + λ I)^{-1} Aᵀ G` is the unique minimizer. -/
theorem token_wellposed (A : E →L[ℝ] F) (G : F) {l : ℝ} (hl : 0 < l) :
    StrictConvexOn ℝ univ (tokenObjective A G l) ∧ IsUnit (normalOp A l) ∧
    (∀ σ, tokenObjective A G l (tokenMin A G l) ≤ tokenObjective A G l σ) ∧
    ∀ σ, (∀ ρ, tokenObjective A G l σ ≤ tokenObjective A G l ρ) → σ = tokenMin A G l := by
  refine ⟨⟨convex_univ, fun x _ z _ hxz a b ha hb hab => ?_⟩, isUnit_normalOp A hl, fun σ => ?_,
    fun σ hσ => ?_⟩
  · have hpos : 0 < ‖x - z‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hxz)
      positivity
    have h1 : tokenObjective A G l (a • x + b • z) = a * tokenObjective A G l x +
        b * tokenObjective A G l z - a * b * (‖A (x - z)‖ ^ 2 + l * ‖x - z‖ ^ 2) := by
      have e : A (a • x + b • z) - G = a • (A x - G) + b • (A z - G) := by
        rw [map_add, map_smul, map_smul, smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab,
          one_smul]
      have e2 : A (x - z) = (A x - G) - (A z - G) := by rw [map_sub]; abel
      simp only [tokenObjective]
      rw [e, e2]
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial]
      obtain rfl : b = 1 - a := by linarith
      ring
    rw [h1, smul_eq_mul, smul_eq_mul]
    have h2 : 0 < a * b * (‖A (x - z)‖ ^ 2 + l * ‖x - z‖ ^ 2) := by positivity
    linarith
  · rw [tokenObjective_eq A G hl σ]
    have : 0 ≤ ‖A (σ - tokenMin A G l)‖ ^ 2 + l * ‖σ - tokenMin A G l‖ ^ 2 := by positivity
    linarith
  · have h1 := hσ (tokenMin A G l)
    rw [tokenObjective_eq A G hl σ] at h1
    have h2 : 0 ≤ ‖A (σ - tokenMin A G l)‖ ^ 2 := by positivity
    have h3 : l * ‖σ - tokenMin A G l‖ ^ 2 ≤ 0 := by linarith
    have h4 : ‖σ - tokenMin A G l‖ ^ 2 ≤ 0 := by
      by_contra h
      have := mul_pos hl (not_le.1 h)
      linarith
    have h5 : ‖σ - tokenMin A G l‖ = 0 := by
      have := sq_nonneg ‖σ - tokenMin A G l‖
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 this)
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-- The map of Theorem 4.16: the stacked tokens `(σ_1, …, σ_r)` go to `Σ_c σ_c`. -/
noncomputable def sumTokens (r : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    PiLp 2 (fun _ : Fin r => V) →L[ℝ] V :=
  ∑ c, PiLp.proj 2 (fun _ : Fin r => V) c

/-- For the sum map the minimizer is explicit: each of the `r` tokens is `G/(r+λ)`. -/
theorem tokenMin_sumTokens (r : ℕ) (G : F) {l : ℝ} (hl : 0 < l) (c : Fin r) :
    tokenMin (sumTokens r F) G l c = ((r : ℝ) + l)⁻¹ • G := by
  have happ : ∀ x : PiLp 2 (fun _ : Fin r => F), sumTokens r F x = ∑ c, x c := fun x => by
    simp [sumTokens]
  have hadj : ∀ v : F, ContinuousLinearMap.adjoint (sumTokens r F) v =
      WithLp.toLp 2 fun _ => v := by
    intro v
    refine ext_inner_right ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, happ, PiLp.inner_apply, inner_sum]
  have hrl : (r : ℝ) + l ≠ 0 := by positivity
  set s : PiLp 2 (fun _ : Fin r => F) := WithLp.toLp 2 fun _ => ((r : ℝ) + l)⁻¹ • G with hs
  have h1 : normalOp (sumTokens r F) l s = ContinuousLinearMap.adjoint (sumTokens r F) G := by
    simp only [normalOp, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    rw [hadj, hadj, happ]
    ext i
    simp only [hs, PiLp.add_apply, PiLp.smul_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← add_smul, smul_smul, mul_inv_cancel₀ hrl, one_smul]
  have h2 : tokenMin (sumTokens r F) G l = s := by
    rw [tokenMin, ← h1]
    exact congrArg (fun T : PiLp 2 (fun _ : Fin r => F) →L[ℝ] PiLp 2 (fun _ : Fin r => F) => T s)
      (Ring.inverse_mul_cancel _ (isUnit_normalOp (sumTokens r F) hl))
  rw [h2]

end Tikhonov

end ContextShadow
