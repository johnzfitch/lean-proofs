/-
"The Measure Deformation Bridge", Sections 1.1 and 1.2: the Plancherel theorem with the density
`ξ tanh(πξ) = π⁻¹ |c(ξ)|^{-2}` for the functions on the hyperbolic plane that depend only on the
distance from `i`. `RadialL2.lean` extends the transform `𝒮` to an isometry of `L²((1,∞), 2π dc)`
into `L²((0,∞), (1/2π) ξ tanh(πξ) dξ)`. Here it is proved that this isometry is onto
(`radialTransform_surjective`), so it is unitary (`radialPlancherel`).

Proof. The function `(2c+2)^{-(n+1)}` has the Abel transform `κ_n (2cosh(t/2))^{-(2n+1)}` at
`c = cosh t`, with a constant `κ_n > 0`. So its transform is `κ_n σ̂(ξ)`, with the symbol
`σ̂ = |Γ(k/2+iξ)|²/Γ(k)` of the paper for `k = 2n+1`. This is `π/cosh(πξ)` times a polynomial of
degree `n` in `ξ²`. A function `h` that is orthogonal to all of them has the property that all
moments of `h(ξ) ξ tanh(πξ)/cosh(πξ)` vanish. Such a function has exponential decay in the mean, so
its Fourier transform vanishes (`ae_zero_of_moments`), and `h = 0`.
-/
import MeasureDeformation.RadialL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MeasureDeformation

open MeasureTheory Filter Topology Set EichlerKernel
open scoped ContDiff UpperHalfPlane ENNReal

/-! ### A function with exponential decay is determined by its moments -/

/-- A function on `ℝ` whose Fourier transform vanishes is zero almost everywhere. -/
lemma ae_zero_of_fhat {u : ℝ → ℂ} (hu : Integrable u) (h : ∀ ξ, fhat u ξ = 0) :
    u =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hu.locallyIntegrable fun g hg hc => ?_
  set G : ℝ → ℂ := fun x => (g x : ℂ) with hG
  have hGs : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hg
  have hGc : HasCompactSupport G := hc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hn : ∀ η t : ℝ, ‖Complex.exp (-(η * t * Complex.I))‖ = 1 := fun η t => by
    rw [show (-(η * t * Complex.I) : ℂ) = ((-(η * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hi : Integrable (fun p : ℝ × ℝ =>
      fhat G p.1 * Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * Complex.I)) * u p.2)
      ((volume : Measure ℝ).prod volume) := by
    have h1 : Integrable (fhat G) := by simpa using integrable_pow_fhat hGs hGc 0
    refine ((h1.mul_prod hu).mul_bdd (g := fun p : ℝ × ℝ =>
      Complex.exp (-(p.1 * p.2 * Complex.I))) (c := 1) (by fun_prop)
      (.of_forall fun p => (hn _ _).le)).congr (.of_forall fun p => ?_)
    simp only; ring
  have h2 : (2 * Real.pi : ℂ) * ∫ t : ℝ, g t • u t = 0 := by
    rw [← integral_const_mul]
    have h3 : ∀ t : ℝ, (2 * Real.pi : ℂ) * (g t • u t) =
        ∫ η : ℝ, fhat G η * Complex.exp (-(η * t * Complex.I)) * u t := fun t => by
      rw [integral_mul_const, ← fhat_inversion hGs hGc, Complex.real_smul]; ring
    simp_rw [h3]
    rw [← integral_integral_swap (f := fun η t : ℝ =>
      fhat G η * Complex.exp (-(η * t * Complex.I)) * u t) hi]
    refine integral_eq_zero_of_ae (.of_forall fun η => ?_)
    have h4 := h (-η)
    rw [fhat] at h4
    simp only [Pi.zero_apply]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    refine mul_eq_zero_of_right _ (Eq.trans ?_ h4)
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only
    rw [mul_comm]; congr 2; push_cast; ring
  exact (mul_eq_zero.1 h2).resolve_left (by simp [Real.pi_ne_zero])

/-- If all integrals `∫ u ξ^m e^{itξ}` vanish for one `t`, then they vanish for `t + s`,
`|s| ≤ 1`. -/
lemma moments_shift {u : ℝ → ℂ} (hu : AEStronglyMeasurable u)
    (hi : ∀ m : ℕ, Integrable fun ξ : ℝ => ‖u ξ‖ * (|ξ| ^ m * Real.exp |ξ|)) {t : ℝ}
    (h0 : ∀ m : ℕ, ∫ ξ : ℝ, u ξ * ξ ^ m * Complex.exp (t * ξ * Complex.I) = 0) {s : ℝ}
    (hs : |s| ≤ 1) (m : ℕ) :
    ∫ ξ : ℝ, u ξ * ξ ^ m * Complex.exp (((t + s : ℝ) : ℂ) * ξ * Complex.I) = 0 := by
  have hn : ∀ ξ : ℝ, ‖Complex.exp (t * ξ * Complex.I)‖ = 1 := fun ξ => by
    rw [show (t * ξ * Complex.I : ℂ) = ((t * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h1 := hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun (j : ℕ) (ξ : ℝ) => u ξ * ξ ^ m * Complex.exp (t * ξ * Complex.I) *
      ((s * ξ * Complex.I) ^ j / j.factorial))
    (f := fun ξ : ℝ => u ξ * ξ ^ m * Complex.exp (((t + s : ℝ) : ℂ) * ξ * Complex.I))
    (fun j ξ => ‖u ξ‖ * |ξ| ^ m * (|ξ| ^ j / j.factorial))
    (fun j => ((hu.mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop))
    (fun j => .of_forall fun ξ => ?_)
    (.of_forall fun ξ => (Real.summable_pow_div_factorial _).mul_left _) ?_
    (.of_forall fun ξ => ?_)
  · refine h1.unique ?_
    have h2 : ∀ j : ℕ, ∫ ξ : ℝ, u ξ * ξ ^ m * Complex.exp (t * ξ * Complex.I) *
        ((s * ξ * Complex.I) ^ j / j.factorial) = 0 := fun j => by
      have h3 : ∀ ξ : ℝ, u ξ * ξ ^ m * Complex.exp (t * ξ * Complex.I) *
          ((s * ξ * Complex.I) ^ j / j.factorial) = ((s * Complex.I) ^ j / j.factorial) *
            (u ξ * ξ ^ (m + j) * Complex.exp (t * ξ * Complex.I)) := fun ξ => by
        rw [pow_add, mul_right_comm (s : ℂ), mul_pow _ (ξ : ℂ)]; ring
      simp_rw [h3]
      rw [integral_const_mul, h0, mul_zero]
    simp_rw [h2]
    exact hasSum_zero
  · rw [norm_mul, norm_mul, norm_mul, hn, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_natCast]
    have : |s| * |ξ| ≤ |ξ| := mul_le_of_le_one_left (abs_nonneg _) hs
    gcongr
  · refine (hi m).congr (.of_forall fun ξ => ?_)
    simp only
    rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp |ξ|).tsum_eq, ← Real.exp_eq_exp_ℝ]
    ring
  · have h2 := (NormedSpace.expSeries_div_hasSum_exp (s * ξ * Complex.I)).mul_left
      (u ξ * ξ ^ m * Complex.exp (t * ξ * Complex.I))
    rw [← Complex.exp_eq_exp_ℂ, mul_assoc _ (Complex.exp _), ← Complex.exp_add] at h2
    convert h2 using 3
    push_cast; ring

/-- **A function with exponential decay whose moments vanish is zero.** -/
theorem ae_zero_of_moments {u : ℝ → ℂ} (hu : AEStronglyMeasurable u)
    (hi : ∀ m : ℕ, Integrable fun ξ : ℝ => ‖u ξ‖ * (|ξ| ^ m * Real.exp |ξ|))
    (h0 : ∀ m : ℕ, ∫ ξ : ℝ, u ξ * ξ ^ m = 0) : u =ᵐ[volume] 0 := by
  have hui : Integrable u := by
    refine (hi 0).mono' hu (.of_forall fun ξ => ?_)
    rw [pow_zero, one_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (abs_nonneg _))
  refine ae_zero_of_fhat hui fun t => ?_
  set N : ℕ := ⌈|t|⌉₊ + 1 with hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hs : |t / N| ≤ 1 := by
    rw [abs_div, abs_of_pos hN0, div_le_one hN0, hN]
    push_cast
    linarith [Nat.le_ceil |t|]
  have h1 : ∀ n : ℕ, ∀ m : ℕ, ∫ ξ : ℝ, u ξ * ξ ^ m *
      Complex.exp (((n * (t / N) : ℝ) : ℂ) * ξ * Complex.I) = 0 := fun n => by
    induction n with
    | zero => intro m; simpa using h0 m
    | succ n ih =>
      intro m
      have h2 := moments_shift hu hi ih hs m
      rwa [show (n : ℝ) * (t / N) + t / N = ((n + 1 : ℕ) : ℝ) * (t / N) by push_cast; ring] at h2
  have h2 := h1 N 0
  rw [mul_div_cancel₀ _ hN0.ne'] at h2
  simpa [fhat] using h2

/-! ### The functions `(2c+2)^{-(n+1)}` -/

/-- The function `(2c+2)^{-(n+1)}`. -/
noncomputable def radPow (n : ℕ) (c : ℝ) : ℝ := ((2 * c + 2) ^ (n + 1))⁻¹

/-- The constant `κ_n = ∫ (1+x²)^{-(n+1)} dx`. -/
noncomputable def kap (n : ℕ) : ℝ := ∫ x : ℝ, ((1 + x ^ 2) ^ (n + 1))⁻¹

lemma integrable_kap (n : ℕ) : Integrable fun x : ℝ => ((1 + x ^ 2) ^ (n + 1))⁻¹ := by
  refine integrable_inv_one_add_sq.mono' (Continuous.aestronglyMeasurable (.inv₀ (by fun_prop)
    fun x => by positivity)) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (le_self_pow₀ (by nlinarith [sq_nonneg x]) n.succ_ne_zero)

lemma kap_pos (n : ℕ) : 0 < kap n := by
  refine (integral_pos_iff_support_of_nonneg (fun x => by positivity) (integrable_kap n)).2 ?_
  have : Function.support (fun x : ℝ => ((1 + x ^ 2) ^ (n + 1))⁻¹) = univ :=
    eq_univ_of_forall fun x => (by positivity : ((1 + x ^ 2) ^ (n + 1))⁻¹ ≠ 0)
  rw [this]
  simp

/-- The Abel transform of `(2c+2)^{-(n+1)}` at `cosh t` is `κ_n (2cosh(t/2))^{-(2n+1)}`. -/
lemma integral_radPow (n : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ => radPow n (Real.cosh t + x ^ 2 / 2)) ∧
    ∫ x : ℝ, radPow n (Real.cosh t + x ^ 2 / 2) = kap n * ptFun (2 * n + 1) t := by
  set A := 2 * Real.cosh (t / 2) with hA
  have hA0 : 0 < A := by have := Real.cosh_pos (t / 2); positivity
  have h1 : ∀ x : ℝ, radPow n (Real.cosh t + x ^ 2 / 2) =
      (A ^ (2 * n + 2))⁻¹ * ((1 + (x / A) ^ 2) ^ (n + 1))⁻¹ := fun x => by
    have h2 : Real.cosh t = 2 * Real.cosh (t / 2) ^ 2 - 1 := by
      have := Real.cosh_two_mul (t / 2)
      have h3 := Real.cosh_sq (t / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith
    have h3 : 2 * (Real.cosh t + x ^ 2 / 2) + 2 = A ^ 2 * (1 + (x / A) ^ 2) := by
      have : A ^ 2 * (1 + (x / A) ^ 2) = A ^ 2 + x ^ 2 := by field_simp
      rw [this, h2, hA]; ring
    rw [radPow, h3, mul_pow, mul_inv, ← pow_mul]
    congr 3
  simp_rw [h1]
  refine ⟨((integrable_kap n).comp_div hA0.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ => ((1 + x ^ 2) ^ (n + 1))⁻¹) A,
    abs_of_pos hA0, smul_eq_mul, kap, ptFun, ← hA,
    show (-(2 * n + 1) : ℝ) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hA0.le,
    Real.rpow_natCast]
  field_simp
  ring

lemma radPow_nonneg (n : ℕ) {c : ℝ} (hc : -1 ≤ c) : 0 ≤ radPow n c :=
  inv_nonneg.2 (pow_nonneg (by linarith) _)

lemma radPow_le (n : ℕ) {c : ℝ} (hc : 1 ≤ c) : radPow n c ≤ c⁻¹ := by
  refine inv_anti₀ (by linarith) ?_
  exact (by linarith : c ≤ 2 * c + 2).trans (le_self_pow₀ (by linarith) n.succ_ne_zero)

lemma measurable_radPow (n : ℕ) : Measurable (radPow n) := by unfold radPow; fun_prop

lemma ae_radMeasure : ∀ᵐ c ∂radMeasure, 1 < c :=
  (Measure.smul_absolutelyContinuous).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma memLp_radPow (n : ℕ) : MemLp (fun c => (radPow n c : ℂ)) 2 radMeasure := by
  have hm : AEStronglyMeasurable (fun c => (radPow n c : ℂ)) radMeasure :=
    (Complex.measurable_ofReal.comp (measurable_radPow n)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have h1 : IntegrableOn (fun c : ℝ => c ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have h2 : Integrable (fun c : ℝ => c ^ (-2 : ℝ)) radMeasure :=
    h1.smul_measure ENNReal.ofReal_ne_top
  refine h2.mono' (hm.norm.pow 2) ?_
  filter_upwards [ae_radMeasure] with c hc
  have h3 := radPow_nonneg n (by linarith : -1 ≤ c)
  rw [Real.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_of_nonneg h3,
    Real.rpow_neg (by linarith), Real.rpow_two, ← inv_pow]
  exact pow_le_pow_left₀ h3 (radPow_le n hc.le) 2

/-- The function `(2c+2)^{-(n+1)}` with a smooth cut-off at `0` and at `m + 1`. -/
noncomputable def cutPow (n m : ℕ) (c : ℝ) : ℂ :=
  ((Real.smoothTransition c * Real.smoothTransition (m + 1 - c) * radPow n c : ℝ) : ℂ)

lemma cutPow_eq_zero {n m : ℕ} {c : ℝ} (hc : c ≤ 0) : cutPow n m c = 0 := by
  rw [cutPow, Real.smoothTransition.zero_of_nonpos hc, zero_mul, zero_mul, Complex.ofReal_zero]

lemma contDiff_cutPow (n m : ℕ) : ContDiff ℝ ∞ (cutPow n m) := by
  refine contDiff_iff_contDiffAt.2 fun c => ?_
  rcases lt_or_ge c 0 with hc | hc
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hc] with x hx
    exact cutPow_eq_zero (mem_Iio.1 hx).le
  · have h1 : (2 * c + 2) ^ (n + 1) ≠ 0 := by positivity
    refine Complex.ofRealCLM.contDiff.contDiffAt.comp c (((Real.smoothTransition.contDiffAt).mul
      (Real.smoothTransition.contDiff.contDiffAt.comp c (by fun_prop))).mul ?_)
    exact ContDiffAt.inv (by fun_prop) h1

lemma hasCompactSupport_cutPow (n m : ℕ) : HasCompactSupport (cutPow n m) := by
  refine .intro (isCompact_Icc (a := (0 : ℝ)) (b := m + 1)) fun c hc => ?_
  rcases lt_or_ge c 0 with h | h
  · exact cutPow_eq_zero h.le
  · have h1 : (m : ℝ) + 1 < c := lt_of_not_ge fun h2 => hc ⟨h, h2⟩
    rw [cutPow, Real.smoothTransition.zero_of_nonpos (by linarith : (m : ℝ) + 1 - c ≤ 0),
      mul_zero, zero_mul, Complex.ofReal_zero]

lemma norm_cutPow_le (n m : ℕ) {c : ℝ} (hc : 1 ≤ c) : ‖cutPow n m c‖ ≤ radPow n c := by
  have h1 := radPow_nonneg n (by linarith : -1 ≤ c)
  have h2 := Real.smoothTransition.nonneg ((m : ℝ) + 1 - c)
  rw [cutPow, Complex.norm_real, Real.smoothTransition.one_of_one_le hc, one_mul,
    Real.norm_of_nonneg (mul_nonneg h2 h1)]
  exact mul_le_of_le_one_left h1 (Real.smoothTransition.le_one _)

lemma tendsto_cutPow (n : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun m => cutPow n m c) atTop (𝓝 (radPow n c : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈c⌉₊] with m hm
  have h1 : c ≤ m := (Nat.le_ceil c).trans (Nat.cast_le.2 hm)
  rw [cutPow, Real.smoothTransition.one_of_one_le hc,
    Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul]

/-- The transforms of the functions with a cut-off tend to `κ_n σ̂(ξ)`, `k = 2n+1`. -/
lemma tendsto_selberg_cutPow (n : ℕ) (ξ : ℝ) :
    Tendsto (fun m => selberg (cutPow n m) ξ) atTop
      (𝓝 ((kap n * symb (2 * n + 1) ξ : ℝ) : ℂ)) := by
  have hk : (0 : ℝ) < 2 * n + 1 := by positivity
  have h1 : ((kap n * symb (2 * n + 1) ξ : ℝ) : ℂ) =
      ∫ t : ℝ, ((kap n * ptFun (2 * n + 1) t : ℝ) : ℂ) * Complex.exp (ξ * t * Complex.I) := by
    have h2 := integral_ptFun_exp hk (-ξ)
    rw [symb_neg] at h2
    rw [Complex.ofReal_mul, ← h2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only
    push_cast
    rw [mul_assoc]; congr 3; ring
  simp_rw [selberg_eq (contDiff_cutPow n _).continuous (hasCompactSupport_cutPow n _)]
  rw [h1]
  have hge : ∀ t x : ℝ, 1 ≤ Real.cosh t + x ^ 2 / 2 := fun t x => by
    have := Real.one_le_cosh t; have := sq_nonneg x; linarith
  refine tendsto_integral_of_dominated_convergence (fun t => kap n * ptFun (2 * n + 1) t)
    (fun m => ?_) ((integrable_ptFun hk).const_mul _) (fun m => .of_forall fun t => ?_)
    (.of_forall fun t => ?_)
  · exact (((continuous_abelTr (contDiff_cutPow n m).continuous
      (hasCompactSupport_cutPow n m)).comp Real.continuous_cosh).mul
        (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, show (ξ * t * Complex.I : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← (integral_radPow n t).2]
    exact norm_integral_le_of_norm_le (integral_radPow n t).1
      (.of_forall fun x => norm_cutPow_le n m (hge t x))
  · refine Tendsto.mul_const _ ?_
    rw [← (integral_radPow n t).2, ← integral_complex_ofReal]
    exact tendsto_integral_of_dominated_convergence (fun x => radPow n (Real.cosh t + x ^ 2 / 2))
      (fun m => (integrable_shift (contDiff_cutPow n m).continuous (hasCompactSupport_cutPow n m)
        _).aestronglyMeasurable) (integral_radPow n t).1
      (fun m => .of_forall fun x => norm_cutPow_le n m (hge t x))
      (.of_forall fun x => tendsto_cutPow n (hge t x))

lemma memLp_cutPow (n m : ℕ) : MemLp (cutPow n m) 2 radMeasure :=
  (contDiff_cutPow n m).continuous.memLp_of_hasCompactSupport (hasCompactSupport_cutPow n m)

lemma tendsto_toLp_cutPow (n : ℕ) : Tendsto (fun m => (memLp_cutPow n m).toLp _) atTop
    (𝓝 ((memLp_radPow n).toLp _)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ m, ‖(memLp_cutPow n m).toLp _ - (memLp_radPow n).toLp _‖ ^ 2 =
      ∫ c, ‖cutPow n m c - radPow n c‖ ^ 2 ∂radMeasure := fun m => by
    rw [← MemLp.toLp_sub, norm_toLp_sq]; rfl
  have h2 : Tendsto (fun m => ∫ c, ‖cutPow n m c - radPow n c‖ ^ 2 ∂radMeasure) atTop
      (𝓝 (∫ _, 0 ∂radMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun c => 4 * ‖(radPow n c : ℂ)‖ ^ 2)
      (fun m => ((memLp_cutPow n m).sub (memLp_radPow n)).aestronglyMeasurable.norm.pow 2)
      (((memLp_two_iff_integrable_sq_norm (memLp_radPow n).aestronglyMeasurable).1
        (memLp_radPow n)).const_mul 4) (fun m => ?_) ?_
    · filter_upwards [ae_radMeasure] with c hc
      have h3 := norm_cutPow_le n m hc.le
      have h4 : ‖(radPow n c : ℂ)‖ = radPow n c := by
        rw [Complex.norm_real, Real.norm_of_nonneg (radPow_nonneg n (by linarith))]
      have h5 := (norm_sub_le (cutPow n m c) (radPow n c : ℂ)).trans (add_le_add h3 h4.le)
      rw [Real.norm_of_nonneg (by positivity), h4]
      calc ‖cutPow n m c - radPow n c‖ ^ 2 ≤ (radPow n c + radPow n c) ^ 2 := by gcongr
        _ = _ := by ring
    · filter_upwards [ae_radMeasure] with c hc
      have h3 := ((tendsto_cutPow n hc.le).sub_const (radPow n c : ℂ)).norm.pow 2
      simpa using h3
  simp_rw [← h1] at h2
  rw [integral_zero] at h2
  have h3 := h2.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h3

/-- **The transform of `(2c+2)^{-(n+1)}` is `κ_n |Γ(n+½+iξ)|²/Γ(2n+1)`.** -/
theorem radialTransform_radPow (n : ℕ) : radialTransform ((memLp_radPow n).toLp _)
    =ᵐ[planchMeasure] fun ξ => ((kap n * symb (2 * n + 1) ξ : ℝ) : ℂ) := by
  have h1 := (radialTransform.continuous.tendsto _).comp (tendsto_toLp_cutPow n)
  obtain ⟨ns, hns, h2⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h3 : ∀ᵐ ξ ∂planchMeasure, ∀ m,
      radialTransform ((memLp_cutPow n m).toLp _) ξ = selberg (cutPow n m) ξ :=
    ae_all_iff.2 fun m => radialTransform_test (contDiff_cutPow n m)
      (hasCompactSupport_cutPow n m) (memLp_cutPow n m)
  filter_upwards [h2, h3] with ξ h4 h5
  refine tendsto_nhds_unique h4 ?_
  simp only [Function.comp, h5]
  exact (tendsto_selberg_cutPow n ξ).comp hns.tendsto_atTop

/-! ### The symbol for odd `k` -/

/-- The polynomial `∏_{j<n} (ξ² + (j+½)²)`. -/
noncomputable def oddPoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, ξ => oddPoly n ξ * (ξ ^ 2 + ((n : ℝ) + 1 / 2) ^ 2)

/-- `|Γ(n+½+iξ)|² = (π/cosh πξ) ∏_{j<n} (ξ² + (j+½)²)`. -/
lemma symb_odd (n : ℕ) (ξ : ℝ) :
    symb (2 * n + 1) ξ * Real.Gamma (2 * n + 1) = symb 1 ξ * oddPoly n ξ := by
  induction n with
  | zero => simp [oddPoly]
  | succ n ih =>
    have hG : ∀ m : ℕ, symb (2 * m + 1) ξ * Real.Gamma (2 * m + 1) =
        ‖Complex.Gamma ((m : ℂ) + 1 / 2 + ξ * Complex.I)‖ ^ 2 := fun m => by
      rw [symb, div_mul_cancel₀ _ (Real.Gamma_pos_of_pos (by positivity)).ne']
      congr 4; push_cast; ring
    rw [oddPoly, ← mul_assoc, ← ih, hG, hG]
    have h1 : ((n : ℂ) + 1 / 2 + ξ * Complex.I) ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have h2 : (((n + 1 : ℕ) : ℂ) + 1 / 2 + ξ * Complex.I) =
        ((n : ℂ) + 1 / 2 + ξ * Complex.I) + 1 := by push_cast; ring
    have h3 : ‖((n : ℂ) + 1 / 2 + ξ * Complex.I)‖ ^ 2 = ξ ^ 2 + ((n : ℝ) + 1 / 2) ^ 2 := by
      rw [show ((n : ℂ) + 1 / 2 + ξ * Complex.I) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) + ξ * Complex.I by
        push_cast; ring, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; ring
    rw [h2, Complex.Gamma_add_one _ h1, norm_mul, mul_pow, h3]; ring

lemma symb_one (ξ : ℝ) : symb 1 ξ = Real.pi / Real.cosh (Real.pi * ξ) := by
  rw [symb, Real.Gamma_one, div_one, ← norm_Gamma_half ξ]; congr 4; push_cast; ring

/-- `σ̂(ξ) ≤ 2π e^{-πξ}` for `k = 1`. -/
lemma symb_one_le (ξ : ℝ) : symb 1 ξ ≤ 2 * Real.pi * Real.exp (-(Real.pi * ξ)) := by
  have h3 : Real.exp (Real.pi * ξ) ≤ 2 * Real.cosh (Real.pi * ξ) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(Real.pi * ξ))]
  have h4 := Real.exp_pos (Real.pi * ξ)
  rw [symb_one, Real.exp_neg, div_le_iff₀ (Real.cosh_pos _)]
  have h5 : 2 * Real.pi * (Real.exp (Real.pi * ξ))⁻¹ * Real.cosh (Real.pi * ξ) =
      Real.pi * ((2 * Real.cosh (Real.pi * ξ)) / Real.exp (Real.pi * ξ)) := by ring
  rw [h5]
  exact le_mul_of_one_le_right Real.pi_pos.le ((one_le_div h4).2 h3)

/-! ### The isometry is onto -/

/-- `σ̂(ξ) e^{2ξ}`, `k = 1`, is square integrable for the Plancherel measure. -/
lemma memLp_symb_exp :
    MemLp (fun ξ : ℝ => ((symb 1 ξ * Real.exp (2 * ξ) : ℝ) : ℂ)) 2 planchMeasure := by
  have hc : Continuous fun ξ : ℝ => ((symb 1 ξ * Real.exp (2 * ξ) : ℝ) : ℂ) := by
    simp_rw [symb_one]
    exact Complex.continuous_ofReal.comp ((continuous_const.div (by fun_prop)
      fun ξ => (Real.cosh_pos _).ne').mul (by fun_prop))
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    (integrable_planchMeasure.2 ?_)
  have h1 : IntegrableOn (fun ξ : ℝ => 4 * Real.pi ^ 2 * Real.exp (-(1 * ξ))) (Ioi 0) :=
    (integrableOn_exp_neg one_pos).const_mul _
  refine h1.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    have := hc.measurable
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ : 0 < ξ := hξ
    have h2 := symb_one_le ξ
    have h3 := (symb_pos one_pos ξ).le
    have h4 : 1 / (2 * Real.pi) * (ξ * Real.tanh (Real.pi * ξ)) ≤ Real.exp ξ := by
      have h5 : 1 / (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Real.two_le_pi]
      refine (mul_le_of_le_one_left (mul_tanh_nonneg ξ) h5).trans ?_
      refine (mul_le_of_le_one_right hξ.le ((le_abs_self _).trans
        (Real.abs_tanh_lt_one _).le)).trans ?_
      linarith [Real.add_one_le_exp ξ]
    rw [norm_smul, Real.norm_of_nonneg (density_nonneg ξ), Real.norm_of_nonneg (by positivity),
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc 1 / (2 * Real.pi) * (ξ * Real.tanh (Real.pi * ξ)) * (symb 1 ξ * Real.exp (2 * ξ)) ^ 2
        ≤ Real.exp ξ * (2 * Real.pi * Real.exp (-(Real.pi * ξ)) * Real.exp (2 * ξ)) ^ 2 := by
          gcongr
      _ = 4 * Real.pi ^ 2 * Real.exp (ξ + (2 * (-(Real.pi * ξ)) + 2 * (2 * ξ))) := by
          rw [Real.exp_add, Real.exp_add, two_mul (-(Real.pi * ξ)), Real.exp_add (-(Real.pi * ξ)),
            two_mul (2 * ξ), Real.exp_add (2 * ξ)]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          nlinarith [Real.pi_gt_three]

/-- An element `h` of `L²` that is orthogonal to the image of the isometry is zero. -/
lemma eq_zero_of_orthogonal {h : Lp ℂ 2 planchMeasure}
    (horth : ∀ g, inner ℂ (radialTransform g) h = 0) : h = 0 := by
  set ρ : ℝ → ℝ := fun ξ => 1 / (2 * Real.pi) * (ξ * Real.tanh (Real.pi * ξ)) with hρ
  set w : ℝ → ℂ := fun ξ => ρ ξ • ((symb 1 ξ : ℂ) * h ξ) with hw
  -- `w` with exponential weights
  have hexp : IntegrableOn (fun ξ : ℝ => w ξ * Real.exp (2 * ξ)) (Ioi 0) := by
    have h1 := integrable_planchMeasure.1 (memLp_symb_exp.integrable_mul (Lp.memLp h))
    refine h1.congr (.of_forall fun ξ => ?_)
    simp only [hw, hρ, Pi.mul_apply, Complex.real_smul]
    push_cast; ring
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioi 0)) := by
    have h1 := hexp.aestronglyMeasurable.mul (g := fun ξ : ℝ => ((Real.exp (-(2 * ξ)) : ℝ) : ℂ))
      (by fun_prop)
    refine h1.congr (.of_forall fun ξ => ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, mul_one]
  have hmon : ∀ m : ℕ, IntegrableOn (fun ξ : ℝ => w ξ * (ξ : ℂ) ^ m * Real.exp ξ) (Ioi 0) :=
    fun m => by
      refine (hexp.norm.const_mul (m.factorial : ℝ)).mono'
        ((hwm.mul (by fun_prop)).mul (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have hξ : 0 < ξ := hξ
      have h1 := Real.pow_div_factorial_le_exp ξ hξ.le m
      rw [div_le_iff₀ (by positivity)] at h1
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hξ.le, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, two_mul, Real.exp_add]
      calc ‖w ξ‖ * ξ ^ m * Real.exp ξ ≤ ‖w ξ‖ * (Real.exp ξ * m.factorial) * Real.exp ξ := by
            gcongr
        _ = _ := by ring
  have hmon' : ∀ m : ℕ, IntegrableOn (fun ξ : ℝ => w ξ * (ξ : ℂ) ^ m) (Ioi 0) := fun m => by
    refine (hmon m).norm.mono' (hwm.mul (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    rw [norm_mul (w ξ * (ξ : ℂ) ^ m), Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mem_Ioi.1 hξ).le)
  -- the products with `oddPoly`
  have hint : ∀ n m : ℕ, IntegrableOn
      (fun ξ : ℝ => w ξ * (ξ : ℂ) ^ m * (oddPoly n ξ : ℂ)) (Ioi 0) := fun n => by
    induction n with
    | zero => intro m; simpa [oddPoly] using hmon' m
    | succ n ih =>
      intro m
      refine ((ih (m + 2)).add ((ih m).mul_const
        ((((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ))).congr (.of_forall fun ξ => ?_)
      simp only [Pi.add_apply, oddPoly]
      push_cast; ring
  have hzero : ∀ n : ℕ, ∫ ξ in Ioi (0 : ℝ), w ξ * (oddPoly n ξ : ℂ) = 0 := fun n => by
    have h1 := horth ((memLp_radPow n).toLp _)
    rw [L2.inner_def, integral_congr_ae (g := fun ξ =>
      (kap n : ℂ) * ((symb (2 * n + 1) ξ : ℂ) * h ξ))] at h1
    · rw [integral_const_mul, integral_planchMeasure] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 (kap_pos n).ne')
      have h3 : ∀ ξ : ℝ, w ξ * (oddPoly n ξ : ℂ) = (Real.Gamma (2 * n + 1) : ℂ) *
          (ρ ξ • ((symb (2 * n + 1) ξ : ℂ) * h ξ)) := fun ξ => by
        have h4 := congrArg (fun x : ℝ => (x : ℂ)) (symb_odd n ξ)
        simp only [Complex.ofReal_mul] at h4
        simp only [hw, Complex.real_smul]
        linear_combination (-(ρ ξ : ℂ) * h ξ) * h4
      simp_rw [h3]
      rw [integral_const_mul, h2, mul_zero]
    · filter_upwards [radialTransform_radPow n] with ξ hξ
      rw [hξ, RCLike.inner_apply, Complex.conj_ofReal]
      push_cast; ring
  have heven : ∀ j n : ℕ, ∫ ξ in Ioi (0 : ℝ), w ξ * (ξ : ℂ) ^ (2 * j) * (oddPoly n ξ : ℂ) = 0 :=
    fun j => by
      induction j with
      | zero => intro n; simpa using hzero n
      | succ j ih =>
        intro n
        have h1 : ∀ ξ : ℝ, w ξ * (ξ : ℂ) ^ (2 * (j + 1)) * (oddPoly n ξ : ℂ) =
            w ξ * (ξ : ℂ) ^ (2 * j) * (oddPoly (n + 1) ξ : ℂ) -
              w ξ * (ξ : ℂ) ^ (2 * j) * (oddPoly n ξ : ℂ) *
                ((((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) := fun ξ => by
          simp only [oddPoly]; push_cast; ring
        simp_rw [h1]
        rw [integral_sub (hint _ _) ((hint _ _).mul_const _), integral_mul_const, ih, ih, zero_mul,
          sub_zero]
  -- the even extension
  have hu : (fun ξ => w |ξ|) =ᵐ[volume] 0 := by
    refine ae_zero_of_moments ?_ (fun m => ?_) (fun m => ?_)
    · have h1 := (integrable_comp_abs (hmon' 0)).aestronglyMeasurable
      simpa using h1
    · refine (integrable_comp_abs (hmon m)).norm.congr (.of_forall fun ξ => ?_)
      simp only
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    · rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · have h1 := integral_comp_abs' (hmon' (2 * j))
        have h2 := heven j 0
        simp only [oddPoly, Complex.ofReal_one, mul_one] at h2
        rw [h2, mul_zero] at h1
        rw [← h1]
        refine integral_congr_ae (.of_forall fun ξ => ?_)
        simp only
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, pow_mul, pow_mul, sq_abs]
      · have h1 := integral_neg_eq_self (fun ξ : ℝ => w |ξ| * (ξ : ℂ) ^ (2 * j + 1)) volume
        have h2 : ∀ ξ : ℝ, w |-ξ| * ((-ξ : ℝ) : ℂ) ^ (2 * j + 1) =
            -(w |ξ| * (ξ : ℂ) ^ (2 * j + 1)) := fun ξ => by
          rw [abs_neg, Complex.ofReal_neg, Odd.neg_pow ⟨j, rfl⟩, mul_neg]
        simp_rw [h2] at h1
        rw [integral_neg] at h1
        exact self_eq_neg.1 h1.symm
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hpos : ∀ᵐ ξ ∂planchMeasure, 0 < ξ :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [planchMeasure_ac.ae_le hu, hpos] with ξ h1 h2
  simp only [hw, abs_of_pos h2, Pi.zero_apply, Complex.real_smul] at h1
  have h3 : ρ ξ ≠ 0 := by
    have h4 : 0 < Real.tanh (Real.pi * ξ) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (mul_pos Real.pi_pos h2)) (Real.cosh_pos _)
    simp only [hρ]
    positivity
  have h4 := (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 h3)
  exact (mul_eq_zero.1 h4).resolve_left (Complex.ofReal_ne_zero.2 (symb_pos one_pos ξ).ne')

/-- The transform on `L²` is onto. -/
theorem radialTransform_surjective : Function.Surjective radialTransform := by
  have hcl : IsClosed (LinearMap.range radialTransform.toLinearMap :
      Set (Lp ℂ 2 planchMeasure)) := by
    rw [LinearMap.coe_range]
    exact radialTransform.isometry.isClosedEmbedding.isClosed_range
  have h1 : (LinearMap.range radialTransform.toLinearMap)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun h hh => eq_zero_of_orthogonal fun g => ?_
    exact (Submodule.mem_orthogonal _ _).1 hh _ ⟨g, rfl⟩
  have h2 := Submodule.topologicalClosure_eq_top_iff.2 h1
  rw [hcl.submodule_topologicalClosure_eq] at h2
  exact LinearMap.range_eq_top.1 h2

/-- **The Plancherel theorem with the density `ξ tanh(πξ)`** (Section 1.2), for the functions that
depend only on the distance from `i`: the transform `𝒮` extends to a unitary map of
`L²((1,∞), 2π dc)` onto `L²((0,∞), (1/2π) ξ tanh(πξ) dξ)`. By `measurePreserving_cosh_dist` the
first space is the space of the functions of `cosh d(z, i)` in `L²` of the hyperbolic plane, and by
`planchMeasure_eq` the second measure is `(1/2π²) |c(ξ)|^{-2} dξ`. -/
noncomputable def radialPlancherel : Lp ℂ 2 radMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 planchMeasure :=
  LinearIsometryEquiv.ofSurjective radialTransform radialTransform_surjective

/-- On a smooth function with compact support the unitary map is
`(𝒮f)(ξ) = ∫ f(cosh d(z, i)) y^{1/2+iξ} dx dy/y²`. -/
theorem radialPlancherel_test {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hm : MemLp f 2 radMeasure) : radialPlancherel (hm.toLp f) =ᵐ[planchMeasure] selberg f :=
  radialTransform_test hf hc hm

end MeasureDeformation
