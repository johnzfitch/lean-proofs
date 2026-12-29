/-
"Identity-Protected Recency Transport", Theorem 5.1: the spectral measure of the vector
`w_k(t) = e^{kt/2} e^{-e^t}` for the operator `-∂² + α²` on `(-L₁, L₂)` with `u' = α u` at both ends
converges weakly, for `L₁, L₂ → ∞`, to `(2π)⁻¹ |Γ(k/2 + iξ)|² dξ` in the variable `λ = α² + ξ²`.

The coefficients `c_n` of `w_k` have the limit `∑ cos(s ξ_n) |c_n|² → ∫ w_k(t) w_k(t + s) dt`
(`tendsto_cos`). The integral is `Γ(k) (2 cosh(s/2))^{-k}`, and this function is the Fourier
transform of `(2π)⁻¹ |Γ(k/2 + iξ)|²`. The formula for the inverse transform is in the library
`EichlerKernel`. Lévy's theorem then gives the weak convergence. The mode `n = 0`, whose eigenvalue
is `0` and not `α²`, does not matter, because its share tends to zero.
-/
import EichlerKernel.Symbol
import Mathlib.Analysis.Fourier.Inversion
import RecencyTransport.Cosine
import RecencyTransport.Levy

namespace RecencyTransport

open Set MeasureTheory ComplexConjugate Filter Topology
open RecencyOperator (eig mode freq nmode)
open EichlerKernel (symb ptFun)
open scoped FourierTransform

variable {k : ℝ}

/-! ### The lowest-weight vector -/

/-- The function `w_k(t) = e^{kt/2} e^{-e^t}`. -/
noncomputable def wk (k t : ℝ) : ℝ := Real.exp (k * t / 2) * Real.exp (-Real.exp t)

lemma integral_exp_exp {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∫ t : ℝ, Real.exp (c * t) * Real.exp (-(r * Real.exp t)) = (1 / r) ^ c * Real.Gamma c := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hc hr,
    ← integral_comp_exp fun y => y ^ (c - 1) * Real.exp (-(r * y))]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h : Real.exp (c * t) = Real.exp t * Real.exp (t * (c - 1)) := by
    rw [← Real.exp_add]; ring_nf
  simp only [smul_eq_mul]
  rw [← Real.exp_mul, h, mul_assoc]

lemma integrable_exp_exp {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Integrable fun t : ℝ => Real.exp (c * t) * Real.exp (-(r * Real.exp t)) := by
  refine .of_integral_ne_zero ?_
  rw [integral_exp_exp hc hr]
  have := Real.Gamma_pos_of_pos hc
  positivity

@[fun_prop] lemma continuous_wk (k : ℝ) : Continuous (wk k) := by unfold wk; fun_prop

lemma wk_sq (k t : ℝ) : wk k t ^ 2 = Real.exp (k * t) * Real.exp (-(2 * Real.exp t)) := by
  rw [wk, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 2 <;> push_cast <;> ring

lemma memLp_wk (hk : 0 < k) : MemLp (fun t => (wk k t : ℂ)) 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, wk_sq] using
    integrable_exp_exp hk two_pos

/-- `w_k` as an element of `L²(ℝ)`. -/
noncomputable def wvec (hk : 0 < k) : LR := (memLp_wk hk).toLp _

lemma wvec_ae (hk : 0 < k) : wvec hk =ᵐ[volume] fun t => (wk k t : ℂ) := (memLp_wk hk).coeFn_toLp

/-- In the variable `y = e^t` the function `w_k` is `y^{k/2} e^{-y}`. -/
lemma wk_log (k : ℝ) {y : ℝ} (hy : 0 < y) : wk k (Real.log y) = y ^ (k / 2) * Real.exp (-y) := by
  rw [wk, Real.exp_log hy, Real.rpow_def_of_pos hy]; ring_nf

/-- `‖w_k‖² = ∫ y^k e^{-2y} dy/y`, the substitution `y = e^t`. -/
lemma integral_wk_sq (k : ℝ) :
    ∫ t, wk k t ^ 2 = ∫ y in Ioi 0, y ^ k * Real.exp (-(2 * y)) / y := by
  rw [← integral_comp_exp]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  rw [wk_sq, ← Real.exp_mul, mul_comm t k, mul_div_cancel₀ _ (Real.exp_pos t).ne']

/-- **Section 5**: `‖w_k‖² = ∫ w_k(t)² dt = 2^{-k} Γ(k)`. For the integral in the variable `y` see
`integral_wk_sq`. -/
theorem norm_wvec_sq (hk : 0 < k) : ‖wvec hk‖ ^ 2 = 2 ^ (-k) * Real.Gamma k ∧
    ∫ t, wk k t ^ 2 = 2 ^ (-k) * Real.Gamma k := by
  have h : ∫ t, wk k t ^ 2 = 2 ^ (-k) * Real.Gamma k := by
    simp only [wk_sq]
    rw [integral_exp_exp hk two_pos, one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
  refine ⟨?_, h⟩
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (wvec hk)
  rw [L2.inner_def] at h1
  have h2 : ∫ t, inner ℂ ((wvec hk : ℝ → ℂ) t) ((wvec hk : ℝ → ℂ) t) =
      ((∫ t, wk k t ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [wvec_ae hk] with t ht
    rw [ht, RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
  rw [h2, h] at h1
  have h3 : ((‖wvec hk‖ ^ 2 : ℝ) : ℂ) = ((2 ^ (-k) * Real.Gamma k : ℝ) : ℂ) := by
    rw [h1, Complex.ofReal_pow]; rfl
  exact Complex.ofReal_injective h3

/-- **Theorem 5.1**, the Fourier transform of `w_k` is `Γ(k/2 + iξ)`. -/
theorem fourier_wk (hk : 0 < k) (ξ : ℝ) :
    ∫ t, (wk k t : ℂ) * Complex.exp (ξ * t * Complex.I) =
      Complex.Gamma (k / 2 + ξ * Complex.I) := by
  have hre : 0 < (k / 2 + ξ * Complex.I : ℂ).re := by
    have : (k / 2 + ξ * Complex.I : ℂ).re = k / 2 := by simp
    rw [this]; positivity
  rw [Complex.Gamma_eq_integral hre, Complex.GammaIntegral,
    ← integral_comp_exp fun x : ℝ => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (k / 2 + ξ * Complex.I - 1)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'
  simp only [Complex.real_smul]
  rw [Complex.cpow_def_of_ne_zero h, ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, wk,
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp t, mul_right_comm, ← mul_assoc,
    mul_right_comm (Complex.exp t), ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- The autocorrelation of `w_k` is `Γ(k) (2 cosh(s/2))^{-k}`. -/
lemma inner_transl_wvec (hk : 0 < k) (s : ℝ) :
    inner ℂ (wvec hk) (transl s (wvec hk)) = ((Real.Gamma k * ptFun k s : ℝ) : ℂ) := by
  have hr : 0 < 1 + Real.exp s := by positivity
  have h1 : ∀ t, wk k t * wk k (t + s) = Real.exp (k * s / 2) *
      (Real.exp (k * t) * Real.exp (-((1 + Real.exp s) * Real.exp t))) := fun t => by
    rw [wk, wk]
    simp only [← Real.exp_add]
    congr 1; rw [Real.exp_add t s]; ring
  have h2 : ∫ t, wk k t * wk k (t + s) = Real.Gamma k * ptFun k s := by
    simp only [h1]
    rw [integral_const_mul, integral_exp_exp hk hr, one_div, Real.inv_rpow hr.le,
      ← Real.rpow_neg hr.le, ptFun]
    have h3 : 1 + Real.exp s = Real.exp (s / 2) * (2 * Real.cosh (s / 2)) := by
      rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Real.exp_add, ← Real.exp_add]
      ring_nf
      rw [Real.exp_zero, add_comm]
    rw [h3, Real.mul_rpow (Real.exp_pos _).le (EichlerKernel.two_cosh_pos _).le, ← Real.exp_mul,
      ← mul_assoc, ← mul_assoc, ← Real.exp_add, show k * s / 2 + s / 2 * -k = 0 by ring,
      Real.exp_zero, one_mul, mul_comm]
  rw [L2.inner_def, ← h2, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [wvec_ae hk, transl_ae s (wvec hk),
    (measurePreserving_add_right volume s).quasiMeasurePreserving.ae_eq_comp (wvec_ae hk)]
    with t h3 h4 h5
  simp only [Function.comp_apply] at h5
  rw [h3, h4, h5, RCLike.inner_apply, Complex.conj_ofReal]
  push_cast; ring

lemma inner_avg_wvec (hk : 0 < k) (s : ℝ) :
    inner ℂ (wvec hk) (avg s (wvec hk)) = ((Real.Gamma k * ptFun k s : ℝ) : ℂ) := by
  rw [avg_apply, inner_smul_right, inner_add_right, inner_transl_wvec, inner_transl_wvec,
    EichlerKernel.ptFun_neg]
  ring

/-! ### The density -/

/-- The density `(2π)⁻¹ |Γ(k/2 + iξ)|²` of the limit measure. -/
noncomputable def dens (k ξ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2

lemma dens_nonneg (k ξ : ℝ) : 0 ≤ dens k ξ := by unfold dens; positivity

lemma dens_eq (hk : 0 < k) (ξ : ℝ) :
    dens k ξ = (2 * Real.pi)⁻¹ * (Real.Gamma k * symb k ξ) := by
  rw [dens, symb, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hk).ne']

lemma continuous_dens (hk : 0 < k) : Continuous (dens k) := by
  have h1 : Continuous fun ξ : ℝ => Complex.Gamma (k / 2 + ξ * Complex.I) :=
    continuous_iff_continuousAt.2 fun ξ => by
      refine ContinuousAt.comp (f := fun ξ : ℝ => (k / 2 + ξ * Complex.I : ℂ))
        (Complex.continuousAt_Gamma _ fun m hm => ?_) (by fun_prop)
      have h2 := congrArg Complex.re hm
      have h3 : (k / 2 + ξ * Complex.I : ℂ).re = k / 2 := by simp
      rw [h3, Complex.neg_re, Complex.natCast_re] at h2
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  unfold dens
  fun_prop

/-- `|Γ(k/2 + iξ)|²` decreases at least like `1 / ξ²`. -/
lemma dens_le (hk : 0 < k) : ∃ K, ∀ ξ, dens k ξ ≤ K * (1 + ξ ^ 2)⁻¹ := by
  set C := ‖Complex.Gamma (((k / 2 + 1 : ℝ) : ℂ) + (0 : ℝ) * Complex.I)‖ with hC
  set c := min (k ^ 2 / 4) 1 with hc
  have hc0 : 0 < c := lt_min (by positivity) one_pos
  refine ⟨(2 * Real.pi)⁻¹ * (C ^ 2 / c), fun ξ => ?_⟩
  have h0 : ‖(k / 2 + ξ * Complex.I : ℂ)‖ ^ 2 = k ^ 2 / 4 + ξ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (k / 2 + ξ * Complex.I : ℂ).re = k / 2 := by simp
    have h2 : (k / 2 + ξ * Complex.I : ℂ).im = ξ := by simp
    rw [h1, h2]; ring
  have hne : (k / 2 + ξ * Complex.I : ℂ) ≠ 0 := norm_ne_zero_iff.1 fun h => by
    rw [h] at h0
    nlinarith [sq_pos_of_pos hk, sq_nonneg ξ]
  have h1 := EichlerKernel.norm_Gamma_le (x := k / 2 + 1) (ξ := 0) (η := ξ) (by positivity)
    (by rw [abs_zero]; exact abs_nonneg _)
  rw [show (((k / 2 + 1 : ℝ) : ℂ) + ξ * Complex.I) = (k / 2 + ξ * Complex.I) + 1 by push_cast; ring,
    Complex.Gamma_add_one _ hne, norm_mul, ← hC] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, h0] at h2
  have h3 : c * (1 + ξ ^ 2) ≤ k ^ 2 / 4 + ξ ^ 2 := by
    have h4 : c ≤ k ^ 2 / 4 := min_le_left _ _
    have h5 := mul_le_mul_of_nonneg_right (min_le_right (k ^ 2 / 4) 1) (sq_nonneg ξ)
    rw [← hc] at h5
    linarith
  have h4 := (mul_le_mul_of_nonneg_right h3
    (sq_nonneg ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖)).trans h2
  rw [dens, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

lemma integrable_dens (hk : 0 < k) : Integrable (dens k) := by
  obtain ⟨K, hK⟩ := dens_le hk
  refine (integrable_inv_one_add_sq.const_mul K).mono' (continuous_dens hk).aestronglyMeasurable
    (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (dens_nonneg k ξ)]
  exact hK ξ

/-- The Fourier inversion formula for the symbol:
`(2π)⁻¹ ∫ |Γ(k/2 + iξ)|² cos(sξ) dξ = Γ(k) (2 cosh(s/2))^{-k}`. -/
theorem integral_dens_cos (hk : 0 < k) (s : ℝ) :
    ∫ ξ, dens k ξ * Real.cos (s * ξ) = Real.Gamma k * ptFun k s := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hG := (Real.Gamma_pos_of_pos hk).ne'
  have hsymb : ∀ ξ, symb k ξ = 2 * Real.pi * (Real.Gamma k)⁻¹ * dens k ξ := fun ξ => by
    rw [dens_eq hk]; field_simp
  set f : ℝ → ℂ := fun u => (ptFun k u : ℂ) with hf
  have hfc : Continuous f := Complex.continuous_ofReal.comp (EichlerKernel.continuous_ptFun k)
  have hfi : Integrable f := (EichlerKernel.integrable_ptFun hk).ofReal
  have hF : ∀ v, 𝓕 f v = (symb k (2 * Real.pi * v) : ℂ) := fun v => by
    rw [Real.fourier_real_eq_integral_exp_smul, ← EichlerKernel.integral_ptFun_exp hk]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [smul_eq_mul, hf]
    rw [mul_comm]
    congr 2
    push_cast; ring
  have hsi : Integrable (symb k) := by
    rw [show symb k = _ from funext hsymb]; exact (integrable_dens hk).const_mul _
  have hFi : Integrable (𝓕 f) := by
    rw [show 𝓕 f = _ from funext hF]
    exact (hsi.comp_mul_left' hpi).ofReal
  have h1 := hfi.fourierInv_fourier_eq hFi (v := s) hfc.continuousAt
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h1
  have h2 : ∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * -s : ℝ) : ℂ) * Complex.I) • 𝓕 f v =
      ((2 * Real.pi)⁻¹ : ℝ) • ∫ ξ : ℝ, Complex.exp (((s * ξ : ℝ) : ℂ) * Complex.I) * symb k ξ := by
    have h3 := Measure.integral_comp_mul_left
      (fun ξ : ℝ => Complex.exp (((s * ξ : ℝ) : ℂ) * Complex.I) * symb k ξ) (2 * Real.pi)
    rw [abs_of_pos (by positivity)] at h3
    rw [← h3]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [hF, smul_eq_mul]
    congr 3
    push_cast; ring
  rw [h2] at h1
  have h4 : Integrable fun ξ : ℝ => Complex.exp (((s * ξ : ℝ) : ℂ) * Complex.I) * symb k ξ := by
    refine hsi.ofReal.bdd_mul (c := 1) (by fun_prop) (.of_forall fun ξ => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have h5 := congrArg Complex.re h1
  have h6 := Complex.reCLM.integral_comp_comm h4
  rw [Complex.smul_re, ← Complex.reCLM_apply, ← h6, hf, Complex.ofReal_re, smul_eq_mul] at h5
  rw [← h5, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [Complex.reCLM_apply]
  rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, dens_eq hk]
  ring

/-- The total mass of the limit measure is `‖w_k‖²`. -/
theorem integral_dens (hk : 0 < k) : ∫ ξ, dens k ξ = 2 ^ (-k) * Real.Gamma k := by
  have h := integral_dens_cos hk 0
  simp only [zero_mul, Real.cos_zero, mul_one] at h
  rw [h, ptFun, zero_div, Real.cosh_zero, mul_one, mul_comm]

/-! ### The theorem -/

lemma hasSum_inner_diag {a b : ℝ} (hab : a < b) (α : ℝ) {m : ℕ → ℂ} (hm : ∃ C, ∀ n, ‖m n‖ ≤ C)
    (u : L2 a b ℂ) :
    HasSum (fun n => ((‖co (modeL ℂ α hab) n u‖ ^ 2 : ℝ) : ℂ) * m n)
      (inner ℂ u ((isSum_modeL α hab).diag m u)) := by
  have hV := isSum_modeL (E := ℂ) α hab
  have h := hV.hasSum_inner u (hV.diag m u)
  refine h.congr_fun fun n => ?_
  rw [hV.co_diag hm, inner_smul_right, inner_self_eq_norm_sq_to_K, mul_comm]
  push_cast; rfl

/-- **Theorem 5.1**, for sequences of intervals `(x_j, y_j)` with `x_j → -∞` and `y_j → ∞`. -/
theorem limit_symbol_seq (hk : 0 < k) (α : ℝ) {F : ℝ → ℂ} (hF : ContinuousOn F (Ici 0)) {C : ℝ}
    (hC : ∀ x, 0 ≤ x → ‖F x‖ ≤ C) {x y : ℕ → ℝ} (hxy : ∀ j, x j < y j)
    (hx : Tendsto x atTop atBot) (hy : Tendsto y atTop atTop) :
    Tendsto (fun j => inner ℂ (cut (x j) (y j) (wvec hk))
      (fc ℂ α α (hxy j) F (cut (x j) (y j) (wvec hk)))) atTop
      (𝓝 (∫ ξ, (dens k ξ : ℂ) * F (α ^ 2 + ξ ^ 2))) := by
  set q : ℕ → ℕ → ℝ := fun j n =>
    ‖co (modeL ℂ α (hxy j)) n (cut (x j) (y j) (wvec hk))‖ ^ 2 with hq
  set G : ℝ → ℂ := fun ξ => F (α ^ 2 + ξ ^ 2) with hG
  have hG1 : ∀ ξ, ‖G ξ‖ ≤ C := fun ξ => hC _ (by positivity)
  have hGc : Continuous G := hF.comp_continuous (by fun_prop) fun ξ => mem_Ici.2 (by positivity)
  have hpos : 0 < ∫ t, dens k t := by
    rw [integral_dens hk]
    have := Real.Gamma_pos_of_pos hk
    positivity
  have hcos : ∀ s, Tendsto (fun j => ∑' n, q j n * Real.cos (s * freq (y j - x j) n)) atTop
      (𝓝 (∫ t, dens k t * Real.cos (s * t))) := fun s => by
    have h1 := (Complex.continuous_re.tendsto _).comp (tendsto_cos α s hxy hx hy (wvec hk))
    rw [inner_avg_wvec, Complex.ofReal_re, ← integral_dens_cos hk] at h1
    refine h1.congr fun j => ?_
    have h2 := (hasSum_inner_diag (hxy j) α ⟨1, norm_cos_le (y j - x j) s⟩
      (cut (x j) (y j) (wvec hk))).mapL Complex.reCLM
    refine (h2.congr_fun fun n => ?_).tsum_eq.symm
    rw [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
  have key := discrete_levy_density (q := q) (x := fun j n => freq (y j - x j) n)
    (fun j n => sq_nonneg _) (fun j => (isSum_modeL α (hxy j)).hasSum_norm_sq _) (dens_nonneg k)
    (continuous_dens hk).measurable (integrable_dens hk) hpos hcos hGc ⟨C, hG1⟩
    (fun t => by simp only [hG, neg_sq])
  have h0 : Tendsto (fun j => (q j 0 : ℂ) * (F 0 - F (α ^ 2))) atTop (𝓝 0) := by
    have h1 := ((Complex.continuous_ofReal.tendsto _).comp
      (protected_share α hxy hx hy (wvec hk))).mul_const (F 0 - F (α ^ 2))
    rw [Complex.ofReal_zero, zero_mul] at h1
    refine h1.congr fun j => ?_
    rw [Function.comp_apply, proj_apply, LinearIsometry.norm_map]
  have h2 := key.add h0
  rw [add_zero] at h2
  refine h2.congr fun j => ?_
  have hB : BddSpec α α (x j) (y j) F := ⟨C, fun n => hC _ (eig_nonneg (sub_pos.2 (hxy j)) α n)⟩
  have h3 := hasSum_inner_diag (hxy j) α hB (cut (x j) (y j) (wvec hk))
  have h4 := h3.sub (hasSum_ite_eq 0 ((q j 0 : ℂ) * (F 0 - F (α ^ 2))))
  have h5 : HasSum (fun n => (q j n : ℂ) * G (freq (y j - x j) n)) _ :=
    h4.congr_fun fun n => by
      cases n with
      | zero => simp [hG, hq, eig, freq]; ring
      | succ n => simp [hG, hq, eig]
  rw [h5.tsum_eq, sub_add_cancel]
  rfl

/-- **Theorem 5.1** (limit symbol). Let `k > 0`, and let `F` be bounded and continuous on `[0, ∞)`.
For `L₁, L₂ → ∞` the number `⟨F(H) w_k, w_k⟩`, where `H` is the operator `-∂² + α²` on
`L²(-L₁, L₂)` with `u' = α u` at both ends, tends to
`(2π)⁻¹ ∫ F(α² + ξ²) |Γ(k/2 + iξ)|² dξ`. The paper has `α = (k - 1) / 2`; here `α` is arbitrary. The
inner product of Mathlib is linear in the second argument. -/
theorem limit_symbol (hk : 0 < k) (α : ℝ) {F : ℝ → ℂ} (hF : ContinuousOn F (Ici 0))
    (hC : ∃ C, ∀ x, 0 ≤ x → ‖F x‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, 0 < R ∧ ∀ (L₁ L₂ : ℝ) (h : -L₁ < L₂), R ≤ L₁ → R ≤ L₂ →
      ‖inner ℂ (cut (-L₁) L₂ (wvec hk)) (fc ℂ α α h F (cut (-L₁) L₂ (wvec hk))) -
        (2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ, F (α ^ 2 + ξ ^ 2) *
          (‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ : ℂ) ^ 2‖ < ε := by
  obtain ⟨C, hC⟩ := hC
  have e : (2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ, F (α ^ 2 + ξ ^ 2) *
      (‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ : ℂ) ^ 2 =
      ∫ ξ, (dens k ξ : ℂ) * F (α ^ 2 + ξ ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [dens]
    push_cast; ring
  rw [e]
  by_contra! h
  choose L₁ L₂ h1 h2 h3 h4 using fun n : ℕ => h (n + 1) (by positivity)
  have hn : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have key := limit_symbol_seq hk α hF hC h1
    (tendsto_neg_atTop_atBot.comp (tendsto_atTop_mono h2 hn)) (tendsto_atTop_mono h3 hn)
  obtain ⟨n, h5⟩ := ((Metric.tendsto_nhds.1 key) ε hε).exists
  rw [dist_eq_norm] at h5
  exact absurd h5 (not_lt.2 (h4 n))

/-! ### A fixed end, and the decay of the density -/

/-- **Section 5**, "both ends have to recede": the case `F = 1` of the limit. The limit value in
Theorem 5.1 exceeds `⟨w_k, w_k⟩` on the interval `(-L₁, L₂)` by the mass of `w_k²` outside the
interval, and the mass on each side is positive. -/
theorem both_ends (hk : 0 < k) (α : ℝ) {L₁ L₂ : ℝ} (h : -L₁ < L₂) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ ξ : ℝ, (‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ : ℂ) ^ 2) -
      inner ℂ (cut (-L₁) L₂ (wvec hk)) (fc ℂ α α h (fun _ => 1) (cut (-L₁) L₂ (wvec hk))) =
        ((∫ t in Iic (-L₁), wk k t ^ 2) + ∫ t in Ioi L₂, wk k t ^ 2 : ℝ) ∧
    0 < ∫ t in Iic (-L₁), wk k t ^ 2 ∧ 0 < ∫ t in Ioi L₂, wk k t ^ 2 := by
  have hi : Integrable fun t => wk k t ^ 2 := by
    simp only [wk_sq]; exact integrable_exp_exp hk two_pos
  have hp : ∀ t, 0 < wk k t ^ 2 := fun t => by unfold wk; positivity
  have h1 : (2 * Real.pi : ℂ)⁻¹ * (∫ ξ : ℝ, (‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ : ℂ) ^ 2) =
      ((∫ t, wk k t ^ 2 : ℝ) : ℂ) := by
    rw [(norm_wvec_sq hk).2, ← integral_dens hk, ← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [dens]; push_cast; ring
  have h2 : inner ℂ (cut (-L₁) L₂ (wvec hk)) (fc ℂ α α h (fun _ => 1) (cut (-L₁) L₂ (wvec hk))) =
      ((∫ t in Ioc (-L₁) L₂, wk k t ^ 2 : ℝ) : ℂ) := by
    rw [(fc_hom (E := ℂ) (α := α) (β := α) h (F := fun _ => 1) (G := fun _ => 1)
      ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ 1).2.2.2.1, one_apply_eq_self,
      L2.inner_def,
      ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [cut_ae (-L₁) L₂ (wvec hk), ae_restrict_of_ae (wvec_ae hk)] with t h3 h4
    rw [h3, h4, RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
  have h3 : ∫ t, wk k t ^ 2 = (∫ t in Iic (-L₁), wk k t ^ 2) +
      ((∫ t in Ioc (-L₁) L₂, wk k t ^ 2) + ∫ t in Ioi L₂, wk k t ^ 2) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn
      hi.integrableOn, Ioc_union_Ioi_eq_Ioi h.le, ← compl_Iic,
      integral_add_compl measurableSet_Iic hi]
  have h4 : ∀ s : Set ℝ, MeasurableSet s → volume s ≠ 0 → 0 < ∫ t in s, wk k t ^ 2 :=
    fun s hs h5 => by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun t => (hp t).le) hi.integrableOn,
        show (Function.support fun t => wk k t ^ 2) = univ from
          eq_univ_of_forall fun t => (hp t).ne', univ_inter]
      exact pos_iff_ne_zero.2 h5
  refine ⟨?_, h4 _ measurableSet_Iic (by simp), h4 _ measurableSet_Ioi (by simp)⟩
  rw [h1, h2, h3]; push_cast; ring

/-- **Section 5**: "If the left end stays fixed, the limit is ... different." For a fixed left end
`-L₁` and `F = 1` the limit is the integral of `w_k²` over `(-L₁, ∞)`. It is less than the value of
Theorem 5.1. So the limit measure has a smaller total mass. That it is the spectral measure of the
problem on the half-line is not proved here. -/
theorem left_end_fixed (hk : 0 < k) (α L₁ : ℝ) {y : ℕ → ℝ} (h : ∀ j, -L₁ < y j)
    (hy : Tendsto y atTop atTop) :
    Tendsto (fun j => inner ℂ (cut (-L₁) (y j) (wvec hk))
      (fc ℂ α α (h j) (fun _ => 1) (cut (-L₁) (y j) (wvec hk)))) atTop
      (𝓝 ((∫ t in Ioi (-L₁), wk k t ^ 2 : ℝ) : ℂ)) ∧
    ∫ t in Ioi (-L₁), wk k t ^ 2 <
      (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 := by
  have hi : Integrable fun t => wk k t ^ 2 := by
    simp only [wk_sq]; exact integrable_exp_exp hk two_pos
  have h1 : (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 =
      ∫ t, wk k t ^ 2 := by
    rw [(norm_wvec_sq hk).2, ← integral_dens hk, ← integral_const_mul]; rfl
  have h2 : ∀ c, (∫ t in Iic c, wk k t ^ 2) + ∫ t in Ioi c, wk k t ^ 2 = ∫ t, wk k t ^ 2 :=
    fun c => by rw [← compl_Iic, integral_add_compl measurableSet_Iic hi]
  refine ⟨?_, ?_⟩
  · have h3 : Tendsto (fun j => ∫ t in Ioc (-L₁) (y j), wk k t ^ 2) atTop
        (𝓝 (∫ t in Ioi (-L₁), wk k t ^ 2)) := by
      refine (intervalIntegral_tendsto_integral_Ioi (-L₁) hi.integrableOn hy).congr fun j => ?_
      rw [intervalIntegral.integral_of_le (h j).le]
    refine ((Complex.continuous_ofReal.tendsto _).comp h3).congr fun j => ?_
    have h4 := (both_ends hk α (h j)).1
    have h5 : (∫ t in Ioi (-L₁), wk k t ^ 2) =
        (∫ t in Ioc (-L₁) (y j), wk k t ^ 2) + ∫ t in Ioi (y j), wk k t ^ 2 := by
      rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn
        hi.integrableOn, Ioc_union_Ioi_eq_Ioi (h j).le]
    have h6 := h2 (-L₁)
    rw [h5, ← h1] at h6
    have h7 := congrArg (fun x : ℝ => (x : ℂ)) h6
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      ← integral_complex_ofReal, Complex.ofReal_pow] at h7 h4
    simp only [Function.comp_apply, ← integral_complex_ofReal, Complex.ofReal_pow]
    linear_combination h7 + h4
  · rw [h1, ← h2 (-L₁)]
    have h3 := (both_ends hk α (h 0)).2.1
    linarith

/-- **Remark 5.1**: the density `|Γ(k/2 + iξ)|² / Γ(k)` decays exponentially in `ξ`. -/
theorem density_decay (hk : 0 < k) (ξ : ℝ) :
    ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k ≤
      2 ^ (k / 2 - |ξ|) * (Real.Gamma (k / 2) ^ 2 / Real.Gamma k) := by
  have h := EichlerKernel.symb_le_two_rpow hk ξ
  have h1 : ‖Complex.Gamma (k / 2)‖ = Real.Gamma (k / 2) := by
    rw [show (k / 2 : ℂ) = ((k / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
  simpa [symb, h1] using h

end RecencyTransport
