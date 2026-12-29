/-
"Shadow Tokens: Mathematical Proofs", Section 7.4, the last sentence: a lower bound for the
eigenvalues of the kernel operators. This file has the bound for the kernels
`1/(e^t + e^s + δ)`, `δ ≥ 0`, on `L²([a, b], dt)`:

  `σ_n ≥ L / (2 (n + 1) X(b)) · e^{-n (4 J / L + δ e^{-a})}`, `L = b - a`, `J = ∫_0^{L/2} g`,

with `g(u) = -log tanh(u/2)` and `X(t) = e^t + δ/2` (`le_eigenvalue_cauchy`).

By `le_sigma_of_bordered` it is enough to bound the integral of a Cauchy determinant of order
`n + 1` over its first row point `τ` and its first column point `ρ` from below by the determinant
without this row and column. The quotient of the two is `1/(X(τ) + X(ρ))` times a function `A(τ)`
times a function `B(ρ)`. By Jensen's inequality the integral of `A` is at least `L` times the
exponential of the mean of `log A`. The means of `log A` and `log B` together are `-1/L` times a sum
of `2n` integrals of `log ((X(t) + X(τ))/|X(t) - X(τ)|)` over `τ`, where `t` is one of the other
points.
-/
import ShadowTokens.CauchyDet
import ShadowTokens.Compound
import ShadowTokens.LogTanh

namespace ShadowTokens

open MeasureTheory Filter Topology Function EichlerKernel Set
open scoped ENNReal

variable {a b δ : ℝ}

/-- `X(t) = e^t + δ/2`, so that `X(t) + X(s) = e^t + e^s + δ`. -/
noncomputable def expShift (δ t : ℝ) : ℝ := Real.exp t + δ / 2

lemma expShift_pos (hδ : 0 ≤ δ) (t : ℝ) : 0 < expShift δ t := by
  have := Real.exp_pos t
  unfold expShift
  positivity

lemma strictMono_expShift (δ : ℝ) : StrictMono (expShift δ) := fun _ _ h =>
  add_lt_add_left (Real.exp_lt_exp.2 h) _

lemma continuous_expShift (δ : ℝ) : Continuous (expShift δ) := by
  unfold expShift
  fun_prop

lemma continuous_cauchyKer (hδ : 0 ≤ δ) : Continuous (uncurry (cauchyKer (expShift δ))) := by
  have h := continuous_expShift δ
  refine Continuous.inv₀ (f := fun p : ℝ × ℝ => expShift δ p.1 + expShift δ p.2) (by fun_prop)
    fun p => (add_pos (expShift_pos hδ _) (expShift_pos hδ _)).ne'

lemma cauchyKer_symm (X : ℝ → ℝ) (t s : ℝ) : cauchyKer X t s = cauchyKer X s t := by
  rw [cauchyKer, cauchyKer, add_comm]

/-- **Jensen's inequality** for the exponential function on `[a, b]`, for a function `A ≥ 0` and
its logarithm. -/
lemma mul_exp_mean_le (hab : a < b) {A : ℝ → ℝ} (hA : Integrable A (lebI a b))
    (h0 : ∀ᵐ t ∂(lebI a b), 0 < A t)
    (hl : Integrable (fun t => Real.log (A t)) (lebI a b)) :
    (b - a) * Real.exp ((∫ t, Real.log (A t) ∂(lebI a b)) / (b - a)) ≤ ∫ t, A t ∂(lebI a b) := by
  have hL : 0 < b - a := sub_pos.2 hab
  set c := (∫ t, Real.log (A t) ∂(lebI a b)) / (b - a) with hc
  have huniv : (lebI a b).real univ = b - a := by
    rw [lebI, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hab.le]
  have h1 : ∫ t, Real.exp c * (1 - c + Real.log (A t)) ∂(lebI a b) = (b - a) * Real.exp c := by
    rw [integral_const_mul, integral_add (integrable_const _) hl, integral_const, huniv,
      smul_eq_mul]
    have h2 : ∫ t, Real.log (A t) ∂(lebI a b) = c * (b - a) := by
      rw [hc, div_mul_cancel₀ _ hL.ne']
    rw [h2]
    ring
  rw [← h1]
  refine integral_mono_ae ((((integrable_const _).add hl)).const_mul _) hA ?_
  filter_upwards [h0] with t ht
  have h2 := Real.add_one_le_exp (Real.log (A t) - c)
  have h3 : Real.exp c * Real.exp (Real.log (A t) - c) = A t := by
    rw [← Real.exp_add, add_sub_cancel, Real.exp_log ht]
  calc Real.exp c * (1 - c + Real.log (A t))
      ≤ Real.exp c * Real.exp (Real.log (A t) - c) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos c).le
        linarith
    _ = A t := h3

/-- `log(X(t) + X(s))`, integrated over `s`. -/
noncomputable def logSum (a b δ t : ℝ) : ℝ :=
  ∫ s, Real.log (expShift δ t + expShift δ s) ∂(lebI a b)

/-- `log|X(t) - X(s)|`, integrated over `s`. -/
noncomputable def logDiff (a b δ t : ℝ) : ℝ :=
  ∫ s, Real.log |expShift δ t - expShift δ s| ∂(lebI a b)

lemma integrable_logSum (hab : a < b) (hδ : 0 ≤ δ) (t : ℝ) :
    Integrable (fun s => Real.log (expShift δ t + expShift δ s)) (lebI a b) := by
  have h := continuous_expShift δ
  exact (intervalMeasure_volume hab).integrable (Continuous.log (by fun_prop) fun s =>
    (add_pos (expShift_pos hδ _) (expShift_pos hδ _)).ne')

lemma expShift_sub (δ t s : ℝ) : expShift δ t - expShift δ s = Real.exp t - Real.exp s := by
  unfold expShift
  ring

lemma ae_ne_point (a b t : ℝ) : ∀ᵐ s ∂(lebI a b), t ≠ s := by
  have h : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    simp [ae_iff]
  exact (ae_restrict_of_ae h).mono fun s hs => hs.symm

lemma integrable_logTanh_abs {t : ℝ} (ht : t ∈ Icc a b) :
    Integrable (fun s => logTanh |t - s|) (lebI a b) :=
  (intervalIntegrable_logTanh_abs ht).1

lemma integrable_logDiff (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) :
    Integrable (fun s => Real.log |expShift δ t - expShift δ s|) (lebI a b) := by
  have h1 := (integrable_logSum hab le_rfl t).sub (integrable_logTanh_abs ht)
  refine h1.congr ?_
  filter_upwards [ae_ne_point a b t] with s hs
  have h2 := log_add_sub_log_abs_sub hs
  have h3 : expShift 0 t + expShift 0 s = Real.exp t + Real.exp s := by simp [expShift]
  simp only [Pi.sub_apply, h3, expShift_sub, ← h2]
  ring

/-- `∫ log((X(t) + X(s))/|X(t) - X(s)|) ds ≤ 2 ∫_0^{(b-a)/2} g + δ e^{-a} (b - a)/2`. -/
lemma logSum_sub_logDiff_le (hab : a < b) (hδ : 0 ≤ δ) {t : ℝ} (ht : t ∈ Icc a b) :
    logSum a b δ t - logDiff a b δ t ≤
      2 * (∫ u in (0 : ℝ)..((b - a) / 2), logTanh u) + δ * Real.exp (-a) / 2 * (b - a) := by
  rw [logSum, logDiff, ← integral_sub (integrable_logSum hab hδ t) (integrable_logDiff hab ht)]
  have huniv : (lebI a b).real univ = b - a := by
    rw [lebI, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hab.le]
  have h1 : ∫ s, (logTanh |t - s| + δ * Real.exp (-a) / 2) ∂(lebI a b) ≤
      2 * (∫ u in (0 : ℝ)..((b - a) / 2), logTanh u) + δ * Real.exp (-a) / 2 * (b - a) := by
    rw [integral_add (integrable_logTanh_abs ht) (integrable_const _), integral_const, huniv,
      smul_eq_mul, mul_comm (b - a)]
    have h2 := integral_logTanh_abs_le ht
    rw [intervalIntegral.integral_of_le hab.le] at h2
    linarith
  refine le_trans (integral_mono_ae ((integrable_logSum hab hδ t).sub
    (integrable_logDiff hab ht)) ((integrable_logTanh_abs ht).add (integrable_const _)) ?_) h1
  filter_upwards [ae_ne_point a b t, ae_restrict_mem measurableSet_Ioc] with s hs hsI
  have h2 := log_add_sub_log_abs_sub hs
  have h3 : 0 < Real.exp t + Real.exp s := by positivity
  have h4 : Real.exp a ≤ Real.exp t := Real.exp_le_exp.2 ht.1
  have h5 : Real.exp a ≤ Real.exp s := Real.exp_le_exp.2 hsI.1.le
  have h6 : Real.log (Real.exp t + Real.exp s + δ) ≤
      Real.log (Real.exp t + Real.exp s) + δ * Real.exp (-a) / 2 := by
    have h7 : Real.log ((Real.exp t + Real.exp s + δ) / (Real.exp t + Real.exp s)) ≤
        δ / (Real.exp t + Real.exp s) := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    rw [Real.log_div (by positivity) h3.ne'] at h7
    have h8 : δ / (Real.exp t + Real.exp s) ≤ δ / (2 * Real.exp a) :=
      div_le_div_of_nonneg_left hδ (by positivity) (by linarith)
    have h9 : δ / (2 * Real.exp a) = δ * Real.exp (-a) / 2 := by
      rw [Real.exp_neg]
      field_simp
    linarith
  change Real.log (expShift δ t + expShift δ s) - Real.log |expShift δ t - expShift δ s| ≤
    logTanh |t - s| + δ * Real.exp (-a) / 2
  rw [← h2, expShift_sub, show expShift δ t + expShift δ s = Real.exp t + Real.exp s + δ by
    unfold expShift; ring]
  linarith

/-- The function `A(τ) = ∏_i |X(t_i) - X(τ)|/(X(τ) + X(s_i))`. -/
noncomputable def cauchyFactor (δ : ℝ) {n : ℕ} (t s : Fin n → ℝ) (τ : ℝ) : ℝ :=
  ∏ i, |expShift δ (t i) - expShift δ τ| / (expShift δ (s i) + expShift δ τ)

lemma continuous_cauchyFactor (hδ : 0 ≤ δ) {n : ℕ} (t s : Fin n → ℝ) :
    Continuous (cauchyFactor δ t s) := by
  have h := continuous_expShift δ
  refine continuous_finsetProd _ fun i _ => Continuous.div (by fun_prop) (by fun_prop) fun τ => ?_
  exact (add_pos (expShift_pos hδ _) (expShift_pos hδ _)).ne'

lemma cauchyFactor_nonneg (hδ : 0 ≤ δ) {n : ℕ} (t s : Fin n → ℝ) (τ : ℝ) :
    0 ≤ cauchyFactor δ t s τ :=
  Finset.prod_nonneg fun _ _ => div_nonneg (abs_nonneg _)
    (add_pos (expShift_pos hδ _) (expShift_pos hδ _)).le

lemma le_integral_cauchyFactor (hab : a < b) (hδ : 0 ≤ δ) {n : ℕ} {t s : Fin n → ℝ}
    (ht : ∀ i, t i ∈ Icc a b) :
    (b - a) * Real.exp ((∑ i, (logDiff a b δ (t i) - logSum a b δ (s i))) / (b - a)) ≤
      ∫ τ, cauchyFactor δ t s τ ∂(lebI a b) := by
  have h1 : ∀ᵐ τ ∂(lebI a b), ∀ i, t i ≠ τ := ae_all_iff.2 fun i => ae_ne_point a b (t i)
  have h2 : ∀ᵐ τ ∂(lebI a b), 0 < cauchyFactor δ t s τ := by
    filter_upwards [h1] with τ hτ
    refine Finset.prod_pos fun i _ => div_pos (abs_pos.2 (sub_ne_zero.2 fun h => ?_))
      (add_pos (expShift_pos hδ _) (expShift_pos hδ _))
    exact hτ i ((strictMono_expShift δ).injective h)
  have h3 : ∀ᵐ τ ∂(lebI a b), ∑ i, (Real.log |expShift δ (t i) - expShift δ τ| -
      Real.log (expShift δ (s i) + expShift δ τ)) = Real.log (cauchyFactor δ t s τ) := by
    filter_upwards [h1] with τ hτ
    have h4 : ∀ i, |expShift δ (t i) - expShift δ τ| ≠ 0 := fun i =>
      abs_ne_zero.2 (sub_ne_zero.2 fun h => hτ i ((strictMono_expShift δ).injective h))
    have h5 : ∀ i, expShift δ (s i) + expShift δ τ ≠ 0 := fun i =>
      (add_pos (expShift_pos hδ _) (expShift_pos hδ _)).ne'
    rw [cauchyFactor, Real.log_prod fun i _ => div_ne_zero (h4 i) (h5 i)]
    exact Finset.sum_congr rfl fun i _ => (Real.log_div (h4 i) (h5 i)).symm
  have h4 : ∀ i, Integrable (fun τ => Real.log |expShift δ (t i) - expShift δ τ| -
      Real.log (expShift δ (s i) + expShift δ τ)) (lebI a b) := fun i =>
    (integrable_logDiff hab (ht i)).sub (integrable_logSum hab hδ (s i))
  have h5 := (integrable_finsetSum Finset.univ fun i _ => h4 i).congr h3
  have h6 := mul_exp_mean_le hab ((intervalMeasure_volume hab).integrable
    (continuous_cauchyFactor hδ t s)) h2 h5
  rw [← integral_congr_ae h3, integral_finsetSum _ fun i _ => h4 i] at h6
  refine le_trans (le_of_eq ?_) h6
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (integrable_logDiff hab (ht i)) (integrable_logSum hab hδ (s i)), logDiff,
    logSum]

/-- The exponent of the lower bound. -/
noncomputable def lowerExp (a b δ : ℝ) : ℝ :=
  4 * (∫ u in (0 : ℝ)..((b - a) / 2), logTanh u) / (b - a) + δ * Real.exp (-a)

/-- The integral over the first row point and the first column point. -/
lemma bordered_cauchy (hab : a < b) (hδ : 0 ≤ δ) {n : ℕ} {t s : Fin n → ℝ}
    (ht : ∀ i, t i ∈ Icc a b) (hs : ∀ i, s i ∈ Icc a b) :
    ENNReal.ofReal ((b - a) ^ 2 / (2 * expShift δ b) * Real.exp (-(n * lowerExp a b δ))) *
        ‖(kmat (cauchyKer (expShift δ)) t s).det‖ₑ ≤
      ∫⁻ τ, ∫⁻ ρ, ‖(kmat (cauchyKer (expShift δ)) (Fin.cons τ t : Fin (n + 1) → ℝ)
        (Fin.cons ρ s)).det‖ₑ ∂(lebI a b) ∂(lebI a b) := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hXb := expShift_pos hδ b
  set D := (kmat (cauchyKer (expShift δ)) t s).det with hD
  set IA := ∫ τ, cauchyFactor δ t s τ ∂(lebI a b) with hIA
  set IB := ∫ ρ, cauchyFactor δ s t ρ ∂(lebI a b) with hIB
  -- the determinant of order `n + 1`
  have h1 : ∀ τ ∈ Ioc a b, ∀ ρ ∈ Ioc a b, (2 * expShift δ b)⁻¹ * |D| * cauchyFactor δ s t ρ *
      cauchyFactor δ t s τ ≤ |(kmat (cauchyKer (expShift δ)) (Fin.cons τ t : Fin (n + 1) → ℝ)
        (Fin.cons ρ s)).det| := by
    intro τ hτ ρ hρ
    rw [kmat_cauchyKer, det_cauchy_succ _ _ fun i j =>
      (add_pos (expShift_pos hδ _) (expShift_pos hδ _)).ne']
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← kmat_cauchyKer, ← hD, abs_mul, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
    have h2 : ∀ x y, 0 < expShift δ x + expShift δ y := fun x y =>
      add_pos (expShift_pos hδ _) (expShift_pos hδ _)
    have h3 : (∏ i, |(expShift δ (t i) - expShift δ τ) / (expShift δ (t i) + expShift δ ρ)|) *
        (∏ i, |(expShift δ (s i) - expShift δ ρ) / (expShift δ τ + expShift δ (s i))|) =
        cauchyFactor δ s t ρ * cauchyFactor δ t s τ := by
      rw [cauchyFactor, cauchyFactor, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [abs_div, abs_div, abs_of_pos (h2 _ _), abs_of_pos (h2 _ _), add_comm (expShift δ τ)]
      field_simp
    have h4 : (2 * expShift δ b)⁻¹ ≤ |(expShift δ τ + expShift δ ρ)⁻¹| := by
      rw [abs_of_pos (inv_pos.2 (h2 _ _))]
      refine inv_anti₀ (h2 _ _) ?_
      have := (strictMono_expShift δ).monotone hτ.2
      have := (strictMono_expShift δ).monotone hρ.2
      linarith
    calc (2 * expShift δ b)⁻¹ * |D| * cauchyFactor δ s t ρ * cauchyFactor δ t s τ
        = (2 * expShift δ b)⁻¹ * (cauchyFactor δ s t ρ * cauchyFactor δ t s τ * |D|) := by ring
      _ ≤ |(expShift δ τ + expShift δ ρ)⁻¹| *
          (cauchyFactor δ s t ρ * cauchyFactor δ t s τ * |D|) := by
          refine mul_le_mul_of_nonneg_right h4 (mul_nonneg (mul_nonneg ?_ ?_) (abs_nonneg _))
          · exact cauchyFactor_nonneg hδ _ _ _
          · exact cauchyFactor_nonneg hδ _ _ _
      _ = _ := by rw [← h3]; ring
  -- the two integrals
  have h2 : ∀ x y : Fin n → ℝ, ∫⁻ τ, ENNReal.ofReal (cauchyFactor δ x y τ) ∂(lebI a b) =
      ENNReal.ofReal (∫ τ, cauchyFactor δ x y τ ∂(lebI a b)) := fun x y =>
    (ofReal_integral_eq_lintegral_ofReal ((intervalMeasure_volume hab).integrable
      (continuous_cauchyFactor hδ x y)) (Eventually.of_forall (cauchyFactor_nonneg hδ x y))).symm
  have hc : 0 ≤ (2 * expShift δ b)⁻¹ * |D| := by positivity
  have h3 : ENNReal.ofReal ((2 * expShift δ b)⁻¹ * |D| * IB * IA) ≤
      ∫⁻ τ, ∫⁻ ρ, ‖(kmat (cauchyKer (expShift δ)) (Fin.cons τ t : Fin (n + 1) → ℝ)
        (Fin.cons ρ s)).det‖ₑ ∂(lebI a b) ∂(lebI a b) := by
    have hB0 : 0 ≤ IB := integral_nonneg (cauchyFactor_nonneg hδ _ _)
    rw [ENNReal.ofReal_mul (by positivity), hIA, ← h2,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [ENNReal.ofReal_mul hc, hIB, ← h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (mul_nonneg hc
      (cauchyFactor_nonneg hδ _ _ _)), Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (h1 τ hτ ρ hρ)
  refine le_trans ?_ h3
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Jensen's inequality for both
  have h4 := le_integral_cauchyFactor hab hδ (t := t) (s := s) ht
  have h5 := le_integral_cauchyFactor hab hδ (t := s) (s := t) hs
  have h6 : (b - a) ^ 2 * Real.exp (-(n * lowerExp a b δ)) ≤ IB * IA := by
    refine le_trans ?_ (mul_le_mul h5 h4 (by positivity)
      (integral_nonneg (cauchyFactor_nonneg hδ _ _)))
    rw [show ∀ x y z : ℝ, x * y * (x * z) = x ^ 2 * (y * z) by intros; ring, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [← add_div, ← Finset.sum_add_distrib, le_div_iff₀ hL]
    have h7 : ∀ i, -(2 * (2 * (∫ u in (0 : ℝ)..((b - a) / 2), logTanh u) +
        δ * Real.exp (-a) / 2 * (b - a))) ≤ logDiff a b δ (s i) - logSum a b δ (t i) +
          (logDiff a b δ (t i) - logSum a b δ (s i)) := fun i => by
      have := logSum_sub_logDiff_le hab hδ (ht i)
      have := logSum_sub_logDiff_le hab hδ (hs i)
      linarith
    have h8 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h7 i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h8
    refine le_trans (le_of_eq ?_) h8
    rw [lowerExp]
    field_simp
    ring
  calc (b - a) ^ 2 / (2 * expShift δ b) * Real.exp (-(n * lowerExp a b δ)) * |D|
      = (2 * expShift δ b)⁻¹ * |D| * ((b - a) ^ 2 * Real.exp (-(n * lowerExp a b δ))) := by
        ring
    _ ≤ (2 * expShift δ b)⁻¹ * |D| * (IB * IA) := mul_le_mul_of_nonneg_left h6 hc
    _ = _ := by ring

/-- **A lower bound for the eigenvalues of the kernel `1/(e^t + e^s + δ)`** on `L²([a, b], dt)`. -/
theorem le_eigenvalue_cauchy (hab : a < b) (hδ : 0 ≤ δ) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (lebI a b)}
    (he : EigenSeq (intOp (lebI a b) (cauchyKer (expShift δ))) σ ψ) (n : ℕ) :
    (b - a) / (2 * (n + 1) * expShift δ b) * Real.exp (-(n * lowerExp a b δ)) ≤ σ n := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hXb := expShift_pos hδ b
  have h1 := le_sigma_of_bordered (intervalMeasure_volume hab) (continuous_cauchyKer hδ)
    (cauchyKer_symm _) (stp_cauchyKer (strictMono_expShift δ) (expShift_pos hδ) _) he n
    fun t s ht hs => bordered_cauchy hab hδ ht hs
  have huniv : (lebI a b).real univ = b - a := by
    rw [lebI, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hab.le]
  rw [huniv] at h1
  have hc : 0 < ((n : ℝ) + 1) * (b - a) := by positivity
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h1) hc
  field_simp

end ShadowTokens
