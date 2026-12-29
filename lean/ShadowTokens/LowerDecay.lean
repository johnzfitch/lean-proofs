/-
"Shadow Tokens: Mathematical Proofs", Section 7.4, the last sentence: for `n → ∞` at fixed
`L = b - a` the eigenvalues `σ_n` on a bounded interval do not follow the law `σ̂(nπ/L)` of the
symbol. Theorem 7.6(ii) of the paper bounds `σ_n` from above by a geometric sequence. This file has
a lower bound.

For all `k > 0`, all `α` and `0 < δ ≤ 1` (`le_sigma`),

  `σ_n ≥ c/(n + 1) · e^{-n (4 J/L + δ e^{-a})}`,  `J = ∫_0^{L/2} -log tanh(u/2) du < π²/4`,

with an explicit `c > 0`. So for every `q < e^{-4J/L}` there is `C > 0` with `σ_n ≥ C q^n`
(`le_sigma_geometric`), and together with Theorem 7.6(ii) the decay is geometric from both sides
(`sigma_two_sided`). The symbol at `nπ/L` decays like `n^{k-1} e^{-nπ²/L}`, and `4J/L < π²/L`. So
`σ_n/σ̂(nπ/L)` is at least `c r^n` with some `r > 1` and tends to infinity (`symb_le_sigma`,
`sigma_div_symb_tendsto`). In particular `σ_n` is not asymptotically equal to `σ̂(nπ/L)`, and it is
not bounded by a constant times `σ̂(nπ/L)` (`not_isEquivalent_symb`, `not_isBigO_symb`). For fixed
`n` and `L → ∞` the same quotient tends to `1` (`sigma_div_symb_tendsto_one`). This is the paper's
"for fixed `n` and long intervals only".

These are bounds and not an asymptotic formula for `σ_n`. The constant `4J/L` is not sharp:
numerically, for `L = log 100`, the rate of decay is about `1.65`, and `4J/L` is about `1.97`.

The proof compares `(e^t + e^s)^{-k}` with `1/(e^t + e^s + δ)`. The first kernel is an integral of
`e^{-r e^t} e^{-r e^s}` over `r > 0` with the weight `r^{k-1}/Γ(k)`, and for `r > 1` this weight is
at least `δ e^{-δ(r-1)}/Γ(k)`, which gives the second kernel times `e^{-e^t} e^{-e^s}`. The
eigenvalues of the second kernel are bounded below in `CauchyLower.lean`.
-/
import EichlerKernel.Counting
import EichlerKernel.Decay
import EichlerKernel.Limits
import EichlerKernel.Symbol
import ShadowTokens.Asymptotics
import ShadowTokens.CauchyLower

namespace ShadowTokens

open MeasureTheory Filter Topology Function EichlerKernel Set

variable {k α a b δ : ℝ}

/-! ### Comparison of the kernels -/

/-- A kernel `∫ ρ(r) g(r, t) g(r, s) dν(r)` with `ρ ≥ 0` has a nonnegative quadratic form. -/
lemma form_nonneg_of_mixture {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {ρ : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} (hρ : ∀ᵐ r ∂ν, 0 ≤ ρ r)
    (hi : Integrable (fun p : (ℝ × ℝ) × ℝ => ρ p.2 * (g p.2 p.1.1 * g p.2 p.1.2))
      ((μ.prod μ).prod ν)) :
    0 ≤ ∫ t, ∫ s, ∫ r, ρ r * (g r t * g r s) ∂ν ∂μ ∂μ := by
  have h1 := integral_integral (f := fun t s => ∫ r, ρ r * (g r t * g r s) ∂ν)
    hi.integral_prod_left
  rw [h1, integral_integral_swap (f := fun (p : ℝ × ℝ) r => ρ r * (g r p.1 * g r p.2)) hi]
  refine integral_nonneg_of_ae (hρ.mono fun r hr => ?_)
  change 0 ≤ ∫ p : ℝ × ℝ, ρ r * (g r p.1 * g r p.2) ∂(μ.prod μ)
  rw [integral_const_mul, integral_prod_mul (fun t => g r t) (fun s => g r s)]
  exact mul_nonneg hr (mul_self_nonneg _)

/-- `r^{k-1} ≥ δ e^{-δ(r-1)}` for `r ≥ 1`, `k > 0` and `δ ≤ 1`. -/
lemma le_rpow_sub_one (hk : 0 < k) (hδ1 : δ ≤ 1) {r : ℝ} (hr : 1 ≤ r) :
    δ * Real.exp (-(δ * (r - 1))) ≤ r ^ (k - 1) := by
  have h0 : 0 < r := by linarith
  have h1 : r ^ (-1 : ℝ) ≤ r ^ (k - 1) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  refine le_trans ?_ h1
  rw [Real.rpow_neg_one, Real.exp_neg, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (Real.exp_pos _) h0, one_mul]
  have h2 := Real.add_one_le_exp (δ * (r - 1))
  nlinarith

/-- The kernel `e^{-(e^t + e^s)}/(e^t + e^s + δ)` as a Laplace integral. -/
lemma laplace_shift (hδ : 0 < δ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun r => Real.exp (-(δ * (r - 1))) * Real.exp (-(z * r))) (Ioi 1) ∧
      ∫ r in Ioi (1 : ℝ), Real.exp (-(δ * (r - 1))) * Real.exp (-(z * r)) =
        Real.exp (-z) * (z + δ)⁻¹ := by
  have h1 : -(z + δ) < 0 := by linarith
  have h2 : (fun r : ℝ => Real.exp (-(δ * (r - 1))) * Real.exp (-(z * r))) = fun r =>
      Real.exp δ * Real.exp (-(z + δ) * r) := by
    funext r
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [h2]
  refine ⟨(integrableOn_exp_mul_Ioi h1 1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi h1, show Real.exp (-z) =
    Real.exp δ * Real.exp (-(z + δ) * 1) by rw [← Real.exp_add]; congr 1; ring]
  have h3 : z + δ ≠ 0 := by linarith
  field_simp

/-- **Comparison of the quadratic forms.** For continuous `F` the form of `Γ(k) (e^t + e^s)^{-k}` is
at least `δ` times the form of `e^{-(e^t + e^s)}/(e^t + e^s + δ)`. -/
lemma form_shift_le (hk : 0 < k) (hab : a < b) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {F : ℝ → ℝ}
    (hF : Continuous F) :
    δ * ∫ t, ∫ s, Real.exp (-(Real.exp t + Real.exp s)) *
        (Real.exp t + Real.exp s + δ)⁻¹ * (F t * F s) ∂(lebI a b) ∂(lebI a b) ≤
      Real.Gamma k * ∫ t, ∫ s, (Real.exp t + Real.exp s) ^ (-k) * (F t * F s)
        ∂(lebI a b) ∂(lebI a b) := by
  have hμ := intervalMeasure_volume hab
  set ρ : ℝ → ℝ := fun r => r ^ (k - 1) -
    δ * (Ioi (1 : ℝ)).indicator (fun r => Real.exp (-(δ * (r - 1)))) r with hρ
  have hρ0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ ρ r ∧ ρ r ≤ r ^ (k - 1) := by
    intro r hr
    by_cases h : r ∈ Ioi (1 : ℝ)
    · simp only [hρ, indicator_of_mem h]
      have h1 := le_rpow_sub_one hk hδ1 (r := r) (le_of_lt h)
      have h2 : 0 < δ * Real.exp (-(δ * (r - 1))) := by positivity
      constructor <;> linarith
    · simp only [hρ, indicator_of_notMem h, mul_zero, sub_zero]
      exact ⟨Real.rpow_nonneg (le_of_lt hr) _, le_rfl⟩
  have hρm : Measurable ρ := by
    refine (by fun_prop : Measurable fun r : ℝ => r ^ (k - 1)).sub
      (Measurable.const_mul (Measurable.indicator (by fun_prop) measurableSet_Ioi) _)
  -- the mixture
  have hz : ∀ t s : ℝ, 0 < Real.exp t + Real.exp s := fun t s => by positivity
  have h1 : ∀ t s : ℝ, ∫ r in Ioi (0 : ℝ), ρ r * (Real.exp (-(r * Real.exp t)) * F t *
      (Real.exp (-(r * Real.exp s)) * F s)) =
      Real.Gamma k * ((Real.exp t + Real.exp s) ^ (-k) * (F t * F s)) -
        δ * (Real.exp (-(Real.exp t + Real.exp s)) * (Real.exp t + Real.exp s + δ)⁻¹ *
          (F t * F s)) := by
    intro t s
    obtain ⟨h2, h3⟩ := laplace_shift hδ (hz t s)
    have h4 := laplace_integrable hk (hz t s)
    have h5 : ∀ r, ρ r * (Real.exp (-(r * Real.exp t)) * F t * (Real.exp (-(r * Real.exp s)) *
        F s)) = (r ^ (k - 1) * Real.exp (-((Real.exp t + Real.exp s) * r)) -
          δ * (Ioi (1 : ℝ)).indicator (fun r => Real.exp (-(δ * (r - 1))) *
            Real.exp (-((Real.exp t + Real.exp s) * r))) r) * (F t * F s) := by
      intro r
      have h6 : Real.exp (-((Real.exp t + Real.exp s) * r)) =
          Real.exp (-(r * Real.exp t)) * Real.exp (-(r * Real.exp s)) := by
        rw [← Real.exp_add]; congr 1; ring
      by_cases h : r ∈ Ioi (1 : ℝ)
      · simp only [hρ, indicator_of_mem h, h6]; ring
      · simp only [hρ, indicator_of_notMem h, h6]; ring
    have h7 : IntegrableOn ((Ioi (1 : ℝ)).indicator (fun r => Real.exp (-(δ * (r - 1))) *
        Real.exp (-((Real.exp t + Real.exp s) * r)))) (Ioi 0) :=
      (h2.integrable_indicator measurableSet_Ioi).integrableOn
    simp_rw [h5]
    rw [integral_mul_const, integral_sub h4 (h7.const_mul δ), laplace hk (hz t s),
      integral_const_mul, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi zero_le_one), h3]
    ring
  -- the form of the mixture is nonnegative
  obtain ⟨M, hM⟩ := hμ.bound hF.continuousOn
  have hM0 : ∀ᵐ p ∂((lebI a b).prod (lebI a b)), ‖F p.1‖ ≤ M ∧ ‖F p.2‖ ≤ M ∧ a ≤ p.1 ∧
      a ≤ p.2 := by
    have h2 := hM.and hμ.ae_mem
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2,
      Measure.quasiMeasurePreserving_snd.ae h2] with p h3 h4
    exact ⟨h3.1, h4.1, h3.2.1, h4.2.1⟩
  have h2 : Integrable (fun p : (ℝ × ℝ) × ℝ => ρ p.2 * (Real.exp (-(p.2 * Real.exp p.1.1)) *
      F p.1.1 * (Real.exp (-(p.2 * Real.exp p.1.2)) * F p.1.2)))
      (((lebI a b).prod (lebI a b)).prod (volume.restrict (Ioi 0))) := by
    have h3 : Integrable (fun p : (ℝ × ℝ) × ℝ => M * M *
        (p.2 ^ (k - 1) * Real.exp (-((Real.exp a + Real.exp a) * p.2))))
        (((lebI a b).prod (lebI a b)).prod (volume.restrict (Ioi 0))) :=
      ((laplace_integrable hk (hz a a)).comp_snd ((lebI a b).prod (lebI a b))).const_mul (M * M)
    refine h3.mono' ?_ ?_
    · refine ((hρm.comp measurable_snd).mul ?_).aestronglyMeasurable
      exact Continuous.measurable (by fun_prop)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM0,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p h4 h5
      obtain ⟨h6, h7, h8, h9⟩ := h4
      obtain ⟨h10, h11⟩ := hρ0 p.2 h5
      have hr : (0 : ℝ) ≤ p.2 := le_of_lt h5
      have h12 : ∀ x, a ≤ x → Real.exp (-(p.2 * Real.exp x)) ≤ Real.exp (-(p.2 * Real.exp a)) :=
        fun x hx => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 hx) hr))
      have hMn : 0 ≤ M := (norm_nonneg _).trans h6
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg h10, Real.norm_of_nonneg
        (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ρ p.2 * (Real.exp (-(p.2 * Real.exp p.1.1)) * ‖F p.1.1‖ *
            (Real.exp (-(p.2 * Real.exp p.1.2)) * ‖F p.1.2‖))
          ≤ p.2 ^ (k - 1) * (Real.exp (-(p.2 * Real.exp a)) * M *
            (Real.exp (-(p.2 * Real.exp a)) * M)) := by
            have e1 := h12 _ h8
            have e2 := h12 _ h9
            gcongr
        _ = M * M * (p.2 ^ (k - 1) * Real.exp (-((Real.exp a + Real.exp a) * p.2))) := by
            rw [show -((Real.exp a + Real.exp a) * p.2) = -(p.2 * Real.exp a) +
              -(p.2 * Real.exp a) by ring, Real.exp_add]
            ring
  have h3 := form_nonneg_of_mixture (g := fun r t => Real.exp (-(r * Real.exp t)) * F t)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => (hρ0 r hr).1) h2
  simp only [h1] at h3
  -- separate the two parts
  have hc1 : Continuous (uncurry fun t s : ℝ => (Real.exp t + Real.exp s) ^ (-k) *
      (F t * F s)) := by
    refine Continuous.mul (Continuous.rpow_const (by fun_prop) fun p => Or.inl (hz _ _).ne')
      (by fun_prop)
  have hc2 : Continuous (uncurry fun t s : ℝ => Real.exp (-(Real.exp t + Real.exp s)) *
      (Real.exp t + Real.exp s + δ)⁻¹ * (F t * F s)) := by
    refine Continuous.mul (Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop)
      fun p => ?_)) (by fun_prop)
    have := hz p.1 p.2
    positivity
  have hs : ∀ {G : ℝ → ℝ → ℝ}, Continuous (uncurry G) →
      Integrable (uncurry G) ((lebI a b).prod (lebI a b)) := fun hG =>
    (hμ.sqKer hG).integrable one_le_two
  have h4 := hs hc1
  have h5 := hs hc2
  have h6 : ∫ t, ∫ s, (Real.Gamma k * ((Real.exp t + Real.exp s) ^ (-k) * (F t * F s)) -
        δ * (Real.exp (-(Real.exp t + Real.exp s)) * (Real.exp t + Real.exp s + δ)⁻¹ *
          (F t * F s))) ∂(lebI a b) ∂(lebI a b) =
      Real.Gamma k * (∫ t, ∫ s, (Real.exp t + Real.exp s) ^ (-k) * (F t * F s)
        ∂(lebI a b) ∂(lebI a b)) -
      δ * ∫ t, ∫ s, Real.exp (-(Real.exp t + Real.exp s)) *
        (Real.exp t + Real.exp s + δ)⁻¹ * (F t * F s) ∂(lebI a b) ∂(lebI a b) := by
    have h7 := integral_sub (h4.const_mul (Real.Gamma k)) (h5.const_mul δ)
    rw [integral_const_mul, integral_const_mul] at h7
    rw [integral_integral h4, integral_integral h5]
    exact (integral_integral (f := fun t s => Real.Gamma k * ((Real.exp t + Real.exp s) ^ (-k) *
      (F t * F s)) - δ * (Real.exp (-(Real.exp t + Real.exp s)) *
        (Real.exp t + Real.exp s + δ)⁻¹ * (F t * F s)))
      ((h4.const_mul _).sub (h5.const_mul _))).trans h7
  rw [h6] at h3
  linarith

/-! ### The lower bound -/

/-- A number with `e^{2e^t} e^{-(k-α)t} ≤ e^{lowerWeight}` on `[a, b]`. -/
noncomputable def lowerWeight (k α a b : ℝ) : ℝ := 2 * Real.exp b + |k - α| * max |a| |b|

/-- The constant of the lower bound. -/
noncomputable def lowerConst (k α a b δ : ℝ) : ℝ :=
  δ * (b - a) / (2 * Real.Gamma k * expShift δ b) * Real.exp (-lowerWeight k α a b)

lemma lowerConst_pos (hk : 0 < k) (hab : a < b) (hδ : 0 < δ) (α : ℝ) :
    0 < lowerConst k α a b δ := by
  have := expShift_pos hδ.le b
  have := Real.Gamma_pos_of_pos hk
  have := sub_pos.2 hab
  unfold lowerConst
  positivity

/-- **Lower bound for the eigenvalues of `T_α` on a bounded interval.** For `0 < δ ≤ 1`,
`σ_n ≥ c/(n + 1) · e^{-n(4J/L + δ e^{-a})}` with `L = b - a`, `J = ∫_0^{L/2} -log tanh(u/2) du` and
the constant `c = lowerConst k α a b δ > 0`. The operator `T_PT` of "Shadow Tokens: Mathematical
Proofs" is the case `α = 0`. The exponent is `lowerExp a b δ`. -/
theorem le_sigma (hk : 0 < k) (hab : a < b) (α : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) :
    lowerConst k α a b δ / (n + 1) * Real.exp (-(n * lowerExp a b δ)) ≤ sigma k α a b n := by
  have hμ := intervalMeasure_volume hab
  have hL : 0 < b - a := sub_pos.2 hab
  have hXb := expShift_pos hδ.le b
  have hG := Real.Gamma_pos_of_pos hk
  obtain ⟨σ, ψ, he⟩ := exists_eigenSeq_of_stp hμ (continuous_cauchyKer hδ.le) (cauchyKer_symm _)
    (stp_cauchyKer (strictMono_expShift δ) (expShift_pos hδ.le) _)
  have hσ := le_eigenvalue_cauchy hab hδ.le he n
  set W := lowerWeight k α a b with hW
  set w : ℝ → ℝ := fun t => Real.exp (Real.exp t - (k - α) * t / 2) with hw
  have hwc : Continuous w := by fun_prop
  -- bounds for the weight
  have hwle : ∀ t ∈ Icc a b, w t ^ 2 ≤ Real.exp W := by
    intro t ht
    rw [hw, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 : Real.exp t ≤ Real.exp b := Real.exp_le_exp.2 ht.2
    have h2 : |t| ≤ max |a| |b| := abs_le_max_abs_abs ht.1 ht.2
    have h3 : -((k - α) * t) ≤ |k - α| * max |a| |b| :=
      (neg_le_abs _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))
    simp only [hW, lowerWeight]
    push_cast
    linarith
  -- comparison of the forms
  have hform : ∀ f : ℝ → ℝ, Continuous f →
      δ / Real.Gamma k * qform (lebI a b) (cauchyKer (expShift δ)) f ≤
        qform (lebI a b) (aKer k α) (mulMap w f) := by
    intro f hf
    have h1 := form_shift_le hk hab hδ hδ1 (F := fun t => Real.exp (Real.exp t) * f t)
      (by fun_prop)
    have h2 : qform (lebI a b) (cauchyKer (expShift δ)) f = ∫ t, ∫ s,
        Real.exp (-(Real.exp t + Real.exp s)) * (Real.exp t + Real.exp s + δ)⁻¹ *
          (Real.exp (Real.exp t) * f t * (Real.exp (Real.exp s) * f s))
            ∂(lebI a b) ∂(lebI a b) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      change (∫ s, cauchyKer (expShift δ) t s * f s ∂(lebI a b)) * f t = _
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      have h3 : Real.exp (-(Real.exp t + Real.exp s)) * (Real.exp (Real.exp t) *
          Real.exp (Real.exp s)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; simp
      have h4 : expShift δ t + expShift δ s = Real.exp t + Real.exp s + δ := by
        unfold expShift; ring
      simp only [cauchyKer, h4]
      linear_combination (-((Real.exp t + Real.exp s + δ)⁻¹ * f s * f t)) * h3
    have h5 : qform (lebI a b) (aKer k α) (mulMap w f) = ∫ t, ∫ s,
        (Real.exp t + Real.exp s) ^ (-k) *
          (Real.exp (Real.exp t) * f t * (Real.exp (Real.exp s) * f s))
            ∂(lebI a b) ∂(lebI a b) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      change (∫ s, aKer k α t s * (w s * f s) ∂(lebI a b)) * (w t * f t) = _
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      have h6 : ∀ x, Real.exp ((k - α) * x / 2) * w x = Real.exp (Real.exp x) := fun x => by
        rw [hw, ← Real.exp_add]; congr 1; ring
      simp only [aKer_eq]
      rw [← h6 t, ← h6 s]
      ring
    rw [h2, h5, div_mul_eq_mul_div, div_le_iff₀ hG]
    linarith
  have hd : δ / Real.Gamma k * σ n * Real.exp (-W) ≤ sigma k α a b n := by
    refine le_sigma_of_map hμ (continuous_cauchyKer hδ.le) he (sqKer_aKer k α a b)
      (eigenSeq_sigma hk hab α) (mulMap w) (fun f hf => hμ.memLp (hwc.mul hf)) fun f hf h0 h1 => ?_
    have hi1 : Integrable (fun s => f s ^ 2) (lebI a b) := hμ.integrable (hf.pow 2)
    have hi2 : Integrable (fun s => mulMap w f s ^ 2) (lebI a b) :=
      hμ.integrable ((hwc.mul hf).pow 2)
    constructor
    · have h2 : 0 ≤ ∫ s, mulMap w f s ^ 2 ∂(lebI a b) := integral_nonneg fun s => sq_nonneg _
      refine lt_of_le_of_ne h2 fun h3 => h0.ne' ?_
      have h4 := (integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg _) hi2).1 h3.symm
      refine integral_eq_zero_of_ae (h4.mono fun s hs => ?_)
      have h5 : (w s * f s) ^ 2 = 0 := hs
      have h6 : f s = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)).resolve_left
        (Real.exp_pos _).ne'
      simp [h6]
    · have h2 : ∫ s, mulMap w f s ^ 2 ∂(lebI a b) ≤ Real.exp W * ∫ s, f s ^ 2 ∂(lebI a b) := by
        rw [← integral_const_mul]
        refine integral_mono_ae hi2 (hi1.const_mul _) ?_
        filter_upwards [hμ.ae_mem] with s hs
        simp only [mulMap_apply, mul_pow]
        exact mul_le_mul_of_nonneg_right (hwle s hs) (sq_nonneg _)
      have hσ0 := he.pos n
      have h3 : 0 ≤ δ / Real.Gamma k * σ n * Real.exp (-W) := by positivity
      calc δ / Real.Gamma k * σ n * Real.exp (-W) * ∫ s, mulMap w f s ^ 2 ∂(lebI a b)
          ≤ δ / Real.Gamma k * σ n * Real.exp (-W) *
            (Real.exp W * ∫ s, f s ^ 2 ∂(lebI a b)) := mul_le_mul_of_nonneg_left h2 h3
        _ = δ / Real.Gamma k * (σ n * ∫ s, f s ^ 2 ∂(lebI a b)) := by
            rw [Real.exp_neg]
            field_simp
        _ ≤ δ / Real.Gamma k * qform (lebI a b) (cauchyKer (expShift δ)) f :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := hform f hf
  refine le_trans ?_ hd
  calc lowerConst k α a b δ / (n + 1) * Real.exp (-(n * lowerExp a b δ))
      = δ / Real.Gamma k * ((b - a) / (2 * (n + 1) * expShift δ b) *
          Real.exp (-(n * lowerExp a b δ))) * Real.exp (-W) := by
        rw [lowerConst, hW]
        field_simp
    _ ≤ _ := by gcongr

/-- `4J/L < π²/L`. -/
lemma lowerExp_zero_lt (hab : a < b) : lowerExp a b 0 < Real.pi ^ 2 / (b - a) := by
  have hL : 0 < b - a := sub_pos.2 hab
  rw [lowerExp, zero_mul, add_zero, div_lt_div_iff_of_pos_right hL]
  linarith [integral_logTanh_lt (half_pos hL).le]

lemma lowerExp_zero_nonneg (hab : a < b) : 0 ≤ lowerExp a b 0 := by
  have hL : 0 < b - a := sub_pos.2 hab
  rw [lowerExp, zero_mul, add_zero]
  have : 0 ≤ ∫ u in (0 : ℝ)..((b - a) / 2), logTanh u :=
    intervalIntegral.integral_nonneg (half_pos hL).le fun u hu => logTanh_nonneg hu.1
  positivity

/-- `σ_n ≥ c e^{-mn}` for every `m > 4J/L`, with `c > 0` independent of `n`. -/
theorem le_sigma_geometric (hk : 0 < k) (hab : a < b) (α : ℝ) {m : ℝ} (hm : lowerExp a b 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * Real.exp (-(n * m)) ≤ sigma k α a b n := by
  -- a small `δ`
  obtain ⟨δ, hδ, hδ1, hδm⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ lowerExp a b δ < m := by
    set d := (m - lowerExp a b 0) / 2 * Real.exp a with hd
    have hd0 : 0 < d := mul_pos (by linarith) (Real.exp_pos a)
    refine ⟨min 1 d, lt_min one_pos hd0, min_le_left _ _, ?_⟩
    have h1 : lowerExp a b (min 1 d) = lowerExp a b 0 + min 1 d * Real.exp (-a) := by
      simp only [lowerExp]; ring
    have h2 : min 1 d * Real.exp (-a) ≤ d * Real.exp (-a) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
    have h3 : d * Real.exp (-a) = (m - lowerExp a b 0) / 2 := by
      rw [hd, mul_assoc, ← Real.exp_add]; simp
    linarith
  have hc := lowerConst_pos hk hab hδ α
  set η := m - lowerExp a b δ with hη
  have hη0 : 0 < η := by linarith
  -- `n + 1 ≤ e^{ηn} max(1, 1/η)`
  refine ⟨lowerConst k α a b δ / (1 + η⁻¹), by positivity, fun n => ?_⟩
  refine le_trans ?_ (le_sigma hk hab α hδ hδ1 n)
  have h1 : (n : ℝ) + 1 ≤ (1 + η⁻¹) * Real.exp (n * η) := by
    have h2 := Real.add_one_le_exp ((n : ℝ) * η)
    have h3 : (n : ℝ) + 1 ≤ (1 + η⁻¹) * (n * η + 1) := by
      have : (1 + η⁻¹) * (n * η + 1) = n + 1 + (n * η + η⁻¹) := by field_simp; ring
      rw [this]
      have : 0 ≤ n * η + η⁻¹ := by positivity
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : Real.exp (-(n * lowerExp a b δ)) = Real.exp (-(n * m)) * Real.exp (n * η) := by
    rw [← Real.exp_add, hη]; congr 1; ring
  rw [h4, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc lowerConst k α a b δ * Real.exp (-(n * m)) * (n + 1)
      ≤ lowerConst k α a b δ * Real.exp (-(n * m)) * ((1 + η⁻¹) * Real.exp (n * η)) := by
        gcongr
    _ = _ := by ring

/-- **Geometric decay from both sides**: Theorem 7.6(ii) of "Shadow Tokens: Mathematical Proofs"
with a lower bound. The values of `q₁` and `q₂` in the proof are different. -/
theorem sigma_two_sided (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ c C q₁ q₂ : ℝ, 0 < c ∧ 0 < q₁ ∧ q₁ < 1 ∧ 0 < q₂ ∧ q₂ < 1 ∧
      ∀ n, c * q₁ ^ n ≤ sigma k α a b n ∧ sigma k α a b n ≤ C * q₂ ^ n := by
  obtain ⟨C, q₂, h0, h1, h2⟩ := sigma_le_geometric hk hab α
  have hm := lowerExp_zero_nonneg hab
  obtain ⟨c, hc, h3⟩ := le_sigma_geometric hk hab α (m := lowerExp a b 0 + 1) (by linarith)
  refine ⟨c, C, Real.exp (-(lowerExp a b 0 + 1)), q₂, hc, Real.exp_pos _,
    Real.exp_lt_one_iff.2 (by linarith), h0, h1, fun n => ⟨?_, h2 n⟩⟩
  rw [← Real.exp_nat_mul, mul_neg]
  exact h3 n

/-! ### The comparison with the symbol -/

/-- `σ̂(nπ/L) ≤ C e^{-mn}` for every `m < π²/L`. -/
lemma symb_le_geometric (hk : 0 < k) {L m : ℝ} (hL : 0 < L) (hm : m < Real.pi ^ 2 / L) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, symb k (n * Real.pi / L) ≤ C * Real.exp (-(n * m)) := by
  have hp := Real.pi_pos
  set η := Real.pi - m * L / Real.pi with hη
  have hη0 : 0 < η := by
    rw [hη, sub_pos, div_lt_iff₀ hp, ← sq]
    exact (lt_div_iff₀ hL).1 hm
  have hG := Real.Gamma_pos_of_pos hk
  have hne : ∀ᶠ ξ : ℝ in cocompact ℝ, 0 < |ξ| :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).eventually_gt_atTop 0
  have h1 : Asymptotics.IsEquivalent (cocompact ℝ)
      (fun ξ => symb k ξ * Real.exp ((Real.pi - η) * |ξ|))
      fun ξ => 2 * Real.pi * (Real.Gamma k)⁻¹ * |ξ| ^ (k - 1) * Real.exp (-(Real.pi * |ξ|)) *
        Real.exp ((Real.pi - η) * |ξ|) :=
    (symbol_isEquivalent hk).mul Asymptotics.IsEquivalent.refl
  have h2 : Tendsto (fun ξ : ℝ => symb k ξ * Real.exp ((Real.pi - η) * |ξ|)) (cocompact ℝ)
      (𝓝 0) := by
    refine h1.symm.tendsto_nhds ?_
    have h3 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k - 1) η hη0).comp
      (tendsto_norm_cocompact_atTop (E := ℝ))).const_mul (2 * Real.pi * (Real.Gamma k)⁻¹)
    rw [mul_zero] at h3
    refine h3.congr fun ξ => ?_
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rw [mul_assoc (2 * Real.pi * (Real.Gamma k)⁻¹ * |ξ| ^ (k - 1)), ← Real.exp_add, ← mul_assoc]
    congr 2
    ring
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) * Real.pi / L) atTop (cocompact ℝ) := by
    refine Tendsto.mono_right ?_ atTop_le_cocompact
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hp).atTop_div_const hL
  obtain ⟨C, hC⟩ := (h2.comp h3).bddAbove_range
  refine ⟨max C 1, by positivity, fun n => ?_⟩
  have h4 : symb k (n * Real.pi / L) * Real.exp ((Real.pi - η) * |n * Real.pi / L|) ≤ C :=
    hC ⟨n, rfl⟩
  have h5 : (Real.pi - η) * |(n : ℝ) * Real.pi / L| = n * m := by
    rw [abs_of_nonneg (by positivity), hη]
    field_simp
    ring
  rw [h5] at h4
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h4.trans (le_max_left _ _)

/-- **`σ_n` is larger than the symbol at `nπ/L` by a geometric factor.** There are `r > 1` and
`c > 0` with `c r^n σ̂(nπ/L) ≤ σ_n` for all `n`. -/
theorem symb_le_sigma (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ c r : ℝ, 0 < c ∧ 1 < r ∧
      ∀ n : ℕ, c * r ^ n * symb k (n * Real.pi / (b - a)) ≤ sigma k α a b n := by
  have hL : 0 < b - a := sub_pos.2 hab
  obtain ⟨m, hm1, hm⟩ := exists_between (lowerExp_zero_lt hab)
  obtain ⟨m', hm2, hm3⟩ := exists_between hm
  obtain ⟨c, hc, h1⟩ := le_sigma_geometric hk hab α hm1
  obtain ⟨C, hC, h2⟩ := symb_le_geometric hk hL hm3
  refine ⟨c / C, Real.exp (m' - m), by positivity, Real.one_lt_exp_iff.2 (by linarith),
    fun n => ?_⟩
  calc c / C * Real.exp (m' - m) ^ n * symb k (n * Real.pi / (b - a))
      ≤ c / C * Real.exp (m' - m) ^ n * (C * Real.exp (-(n * m'))) :=
        mul_le_mul_of_nonneg_left (h2 n) (by positivity)
    _ = c * (Real.exp (n * (m' - m)) * Real.exp (-(n * m'))) := by
        rw [← Real.exp_nat_mul]
        field_simp
    _ = c * Real.exp (-(n * m)) := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ _ := h1 n

/-- **"Shadow Tokens: Mathematical Proofs", the last sentence of Section 7.4.** At fixed `L = b - a`
the quotient `σ_n/σ̂(nπ/L)` tends to infinity as `n → ∞`. -/
theorem sigma_div_symb_tendsto (hk : 0 < k) (hab : a < b) (α : ℝ) :
    Tendsto (fun n : ℕ => sigma k α a b n / symb k (n * Real.pi / (b - a))) atTop atTop := by
  obtain ⟨c, r, hc, hr, h⟩ := symb_le_sigma hk hab α
  refine tendsto_atTop_mono (fun n => ?_)
    ((tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop hc)
  rw [le_div_iff₀ (symb_pos hk _)]
  exact h n

/-- `σ_n` is not `O(σ̂(nπ/L))`. -/
theorem not_isBigO_symb (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ¬ (sigma k α a b) =O[atTop] fun n : ℕ => symb k (n * Real.pi / (b - a)) := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨n, h1, h2⟩ := (hC.and
    ((sigma_div_symb_tendsto hk hab α).eventually_gt_atTop C)).exists
  have h3 := symb_pos hk (n * Real.pi / (b - a))
  rw [Real.norm_of_nonneg (sigma_pos hk hab α n).le, Real.norm_of_nonneg h3.le] at h1
  rw [lt_div_iff₀ h3] at h2
  linarith

/-- `σ_n` and `σ̂(nπ/L)` are not asymptotically equal as `n → ∞` at fixed `L = b - a`. -/
theorem not_isEquivalent_symb (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ¬ Asymptotics.IsEquivalent atTop (sigma k α a b)
      fun n : ℕ => symb k (n * Real.pi / (b - a)) := fun h =>
  not_isBigO_symb hk hab α h.isBigO

/-- **"The values `σ̂(nπ/L)` approximate `σ_n` for fixed `n` and long intervals only".** For fixed
`n` the quotient `σ_n/σ̂(nπ/L)` on `[a, a + L]` tends to `1` as `L → ∞`. By `sigma_div_symb_tendsto`
this is not uniform in `n`: at every fixed `L` the quotient is unbounded. -/
theorem sigma_div_symb_tendsto_one (hk : 0 < k) (a : ℝ) (n : ℕ) :
    Tendsto (fun L : ℝ => sigma k 0 a (a + L) n / symb k (n * Real.pi / L)) atTop (𝓝 1) := by
  have h0 := symb_pos hk 0
  have h1 : Tendsto (fun L : ℝ => symb k (n * Real.pi / L)) atTop (𝓝 (symb k 0)) :=
    ((continuous_symb hk).tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
  have h2 := (sigma_tendsto_symb hk n).div h1 h0.ne'
  rw [div_self h0.ne'] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [Pi.div_apply, sigma_zero_eq hk (show a < a + L by linarith), add_sub_cancel_left]

end ShadowTokens
