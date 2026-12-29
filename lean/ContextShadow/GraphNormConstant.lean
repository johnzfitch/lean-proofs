/-
"Every Context Casts a Shadow", Lemma 5.5 with an explicit constant: the quadrature residual of
Theorem 4.8 in the graph norm of the recency operator.

The residual with exponent `p` is `R_p(y) = Σ_j F_p(y_j,y) Δy_j - ∫_0^∞ F_p(t,y) dt` with
`F_p(t,y) = conj(g(it)) i^{1-k} (t+y)^{-p}`. For `p ≥ k ≥ 0` and `y` in `[ε, Y]` it is at most
`Q_p (δ² + e^{-2πY} + e^{-2π/(Nε)})` with the constant `Q_p` of `residConst`: the trapezoidal error
on `[ε, Y]` with the bound of Lemmas A.1 and B.2 for `ε + y ≥ 2ε`, the tail and the cusp. Since
`R = c_k R_k`, `R' = -k c_k R_{k+1}` and `L_k R = c_k (k² y R_{k+1} - k(k+1) y² R_{k+2})`, this
bounds `R`, `R'` and `L_k R` on `[ε, Y]`, and the weights `y^{k-2} ≤ Y^k/ε²` and `y^k ≤ Y^k` give
the constant `graphConst` of the lemma. The same constant bounds the tail of (25) and the trace of
Proposition 6.7. `GraphNormPolynomial.lean` shows that it is at most polynomial in `Y` and `1/ε`.
-/
import ContextShadow.Residual

namespace ContextShadow

open Complex UpperHalfPlane MeasureTheory Set Filter Topology RecencyOperator
open scoped ComplexConjugate MatrixGroups

variable {k p : ℝ} {g : ℂ → ℂ} {N : ℕ} {C : ℝ} {B : ℕ → ℝ}

/-- `|c_k| = 2^{k-1}`. -/
lemma norm_ck (k : ℝ) : ‖ck k‖ = 2 ^ (k - 1) := by
  have h : (k : ℂ) - 1 = ((k - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [ck, h, norm_cpow_real, norm_mul, norm_I, mul_one]
  norm_num

/-! ### The residual with exponent `p`, pointwise -/

/-- `ζ_p = (B_2 + p B_1/ε + p(p+1) B_0/(4ε²)) (2ε)^{-p} e^{-2πε}`, a bound of
`|∂_t² (conj(g(it)) i^{1-k} (t+y)^{-p})|` for `t` and `y` in `[ε, Y]`. The `B_j` are the constants
of Lemma A.1. -/
noncomputable def zetaConst (B : ℕ → ℝ) (p ε : ℝ) : ℝ :=
  (B 2 + p * B 1 / ε + p * (p + 1) * B 0 / (4 * ε ^ 2)) / (2 * ε) ^ p *
    Real.exp (-(2 * Real.pi * ε))

lemma zetaConst_nonneg (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) (hB : ∀ j ≤ 2, 0 ≤ B j) :
    0 ≤ zetaConst B p ε := by
  have h0 := hB 0 (by norm_num)
  have h1 := hB 1 (by norm_num)
  have h2 := hB 2 le_rfl
  rw [zetaConst]
  positivity

/-- Lemmas A.1 and B.2 for `y ≥ ε`. -/
lemma norm_eF₂_le_zetaConst (k : ℝ) (hp : 0 ≤ p) {ε Y : ℝ} (hε : 0 < ε) (hB : AxisBound g ε Y B)
    {y t : ℝ} (hy : y ∈ Icc ε Y) (ht : t ∈ Icc ε Y) : ‖eF₂ k p g y t‖ ≤ zetaConst B p ε := by
  have hY : ε ≤ Y := ht.1.trans ht.2
  have h0 := hB.nonneg hY (j := 0) (by norm_num)
  have h1 := hB.nonneg hY (j := 1) (by norm_num)
  have h2 := hB.nonneg hY (j := 2) le_rfl
  have hy0 : 0 < y := hε.trans_le hy.1
  have hs : 2 * ε ≤ ε + y := by linarith [hy.1]
  have hi : (ε + y)⁻¹ ≤ (2 * ε)⁻¹ := inv_anti₀ (by positivity) hs
  have hpw : (2 * ε) ^ p ≤ (ε + y) ^ p := Real.rpow_le_rpow (by positivity) hs hp
  refine (norm_eF₂_le k hp hB hε hy0 ht).trans ?_
  rw [zetaConst]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have e1 : p * B 1 / ε = 2 * p * B 1 * (2 * ε)⁻¹ := by field_simp
  have e2 : p * (p + 1) * B 0 / (4 * ε ^ 2) = p * (p + 1) * B 0 * (2 * ε)⁻¹ ^ 2 := by
    field_simp; ring
  rw [e1, e2]
  have h3 : 0 < (2 * ε) ^ p := by positivity
  have h4 : (0 : ℝ) ≤ (ε + y)⁻¹ := by positivity
  gcongr

/-- `Q_p = (Y-ε)/12 ζ_p + C/(2π) ε^{-p} + C N/(2π) ε^{k-p}`: the constant of the residual with
exponent `p`. The three terms belong to the main interval, the tail `t > Y` and the cusp `t < ε`.
`C` is the constant of the decay of `g` on the axis. -/
noncomputable def residConst (N : ℕ) (C : ℝ) (B : ℕ → ℝ) (k p ε Y : ℝ) : ℝ :=
  (Y - ε) / 12 * zetaConst B p ε + C / (2 * Real.pi) * ε ^ (-p) +
    C * N / (2 * Real.pi) * ε ^ (k - p)

/-- The residual with exponent `p ≥ k ≥ 0` is at most `Q_p (δ² + e^{-2πY} + e^{-2π/(Nε)})` on
`[ε, Y]`. -/
theorem resid_le_residConst (hk : 0 ≤ k) (hp : k ≤ p) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C) {ε Y δ : ℝ}
    (hε : 0 < ε) (hB : AxisBound g ε Y B) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ) {y : ℝ}
    (hy : y ∈ Icc ε Y) :
    ‖resid k p g M r y‖ ≤ residConst N C B k p ε Y * errScale N ε Y δ := by
  have hY : ε ≤ Y := hy.1.trans hy.2
  have hy0 : 0 < y := hε.trans_le hy.1
  have hp0 : 0 ≤ p := hk.trans hp
  have hπ := Real.pi_pos
  have hζ0 := zetaConst_nonneg hp0 hε fun j hj => hB.nonneg hY hj
  have h1 := eF_residual hk hp hN hg hC h hy0 hε hr
    fun t ht => norm_eF₂_le_zetaConst k hp0 hε hB hy ht
  have h2 : y ^ (-p) ≤ ε ^ (-p) := Real.rpow_le_rpow_of_nonpos hε hy.1 (by linarith)
  have h3 : y ^ (k - p) ≤ ε ^ (k - p) := Real.rpow_le_rpow_of_nonpos hε hy.1 (by linarith)
  have he₁ := Real.exp_pos (-(2 * Real.pi * Y))
  have he₂ := Real.exp_pos (-(2 * Real.pi / (N * ε)))
  have hδ := sq_nonneg δ
  have hYε : 0 ≤ (Y - ε) / 12 * zetaConst B p ε := by
    have := sub_nonneg.2 hY
    positivity
  have hb : 0 ≤ C / (2 * Real.pi) * ε ^ (-p) := by positivity
  have hc : 0 ≤ C * N / (2 * Real.pi) * ε ^ (k - p) := by positivity
  rw [resid]
  refine h1.trans ?_
  rw [residConst, errScale]
  have a1 : C * y ^ (-p) * (1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * Y)) ≤
      C / (2 * Real.pi) * ε ^ (-p) * Real.exp (-(2 * Real.pi * Y)) := by
    have : C * y ^ (-p) * (1 / (2 * Real.pi)) ≤ C / (2 * Real.pi) * ε ^ (-p) := by
      rw [show C * y ^ (-p) * (1 / (2 * Real.pi)) = C / (2 * Real.pi) * y ^ (-p) by ring]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    exact mul_le_mul_of_nonneg_right this he₁.le
  have a2 : C * y ^ (k - p) * (N / (2 * Real.pi)) * Real.exp (-(2 * Real.pi / (N * ε))) ≤
      C * N / (2 * Real.pi) * ε ^ (k - p) * Real.exp (-(2 * Real.pi / (N * ε))) := by
    have : C * y ^ (k - p) * (N / (2 * Real.pi)) ≤ C * N / (2 * Real.pi) * ε ^ (k - p) := by
      rw [show C * y ^ (k - p) * (N / (2 * Real.pi)) = C * N / (2 * Real.pi) * y ^ (k - p) by ring]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    exact mul_le_mul_of_nonneg_right this he₂.le
  nlinarith [mul_nonneg hYε he₁.le, mul_nonneg hYε he₂.le, mul_nonneg hb hδ, mul_nonneg hb he₂.le,
    mul_nonneg hc hδ, mul_nonneg hc he₁.le]

/-! ### The residual, its derivative and `L_k R` -/

/-- `R' = -k c_k R_{k+1}`. -/
lemma deriv_shadowResidual (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C)
    (h : AxisDecay k N g C) {M : ℕ} {r : ℕ → ℝ} (hr : ∀ j ≤ M, 0 ≤ r j) {y : ℝ} (hy : 0 < y) :
    deriv (shadowResidual k g M r) y = ck k * (-k * resid k (k + 1) g M r y) := by
  have h1 : HasDerivAt (shadowResidual k g M r) (ck k * (-k * resid k (k + 1) g M r y)) y := by
    refine ((hasDerivAt_resid k hg hC h hr hy).const_mul (ck k)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy] with z hz using shadowResidual_eq k g M r hz.le
  exact h1.deriv

/-- `L_k R = c_k (k² y R_{k+1} - k(k+1) y² R_{k+2})`. -/
lemma recOp_shadowResidual (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C)
    (h : AxisDecay k N g C) {M : ℕ} {r : ℕ → ℝ} (hr : ∀ j ≤ M, 0 ≤ r j) {y : ℝ} (hy : 0 < y) :
    recOp k (deriv (shadowResidual k g M r)) y = ck k * (k ^ 2 * y * resid k (k + 1) g M r y -
      k * (k + 1) * y ^ 2 * resid k (k + 2) g M r y) := by
  rw [← (h2Dom_resid hg hC h one_pos one_lt_two hr).2 y hy, recOp, recOp]
  congr 2
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [lt_mem_nhds hy] with z hz
  rw [deriv_shadowResidual hg hC h hr hz]

/-- The residual lies in `H²`. -/
lemma h2Dom_shadowResidual (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C)
    (h : AxisDecay k N g C) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {M : ℕ} {r : ℕ → ℝ}
    (hr : ∀ j ≤ M, 0 ≤ r j) :
    H2Dom k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) := by
  obtain ⟨h3, h4⟩ := h2Dom_resid hg hC h hε hY hr
  refine ⟨fun y hy => ?_, h3.ac.congr fun y hy => ?_, h3.sq.ae_eq ((ae_muP_iff hε).2 ?_)⟩
  · rw [deriv_shadowResidual hg hC h hr (hε.trans_le hy.1)]; exact h3.hasDeriv y hy
  · rw [uIcc_of_le hY.le] at hy
    simp only [deriv_shadowResidual hg hC h hr (hε.trans_le hy.1)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [recOp_shadowResidual hg hC h hr (hε.trans hy.1), h4 y (hε.trans hy.1)]

/-- **Lemma 5.5, the pointwise bounds.** For `y` in `[ε, Y]` the residual `R`, its derivative and
`L_k R` are at most `|c_k| K_k E`, `|c_k| k K_{k+1} E` and
`|c_k| (k² Y K_{k+1} + k(k+1) Y² K_{k+2}) E`, where `E = δ² + e^{-2πY} + e^{-2π/(Nε)}`. -/
theorem residual_pointwise (hk : 0 ≤ k) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C) {ε Y δ : ℝ}
    (hε : 0 < ε) (hB : AxisBound g ε Y B) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ) {y : ℝ}
    (hy : y ∈ Icc ε Y) :
    ‖shadowResidual k g M r y‖ ≤ 2 ^ (k - 1) * residConst N C B k k ε Y * errScale N ε Y δ ∧
    ‖deriv (shadowResidual k g M r) y‖ ≤
      2 ^ (k - 1) * (k * residConst N C B k (k + 1) ε Y) * errScale N ε Y δ ∧
    ‖recOp k (deriv (shadowResidual k g M r)) y‖ ≤
      2 ^ (k - 1) * (k ^ 2 * Y * residConst N C B k (k + 1) ε Y +
        k * (k + 1) * Y ^ 2 * residConst N C B k (k + 2) ε Y) * errScale N ε Y δ := by
  have hy0 : 0 < y := hε.trans_le hy.1
  have hr0 : ∀ j ≤ M, 0 ≤ r j := fun j hj => hε.le.trans (hr.mem hj).1
  have e0 := resid_le_residConst hk le_rfl hN hg hC h hε hB hr hy
  have e1 := resid_le_residConst hk (by linarith : k ≤ k + 1) hN hg hC h hε hB hr hy
  have e2 := resid_le_residConst hk (by linarith : k ≤ k + 2) hN hg hC h hε hB hr hy
  have hc : (0 : ℝ) ≤ 2 ^ (k - 1) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [shadowResidual_eq k g M r hy0.le, norm_mul, norm_ck, mul_assoc]
    exact mul_le_mul_of_nonneg_left e0 hc
  · rw [deriv_shadowResidual hg hC h hr0 hy0, norm_mul, norm_mul, norm_neg, norm_real,
      Real.norm_of_nonneg hk, norm_ck, mul_assoc, mul_assoc k]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hk) hc
  · rw [recOp_shadowResidual hg hC h hr0 hy0, norm_mul, norm_ck, mul_assoc ((2 : ℝ) ^ (k - 1))]
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine (norm_sub_le _ _).trans ?_
    have n1 : ‖(k : ℂ) ^ 2 * y * resid k (k + 1) g M r y‖ =
        k ^ 2 * y * ‖resid k (k + 1) g M r y‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_real, norm_real, Real.norm_of_nonneg hk,
        Real.norm_of_nonneg hy0.le]
    have n2 : ‖(k : ℂ) * (k + 1) * y ^ 2 * resid k (k + 2) g M r y‖ =
        k * (k + 1) * y ^ 2 * ‖resid k (k + 2) g M r y‖ := by
      have : (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, norm_mul, norm_mul, norm_pow, this, norm_real, norm_real, norm_real,
        Real.norm_of_nonneg hk, Real.norm_of_nonneg hy0.le, Real.norm_of_nonneg (by linarith)]
    rw [n1, n2]
    have hyY := hy.2
    have hY0 : 0 ≤ Y := hy0.le.trans hy.2
    calc _ ≤ k ^ 2 * Y * (residConst N C B k (k + 1) ε Y * errScale N ε Y δ) +
          k * (k + 1) * Y ^ 2 * (residConst N C B k (k + 2) ε Y * errScale N ε Y δ) := by gcongr
      _ = _ := by ring

/-! ### Lemma 5.5 with the explicit constant -/

/-- The constant of Lemma 5.5,
`Q = |c_k|² (Y-ε) Y^k (Q_k²/ε² + k² Q_{k+1}² + (k² Y Q_{k+1} + k(k+1) Y² Q_{k+2})²/ε²)`, with
`|c_k|² = 4^{k-1}` and the constants `Q_p` of `residConst`. -/
noncomputable def graphConst (N : ℕ) (C : ℝ) (B : ℕ → ℝ) (k ε Y : ℝ) : ℝ :=
  4 ^ (k - 1) * (Y - ε) * Y ^ k *
    (residConst N C B k k ε Y ^ 2 / ε ^ 2 + k ^ 2 * residConst N C B k (k + 1) ε Y ^ 2 +
      (k ^ 2 * Y * residConst N C B k (k + 1) ε Y +
        k * (k + 1) * Y ^ 2 * residConst N C B k (k + 2) ε Y) ^ 2 / ε ^ 2)

lemma integral_rpow_le {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) (q : ℝ) {c : ℝ}
    (hc : ∀ y ∈ Icc ε Y, y ^ q ≤ c) : ∫ y in ε..Y, y ^ q ≤ (Y - ε) * c := by
  have h1 := intervalIntegral.integral_mono_on hY.le
    ((continuousOn_rpow_Icc' (Y := Y) hε q).intervalIntegrable_of_Icc (μ := volume) hY.le)
    (continuous_const.intervalIntegrable (μ := volume) ε Y) hc
  simpa using h1

/-- **Lemma 5.5 with an explicit constant.** Let `k ≥ 0`, let `g` be holomorphic on the upper
half-plane with `|g(it)| ≤ C e^{-2πt}` and `|g(it)| ≤ C t^{k-2} e^{-2π/(Nt)}` for `t > 0`, and with
`|g^{(j)}(it)| ≤ B_j e^{-2πt}` on `[ε, Y]` for `j = 0, 1, 2`. Then the quadrature residual `R` of
Theorem 4.8 lies in `H²` and `‖R‖² + E(R) + ‖L_k R‖² ≤ Q (δ² + e^{-2πY} + e^{-2π/(Nε)})²` with the
constant `Q` of `graphConst`. -/
theorem graph_norm_residual_explicit (hk : 0 ≤ k) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C) {ε Y δ : ℝ}
    (hε : 0 < ε) (hY : ε < Y) (hB : AxisBound g ε Y B) {M : ℕ} {r : ℕ → ℝ}
    (hr : IsMesh M r ε Y δ) :
    H2Dom k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ∧
    graphNormSq k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ≤
      graphConst N C B k ε Y * errScale N ε Y δ ^ 2 := by
  have hr0 : ∀ j ≤ M, 0 ≤ r j := fun j hj => hε.le.trans (hr.mem hj).1
  have h8 := h2Dom_shadowResidual hg hC h hε hY hr0
  refine ⟨h8, ?_⟩
  have hY0 := hε.trans hY
  have hYε : 0 ≤ Y - ε := (sub_pos.2 hY).le
  set S := errScale N ε Y δ with hS
  set K₀ := residConst N C B k k ε Y with hK₀
  set K₁ := residConst N C B k (k + 1) ε Y with hK₁
  set K₂ := residConst N C B k (k + 2) ε Y with hK₂
  have b0 := fun y hy => (residual_pointwise hk hN hg hC h hε hB hr (y := y) hy).1
  have b1 := fun y hy => (residual_pointwise hk hN hg hC h hε hB hr (y := y) hy).2.1
  have b2 := fun y hy => (residual_pointwise hk hN hg hC h hε hB hr (y := y) hy).2.2
  have i0 := weighted_le hε hY (k - 2) b0
  have i1 := weighted_le hε hY k b1
  have i2 := weighted_le hε hY (k - 2) b2
  have w1 : ∫ y in ε..Y, y ^ k ≤ (Y - ε) * Y ^ k :=
    integral_rpow_le hε hY k fun y hy => Real.rpow_le_rpow (hε.le.trans hy.1) hy.2 hk
  have w2 : ∫ y in ε..Y, y ^ (k - 2) ≤ (Y - ε) * (Y ^ k / ε ^ 2) := by
    refine integral_rpow_le hε hY (k - 2) fun y hy => ?_
    have hy0 := hε.trans_le hy.1
    rw [Real.rpow_sub hy0, Real.rpow_two]
    have := Real.rpow_le_rpow hy0.le hy.2 hk
    have := pow_le_pow_left₀ hε.le hy.1 2
    gcongr
  have e0 : ∀ F : ℝ → ℂ, normSq k ε Y F = ∫ y in ε..Y, y ^ (k - 2) * ‖F y‖ ^ 2 := fun F => by
    simp only [normSq, mul_comm]
  have h4 : (4 : ℝ) ^ (k - 1) = (2 ^ (k - 1)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
    norm_num
  rw [graphNormSq, e0, e0, (h8.formDom hε hY).2, graphConst, h4]
  calc _ ≤ (Y - ε) * (Y ^ k / ε ^ 2) * (2 ^ (k - 1) * K₀ * S) ^ 2 +
        (Y - ε) * Y ^ k * (2 ^ (k - 1) * (k * K₁) * S) ^ 2 +
        (Y - ε) * (Y ^ k / ε ^ 2) * (2 ^ (k - 1) * (k ^ 2 * Y * K₁ + k * (k + 1) * Y ^ 2 * K₂) *
          S) ^ 2 :=
        add_le_add (add_le_add (i0.trans (mul_le_mul_of_nonneg_right w2 (sq_nonneg _)))
          (i1.trans (mul_le_mul_of_nonneg_right w1 (sq_nonneg _))))
          (i2.trans (mul_le_mul_of_nonneg_right w2 (sq_nonneg _)))
    _ = _ := by ring

/-- **Theorem 5.6, equation (25), with the explicit constant**: the coefficients `c_n` of the
quadrature residual on the eigenfunctions of `L_k` satisfy `Σ_{λ_n > Λ} |c_n|² ≤ Λ⁻¹ E(R) ≤
Q Λ⁻¹ (δ² + e^{-2πY} + e^{-2π/(Nε)})²` for every `Λ > 0`, with the constant `Q` of `graphConst`. -/
theorem spectral_concentration_explicit (hk : 0 ≤ k) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C)
    {ε Y δ : ℝ} (hε : 0 < ε) (hY : ε < Y) (hB : AxisBound g ε Y B) {M : ℕ} {r : ℕ → ℝ}
    (hr : IsMesh M r ε Y δ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∑' n, {n | Λ < lam k (Real.log (Y / ε)) n}.indicator
        (fun n => ‖coef k ε Y (shadowResidual k g M r) n‖ ^ 2) n ≤
      Λ⁻¹ * energy k ε Y (shadowResidual k g M r) ∧
    Λ⁻¹ * energy k ε Y (shadowResidual k g M r) ≤
      graphConst N C B k ε Y * Λ⁻¹ * errScale N ε Y δ ^ 2 := by
  obtain ⟨h2, h3⟩ := graph_norm_residual_explicit hk hN hg hC h hε hY hB hr
  refine ⟨(spectral_tail hε hY (h2.formDom hε hY).1 hΛ).2, ?_⟩
  have h4 : energy k ε Y (shadowResidual k g M r) ≤
      graphConst N C B k ε Y * errScale N ε Y δ ^ 2 :=
    ((le_add_of_nonneg_left (normSq_nonneg (k := k) hε hY (shadowResidual k g M r))).trans
      (le_add_of_nonneg_right
        (normSq_nonneg (k := k) hε hY (recOp k (deriv (shadowResidual k g M r)))))).trans h3
  calc _ ≤ Λ⁻¹ * (graphConst N C B k ε Y * errScale N ε Y δ ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hΛ.le)
    _ = _ := by ring

/-- **Proposition 6.7, with the explicit constant.** The trace of the quadrature residual at the
prompt boundary `Y` satisfies `|R(Y)| ≤ C_sob (‖R‖² + E(R))^{1/2} ≤
C_sob √Q (δ² + e^{-2πY} + e^{-2π/(Nε)})`, with the Sobolev constant `C_sob` of `sobC` and the
constant `Q` of `graphConst`. -/
theorem boundary_trace_explicit (hk : 0 ≤ k) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C)
    {ε Y δ : ℝ} (hε : 0 < ε) (hY : ε < Y) (hB : AxisBound g ε Y B) {M : ℕ} {r : ℕ → ℝ}
    (hr : IsMesh M r ε Y δ) :
    ‖shadowResidual k g M r Y‖ ≤ sobC k ε Y * √(normSq k ε Y (shadowResidual k g M r) +
      energy k ε Y (shadowResidual k g M r)) ∧
    sobC k ε Y * √(normSq k ε Y (shadowResidual k g M r) +
      energy k ε Y (shadowResidual k g M r)) ≤
        sobC k ε Y * (√(graphConst N C B k ε Y) * errScale N ε Y δ) := by
  obtain ⟨h2, h3⟩ := graph_norm_residual_explicit hk hN hg hC h hε hY hB hr
  refine ⟨trace_le hε hY (h2.formDom hε hY).1 ⟨hY.le, le_rfl⟩,
    mul_le_mul_of_nonneg_left ?_ (sobC_nonneg hY)⟩
  rw [← Real.sqrt_sq (errScale_pos N ε Y δ).le, ← Real.sqrt_mul' _ (sq_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right
    (normSq_nonneg (k := k) hε hY (recOp k (deriv (shadowResidual k g M r))))).trans h3)

end ContextShadow
