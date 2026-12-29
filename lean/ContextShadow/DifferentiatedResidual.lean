/-
"Every Context Casts a Shadow", Lemma B.3 and the proof of Lemma 5.5: the trapezoidal error for the
differentiated integrands `∂_y^j F`, and the derivatives of the quadrature residual.

`Integrand.lean` has the estimate of Lemma B.3 on `[ε, Y]` for any bound `ζ` of `|∂_t² ∂_y^j F|`.
Here the bounds of Lemma B.2 are put in, the relation `L_k R = -y² R'' - k y R'` is proved, and the
`j`-th derivative of the residual `R = 𝒢_M - 𝒢` is shown to be `c_k` times the quadrature residual
of `∂_y^j F` against the integral over `(0, ∞)`. Since `∂_y^j F = (-1)^j k(k+1)⋯(k+j-1) F_{k+j}`
with `F_p(t,y) = conj(g(it)) i^{1-k} (t+y)^{-p}`, that residual has, besides the trapezoidal error,
the two truncation terms of Theorem 4.8 with the factors `y^{-k-j}` and `y^{-j}`.
-/
import ContextShadow.GraphNormConstant

namespace ContextShadow

open Complex UpperHalfPlane MeasureTheory Set Filter Topology RecencyOperator
open scoped ComplexConjugate MatrixGroups

/-! ### The relation `L_k R = -y² R'' - k y R'` -/

/-- `L_k R = -y² R'' - k y R'` at a point `y > 0` where `R'` has the derivative `R''`. -/
theorem recOp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℝ) {R' : ℝ → E} {R'' : E} {y : ℝ} (hy : 0 < y)
    (h : HasDerivAt R' R'' y) : recOp k R' y = -(y ^ 2 • R'') - (k * y) • R' y := by
  have h1 : HasDerivAt (fun z => z ^ k • R' z) (y ^ k • R'' + (k * y ^ (k - 1)) • R' y) y :=
    (Real.hasDerivAt_rpow_const (p := k) (Or.inl hy.ne')).smul h
  have e1 : y ^ (2 - k) * y ^ k = y ^ 2 := by
    rw [← Real.rpow_add hy, show 2 - k + k = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have e2 : y ^ (2 - k) * (k * y ^ (k - 1)) = k * y := by
    rw [mul_left_comm, ← Real.rpow_add hy, show 2 - k + (k - 1) = 1 by ring, Real.rpow_one]
  rw [recOp, h1.deriv, smul_add, smul_smul, smul_smul, e1, e2, neg_add, sub_eq_add_neg]

variable {k : ℝ} {g : ℂ → ℂ} {N : ℕ} {C : ℝ}

/-! ### The derivatives of the residual -/

/-- `R^{(j)} = (-1)^j k(k+1)⋯(k+j-1) c_k R_{k+j}`. -/
lemma iteratedDeriv_shadowResidual_eq (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C)
    (h : AxisDecay k N g C) {M : ℕ} {r : ℕ → ℝ} (hr : ∀ i ≤ M, 0 ≤ r i) (j : ℕ) {y : ℝ}
    (hy : 0 < y) : iteratedDeriv j (shadowResidual k g M r) y =
      ck k * (yCoeff k j * resid k (k + j) g M r y) := by
  induction j generalizing y with
  | zero => simp [yCoeff, iteratedDeriv_zero, shadowResidual_eq k g M r hy.le]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have h1 : iteratedDeriv j (shadowResidual k g M r) =ᶠ[𝓝 y]
        fun y => ck k * (yCoeff k j * resid k (k + j) g M r y) := by
      filter_upwards [lt_mem_nhds hy] with z hz using ih hz
    rw [h1.deriv_eq, (((hasDerivAt_resid (k + j) hg hC h hr hy).const_mul _).const_mul _).deriv,
      yCoeff, yCoeff, Finset.prod_range_succ]
    push_cast
    rw [show k + ((j : ℝ) + 1) = k + j + 1 by ring]
    ring

/-- The quadrature residual of the differentiated integrand `∂_y^j F` is
`(-1)^j k(k+1)⋯(k+j-1) R_{k+j}`. -/
lemma differentiated_resid_eq (k : ℝ) (g : ℂ → ℂ) (j : ℕ) {M : ℕ} {r : ℕ → ℝ}
    (hr : ∀ i ≤ M, 0 ≤ r i) {y : ℝ} (hy : 0 < y) :
    trapSum M r (fun t => iteratedDeriv j (fun y => eF k k g y t) y) -
      ∫ t in Ioi 0, iteratedDeriv j (fun y => eF k k g y t) y =
      yCoeff k j * resid k (k + j) g M r y := by
  have h1 : trapSum M r (fun t => iteratedDeriv j (fun y => eF k k g y t) y) =
      yCoeff k j * trapSum M r (eF k (k + j) g y) := by
    rw [trapSum, trapSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [iteratedDeriv_eF_y k g j (hr i (by simpa [Nat.lt_succ_iff] using hi)) hy, mul_smul_comm]
  have h2 : ∫ t in Ioi 0, iteratedDeriv j (fun y => eF k k g y t) y =
      yCoeff k j * ∫ t in Ioi 0, eF k (k + j) g y t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      iteratedDeriv_eF_y k g j (le_of_lt ht) hy
  rw [h1, h2, resid, mul_sub]

/-- **Lemma 5.5, the derivatives of the residual.** For every `j` (the paper uses `j = 1, 2`) the
`j`-th derivative of the quadrature residual `R = 𝒢_M - 𝒢` at `y > 0` is `c_k` times the
quadrature residual of the differentiated integrand:
`R^{(j)}(y) = c_k (Σ_m ∂_y^j F(y_m,y) Δy_m - ∫_0^∞ ∂_y^j F(t,y) dt)`. -/
theorem iteratedDeriv_shadowResidual (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C)
    (h : AxisDecay k N g C) {M : ℕ} {r : ℕ → ℝ} (hr : ∀ i ≤ M, 0 ≤ r i) (j : ℕ) {y : ℝ}
    (hy : 0 < y) : iteratedDeriv j (shadowResidual k g M r) y =
      ck k * (trapSum M r (fun t => iteratedDeriv j (fun y => eF k k g y t) y) -
        ∫ t in Ioi 0, iteratedDeriv j (fun y => eF k k g y t) y) := by
  rw [differentiated_resid_eq k g j hr hy, iteratedDeriv_shadowResidual_eq hg hC h hr j hy]

/-- **Lemma B.3, the relation `L_k R = -y² R'' - k y R'`** for the quadrature residual. -/
theorem recOp_shadowResidual_derivs (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C)
    (h : AxisDecay k N g C) {M : ℕ} {r : ℕ → ℝ} (hr : ∀ i ≤ M, 0 ≤ r i) {y : ℝ} (hy : 0 < y) :
    recOp k (deriv (shadowResidual k g M r)) y =
      -(y ^ 2 • iteratedDeriv 2 (shadowResidual k g M r) y) -
        (k * y) • deriv (shadowResidual k g M r) y := by
  refine recOp_eq k hy ?_
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine DifferentiableAt.hasDerivAt ?_
  have h1 : deriv (shadowResidual k g M r) =ᶠ[𝓝 y]
      fun y => ck k * (-k * resid k (k + 1) g M r y) := by
    filter_upwards [lt_mem_nhds hy] with z hz using deriv_shadowResidual hg hC h hr hz
  exact (((hasDerivAt_resid (k + 1) hg hC h hr hy).const_mul _).const_mul
    _).differentiableAt.congr_of_eventuallyEq h1

/-! ### Lemma B.3 -/

/-- **Lemma B.3 with the truncation terms**: the analogue of Theorem 4.8 for the differentiated
integrand `∂_y^j F`, `k ≥ 0`. The trapezoidal sum over a partition of `[ε, Y]` differs from the
integral over `(0, ∞)` by at most `(Y-ε)/12 ζ δ²` plus `k(k+1)⋯(k+j-1)` times
`C y^{-k-j}/(2π) e^{-2πY} + C N y^{-j}/(2π) e^{-2π/(Nε)}`, where `ζ` bounds `|∂_t² ∂_y^j F|` on
`[ε, Y]`. -/
theorem differentiated_residual (hk : 0 ≤ k) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C) (j : ℕ)
    {y : ℝ} (hy : 0 < y) {ε Y δ ζ : ℝ} (hε : 0 < ε) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ)
    (hζ : ∀ t ∈ Icc ε Y, ‖iteratedDeriv 2 (fun t => iteratedDeriv j (fun y => eF k k g y t) y) t‖
      ≤ ζ) :
    ‖trapSum M r (fun t => iteratedDeriv j (fun y => eF k k g y t) y) -
      ∫ t in Ioi 0, iteratedDeriv j (fun y => eF k k g y t) y‖ ≤ (Y - ε) / 12 * ζ * δ ^ 2 +
        |yCoeff k j| * (C * y ^ (-(k + j)) * (1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * Y)) +
          C * y ^ (-(j : ℝ)) * (N / (2 * Real.pi)) * Real.exp (-(2 * Real.pi / (N * ε)))) := by
  have hY : ε ≤ Y := (hr.mem (Nat.zero_le M)).1.trans (hr.mem (Nat.zero_le M)).2
  have hr0 : ∀ i ≤ M, 0 ≤ r i := fun i hi => hε.le.trans (hr.mem hi).1
  have hπ := Real.pi_pos
  have hζ0 : 0 ≤ ζ := (norm_nonneg _).trans (hζ ε (left_mem_Icc.2 hY))
  have hYε : 0 ≤ Y - ε := sub_nonneg.2 hY
  rw [differentiated_resid_eq k g j hr0 hy, norm_mul, norm_real, Real.norm_eq_abs]
  rcases eq_or_lt_of_le (abs_nonneg (yCoeff k j)) with h0 | h0
  · rw [← h0, zero_mul, zero_mul, add_zero]
    positivity
  have hζ' : ∀ t ∈ Icc ε Y, ‖eF₂ k (k + j) g y t‖ ≤ ζ / |yCoeff k j| := fun t ht => by
    have h1 := hζ t ht
    rw [iteratedDeriv_mixed k hg j (hε.trans_le ht.1) hy, norm_mul, norm_real,
      Real.norm_eq_abs] at h1
    rwa [le_div_iff₀' h0]
  have h2 := eF_residual hk (by linarith [Nat.cast_nonneg (α := ℝ) j] : k ≤ k + j) hN hg hC h hy
    hε hr hζ'
  rw [show k - (k + j) = -(j : ℝ) by ring] at h2
  rw [← resid] at h2
  calc _ ≤ |yCoeff k j| * ((Y - ε) / 12 * (ζ / |yCoeff k j|) * δ ^ 2 +
        (C * y ^ (-(k + j)) * (1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * Y)) +
          C * y ^ (-(j : ℝ)) * (N / (2 * Real.pi)) * Real.exp (-(2 * Real.pi / (N * ε))))) :=
        mul_le_mul_of_nonneg_left h2 h0.le
    _ = _ := by field_simp

/-- **Lemma B.3 with the bounds of Lemma B.2.** For `k ≥ 0`, under the hypotheses of Lemma A.1,
the trapezoidal sums of `∂_y F` and `∂_y² F` over a partition of `[ε, Y]` with steps at most `δ`
differ from the integrals over `[ε, Y]` by at most `(Y-ε)/12 δ²` times the bounds of
`|∂_t² ∂_y F|` and `|∂_t² ∂_y² F|` of Lemma B.2. -/
theorem differentiated_trapezoid_explicit (hk : 0 ≤ k)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {ε Y δ : ℝ} {B : ℕ → ℝ} (h : AxisBound g ε Y B)
    (hε : 0 < ε) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ) {y : ℝ} (hy : 0 < y) :
    ‖trapSum M r (fun t => deriv (fun y => eF k k g y t) y) -
      ∫ t in ε..Y, deriv (fun y => eF k k g y t) y‖ ≤ (Y - ε) / 12 *
        (k * (B 2 + 2 * (k + 1) * B 1 * (ε + y)⁻¹ + (k + 1) * (k + 2) * B 0 * (ε + y)⁻¹ ^ 2) /
          (ε + y) ^ (k + 1) * Real.exp (-(2 * Real.pi * ε))) * δ ^ 2 ∧
    ‖trapSum M r (fun t => iteratedDeriv 2 (fun y => eF k k g y t) y) -
      ∫ t in ε..Y, iteratedDeriv 2 (fun y => eF k k g y t) y‖ ≤ (Y - ε) / 12 *
        (k * (k + 1) *
          (B 2 + 2 * (k + 2) * B 1 * (ε + y)⁻¹ + (k + 2) * (k + 3) * B 0 * (ε + y)⁻¹ ^ 2) /
          (ε + y) ^ (k + 2) * Real.exp (-(2 * Real.pi * ε))) * δ ^ 2 := by
  have h1 := differentiated_trapezoid k hg 1 hε hr hy fun t ht => by
    simpa only [iteratedDeriv_one] using (mixed_partial_bounds hk hg h hε hy ht).2.1
  simp only [iteratedDeriv_one] at h1
  exact ⟨h1, differentiated_trapezoid k hg 2 hε hr hy fun t ht =>
    (mixed_partial_bounds hk hg h hε hy ht).2.2⟩

end ContextShadow
