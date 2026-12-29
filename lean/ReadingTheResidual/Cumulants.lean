/-
"Reading the Residual", Proposition 5.1, second part: the cumulants of the moving average
`S = ∑_t w_t A_t A_tᵀ / n` and of the Wishart law fitted to its first two cumulants, their ratio
(21), the stationary form (22) and its limit.

The logarithm of the transform (20) is `-(n/2) ∑_t ∑_i log(1 - 2 s w_t θ_i / n)` along the line
`s ↦ s Θ`, with `θ_i` the eigenvalues of `Θ`. The logarithms are expanded in powers of `s`, the sums
are exchanged, and the cumulants are read off as derivatives at `0`.
-/
import ReadingTheResidual.MovingAverage
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic

namespace ReadingTheResidual

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ### Power series -/

/-- The derivatives at `0` of a function given by a power series near `0`. -/
lemma iteratedDeriv_of_hasSum {f : ℝ → ℝ} {a : ℕ → ℝ}
    (h : ∀ᶠ s in 𝓝 0, HasSum (fun k => a k * s ^ k) (f s)) (k : ℕ) :
    iteratedDeriv k f 0 = k.factorial * a k := by
  have h1 : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h] with s hs
    simpa [mul_comm] using hs
  have h2 := h1.analyticAt.hasFPowerSeriesAt
  have h3 := h1.eq_formalMultilinearSeries h2
  have h4 := congrArg (fun p => p.coeff k) h3
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h4
  rw [h4]
  field_simp

section Weights

variable {T : Type*} {w : T → ℝ}

lemma weight_le_one (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) (t : T) : w t ≤ 1 :=
  le_hasSum hw t fun s _ => h0 s

lemma summable_weight_pow (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) (k : ℕ) :
    Summable fun t => w t ^ (k + 1) := by
  refine hw.summable.of_nonneg_of_le (fun t => pow_nonneg (h0 t) _) fun t => ?_
  rw [pow_succ]
  exact mul_le_of_le_one_left (h0 t) (pow_le_one₀ (h0 t) (weight_le_one h0 hw t))

/-- `-∑_t log(1 - w_t x) = ∑_{k ≥ 1} (∑_t w_t^k) x^k / k` for `|x| < 1`. -/
lemma hasSum_log_weights (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => (∑' t, w t ^ (k + 1)) * (x ^ (k + 1) / (k + 1)))
      (∑' t, -Real.log (1 - w t * x)) := by
  have hlt : ∀ t, |w t * x| < 1 := fun t => by
    rw [abs_mul, abs_of_nonneg (h0 t)]
    exact (mul_le_of_le_one_left (abs_nonneg x) (weight_le_one h0 hw t)).trans_lt hx
  have h1 : ∀ t, HasSum (fun k : ℕ => (w t * x) ^ (k + 1) / (k + 1)) (-Real.log (1 - w t * x)) :=
    fun t => Real.hasSum_pow_div_log_of_abs_lt_one (hlt t)
  have h2 : Summable fun p : T × ℕ => (w p.1 * x) ^ (p.2 + 1) / ((p.2 : ℝ) + 1) := by
    have h3 : Summable fun p : T × ℕ => w p.1 * |x| ^ p.2 :=
      hw.summable.mul_of_nonneg (summable_geometric_of_lt_one (abs_nonneg x) hx) h0
        fun k => pow_nonneg (abs_nonneg x) k
    refine Summable.of_norm_bounded h3 fun p => ?_
    rw [norm_div, norm_pow, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 p.1), mul_pow]
    have h4 : (1 : ℝ) ≤ ‖(p.2 : ℝ) + 1‖ := by
      rw [Real.norm_of_nonneg (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) p.2]
    refine (div_le_self (by have := h0 p.1; positivity) h4).trans ?_
    refine mul_le_mul ?_ ?_ (by positivity) (h0 p.1)
    · rw [pow_succ]
      exact mul_le_of_le_one_left (h0 _) (pow_le_one₀ (h0 _) (weight_le_one h0 hw _))
    · rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hx.le
  have h5 := h2.hasSum
  have h6 := h5.prod_fiberwise h1
  rw [h6.tsum_eq]
  have h7 := ((Equiv.prodComm ℕ T).hasSum_iff.2 h5).prod_fiberwise
    (g := fun k : ℕ => (∑' t, w t ^ (k + 1)) * (x ^ (k + 1) / (k + 1))) fun k => ?_
  · exact h7
  · have h8 := (summable_weight_pow h0 hw k).hasSum.mul_right (x ^ (k + 1) / (k + 1))
    refine h8.congr_fun fun t => ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
    rw [mul_pow]; ring

end Weights

/-! ### Cumulants of the moving average and of a Wishart law -/

section Laws

variable {T m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n] [MeasurableSpace Ω]
  {P : Measure Ω} {A : T → Ω → Matrix m n ℝ} {Θ : Matrix m m ℝ} {w : T → ℝ}

/-- The `k`-th cumulant of `tr(Θ S)`: the `k`-th derivative at `0` of the logarithm of the moment
generating function `s ↦ E exp(s tr(Θ S))`. As `Θ` varies these numbers carry the `k`-th cumulant
of the random matrix `S`. -/
noncomputable def cumulant (P : Measure Ω) (S : Ω → Matrix m m ℝ) (Θ : Matrix m m ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k (cgf (fun ω => (Θ * S ω).trace) P) 0

/-- The logarithm of the transform `det(I - 2σΘ)^{-ν/2}` of a Wishart law `W_m(ν, σ I)`, along the
line `s ↦ s Θ`. The degree `ν` is any real number, since a fractional degree is what the
effective sample size produces. -/
noncomputable def wishartCgf (ν σ : ℝ) (Θ : Matrix m m ℝ) (s : ℝ) : ℝ :=
  -(ν / 2) * Real.log (1 - (2 * σ * s) • Θ).det

/-- The `k`-th cumulant of the Wishart transform with real degree `ν` and scale `σ`. -/
noncomputable def wishartCumulant (ν σ : ℝ) (Θ : Matrix m m ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k (wishartCgf ν σ Θ) 0

/-- The trace of a power is the power sum of the eigenvalues. -/
lemma trace_pow_eq (hΘ : Θ.IsHermitian) (k : ℕ) :
    (Θ ^ k).trace = ∑ i, hΘ.eigenvalues i ^ k := by
  have hsa : IsSelfAdjoint Θ := hΘ
  rw [← cfc_pow_id (R := ℝ) Θ k, hΘ.cfc_eq]
  simp only [IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [trace_mul_comm, ← mul_assoc, Unitary.star_mul_self_of_mem hΘ.eigenvectorUnitary.2, one_mul,
    trace_diagonal]
  simp

lemma log_det_one_sub (hΘ : Θ.IsHermitian) {c : ℝ} (h : ∀ i, |c * hΘ.eigenvalues i| < 1) :
    Real.log (1 - c • Θ).det = ∑ i, Real.log (1 - c * hΘ.eigenvalues i) := by
  rw [← cfc_one_sub_smul hΘ, det_cfc hΘ, Real.log_prod]
  exact fun i _ => by linarith [(abs_lt.1 (h i)).2]

/-- The expansion of `-(ν/2) ∑_t log det(I - 2σ w_t s Θ)` in powers of `s`. -/
lemma hasSum_cgf (hΘ : Θ.IsHermitian) (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) (ν : ℝ) {σ s : ℝ}
    (h : ∀ i, |2 * σ * s * hΘ.eigenvalues i| < 1) :
    HasSum (fun k : ℕ => (if k = 0 then 0 else
        ν / 2 * (2 * σ) ^ k / k * (∑' t, w t ^ k) * (Θ ^ k).trace) * s ^ k)
      (∑' t, -(ν / 2) * Real.log (1 - (2 * σ * w t * s) • Θ).det) := by
  have h1 := (hasSum_sum fun i (_ : i ∈ Finset.univ) =>
    hasSum_log_weights h0 hw (h i)).mul_left (ν / 2)
  have h2 : ν / 2 * ∑ i, ∑' t, -Real.log (1 - w t * (2 * σ * s * hΘ.eigenvalues i)) =
      ∑' t, -(ν / 2) * Real.log (1 - (2 * σ * w t * s) • Θ).det := by
    have h3 : ∀ t, Real.log (1 - (2 * σ * w t * s) • Θ).det =
        ∑ i, Real.log (1 - w t * (2 * σ * s * hΘ.eigenvalues i)) := fun t => by
      rw [log_det_one_sub hΘ]
      · exact Finset.sum_congr rfl fun i _ => by congr 2; ring
      · intro i
        have h4 : 2 * σ * w t * s * hΘ.eigenvalues i = w t * (2 * σ * s * hΘ.eigenvalues i) := by
          ring
        rw [h4, abs_mul, abs_of_nonneg (h0 t)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le_one h0 hw t)).trans_lt (h i)
    rw [← Summable.tsum_finsetSum, ← tsum_mul_left]
    · refine tsum_congr fun t => ?_
      rw [h3, Finset.sum_neg_distrib]; ring
    · intro i _
      refine Summable.neg ?_
      have h5 := Real.summable_log_one_add_of_summable
        (hw.summable.mul_right (-(2 * σ * s * hΘ.eigenvalues i)))
      refine h5.congr fun t => ?_
      congr 1; ring
  rw [h2] at h1
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, ite_true, zero_mul, sub_zero]
  refine h1.congr_fun fun k => ?_
  rw [ite_eq_right (Nat.succ_ne_zero k), trace_pow_eq hΘ, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [mul_pow (2 * σ * s), mul_pow (2 * σ)]
  field_simp

lemma eventually_small (hΘ : Θ.IsHermitian) (σ : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i, |2 * σ * s * hΘ.eigenvalues i| < 1 := by
  rw [eventually_all]
  intro i
  have h : Continuous fun s : ℝ => |2 * σ * s * hΘ.eigenvalues i| := by fun_prop
  exact h.tendsto' 0 0 (by simp) |>.eventually (gt_mem_nhds one_pos)

lemma factorial_mul_div {k : ℕ} (hk : k ≠ 0) (a : ℝ) :
    (k.factorial : ℝ) * (a / k) = (k - 1).factorial * a := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [← Nat.mul_factorial_pred hk]
  push_cast
  field_simp

/-- The cumulants of the Wishart transform:
`κ_k = (k-1)! 2^{k-1} ν σ^k tr Θ^k` for `k ≥ 1`. -/
theorem wishartCumulant_eq (hΘ : Θ.IsSymm) (ν σ : ℝ) {k : ℕ} (hk : k ≠ 0) :
    wishartCumulant ν σ Θ k =
      (k - 1).factorial * 2 ^ (k - 1) * ν * σ ^ k * (Θ ^ k).trace := by
  have hΘ' : Θ.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, HasSum (fun k : ℕ => (if k = 0 then 0 else
      ν / 2 * (2 * σ) ^ k / k * (∑' _ : Unit, (1 : ℝ) ^ k) * (Θ ^ k).trace) * s ^ k)
      (wishartCgf ν σ Θ s) := by
    filter_upwards [eventually_small hΘ' σ] with s hs
    have h2 := hasSum_cgf (T := Unit) (w := fun _ => 1) hΘ' (fun _ => zero_le_one)
      (hasSum_unique _) ν hs
    simpa [wishartCgf] using h2
  rw [wishartCumulant, iteratedDeriv_of_hasSum h1, ite_eq_right hk]
  simp only [one_pow, tsum_const, Nat.card_unique, one_smul, mul_one]
  rw [mul_assoc _ _ (Θ ^ k).trace, div_mul_eq_mul_div, factorial_mul_div hk]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, mul_pow, pow_succ]
  ring

/-- Near `0` the cumulant generating function of `tr(Θ S)` is the logarithm of (20). -/
lemma cgf_movingAverage [Countable T] [Nonempty n] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) :
    ∀ᶠ s : ℝ in 𝓝 0, cgf (fun ω => (Θ * movingAverage w A ω).trace) P s =
      ∑' t, -((Fintype.card n : ℝ) / 2) *
        Real.log (1 - (2 * (Fintype.card n : ℝ)⁻¹ * w t * s) • Θ).det := by
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, ‖s • Θ‖ < Fintype.card n / 2 := by
    have h : Continuous fun s : ℝ => ‖s • Θ‖ := by fun_prop
    exact h.tendsto' 0 0 (by simp) |>.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1] with s hs
  have hS : (s • Θ).IsSymm := hΘ.smul s
  have hS' : (s • Θ).IsHermitian := by
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hpos := posDef_factor hS h0 hw hs
  have h2 := (mgf_movingAverage_near_zero hA hS h0 hw hs).2.2
  simp only [mul_div_assoc] at hpos h2
  rw [(hasProd_det hS' (hw.summable.div_const _) hpos _).tprod_eq] at h2
  have h3 : mgf (fun ω => (Θ * movingAverage w A ω).trace) P s =
      ∫ ω, Real.exp ((s • Θ) * movingAverage w A ω).trace ∂P := by
    simp only [mgf, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [cgf, h3, h2, Real.log_exp]
  refine tsum_congr fun t => ?_
  rw [smul_smul, neg_div]
  congr 5
  ring

/-- The cumulants of the moving average: `κ_k = (k-1)! 2^{k-1} n^{1-k} (∑_t w_t^k) tr Θ^k`, here
with `n · (1/n)^k` for `n^{1-k}`. -/
theorem cumulant_movingAverage [Countable T] [Nonempty n] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) {k : ℕ}
    (hk : k ≠ 0) :
    cumulant P (movingAverage w A) Θ k = (k - 1).factorial * 2 ^ (k - 1) *
      Fintype.card n * (Fintype.card n : ℝ)⁻¹ ^ k * (∑' t, w t ^ k) * (Θ ^ k).trace := by
  have hΘ' : Θ.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, HasSum (fun k : ℕ => (if k = 0 then 0 else
      (Fintype.card n : ℝ) / 2 * (2 * (Fintype.card n : ℝ)⁻¹) ^ k / k * (∑' t, w t ^ k) *
        (Θ ^ k).trace) * s ^ k) (cgf (fun ω => (Θ * movingAverage w A ω).trace) P s) := by
    filter_upwards [eventually_small hΘ' (Fintype.card n : ℝ)⁻¹,
      cgf_movingAverage hA hΘ h0 hw] with s hs hs'
    rw [hs']
    exact hasSum_cgf hΘ' h0 hw _ hs
  rw [cumulant, iteratedDeriv_of_hasSum h1, ite_eq_right hk]
  rw [mul_assoc _ _ (Θ ^ k).trace, div_mul_eq_mul_div, factorial_mul_div hk]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, mul_pow, pow_succ]
  ring

/-- For an integer degree `n` the Wishart cumulants are the cumulants of an actual random matrix,
`A Aᵀ / n` with `A` a standard Gaussian `m × n` matrix. -/
theorem cumulant_wishart [Nonempty n] {A : Unit → Ω → Matrix m n ℝ} (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) {k : ℕ} (hk : k ≠ 0) :
    cumulant P (fun ω => (Fintype.card n : ℝ)⁻¹ • (A () ω * (A () ω)ᵀ)) Θ k =
      wishartCumulant (Fintype.card n) (Fintype.card n : ℝ)⁻¹ Θ k := by
  have h := cumulant_movingAverage (w := fun _ => 1) hA hΘ (fun _ => zero_le_one)
    (hasSum_unique _) hk
  have h1 : movingAverage (fun _ => 1) A =
      fun ω => (Fintype.card n : ℝ)⁻¹ • (A () ω * (A () ω)ᵀ) := by
    ext1 ω
    simp [movingAverage]
  rw [wishartCumulant_eq hΘ _ _ hk, ← h1]
  simpa using h

/-- The effective sample size `ν_eff = n / ∑_t w_t²`. -/
noncomputable def effDof (n : ℝ) (w : T → ℝ) : ℝ := n / ∑' t, w t ^ 2

lemma tsum_sq_pos (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) : 0 < ∑' t, w t ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact one_ne_zero (hw.unique (by simp [funext h]))
  exact (summable_weight_pow h0 hw 1).tsum_pos (fun t => sq_nonneg _) t (sq_pos_of_ne_zero ht)

lemma trace_sq_pos (hΘ : Θ.IsSymm) (h : Θ ≠ 0) : 0 < (Θ ^ 2).trace := by
  have h1 : (Θ ^ 2).trace = ∑ i, ∑ j, Θ i j ^ 2 := by
    simp only [sq, trace, diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hΘ.apply j i]
  rw [h1]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
  have hj' : Θ i j ≠ 0 := hj
  exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨j, Finset.mem_univ j, by positivity⟩⟩

/-- Proposition 5.1, the fit: a Wishart transform with real degree `ν > 0` and scale `σ` has the
first two cumulants of the moving average, in every direction `Θ`, exactly when `σ = 1/ν` and
`ν = ν_eff = n / ∑_t w_t²`. -/
theorem match_two_cumulants_iff [Countable T] [Nonempty n] [Nonempty m] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) {ν σ : ℝ} (hν : 0 < ν) :
    (∀ Θ : Matrix m m ℝ, Θ.IsSymm →
        wishartCumulant ν σ Θ 1 = cumulant P (movingAverage w A) Θ 1 ∧
          wishartCumulant ν σ Θ 2 = cumulant P (movingAverage w A) Θ 2) ↔
      σ = ν⁻¹ ∧ ν = effDof (Fintype.card n) w := by
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hm : (0 : ℝ) < Fintype.card m := Nat.cast_pos.2 Fintype.card_pos
  have hs := tsum_sq_pos h0 hw
  have e1 : ∀ Θ : Matrix m m ℝ, Θ.IsSymm →
      wishartCumulant ν σ Θ 1 = ν * σ * Θ.trace ∧
      cumulant P (movingAverage w A) Θ 1 = Θ.trace := fun Θ hΘ => by
    rw [wishartCumulant_eq hΘ _ _ one_ne_zero, cumulant_movingAverage hA hΘ h0 hw one_ne_zero]
    simp only [pow_one, hw.tsum_eq]
    constructor
    · simp
    · simp
  have e2 : ∀ Θ : Matrix m m ℝ, Θ.IsSymm →
      wishartCumulant ν σ Θ 2 = 2 * ν * σ ^ 2 * (Θ ^ 2).trace ∧
      cumulant P (movingAverage w A) Θ 2 =
        2 * (Fintype.card n : ℝ)⁻¹ * (∑' t, w t ^ 2) * (Θ ^ 2).trace := fun Θ hΘ => by
    rw [wishartCumulant_eq hΘ _ _ two_ne_zero, cumulant_movingAverage hA hΘ h0 hw two_ne_zero]
    constructor
    · simp
    · simp only [Nat.add_one_sub_one, Nat.factorial_one, Nat.cast_one, pow_one, one_mul]
      field_simp
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h 1 isSymm_one
    rw [(e1 1 isSymm_one).1, (e1 1 isSymm_one).2, trace_one] at h1
    rw [(e2 1 isSymm_one).1, (e2 1 isSymm_one).2, one_pow, trace_one] at h2
    have h3 : ν * σ = 1 := mul_right_cancel₀ hm.ne' (h1.trans (one_mul _).symm)
    have h4 := mul_right_cancel₀ hm.ne' h2
    have h5 : σ = ν⁻¹ := eq_inv_of_mul_eq_one_right h3
    refine ⟨h5, ?_⟩
    rw [h5] at h4
    rw [effDof, eq_div_iff hs.ne']
    field_simp at h4
    linarith
  · rintro ⟨h1, h2⟩ Θ hΘ
    rw [(e1 Θ hΘ).1, (e1 Θ hΘ).2, (e2 Θ hΘ).1, (e2 Θ hΘ).2, h1]
    refine ⟨by rw [mul_inv_cancel₀ hν.ne', one_mul], ?_⟩
    have h3 : ν * ∑' t, w t ^ 2 = Fintype.card n := by rw [h2, effDof, div_mul_cancel₀ _ hs.ne']
    congr 1
    field_simp
    linarith

/-- Proposition 5.1, equation (21), as a product: every cumulant of the moving average is the
cumulant of the fitted Wishart transform times `∑_t w_t^k / (∑_t w_t²)^{k-1}`. -/
theorem cumulant_eq_ratio_mul [Countable T] [Nonempty n] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) {k : ℕ}
    (hk : k ≠ 0) :
    cumulant P (movingAverage w A) Θ k =
      (∑' t, w t ^ k) / (∑' t, w t ^ 2) ^ (k - 1) *
        wishartCumulant (effDof (Fintype.card n) w) (effDof (Fintype.card n) w)⁻¹ Θ k := by
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hs := tsum_sq_pos h0 hw
  rw [wishartCumulant_eq hΘ _ _ hk, cumulant_movingAverage hA hΘ h0 hw hk, effDof]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, inv_div, div_pow, inv_pow]
  field_simp
  ring

/-- Proposition 5.1, equation (21): `κ_k / κ_k^ESS = ∑_t w_t^k / (∑_t w_t²)^{k-1}`, in every
direction `Θ` in which the denominator is not zero, that is `tr Θ^k ≠ 0`. -/
theorem cumulant_ratio [Countable T] [Nonempty n] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) {k : ℕ}
    (hk : k ≠ 0) (htr : (Θ ^ k).trace ≠ 0) :
    cumulant P (movingAverage w A) Θ k /
        wishartCumulant (effDof (Fintype.card n) w) (effDof (Fintype.card n) w)⁻¹ Θ k =
      (∑' t, w t ^ k) / (∑' t, w t ^ 2) ^ (k - 1) := by
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hs := tsum_sq_pos h0 hw
  rw [cumulant_eq_ratio_mul hA hΘ h0 hw hk, mul_div_cancel_right₀]
  rw [wishartCumulant_eq hΘ _ _ hk, effDof]
  have := Nat.factorial_ne_zero (k - 1)
  positivity

/-- The ratio in (21) is at least `1` for all weights: from the third cumulant on, the moving
average has the larger cumulants. -/
theorem one_le_ratio (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) (k : ℕ) :
    1 ≤ (∑' t, w t ^ (k + 1)) / (∑' t, w t ^ 2) ^ k := by
  have hs := tsum_sq_pos h0 hw
  set a := ∑' t, w t ^ 2
  -- the tangent line of `x ↦ x^{k+1}` at `a`, times `x`
  have h1 : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → (k + 1) * a ^ k * x - k * a ^ (k + 1) ≤ x ^ (k + 1) := by
    intro k x hx
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := mul_le_mul_of_nonneg_left ih hx
      have h3 : 0 ≤ (k + 1) * a ^ k * (x - a) ^ 2 := by positivity
      push_cast
      rw [pow_succ x (k + 1)]
      ring_nf at h2 h3 ⊢
      linarith
  rw [one_le_div (by positivity)]
  have hs2 : HasSum (fun t => w t ^ 2) a := (summable_weight_pow h0 hw 1).hasSum
  cases k with
  | zero => simp [hw.tsum_eq]
  | succ k =>
    have h4 := (hs2.mul_left ((k + 1) * a ^ k)).sub (hw.mul_left (k * a ^ (k + 1)))
    have h5 := hasSum_le (fun t => ?_) h4 (summable_weight_pow h0 hw (k + 1)).hasSum
    · refine le_trans (le_of_eq ?_) h5
      ring
    · have h6 := mul_le_mul_of_nonneg_left (h1 k (w t) (h0 t)) (h0 t)
      rw [pow_succ (w t) (k + 1)]
      linarith

end Laws

/-! ### The stationary weights -/

section Stationary

variable {β : ℝ}

/-- The right side of (22): `(1-β)(1+β)^{k-1} / (1-β^k)`. -/
noncomputable def stationaryRatio (β : ℝ) (k : ℕ) : ℝ :=
  (1 - β) * (1 + β) ^ (k - 1) / (1 - β ^ k)

lemma tsum_stationaryWeight_pow (h0 : 0 ≤ β) (h1 : β < 1) {k : ℕ} (hk : k ≠ 0) :
    ∑' t, stationaryWeight β t ^ k = (1 - β) ^ k / (1 - β ^ k) := by
  simp only [stationaryWeight, mul_pow]
  rw [tsum_mul_left, div_eq_mul_inv, ← tsum_geometric_of_lt_one (pow_nonneg h0 k)
    (pow_lt_one₀ h0 h1 hk)]
  congr 1
  exact tsum_congr fun t => by rw [← pow_mul, ← pow_mul, mul_comm]

/-- The effective sample size of the stationary weights is `n (1+β) / (1-β)`. -/
theorem effDof_stationary (h0 : 0 ≤ β) (h1 : β < 1) (n : ℝ) :
    effDof n (stationaryWeight β) = n * (1 + β) / (1 - β) := by
  rw [effDof, tsum_stationaryWeight_pow h0 h1 two_ne_zero]
  have h2 : 1 - β ≠ 0 := by linarith
  have h3 : 1 - β ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- Proposition 5.1, equation (22): for the stationary weights the ratio (21) equals
`(1-β)(1+β)^{k-1} / (1-β^k)`. -/
theorem ratio_stationary (h0 : 0 ≤ β) (h1 : β < 1) {k : ℕ} (hk : k ≠ 0) :
    (∑' t, stationaryWeight β t ^ k) / (∑' t, stationaryWeight β t ^ 2) ^ (k - 1) =
      stationaryRatio β k := by
  rw [tsum_stationaryWeight_pow h0 h1 hk, tsum_stationaryWeight_pow h0 h1 two_ne_zero,
    stationaryRatio]
  have h2 : 1 - β ≠ 0 := by linarith
  have h3 : 1 + β ≠ 0 := by linarith
  have h4 : 1 - β ^ k ≠ 0 := by linarith [pow_lt_one₀ h0 h1 hk]
  have h5 : (1 - β) ^ 2 / (1 - β ^ 2) = (1 - β) / (1 + β) := by
    rw [show 1 - β ^ 2 = (1 - β) * (1 + β) by ring, sq, mul_div_mul_left _ _ h2]
  rw [h5]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  rw [div_pow]
  field_simp
  ring

/-- Without the removable singularity: `(1+β)^{k-1} / ∑_{j<k} β^j`. -/
lemma stationaryRatio_eq (h1 : β ≠ 1) (k : ℕ) :
    stationaryRatio β k = (1 + β) ^ (k - 1) / ∑ j ∈ Finset.range k, β ^ j := by
  rw [stationaryRatio, ← mul_neg_geom_sum β k, mul_div_mul_left]
  exact sub_ne_zero.2 h1.symm

/-- Proposition 5.1, the limit in (22): the ratio tends to `2^{k-1}/k` as `β → 1`. -/
theorem tendsto_stationaryRatio {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun β => stationaryRatio β k) (𝓝[≠] 1) (𝓝 (2 ^ (k - 1) / k)) := by
  have h1 : ContinuousAt (fun β : ℝ => (1 + β) ^ (k - 1) / ∑ j ∈ Finset.range k, β ^ j) 1 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa using hk
  have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    one_add_one_eq_two] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact (stationaryRatio_eq hβ k).symm

/-- From the third cumulant on the ratio is larger than `1` for `0 < β < 1`. -/
theorem one_lt_stationaryRatio (h0 : 0 < β) (h1 : β < 1) {k : ℕ} (hk : 3 ≤ k) :
    1 < stationaryRatio β k := by
  rw [stationaryRatio_eq h1.ne]
  have h2 : 0 < ∑ j ∈ Finset.range k, β ^ j :=
    Finset.sum_pos (fun j _ => pow_pos h0 j) ⟨0, Finset.mem_range.2 (by omega)⟩
  rw [one_lt_div h2]
  induction k, hk using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ]; nlinarith
  | succ k hk ih =>
    have h3 : 0 < ∑ j ∈ Finset.range k, β ^ j :=
      Finset.sum_pos (fun j _ => pow_pos h0 j) ⟨0, Finset.mem_range.2 (by omega)⟩
    have h4 := ih h3
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h4 ⊢
    have h5 : ∑ j ∈ Finset.range (i + 1 + 1), β ^ j ≤
        (1 + β) * ∑ j ∈ Finset.range (i + 1), β ^ j := by
      rw [add_mul, one_mul, geom_sum_succ, add_comm]
      gcongr
      exact Finset.single_le_sum (f := fun j => β ^ j) (fun j _ => pow_nonneg h0.le j)
        (Finset.mem_range.2 (Nat.succ_pos i)) |>.trans_eq' (pow_zero β).symm
    rw [pow_succ, mul_comm]
    exact h5.trans_lt (mul_lt_mul_of_pos_left h4 (by linarith))

/-- Proposition 5.1 for the stationary weights, in one statement: `κ_k / κ_k^ESS` is
`(1-β)(1+β)^{k-1} / (1-β^k)`, with `κ_k^ESS` the cumulant of the Wishart transform of degree
`ν_eff = n(1+β)/(1-β)` and scale `1/ν_eff`. -/
theorem cumulant_ratio_stationary {m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Nonempty n] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Matrix m n ℝ} (hA : IsStdGaussian P A) {Θ : Matrix m m ℝ} (hΘ : Θ.IsSymm)
    (h0 : 0 ≤ β) (h1 : β < 1) {k : ℕ} (hk : k ≠ 0) (htr : (Θ ^ k).trace ≠ 0) :
    cumulant P (movingAverage (stationaryWeight β) A) Θ k /
        wishartCumulant (Fintype.card n * (1 + β) / (1 - β))
          (Fintype.card n * (1 + β) / (1 - β))⁻¹ Θ k = stationaryRatio β k := by
  rw [← effDof_stationary h0 h1, ← ratio_stationary h0 h1 hk]
  exact cumulant_ratio hA hΘ (stationaryWeight_nonneg h0 h1) (hasSum_stationaryWeight h0 h1) hk htr

/-- The ratios at the published `β = 0.9482`: `1.33`, `2.00` and `5.32` for `k = 3, 4, 6`. -/
theorem stationaryRatio_published :
    |stationaryRatio 0.9482 3 - 1.33| < 0.005 ∧ |stationaryRatio 0.9482 4 - 2| < 0.005 ∧
      |stationaryRatio 0.9482 6 - 5.32| < 0.005 := by
  simp only [stationaryRatio, abs_lt]
  norm_num

/-- FIG. 3: for `0.9 ≤ β < 1` the ratio is within `1 %` of its limit `2^{k-1}/k` for every
`k ≤ 6`. -/
theorem stationaryRatio_near_limit (h0 : 0.9 ≤ β) (h1 : β < 1) {k : ℕ} (hk0 : k ≠ 0)
    (hk : k ≤ 6) :
    0.99 * (2 ^ (k - 1) / k) ≤ stationaryRatio β k ∧ stationaryRatio β k ≤ 2 ^ (k - 1) / k := by
  rw [stationaryRatio_eq h1.ne]
  have hk1 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
  have h2 : 0 < ∑ j ∈ Finset.range k, β ^ j :=
    Finset.sum_pos (fun j _ => by positivity) ⟨0, Finset.mem_range.2 (by omega)⟩
  rw [← mul_div_assoc, div_le_div_iff₀ hk1 h2, div_le_div_iff₀ h2 hk1]
  clear h2 hk1
  obtain ⟨x, rfl⟩ : ∃ x, β = 1 - x := ⟨1 - β, by ring⟩
  have hx0 : 0 < x := by linarith
  have hx1 : x ≤ 1 / 10 := by norm_num at h0; linarith
  have p2 : 0 ≤ x * (1 / 10 - x) := mul_nonneg hx0.le (by linarith)
  have p3 : 0 ≤ x ^ 2 * (1 / 10 - x) := mul_nonneg (by positivity) (by linarith)
  have p4 : 0 ≤ x ^ 3 * (1 / 10 - x) := mul_nonneg (by positivity) (by linarith)
  have p5 : 0 ≤ x ^ 4 * (1 / 10 - x) := mul_nonneg (by positivity) (by linarith)
  have q3 : 0 ≤ x * (x - 1 / 10) ^ 2 := by positivity
  have q5 : 0 ≤ x ^ 5 := by positivity
  interval_cases k
  · exact absurd rfl hk0
  all_goals
    norm_num [Finset.sum_range_succ]
  all_goals
    try constructor <;> nlinarith

end Stationary

end ReadingTheResidual
