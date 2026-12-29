/-
"Ground-State Absoluteness" (paper 04 of the shadow series): the statements about the recency
operator that the library `GroundState` leaves out, in the words of the paper.

* Theorem 2.8 (a), (b), (c): the energy bounds the error outside the ground state of `L_k`, for
  errors in `H¹`. There is a step function, with `R' = 0` almost everywhere, for which the bound
  fails if `E` is read as the integral.
* Theorem 3.1 (a), last sentence: an error of energy zero can have a mode-0 coefficient of any size.
* Corollary 3.2 (i), (iii), and a part of (ii): how modes fall below one half when the
  regularization grows, for any strictly decreasing eigenvalues, the effective sample size of the
  other modes, and the direction in which content of the same sign contributes.
* Section 1: `L_k` is the hyperbolic Laplacian on functions of `y`, the per-session coefficient is
  defined, the weights agree with the measure only for `k = 3/2`, and without the normalization the
  effective sample size would saturate for every `k`.
* Remarks 2.4, 2.9 and 2.10: the limit of the effective sample size increases with `k`, the energy
  is zero only for constants, and the parameter `ξ`.

The parts of Corollary 3.2 that use the eigenfunctions and eigenvalues of the reconstruction kernel
are not here.
-/
import GroundState.Convergence
import RecencyOperator.Operator
import RecencyOperator.Restriction

namespace RecencyOperator

open Real Set MeasureTheory

section

variable {k ε Y : ℝ} {d : ℕ}

/-! ### Theorem 2.8 -/

/-- `R_⊥ = R - ⟨R, v_0⟩ v_0`, where `v_0` is the normalized constant, the ground state of `L_k`. -/
noncomputable def perp (k ε Y : ℝ) (R : ℝ → EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    EuclideanSpace ℝ (Fin d) := R y - phi k ε Y 0 y • vcoeff k ε Y R 0

/-- The decomposition of Theorem 2.8: `v_0` is constant, `R = ⟨R, v_0⟩ v_0 + R_⊥`, the first term is
the mean of `R`, and `R_⊥ ⟂ v_0`. -/
theorem perp_spec (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : FormDom k ε Y R) :
    (∀ y, 0 < y → phi k ε Y 0 y = phi k ε Y 0 ε) ∧
      (∀ y, R y = phi k ε Y 0 y • vcoeff k ε Y R 0 + perp k ε Y R y) ∧
      (∀ y, 0 < y → perp k ε Y R y = R y - vmean k ε Y R) ∧
      vcoeff k ε Y (perp k ε Y R) 0 = 0 := by
  have hb := isL2Basis_phi (k := k) hε hY
  have hR := memLp_vec (k := k) hε hY h.ac
  refine ⟨fun y hy => by rw [phi_zero hε hY hy, phi_zero hε hY hε],
    fun y => by rw [perp]; abel, fun y hy => by rw [perp, vproj_const hε hY R hy], ?_⟩
  have h1 : Integrable (fun y => phi k ε Y 0 y • R y) (muP k ε Y) := hb.integrable_smul hR 0
  have h2 : Integrable (fun y => (phi k ε Y 0 y * phi k ε Y 0 y) • vcoeff k ε Y R 0)
      (muP k ε Y) := (integrable_mul (hb.memLp 0) (hb.memLp 0)).smul_const _
  have h3 := hb.ortho 0 0
  rw [vcoeff_eq hε hY]
  simp only [perp, smul_sub, smul_smul]
  rw [integral_sub h1 h2, integral_smul_const, h3, vcoeff_eq hε hY]
  simp

/-- The number `λ_1` of Theorem 2.8, `(k-1)²/4 + π²/L²`, is the smallest positive eigenvalue of
`L_k` on `[ε, Y]` with the Neumann conditions. -/
theorem isLeast_lam_one (hε : 0 < ε) (hY : ε < Y) :
    IsLeast {l : ℝ | 0 < l ∧ ∃ u u', RecencyDom k ε Y u u' ∧ (∃ y ∈ Icc ε Y, u y ≠ 0) ∧
      ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y = l * u y}
      (lam k (log (Y / ε)) 1) := by
  have hL := span_pos hε hY
  refine ⟨⟨lam_pos k hL one_ne_zero, (recency_eigen_iff hε hY _).2 ⟨1, rfl⟩⟩, ?_⟩
  rintro l ⟨h0, h⟩
  obtain ⟨n, rfl⟩ := (recency_eigen_iff hε hY l).1 h
  refine (lam_strictMono k hL).monotone (Nat.one_le_iff_ne_zero.2 ?_)
  rintro rfl
  simp at h0

/-- **Modal isolation, (a).** For every error `R : [ε, Y] → ℝ^d` in `H¹` (`FormDom`) of energy
`E = ∫ y^k ‖R'‖² dy`, with or without the Neumann conditions, `‖R_⊥‖² ≤ E / λ_1` and
`λ_1 > (k-1)²/4`, in the norm of `L²(y^{k-2} dy)`.

This is also part (c): the right side contains `E` and `λ_1` and nothing else, and the statement
holds for every such `R`, so neither the number of sessions, nor the signal, nor the combination
weights that produced `R` play a part. It holds for every real `k`. -/
theorem isolation (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : FormDom k ε Y R) :
    ∫ y in ε..Y, ‖perp k ε Y R y‖ ^ 2 * y ^ (k - 2) ≤
        energy k ε Y R / lam k (log (Y / ε)) 1 ∧
      (k - 1) ^ 2 / 4 < lam k (log (Y / ε)) 1 := by
  refine ⟨le_trans (le_of_eq ?_) (remainder_le_energy hε hY h one_ne_zero),
    lt_lam k (span_pos hε hY) one_ne_zero⟩
  simp [perp, remainder]

/-- **Modal isolation, (b).** If `E < λ_1 δ²` then `‖R_⊥‖ < δ`. -/
theorem isolation_threshold (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : FormDom k ε Y R) {δ : ℝ} (hδ : 0 < δ)
    (hE : energy k ε Y R < lam k (log (Y / ε)) 1 * δ ^ 2) :
    √(∫ y in ε..Y, ‖perp k ε Y R y‖ ^ 2 * y ^ (k - 2)) < δ := by
  rw [sqrt_lt' hδ]
  refine (isolation hε hY h).1.trans_lt ?_
  rwa [div_lt_iff₀' (lam_pos k (span_pos hε hY) one_ne_zero)]

/-- The energy equals `⟨L_k R, R⟩` when `R` satisfies the Neumann conditions, that is when every
component of `R` lies in the domain of `L_k`. The inner product is the sum over the components. -/
theorem energy_eq_inner (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, RecencyDom k ε Y (fun y => R y i) (fun y => R' y i)) :
    FormDom k ε Y R ∧ energy k ε Y R =
      ∑ i, pip k ε Y (recencyOp k fun y => R' y i) (fun y => R y i) := by
  have hR : AbsolutelyContinuousOnInterval R ε Y := ac_of_apply fun i => ((h i).ac_fun hε hY).1
  have h1 : FormDom k ε Y R := by
    refine ⟨hR, ?_⟩
    have h2 := (ac_apply hY hR).2
    have h3 : IntervalIntegrable (fun y => ∑ i, y ^ k * ‖deriv (fun y => R y i) y‖ ^ 2)
        volume ε Y := by
      have h4 := IntervalIntegrable.sum Finset.univ fun i _ => ((h i).formDom hε hY).int
      exact h4.congr fun y _ => by simp
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le] at h3 ⊢
    refine h3.congr ?_
    filter_upwards [h2] with y hy
    simp only [hy, ← Finset.mul_sum]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  refine ⟨h1, ?_⟩
  rw [(h1.apply hε hY).2]
  exact Finset.sum_congr rfl fun i _ => (h i).energy_eq_pip hε hY

/-- The energy sees everything except `v_0`: it is zero exactly for constant errors. -/
theorem energy_eq_zero_iff (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : FormDom k ε Y R) : energy k ε Y R = 0 ↔ ∃ b, ∀ y ∈ Icc ε Y, R y = b := by
  constructor
  · intro h0
    refine ⟨vmean k ε Y R, ?_⟩
    have hc := h.ac.continuousOn
    rw [uIcc_of_le hY.le] at hc
    have h1 := gap hε hY h
    rw [h0, zero_div, integral_norm_sq_muP hε hY] at h1
    have := isFiniteMeasure_muP (k := k) hε hY
    have h2 : Integrable (fun y => ‖R y - vmean k ε Y R‖ ^ 2) (muP k ε Y) :=
      ((memLp_vec hε hY h.ac).sub (memLp_const _)).integrable_norm_pow two_ne_zero
    have h3 := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) h2).1
      (h1.antisymm (integral_nonneg fun y => sq_nonneg _))
    have h4 := (ae_muP_iff hε).1 h3
    have h5 : (fun y => ‖R y - vmean k ε Y R‖) =ᵐ[volume.restrict (Ioc ε Y)] 0 := by
      filter_upwards [h4] with y hy
      exact pow_eq_zero_iff two_ne_zero |>.1 hy
    exact fun y hy => sub_eq_zero.1 (norm_eq_zero.1
      (eqOn_zero_of_ae hY (hc.sub continuousOn_const).norm h5 y hy))
  · rintro ⟨b, hb⟩
    have h1 : energy k ε Y R = ∫ y in ε..Y, (0 : ℝ) := by
      rw [energy, intervalIntegral.integral_of_le hY.le, intervalIntegral.integral_of_le hY.le]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo ε Y] with y hy
      have h2 : HasDerivAt R 0 y := (hasDerivAt_const y b).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz => hb z ⟨hz.1.le, hz.2.le⟩)
      rw [h2.deriv]; simp
    rw [h1, intervalIntegral.integral_zero]

/-- The hypothesis of Theorem 2.8 (a) to (c) that `R` is absolutely continuous is needed if `E` is
read as the integral of `y^k ‖R'‖²` over the points where `R` is differentiable. A step function has
`R' = 0` almost everywhere and `E = 0`, but `R_⊥ ≠ 0`. -/
theorem isolation_step (hε : 0 < ε) (hY : ε < Y) (k : ℝ) : ∃ R : ℝ → ℝ,
    (∀ᵐ y, HasDerivAt R 0 y) ∧ energy k ε Y R = 0 ∧
      0 < ∫ y in ε..Y, (R y - mean k ε Y R) ^ 2 * y ^ (k - 2) := by
  obtain ⟨m, hm1, hm2⟩ := exists_between hY
  have hm := hε.trans hm1
  set R : ℝ → ℝ := (Ioc m Y).indicator fun _ => 1 with hR
  have hd : ∀ᵐ y, HasDerivAt R 0 y := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton m),
      compl_mem_ae_iff.2 (measure_singleton Y)] with y h1 h2
    have hzero : ∀ {s : Set ℝ}, s ∈ nhds y → (∀ z ∈ s, z ∉ Ioc m Y) → HasDerivAt R 0 y :=
      fun hs h => (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hs fun z hz => indicator_of_notMem (h z hz) _)
    rcases lt_or_gt_of_ne h1 with h | h
    · exact hzero (Iio_mem_nhds h) fun z hz hz2 => lt_asymm hz hz2.1
    rcases lt_or_gt_of_ne h2 with h' | h'
    · exact (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds h h') fun z hz =>
          indicator_of_mem (show z ∈ Ioc m Y from ⟨hz.1, hz.2.le⟩) _)
    · exact hzero (Ioi_mem_nhds h') fun z hz hz2 => hz2.2.not_gt hz
  obtain ⟨-, h1, -⟩ := mean_indicator (k := k) hm hm2 hε hm1.le le_rfl (.inl hm1)
  have h2 : 0 < mean k ε Y R := by
    rw [hR, h1]; exact div_pos (mass_pos hm hm2) (mass_pos hε hY)
  refine ⟨R, hd, ?_, ?_⟩
  · rw [energy, intervalIntegral.integral_of_le hY.le]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hd] with y hy
    rw [hy.deriv]; simp
  · have hI : IntervalIntegrable (fun y => (R y - mean k ε Y R) ^ 2 * y ^ (k - 2)) volume ε Y := by
      have := isFiniteMeasure_muP (k := k) hε hY
      have h3 : MemLp R 2 (muP k ε Y) :=
        (memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
      have h4 := (integrable_muP hε).1 ((h3.sub (memLp_const (mean k ε Y R))).integrable_sq)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le]
      exact h4.congr (.of_forall fun y => by simp [mul_comm])
    have h5 : ∫ y in ε..m, mean k ε Y R ^ 2 * y ^ (k - 2) ≤
        ∫ y in ε..Y, (R y - mean k ε Y R) ^ 2 * y ^ (k - 2) := by
      have h6 : ∫ y in ε..m, mean k ε Y R ^ 2 * y ^ (k - 2) =
          ∫ y in ε..m, (R y - mean k ε Y R) ^ 2 * y ^ (k - 2) := by
        rw [intervalIntegral.integral_of_le hm1.le, intervalIntegral.integral_of_le hm1.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
        rw [hR, indicator_of_notMem fun h => h.1.not_ge hy.2]; ring
      rw [h6]
      refine intervalIntegral.integral_mono_interval le_rfl hm1.le hm2.le ?_ hI
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact mul_nonneg (sq_nonneg _) (rpow_nonneg (hε.trans hy.1).le _)
    refine lt_of_lt_of_le ?_ h5
    rw [intervalIntegral.integral_const_mul]
    exact mul_pos (by positivity) (mass_pos hε hm1)

/-- Remark 2.10: in `λ = (k-1)²/4 + ξ²` the modes `n ≥ 1` have the real parameter `ξ = nπ/L`, and
mode `0` has the imaginary parameter `ξ = i (k-1)/2` and lies below the threshold `(k-1)²/4`, if
`k ≠ 1`. For `k = 2` the threshold is `1/4`. -/
theorem spectral_parameter (k L : ℝ) :
    (∀ n : ℕ, n ≠ 0 → lam k L n = (k - 1) ^ 2 / 4 + (n * π / L) ^ 2) ∧
      (lam k L 0 : ℂ) = (k - 1) ^ 2 / 4 + (Complex.I * (k - 1) / 2) ^ 2 ∧
      (k ≠ 1 → lam k L 0 < (k - 1) ^ 2 / 4) ∧ ((2 : ℝ) - 1) ^ 2 / 4 = 1 / 4 := by
  refine ⟨fun n hn => by rw [lam_of_ne_zero k L hn, div_pow, mul_pow], ?_, fun hk => ?_,
    by norm_num⟩
  · rw [lam_zero, div_pow, mul_pow, Complex.I_sq]; push_cast; ring
  · have := sub_ne_zero.2 hk
    rw [lam_zero]; positivity

/-! ### Theorem 3.1 (a), last sentence -/

/-- A function that is continuous and positive on `[ε, Y]` has a positive integral with respect to
`y^{k-2} dy`. For `ψ_0` this says that `⟨v_0, ψ_0⟩ > 0`, since `v_0` is a positive constant. -/
lemma integral_weight_pos (hε : 0 < ε) (hY : ε < Y) {ψ : ℝ → ℝ} (hc : ContinuousOn ψ (Icc ε Y))
    (hpos : ∀ y ∈ Icc ε Y, 0 < ψ y) : 0 < ∫ y in ε..Y, y ^ (k - 2) * ψ y := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun y hy => ?_) hY
  · refine ContinuousOn.intervalIntegrable ((ac_rpow hε hY (k - 2)).continuousOn.mul ?_)
    rwa [uIcc_of_le hY.le]
  · exact mul_pos (rpow_pos_of_pos (hε.trans hy.1) _) (hpos y ⟨hy.1.le, hy.2.le⟩)

/-- **Errors of energy zero.** Let `ψ` be continuous and positive on `[ε, Y]`, such as the positive
top eigenfunction of the reconstruction kernel. For every `r` in `ℝ^d` there is a constant error
`R = b` with `E(R) = 0` whose coefficient on `ψ` is `r`. -/
theorem zero_energy (hε : 0 < ε) (hY : ε < Y) {ψ : ℝ → ℝ} (hc : ContinuousOn ψ (Icc ε Y))
    (hpos : ∀ y ∈ Icc ε Y, 0 < ψ y) (r : EuclideanSpace ℝ (Fin d)) :
    ∃ b : EuclideanSpace ℝ (Fin d), FormDom k ε Y (fun _ => b) ∧
      energy k ε Y (fun _ => b) = 0 ∧ ∫ y in ε..Y, y ^ (k - 2) • ψ y • b = r := by
  have h1 := integral_weight_pos (k := k) hε hY hc hpos
  refine ⟨(∫ y in ε..Y, y ^ (k - 2) * ψ y)⁻¹ • r, ⟨?_, by simp⟩, by simp [energy], ?_⟩
  · exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  · simp_rw [smul_smul]
    rw [intervalIntegral.integral_smul_const]
    simp_rw [← mul_assoc]
    rw [intervalIntegral.integral_mul_const, mul_inv_cancel₀ h1.ne', one_smul]

/-- So no function of the energy bounds the coefficient on `ψ`: the second term of the estimate in
Theorem 3.1 (a) cannot be replaced by a bound in the energy. -/
theorem no_energy_bound (hε : 0 < ε) (hY : ε < Y) (hd : d ≠ 0) {ψ : ℝ → ℝ}
    (hc : ContinuousOn ψ (Icc ε Y)) (hpos : ∀ y ∈ Icc ε Y, 0 < ψ y) :
    ¬ ∃ B : ℝ → ℝ, ∀ R : ℝ → EuclideanSpace ℝ (Fin d), FormDom k ε Y R →
      ‖∫ y in ε..Y, y ^ (k - 2) • ψ y • R y‖ ≤ B (energy k ε Y R) := by
  rintro ⟨B, hB⟩
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  obtain ⟨r, hr⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) (by positivity : 0 ≤ |B 0| + 1)
  obtain ⟨b, h1, h2, h3⟩ := zero_energy (k := k) hε hY hc hpos r
  have h4 := hB _ h1
  rw [h2, h3, hr] at h4
  linarith [le_abs_self (B 0)]

end

/-! ### Remark 2.4 -/

open GroundState in
/-- The limit `N_eff^∞(k) = (1 + ρ)/(1 - ρ)` of the effective sample size increases with `k`, for
`k < 2`. -/
theorem neffLim_strictMonoOn {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) :
    StrictMonoOn (neffLim α Δt) (Iio 2) := by
  intro k hk k' hk' h
  have h1 := ratio_lt_one hα hΔ hk
  have h2 := ratio_lt_one hα hΔ hk'
  have h3 : ratio α Δt k < ratio α Δt k' := exp_lt_exp.2 (by
    have := mul_pos hα hΔ
    nlinarith)
  rw [neffLim, neffLim, div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-! ### Corollary 3.2 -/

open GroundState in
/-- **Last mode standing, (i), for the regularization.** Let `σ_0 > σ_1 > …` be positive. The modes
with fidelity at least one half are those with `σ_n ≥ λ`. If `σ_{n+1} < λ ≤ σ_n` they are the modes
`0, …, n`, so as `λ` grows they fall below one half one at a time, from the top, and mode `0` falls
last, when `λ > σ_0`.

That the eigenvalues of the reconstruction kernel are positive and strictly decreasing is a
hypothesis here. -/
theorem modes_fall {σ : ℕ → ℝ} (hσ : ∀ n, 0 < σ n) (h : StrictAnti σ) {l : ℝ} (hl : 0 < l) :
    (∀ m, 1 / 2 ≤ fidelity (σ m) l ↔ l ≤ σ m) ∧
      (∀ n, σ (n + 1) < l → l ≤ σ n → ∀ m, 1 / 2 ≤ fidelity (σ m) l ↔ m ≤ n) ∧
      (σ 0 < l → ∀ m, fidelity (σ m) l < 1 / 2) := by
  have h1 : ∀ m, 1 / 2 ≤ fidelity (σ m) l ↔ l ≤ σ m := fun m => by
    have := hσ m
    rw [fidelity, div_le_div_iff₀ (by norm_num) (by linarith)]
    constructor <;> intro h <;> linarith
  refine ⟨h1, fun n h2 h3 m => ?_, fun h2 m => ?_⟩
  · rw [h1]
    refine ⟨fun h4 => ?_, fun h4 => h3.trans (h.antitone h4)⟩
    exact Nat.lt_succ_iff.1 (h.lt_iff_gt.1 (h2.trans_le h4))
  · rw [← not_le, h1, not_le]
    exact (h.antitone (Nat.zero_le m)).trans_lt h2

open GroundState in
/-- **Last mode standing, (iii).** Under the signal model for mode `n`, with signal `μ_n` and noise
of variance `s_n²`, the coefficient of mode `n` has mean-square error `s_n² / N_eff`, with the same
`N_eff = 1 / ∑ w_j²` for every mode: it is computed from the weights alone. -/
theorem neff_every_mode {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {η : ℕ → ℕ → Ω → E} {s : ℕ → ℝ} (h : ∀ n, IsNoise P (η n) (s n))
    {W : ℕ → ℝ} {N : ℕ} (hW : ∑ i ∈ Finset.range N, W i ≠ 0) (μ : ℕ → E) (n : ℕ) :
    ∫ ω, ‖coef W (μ n) (η n) N ω - μ n‖ ^ 2 ∂P = s n ^ 2 / neff W N :=
  (variance_coef (h n) hW (μ n)).2

/-! ### Section 1: the operator and the per-session coefficient -/

/-- The hyperbolic Laplacian of weight `k` on functions of `τ = x + i y`, written as functions of
`x` and `y`: `Δ_k F = -y² (F_xx + F_yy) + i k y F_x - k y F_y`. -/
noncomputable def hypLaplacian (k : ℝ) (F : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -(y : ℂ) ^ 2 * (deriv (fun s => deriv (fun r => F r y) s) x +
      deriv (fun s => deriv (fun r => F x r) s) y) +
    Complex.I * k * y * deriv (fun r => F r y) x - k * y * deriv (fun r => F x r) y

/-- `L_k` is `Δ_k` acting on functions of `y` alone. If `u` is twice differentiable at `y > 0`, then
`L_k u = -y² u'' - k y u'`, and this is `Δ_k` of the function `x + i y ↦ u(y)`. -/
theorem hypLaplacian_eq {k y : ℝ} (hy : 0 < y) {u u' : ℝ → ℝ} {u'' : ℝ}
    (hu : ∀ᶠ z in nhds y, HasDerivAt u (u' z) z) (hu' : HasDerivAt u' u'' y) (x : ℝ) :
    recencyOp k u' y = -y ^ 2 * u'' - k * y * u' y ∧
      hypLaplacian k (fun _ y => (u y : ℂ)) x y = recencyOp k u' y := by
  have h1 : recencyOp k u' y = -y ^ 2 * u'' - k * y * u' y := by
    have h2 : deriv (fun z => z ^ k * u' z) y = k * y ^ (k - 1) * u' y + y ^ k * u'' :=
      ((hasDerivAt_rpow_const (.inl hy.ne')).mul hu').deriv
    have e1 : y ^ (2 - k) * y ^ (k - 1) = y := by rw [← rpow_add hy]; norm_num
    have e2 : y ^ (2 - k) * y ^ k = y ^ 2 := by rw [← rpow_add hy, ← rpow_natCast]; norm_num
    rw [recencyOp, h2]
    linear_combination (-(k * u' y)) * e1 - u'' * e2
  refine ⟨h1, ?_⟩
  have h3 : deriv (fun r => (u r : ℂ)) =ᶠ[nhds y] fun z => (u' z : ℂ) :=
    hu.mono fun z hz => hz.ofReal_comp.deriv
  have h4 : deriv (fun s => deriv (fun r => (u r : ℂ)) s) y = (u'' : ℂ) := by
    rw [h3.deriv_eq]; exact hu'.ofReal_comp.deriv
  rw [hypLaplacian, h1, h4, h3.self_of_nhds]
  simp

/-- The coefficient `h_{0,j}` of a session with content `h` on the interval `I_j = [a, b)`: the mean
of `h` with the weight `ψ y^{k-2}`. In the paper `ψ = ψ_0`, the positive eigenfunction of the
kernel. -/
noncomputable def sessionMean {d : ℕ} (k a b : ℝ) (ψ : ℝ → ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∫ y in a..b, y ^ (k - 2) * ψ y)⁻¹ • ∫ y in a..b, (y ^ (k - 2) * ψ y) • h y

/-- For `ψ` continuous and positive the coefficient is defined, since the denominator is positive,
and it equals `c` when the content is constant with value `c` on `I_j`. -/
theorem sessionMean_spec {d : ℕ} {k a b : ℝ} (ha : 0 < a) (hab : a < b) {ψ : ℝ → ℝ}
    (hc : ContinuousOn ψ (Icc a b)) (hpos : ∀ y ∈ Icc a b, 0 < ψ y) :
    0 < ∫ y in a..b, y ^ (k - 2) * ψ y ∧
      ∀ (c : EuclideanSpace ℝ (Fin d)) (h : ℝ → EuclideanSpace ℝ (Fin d)),
        (∀ y ∈ Ico a b, h y = c) → sessionMean k a b ψ h = c := by
  have h1 := integral_weight_pos (k := k) ha hab hc hpos
  refine ⟨h1, fun c h hh => ?_⟩
  have h2 : ∫ y in a..b, (y ^ (k - 2) * ψ y) • h y = ∫ y in a..b, (y ^ (k - 2) * ψ y) • c := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo a b] with y hy
    rw [hh y ⟨hy.1.le, hy.2⟩]
  rw [sessionMean, h2, intervalIntegral.integral_smul_const, smul_smul, inv_mul_cancel₀ h1.ne',
    one_smul]

/-- The second half of Corollary 3.2(ii), for a positive `ψ`: sessions with content of the same sign
contribute in the same direction. If the component `i` of the content is nonnegative on `I_j`, so is
the component `i` of the coefficient. -/
theorem sessionMean_nonneg {d : ℕ} {k a b : ℝ} (ha : 0 < a) (hab : a < b) {ψ : ℝ → ℝ}
    (hpos : ∀ y ∈ Icc a b, 0 < ψ y) {h : ℝ → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hh : ∀ y ∈ Ico a b, 0 ≤ h y i) : 0 ≤ sessionMean k a b ψ h i := by
  have h0 : ∀ y ∈ Ioo a b, 0 ≤ y ^ (k - 2) * ψ y := fun y hy =>
    mul_nonneg (rpow_nonneg (ha.trans hy.1).le _) (hpos y ⟨hy.1.le, hy.2.le⟩).le
  have h1 : 0 ≤ ∫ y in a..b, y ^ (k - 2) * ψ y := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact integral_nonneg_of_ae ((ae_mem_Ioo a b).mono h0)
  rw [sessionMean, PiLp.smul_apply, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.2 h1) ?_
  rw [intervalIntegral.integral_of_le hab.le]
  by_cases hi : Integrable (fun y => (y ^ (k - 2) * ψ y) • h y) (volume.restrict (Ioc a b))
  · have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi
    refine le_of_le_of_eq ?_ h2
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_mem_Ioo a b] with y hy
    simpa using mul_nonneg (h0 y hy) (hh y ⟨hy.1.le, hy.2⟩)
  · rw [integral_undef hi]; simp

section

open GroundState

/-- The mass `μ_k(I_j)` of the interval of the session of age `j`, for sessions equally spaced in
time: it is `y_j^{k-1}` times a constant that does not depend on `j`. -/
theorem mass_interval (α Δt k : ℝ) (j : ℕ) :
    ∫ y in recency α Δt (j + 1)..recency α Δt j, y ^ (k - 2) =
      (∫ x in exp (-(α * Δt))..1, x ^ (k - 2)) * recency α Δt j ^ (k - 1) := by
  have h0 : 0 < recency α Δt j := exp_pos _
  have h1 : recency α Δt (j + 1) = recency α Δt j * exp (-(α * Δt)) := by
    rw [recency, recency, ← exp_add]; congr 1; push_cast; ring
  have h2 := intervalIntegral.integral_comp_mul_deriv' (a := exp (-(α * Δt))) (b := 1)
    (f := fun x => recency α Δt j * x) (f' := fun _ => recency α Δt j)
    (g := fun y => y ^ (k - 2)) (fun x _ => by
      simpa using (hasDerivAt_id x).const_mul (recency α Δt j))
    continuousOn_const (by
      refine continuousOn_id.rpow_const fun y hy => Or.inl ?_
      obtain ⟨x, hx, rfl⟩ := hy
      have : 0 < x := lt_of_lt_of_le (lt_min (exp_pos _) one_pos) hx.1
      exact (mul_pos h0 this).ne')
  rw [mul_one, ← h1] at h2
  rw [← h2, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun x hx => ?_
  have hx0 : 0 < x := lt_of_lt_of_le (lt_min (exp_pos _) one_pos) hx.1
  simp only [Function.comp]
  rw [mul_rpow h0.le hx0.le, show k - 1 = (k - 2) + 1 by ring, rpow_add_one h0.ne']
  ring

/-- For sessions equally spaced in time the weights `W_j = y_j^{2-k}` are proportional to the masses
`μ_k(I_j)`, so that they represent the integral against `y^{k-2} dy`, only for `k = 3/2`. -/
theorem weight_eq_mass_iff {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (k : ℝ) :
    (∃ C, ∀ j, petersson α Δt k j =
      C * ∫ y in recency α Δt (j + 1)..recency α Δt j, y ^ (k - 2)) ↔ k = 3 / 2 := by
  have hq := mul_pos hα hΔ
  simp_rw [mass_interval]
  constructor
  · rintro ⟨C, hC⟩
    have h0 := hC 0
    have h1 := hC 1
    have e0 : recency α Δt 0 = 1 := by simp [recency]
    have e1 : recency α Δt 1 = exp (-(α * Δt)) := by simp [recency]
    rw [petersson, e0, one_rpow, one_rpow, mul_one] at h0
    rw [petersson, e1, ← mul_assoc, ← h0, one_mul, ← exp_mul, ← exp_mul] at h1
    have h2 := exp_injective h1
    have h3 : (α * Δt) * (2 * k - 3) = 0 := by linear_combination h2
    have := (mul_eq_zero.1 h3).resolve_left hq.ne'
    linarith
  · rintro rfl
    have hC0 : 0 < ∫ x in exp (-(α * Δt))..1, x ^ ((3 / 2 : ℝ) - 2) := by
      have := mass_pos (k := 3 / 2) (exp_pos (-(α * Δt))) (exp_lt_one_iff.2 (by linarith))
      simpa [mass] using this
    refine ⟨(∫ x in exp (-(α * Δt))..1, x ^ ((3 / 2 : ℝ) - 2))⁻¹, fun j => ?_⟩
    rw [← mul_assoc, inv_mul_cancel₀ hC0.ne', one_mul, petersson]
    norm_num

/-- If the per-session coefficient were not divided by the mass of its interval, the effective
weights `W_j μ_k(I_j)` would be proportional to `y_j` for every `k`, and the effective sample size
would converge to `(1 + ρ)/(1 - ρ)` with `ρ = e^{-α Δt}`, also for `k = 2`. -/
theorem unnormalized_saturates {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (k : ℝ) :
    (∀ j, petersson α Δt k j * ∫ y in recency α Δt (j + 1)..recency α Δt j, y ^ (k - 2) =
      (∫ x in exp (-(α * Δt))..1, x ^ (k - 2)) * recency α Δt j) ∧
      Filter.Tendsto (neff fun j => petersson α Δt k j *
        ∫ y in recency α Δt (j + 1)..recency α Δt j, y ^ (k - 2)) Filter.atTop
        (nhds ((1 + exp (-(α * Δt))) / (1 - exp (-(α * Δt))))) := by
  set C := ∫ x in exp (-(α * Δt))..1, x ^ (k - 2) with hC
  have hρ : exp (-(α * Δt)) < 1 := exp_lt_one_iff.2 (by have := mul_pos hα hΔ; linarith)
  have hC0 : 0 < C := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun y hy => ?_) hρ
    · refine ContinuousOn.intervalIntegrable (continuousOn_id.rpow_const fun y hy => Or.inl ?_)
      exact (lt_of_lt_of_le (lt_min (exp_pos _) one_pos) hy.1).ne'
    · exact rpow_pos_of_pos ((exp_pos _).trans hy.1) _
  have h1 : ∀ j, petersson α Δt k j *
      ∫ y in recency α Δt (j + 1)..recency α Δt j, y ^ (k - 2) = C * recency α Δt j := fun j => by
    have h0 : 0 < recency α Δt j := exp_pos _
    rw [mass_interval, petersson, ← hC, mul_left_comm, ← rpow_add h0]
    norm_num
  refine ⟨h1, ?_⟩
  simp_rw [h1]
  have h2 : (neff fun j => C * recency α Δt j) = neff fun j => exp (-(α * Δt)) ^ j := by
    have e : ∀ j, recency α Δt j = exp (-(α * Δt)) ^ j := fun j => by
      rw [recency, ← exp_nat_mul]; congr 1; ring
    funext N
    simp only [neff, weight, e, ← Finset.mul_sum, mul_div_mul_left _ _ hC0.ne']
  rw [h2]
  exact tendsto_neff_pow (exp_pos _) hρ

end

end RecencyOperator
