/-
"Every Context Casts a Shadow", Lemma 5.5, the second inequality of Theorem 5.6 and Proposition 6.7:
the quadrature residual of Theorem 4.8 in the graph norm of the recency operator.

The residual with exponent `p` is `R_p(y) = Σ_j F_p(y_j,y) Δy_j - ∫_0^∞ F_p(t,y) dt` with
`F_p(t,y) = conj(g(it)) i^{1-k} (t+y)^{-p}`. Its derivative is `-p R_{p+1}`, so `R`, `R'` and
`R''` are the residuals with the exponents `k`, `k+1`, `k+2`, and each is bounded as in the proof of
Theorem 4.8. The bounds are uniform for `y` in `[ε, Y]`, and `L_k R = -y² R'' - k y R'`.

The constant of Lemma 5.5 depends here on `ε` and `Y` in a way that is not specified, and therefore
the lemma holds for every real `k`, although Theorem 4.8 needs `k ≥ 0`. For fixed `ε` and `Y` the
two exponentials are constants, so this version bounds the residual for all meshes at once and shows
no rate in `ε` and `Y`. The paper has `k ≥ 0` and says that the constant can be taken at most
polynomial in `Y` and `1/ε`. That is not proved here; how the constants depend on `y` and `Y` for
`k ≥ 0` is in `eF_residual`.
-/
import ContextShadow.Convergence
import ContextShadow.ErrorHierarchy
import Mathlib.MeasureTheory.Integral.ExpDecay

namespace ContextShadow

open Complex UpperHalfPlane MeasureTheory Set Filter Topology Metric RecencyOperator
open scoped ComplexConjugate MatrixGroups

variable {k p : ℝ} {g : ℂ → ℂ} {N : ℕ} {C : ℝ}

/-- The quadrature residual with exponent `p`. -/
noncomputable def resid (k p : ℝ) (g : ℂ → ℂ) (M : ℕ) (r : ℕ → ℝ) (y : ℝ) : ℂ :=
  trapSum M r (eF k p g y) - ∫ t in Ioi 0, eF k p g y t

/-- The quadrature residual `R = 𝒢_M - 𝒢` of Theorem 4.8. -/
noncomputable def shadowResidual (k : ℝ) (g : ℂ → ℂ) (M : ℕ) (r : ℕ → ℝ) (y : ℝ) : ℂ :=
  ck k * trapSum M r (eF k k g y) - axisIntegral k g 0 y

lemma shadowResidual_eq (k : ℝ) (g : ℂ → ℂ) (M : ℕ) (r : ℕ → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    shadowResidual k g M r y = ck k * resid k k g M r y := by
  rw [shadowResidual, axisIntegral_eq k g (by simpa using hy), resid, mul_sub]

/-! ### Bounds of the integrand for every real exponent -/

/-- `a^q + b^q`, a bound of `x^q` on `[a, b]` for every real `q`. -/
lemma rpow_le_ends {a b x : ℝ} (ha : 0 < a) (h1 : a ≤ x) (h2 : x ≤ b) (q : ℝ) :
    x ^ q ≤ a ^ q + b ^ q := by
  have hx := ha.trans_le h1
  rcases le_total 0 q with hq | hq
  · exact (Real.rpow_le_rpow hx.le h2 hq).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg ha.le _))
  · exact (Real.rpow_le_rpow_of_nonpos ha h1 hq).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (hx.le.trans h2) _))

/-- A bound of `|conj(g(it)) i^{1-k} (t+y)^{-p}|` for all `y` in `[a, b]`. -/
noncomputable def eFBound (C p a b t : ℝ) : ℝ :=
  C * (Real.exp (-(2 * Real.pi * t)) * ((t + a) ^ (-p) + (t + b) ^ (-p)))

lemma norm_eF_le_bound (p : ℝ) (hC : 0 ≤ C) (h : AxisDecay k N g C) {a b y t : ℝ} (ha : 0 < a)
    (h1 : a ≤ y) (h2 : y ≤ b) (ht : 0 < t) : ‖eF k p g y t‖ ≤ eFBound C p a b t := by
  rw [norm_eF _ _ _ (by linarith), eFBound, ← mul_assoc]
  exact mul_le_mul (h t ht).1
    (rpow_le_ends (by linarith) (by linarith) (by linarith) _)
    (Real.rpow_nonneg (by linarith) _) (by positivity)

lemma integrableOn_eFBound (C p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (eFBound C p a b) (Ioi 0) := by
  have key : ∀ c : ℝ, 0 < c →
      IntegrableOn (fun t : ℝ => Real.exp (-(2 * Real.pi * t)) * (t + c) ^ (-p)) (Ioi 0) := by
    intro c hc
    refine integrable_of_isBigO_exp_neg (b := Real.pi) Real.pi_pos ?_ ?_
    · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.rpow_const (by fun_prop) fun t ht => ?_)
      have : (0 : ℝ) ≤ t := ht
      exact Or.inl (by linarith)
    · have h1 : (fun t : ℝ => (t + c) ^ (-p)) =O[atTop] fun t => Real.exp (Real.pi * (t + c)) :=
        ((isLittleO_rpow_exp_pos_mul_atTop (-p) Real.pi_pos).comp_tendsto
          (tendsto_atTop_add_const_right _ c tendsto_id)).isBigO
      have h2 := (Asymptotics.isBigO_refl (fun t : ℝ => Real.exp (-(2 * Real.pi * t))) atTop).mul h1
      refine h2.trans (.of_bound (Real.exp (Real.pi * c)) (.of_forall fun t => ?_))
      rw [← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      exact le_of_eq (by congr 1; ring)
  refine IntegrableOn.congr_fun (((key a ha).add (key b hb)).const_mul C) (fun t _ => ?_)
    measurableSet_Ioi
  simp only [eFBound, Pi.add_apply]
  ring

lemma integrableOn_eF_axis (p : ℝ) (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C)
    (h : AxisDecay k N g C) {y : ℝ} (hy : 0 < y) : IntegrableOn (eF k p g y) (Ioi 0) := by
  refine (integrableOn_eFBound C p hy hy).mono'
    ((continuousOn_eF hg hy.le).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    using norm_eF_le_bound p hC h hy le_rfl le_rfl ht

/-- The integral over `(0,∞)` may be differentiated under the integral sign. -/
lemma hasDerivAt_integral_eF (p : ℝ) (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C)
    (h : AxisDecay k N g C) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => ∫ t in Ioi 0, eF k p g y t) (-p * ∫ t in Ioi 0, eF k (p + 1) g y t) y := by
  have hi : ∀ q, ∀ z : ℝ, 0 < z → IntegrableOn (eF k q g z) (Ioi 0) := fun q z hz =>
    integrableOn_eF_axis q hg hC h hz
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun y t => eF k p g y t) (F' := fun y t => -p * eF k (p + 1) g y t) (x₀ := y)
    (s := ball y (y / 2)) (bound := fun t => |p| * eFBound C (p + 1) (y / 2) (2 * y) t)
    (ball_mem_nhds y (by positivity)) ?_ (hi p y hy) ?_ ?_ ?_ ?_
  · rw [← integral_const_mul]; exact key.2
  · filter_upwards [lt_mem_nhds hy] with z hz using (hi p z hz).aestronglyMeasurable
  · exact ((hi (p + 1) y hy).aestronglyMeasurable).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    rw [mem_ball, Real.dist_eq, abs_lt] at hz
    rw [norm_mul, norm_neg, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_eF_le_bound (p + 1) hC h (by positivity)
      (by linarith [hz.1]) (by linarith [hz.2]) ht) (abs_nonneg p)
  · exact (integrableOn_eFBound C (p + 1) (by positivity) (by positivity)).const_mul |p|
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht : 0 < t := ht
    rw [mem_ball, Real.dist_eq, abs_lt] at hz
    exact hasDerivAt_eF_y k p g (by linarith [hz.1])

lemma hasDerivAt_trapSum_eF (k p : ℝ) (g : ℂ → ℂ) {M : ℕ} {r : ℕ → ℝ} {y : ℝ}
    (h : ∀ j ≤ M, 0 < r j + y) : HasDerivAt (fun y => trapSum M r (eF k p g y))
      (-p * trapSum M r (eF k (p + 1) g y)) y := by
  simp only [trapSum, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun j hj => ?_
  have h1 := (hasDerivAt_eF_y k p g (h j (by simpa [Nat.lt_succ_iff] using hj))).const_smul
    (trapWeight M r j)
  refine h1.congr_deriv ?_
  rw [mul_smul_comm]

/-- `R_p' = -p R_{p+1}`. -/
lemma hasDerivAt_resid (p : ℝ) (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C)
    (h : AxisDecay k N g C) {M : ℕ} {r : ℕ → ℝ} (hr : ∀ j ≤ M, 0 ≤ r j) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (resid k p g M r) (-p * resid k (p + 1) g M r y) y := by
  refine ((hasDerivAt_trapSum_eF k p g fun j hj => by linarith [hr j hj]).sub
    (hasDerivAt_integral_eF p hg hC h hy)).congr_deriv ?_
  rw [resid, mul_sub]

/-- The size `δ² + e^{-2πY} + e^{-2π/(Nε)}` of the quadrature error. -/
noncomputable def errScale (N : ℕ) (ε Y δ : ℝ) : ℝ :=
  δ ^ 2 + Real.exp (-(2 * Real.pi * Y)) + Real.exp (-(2 * Real.pi / (N * ε)))

lemma errScale_pos (N : ℕ) (ε Y δ : ℝ) : 0 < errScale N ε Y δ := by
  rw [errScale]; positivity

/-- A bound of `|∂_t² F_p(t,y)|` for `t` and `y` in `[ε, Y]` and every real exponent `p`. -/
lemma exists_bound_eF₂ (p : ℝ) {ε Y : ℝ} (hε : 0 < ε) (hY : ε ≤ Y) {B : ℕ → ℝ}
    (hB : AxisBound g ε Y B) :
    ∃ ζ : ℝ, 0 ≤ ζ ∧ ∀ y ∈ Icc ε Y, ∀ t ∈ Icc ε Y, ‖eF₂ k p g y t‖ ≤ ζ := by
  have hB0 := hB.nonneg hY (j := 0) (by norm_num)
  have hB1 := hB.nonneg hY (j := 1) (by norm_num)
  have hB2 := hB.nonneg hY (j := 2) le_rfl
  have hY0 : 0 < Y := hε.trans_le hY
  set W : ℝ → ℝ := fun q => (2 * ε) ^ q + (2 * Y) ^ q with hW
  have hW0 : ∀ q, 0 ≤ W q := fun q => by positivity
  refine ⟨B 2 * W (-p) + 2 * |p| * B 1 * W (-p - 1) + |p| * |p + 1| * B 0 * W (-p - 1 - 1),
    by have := hW0 (-p); have := hW0 (-p - 1); have := hW0 (-p - 1 - 1); positivity,
    fun y hy t ht => ?_⟩
  have ht0 : 0 < t := hε.trans_le ht.1
  have hexp : Real.exp (-(2 * Real.pi * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := Real.pi_pos
    have : 0 ≤ 2 * Real.pi * t := by positivity
    linarith)
  have h0 : ‖g (t * Complex.I)‖ ≤ B 0 := by
    have := hB 0 (by norm_num) t ht
    rw [iteratedDeriv_zero] at this
    exact this.trans (mul_le_of_le_one_right hB0 hexp)
  have h1 : ‖deriv g (t * Complex.I) * Complex.I‖ ≤ B 1 := by
    have := hB 1 (by norm_num) t ht
    rw [iteratedDeriv_one] at this
    rw [norm_mul, norm_I, mul_one]
    exact this.trans (mul_le_of_le_one_right hB1 hexp)
  have h2 : ‖deriv (deriv g) (t * Complex.I) * Complex.I * Complex.I‖ ≤ B 2 := by
    have := hB 2 le_rfl t ht
    rw [iteratedDeriv_succ, iteratedDeriv_one] at this
    rw [norm_mul, norm_mul, norm_I, mul_one, mul_one]
    exact this.trans (mul_le_of_le_one_right hB2 hexp)
  have hpow : ∀ q : ℝ, ‖(((t + y) ^ q : ℝ) : ℂ)‖ ≤ W q := by
    intro q
    rw [norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hy.1]) _)]
    exact rpow_le_ends (by positivity) (by linarith [ht.1, hy.1]) (by linarith [ht.2, hy.2]) q
  have a0 := hpow (-p)
  have a1 := hpow (-p - 1)
  have a2 := hpow (-p - 1 - 1)
  have hpn : ‖(p : ℂ)‖ = |p| := by rw [norm_real, Real.norm_eq_abs]
  have hpn1 : ‖(p : ℂ) + 1‖ = |p + 1| := by
    have : (p : ℂ) + 1 = ((p + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_real, Real.norm_eq_abs]
  rw [eF₂, norm_mul, norm_I_cpow_one_sub, one_mul]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  have n2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_conj, norm_conj,
    norm_conj, hpn, hpn1, n2]
  gcongr

/-- The bound of Theorem 4.8 for every real exponent `p`, uniform for `y` in `[ε, Y]` and for all
meshes. The constant depends on `ε` and `Y`; for `0 ≤ k ≤ p` the theorem `eF_residual` shows how. -/
lemma resid_le (p : ℝ) (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C)
    (h : AxisDecay k N g C) {ε Y : ℝ} (hε : 0 < ε) (hY : ε ≤ Y) {B : ℕ → ℝ}
    (hB : AxisBound g ε Y B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ → ∀ y ∈ Icc ε Y,
      ‖resid k p g M r y‖ ≤ K * errScale N ε Y δ := by
  obtain ⟨ζ, hζ0, hζ⟩ := exists_bound_eF₂ (k := k) p hε hY hB
  have hY0 : 0 < Y := hε.trans_le hY
  have hYε : 0 ≤ Y - ε := sub_nonneg.2 hY
  have hbi := integrableOn_eFBound C p hε hY0
  have hb0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ eFBound C p ε Y t := fun t ht => by
    have ht : 0 < t := ht
    rw [eFBound]; positivity
  set D := ∫ t in Ioi 0, eFBound C p ε Y t with hD
  have hD0 : 0 ≤ D := setIntegral_nonneg measurableSet_Ioi hb0
  set E := Real.exp (2 * Real.pi * Y) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨(Y - ε) / 12 * ζ + 2 * D * E, by positivity, fun δ M r hr y hy => ?_⟩
  have hy0 : 0 < y := hε.trans_le hy.1
  have hpos : ∀ t ∈ Icc ε Y, 0 < t := fun t ht => hε.trans_le ht.1
  have h1 := trap_error hr (fun t ht => hasDerivAt_eF k p hg (hpos t ht) (by linarith [hpos t ht]))
    (fun t ht => hasDerivAt_eF₁ k p hg (hpos t ht) (by linarith [hpos t ht]))
    ((continuousOn_eF₂ k p hg hy0.le).mono hpos) (hζ y hy)
  have hi := integrableOn_eF_axis (k := k) p hg hC h hy0
  have hi1 : IntegrableOn (eF k p g y) (Ioc 0 ε) := hi.mono_set Ioc_subset_Ioi_self
  have hi2 : IntegrableOn (eF k p g y) (Ioi ε) := hi.mono_set (Ioi_subset_Ioi hε.le)
  have hi3 : IntegrableOn (eF k p g y) (Ioc ε Y) := hi2.mono_set Ioc_subset_Ioi_self
  have hi4 : IntegrableOn (eF k p g y) (Ioi Y) := hi2.mono_set (Ioi_subset_Ioi hY)
  have hsplit : ∫ t in Ioi 0, eF k p g y t = (∫ t in Ioc 0 ε, eF k p g y t) +
      (∫ t in ε..Y, eF k p g y t) + ∫ t in Ioi Y, eF k p g y t := by
    rw [← Ioc_union_Ioi_eq_Ioi hε.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hi1 hi2, ← Ioc_union_Ioi_eq_Ioi hY, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hi3 hi4, intervalIntegral.integral_of_le hY, add_assoc]
  have hpart : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Ioi 0 → ‖∫ t in s, eF k p g y t‖ ≤ D := by
    intro s hs hs0
    refine (norm_integral_le_of_norm_le (hbi.mono_set hs0) ?_).trans
      (setIntegral_mono_set hbi ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hb0))
        (Eventually.of_forall hs0))
    exact (ae_restrict_iff' hs).2 (.of_forall fun t ht =>
      norm_eF_le_bound p hC h hε hy.1 hy.2 (hs0 ht))
  have h2 := hpart (Ioc 0 ε) measurableSet_Ioc Ioc_subset_Ioi_self
  have h3 := hpart (Ioi Y) measurableSet_Ioi (Ioi_subset_Ioi hY0.le)
  have h4 : ‖resid k p g M r y‖ ≤ (Y - ε) / 12 * ζ * δ ^ 2 + 2 * D := by
    rw [resid, hsplit]
    have h5 : ∀ a b c d : ℂ, a - (b + c + d) = (a - c) - (d + b) := fun a b c d => by ring
    rw [h5]
    refine (norm_sub_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans ?_))
    linarith
  have h6 : 1 = E * Real.exp (-(2 * Real.pi * Y)) := by
    rw [hE, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h7 : δ ^ 2 ≤ errScale N ε Y δ := by
    have := Real.exp_pos (-(2 * Real.pi * Y))
    have := Real.exp_pos (-(2 * Real.pi / (N * ε)))
    rw [errScale]
    linarith
  have h8 : 1 ≤ E * errScale N ε Y δ := by
    rw [h6]
    refine mul_le_mul_of_nonneg_left ?_ hE0.le
    have := Real.exp_pos (-(2 * Real.pi / (N * ε)))
    rw [errScale]
    linarith [sq_nonneg δ]
  calc _ ≤ (Y - ε) / 12 * ζ * δ ^ 2 + 2 * D * 1 := by rw [mul_one]; exact h4
    _ ≤ (Y - ε) / 12 * ζ * errScale N ε Y δ + 2 * D * (E * errScale N ε Y δ) :=
        add_le_add (mul_le_mul_of_nonneg_left h7 (by positivity))
          (mul_le_mul_of_nonneg_left h8 (by positivity))
    _ = _ := by ring

lemma memLp_of_continuousOn {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {F G : ℝ → ℂ}
    (hF : ContinuousOn F (Icc ε Y)) (hG : ∀ y ∈ Ioc ε Y, G y = F y) :
    MemLp G 2 (muP k ε Y) := by
  have := isFiniteMeasure_muP (k := k) hε hY
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have h1 : muP k ε Y ≪ volume.restrict (Ioc ε Y) := fun s hs => by
    have h2 : ∀ᵐ y ∂volume.restrict (Ioc ε Y), y ∉ s := measure_eq_zero_iff_ae_notMem.1 hs
    exact measure_eq_zero_iff_ae_notMem.2 ((ae_muP_iff hε).2 h2)
  have h2 : MemLp F 2 (muP k ε Y) := by
    refine MemLp.of_bound (C := D)
      (((hF.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mono_ac h1)
      ((ae_muP_iff hε).2 ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hD y (Ioc_subset_Icc_self hy)
  refine h2.ae_eq ((ae_muP_iff hε).2 ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy using (hG y hy).symm

/-- The residual lies in `H²`, with `R' = -k c_k R_{k+1}` and
`L_k R = -(y² R'' + k y R') = c_k (k² y R_{k+1} - k(k+1) y² R_{k+2})`. -/
lemma h2Dom_resid (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hC : 0 ≤ C) (h : AxisDecay k N g C) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {M : ℕ} {r : ℕ → ℝ}
    (hr : ∀ j ≤ M, 0 ≤ r j) :
    H2Dom k ε Y (shadowResidual k g M r) (fun y => ck k * (-k * resid k (k + 1) g M r y)) ∧
    ∀ y, 0 < y → recOp k (fun y => ck k * (-k * resid k (k + 1) g M r y)) y =
      ck k * (k ^ 2 * y * resid k (k + 1) g M r y -
        k * (k + 1) * y ^ 2 * resid k (k + 2) g M r y) := by
  have hd : ∀ y, 0 < y → HasDerivAt (fun y => y ^ k • (ck k * (-k * resid k (k + 1) g M r y)))
      (y ^ k • (ck k * (-k * (-((k + 1 : ℝ) : ℂ) * resid k (k + 1 + 1) g M r y))) +
        (k * y ^ (k - 1)) • (ck k * (-k * resid k (k + 1) g M r y))) y := by
    intro y hy
    have h1 := hasDerivAt_resid (k + 1) hg hC h hr hy
    exact (Real.hasDerivAt_rpow_const (p := k) (Or.inl hy.ne')).smul
      ((h1.const_mul (-(k : ℂ))).const_mul (ck k))
  have hop : ∀ y, 0 < y → recOp k (fun y => ck k * (-k * resid k (k + 1) g M r y)) y =
      ck k * (k ^ 2 * y * resid k (k + 1) g M r y -
        k * (k + 1) * y ^ 2 * resid k (k + 2) g M r y) := by
    intro y hy
    rw [recOp, (hd y hy).deriv, smul_add, smul_smul, smul_smul, ← Real.rpow_add hy,
      show y ^ (2 - k) * (k * y ^ (k - 1)) = k * (y ^ (2 - k) * y ^ (k - 1)) by ring,
      ← Real.rpow_add hy, show 2 - k + k = (2 : ℕ) by norm_num,
      show 2 - k + (k - 1) = 1 by ring, Real.rpow_one, Real.rpow_natCast,
      show k + 1 + 1 = k + 2 by ring, real_smul, real_smul]
    push_cast
    ring
  have hcont : ∀ q, ContinuousOn (resid k q g M r) (Icc ε Y) := fun q y hy =>
    (hasDerivAt_resid q hg hC h hr (hε.trans_le hy.1)).continuousAt.continuousWithinAt
  refine ⟨⟨fun y hy => ?_, ?_, ?_⟩, hop⟩
  · have hy0 := hε.trans_le hy.1
    have h1 := (hasDerivAt_resid k hg hC h hr hy0).const_mul (ck k)
    refine (h1.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [lt_mem_nhds hy0] with z hz using shadowResidual_eq k g M r hz.le
  · have hc : ContinuousOn (fun y => y ^ k • (ck k * (-k * (-((k + 1 : ℝ) : ℂ) *
        resid k (k + 1 + 1) g M r y))) + (k * y ^ (k - 1)) • (ck k * (-k *
          resid k (k + 1) g M r y))) (Icc ε Y) := by
      have c1 := hcont (k + 1)
      have c2 := hcont (k + 1 + 1)
      exact ((continuousOn_rpow_Icc' hε k).smul (continuousOn_const.mul (continuousOn_const.mul
        (continuousOn_const.mul c2)))).add ((continuousOn_const.mul
          (continuousOn_rpow_Icc' hε (k - 1))).smul (continuousOn_const.mul
            (continuousOn_const.mul c1)))
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := D.toNNReal) ?_
    rw [uIcc_of_le hY.le]
    refine (convex_Icc ε Y).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun y hy => (hd y (hε.trans_le hy.1)).hasDerivWithinAt) fun t ht => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hD t ht).trans (Real.le_coe_toNNReal D)
  · have c1 := hcont (k + 1)
    have c2 := hcont (k + 2)
    refine memLp_of_continuousOn hε hY ?_ fun y hy => hop y (hε.trans hy.1)
    fun_prop

lemma weighted_le {E : Type*} [NormedAddCommGroup E] {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) (q : ℝ)
    {F : ℝ → E} {A : ℝ} (hF : ∀ y ∈ Icc ε Y, ‖F y‖ ≤ A) :
    ∫ y in ε..Y, y ^ q * ‖F y‖ ^ 2 ≤ (∫ y in ε..Y, y ^ q) * A ^ 2 := by
  have h1 := ((continuousOn_rpow_Icc' (Y := Y) hε q).mul_const
    (A ^ 2)).intervalIntegrable_of_Icc (μ := volume) hY.le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le] at h1
  rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hY.le,
    intervalIntegral.integral_of_le hY.le]
  refine integral_mono_of_nonneg ?_ h1 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have := hε.trans hy.1
    simp only [Pi.zero_apply]
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have := hε.trans hy.1
    have h2 := hF y (Ioc_subset_Icc_self hy)
    gcongr

/-- **Lemma 5.5.** Let `g` be a cusp form of weight `2-k` for `Γ₀(N)` whose multiplier is trivial
at `T` and at `(1,0;-N,1)`. Let `R = 𝒢_M - 𝒢` be the quadrature residual of Theorem 4.8 on
`[ε, Y]`. Then `R` lies in `H²` and
`‖R‖² + E(R) + ‖L_k R‖² ≤ K (δ² + e^{-2πY} + e^{-2π/(Nε)})²` for every mesh of width `δ`, with a
constant `K` that depends on `k`, `ε`, `Y`, `N` and `g` only. -/
theorem graph_norm_residual (hN : 0 < N) {ν : SL(2, ℤ) → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ →
      H2Dom k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ∧
      graphNormSq k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ≤
        K * errScale N ε Y δ ^ 2 := by
  obtain ⟨C, hC, hd⟩ := h.axis_decay hN (T_mem_Gamma0 N) hνT (lowerN_mem_Gamma0 N) hνL
  obtain ⟨b, hb⟩ := h.exists_qSeries (T_mem_Gamma0 N) hνT
  have hB : AxisBound g ε Y (qBound b ε) := fun j _ t ht => (hb.bound hε j).2 t ht.1
  obtain ⟨K₀, hK₀, h0⟩ := resid_le k h.holo hC hd hε hY.le hB
  obtain ⟨K₁, hK₁, h1⟩ := resid_le (k + 1) h.holo hC hd hε hY.le hB
  obtain ⟨K₂, hK₂, h2⟩ := resid_le (k + 2) h.holo hC hd hε hY.le hB
  have hY0 := hε.trans hY
  have hw : ∀ q : ℝ, 0 ≤ ∫ y in ε..Y, y ^ q := fun q =>
    intervalIntegral.integral_nonneg hY.le fun y hy => Real.rpow_nonneg (hε.le.trans hy.1) q
  set A₀ := ‖ck k‖ * K₀ with hA₀
  set A₁ := ‖ck k‖ * (|k| * K₁) with hA₁
  set A₂ := ‖ck k‖ * (|k| ^ 2 * Y * K₁ + |k| * |k + 1| * Y ^ 2 * K₂) with hA₂
  refine ⟨(∫ y in ε..Y, y ^ (k - 2)) * A₀ ^ 2 + (∫ y in ε..Y, y ^ k) * A₁ ^ 2 +
    (∫ y in ε..Y, y ^ (k - 2)) * A₂ ^ 2, ?_, fun δ M r hr => ?_⟩
  · have := hw (k - 2)
    have := hw k
    positivity
  have hr0 : ∀ j ≤ M, 0 ≤ r j := fun j hj => hε.le.trans (hr.mem hj).1
  have hS := errScale_pos N ε Y δ
  set S := errScale N ε Y δ with hSdef
  obtain ⟨h3, h4⟩ := h2Dom_resid h.holo hC hd hε hY hr0
  have h5 : ∀ y, 0 < y → HasDerivAt (shadowResidual k g M r)
      (ck k * (-k * resid k (k + 1) g M r y)) y := fun y hy => by
    refine ((hasDerivAt_resid k h.holo hC hd hr0 hy).const_mul
      (ck k)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy] with z hz using shadowResidual_eq k g M r hz.le
  have h6 : ∀ y, 0 < y → deriv (shadowResidual k g M r) y =
      ck k * (-k * resid k (k + 1) g M r y) := fun y hy => (h5 y hy).deriv
  -- `L_k` sees the derivative only inside the interval
  have h7 : ∀ y, 0 < y → recOp k (deriv (shadowResidual k g M r)) y =
      recOp k (fun y => ck k * (-k * resid k (k + 1) g M r y)) y := fun y hy => by
    rw [recOp, recOp]
    congr 2
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [lt_mem_nhds hy] with z hz
    rw [h6 z hz]
  have h8 : H2Dom k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) := by
    refine ⟨fun y hy => ?_, h3.ac.congr fun y hy => ?_, h3.sq.ae_eq ((ae_muP_iff hε).2 ?_)⟩
    · rw [h6 y (hε.trans_le hy.1)]; exact h3.hasDeriv y hy
    · rw [uIcc_of_le hY.le] at hy
      simp only [h6 y (hε.trans_le hy.1)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact (h7 y (hε.trans hy.1)).symm
  refine ⟨h8, ?_⟩
  have b0 : ∀ y ∈ Icc ε Y, ‖shadowResidual k g M r y‖ ≤ A₀ * S := fun y hy => by
    rw [shadowResidual_eq k g M r (hε.le.trans hy.1), norm_mul, hA₀, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h0 δ M r hr y hy) (norm_nonneg _)
  have b1 : ∀ y ∈ Icc ε Y, ‖deriv (shadowResidual k g M r) y‖ ≤ A₁ * S := fun y hy => by
    rw [h6 y (hε.trans_le hy.1), norm_mul, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
      hA₁, mul_assoc, mul_assoc |k|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 δ M r hr y hy) (abs_nonneg k))
      (norm_nonneg (ck k))
  have b2 : ∀ y ∈ Icc ε Y, ‖recOp k (deriv (shadowResidual k g M r)) y‖ ≤ A₂ * S := fun y hy => by
    have hy0 := hε.trans_le hy.1
    have e1 := h1 δ M r hr y hy
    have e2 := h2 δ M r hr y hy
    rw [h7 y hy0, h4 y hy0, norm_mul, hA₂, mul_assoc ‖ck k‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    have n1 : ‖(k : ℂ) ^ 2 * y * resid k (k + 1) g M r y‖ =
        |k| ^ 2 * y * ‖resid k (k + 1) g M r y‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_real, norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hy0.le]
    have n2 : ‖(k : ℂ) * (k + 1) * y ^ 2 * resid k (k + 2) g M r y‖ =
        |k| * |k + 1| * y ^ 2 * ‖resid k (k + 2) g M r y‖ := by
      have : (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, norm_mul, norm_mul, norm_pow, this, norm_real, norm_real, norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hy0.le, Real.norm_eq_abs]
    rw [n1, n2]
    have hyY := hy.2
    calc _ ≤ |k| ^ 2 * Y * (K₁ * S) + |k| * |k + 1| * Y ^ 2 * (K₂ * S) := by gcongr
      _ = _ := by ring
  have i0 := weighted_le hε hY (k - 2) b0
  have i1 := weighted_le hε hY k b1
  have i2 := weighted_le hε hY (k - 2) b2
  have e0 : ∀ F : ℝ → ℂ, normSq k ε Y F = ∫ y in ε..Y, y ^ (k - 2) * ‖F y‖ ^ 2 := fun F => by
    simp only [normSq, mul_comm]
  rw [graphNormSq, e0, e0, (h8.formDom hε hY).2]
  calc _ ≤ _ := add_le_add (add_le_add i0 i1) i2
    _ = _ := by ring

/-- **Theorem 5.6, equation (25), in full**: the coefficients `c_n` of the quadrature residual on
the eigenfunctions of `L_k` satisfy `Σ_{λ_n > Λ} |c_n|² ≤ Λ⁻¹ E(R) ≤ K Λ⁻¹ (δ² + e^{-2πY} +
e^{-2π/(Nε)})²` for every `Λ > 0`. -/
theorem spectral_concentration (hN : 0 < N) {ν : SL(2, ℤ) → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ → ∀ Λ : ℝ, 0 < Λ →
      ∑' n, {n | Λ < lam k (Real.log (Y / ε)) n}.indicator
          (fun n => ‖coef k ε Y (shadowResidual k g M r) n‖ ^ 2) n ≤
        Λ⁻¹ * energy k ε Y (shadowResidual k g M r) ∧
      Λ⁻¹ * energy k ε Y (shadowResidual k g M r) ≤ K * Λ⁻¹ * errScale N ε Y δ ^ 2 := by
  obtain ⟨K, hK, h1⟩ := graph_norm_residual hN h hνT hνL hε hY
  refine ⟨K, hK, fun δ M r hr Λ hΛ => ?_⟩
  obtain ⟨h2, h3⟩ := h1 δ M r hr
  refine ⟨(spectral_tail hε hY (h2.formDom hε hY).1 hΛ).2, ?_⟩
  have h4 : energy k ε Y (shadowResidual k g M r) ≤ K * errScale N ε Y δ ^ 2 := by
    rw [graphNormSq] at h3
    linarith [normSq_nonneg (k := k) hε hY (shadowResidual k g M r),
      normSq_nonneg (k := k) hε hY (recOp k (deriv (shadowResidual k g M r)))]
  calc _ ≤ Λ⁻¹ * (K * errScale N ε Y δ ^ 2) := by gcongr
    _ = _ := by ring

/-- **Proposition 6.7.** The trace of the quadrature residual at the prompt boundary `Y` satisfies
`|R(Y)| ≤ C_sob (‖R‖² + E(R))^{1/2} ≤ C_sob K (δ² + e^{-2πY} + e^{-2π/(Nε)})`, with the explicit
Sobolev constant `C_sob` of `sobC`. -/
theorem boundary_trace (hN : 0 < N) {ν : SL(2, ℤ) → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ →
      ‖shadowResidual k g M r Y‖ ≤ sobC k ε Y * √(normSq k ε Y (shadowResidual k g M r) +
        energy k ε Y (shadowResidual k g M r)) ∧
      sobC k ε Y * √(normSq k ε Y (shadowResidual k g M r) +
        energy k ε Y (shadowResidual k g M r)) ≤ sobC k ε Y * (K * errScale N ε Y δ) := by
  obtain ⟨K, hK, h1⟩ := graph_norm_residual hN h hνT hνL hε hY
  refine ⟨√K, Real.sqrt_nonneg _, fun δ M r hr => ?_⟩
  obtain ⟨h2, h3⟩ := h1 δ M r hr
  refine ⟨trace_le hε hY (h2.formDom hε hY).1 ⟨hY.le, le_rfl⟩, ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (sobC_nonneg hY)
  rw [← Real.sqrt_sq (errScale_pos N ε Y δ).le, ← Real.sqrt_mul hK]
  refine Real.sqrt_le_sqrt (le_trans ?_ h3)
  rw [graphNormSq]
  linarith [normSq_nonneg (k := k) hε hY (recOp k (deriv (shadowResidual k g M r)))]

end ContextShadow
