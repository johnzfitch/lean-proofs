/-
"Ramanujan's Completion Machine", Section 16: the shadow-token corollary (Theorem 16.10) and the
comparison with `L_k` on a bounded interval (Remark 16.11).

A session history is a list of times `t_1 < ⋯ < t_N` with values `h_j`, and its shadow `g_S` is a
step function on `(0, 1]`. The reproducing kernel Hilbert space of `K̃_k(y,y') = (yy')^{1/2}
(y+y')^{-k}` is Mathlib's `RKHS`. As in the paper, `T̃_k g_S` is obtained as a Bochner integral of
the kernel sections. The statements on the interval `[ε, Y]` come from the library `EichlerKernel`.
That the constant function is not an eigenfunction of the truncated convolution is proved here by
comparing `∫ κ_k(t-s) ds` at an end point and at the midpoint. The spectra of the two realizations
of `L_k` on the interval come from the library `RecencyOperator`.
-/
import CompletionMachine.Recency
import MeasureDeformation.Reproducing
import ShadowTokens.Bounded
import RecencyOperator.Spectrum

namespace CompletionMachine

open MeasureTheory Set MeasureDeformation
open EichlerKernel (ptFun measK opB EigenSeq lebI Top IntervalMeasure)
open RecencyOperator (RobinDom)
open scoped InnerProductSpace

/-! ### The shadow of a session history -/

/-- The position `y_j = e^{-α(t_N - t_j)}` of the session at the time `t_j`. -/
noncomputable def sessionPos (α : ℝ) (t : ℕ → ℝ) (N j : ℕ) : ℝ := Real.exp (-(α * (t N - t j)))

/-- The edges of the cells: `y_0` is given, and `y_1, …, y_N` are the positions of the sessions. -/
noncomputable def cellEdge (α : ℝ) (t : ℕ → ℝ) (N : ℕ) (y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | j + 1 => sessionPos α t N (j + 1)

/-- The weights `w_j = y_j^{2-k} / ∑_i y_i^{2-k}`. -/
noncomputable def sessionWeight (k α : ℝ) (t : ℕ → ℝ) (N j : ℕ) : ℝ :=
  sessionPos α t N j ^ (2 - k) / ∑ i ∈ Finset.Icc 1 N, sessionPos α t N i ^ (2 - k)

/-- The session shadow `g_S = ∑_{j=1}^N w_j h_j 1_{[y_{j-1}, y_j)}`. -/
noncomputable def sessionShadow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k α : ℝ)
    (t : ℕ → ℝ) (N : ℕ) (y₀ : ℝ) (h : ℕ → E) (y : ℝ) : E :=
  ∑ j ∈ Finset.range N, (Ico (cellEdge α t N y₀ j) (cellEdge α t N y₀ (j + 1))).indicator
    (fun _ => sessionWeight k α t N (j + 1) • h (j + 1)) y

section Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k α y₀ : ℝ} {t : ℕ → ℝ} {N : ℕ}

lemma stronglyMeasurable_sessionShadow (h : ℕ → E) :
    StronglyMeasurable (sessionShadow k α t N y₀ h) := by
  unfold sessionShadow
  exact Finset.stronglyMeasurable_fun_sum _ fun _ _ =>
    stronglyMeasurable_const.indicator measurableSet_Ico

lemma norm_sessionShadow_le (h : ℕ → E) (y : ℝ) : ‖sessionShadow k α t N y₀ h y‖ ≤
    ∑ j ∈ Finset.range N, ‖sessionWeight k α t N (j + 1) • h (j + 1)‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_indicator_le_norm_self _ _)

/-- The shadow vanishes to the right of `1`. -/
lemma sessionShadow_eq_zero (hα : 0 ≤ α) (ht : StrictMonoOn t (Icc 1 N)) (h : ℕ → E) {y : ℝ}
    (hy : 1 < y) : sessionShadow k α t N y₀ h y = 0 := by
  refine Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun hm => ?_) _
  have hj1 : j + 1 ≤ N := Finset.mem_range.1 hj
  have h1 : t (j + 1) ≤ t N := ht.monotoneOn ⟨by omega, hj1⟩ ⟨by omega, le_rfl⟩ hj1
  have h2 : cellEdge α t N y₀ (j + 1) ≤ 1 := by
    rw [cellEdge, sessionPos, Real.exp_le_one_iff]
    nlinarith
  linarith [hm.2]

end Shadow

/-! ### Square integrability -/

lemma integrableOn_rpow_unit {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun y : ℝ => y ^ r) (Ioc 0 1) := by
  have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this

/-- Integrability over `(0, 1]` with respect to `y^{k-2} dy`. -/
lemma integrable_petersson_rpow (k : ℝ) {r : ℝ} (hr : -1 < k - 2 + r) :
    Integrable ((Iic 1).indicator fun y : ℝ => y ^ r) (petersson k) := by
  rw [petersson, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : (fun y : ℝ => (ENNReal.ofReal (y ^ (k - 2))).toReal • (Iic 1).indicator
      (fun y : ℝ => y ^ r) y) =ᵐ[volume.restrict (Ioi 0)]
      (Iic 1).indicator fun y : ℝ => y ^ (k - 2 + r) := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
    have hy : 0 < y := hy
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hy.le _), smul_eq_mul]
    by_cases h : y ∈ Iic (1 : ℝ)
    · rw [indicator_of_mem h, indicator_of_mem h, Real.rpow_add hy]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [integrable_congr h1, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  exact integrableOn_rpow_unit hr

lemma petersson_Iic_lt_top {k : ℝ} (hk : 1 < k) : petersson k (Iic 1) < ⊤ := by
  have h := integrable_petersson_rpow k (r := 0) (by linarith)
  have h1 : (Iic (1 : ℝ)).indicator (fun y : ℝ => y ^ (0 : ℝ)) =
      (Iic (1 : ℝ)).indicator fun _ => (1 : ℝ) := by simp only [Real.rpow_zero]
  rw [h1, integrable_indicator_iff measurableSet_Iic] at h
  exact ((integrableOn_const_iff (by finiteness)).1 h).resolve_left (by simp)

/-- For `k > 1` a bounded measurable function that vanishes to the right of `1` is in
`L²((0,∞), y^{k-2} dy)`. -/
theorem memLp_of_bounded {E : Type*} [NormedAddCommGroup E] {k : ℝ} (hk : 1 < k) {g : ℝ → E}
    (hg : AEStronglyMeasurable g (petersson k)) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C)
    (h0 : ∀ y, 1 < y → g y = 0) : MemLp g 2 (petersson k) := by
  have h1 : (Iic 1).indicator g = g := by
    funext y
    by_cases h : y ∈ Iic (1 : ℝ)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, h0 y (not_le.1 h)]
  rw [← h1, memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet]
  have : IsFiniteMeasure ((petersson k).restrict (Iic 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact petersson_Iic_lt_top hk⟩
  exact MemLp.of_bound hg.restrict C (.of_forall hC)

/-! ### The reproducing kernel Hilbert space -/

lemma normKer_eq (k : ℝ) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    normKer k y y' = y ^ (1 / 2 : ℝ) * y' ^ (1 / 2 : ℝ) * (y + y') ^ (-k) := by
  rw [normKer, Real.mul_rpow hy.le hy'.le]

/-- The kernel `K̃_k` on `(0, ∞)` as a matrix of operators on `ℝ`, the form in which Mathlib takes
kernels. -/
noncomputable def normMatrix (k : ℝ) : Matrix (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) (ℝ →L[ℝ] ℝ) :=
  .of fun y y' => normKer k y y' • (1 : ℝ →L[ℝ] ℝ)

/-- The kernel `K̃_k` is positive definite on `(0, ∞)`. -/
lemma posSemidef_normMatrix {k : ℝ} (hk : 0 < k) : (normMatrix k).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  constructor
  · ext y y'
    simp [normMatrix, normKer, add_comm, mul_comm]
  · intro vv
    have h := eichler_posDef hk vv.support (fun y => (y : ℝ))
      (fun y => vv y * (y : ℝ) ^ (1 / 2 : ℝ)) fun y _ => y.2
    refine h.trans (le_of_eq ?_)
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [normMatrix, Matrix.of_apply, _root_.smul_apply, smul_eq_mul]
    rw [normKer_eq k y'.2 y.2, add_comm (y' : ℝ)]
    simp only [one_apply_eq_self, RCLike.inner_apply, conj_trivial]
    ring

/-- The reproducing kernel Hilbert space `H_{K̃_k}` on `(0, ∞)` exists. -/
theorem exists_rkhs_normKer {k : ℝ} (hk : 0 < k) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Ioi (0 : ℝ)) ℝ),
      ∀ y y' : Ioi (0 : ℝ), RKHS.kernel H y y' 1 = normKer k y y' := by
  have : Fact (normMatrix k).PosSemidef := ⟨posSemidef_normMatrix hk⟩
  refine ⟨RKHS.OfKernel (normMatrix k), inferInstance, inferInstance, inferInstance,
    inferInstance, fun y y' => ?_⟩
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp [normMatrix]

section Bochner

variable {k : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Ioi (0 : ℝ)) ℝ]

/-- The kernel section `K̃_k(·, y')` in the space `H`, and `0` for `y' ≤ 0`. -/
noncomputable def kerSection (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Ioi (0 : ℝ)) ℝ] (y : ℝ) : H :=
  if h : 0 < y then RKHS.kerFun H ⟨y, h⟩ 1 else 0

lemma kerSection_of_pos {y : ℝ} (h : 0 < y) :
    kerSection H y = RKHS.kerFun H ⟨y, h⟩ 1 := dite_eq_left h

variable (hK : ∀ y y' : Ioi (0 : ℝ), RKHS.kernel H y y' 1 = normKer k y y')
include hK

/-- The norm of a kernel section: `‖K̃_k(·,y)‖ = K̃_k(y,y)^{1/2} = 2^{-k/2} y^{(1-k)/2}`. -/
lemma norm_kerSection {y : ℝ} (hy : 0 < y) :
    ‖kerSection H y‖ = 2 ^ (-k / 2) * y ^ ((1 - k) / 2) := by
  have h1 : ‖kerSection H y‖ ^ 2 = normKer k y y := by
    rw [kerSection_of_pos hy, ← real_inner_self_eq_norm_sq, RKHS.kerFun_inner,
      RKHS.kerFun_apply, hK]
    simp
  have h2 : normKer k y y = (2 ^ (-k / 2) * y ^ ((1 - k) / 2)) ^ 2 := by
    rw [normKer_eq k hy hy, ← Real.rpow_add hy, ← two_mul y, Real.mul_rpow two_pos.le hy.le,
      mul_pow, ← Real.rpow_natCast (2 ^ (-k / 2)), ← Real.rpow_natCast (y ^ ((1 - k) / 2)),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul hy.le, mul_left_comm, ← Real.rpow_add hy]
    congr 2 <;> push_cast <;> ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans h2)

lemma aestronglyMeasurable_kerSection : AEStronglyMeasurable (kerSection H) (petersson k) := by
  have hc : Continuous fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) => RKHS.kernel H p.1 p.2 := by
    have h1 : (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) => RKHS.kernel H p.1 p.2) =
        fun p => normKer k p.1 p.2 • (1 : ℝ →L[ℝ] ℝ) := by
      funext p; ext; simp [hK]
    rw [h1]
    refine Continuous.smul (M := ℝ) (X := ℝ →L[ℝ] ℝ) ?_ continuous_const
    unfold normKer
    refine Continuous.mul ?_ ?_
    · exact Continuous.rpow_const (by fun_prop) fun p => .inr (by norm_num)
    · exact Continuous.rpow_const (by fun_prop) fun p => .inl (add_pos p.1.2 p.2.2).ne'
  have h2 : Continuous fun x : Ioi (0 : ℝ) => RKHS.kerFun H x :=
    (RKHS.continuous_kernel_iff_continuous_kerFun H).1 hc
  have h3 : ContinuousOn (kerSection H) (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h4 : (Ioi (0 : ℝ)).domRestrict (kerSection H) = fun x => RKHS.kerFun H x 1 := by
      funext x; exact kerSection_of_pos x.2
    rw [h4]
    exact h2.clm_apply continuous_const
  exact (h3.aestronglyMeasurable measurableSet_Ioi).mono_ac (withDensity_absolutelyContinuous _ _)

/-- **Theorem 16.10(2)**, in general: for a bounded measurable `g` that vanishes to the right of
`1` the function `∫_0^∞ K̃_k(·, y') g(y') dμ_P(y')` belongs to the reproducing kernel Hilbert space
`H` of `K̃_k`. It is the Bochner integral of the kernel sections. -/
theorem exists_mem_rkhs (hk : 1 < k) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (petersson k)) {C : ℝ}
    (hC : ∀ y, ‖g y‖ ≤ C) (h0 : ∀ y, 1 < y → g y = 0) :
    ∃ F : H, ∀ y : Ioi (0 : ℝ), F y = ∫ y', normKer k y y' * g y' ∂petersson k := by
  have hpos : ∀ᵐ y ∂petersson k, 0 < y := (ae_petersson k).2 (.of_forall Real.exp_pos)
  have hint : Integrable (fun y' => g y' • kerSection H y') (petersson k) := by
    refine ((integrable_petersson_rpow k (r := (1 - k) / 2) (by linarith)).const_mul
      (C * 2 ^ (-k / 2))).mono' (hg.smul (aestronglyMeasurable_kerSection hK)) ?_
    filter_upwards [hpos] with y hy
    rw [norm_smul, norm_kerSection hK hy]
    by_cases h : y ∈ Iic (1 : ℝ)
    · rw [indicator_of_mem h, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC y) (by positivity)
    · rw [indicator_of_notMem h, h0 y (not_le.1 h), norm_zero, zero_mul, mul_zero]
  refine ⟨∫ y', g y' • kerSection H y' ∂petersson k, fun y => ?_⟩
  have h1 := (RKHS.eval H y).integral_comp_comm hint
  rw [RKHS.eval_apply] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [hpos] with y' hy'
  rw [map_smul, RKHS.eval_apply, kerSection_of_pos hy', RKHS.kerFun_apply, hK, smul_eq_mul,
    mul_comm]

end Bochner

/-! ### Theorem 16.10 -/

/-- **Theorem 16.10(1)** (Shadow-token corollary): the shadow `g_S` of a session history is in
`L²((0,∞), y^{k-2} dy)`. The values `h_j` may be vectors. The lowest edge `y_0` may be any number.
-/
theorem memLp_sessionShadow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k α : ℝ}
    (hk : 1 < k) (hα : 0 < α) {N : ℕ} {t : ℕ → ℝ} (ht : StrictMonoOn t (Icc 1 N)) (y₀ : ℝ)
    (h : ℕ → E) : MemLp (sessionShadow k α t N y₀ h) 2 (petersson k) :=
  memLp_of_bounded hk (stronglyMeasurable_sessionShadow h).aestronglyMeasurable
    (norm_sessionShadow_le h) fun _ => sessionShadow_eq_zero hα.le ht h

/-- **Theorem 16.10(1), (2)** (Shadow-token corollary), for real values `h_j`. The shadow `g_S` is
in `L²((0,∞), y^{k-2} dy)`, and `T̃_k g_S` belongs to the reproducing kernel Hilbert space `H` of
the normalized kernel: there is an `F ∈ H` with `F(y) = ∫_0^∞ K̃_k(y,y') g_S(y') dμ_P(y')` for every
`y > 0`, and it is `T̃_k g_S` almost everywhere, with `T̃_k` the bounded operator of Theorem 16.8.
The space `H` exists, see `exists_rkhs_normKer`. For vectors `h_j` the statement holds for every
coordinate. Part (3) is `normalized_diagonalization`, part (4) is `truncated_hierarchy`. -/
theorem shadow_token {k α : ℝ} (hk : 1 < k) (hα : 0 < α) {N : ℕ} {t : ℕ → ℝ}
    (ht : StrictMonoOn t (Icc 1 N)) (y₀ : ℝ) (h : ℕ → ℝ) :
    ∃ hL : MemLp (fun y => ((sessionShadow k α t N y₀ h y : ℝ) : ℂ)) 2 (petersson k),
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H (Ioi (0 : ℝ)) ℝ],
        (∀ y y' : Ioi (0 : ℝ), RKHS.kernel H y y' 1 =
          ((y : ℝ) * y') ^ (1 / 2 : ℝ) * ((y : ℝ) + y') ^ (-k)) →
        ∃ F : H, (∀ y : Ioi (0 : ℝ), F y = ∫ y', ((y : ℝ) * y') ^ (1 / 2 : ℝ) *
            ((y : ℝ) + y') ^ (-k) * sessionShadow k α t N y₀ h y' ∂petersson k) ∧
          ∀ᵐ y ∂petersson k, ∀ hy : y ∈ Ioi (0 : ℝ),
            normOp (zero_lt_one.trans hk) (hL.toLp _) y = (F ⟨y, hy⟩ : ℂ) := by
  have hL : MemLp (fun y => ((sessionShadow k α t N y₀ h y : ℝ) : ℂ)) 2 (petersson k) :=
    (memLp_sessionShadow hk hα ht y₀ h).ofReal (K := ℂ)
  refine ⟨hL, fun H _ _ _ _ hK => ?_⟩
  obtain ⟨F, hF⟩ := exists_mem_rkhs (H := H) hK hk
    (stronglyMeasurable_sessionShadow (y₀ := y₀) h).aestronglyMeasurable
    (norm_sessionShadow_le h) fun _ => sessionShadow_eq_zero hα.le ht h
  refine ⟨F, hF, ?_⟩
  filter_upwards [normOp_ae (zero_lt_one.trans hk) (hL.toLp _)] with y h1 hy
  rw [h1, hF ⟨y, hy⟩, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hL.coeFn_toLp] with y' h2
  rw [h2]
  push_cast
  rfl

/-! ### The truncated operator -/

section Interval

variable {k a b ε Y : ℝ}

lemma ptFun_lt (hk : 0 < k) {u v : ℝ} (h : |u| < |v|) : ptFun k v < ptFun k u := by
  refine Real.rpow_lt_rpow_of_neg (EichlerKernel.two_cosh_pos _) ?_ (neg_lt_zero.2 hk)
  refine mul_lt_mul_of_pos_left (Real.cosh_lt_cosh.2 ?_) two_pos
  rw [abs_div, abs_div]
  exact div_lt_div_of_pos_right h (by norm_num)

/-- `∫_a^b κ_k(t-s) ds` is larger at the midpoint of `[a,b]` than at the end point `a`. -/
lemma integral_ptFun_lt (hk : 0 < k) (hab : a < b) :
    ∫ s in a..b, ptFun k (a - s) < ∫ s in a..b, ptFun k ((a + b) / 2 - s) := by
  have hc := EichlerKernel.continuous_ptFun k
  have hi : ∀ c d, IntervalIntegrable (ptFun k) volume c d := fun c d => hc.intervalIntegrable c d
  set l := (b - a) / 2 with hl
  have hl0 : 0 < l := by rw [hl]; linarith
  rw [intervalIntegral.integral_comp_sub_left (fun x => ptFun k x),
    intervalIntegral.integral_comp_sub_left (fun x => ptFun k x),
    show a - b = -(2 * l) by rw [hl]; ring, sub_self,
    show (a + b) / 2 - b = -l by rw [hl]; ring, show (a + b) / 2 - a = l by rw [hl]; ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(2 * l)) (-l)) (hi (-l) 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-l) 0) (hi 0 l), add_comm]
  refine add_lt_add_right ?_ _
  have h1 : ∫ x in (-(2 * l))..(-l), ptFun k x = ∫ x in (0 : ℝ)..l, ptFun k (x - 2 * l) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => ptFun k x)]
    congr 1 <;> ring
  rw [h1]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hl0
    (hc.comp (by fun_prop)).continuousOn hc.continuousOn (fun x hx => ?_) ⟨0, ⟨le_rfl, hl0.le⟩, ?_⟩
  · rcases hx.2.eq_or_lt with h | h
    · rw [h, show l - 2 * l = -l by ring, EichlerKernel.ptFun_neg]
    · refine (ptFun_lt hk ?_).le
      rw [abs_of_pos hx.1, abs_of_neg (by linarith)]; linarith
  · refine ptFun_lt hk ?_
    rw [abs_zero, zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith

/-- A nonzero constant is not an eigenfunction of the truncated convolution `S_0`. -/
theorem const_not_eigen (hk : 0 < k) (hab : a < b) {u : Lp ℝ 2 (lebI a b)} {c₀ : ℝ} (h0 : c₀ ≠ 0)
    (hu : u =ᵐ[lebI a b] fun _ => c₀) (c : ℝ) : Top k 0 a b u ≠ c • u := by
  intro he
  have hμ := EichlerKernel.intervalMeasure_volume hab
  have hc := EichlerKernel.continuous_ptFun k
  have h1 : (fun t => ∫ s in a..b, ptFun k (t - s)) =ᵐ[lebI a b] fun _ => c := by
    have h2 : ∀ᵐ t ∂lebI a b, Top k 0 a b u t = c * c₀ := by
      rw [he]
      filter_upwards [Lp.coeFn_smul c u, hu] with t h3 h4
      rw [h3, Pi.smul_apply, h4, smul_eq_mul]
    filter_upwards [h2, EichlerKernel.Top_ae (k := k) (α := 0) u] with t h3 h4
    rw [h3] at h4
    have h5 : ∫ s in Ioc a b, EichlerKernel.aKer k 0 t s * u s =
        (∫ s in Ioc a b, ptFun k (t - s)) * c₀ := by
      rw [← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [hu] with s hs
      rw [hs, EichlerKernel.aKer_zero]; rfl
    rw [h5] at h4
    rw [intervalIntegral.integral_of_le hab.le]
    exact (mul_right_cancel₀ h0 h4).symm
  have hcont : Continuous fun t => ∫ s in a..b, ptFun k (t - s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) a b
  have h3 := hμ.eq_of_ae hcont.continuousOn continuousOn_const h1
  exact (integral_ptFun_lt hk hab).ne ((h3 a ⟨le_rfl, hab.le⟩).trans
    (h3 ((a + b) / 2) ⟨by linarith, by linarith⟩).symm)

/-- **Remark 16.11**, the core of the argument: on `[ε, Y]` neither ground state of `L_k` is an
eigenfunction of the truncated operator. With the Neumann condition in `y` the ground state is
constant (this needs `k ≠ 1`), and with the Neumann condition in `t = log y` it is `y^{-(k-1)/2}`,
that is constant after the Liouville unitary. -/
theorem ground_not_eigen (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {u : Lp ℝ 2 (measK k ε Y)} {c₀ : ℝ}
    (h0 : c₀ ≠ 0) (hu : (k ≠ 1 ∧ u =ᵐ[measK k ε Y] fun _ => c₀) ∨
      u =ᵐ[measK k ε Y] fun y => c₀ * y ^ (-((k - 1) / 2))) (c : ℝ) : opB k ε Y u ≠ c • u := by
  intro he
  rcases hu with ⟨hk1, hu⟩ | hu
  · -- `u` is a multiple of the normalized ground state
    obtain ⟨c1, hc1, h1⟩ := ShadowTokens.exists_ground_const (k := k) hε hY
    have h2 : ShadowTokens.ground k hε hY = (c1 / c₀) • u := by
      refine Lp.ext ?_
      filter_upwards [h1, hu, Lp.coeFn_smul (c1 / c₀) u] with y h3 h4 h5
      rw [h3, h5, Pi.smul_apply, h4, smul_eq_mul, div_mul_cancel₀ _ h0]
    refine ShadowTokens.ground_not_eigen_opB hk hk1 hε hY c ?_
    rw [h2, map_smul, he, smul_comm]
  · obtain ⟨U, hU, hU1, -⟩ := EichlerKernel.opB_unitary hk.le hε hY
    refine const_not_eigen hk (Real.log_lt_log hε hY) (u := U u) h0 ?_ c (by
      rw [← hU1, he, map_smul])
    have h3 : ∀ᵐ t ∂lebI (Real.log ε) (Real.log Y),
        u (Real.exp t) = c₀ * Real.exp t ^ (-((k - 1) / 2)) :=
      (EichlerKernel.isSubst_measK k hε hY).ae_iff.1 hu
    filter_upwards [hU u, h3] with t h4 h5
    rw [h4, h5, ← Real.exp_mul, mul_left_comm, ← Real.exp_add,
      show (k - 1) * t / 2 + t * -((k - 1) / 2) = 0 by ring, Real.exp_zero, mul_one]

/-- **Theorem 16.10(4)** (Shadow-token corollary). On `[ε, Y]` let `opB k ε Y` be the compression of
`T̃_k` to `L²([ε,Y], y^{k-2} dy)`, the integral operator with the kernel `K̃_k` on the interval.
There is an orthonormal sequence of eigenfunctions `ψ_n` with eigenvalues `σ_0 > σ_1 > ⋯ > 0`, every
eigenvalue occurs in it and is simple, and for every `λ > 0` the fidelities `σ_n / (σ_n + λ)`
decrease strictly in `n`. The top eigenmode `ψ_0` is not a ground state of `L_k` on the interval: it
is not constant, and it is not a multiple of `y^{-(k-1)/2}`. These are the ground states for the
Neumann conditions in `y` and in `t = log y`, see `interval_ground_states`. -/
theorem truncated_hierarchy (hk : 1 < k) (hε : 0 < ε) (hY : ε < Y) :
    (∀ u : Lp ℝ 2 (measK k ε Y), opB k ε Y u =ᵐ[measK k ε Y]
      fun y => ∫ y', (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) * u y' ∂(measK k ε Y)) ∧
    ∃ (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 (measK k ε Y)), Orthonormal ℝ ψ ∧
      (∀ n, opB k ε Y (ψ n) = σ n • ψ n) ∧ StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
      (∀ l, (∃ u ≠ 0, opB k ε Y u = l • u) → ∃ n, l = σ n) ∧
      (∀ n u, opB k ε Y u = σ n • u → ∃ c : ℝ, u = c • ψ n) ∧
      (∀ lam, 0 < lam → StrictAnti fun n => σ n / (σ n + lam)) ∧
      (¬ ∃ c : ℝ, ψ 0 =ᵐ[measK k ε Y] fun _ => c) ∧
      ¬ ∃ c : ℝ, ψ 0 =ᵐ[measK k ε Y] fun y => c * y ^ (-((k - 1) / 2)) := by
  have hk0 : 0 < k := by linarith
  refine ⟨EichlerKernel.opB_ae hk0.le hε hY, ?_⟩
  obtain ⟨ψ, he⟩ := EichlerKernel.exists_eigenSeq_opB hk0 hε hY
  obtain ⟨-, h1, h2, -, h3⟩ := EichlerKernel.opB_hierarchy hk0 hε hY he
  obtain ⟨hc, hs, hp⟩ := EichlerKernel.opB_compact hk0 hε hY
  have hne : ∀ {c : ℝ} {f : ℝ → ℝ}, ψ 0 =ᵐ[measK k ε Y] (fun y => c * f y) → c ≠ 0 := by
    rintro c f h rfl
    refine he.orth.ne_zero 0 (Lp.ext ?_)
    filter_upwards [h, Lp.coeFn_zero ℝ 2 (measK k ε Y)] with y h4 h5
    rw [h4, h5, zero_mul]; rfl
  refine ⟨_, ψ, he.orth, he.eig, h1, h2, ?_, fun n u hu => ⟨_, he.eq_smul_of_eigen hs h1 hu⟩, h3,
    ?_, ?_⟩
  · rintro l ⟨u, hu, hl⟩
    refine he.exists_eq hc hs ?_ hu hl
    rintro rfl
    have := hp u hu
    rw [hl, zero_smul, inner_zero_left] at this
    exact lt_irrefl _ this
  · rintro ⟨c, h⟩
    refine ground_not_eigen hk0 hε hY (hne (f := fun _ => 1) (by simpa using h))
      (.inl ⟨hk.ne', h⟩) _ (he.eig 0)
  · rintro ⟨c, h⟩
    exact ground_not_eigen hk0 hε hY (hne h) (.inr h) _ (he.eig 0)

/-- **Remark 16.11**, the spectra of the two realizations of `L_k` on an interval with
`L = log(Y/ε)`. In the variable `t`, moved to `[0, L]`, the operator `L_k` is `-∂_t² + (k-1)²/4`,
and `RobinDom β L` is its domain with the boundary condition `v' = β v` at both ends. For
`β = (k-1)/2`, the Neumann condition in `y`, the eigenvalues are `0` and
`(k-1)²/4 + n²π²/L²`, `n ≥ 1`, and the eigenfunctions of `0` are the multiples of `e^{(k-1)t/2}`,
that is the constants in `y`. For `β = 0`, the Neumann condition in `t`, the eigenvalues are
`(k-1)²/4 + n²π²/L²`, `n ≥ 0`, and the eigenfunctions of the lowest one are the constants in `t`. -/
theorem interval_ground_states (k : ℝ) {L : ℝ} (hL : 0 < L) :
    (∀ l, (∃ v v', RobinDom ((k - 1) / 2) L v v' ∧ (∃ t ∈ Icc 0 L, v t ≠ 0) ∧
        ∀ᵐ t ∂RecencyOperator.lebI L, -deriv v' t + ((k - 1) / 2) ^ 2 * v t = l * v t) ↔
      l = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ l = (k - 1) ^ 2 / 4 + (n * Real.pi / L) ^ 2) ∧
    (∀ v v', RobinDom ((k - 1) / 2) L v v' →
      (∀ᵐ t ∂RecencyOperator.lebI L, -deriv v' t + ((k - 1) / 2) ^ 2 * v t = 0 * v t) →
      ∃ c, ∀ t ∈ Icc 0 L, v t = c * Real.exp ((k - 1) / 2 * t)) ∧
    (∀ l, (∃ v v', RobinDom 0 L v v' ∧ (∃ t ∈ Icc 0 L, v t ≠ 0) ∧
        ∀ᵐ t ∂RecencyOperator.lebI L, -deriv v' t + ((k - 1) / 2) ^ 2 * v t = l * v t) ↔
      ∃ n : ℕ, l = (k - 1) ^ 2 / 4 + (n * Real.pi / L) ^ 2) ∧
    ∀ v v', RobinDom 0 L v v' →
      (∀ᵐ t ∂RecencyOperator.lebI L,
        -deriv v' t + ((k - 1) / 2) ^ 2 * v t = (k - 1) ^ 2 / 4 * v t) →
      ∃ c, ∀ t ∈ Icc 0 L, v t = c := by
  have e1 : ((k - 1) / 2) ^ 2 = (k - 1) ^ 2 / 4 := by ring
  refine ⟨fun l => (RecencyOperator.eigen_iff hL _ _ l).trans ⟨?_, ?_⟩, fun v v' h he => ?_,
    fun l => (RecencyOperator.eigen_iff hL _ _ l).trans ⟨?_, ?_⟩, fun v v' h he => ?_⟩
  · rintro ⟨n | n, rfl⟩
    · exact .inl (sub_self _)
    · exact .inr ⟨n + 1, by omega, by rw [← e1]; rfl⟩
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact ⟨0, (sub_self _).symm⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact ⟨m + 1, by rw [← e1]; rfl⟩
  · exact RecencyOperator.eigenspace (α := (k - 1) / 2) (n := 0) hL h (by
      filter_upwards [he] with t ht
      exact ht.trans (by rw [RecencyOperator.eig, sub_self]))
  · rintro ⟨n | n, rfl⟩
    · exact ⟨0, by rw [← e1, RecencyOperator.eig]; simp⟩
    · exact ⟨n + 1, by rw [← e1]; rfl⟩
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact ⟨0, by rw [← e1, RecencyOperator.eig]; simp⟩
    | succ m => exact ⟨m + 1, by rw [← e1]; rfl⟩
  · obtain ⟨c, hc⟩ := RecencyOperator.eigenspace (α := (k - 1) / 2) (n := 0) hL h (by
      filter_upwards [he] with t ht
      exact ht.trans (by rw [RecencyOperator.eig, ← e1]; simp))
    exact ⟨c, fun t ht => by rw [hc t ht, RecencyOperator.mode]; simp⟩

/-- **Remark 16.11**: on a bounded interval the truncated operator does not commute with `L_k`, for
either of the two boundary conditions. For the Neumann condition in `y` and `k ≠ 1` this is the
statement of the library `ShadowTokens`, in the space `L²([ε,Y], y^{k-2} dy)`; it also says that the
operator is not a function of `L_k`. For the Neumann condition in `t` it is stated in the variable
`t`, moved to `[0, L]`: it is not true that `S_0` maps every `v` in the domain into the domain, with
`(-∂² + V_0) S_0 v = S_0 (-∂² + V_0) v`. -/
theorem truncated_not_commute {k : ℝ} (hk : 0 < k) :
    (∀ {ε Y : ℝ}, k ≠ 1 → 0 < ε → ε < Y → ¬ ShadowTokens.CommutesWithRecency k ε Y (opB k ε Y) ∧
      ¬ ShadowTokens.IsFunctionOfRecency k ε Y (opB k ε Y)) ∧
    ∀ {L : ℝ}, 0 < L → ¬ ∀ v v', RobinDom 0 L v v' → ∃ w w', RobinDom 0 L w w' ∧
      (∀ t ∈ Icc 0 L, w t = ∫ s in (0 : ℝ)..L, ptFun k (t - s) * v s) ∧
      ∀ᵐ t ∂RecencyOperator.lebI L, -deriv w' t + ((k - 1) / 2) ^ 2 * w t =
        ∫ s in (0 : ℝ)..L, ptFun k (t - s) * (-deriv v' s + ((k - 1) / 2) ^ 2 * v s) := by
  refine ⟨fun hk1 hε hY => ShadowTokens.opB_not_commute hk hk1 hε hY, fun {L} hL hcon => ?_⟩
  have hone : RobinDom 0 L (fun _ => 1) (fun _ => 0) :=
    ⟨fun t _ => hasDerivWithinAt_const _ _ _,
      (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      by simp, by simp, by simp⟩
  obtain ⟨w, w', hw, h1, h2⟩ := hcon _ _ hone
  obtain ⟨c, hc⟩ := (interval_ground_states k hL).2.2.2 w w' hw (by
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with t h3 h4
    rw [h3, h1 t ⟨h4.1.le, h4.2⟩, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [deriv_const]
    ring)
  have h3 : ∀ t ∈ Icc 0 L, ∫ s in (0 : ℝ)..L, ptFun k (t - s) = c := fun t ht => by
    rw [← hc t ht, h1 t ht]; simp
  exact (integral_ptFun_lt hk hL).ne ((h3 0 ⟨le_rfl, hL.le⟩).trans
    (h3 ((0 + L) / 2) ⟨by linarith, by linarith⟩).symm)

end Interval

end CompletionMachine
