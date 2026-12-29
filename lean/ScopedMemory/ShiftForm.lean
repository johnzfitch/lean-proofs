/-
"Scoped Spectral Memory", Appendix C: the tools for the rate in `σ_n ≈ σ̂(nπ/L)`.

For a function `F` on the line that is measurable, bounded and integrable let
`S(u) = ∫ (F(t+u) - F(t))² dt`. The quadratic form of the kernel `K(u) = (2cosh(u/2))^{-k}` is
`⟨F, K ∗ F⟩ = σ̂(0) ‖F‖² - ½ ∫ K(u) S(u) du` (`qform_eq`). The second term is what a finite
interval costs. It is bounded from above by `S(u) ≤ u² ‖F'‖²` (`shiftSq_le`) and from below by the
triangle inequality for `√S` (`sqrt_shiftSq_add`).

The file also has the moments of `K` and `σ̂(0) - M₂ ξ²/2 ≤ σ̂(ξ)` with `M₂ = ∫ u² K(u) du`.
-/
import EichlerKernel.Cosines
import EichlerKernel.Limits

namespace ScopedMemory

open MeasureTheory EichlerKernel Filter Topology Function Set

variable {k : ℝ}

/-! ### The moments of the kernel -/

/-- The second moment `M₂ = ∫ u² (2cosh(u/2))^{-k} du` of the kernel. -/
noncomputable def moment2 (k : ℝ) : ℝ := ∫ u, u ^ 2 * ptFun k u

lemma ptFun_eq_half_mul (k u : ℝ) : ptFun k u = ptFun (k / 2) u * ptFun (k / 2) u := by
  rw [ptFun, ptFun, ← Real.rpow_add (two_cosh_pos _)]
  congr 1; ring

lemma abs_pow_mul_ptFun_le (hk : 0 < k) (n : ℕ) (u : ℝ) :
    |u| ^ n * ptFun k u ≤ n.factorial * (4 / k) ^ n * ptFun (k / 2) u := by
  have h1 := Real.pow_div_factorial_le_exp (x := k / 4 * |u|) (by positivity) n
  have h2 := ptFun_le_exp (k := k / 2) (by positivity) u
  have h3 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ h3] at h1
  have h4 : |u| ^ n = (4 / k) ^ n * (k / 4 * |u|) ^ n := by
    rw [← mul_pow]; congr 1; field_simp
  have h5 : |u| ^ n * ptFun (k / 2) u ≤ n.factorial * (4 / k) ^ n := by
    calc |u| ^ n * ptFun (k / 2) u
        ≤ (4 / k) ^ n * (Real.exp (k / 4 * |u|) * n.factorial) *
          Real.exp (-(k / 2 / 2) * |u|) := by
          rw [h4]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (ptFun_pos _ _).le
            (by positivity)
      _ = n.factorial * (4 / k) ^ n * (Real.exp (k / 4 * |u|) * Real.exp (-(k / 2 / 2) * |u|)) := by
          ring
      _ = n.factorial * (4 / k) ^ n := by
          rw [← Real.exp_add, show k / 4 * |u| + -(k / 2 / 2) * |u| = 0 by ring, Real.exp_zero,
            mul_one]
  rw [ptFun_eq_half_mul k u, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h5 (ptFun_pos _ _).le

/-- All moments of the kernel are finite. -/
lemma integrable_abs_pow_mul_ptFun (hk : 0 < k) (n : ℕ) :
    Integrable fun u => |u| ^ n * ptFun k u := by
  have := continuous_ptFun k
  refine ((integrable_ptFun (half_pos hk)).const_mul (n.factorial * (4 / k) ^ n)).mono'
    (by fun_prop : Continuous fun u => |u| ^ n * ptFun k u).aestronglyMeasurable
    (.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (ptFun_pos _ _).le)]
  exact abs_pow_mul_ptFun_le hk n u

lemma integrable_sq_mul_ptFun (hk : 0 < k) : Integrable fun u => u ^ 2 * ptFun k u := by
  simpa only [sq_abs] using integrable_abs_pow_mul_ptFun hk 2

lemma moment2_pos (hk : 0 < k) : 0 < moment2 k := by
  have := continuous_ptFun k
  exact integral_pos_of_integrable_nonneg_nonzero (x := 1) (by fun_prop)
    (integrable_sq_mul_ptFun hk) (fun u => mul_nonneg (sq_nonneg _) (ptFun_pos _ _).le)
    (by simp [(ptFun_pos k 1).ne'])

/-- **The symbol near `0`**: `σ̂(0) - M₂ ξ²/2 ≤ σ̂(ξ) ≤ σ̂(0)`. -/
theorem symb_sandwich (hk : 0 < k) (ξ : ℝ) :
    symb k 0 - moment2 k / 2 * ξ ^ 2 ≤ symb k ξ ∧ symb k ξ ≤ symb k 0 := by
  refine ⟨?_, symb_le_zero hk ξ⟩
  have h1 : symb k 0 - moment2 k / 2 * ξ ^ 2 =
      ∫ u, (ptFun k u - ξ ^ 2 / 2 * (u ^ 2 * ptFun k u)) := by
    rw [integral_sub (integrable_ptFun hk) ((integrable_sq_mul_ptFun hk).const_mul _),
      integral_const_mul, integral_ptFun hk, moment2]
    ring
  rw [h1, ← integral_ptFun_cos hk ξ]
  refine integral_mono ((integrable_ptFun hk).sub ((integrable_sq_mul_ptFun hk).const_mul _))
    (integrable_ptFun_cos hk ξ) fun u => ?_
  have h2 := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := ξ * u))
    (ptFun_pos k u).le
  calc ptFun k u - ξ ^ 2 / 2 * (u ^ 2 * ptFun k u) = ptFun k u * (1 - (ξ * u) ^ 2 / 2) := by ring
    _ ≤ _ := h2

/-! ### Bounded integrable functions -/

/-- `F` is measurable, bounded and integrable on the line. -/
structure Nice (F : ℝ → ℝ) : Prop where
  meas : Measurable F
  bdd : ∃ C, ∀ t, |F t| ≤ C
  int : Integrable F

namespace Nice

variable {F G : ℝ → ℝ}

/-- A continuous function cut off outside of `(0, L]`. -/
lemma indicator {f : ℝ → ℝ} (hf : Continuous f) (L : ℝ) : Nice ((Ioc 0 L).indicator f) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨hf.measurable.indicator measurableSet_Ioc, ⟨max C 0, fun t => ?_⟩, ?_⟩
  · by_cases ht : t ∈ Ioc 0 L
    · rw [indicator_of_mem ht]
      exact (hC t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
    · rw [indicator_of_notMem ht, abs_zero]; exact le_max_right _ _
  · exact (integrable_indicator_iff measurableSet_Ioc).2
      ((hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self)

lemma shift (hF : Nice F) (u : ℝ) : Nice fun t => F (t + u) :=
  ⟨hF.meas.comp (measurable_id.add_const u), hF.bdd.imp fun _ h _ => h _, hF.int.comp_add_right u⟩

lemma sub (hF : Nice F) (hG : Nice G) : Nice fun t => F t - G t := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := hG.bdd
  exact ⟨hF.meas.sub hG.meas, ⟨C + D, fun t => (abs_sub _ _).trans (add_le_add (hC t) (hD t))⟩,
    hF.int.sub hG.int⟩

lemma mul (hF : Nice F) (hG : Nice G) : Nice fun t => F t * G t := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := hG.bdd
  refine ⟨hF.meas.mul hG.meas, ⟨C * D, fun t => ?_⟩,
    hF.int.mul_bdd hG.meas.aestronglyMeasurable (.of_forall hD)⟩
  rw [abs_mul]
  exact mul_le_mul (hC t) (hD t) (abs_nonneg _) ((abs_nonneg _).trans (hC t))

lemma sq (hF : Nice F) : Nice fun t => F t ^ 2 := by
  simpa only [pow_two] using hF.mul hF

lemma memLp (hF : Nice F) : MemLp F 2 :=
  (memLp_two_iff_integrable_sq hF.meas.aestronglyMeasurable).2 hF.sq.int

/-- `(t, r) ↦ F(t + c r)` is integrable on the product with a finite measure. -/
lemma integrable_prod (hF : Nice F) (c : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun p : ℝ × ℝ => F (p.1 + c * p.2)) (volume.prod ν) := by
  have hm : Measurable fun p : ℝ × ℝ => F (p.1 + c * p.2) :=
    hF.meas.comp (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + c * p.2)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨.of_forall fun r => hF.int.comp_add_right (c * r), ?_⟩
  have h1 : ∀ r, ∫ t, ‖F (t + c * r)‖ = ∫ t, ‖F t‖ := fun r =>
    integral_add_right_eq_self (fun t => ‖F t‖) (c * r)
  simp only [h1]
  exact integrable_const _

end Nice

/-! ### Shifts -/

/-- `S(u) = ∫ (F(t+u) - F(t))² dt`. -/
noncomputable def shiftSq (F : ℝ → ℝ) (u : ℝ) : ℝ := ∫ t, (F (t + u) - F t) ^ 2

section

variable {F G : ℝ → ℝ} {L : ℝ}

lemma shiftSq_nonneg (F : ℝ → ℝ) (u : ℝ) : 0 ≤ shiftSq F u := integral_nonneg fun _ => sq_nonneg _

/-- `S(-u) = S(u)`. -/
lemma shiftSq_neg (F : ℝ → ℝ) (u : ℝ) : shiftSq F (-u) = shiftSq F u := by
  rw [shiftSq, ← integral_add_right_eq_self _ u, shiftSq]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [add_neg_cancel_right]
  ring

lemma shiftSq_abs (F : ℝ → ℝ) (u : ℝ) : shiftSq F |u| = shiftSq F u := by
  rcases abs_choice u with h | h <;> rw [h]
  exact shiftSq_neg F u

lemma shiftSq_eq (hF : Nice F) (u : ℝ) :
    shiftSq F u = 2 * (∫ t, F t ^ 2) - 2 * ∫ t, F (t + u) * F t := by
  have h1 : ∀ t, (F (t + u) - F t) ^ 2 = F (t + u) ^ 2 + F t ^ 2 - 2 * (F (t + u) * F t) :=
    fun t => by ring
  rw [shiftSq]
  simp_rw [h1]
  rw [integral_sub ((hF.shift u).sq.int.fun_add hF.sq.int) (((hF.shift u).mul hF).int.const_mul 2),
    integral_add (hF.shift u).sq.int hF.sq.int, integral_const_mul,
    integral_add_right_eq_self (fun t => F t ^ 2) u]
  ring

lemma integrable_prod_corr (hk : 0 < k) (hF : Nice F) :
    Integrable (fun p : ℝ × ℝ => ptFun k p.2 * (F (p.1 + p.2) * F p.1)) (volume.prod volume) := by
  obtain ⟨C, hC⟩ := hF.bdd
  refine ((hF.int.mul_prod (integrable_ptFun hk)).bdd_mul (c := C)
    (f := fun p : ℝ × ℝ => F (p.1 + p.2))
    (hF.meas.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
    (.of_forall fun p => hC _)).congr (.of_forall fun p => ?_)
  simp only
  ring

lemma integrable_ptFun_mul_corr (hk : 0 < k) (hF : Nice F) :
    Integrable fun u => ptFun k u * ∫ t, F (t + u) * F t := by
  refine (integrable_prod_corr hk hF).integral_prod_right.congr (.of_forall fun u => ?_)
  simp only
  rw [integral_const_mul]

lemma integrable_ptFun_mul_shiftSq (hk : 0 < k) (hF : Nice F) :
    Integrable fun u => ptFun k u * shiftSq F u := by
  refine (((integrable_ptFun hk).mul_const (2 * ∫ t, F t ^ 2)).sub
    ((integrable_ptFun_mul_corr hk hF).const_mul 2)).congr (.of_forall fun u => ?_)
  simp only [Pi.sub_apply, shiftSq_eq hF]
  ring

/-- `½ ∫ K(u) S(u) du`, the difference between `σ̂(0) ‖F‖²` and the form of the kernel. -/
noncomputable def defect (k : ℝ) (F : ℝ → ℝ) : ℝ := (∫ u, ptFun k u * shiftSq F u) / 2

lemma defect_nonneg (k : ℝ) (F : ℝ → ℝ) : 0 ≤ defect k F :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (ptFun_pos _ _).le (shiftSq_nonneg _ _))
    zero_le_two

/-- **The form of the kernel through the shifts**:
`⟨F, K ∗ F⟩ = σ̂(0) ‖F‖² - ½ ∫ K(u) ‖F(· + u) - F‖² du`. -/
theorem qform_eq (hk : 0 < k) (hF : Nice F) :
    qform volume (ptKer k) F = symb k 0 * (∫ t, F t ^ 2) - defect k F := by
  have h1 : ∀ t, ∫ s, ptKer k t s * F s = ∫ u, ptFun k u * F (t + u) := fun t => by
    rw [← integral_add_left_eq_self (fun s => ptKer k t s * F s) t]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only
    rw [ptKer_eq_ptFun, show t - (t + u) = -u by ring, ptFun_neg]
  have h2 : ∀ t, (∫ u, ptFun k u * F (t + u)) * F t = ∫ u, ptFun k u * (F (t + u) * F t) :=
    fun t => by
      rw [← integral_mul_const]
      exact integral_congr_ae (.of_forall fun u => by simp only; ring)
  have h3 : qform volume (ptKer k) F = ∫ u, ptFun k u * ∫ t, F (t + u) * F t := by
    rw [qform]
    simp_rw [h1, h2]
    rw [integral_integral_swap (f := fun t u => ptFun k u * (F (t + u) * F t))
      (integrable_prod_corr hk hF)]
    exact integral_congr_ae (.of_forall fun u => by simp only; rw [integral_const_mul])
  have h4 : ∫ u, ptFun k u * shiftSq F u =
      symb k 0 * (2 * ∫ t, F t ^ 2) - 2 * ∫ u, ptFun k u * ∫ t, F (t + u) * F t := by
    rw [← integral_ptFun hk, ← integral_mul_const (2 * ∫ t, F t ^ 2) (ptFun k),
      ← integral_const_mul 2 fun u => ptFun k u * ∫ t, F (t + u) * F t,
      ← integral_sub ((integrable_ptFun hk).mul_const _)
        ((integrable_ptFun_mul_corr hk hF).const_mul 2)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [shiftSq_eq hF]
    ring
  rw [h3, defect, h4]
  ring

/-! ### The bound from above -/

/-- Cauchy's inequality on `(0, u]`. -/
lemma sq_setIntegral_le {g : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (h1 : IntegrableOn g (Ioc 0 u))
    (h2 : IntegrableOn (fun r => g r ^ 2) (Ioc 0 u)) :
    (∫ r in Ioc 0 u, g r) ^ 2 ≤ u * ∫ r in Ioc 0 u, g r ^ 2 := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  set I := ∫ r in Ioc 0 u, g r with hI
  have h3 : ∫ r in Ioc 0 u, (u * g r - I) ^ 2 =
      u * (u * (∫ r in Ioc 0 u, g r ^ 2) - I ^ 2) := by
    have h4 : ∀ r, (u * g r - I) ^ 2 = u ^ 2 * g r ^ 2 - 2 * u * I * g r + I ^ 2 := fun r => by
      ring
    simp_rw [h4]
    rw [integral_add (Integrable.sub' (h2.const_mul _) (h1.const_mul _)) (integrable_const _),
      integral_sub (h2.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul, ← hI,
      setIntegral_const, Real.volume_real_Ioc_of_le hu.le, smul_eq_mul]
    ring
  have h5 : 0 ≤ u * (u * (∫ r in Ioc 0 u, g r ^ 2) - I ^ 2) := by
    rw [← h3]; exact integral_nonneg fun _ => sq_nonneg _
  linarith [nonneg_of_mul_nonneg_right h5 hu]

/-- Cauchy's inequality for an integral with a parameter, and the order of integration. -/
lemma integral_sq_setIntegral_le {H : ℝ → ℝ → ℝ} {u C : ℝ} (hu : 0 ≤ u)
    (hm : Measurable (uncurry H)) (hb : ∀ t r, |H t r| ≤ C)
    (hi : Integrable (fun p : ℝ × ℝ => H p.1 p.2 ^ 2) (volume.prod (volume.restrict (Ioc 0 u)))) :
    ∫ t, (∫ r in Ioc 0 u, H t r) ^ 2 ≤ u * ∫ r in Ioc 0 u, ∫ t, H t r ^ 2 := by
  rw [← integral_integral_swap (f := fun t r => H t r ^ 2) hi, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hi.integral_prod_left.const_mul u) (.of_forall fun t => ?_)
  have h1 : Measurable (H t) := hm.comp (measurable_const.prodMk measurable_id)
  refine sq_setIntegral_le hu (Measure.integrableOn_of_bounded (M := C) (by simp)
    h1.aestronglyMeasurable (.of_forall fun r => hb t r)) (Measure.integrableOn_of_bounded
    (M := C ^ 2) (by simp) (h1.pow_const 2).aestronglyMeasurable (.of_forall fun r => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb t r) 2

/-- **`‖F(· + u) - F‖ ≤ |u| ‖G‖` if `G` is the derivative of `F`**, in the sense that `F` is the
integral of `G`. -/
theorem shiftSq_le (hG : Nice G) (h : ∀ s t, F t - F s = ∫ r in s..t, G r) (u : ℝ) :
    shiftSq F u ≤ u ^ 2 * ∫ t, G t ^ 2 := by
  rw [← shiftSq_abs, ← sq_abs]
  have hu := abs_nonneg u
  generalize |u| = u at hu
  obtain ⟨C, hC⟩ := hG.bdd
  have h1 : ∀ t, F (t + u) - F t = ∫ r in Ioc 0 u, G (t + r) := fun t => by
    rw [h t, ← intervalIntegral.integral_of_le hu, intervalIntegral.integral_comp_add_left,
      add_zero]
  rw [shiftSq]
  simp_rw [h1]
  refine (integral_sq_setIntegral_le hu (H := fun t r => G (t + r))
    (hG.meas.comp (measurable_fst.add measurable_snd)) (fun t r => hC _) ?_).trans (le_of_eq ?_)
  · simpa only [one_mul] using hG.sq.integrable_prod 1 (volume.restrict (Ioc 0 u))
  · have h2 : ∀ r, ∫ t, G (t + r) ^ 2 = ∫ t, G t ^ 2 := fun r =>
      integral_add_right_eq_self (fun t => G t ^ 2) r
    simp_rw [h2]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hu, smul_eq_mul]
    ring

/-- The form of the kernel at a function with a square-integrable derivative. -/
theorem qform_ge (hk : 0 < k) (hF : Nice F) {D : ℝ} (hD : ∀ u, shiftSq F u ≤ u ^ 2 * D) :
    symb k 0 * (∫ t, F t ^ 2) - moment2 k / 2 * D ≤ qform volume (ptKer k) F := by
  rw [qform_eq hk hF, defect]
  have h1 : ∫ u, ptFun k u * shiftSq F u ≤ ∫ u, u ^ 2 * ptFun k u * D := by
    refine integral_mono (integrable_ptFun_mul_shiftSq hk hF)
      ((integrable_sq_mul_ptFun hk).mul_const D) fun u => ?_
    calc ptFun k u * shiftSq F u ≤ ptFun k u * (u ^ 2 * D) :=
          mul_le_mul_of_nonneg_left (hD u) (ptFun_pos _ _).le
      _ = _ := by ring
  rw [integral_mul_const, ← moment2] at h1
  linarith

/-! ### The triangle inequality -/

/-- The triangle inequality in `L²`, in terms of integrals. -/
lemma sqrt_integral_add_le {μ : Measure ℝ} {g h : ℝ → ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    √(∫ t, (g t + h t) ^ 2 ∂μ) ≤ √(∫ t, g t ^ 2 ∂μ) + √(∫ t, h t ^ 2 ∂μ) := by
  have e : ∀ {u : ℝ → ℝ} (hu : MemLp u 2 μ), √(∫ t, u t ^ 2 ∂μ) = ‖hu.toLp u‖ := fun hu => by
    rw [← norm_sq_toLp hu, Real.sqrt_sq (norm_nonneg _)]
  have h1 := norm_add_le (hg.toLp g) (hh.toLp h)
  rw [← MemLp.toLp_add, ← e, ← e, ← e] at h1
  exact h1

/-- `√S(u+v) ≤ √S(u) + √S(v)`. -/
lemma sqrt_shiftSq_add (hF : Nice F) (u v : ℝ) :
    √(shiftSq F (u + v)) ≤ √(shiftSq F u) + √(shiftSq F v) := by
  have h1 := sqrt_integral_add_le ((hF.shift (v + u)).sub (hF.shift v)).memLp
    ((hF.shift v).sub hF).memLp
  have h2 : ∫ t, (F (t + (v + u)) - F (t + v)) ^ 2 = shiftSq F u := by
    rw [shiftSq, ← integral_add_right_eq_self (fun t => (F (t + u) - F t) ^ 2) v]
    simp only [add_assoc]
  rw [h2] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [shiftSq]
  congr 2
  funext t
  rw [add_comm u v]
  ring

/-- `√S(m u) ≤ m √S(u)`. -/
lemma sqrt_shiftSq_nat_mul (hF : Nice F) (m : ℕ) (u : ℝ) :
    √(shiftSq F (m * u)) ≤ m * √(shiftSq F u) := by
  induction m with
  | zero => simp [shiftSq]
  | succ m ih =>
    have h1 := sqrt_shiftSq_add hF (m * u) u
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    linarith

end

end ScopedMemory
