/-
"Shadow Tokens: Mathematical Proofs", Section 9, the second row of the table of errors: the
accumulator for a smooth shadow, with the values at the midpoints of the intervals.

If the shadow `g` is of class `C²` on `[ε, Y]` and `h_j = g((y_{j-1} + y_j)/2)`, the accumulator
`∑_j h_j ∫_{y_{j-1}}^{y_j} v(y) y^{k-2} dy` differs from `⟨g, v⟩` by at most `C δ²`, where `δ` is
the largest length of an interval. The paper states this bound in the table and does not prove it.
On an interval with the midpoint `m`, Taylor's formula gives `g(z) - g(m) = (z - m) g'(m) + O(δ²)`,
and `∫ (z - m) dz = 0`; since `v(z) z^{k-2}` is Lipschitz, the linear term contributes `O(δ²)` times
the length of the interval as well.
-/
import EichlerKernel.Thresholds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import ShadowTokens.Accumulate

namespace ShadowTokens

open MeasureTheory Set Filter Topology EichlerKernel
open RecencyOperator (phi)

variable {k ε Y : ℝ} {d N : ℕ}

/-- The midpoint rule on one interval `[p, q]` with the midpoint `m`, for a Lipschitz weight `w`. -/
lemma norm_integral_midpoint_le {w : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    {D : EuclideanSpace ℝ (Fin d)} {p q W K M B δ : ℝ} (hpq : p ≤ q) (hδ : q - p ≤ δ)
    (hw : ContinuousOn w (Icc p q)) (hG : ContinuousOn G (Icc p q))
    (hW : ∀ z ∈ Icc p q, |w z| ≤ W) (hK : ∀ z ∈ Icc p q, |w z - w ((p + q) / 2)| ≤
      K * |z - (p + q) / 2|) (hK0 : 0 ≤ K) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Icc p q, ‖G z - G ((p + q) / 2) - (z - (p + q) / 2) • D‖ ≤
      M * |z - (p + q) / 2| ^ 2) (hB : ‖D‖ ≤ B) :
    ‖∫ z in p..q, w z • (G z - G ((p + q) / 2))‖ ≤ (W * M + K * B) * δ ^ 2 * (q - p) := by
  set m := (p + q) / 2 with hm
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW p ⟨le_rfl, hpq⟩)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have e0 : ∫ z in p..q, ((z - m) * w m) • D = 0 := by
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id,
      intervalIntegral.integral_const, hm]
    rw [show (q ^ 2 - p ^ 2) / 2 - (q - p) • ((p + q) / 2) = 0 by rw [smul_eq_mul]; ring]
    simp
  have hu : uIcc p q = Icc p q := uIcc_of_le hpq
  have i1 : IntervalIntegrable (fun z => w z • (G z - G m)) volume p q :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact hw.smul (hG.sub continuousOn_const))
  have i2 : IntervalIntegrable (fun z => ((z - m) * w m) • D) volume p q :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← sub_zero (∫ z in p..q, w z • (G z - G m)), ← e0, ← intervalIntegral.integral_sub i1 i2,
    ← abs_of_nonneg (sub_nonneg.2 hpq)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz => ?_
  rw [uIoc_of_le hpq] at hz
  have hz' := Ioc_subset_Icc_self hz
  have hzm : |z - m| ≤ δ := abs_le.2 ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  have e1 : w z • (G z - G m) - ((z - m) * w m) • D =
      w z • (G z - G m - (z - m) • D) + ((w z - w m) * (z - m)) • D := by module
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul (hW z hz') ((hM z hz').trans (by gcongr)) (norm_nonneg _) hW0
  · calc |w z - w m| * |z - m| * ‖D‖ ≤ K * |z - m| * |z - m| * B := by
          have := hK z hz'; gcongr
      _ ≤ K * δ * δ * B := by
          have : 0 ≤ δ := (abs_nonneg _).trans hzm
          gcongr
      _ = K * B * δ ^ 2 := by ring

/-- Taylor's formula for `g ∈ C²` on `[ε, Y]`, with one bound for all points. -/
lemma exists_taylor_bound (hY : ε < Y) {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffOn ℝ 2 g (Icc ε Y)) :
    ∃ (g' : ℝ → EuclideanSpace ℝ (Fin d)) (M B : ℝ), 0 ≤ M ∧ (∀ m ∈ Icc ε Y, ‖g' m‖ ≤ B) ∧
      ∀ m ∈ Icc ε Y, ∀ z ∈ Icc ε Y, ‖g z - g m - (z - m) • g' m‖ ≤ M * |z - m| ^ 2 := by
  have hu := uniqueDiffOn_Icc hY
  have h1 : ContDiffOn ℝ 1 (derivWithin g (Icc ε Y)) (Icc ε Y) :=
    hg.derivWithin hu (by norm_num)
  obtain ⟨M, hM⟩ := h1.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h1.continuousOn
  refine ⟨derivWithin g (Icc ε Y), M, B, M.2, hB, fun m hm z hz => ?_⟩
  have hd : ∀ x ∈ Icc ε Y, HasDerivWithinAt g (derivWithin g (Icc ε Y) x) (Icc ε Y) x :=
    fun x hx => (hg.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hs : uIcc m z ⊆ Icc ε Y := uIcc_subset_Icc hm hz
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun x => g x - (x - m) • derivWithin g (Icc ε Y) m)
    (f' := fun x => derivWithin g (Icc ε Y) x - (1 : ℝ) • derivWithin g (Icc ε Y) m)
    (C := M * |z - m|) (s := uIcc m z) (x := m) (y := z)
    (fun x hx => ((hd x (hs hx)).mono hs).sub
      (((hasDerivWithinAt_id x _).sub_const m).smul_const _)) (fun x hx => ?_)
    (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  · rw [Real.norm_eq_abs, mul_assoc, ← sq] at h2
    refine le_of_eq_of_le ?_ h2
    congr 1
    rw [sub_self, zero_smul, sub_zero]; abel
  · rw [one_smul]
    refine (hM.norm_sub_le (hs hx) hm).trans ?_
    gcongr
    rw [Real.norm_eq_abs]
    rcases le_total m z with h | h
    · rw [uIcc_of_le h] at hx
      rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]
      linarith [hx.2]
    · rw [uIcc_of_ge h] at hx
      rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]
      linarith [hx.1]

/-- A product of two Lipschitz functions on `[ε, Y]` is Lipschitz. -/
lemma exists_lipschitz_mul {u v : ℝ → ℝ}
    (hu : ∃ K, ∀ z ∈ Icc ε Y, ∀ w ∈ Icc ε Y, |u z - u w| ≤ K * |z - w|)
    (hv : ∃ K, ∀ z ∈ Icc ε Y, ∀ w ∈ Icc ε Y, |v z - v w| ≤ K * |z - w|)
    (hu' : ContinuousOn u (Icc ε Y)) (hv' : ContinuousOn v (Icc ε Y)) :
    ∃ K, ∀ z ∈ Icc ε Y, ∀ w ∈ Icc ε Y, |u z * v z - u w * v w| ≤ K * |z - w| := by
  obtain ⟨K, hK⟩ := hu
  obtain ⟨K', hK'⟩ := hv
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hv'
  refine ⟨A * K' + K * B, fun z hz w hw => ?_⟩
  rw [show u z * v z - u w * v w = u z * (v z - v w) + (u z - u w) * v w by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  have h1 := hA z hz
  have h2 := hB w hw
  rw [Real.norm_eq_abs] at h1 h2
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul h1 (hK' z hz w hw) (abs_nonneg _) ((abs_nonneg _).trans h1)
  · rw [mul_right_comm]
    exact mul_le_mul (hK z hz w hw) h2 (abs_nonneg _) ((abs_nonneg _).trans (hK z hz w hw))

/-- A function of class `C¹` on `[ε, Y]` is Lipschitz. -/
lemma exists_lipschitz_of_contDiffOn {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Icc ε Y)) :
    ∃ K, ∀ z ∈ Icc ε Y, ∀ w ∈ Icc ε Y, |v z - v w| ≤ K * |z - w| := by
  obtain ⟨K, hK⟩ := hv.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact ⟨K, fun z hz w hw => hK.norm_sub_le hz hw⟩

lemma contDiffOn_rpow_one (hε : 0 < ε) (r : ℝ) : ContDiffOn ℝ 1 (fun y : ℝ => y ^ r) (Icc ε Y) :=
  fun _ hy => (contDiffAt_id.rpow_const_of_ne (hε.trans_le hy.1).ne').contDiffWithinAt

/-- **Section 9, the accumulator for a smooth shadow with midpoint values.** Let `v` be Lipschitz on
`[ε, Y]` and `g ∈ C²([ε, Y]; ℝ^d)`. There is a constant `C` such that for every partition
`ε = y_0 ≤ y_1 ≤ ⋯ ≤ y_N = Y` with intervals of length at most `δ` the accumulator with
`h_j = g((y_{j-1} + y_j)/2)` differs from `⟨g, v⟩` by at most `C δ²`. -/
theorem accumulation_midpoint (hε : 0 < ε) (hY : ε < Y) {v : ℝ → ℝ}
    (hv : ∃ K, ∀ z ∈ Icc ε Y, ∀ w ∈ Icc ε Y, |v z - v w| ≤ K * |z - w|)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : ContDiffOn ℝ 2 g (Icc ε Y)) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsPartition ε Y N y → y 0 = ε → y N = Y →
      (∀ j < N, y (j + 1) - y j ≤ δ) →
      ‖accumulator k v y (fun j : Fin N => g ((y j + y (j + 1)) / 2)) - coeff k ε Y v g‖ ≤
        C * δ ^ 2 := by
  obtain ⟨K1, hK1⟩ := hv
  have hvc : ContinuousOn v (Icc ε Y) := by
    have : LipschitzOnWith (Real.toNNReal K1) v (Icc ε Y) :=
      LipschitzOnWith.of_dist_le_mul fun z hz w hw => by
        rw [Real.dist_eq, Real.dist_eq]
        exact (hK1 z hz w hw).trans (by gcongr; exact Real.le_coe_toNNReal K1)
    exact this.continuousOn
  have hp := contDiffOn_rpow_one (Y := Y) hε (k - 2)
  set w : ℝ → ℝ := fun z => v z * z ^ (k - 2) with hw
  have hwc : ContinuousOn w (Icc ε Y) := hvc.mul hp.continuousOn
  obtain ⟨K, hK⟩ := exists_lipschitz_mul ⟨K1, hK1⟩ (exists_lipschitz_of_contDiffOn hp) hvc
    hp.continuousOn
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hwc
  obtain ⟨g', M, B, hM0, hB, hM⟩ := exists_taylor_bound hY hg
  have hK0 : 0 ≤ K := by
    have h1 := (abs_nonneg _).trans (hK Y ⟨hY.le, le_rfl⟩ ε ⟨le_rfl, hY.le⟩)
    exact nonneg_of_mul_nonneg_left h1 (abs_pos.2 (sub_ne_zero.2 hY.ne'))
  refine ⟨(W * M + K * B) * (Y - ε), fun N y δ hy h0 hN hδ => ?_⟩
  have hsub : ∀ j < N, Icc (y j) (y (j + 1)) ⊆ Icc ε Y := fun j hj =>
    Icc_subset_Icc (hy.mem ⟨j, hj⟩).1 (hy.mem ⟨j, hj⟩).2.2
  have hint : ∀ j < N, IntervalIntegrable (fun z => w z • g z) volume (y j) (y (j + 1)) :=
    fun j hj => ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (hy.mono j hj)]
      exact (hwc.smul hg.continuousOn).mono (hsub j hj))
  have h1 : coeff k ε Y v g = ∑ j : Fin N, ∫ z in y j..y (j + 1), w z • g z := by
    rw [coeff, ← h0, ← hN, ← intervalIntegral.sum_integral_adjacent_intervals hint,
      Finset.sum_range]
  rw [h1, accumulator, ← Finset.sum_sub_distrib]
  have h2 : ∀ j : Fin N, ‖mass k v y j • g ((y j + y (j + 1)) / 2) -
      ∫ z in y j..y (j + 1), w z • g z‖ ≤ (W * M + K * B) * δ ^ 2 * (y (j + 1) - y j) := by
    intro j
    have hj := hy.mono j j.2
    have hm : (y j + y (j + 1)) / 2 ∈ Icc (y j) (y (j + 1)) := ⟨by linarith, by linarith⟩
    have hs := hsub j j.2
    have i1 : IntervalIntegrable (fun z => w z • g ((y j + y (j + 1)) / 2)) volume
        (y j) (y (j + 1)) := ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hj]; exact (hwc.mono hs).smul continuousOn_const)
    rw [mass, ← intervalIntegral.integral_smul_const, norm_sub_rev,
      ← intervalIntegral.integral_sub (hint j j.2) i1]
    simp_rw [← smul_sub]
    exact norm_integral_midpoint_le hj (hδ j j.2) (hwc.mono hs) (hg.continuousOn.mono hs)
      (fun z hz => hW z (hs hz)) (fun z hz => hK z (hs hz) _ (hs hm)) hK0 hM0
      (fun z hz => hM _ (hs hm) z (hs hz)) (hB _ (hs hm))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h2 j).trans (le_of_eq ?_))
  rw [← Finset.mul_sum, ← Finset.sum_range fun j => y (j + 1) - y j, Finset.sum_range_sub, h0, hN]
  ring

/-- `v_n` is Lipschitz on `[ε, Y]`. -/
lemma lipschitz_phi (hε : 0 < ε) (n : ℕ) :
    ∃ K, ∀ z ∈ Icc ε Y, ∀ w ∈ Icc ε Y, |phi k ε Y n z - phi k ε Y n w| ≤ K * |z - w| := by
  refine exists_lipschitz_of_contDiffOn ((contDiffOn_rpow_one hε _).mul ?_)
  have h1 : ContDiffOn ℝ 1 (fun y : ℝ => Real.log (y / ε)) (Icc ε Y) := fun y hy =>
    ((contDiffAt_id.div_const ε).log (by
      have := hε.trans_le hy.1; simp only [id]; positivity)).contDiffWithinAt
  have h2 : ContDiff ℝ 1
      (RecencyOperator.nmode (RecencyOperator.shift k) (Real.log (Y / ε)) n) := by
    refine ContDiff.div_const ?_ _
    cases n <;> simp only [RecencyOperator.mode] <;> fun_prop
  exact h2.comp_contDiffOn h1

/-- `ψ_n` is Lipschitz on `[ε, Y]`. -/
lemma lipschitz_psiY (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (n : ℕ) :
    ∃ K, ∀ z ∈ Icc ε Y, ∀ w ∈ Icc ε Y, |psiY k ε Y n z - psiY k ε Y n w| ≤ K * |z - w| := by
  have hab := Real.log_lt_log hε hY
  have hl : ContDiffOn ℝ 1 Real.log (Icc ε Y) := fun y hy =>
    (Real.contDiffAt_log.2 (hε.trans_le hy.1).ne').contDiffWithinAt
  have hlc : ContinuousOn Real.log (Icc ε Y) := hl.continuousOn
  have hψ := continuous_psiFun (k := k) (α := 0) hab n
  refine exists_lipschitz_mul (exists_lipschitz_of_contDiffOn (contDiffOn_rpow_one hε _)) ?_
    (contDiffOn_rpow_one hε _).continuousOn (hψ.comp_continuousOn hlc)
  obtain ⟨K, hK⟩ := exists_lipschitz_of_contDiffOn hl
  set a := Real.log ε
  set b := Real.log Y
  have hσ := sigma_pos hk hab 0 n
  set A := ∫ s in Ioc a b, |psiFun k 0 a b n s| with hA
  have hi : IntegrableOn (fun s => |psiFun k 0 a b n s|) (Ioc a b) :=
    (hψ.abs.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have key : ∀ t t' : ℝ, |psiFun k 0 a b n t - psiFun k 0 a b n t'| ≤
      (sigma k 0 a b n)⁻¹ * (k / 2 * 2 ^ (-k) * A) * |t - t'| := fun t t' => by
    have hker : ∀ r, IntegrableOn (fun s => aKer k 0 r s * psiFun k 0 a b n s) (Ioc a b) :=
      fun r => (Continuous.continuousOn (by
        have := (continuous_aKer k 0).comp (Continuous.prodMk_right r)
        exact this.mul hψ)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h1 : sigma k 0 a b n * (psiFun k 0 a b n t - psiFun k 0 a b n t') =
        ∫ s in Ioc a b, (aKer k 0 t s - aKer k 0 t' s) * psiFun k 0 a b n s := by
      rw [mul_sub, ← psiFun_eq hk hab n t, ← psiFun_eq hk hab n t',
        ← integral_sub (hker t) (hker t')]
      simp_rw [sub_mul]
    have h2 : |sigma k 0 a b n * (psiFun k 0 a b n t - psiFun k 0 a b n t')| ≤
        k / 2 * 2 ^ (-k) * |t - t'| * A := by
      rw [h1, hA, ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun s => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, aKer_zero, aKer_zero]
      gcongr
      simpa [ptKer_eq_ptFun] using ptFun_lipschitz hk (t - s) (t' - s)
    rw [abs_mul, abs_of_pos hσ] at h2
    rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hσ]
    linarith
  refine ⟨(sigma k 0 a b n)⁻¹ * (k / 2 * 2 ^ (-k) * A) * K, fun z hz w hw => (key _ _).trans ?_⟩
  rw [mul_assoc _ K]
  exact mul_le_mul_of_nonneg_left (hK z hz w hw) (by positivity)

/-- **Section 9**, the case of the paper: the accumulators `ĉ_n` for `v_n`, with any real `k`, and
for `ψ_n`, with `k > 0`. The constant `C_n` depends on `n`, `g`, `k`, `ε` and `Y`. -/
theorem accumulation_midpoint_modes (hε : 0 < ε) (hY : ε < Y)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : ContDiffOn ℝ 2 g (Icc ε Y)) (n : ℕ) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsPartition ε Y N y → y 0 = ε → y N = Y →
      (∀ j < N, y (j + 1) - y j ≤ δ) →
      ‖accumulator k (phi k ε Y n) y (fun j : Fin N => g ((y j + y (j + 1)) / 2)) -
        coeff k ε Y (phi k ε Y n) g‖ ≤ C * δ ^ 2 ∧
      (0 < k → ‖accumulator k (psiY k ε Y n) y (fun j : Fin N => g ((y j + y (j + 1)) / 2)) -
        coeff k ε Y (psiY k ε Y n) g‖ ≤ C * δ ^ 2) := by
  obtain ⟨C1, h1⟩ := accumulation_midpoint (k := k) hε hY (lipschitz_phi hε n) hg
  by_cases hk : 0 < k
  · obtain ⟨C2, h2⟩ := accumulation_midpoint (k := k) hε hY (lipschitz_psiY hk hε hY n) hg
    refine ⟨max C1 C2, fun N y δ a b c e => ⟨(h1 N y δ a b c e).trans ?_, fun _ =>
      (h2 N y δ a b c e).trans ?_⟩⟩ <;> gcongr
    exacts [le_max_left _ _, le_max_right _ _]
  · exact ⟨C1, fun N y δ a b c e => ⟨h1 N y δ a b c e, fun h => absurd h hk⟩⟩

end ShadowTokens
