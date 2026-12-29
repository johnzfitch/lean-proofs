/-
"Research Note: The Transformer as Harmonic Completion Solver", Section 3.2: if a function `u` of
`y` alone satisfies `L_k u = 0` on an interval, then `max |u|` occurs at an endpoint.

The note applies this to the activations, which are vectors, so `u` has values in a real normed
space here. The proof does not use the general maximum principle: `L_k u = -y^{2-k} (y^k u')'`, so
`L_k u = 0` says that `y^k u'` is a constant vector `c`, and `u(y) = u(ε) + W(y) c` with
`W(y) = ∫_ε^y s^{-k} ds`. Hence `u(y)` lies on the segment from `u(ε)` to `u(Y)`, for every real
`k`.

Which endpoint carries the maximum is not determined by the equation: `W` and `W(Y) - W` are both
solutions.
-/
import RecencyOperator.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace HarmonicCompletion

open Set RecencyOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operator `L_k u = -y^{2-k} (y^k u')'` for functions with values in a normed space. As for
`RecencyOperator.recencyOp`, the argument is the derivative `u'`. -/
noncomputable def recencyOpV (k : ℝ) (u' : ℝ → E) (y : ℝ) : E :=
  -y ^ (2 - k) • deriv (fun z => z ^ k • u' z) y

/-- For real-valued functions this is the operator `L_k` of the library `RecencyOperator`. -/
theorem recencyOpV_eq (k : ℝ) (u' : ℝ → ℝ) (y : ℝ) : recencyOpV k u' y = recencyOp k u' y := by
  simp [recencyOpV, recencyOp]

/-- `L_k u = 0` at `y > 0` says that `(y^k u')' = 0` there. -/
theorem recencyOpV_eq_zero_iff {k y : ℝ} (hy : 0 < y) (u' : ℝ → E) :
    recencyOpV k u' y = 0 ↔ deriv (fun z => z ^ k • u' z) y = 0 := by
  rw [recencyOpV, smul_eq_zero, neg_eq_zero]
  simp [(Real.rpow_pos_of_pos hy (2 - k)).ne']

/-- `u` is continuous on `[ε, Y]`, twice differentiable inside, and `L_k u = 0` inside. -/
structure IsRecencyHarmonic (k ε Y : ℝ) (u u' : ℝ → E) : Prop where
  cont : ContinuousOn u (Icc ε Y)
  deriv : ∀ y ∈ Ioo ε Y, HasDerivAt u (u' y) y
  diff : ∀ y ∈ Ioo ε Y, DifferentiableAt ℝ u' y
  eq_zero : ∀ y ∈ Ioo ε Y, recencyOpV k u' y = 0

/-- The solution `W(y) = ∫_ε^y s^{-k} ds` of `L_k W = 0`. -/
noncomputable def wFun (k ε y : ℝ) : ℝ := ∫ s in ε..y, s ^ (-k)

variable {k ε Y : ℝ}

lemma continuousOn_rpow_neg (k : ℝ) : ContinuousOn (fun s : ℝ => s ^ (-k)) (Ioi 0) :=
  ContinuousOn.rpow_const continuousOn_id fun _ hs => .inl (ne_of_gt hs)

lemma hasDerivAt_wFun (hε : 0 < ε) {y : ℝ} (hy : 0 < y) : HasDerivAt (wFun k ε) (y ^ (-k)) y := by
  have h1 : ContinuousOn (fun s : ℝ => s ^ (-k)) (Ioi 0) := continuousOn_rpow_neg k
  refine intervalIntegral.integral_hasDerivAt_right
    ((h1.mono fun s hs => (lt_min hε hy).trans_le hs.1).intervalIntegrable) ?_
    (h1.continuousAt (Ioi_mem_nhds hy))
  exact h1.stronglyMeasurableAtFilter isOpen_Ioi _ hy

lemma wFun_zero (k ε : ℝ) : wFun k ε ε = 0 := by simp [wFun]

lemma wFun_strictMonoOn (k : ℝ) (hε : 0 < ε) : StrictMonoOn (wFun k ε) (Ici ε) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici ε)
    (fun y hy => (hasDerivAt_wFun hε (hε.trans_le hy)).continuousAt.continuousWithinAt)
    fun y hy => ?_
  rw [interior_Ici] at hy
  rw [(hasDerivAt_wFun hε (hε.trans hy)).deriv]
  exact Real.rpow_pos_of_pos (hε.trans hy) _

/-- `θ(y) = W(y)/W(Y)`, the fraction of the way from `ε` to `Y`. -/
noncomputable def frac (k ε Y y : ℝ) : ℝ := wFun k ε y / wFun k ε Y

lemma frac_strictMonoOn (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    StrictMonoOn (frac k ε Y) (Icc ε Y) ∧ frac k ε Y ε = 0 ∧ frac k ε Y Y = 1 := by
  have h1 := wFun_strictMonoOn k hε
  have h2 : 0 < wFun k ε Y := by
    rw [← wFun_zero k ε]; exact h1 self_mem_Ici hY.le hY
  refine ⟨fun a ha b hb hab => div_lt_div_of_pos_right (h1 ha.1 hb.1 hab) h2, ?_, div_self h2.ne'⟩
  rw [frac, wFun_zero, zero_div]

/-- **The solutions of `L_k u = 0` run along a segment.** For every real `k` there is a function
`θ`, strictly increasing from `0` to `1` on `[ε, Y]` and the same for all `u`, with
`u(y) = (1 - θ(y)) u(ε) + θ(y) u(Y)`. -/
theorem harmonic_segment (hε : 0 < ε) (hY : ε < Y) {u u' : ℝ → E}
    (h : IsRecencyHarmonic k ε Y u u') {y : ℝ} (hy : y ∈ Icc ε Y) :
    u y = (1 - frac k ε Y y) • u ε + frac k ε Y y • u Y := by
  have h0 : ∀ z ∈ Ioo ε Y, 0 < z := fun z hz => hε.trans hz.1
  -- `z^k u'(z)` is constant
  have h1 : ∀ z ∈ Ioo ε Y, HasDerivAt (fun z => z ^ k • u' z) 0 z := fun z hz => by
    have h2 : DifferentiableAt ℝ (fun z => z ^ k • u' z) z :=
      (Real.differentiableAt_rpow_const_of_ne k (h0 z hz).ne').smul (h.diff z hz)
    have h3 := h2.hasDerivAt
    rwa [(recencyOpV_eq_zero_iff (h0 z hz) u').1 (h.eq_zero z hz)] at h3
  obtain ⟨c, hc⟩ : ∃ c : E, ∀ z ∈ Ioo ε Y, u' z = z ^ (-k) • c := by
    obtain ⟨m, hm⟩ := nonempty_Ioo.2 hY
    refine ⟨m ^ k • u' m, fun z hz => ?_⟩
    have h2 := (convex_Ioo ε Y).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun z => z ^ k • u' z)
      (fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt) (fun z hz => by
        rw [(h1 z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hz)]
        ext; simp) hz hm
    rw [← h2, smul_smul, ← Real.rpow_add (h0 z hz)]
    simp
  -- so `u - W c` is constant
  have h2 : ∀ z ∈ Ioo ε Y, HasDerivAt (fun z => u z - wFun k ε z • c) 0 z := fun z hz => by
    have h3 := (h.deriv z hz).sub ((hasDerivAt_wFun (k := k) hε (h0 z hz)).smul_const c)
    rwa [hc z hz, sub_self] at h3
  have hW : ContinuousOn (wFun k ε) (Icc ε Y) := fun z hz =>
    (hasDerivAt_wFun hε (hε.trans_le hz.1)).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => u z - wFun k ε z • c) (Icc ε Y) :=
    h.cont.sub (hW.smul continuousOn_const)
  obtain ⟨m, hm⟩ := nonempty_Ioo.2 hY
  have h3 : EqOn (fun z => u z - wFun k ε z • c) (fun _ => u m - wFun k ε m • c) (Icc ε Y) := by
    refine EqOn.of_subset_closure (s := Ioo ε Y) (fun z hz => ?_) hcont continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hY.ne])
    exact (convex_Ioo ε Y).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (h2 z hz).differentiableAt.differentiableWithinAt) (fun z hz => by
        rw [(h2 z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hz)]
        ext; simp) hz hm
  have h4 : ∀ z ∈ Icc ε Y, u z = u ε + wFun k ε z • c := fun z hz => by
    have h5 := (h3 hz).trans (h3 (left_mem_Icc.2 hY.le)).symm
    simp only [wFun_zero, zero_smul, sub_zero] at h5
    rw [← h5]; abel
  have h5 : wFun k ε Y ≠ 0 := by
    have := wFun_strictMonoOn k hε self_mem_Ici hY.le hY
    rw [wFun_zero] at this
    exact this.ne'
  rw [h4 y hy, h4 Y (right_mem_Icc.2 hY.le), smul_add, smul_smul, frac, div_mul_cancel₀ _ h5]
  module

/-- **Section 3.2, the maximum principle.** Let `u` be continuous on `[ε, Y]`, `0 < ε < Y`, and
`L_k u = 0` in between. Then `|u(y)| ≤ max(|u(ε)|, |u(Y)|)` on `[ε, Y]`. This holds for every real
`k` and for functions with values in any real normed space. -/
theorem harmonic_norm_le (hε : 0 < ε) (hY : ε < Y) {u u' : ℝ → E}
    (h : IsRecencyHarmonic k ε Y u u') {y : ℝ} (hy : y ∈ Icc ε Y) :
    ‖u y‖ ≤ max ‖u ε‖ ‖u Y‖ := by
  obtain ⟨h1, h2, h3⟩ := frac_strictMonoOn k hε hY
  have h4 : 0 ≤ frac k ε Y y := h2 ▸ h1.monotoneOn (left_mem_Icc.2 hY.le) hy hy.1
  have h5 : frac k ε Y y ≤ 1 := h3 ▸ h1.monotoneOn hy (right_mem_Icc.2 hY.le) hy.2
  rw [harmonic_segment hε hY h hy]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h4]
  nlinarith [le_max_left ‖u ε‖ ‖u Y‖, le_max_right ‖u ε‖ ‖u Y‖]

/-- **Section 3.2, the strict form.** In a strictly convex space, such as `ℝ^d`, `|u|` is smaller at
every interior point than at one of the endpoints, unless `u` is constant. -/
theorem harmonic_norm_lt [StrictConvexSpace ℝ E] (hε : 0 < ε) (hY : ε < Y) {u u' : ℝ → E}
    (h : IsRecencyHarmonic k ε Y u u') (hne : u ε ≠ u Y) {y : ℝ} (hy : y ∈ Ioo ε Y) :
    ‖u y‖ < max ‖u ε‖ ‖u Y‖ := by
  obtain ⟨h1, h2, h3⟩ := frac_strictMonoOn k hε hY
  have hy' := Ioo_subset_Icc_self hy
  have h4 : 0 < frac k ε Y y := h2 ▸ h1 (left_mem_Icc.2 hY.le) hy' hy.1
  have h5 : frac k ε Y y < 1 := h3 ▸ h1 hy' (right_mem_Icc.2 hY.le) hy.2
  rw [harmonic_segment hε hY h hy']
  exact norm_combo_lt_of_ne (le_max_left _ _) (le_max_right _ _) hne (by linarith) h4 (by ring)

lemma isRecencyHarmonic_affine (k : ℝ) (hε : 0 < ε) (Y a b : ℝ) :
    IsRecencyHarmonic k ε Y (fun y => a + b * wFun k ε y) fun y => b * y ^ (-k) := by
  have hd : ∀ y, 0 < y → HasDerivAt (fun y => a + b * wFun k ε y) (b * y ^ (-k)) y :=
    fun y hy => ((hasDerivAt_wFun hε hy).const_mul b).const_add a
  refine ⟨fun y hy => (hd y (hε.trans_le hy.1)).continuousAt.continuousWithinAt,
    fun y hy => hd y (hε.trans hy.1), fun y hy => ?_, fun y hy => ?_⟩
  · exact (Real.differentiableAt_rpow_const_of_ne _ (hε.trans hy.1).ne').const_mul b
  · have hy0 := hε.trans hy.1
    rw [recencyOpV_eq_zero_iff hy0]
    have h1 : (fun z : ℝ => z ^ k • (b * z ^ (-k))) =ᶠ[nhds y] fun _ => b := by
      filter_upwards [Ioi_mem_nhds hy0] with z hz
      have h2 : z ^ k * z ^ (-k) = 1 := by rw [← Real.rpow_add hz]; simp
      rw [smul_eq_mul]
      linear_combination b * h2
    rw [h1.deriv_eq, deriv_const]

/-- **Section 3.2: which endpoint carries the maximum is not a consequence.** For every real `k` and
every interval `[ε, Y]` there is a positive solution of `L_k u = 0` that is strictly largest at the
oldest end `ε`, and one that is strictly largest at the current end `Y`. -/
theorem either_end (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    (∃ u u' : ℝ → ℝ, IsRecencyHarmonic k ε Y u u' ∧ (∀ y ∈ Icc ε Y, 0 < u y) ∧
      ∀ y ∈ Ioc ε Y, u y < u ε) ∧
    ∃ u u' : ℝ → ℝ, IsRecencyHarmonic k ε Y u u' ∧ (∀ y ∈ Icc ε Y, 0 < u y) ∧
      ∀ y ∈ Ico ε Y, u y < u Y := by
  have h1 := wFun_strictMonoOn k hε
  have h0 : ∀ y ∈ Icc ε Y, 0 ≤ wFun k ε y := fun y hy => by
    rw [← wFun_zero k ε]; exact h1.monotoneOn self_mem_Ici hy.1 hy.1
  refine ⟨⟨_, _, isRecencyHarmonic_affine k hε Y (1 + wFun k ε Y) (-1), fun y hy => ?_,
    fun y hy => ?_⟩, _, _, isRecencyHarmonic_affine k hε Y 1 1, fun y hy => ?_, fun y hy => ?_⟩
  · have := h1.monotoneOn hy.1 hY.le hy.2
    linarith
  · have := h1 self_mem_Ici hy.1.le hy.1
    linarith
  · linarith [h0 y hy]
  · have := h1 hy.1 hY.le hy.2
    linarith

end HarmonicCompletion
