/-
"The Substrate" (paper 06 of the shadow series), the remark after the proof of Theorem 5.1: "Parts
(1), (3) and (4) need only that the operator has the form `-w⁻¹ (p u')'` with `p, w > 0`" and the
Neumann condition.

For such an operator on a bounded interval the eigenvalues are nonnegative and the eigenfunctions
for the eigenvalue `0` are the constants, which is part (1) and the first half of part (3). The
restriction of another eigenfunction to a smaller interval is not zero and is not an eigenfunction
there for a different eigenvalue, which is the second half of part (3). The mean with the weight `w`
over an interval is the weighted mean of the means over its parts, which is part (4). The recency
operator is the case `p = y^k`, `w = y^{k-2}`.
-/
import RecencyOperator.Domain
import RecencyOperator.Robin
import Mathlib.Analysis.ODE.ExistUnique

namespace Substrate

open RecencyOperator Real Set MeasureTheory

/-- The domain of the operator `-w⁻¹ (p u')'` on `[a, b]` with the Neumann conditions
`u'(a) = u'(b) = 0`. `u'` is the derivative of `u` on `[a, b]`, one-sided at the ends, and `p u'` is
absolutely continuous. -/
structure NeumannDom (p : ℝ → ℝ) (a b : ℝ) (u u' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ y ∈ Icc a b, HasDerivWithinAt u (u' y) (Icc a b) y
  ac : AbsolutelyContinuousOnInterval (fun y => p y * u' y) a b
  left : u' a = 0
  right : u' b = 0

/-- The operator `-w⁻¹ (p u')'`. -/
noncomputable def slOp (w p u' : ℝ → ℝ) (y : ℝ) : ℝ := -((w y)⁻¹ * deriv (fun z => p z * u' z) y)

/-- The recency operator is the case `p = y^k`, `w = y^{k-2}`. -/
lemma slOp_recency (k : ℝ) (u' : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    slOp (fun y => y ^ (k - 2)) (fun y => y ^ k) u' y = recencyOp k u' y := by
  rw [slOp, recencyOp, ← rpow_neg hy.le, neg_sub, neg_mul]

/-- The mean of `u` over `[a, b]` with the weight `w`. -/
noncomputable def wmean (w : ℝ → ℝ) (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  (∫ y in a..b, u y * w y) / ∫ y in a..b, w y

section

variable {w p u u' : ℝ → ℝ} {a b l : ℝ}

/-- For an eigenfunction, `∫ p u'² = λ ∫ w u²`. -/
lemma sl_energy (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ y ∈ Icc a b, 0 < p y)
    (hw0 : ∀ y ∈ Icc a b, 0 < w y) (hu : NeumannDom p a b u u')
    (he : ∀ᵐ y ∂volume.restrict (Ioc a b), slOp w p u' y = l * u y) :
    ContinuousOn u' (Icc a b) ∧
      ∫ y in Ioc a b, p y * u' y ^ 2 = l * ∫ y in Ioc a b, w y * u y ^ 2 := by
  have hc : ContinuousOn u' (Icc a b) := by
    have h1 : ContinuousOn (fun y => p y * u' y) (Icc a b) := by
      simpa [uIcc_of_le hab.le] using hu.ac.continuousOn
    refine (h1.div hp fun y hy => (hp0 y hy).ne').congr fun y hy => ?_
    have := (hp0 y hy).ne'
    simp only [Pi.div_apply]
    field_simp
  refine ⟨hc, ?_⟩
  have h1 := integral_mul_deriv hab.le (ac_of_hasDerivWithinAt hab.le hu.hasDeriv hc) hu.ac
  rw [hu.left, hu.right, mul_zero, mul_zero, mul_zero, mul_zero, sub_zero, zero_sub] at h1
  have h2 : ∫ y in Ioc a b, p y * u' y ^ 2 =
      ∫ y in Ioc a b, deriv u y * (p y * u' y) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_deriv_eq hu.hasDeriv] with y hy
    rw [hy]; ring
  have h3 : ∫ y in Ioc a b, l * (w y * u y ^ 2) =
      ∫ y in Ioc a b, -(u y * deriv (fun y => p y * u' y) y) := by
    refine integral_congr_ae ?_
    filter_upwards [he, ae_restrict_mem measurableSet_Ioc] with y h4 h5
    have h6 := (hw0 y (Ioc_subset_Icc_self h5)).ne'
    rw [slOp] at h4
    have h7 : deriv (fun z => p z * u' z) y = -(w y * (l * u y)) := by
      rw [← h4]; field_simp
    rw [h7]; ring
  rw [← integral_const_mul, h3, integral_neg, h1, neg_neg, h2]

/-- **The remark after Theorem 5.1, parts (1) and (3).** On every interval the constants satisfy the
Neumann conditions and `-w⁻¹ (p u')' = 0`. So the restriction to a smaller interval maps the ground
states onto the ground states. -/
theorem sl_const (w p : ℝ → ℝ) (a b c : ℝ) :
    NeumannDom p a b (fun _ => c) (fun _ => 0) ∧ ∀ y, slOp w p (fun _ => 0) y = 0 := by
  have h : (fun y : ℝ => p y * 0) = fun _ => 0 := by simp
  refine ⟨⟨fun y _ => hasDerivWithinAt_const y _ c, ?_, rfl, rfl⟩, fun y => by simp [slOp]⟩
  rw [h]
  exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval

/-- **The remark after Theorem 5.1, part (1).** Let `p` and `w` be continuous and positive on
`[a, b]`. If `u` is a nonzero eigenfunction of `-w⁻¹ (p u')'` with the Neumann conditions and the
eigenvalue `λ`, then `λ ≥ 0`, and `λ = 0` exactly when `u` is constant. -/
theorem sl_ground (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ y ∈ Icc a b, 0 < p y)
    (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ y ∈ Icc a b, 0 < w y) (hu : NeumannDom p a b u u')
    (he : ∀ᵐ y ∂volume.restrict (Ioc a b), slOp w p u' y = l * u y)
    (hne : ∃ y ∈ Icc a b, u y ≠ 0) :
    0 ≤ l ∧ (l = 0 ↔ ∃ c, ∀ y ∈ Icc a b, u y = c) := by
  obtain ⟨hc, h1⟩ := sl_energy hab hp hp0 hw0 hu he
  have hcu : ContinuousOn u (Icc a b) := fun y hy => (hu.hasDeriv y hy).continuousWithinAt
  -- `∫ w u² > 0`
  have h2 : 0 < ∫ y in Ioc a b, w y * u y ^ 2 := by
    obtain ⟨y, hy, hy0⟩ := hne
    rw [← intervalIntegral.integral_of_le hab.le]
    refine intervalIntegral.integral_pos hab (hw.mul (hcu.pow 2)) (fun z hz =>
      mul_nonneg (hw0 z (Ioc_subset_Icc_self hz)).le (sq_nonneg _)) ⟨y, hy, ?_⟩
    exact mul_pos (hw0 y hy) (by positivity)
  have h3 : 0 ≤ ∫ y in Ioc a b, p y * u' y ^ 2 := setIntegral_nonneg measurableSet_Ioc
    fun y hy => mul_nonneg (hp0 y (Ioc_subset_Icc_self hy)).le (sq_nonneg _)
  refine ⟨nonneg_of_mul_nonneg_left (h1 ▸ h3) h2, fun h => ?_, fun ⟨c, hcst⟩ => ?_⟩
  · -- `u' = 0`
    rw [h, zero_mul] at h1
    have h4 : ∀ y ∈ Icc a b, u' y = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y, hy, hy0⟩ := hcon
      refine absurd h1 (ne_of_gt ?_)
      rw [← intervalIntegral.integral_of_le hab.le]
      refine intervalIntegral.integral_pos hab (hp.mul (hc.pow 2)) (fun z hz =>
        mul_nonneg (hp0 z (Ioc_subset_Icc_self hz)).le (sq_nonneg _)) ⟨y, hy, ?_⟩
      exact mul_pos (hp0 y hy) (by positivity)
    refine ⟨u a, constant_of_has_deriv_right_zero hcu fun y hy => ?_⟩
    have h5 := (hu.hasDeriv y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hy)
    rwa [h4 y (Ico_subset_Icc_self hy)] at h5
  · -- a constant has `u' = 0`
    have h4 : ∀ y ∈ Icc a b, u' y = 0 := fun y hy =>
      ((uniqueDiffOn_Icc hab) y hy).eq_deriv _ (hu.hasDeriv y hy)
        ((hasDerivWithinAt_const y _ c).congr hcst (hcst y hy))
    have h5 : ∫ y in Ioc a b, p y * u' y ^ 2 = 0 := by
      rw [← integral_zero ℝ ℝ (μ := volume.restrict (Ioc a b))]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      simp [h4 y (Ioc_subset_Icc_self hy)]
    rw [h5] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right h2.ne'

/-- For an eigenfunction, `p u'` is differentiable at every inner point, with derivative
`-λ w u`. -/
lemma sl_hasDerivAt (hab : a < b) (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ y ∈ Icc a b, 0 < w y)
    (hu : NeumannDom p a b u u')
    (he : ∀ᵐ y ∂volume.restrict (Ioc a b), slOp w p u' y = l * u y) {y : ℝ} (hy : y ∈ Ioo a b) :
    HasDerivAt (fun z => p z * u' z) (-(w y * (l * u y))) y := by
  have hcu : ContinuousOn u (Icc a b) := fun y hy => (hu.hasDeriv y hy).continuousWithinAt
  have hg : ContinuousOn (fun z => -(w z * (l * u z))) (Icc a b) := by fun_prop
  have h1 : ∀ z ∈ Icc a b, p z * u' z = p a * u' a + ∫ x in a..z, -(w x * (l * u x)) := by
    intro z hz
    have h2 : AbsolutelyContinuousOnInterval (fun y => p y * u' y) a z :=
      hu.ac.mono (by rw [uIcc_of_le hz.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hz.2)
    rw [← sub_eq_iff_eq_add', ← h2.integral_deriv_eq_sub]
    rw [intervalIntegral.integral_of_le hz.1, intervalIntegral.integral_of_le hz.1]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hz.2) he,
      ae_restrict_mem measurableSet_Ioc] with x h4 h5
    have h6 := (hw0 x ⟨h5.1.le, h5.2.trans hz.2⟩).ne'
    rw [slOp] at h4
    rw [← h4]; field_simp
  have hn : Icc a b ∈ nhds y := Icc_mem_nhds hy.1 hy.2
  have h3 : HasDerivAt (fun z => p a * u' a + ∫ x in a..z, -(w x * (l * u x)))
      (-(w y * (l * u y))) y := by
    refine (intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hg.continuousAt hn)).const_add _
    · refine (hg.mono ?_).intervalIntegrable
      rw [uIcc_of_le hy.1.le]; exact Icc_subset_Icc_right hy.2.le
    · exact hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y |>.filter_mono (by
        rw [nhdsWithin_eq_nhds.2 hn])
  exact h3.congr_of_eventuallyEq (Filter.eventually_of_mem hn h1)

/-- An eigenfunction that vanishes on a part of the interval is zero. -/
lemma sl_unique (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ y ∈ Icc a b, 0 < p y)
    (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ y ∈ Icc a b, 0 < w y) (hu : NeumannDom p a b u u')
    (he : ∀ᵐ y ∂volume.restrict (Ioc a b), slOp w p u' y = l * u y) {t₀ : ℝ} (ht : t₀ ∈ Ioo a b)
    (h0 : u t₀ = 0) (h0' : u' t₀ = 0) : ∀ y ∈ Icc a b, u y = 0 := by
  have hab := ht.1.trans ht.2
  have hcu : ContinuousOn u (Icc a b) := fun y hy => (hu.hasDeriv y hy).continuousWithinAt
  have hcP : ContinuousOn (fun y => p y * u' y) (Icc a b) := by
    simpa [uIcc_of_le hab.le] using hu.ac.continuousOn
  -- bounds for the coefficients of the system `u' = P / p`, `P' = -λ w u`
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp.inv₀ fun y hy => (hp0 y hy).ne')
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.mul_const l)
  let K : NNReal := ⟨max (max C D) 0, le_max_right _ _⟩
  have hK : ∀ t ∈ Ioo a b, LipschitzOnWith K
      (fun z : ℝ × ℝ => ((p t)⁻¹ * z.2, -(w t * (l * z.1)))) univ := fun t ht' => by
    refine LipschitzOnWith.of_dist_le_mul fun z _ z' _ => ?_
    have ht2 := Ioo_subset_Icc_self ht'
    have h1 : ‖(p t)⁻¹‖ ≤ K := (hC t ht2).trans ((le_max_left _ _).trans (le_max_left _ _))
    have h2 : ‖w t * l‖ ≤ K := (hD t ht2).trans ((le_max_right _ _).trans (le_max_left _ _))
    rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖(p t)⁻¹ * z.2 - (p t)⁻¹ * z'.2‖ = ‖(p t)⁻¹‖ * ‖z.2 - z'.2‖ := by
            rw [← mul_sub, norm_mul]
        _ ≤ K * max ‖(z - z').1‖ ‖(z - z').2‖ :=
            mul_le_mul h1 (le_max_right _ _) (norm_nonneg _) K.2
    · calc ‖-(w t * (l * z.1)) - -(w t * (l * z'.1))‖ = ‖w t * l‖ * ‖z.1 - z'.1‖ := by
            rw [← norm_neg, ← norm_mul]; congr 1; ring
        _ ≤ K * max ‖(z - z').1‖ ‖(z - z').2‖ :=
            mul_le_mul h2 (le_max_left _ _) (norm_nonneg _) K.2
  have h3 := ODE_solution_unique_of_mem_Icc (f := fun y => (u y, p y * u' y))
    (g := fun _ => ((0 : ℝ), (0 : ℝ))) (s := fun _ => univ) hK ht (hcu.prodMk hcP)
    (fun t ht' => ?_) (fun _ _ => mem_univ _) continuousOn_const
    (fun t _ => (hasDerivAt_const t ((0 : ℝ), (0 : ℝ))).congr_deriv
      (Prod.ext (by simp) (by simp))) (fun _ _ => mem_univ _)
    (by simp [h0, h0'])
  · exact fun y hy => congrArg Prod.fst (h3 hy)
  · have ht2 := Ioo_subset_Icc_self ht'
    have h4 := ((hu.hasDeriv t ht2).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)).prodMk
      (sl_hasDerivAt hab hw hw0 hu he ht')
    have h5 : (p t)⁻¹ * (p t * u' t) = u' t := inv_mul_cancel_left₀ (hp0 t ht2).ne' _
    simpa only [h5] using h4

/-- **The remark after Theorem 5.1, part (3).** Let `u ≠ 0` be an eigenfunction of `-w⁻¹ (p u')'` on
`[a', b']` with the Neumann conditions and the eigenvalue `λ`, let `[a, b]` be a part of `[a', b']`,
and let `λ' ≠ λ`. Then the restriction of `u` to `[a, b]` is not zero, and it is not an
eigenfunction there with the eigenvalue `λ'`. In the paper `λ` and `λ'` are the `n`-th eigenvalues
on the two intervals: "eigenvalues that change with the length". -/
theorem sl_coherence {a' b' l' : ℝ} (hab : a < b) (ha : a' ≤ a) (hb : b ≤ b')
    (hp : ContinuousOn p (Icc a' b')) (hp0 : ∀ y ∈ Icc a' b', 0 < p y)
    (hw : ContinuousOn w (Icc a' b')) (hw0 : ∀ y ∈ Icc a' b', 0 < w y)
    (hu : NeumannDom p a' b' u u')
    (he : ∀ᵐ y ∂volume.restrict (Ioc a' b'), slOp w p u' y = l * u y)
    (hne : ∃ y ∈ Icc a' b', u y ≠ 0) (hl : l' ≠ l) :
    (∃ y ∈ Icc a b, u y ≠ 0) ∧ ¬ ∃ v', NeumannDom p a b u v' ∧
      ∀ᵐ y ∂volume.restrict (Ioc a b), slOp w p v' y = l' * u y := by
  have hsub : Icc a b ⊆ Icc a' b' := Icc_subset_Icc ha hb
  have hsub' : Ioo a b ⊆ Ioo a' b' := Ioo_subset_Ioo ha hb
  -- if `u` vanishes on `(a, b)`, then `u = 0`
  have key : ¬ ∀ y ∈ Ioo a b, u y = 0 := fun h => by
    obtain ⟨t, ht⟩ := exists_between hab
    have h1 : HasDerivAt u 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) h)
    have h2 := (hu.hasDeriv t (Ioo_subset_Icc_self (hsub' ht))).hasDerivAt
      (Icc_mem_nhds (hsub' ht).1 (hsub' ht).2)
    obtain ⟨y, hy, hy0⟩ := hne
    exact hy0 (sl_unique hp hp0 hw hw0 hu he (hsub' ht) (h t ht) (h2.unique h1) y hy)
  refine ⟨?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    exact key fun y hy => hcon y (Ioo_subset_Icc_self hy)
  · rintro ⟨v', hv, he'⟩
    refine key fun y hy => ?_
    have hy' := hsub' hy
    have h1 := sl_hasDerivAt ((ha.trans_lt hab).trans_le hb) hw hw0 hu he hy'
    have h2 := sl_hasDerivAt hab (hw.mono hsub) (fun z hz => hw0 z (hsub hz)) hv he' hy
    have h3 : (fun z => p z * v' z) =ᶠ[nhds y] fun z => p z * u' z := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz => ?_
      have h4 := (hv.hasDeriv z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
      have h5 := (hu.hasDeriv z (Ioo_subset_Icc_self (hsub' hz))).hasDerivAt
        (Icc_mem_nhds (hsub' hz).1 (hsub' hz).2)
      simp only [h4.unique h5]
    have h6 := (h2.congr_of_eventuallyEq h3.symm).unique h1
    have h7 : (l' - l) * (w y * u y) = 0 := by linear_combination -h6
    rcases mul_eq_zero.1 h7 with h8 | h8
    · exact absurd (sub_eq_zero.1 h8) hl
    · exact (mul_eq_zero.1 h8).resolve_left (hw0 y (Ioo_subset_Icc_self hy')).ne'

/-- **The remark after Theorem 5.1, part (4).** Let `w` be a positive continuous weight and let `u`
be integrable with the weight `w`, for example square integrable. For division points
`t_0 < t_1 < ⋯ < t_m` the mean over `[t_0, t_m]` is the mean of the means over the parts, with the
weights `∫_{X_i} w / ∫_X w`. -/
theorem sl_assembly {t : ℕ → ℝ} {m : ℕ} (ht : ∀ i < m, t i < t (i + 1))
    (hw : ContinuousOn w (Icc (t 0) (t m))) (hw0 : ∀ y ∈ Icc (t 0) (t m), 0 < w y)
    (hu : IntervalIntegrable (fun y => u y * w y) volume (t 0) (t m)) :
    wmean w (t 0) (t m) u = ∑ i ∈ Finset.range m,
      (∫ y in t i..t (i + 1), w y) / (∫ y in t 0..t m, w y) * wmean w (t i) (t (i + 1)) u := by
  have hle : ∀ i j, i ≤ j → j ≤ m → t i ≤ t j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (ht j (by omega)).le
  have hsub : ∀ i < m, uIcc (t i) (t (i + 1)) ⊆ Icc (t 0) (t m) := fun i hi => by
    rw [uIcc_of_le (ht i hi).le]
    exact Icc_subset_Icc (hle 0 i (by omega) (by omega)) (hle (i + 1) m (by omega) le_rfl)
  have h1 : ∀ i < m, 0 < ∫ y in t i..t (i + 1), w y := fun i hi => by
    refine intervalIntegral.integral_pos (ht i hi) ?_ ?_ ⟨t i, left_mem_Icc.2 (ht i hi).le, ?_⟩
    · exact hw.mono (by simpa [uIcc_of_le (ht i hi).le] using hsub i hi)
    · exact fun y hy => (hw0 y (hsub i hi (by
        rw [uIcc_of_le (ht i hi).le]; exact Ioc_subset_Icc_self hy))).le
    · exact hw0 _ (hsub i hi left_mem_uIcc)
  have h2 : ∑ i ∈ Finset.range m, ∫ y in t i..t (i + 1), u y * w y =
      ∫ y in t 0..t m, u y * w y :=
    intervalIntegral.sum_integral_adjacent_intervals fun i hi =>
      hu.mono_set (by rw [uIcc_of_le (hle 0 m (Nat.zero_le m) le_rfl)]; exact hsub i hi)
  rw [wmean, ← h2, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h3 := (h1 i (Finset.mem_range.1 hi)).ne'
  rw [wmean]
  field_simp

end

end Substrate
