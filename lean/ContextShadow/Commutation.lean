/-
"Every Context Casts a Shadow", Remark 5.14: on a bounded interval the operator `T_PT` and the
recency operator `L_k` do not commute.

The constant function `1` is the ground state of `L_k`, so `L_k T 1 = T L_k 1 = 0` would hold for
commuting operators, and `T 1` would be a constant `c`. In the variable `y` of the paper
`T 1 (y) = ∫_{ε/y}^{Y/y} v^{k-3/2} (1+v)^{-k} dv`. If this is constant, its derivative vanishes on
`[ε, Y]`, and the two ends give `M(ρ) = M(1) = M(1/ρ)` for `ρ = Y/ε` and
`M(v) = v^{k-1/2} (1+v)^{-k}`. But `M(ρ) M(1/ρ) = (√ρ/(1+ρ))^{2k} < 4^{-k} = M(1)²`.
-/
import RecencyOperator.Restriction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ContextShadow

open MeasureTheory Set Filter Topology Real RecencyOperator

variable {k ε Y : ℝ}

/-- The balanced operator of Theorem 5.9 in the variable `y`:
`(T u)(y) = ∫_ε^Y (yy')^{1/2} (y+y')^{-k} u(y') y'^{k-2} dy'`. By `balanced_conjugate` it is `T_PT`
in the variable `t = log y`. -/
noncomputable def balancedOp (k ε Y : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ y' in ε..Y, (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) * u y' * y' ^ (k - 2)

/-- The density `v^{k-3/2} (1+v)^{-k}`. -/
private noncomputable def dens (k v : ℝ) : ℝ := v ^ (k - 3 / 2) * (1 + v) ^ (-k)

private lemma continuousAt_dens (k : ℝ) {v : ℝ} (hv : 0 < v) : ContinuousAt (dens k) v :=
  (continuousAt_id.rpow_const (Or.inl hv.ne')).mul
    (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith : (0 : ℝ) < 1 + v).ne'))

private lemma balancedOp_one (hε : 0 < ε) (hY : ε < Y) {y : ℝ} (hy : 0 < y) :
    balancedOp k ε Y (fun _ => 1) y = ∫ v in ε / y..Y / y, dens k v := by
  have h1 := intervalIntegral.integral_comp_mul_left (a := ε / y) (b := Y / y)
    (fun y' => (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) * 1 * y' ^ (k - 2)) hy.ne'
  rw [mul_div_cancel₀ _ hy.ne', mul_div_cancel₀ _ hy.ne', smul_eq_mul] at h1
  have h2 : balancedOp k ε Y (fun _ => 1) y = y * ∫ v in ε / y..Y / y,
      (y * (y * v)) ^ (1 / 2 : ℝ) * (y + y * v) ^ (-k) * 1 * (y * v) ^ (k - 2) := by
    rw [h1, balancedOp, mul_inv_cancel_left₀ hy.ne']
  rw [h2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le (div_le_div_of_nonneg_right hY.le hy.le)] at hv
  have hv0 : 0 < v := (div_pos hε hy).trans_le hv.1
  have e1 : (y * (y * v)) ^ (1 / 2 : ℝ) = y * v ^ (1 / 2 : ℝ) := by
    rw [← mul_assoc, mul_rpow (by positivity) hv0.le, ← sqrt_eq_rpow, sqrt_mul_self hy.le]
  have e2 : (y + y * v) ^ (-k) = y ^ (-k) * (1 + v) ^ (-k) := by
    rw [← mul_rpow hy.le (by linarith)]; ring_nf
  have e3 : y * y * (y ^ (-k) * y ^ (k - 2)) = 1 := by
    rw [← rpow_add hy, show -k + (k - 2) = ((-2 : ℤ) : ℝ) by push_cast; ring, rpow_intCast]
    field_simp
  have e4 : v ^ (1 / 2 : ℝ) * v ^ (k - 2) = v ^ (k - 3 / 2) := by
    rw [← rpow_add hv0]; ring_nf
  simp only [dens]
  rw [e1, e2, mul_rpow hy.le hv0.le, ← e4]
  linear_combination v ^ (1 / 2 : ℝ) * v ^ (k - 2) * (1 + v) ^ (-k) * e3

/-- **Remark 5.14.** For `k > 0` the function `T 1` is not constant on `[ε, Y]`: the ground state of
`L_k` is not an eigenfunction of `T_PT`. -/
theorem balancedOp_one_not_const (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ¬ ∃ c, ∀ y ∈ Icc ε Y, balancedOp k ε Y (fun _ => 1) y = c := by
  rintro ⟨c, hc⟩
  have hY0 : 0 < Y := hε.trans hY
  -- the derivative of the integral
  have hN : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => ∫ v in (1 : ℝ)..x, dens k v) (dens k x) x := by
    intro x hx
    have hcont : ContinuousOn (dens k) (Ioi 0) := fun v hv =>
      (continuousAt_dens k hv).continuousWithinAt
    refine intervalIntegral.integral_hasDerivAt_right
      ((hcont.mono fun v hv => ?_).intervalIntegrable)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx) (continuousAt_dens k hx)
    exact (lt_min one_pos hx).trans_le (by simpa [uIcc] using hv.1)
  have hint : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (dens k) volume a b := fun a b ha hb =>
    ContinuousOn.intervalIntegrable fun v hv => (continuousAt_dens k
      ((lt_min ha hb).trans_le (by simpa [uIcc] using hv.1))).continuousWithinAt
  set G : ℝ → ℝ := fun y => dens k (ε / y) * ε - dens k (Y / y) * Y with hG
  have hG0 : ∀ y ∈ Ioo ε Y, G y = 0 := by
    intro y hy
    have hy0 : 0 < y := hε.trans hy.1
    have h1 : HasDerivAt (fun z => (∫ v in (1 : ℝ)..Y / z, dens k v) -
        ∫ v in (1 : ℝ)..ε / z, dens k v)
        (dens k (Y / y) * (-Y / y ^ 2) - dens k (ε / y) * (-ε / y ^ 2)) y := by
      have d : ∀ b : ℝ, HasDerivAt (fun z : ℝ => b / z) (-b / y ^ 2) y := fun b => by
        simpa using (hasDerivAt_const y b).fun_div (hasDerivAt_id' y) hy0.ne'
      exact ((hN _ (div_pos hY0 hy0)).comp y (d Y)).sub ((hN _ (div_pos hε hy0)).comp y (d ε))
    have h2 : (fun z => (∫ v in (1 : ℝ)..Y / z, dens k v) - ∫ v in (1 : ℝ)..ε / z, dens k v)
        =ᶠ[𝓝 y] fun _ => c := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      have hz0 : 0 < z := hε.trans hz.1
      rw [← hc z ⟨hz.1.le, hz.2.le⟩, balancedOp_one hε hY hz0]
      exact intervalIntegral.integral_interval_sub_left (hint _ _ one_pos (div_pos hY0 hz0))
        (hint _ _ one_pos (div_pos hε hz0))
    have h3 := h1.unique ((hasDerivAt_const y c).congr_of_eventuallyEq h2)
    simp only [hG]
    field_simp at h3
    linarith
  -- the values at the two ends
  have hGc : ContinuousOn G (Icc ε Y) := fun y hy => by
    have hy0 : 0 < y := hε.trans_le hy.1
    have d : ∀ b : ℝ, ContinuousAt (fun z : ℝ => b / z) y := fun b =>
      continuousAt_const.div continuousAt_id hy0.ne'
    exact (((continuousAt_dens k (div_pos hε hy0)).comp (d ε)).mul_const ε |>.sub
      (((continuousAt_dens k (div_pos hY0 hy0)).comp (d Y)).mul_const Y)).continuousWithinAt
  have hends : ∀ y ∈ Icc ε Y, G y = 0 :=
    Set.EqOn.of_subset_closure (g := fun _ => 0) hG0 hGc continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo hY.ne).ge
  have h1 := hends ε ⟨le_rfl, hY.le⟩
  have h2 := hends Y ⟨hY.le, le_rfl⟩
  simp only [hG] at h1 h2
  rw [div_self hε.ne'] at h1
  rw [div_self hY0.ne'] at h2
  -- `dens (ε/Y) dens (Y/ε) = dens 1 ^ 2`
  have h3 : dens k (Y / ε) * dens k (ε / Y) = dens k 1 ^ 2 := by
    have : dens k (Y / ε) * dens k (ε / Y) * (ε * Y) = dens k 1 ^ 2 * (ε * Y) := by
      linear_combination (-1) * dens k (ε / Y) * ε * h1 + dens k 1 * ε * h2
    exact mul_right_cancel₀ (by positivity) this
  have h4 : dens k (Y / ε) * dens k (ε / Y) = ((1 + Y / ε) * (1 + ε / Y)) ^ (-k) := by
    rw [dens, dens, mul_mul_mul_comm, ← mul_rpow (by positivity) (by positivity),
      ← mul_rpow (by positivity) (by positivity)]
    have : Y / ε * (ε / Y) = 1 := by field_simp
    rw [this, one_rpow, one_mul]
  have h5 : dens k 1 ^ 2 = (4 : ℝ) ^ (-k) := by
    rw [dens, one_rpow, one_mul, pow_two, ← mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [h4, h5] at h3
  have h6 : (4 : ℝ) < (1 + Y / ε) * (1 + ε / Y) := by
    have : (1 + Y / ε) * (1 + ε / Y) - 4 = (Y - ε) ^ 2 / (ε * Y) := by field_simp; ring
    have h7 : 0 < (Y - ε) ^ 2 / (ε * Y) := div_pos (pow_pos (by linarith) 2) (by positivity)
    linarith
  exact (rpow_lt_rpow_of_neg (by norm_num) h6 (by linarith)).ne h3

/-- **Remark 5.14, the two operators do not commute on `[ε, Y]`.** It is not true that `T` maps the
domain of `L_k` into itself with `L_k (T u) = T (L_k u)` for every `u` in the domain. It fails for
the ground state `u = 1`. -/
theorem recencyOp_not_commute (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ¬ ∀ u u', RecencyDom k ε Y u u' → ∃ w', RecencyDom k ε Y (balancedOp k ε Y u) w' ∧
      ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k w' y =
        balancedOp k ε Y (recencyOp k u') y := by
  intro h
  obtain ⟨u', hu, h0⟩ := (isGround_iff (k := k) (u := fun _ => 1) hε hY).2 ⟨1, fun _ _ => rfl⟩
  obtain ⟨w', hw, h1⟩ := h _ _ hu
  refine balancedOp_one_not_const hk hε hY ((isGround_iff hε hY).1 ⟨w', hw, ?_⟩)
  filter_upwards [h1] with y hy
  rw [hy, balancedOp, intervalIntegral.integral_of_le hY.le]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h0] with z hz
  simp [hz]

end ContextShadow
