/-
"Shadow KV", Appendix B (the weight 1), Theorem B.1(d).

At `k = 1` the ground state `v_0` of the recency operator `L_1` is a constant. This file proves that
it is not an eigenvector of `T_PT`. So on a bounded history `T_PT` does not commute with `L_1`, and
it is not a function of `L_1`.

`Bounded.lean` proves the same for `k ≠ 1` (`ground_not_eigen_opB` and `opB_not_commute`). The proof
there uses that `e^{(k-1)t/2}` is neither even nor odd about the midpoint of the history, which
fails at `k = 1`. Here the proof is direct: `T_PT 1` at the point `t` is `∫_a^b (2cosh((t-s)/2))^{-1} ds`, and this
is larger at the midpoint of `[a, b]` than at `a`.
-/
import ShadowTokens.Bounded

namespace ShadowTokens

open MeasureTheory Filter Topology Function EichlerKernel
open RecencyOperator (RecencyDom recencyOp phi lam muP)
open scoped InnerProductSpace

lemma ptKer_one_eq (t s : ℝ) : ptKer 1 t s = (2 * Real.cosh ((t - s) / 2))⁻¹ := by
  rw [ptKer, Real.rpow_neg_one]

lemma continuous_ptKer_one (t : ℝ) : Continuous fun s : ℝ => ptKer 1 t s := by
  have h : (fun s : ℝ => ptKer 1 t s) = fun s => (2 * Real.cosh ((t - s) / 2))⁻¹ :=
    funext fun s => ptKer_one_eq t s
  rw [h]
  exact Continuous.inv₀ (by fun_prop) fun s => (two_cosh_pos _).ne'

/-- With `m` the midpoint of `[a, b]`:
`∫_a^b (2cosh((a-s)/2))^{-1} ds < ∫_a^b (2cosh((m-s)/2))^{-1} ds`. -/
lemma ptKer_one_integral_lt_aux {a m b : ℝ} (ham : a < m) (hb : m + (m - a) = b) :
    ∫ s in a..b, ptKer 1 a s < ∫ s in a..b, ptKer 1 m s := by
  have hi : ∀ t c d : ℝ, IntervalIntegrable (fun s : ℝ => ptKer 1 t s) volume c d := fun t c d =>
    (continuous_ptKer_one t).intervalIntegrable c d
  have hma : a + (m - a) = m := by ring
  -- the two halves of each integral
  have e1 : ∫ s in a..b, ptKer 1 a s = (∫ s in a..m, ptKer 1 a s) + ∫ s in m..b, ptKer 1 a s :=
    (intervalIntegral.integral_add_adjacent_intervals (hi a a m) (hi a m b)).symm
  have e2 : ∫ s in a..b, ptKer 1 m s = (∫ s in a..m, ptKer 1 m s) + ∫ s in m..b, ptKer 1 m s :=
    (intervalIntegral.integral_add_adjacent_intervals (hi m a m) (hi m m b)).symm
  -- the right half at `m` is the left half at `a`
  have h1 : ∫ s in m..b, ptKer 1 m s = ∫ s in a..m, ptKer 1 a s := by
    have h : ∫ s in a..m, ptKer 1 m (s + (m - a)) = ∫ s in a + (m - a)..m + (m - a), ptKer 1 m s :=
      intervalIntegral.integral_comp_add_right (fun s : ℝ => ptKer 1 m s) (m - a)
    rw [hma, hb] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show ptKer 1 m (s + (m - a)) = ptKer 1 a s
    have h' := ptKer_add 1 a s (m - a)
    rw [hma] at h'
    exact h'
  have h2 : ∫ s in m..b, ptKer 1 a s = ∫ s in a..m, ptKer 1 a (s + (m - a)) := by
    have h : ∫ s in a..m, ptKer 1 a (s + (m - a)) = ∫ s in a + (m - a)..m + (m - a), ptKer 1 a s :=
      intervalIntegral.integral_comp_add_right (fun s : ℝ => ptKer 1 a s) (m - a)
    rw [hma, hb] at h
    exact h.symm
  have h3 : ∫ s in a..m, ptKer 1 a (s + (m - a)) < ∫ s in a..m, ptKer 1 m s := by
    have hf : Continuous fun s : ℝ => ptKer 1 a (s + (m - a)) :=
      (continuous_ptKer_one a).comp (continuous_id.add continuous_const)
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ham
      hf.continuousOn (continuous_ptKer_one m).continuousOn (fun s hs => ?_)
      ⟨m, ⟨ham.le, le_rfl⟩, ?_⟩
    · show ptKer 1 a (s + (m - a)) ≤ ptKer 1 m s
      rw [ptKer_one_eq, ptKer_one_eq]
      refine inv_anti₀ (two_cosh_pos _)
        (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 ?_) two_pos.le)
      rw [abs_of_nonneg (by linarith [hs.2]), abs_of_nonpos (by linarith [hs.1])]
      linarith [hs.1]
    · show ptKer 1 a (m + (m - a)) < ptKer 1 m m
      rw [ptKer_one_eq, ptKer_one_eq]
      refine inv_strictAnti₀ (two_cosh_pos _)
        (mul_lt_mul_of_pos_left (Real.cosh_lt_cosh.2 ?_) two_pos)
      rw [sub_self, zero_div, abs_zero, abs_pos]
      linarith
  rw [e1, e2, h1, h2]
  linarith

/-- `∫_a^b (2cosh((t-s)/2))^{-1} ds` is larger at the midpoint `t = (a+b)/2` than at `t = a`. -/
lemma ptKer_one_integral_lt {a b : ℝ} (hab : a < b) :
    ∫ s in a..b, ptKer 1 a s < ∫ s in a..b, ptKer 1 ((a + b) / 2) s :=
  ptKer_one_integral_lt_aux (by linarith) (by ring)

/-- **At `k = 1` the ground state `v_0` of `L_1`, a constant, is not an eigenvector of `T_PT`.** -/
theorem ground_not_eigen_opB_one {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) (c : ℝ) :
    opB 1 ε Y (ground 1 hε hY) ≠ c • ground 1 hε hY := by
  intro h
  have hk : (0 : ℝ) < 1 := one_pos
  have hab := Real.log_lt_log hε hY
  set a := Real.log ε
  set b := Real.log Y
  obtain ⟨U, hU, hU1, -⟩ := opB_unitary hk.le hε hY
  have h1 : Top 1 0 a b (U (ground 1 hε hY)) = c • U (ground 1 hε hY) := by
    rw [← hU1, h, map_smul]
  have h2 : U (ground 1 hε hY) ≠ 0 := (map_ne_zero_iff U U.injective).2 (ground_ne_zero hε hY)
  obtain ⟨n, rfl⟩ := (eigenvalue_iff hk hab 0 c).1 ⟨_, h2, h1⟩
  obtain ⟨c', hc'⟩ := eigenspace_line hk hab h1
  obtain ⟨c0, hc0, h3⟩ := exists_ground_const (k := 1) hε hY
  have hS := isSubst_measK 1 hε hY
  have h4 : (fun t => Real.exp (((1 : ℝ) - 1) * t / 2) * c0) =ᵐ[lebI a b]
      fun t => c' * psiFun 1 0 a b n t := by
    have h5 := hU (ground 1 hε hY)
    rw [hc'] at h5
    filter_upwards [h5, hS.ae_iff.1 h3, Lp.coeFn_smul c' (psi 1 0 a b n), psi_ae hk hab n]
      with t h6 h7 h8 h9
    rw [← h7, ← h6, h8, Pi.smul_apply, h9, smul_eq_mul]
  have h5 := (intervalMeasure_volume hab).eq_of_ae (by fun_prop)
    ((continuous_psiFun hab n).const_mul c').continuousOn h4
  have h6 : ∀ t ∈ Set.Icc a b, c' * psiFun 1 0 a b n t = c0 := fun t ht => by
    have := h5 t ht
    simp only [sub_self, zero_mul, zero_div, Real.exp_zero, one_mul] at this
    exact this.symm
  have h7 : ∀ t ∈ Set.Icc a b, ∫ s in a..b, ptKer 1 t s = sigma 1 0 a b n := fun t ht => by
    have h8 := psiFun_eq (α := 0) hk hab n t
    have h9 : ∫ s in Set.Ioc a b, aKer 1 0 t s * (c' * psiFun 1 0 a b n s) =
        sigma 1 0 a b n * (c' * psiFun 1 0 a b n t) := by
      rw [mul_left_comm, ← h8, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      ring
    rw [h6 t ht] at h9
    have h10 : ∫ s in Set.Ioc a b, aKer 1 0 t s * (c' * psiFun 1 0 a b n s) =
        ∫ s in Set.Ioc a b, ptKer 1 t s * c0 :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => by
        rw [h6 s ⟨hs.1.le, hs.2⟩, aKer_zero]
    rw [h10, integral_mul_const] at h9
    rw [intervalIntegral.integral_of_le hab.le]
    exact mul_right_cancel₀ hc0.ne' h9
  have h8 := ptKer_one_integral_lt hab
  rw [h7 a ⟨le_rfl, hab.le⟩, h7 ((a + b) / 2) ⟨by linarith, by linarith⟩] at h8
  exact lt_irrefl _ h8

/-- **`T_PT` does not commute with `L_1` on a bounded history, and it is not a function of `L_1`.**
With `opB_not_commute`, this gives the statement for every `k > 0`. -/
theorem opB_not_commute_one {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    ¬ CommutesWithRecency 1 ε Y (opB 1 ε Y) ∧ ¬ IsFunctionOfRecency 1 ε Y (opB 1 ε Y) :=
  ⟨fun h => (h.ground_eigen hε hY).elim (ground_not_eigen_opB_one hε hY),
    fun h => (h.ground_eigen hε hY).elim (ground_not_eigen_opB_one hε hY)⟩

/-- **Shadow KV, Theorem B.1(d) and its case `k ≠ 1` together.** For every `k > 0` the operator
`T_PT` on a bounded history does not commute with `L_k`, and it is not a function of `L_k`. -/
theorem opB_not_commute_all {k ε Y : ℝ} (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ¬ CommutesWithRecency k ε Y (opB k ε Y) ∧ ¬ IsFunctionOfRecency k ε Y (opB k ε Y) := by
  rcases eq_or_ne k 1 with rfl | hk1
  · exact opB_not_commute_one hε hY
  · exact opB_not_commute hk hk1 hε hY

end ShadowTokens
