/-
"Scoped Spectral Memory", Section 2.3, last paragraph: the identity component `ψ_0` and the
recency-invariant mode `v_0`.

`v_0` is the ground state of the recency operator `L_k`, a constant function of `y` in
`L²(y^{k-2} dy)`. The unitary map onto `L²(dt)`, `t = log y`, takes the function `1` to
`e^{(k-1)t/2}`. This function and `ψ_0` have one sign, so they are not orthogonal. They are
different vectors for every `k > 0` and every span: `ψ_0` is symmetric about the midpoint of the
interval, so for `k ≠ 1` it is not a multiple of an exponential. For `k = 1` a constant is not an
eigenfunction, since the integral of the kernel over the interval is larger at the midpoint than at
the end.
-/
import ScopedMemory.Level
import RecencyOperator.Restriction

namespace ScopedMemory

open MeasureTheory EichlerKernel Filter
open scoped InnerProductSpace

/-- The recency-invariant mode in the variable `t = log y`: the constant function `1` of `y` becomes
`y^{(k-1)/2} = e^{(k-1)t/2}` under the unitary map `L²(y^{k-2} dy) → L²(dt)`. -/
noncomputable def invariantMode (k t : ℝ) : ℝ := Real.exp ((k - 1) * t / 2)

/-- The integral of the kernel over `[-L, 0]` is larger at the midpoint than at the end `0`. -/
lemma row_end_lt_row_mid {k L : ℝ} (hk : 0 < k) (hL : 0 < L) :
    ∫ r in (-L)..0, ptKer k 0 r < ∫ r in (-L)..0, ptKer k (-L / 2) r := by
  have hc : Continuous (ptFun k) := continuous_ptFun k
  have hi : ∀ a b : ℝ, IntervalIntegrable (ptFun k) volume a b := fun a b =>
    hc.intervalIntegrable a b
  have e1 : ∫ r in (-L)..0, ptKer k 0 r = ∫ u in (0 : ℝ)..L, ptFun k u := by
    simp only [ptKer_eq_ptFun]
    rw [intervalIntegral.integral_comp_sub_left (ptFun k) 0]
    simp
  have e2 : ∫ r in (-L)..0, ptKer k (-L / 2) r = ∫ u in (-(L / 2))..(L / 2), ptFun k u := by
    simp only [ptKer_eq_ptFun]
    rw [intervalIntegral.integral_comp_sub_left (ptFun k) (-L / 2)]
    congr 1 <;> ring
  have e3 : ∫ u in (-(L / 2))..0, ptFun k u = ∫ u in (0 : ℝ)..(L / 2), ptFun k u := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := L / 2) (ptFun k)
    simp only [ptFun_neg, neg_zero] at h
    exact h.symm
  have e4 : ∫ u in (L / 2)..L, ptFun k u = ∫ u in (0 : ℝ)..(L / 2), ptFun k (u + L / 2) := by
    rw [intervalIntegral.integral_comp_add_right (ptFun k)]
    congr 1 <;> ring
  rw [e1, e2, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (L / 2)) (hi (L / 2) L),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(L / 2)) 0) (hi 0 (L / 2)), e3, e4]
  refine add_lt_add_right ?_ _
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
    (hc.comp (by fun_prop)).continuousOn hc.continuousOn (fun u hu => ?_)
    ⟨0, ⟨le_rfl, by linarith⟩, ?_⟩
  · refine Real.rpow_le_rpow_of_nonpos (two_cosh_pos _) ?_ (by linarith)
    have : Real.cosh (u / 2) ≤ Real.cosh ((u + L / 2) / 2) := Real.cosh_le_cosh.2 (by
      rw [abs_of_pos (by linarith [hu.1]), abs_of_pos (by linarith [hu.1])]; linarith)
    linarith
  · refine Real.rpow_lt_rpow_of_neg (two_cosh_pos _) ?_ (by linarith)
    have : Real.cosh (0 / 2) < Real.cosh ((0 + L / 2) / 2) := Real.cosh_lt_cosh.2 (by
      rw [zero_div, abs_zero]; exact abs_pos.2 (by linarith : (0 + L / 2) / 2 ≠ 0))
    linarith

variable (s : Scope)

/-- `e^{(k-1)t/2}` is not orthogonal to `ψ_0`. -/
lemma Scope.invariantMode_overlap :
    ∫ t in Set.Ioc (-s.L) 0, s.ψ 0 t * invariantMode s.k t ≠ 0 := by
  have h0 : (-s.L) < 0 := s.neg_L_lt
  have hc := continuous_psiFun (k := s.k) (α := 0) h0 0
  have hv : Continuous (invariantMode s.k) := by unfold invariantMode; fun_prop
  have h1 : ∫ t in Set.Ioc (-s.L) 0, s.ψ 0 t * invariantMode s.k t =
      ∫ t in (-s.L)..0, psiFun s.k 0 (-s.L) 0 0 t * invariantMode s.k t := by
    rw [intervalIntegral.integral_of_le h0.le]
    refine integral_congr_ae ?_
    filter_upwards [psi_ae (α := 0) s.k_pos h0 0] with t ht
    rw [ψ, ht]
  rw [h1]
  rcases psiFun_zero_sign s.k_pos h0 0 with h | h
  · refine (intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hc.mul hv).intervalIntegrable _ _) (fun t ht => ?_) h0).ne'
    exact mul_pos (h t ⟨ht.1.le, ht.2.le⟩) (Real.exp_pos _)
  · have h2 : 0 < ∫ t in (-s.L)..0, -(psiFun s.k 0 (-s.L) 0 0 t * invariantMode s.k t) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hc.mul hv).neg.intervalIntegrable _ _) (fun t ht => by
          rw [← neg_mul]
          exact mul_pos (neg_pos.2 (h t ⟨ht.1.le, ht.2.le⟩)) (Real.exp_pos _)) h0
    rw [intervalIntegral.integral_neg] at h2
    linarith

/-- `ψ_0` is not a multiple of `e^{(k-1)t/2}`. -/
lemma Scope.psi_zero_ne_invariantMode (c : ℝ) :
    ¬ s.ψ 0 =ᵐ[lebI (-s.L) 0] fun t => c * invariantMode s.k t := by
  intro h
  have h0 : (-s.L) < 0 := s.neg_L_lt
  have hL := s.L_pos
  have hc := continuous_psiFun (k := s.k) (α := 0) h0 0
  have hv : Continuous (invariantMode s.k) := by unfold invariantMode; fun_prop
  have h1 : ∀ t ∈ Set.Icc (-s.L) 0, psiFun s.k 0 (-s.L) 0 0 t = c * invariantMode s.k t :=
    (intervalMeasure_volume h0).eq_of_ae hc.continuousOn (hv.const_mul c).continuousOn
      ((psi_ae (α := 0) s.k_pos h0 0).symm.trans h)
  have hm0 : (0 : ℝ) ∈ Set.Icc (-s.L) 0 := ⟨h0.le, le_rfl⟩
  have hmL : -s.L ∈ Set.Icc (-s.L) 0 := ⟨le_rfl, h0.le⟩
  have hmm : -s.L / 2 ∈ Set.Icc (-s.L) 0 := ⟨by linarith, by linarith⟩
  have hne : psiFun s.k 0 (-s.L) 0 0 0 ≠ 0 := by
    rcases psiFun_zero_sign s.k_pos h0 0 with h2 | h2
    · exact (h2 0 hm0).ne'
    · exact (h2 0 hm0).ne
  have h3 := psiFun_reflect s.k_pos h0 0 0
  rw [pow_zero, one_mul, add_zero, sub_zero, h1 _ hmL, h1 _ hm0] at h3
  have hc0 : c ≠ 0 := by rintro rfl; rw [h1 _ hm0, zero_mul] at hne; exact hne rfl
  have h4 := mul_left_cancel₀ hc0 h3
  rw [invariantMode, invariantMode, Real.exp_eq_exp] at h4
  have hk1 : s.k = 1 := by
    have : (s.k - 1) * s.L = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right hL.ne']
  have h5 : ∀ t ∈ Set.Icc (-s.L) 0, psiFun s.k 0 (-s.L) 0 0 t = c := fun t ht => by
    rw [h1 t ht, invariantMode, hk1]; simp
  have h6 : ∀ t ∈ Set.Icc (-s.L) 0, ∫ r in (-s.L)..0, ptKer s.k t r = s.σ 0 := by
    intro t ht
    have h7 := psiFun_eq (α := 0) s.k_pos h0 0 t
    rw [h5 t ht] at h7
    have h8 : ∫ r in Set.Ioc (-s.L) 0, aKer s.k 0 t r * psiFun s.k 0 (-s.L) 0 0 r =
        (∫ r in Set.Ioc (-s.L) 0, ptKer s.k t r) * c := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      simp only [aKer_zero, h5 r ⟨hr.1.le, hr.2⟩]
    rw [h8] at h7
    rw [intervalIntegral.integral_of_le h0.le]
    exact mul_right_cancel₀ hc0 h7
  have h9 := row_end_lt_row_mid s.k_pos hL
  rw [h6 _ hm0, h6 _ hmm] at h9
  exact lt_irrefl _ h9

open RecencyOperator in
/-- The ground states of `L_k` on `[e^{-L}, 1]` are the constants, and in the variable `t = log y`
they are the multiples of `e^{(k-1)t/2}`. -/
lemma Scope.liou_ground {u : ℝ → ℝ} (hu : IsGround s.k (Real.exp (-s.L)) 1 u) :
    ∃ c, (∀ y ∈ Set.Icc (Real.exp (-s.L)) 1, u y = c) ∧
      ∀ t ∈ Set.Icc (-s.L) 0, liou s.k 1 u t = c * invariantMode s.k t := by
  obtain ⟨c, hc⟩ := (isGround_iff (Real.exp_pos _) (Real.exp_lt_one_iff.2 s.neg_L_lt)).1 hu
  refine ⟨c, hc, fun t ht => ?_⟩
  rw [liou_eq _ one_pos, Real.log_one, add_zero,
    hc _ ⟨Real.exp_le_exp.2 ht.1, Real.exp_le_one_iff.2 ht.2⟩, invariantMode, mul_comm]

open RecencyOperator in
/-- **`v_0` overlaps `ψ_0`** (Section 2.3). Let `u` be a ground state of `L_k` on `[e^{-L}, 1]` that
is not zero. Then `u` and `ψ_0` are not orthogonal, where `u` is carried to `L²(dt)` by the unitary
map `(U u)(t) = y^{(k-1)/2} u(y)`, `y = e^t`. -/
theorem Scope.ground_overlap {u : ℝ → ℝ} (hu : IsGround s.k (Real.exp (-s.L)) 1 u)
    (h0 : ∃ y ∈ Set.Icc (Real.exp (-s.L)) 1, u y ≠ 0) :
    ∫ t in Set.Ioc (-s.L) 0, s.ψ 0 t * liou s.k 1 u t ≠ 0 := by
  obtain ⟨c, h1, h2⟩ := s.liou_ground hu
  have hc : c ≠ 0 := by obtain ⟨y, hy, h3⟩ := h0; rwa [← h1 y hy]
  have h3 : ∫ t in Set.Ioc (-s.L) 0, s.ψ 0 t * liou s.k 1 u t =
      c * ∫ t in Set.Ioc (-s.L) 0, s.ψ 0 t * invariantMode s.k t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [h2 t ⟨ht.1.le, ht.2⟩]
    ring
  rw [h3]
  exact mul_ne_zero hc s.invariantMode_overlap

open RecencyOperator in
/-- **`v_0` is a different vector from `ψ_0`** (Section 2.3): for no `k > 0` and no span is the
identity component `ψ_0` a ground state of `L_k`. -/
theorem Scope.psi_zero_ne_ground {u : ℝ → ℝ} (hu : IsGround s.k (Real.exp (-s.L)) 1 u) :
    ¬ s.ψ 0 =ᵐ[lebI (-s.L) 0] liou s.k 1 u := by
  obtain ⟨c, -, h2⟩ := s.liou_ground hu
  intro h
  refine s.psi_zero_ne_invariantMode c (h.trans ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact h2 t ⟨ht.1.le, ht.2⟩

end ScopedMemory
