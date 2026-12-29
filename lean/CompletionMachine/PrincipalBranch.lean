/-
"Ramanujan's Completion Machine", Section 11, the remark "Why the sign and the branch are needed"
after Lemma 11.2: the shorter formula `D_γ(P_χ)(τ) = -C ∫ Θ_χ(z) (z - τ)^{-1/2} dz`, on the vertical
path with the principal branch, holds when `c < 0` and `Re τ < -d/c`, and in the other three cases
of signs it does not hold on any open set.

For `c > 0` and `Re τ < -d/c` the proof is that of the paper: the formula would give `P_χ|γ = 0`.
For `Re τ > -d/c` the paper computes the derivative in `τ̄` of the integral over the part of the
path below the height `Im τ`. Here the heights are separated from `τ`: for a fixed height `y` the
integral `∫_0^y` is holomorphic in `τ`, and by the identity theorem the formula would make it the
same function for all `y` in an interval. So its derivative in `y`, which is a nonzero multiple of
`Θ_χ(-d/c + iy)`, would vanish on this interval.
-/
import CompletionMachine.DefectNonzero
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace CompletionMachine

open Complex MeasureTheory Set Filter Topology CongruenceSubgroup MatrixGroups MulOpposite

/-- Below the real axis and to the left of the cut the principal branch is `-[u]^{-1/2}`. -/
theorem cpow_eq_neg_cutRoot {u : ℂ} (h1 : u.re < 0) (h2 : u.im < 0) :
    u ^ (-(1 / 2) : ℂ) = -cutRoot u := by
  have h0 : u ≠ 0 := by rintro rfl; simp at h1
  have hr : 0 < ‖u‖ := norm_pos_iff.2 h0
  have ha : u.arg < -(Real.pi / 2) := by
    by_contra! h
    rcases Complex.neg_pi_div_two_le_arg_iff.1 h with h | h <;> linarith
  have h3 := cutRoot_polar (r := ‖u‖) (φ := u.arg + 2 * Real.pi) hr
    (by linarith [Complex.neg_pi_lt_arg u, Real.pi_pos]) (by linarith)
  have h4 : cexp (((u.arg + 2 * Real.pi : ℝ) : ℂ) * I) = cexp (u.arg * I) := by
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [h4, Complex.norm_mul_exp_arg_mul_I] at h3
  have h5 : cexp (-(((u.arg + 2 * Real.pi : ℝ) : ℂ) / 2 * I)) = -cexp (-(u.arg / 2 * I)) := by
    rw [show (-(((u.arg + 2 * Real.pi : ℝ) : ℂ) / 2 * I)) = -(u.arg / 2 * I) - Real.pi * I by
      push_cast; ring, Complex.exp_sub_pi_mul_I]
  rw [h3, h5, mul_neg, neg_neg, cpow_def_of_ne_zero h0, Complex.log, Real.rpow_def_of_pos hr,
    ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- A property that holds near `z₀` on a line through `z₀` holds frequently near `z₀`. -/
lemma frequently_of_line {P : ℂ → Prop} {z₀ v : ℂ} (hv : v ≠ 0)
    (h : ∀ᶠ s : ℝ in 𝓝 0, P (z₀ + s * v)) : ∃ᶠ z in 𝓝[≠] z₀, P z := by
  have h1 : Tendsto (fun s : ℝ => z₀ + s * v) (𝓝[≠] 0) (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun s : ℝ => z₀ + s * v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [hv] using hs
  exact h1.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

section Principal

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)

/-- The integral of the shorter formula: `∫ Θ_χ(z) (z - τ)^{-1/2} dz` over the vertical ray from
`-d/c` to `i∞`, on the principal branch. -/
noncomputable def principalInt {f : ℕ} (χ : DirichletCharacter ℂ f) (g : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), unaryTheta (fun n => χ n) (cuspPt g + t * I) *
    ((cuspPt g : ℂ) + t * I - τ) ^ (-(1 / 2) : ℂ) * I

/-- The integral `∫ Θ_χ(z) [z - w]^{-1/2} dz` over the part of the ray below the height `y`. -/
noncomputable def lowerInt {f : ℕ} (χ : DirichletCharacter ℂ f) (g : SL(2, ℤ)) (y : ℝ) (w : ℂ) :
    ℂ := ∫ t in Ioo (0 : ℝ) y, unaryTheta (fun n => χ n) (cuspPt g + t * I) *
      cutRoot (cuspPt g + t * I - w) * I

lemma ray_im (x₀ t : ℝ) (w : ℂ) : ((x₀ : ℂ) + t * I - w).im = t - w.im := by simp

lemma ray_re (x₀ t : ℝ) (w : ℂ) : ((x₀ : ℂ) + t * I - w).re = x₀ - w.re := by simp

omit [NeZero f] in
/-- For `Re τ < -d/c` the two branches agree on the path. -/
theorem principalInt_of_lt (g : SL(2, ℤ)) {τ : ℂ} (h : τ.re < cuspPt g) :
    principalInt χ g τ = periodInt χ g τ := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have h1 : 0 < ((cuspPt g : ℂ) + t * I - τ).re := by rw [ray_re]; linarith
  simp only [cutRoot_eq_cpow (fun h => by rw [h] at h1; exact lt_irrefl _ h1) (Or.inr h1)]

lemma integrable_ray (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) {w : ℂ}
    (hw : w ∈ offRay (cuspPt g.1)) :
    IntegrableOn (fun t : ℝ => unaryTheta (fun n => χ n) (cuspPt g.1 + t * I) *
      cutRoot (cuspPt g.1 + t * I - w) * I) (Ioi 0) :=
  (integrableOn_ray_cusp
    (differentiableOn_unaryTheta (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd)
      fun _ => χ.norm_le_one _)
    (unaryTheta_decay (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd) fun _ => χ.norm_le_one _)
    (unaryTheta_cusp χ hodd g hc 0) hw).mul_const I

/-- For `Re τ > -d/c` the integral on the principal branch is
`I_γ(τ) - 2 ∫_{-d/c}^{-d/c + i Im τ} Θ_χ(z) [z - τ]^{-1/2} dz`. -/
theorem principalInt_of_gt (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) {τ : ℂ}
    (h : cuspPt g.1 < τ.re) :
    principalInt χ g.1 τ = periodInt χ g.1 τ - 2 * lowerInt χ g.1 τ.im τ := by
  have hi := integrable_ray χ hodd g hc (w := τ) (Or.inl h.ne)
  set F : ℝ → ℂ := fun t => unaryTheta (fun n => χ n) (cuspPt g.1 + t * I) *
      cutRoot (cuspPt g.1 + t * I - τ) * I with hF
  have h1 : lowerInt χ g.1 τ.im τ = ∫ t in Ioi (0 : ℝ), (Ioo 0 τ.im).indicator F t := by
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right Ioo_subset_Ioi_self]
    rfl
  have h2 : principalInt χ g.1 τ =
      ∫ t in Ioi (0 : ℝ), (F t - 2 * (Ioo 0 τ.im).indicator F t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h3 : ((cuspPt g.1 : ℂ) + t * I - τ).re < 0 := by rw [ray_re]; linarith
    by_cases h4 : t < τ.im
    · rw [indicator_of_mem (show t ∈ Ioo 0 τ.im from ⟨ht, h4⟩), hF]
      simp only [cpow_eq_neg_cutRoot h3 (by rw [ray_im]; linarith)]
      ring
    · rw [indicator_of_notMem fun h5 => h4 h5.2, hF]
      have h6 : cutRoot (cuspPt g.1 + t * I - τ) =
          ((cuspPt g.1 : ℂ) + t * I - τ) ^ (-(1 / 2) : ℂ) :=
        cutRoot_eq_cpow (fun h => by rw [h] at h3; exact lt_irrefl _ h3)
          (Or.inl (by rw [ray_im]; linarith))
      simp only [h6]
      ring
  rw [h2, integral_sub hi ((hi.indicator measurableSet_Ioo).const_mul 2), integral_const_mul, ← h1]
  rfl

lemma differentiableOn_lowerInt (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (y : ℝ) : DifferentiableOn ℂ (lowerInt χ g.1 y) (offRay (cuspPt g.1)) :=
  differentiableOn_ray_integral_set measurableSet_Ioo Ioo_subset_Ioi_self
    (differentiableOn_unaryTheta (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd)
      fun _ => χ.norm_le_one _)
    (unaryTheta_decay (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd) fun _ => χ.norm_le_one _)
    (unaryTheta_cusp χ hodd g hc 0)

omit [NeZero f] in
/-- `Θ_χ` does not vanish on any segment of a vertical line. -/
lemma unaryTheta_not_zero_on_line (hodd : χ.Odd) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    ¬ ∀ᶠ s : ℝ in 𝓝 0, unaryTheta (fun n => χ n) (z₀ + s * I) = 0 := by
  intro h
  have h1 := ((differentiableOn_unaryTheta (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd)
    fun _ => χ.norm_le_one _).analyticOnNhd isOpen_upper
      ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_upper hz₀
        (frequently_of_line I_ne_zero h)
  refine halfLattice_not_eventually_zero χ hz₀ ?_
  filter_upwards [isOpen_upper.mem_nhds hz₀] with τ hτ
  rw [dirichlet_halfLattice_eq_eichler χ hodd hτ]
  have h2 : ∫ t in Ioi (0 : ℝ), unaryTheta (fun n => χ n) (τ + t * I) *
      (t * I) ^ (-(1 / 2) : ℂ) * I = ∫ _ in Ioi (0 : ℝ), (0 : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h3 : (τ + t * I) ∈ {z : ℂ | 0 < z.im} := by
      have ht' : (0 : ℝ) < t := ht
      have hτ' : 0 < τ.im := hτ
      change 0 < (τ + t * I).im
      simp; linarith
    have h4 : unaryTheta (fun n => χ n) (τ + t * I) = 0 := h1 h3
    simp only [h4, zero_mul]
  rw [h2]; simp

/-- If `y ↦ ∫_0^y Θ_χ(z) [z - w]^{-1/2} dz` over the ray above `-d/c` is constant on an interval
around `y₀ > 0`, then `Θ_χ` vanishes on this part of the ray. So it is not constant. -/
lemma lowerInt_not_constant (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) {w : ℂ}
    (hw : cuspPt g.1 ≠ w.re) {y₀ : ℝ} (hy₀ : 0 < y₀) (C : ℂ) :
    ¬ ∀ᶠ y in 𝓝 y₀, lowerInt χ g.1 y w = C := by
  intro h
  have hi := integrable_ray χ hodd g hc (w := w) (Or.inl hw)
  set F : ℝ → ℂ := fun t => unaryTheta (fun n => χ n) (cuspPt g.1 + t * I) *
      cutRoot (cuspPt g.1 + t * I - w) * I with hF
  have hcont : ContinuousOn F (Ioi 0) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have h1 : (0 : ℝ) < ((cuspPt g.1 : ℂ) + t * I).im := by simpa using ht'
    have h2 : ContinuousAt (unaryTheta fun n => χ n) ((cuspPt g.1 : ℂ) + t * I) :=
      ((differentiableOn_unaryTheta (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd)
        fun _ => χ.norm_le_one _).differentiableAt (isOpen_upper.mem_nhds h1)).continuousAt
    have h3 : ContinuousAt cutRoot ((cuspPt g.1 : ℂ) + t * I - w) :=
      (hasDerivAt_cutRoot (Or.inr (by rw [ray_re]; exact sub_ne_zero.2 hw))).continuousAt
    have h4 : ContinuousAt (fun t : ℝ => (cuspPt g.1 : ℂ) + t * I) t := by fun_prop
    have h5 : ContinuousAt (fun t : ℝ => (cuspPt g.1 : ℂ) + t * I - w) t := by fun_prop
    exact (((ContinuousAt.comp (f := fun t : ℝ => (cuspPt g.1 : ℂ) + t * I) h2 h4).mul
      (ContinuousAt.comp (f := fun t : ℝ => (cuspPt g.1 : ℂ) + t * I - w) h3 h5)).mul
        continuousAt_const).continuousWithinAt
  have key : ∀ᶠ y : ℝ in 𝓝 y₀, unaryTheta (fun n => χ n) (cuspPt g.1 + y * I) = 0 := by
    filter_upwards [h.eventually_nhds, isOpen_Ioi.mem_nhds hy₀] with y hy hy0
    have hy0' : (0 : ℝ) < y := hy0
    have h1 : IntervalIntegrable F volume 0 y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hy0'.le).2 (hi.mono_set Ioc_subset_Ioi_self)
    have h2 := intervalIntegral.integral_hasDerivAt_right h1
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi y hy0)
      ((hcont y hy0).continuousAt (isOpen_Ioi.mem_nhds hy0))
    have h3 : (fun u => ∫ x in (0 : ℝ)..u, F x) =ᶠ[𝓝 y] fun _ => C := by
      filter_upwards [hy, isOpen_Ioi.mem_nhds hy0] with u hu hu0
      rw [intervalIntegral.integral_of_le (le_of_lt hu0), integral_Ioc_eq_integral_Ioo]
      exact hu
    have h4 := h2.unique ((hasDerivAt_const y C).congr_of_eventuallyEq h3)
    have h5 : cutRoot (cuspPt g.1 + y * I - w) ≠ 0 := cutRoot_ne_zero fun h => hw (by
      have := ray_re (cuspPt g.1) y w
      rw [h] at this; exact (sub_eq_zero.1 this.symm))
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right I_ne_zero)).resolve_right h5
  refine unaryTheta_not_zero_on_line χ hodd (z₀ := cuspPt g.1 + y₀ * I) (by simpa using hy₀) ?_
  have h6 : Tendsto (fun s : ℝ => y₀ + s) (𝓝 0) (𝓝 y₀) := by
    have : Continuous fun s : ℝ => y₀ + s := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h6.eventually key] with s hs
  rw [← hs]; congr 1; push_cast; ring

/-- For `c > 0` and `Re τ < -d/c` the shorter formula does not hold near any point. -/
lemma principal_fails_left (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : 0 < g.1.1 1 0)
    {U : Set UpperHalfPlane} (hU : IsOpen U) {τ₀ : UpperHalfPlane} (hτ₀ : τ₀ ∈ U)
    (hx : (τ₀ : ℂ).re < cuspPt g.1) :
    ¬ ∀ τ ∈ U, defect (halfProj χ) g τ = -eichlerC * principalInt χ g.1 τ := by
  intro h
  have hc' : (0 : ℝ) < g.1.1 1 0 := by exact_mod_cast hc
  have h1 : ∀ᶠ τ in 𝓝 τ₀, halfProj χ (g • τ) = 0 := by
    have ho : IsOpen {τ : UpperHalfPlane | (τ : ℂ).re < cuspPt g.1} :=
      isOpen_lt (continuous_re.comp UpperHalfPlane.continuous_coe) continuous_const
    filter_upwards [hU.mem_nhds hτ₀, ho.mem_nhds hx] with τ h1 h2
    have h2' : (τ : ℂ).re < cuspPt g.1 := h2
    have hre : (cocyc g.1 τ).re < 0 := by
      have : (cocyc g.1 τ).re = (g.1.1 1 0 : ℝ) * ((τ : ℂ).re - cuspPt g.1) := by
        rw [cocyc_eq_cusp hc.ne']; simp
      rw [this]; exact mul_neg_of_pos_of_neg hc' (sub_neg.2 h2')
    have h3 := h τ h1
    rw [principalInt_of_lt χ _ h2'] at h3
    have h4 := eichler_defect χ hodd g hc.ne' τ hre.ne
    rw [Real.sign_of_neg hre] at h4
    push_cast at h4
    have h5 : defect (halfProj χ) g τ = (op g • halfProj χ) τ - halfProj χ τ := rfl
    rw [h5] at h3
    have h6 : (op g • halfProj χ) τ = 0 := by linear_combination h3 / 2 + h4 / 2
    rw [slash_apply] at h6
    exact (mul_eq_zero.1 h6).resolve_left (inv_ne_zero (Units.ne_zero _))
  have h2 : Tendsto (fun w : UpperHalfPlane => g.1⁻¹ • w) (𝓝 (g.1 • τ₀)) (𝓝 τ₀) := by
    have h3 : Continuous fun w : UpperHalfPlane => g.1⁻¹ • w :=
      continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g.1⁻¹)
    have : Tendsto (fun w : UpperHalfPlane => g.1⁻¹ • w) (𝓝 (g.1 • τ₀)) (𝓝 (g.1⁻¹ • g.1 • τ₀)) :=
      h3.tendsto (g.1 • τ₀)
    rwa [inv_smul_smul] at this
  refine halfLattice_not_eventually_zero χ (g.1 • τ₀ : UpperHalfPlane).im_pos ?_
  rw [EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq, eventually_map]
  filter_upwards [h2.eventually h1] with w hw
  have : g • (g.1⁻¹ • w) = w := smul_inv_smul g.1 w
  rw [this] at hw
  exact hw

/-- For `Re τ > -d/c` the shorter formula does not hold near any point. -/
lemma principal_fails_right (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    {U : Set UpperHalfPlane} (hU : IsOpen U) {τ₀ : UpperHalfPlane} (hτ₀ : τ₀ ∈ U)
    (hx : cuspPt g.1 < (τ₀ : ℂ).re) :
    ¬ ∀ τ ∈ U, defect (halfProj χ) g τ = -eichlerC * principalInt χ g.1 τ := by
  intro h
  have hC : eichlerC ≠ 0 := by
    rw [eichlerC]
    refine div_ne_zero (fun h => I_ne_zero ((cpow_eq_zero_iff _ _).1 h).1) ?_
    exact ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  have hsign : ∀ τ : UpperHalfPlane, cuspPt g.1 < (τ : ℂ).re →
      (cocyc g.1 τ).re ≠ 0 ∧ Real.sign (cocyc g.1 τ).re = Real.sign (g.1.1 1 0 : ℝ) := by
    intro τ hτ
    have : (cocyc g.1 τ).re = (g.1.1 1 0 : ℝ) * ((τ : ℂ).re - cuspPt g.1) := by
      rw [cocyc_eq_cusp hc]; simp
    rw [this]
    have h2 : 0 < (τ : ℂ).re - cuspPt g.1 := sub_pos.2 hτ
    rcases lt_or_gt_of_ne hc with h3 | h3
    · have h4 : (g.1.1 1 0 : ℝ) < 0 := by exact_mod_cast h3
      have h5 := mul_neg_of_neg_of_pos h4 h2
      exact ⟨h5.ne, by rw [Real.sign_of_neg h5, Real.sign_of_neg h4]⟩
    · have h4 : (0 : ℝ) < (g.1.1 1 0 : ℝ) := by exact_mod_cast h3
      have h5 := mul_pos h4 h2
      exact ⟨h5.ne', by rw [Real.sign_of_pos h5, Real.sign_of_pos h4]⟩
  -- the formula gives the integral over the lower part of the path as a holomorphic function `H`
  set P : ℂ → ℂ := halfLattice fun n => χ n with hP
  set ε : ℂ := (Real.sign (g.1.1 1 0 : ℝ) : ℂ) with hε
  set H : ℂ → ℂ := fun w => (ε * (P w - eichlerC * periodInt χ g.1 w) - P w +
    eichlerC * periodInt χ g.1 w) / (2 * eichlerC) with hH
  have hL : ∀ τ ∈ U, cuspPt g.1 < (τ : ℂ).re → lowerInt χ g.1 (τ : ℂ).im τ = H τ := by
    intro τ hτ hτx
    have h3 := h τ hτ
    have h4 := eichler_defect χ hodd g hc τ (hsign τ hτx).1
    rw [(hsign τ hτx).2] at h4
    have h5 : defect (halfProj χ) g τ = (op g • halfProj χ) τ - halfProj χ τ := rfl
    rw [h5, h4, principalInt_of_gt χ hodd g hc hτx] at h3
    have h6 : halfProj χ τ = P τ := rfl
    rw [h6] at h3
    rw [hH, eq_div_iff (mul_ne_zero two_ne_zero hC)]
    linear_combination -h3
  obtain ⟨r, hr, hB⟩ : ∃ r > 0, Metric.ball (τ₀ : ℂ) r ⊆
      ((↑) '' U : Set ℂ) ∩ {z : ℂ | cuspPt g.1 < z.re} := by
    refine Metric.isOpen_iff.1 ((UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU).inter
      (isOpen_lt continuous_const continuous_re)) _ ⟨mem_image_of_mem _ hτ₀, hx⟩
  have hB1 : ∀ z ∈ Metric.ball (τ₀ : ℂ) r,
      0 < z.im ∧ cuspPt g.1 < z.re ∧ lowerInt χ g.1 z.im z = H z := by
    intro z hz
    obtain ⟨⟨τ, hτ, rfl⟩, h2⟩ := hB hz
    exact ⟨τ.im_pos, h2, hL τ hτ h2⟩
  have hoff : Metric.ball (τ₀ : ℂ) r ⊆ offRay (cuspPt g.1) := fun z hz => Or.inl (hB1 z hz).2.1.ne
  have hup : Metric.ball (τ₀ : ℂ) r ⊆ {z | 0 < z.im} := fun z hz => (hB1 z hz).1
  have hHd : DifferentiableOn ℂ H (Metric.ball (τ₀ : ℂ) r) := by
    have e1 := (differentiableOn_halfLattice χ).mono hup
    have e2 := (differentiableOn_periodInt χ hodd g hc).mono hoff
    exact (((((e1.sub (e2.const_mul _)).const_mul _).sub e1).add (e2.const_mul _)).div_const _)
  refine lowerInt_not_constant χ hodd g hc hx.ne τ₀.im_pos (H τ₀) ?_
  filter_upwards [Metric.ball_mem_nhds (τ₀ : ℂ).im hr] with y hy
  set z₁ : ℂ := (τ₀ : ℂ) + ((y - (τ₀ : ℂ).im : ℝ) : ℂ) * I with hz₁
  have hz1im : z₁.im = y := by rw [hz₁]; simp
  have hz1 : z₁ ∈ Metric.ball (τ₀ : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, hz₁, add_sub_cancel_left, norm_mul, norm_I, mul_one,
      norm_real, ← dist_eq_norm]
    exact hy
  have heq := ((differentiableOn_lowerInt χ hodd g hc y).mono hoff
    |>.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hHd.analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected hz1
        (frequently_of_line one_ne_zero (by
          have h3 : Tendsto (fun s : ℝ => z₁ + s * 1) (𝓝 0) (𝓝 z₁) := by
            have : Continuous fun s : ℝ => z₁ + s * 1 := by fun_prop
            simpa using this.tendsto 0
          filter_upwards [h3.eventually (Metric.isOpen_ball.mem_nhds hz1)] with s hs
          have h4 := (hB1 _ hs).2.2
          have h5 : (z₁ + s * 1).im = y := by rw [add_im, hz1im]; simp
          rwa [h5] at h4))
  exact heq (Metric.mem_ball_self hr)

/-- **Section 11**, first remark after Lemma 11.2. Let `c ≠ 0` and let `U` be an open subset of the
upper half-plane that does not meet the line `Re τ = -d/c`. The shorter formula
`D_γ(P_χ)(τ) = -C ∫ Θ_χ(z) (z - τ)^{-1/2} dz`, with the principal branch, holds on `U` exactly when
`c < 0` and `Re τ < -d/c` for all `τ ∈ U`. So it holds on no nonempty open set in the other three
cases of signs. -/
theorem principal_formula_iff (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    {U : Set UpperHalfPlane} (hU : IsOpen U) (hUx : ∀ τ ∈ U, (τ : ℂ).re ≠ cuspPt g.1) :
    (∀ τ ∈ U, defect (halfProj χ) g τ = -eichlerC * principalInt χ g.1 τ) ↔
      ∀ τ ∈ U, g.1.1 1 0 < 0 ∧ (τ : ℂ).re < cuspPt g.1 := by
  constructor
  · intro h τ hτ
    rcases lt_or_gt_of_ne (hUx τ hτ) with hx | hx
    · refine ⟨?_, hx⟩
      by_contra hc2
      exact principal_fails_left χ hodd g (lt_of_le_of_ne (not_lt.1 hc2) hc.symm) hU hτ hx h
    · exact absurd h (principal_fails_right χ hodd g hc hU hτ hx)
  · exact fun h τ hτ => defect_halfProj_principal χ hodd g (h τ hτ).1 τ (h τ hτ).2

end Principal

end CompletionMachine
