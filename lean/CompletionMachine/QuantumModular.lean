/-
"Ramanujan's Completion Machine", Section 11: the holomorphy of `I_γ` and Lemma 11.3(2),(3), the
transformation law of the radial limits of `P_χ` and the radial defect.

The law is the limit of Lemma 11.2 along `τ = x + it`, `t ↓ 0`, as in the paper. The factor
`j_χ(γ, x)` is defined as `sgn(cx + d)` times the radial limit of `J_χ`. `J_χ(γ, z)` has the same
limit when `z` tends to `x` in the upper half-plane in any way, and this gives the cocycle property.
-/
import CompletionMachine.EichlerDefect
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

namespace CompletionMachine

open Complex MeasureTheory Set Filter Topology CongruenceSubgroup MatrixGroups MulOpposite

/-! ### `I_γ` is holomorphic -/

section Holomorphic

/-- The complement of the closed vertical ray `x₀ + i[0, ∞)`. -/
def offRay (x₀ : ℝ) : Set ℂ := {w | x₀ ≠ w.re ∨ w.im < 0}

lemma isOpen_offRay (x₀ : ℝ) : IsOpen (offRay x₀) :=
  (isOpen_ne_fun continuous_const continuous_re).union (isOpen_lt continuous_im continuous_const)

lemma cutRoot_ne_zero {u : ℂ} (h : u ≠ 0) : cutRoot u ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cutRoot]
  exact (Real.rpow_pos_of_pos (norm_pos_iff.2 h) _).ne'

/-- The derivative of the branch is `-[u]^{-1/2}/(2u)`. -/
lemma hasDerivAt_cutRoot {u : ℂ} (h : 0 < u.im ∨ u.re ≠ 0) :
    HasDerivAt cutRoot (-(cutRoot u / (2 * u))) u := by
  have h0 : u ≠ 0 := by rintro rfl; simp at h
  have hd := (differentiableAt_cutRoot h).hasDerivAt
  have h1 : HasDerivAt (fun w => cutRoot w ^ 2)
      (((2 : ℕ) : ℂ) * cutRoot u ^ 1 * deriv cutRoot u) u := hd.fun_pow 2
  have h2 : HasDerivAt (fun w => cutRoot w ^ 2) (-(u ^ 2)⁻¹) u := by
    simp only [cutRoot_sq]; exact hasDerivAt_inv h0
  have h3 := h1.unique h2
  have h4 := cutRoot_ne_zero h0
  have h5 := cutRoot_sq u
  refine hd.congr_deriv ?_
  rw [pow_one, Nat.cast_ofNat] at h3
  have h6 : (u ^ 2)⁻¹ = cutRoot u ^ 2 / u := by rw [h5]; field_simp
  rw [h6] at h3
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero h4) ?_
  rw [h3]; field_simp

lemma ray_sub_ok {x₀ : ℝ} {w : ℂ} (hw : w ∈ offRay x₀) {t : ℝ} (ht : 0 < t) :
    0 < ((x₀ : ℂ) + t * I - w).im ∨ ((x₀ : ℂ) + t * I - w).re ≠ 0 := by
  rcases hw with h | h
  · right; simpa [sub_eq_zero] using h
  · left
    have e : ((x₀ : ℂ) + t * I - w).im = t - w.im := by simp
    rw [e]; linarith

/-- For `F` holomorphic on the upper half-plane with exponential decay at `i∞` and the limit `0` at
the cusp `x₀`, the integral `∫ F(z) [z - w]^{-1/2} dz` over a part `S` of the vertical ray above
`x₀` is a holomorphic function of `w` off this ray. -/
theorem differentiableOn_ray_integral_set {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.im})
    (hdecay : ∀ y₀ > 0, ∃ K, ∀ z : ℂ, y₀ ≤ z.im → ‖F z‖ ≤ K * Real.exp (-(2 * Real.pi * z.im)))
    {x₀ : ℝ} (hcusp : Tendsto F (𝓝[sectorNear 0 x₀] (x₀ : ℂ)) (𝓝 0)) :
    DifferentiableOn ℂ (fun w => ∫ t in S, F (x₀ + t * I) *
      cutRoot (x₀ + t * I - w) * I) (offRay x₀) := by
  intro w hw
  obtain ⟨C, hC0, hC⟩ := exists_ray_bound hdecay hcusp
  obtain ⟨d, hd, hdist⟩ := exists_ray_dist hw
  have hdist' : ∀ v ∈ Metric.ball w (d / 2), ∀ t : ℝ, 0 < t →
      d / 2 ≤ ‖(x₀ : ℂ) + t * I - v‖ := fun v hv t ht => by
    have h1 := hdist t ht
    have h2 : ‖v - w‖ < d / 2 := by rwa [← dist_eq_norm]
    have h3 := norm_sub_norm_le ((x₀ : ℂ) + t * I - w) (v - w)
    rw [show (x₀ : ℂ) + t * I - w - (v - w) = x₀ + t * I - v by ring] at h3
    linarith
  have hs : Metric.ball w (d / 2) ∩ offRay x₀ ∈ 𝓝 w :=
    Filter.inter_mem (Metric.ball_mem_nhds w (by positivity)) ((isOpen_offRay x₀).mem_nhds hw)
  have hint : ∀ v ∈ offRay x₀, IntegrableOn (fun t : ℝ => F (x₀ + t * I) *
      cutRoot (x₀ + t * I - v) * I) S := fun v hv =>
    IntegrableOn.mono_set ((integrableOn_ray_cusp hF hdecay hcusp hv).mul_const I) hS0
  set F' : ℂ → ℝ → ℂ := fun v t => F (x₀ + t * I) *
    (cutRoot (x₀ + t * I - v) / (2 * (x₀ + t * I - v))) * I with hF'
  have hmeas : AEStronglyMeasurable (F' w) (volume.restrict S) := by
    have h1 : ContinuousOn (fun t : ℝ => (2 * ((x₀ : ℂ) + t * I - w))⁻¹) S := by
      refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
      refine mul_ne_zero two_ne_zero (norm_pos_iff.1 (hd.trans_le (hdist t (hS0 ht))))
    refine ((hint w hw).aestronglyMeasurable.mul
      (h1.aestronglyMeasurable hS)).congr ?_
    refine Eventually.of_forall fun t => ?_
    simp only [Pi.mul_apply, hF']; rw [div_eq_mul_inv]; ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v (t : ℝ) => F (x₀ + t * I) * cutRoot (x₀ + t * I - v) * I) (F' := F')
    (μ := volume.restrict S)
    (bound := fun t => C * ((d / 2) ^ (-(1 / 2) : ℝ) / d) * Real.exp (-(2 * Real.pi) * t))
    hs ?_ (hint w hw) hmeas ?_ ?_ ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · filter_upwards [(isOpen_offRay x₀).mem_nhds hw] with v hv
    exact (hint v hv).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hS] with t htS v hv
    have ht : 0 < t := hS0 htS
    have h1 := hdist' v hv.1 t ht
    have h2 : 0 < d / 2 := by positivity
    rw [hF', norm_mul, norm_I, mul_one, norm_mul, norm_div, norm_cutRoot, norm_mul,
      Complex.norm_ofNat]
    have h3 : ‖(x₀ : ℂ) + t * I - v‖ ^ (-(1 / 2) : ℝ) ≤ (d / 2) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos h2 h1 (by norm_num)
    have h4 : d ≤ 2 * ‖(x₀ : ℂ) + t * I - v‖ := by linarith
    calc _ ≤ C * Real.exp (-(2 * Real.pi) * t) * ((d / 2) ^ (-(1 / 2) : ℝ) / d) := by
          gcongr; exact hC t ht
      _ = _ := by ring
  · exact IntegrableOn.mono_set
      ((exp_neg_integrableOn_Ioi 0 (b := 2 * Real.pi) (by positivity)).const_mul _) hS0
  · filter_upwards [ae_restrict_mem hS] with t htS v hv
    have ht : 0 < t := hS0 htS
    have h1 := hasDerivAt_cutRoot (ray_sub_ok hv.2 ht)
    have h2 : HasDerivAt (fun v => (x₀ : ℂ) + t * I - v) (-1) v :=
      (hasDerivAt_id v).const_sub _
    have h3 := HasDerivAt.comp v h1 h2
    refine ((h3.const_mul (F (x₀ + t * I))).mul_const I).congr_deriv ?_
    rw [hF']; ring

/-- The case of the whole ray. -/
theorem differentiableOn_ray_integral {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.im})
    (hdecay : ∀ y₀ > 0, ∃ K, ∀ z : ℂ, y₀ ≤ z.im → ‖F z‖ ≤ K * Real.exp (-(2 * Real.pi * z.im)))
    {x₀ : ℝ} (hcusp : Tendsto F (𝓝[sectorNear 0 x₀] (x₀ : ℂ)) (𝓝 0)) :
    DifferentiableOn ℂ (fun w => ∫ t in Ioi (0 : ℝ), F (x₀ + t * I) *
      cutRoot (x₀ + t * I - w) * I) (offRay x₀) :=
  differentiableOn_ray_integral_set measurableSet_Ioi subset_rfl hF hdecay hcusp

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)

/-- **Section 11**, after equation (17): `I_γ` is holomorphic on `ℂ ∖ (-d/c + i[0, ∞))`. -/
theorem differentiableOn_periodInt (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) :
    DifferentiableOn ℂ (periodInt χ g.1) (offRay (cuspPt g.1)) :=
  differentiableOn_ray_integral
    (differentiableOn_unaryTheta (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd)
      fun _ => χ.norm_le_one _)
    (unaryTheta_decay (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd) fun _ => χ.norm_le_one _)
    (unaryTheta_cusp χ hodd g hc 0)

/-- **Section 11**, after equation (17), and **Lemma 11.3**(3): the restriction of `I_γ` to the
real axis is real-analytic at every `x ≠ -d/c`. -/
theorem analyticAt_periodInt (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) {x : ℝ}
    (hx : x ≠ cuspPt g.1) : AnalyticAt ℝ (fun y : ℝ => periodInt χ g.1 y) x := by
  have h1 : AnalyticAt ℂ (periodInt χ g.1) x :=
    (differentiableOn_periodInt χ hodd g hc).analyticAt
      ((isOpen_offRay _).mem_nhds (Or.inl (by simpa using hx.symm)))
  exact h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt x)

omit [NeZero f] in
/-- **Section 11**, after equation (17): for real `x` the branch in `I_γ(x)` is the principal
one. -/
theorem periodInt_real (g : SL(2, ℤ)) (x : ℝ) :
    periodInt χ g x = ∫ t in Ioi (0 : ℝ), unaryTheta (fun n => χ n) (cuspPt g + t * I) *
      ((cuspPt g : ℂ) + t * I - x) ^ (-(1 / 2) : ℂ) * I := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have him : ((cuspPt g : ℂ) + t * I - x).im = t := by simp
  have : cutRoot (cuspPt g + t * I - x) = ((cuspPt g : ℂ) + t * I - x) ^ (-(1 / 2) : ℂ) :=
    cutRoot_eq_cpow (fun h => ht0.ne (by rw [← him, h, zero_im]))
      (Or.inl (by rw [him]; exact ht0.le))
  simp only [this]

end Holomorphic

/-! ### The factor `j_χ` -/

/-- The value `cx + d` at a real point. -/
def realCocyc (g : SL(2, ℤ)) (x : ℝ) : ℝ := (g.1 1 0 : ℝ) * x + (g.1 1 1 : ℝ)

/-- The action `γx = (ax + b)/(cx + d)` on the real line. For `cx + d = 0` the value is `0`; the
statements exclude this case. -/
noncomputable def realAct (g : SL(2, ℤ)) (x : ℝ) : ℝ :=
  ((g.1 0 0 : ℝ) * x + (g.1 0 1 : ℝ)) / realCocyc g x

/-- The points of the upper half-plane that tend to the real point `x`. -/
noncomputable def nearReal (x : ℝ) : Filter UpperHalfPlane :=
  comap ((↑) : UpperHalfPlane → ℂ) (𝓝 (x : ℂ))

lemma cocyc_real (g : SL(2, ℤ)) (x : ℝ) : cocyc g x = (realCocyc g x : ℂ) := by
  rw [cocyc, realCocyc]; push_cast; rfl

lemma realCocyc_ne_zero_iff {g : SL(2, ℤ)} (hc : g.1 1 0 ≠ 0) (x : ℝ) :
    realCocyc g x ≠ 0 ↔ x ≠ cuspPt g := by
  have h : (g.1 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  rw [Ne, Ne, not_iff_not, realCocyc, cuspPt, eq_div_iff h]
  constructor <;> intro h1 <;> linarith

lemma realCocyc_mul (g h : SL(2, ℤ)) {x : ℝ} (hx : realCocyc h x ≠ 0) :
    realCocyc (g * h) x = realCocyc g (realAct h x) * realCocyc h x := by
  rw [realCocyc, realCocyc, realAct, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, add_mul, mul_div_assoc',
    div_mul_cancel₀ _ hx, realCocyc]
  push_cast; ring

lemma realAct_mul (g h : SL(2, ℤ)) {x : ℝ} (hx : realCocyc h x ≠ 0)
    (hgx : realCocyc g (realAct h x) ≠ 0) : realAct (g * h) x = realAct g (realAct h x) := by
  change _ / realCocyc (g * h) x = _ / realCocyc g (realAct h x)
  rw [realCocyc_mul g h hx, div_eq_div_iff (mul_ne_zero hgx hx) hgx]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have : (g.1 0 0 * realAct h x + g.1 0 1) * realCocyc h x =
      (g.1 0 0 : ℝ) * (h.1 0 0 * x + h.1 0 1) + g.1 0 1 * realCocyc h x := by
    rw [realAct]; field_simp
  rw [← mul_assoc, mul_right_comm, this]
  congr 1
  rw [realCocyc]; push_cast; ring

lemma tendsto_vertical (x : ℝ) :
    Tendsto (fun t : ℝ => UpperHalfPlane.ofComplex (x + t * I)) (𝓝[>] 0) (nearReal x) := by
  rw [nearReal, tendsto_comap_iff]
  have h : Continuous fun t : ℝ => (x : ℂ) + t * I := by fun_prop
  have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [ofReal_zero, zero_mul, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using ht0)]

instance (x : ℝ) : (nearReal x).NeBot := (tendsto_vertical x).neBot

lemma tendsto_coe_nearReal (x : ℝ) :
    Tendsto ((↑) : UpperHalfPlane → ℂ) (nearReal x) (𝓝 (x : ℂ)) := tendsto_comap

lemma tendsto_smul_nearReal (g : SL(2, ℤ)) {x : ℝ} (hx : realCocyc g x ≠ 0) :
    Tendsto (fun z : UpperHalfPlane => g • z) (nearReal x) (nearReal (realAct g x)) := by
  rw [nearReal, nearReal, tendsto_comap_iff]
  have h0 : cocyc g (x : ℂ) ≠ 0 := by rw [cocyc_real]; exact ofReal_ne_zero.2 hx
  have h1 : ContinuousAt (fun z : ℂ => ((g.1 0 0 : ℂ) * z + (g.1 0 1 : ℂ)) / cocyc g z) x := by
    refine ContinuousAt.div (by fun_prop) ?_ h0
    unfold cocyc; fun_prop
  have h2 := h1.tendsto.comp (tendsto_coe_nearReal x)
  have e : ((g.1 0 0 : ℂ) * x + (g.1 0 1 : ℂ)) / cocyc g (x : ℂ) = (realAct g x : ℂ) := by
    rw [cocyc_real, realAct]; push_cast; rfl
  rw [e] at h2
  exact h2.congr fun z => (coe_smul_eq g z).symm

section Radial

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)

/-- `ε_γ(x) = 1` for `cx + d > 0` and `-i sgn(c)` for `cx + d < 0`. -/
noncomputable def epsG (g : SL(2, ℤ)) (x : ℝ) : ℂ :=
  if 0 < realCocyc g x then 1 else -I * Real.sign (g.1 1 0)

omit [NeZero f] in
/-- For `c ≠ 0` and `cx + d ≠ 0`, `J_χ(γ, z)` has the limit
`sgn(cx + d) ν_χ(γ) ε_γ(x) |cx + d|^{1/2}` as `z` tends to `x` in the upper half-plane. -/
theorem tendsto_jChi_real (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) {x : ℝ}
    (hx : realCocyc g.1 x ≠ 0) :
    Tendsto (fun z : UpperHalfPlane => (jChi χ g z : ℂ)) (nearReal x)
      (𝓝 (Real.sign (realCocyc g.1 x) *
        (nuChi χ g * epsG g.1 x * (|realCocyc g.1 x| ^ (1 / 2 : ℝ) : ℝ)))) := by
  set D := realCocyc g.1 x with hD
  have hcont : Tendsto (fun z : UpperHalfPlane => cocyc g.1 z) (nearReal x) (𝓝 (D : ℂ)) := by
    have h1 : Continuous (cocyc g.1) := by unfold cocyc; fun_prop
    have h2 := (h1.tendsto (x : ℂ)).comp (tendsto_coe_nearReal x)
    rwa [cocyc_real] at h2
  have him : ∀ z : UpperHalfPlane, (cocyc g.1 z).im = (g.1.1 1 0 : ℝ) * (z : ℂ).im := fun z => by
    simp [cocyc]
  suffices h : Tendsto (fun z : UpperHalfPlane => cocyc g.1 z ^ (1 / 2 : ℂ)) (nearReal x)
      (𝓝 (Real.sign D * (epsG g.1 x * (|D| ^ (1 / 2 : ℝ) : ℝ)))) by
    refine ((h.const_mul (nuChi χ g)).congr fun z => (jChi_eq_nu χ g z).symm).trans (le_of_eq ?_)
    congr 1; ring
  rcases lt_or_gt_of_ne hx with h | h
  · -- `cx + d < 0`: the limit from one side of the cut
    have hlog : ∀ s : ℝ, Tendsto (fun z : UpperHalfPlane => Complex.log (cocyc g.1 z)) (nearReal x)
        (𝓝 (Real.log ‖(D : ℂ)‖ + s * Real.pi * I)) →
        Tendsto (fun z : UpperHalfPlane => cocyc g.1 z ^ (1 / 2 : ℂ)) (nearReal x)
          (𝓝 ((|D| ^ (1 / 2 : ℝ) : ℝ) * cexp (s * (Real.pi / 2 * I)))) := fun s hs => by
      have h1 := (Complex.continuous_exp.tendsto _).comp (hs.mul_const (1 / 2 : ℂ))
      refine (h1.congr fun z => ?_).trans (le_of_eq ?_)
      · rw [Function.comp_apply, cpow_def_of_ne_zero (cocyc_ne_zero g.1 z.im_pos)]
      · congr 1
        rw [Real.rpow_def_of_pos (abs_pos.2 hx), ofReal_exp, ← Complex.exp_add, norm_real,
          Real.norm_eq_abs]
        congr 1; push_cast; ring
    have heps : epsG g.1 x = -I * Real.sign (g.1.1 1 0) := ite_eq_right (not_lt.2 h.le)
    rw [heps, Real.sign_of_neg h]
    have hD1 : (D : ℂ).re < 0 := by simpa using h
    have hD2 : (D : ℂ).im = 0 := ofReal_im D
    rcases lt_or_gt_of_ne hc with h1 | h1
    · have hc1 : (g.1.1 1 0 : ℝ) < 0 := by exact_mod_cast h1
      have h2 : Tendsto (fun z : UpperHalfPlane => cocyc g.1 z) (nearReal x)
          (𝓝[{z : ℂ | z.im < 0}] (D : ℂ)) := tendsto_nhdsWithin_iff.2
        ⟨hcont, Eventually.of_forall fun z => by
          change (cocyc g.1 z).im < 0
          rw [him]; exact mul_neg_of_neg_of_pos hc1 z.im_pos⟩
      have h3 := (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hD1 hD2).comp h2
      refine (hlog (-1) (h3.trans (le_of_eq ?_))).trans (le_of_eq ?_)
      · congr 1; push_cast; ring
      · congr 1
        rw [Real.sign_of_neg hc1, show ((-1 : ℝ) : ℂ) * (Real.pi / 2 * I) = -Real.pi / 2 * I by
          push_cast; ring, Complex.exp_neg_pi_div_two_mul_I]
        push_cast; ring
    · have hc1 : 0 < (g.1.1 1 0 : ℝ) := by exact_mod_cast h1
      have h2 : Tendsto (fun z : UpperHalfPlane => cocyc g.1 z) (nearReal x)
          (𝓝[{z : ℂ | 0 ≤ z.im}] (D : ℂ)) := tendsto_nhdsWithin_iff.2
        ⟨hcont, Eventually.of_forall fun z => by
          change 0 ≤ (cocyc g.1 z).im
          rw [him]; exact (mul_pos hc1 z.im_pos).le⟩
      have h3 := (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hD1 hD2).comp h2
      refine (hlog 1 (h3.trans (le_of_eq ?_))).trans (le_of_eq ?_)
      · congr 1; push_cast; ring
      · congr 1
        rw [Real.sign_of_pos hc1, show ((1 : ℝ) : ℂ) * (Real.pi / 2 * I) = Real.pi / 2 * I by
          push_cast; ring, Complex.exp_pi_div_two_mul_I]
        push_cast; ring
  · -- `cx + d > 0`: the principal branch is continuous
    have h1 : ContinuousAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) (D : ℂ) :=
      continuousAt_id.cpow continuousAt_const (ofReal_mem_slitPlane.2 h)
    refine (h1.tendsto.comp hcont).trans (le_of_eq ?_)
    have heps : epsG g.1 x = 1 := ite_eq_left h
    congr 1
    rw [heps, Real.sign_of_pos h, abs_of_pos h, ofReal_cpow h.le]
    push_cast; ring

omit [NeZero f] in
lemma nuChi_ne_zero (g : Gamma0 (4 * f ^ 2)) : nuChi χ g ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_nuChi]; exact one_ne_zero

lemma epsG_ne_zero {g : SL(2, ℤ)} (hc : g.1 1 0 ≠ 0) (x : ℝ) : epsG g x ≠ 0 := by
  rw [epsG]
  split_ifs
  · exact one_ne_zero
  · refine mul_ne_zero (neg_ne_zero.2 I_ne_zero) (ofReal_ne_zero.2 fun h => ?_)
    rw [Real.sign_eq_zero_iff] at h
    exact hc (by exact_mod_cast h)

lemma sign_mul_self {r : ℝ} (hr : r ≠ 0) : (Real.sign r : ℂ) * Real.sign r = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero r hr with h | h <;> rw [h] <;> push_cast <;> ring

lemma sign_mul_eq {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    Real.sign (r * s) = Real.sign r * Real.sign s := by
  rcases lt_or_gt_of_ne hr with h | h <;> rcases lt_or_gt_of_ne hs with h' | h'
  · rw [Real.sign_of_neg h, Real.sign_of_neg h', Real.sign_of_pos (mul_pos_of_neg_of_neg h h')]
    norm_num
  · rw [Real.sign_of_neg h, Real.sign_of_pos h', Real.sign_of_neg (mul_neg_of_neg_of_pos h h')]
    norm_num
  · rw [Real.sign_of_pos h, Real.sign_of_neg h', Real.sign_of_neg (mul_neg_of_pos_of_neg h h')]
    norm_num
  · rw [Real.sign_of_pos h, Real.sign_of_pos h', Real.sign_of_pos (mul_pos h h')]
    norm_num

omit [NeZero f] in
/-- For `c = 0` the factor `J_χ(γ, z)` is the constant `d = ±1`. -/
lemma jChi_translation (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 = 0)
    (z : UpperHalfPlane) : (jChi χ g z : ℂ) = (g.1.1 1 1 : ℂ) := by
  have h4 : Function.Periodic jacobiTheta 2 := fun x => by rw [add_comm, jacobiTheta_two_add]
  have h1 : ((g.1 • z : UpperHalfPlane) : ℂ) = z + ((g.1.1 0 1 * g.1.1 1 1 : ℤ) : ℂ) := by
    rw [coe_smul_eq, cocyc_of_lowerLeft hc]
    rcases diag_of_lowerLeft hc with h | h <;> rw [h.1, h.2] <;> push_cast <;> ring
  have h3 : jacobiTheta (2 * (g.1 • z : UpperHalfPlane)) = jacobiTheta (2 * z) := by
    rw [h1, mul_add, mul_comm (2 : ℂ) ((_ : ℤ) : ℂ)]
    exact h4.int_mul _ _
  rw [coe_jChi, h3, div_self (theta_two_ne_zero z), mul_one]
  rcases diag_of_lowerLeft hc with h | h <;> rw [h.2]
  · simp
  · push_cast; rw [hodd]

omit [NeZero f] in
/-- `J_χ(γ, z)` has a nonzero limit as `z` tends to a real `x` with `cx + d ≠ 0` in the upper
half-plane. -/
lemma exists_jChi_real (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) {x : ℝ} (hx : realCocyc g.1 x ≠ 0) :
    ∃ ℓ : ℂ, ℓ ≠ 0 ∧
      Tendsto (fun z : UpperHalfPlane => (jChi χ g z : ℂ)) (nearReal x) (𝓝 ℓ) := by
  by_cases hc : g.1.1 1 0 = 0
  · refine ⟨(g.1.1 1 1 : ℂ), ?_, ?_⟩
    · rcases diag_of_lowerLeft hc with h | h <;> rw [h.2] <;> norm_num
    · simp only [jChi_translation χ hodd g hc]; exact tendsto_const_nhds
  · refine ⟨_, ?_, tendsto_jChi_real χ g hc hx⟩
    refine mul_ne_zero (fun h => ?_) (mul_ne_zero (mul_ne_zero (nuChi_ne_zero χ g)
      (epsG_ne_zero hc x)) (ofReal_ne_zero.2 (Real.rpow_pos_of_pos (abs_pos.2 hx) _).ne'))
    have := sign_mul_self hx
    rw [h, zero_mul] at this
    exact zero_ne_one this

/-- **Lemma 11.3**(2): `j_χ(γ, x) = sgn(cx + d) lim_{t ↓ 0} J_χ(γ, x + it)` for real `x` with
`cx + d ≠ 0`. That the limit exists is `exists_jChi_real`. -/
noncomputable def jRad (g : Gamma0 (4 * f ^ 2)) (x : ℝ) : ℂ :=
  Real.sign (realCocyc g.1 x) *
    limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => (jChi χ g (UpperHalfPlane.ofComplex (x + t * I)) : ℂ)

omit [NeZero f] in
lemma jRad_of_tendsto (g : Gamma0 (4 * f ^ 2)) {x : ℝ} {ℓ : ℂ}
    (h : Tendsto (fun z : UpperHalfPlane => (jChi χ g z : ℂ)) (nearReal x) (𝓝 ℓ)) :
    jRad χ g x = Real.sign (realCocyc g.1 x) * ℓ := by
  have h1 : Tendsto (fun t : ℝ => (jChi χ g (UpperHalfPlane.ofComplex (x + t * I)) : ℂ)) (𝓝[>] 0)
      (𝓝 ℓ) := h.comp (tendsto_vertical x)
  rw [jRad, h1.limUnder_eq]

omit [NeZero f] in
/-- **Lemma 11.3**(2), the formula `j_χ(γ, x) = ν_χ(γ) ε_γ(x) |cx + d|^{1/2}` for `c ≠ 0`. -/
theorem jRad_eq (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) {x : ℝ}
    (hx : realCocyc g.1 x ≠ 0) :
    jRad χ g x = nuChi χ g * epsG g.1 x * (|realCocyc g.1 x| ^ (1 / 2 : ℝ) : ℝ) := by
  rw [jRad_of_tendsto χ g (tendsto_jChi_real χ g hc hx), ← mul_assoc, sign_mul_self hx, one_mul]

omit [NeZero f] in
lemma jRad_ne_zero (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) {x : ℝ} (hx : realCocyc g.1 x ≠ 0) :
    jRad χ g x ≠ 0 := by
  obtain ⟨ℓ, h0, h⟩ := exists_jChi_real χ hodd g hx
  rw [jRad_of_tendsto χ g h]
  refine mul_ne_zero (fun h1 => ?_) h0
  have := sign_mul_self hx
  rw [h1, zero_mul] at this
  exact zero_ne_one this

omit [NeZero f] in
/-- **Lemma 11.3**(2): `j_χ` is a cocycle, `j_χ(γ₁γ₂, x) = j_χ(γ₁, γ₂x) j_χ(γ₂, x)`, at every real
`x` where both factors are defined. -/
theorem jRad_mul (hodd : χ.Odd) (g h : Gamma0 (4 * f ^ 2)) {x : ℝ} (hx : realCocyc h.1 x ≠ 0)
    (hgx : realCocyc g.1 (realAct h.1 x) ≠ 0) :
    jRad χ (g * h) x = jRad χ g (realAct h.1 x) * jRad χ h x := by
  obtain ⟨ℓ₁, -, h1⟩ := exists_jChi_real χ hodd g hgx
  obtain ⟨ℓ₂, -, h2⟩ := exists_jChi_real χ hodd h hx
  have h3 : Tendsto (fun z : UpperHalfPlane => (jChi χ (g * h) z : ℂ)) (nearReal x)
      (𝓝 (ℓ₁ * ℓ₂)) := by
    refine ((h1.comp (tendsto_smul_nearReal h.1 hx)).mul h2).congr fun z => ?_
    rw [jChi_cocycle χ g h z, Units.val_mul]; rfl
  rw [jRad_of_tendsto χ _ h1, jRad_of_tendsto χ _ h2, jRad_of_tendsto χ _ h3,
    show realCocyc (g * h).1 x = _ from realCocyc_mul g.1 h.1 hx, sign_mul_eq hgx hx]
  push_cast; ring

omit [NeZero f] in
/-- For `c = 0` the factor `j_χ` is `1`. -/
theorem jRad_translation (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 = 0) (x : ℝ) :
    jRad χ g x = 1 := by
  have h1 : Tendsto (fun z : UpperHalfPlane => (jChi χ g z : ℂ)) (nearReal x)
      (𝓝 (g.1.1 1 1 : ℂ)) := by
    simp only [jChi_translation χ hodd g hc]; exact tendsto_const_nhds
  rw [jRad_of_tendsto χ g h1, realCocyc, hc]
  rcases diag_of_lowerLeft hc with h | h <;> rw [h.2] <;> norm_num [Real.sign]

omit [NeZero f] in
/-- **Lemma 11.3**(2): `j_χ(-I, x) = 1`. -/
theorem jRad_neg_one (hodd : χ.Odd) (x : ℝ) : jRad χ (negG (1 : Gamma0 (4 * f ^ 2))) x = 1 := by
  refine jRad_translation χ hodd _ ?_ x
  change (-(1 : SL(2, ℤ))).1 1 0 = 0
  simp [Matrix.SpecialLinearGroup.coe_neg]

/-! ### The transformation law of the radial limits -/

/-- The radial limit `P_χ^rad(x) = lim_{t ↓ 0} P_χ(x + it)`. For rational `x` the limit exists, see
`tendsto_radVal` and `radVal_eq`. -/
noncomputable def radVal (x : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => halfLattice (fun n => χ n) (x + t * I)

/-- The value of `P_χ^rad` at a rational point, equation (22), with `L = bf`. -/
theorem radVal_eq (hodd : χ.Odd) (x : ℚ) :
    radVal χ x = -(1 / ((x.den * f : ℕ) : ℂ)) * ∑ r ∈ Finset.range (x.den * f),
      ((r : ℂ) + 1) * (χ ((r + 1 : ℤ) : ZMod f) * qSq (r + 1) (x : ℝ)) :=
  (halfLattice_radial_value (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd)
    (Nat.mul_pos x.den_pos (Nat.pos_of_ne_zero (NeZero.ne f)))
    (radialSeq_period (χ := fun n : ℤ => χ n)
      (fun n => by rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]) x)).limUnder_eq

/-- `P_χ(τ) → P_χ^rad(x)` as `τ → x ∈ ℚ` inside every sector. -/
theorem tendsto_radVal (hodd : χ.Odd) (x : ℚ) (M : ℝ) :
    Tendsto (halfLattice fun n => χ n) (𝓝[sectorNear M x] ((x : ℝ) : ℂ)) (𝓝 (radVal χ x)) := by
  rw [radVal_eq χ hodd]
  exact dirichlet_radial (Nat.pos_of_ne_zero (NeZero.ne f)) χ hodd x M

/-- The point `γx` for rational `x`. -/
def ratAct (g : SL(2, ℤ)) (x : ℚ) : ℚ :=
  ((g.1 0 0 : ℚ) * x + (g.1 0 1 : ℚ)) / ((g.1 1 0 : ℚ) * x + (g.1 1 1 : ℚ))

lemma coe_ratAct (g : SL(2, ℤ)) (x : ℚ) : ((ratAct g x : ℚ) : ℝ) = realAct g x := by
  rw [ratAct, realAct, realCocyc]; push_cast; rfl

/-- As `t ↓ 0` the point `γ(x + it)` tends to `γx` inside a sector. -/
lemma tendsto_smul_sector (g : SL(2, ℤ)) {x : ℝ} (hx : realCocyc g x ≠ 0) :
    Tendsto (fun t : ℝ => ((g • UpperHalfPlane.ofComplex (x + t * I) : UpperHalfPlane) : ℂ))
      (𝓝[>] 0) (𝓝[sectorNear (|(g.1 1 0 : ℝ)| / |realCocyc g x|) (realAct g x)]
        ((realAct g x : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (tendsto_coe_nearReal _).comp ((tendsto_smul_nearReal g hx).comp (tendsto_vertical x))
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with t ht ht1
    have ht0 : (0 : ℝ) < t := ht
    have ht1' : t < 1 := ht1
    set D := realCocyc g x with hD
    set c : ℝ := (g.1 1 0 : ℝ) with hc
    have hp : 0 < ((x : ℂ) + t * I).im := by simpa using ht0
    set z := UpperHalfPlane.ofComplex (x + t * I) with hz
    have hzc : (z : ℂ) = x + t * I := by rw [hz, UpperHalfPlane.ofComplex_apply_of_im_pos hp]
    have hcz : cocyc g z = D + c * t * I := by
      rw [cocyc, hzc, hD, realCocyc, hc]; push_cast; ring
    have hD0 : (D : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
    have hcz0 := cocyc_ne_zero g z.im_pos
    have hN : 0 < D ^ 2 + (c * t) ^ 2 := by positivity
    have hN' : ((D : ℂ) ^ 2 + (c * t) ^ 2) ≠ 0 := by exact_mod_cast hN.ne'
    have hdiff : ((g • z : UpperHalfPlane) : ℂ) = realAct g x +
        ((c * t ^ 2 / (D * (D ^ 2 + (c * t) ^ 2)) : ℝ) : ℂ) +
          ((t / (D ^ 2 + (c * t) ^ 2) : ℝ) : ℂ) * I := by
      have hdet := det_eq g
      have h1 : ((g • z : UpperHalfPlane) : ℂ) - realAct g x = t * I / (cocyc g z * D) := by
        rw [coe_smul_eq, realAct, ← hD]
        push_cast
        rw [div_sub_div _ _ hcz0 hD0]
        congr 1
        rw [hcz, hzc, hD, realCocyc, hc]; push_cast
        linear_combination (t * I : ℂ) * hdet
      have h2 : (t : ℂ) * I / (cocyc g z * D) =
          t * I * (D - c * t * I) / (D * ((D : ℂ) ^ 2 + (c * t) ^ 2)) := by
        rw [div_eq_div_iff (mul_ne_zero hcz0 hD0) (mul_ne_zero hD0 hN'), hcz]
        linear_combination ((t : ℂ) * I * D * (c * t) ^ 2) * I_mul_I
      have h3 : (t : ℂ) * I * (D - c * t * I) / (D * ((D : ℂ) ^ 2 + (c * t) ^ 2)) =
          ((c * t ^ 2 / (D * (D ^ 2 + (c * t) ^ 2)) : ℝ) : ℂ) +
            ((t / (D ^ 2 + (c * t) ^ 2) : ℝ) : ℂ) * I := by
        push_cast
        rw [div_eq_iff (mul_ne_zero hD0 hN'), add_mul, div_mul_cancel₀ _ (mul_ne_zero hD0 hN')]
        have h4 : (t : ℂ) / ((D : ℂ) ^ 2 + (c * t) ^ 2) * I * (D * ((D : ℂ) ^ 2 + (c * t) ^ 2)) =
            t * I * D := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hN']; ring
        rw [h4]; linear_combination (-(t : ℂ) * c * t) * I_mul_I
      rw [add_assoc, ← h3, ← h2, ← h1, add_sub_cancel]
    refine ⟨(g • z).im_pos, ?_⟩
    have hre : ((g • z : UpperHalfPlane) : ℂ).re - realAct g x =
        c * t ^ 2 / (D * (D ^ 2 + (c * t) ^ 2)) := by
      rw [hdiff, add_re, add_re, ofReal_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero,
        add_sub_cancel_left]
    have him : ((g • z : UpperHalfPlane) : ℂ).im = t / (D ^ 2 + (c * t) ^ 2) := by
      rw [hdiff, add_im, add_im, ofReal_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add,
        zero_add]
    rw [hre, him, abs_div, abs_mul, abs_mul, abs_of_pos hN, abs_of_nonneg (sq_nonneg t)]
    have hDp : 0 < |D| := abs_pos.2 hx
    calc _ = |c| / |D| * (t ^ 2 / (D ^ 2 + (c * t) ^ 2)) := by field_simp
      _ ≤ |c| / |D| * (t / (D ^ 2 + (c * t) ^ 2)) := by
        gcongr; nlinarith

/-- **Lemma 11.3**(2), equation (23): for `γ = (a b; c d) ∈ Γ₀(4f²)` with `c ≠ 0` and rational `x`
with `cx + d ≠ 0`, `P_χ^rad(γx) = j_χ(γ, x) (P_χ^rad(x) - C I_γ(x))`. The integral `I_γ(x)` is taken
on the principal branch, see `periodInt_real`. -/
theorem radial_law (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) (x : ℚ)
    (hx : realCocyc g.1 x ≠ 0) :
    radVal χ (ratAct g.1 x : ℚ) =
      jRad χ g x * (radVal χ x - eichlerC * periodInt χ g.1 (x : ℝ)) := by
  obtain ⟨ℓ, -, hℓ⟩ := exists_jChi_real χ hodd g hx
  -- the left side of (18) along `x + it`
  have h1 : Tendsto (fun t : ℝ => halfLattice (fun n => χ n)
      (g.1 • UpperHalfPlane.ofComplex ((x : ℝ) + t * I) : UpperHalfPlane)) (𝓝[>] 0)
        (𝓝 (radVal χ (ratAct g.1 x : ℚ))) := by
    have h2 := tendsto_radVal χ hodd (ratAct g.1 x)
      (|(g.1.1 1 0 : ℝ)| / |realCocyc g.1 x|)
    rw [coe_ratAct] at h2 ⊢
    exact h2.comp (tendsto_smul_sector g.1 hx)
  -- the right side
  have h3 : Tendsto (fun t : ℝ => halfLattice (fun n => χ n) ((x : ℝ) + t * I)) (𝓝[>] 0)
      (𝓝 (radVal χ x)) := by
    refine (tendsto_radVal χ hodd x 0).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h : Continuous fun t : ℝ => ((x : ℝ) : ℂ) + t * I := by fun_prop
      have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      exact ⟨by simpa using ht', by simp⟩
  have h4 : Tendsto (fun t : ℝ => periodInt χ g.1 ((x : ℝ) + t * I)) (𝓝[>] 0)
      (𝓝 (periodInt χ g.1 (x : ℝ))) := by
    have hx' : (x : ℝ) ≠ cuspPt g.1 := (realCocyc_ne_zero_iff hc _).1 hx
    have hm : (((x : ℝ) : ℂ)) ∈ offRay (cuspPt g.1) := Or.inl (by simpa using hx'.symm)
    have h5 := ((differentiableOn_periodInt χ hodd g hc).differentiableAt
      ((isOpen_offRay _).mem_nhds hm)).continuousAt
    have h : Continuous fun t : ℝ => ((x : ℝ) : ℂ) + t * I := by fun_prop
    have h6 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [ofReal_zero, zero_mul, add_zero] at h6
    exact h5.tendsto.comp h6
  have h7 := ((hℓ.comp (tendsto_vertical x)).mul ((h3.sub (h4.const_mul eichlerC)).const_mul
    (Real.sign (realCocyc g.1 x) : ℂ)))
  refine (tendsto_nhds_unique h1 (h7.congr' ?_)).trans ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hp : 0 < (((x : ℝ) : ℂ) + t * I).im := by simpa using ht0
    set z := UpperHalfPlane.ofComplex ((x : ℝ) + t * I) with hz
    have hzc : (z : ℂ) = (x : ℝ) + t * I := by
      rw [hz, UpperHalfPlane.ofComplex_apply_of_im_pos hp]
    have hre : (cocyc g.1 z).re = realCocyc g.1 x := by
      rw [cocyc, hzc, realCocyc]; simp
    have h8 := eichler_defect χ hodd g hc z (by rw [hre]; exact hx)
    rw [slash_apply, hre] at h8
    change _ * halfLattice (fun n => χ n) (g.1 • z : UpperHalfPlane) = _ *
      (halfLattice (fun n => χ n) z - _) at h8
    rw [inv_mul_eq_iff_eq_mul₀ (jChi χ g z).ne_zero, hzc] at h8
    exact h8.symm
  · rw [jRad_of_tendsto χ g hℓ]; ring

omit [NeZero f] in
/-- For `c = 0`: `P_χ^rad(γx) = P_χ^rad(x)`. -/
theorem radial_law_translation (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 = 0) (x : ℝ) :
    radVal χ (realAct g.1 x) = radVal χ x := by
  have h1 : realAct g.1 x = x + ((g.1.1 0 1 * g.1.1 1 1 : ℤ) : ℝ) := by
    rw [realAct, realCocyc, hc]
    rcases diag_of_lowerLeft hc with h | h <;> rw [h.1, h.2] <;> push_cast <;> ring
  rw [radVal, radVal, h1]
  congr 1
  funext t
  rw [← halfLattice_add_int (fun n => χ n) (x + t * I) (g.1.1 0 1 * g.1.1 1 1)]
  congr 1; push_cast; ring

/-- The slash `(G|γ)(x) = j_χ(γ, x)⁻¹ G(γx)` of a function on the real line, for `cx + d ≠ 0`. -/
noncomputable def radSlash (G : ℝ → ℂ) (g : Gamma0 (4 * f ^ 2)) (x : ℝ) : ℂ :=
  (jRad χ g x)⁻¹ * G (realAct g.1 x)

omit [NeZero f] in
/-- **Lemma 11.3**(3): `(G|γ₁)|γ₂ = G|γ₁γ₂` at every `x` where the left side is defined, that is,
where `x` is not the pole of `γ₂` and `γ₂x` is not the pole of `γ₁`. -/
theorem radSlash_mul (hodd : χ.Odd) (G : ℝ → ℂ) (g h : Gamma0 (4 * f ^ 2)) {x : ℝ}
    (hx : realCocyc h.1 x ≠ 0) (hgx : realCocyc g.1 (realAct h.1 x) ≠ 0) :
    radSlash χ (radSlash χ G g) h x = radSlash χ G (g * h) x := by
  rw [radSlash, radSlash, radSlash, jRad_mul χ hodd g h hx hgx, mul_inv,
    show realAct (g * h).1 x = _ from realAct_mul g.1 h.1 hx hgx]
  ring

omit [NeZero f] in
/-- **Lemma 11.3**(3) for `c = 0`: the radial defect is zero. -/
theorem radial_defect_translation (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 = 0)
    (x : ℝ) : radSlash χ (radVal χ) g x - radVal χ x = 0 := by
  rw [radSlash, jRad_translation χ hodd g hc, radial_law_translation χ g hc]; simp

/-- **Lemma 11.3**(3), equation (24): the radial defect is
`r_{γ,χ}(x) = (P_χ^rad|γ)(x) - P_χ^rad(x) = -C I_γ(x)` for rational `x` with `cx + d ≠ 0`. -/
theorem radial_defect (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) (x : ℚ)
    (hx : realCocyc g.1 x ≠ 0) :
    radSlash χ (radVal χ) g x - radVal χ x = -eichlerC * periodInt χ g.1 (x : ℝ) := by
  have h := radial_law χ hodd g hc x hx
  rw [coe_ratAct] at h
  rw [radSlash, h, inv_mul_cancel_left₀ (jRad_ne_zero χ hodd g hx)]; ring

/-- **Lemma 11.3**(3), quantum modularity: for every `γ ∈ Γ₀(4f²)` with `c ≠ 0` the radial defect
`P_χ^rad|γ - P_χ^rad` extends from `ℚ ∖ {-d/c}` to a function that is holomorphic on
`ℂ ∖ (-d/c + i[0, ∞))` and real-analytic on `ℝ ∖ {-d/c}`. The function is `-C I_γ`. -/
theorem quantum_modularity (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (offRay (cuspPt g.1)) ∧
      (∀ x : ℝ, x ≠ cuspPt g.1 → AnalyticAt ℝ (fun y : ℝ => h y) x) ∧
        ∀ x : ℚ, (x : ℝ) ≠ cuspPt g.1 →
          radSlash χ (radVal χ) g x - radVal χ x = h (x : ℝ) :=
  ⟨fun w => -eichlerC * periodInt χ g.1 w, (differentiableOn_periodInt χ hodd g hc).const_mul _,
    fun _ hx => analyticAt_const.mul (analyticAt_periodInt χ hodd g hc hx),
    fun x hx => radial_defect χ hodd g hc x ((realCocyc_ne_zero_iff hc _).2 hx)⟩

end Radial

end CompletionMachine
