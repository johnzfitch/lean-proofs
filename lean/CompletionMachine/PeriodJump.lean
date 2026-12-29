/-
"Ramanujan's Completion Machine", Remark 20.4, the formula for `P_χ|γ` on the ray above the cusp
`-d/c` (`slash_halfProj_ray`). It comes from the jump of the period integral: the values of `I_γ` on
the left and on the right of the point `-d/c + iη` differ by
`2 e^{3πi/4} ∫_0^η Θ_χ(-d/c + it) (η - t)^{-1/2} dt` (`periodInt_jump`).

The jump is the limit of one integral over the ray, by dominated convergence. Below the height `η`
the two boundary values of the branch `[u]^{-1/2}` on its cut have opposite signs, and above `η`
they agree. Lemma 11.2 gives the same jump as `2 sgn(c) (P_χ|γ)(-d/c + iη) / C`. The comparison is
the formula. It also shows that the integral is not zero for some `η > 0`, which the paper does not
state (`abelInt_not_zero`): `γ` maps the ray onto the vertical line above `a/c`, and `P_χ` is not
identically zero on this line.
-/
import CompletionMachine.PrincipalBranch
import CompletionMachine.RepresentationLift
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

namespace CompletionMachine

open Complex MeasureTheory Set Filter Topology CongruenceSubgroup MatrixGroups MulOpposite

/-- The function that dominates the integrand near the ray is integrable. -/
lemma integrableOn_exp_mul_abs_rpow (η : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(2 * Real.pi) * t) * |t - η| ^ (-(1 / 2) : ℝ))
      (Ioi 0) := by
  have hm : Measurable fun t : ℝ => Real.exp (-(2 * Real.pi) * t) * |t - η| ^ (-(1 / 2) : ℝ) := by
    fun_prop
  have hexp : ∀ t : ℝ, 0 < t → Real.exp (-(2 * Real.pi) * t) ≤ 1 := fun t ht => by
    rw [Real.exp_le_one_iff]
    nlinarith [Real.pi_pos]
  have h1 : IntegrableOn (fun t : ℝ => (η - t) ^ (-(1 / 2) : ℝ)) (Ioc 0 η) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := η) (r := -(1 / 2))
      (by norm_num)).comp_sub_left η
    rw [sub_zero, sub_self] at this
    exact this.symm.1
  have h2 : IntegrableOn (fun t : ℝ => (t - η) ^ (-(1 / 2) : ℝ)) (Ioc η (η + 1)) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2))
      (by norm_num)).comp_sub_right η
    rw [zero_add, add_comm] at this
    exact this.1
  have h3 : IntegrableOn (fun t : ℝ => Real.exp (-(2 * Real.pi) * t)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 (b := 2 * Real.pi) (by positivity)
  have hsub : Ioi (0 : ℝ) ⊆ (Ioc 0 η ∪ (Ioc η (η + 1) ∩ Ioi 0)) ∪ (Ioi (η + 1) ∩ Ioi 0) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    rcases le_or_gt t η with h | h
    · exact Or.inl (Or.inl ⟨ht', h⟩)
    · rcases le_or_gt t (η + 1) with h' | h'
      · exact Or.inl (Or.inr ⟨⟨h, h'⟩, ht⟩)
      · exact Or.inr ⟨h', ht⟩
  refine IntegrableOn.mono_set (IntegrableOn.union (IntegrableOn.union ?_ ?_) ?_) hsub
  · refine Integrable.mono' h1 hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (by positivity), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (sub_nonneg.2 ht.2) _) (hexp t ht.1)
  · refine Integrable.mono' (h2.mono_set inter_subset_left) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.inter measurableSet_Ioi)] with t ht
    have h4 : 0 ≤ t - η := sub_nonneg.2 ht.1.1.le
    rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg h4]
    exact mul_le_of_le_one_left (Real.rpow_nonneg h4 _) (hexp t ht.2)
  · refine Integrable.mono' (h3.mono_set inter_subset_right) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.inter measurableSet_Ioi)] with t ht
    have h4 : η + 1 < t := ht.1
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (Real.exp_nonneg _) ?_
    refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
    exact le_trans (by linarith) (le_abs_self _)

/-- `(-is)^{-1/2} = e^{πi/4} s^{-1/2}` for `s > 0`. -/
lemma cpow_neg_I_mul {s : ℝ} (hs : 0 < s) :
    (-(s * I) : ℂ) ^ (-(1 / 2) : ℂ) = cexp (Real.pi / 4 * I) * (s ^ (-(1 / 2) : ℝ) : ℝ) := by
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  rw [← mul_neg, cpow_def_of_ne_zero (mul_ne_zero hs' (neg_ne_zero.2 I_ne_zero)),
    Complex.log_ofReal_mul hs (neg_ne_zero.2 I_ne_zero), Complex.log_neg_I,
    Real.rpow_def_of_pos hs, ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- The two boundary values of the branch `[u]^{-1/2}` at the point `-is` of its cut are
`± e^{πi/4} s^{-1/2}`, the sign `+` on the right. -/
lemma tendsto_cutRoot_cut {s : ℝ} (hs : 0 < s) :
    Tendsto (fun δ : ℝ => cutRoot (δ - s * I)) (𝓝[>] 0)
        (𝓝 (cexp (Real.pi / 4 * I) * (s ^ (-(1 / 2) : ℝ) : ℝ))) ∧
      Tendsto (fun δ : ℝ => cutRoot (-δ - s * I)) (𝓝[>] 0)
        (𝓝 (-(cexp (Real.pi / 4 * I) * (s ^ (-(1 / 2) : ℝ) : ℝ)))) := by
  have hslit : (-(s * I) : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right; simpa using hs.ne'
  have h0 : ContinuousAt (fun w : ℂ => w ^ (-(1 / 2) : ℂ)) (-(s * I)) :=
    continuousAt_id.cpow continuousAt_const hslit
  rw [← cpow_neg_I_mul hs]
  constructor
  · have h1 : Tendsto (fun δ : ℝ => (δ : ℂ) - s * I) (𝓝[>] 0) (𝓝 (-(s * I))) := by
      have : Continuous fun δ : ℝ => (δ : ℂ) - s * I := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine (h0.tendsto.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hre : 0 < ((δ : ℂ) - s * I).re := by simpa using hδ
    exact (cutRoot_eq_cpow (fun h => by rw [h] at hre; exact lt_irrefl _ hre) (Or.inr hre)).symm
  · have h1 : Tendsto (fun δ : ℝ => -(δ : ℂ) - s * I) (𝓝[>] 0) (𝓝 (-(s * I))) := by
      have : Continuous fun δ : ℝ => -(δ : ℂ) - s * I := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine (h0.tendsto.comp h1).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hre : (-(δ : ℂ) - s * I).re < 0 := by simpa using hδ
    have him : (-(δ : ℂ) - s * I).im < 0 := by simpa using hs
    rw [Function.comp_apply, cpow_eq_neg_cutRoot hre him, neg_neg]

section Jump

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)

/-- **Remark 20.4**: the integral `∫_0^η Θ_χ(-d/c + it) (η - t)^{-1/2} dt` over the part of the ray
of `γ` below the height `η`. -/
noncomputable def abelInt {f : ℕ} (χ : DirichletCharacter ℂ f) (g : SL(2, ℤ)) (η : ℝ) : ℂ :=
  ∫ t in Ioo 0 η, unaryTheta (fun n => χ n) (cuspPt g + t * I) *
    ((η - t) ^ (-(1 / 2) : ℝ) : ℝ)

/-- **Remark 20.4**, the jump of the period integral: for `c ≠ 0` the values of `I_γ` on the left
and on the right of the point `-d/c + iη` differ by
`2 e^{3πi/4} ∫_0^η Θ_χ(-d/c + it) (η - t)^{-1/2} dt`. For `η ≤ 0` there is no jump. -/
theorem periodInt_jump (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) (η : ℝ) :
    Tendsto (fun δ : ℝ => periodInt χ g.1 (cuspPt g.1 - δ + η * I) -
      periodInt χ g.1 (cuspPt g.1 + δ + η * I)) (𝓝[>] 0)
      (𝓝 (2 * cexp (3 * Real.pi / 4 * I) * abelInt χ g.1 η)) := by
  set F : ℝ → ℂ := fun t => unaryTheta (fun n => χ n) (cuspPt g.1 + t * I) with hFdef
  have hdecay := unaryTheta_decay (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd)
    fun _ => χ.norm_le_one _
  obtain ⟨C, hC0, hC⟩ := exists_ray_bound hdecay (unaryTheta_cusp χ hodd g hc 0)
  -- the difference as one integral
  set G : ℝ → ℝ → ℂ := fun δ t =>
    F t * (cutRoot (δ - (η - t : ℝ) * I) - cutRoot (-δ - (η - t : ℝ) * I)) * I with hG
  have hdiff : ∀ δ : ℝ, 0 < δ → IntegrableOn (G δ) (Ioi 0) ∧
      periodInt χ g.1 (cuspPt g.1 - δ + η * I) - periodInt χ g.1 (cuspPt g.1 + δ + η * I) =
        ∫ t in Ioi (0 : ℝ), G δ t := by
    intro δ hδ
    have h1 := integrable_ray χ hodd g hc (w := cuspPt g.1 - δ + η * I)
      (Or.inl (by simpa [eq_sub_iff_add_eq] using hδ.ne'))
    have h2 := integrable_ray χ hodd g hc (w := cuspPt g.1 + δ + η * I)
      (Or.inl (by simpa using hδ.ne'))
    have h3 : ∀ t : ℝ, unaryTheta (fun n => χ n) (cuspPt g.1 + t * I) *
        cutRoot (cuspPt g.1 + t * I - (cuspPt g.1 - δ + η * I)) * I -
          unaryTheta (fun n => χ n) (cuspPt g.1 + t * I) *
            cutRoot (cuspPt g.1 + t * I - (cuspPt g.1 + δ + η * I)) * I = G δ t := fun t => by
      rw [show (cuspPt g.1 : ℂ) + t * I - (cuspPt g.1 - δ + η * I) = δ - (η - t : ℝ) * I by
        push_cast; ring, show (cuspPt g.1 : ℂ) + t * I - (cuspPt g.1 + δ + η * I) =
        -δ - (η - t : ℝ) * I by push_cast; ring]
      simp only [hG, hFdef]; ring
    refine ⟨(h1.sub h2).congr (Eventually.of_forall h3), ?_⟩
    rw [periodInt, periodInt, ← integral_sub h1 h2]
    exact integral_congr_ae (Eventually.of_forall h3)
  have hne : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ≠ η :=
    ae_restrict_of_ae (Measure.ae_ne volume η)
  have key := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := G)
    (f := (Ioo 0 η).indicator fun t => F t * (2 * (cexp (Real.pi / 4 * I) *
      ((η - t) ^ (-(1 / 2) : ℝ) : ℝ))) * I)
    (fun t => 2 * C * (Real.exp (-(2 * Real.pi) * t) * |t - η| ^ (-(1 / 2) : ℝ))) ?_ ?_ ?_ ?_
  · have h1 : ∫ t in Ioi (0 : ℝ), (Ioo 0 η).indicator (fun t => F t *
        (2 * (cexp (Real.pi / 4 * I) * ((η - t) ^ (-(1 / 2) : ℝ) : ℝ))) * I) t =
        2 * cexp (3 * Real.pi / 4 * I) * abelInt χ g.1 η := by
      have h2 : cexp (3 * Real.pi / 4 * I) = cexp (Real.pi / 4 * I) * I := by
        nth_rewrite 3 [← Complex.exp_pi_div_two_mul_I]
        rw [← Complex.exp_add]; congr 1; ring
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right
        Ioo_subset_Ioi_self, h2, abelInt, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hFdef]; ring
    rw [h1] at key
    refine key.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ using (hdiff δ hδ).2.symm
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using (hdiff δ hδ).1.aestronglyMeasurable
  · refine Eventually.of_forall fun δ => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with t ht hte
    have h1 : 0 < |t - η| := abs_pos.2 (sub_ne_zero.2 hte)
    have h2 : ∀ x : ℝ, ‖cutRoot (x - (η - t : ℝ) * I)‖ ≤ |t - η| ^ (-(1 / 2) : ℝ) := fun x => by
      rw [norm_cutRoot]
      refine Real.rpow_le_rpow_of_nonpos h1 ?_ (by norm_num)
      refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
      congr 1; simp
    have h3 := h2 (-δ)
    rw [ofReal_neg] at h3
    simp only [hG]
    rw [norm_mul, norm_I, mul_one, norm_mul]
    calc _ ≤ C * Real.exp (-(2 * Real.pi) * t) *
          (|t - η| ^ (-(1 / 2) : ℝ) + |t - η| ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul (hC t ht) ((norm_sub_le _ _).trans (add_le_add (h2 δ) h3)) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  · exact (integrableOn_exp_mul_abs_rpow η).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with t ht hte
    rcases lt_or_gt_of_ne hte with h | h
    · rw [indicator_of_mem (show t ∈ Ioo 0 η from ⟨ht, h⟩)]
      obtain ⟨h1, h2⟩ := tendsto_cutRoot_cut (sub_pos.2 h)
      refine (((h1.sub h2).const_mul (F t)).mul_const I).trans (le_of_eq ?_)
      congr 1; ring
    · rw [indicator_of_notMem fun h' => lt_asymm h h'.2]
      have h0 : ContinuousAt cutRoot (-((η - t : ℝ) * I)) :=
        (differentiableAt_cutRoot (Or.inl (by simpa using h))).continuousAt
      have h1 : Tendsto (fun δ : ℝ => cutRoot (δ - (η - t : ℝ) * I)) (𝓝[>] 0)
          (𝓝 (cutRoot (-((η - t : ℝ) * I)))) := by
        refine h0.tendsto.comp ?_
        have : Continuous fun δ : ℝ => (δ : ℂ) - (η - t : ℝ) * I := by fun_prop
        simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have h2 : Tendsto (fun δ : ℝ => cutRoot (-δ - (η - t : ℝ) * I)) (𝓝[>] 0)
          (𝓝 (cutRoot (-((η - t : ℝ) * I)))) := by
        refine h0.tendsto.comp ?_
        have : Continuous fun δ : ℝ => -(δ : ℂ) - (η - t : ℝ) * I := by fun_prop
        simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      refine (((h1.sub h2).const_mul (F t)).mul_const I).trans (le_of_eq ?_)
      simp

omit [NeZero f] in
lemma continuous_halfProj : Continuous (fun τ : UpperHalfPlane => halfProj χ τ) :=
  continuous_iff_continuousAt.2 fun τ =>
    ContinuousAt.comp (g := halfLattice fun n => χ n)
      ((differentiableOn_halfLattice χ).differentiableAt
        (isOpen_upper.mem_nhds τ.im_pos)).continuousAt UpperHalfPlane.continuous_coe.continuousAt

omit [NeZero f] in
lemma continuous_slash_halfProj (g : Gamma0 (4 * f ^ 2)) :
    Continuous (fun τ : UpperHalfPlane => (op g • halfProj χ) τ) := by
  simp only [slash_apply]
  refine ((continuous_jChi χ g).inv₀ fun τ => (jChi χ g τ).ne_zero).mul ?_
  exact (continuous_halfProj χ).comp
    (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g.1))

/-- **Remark 20.4**: `I_γ` has limits from the left and from the right at every point `τ` of the
line `Re τ = -d/c` in the upper half-plane. By Lemma 11.2 they are
`(P_χ(τ) ± sgn(c) (P_χ|γ)(τ))/C`, with the sign `+` on the left. The statement does not ask that
`τ` lies on the line. For other `τ` one of the two limits is the value `I_γ(τ)`, and the other one
says nothing. -/
theorem tendsto_periodInt_side (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) :
    Tendsto (periodInt χ g.1) (𝓝[{w | w.re < cuspPt g.1}] (τ : ℂ)) (𝓝 (eichlerC⁻¹ *
        (halfProj χ τ + Real.sign (g.1.1 1 0 : ℝ) * (op g • halfProj χ) τ))) ∧
      Tendsto (periodInt χ g.1) (𝓝[{w | cuspPt g.1 < w.re}] (τ : ℂ)) (𝓝 (eichlerC⁻¹ *
        (halfProj χ τ - Real.sign (g.1.1 1 0 : ℝ) * (op g • halfProj χ) τ))) := by
  have hP := (continuous_halfProj χ).tendsto τ
  have hS := ((continuous_slash_halfProj χ g).tendsto τ).const_mul
    (Real.sign (g.1.1 1 0 : ℝ) : ℂ)
  rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhdsWithin_preimage_eq,
    ← UpperHalfPlane.isOpenEmbedding_coe.map_nhdsWithin_preimage_eq, tendsto_map'_iff,
    tendsto_map'_iff]
  refine ⟨(((hP.add hS).const_mul eichlerC⁻¹).mono_left nhdsWithin_le_nhds).congr' ?_,
    (((hP.sub hS).const_mul eichlerC⁻¹).mono_left nhdsWithin_le_nhds).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [Function.comp_apply, ← (eichlerC_mul_periodInt χ hodd g hc w).1 hw,
      inv_mul_cancel_left₀ eichlerC_ne_zero]
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [Function.comp_apply, ← (eichlerC_mul_periodInt χ hodd g hc w).2 hw,
      inv_mul_cancel_left₀ eichlerC_ne_zero]

/-- The constant of the formula: `C e^{3πi/4} = i/√2`. -/
lemma eichlerC_mul_exp : eichlerC * cexp (3 * Real.pi / 4 * I) = I / (√2 : ℝ) := by
  have h : I ^ (-(1 / 2) : ℂ) = cexp (-(Real.pi / 4) * I) := by
    rw [cpow_def_of_ne_zero I_ne_zero, Complex.log_I]; congr 1; ring
  rw [eichlerC, h, div_mul_eq_mul_div, ← Complex.exp_add]
  congr 1
  rw [show -(↑Real.pi / 4) * I + 3 * ↑Real.pi / 4 * I = (Real.pi : ℂ) / 2 * I by ring,
    Complex.exp_pi_div_two_mul_I]

/-- **Remark 20.4**, the value of `P_χ|γ` on the ray above the cusp `-d/c` of `γ`:
`(P_χ|γ)(-d/c + iη) = sgn(c) (i/√2) ∫_0^η Θ_χ(-d/c + it) (η - t)^{-1/2} dt`. By Lemma 11.2 the
jump of `C I_γ` across the ray is `2 sgn(c) P_χ|γ`, and by `periodInt_jump` it is `2 C e^{3πi/4}`
times the integral. -/
theorem slash_halfProj_ray (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    {τ : UpperHalfPlane} (hτ : (τ : ℂ).re = cuspPt g.1) :
    (op g • halfProj χ) τ = Real.sign (g.1.1 1 0 : ℝ) *
      (I / (√2 : ℝ)) * abelInt χ g.1 (τ : ℂ).im := by
  rw [← eichlerC_mul_exp]
  set σ : ℂ := (Real.sign (g.1.1 1 0 : ℝ) : ℂ) with hσ
  set η : ℝ := (τ : ℂ).im with hη
  have hτ' : (τ : ℂ) = cuspPt g.1 + η * I := by rw [← hτ]; exact (re_add_im _).symm
  obtain ⟨h1, h2⟩ := tendsto_periodInt_side χ hodd g hc τ
  have hl : Tendsto (fun δ : ℝ => (cuspPt g.1 : ℂ) - δ + η * I) (𝓝[>] 0)
      (𝓝[{w | w.re < cuspPt g.1}] (τ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun δ : ℝ => (cuspPt g.1 : ℂ) - δ + η * I := by fun_prop
      rw [hτ']
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simpa using hδ
  have hr : Tendsto (fun δ : ℝ => (cuspPt g.1 : ℂ) + δ + η * I) (𝓝[>] 0)
      (𝓝[{w | cuspPt g.1 < w.re}] (τ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun δ : ℝ => (cuspPt g.1 : ℂ) + δ + η * I := by fun_prop
      rw [hτ']
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simpa using hδ
  have h3 := tendsto_nhds_unique ((h1.comp hl).sub (h2.comp hr)) (periodInt_jump χ hodd g hc η)
  have h4 : σ * σ = 1 := sign_sq hc
  have h5 : eichlerC * eichlerC⁻¹ = 1 := mul_inv_cancel₀ eichlerC_ne_zero
  linear_combination σ * eichlerC / 2 * h3 - (op g • halfProj χ) τ * h4 -
    σ * σ * (op g • halfProj χ) τ * h5

/-- The integral of Remark 20.4 does not vanish identically: there is an `η > 0` with
`∫_0^η Θ_χ(-d/c + it) (η - t)^{-1/2} dt ≠ 0`. By `periodInt_jump` the values of `I_γ` on the two
sides of the ray have different limits at the point `-d/c + iη`. The paper does not state this. -/
theorem abelInt_not_zero (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ abelInt χ g.1 η ≠ 0 := by
  by_contra! h
  have hc' : (g.1.1 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  -- `P_χ` vanishes on the vertical line through `a/c`
  have hline : ∀ y : ℝ, 0 < y →
      halfLattice (fun n => χ n) ((g.1.1 0 0 / g.1.1 1 0 : ℝ) + y * I) = 0 := by
    intro y hy
    obtain ⟨η, hη, hyη⟩ : ∃ η : ℝ, 0 < η ∧ (g.1.1 1 0 : ℝ) ^ 2 * y * η = 1 :=
      ⟨((g.1.1 1 0 : ℝ) ^ 2 * y)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
    set τ : UpperHalfPlane := ⟨cuspPt g.1 + η * I, by simpa using hη⟩ with hτ
    have hτη : (τ : ℂ).im = η := by simp [hτ]
    have h1 := slash_halfProj_ray χ hodd g hc (τ := τ) (by simp [hτ])
    rw [hτη, h η hη, mul_zero, slash_apply] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (jChi χ g _).ne_zero)
    change halfLattice (fun n => χ n) ((g.1 • τ : UpperHalfPlane) : ℂ) = 0 at h2
    rw [← h2, coe_smul_eq, cocyc_eq_cusp hc]
    congr 1
    have hcC : (g.1.1 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
    have hηC : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη.ne'
    have hyC : (g.1.1 1 0 : ℂ) ^ 2 * y * η = 1 := by exact_mod_cast hyη
    have hdet := det_eq g.1
    change _ = ((g.1.1 0 0 : ℂ) * (cuspPt g.1 + η * I) + (g.1.1 0 1 : ℂ)) /
      ((g.1.1 1 0 : ℂ) * (cuspPt g.1 + η * I - cuspPt g.1))
    rw [add_sub_cancel_left, eq_div_iff (mul_ne_zero hcC (mul_ne_zero hηC I_ne_zero)), cuspPt]
    push_cast
    field_simp
    linear_combination hdet - hyC + (g.1.1 1 0 : ℂ) ^ 2 * y * η * I_mul_I
  refine halfLattice_not_eventually_zero χ (z₀ := (g.1.1 0 0 / g.1.1 1 0 : ℝ) + I) (by simp) ?_
  have h2 : ∀ᶠ s : ℝ in 𝓝 0, halfLattice (fun n => χ n)
      ((g.1.1 0 0 / g.1.1 1 0 : ℝ) + I + s * I) = 0 := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
    have h3 := hline (1 + s) (by linarith [mem_Ioi.1 hs])
    rw [← h3]; congr 1; push_cast; ring
  have h3 := ((differentiableOn_halfLattice χ).analyticOnNhd isOpen_upper
    ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_upper
      (z₀ := (g.1.1 0 0 / g.1.1 1 0 : ℝ) + I) (by simp) (frequently_of_line I_ne_zero h2)
  filter_upwards [isOpen_upper.mem_nhds
    (show ((g.1.1 0 0 / g.1.1 1 0 : ℝ) + I : ℂ) ∈ {z : ℂ | 0 < z.im} by simp)] with z hz
  exact h3 hz

end Jump
end CompletionMachine
