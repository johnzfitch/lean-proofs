/-
"Ramanujan's Completion Machine", Section 11, the remark "The defect is not zero" after Lemma 11.2:
for `c ≠ 0` neither `D_γ(P_χ)` nor `I_γ` vanishes identically, and `P_χ` is not invariant under any
subgroup of finite index of `Γ₀(4f²)`.

The proof. If `D_γ(P_χ) = 0`, then `I_γ = 0` on the half `Re(cτ + d) > 0` of the upper half-plane by
Lemma 11.2, hence `I_γ = 0` everywhere because `I_γ` is holomorphic on a connected set. On the other
half Lemma 11.2 then gives `-2P_χ = 0`, which is false since `P_χ = q + ...`.
-/
import CompletionMachine.QuantumModular
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.GroupTheory.Index

namespace CompletionMachine

open Complex MeasureTheory Set Filter Topology CongruenceSubgroup MatrixGroups MulOpposite

lemma isOpen_upper : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im

lemma isPreconnected_upper : IsPreconnected {z : ℂ | 0 < z.im} :=
  (convex_halfSpace_im_gt 0).isPreconnected

lemma isPreconnected_offRay (x₀ : ℝ) : IsPreconnected (offRay x₀) := by
  have h : StarConvex ℝ ((x₀ : ℂ) - I) (offRay x₀) := by
    intro w hw a b ha hb hab
    have e1 : (a • ((x₀ : ℂ) - I) + b • w).re = a * x₀ + b * w.re := by simp
    have e2 : (a • ((x₀ : ℂ) - I) + b • w).im = -a + b * w.im := by simp
    have hx : x₀ = a * x₀ + b * x₀ := by rw [← add_mul, hab, one_mul]
    rcases hw with h | h
    · rcases hb.eq_or_lt with hb0 | hb0
      · right
        rw [e2, ← hb0]
        have : a = 1 := by linarith
        rw [this]; norm_num
      · left
        rw [e1]
        intro h1
        have h2 : b * x₀ = b * w.re := by linarith
        exact h (mul_left_cancel₀ hb0.ne' h2)
    · right
      rw [e2]
      rcases hb.eq_or_lt with hb0 | hb0
      · have : a = 1 := by linarith
        rw [this, ← hb0]; norm_num
      · have := mul_neg_of_pos_of_neg hb0 h
        linarith
  have h1 : (x₀ : ℂ) - I ∈ offRay x₀ := Or.inr (by simp)
  exact (h.isPathConnected h1).isConnected.isPreconnected

section Nonzero

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)

omit [NeZero f] in
/-- `P_χ` is holomorphic on the upper half-plane. -/
theorem differentiableOn_halfLattice :
    DifferentiableOn ℂ (halfLattice fun n => χ n) {z | 0 < z.im} := by
  intro z hz
  have hz0 : 0 < z.im := hz
  set U : Set ℂ := {w | z.im / 2 < w.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  have hzU : z ∈ U := by change z.im / 2 < z.im; linarith
  have h1 : DifferentiableOn ℂ (halfLattice fun n => χ n) U := by
    refine differentiableOn_tsum_of_summable_norm
      (summable_succ_mul_exp (half_pos hz0)) (fun n => ?_) hUo fun n w hw => ?_
    · unfold qSq; fun_prop
    · have hw' : z.im / 2 ≤ w.im := le_of_lt hw
      rw [norm_mul, norm_qSq]
      push_cast
      have h2 : Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) ^ 2 * w.im)) ≤
          Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) ^ 2 * (z.im / 2))) := by gcongr
      refine mul_le_mul ((χ.norm_le_one _).trans ?_) h2 (Real.exp_nonneg _) (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ((h1 z hzU).differentiableAt (hUo.mem_nhds hzU)).differentiableWithinAt

omit [NeZero f] in
/-- `P_χ(it) e^{2πt} → χ(1) = 1` as `t → ∞`. -/
lemma tendsto_halfLattice_top :
    Tendsto (fun t : ℝ => halfLattice (fun n => χ n) (t * I) * cexp (2 * Real.pi * t)) atTop
      (𝓝 1) := by
  have hr : 0 < 2 * Real.pi := by positivity
  have hS : Summable fun n : ℕ => Real.exp (-(2 * Real.pi) * n) := by
    have := Real.summable_pow_mul_exp_neg_nat_mul 0 hr
    simpa using this
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (t : ℝ) (n : ℕ) => χ ((n + 1 : ℤ) : ZMod f) * qSq (n + 1) (t * I) *
      cexp (2 * Real.pi * t)) (g := fun n : ℕ => if n = 0 then (1 : ℂ) else 0) hS ?_ ?_
  · rw [tsum_ite_eq] at key
    refine key.congr fun t => ?_
    rw [halfLattice, tsum_mul_right]
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine tendsto_const_nhds.congr fun t => ?_
      rw [ite_eq_left rfl, qSq]
      have : cexp (2 * Real.pi * I * (((0 : ℕ) + 1 : ℤ) : ℂ) ^ 2 * (t * I)) *
          cexp (2 * Real.pi * t) = 1 := by
        rw [← Complex.exp_add, Complex.exp_eq_one_iff]
        refine ⟨0, ?_⟩
        push_cast; linear_combination (2 * Real.pi * t : ℂ) * I_mul_I
      rw [mul_assoc, this]; simp
    · rw [ite_eq_right hn.ne']
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi) * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [norm_mul, norm_mul, norm_qSq, Complex.norm_exp]
      have e : (2 * (Real.pi : ℂ) * t).re = 2 * Real.pi * t := by
        simp
      have e' : ((t : ℂ) * I).im = t := by simp
      rw [e, e', mul_assoc, ← Real.exp_add]
      refine (mul_le_of_le_one_left (Real.exp_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [Real.exp_le_exp]
      push_cast
      have : 2 * t ≤ ((n : ℝ) + 1) ^ 2 * t := by
        gcongr; nlinarith
      nlinarith [Real.pi_pos]
  · filter_upwards [eventually_ge_atTop 1] with t ht n
    rw [norm_mul, norm_mul, norm_qSq, Complex.norm_exp]
    have e : (2 * (Real.pi : ℂ) * t).re = 2 * Real.pi * t := by simp
    have e' : ((t : ℂ) * I).im = t := by simp
    rw [e, e', mul_assoc, ← Real.exp_add]
    refine (mul_le_of_le_one_left (Real.exp_nonneg _) (χ.norm_le_one _)).trans ?_
    rw [Real.exp_le_exp]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : n + t ≤ ((n : ℝ) + 1) ^ 2 * t := by nlinarith [mul_nonneg hn (sub_nonneg.2 ht)]
    nlinarith [Real.pi_pos]

omit [NeZero f] in
/-- `P_χ` does not vanish on a nonempty open subset of the upper half-plane. -/
theorem halfLattice_not_eventually_zero {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    ¬ (halfLattice (fun n => χ n) =ᶠ[𝓝 z₀] 0) := by
  intro h
  have h1 := ((differentiableOn_halfLattice χ).analyticOnNhd isOpen_upper
    ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_upper hz₀ h
  have h2 : Tendsto (fun t : ℝ => halfLattice (fun n => χ n) (t * I) * cexp (2 * Real.pi * t)) atTop
      (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [h1 (show (t * I : ℂ) ∈ {z : ℂ | 0 < z.im} by simpa using ht)]; simp
  exact one_ne_zero (tendsto_nhds_unique (tendsto_halfLattice_top χ) h2)

/-- A point of the upper half-plane with `Re(cz + d) = c δ`. -/
lemma exists_side (g : SL(2, ℤ)) (hc : g.1 1 0 ≠ 0) (δ : ℝ) :
    0 < ((cuspPt g + δ : ℝ) + I : ℂ).im ∧
      (cocyc g ((cuspPt g + δ : ℝ) + I)).re = (g.1 1 0 : ℝ) * δ := by
  refine ⟨by simp, ?_⟩
  rw [cocyc_eq_cusp hc]; push_cast; simp

lemma continuous_cocyc_re (g : SL(2, ℤ)) : Continuous fun z : ℂ => (cocyc g z).re := by
  unfold cocyc; fun_prop

/-- **Section 11**, remark after Lemma 11.2: for `γ = (a b; c d) ∈ Γ₀(4f²)` with `c ≠ 0` the defect
`D_γ(P_χ)` is not the zero function. The statement for `-γ` is included. -/
theorem defect_halfProj_ne_zero (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) :
    defect (halfProj χ) g ≠ 0 := by
  intro h0
  have hc' : (g.1.1 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  have hC : eichlerC ≠ 0 := by
    rw [eichlerC]
    refine div_ne_zero (fun h => I_ne_zero ((cpow_eq_zero_iff _ _).1 h).1) ?_
    exact ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  have h0' : ∀ τ : UpperHalfPlane, defect (halfProj χ) g τ = 0 := fun τ => congrFun h0 τ
  -- `I_γ` vanishes where `Re(cτ + d) > 0`
  obtain ⟨p1, p2⟩ := exists_side g.1 hc (g.1.1 1 0 : ℝ)
  have hpos : (0 : ℝ) < (g.1.1 1 0 : ℝ) * (g.1.1 1 0 : ℝ) := mul_self_pos.2 hc'
  set z₁ : ℂ := (cuspPt g.1 + (g.1.1 1 0 : ℝ) : ℝ) + I with hz₁
  have hev : periodInt χ g.1 =ᶠ[𝓝 z₁] 0 := by
    have ho : IsOpen ({z : ℂ | 0 < z.im} ∩ {z : ℂ | 0 < (cocyc g.1 z).re}) :=
      isOpen_upper.inter (isOpen_lt continuous_const (continuous_cocyc_re g.1))
    filter_upwards [ho.mem_nhds ⟨p1, by change 0 < (cocyc g.1 z₁).re; rw [p2]; exact hpos⟩]
      with z hz
    have h1 := defect_halfProj_pos χ hodd g hc ⟨z, hz.1⟩ hz.2
    rw [h0'] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 hC)
  have hzero := ((differentiableOn_periodInt χ hodd g hc).analyticOnNhd (isOpen_offRay _)
    ).eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_offRay _)
      (Or.inl (by simpa [hz₁] using hc')) hev
  -- so `P_χ` vanishes where `Re(cτ + d) < 0`
  obtain ⟨q1, q2⟩ := exists_side g.1 hc (-(g.1.1 1 0 : ℝ))
  set z₂ : ℂ := (cuspPt g.1 + -(g.1.1 1 0 : ℝ) : ℝ) + I with hz₂
  refine halfLattice_not_eventually_zero χ q1 ?_
  have ho : IsOpen ({z : ℂ | 0 < z.im} ∩ {z : ℂ | (cocyc g.1 z).re < 0}) :=
    isOpen_upper.inter (isOpen_lt (continuous_cocyc_re g.1) continuous_const)
  filter_upwards [ho.mem_nhds ⟨q1, by change (cocyc g.1 z₂).re < 0; rw [q2]; linarith⟩] with z hz
  have h1 := defect_halfProj_neg χ hodd g hc ⟨z, hz.1⟩ hz.2
  have hoff : z ∈ offRay (cuspPt g.1) := by
    left
    intro h
    have h2 : (cocyc g.1 z).re = (g.1.1 1 0 : ℝ) * (z.re - cuspPt g.1) := by
      rw [cocyc_eq_cusp hc]; simp
    have h3 : (cocyc g.1 z).re < 0 := hz.2
    rw [h2, ← h, sub_self, mul_zero] at h3
    exact lt_irrefl _ h3
  rw [h0', show periodInt χ g.1 ((⟨z, hz.1⟩ : UpperHalfPlane) : ℂ) = 0 from hzero hoff, mul_zero,
    add_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (by norm_num)

/-- **Section 11**, remark after Lemma 11.2: `I_γ` is not identically zero for `c ≠ 0`. -/
theorem periodInt_not_zero (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) :
    ∃ w ∈ offRay (cuspPt g.1), periodInt χ g.1 w ≠ 0 := by
  by_contra! hzero
  refine defect_halfProj_ne_zero χ hodd g hc ?_
  have hc' : (g.1.1 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  -- `P_χ(γz) - J_χ(γ, z) P_χ(z)` is holomorphic and vanishes where `Re(cz + d) > 0`
  set act : ℂ → ℂ := fun z => ((g.1.1 0 0 : ℂ) * z + (g.1.1 0 1 : ℂ)) / cocyc g.1 z with hact
  have hactU : ∀ z : UpperHalfPlane, act z = (g.1 • z : UpperHalfPlane) :=
    fun z => (coe_smul_eq g.1 z).symm
  set H : ℂ → ℂ := fun z => halfLattice (fun n => χ n) (act z) -
    nuChi χ g * cocyc g.1 z ^ (1 / 2 : ℂ) * halfLattice (fun n => χ n) z with hH
  have hHd : DifferentiableOn ℂ H {z | 0 < z.im} := by
    intro z hz
    set w : UpperHalfPlane := ⟨z, hz⟩ with hw
    have h1 : DifferentiableAt ℂ (cocyc g.1) z := by unfold cocyc; fun_prop
    have h2 : DifferentiableAt ℂ act z :=
      DifferentiableAt.div (by fun_prop) h1 (cocyc_ne_zero g.1 hz)
    have h3 : 0 < (act z).im := by
      have := hactU w
      change act z = _ at this
      rw [this]; exact (g.1 • w).im_pos
    have hP : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ (halfLattice fun n => χ n) z := fun z hz =>
      (differentiableOn_halfLattice χ z hz).differentiableAt (isOpen_upper.mem_nhds hz)
    have h4 : DifferentiableAt ℂ (fun z => halfLattice (fun n => χ n) (act z)) z :=
      DifferentiableAt.comp (g := halfLattice fun n => χ n) z (hP _ h3) h2
    have h5 : DifferentiableAt ℂ (fun z => cocyc g.1 z ^ (1 / 2 : ℂ)) z :=
      h1.cpow_const (cocyc_mem_slitPlane hc w)
    exact (h4.sub ((h5.const_mul _).mul (hP z hz))).differentiableWithinAt
  have hrel : ∀ z : UpperHalfPlane, H z = jChi χ g z * defect (halfProj χ) g z := fun z => by
    rw [hH, slash_defect_apply]
    change halfLattice (fun n => χ n) (act z) - _ = _ * (_ * halfLattice (fun n => χ n)
      (g.1 • z : UpperHalfPlane) - halfLattice (fun n => χ n) z)
    rw [hactU, ← jChi_eq_nu, mul_sub, mul_inv_cancel_left₀ (jChi χ g z).ne_zero]
  obtain ⟨p1, p2⟩ := exists_side g.1 hc (g.1.1 1 0 : ℝ)
  have hpos : (0 : ℝ) < (g.1.1 1 0 : ℝ) * (g.1.1 1 0 : ℝ) := mul_self_pos.2 hc'
  set z₁ : ℂ := (cuspPt g.1 + (g.1.1 1 0 : ℝ) : ℝ) + I with hz₁
  have hev : H =ᶠ[𝓝 z₁] 0 := by
    have ho : IsOpen ({z : ℂ | 0 < z.im} ∩ {z : ℂ | 0 < (cocyc g.1 z).re}) :=
      isOpen_upper.inter (isOpen_lt continuous_const (continuous_cocyc_re g.1))
    filter_upwards [ho.mem_nhds ⟨p1, by change 0 < (cocyc g.1 z₁).re; rw [p2]; exact hpos⟩]
      with z hz
    have h1 := defect_halfProj_pos χ hodd g hc ⟨z, hz.1⟩ hz.2
    have hoff : z ∈ offRay (cuspPt g.1) := by
      left
      intro h
      have h3 : 0 < (cocyc g.1 z).re := hz.2
      rw [cocyc_eq_cusp hc] at h3
      simp [← h] at h3
    have h2 := hrel ⟨z, hz.1⟩
    rw [h1, show periodInt χ g.1 ((⟨z, hz.1⟩ : UpperHalfPlane) : ℂ) = 0 from hzero z hoff,
      mul_zero, mul_zero] at h2
    exact h2
  have hall := (hHd.analyticOnNhd isOpen_upper
    ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_upper p1 hev
  funext τ
  have h1 := hrel τ
  rw [hall τ.im_pos] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (jChi χ g τ).ne_zero

/-- **Section 11**, remark after Lemma 11.2: `P_χ` is not invariant under any subgroup of finite
index of `Γ₀(4f²)`. -/
theorem halfProj_not_invariant (hodd : χ.Odd) (H : Subgroup (Gamma0 (4 * f ^ 2)))
    (hH : H.index ≠ 0) : ∃ g ∈ H, op g • halfProj χ ≠ halfProj χ := by
  have hp : ∀ n : ℕ, lowerFour ^ n = lowerFour ^ (n : ℤ) := fun n => (zpow_natCast _ _).symm
  have hmem : lowerFour ^ (f ^ 2) ∈ Gamma0 (4 * f ^ 2) := by
    rw [hp, Gamma0_mem, lowerFour_zpow]
    have : (((4 * f ^ 2 : ℕ)) : ZMod (4 * f ^ 2)) = 0 := ZMod.natCast_self _
    push_cast at this ⊢
    simpa using this
  obtain ⟨n, hn, -, hnH⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hH ⟨_, hmem⟩
  refine ⟨_, hnH, fun h => ?_⟩
  refine defect_halfProj_ne_zero χ hodd _ ?_ (sub_eq_zero.2 h)
  have h1 : ((⟨lowerFour ^ (f ^ 2), hmem⟩ : Gamma0 (4 * f ^ 2)) ^ n).1 =
      lowerFour ^ ((f ^ 2 * n : ℕ) : ℤ) := by
    rw [Subgroup.coe_pow, ← pow_mul, hp]
  rw [h1, lowerFour_zpow]
  have hf : f ≠ 0 := NeZero.ne f
  simp [hf, hn.ne']

end Nonzero

end CompletionMachine
