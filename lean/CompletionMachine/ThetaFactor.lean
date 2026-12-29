/-
"Ramanujan's Completion Machine", Section 11: the automorphy factor `J_χ` of equation (15) with its
properties (a) to (d), the slash action on `Γ₀(4f²)`, and the growth of `Θ_χ`: it is holomorphic on
the upper half-plane, decays exponentially at `i∞`, and tends to zero at every cusp `-d/c` with
`(a b; c d) ∈ Γ₀(4f²)`, `c ≠ 0`, inside every sector.
-/
import CompletionMachine.RadialLimit
import CompletionMachine.Slash
import CompletionMachine.ThetaLaw
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

namespace CompletionMachine

open Complex MeasureTheory Set Filter Topology CongruenceSubgroup MatrixGroups MulOpposite

/-! ### The automorphy factor -/

section Factor

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)

omit [NeZero f] in
lemma dvd_lowerLeft {g : SL(2, ℤ)} (hg : g ∈ Gamma0 (4 * f ^ 2)) :
    ((g.1 1 0 : ℤ) : ZMod f) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine dvd_trans ?_ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hg))
  exact ⟨4 * f, by push_cast; ring⟩

omit [NeZero f] in
lemma lowerRight_unit {g : SL(2, ℤ)} (hg : g ∈ Gamma0 (4 * f ^ 2)) :
    IsUnit ((g.1 1 1 : ℤ) : ZMod f) := by
  have := g.2
  rw [Matrix.det_fin_two] at this
  have := congrArg (Int.cast (R := ZMod f)) this
  push_cast at this
  rw [dvd_lowerLeft hg, mul_zero, sub_zero, mul_comm] at this
  exact IsUnit.of_mul_eq_one _ this

omit [NeZero f] in
lemma norm_chi_lowerRight {g : SL(2, ℤ)} (hg : g ∈ Gamma0 (4 * f ^ 2)) :
    ‖χ ((g.1 1 1 : ℤ) : ZMod f)‖ = 1 := by
  obtain ⟨u, hu⟩ := lowerRight_unit hg
  rw [← hu]
  exact χ.unit_norm_eq_one u

lemma two_mul_im_pos (z : UpperHalfPlane) : 0 < (2 * (z : ℂ)).im := by
  have := z.im_pos; simpa using this

lemma theta_two_ne_zero (z : UpperHalfPlane) : jacobiTheta (2 * z) ≠ 0 :=
  jacobiTheta_ne_zero (two_mul_im_pos z)

omit [NeZero f] in
lemma jChi_value_ne_zero (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    χ ((g.1.1 1 1 : ℤ) : ZMod f) *
      (jacobiTheta (2 * (g.1 • z : UpperHalfPlane)) / jacobiTheta (2 * z)) ≠ 0 := by
  refine mul_ne_zero ?_ (div_ne_zero (theta_two_ne_zero _) (theta_two_ne_zero _))
  rw [← norm_ne_zero_iff, norm_chi_lowerRight χ g.2]
  exact one_ne_zero

/-- **Section 11**, equation (15): the automorphy factor `J_χ(γ, z) = χ(d) θ(γz)/θ(z)` of
`γ = (a b; c d) ∈ Γ₀(4f²)`. -/
noncomputable def jChi (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) : ℂˣ :=
  Units.mk0 _ (jChi_value_ne_zero χ g z)

omit [NeZero f] in
lemma coe_jChi (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    (jChi χ g z : ℂ) = χ ((g.1.1 1 1 : ℤ) : ZMod f) *
      (jacobiTheta (2 * (g.1 • z : UpperHalfPlane)) / jacobiTheta (2 * z)) := rfl

/-- Equation (15): `Θ_χ(γz) = J_χ(γ, z) (cz + d) Θ_χ(z)`. -/
theorem unaryTheta_jChi (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    unaryTheta (fun n => χ n) (g.1 • z : UpperHalfPlane) =
      jChi χ g z * cocyc g.1 z * unaryTheta (fun n => χ n) z :=
  unaryTheta_smul χ g.2 z

omit [NeZero f] in
/-- **Section 11**, property (a): `J_χ(γ₁γ₂, z) = J_χ(γ₁, γ₂z) J_χ(γ₂, z)`. -/
theorem jChi_cocycle : IsAutomorphyFactor (jChi χ) := by
  intro g h z
  apply Units.ext
  have hd : ((((g * h).1.1 1 1 : ℤ)) : ZMod f) =
      ((g.1.1 1 1 : ℤ) : ZMod f) * ((h.1.1 1 1 : ℤ) : ZMod f) := by
    have : (g * h).1.1 1 1 = g.1.1 1 0 * h.1.1 0 1 + g.1.1 1 1 * h.1.1 1 1 := by
      rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]; push_cast
    rw [dvd_lowerLeft g.2, zero_mul, zero_add]
  rw [Units.val_mul, coe_jChi, coe_jChi, coe_jChi, hd, map_mul, Subgroup.coe_mul, mul_smul,
    show h • z = h.1 • z from rfl]
  have h1 := theta_two_ne_zero z
  have h2 := theta_two_ne_zero (h.1 • z)
  field_simp

omit [NeZero f] in
/-- **Section 11**, property (b), first formula: `J_χ(γ, z)² = χ(d)² (-1/d) (cz + d)`. -/
theorem jChi_sq (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    (jChi χ g z : ℂ) ^ 2 = χ ((g.1.1 1 1 : ℤ) : ZMod f) ^ 2 *
      (ZMod.χ₄ (g.1.1 1 1 : ZMod 4) : ℂ) * cocyc g.1 z := by
  rw [coe_jChi, mul_pow, theta_quotient_sq (Gamma0_four_of_level g.2)]; ring

lemma cocyc_of_lowerLeft {g : SL(2, ℤ)} (hc : g.1 1 0 = 0) (z : ℂ) : cocyc g z = (g.1 1 1 : ℂ) := by
  rw [cocyc, hc]; simp

lemma cocyc_mem_slitPlane {g : SL(2, ℤ)} (hc : g.1 1 0 ≠ 0) (z : UpperHalfPlane) :
    cocyc g z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  right
  have : (cocyc g z).im = (g.1 1 0 : ℝ) * (z : ℂ).im := by simp [cocyc]
  rw [this]
  exact mul_ne_zero (by exact_mod_cast hc) z.im_pos.ne'

lemma continuous_cocyc_cpow (g : SL(2, ℤ)) (s : ℂ) :
    Continuous fun z : UpperHalfPlane => cocyc g z ^ s := by
  by_cases hc : g.1 1 0 = 0
  · simp only [cocyc_of_lowerLeft hc]; exact continuous_const
  · refine continuous_iff_continuousAt.2 fun z => ?_
    refine ContinuousAt.cpow ?_ continuousAt_const (cocyc_mem_slitPlane hc z)
    unfold cocyc
    exact (UpperHalfPlane.continuous_coe.const_mul _ |>.add_const _).continuousAt

omit [NeZero f] in
lemma continuous_jChi (g : Gamma0 (4 * f ^ 2)) :
    Continuous fun z : UpperHalfPlane => (jChi χ g z : ℂ) := by
  have h : Continuous fun z : UpperHalfPlane => jacobiTheta (2 * z) :=
    continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (g := jacobiTheta) (differentiableAt_jacobiTheta (two_mul_im_pos z)
        ).continuousAt (UpperHalfPlane.continuous_coe.const_mul 2).continuousAt
  have hg : Continuous fun z : UpperHalfPlane => g.1 • z := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    have e : ((↑) : UpperHalfPlane → ℂ) ∘ (fun z : UpperHalfPlane => g.1 • z) =
        fun z : UpperHalfPlane =>
        ((g.1.1 0 0 : ℂ) * z + (g.1.1 0 1 : ℂ)) / cocyc g.1 z := funext fun z => coe_smul_eq g.1 z
    rw [e]
    refine Continuous.div ?_ ?_ fun z => cocyc_ne_zero g.1 z.im_pos
    · exact (UpperHalfPlane.continuous_coe.const_mul _).add_const _
    · unfold cocyc; exact (UpperHalfPlane.continuous_coe.const_mul _).add_const _
  simp only [coe_jChi]
  exact continuous_const.mul ((h.comp hg).div h theta_two_ne_zero)

/-- The constant `ν_χ(γ)` of property (b), read off at the point `i`. -/
noncomputable def nuChi (g : Gamma0 (4 * f ^ 2)) : ℂ :=
  jChi χ g UpperHalfPlane.I / cocyc g.1 UpperHalfPlane.I ^ (1 / 2 : ℂ)

lemma cpow_half_sq (u : ℂ) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  rw [← cpow_nat_mul]; norm_num

omit [NeZero f] in
/-- **Section 11**, property (b): `J_χ(γ, z) = ν_χ(γ) (cz + d)^{1/2}` on the principal branch. -/
theorem jChi_eq_nu (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    (jChi χ g z : ℂ) = nuChi χ g * cocyc g.1 z ^ (1 / 2 : ℂ) := by
  have h0 : ∀ z : UpperHalfPlane, cocyc g.1 z ^ (1 / 2 : ℂ) ≠ 0 := fun z h => by
    have := cpow_half_sq (cocyc g.1 z)
    rw [h] at this
    exact cocyc_ne_zero g.1 z.im_pos (by rw [← this]; simp)
  have hsq : ∀ z : UpperHalfPlane, ((jChi χ g z : ℂ) / cocyc g.1 z ^ (1 / 2 : ℂ)) ^ 2 =
      χ ((g.1.1 1 1 : ℤ) : ZMod f) ^ 2 * (ZMod.χ₄ (g.1.1 1 1 : ZMod 4) : ℂ) := fun z => by
    rw [div_pow, jChi_sq, cpow_half_sq, mul_div_cancel_right₀ _ (cocyc_ne_zero g.1 z.im_pos)]
  have hcont : Continuous fun z : UpperHalfPlane =>
      (jChi χ g z : ℂ) / cocyc g.1 z ^ (1 / 2 : ℂ) :=
    (continuous_jChi χ g).div (continuous_cocyc_cpow g.1 _) h0
  have key := (isPreconnected_univ (α := UpperHalfPlane)).eq_of_sq_eq hcont.continuousOn
    (continuousOn_const (c := nuChi χ g)) (fun z _ => by
      simp only [Pi.pow_apply]; rw [hsq, nuChi, hsq])
    (fun {z} _ => div_ne_zero (jChi χ g _).ne_zero (h0 _)) (mem_univ UpperHalfPlane.I) rfl
  have := key (mem_univ z)
  simp only at this
  rw [← this, div_mul_cancel₀ _ (h0 z)]

omit [NeZero f] in
lemma chi_four_lowerRight (g : Gamma0 (4 * f ^ 2)) :
    (ZMod.χ₄ (g.1.1 1 1 : ZMod 4) : ℂ) ^ 2 = 1 := by
  have h3 : (g.1.1 1 1 : ZMod 4) * (g.1.1 0 0 : ZMod 4) = 1 := by
    have hc : ((g.1.1 1 0 : ℤ) : ZMod 4) = 0 := Gamma0_mem.1 (Gamma0_four_of_level g.2)
    have := g.1.2
    rw [Matrix.det_fin_two] at this
    have := congrArg (Int.cast (R := ZMod 4)) this
    push_cast at this
    rw [hc, mul_zero, sub_zero, mul_comm] at this
    exact this
  have h4 : ∀ x y : ZMod 4, x * y = 1 → ZMod.χ₄ x ^ 2 = 1 := by decide
  exact_mod_cast h4 _ _ h3

omit [NeZero f] in
/-- **Section 11**, property (b): `ν_χ(γ)` has modulus one. -/
theorem norm_nuChi (g : Gamma0 (4 * f ^ 2)) : ‖nuChi χ g‖ = 1 := by
  have h1 : nuChi χ g ^ 2 =
      χ ((g.1.1 1 1 : ℤ) : ZMod f) ^ 2 * (ZMod.χ₄ (g.1.1 1 1 : ZMod 4) : ℂ) := by
    rw [nuChi, div_pow, jChi_sq, cpow_half_sq,
      mul_div_cancel_right₀ _ (cocyc_ne_zero g.1 UpperHalfPlane.I.im_pos)]
  have h2 : ‖nuChi χ g‖ ^ 4 = 1 := by
    rw [← norm_pow, show 4 = 2 * 2 by norm_num, pow_mul, h1, mul_pow, chi_four_lowerRight, mul_one,
      ← pow_mul, norm_pow, norm_chi_lowerRight χ g.2, one_pow]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h2

omit [NeZero f] in
lemma norm_jChi (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    ‖(jChi χ g z : ℂ)‖ = ‖cocyc g.1 z‖ ^ (1 / 2 : ℝ) := by
  rw [jChi_eq_nu, norm_mul, norm_nuChi, one_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]

/-- **Section 11**, property (b), second formula: `Θ_χ(γz) = ν_χ(γ) (cz + d)^{3/2} Θ_χ(z)`, where
`(cz + d)^{3/2} = (cz + d)(cz + d)^{1/2}`. -/
theorem unaryTheta_nu (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    unaryTheta (fun n => χ n) (g.1 • z : UpperHalfPlane) =
      nuChi χ g * (cocyc g.1 z * cocyc g.1 z ^ (1 / 2 : ℂ)) * unaryTheta (fun n => χ n) z := by
  rw [unaryTheta_jChi, jChi_eq_nu]; ring

/-- The matrix `-γ`, as an element of `Γ₀(4f²)`. -/
def negG (g : Gamma0 (4 * f ^ 2)) : Gamma0 (4 * f ^ 2) :=
  ⟨-g.1, by
    have := Gamma0_mem.1 g.2
    rw [Gamma0_mem]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, neg_eq_zero]
    exact this⟩

omit [NeZero f] in
lemma negG_smul (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) : (negG g).1 • z = g.1 • z :=
  ModularGroup.SL_neg_smul g.1 z

omit [NeZero f] in
lemma cocyc_negG (g : Gamma0 (4 * f ^ 2)) (z : ℂ) : cocyc (negG g).1 z = -cocyc g.1 z := by
  change cocyc (-g.1) z = _
  rw [cocyc, cocyc]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
  ring

omit [NeZero f] in
/-- **Section 11**, property (d): for odd `χ`, `J_χ(-γ, z) = -J_χ(γ, z)`. -/
theorem jChi_negG (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    (jChi χ (negG g) z : ℂ) = -jChi χ g z := by
  rw [coe_jChi, coe_jChi, negG_smul]
  have : (((negG g).1.1 1 1 : ℤ) : ZMod f) = -1 * ((g.1.1 1 1 : ℤ) : ZMod f) := by
    change (((-g.1 : SL(2, ℤ)).1 1 1 : ℤ) : ZMod f) = _
    simp [Matrix.SpecialLinearGroup.coe_neg]
  rw [this, map_mul, hodd]; ring

omit [NeZero f] in
/-- **Section 11**, property (d): `J_χ(-I, z) = χ(-1) = -1` for odd `χ`. -/
theorem jChi_neg_one (hodd : χ.Odd) (z : UpperHalfPlane) :
    (jChi χ (negG (1 : Gamma0 (4 * f ^ 2))) z : ℂ) = -1 := by
  rw [jChi_negG χ hodd, (jChi_cocycle χ).one]; simp

omit [NeZero f] in
/-- **Section 11**, property (d): `J_χ(γ, z) = θ(γz)/θ(z)` if `d ≡ 1` modulo `f`, in particular on
`Γ₁(4f²)`. -/
theorem jChi_of_lowerRight_eq_one (g : Gamma0 (4 * f ^ 2)) (hd : ((g.1.1 1 1 : ℤ) : ZMod f) = 1)
    (z : UpperHalfPlane) : (jChi χ g z : ℂ) =
      jacobiTheta (2 * (g.1 • z : UpperHalfPlane)) / jacobiTheta (2 * z) := by
  rw [coe_jChi, hd, map_one, one_mul]

/-- The half-lattice projector `P_χ` as an element of the space of functions on the upper
half-plane with the slash action `(F|γ)(τ) = J_χ(γ, τ)⁻¹ F(γτ)`. -/
noncomputable def halfProj : SlashFun (jChi_cocycle χ) := fun z => halfLattice (fun n => χ n) z

omit [NeZero f] in
/-- **Section 11**, property (d): `F|(-γ) = -(F|γ)` for every `F` if `χ` is odd. -/
theorem slash_negG (hodd : χ.Odd) (F : SlashFun (jChi_cocycle χ)) (g : Gamma0 (4 * f ^ 2)) :
    op (negG g) • F = -(op g • F) := by
  funext z
  change (op (negG g) • F) z = -((op g • F) z)
  rw [slash_apply, slash_apply, jChi_negG χ hodd]
  have : negG g • z = g • z := negG_smul g z
  rw [this, inv_neg, neg_mul]

omit [NeZero f] in
/-- **Section 11**, property (d): `D_{-I}(F) = -2F` for every `F` if `χ` is odd. -/
theorem defect_neg_one (hodd : χ.Odd) (F : SlashFun (jChi_cocycle χ)) :
    defect F (negG (1 : Gamma0 (4 * f ^ 2))) = -((2 : ℂ) • F) := by
  have h : op (negG (1 : Gamma0 (4 * f ^ 2))) • F = -F := by
    rw [slash_negG χ hodd, op_one, one_smul]
  rw [defect, h, two_smul]; abel

end Factor

/-! ### The growth of `Θ_χ` -/

section Growth

variable {χ : ℤ → ℂ}

/-- `Θ_χ` is holomorphic on the upper half-plane. -/
theorem differentiableOn_unaryTheta (hodd : ∀ n, χ (-n) = -χ n) (hχ : ∀ n, ‖χ n‖ ≤ 1) :
    DifferentiableOn ℂ (unaryTheta χ) {z | 0 < z.im} := by
  intro z hz
  have hz0 : 0 < z.im := hz
  set U : Set ℂ := {w | z.im / 2 < w.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  have hzU : z ∈ U := by change z.im / 2 < z.im; linarith
  have h1 : DifferentiableOn ℂ
      (fun w => ∑' n : ℕ, ((n + 1 : ℤ) : ℂ) * χ (n + 1) * qSq (n + 1) w) U := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_succ_mul_exp (half_pos hz0)).mul_left 1) (fun n => ?_) hUo fun n w hw => ?_
    · unfold qSq; fun_prop
    · refine (norm_theta_term_le hχ n w).trans ?_
      have : z.im / 2 ≤ w.im := le_of_lt hw
      gcongr
  have h2 : DifferentiableAt ℂ (fun w => 2 * ∑' n : ℕ, ((n + 1 : ℤ) : ℂ) * χ (n + 1) *
      qSq (n + 1) w) z := ((h1 z hzU).differentiableAt (hUo.mem_nhds hzU)).const_mul 2
  refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz] with w hw
  exact unaryTheta_eq hodd hχ hw

/-- `Θ_χ` decays like `e^{-2π Im z}` for `Im z ≥ y₀ > 0`. -/
theorem unaryTheta_decay (hodd : ∀ n, χ (-n) = -χ n) (hχ : ∀ n, ‖χ n‖ ≤ 1) (y₀ : ℝ) (hy : 0 < y₀) :
    ∃ K, ∀ z : ℂ, y₀ ≤ z.im → ‖unaryTheta χ z‖ ≤ K * Real.exp (-(2 * Real.pi * z.im)) := by
  have hr : 0 < 2 * Real.pi * y₀ := by positivity
  have hS : Summable fun n : ℕ => ((n : ℝ) + 1) * Real.exp (-(2 * Real.pi * y₀) * n) := by
    have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 hr
    have h2 := Real.summable_pow_mul_exp_neg_nat_mul 0 hr
    refine (h1.add h2).congr fun n => ?_
    rw [pow_one, pow_zero]; ring
  refine ⟨2 * ∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-(2 * Real.pi * y₀) * n), fun z hz => ?_⟩
  have hz0 : 0 < z.im := hy.trans_le hz
  have hb : ∀ n : ℕ, ‖((n + 1 : ℤ) : ℂ) * χ (n + 1) * qSq (n + 1) z‖ ≤
      ((n : ℝ) + 1) * Real.exp (-(2 * Real.pi * y₀) * n) * Real.exp (-(2 * Real.pi * z.im)) := by
    intro n
    refine (norm_theta_term_le hχ n z).trans ?_
    rw [one_mul, mul_assoc ((n : ℝ) + 1), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 : y₀ * n + z.im ≤ ((n : ℝ) + 1) ^ 2 * z.im := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg hn (sub_nonneg.2 hz), mul_nonneg (mul_nonneg hn hn) hz0.le,
        mul_nonneg hn hz0.le]
    nlinarith [Real.pi_pos]
  have hsum := hS.mul_right (Real.exp (-(2 * Real.pi * z.im)))
  rw [unaryTheta_eq hodd hχ hz0, norm_mul, Complex.norm_ofNat, mul_assoc]
  gcongr
  rw [← tsum_mul_right]
  exact tsum_of_norm_bounded hsum.hasSum hb

end Growth

section Cusp

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)

omit [NeZero f] in
lemma chi_int_odd (hodd : χ.Odd) (n : ℤ) : χ ((-n : ℤ) : ZMod f) = -χ (n : ZMod f) := by
  rw [Int.cast_neg, ← neg_one_mul, map_mul, hodd, neg_one_mul]

/-- The cusp `γ⁻¹(i∞) = -d/c` of `γ = (a b; c d)`, `c ≠ 0`. -/
noncomputable def cuspPt (g : SL(2, ℤ)) : ℝ := -(g.1 1 1 : ℝ) / (g.1 1 0 : ℝ)

lemma cocyc_eq_cusp {g : SL(2, ℤ)} (hc : g.1 1 0 ≠ 0) (z : ℂ) :
    cocyc g z = (g.1 1 0 : ℂ) * (z - cuspPt g) := by
  have : (g.1 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  rw [cocyc, cuspPt]; push_cast; field_simp; ring

/-- `Θ_χ` tends to zero at the cusp `-d/c` inside every sector. -/
theorem unaryTheta_cusp (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) (M : ℝ) :
    Tendsto (unaryTheta fun n => χ n) (𝓝[sectorNear M (cuspPt g.1)] (cuspPt g.1 : ℂ)) (𝓝 0) := by
  set x₀ := cuspPt g.1 with hx₀
  set c : ℝ := |(g.1.1 1 0 : ℝ)| with hcdef
  have hc0 : 0 < c := abs_pos.2 (by exact_mod_cast hc)
  set κ : ℝ := (c * (|M| + 1))⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨K, hK⟩ := unaryTheta_decay (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd)
    (fun n => χ.norm_le_one _) 1 one_pos
  -- the size of `cz + d`
  have hv : ∀ z : ℂ, ‖cocyc g.1 z‖ = c * ‖z - x₀‖ := fun z => by
    rw [cocyc_eq_cusp hc, norm_mul, Complex.norm_intCast]
  have hv0 : Tendsto (fun z : ℂ => ‖cocyc g.1 z‖⁻¹) (𝓝[sectorNear M x₀] (x₀ : ℂ)) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h : Continuous fun z : ℂ => c * ‖z - x₀‖ := by fun_prop
      have := (h.tendsto (x₀ : ℂ)).mono_left (nhdsWithin_le_nhds (s := sectorNear M x₀))
      simp only [sub_self, norm_zero, mul_zero] at this
      exact this.congr fun z => (hv z).symm
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact norm_pos_iff.2 (cocyc_ne_zero g.1 hz.1)
  have hlim : Tendsto (fun z : ℂ => |K| * ((‖cocyc g.1 z‖⁻¹) ^ (3 / 2 : ℝ) *
      Real.exp (-(2 * Real.pi * κ) * ‖cocyc g.1 z‖⁻¹))) (𝓝[sectorNear M x₀] (x₀ : ℂ)) (𝓝 0) := by
    have := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) (2 * Real.pi * κ)
      (by positivity)).comp hv0).const_mul |K|
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin, hv0.eventually_ge_atTop κ⁻¹] with z hz hz1
  set v := ‖cocyc g.1 z‖ with hvdef
  have hvpos : 0 < v := norm_pos_iff.2 (cocyc_ne_zero g.1 hz.1)
  set w : UpperHalfPlane := ⟨z, hz.1⟩ with hw
  have hwz : (w : ℂ) = z := rfl
  -- the height of `γz`
  have him : κ * v⁻¹ ≤ ((g.1 • w : UpperHalfPlane) : ℂ).im := by
    have e1 : ((g.1 • w : UpperHalfPlane) : ℂ).im = z.im / v ^ 2 := by
      have := ModularGroup.im_smul_eq_div_normSq g.1 w
      rw [Complex.normSq_eq_norm_sq] at this
      exact this
    have e2 : v ≤ c * (|M| + 1) * z.im := by
      rw [hvdef, hv, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc0.le
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, abs_of_pos hz.1]
      have : M * z.im ≤ |M| * z.im := mul_le_mul_of_nonneg_right (le_abs_self M) hz.1.le
      linarith [hz.2]
    rw [e1, le_div_iff₀ (by positivity), hκ]
    calc (c * (|M| + 1))⁻¹ * v⁻¹ * v ^ 2 = (c * (|M| + 1))⁻¹ * v := by field_simp
      _ ≤ (c * (|M| + 1))⁻¹ * (c * (|M| + 1) * z.im) := by gcongr
      _ = z.im := by field_simp
  have him1 : 1 ≤ ((g.1 • w : UpperHalfPlane) : ℂ).im := by
    refine le_trans ?_ him
    calc 1 = κ * κ⁻¹ := by field_simp
      _ ≤ κ * v⁻¹ := by gcongr
  have h1 := hK _ him1
  have h2 := congrArg norm (unaryTheta_jChi χ g w)
  rw [norm_mul, norm_mul, norm_jChi, hwz, ← hvdef] at h2
  have h3 : v ^ (1 / 2 : ℝ) * v = v ^ (3 / 2 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one v]
    rw [← Real.rpow_add hvpos]; norm_num
  rw [h3] at h2
  have h4 : ‖unaryTheta (fun n => χ n) z‖ =
      (v⁻¹) ^ (3 / 2 : ℝ) * ‖unaryTheta (fun n => χ n) (g.1 • w : UpperHalfPlane)‖ := by
    rw [h2, Real.inv_rpow hvpos.le, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [h4]
  calc _ ≤ (v⁻¹) ^ (3 / 2 : ℝ) * (|K| * Real.exp (-(2 * Real.pi * κ) * v⁻¹)) := by
        gcongr
        refine h1.trans (mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 ?_) (by positivity)
          (abs_nonneg K))
        nlinarith [Real.pi_pos]
    _ = _ := by ring

end Cusp

end CompletionMachine
