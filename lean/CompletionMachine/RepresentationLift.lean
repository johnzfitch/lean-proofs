/-
"Ramanujan's Completion Machine", Remark 20.4: the functions `P_χ|γ`, `γ ∈ Γ₀(4f²)`, of the
half-lattice face span a space of infinite dimension, also for `γ` in a subgroup of finite index. By
the criterion of Problem 20.3 (`representation_lift` in `PseudoMeasure`) no vector
`(P_χ, F_2, …, F_n)ᵀ` transforms by a constant representation.

The proof. By Lemma 11.2, `C I_γ` is `P_χ + sgn(c) P_χ|γ` to the left of the
line `Re τ = -d/c`, so a linear relation between the `P_χ|γ_i` becomes one between `P_χ` and the
period integrals. Its coefficient at `P_χ` is zero, because `P_χ` has period `1` and the integrals
tend to zero along `τ - n`. The integrals `I_{γ_i}` are holomorphic off their rays, so the relation
continues across the ray of the leftmost cusp `-d_0/c_0`. To the right of the line, `C I_γ` is
`P_χ - sgn(c) P_χ|γ`, again by Lemma 11.2. So the values of `C I_{γ_0}` on the two sides of the ray
differ by the function `2 sgn(c_0) P_χ|γ_0`, which is not zero, and the coefficient of `I_{γ_0}`
vanishes. For the difference as an integral over the ray see `PeriodJump`. This proves more:
functions `P_χ|γ_i` with pairwise different cusps `-d_i/c_i` in `ℙ¹(ℚ)` are linearly independent,
and one function for each cusp gives a basis of the span (`halfProj_basis`).
-/
import CompletionMachine.DefectNonzero
import CompletionMachine.PseudoMeasure
import Mathlib.LinearAlgebra.Dimension.Finite

namespace CompletionMachine

open Complex MeasureTheory Set Filter Topology CongruenceSubgroup MatrixGroups MulOpposite

/-- **Problem 20.3**, the criterion stated there, for a subgroup `H` of `G`: there are
`F₁ = F, F₂, …, F_n` and a representation `ρ : H → GL_n(K)` with `𝐆|γ = ρ(γ) 𝐆` for all `γ ∈ H`
if and only if the translates `F|γ`, `γ ∈ H`, span a finite-dimensional space. Here `G` is any
group and `F` an element of any vector space over `K` with a right action of `G`. -/
theorem representation_lift_subgroup {K M G : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Group G] [DistribMulAction Gᵐᵒᵖ M] [SMulCommClass Gᵐᵒᵖ K M] (H : Subgroup G) (F : M) :
    (∃ (n : ℕ) (v : Fin (n + 1) → M) (ρ : H →* Matrix.GeneralLinearGroup (Fin (n + 1)) K),
      v 0 = F ∧ ∀ (g : H) (i : Fin (n + 1)), op (g : G) • v i = ∑ j, (ρ g).1 i j • v j) ↔
    FiniteDimensional K (Submodule.span K (range fun g : H => op (g : G) • F)) := by
  let _ : DistribMulAction Hᵐᵒᵖ M := DistribMulAction.compHom M H.subtype.op
  have _ : SMulCommClass Hᵐᵒᵖ K M := ⟨fun h t m => smul_comm (op (h.unop : G)) t m⟩
  exact representation_lift (G := H) F

/-- The part of the plane to the left of the line `Re z = x₁`, without the ray above `x₀ < x₁`, is
connected. -/
lemma isPreconnected_offRay_inter {x₀ x₁ : ℝ} (h01 : x₀ < x₁) :
    IsPreconnected (offRay x₀ ∩ {z | z.re < x₁}) := by
  have h1 : IsPreconnected {z : ℂ | z.re < x₀} := (convex_halfSpace_re_lt x₀).isPreconnected
  have h2 : IsPreconnected ({z : ℂ | z.im < 0} ∩ {z | z.re < x₁}) :=
    ((convex_halfSpace_im_lt 0).inter (convex_halfSpace_re_lt x₁)).isPreconnected
  have h3 : IsPreconnected ({z : ℂ | x₀ < z.re} ∩ {z | z.re < x₁}) :=
    ((convex_halfSpace_re_gt x₀).inter (convex_halfSpace_re_lt x₁)).isPreconnected
  obtain ⟨x, hx, hx'⟩ := exists_between h01
  have h4 := h1.union (((x₀ - 1 : ℝ) : ℂ) - I) (by simp)
    (show _ ∈ {z : ℂ | z.im < 0} ∩ {z | z.re < x₁} from ⟨by simp, by simp; linarith⟩) h2
  have h5 := h4.union ((x : ℂ) - I) (Or.inr ⟨by simp, by simpa using hx'⟩)
    (show _ ∈ {z : ℂ | x₀ < z.re} ∩ {z | z.re < x₁} from
      ⟨by simpa using hx, by simpa using hx'⟩) h3
  convert h5 using 1
  ext z
  simp only [offRay, mem_inter_iff, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨h | h, h'⟩
    · rcases lt_or_gt_of_ne h with h | h
      · exact Or.inr ⟨h, h'⟩
      · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h, h'⟩)
  · rintro ((h | h) | h)
    · exact ⟨Or.inl h.ne', h.trans h01⟩
    · exact ⟨Or.inr h.1, h.2⟩
    · exact ⟨Or.inl h.1.ne, h.2⟩

section Relations

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)

omit [NeZero f] in
/-- `P_χ|γ` is not identically zero on any nonempty open subset of the upper half-plane. -/
lemma slash_halfProj_not_zero_on (g : Gamma0 (4 * f ^ 2)) {S : Set ℂ} (hS : IsOpen S)
    {τ₀ : UpperHalfPlane} (hτ₀ : (τ₀ : ℂ) ∈ S) :
    ∃ τ : UpperHalfPlane, (τ : ℂ) ∈ S ∧ (op g • halfProj χ) τ ≠ 0 := by
  by_contra! h
  refine halfLattice_not_eventually_zero χ (g.1 • τ₀).im_pos ?_
  have hcont : Continuous fun w : UpperHalfPlane => ((g.1⁻¹ • w : UpperHalfPlane) : ℂ) :=
    UpperHalfPlane.continuous_coe.comp
      (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g.1⁻¹))
  have h1 : ∀ᶠ w in 𝓝 (g.1 • τ₀), ((g.1⁻¹ • w : UpperHalfPlane) : ℂ) ∈ S :=
    hcont.continuousAt.eventually (hS.mem_nhds (by
      change ((g.1⁻¹ • g.1 • τ₀ : UpperHalfPlane) : ℂ) ∈ S
      rwa [inv_smul_smul]))
  rw [EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq, eventually_map]
  filter_upwards [h1] with w hw
  have h3 := h _ hw
  rw [slash_apply] at h3
  have h4 := (mul_eq_zero.1 h3).resolve_left (inv_ne_zero (jChi χ g _).ne_zero)
  change halfLattice (fun n => χ n) ((g.1 • g.1⁻¹ • w : UpperHalfPlane) : ℂ) = 0 at h4
  rwa [smul_inv_smul] at h4

/-- **Lemma 11.2** solved for the period integral: `C I_γ = P_χ + sgn(c) P_χ|γ` to the left of the
line `Re τ = -d/c`, and `C I_γ = P_χ - sgn(c) P_χ|γ` to the right of it. -/
theorem eichlerC_mul_periodInt (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) :
    ((τ : ℂ).re < cuspPt g.1 → eichlerC * periodInt χ g.1 τ =
      halfProj χ τ + Real.sign (g.1.1 1 0 : ℝ) * (op g • halfProj χ) τ) ∧
    (cuspPt g.1 < (τ : ℂ).re → eichlerC * periodInt χ g.1 τ =
      halfProj χ τ - Real.sign (g.1.1 1 0 : ℝ) * (op g • halfProj χ) τ) := by
  have hre : (cocyc g.1 τ).re = (g.1.1 1 0 : ℝ) * ((τ : ℂ).re - cuspPt g.1) := by
    rw [cocyc_eq_cusp hc]; simp
  have key := eichler_defect χ hodd g hc τ
  rcases lt_or_gt_of_ne hc with h0 | h0
  · have hc' : (g.1.1 1 0 : ℝ) < 0 := by exact_mod_cast h0
    rw [Real.sign_of_neg hc']
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : 0 < (cocyc g.1 τ).re := by rw [hre]; exact mul_pos_of_neg_of_neg hc' (sub_neg.2 h)
      rw [key h1.ne', Real.sign_of_pos h1]; push_cast; ring
    · have h1 : (cocyc g.1 τ).re < 0 := by rw [hre]; exact mul_neg_of_neg_of_pos hc' (sub_pos.2 h)
      rw [key h1.ne, Real.sign_of_neg h1]; push_cast; ring
  · have hc' : 0 < (g.1.1 1 0 : ℝ) := by exact_mod_cast h0
    rw [Real.sign_of_pos hc']
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : (cocyc g.1 τ).re < 0 := by rw [hre]; exact mul_neg_of_pos_of_neg hc' (sub_neg.2 h)
      rw [key h1.ne, Real.sign_of_neg h1]; push_cast; ring
    · have h1 : 0 < (cocyc g.1 τ).re := by rw [hre]; exact mul_pos hc' (sub_pos.2 h)
      rw [key h1.ne', Real.sign_of_pos h1]; push_cast; ring

/-- `I_γ(τ - n) → 0` as `n → ∞`. -/
lemma tendsto_periodInt_sub_nat (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : ℂ) : Tendsto (fun n : ℕ => periodInt χ g.1 (τ - n)) atTop (𝓝 0) := by
  set F : ℂ → ℂ := unaryTheta fun n => χ n with hFdef
  have hF := differentiableOn_unaryTheta (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd)
    fun _ => χ.norm_le_one _
  have hdecay := unaryTheta_decay (χ := fun n : ℤ => χ n) (chi_int_odd χ hodd)
    fun _ => χ.norm_le_one _
  have hcusp := unaryTheta_cusp χ hodd g hc 0
  obtain ⟨C, hC0, hC⟩ := exists_ray_bound hdecay hcusp
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ cuspPt g.1 - τ.re + n :=
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hdist : ∀ (n : ℕ) (t : ℝ),
      cuspPt g.1 - τ.re + n ≤ ‖(cuspPt g.1 : ℂ) + t * I - (τ - n)‖ := fun n t => by
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    simp; ring
  have hroot : ∀ (n : ℕ) (t : ℝ), 1 ≤ cuspPt g.1 - τ.re + n →
      ‖cutRoot (cuspPt g.1 + t * I - (τ - n))‖ ≤ (cuspPt g.1 - τ.re + n) ^ (-(1 / 2) : ℝ) :=
    fun n t h => by
      rw [norm_cutRoot]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (hdist n t) (by norm_num)
  have h0 : Tendsto (fun n : ℕ => (cuspPt g.1 - τ.re + n) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have key := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (n : ℕ) (t : ℝ) => F (cuspPt g.1 + t * I) *
      cutRoot (cuspPt g.1 + t * I - (τ - n)) * I) (f := fun _ => 0)
    (fun t => C * Real.exp (-(2 * Real.pi) * t)) ?_ ?_ ?_ ?_
  · rw [integral_zero] at key; exact key
  · filter_upwards [hlarge] with n hn
    refine ((integrableOn_ray_cusp hF hdecay hcusp (w := τ - n)
      (Or.inl ?_)).mul_const I).aestronglyMeasurable
    intro h
    simp only [sub_re, natCast_re] at h
    linarith
  · filter_upwards [hlarge] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_I, mul_one, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hC t ht)
    exact (hroot n t hn).trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  · exact (exp_neg_integrableOn_Ioi 0 (b := 2 * Real.pi) (by positivity)).const_mul _
  · refine Eventually.of_forall fun t => ?_
    have h1 := (h0.const_mul ‖F (cuspPt g.1 + t * I)‖)
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hlarge] with n hn
    rw [norm_mul, norm_I, mul_one, norm_mul]
    exact mul_le_mul_of_nonneg_left (hroot n t hn) (norm_nonneg _)

lemma eichlerC_ne_zero : eichlerC ≠ 0 := by
  rw [eichlerC]
  refine div_ne_zero (fun h => I_ne_zero ((cpow_eq_zero_iff _ _).1 h).1) ?_
  exact ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'

omit [NeZero f] in
lemma sign_sq {g : Gamma0 (4 * f ^ 2)} (hc : g.1.1 1 0 ≠ 0) :
    (Real.sign (g.1.1 1 0 : ℝ) : ℂ) * Real.sign (g.1.1 1 0 : ℝ) = 1 :=
  sign_mul_self (by exact_mod_cast hc)

/-- In a linear relation `b P_χ + ∑ a_i P_χ|γ_i = 0` with finite cusps `-d_i/c_i` one has
`b = ∑ sgn(c_i) a_i`. Far to the left the function `C ∑ sgn(c_i) a_i I_{γ_i}` is the multiple
`∑ sgn(c_i) a_i - b` of the periodic function `P_χ`, and it tends to zero. -/
lemma relation_coeff (hodd : χ.Odd) {ι : Type*} {s : Finset ι} {g : ι → Gamma0 (4 * f ^ 2)}
    (hc : ∀ i ∈ s, (g i).1.1 1 0 ≠ 0) {a : ι → ℂ} {b : ℂ}
    (hrel : ∀ τ, b * halfProj χ τ + ∑ i ∈ s, a i * (op (g i) • halfProj χ) τ = 0) :
    b = ∑ i ∈ s, Real.sign ((g i).1.1 1 0 : ℝ) * a i := by
  set σ : ι → ℂ := fun i => (Real.sign ((g i).1.1 1 0 : ℝ) : ℂ) with hσ
  obtain ⟨τ, -, hτ⟩ := slash_halfProj_not_zero_on χ 1 isOpen_univ (mem_univ (UpperHalfPlane.I : ℂ))
  rw [op_one, one_smul] at hτ
  have h1 : Tendsto (fun n : ℕ => ∑ i ∈ s, eichlerC * (σ i * a i *
      periodInt χ (g i).1 ((τ : ℂ) - n))) atTop (𝓝 0) := by
    have := tendsto_finsetSum s fun i hi =>
      ((tendsto_periodInt_sub_nat χ hodd (g i) (hc i hi) τ).const_mul (σ i * a i)).const_mul
        eichlerC
    simpa using this
  have h2 : ∀ᶠ n : ℕ in atTop, ∑ i ∈ s, eichlerC * (σ i * a i *
      periodInt χ (g i).1 ((τ : ℂ) - n)) = (∑ i ∈ s, σ i * a i - b) * halfProj χ τ := by
    have h3 : ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, (τ : ℂ).re - n < cuspPt (g i).1 := by
      rw [Finset.eventually_all]
      intro i _
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop
        ((τ : ℂ).re - cuspPt (g i).1)] with n hn
      linarith
    filter_upwards [h3] with n hn
    set τ' : UpperHalfPlane := ⟨(τ : ℂ) - n, by simpa using τ.im_pos⟩ with hτ'
    have hP : halfProj χ τ' = halfProj χ τ := by
      refine Eq.trans ?_ (halfLattice_add_int (fun n : ℤ => χ n) τ (-n))
      change halfLattice (fun n => χ n) ((τ : ℂ) - n) = _
      push_cast; rw [sub_eq_add_neg]
    have h4 : ∀ i ∈ s, eichlerC * (σ i * a i * periodInt χ (g i).1 ((τ : ℂ) - n)) =
        σ i * a i * halfProj χ τ' + a i * (op (g i) • halfProj χ) τ' := fun i hi => by
      have h5 := (eichlerC_mul_periodInt χ hodd (g i) (hc i hi) τ').1 (by
        change ((τ : ℂ) - n).re < _
        simpa using hn i hi)
      calc _ = σ i * a i * (eichlerC * periodInt χ (g i).1 τ') := by ring
        _ = σ i * a i * halfProj χ τ' + σ i * σ i * a i * (op (g i) • halfProj χ) τ' := by
          rw [h5]; ring
        _ = _ := by rw [show σ i * σ i = 1 from sign_sq (hc i hi), one_mul]
    rw [Finset.sum_congr rfl h4, Finset.sum_add_distrib, ← Finset.sum_mul, ← hP]
    linear_combination hrel τ'
  have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_right hτ)).symm

/-- A linear relation `b P_χ + ∑ a_i P_χ|γ_i = 0` with different finite cusps `-d_i/c_i` is trivial.
The function `∑ sgn(c_i) a_i I_{γ_i}` vanishes to the left of all rays, so it vanishes on both sides
of the leftmost ray with `a_k ≠ 0`. By Lemma 11.2 its value on the right is `-2 a_k P_χ|γ_k / C`. -/
theorem relation_trivial (hodd : χ.Odd) {ι : Type*} {s : Finset ι} {g : ι → Gamma0 (4 * f ^ 2)}
    (hc : ∀ i ∈ s, (g i).1.1 1 0 ≠ 0) (hr : InjOn (fun i => cuspPt (g i).1) s) {a : ι → ℂ} {b : ℂ}
    (hrel : ∀ τ, b * halfProj χ τ + ∑ i ∈ s, a i * (op (g i) • halfProj χ) τ = 0) :
    b = 0 ∧ ∀ i ∈ s, a i = 0 := by
  classical
  have hb := relation_coeff χ hodd hc hrel
  suffices h : ∀ i ∈ s, a i = 0 from
    ⟨by rw [hb]; exact Finset.sum_eq_zero fun i hi => by rw [h i hi, mul_zero], h⟩
  by_contra! hne
  set r : ι → ℝ := fun i => cuspPt (g i).1 with hrdef
  set σ : ι → ℂ := fun i => (Real.sign ((g i).1.1 1 0 : ℝ) : ℂ) with hσ
  -- the leftmost cusp `r k` with a nonzero coefficient, and a point `x₁` before the next one
  obtain ⟨k, hk, hmin⟩ := (s.filter fun i => a i ≠ 0).exists_min_image r (by
    obtain ⟨i, hi, hi'⟩ := hne
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hi'⟩⟩)
  obtain ⟨hks, hak⟩ := Finset.mem_filter.1 hk
  have hlt : ∀ i ∈ s, a i ≠ 0 → i ≠ k → r k < r i := fun i hi hi' hik =>
    lt_of_le_of_ne (hmin i (Finset.mem_filter.2 ⟨hi, hi'⟩)) fun h => hik (hr hi hks h.symm)
  obtain ⟨x₁, hx₁, hx₁'⟩ : ∃ x₁, r k < x₁ ∧ ∀ i ∈ s, a i ≠ 0 → i ≠ k → x₁ < r i := by
    have h1 : ∀ᶠ x in 𝓝[>] r k, ∀ i ∈ s, a i ≠ 0 → i ≠ k → x < r i := by
      rw [Finset.eventually_all]
      intro i hi
      by_cases h : a i ≠ 0 ∧ i ≠ k
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hlt i hi h.1 h.2))] with x hx _ _
        exact hx
      · exact Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ h
    obtain ⟨x, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨x, h3, h2⟩
  set W : Set ℂ := offRay (r k) ∩ {z | z.re < x₁} with hW
  have hWo : IsOpen W := (isOpen_offRay _).inter (isOpen_lt continuous_re continuous_const)
  -- the combination of the period integrals
  set Φ : ℂ → ℂ := fun z => ∑ i ∈ s, σ i * a i * periodInt χ (g i).1 z with hΦ
  have hΦd : DifferentiableOn ℂ Φ W := by
    refine DifferentiableOn.fun_sum fun i hi => ?_
    by_cases hai : a i = 0
    · rw [hai]; simp
    have hd := differentiableOn_periodInt χ hodd (g i) (hc i hi)
    by_cases hik : i = k
    · subst hik
      exact (hd.mono inter_subset_left).const_mul _
    · exact (hd.mono fun z hz => Or.inl (hz.2.trans (hx₁' i hi hai hik)).ne').const_mul _
  -- its values on the two sides of the ray above `r k`
  have hval : ∀ τ : UpperHalfPlane, (τ : ℂ).re < x₁ → (τ : ℂ).re ≠ r k → eichlerC * Φ τ =
      -if r k < (τ : ℂ).re then 2 * a k * (op (g k) • halfProj χ) τ else 0 := by
    intro τ h1 h2
    have h3 : ∀ i ∈ s, eichlerC * (σ i * a i * periodInt χ (g i).1 τ) =
        σ i * a i * halfProj χ τ + a i * (op (g i) • halfProj χ) τ -
          if i = k then (if r k < (τ : ℂ).re then 2 * a k * (op (g k) • halfProj χ) τ else 0)
            else 0 := by
      intro i hi
      have hσi : σ i * σ i = 1 := sign_sq (hc i hi)
      have hleft : (τ : ℂ).re < r i → eichlerC * (σ i * a i * periodInt χ (g i).1 τ) =
          σ i * a i * halfProj χ τ + a i * (op (g i) • halfProj χ) τ := fun h => by
        linear_combination σ i * a i * (eichlerC_mul_periodInt χ hodd (g i) (hc i hi) τ).1 h +
          a i * (op (g i) • halfProj χ) τ * hσi
      by_cases hai : a i = 0
      · rw [hai, ite_eq_right fun h : i = k => hak (h ▸ hai)]; ring
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_left rfl]
        split_ifs with h4
        · linear_combination σ i * a i * (eichlerC_mul_periodInt χ hodd (g i) (hc i hi) τ).2 h4 -
            a i * (op (g i) • halfProj χ) τ * hσi
        · rw [hleft (lt_of_le_of_ne (not_lt.1 h4) h2), sub_zero]
      · rw [ite_eq_right hik, hleft (h1.trans (hx₁' i hi hai hik)), sub_zero]
    rw [hΦ, Finset.mul_sum, Finset.sum_congr rfl h3, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' s k, ite_eq_left hks, Finset.sum_add_distrib, ← Finset.sum_mul, ← hb,
      hrel, zero_sub]
  -- it vanishes to the left of the ray, hence on `W`
  set z₁ : ℂ := ((r k - 1 : ℝ) : ℂ) + I with hz₁
  have hz₁' : z₁.re < r k := by simp [hz₁]
  have hev : Φ =ᶠ[𝓝 z₁] 0 := by
    have ho : IsOpen ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.re < r k}) :=
      isOpen_upper.inter (isOpen_lt continuous_re continuous_const)
    filter_upwards [ho.mem_nhds ⟨by simp [hz₁], hz₁'⟩] with z hz
    have h1 := hval ⟨z, hz.1⟩ (lt_trans hz.2 hx₁) (ne_of_lt hz.2)
    rw [ite_eq_right (not_lt.2 (le_of_lt hz.2)), neg_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left eichlerC_ne_zero
  have hzero := (hΦd.analyticOnNhd hWo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_offRay_inter hx₁) (show z₁ ∈ W from ⟨Or.inl hz₁'.ne', hz₁'.trans hx₁⟩) hev
  -- so `P_χ|γ_k` vanishes on the strip to the right of the ray
  obtain ⟨x, hx1, hx2⟩ := exists_between hx₁
  obtain ⟨τ, hτ, hτ'⟩ := slash_halfProj_not_zero_on χ (g k)
    (S := {z | r k < z.re} ∩ {z | z.re < x₁}) ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)) (τ₀ := ⟨x + I, by simp⟩)
      ⟨by simpa using hx1, by simpa using hx2⟩
  have h1 := hval τ hτ.2 (ne_of_gt hτ.1)
  rw [ite_eq_left (show r k < (τ : ℂ).re from hτ.1), hzero ⟨Or.inl (ne_of_lt hτ.1), hτ.2⟩] at h1
  simp only [Pi.zero_apply, mul_zero, zero_eq_neg, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h1
  exact h1.elim hak hτ'

omit [NeZero f] in
/-- For `c = 0` one has `P_χ|γ = d P_χ`, and `d ≠ 0`. -/
lemma slash_halfProj_of_lowerLeft (hodd : χ.Odd) {g : Gamma0 (4 * f ^ 2)} (hc : g.1.1 1 0 = 0) :
    (g.1.1 1 1 : ℂ) ≠ 0 ∧ op g • halfProj χ = (g.1.1 1 1 : ℂ) • halfProj χ := by
  rcases diag_of_lowerLeft hc with ⟨-, h⟩ | ⟨-, h⟩
  · rw [slash_halfProj_translation χ g hc h, h]; simp
  · rw [slash_halfProj_neg_translation χ hodd g hc h, h]; simp

/-- **Remark 20.4**, in a stronger form. Let `γ_i = (a_i b_i; c_i d_i)` be elements of `Γ₀(4f²)`
whose cusps `-d_i/c_i = γ_i⁻¹(i∞)` in `ℙ¹(ℚ)` are pairwise different; the cusp is `∞` for `c_i = 0`.
Then the functions `P_χ|γ_i` are linearly independent. -/
theorem linearIndependent_slash_halfProj (hodd : χ.Odd) {ι : Type*} (g : ι → Gamma0 (4 * f ^ 2))
    (hg : ∀ i j, i ≠ j →
      (g i).1.1 1 0 * (g j).1.1 1 1 ≠ (g j).1.1 1 0 * (g i).1.1 1 1) :
    LinearIndependent ℂ fun i => op (g i) • halfProj χ := by
  classical
  rw [linearIndependent_iff']
  intro s a hrel
  have h0 : ∀ i ∈ s.filter fun i => (g i).1.1 1 0 = 0, a i • op (g i) • halfProj χ =
      (a i * (g i).1.1 1 1) • halfProj χ := fun i hi => by
    rw [(slash_halfProj_of_lowerLeft χ hodd (Finset.mem_filter.1 hi).2).2, smul_smul]
  rw [← Finset.sum_filter_add_sum_filter_not s fun i => (g i).1.1 1 0 = 0,
    Finset.sum_congr rfl h0, ← Finset.sum_smul] at hrel
  obtain ⟨h1, h2⟩ := relation_trivial χ hodd (s := s.filter fun i => ¬(g i).1.1 1 0 = 0) (g := g)
    (a := a) (fun i hi => (Finset.mem_filter.1 hi).2) (fun i hi j hj h => by
      by_contra hij
      have hi' : ((g i).1.1 1 0 : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.1 hi).2
      have hj' : ((g j).1.1 1 0 : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.1 hj).2
      simp only [cuspPt] at h
      rw [div_eq_div_iff hi' hj'] at h
      refine hg i j hij ?_
      have : ((g i).1.1 1 0 : ℝ) * (g j).1.1 1 1 = (g j).1.1 1 0 * (g i).1.1 1 1 := by linarith
      exact_mod_cast this) fun τ => by
    have h3 := congrFun hrel τ
    refine Eq.trans ?_ h3
    refine congrArg₂ (· + ·) rfl ?_
    exact (Finset.sum_apply τ _ fun i => (a i • op (g i) • halfProj χ : UpperHalfPlane → ℂ)).symm
  intro i hi
  by_cases hci : (g i).1.1 1 0 = 0
  · have h3 : (s.filter fun i => (g i).1.1 1 0 = 0) = {i} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hi, hci⟩, fun j hj => ?_⟩
      by_contra hij
      refine hg j i hij ?_
      rw [(Finset.mem_filter.1 hj).2, hci, zero_mul, zero_mul]
    rw [h3, Finset.sum_singleton] at h1
    exact (mul_eq_zero.1 h1).resolve_right (slash_halfProj_of_lowerLeft χ hodd hci).1
  · exact h2 i (Finset.mem_filter.2 ⟨hi, hci⟩)

/-- For `f ≥ 1` a subgroup `H` of finite index in `Γ₀(4f²)` contains a sequence of matrices whose
cusps `-d/c` in `ℙ¹(ℚ)` are pairwise different. The proof takes the powers of a matrix
`(1 0; m 1) ∈ H` with `m ≠ 0`; the cusp of the `k`-th power is `-1/(mk)`. -/
lemma exists_lower_family (H : Subgroup (Gamma0 (4 * f ^ 2))) (hH : H.index ≠ 0) :
    ∃ g : ℕ → Gamma0 (4 * f ^ 2), (∀ k, g k ∈ H) ∧ ∀ k l, k ≠ l →
      (g k).1.1 1 0 * (g l).1.1 1 1 ≠ (g l).1.1 1 0 * (g k).1.1 1 1 := by
  have hp : ∀ n : ℕ, lowerFour ^ n = lowerFour ^ (n : ℤ) := fun n => (zpow_natCast _ _).symm
  have hmem : lowerFour ^ (f ^ 2) ∈ Gamma0 (4 * f ^ 2) := by
    rw [hp, Gamma0_mem, lowerFour_zpow]
    have : (((4 * f ^ 2 : ℕ)) : ZMod (4 * f ^ 2)) = 0 := ZMod.natCast_self _
    push_cast at this ⊢
    simpa using this
  obtain ⟨n, hn, -, hnH⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hH ⟨_, hmem⟩
  refine ⟨fun k => ((⟨_, hmem⟩ : Gamma0 (4 * f ^ 2)) ^ n) ^ k, fun k => pow_mem hnH k,
    fun k l hkl => ?_⟩
  have h1 : ∀ k : ℕ, (((⟨lowerFour ^ (f ^ 2), hmem⟩ : Gamma0 (4 * f ^ 2)) ^ n) ^ k).1 =
      lowerFour ^ ((f ^ 2 * n * k : ℕ) : ℤ) := fun k => by
    rw [Subgroup.coe_pow, Subgroup.coe_pow, ← pow_mul, ← pow_mul, hp, mul_assoc]
  rw [h1, h1, lowerFour_zpow, lowerFour_zpow]
  have hf : f ≠ 0 := NeZero.ne f
  simpa [hf, hn.ne'] using hkl

/-- **Remark 20.4** for subgroups. Let `χ` be an odd Dirichlet character modulo `f` and `H` a
subgroup of finite index in `Γ₀(4f²)`. The functions `P_χ|γ`, `γ ∈ H`, span a space of infinite
dimension. -/
theorem halfProj_span_infinite_of_finiteIndex (hodd : χ.Odd)
    (H : Subgroup (Gamma0 (4 * f ^ 2))) (hH : H.index ≠ 0) :
    ¬ FiniteDimensional ℂ (Submodule.span ℂ
      (range fun g : H => op (g : Gamma0 (4 * f ^ 2)) • halfProj χ)) := by
  intro hfin
  obtain ⟨g, hgH, hg⟩ := exists_lower_family H hH
  have hli := linearIndependent_slash_halfProj χ hodd g hg
  refine Module.Finite.not_linearIndependent_of_infinite (R := ℂ)
    (fun k => (⟨op (g k) • halfProj χ, Submodule.subset_span ⟨⟨g k, hgH k⟩, rfl⟩⟩ :
      Submodule.span ℂ (range fun g : H => op (g : Gamma0 (4 * f ^ 2)) • halfProj χ))) ?_
  exact LinearIndependent.of_comp (Submodule.subtype _) hli

/-- **Remark 20.4.** Let `χ` be an odd Dirichlet character modulo `f`. The functions `P_χ|γ`,
`γ ∈ Γ₀(4f²)`, span a space of infinite dimension. -/
theorem halfProj_span_infinite (hodd : χ.Odd) :
    ¬ FiniteDimensional ℂ (Submodule.span ℂ
      (range fun g : Gamma0 (4 * f ^ 2) => op g • halfProj χ)) := by
  intro hfin
  refine halfProj_span_infinite_of_finiteIndex χ hodd ⊤ (by simp) ?_
  refine Submodule.finiteDimensional_of_le (Submodule.span_mono ?_) (S₂ := Submodule.span ℂ
    (range fun g : Gamma0 (4 * f ^ 2) => op g • halfProj χ))
  rintro _ ⟨g, rfl⟩
  exact ⟨g.1, rfl⟩

omit [NeZero f] in
/-- Two matrices with the same cusp `-d/c` in `ℙ¹(ℚ)` give the same function up to the sign. -/
lemma slash_halfProj_of_same_cusp (hodd : χ.Odd) {g h : Gamma0 (4 * f ^ 2)}
    (e : g.1.1 1 0 * h.1.1 1 1 = h.1.1 1 0 * g.1.1 1 1) :
    op g • halfProj χ = op h • halfProj χ ∨ op g • halfProj χ = -(op h • halfProj χ) := by
  have hc : (g * h⁻¹).1.1 1 0 = 0 := by
    have : (g * h⁻¹).1 = g.1 * h.1⁻¹ := rfl
    rw [this, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linarith
  have hg : op g • halfProj χ = op h • op (g * h⁻¹) • halfProj χ := by
    rw [smul_smul, ← op_mul, inv_mul_cancel_right]
  rw [hg]
  rcases diag_of_lowerLeft hc with ⟨-, h1⟩ | ⟨-, h1⟩
  · exact Or.inl (by rw [slash_halfProj_translation χ _ hc h1])
  · exact Or.inr (by rw [slash_halfProj_neg_translation χ hodd _ hc h1, smul_neg])

/-- **Remark 20.4**, a basis of the span: if the matrices `γ_i` have pairwise different cusps, and
every cusp `γ⁻¹(i∞)`, `γ ∈ Γ₀(4f²)`, is the cusp of one of them, then the functions `P_χ|γ_i` are
linearly independent and have the same span as all functions `P_χ|γ`. -/
theorem halfProj_basis (hodd : χ.Odd) {ι : Type*} (g : ι → Gamma0 (4 * f ^ 2))
    (hg : ∀ i j, i ≠ j →
      (g i).1.1 1 0 * (g j).1.1 1 1 ≠ (g j).1.1 1 0 * (g i).1.1 1 1)
    (hall : ∀ h : Gamma0 (4 * f ^ 2), ∃ i,
      h.1.1 1 0 * (g i).1.1 1 1 = (g i).1.1 1 0 * h.1.1 1 1) :
    LinearIndependent ℂ (fun i => op (g i) • halfProj χ) ∧
      Submodule.span ℂ (range fun i => op (g i) • halfProj χ) =
        Submodule.span ℂ (range fun h : Gamma0 (4 * f ^ 2) => op h • halfProj χ) := by
  refine ⟨linearIndependent_slash_halfProj χ hodd g hg, le_antisymm (Submodule.span_mono ?_)
    (Submodule.span_le.2 ?_)⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨g i, rfl⟩
  · rintro _ ⟨h, rfl⟩
    obtain ⟨i, hi⟩ := hall h
    have hm := Submodule.subset_span (R := ℂ)
      (mem_range_self (f := fun i => op (g i) • halfProj χ) i)
    rcases slash_halfProj_of_same_cusp χ hodd hi with e | e
    · exact (congrArg (· ∈ Submodule.span ℂ _) e).mpr hm
    · exact (congrArg (· ∈ Submodule.span ℂ _) e).mpr (Submodule.neg_mem _ hm)

/-- There is a family of matrices with one matrix for each cusp `γ⁻¹(i∞)`, `γ ∈ Γ₀(N)`, as
`halfProj_basis` asks for. -/
lemma exists_cusp_representatives (N : ℕ) : ∃ (ι : Type) (g : ι → Gamma0 N),
    (∀ i j, i ≠ j → (g i).1.1 1 0 * (g j).1.1 1 1 ≠ (g j).1.1 1 0 * (g i).1.1 1 1) ∧
      ∀ h : Gamma0 N, ∃ i, h.1.1 1 0 * (g i).1.1 1 1 = (g i).1.1 1 0 * h.1.1 1 1 := by
  let S : Setoid (Gamma0 N) :=
    { r := fun g h => g.1.1 1 0 * h.1.1 1 1 = h.1.1 1 0 * g.1.1 1 1
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun {g h k} h1 h2 => by
        have hd := h.1.2
        rw [Matrix.det_fin_two] at hd
        linear_combination (h.1.1 0 0 * k.1.1 1 1 - h.1.1 0 1 * k.1.1 1 0) * h1 +
          (h.1.1 0 0 * g.1.1 1 1 - h.1.1 0 1 * g.1.1 1 0) * h2 -
          (g.1.1 1 0 * k.1.1 1 1 - k.1.1 1 0 * g.1.1 1 1) * hd⟩ }
  refine ⟨Quotient S, Quotient.out, fun i j hij h => hij ?_, fun h => ⟨Quotient.mk S h, ?_⟩⟩
  · rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound h
  · exact S.iseqv.symm (Quotient.mk_out (s := S) h)

/-- **Remark 20.4**, the answer to Problem 20.3 for the half-lattice face: there are no `n ≥ 1`,
functions `F_1 = P_χ, F_2, …, F_n` on the upper half-plane and constant representation
`ρ : Γ₀(4f²) → GL_n(ℂ)` with `𝐆|γ = ρ(γ) 𝐆` for `𝐆 = (F_1, …, F_n)ᵀ`. -/
theorem halfProj_no_representation (hodd : χ.Odd) :
    ¬ ∃ (n : ℕ) (v : Fin (n + 1) → SlashFun (jChi_cocycle χ))
      (ρ : Gamma0 (4 * f ^ 2) →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ),
      v 0 = halfProj χ ∧
        ∀ (g : Gamma0 (4 * f ^ 2)) (i : Fin (n + 1)), op g • v i = ∑ j, (ρ g).1 i j • v j :=
  fun h => halfProj_span_infinite χ hodd ((representation_lift_slash _ _).1 h)

/-- **Remark 20.4** for subgroups: also for a subgroup `H` of finite index in `Γ₀(4f²)` there is no
constant representation `ρ : H → GL_n(ℂ)` with `𝐆|γ = ρ(γ) 𝐆` for all `γ ∈ H`, where
`𝐆 = (P_χ, F_2, …, F_n)ᵀ`. -/
theorem halfProj_no_representation_of_finiteIndex (hodd : χ.Odd)
    (H : Subgroup (Gamma0 (4 * f ^ 2))) (hH : H.index ≠ 0) :
    ¬ ∃ (n : ℕ) (v : Fin (n + 1) → SlashFun (jChi_cocycle χ))
      (ρ : H →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ), v 0 = halfProj χ ∧
        ∀ (g : H) (i : Fin (n + 1)),
          op (g : Gamma0 (4 * f ^ 2)) • v i = ∑ j, (ρ g).1 i j • v j :=
  fun h => halfProj_span_infinite_of_finiteIndex χ hodd H hH
    ((representation_lift_subgroup H _).1 h)

end Relations
end CompletionMachine
