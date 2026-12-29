/-
"Every Context Casts a Shadow", Definition 3.1 (i) and Remark 3.2: modular forms and cusp forms of
real weight with a multiplier, on a subgroup of finite index of `SL(2,ℤ)`.

Mathlib has modular forms of integer weight without a multiplier. The paper uses weights such as
`1/2` and `3/2`, so the definitions are made here for a real weight, with the principal branch and a
multiplier of modulus one. `isModular_of_mathlib` and `isCuspForm_of_mathlib` show that a modular
form of Mathlib is one in this sense. The file proves that a cusp form decays exponentially at every
cusp, and that both the cusp forms and, for `k > 1`, all modular forms satisfy the condition under
which the integrals of the paper converge.
-/
import ContextShadow.Cocycle
import Mathlib.Analysis.Complex.Periodic
import Mathlib.NumberTheory.ModularForms.Basic

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups ModularForm
open scoped Manifold
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### Definitions -/

/-- The function `τ ↦ (cτ+d)^{-w} g(Aτ)`, which describes `g` near the cusp `A(i∞)`. -/
noncomputable def atCusp (w : ℝ) (g : ℂ → ℂ) (A : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  den A τ ^ (-(w : ℂ)) * g (act A τ)

/-- A modular form of real weight `w` with multiplier `ν` on `Γ`: a holomorphic function on the
upper half-plane with `g(γτ) = ν(γ) (cτ+d)^w g(τ)` for `γ ∈ Γ`, bounded at every cusp. The power is
the principal branch. A nonzero form exists only if `ν` satisfies the consistency condition of a
multiplier system; the condition is not needed in the proofs. -/
structure IsModular (w : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (g : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ g upperHalfPlaneSet
  norm_mult : ∀ γ ∈ Γ, ‖ν γ‖ = 1
  law : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → g (act γ τ) = ν γ * den γ τ ^ (w : ℂ) * g τ
  bdd : ∀ A : SL(2, ℤ), ∃ C Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im → ‖atCusp w g A τ‖ ≤ C

/-- A cusp form: a modular form that tends to zero at every cusp. -/
structure IsCuspForm (w : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (g : ℂ → ℂ) : Prop
    extends IsModular w ν Γ g where
  zero : ∀ A : SL(2, ℤ), ∀ ε > 0, ∃ Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im → ‖atCusp w g A τ‖ ≤ ε

/-! ### The action is an action -/

lemma den_mul (A B : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    den (A * B) τ = den A (act B τ) * den B τ := by
  have h := den_ne_zero B hτ.ne'
  have h2 : ((A * B : SL(2, ℤ)) 1 0 : ℤ) = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : ((A * B : SL(2, ℤ)) 1 1 : ℤ) = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [den, h2, h3, den, act, add_mul, mul_div_assoc', div_mul_cancel₀ _ h, den]
  push_cast; ring

lemma act_mul (A B : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) : act (A * B) τ = act A (act B τ) := by
  have h := act_coe (A * B) ⟨τ, hτ⟩
  have h1 := act_coe B ⟨τ, hτ⟩
  have h2 := act_coe A (B • ⟨τ, hτ⟩)
  rw [mul_smul] at h
  simp only at *
  rw [h1, h2, h]

lemma T_pow_apply (n : ℕ) : den (ModularGroup.T ^ n) = (fun _ => (1 : ℂ)) ∧
    act (ModularGroup.T ^ n) = fun τ : ℂ => τ + (n : ℂ) := by
  have h := ModularGroup.coe_T_zpow n
  rw [zpow_natCast] at h
  have h1 : ∀ τ, den (ModularGroup.T ^ n) τ = 1 := fun τ => by simp [den, h]
  refine ⟨funext h1, funext fun τ => ?_⟩
  rw [act, h1]
  simp [h]

/-! ### Behaviour at a cusp under a translation -/

lemma differentiableOn_log_den (γ : SL(2, ℤ)) :
    DifferentiableOn ℂ (fun τ => log (den γ τ)) upperHalfPlaneSet := by
  by_cases hc : γ 1 0 = 0
  · have : (fun τ => log (den γ τ)) = fun _ => log (γ 1 1 : ℂ) := by
      funext τ; simp [den, hc]
    rw [this]
    exact differentiableOn_const _
  · refine DifferentiableOn.clog (by unfold den; fun_prop) fun τ hτ => Or.inr ?_
    rw [den_im]
    exact mul_ne_zero (by exact_mod_cast hc) (ne_of_gt hτ)

lemma differentiableOn_act (γ : SL(2, ℤ)) : DifferentiableOn ℂ (act γ) upperHalfPlaneSet :=
  fun _ hτ => (hasDerivAt_act γ hτ).differentiableAt.differentiableWithinAt

/-- The logarithms of the factors of `den (A * B)` add up, up to a constant multiple of `2πi`. -/
lemma log_den_mul (A B : SL(2, ℤ)) : ∃ c : ℂ, c.re = 0 ∧ ∀ τ : ℂ, 0 < τ.im →
    log (den (A * B) τ) = log (den A (act B τ)) + log (den B τ) + c := by
  set L : ℂ → ℂ := fun τ => log (den (A * B) τ) - log (den A (act B τ)) - log (den B τ) with hL
  have hd : DifferentiableOn ℂ L upperHalfPlaneSet := by
    refine ((differentiableOn_log_den _).sub ?_).sub (differentiableOn_log_den _)
    exact (differentiableOn_log_den A).comp (differentiableOn_act B) fun τ hτ => act_im_pos B hτ
  have he : ∀ τ ∈ upperHalfPlaneSet, exp (L τ) = 1 := by
    intro τ hτ
    have hτ : 0 < τ.im := hτ
    rw [hL]; simp only
    rw [exp_sub, exp_sub, exp_log (den_ne_zero _ hτ.ne'), exp_log (den_ne_zero _ hτ.ne'),
      exp_log (den_ne_zero _ (act_im_pos B hτ).ne'), den_mul A B hτ]
    have h1 := den_ne_zero B hτ.ne'
    have h2 := den_ne_zero A (act_im_pos B hτ).ne'
    field_simp
  have hzero : ∀ τ ∈ upperHalfPlaneSet, deriv L τ = 0 := by
    intro τ hτ
    have hn := isOpen_upperHalfPlaneSet.mem_nhds hτ
    have h1 := (hd.differentiableAt hn).hasDerivAt.cexp
    have h2 : (fun τ => exp (L τ)) =ᶠ[𝓝 τ] fun _ => 1 := by
      filter_upwards [hn] with w hw using he w hw
    have h3 := h1.unique ((hasDerivAt_const τ (1 : ℂ)).congr_of_eventuallyEq h2)
    exact (mul_eq_zero.1 h3).resolve_left (exp_ne_zero _)
  have hI : (I : ℂ) ∈ upperHalfPlaneSet := by rw [mem_uhp]; simp
  refine ⟨L I, ?_, fun τ hτ => ?_⟩
  · have h1 := congrArg norm (he I hI)
    rw [norm_exp, norm_one] at h1
    exact (Real.exp_eq_one_iff _).1 h1
  · have h1 := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected hd hzero hτ hI
    rw [← h1, hL]; simp only; ring

lemma den_mul_cpow (A B : SL(2, ℤ)) (w : ℝ) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ τ : ℂ, 0 < τ.im →
    den (A * B) τ ^ (w : ℂ) = u * (den A (act B τ) ^ (w : ℂ) * den B τ ^ (w : ℂ)) := by
  obtain ⟨c, hc, h⟩ := log_den_mul A B
  refine ⟨exp (c * w), by rw [norm_exp]; simp [hc], fun τ hτ => ?_⟩
  rw [cpow_def_of_ne_zero (den_ne_zero _ hτ.ne'), h τ hτ,
    cpow_def_of_ne_zero (den_ne_zero _ hτ.ne'),
    cpow_def_of_ne_zero (den_ne_zero _ (act_im_pos B hτ).ne'), ← exp_add, ← exp_add]
  congr 1; ring

/-- At every cusp a translation multiplies a function with the transformation law of weight `w` by a
constant of modulus one. -/
lemma atCusp_add {w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {g : ℂ → ℂ} (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1)
    (hg : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → g (act γ τ) = ν γ * den γ τ ^ (w : ℂ) * g τ)
    (A : SL(2, ℤ)) : ∃ M : ℕ, 0 < M ∧ ∃ u : ℂ, ‖u‖ = 1 ∧
      ∀ τ : ℂ, 0 < τ.im → atCusp w g A (τ + M) = u * atCusp w g A τ := by
  obtain ⟨M, hM, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := Γ)) (A * ModularGroup.T * A⁻¹)
  set γ := (A * ModularGroup.T * A⁻¹) ^ M with hγ
  have h1 : A * ModularGroup.T ^ M = γ * A := by
    rw [hγ, conj_pow]; group
  obtain ⟨u₁, hu₁, h2⟩ := den_mul_cpow A (ModularGroup.T ^ M) (-w)
  obtain ⟨u₂, hu₂, h3⟩ := den_mul_cpow γ A (-w)
  obtain ⟨h4, h5⟩ := T_pow_apply M
  have hu₁0 : u₁ ≠ 0 := fun h => by rw [h] at hu₁; simp at hu₁
  refine ⟨M, hM, u₁⁻¹ * u₂ * ν γ, by
    rw [norm_mul, norm_mul, norm_inv, hu₁, hu₂, hν γ hmem]; simp, fun τ hτ => ?_⟩
  have h6 := h2 τ hτ
  have h7 := h3 τ hτ
  rw [h1, h7] at h6
  have hA := act_im_pos A hτ
  have h8 : act A (τ + M) = act γ (act A τ) := by
    rw [← act_mul γ A hτ, ← h1, act_mul A _ hτ, h5]
  have h9 : act (ModularGroup.T ^ M) τ = τ + (M : ℂ) := by rw [h5]
  rw [h9, h4, one_cpow, mul_one] at h6
  have h10 : den γ (act A τ) ^ ((-w : ℝ) : ℂ) * den γ (act A τ) ^ (w : ℂ) = 1 := by
    rw [← cpow_add _ _ (den_ne_zero γ hA.ne')]; simp
  rw [atCusp, atCusp, h8, hg γ hmem _ hA, ← ofReal_neg]
  have h11 : den A (τ + M) ^ ((-w : ℝ) : ℂ) = u₁⁻¹ * (u₂ * (den γ (act A τ) ^ ((-w : ℝ) : ℂ) *
      den A τ ^ ((-w : ℝ) : ℂ))) := by
    rw [h6, inv_mul_cancel_left₀ hu₁0]
  rw [h11]
  linear_combination (u₁⁻¹ * u₂ * den A τ ^ ((-w : ℝ) : ℂ) * ν γ * g (act A τ)) * h10

lemma IsModular.differentiableOn_atCusp {w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)}
    {g : ℂ → ℂ} (h : IsModular w ν Γ g) (A : SL(2, ℤ)) :
    DifferentiableOn ℂ (atCusp w g A) upperHalfPlaneSet := by
  have h1 : DifferentiableOn ℂ (fun τ => den A τ ^ (-(w : ℂ))) upperHalfPlaneSet := by
    refine DifferentiableOn.congr (f := fun τ => exp (log (den A τ) * (-(w : ℂ)))) ?_ fun τ hτ =>
      cpow_def_of_ne_zero (den_ne_zero A (ne_of_gt hτ)) _
    exact ((differentiableOn_log_den A).mul_const _).cexp
  exact h1.mul (h.holo.comp (differentiableOn_act A) fun τ hτ => act_im_pos A hτ)

/-! ### Exponential decay -/

/-- A holomorphic function on the upper half-plane whose absolute value is invariant under a
translation is bounded on `y₁ ≤ Im τ` if it is bounded near `i∞`. -/
lemma bounded_of_quasiperiodic {P : ℂ → ℂ} (hP : ContinuousOn P upperHalfPlaneSet) {M : ℕ}
    (hM : 0 < M) {u : ℂ} (hu : ‖u‖ = 1) (hper : ∀ τ : ℂ, 0 < τ.im → P (τ + M) = u * P τ)
    {C Y y₁ : ℝ} (hy : 0 < y₁) (hb : ∀ τ : ℂ, Y ≤ τ.im → ‖P τ‖ ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ τ : ℂ, y₁ ≤ τ.im → ‖P τ‖ ≤ C' := by
  have hcpt : IsCompact (Icc (0 : ℝ) M ×ℂ Icc y₁ Y) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C₁, hC₁⟩ := hcpt.exists_bound_of_continuousOn (hP.mono fun τ hτ => by
    rw [mem_reProdIm] at hτ
    exact hy.trans_le hτ.2.1)
  refine ⟨max 0 (max C C₁), le_max_left _ _, fun τ hτ => ?_⟩
  rcases le_total Y τ.im with h | h
  · exact (hb τ h).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h1 : ∀ n : ℕ, ∀ τ : ℂ, 0 < τ.im → ‖P (τ + n * M)‖ = ‖P τ‖ := by
    intro n
    induction n with
    | zero => intro τ _; simp
    | succ n ih =>
      intro τ hτ
      have h2 : τ + ((n + 1 : ℕ) : ℂ) * M = (τ + n * M) + M := by push_cast; ring
      rw [h2, hper _ (by simpa using hτ), norm_mul, hu, one_mul, ih τ hτ]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h3 : ∀ m : ℤ, ‖P (τ + m * M)‖ = ‖P τ‖ := by
    intro m
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · exact_mod_cast h1 n τ (hy.trans_le hτ)
    · have h4 := h1 n (τ + ((-(n : ℤ) : ℤ) : ℂ) * M) (by simpa using hy.trans_le hτ)
      rw [← h4]
      congr 2
      push_cast; ring
  rw [← h3 (-⌊τ.re / M⌋)]
  refine (hC₁ _ ?_).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h4 := Int.floor_le (τ.re / M)
  have h5 := Int.lt_floor_add_one (τ.re / M)
  rw [le_div_iff₀ hM'] at h4
  rw [div_lt_iff₀ hM'] at h5
  rw [mem_reProdIm]
  refine ⟨?_, ?_⟩
  · simp only [add_re, mul_re, intCast_re, natCast_re, intCast_im, natCast_im, mul_zero, sub_zero]
    push_cast
    constructor <;> linarith
  · simpa using ⟨hτ, h⟩

/-- Exponential decay with the rate that the translation factor `u = e^{2πiκ}`, `0 < κ ≤ 1`,
allows. -/
lemma exp_decay_of_quasiperiodic {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P upperHalfPlaneSet) {M : ℕ}
    (hM : 0 < M) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hper : ∀ τ : ℂ, 0 < τ.im → P (τ + M) = exp (2 * Real.pi * I * κ) * P τ)
    (hz : ∀ ε > 0, ∃ Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im → ‖P τ‖ ≤ ε) {y₁ : ℝ} (hy : 0 < y₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℂ, y₁ ≤ τ.im → ‖P τ‖ ≤ C * Real.exp (-(2 * Real.pi * κ / M) * τ.im) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM'' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  -- the periodic function `P(τ) e^{-2πi(κ-1)τ/M}`, set to zero outside the upper half-plane
  set Q : ℂ → ℂ := fun τ =>
    if 0 < τ.im then P τ * exp (-(2 * Real.pi * I * (κ - 1) * τ / M)) else 0 with hQ
  have hQ1 : ∀ τ : ℂ, 0 < τ.im → Q τ = P τ * exp (-(2 * Real.pi * I * (κ - 1) * τ / M)) :=
    fun τ hτ => by rw [hQ]; exact ite_eq_left hτ
  have hnorm : ∀ τ : ℂ, ‖exp (-(2 * Real.pi * I * (κ - 1) * τ / M))‖ =
      Real.exp (-(2 * Real.pi * (1 - κ) / M) * τ.im) := by
    intro τ
    rw [norm_exp]
    congr 1
    have : -(2 * Real.pi * I * (κ - 1) * τ / M) =
        ((2 * Real.pi * (1 - κ) / M : ℝ) : ℂ) * (I * τ) := by
      push_cast; ring
    rw [this, re_ofReal_mul]
    simp
  have hQper : Function.Periodic Q (M : ℝ) := by
    intro τ
    by_cases hτ : 0 < τ.im
    · have h1 : 0 < (τ + ((M : ℝ) : ℂ)).im := by simpa using hτ
      rw [hQ1 _ h1, hQ1 _ hτ, ofReal_natCast, hper τ hτ, mul_assoc, mul_left_comm, ← exp_add]
      congr 1
      have h2 : 2 * (Real.pi : ℂ) * I * κ + -(2 * Real.pi * I * (κ - 1) * (τ + M) / M) =
          -(2 * Real.pi * I * (κ - 1) * τ / M) + 2 * Real.pi * I := by
        field_simp; ring
      rw [h2, exp_add, exp_two_pi_mul_I, mul_one]
    · have h1 : ¬ 0 < (τ + ((M : ℝ) : ℂ)).im := by simpa using hτ
      rw [hQ]; simp only
      rw [ite_eq_right h1, ite_eq_right hτ]
  have hI : ∀ Y : ℝ, ∀ᶠ τ : ℂ in comap im atTop, Y ≤ τ.im := fun Y =>
    tendsto_comap.eventually (eventually_ge_atTop Y)
  have hhol : ∀ᶠ τ : ℂ in comap im atTop, DifferentiableAt ℂ Q τ := by
    filter_upwards [hI 1] with τ hτ
    have hτ0 : 0 < τ.im := by linarith
    have hn : ∀ᶠ w in 𝓝 τ, 0 < w.im := isOpen_upperHalfPlaneSet.mem_nhds hτ0
    have h1 : DifferentiableAt ℂ (fun τ => P τ * exp (-(2 * Real.pi * I * (κ - 1) * τ / M))) τ :=
      (hP.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ0)).mul (by fun_prop)
    exact h1.congr_of_eventuallyEq (hn.mono fun w hw => hQ1 w hw)
  have hzero : ZeroAtFilter (comap im atTop) Q := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨Y, hY⟩ := hz (ε / 2) (by positivity)
    filter_upwards [hI Y, hI 1] with τ hτ h1
    have hτ0 : 0 < τ.im := by linarith
    rw [dist_zero_right, hQ1 τ hτ0, norm_mul, hnorm]
    have h2 : Real.exp (-(2 * Real.pi * (1 - κ) / M) * τ.im) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 2 * Real.pi * (1 - κ) / M := by
        have := Real.pi_pos
        have : 0 ≤ 1 - κ := by linarith
        positivity
      nlinarith
    calc ‖P τ‖ * _ ≤ ε / 2 * 1 := mul_le_mul (hY τ hτ) h2 (Real.exp_pos _).le (by positivity)
      _ < ε := by linarith
  obtain ⟨C, hC⟩ := (Function.Periodic.exp_decay_of_zero_at_inf hM' hQper hhol hzero).bound
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
      ‖Q τ‖ ≤ C * ‖Real.exp (-2 * Real.pi * τ.im / M)‖ := by
    rw [eventually_comap] at hC
    obtain ⟨Y, hY⟩ := eventually_atTop.1 hC
    exact ⟨Y, fun τ hτ => hY τ.im hτ τ rfl⟩
  have hbig : ∀ τ : ℂ, max Y y₁ ≤ τ.im →
      ‖P τ‖ ≤ |C| * Real.exp (-(2 * Real.pi * κ / M) * τ.im) := by
    intro τ hτ
    have hτ0 : 0 < τ.im := hy.trans_le ((le_max_right _ _).trans hτ)
    have h1 := hY τ ((le_max_left _ _).trans hτ)
    rw [hQ1 τ hτ0, norm_mul, hnorm, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have h2 := mul_le_mul_of_nonneg_right h1
      (Real.exp_pos (2 * Real.pi * (1 - κ) / M * τ.im)).le
    have h3 : Real.exp (-(2 * Real.pi * (1 - κ) / M) * τ.im) *
        Real.exp (2 * Real.pi * (1 - κ) / M * τ.im) = 1 := by
      rw [← Real.exp_add]; simp
    rw [mul_assoc, h3, mul_one, mul_assoc, ← Real.exp_add] at h2
    refine h2.trans ?_
    have h4 : -2 * Real.pi * τ.im / M + 2 * Real.pi * (1 - κ) / M * τ.im =
        -(2 * Real.pi * κ / M) * τ.im := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
  have hu : ‖exp (2 * Real.pi * I * κ)‖ = 1 := by
    have : 2 * (Real.pi : ℂ) * I * κ = ((2 * Real.pi * κ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  obtain ⟨Y₁, hY₁⟩ := hz 1 one_pos
  obtain ⟨C', hC', hb⟩ := bounded_of_quasiperiodic hP.continuousOn hM hu hper hy hY₁
  set E : ℝ := Real.exp (2 * Real.pi * κ / M * max Y y₁) with hE
  have hrate : 0 ≤ 2 * Real.pi * κ / M := by have := Real.pi_pos; positivity
  refine ⟨|C| + C' * E, by positivity, fun τ hτ => ?_⟩
  rcases le_total (max Y y₁) τ.im with h | h
  · refine (hbig τ h).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have : 0 ≤ C' * E := by positivity
    linarith
  · have h1 : 1 ≤ E * Real.exp (-(2 * Real.pi * κ / M) * τ.im) := by
      rw [hE, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left h hrate
      linarith
    calc ‖P τ‖ ≤ C' * 1 := by rw [mul_one]; exact hb τ hτ
      _ ≤ C' * (E * Real.exp (-(2 * Real.pi * κ / M) * τ.im)) :=
        mul_le_mul_of_nonneg_left h1 hC'
      _ ≤ (|C| + C' * E) * Real.exp (-(2 * Real.pi * κ / M) * τ.im) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) (Real.exp_pos _).le

/-- A number of modulus one is `e^{2πiκ}` with `0 < κ ≤ 1`. -/
lemma exists_kappa {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ u = exp (2 * Real.pi * I * κ) := by
  have hp := Real.pi_pos
  have h1 : u = exp (arg u * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I u, hu]
    simp
  have h2 := arg_le_pi u
  have h3 := neg_pi_lt_arg u
  have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rcases lt_or_ge 0 (arg u) with h | h
  · refine ⟨arg u / (2 * Real.pi), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · conv_lhs => rw [h1]
      congr 1; push_cast; field_simp
  · refine ⟨arg u / (2 * Real.pi) + 1, ?_, ?_, ?_⟩
    · have : -(1 / 2 : ℝ) < arg u / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    · have : arg u / (2 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have h4 : 2 * (Real.pi : ℂ) * I * ((arg u / (2 * Real.pi) + 1 : ℝ) : ℂ) =
          arg u * I + 2 * Real.pi * I := by push_cast; field_simp
      rw [h4, exp_add, exp_two_pi_mul_I, mul_one]
      exact h1

/-- A cusp form decays exponentially at every cusp. -/
theorem IsCuspForm.exp_decay {w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {g : ℂ → ℂ} (h : IsCuspForm w ν Γ g) (A : SL(2, ℤ)) {y₁ : ℝ} (hy : 0 < y₁) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ τ : ℂ, y₁ ≤ τ.im →
      ‖atCusp w g A τ‖ ≤ C * Real.exp (-c * τ.im) := by
  obtain ⟨M, hM, u, hu, hper⟩ := atCusp_add h.norm_mult h.law A
  obtain ⟨κ, h0, h1, rfl⟩ := exists_kappa hu
  obtain ⟨C, hC, hb⟩ := exp_decay_of_quasiperiodic (h.differentiableOn_atCusp A) hM h0 h1 hper
    (h.zero A) hy
  have := Real.pi_pos
  exact ⟨C, _, hC, by positivity, hb⟩

lemma atCusp_one (w : ℝ) (g : ℂ → ℂ) (τ : ℂ) : atCusp w g 1 τ = g τ := by
  simp [atCusp, den, act]

/-- A modular form is bounded on `1 ≤ Im τ` at every cusp. -/
lemma IsModular.bounded {w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {g : ℂ → ℂ} (h : IsModular w ν Γ g) (A : SL(2, ℤ)) :
    ∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ‖atCusp w g A τ‖ ≤ C := by
  obtain ⟨M, hM, u, hu, hper⟩ := atCusp_add h.norm_mult h.law A
  obtain ⟨C, Y, hb⟩ := h.bdd A
  obtain ⟨C', -, h1⟩ := bounded_of_quasiperiodic (h.differentiableOn_atCusp A).continuousOn hM hu
    hper one_pos hb
  exact ⟨C', h1⟩

/-- The integrals of the paper converge for a cusp form, and for every modular form if `k > 1`, at
every cusp. -/
theorem IsModular.shadowDecay_atCusp {k w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] {g : ℂ → ℂ} (h : IsModular w ν Γ g) (hk : IsCuspForm w ν Γ g ∨ 1 < k)
    (A : SL(2, ℤ)) : ShadowDecay k (atCusp w g A) := by
  rcases hk with hk | hk
  · obtain ⟨C, c, -, hc, h1⟩ := hk.exp_decay A one_pos
    exact ShadowDecay.of_exp k (h.differentiableOn_atCusp A) hc h1
  · obtain ⟨C, hC⟩ := h.bounded A
    exact ShadowDecay.of_bounded hk (h.differentiableOn_atCusp A) hC

/-- The case of the cusp `i∞`. -/
theorem IsModular.shadowDecay {k w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] {g : ℂ → ℂ} (h : IsModular w ν Γ g) (hk : IsCuspForm w ν Γ g ∨ 1 < k) :
    ShadowDecay k g := by
  have h1 := h.shadowDecay_atCusp hk 1
  have h2 : atCusp w g 1 = g := funext (atCusp_one w g)
  rwa [h2] at h1

/-! ### Comparison with Mathlib -/

/-- The extension of a function on Mathlib's upper half-plane by the value at `i` outside. -/
noncomputable def ext (F : UpperHalfPlane → ℂ) : ℂ → ℂ := F ∘ UpperHalfPlane.ofComplex

lemma ext_apply (F : UpperHalfPlane → ℂ) {τ : ℂ} (hτ : 0 < τ.im) : ext F τ = F ⟨τ, hτ⟩ := by
  rw [ext, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hτ]

lemma atCusp_ext {w : ℤ} (F : UpperHalfPlane → ℂ) (A : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    atCusp (w : ℝ) (ext F) A τ = (F ∣[(w : ℤ)] A) ⟨τ, hτ⟩ := by
  have h1 : act A τ = ((A • ⟨τ, hτ⟩ : UpperHalfPlane) : ℂ) := act_coe A ⟨τ, hτ⟩
  have h2 : ext F (act A τ) = F (A • ⟨τ, hτ⟩) := by
    rw [ext_apply F (act_im_pos A hτ)]
    congr 1
    exact UpperHalfPlane.ext h1
  rw [atCusp, h2, ModularForm.SL_slash_apply, mul_comm]
  congr 1
  have h3 : (-((w : ℝ) : ℂ)) = ((-w : ℤ) : ℂ) := by push_cast; rfl
  rw [h3, cpow_intCast]
  simp [den, UpperHalfPlane.denom]

lemma holo_ext {F : UpperHalfPlane → ℂ} (h : MDiff F) :
    DifferentiableOn ℂ (ext F) upperHalfPlaneSet :=
  UpperHalfPlane.mdifferentiable_iff.1 h

lemma law_ext {w : ℤ} {F : UpperHalfPlane → ℂ} {γ : SL(2, ℤ)}
    (h : F ∣[(w : ℤ)] γ = F) {τ : ℂ} (hτ : 0 < τ.im) :
    ext F (act γ τ) = 1 * den γ τ ^ ((w : ℝ) : ℂ) * ext F τ := by
  have h1 := atCusp_ext (w := w) F γ hτ
  rw [h, ← ext_apply F hτ, atCusp] at h1
  rw [← h1, one_mul, ← mul_assoc, ← cpow_add _ _ (den_ne_zero γ hτ.ne')]
  simp

/-- A modular form of Mathlib of weight `w` for a subgroup `Γ` of `SL(2,ℤ)` is a modular form in
the sense of this file, with trivial multiplier. -/
theorem isModular_of_mathlib {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {w : ℤ}
    (F : ModularForm Γ w) : IsModular (w : ℝ) (fun _ => 1) Γ (ext F) := by
  refine ⟨holo_ext (ModularFormClass.holo F), fun _ _ => norm_one, fun γ hγ τ hτ => ?_,
    fun A => ?_⟩
  · refine law_ext ?_ hτ
    rw [SL_slash]
    exact SlashInvariantForm.slash_action_eqn F _ (Subgroup.mem_map_of_mem _ hγ)
  · obtain ⟨C, Y, h2⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.1
      (ModularFormClass.bdd_at_infty_slash F A)
    refine ⟨C, max Y 1, fun τ hτ => ?_⟩
    have hτ0 : 0 < τ.im := one_pos.trans_le ((le_max_right _ _).trans hτ)
    rw [atCusp_ext F A hτ0]
    exact h2 _ ((le_max_left _ _).trans hτ)

/-- A cusp form of Mathlib is a cusp form in the sense of this file. -/
theorem isCuspForm_of_mathlib {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {w : ℤ}
    (F : CuspForm Γ w) : IsCuspForm (w : ℝ) (fun _ => 1) Γ (ext F) := by
  have h : ∀ A : SL(2, ℤ), ∀ ε > 0, ∃ Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
      ‖atCusp (w : ℝ) (ext F) A τ‖ ≤ ε := by
    intro A ε hε
    obtain ⟨Y, h2⟩ := UpperHalfPlane.isZeroAtImInfty_iff.1
      (CuspFormClass.zero_at_infty_slash F A) ε hε
    refine ⟨max Y 1, fun τ hτ => ?_⟩
    have hτ0 : 0 < τ.im := one_pos.trans_le ((le_max_right _ _).trans hτ)
    rw [atCusp_ext F A hτ0]
    exact h2 _ ((le_max_left _ _).trans hτ)
  refine ⟨⟨holo_ext (CuspFormClass.holo F), fun _ _ => norm_one, fun γ hγ τ hτ => ?_,
    fun A => ?_⟩, h⟩
  · refine law_ext ?_ hτ
    rw [SL_slash]
    exact SlashInvariantForm.slash_action_eqn F _ (Subgroup.mem_map_of_mem _ hγ)
  · obtain ⟨Y, hY⟩ := h A 1 one_pos
    exact ⟨1, Y, hY⟩

end ContextShadow
