/-
"Every Context Casts a Shadow", the facts about a cusp form on the imaginary axis that the proof of
Theorem 4.8 and Lemma A.1 use: the expansion `g(τ) = Σ_{n≥1} b_n e^{2πinτ}`, the bounds
`|g^{(j)}(it)| ≤ B_j e^{-2πt}` with the constants `B_j` of Lemma A.1, the decay `e^{-2πt}` at the
cusp `i∞`, and the decay `t^{k-2} e^{-2π/(Nt)}` at the cusp `0` of `Γ₀(N)`.

The rates `2π` and `2π/N` belong to forms whose multiplier is trivial at `T = (1,1;0,1)` and at
`(1,0;-N,1)`. This is so for the trivial multiplier and for the theta multiplier, `4 ∣ N`; the paper
does not state it. The two values are hypotheses here.
-/
import ContextShadow.Mock
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.ModularForms.QExpansion

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups Manifold
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### Series in `e^{2πiτ}` -/

/-- `g(τ) = Σ_{n≥1} b_n e^{2πinτ}` on the upper half-plane. The sequence is indexed by `n - 1`. -/
def IsQSeries (b : ℕ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → HasSum (fun n : ℕ => b n * exp (2 * Real.pi * I * (n + 1 : ℕ) * τ)) (g τ)

lemma norm_qterm (b : ℕ → ℂ) (n : ℕ) (τ : ℂ) :
    ‖b n * exp (2 * Real.pi * I * (n + 1 : ℕ) * τ)‖ =
      ‖b n‖ * Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * τ.im)) := by
  rw [norm_mul, norm_exp]
  congr 2
  have : 2 * (Real.pi : ℂ) * I * (n + 1 : ℕ) * τ =
      ((2 * Real.pi * (n + 1 : ℕ) : ℝ) : ℂ) * (I * τ) := by push_cast; ring
  rw [this, re_ofReal_mul]
  simp

/-- Differentiation term by term. -/
lemma IsQSeries.deriv {b : ℕ → ℂ} {g : ℂ → ℂ} (h : IsQSeries b g) :
    IsQSeries (fun n => b n * (2 * Real.pi * I * (n + 1 : ℕ))) (deriv g) := by
  intro τ hτ
  set F : ℕ → ℂ → ℂ := fun n z => b n * exp (2 * Real.pi * I * (n + 1 : ℕ) * z) with hF
  set U : Set ℂ := {z | τ.im / 2 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  have hτU : τ ∈ U := by simp only [hU, mem_ofPred_eq]; linarith
  have hpos : (0 : ℝ) < (((τ.im / 2 : ℝ) : ℂ) * I).im := by simpa using hτ
  have hu : Summable fun n => ‖F n (((τ.im / 2 : ℝ) : ℂ) * I)‖ := (h _ hpos).summable.norm
  have hle : ∀ n z, z ∈ U → ‖F n z‖ ≤ ‖F n (((τ.im / 2 : ℝ) : ℂ) * I)‖ := by
    intro n z hz
    have hz : τ.im / 2 < z.im := hz
    simp only [hF]
    rw [norm_qterm, norm_qterm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h1 : (((τ.im / 2 : ℝ) : ℂ) * I).im = τ.im / 2 := by simp
    rw [h1, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hz.le (by positivity)
  have hd : ∀ n z, HasDerivAt (F n)
      (b n * (2 * Real.pi * I * (n + 1 : ℕ)) * exp (2 * Real.pi * I * (n + 1 : ℕ) * z)) z := by
    intro n z
    have h1 : HasDerivAt (fun z : ℂ => 2 * Real.pi * I * (n + 1 : ℕ) * z)
        (2 * Real.pi * I * (n + 1 : ℕ)) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * I * (n + 1 : ℕ))
    exact (h1.cexp.const_mul (b n)).congr_deriv (by ring)
  have h1 := hasSum_deriv_of_summable_norm hu
    (fun n => fun z _ => (hd n z).differentiableAt.differentiableWithinAt) hUo hle hτU
  have h2 : _root_.deriv (fun w => ∑' n, F n w) τ = _root_.deriv g τ := by
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hτ] with w hw using (h w hw).tsum_eq
  rw [h2] at h1
  simp_rw [(hd _ τ).deriv] at h1
  exact h1

lemma IsQSeries.iteratedDeriv {b : ℕ → ℂ} {g : ℂ → ℂ} (h : IsQSeries b g) (j : ℕ) :
    IsQSeries (fun n => b n * (2 * Real.pi * I * (n + 1 : ℕ)) ^ j) (_root_.iteratedDeriv j g) := by
  induction j with
  | zero =>
    intro τ hτ
    simp only [iteratedDeriv_zero, pow_zero, mul_one]
    exact h τ hτ
  | succ j ih =>
    rw [iteratedDeriv_succ]
    convert ih.deriv using 2 with n
    ring

/-- The constant `B_j = Σ_{n≥1} |b_n| (2πn)^j e^{-2π(n-1)ε}` of Lemma A.1. -/
noncomputable def qBound (b : ℕ → ℂ) (ε : ℝ) (j : ℕ) : ℝ :=
  ∑' n : ℕ, ‖b n‖ * (2 * Real.pi * (n + 1 : ℕ)) ^ j * Real.exp (-(2 * Real.pi * n * ε))

/-- **Lemma A.1, the constants**: the series `B_j` converges and
`|g^{(j)}(it)| ≤ B_j e^{-2πt}` for `t ≥ ε`. -/
theorem IsQSeries.bound {b : ℕ → ℂ} {g : ℂ → ℂ} (h : IsQSeries b g) {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    Summable (fun n : ℕ =>
      ‖b n‖ * (2 * Real.pi * (n + 1 : ℕ)) ^ j * Real.exp (-(2 * Real.pi * n * ε))) ∧
    ∀ t : ℝ, ε ≤ t →
      ‖_root_.iteratedDeriv j g (t * I)‖ ≤ qBound b ε j * Real.exp (-(2 * Real.pi * t)) := by
  have hterm : ∀ n : ℕ, ∀ t : ℝ, ‖b n * (2 * Real.pi * I * (n + 1 : ℕ)) ^ j *
      exp (2 * Real.pi * I * (n + 1 : ℕ) * (t * I))‖ =
      ‖b n‖ * (2 * Real.pi * (n + 1 : ℕ)) ^ j * Real.exp (-(2 * Real.pi * n * t)) *
        Real.exp (-(2 * Real.pi * t)) := by
    intro n t
    have h1 := norm_qterm (fun n => b n * (2 * Real.pi * I * (n + 1 : ℕ)) ^ j) n (t * I)
    have h2 : ‖(2 * (Real.pi : ℂ) * I * (n + 1 : ℕ))‖ = 2 * Real.pi * (n + 1 : ℕ) := by
      rw [norm_mul, norm_mul, norm_mul, norm_I, norm_natCast, norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    rw [h1, norm_mul, norm_pow, h2, mul_assoc _ (Real.exp _), ← Real.exp_add]
    congr 2
    have : ((t : ℂ) * I).im = t := by simp
    rw [this]; push_cast; ring
  have hs : ∀ t : ℝ, 0 < t → Summable (fun n : ℕ =>
      ‖b n‖ * (2 * Real.pi * (n + 1 : ℕ)) ^ j * Real.exp (-(2 * Real.pi * n * t))) := by
    intro t ht
    have h1 := ((h.iteratedDeriv j) (t * I) (by simpa using ht)).summable.norm
    simp_rw [hterm] at h1
    exact (summable_mul_right_iff (Real.exp_pos _).ne').1 h1
  refine ⟨hs ε hε, fun t ht => ?_⟩
  have ht0 := hε.trans_le ht
  have h1 := (h.iteratedDeriv j) (t * I) (by simpa using ht0)
  rw [← h1.tsum_eq]
  refine (norm_tsum_le_tsum_norm h1.summable.norm).trans ?_
  simp_rw [hterm]
  rw [tsum_mul_right, qBound]
  refine mul_le_mul_of_nonneg_right ((hs t ht0).tsum_le_tsum (fun n => ?_) (hs ε hε))
    (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

/-! ### Cusp forms -/

variable {w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {g : ℂ → ℂ}

/-- `(1, 0; -N, 1)`, a generator of the translations at the cusp `0` of `Γ₀(N)`. -/
def lowerN (N : ℕ) : SL(2, ℤ) := ⟨!![1, 0; -(N : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩

lemma T_mem_Gamma0 (N : ℕ) : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem]; simp [ModularGroup.T]

lemma lowerN_mem_Gamma0 (N : ℕ) : lowerN N ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem]; simp [lowerN]

lemma IsModular.add_one (h : IsModular w ν Γ g) (hT : ModularGroup.T ∈ Γ)
    (hνT : ν ModularGroup.T = 1) {τ : ℂ} (hτ : 0 < τ.im) : g (τ + 1) = g τ := by
  have h1 := h.law _ hT τ hτ
  rw [hνT] at h1
  simpa [act, den, ModularGroup.T] using h1

/-- **The expansion at `i∞`**: a cusp form with trivial multiplier at `T` has an expansion
`g(τ) = Σ_{n≥1} b_n e^{2πinτ}`. -/
theorem IsCuspForm.exists_qSeries (h : IsCuspForm w ν Γ g) (hT : ModularGroup.T ∈ Γ)
    (hνT : ν ModularGroup.T = 1) : ∃ b : ℕ → ℂ, IsQSeries b g := by
  set f : UpperHalfPlane → ℂ := fun τ => g τ with hf
  have hzero : UpperHalfPlane.IsZeroAtImInfty f := by
    rw [UpperHalfPlane.isZeroAtImInfty_iff]
    intro ε hε
    obtain ⟨Y, hY⟩ := h.zero 1 ε hε
    refine ⟨Y, fun τ hτ => ?_⟩
    have := hY τ hτ
    rwa [atCusp_one] at this
  have hholo : MDiff f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine h.holo.congr fun τ hτ => ?_
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
  have hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (1 : ℝ) := by
    intro τ
    by_cases hτ : 0 < τ.im
    · have hτ' : 0 < (τ + ((1 : ℝ) : ℂ)).im := by simpa using hτ
      rw [Function.comp_apply, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hτ,
        UpperHalfPlane.ofComplex_apply_of_im_pos hτ']
      simp only [hf]
      simpa using h.toIsModular.add_one hT hνT hτ
    · have hτ' : ¬ 0 < (τ + ((1 : ℝ) : ℂ)).im := by simpa using hτ
      rw [Function.comp_apply, Function.comp_apply,
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.1 hτ),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.1 hτ')]
  have h0 : (UpperHalfPlane.qExpansion 1 f).coeff 0 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
      (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hholo hzero.isBoundedAtImInfty)
      hper]
    exact hzero.valueAtInfty_eq_zero
  refine ⟨fun n => (UpperHalfPlane.qExpansion 1 f).coeff (n + 1), fun τ hτ => ?_⟩
  have h1 := UpperHalfPlane.hasSum_qExpansion one_pos hper hholo hzero.isBoundedAtImInfty ⟨τ, hτ⟩
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  rw [Finset.sum_range_one, h0, zero_smul, sub_zero] at h2
  convert h2 using 2 with n
  rw [smul_eq_mul, Function.Periodic.qParam, ← exp_nat_mul]
  congr 2
  simp only [ofReal_one, div_one]
  push_cast
  ring

lemma rpow_mul_exp_bounded (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : ℝ, 1 ≤ u → u ^ a * Real.exp (-(c * u)) ≤ D := by
  have h1 : Tendsto (fun y : ℝ => y ^ a * Real.exp (-c * y)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a c hc
  have hcont : ContinuousOn (fun y : ℝ => y ^ a * Real.exp (-c * y)) (Ici 1) :=
    ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun y hy =>
      Or.inl (by linarith [mem_Ici.1 hy] : (0 : ℝ) < y).ne') (by fun_prop)
  obtain ⟨T, hT⟩ := (h1.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := max T 1)).exists_bound_of_continuousOn
    (hcont.mono Icc_subset_Ici_self)
  refine ⟨max M 1, zero_le_one.trans (le_max_right _ _), fun y hy => ?_⟩
  rw [← neg_mul]
  rcases le_total y (max T 1) with h | h
  · exact (le_abs_self _).trans ((hM y ⟨hy, h⟩).trans (le_max_left _ _))
  · exact (hT y ((le_max_left _ _).trans h)).le.trans (le_max_right _ _)

/-- **The decay at the two cusps on the imaginary axis**, used in the proof of Theorem 4.8: for a
cusp form of weight `2-k` whose multiplier is trivial at `T` and at `(1,0;-N,1)` there is a
constant with `|g(it)| ≤ C e^{-2πt}` and `|g(it)| ≤ C t^{k-2} e^{-2π/(Nt)}` for all `t > 0`. -/
theorem IsCuspForm.axis_decay {k : ℝ} (h : IsCuspForm (2 - k) ν Γ g) {N : ℕ} (hN : 0 < N)
    (hT : ModularGroup.T ∈ Γ) (hνT : ν ModularGroup.T = 1) (hL : lowerN N ∈ Γ)
    (hνL : ν (lowerN N) = 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ‖g (t * I)‖ ≤ C * Real.exp (-(2 * Real.pi * t)) ∧
      ‖g (t * I)‖ ≤ C * (t ^ (k - 2) * Real.exp (-(2 * Real.pi / (N * t)))) := by
  have hp := Real.pi_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- the cusp `i∞`
  obtain ⟨C₁, hC₁, h1⟩ := exp_decay_of_quasiperiodic (M := 1) h.holo one_pos one_pos le_rfl
    (fun τ hτ => by
      rw [ofReal_one, mul_one, exp_two_pi_mul_I, one_mul]
      simpa using h.toIsModular.add_one hT hνT hτ)
    (fun ε hε => by simpa [atCusp_one] using h.zero 1 ε hε) one_pos
  have h1' : ∀ t : ℝ, 1 ≤ t → ‖g (t * I)‖ ≤ C₁ * Real.exp (-(2 * Real.pi * t)) := by
    intro t ht
    have := h1 (t * I) (by simpa using ht)
    simpa using this
  -- the cusp `0`
  have hN'' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hden : ∀ τ : ℂ, den ModularGroup.S τ = τ := fun τ => by simp [den, ModularGroup.S]
  have hact : ∀ τ : ℂ, act ModularGroup.S τ = -1 / τ := fun τ => by
    simp [act, den, ModularGroup.S]
  have hval : ∀ τ : ℂ, atCusp (2 - k) g ModularGroup.S τ = τ ^ (-((2 - k : ℝ) : ℂ)) * g (-1 / τ) :=
    fun τ => by rw [atCusp, hden, hact]
  have hper : ∀ τ : ℂ, 0 < τ.im → atCusp (2 - k) g ModularGroup.S (τ + N) =
      exp (2 * Real.pi * I * (1 : ℝ)) * atCusp (2 - k) g ModularGroup.S τ := by
    intro τ hτ
    have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
    have hτN : 0 < (τ + N).im := by simpa using hτ
    have hτN0 : τ + N ≠ 0 := fun h => by simp [h] at hτN
    have hz : 0 < (-1 / τ).im := by rw [← hact]; exact act_im_pos _ hτ
    have hlaw := h.law _ hL (-1 / τ) hz
    have e1 : den (lowerN N) (-1 / τ) = (τ + N) / τ := by
      have c1 : (lowerN N) 1 0 = -(N : ℤ) := rfl
      have c2 : (lowerN N) 1 1 = 1 := rfl
      rw [den, c1, c2]
      push_cast
      field_simp
      ring
    have e2 : act (lowerN N) (-1 / τ) = -1 / (τ + N) := by
      have c1 : (lowerN N) 0 0 = 1 := rfl
      have c2 : (lowerN N) 0 1 = 0 := rfl
      rw [act, e1, c1, c2]
      push_cast
      field_simp
      ring
    rw [e1, e2, hνL, one_mul] at hlaw
    have hq0 : (τ + N) / τ ≠ 0 := div_ne_zero hτN0 hτ0
    have e3 : log ((τ + N) / τ) + log τ = log (τ + N) := by
      have b1 : exp (log ((τ + N) / τ) + log τ) = exp (log (τ + N)) := by
        rw [Complex.exp_add, exp_log hq0, exp_log hτ0, exp_log hτN0, div_mul_cancel₀ _ hτ0]
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 b1
      have b2 : arg ((τ + N) / τ) + arg τ = arg (τ + N) + n * (2 * Real.pi) := by
        have := congrArg im hn
        simpa [log_im] using this
      have b3 : ((τ + N) / τ).im < 0 := by
        have : (τ + N) / τ = 1 - ((N : ℝ) : ℂ) * (-1 / τ) := by
          push_cast
          field_simp
          ring
        rw [this, sub_im, im_ofReal_mul, one_im]
        nlinarith
      have b4 := arg_neg_iff.2 b3
      have b5 := neg_pi_lt_arg ((τ + N) / τ)
      have b6 : 0 ≤ arg τ := arg_nonneg_iff.2 hτ.le
      have b7 := arg_le_pi τ
      have b8 : 0 ≤ arg (τ + N) := arg_nonneg_iff.2 hτN.le
      have b9 : arg (τ + N) < Real.pi := arg_lt_pi_iff.2 (Or.inr hτN.ne')
      have b10 : n = 0 := by
        have c1 : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
        have c2 : (-1 : ℝ) * (2 * Real.pi) < n * (2 * Real.pi) := by linarith
        have c3 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right c1 (by positivity)
        have c4 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right c2 (by positivity)
        have c5 : n < 1 := by exact_mod_cast c3
        have c6 : -1 < n := by exact_mod_cast c4
        omega
      rw [hn, b10]; simp
    have e4 : ((τ + N) / τ) ^ ((2 - k : ℝ) : ℂ) * τ ^ ((2 - k : ℝ) : ℂ) =
        (τ + N) ^ ((2 - k : ℝ) : ℂ) := by
      rw [cpow_def_of_ne_zero hq0, cpow_def_of_ne_zero hτ0, cpow_def_of_ne_zero hτN0,
        ← Complex.exp_add, ← add_mul, e3]
    have e5 : (τ + N) ^ ((2 - k : ℝ) : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hτN0]
    have e6 : τ ^ ((2 - k : ℝ) : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hτ0]
    rw [hval, hval, hlaw, ofReal_one, mul_one, exp_two_pi_mul_I, one_mul, cpow_neg, cpow_neg,
      inv_mul_eq_iff_eq_mul₀ e5, ← e4]
    field_simp
  obtain ⟨C₂, hC₂, h2⟩ := exp_decay_of_quasiperiodic (M := N)
    (h.toIsModular.differentiableOn_atCusp ModularGroup.S) hN one_pos le_rfl hper
    (h.zero ModularGroup.S) one_pos
  have h2' : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖g (t * I)‖ ≤ C₂ * (t ^ (k - 2) * Real.exp (-(2 * Real.pi / (N * t)))) := by
    intro t ht ht1
    have h3 := h2 ((t⁻¹ : ℝ) * I) (by simpa using (one_le_inv₀ ht).2 ht1)
    have h4 : -1 / (((t⁻¹ : ℝ) : ℂ) * I) = t * I := by
      have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
      push_cast
      field_simp
      rw [I_sq]
    rw [hval, h4, norm_mul, norm_mul_I_cpow (inv_pos.2 ht), ← Real.rpow_neg_one,
      ← Real.rpow_mul ht.le, Real.rpow_neg_one] at h3
    have h5 : 0 < t ^ (-1 * -(2 - k)) := Real.rpow_pos_of_pos ht _
    have h6 : t ^ (k - 2) * t ^ (-1 * -(2 - k)) = 1 := by
      rw [← Real.rpow_add ht]
      norm_num
    calc ‖g (t * I)‖ = t ^ (k - 2) * (t ^ (-1 * -(2 - k)) * ‖g (t * I)‖) := by
          rw [← mul_assoc, h6, one_mul]
      _ ≤ t ^ (k - 2) * (C₂ * Real.exp (-(2 * Real.pi * 1 / N) * (((t⁻¹ : ℝ) : ℂ) * I).im)) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ht.le _)
      _ = _ := by
          have : -(2 * Real.pi * 1 / N) * (((t⁻¹ : ℝ) : ℂ) * I).im = -(2 * Real.pi / (N * t)) := by
            have : (((t⁻¹ : ℝ) : ℂ) * I).im = t⁻¹ := by simp
            rw [this]
            field_simp
          rw [this]; ring
  -- the two bounds on the other parts of the axis
  obtain ⟨D₁, hD₁, h3⟩ := rpow_mul_exp_bounded (2 - k) (c := 2 * Real.pi) (by positivity)
  obtain ⟨D₂, hD₂, h4⟩ := rpow_mul_exp_bounded (2 - k) (c := 2 * Real.pi / N) (by positivity)
  have hE : ∀ x : ℝ, 0 < Real.exp x := Real.exp_pos
  set P : ℝ := Real.exp (2 * Real.pi / N) with hP
  set Q : ℝ := Real.exp (2 * Real.pi) with hQ
  refine ⟨C₁ + C₂ + C₁ * D₁ * P + C₂ * D₂ * Q, by positivity, fun t ht => ?_⟩
  have hx1 : 0 ≤ C₁ * D₁ * P := by positivity
  have hx2 : 0 ≤ C₂ * D₂ * Q := by positivity
  have hpow : 0 < t ^ (k - 2) := Real.rpow_pos_of_pos ht _
  rcases le_total 1 t with ht1 | ht1
  · refine ⟨(h1' t ht1).trans (mul_le_mul_of_nonneg_right (by linarith) (hE _).le), ?_⟩
    refine (h1' t ht1).trans ?_
    have a1 := h3 t ht1
    have a2 : t ^ (k - 2) * t ^ (2 - k) = 1 := by rw [← Real.rpow_add ht]; norm_num
    have a3 : 1 ≤ P * Real.exp (-(2 * Real.pi / (N * t))) := by
      rw [hP, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have : 2 * Real.pi / (N * t) ≤ 2 * Real.pi / N :=
        div_le_div_of_nonneg_left (by positivity) hN' (le_mul_of_one_le_right hN'.le ht1)
      linarith
    calc C₁ * Real.exp (-(2 * Real.pi * t))
        = C₁ * (t ^ (k - 2) * (t ^ (2 - k) * Real.exp (-(2 * Real.pi * t)))) := by
          rw [← mul_assoc (t ^ (k - 2)), a2, one_mul]
      _ ≤ C₁ * (t ^ (k - 2) * D₁) := by gcongr
      _ ≤ C₁ * (t ^ (k - 2) * D₁) * (P * Real.exp (-(2 * Real.pi / (N * t)))) :=
          le_mul_of_one_le_right (by positivity) a3
      _ = (C₁ * D₁ * P) * (t ^ (k - 2) * Real.exp (-(2 * Real.pi / (N * t)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine ⟨?_, (h2' t ht ht1).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
    refine (h2' t ht ht1).trans ?_
    have a1 := h4 t⁻¹ ((one_le_inv₀ ht).2 ht1)
    have a2 : t⁻¹ ^ (2 - k) = t ^ (k - 2) := by
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]; congr 1; ring
    have a3 : 2 * Real.pi / N * t⁻¹ = 2 * Real.pi / (N * t) := by field_simp
    rw [a2, a3] at a1
    have a4 : 1 ≤ Q * Real.exp (-(2 * Real.pi * t)) := by
      rw [hQ, ← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith
    calc _ ≤ C₂ * D₂ := by gcongr
      _ ≤ C₂ * D₂ * (Q * Real.exp (-(2 * Real.pi * t))) :=
          le_mul_of_one_le_right (by positivity) a4
      _ = (C₂ * D₂ * Q) * Real.exp (-(2 * Real.pi * t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hE _).le

end ContextShadow
