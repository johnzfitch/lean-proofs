/-
"Research Note: The Transformer as Harmonic Completion Solver", Section 2.1, equations (3) and (4):
self-attention and the discretized Eichler integral are both kernel-weighted sums, and the second
sum discretizes the integral over the whole axis.

The sum (4) is `c_k ∑_j (τ_j+τ)^{-k} g_j Δτ_j`. With nodes `τ_j = i y_j` on the axis, the steps
`Δτ_j` of the trapezoidal rule, the values `g_j = conj(g(τ_j))` and `τ = iy` it is the sum of
Theorem 4.8 of "Every Context Casts a Shadow". That theorem has an error bound for cusp forms. Here
the statement is a limit, for every modular form `g` of weight `2 - k`, `k > 1`: the sum converges
to the integral over `(0, ∞)` when the nodes fill the axis and the steps tend to zero.
-/
import ContextShadow.Convergence
import ContextShadow.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace HarmonicCompletion

open Complex Set Filter Topology ComplexConjugate MatrixGroups ContextShadow MeasureTheory
open UpperHalfPlane (upperHalfPlaneSet)

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]

/-- **Equation (3)**: a kernel-weighted sum `out(l) = ∑_j K(l,j) v_j` of value vectors. -/
def kernelSum {L : Type*} (K : L → ι → ℂ) (v : ι → V) (l : L) : V := ∑ j, K l j • v j

/-- **Equation (4)**: the discretized Eichler integral `𝒢(τ) = c_k ∑_j (τ_j+τ)^{-k} g_j Δτ_j`, for
nodes `τ_j`, steps `Δτ_j` and value vectors `g_j`. -/
noncomputable def eichlerSum (k : ℝ) (t dt : ι → ℂ) (g : ι → V) (τ : ℂ) : V :=
  ck k • ∑ j, ((t j + τ) ^ (-(k : ℂ)) * dt j) • g j

/-- **Section 2.1, the shared form.** The sum (4) is a sum (3), with the fixed kernel
`K(τ,j) = c_k (τ_j+τ)^{-k} Δτ_j`. -/
theorem eichlerSum_eq_kernelSum (k : ℝ) (t dt : ι → ℂ) (g : ι → V) :
    eichlerSum k t dt g =
      kernelSum (fun τ j => ck k * ((t j + τ) ^ (-(k : ℂ)) * dt j)) g := by
  funext τ
  simp only [eichlerSum, kernelSum, Finset.smul_sum, smul_smul]

/-- On the axis, with the steps of the trapezoidal rule, (4) is the sum of Theorem 4.8 of "Every
Context Casts a Shadow". -/
theorem eichlerSum_axis (k : ℝ) (g : ℂ → ℂ) {M : ℕ} {r : ℕ → ℝ} (hr : ∀ j ≤ M, 0 < r j) {y : ℝ}
    (hy : 0 < y) :
    eichlerSum k (fun j : Fin (M + 1) => r j * I) (fun j => trapWeight M r j * I)
      (fun j => conj (g (r j * I))) (y * I) = ck k * trapSum M r (eF k k g y) := by
  rw [eichlerSum, trapSum, smul_eq_mul, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : 0 < r j + y := add_pos (hr j (by omega)) hy
  have h1 := form_axis k g h0
  have h2 : -conj ((r j : ℂ) * I) = r j * I := by simp
  rw [form, h2] at h1
  rw [eF, ofReal_cpow h0.le, ofReal_neg, real_smul, smul_eq_mul, ← h1]
  ring

/-- The integral over the whole axis converges for a cusp form of weight `2 - k`, and for every
modular form of weight `2 - k` if `k > 1`. -/
theorem integrableOn_axis {k : ℝ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {ν : SL(2, ℤ) → ℂ}
    {g : ℂ → ℂ} (h : IsModular (2 - k) ν Γ g) (hc : IsCuspForm (2 - k) ν Γ g ∨ 1 < k) {y : ℝ}
    (hy : 0 < y) : IntegrableOn (eF k k g y) (Ioi 0) := by
  have hcont : ContinuousOn (eF k k g y) (Ioi 0) := continuousOn_eF h.holo hy.le
  obtain ⟨C, r, hr, hC⟩ := (h.shadowDecay hc).decay
  obtain ⟨C', r', hr', hC'⟩ := (h.shadowDecay_atCusp hc ModularGroup.S).decay
  -- the part from `1` to `∞`
  have h1 : IntegrableOn (eF k k g y) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -(k + r)) (by linarith) one_pos).const_mul
      (|C| * (1 + y) ^ |k|)).mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 1 < t := ht
    have ht0 : 0 < t := by linarith
    rw [norm_eF _ _ _ (by linarith)]
    have a1 : ‖g (t * I)‖ ≤ |C| * t ^ (-r) := by
      have := hC (t * I) (by simpa using ht.le)
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have a2 : (t + y) ^ (-k) ≤ (1 + y) ^ |k| * t ^ (-k) := by
      have b1 : t + y = t * (1 + y / t) := by field_simp
      have b2 : 1 ≤ 1 + y / t := by linarith [div_pos hy ht0]
      have b3 : 1 + y / t ≤ 1 + y := by linarith [div_le_self hy.le ht.le]
      rw [b1, Real.mul_rpow ht0.le (by linarith), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le b2 (neg_le_abs k)).trans
        (Real.rpow_le_rpow (by linarith) b3 (abs_nonneg k))
    calc _ ≤ |C| * t ^ (-r) * ((1 + y) ^ |k| * t ^ (-k)) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = |C| * (1 + y) ^ |k| * (t ^ (-k) * t ^ (-r)) := by ring
      _ = _ := by rw [← Real.rpow_add ht0]; ring_nf
  -- the part from `0` to `1`
  have h2 : IntegrableOn (eF k k g y) (Ioc 0 1) := by
    have h3 : IntegrableOn (fun t : ℝ => t ^ (k - 2 + r')) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun t : ℝ => (t + y) ^ (-k)) (s := Icc 0 1)
      (ContinuousOn.rpow_const (by fun_prop) fun t ht => .inl (by linarith [ht.1]))
    refine (h3.const_mul (|C'| * |B|)).mono' ((hcont.mono fun t ht => ht.1).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [norm_eF _ _ _ (by linarith)]
    have a1 : ‖g (t * I)‖ ≤ |C'| * t ^ (k - 2 + r') := by
      -- the substitution `t ↦ 1/t`
      have b2 : den ModularGroup.S (((t⁻¹ : ℝ) : ℂ) * I) = ((t⁻¹ : ℝ) : ℂ) * I := by
        simp [den, ModularGroup.S]
      have b1 : act ModularGroup.S (((t⁻¹ : ℝ) : ℂ) * I) = t * I := by
        have b0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
        rw [act, b2, div_eq_iff (by simp [b0])]
        simp only [ModularGroup.S, ofReal_inv]
        simp
        linear_combination (-(t : ℂ) * (t : ℂ)⁻¹) * I_sq + mul_inv_cancel₀ b0
      have b3 := hC' (((t⁻¹ : ℝ) : ℂ) * I) (by simpa using (one_le_inv₀ ht0).2 ht.2)
      have b4 : ((((t⁻¹ : ℝ) : ℂ) * I)).im = t⁻¹ := by simp
      have b5 : ‖((t⁻¹ : ℝ) : ℂ) * I‖ = t⁻¹ := by
        rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
      have b6 := norm_atCusp (k := 2 - k) (f := g) ModularGroup.S
        (((t⁻¹ : ℝ) : ℂ) * I)
      rw [b6, b1, b2, b4, b5, Real.inv_rpow ht0.le, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le,
        ← Real.rpow_neg ht0.le, neg_neg, neg_neg] at b3
      have b7 : t ^ (k - 2) * t ^ (2 - k) = 1 := by
        rw [← Real.rpow_add ht0]; simp
      calc ‖g (t * I)‖ = t ^ (k - 2) * (t ^ (2 - k) * ‖g (t * I)‖) := by
            rw [← mul_assoc, b7, one_mul]
        _ ≤ t ^ (k - 2) * (|C'| * t ^ r') := by
            refine mul_le_mul_of_nonneg_left (b3.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity)
        _ = _ := by rw [Real.rpow_add ht0]; ring
    have a2 : (t + y) ^ (-k) ≤ |B| :=
      (le_abs_self _).trans ((hB t ⟨ht0.le, ht.2⟩).trans (le_abs_self B))
    calc _ ≤ |C'| * t ^ (k - 2 + r') * |B| :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = _ := by ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h2.union h1

/-- **Section 2.1: summed over all sessions, (4) discretizes the integral over the whole axis.**
Let `g` be a modular form of weight `2 - k`, `k > 1`, or a cusp form of weight `2 - k` for any `k`.
For `y > 0` and `η > 0` the sum over the nodes `ε = y_0 < ⋯ < y_M = Y` differs by at most `η` from
the integral `c_k ∫_0^∞ conj(g(it)) i^{1-k} (t+y)^{-k} dt`, as soon as `ε` is small enough, `Y` is
large enough, and the steps are small enough for these `ε` and `Y`. The integral is the period of
`g` at `S`, by `ContextShadow.axisIntegral_eq_cocycle`. -/
theorem eichlerSum_discretizes {k : ℝ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {ν : SL(2, ℤ) → ℂ}
    {g : ℂ → ℂ} (h : IsModular (2 - k) ν Γ g) (hc : IsCuspForm (2 - k) ν Γ g ∨ 1 < k) {y : ℝ}
    (hy : 0 < y) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∃ Y₀ : ℝ, ∀ ε ∈ Ioc 0 ε₀, ∀ Y ≥ Y₀, ∃ δ > 0, ∀ (M : ℕ) (r : ℕ → ℝ),
      IsMesh M r ε Y δ →
        ‖eichlerSum k (fun j : Fin (M + 1) => r j * I) (fun j => trapWeight M r j * I)
          (fun j => conj (g (r j * I))) (y * I) - axisIntegral k g 0 y‖ ≤ η := by
  have hi := integrableOn_axis h hc hy
  set F := eF k k g y with hF
  set c := ‖ck k‖ with hcdef
  have hc0 : 0 ≤ c := norm_nonneg _
  have hη' : 0 < η / (3 * (c + 1)) := by positivity
  -- the two ends of the axis
  have l1 := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have l2 : Tendsto (fun ε => ∫ t in (0 : ℝ)..ε, F t) (𝓝[>] 0) (𝓝 0) := by
    have h1 : IntegrableOn F (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
      exact hi.mono_set Ioc_subset_Ioi_self
    have h2 := intervalIntegral.continuousOn_primitive_interval h1 0 left_mem_uIcc
    rw [uIcc_of_le zero_le_one, ContinuousWithinAt, intervalIntegral.integral_same] at h2
    exact h2.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT one_pos)
      Ioc_subset_Icc_self))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1
    ((l1.sub_const (∫ t in Ioi 0, F t)).norm.eventually (ge_mem_nhds (by simpa using hη')))
  obtain ⟨ε₀, hε₀, hε₀'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (l2.norm.eventually (ge_mem_nhds (by simpa using hη')))
  refine ⟨ε₀, hε₀, Y₀, fun ε hε Y hY => ?_⟩
  -- the second derivative is bounded on `[ε, Y]`
  have hcont : ContinuousOn (eF₂ k k g y) (Icc ε Y) :=
    (continuousOn_eF₂ k k h.holo hy.le).mono fun t ht => hε.1.trans_le ht.1
  obtain ⟨ζ, hζ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set B : ℝ := |Y - ε| / 12 * |ζ| with hB
  have hB0 : 0 ≤ B := by positivity
  set δ : ℝ := min 1 (η / (3 * (c + 1)) / (B + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨δ, hδ0, fun M r hr => ?_⟩
  have hpos : ∀ j ≤ M, 0 < r j := fun j hj => hε.1.trans_le (hr.mem hj).1
  have hY' : ε ≤ Y := (hr.mem (Nat.zero_le M)).1.trans (hr.mem (Nat.zero_le M)).2
  have a1 : ‖trapSum M r F - ∫ t in ε..Y, F t‖ ≤ η / (3 * (c + 1)) := by
    refine (trap_error (ζ := |ζ|) hr
      (fun t ht => hasDerivAt_eF k k h.holo (hε.1.trans_le ht.1) (by linarith [hε.1, ht.1]))
      (fun t ht => hasDerivAt_eF₁ k k h.holo (hε.1.trans_le ht.1) (by linarith [hε.1, ht.1]))
      hcont fun t ht => (hζ t ht).trans (le_abs_self ζ)).trans ?_
    have b1 : δ ^ 2 ≤ η / (3 * (c + 1)) / (B + 1) := by
      have b2 : δ ^ 2 ≤ δ := by
        rw [sq]; exact mul_le_of_le_one_left hδ0.le (min_le_left _ _)
      exact b2.trans (min_le_right _ _)
    calc _ ≤ B * δ ^ 2 := by rw [hB]; gcongr; exact le_abs_self _
      _ ≤ (B + 1) * (η / (3 * (c + 1)) / (B + 1)) := by gcongr; linarith
      _ = _ := by field_simp
  have a2 := hY₀ Y hY
  have a3 : ‖∫ t in (0 : ℝ)..ε, F t‖ ≤ η / (3 * (c + 1)) := hε₀' hε
  have hint : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable F MeasureTheory.volume a b :=
    fun a b h0 hab => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hi.mono_set fun t ht => h0.trans_lt ht.1)
  have a4 := intervalIntegral.integral_add_adjacent_intervals (hint 0 ε le_rfl hε.1.le)
    (hint ε Y hε.1.le hY')
  rw [eichlerSum_axis k g hpos hy, axisIntegral_eq k g (by linarith), ← mul_sub, norm_mul]
  have a5 : trapSum M r F - ∫ t in Ioi 0, F t = (trapSum M r F - ∫ t in ε..Y, F t) +
      ((∫ t in (0 : ℝ)..Y, F t) - ∫ t in Ioi 0, F t) - ∫ t in (0 : ℝ)..ε, F t := by
    rw [← a4]; ring
  rw [a5]
  calc _ ≤ c * (η / (3 * (c + 1)) + η / (3 * (c + 1)) + η / (3 * (c + 1))) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add a1 a2)) a3)) hc0
    _ ≤ (c + 1) * (η / (3 * (c + 1)) + η / (3 * (c + 1)) + η / (3 * (c + 1))) := by
        gcongr; linarith
    _ = η := by field_simp; ring

end HarmonicCompletion
