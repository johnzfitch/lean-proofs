/-
"Every Context Casts a Shadow", Definition 4.12 and Remark 4.14: the mock modular approximation of a
function `f_attn`, the minimizer of `‖h - f_attn‖_Pet` over the mock modular forms `h ∈ h₀ + M_k`.

The norm is the one of equation (8) on the recency interval. In the Hilbert space `L²(μ_k)` the
feasible set is the translate of a finite-dimensional subspace (`modular_finite`), so the
minimizer is an orthogonal projection. It is unique as a function on the upper half-plane, because
a holomorphic function that vanishes on a segment of the imaginary axis is zero. The constraint
`ξ_k(h + g*) = -g` holds for every `h` in the feasible set.
-/
import ContextShadow.FiniteDimension
import ContextShadow.Weights
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

namespace ContextShadow

open MeasureTheory Set Complex ComplexConjugate Filter Topology
open scoped MatrixGroups InnerProductSpace
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k ε Y : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f g : ℂ → ℂ}

/-! ### The minimizer -/

/-- The transformation law and the holomorphy of `h ∈ h₀ + M_k` follow from those of `h₀`: adding a
modular form of weight `k` to a mock modular form does not change its shadow. -/
theorem IsMock.add_modular {h₀ v : ℂ → ℂ} (h : IsMock k ν Γ h₀ g) (hv : IsModular k ν Γ v) :
    IsMock k ν Γ (fun τ => h₀ τ + v τ) g := by
  refine ⟨h.holo.add hv.holo, h.shadow, fun γ hγ τ hτ => ?_⟩
  have h1 := h.law γ hγ τ hτ
  have h2 := hv.law γ hγ τ hτ
  simp only [completion] at h1 ⊢
  linear_combination h1 + h2

lemma imAxis_mem {y : ℝ} (hy : 0 < y) : 0 < ((y : ℂ) * I).im := by simpa using hy

lemma continuousOn_axis {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b upperHalfPlaneSet) :
    ContinuousOn (fun y : ℝ => b (y * I)) (Ioi 0) :=
  hb.continuousOn.comp (by fun_prop) fun _ hy => imAxis_mem hy

/-- A function that is holomorphic on the upper half-plane is square-integrable on the recency
interval. -/
lemma memLp_axis (hε : 0 < ε) {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b upperHalfPlaneSet) :
    MemLp (fun y : ℝ => b (y * I)) 2 (petM k ε Y) := by
  have h1 : ContinuousOn (fun y : ℝ => b (y * I)) (Icc ε Y) :=
    (continuousOn_axis hb).mono fun y hy => hε.trans_le hy.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  by_cases hY : ε < Y
  · have : IsFiniteMeasure (petM k ε Y) := ⟨(petM_univ (k := k) hε hY).2.lt_top⟩
    have hac : petM k ε Y ≪ volume.restrict (Ioc ε Y) := withDensity_absolutelyContinuous _ _
    refine MemLp.of_bound (C := C) ?_ ?_
    · exact ((h1.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mono_ac hac
    · refine hac.ae_le ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hC y (Ioc_subset_Icc_self hy)
  · have : petM k ε Y = 0 := by
      rw [petM, Ioc_eq_empty hY, Measure.restrict_empty, withDensity_zero_left]
    rw [this]
    exact memLp_measure_zero

/-- The norm (8) is the norm of `L²(μ_k)`. -/
lemma intervalNormSq_eq (hε : 0 < ε) {F : ℂ → ℂ}
    (hF : MemLp (fun y : ℝ => F (y * I)) 2 (petM k ε Y)) :
    intervalNormSq k ε Y F = ‖hF.toLp‖ ^ 2 := by
  have h1 : ⟪hF.toLp, hF.toLp⟫_ℂ = ((∫ y, ‖F (y * I)‖ ^ 2 ∂petM k ε Y : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with y hy
    rw [hy, inner_self_eq_norm_sq_to_K]
    simp
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖hF.toLp‖ ^ 2 = ∫ y, ‖F (y * I)‖ ^ 2 ∂petM k ε Y :=
    Complex.ofReal_injective (by rw [← h1]; push_cast; rfl)
  rw [h2, integral_petM hε, intervalNormSq]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  ring

/-- A holomorphic function on the upper half-plane that is zero almost everywhere on `[ε, Y]` is
zero. -/
lemma eq_zero_of_axis (hε : 0 < ε) (hY : ε < Y) {b : ℂ → ℂ}
    (hb : DifferentiableOn ℂ b upperHalfPlaneSet)
    (h : intervalNormSq k ε Y b = 0) {τ : ℂ} (hτ : 0 < τ.im) : b τ = 0 := by
  have hc := (continuousOn_axis hb).mono fun y (hy : y ∈ Icc ε Y) => hε.trans_le hy.1
  -- zero on the segment
  have h1 : ∀ y ∈ Ioo ε Y, b (y * I) = 0 := by
    have h2 : ContinuousOn (fun y : ℝ => ‖b (y * I)‖ ^ 2 * y ^ (k - 2)) (Icc ε Y) :=
      (hc.norm.pow 2).mul fun y hy =>
        (Real.continuousAt_rpow_const _ _ (.inl (hε.trans_le hy.1).ne')).continuousWithinAt
    by_contra! h3
    obtain ⟨y, hy, hne⟩ := h3
    have h4 : 0 < ∫ y in ε..Y, ‖b (y * I)‖ ^ 2 * y ^ (k - 2) := by
      refine intervalIntegral.integral_pos hY h2 (fun t ht => ?_) ⟨y, Ioo_subset_Icc_self hy, ?_⟩
      · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hε.trans ht.1).le _)
      · exact mul_pos (pow_pos (norm_pos_iff.2 hne) 2) (Real.rpow_pos_of_pos (hε.trans hy.1) _)
    rw [intervalIntegral.integral_of_le hY.le] at h4
    exact h4.ne' h
  -- the identity theorem
  have h2 : AnalyticOnNhd ℂ b upperHalfPlaneSet := hb.analyticOnNhd isOpen_upperHalfPlaneSet
  set m := (ε + Y) / 2 with hm
  have hm1 : m ∈ Ioo ε Y := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  have hm0 : 0 < m := hε.trans hm1.1
  have h3 : ∃ᶠ z in 𝓝[≠] ((m : ℂ) * I), b z = 0 := by
    have h4 : Tendsto (fun y : ℝ => (y : ℂ) * I) (𝓝[>] m) (𝓝[≠] ((m : ℂ) * I)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto (by fun_prop) m).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy h5
      have h5' : (y : ℂ) * I = m * I := h5
      have := congrArg Complex.im h5'
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at this
      exact (ne_of_gt hy) this
    refine h4.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hm1.2] with y hy
    exact h1 y ⟨hm1.1.trans hy.1, hy.2⟩
  exact h2.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected (imAxis_mem hm0) h3 hτ

/-- **Definition 4.12 and Remark 4.14.** Let `h₀` be a mock modular form with shadow `g`, and let
`M_k` be the space of the modular forms of weight `k` with the multiplier `ν` on `Γ`. For every
function `f` that is square-integrable on the recency interval there is a minimizer `f* ∈ h₀ +
M_k` of `‖h - f‖_Pet`; it is unique on the upper half-plane; and it is a mock modular form with
shadow `g`, so that the constraint `ξ_k(f* + g*) = -g` is satisfied (`IsMock.xi_eq`, if `g` is a
cusp form or `k > 1`). -/
theorem approximation_wellposed [Γ.FiniteIndex] {h₀ : ℂ → ℂ} (h0 : IsMock k ν Γ h₀ g)
    (hε : 0 < ε) (hY : ε < Y)
    (hf : MemLp (fun y : ℝ => f (y * I)) 2 (petM k ε Y)) :
    ∃ fs : ℂ → ℂ, IsModular k ν Γ (fun τ => fs τ - h₀ τ) ∧ IsMock k ν Γ fs g ∧
      ∀ h : ℂ → ℂ, IsModular k ν Γ (fun τ => h τ - h₀ τ) →
        intervalNormSq k ε Y (fun τ => fs τ - f τ) ≤ intervalNormSq k ε Y (fun τ => h τ - f τ) ∧
        (intervalNormSq k ε Y (fun τ => h τ - f τ) ≤ intervalNormSq k ε Y (fun τ => fs τ - f τ) →
          ∀ τ : ℂ, 0 < τ.im → h τ = fs τ) := by
  classical
  have hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1 := fun γ hγ => by simpa using h0.shadow.norm_mult γ hγ
  obtain ⟨n, b, hb, hspan⟩ := modular_finite k hν
  have hB : ∀ i, MemLp (fun y : ℝ => b i (y * I)) 2 (petM k ε Y) := fun i =>
    memLp_axis hε (hb i).holo
  have hU := hf.sub (memLp_axis (k := k) (Y := Y) hε h0.holo)
  set U := hU.toLp with hUdef
  set K : Submodule ℂ (Lp ℂ 2 (petM k ε Y)) :=
    Submodule.span ℂ (range fun i => (hB i).toLp) with hK
  have : FiniteDimensional ℂ K := .span_of_finite ℂ (finite_range _)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (K.starProjection_apply_mem U)
  -- the norm of `h - f` for `h ∈ h₀ + M_k`
  have hS : ∀ d : Fin n → ℂ, IsModular k ν Γ fun τ => ∑ i, d i * b i τ := IsModular.sum hν hb
  have hL : ∀ d : Fin n → ℂ, (memLp_axis (k := k) (Y := Y) hε (hS d).holo).toLp =
      ∑ i, d i • (hB i).toLp := fun d => by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    have h1 : ∀ s : Finset (Fin n), ((∑ i ∈ s, d i • (hB i).toLp : Lp ℂ 2 (petM k ε Y)) : ℝ → ℂ)
        =ᵐ[petM k ε Y] fun y => ∑ i ∈ s, d i * b i (y * I) := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℂ 2 (petM k ε Y)
      | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        filter_upwards [ih, Lp.coeFn_add (d i • (hB i).toLp) (∑ i ∈ s, d i • (hB i).toLp),
          Lp.coeFn_smul (d i) (hB i).toLp, (hB i).coeFn_toLp] with y h1 h2 h3 h4
        rw [h2, Pi.add_apply, h1, h3, Pi.smul_apply, h4, smul_eq_mul, Finset.sum_insert hi]
    exact (h1 Finset.univ).symm
  have hd : ∀ (h : ℂ → ℂ) (d : Fin n → ℂ), (∀ τ : ℂ, 0 < τ.im → h τ - h₀ τ = ∑ i, d i * b i τ) →
      intervalNormSq k ε Y (fun τ => h τ - f τ) = ‖∑ i, d i • (hB i).toLp - U‖ ^ 2 := by
    intro h d hh
    have h1 := (memLp_axis (k := k) (Y := Y) hε (hS d).holo).sub hU
    rw [← hL d, hUdef, ← MemLp.toLp_sub]
    refine Eq.trans ?_ (intervalNormSq_eq (F := fun τ => (∑ i, d i * b i τ) - (f τ - h₀ τ)) hε h1)
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    simp only [← hh _ (imAxis_mem (hε.trans hy.1))]
    congr 3
    ring
  have hp := hd (fun τ => h₀ τ + ∑ i, c i * b i τ) c fun τ _ => by ring
  have hM : IsModular k ν Γ fun τ => h₀ τ + ∑ i, c i * b i τ - h₀ τ := by
    simpa only [add_sub_cancel_left] using hS c
  refine ⟨fun τ => h₀ τ + ∑ i, c i * b i τ, hM, h0.add_modular (hS c), fun h hh => ?_⟩
  obtain ⟨d, hdd⟩ := hspan _ hh
  have hq := hd h d hdd
  -- Pythagoras
  set p := K.starProjection U with hpdef
  set q := ∑ i, d i • (hB i).toLp with hqdef
  have hqK : q ∈ K := (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨d, rfl⟩
  have h1 : ‖q - U‖ ^ 2 = ‖q - p‖ ^ 2 + ‖p - U‖ ^ 2 := by
    have h2 : ⟪q - p, p - U⟫_ℂ = 0 := by
      rw [← neg_sub U p, inner_neg_right, neg_eq_zero]
      exact inner_eq_zero_symm.1 (K.starProjection_inner_eq_zero U _
        (K.sub_mem hqK (K.starProjection_apply_mem U)))
    have h3 := norm_add_sq (𝕜 := ℂ) (q - p) (p - U)
    rw [sub_add_sub_cancel, h2] at h3
    simpa using h3
  rw [hp, hq, hc, h1]
  refine ⟨by nlinarith [sq_nonneg ‖q - p‖], fun h2 τ hτ => ?_⟩
  have h3 : ‖q - p‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have h4 : ∑ i, (d - c) i • (hB i).toLp = q - p := by
    rw [hqdef, ← hc, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, sub_smul]
  have h5 := eq_zero_of_axis (k := k) hε hY (hS (d - c)).holo (by
    rw [intervalNormSq_eq hε (memLp_axis hε (hS (d - c)).holo), hL, h4, h3]) hτ
  have h6 := hdd τ hτ
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h5
  linear_combination h6 + h5

end ContextShadow
