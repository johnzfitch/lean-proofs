/-
"Every Context Casts a Shadow", Definition 3.1 and Section 3.3: the non-holomorphic Eichler integral
`g*(τ) = c_k ∫_{-τ̄}^{i∞} conj(g(-z̄)) (z+τ)^{-k} dz` and its real derivative.

Nothing here uses modularity. The shadow `g` is a holomorphic function on the upper half-plane
with `‖g(τ)‖ ≤ C (Im τ)^{-r}` near `i∞`, where `k + r > 1`. This is what the convergence of the
integral needs, and it holds for a cusp form of any weight, and for a function that is bounded
near `i∞` if `k > 1`. The derivative is computed under the integral sign. The part of it that
belongs to `∂/∂τ̄` is the integral of a derivative in the variable of integration, so only the
value at the starting point `z = -τ̄` survives.
-/
import ContextShadow.Ray
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### Definitions -/

/-- The constant `c_k = (2i)^{k-1}` of Definition 3.1, with the principal branch. -/
noncomputable def ck (k : ℝ) : ℂ := (2 * I) ^ ((k : ℂ) - 1)

/-- The integrand `conj(g(-z̄)) (z+τ)^{-k}` of the completion and of the period function. -/
noncomputable def form (k : ℝ) (g : ℂ → ℂ) (τ z : ℂ) : ℂ :=
  conj (g (-conj z)) * (z + τ) ^ (-(k : ℂ))

/-- The non-holomorphic Eichler integral `g*(τ) = c_k ∫_{-τ̄}^{i∞} conj(g(-z̄)) (z+τ)^{-k} dz`,
along the vertical ray. -/
noncomputable def eichler (k : ℝ) (g : ℂ → ℂ) (τ : ℂ) : ℂ :=
  ck k * rayInt (form k g τ) (-conj τ)

/-- The completion `F̂ = f + g*` of Definition 3.1. -/
noncomputable def completion (k : ℝ) (f g : ℂ → ℂ) (τ : ℂ) : ℂ := f τ + eichler k g τ

/-- The conditions on a shadow `g` under which the integrals converge: `g` is holomorphic on the
upper half-plane, and `‖g(τ)‖ ≤ C (Im τ)^{-r}` for `Im τ ≥ 1`, with an `r` such that `k + r > 1`. -/
structure ShadowDecay (k : ℝ) (g : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ g upperHalfPlaneSet
  decay : ∃ C r : ℝ, 1 < k + r ∧ ∀ τ : ℂ, 1 ≤ τ.im → ‖g τ‖ ≤ C * τ.im ^ (-r)

/-- A function that is bounded near `i∞` satisfies the conditions if `k > 1`. -/
lemma ShadowDecay.of_bounded {k : ℝ} (hk : 1 < k) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {C : ℝ} (h : ∀ τ : ℂ, 1 ≤ τ.im → ‖g τ‖ ≤ C) :
    ShadowDecay k g :=
  ⟨hg, C, 0, by simpa using hk, fun τ hτ => by simpa using h τ hτ⟩

/-- A function that decays exponentially near `i∞` satisfies the conditions for every `k`. -/
lemma ShadowDecay.of_exp (k : ℝ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    {C c : ℝ} (hc : 0 < c) (h : ∀ τ : ℂ, 1 ≤ τ.im → ‖g τ‖ ≤ C * Real.exp (-c * τ.im)) :
    ShadowDecay k g := by
  set r : ℝ := |k| + 2 with hr
  have h1 : Tendsto (fun y : ℝ => y ^ r * Real.exp (-c * y)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r c hc
  have hcont : ContinuousOn (fun y : ℝ => y ^ r * Real.exp (-c * y)) (Ici 1) :=
    ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun y hy =>
      Or.inl (by linarith [mem_Ici.1 hy] : (0 : ℝ) < y).ne') (by fun_prop)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y : ℝ, 1 ≤ y → y ^ r * Real.exp (-c * y) ≤ M := by
    obtain ⟨T, hT⟩ := (h1.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := max T 1)).exists_bound_of_continuousOn
      (hcont.mono Icc_subset_Ici_self)
    refine ⟨max M 1, fun y hy => ?_⟩
    rcases le_total y (max T 1) with h | h
    · exact (le_abs_self _).trans ((hM y ⟨hy, h⟩).trans (le_max_left _ _))
    · exact (hT y ((le_max_left _ _).trans h)).le.trans (le_max_right _ _)
  refine ⟨hg, |C| * M, r, by rw [hr]; linarith [neg_abs_le k], fun τ hτ => ?_⟩
  have h0 : (0 : ℝ) < τ.im := by linarith
  have h2 : Real.exp (-c * τ.im) ≤ M * τ.im ^ (-r) := by
    rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h0 r), mul_comm]
    exact hM _ hτ
  calc ‖g τ‖ ≤ C * Real.exp (-c * τ.im) := h τ hτ
    _ ≤ |C| * Real.exp (-c * τ.im) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * (M * τ.im ^ (-r)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    _ = _ := by ring

lemma ShadowDecay.mono {k k' : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) (hk : k ≤ k') :
    ShadowDecay k' g := by
  obtain ⟨C, r, h1, h2⟩ := h.decay
  exact ⟨h.holo, C, r, by linarith, h2⟩

lemma ShadowDecay.add {k : ℝ} {g g' : ℂ → ℂ} (h : ShadowDecay k g) (h' : ShadowDecay k g') :
    ShadowDecay k (fun τ => g τ + g' τ) := by
  obtain ⟨C, r, h1, h2⟩ := h.decay
  obtain ⟨C', r', h1', h2'⟩ := h'.decay
  refine ⟨h.holo.add h'.holo, |C| + |C'|, min r r', ?_, fun τ hτ => ?_⟩
  · rcases le_total r r' with hr | hr
    · rwa [min_eq_left hr]
    · rwa [min_eq_right hr]
  have h3 : ∀ {D s : ℝ}, min r r' ≤ s → D * τ.im ^ (-s) ≤ |D| * τ.im ^ (-min r r') := by
    intro D s hs
    exact (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.rpow_nonneg (by linarith) _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hτ (by linarith)) (abs_nonneg D))
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((h2 τ hτ).trans (h3 (min_le_left _ _)))
    ((h2' τ hτ).trans (h3 (min_le_right _ _))))

/-! ### The integrand on the ray -/

/-- `z + τ = i(2 Im τ + s)` at `z = -τ̄ + is`. -/
lemma ray_add (τ : ℂ) (s : ℝ) : -conj τ + s * I + τ = ((2 * τ.im + s : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp; ring

lemma form_ray (p : ℝ) (g : ℂ → ℂ) (τ : ℂ) (s : ℝ) : form p g τ (-conj τ + s * I) =
    conj (g (τ + s * I)) * (((2 * τ.im + s : ℝ) : ℂ) * I) ^ (-(p : ℂ)) := by
  rw [form, ray_add]
  congr 3
  simp [add_comm]

lemma norm_mul_I_cpow {x : ℝ} (hx : 0 < x) (p : ℝ) : ‖((x : ℂ) * I) ^ (-(p : ℂ))‖ = x ^ (-p) := by
  rw [← ofReal_neg, norm_cpow_real, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hx.le]

lemma mul_I_mem_slitPlane {x : ℝ} (hx : 0 < x) : (x : ℂ) * I ∈ slitPlane :=
  Or.inr (by simpa using hx.ne')

/-- The local form of the decay of `g`. -/
lemma ShadowDecay.local {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) : ∃ r : ℝ, 1 < k + r ∧
    ∀ X : ℝ, ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ X → 1 ≤ w.im → ‖g w‖ ≤ C * w.im ^ (-r) := by
  obtain ⟨C, r, h1, h2⟩ := h.decay
  exact ⟨r, h1, fun _ => ⟨C, fun w _ => h2 w⟩⟩

lemma continuousOn_ray_cpow {τ : ℂ} (hτ : 0 < τ.im) (p : ℂ) :
    ContinuousOn (fun s : ℝ => (((2 * τ.im + s : ℝ) : ℂ) * I) ^ p) (Ici 0) := by
  refine ContinuousOn.cpow_const (by fun_prop) fun s hs => mul_I_mem_slitPlane ?_
  linarith [mem_Ici.1 hs]

/-- The bound for the integrand on the ray, for `τ` near `τ₀`. -/
lemma ray_bound {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ₀ : ℂ} (h0 : 0 < τ₀.im) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 1 < ρ ∧ ∀ τ ∈ Metric.ball τ₀ (τ₀.im / 4), ∀ s : ℝ, 0 ≤ s → 0 < τ.im ∧
      ‖g (τ + s * I)‖ * (2 * τ.im + s) ^ (-k) ≤ C * (τ₀.im + s) ^ (-ρ) ∧
      ‖deriv g (τ + s * I)‖ * (2 * τ.im + s) ^ (-k) ≤ C * (τ₀.im + s) ^ (-ρ) := by
  obtain ⟨r, hr, hd⟩ := h.local
  obtain ⟨C₁, hC₁, h1⟩ := vertical_bound h.holo.continuousOn hd h0
  obtain ⟨C₂, hC₂, h2⟩ := vertical_bound_deriv h.holo hd h0
  refine ⟨(C₁ + C₂) * 4 ^ |k|, k + r, by positivity, hr, fun τ hτ s hs => ?_⟩
  have h3 : |τ.im - τ₀.im| < τ₀.im / 4 := by
    rw [Metric.mem_ball, dist_eq_norm] at hτ
    rw [← sub_im]
    exact (abs_im_le_norm _).trans_lt hτ
  obtain ⟨h4, h5⟩ := abs_lt.1 h3
  have hy : 0 < τ₀.im + s := by linarith
  have h6 : (2 * τ.im + s) ^ (-k) ≤ 4 ^ |k| * (τ₀.im + s) ^ (-k) :=
    rpow_neg_le_of_comparable hy four_pos (by linarith) (by linarith)
  have h7 : 0 ≤ (τ₀.im + s) ^ (-r) := Real.rpow_nonneg hy.le _
  have h8 : ∀ {x C : ℝ}, 0 ≤ C → C ≤ C₁ + C₂ → x ≤ C * (τ₀.im + s) ^ (-r) →
      x * (2 * τ.im + s) ^ (-k) ≤ (C₁ + C₂) * 4 ^ |k| * (τ₀.im + s) ^ (-(k + r)) := by
    intro x C hC hC' hx
    calc x * (2 * τ.im + s) ^ (-k)
        ≤ ((C₁ + C₂) * (τ₀.im + s) ^ (-r)) * (4 ^ |k| * (τ₀.im + s) ^ (-k)) :=
          mul_le_mul (hx.trans (mul_le_mul_of_nonneg_right hC' h7)) h6
            (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = _ := by rw [neg_add, Real.rpow_add hy]; ring
  exact ⟨by linarith, h8 hC₁ (by linarith) (h1 τ (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith)) hτ) s hs), h8 hC₂ (by linarith)
    (h2 τ hτ s hs)⟩

/-- The map `v ↦ Im v`, with values in `ℂ`. -/
noncomputable def imC : ℂ →L[ℝ] ℂ := ofRealCLM.comp imCLM

@[simp] lemma imC_apply (v : ℂ) : imC v = (v.im : ℂ) := rfl

/-- The derivative of `∫_{-τ̄}^{i∞} conj(g(-z̄)) (z+τ)^{-k} dz` as a function of `τ`, in real
coordinates. The coefficient of `conj v` is `∂/∂τ̄`, and the coefficient of `v` is `∂/∂τ`. -/
theorem hasFDerivAt_ray_form {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    HasFDerivAt (fun τ => rayInt (form k g τ) (-conj τ))
      ((conj (g τ) * (((2 * τ.im : ℝ) : ℂ) * I) ^ (-(k : ℂ))) • (conjCLE : ℂ →L[ℝ] ℂ) +
        (-(k : ℂ) * rayInt (form (k + 1) g τ) (-conj τ)) • ContinuousLinearMap.id ℝ ℂ) τ := by
  obtain ⟨C, ρ, hC, hρ, hb⟩ := ray_bound h hτ
  obtain ⟨C', ρ', hC', hρ', hb'⟩ := ray_bound (h.mono (by linarith : k ≤ k + 1)) hτ
  have hg : ∀ w ∈ upperHalfPlaneSet, HasDerivAt g (deriv g w) w := fun w hw =>
    (h.holo.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).hasDerivAt
  have hgc : ContinuousOn (deriv g) upperHalfPlaneSet :=
    (h.holo.deriv isOpen_upperHalfPlaneSet).continuousOn
  have hup : ∀ x : ℂ, 0 < x.im → ∀ s : ℝ, 0 ≤ s → x + s * I ∈ upperHalfPlaneSet := by
    intro x hx s hs
    rw [mem_uhp, im_add_mul_I]
    linarith
  have hself : τ ∈ Metric.ball τ (τ.im / 4) := Metric.mem_ball_self (by positivity)
  set A : ℂ → ℝ → ℂ := fun x s =>
    conj (deriv g (x + s * I)) * (((2 * x.im + s : ℝ) : ℂ) * I) ^ (-(k : ℂ)) * I with hA
  set B : ℂ → ℝ → ℂ := fun x s => (-2 * k * I) *
    (conj (g (x + s * I)) * (((2 * x.im + s : ℝ) : ℂ) * I) ^ (-((k + 1 : ℝ) : ℂ)) * I) with hB
  have cont : ∀ (φ : ℂ → ℂ), ContinuousOn φ upperHalfPlaneSet → ∀ p : ℂ, ∀ x : ℂ, 0 < x.im →
      AEStronglyMeasurable (fun s : ℝ => conj (φ (x + s * I)) *
        (((2 * x.im + s : ℝ) : ℂ) * I) ^ p * I) (volume.restrict (Ioi 0)) := by
    intro φ hφ p x hx
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((continuous_conj.comp_continuousOn (continuousOn_vertical hφ hx)).mul
      (continuousOn_ray_cpow hx p)).mul continuousOn_const |>.mono Ioi_subset_Ici_self
  have hAm := cont _ hgc (-(k : ℂ)) τ hτ
  have hBm := (cont _ h.holo.continuousOn (-((k + 1 : ℝ) : ℂ)) τ hτ).const_mul (-2 * k * I)
  have nA : ∀ x ∈ Metric.ball τ (τ.im / 4), ∀ s : ℝ, 0 ≤ s →
      ‖A x s‖ ≤ C * (τ.im + s) ^ (-ρ) := by
    intro x hx s hs
    obtain ⟨h0, -, h2⟩ := hb x hx s hs
    rw [hA]
    simp only [norm_mul, norm_I, mul_one, RCLike.norm_conj]
    rwa [norm_mul_I_cpow (by linarith)]
  have nB : ∀ x ∈ Metric.ball τ (τ.im / 4), ∀ s : ℝ, 0 ≤ s →
      ‖B x s‖ ≤ 2 * |k| * C' * (τ.im + s) ^ (-ρ') := by
    intro x hx s hs
    obtain ⟨h0, h2, -⟩ := hb' x hx s hs
    rw [hB]
    simp only [norm_mul, norm_I, mul_one, RCLike.norm_conj, norm_neg, norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat]
    rw [norm_mul_I_cpow (by linarith), mul_assoc (2 * |k|)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have iA : Integrable (A τ) (volume.restrict (Ioi 0)) :=
    (integrable_shift_rpow hτ hρ C).mono' hAm ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => nA τ hself s (mem_Ioi.1 hs).le))
  have iB : Integrable (B τ) (volume.restrict (Ioi 0)) :=
    (integrable_shift_rpow hτ hρ' _).mono' hBm ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => nB τ hself s (mem_Ioi.1 hs).le))
  -- the derivatives of the two factors
  have dW : ∀ x : ℂ, 0 < x.im → ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun w : ℂ => w ^ (-(k : ℂ)))
        (-(k : ℂ) * (((2 * x.im + s : ℝ) : ℂ) * I) ^ (-((k + 1 : ℝ) : ℂ)))
        (((2 * x.im + s : ℝ) : ℂ) * I) := by
    intro x hx s hs
    have h1 := (hasDerivAt_id (((2 * x.im + s : ℝ) : ℂ) * I)).cpow_const (c := -(k : ℂ))
      (mul_I_mem_slitPlane (by linarith))
    simp only [id_eq, mul_one] at h1
    refine h1.congr_deriv ?_
    congr 2
    push_cast; ring
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x s => conj (g (x + s * I)) * (((2 * x.im + s : ℝ) : ℂ) * I) ^ (-(k : ℂ)) * I)
    (F' := fun x s => A x s • (conjCLE : ℂ →L[ℝ] ℂ) + B x s • imC) (x₀ := τ)
    (s := Metric.ball τ (τ.im / 4))
    (bound := fun s => C * (τ.im + s) ^ (-ρ) * ‖(conjCLE : ℂ →L[ℝ] ℂ)‖ +
      2 * |k| * C' * (τ.im + s) ^ (-ρ') * ‖imC‖)
    (Metric.ball_mem_nhds τ (by positivity))
    (by
      filter_upwards [Metric.ball_mem_nhds τ (show 0 < τ.im / 4 by positivity)] with x hx
      exact cont _ h.holo.continuousOn _ x (hb x hx 0 le_rfl).1)
    ((integrable_shift_rpow hτ hρ C).mono' (cont _ h.holo.continuousOn _ τ hτ)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => by
        obtain ⟨h0, h1, -⟩ := hb τ hself s (mem_Ioi.1 hs).le
        simp only [norm_mul, norm_I, mul_one, RCLike.norm_conj]
        rwa [norm_mul_I_cpow (by linarith [mem_Ioi.1 hs])])))
    ((hAm.smul_const _).add (hBm.smul_const _))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs x hx => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      gcongr
      · exact nA x hx s (mem_Ioi.1 hs).le
      · exact nB x hx s (mem_Ioi.1 hs).le))
    (((integrable_shift_rpow hτ hρ C).mul_const _).add
      ((integrable_shift_rpow hτ hρ' _).mul_const _))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs x hx => by
      have hs := (mem_Ioi.1 hs).le
      have h0 := (hb x hx s hs).1
      have h1 := ((hg _ (hup x h0 s hs)).hasFDerivAt.restrictScalars ℝ).comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (s * I))
      have h2 := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x h1
      have h3 : HasFDerivAt (fun x : ℂ => ((2 * x.im + s : ℝ) : ℂ) * I) ((2 * I) • imC) x := by
        have h4 := ((imC.hasFDerivAt (x := x)).const_mul (2 * I)).add_const (s * I)
        refine h4.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        simp only [imC_apply]
        push_cast; ring
      have h5 := ((dW x h0 s hs).hasFDerivAt.restrictScalars ℝ).comp x h3
      have h6 := (h2.mul h5).mul_const I
      refine h6.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [hA, hB, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
        imC_apply, Function.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.id_apply, id_eq, map_mul,
        ContinuousLinearMap.toSpanSingleton_apply]
      ring))
  -- the integral of the derivative in `s`
  have hval : ∫ s in Ioi (0 : ℝ), (-I * A τ s + 2⁻¹ * B τ s) =
      0 - conj (g τ) * (((2 * τ.im : ℝ) : ℂ) * I) ^ (-(k : ℂ)) * I := by
    have h0 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
      (f := fun s : ℝ => conj (g (τ + s * I)) * (((2 * τ.im + s : ℝ) : ℂ) * I) ^ (-(k : ℂ)) * I)
      (f' := fun s => -I * A τ s + 2⁻¹ * B τ s) (fun s hs => ?_)
      ((iA.const_mul (-I)).add (iB.const_mul 2⁻¹)) ?_
    · simpa using h0
    · have hs : (0 : ℝ) ≤ s := hs
      have h1 : HasDerivAt (fun s : ℝ => τ + (s : ℂ) * I) I s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.mul_const I).const_add τ
      have h2 : HasDerivAt (fun s : ℝ => g (τ + s * I)) (deriv g (τ + s * I) * I) s :=
        (hg _ (hup τ hτ s hs)).comp s h1
      have h3 : HasDerivAt (fun s : ℝ => ((2 * τ.im + s : ℝ) : ℂ) * I) I s := by
        simpa using (((hasDerivAt_id s).const_add (2 * τ.im)).ofReal_comp.mul_const I)
      have h5 := (dW τ hτ s hs).comp s h3
      refine ((h2.star.mul h5).mul_const I).congr_deriv ?_
      simp only [hA, hB, Function.comp_apply, star_def, map_mul, conj_I]
      ring
    · refine squeeze_zero_norm' (a := fun s => C * (τ.im + s) ^ (-ρ)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with s hs
        obtain ⟨h0, h1, -⟩ := hb τ hself s hs
        simp only [norm_mul, norm_I, mul_one, RCLike.norm_conj]
        rwa [norm_mul_I_cpow (by linarith)]
      · rw [← mul_zero C]
        exact ((tendsto_rpow_neg_atTop (by linarith)).comp
          (tendsto_const_nhds.add_atTop tendsto_id)).const_mul C
  rw [integral_add (iA.const_mul (-I)) (iB.const_mul 2⁻¹), integral_const_mul,
    integral_const_mul] at hval
  have hJ : ∫ s in Ioi (0 : ℝ), B τ s =
      -2 * k * I * rayInt (form (k + 1) g τ) (-conj τ) := by
    rw [hB, rayInt]
    simp only [form_ray]
    rw [integral_const_mul]
  have hfun : (fun τ => rayInt (form k g τ) (-conj τ)) = fun x => ∫ s in Ioi (0 : ℝ),
      conj (g (x + s * I)) * (((2 * x.im + s : ℝ) : ℂ) * I) ^ (-(k : ℂ)) * I := by
    funext x
    simp only [rayInt, form_ray]
  rw [hfun]
  refine key.congr_fderiv ?_
  rw [integral_add (iA.smul_const _) (iB.smul_const _), integral_smul_const, integral_smul_const]
  have hAv : ∫ s in Ioi (0 : ℝ), A τ s =
      -I * (2⁻¹ * ∫ s in Ioi (0 : ℝ), B τ s) +
        conj (g τ) * (((2 * τ.im : ℝ) : ℂ) * I) ^ (-(k : ℂ)) := by
    have h1 : I * I = -1 := I_mul_I
    linear_combination I * hval + (∫ s in Ioi (0 : ℝ), A τ s) * h1 -
      (conj (g τ) * (((2 * τ.im : ℝ) : ℂ) * I) ^ (-(k : ℂ))) * h1
  rw [hAv, hJ]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    imC_apply, ContinuousLinearMap.id_apply]
  have h1 : I * I = -1 := I_mul_I
  have h2 : (v.im : ℂ) * I = (v - conj v) / 2 := by
    rw [sub_conj]; push_cast; ring
  linear_combination (-2 * k * rayInt (form (k + 1) g τ) (-conj τ)) * h2 +
    (k * rayInt (form (k + 1) g τ) (-conj τ) * conj v) * h1

end ContextShadow
