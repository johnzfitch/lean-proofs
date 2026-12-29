/-
"Classical Foundations", Theorem 5.3 (the Completion Theorem), parts (a), (b) and (d). Part (c), the
uniqueness of the shadow, is in `Uniqueness.lean`.

(a) `L_k` is `Δ_k` on functions of `y = Im τ` alone.

(b) On the reproducing kernel Hilbert space of `(y + y')^{-k}` on `(0, ∞)` the dilations
`(π_u f)(y) = e^{ku/2} f(e^u y)` form a one-parameter group of unitary operators, because the kernel
is invariant under them. The reproducing property gives the matrix coefficient
`⟨v, π_u v⟩ = (2cosh(u/2))^{-k}` of `v = (y+1)^{-k}`. Its Fourier transform is
`σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)`, and the inversion formula says that `σ̂(ξ) dξ/2π` is the spectral
measure of the group in `v`. For `k > 1` this space is the space of restrictions of the weighted
Bergman space of the upper half-plane (`Bergman.lean`), in which the discrete series acts, and `v`
is the restriction of `(τ+i)^{-k}`; the matrix coefficient is computed there too.

(d) The gap `λ_1 - λ_0` is larger than `(k-1)²/4` and tends to this value, and
`Δ_k y^s = -s(s+k-1) y^s`.

The representation of `SL(2,ℝ)` itself, of which the dilations are a subgroup, and the continuous
spectrum of `Δ_k` on `Γ\ℍ` are not treated.
-/
import ClassicalFoundations.Bergman
import ContextShadow.Mellin
import ContextShadow.Recency
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Reproducing

namespace ClassicalFoundations

open MeasureTheory Set Filter Topology ContextShadow EichlerKernel RecencyOperator
open scoped InnerProductSpace

/-! ### Part (a): the restriction identity -/

/-- **Theorem 5.3(a).** Let `u` be twice differentiable on `(0, ∞)`. The function `τ ↦ u(Im τ)` on
the upper half-plane depends on `y = Im τ` alone, and `Δ_k` of it is `L_k u = -y^{2-k} (y^k u')'` at
`y = Im τ`. -/
theorem restriction_identity (k : ℝ) {u u' u'' : ℝ → ℝ} (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu' : ∀ y, 0 < y → HasDerivAt u' (u'' y) y) {τ : ℂ} (hτ : 0 < τ.im) :
    laplacian k (fun z => (u z.im : ℂ)) τ = recencyOp k u' τ.im ∧
      recencyOp k u' τ.im = -τ.im ^ 2 * u'' τ.im - k * τ.im * u' τ.im :=
  laplacian_of_im k hτ ((eventually_gt_nhds hτ).mono hu) (hu' _ hτ)

/-! ### Part (b): the dilations and the matrix coefficient -/

section Dilations

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [RKHS 𝕜 H (Ioi (0 : ℝ)) 𝕜] {k : ℝ}

/-- `H` is the reproducing kernel Hilbert space of the Eichler kernel `(y + y')^{-k}` on `(0, ∞)`,
with real or complex scalars. -/
def IsEichlerSpace (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H (Ioi (0 : ℝ)) 𝕜] (k : ℝ) : Prop :=
  ∀ (y y' : Ioi (0 : ℝ)) (v : 𝕜),
    RKHS.kernel H y y' v = (((y : ℝ) + y') ^ (-k) : ℝ) • v

/-- The point `e^u y` of `(0, ∞)`. -/
noncomputable def dilP (u : ℝ) (y : Ioi (0 : ℝ)) : Ioi (0 : ℝ) :=
  ⟨Real.exp u * y, mul_pos (Real.exp_pos u) y.2⟩

/-- The function `y ↦ e^{ku/2} f(e^u y)`, as a second way to read an element of `H` as a
function. -/
@[reducible] noncomputable def dilRKHS (k u : ℝ) : RKHS 𝕜 H (Ioi (0 : ℝ)) 𝕜 where
  coeCLM := ContinuousLinearMap.pi fun y =>
    ((Real.exp (k * u / 2) : ℝ) : 𝕜) • RKHS.eval H (dilP u y)
  coeCLM_injective := by
    intro f g h
    refine RKHS.ext fun y => ?_
    have h1 := congrFun h (dilP (-u) y)
    have h2 : dilP u (dilP (-u) y) = y := by
      refine Subtype.ext ?_
      simp only [dilP]
      rw [← mul_assoc, ← Real.exp_add]; simp
    have h3 : ((Real.exp (k * u / 2) : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    simp only [ContinuousLinearMap.coe_pi', smul_apply, RKHS.eval_apply, h2, smul_eq_mul] at h1
    exact mul_left_cancel₀ h3 h1

variable [CompleteSpace H]

lemma kernel_eq_eval (x y : Ioi (0 : ℝ)) :
    RKHS.kernel H x y = RKHS.eval H x ∘L (RKHS.eval H y).adjoint := by
  rw [RKHS.kernel_apply, RKHS.kerFun_eq_adjoint_eval, RKHS.kerFun_eq_adjoint_eval,
    ContinuousLinearMap.adjoint_adjoint]

/-- The kernel is invariant under dilations: `e^{ku} (e^u x + e^u y)^{-k} = (x + y)^{-k}`. -/
lemma kernel_dilRKHS (hH : IsEichlerSpace 𝕜 H k) (u : ℝ) :
    @RKHS.kernel 𝕜 _ _ 𝕜 _ _ H _ _ (dilRKHS k u) _ _ = RKHS.kernel H := by
  ext x y
  have h1 : ∀ y, @RKHS.eval 𝕜 _ _ 𝕜 _ _ H _ _ (dilRKHS k u) y =
      ((Real.exp (k * u / 2) : ℝ) : 𝕜) • RKHS.eval H (dilP u y) := fun y => rfl
  rw [@kernel_eq_eval 𝕜 _ H _ _ (dilRKHS k u) _, h1, h1, map_smulₛₗ, RCLike.conj_ofReal,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ← kernel_eq_eval, smul_apply,
    smul_apply, hH, hH]
  have hx : 0 < (x : ℝ) := x.2
  have hy : 0 < (y : ℝ) := y.2
  have h2 : ((dilP u x : ℝ) + dilP u y) = Real.exp u * (x + y) := by simp only [dilP]; ring
  rw [h2, Real.mul_rpow (Real.exp_pos u).le (by positivity), ← Real.exp_mul]
  simp only [RCLike.real_smul_eq_coe_mul, smul_eq_mul, mul_one]
  rw [← mul_assoc, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
  congr 1
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have h3 : k * u / 2 + k * u / 2 + u * -k = 0 := by ring
  rw [h3, Real.exp_zero, one_mul]

/-- The dilation `(π_u f)(y) = e^{ku/2} f(e^u y)` as a unitary operator of the reproducing kernel
space. -/
noncomputable def dilation (hH : IsEichlerSpace 𝕜 H k) (u : ℝ) : H ≃ₗᵢ[𝕜] H :=
  (@RKHS.equiv 𝕜 _ _ 𝕜 _ _ H _ _ (dilRKHS k u) _ _ H _ _ _ _ (kernel_dilRKHS hH u))

theorem dilation_apply (hH : IsEichlerSpace 𝕜 H k) (u : ℝ) (f : H) (y : Ioi (0 : ℝ)) :
    dilation hH u f y = ((Real.exp (k * u / 2) : ℝ) : 𝕜) * f (dilP u y) :=
  congrFun (@RKHS.coe_equiv 𝕜 _ _ 𝕜 _ _ H _ _ (dilRKHS k u) _ _ H _ _ _ _ (kernel_dilRKHS hH u) f)
    y

/-- The dilations form a one-parameter group. -/
theorem dilation_add (hH : IsEichlerSpace 𝕜 H k) (u u' : ℝ) (f : H) :
    dilation hH (u + u') f = dilation hH u (dilation hH u' f) := by
  refine RKHS.ext fun y => ?_
  have h1 : dilP u' (dilP u y) = dilP (u + u') y := by
    refine Subtype.ext ?_
    simp only [dilP]
    rw [← mul_assoc, ← Real.exp_add, add_comm]
  rw [dilation_apply, dilation_apply, dilation_apply, h1, ← mul_assoc, ← RCLike.ofReal_mul,
    ← Real.exp_add]
  congr 3; ring

/-- The point `1` of `(0, ∞)`. -/
def one1 : Ioi (0 : ℝ) := ⟨1, mem_Ioi.2 one_pos⟩

/-- The vector `v = K_k(·, 1)`, that is `v(y) = (y + 1)^{-k}`. -/
noncomputable def vac (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H (Ioi (0 : ℝ)) 𝕜] : H :=
  RKHS.kerFun H one1 (1 : 𝕜)

theorem vac_apply (hH : IsEichlerSpace 𝕜 H k) (y : Ioi (0 : ℝ)) :
    vac 𝕜 H y = (((y : ℝ) + 1) ^ (-k) : ℝ) := by
  rw [vac, RKHS.kerFun_apply, hH, RCLike.real_smul_eq_coe_mul, mul_one, one1]

/-- **Theorem 5.3(b), the matrix coefficient**:
`⟨v, π_u v⟩ = (π_u v)(1) = e^{ku/2} (e^u + 1)^{-k} = (2cosh(u/2))^{-k}`. -/
theorem matrix_coefficient (hH : IsEichlerSpace 𝕜 H k) (u : ℝ) :
    ⟪vac 𝕜 H, dilation hH u (vac 𝕜 H)⟫_𝕜 = dilation hH u (vac 𝕜 H) one1 ∧
    dilation hH u (vac 𝕜 H) one1 =
      ((Real.exp (k * u / 2) * (Real.exp u + 1) ^ (-k) : ℝ) : 𝕜) ∧
    Real.exp (k * u / 2) * (Real.exp u + 1) ^ (-k) = (2 * Real.cosh (u / 2)) ^ (-k) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [vac]
  · rw [dilation_apply, vac_apply hH]
    simp [dilP, one1]
  · have h1 : Real.exp u + 1 = Real.exp (u / 2) * (2 * Real.cosh (u / 2)) := by
      rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Real.exp_add, ← Real.exp_add]
      simp
    rw [h1, Real.mul_rpow (Real.exp_pos _).le (two_cosh_pos _).le, ← Real.exp_mul, ← mul_assoc,
      ← Real.exp_add]
    have h2 : k * u / 2 + u / 2 * -k = 0 := by ring
    rw [h2, Real.exp_zero, one_mul]

end Dilations

lemma integrable_symb {k : ℝ} (hk : 0 < k) : Integrable (symb k) := by
  have hm : AEStronglyMeasurable (symb k) := by
    have h : Continuous (symb k) := by
      have h1 : ∀ s : ℝ, 0 < (k / 2 + s * Complex.I : ℂ).re := by
        intro s
        have h2 : (k / 2 + s * Complex.I : ℂ).re = k / 2 := by simp [← Complex.ofReal_ofNat]
        rw [h2]; positivity
      refine ((continuous_iff_continuousAt.2 fun s => ?_).norm.pow 2).div_const _
      refine ContinuousAt.comp (f := fun s : ℝ => (k / 2 + s * Complex.I : ℂ))
        (Complex.differentiableAt_Gamma _ fun m h => ?_).continuousAt (by fun_prop)
      have h3 := h1 s
      rw [h] at h3
      simp only [Complex.neg_re, Complex.natCast_re, Left.neg_pos_iff] at h3
      exact absurd h3 (not_lt.2 m.cast_nonneg)
    exact h.aestronglyMeasurable
  have h2 : Integrable fun ξ : ℝ => (2 : ℝ) ^ (k / 2 - |ξ|) * symb k 0 := by
    refine Integrable.mul_const ?_ _
    have h3 : Integrable fun ξ : ℝ => Real.exp (-(Real.log 2) * |ξ|) := by
      have h4 := integrableOn_exp_mul_Ioi (a := -Real.log 2) (by simp [Real.log_pos]) 0
      have h5 : IntegrableOn (fun ξ : ℝ => Real.exp (-(Real.log 2) * |ξ|)) (Ioi 0) :=
        h4.congr_fun (fun x hx => by simp only; rw [abs_of_pos hx]) measurableSet_Ioi
      have h6 := h5.comp_neg
      simp only [abs_neg, Set.neg_Ioi, neg_zero] at h6
      rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
      exact h6.union ((integrableOn_Ici_iff_integrableOn_Ioi).2 h5)
    refine (h3.const_mul (2 ^ (k / 2))).congr (.of_forall fun ξ => ?_)
    simp only
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_def_of_pos two_pos (-|ξ|)]
    congr 2; ring
  refine h2.mono' hm (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (symb_pos hk ξ).le]
  exact symb_le_two_rpow hk ξ

/-- **Theorem 5.3(b), the symbol.** The Fourier transform of the matrix coefficient is
`σ̂(ξ) = |Γ(k/2 + iξ)|²/Γ(k)`. It is positive and integrable, and the matrix coefficient is the
Fourier transform of the density `σ̂(ξ)/2π`. So this density is the spectral measure, in the vector
`v`, of the group of dilations. -/
theorem symbol_of_matrix_coefficient {k : ℝ} (hk : 0 < k) :
    (∀ ξ : ℝ, ∫ u : ℝ, (((2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ) *
        Complex.exp (-(ξ * u) * Complex.I)
      = ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)) ∧
    (∀ ξ, 0 < symb k ξ) ∧ Integrable (symb k) ∧
    ∀ u : ℝ, (((2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ) =
      ∫ ξ : ℝ, Complex.exp (((u * ξ : ℝ) : ℂ) * Complex.I) *
        ((symb k ξ / (2 * Real.pi) : ℝ) : ℂ) := by
  refine ⟨fun ξ => integral_ptFun_exp hk ξ, symb_pos hk, integrable_symb hk, fun u => ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  set f : ℝ → ℂ := fun u => (ptFun k u : ℂ) with hf
  have hfc : Continuous f := Complex.continuous_ofReal.comp (continuous_ptFun k)
  have hfi : Integrable f := (integrable_ptFun hk).ofReal
  have hF : ∀ v, FourierTransform.fourier f v = (symb k (2 * Real.pi * v) : ℂ) := fun v => by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_ptFun_exp hk]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [smul_eq_mul, hf]
    rw [mul_comm]
    congr 2
    push_cast; ring
  have hFi : Integrable (FourierTransform.fourier f) := by
    rw [show FourierTransform.fourier f = _ from funext hF]
    exact ((integrable_symb hk).comp_mul_left' hpi).ofReal
  have h1 := hfi.fourierInv_fourier_eq hFi (v := u) hfc.continuousAt
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h1
  change f u = _
  rw [← h1]
  have h3 := Measure.integral_comp_mul_left
    (fun ξ : ℝ => Complex.exp (((u * ξ : ℝ) : ℂ) * Complex.I) * symb k ξ) (2 * Real.pi)
  rw [abs_of_pos (by positivity)] at h3
  have h4 : ∫ ξ : ℝ, Complex.exp (((u * ξ : ℝ) : ℂ) * Complex.I) *
      ((symb k ξ / (2 * Real.pi) : ℝ) : ℂ) = ((2 * Real.pi)⁻¹ : ℝ) •
        ∫ ξ : ℝ, Complex.exp (((u * ξ : ℝ) : ℂ) * Complex.I) * symb k ξ := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [Complex.real_smul]
    push_cast; ring
  rw [h4, ← h3]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [hF, smul_eq_mul]
  congr 3
  push_cast; ring

/-! ### Part (b) in the weighted Bergman space -/

section Berg

open Complex ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-- The dilation `(π_u F)(τ) = e^{ku/2} F(e^u τ)` of functions on the upper half-plane. It is the
action of the diagonal matrix with entries `e^{u/2}`, `e^{-u/2}` in weight `k`. -/
noncomputable def bergDil (k u : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  ((Real.exp (k * u / 2) : ℝ) : ℂ) * F (Real.exp u • τ)

/-- The dilations are isometries of `A²_k(ℍ)`, for every real `k`. -/
theorem bergDil_isometry {k : ℝ} {F : ℂ → ℂ} (hF : InBergman k F) (u : ℝ) :
    InBergman k (bergDil k u F) ∧ bergNormSq k (bergDil k u F) = bergNormSq k F := by
  have h0 := isOpen_upperHalfPlaneSet.measurableSet
  have hc := Real.exp_pos u
  have hmem : ∀ τ : ℂ, Real.exp u • τ ∈ upperHalfPlaneSet ↔ τ ∈ upperHalfPlaneSet := fun τ => by
    rw [mem_uhp, mem_uhp, Complex.smul_im, smul_eq_mul, mul_pos_iff_of_pos_left hc]
  have hholo : DifferentiableOn ℂ (bergDil k u F) upperHalfPlaneSet := by
    refine DifferentiableOn.const_mul (hF.holo.comp (f := fun τ : ℂ => Real.exp u • τ)
      (by fun_prop) fun τ hτ => (hmem τ).2 hτ) _
  set G : ℂ → ℝ := upperHalfPlaneSet.indicator fun τ => τ.im ^ (k - 2) • ‖F τ‖ ^ 2 with hG
  have key : ∀ τ, upperHalfPlaneSet.indicator (fun τ => τ.im ^ (k - 2) • ‖bergDil k u F τ‖ ^ 2) τ =
      Real.exp u ^ 2 * G (Real.exp u • τ) := by
    intro τ
    by_cases h : τ ∈ upperHalfPlaneSet
    · have hτ : 0 < τ.im := h
      rw [hG, indicator_of_mem h, indicator_of_mem ((hmem τ).2 h), bergDil, norm_mul, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Complex.smul_im, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, Real.mul_rpow hc.le hτ.le, ← Real.exp_mul, mul_pow, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul]
      have e : Real.exp (((2 : ℕ) : ℝ) * (k * u / 2)) =
          Real.exp (((2 : ℕ) : ℝ) * u) * Real.exp (u * (k - 2)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [e]; ring
    · rw [hG, indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hmem τ).1 h')), mul_zero]
  have hG1 : Integrable G := (integrable_indicator_iff h0).2
    ((integrable_berg k _).1
      ((memLp_two_iff_integrable_sq_norm hF.memLp.aestronglyMeasurable).1 hF.memLp))
  refine ⟨⟨hholo, (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_berg hholo.continuousOn k)).2 ?_⟩, ?_⟩
  · rw [integrable_berg, ← integrable_indicator_iff h0, show indicator _ _ = _ from funext key]
    exact ((integrable_comp_smul_iff volume G hc.ne').2 hG1).const_mul _
  · rw [bergNormSq, bergNormSq, integral_berg, integral_berg, ← integral_indicator h0,
      ← integral_indicator h0, show indicator _ _ = _ from funext key, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hc.le), Complex.finrank_real_complex,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **Theorem 5.3(b), in `A²_k(ℍ)`**, for `k > 1`: the matrix coefficient of the dilations in the
lowest weight vector `v(τ) = (τ + i)^{-k}` is `C (2cosh(u/2))^{-k}`, with the constant
`C = bergC k` of the reproducing kernel. -/
theorem matrix_coefficient_bergman {k : ℝ} (hk : 1 < k) (u : ℝ) :
    ∫ τ, conj (kerF k 1 τ) * bergDil k u (kerF k 1) τ ∂bergMeasure k =
      ((bergC k * (2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ) := by
  have hc := Real.exp_pos u
  have hc' := Real.exp_pos (-u)
  have h1 : ∀ᵐ τ ∂bergMeasure k, conj (kerF k 1 τ) * bergDil k u (kerF k 1) τ =
      ((Real.exp (-(k * u / 2)) : ℝ) : ℂ) * (conj (kerF k 1 τ) * kerF k (Real.exp (-u)) τ) := by
    filter_upwards [bergMeasure_ae_mem k] with τ hτ
    have hτ : 0 < τ.im := hτ
    have e1 : (Real.exp u • τ + (1 : ℝ) * I : ℂ) =
        ((Real.exp u : ℝ) : ℂ) * (τ + (Real.exp (-u) : ℝ) * I) := by
      rw [Complex.real_smul, mul_add, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]; simp
    have e2 : (τ + (Real.exp (-u) : ℝ) * I : ℂ) ≠ 0 := by
      refine fun h => ?_
      have h' := congrArg im h
      rw [add_im, im_ofReal_mul, I_im, mul_one, zero_im] at h'
      linarith
    rw [bergDil, kerF, kerF, kerF, e1, ofReal_mul_cpow hc e2, ← ofReal_neg, ← ofReal_cpow hc.le,
      ← Real.exp_mul]
    have e3 : ((Real.exp (k * u / 2) : ℝ) : ℂ) * ((Real.exp (u * -k) : ℝ) : ℂ) =
        ((Real.exp (-(k * u / 2)) : ℝ) : ℂ) := by
      rw [← ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [← e3]; ring
  rw [integral_congr_ae h1, integral_const_mul, integral_kerF_kerF hk one_pos hc', ← ofReal_mul]
  congr 1
  have h2 : 1 + Real.exp (-u) = Real.exp (-(u / 2)) * (2 * Real.cosh (u / 2)) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    · simp
    · congr 1; ring
  rw [h2, Real.mul_rpow (Real.exp_pos _).le (two_cosh_pos _).le, ← Real.exp_mul]
  have h3 : Real.exp (-(k * u / 2)) * Real.exp (-(u / 2) * -k) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  linear_combination (bergC k * (2 * Real.cosh (u / 2)) ^ (-k)) * h3

end Berg

/-! ### Part (d): the gap and the continuous spectrum -/

/-- **Theorem 5.3(d), the gap.** The gap `λ_1 - λ_0` of `L_k` on a session of logarithmic length `L`
is larger than `(k-1)²/4` for every `L > 0`, decreases in `L`, and tends to `(k-1)²/4` as
`L → ∞`. -/
theorem gap_limit (k : ℝ) :
    (∀ L, 0 < L → (k - 1) ^ 2 / 4 < lam k L 1 - lam k L 0) ∧
    (∀ L L', 0 < L → L < L' → lam k L' 1 - lam k L' 0 < lam k L 1 - lam k L 0) ∧
    Tendsto (fun L => lam k L 1 - lam k L 0) atTop (𝓝 ((k - 1) ^ 2 / 4)) := by
  have h0 : ∀ L, lam k L 1 - lam k L 0 = (k - 1) ^ 2 / 4 + (Real.pi / L) ^ 2 := fun L => by
    rw [lam_zero, sub_zero]
    have := lam_succ k L 0
    simpa using this
  refine ⟨fun L hL => ?_, fun L L' hL hLL' => ?_, ?_⟩
  · rw [h0]
    have : 0 < (Real.pi / L) ^ 2 := by positivity
    linarith
  · rw [h0, h0]
    have h1 : Real.pi / L' < Real.pi / L := div_lt_div_of_pos_left Real.pi_pos hL hLL'
    have h2 : 0 < Real.pi / L' := by have := hL.trans hLL'; positivity
    nlinarith
  · simp only [h0]
    have h1 : Tendsto (fun L : ℝ => Real.pi / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h1.pow 2).const_add ((k - 1) ^ 2 / 4)

/-- **Theorem 5.3(d), the exponential solutions.** `Δ_k y^s = -s(s+k-1) y^s` for complex `s`. -/
theorem laplacian_im_cpow (k : ℝ) (s : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    laplacian k (fun z => (z.im : ℂ) ^ s) τ = -(s * (s + k - 1)) * (τ.im : ℂ) ^ s := by
  have hd : ∀ (r : ℂ) (y : ℝ), 0 < y →
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ r) (r * (y : ℂ) ^ (r - 1)) y := fun r y hy => by
    have h := (hasDerivAt_id (y : ℂ)).cpow_const (c := r) (.inl (by simpa using hy))
    simpa using h.comp_ofReal
  have hf : ∀ (c r : ℂ) (z : ℂ), 0 < z.im → HasFDerivAt (fun z : ℂ => c * (z.im : ℂ) ^ r)
      ((Complex.imCLM).smulRight (c * (r * (z.im : ℂ) ^ (r - 1)))) z := fun c r z hz => by
    have h1 := ((hd r z.im hz).const_mul c).hasFDerivAt.comp z Complex.imCLM.hasFDerivAt
    refine h1.congr_fderiv ?_
    ext; simp
  have hev : ∀ᶠ z : ℂ in 𝓝 τ, 0 < z.im := (Complex.continuous_im.tendsto τ).eventually
    (eventually_gt_nhds hτ)
  have hx : dx (fun z => (z.im : ℂ) ^ s) =ᶠ[𝓝 τ] fun _ => 0 := hev.mono fun z hz => by
    have h := hf 1 s z hz
    simp only [one_mul] at h
    rw [dx, h.fderiv]; simp
  have hy : dy (fun z => (z.im : ℂ) ^ s) =ᶠ[𝓝 τ] fun z => s * (z.im : ℂ) ^ (s - 1) :=
    hev.mono fun z hz => by
      have h := hf 1 s z hz
      simp only [one_mul] at h
      rw [dy, h.fderiv]; simp
  have hxx : dx (dx fun z => (z.im : ℂ) ^ s) τ = 0 := by rw [dx, hx.fderiv_eq]; simp
  have hyy : dy (dy fun z => (z.im : ℂ) ^ s) τ = s * ((s - 1) * (τ.im : ℂ) ^ (s - 1 - 1)) := by
    rw [dy, hy.fderiv_eq, (hf s (s - 1) τ hτ).fderiv]; simp
  have h0 : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have e1 : (τ.im : ℂ) ^ (s - 1) = (τ.im : ℂ) ^ s / τ.im := by
    rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  have e2 : (τ.im : ℂ) ^ (s - 1 - 1) = (τ.im : ℂ) ^ s / τ.im / τ.im := by
    rw [Complex.cpow_sub _ _ h0, Complex.cpow_one, e1]
  rw [laplacian, hxx, hyy, hx.self_of_nhds, hy.self_of_nhds]
  simp only
  rw [e1, e2]
  field_simp
  ring

/-- **Theorem 5.3(d), the threshold.** At `s = (1-k)/2 + ir` the eigenvalue `-s(s+k-1)` of `Δ_k` on
`y^s` is `(k-1)²/4 + r²`. -/
theorem laplacian_threshold (k r : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    laplacian k (fun z => (z.im : ℂ) ^ ((1 - k) / 2 + r * Complex.I : ℂ)) τ =
      (((k - 1) ^ 2 / 4 + r ^ 2 : ℝ) : ℂ) * (τ.im : ℂ) ^ ((1 - k) / 2 + r * Complex.I : ℂ) := by
  rw [laplacian_im_cpow k _ hτ]
  congr 1
  push_cast
  linear_combination (-(r : ℂ) ^ 2) * Complex.I_sq

end ClassicalFoundations
