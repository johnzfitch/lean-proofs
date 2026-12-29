/-
"Shadow Tokens: Mathematical Proofs", Theorem 7.6(iii): the reproducing kernel spaces of `T_PT` and
`T_K` on a bounded history consist of functions that are analytic in the strip `|Im t| < π/2` in the
coordinate `t = log y`, that is on the half-plane `Re y > 0` in the coordinate `y`.

The paper identifies the space of `(y + y')^{-k}` with a weighted Bergman space. Here the Laplace
transform is used instead: `(y + y')^{-k} = Γ(k)⁻¹ ∫₀^∞ r^{k-1} e^{-yr} e^{-y'r} dr` is the inner
product of the functions `e^{-yr}` and `e^{-y'r}` in `L²(ν)`, `dν = Γ(k)⁻¹ r^{k-1} dr`. So every
element of the space is `f(y) = ∫ e^{-yr} g(r) dν(r)` with some `g ∈ L²(ν)`, and this integral is
holomorphic for `Re y > 0`. The same inner products show that the kernels are positive semidefinite,
so the spaces exist.
-/
import ShadowTokens.Mercer
import EichlerKernel.Balanced
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Extend

namespace ShadowTokens

open MeasureTheory Filter Topology Function EichlerKernel
open scoped InnerProductSpace

/-! ### Kernels that are inner products -/

section Feature

variable {a b : ℝ} {K : ℝ → ℝ → ℝ} {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {φ : Set.Icc a b → L}

lemma norm_sq_combination {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : X → E) (c : X →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ v c‖ ^ 2 =
      c.sum fun x p => c.sum fun y q => p * q * ⟪v x, v y⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, Finsupp.linearCombination_apply, Finsupp.sum_inner]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.inner_sum]
  simp only [Finsupp.sum, real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **Existence.** If `K(s, t) = ⟨φ(s), φ(t)⟩` on `[a, b]` for some map `φ` into an inner product
space, then `K` is the kernel of a reproducing kernel Hilbert space on `[a, b]`. -/
theorem exists_kernelSpace (h : ∀ s t : Set.Icc a b, ⟪φ s, φ t⟫_ℝ = K s t) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Set.Icc a b) ℝ), IsKernelSpace K a b H := by
  set M : Matrix (Set.Icc a b) (Set.Icc a b) (ℝ →L[ℝ] ℝ) :=
    Matrix.of fun s t => ContinuousLinearMap.toSpanSingleton ℝ (K s t) with hM
  have hp : M.PosSemidef := by
    rw [RKHS.posSemidef_iff_re_sum_kernel']
    constructor
    · ext s t
      have h1 : K s t = K t s := by rw [← h, ← h, real_inner_comm]
      rw [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint]
      refine ext_inner_right ℝ fun v => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp [hM, h1]
    · intro c
      have h2 := sq_nonneg ‖Finsupp.linearCombination ℝ φ c‖
      rw [norm_sq_combination] at h2
      refine h2.trans (le_of_eq ?_)
      simp only [Finsupp.sum, h, hM, Matrix.of_apply, RCLike.re_to_real]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have h1 : K x y = K y x := by rw [← h, ← h, real_inner_comm]
      simp [h1]; ring
  have : Fact M.PosSemidef := ⟨hp⟩
  refine ⟨RKHS.OfKernel M, inferInstance, inferInstance, inferInstance, inferInstance,
    fun s t => ?_⟩
  rw [RKHS.OfKernel.kernel_ofKernel, hM]
  simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc a b) ℝ]

/-- **Uniqueness.** Two reproducing kernel spaces of the same kernel are isometric, with the same
functions. -/
theorem IsKernelSpace.unique {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] [RKHS ℝ H' (Set.Icc a b) ℝ] (hH : IsKernelSpace K a b H)
    (hH' : IsKernelSpace K a b H') : ∃ e : H ≃ₗᵢ[ℝ] H', ∀ f t, e f t = f t := by
  have h : RKHS.kernel H = RKHS.kernel H' := by
    ext s t; rw [hH s t, hH' s t]
  exact ⟨RKHS.equiv h, fun f t => by rw [RKHS.coe_equiv]⟩

lemma denseRange_kfun : DenseRange (Finsupp.linearCombination ℝ (kfun H)) := by
  have h1 : (LinearMap.range (Finsupp.linearCombination ℝ (kfun H)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine eq_zero_of_apply fun t => ?_
    rw [← inner_kfun]
    refine (Submodule.mem_orthogonal _ f).1 hf _ ⟨Finsupp.single t 1, by simp⟩
  have h2 := (Submodule.orthogonal_eq_bot_iff
    (K := (LinearMap.range (Finsupp.linearCombination ℝ (kfun H))).topologicalClosure)).1 (by
      rw [Submodule.orthogonal_closure, h1])
  have h3 := Submodule.dense_iff_topologicalClosure_eq_top.2 h2
  rwa [LinearMap.coe_range] at h3

/-- If `K(s, t) = ⟨φ(s), φ(t)⟩`, every element of the reproducing kernel space of `K` has the form
`f(t) = ⟨φ(t), g⟩`, with `‖g‖ = ‖f‖`. -/
theorem IsKernelSpace.exists_feature [CompleteSpace L] (hH : IsKernelSpace K a b H)
    (h : ∀ s t : Set.Icc a b, ⟪φ s, φ t⟫_ℝ = K s t) (f : H) :
    ∃ g : L, ‖g‖ = ‖f‖ ∧ ∀ t, f t = ⟪φ t, g⟫_ℝ := by
  have hn : ∀ c, ‖Finsupp.linearCombination ℝ φ c‖ = ‖Finsupp.linearCombination ℝ (kfun H) c‖ :=
    fun c => by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [norm_sq_combination, norm_sq_combination]
      simp only [h, hH.inner_kfun_kfun]
  set V := (Finsupp.linearCombination ℝ φ).extendOfIsometry denseRange_kfun hn with hV
  refine ⟨V f, V.norm_map f, fun t => ?_⟩
  have h1 : V (kfun H t) = φ t := by
    have := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℝ φ)
      (denseRange_kfun (H := H)) hn (Finsupp.single t 1)
    simpa using this
  rw [← h1, V.inner_map_map, inner_kfun]

end Feature

/-! ### The Laplace transform -/

/-- The measure `Γ(k)⁻¹ r^{k-1} dr` on `(0, ∞)`. -/
noncomputable def lapMeasure (k : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity fun r =>
    ENNReal.ofReal ((Real.Gamma k)⁻¹ * r ^ (k - 1))

section Laplace

variable {k : ℝ}

lemma lapDensity_nonneg (hk : 0 < k) {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) :
    0 ≤ (Real.Gamma k)⁻¹ * r ^ (k - 1) :=
  mul_nonneg (inv_nonneg.2 (Real.Gamma_pos_of_pos hk).le) (Real.rpow_nonneg (le_of_lt hr) _)

lemma ae_lapMeasure (k : ℝ) : ∀ᵐ r ∂lapMeasure k, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma integral_lapMeasure (hk : 0 < k) (f : ℝ → ℝ) :
    ∫ r, f r ∂lapMeasure k = ∫ r in Set.Ioi (0 : ℝ), (Real.Gamma k)⁻¹ * r ^ (k - 1) * f r := by
  rw [lapMeasure, integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
    (.of_forall fun t => by simp)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [ENNReal.toReal_ofReal (lapDensity_nonneg hk hr), smul_eq_mul]

lemma integrable_exp_lapMeasure (hk : 0 < k) {z : ℝ} (hz : 0 < z) :
    Integrable (fun r => Real.exp (-(z * r))) (lapMeasure k) := by
  rw [lapMeasure, integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (.of_forall fun t => by simp)]
  refine ((laplace_integrable hk hz).const_mul (Real.Gamma k)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [ENNReal.toReal_ofReal (lapDensity_nonneg hk hr), smul_eq_mul, mul_assoc]

lemma integral_exp_lapMeasure (hk : 0 < k) {z : ℝ} (hz : 0 < z) :
    ∫ r, Real.exp (-(z * r)) ∂lapMeasure k = z ^ (-k) := by
  rw [integral_lapMeasure hk]
  simp_rw [mul_assoc]
  rw [integral_const_mul, laplace hk hz, inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hk).ne']

lemma memLp_exp_lapMeasure (hk : 0 < k) {z : ℝ} (hz : 0 < z) :
    MemLp (fun r => Real.exp (-(z * r))) 2 (lapMeasure k) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine (integrable_exp_lapMeasure hk (mul_pos two_pos hz)).congr (.of_forall fun r => ?_)
  simp only
  rw [sq, ← Real.exp_add]; ring_nf

/-- The function `r ↦ e^{-yr}` in `L²(ν)`, times the weight `w`. -/
noncomputable def lapFeature (hk : 0 < k) (w : ℝ) {y : ℝ} (hy : 0 < y) : Lp ℝ 2 (lapMeasure k) :=
  w • (memLp_exp_lapMeasure hk hy).toLp _

lemma inner_lapFeature (hk : 0 < k) (w w' : ℝ) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    ⟪lapFeature hk w hy, lapFeature hk w' hy'⟫_ℝ = w * (y + y') ^ (-k) * w' := by
  rw [lapFeature, lapFeature, real_inner_smul_left, real_inner_smul_right, inner_toLp,
    ← integral_exp_lapMeasure hk (add_pos hy hy')]
  simp_rw [← Real.exp_add]
  rw [show (fun r => Real.exp (-(y * r) + -(y' * r))) = fun r => Real.exp (-((y + y') * r)) from
    funext fun r => by ring_nf]
  ring

/-- The Laplace transform `∫ e^{-zr} g(r) dν(r)` of `g ∈ L²(ν)`, for complex `z`. -/
noncomputable def lap (g : Lp ℝ 2 (lapMeasure k)) (z : ℂ) : ℂ :=
  ∫ r, Complex.exp (-(z * r)) * g r ∂lapMeasure k

lemma lap_ofReal (hk : 0 < k) (w : ℝ) (g : Lp ℝ 2 (lapMeasure k)) {y : ℝ} (hy : 0 < y) :
    ((⟪lapFeature hk w hy, g⟫_ℝ : ℝ) : ℂ) = w * lap g y := by
  rw [lapFeature, real_inner_smul_left, inner_eq_integral, lap, Complex.ofReal_mul,
    ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_exp_lapMeasure hk hy).coeFn_toLp] with r hr
  rw [hr]; push_cast; rfl

/-- **The Laplace transform of `g ∈ L²(ν)` is holomorphic for `Re z > 0`.** -/
theorem differentiableOn_lap (hk : 0 < k) (g : Lp ℝ 2 (lapMeasure k)) :
    DifferentiableOn ℂ (lap g) {z | 0 < z.re} := by
  intro z hz
  have hz : 0 < z.re := hz
  set δ := z.re / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hgm := Lp.aestronglyMeasurable g
  have hcm : ∀ w : ℂ, AEStronglyMeasurable (fun r : ℝ => Complex.exp (-(w * r)) * (g r : ℂ))
      (lapMeasure k) := fun w =>
    (by fun_prop : Continuous fun r : ℝ => Complex.exp (-(w * r))).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hgm)
  have hnorm : ∀ (w : ℂ) (r : ℝ), ‖Complex.exp (-(w * r)) * (g r : ℂ)‖ =
      Real.exp (-(w.re * r)) * |g r| := fun w r => by
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]; simp
  have hint : ∀ {x : ℝ}, 0 < x → Integrable (fun r => Real.exp (-(x * r)) * |g r|)
      (lapMeasure k) := fun hx =>
    (memLp_exp_lapMeasure hk hx).integrable_mul (Lp.memLp g).abs
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := lapMeasure k)
    (F := fun (w : ℂ) (r : ℝ) => Complex.exp (-(w * r)) * (g r : ℂ))
    (F' := fun (w : ℂ) (r : ℝ) => -(r : ℂ) * (Complex.exp (-(w * r)) * (g r : ℂ)))
    (x₀ := z) (s := {w | δ < w.re}) (bound := fun r => 2 / δ * (Real.exp (-(δ / 2 * r)) * |g r|))
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      simp only [Set.mem_ofPred_eq]; rw [hδ]; linarith))
    (.of_forall hcm) ?_ ?_ ?_ ((hint (by positivity)).const_mul _) ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · rw [← integrable_norm_iff (hcm z)]
    simp_rw [hnorm]
    exact hint hz
  · exact (by fun_prop : Continuous fun r : ℝ => -(r : ℂ)).aestronglyMeasurable.mul (hcm z)
  · filter_upwards [ae_lapMeasure k] with r hr w hw
    have hw : δ < w.re := hw
    rw [norm_mul, hnorm, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le, ← mul_assoc,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 : Real.exp (-(w.re * r)) ≤ Real.exp (-(δ / 2 * r)) * Real.exp (-(δ / 2 * r)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h2 : r * Real.exp (-(δ / 2 * r)) ≤ 2 / δ := by
      have h3 := Real.add_one_le_exp (δ / 2 * r)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
        le_div_iff₀ hδ0]
      nlinarith
    calc r * Real.exp (-(w.re * r))
        ≤ r * (Real.exp (-(δ / 2 * r)) * Real.exp (-(δ / 2 * r))) := by gcongr
      _ = r * Real.exp (-(δ / 2 * r)) * Real.exp (-(δ / 2 * r)) := by ring
      _ ≤ _ := by gcongr
  · refine .of_forall fun r w _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -(w * r)) (-(r : ℂ)) w := by
      simpa using! ((hasDerivAt_id w).mul_const (r : ℂ)).neg
    exact (h1.cexp.mul_const _).congr_deriv (by ring)

end Laplace

/-! ### The kernels of the paper -/

section Kernels

variable {k a b ε Y : ℝ}

/-- The feature map of the kernel `w(x) (p(x) + p(x'))^{-k} w(x')` on `[a, b]`. -/
theorem exists_lapKernelSpace (hk : 0 < k) {p w : ℝ → ℝ} (hp : ∀ x ∈ Set.Icc a b, 0 < p x)
    {K : ℝ → ℝ → ℝ} (hK : ∀ x ∈ Set.Icc a b, ∀ x' ∈ Set.Icc a b,
      K x x' = w x * (p x + p x') ^ (-k) * w x') :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Set.Icc a b) ℝ), IsKernelSpace K a b H :=
  exists_kernelSpace (φ := fun x : Set.Icc a b => lapFeature hk (w x) (hp x x.2)) fun s t => by
    rw [inner_lapFeature, hK s s.2 t t.2]

/-- Every element `f` of the reproducing kernel space of `w(x) (p(x) + p(x'))^{-k} w(x')` is
`f(x) = w(x) G(p(x))` with `G` holomorphic on the half-plane `Re z > 0`. -/
theorem lapKernelSpace_holomorphic (hk : 0 < k) {p w : ℝ → ℝ} (hp : ∀ x ∈ Set.Icc a b, 0 < p x)
    {K : ℝ → ℝ → ℝ} (hK : ∀ x ∈ Set.Icc a b, ∀ x' ∈ Set.Icc a b,
      K x x' = w x * (p x + p x') ^ (-k) * w x') {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ]
    (hH : IsKernelSpace K a b H) (f : H) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | 0 < z.re} ∧
      ∀ x : Set.Icc a b, (f x : ℂ) = w x * G (p x) := by
  obtain ⟨g, -, hg⟩ := hH.exists_feature (L := Lp ℝ 2 (lapMeasure k))
    (φ := fun x : Set.Icc a b => lapFeature hk (w x) (hp x x.2)) (fun s t => by
      rw [inner_lapFeature, hK s s.2 t t.2]) f
  exact ⟨lap g, differentiableOn_lap hk g, fun x => by rw [hg x, lap_ofReal]⟩

lemma re_exp_pos {z : ℂ} (hz : |z.im| < Real.pi / 2) : 0 < (Complex.exp z).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hz))

/-- The reproducing kernel spaces of `T_PT` (`α = 0`) and of `T_K` (`α = 1`) in the coordinate `t`
exist, for every interval. -/
theorem exists_kernelSpace_log (hk : 0 < k) (α a b : ℝ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Set.Icc a b) ℝ), IsKernelSpace (aKer k α) a b H :=
  exists_lapKernelSpace hk (fun x _ => Real.exp_pos x) fun x _ x' _ => aKer_eq k α x x'

/-- **Theorem 7.6(iii).** Every element of the reproducing kernel space on `[a, b]` of the kernel
`e^{-αt/2} (2 cosh((t-s)/2))^{-k} e^{-αs/2}` is the restriction of a function that is holomorphic in
the strip `|Im t| < π/2`. For `α = 0` this is the space of `T_PT`, for `α = 1` the space of `T_K` in
the coordinate `t = log y`. -/
theorem kernelSpace_analytic (hk : 0 < k) (α : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ]
    (hH : IsKernelSpace (aKer k α) a b H) (f : H) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {t | |t.im| < Real.pi / 2} ∧
      ∀ t : Set.Icc a b, F (t : ℝ) = f t := by
  obtain ⟨G, hG, h⟩ := lapKernelSpace_holomorphic hk (p := Real.exp)
    (w := fun t => Real.exp ((k - α) * t / 2)) (fun x _ => Real.exp_pos x)
    (fun x _ x' _ => aKer_eq k α x x') hH f
  refine ⟨fun z => Complex.exp ((k - α) * z / 2) * G (Complex.exp z), ?_, fun t => ?_⟩
  · refine DifferentiableOn.mul (by fun_prop) ?_
    exact hG.comp Complex.differentiable_exp.differentiableOn fun z hz => re_exp_pos hz
  · rw [h t]; push_cast; rfl

/-- **Theorem 7.6(iii)** in terms of analytic functions: the extension `F` of `f` is analytic at
every point of the strip. -/
theorem kernelSpace_analyticOnNhd (hk : 0 < k) (α : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ]
    (hH : IsKernelSpace (aKer k α) a b H) (f : H) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {t | |t.im| < Real.pi / 2} ∧
      ∀ t : Set.Icc a b, F (t : ℝ) = f t := by
  obtain ⟨F, h1, h2⟩ := kernelSpace_analytic hk α hH f
  exact ⟨F, h1.analyticOnNhd (isOpen_lt (by fun_prop) continuous_const), h2⟩

/-- The reproducing kernel spaces of `T_K` and of `T_PT` on `L²([ε, Y], y^{k-2} dy)` exist. -/
theorem exists_kernelSpace_y (hk : 0 < k) (hε : 0 < ε) (Y : ℝ) :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Set.Icc ε Y) ℝ), IsKernelSpace (kerK k) ε Y H) ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Set.Icc ε Y) ℝ), IsKernelSpace (kerB k) ε Y H := by
  have hp : ∀ x ∈ Set.Icc ε Y, 0 < id x := fun x hx => hε.trans_le hx.1
  refine ⟨exists_lapKernelSpace hk (p := id) (w := fun _ => 1) hp fun x _ x' _ => by simp [kerK],
    exists_lapKernelSpace hk (p := id) (w := fun y => y ^ (1 / 2 : ℝ)) hp fun x hx x' hx' => ?_⟩
  rw [kerB, Real.mul_rpow (hε.trans_le hx.1).le (hε.trans_le hx'.1).le]; simp only [id]; ring

/-- **Theorem 7.6(iii)** in the coordinate `y`, for `T_K`: every element of the reproducing kernel
space of `(y + y')^{-k}` on `[ε, Y]` is the restriction of a function that is holomorphic on
`Re y > 0`. -/
theorem kernelSpace_K_holomorphic (hk : 0 < k) (hε : 0 < ε) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc ε Y) ℝ]
    (hH : IsKernelSpace (kerK k) ε Y H) (f : H) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {y | 0 < y.re} ∧ ∀ y : Set.Icc ε Y, F (y : ℝ) = f y := by
  obtain ⟨G, hG, h⟩ := lapKernelSpace_holomorphic hk (p := id) (w := fun _ => 1)
    (fun x hx => hε.trans_le hx.1) (fun x _ x' _ => by simp [kerK]) hH f
  exact ⟨G, hG, fun t => by rw [h t]; simp⟩

/-- **Theorem 7.6(iii)** in the coordinate `y`, for `T_PT` with the kernel
`(y y')^{1/2} (y + y')^{-k}`. The extension is `y^{1/2}` times a function holomorphic on `Re y > 0`.
-/
theorem kernelSpace_B_holomorphic (hk : 0 < k) (hε : 0 < ε) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc ε Y) ℝ]
    (hH : IsKernelSpace (kerB k) ε Y H) (f : H) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {y | 0 < y.re} ∧ ∀ y : Set.Icc ε Y, F (y : ℝ) = f y := by
  have hp : ∀ x ∈ Set.Icc ε Y, 0 < id x := fun x hx => hε.trans_le hx.1
  obtain ⟨G, hG, h⟩ := lapKernelSpace_holomorphic hk (p := id) (w := fun y => y ^ (1 / 2 : ℝ))
    hp (fun x hx x' hx' => by
      rw [kerB, Real.mul_rpow (hε.trans_le hx.1).le (hε.trans_le hx'.1).le]
      simp only [id]
      ring) hH f
  refine ⟨fun z => z ^ (1 / 2 : ℂ) * G z, ?_, fun t => ?_⟩
  · refine DifferentiableOn.mul (fun z hz => ?_) hG
    exact (differentiableAt_id.cpow_const (Or.inl hz)).differentiableWithinAt
  · rw [h t, Complex.ofReal_cpow (hε.trans_le t.2.1).le]; simp

end Kernels

end ShadowTokens
