/-
The reproducing kernel space of a continuous kernel on an interval, and the eigenfunctions of the
integral operator.

"Shadow Tokens: Mathematical Proofs" uses the formula `‖f‖²_H = ∑_n σ_n⁻¹ ⟨f, ψ_n⟩²` for the norm of
the reproducing kernel space `H` of `T_PT` and of `T_K` (Theorems 3.1(c) and 5.1(c)). This file
proves it. `H` is any reproducing kernel Hilbert space in the sense of Mathlib whose kernel is `K`
on `[a, b]`; by `RKHS.equiv` there is only one up to an isometry that keeps the functions.

The inclusion `ι : H → L²(μ)` is bounded, and `ι ι* = T` is the integral operator. So the elements
`σ_n^{-1/2} ι* ψ_n` are an orthonormal basis of `H`. Parseval's identity in this basis is the
formula, and for the kernel functions it is Mercer's expansion `K(t, s) = ∑_n σ_n ψ_n(t) ψ_n(s)`.
-/
import EichlerKernel.Filter
import Mathlib.Analysis.InnerProductSpace.Reproducing

namespace ShadowTokens

open MeasureTheory Filter Topology Function EichlerKernel
open scoped InnerProductSpace

/-- `H` is the reproducing kernel space of the real kernel `K` on `[a, b]`: a Hilbert space of
functions on `[a, b]` with `f(t) = ⟨K(·, t), f⟩`. -/
def IsKernelSpace (K : ℝ → ℝ → ℝ) (a b : ℝ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ] : Prop :=
  ∀ s t : Set.Icc a b, RKHS.kernel H s t 1 = K s t

section

variable {μ : Measure ℝ} {a b : ℝ} {K : ℝ → ℝ → ℝ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ]

/-- The kernel function `K(·, t)` as an element of `H`. -/
noncomputable def kfun (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ] (t : Set.Icc a b) : H :=
  RKHS.kerFun H t 1

lemma inner_kfun (t : Set.Icc a b) (f : H) : ⟪kfun H t, f⟫_ℝ = f t := by
  rw [kfun, RKHS.kerFun_inner]; simp

lemma IsKernelSpace.kfun_apply (hH : IsKernelSpace K a b H) (s t : Set.Icc a b) :
    kfun H t s = K s t := by rw [kfun, RKHS.kerFun_apply]; exact hH s t

lemma IsKernelSpace.inner_kfun_kfun (hH : IsKernelSpace K a b H) (s t : Set.Icc a b) :
    ⟪kfun H s, kfun H t⟫_ℝ = K s t := by rw [inner_kfun, hH.kfun_apply]

omit [CompleteSpace H] in
lemma eq_zero_of_apply {f : H} (h : ∀ t, f t = 0) : f = 0 := DFunLike.ext f 0 fun t => by simp [h]

lemma IsKernelSpace.kernel_eq (hH : IsKernelSpace K a b H) (s t : Set.Icc a b) :
    RKHS.kernel H s t = ContinuousLinearMap.toSpanSingleton ℝ (K s t) := by
  ext
  rw [hH s t]; simp

/-- The elements of `H` are continuous if the kernel is. -/
theorem IsKernelSpace.continuous (hH : IsKernelSpace K a b H)
    (hK : ContinuousOn (uncurry K) (Set.Icc a b ×ˢ Set.Icc a b)) (f : H) : Continuous f := by
  refine RKHS.continuous_of_continuous_kernel ?_ f
  simp_rw [hH.kernel_eq]
  have h1 : Continuous fun p : Set.Icc a b × Set.Icc a b => K p.1 p.2 :=
    hK.comp_continuous (f := fun p : Set.Icc a b × Set.Icc a b => ((p.1 : ℝ), (p.2 : ℝ)))
      (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
  exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp h1

lemma IsKernelSpace.norm_apply_le (hH : IsKernelSpace K a b H) (f : H) (t : Set.Icc a b) :
    |f t| ≤ √|K t t| * ‖f‖ := by
  have h := RKHS.norm_apply_le f t
  rw [hH.kernel_eq, ContinuousLinearMap.norm_toSpanSingleton] at h
  simpa [mul_comm] using h

variable (hμ : IntervalMeasure μ a b) (hK : ContinuousOn (uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
  (hH : IsKernelSpace K a b H)

include hμ hK hH

lemma exists_bound_inclusion : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : H) (s : ℝ),
    ‖Set.IccExtend hμ.lt.le f s‖ ≤ C * ‖f‖ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  refine ⟨√M, Real.sqrt_nonneg _, fun f s => ?_⟩
  refine (hH.norm_apply_le f _).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
    (norm_nonneg _))
  set t := Set.projIcc a b hμ.lt.le s
  exact hM (t, t) ⟨t.2, t.2⟩

lemma memLp_inclusion (f : H) : MemLp (Set.IccExtend hμ.lt.le f) 2 μ := by
  have := hμ.finite
  obtain ⟨C, -, hC⟩ := exists_bound_inclusion hμ hK hH
  exact MemLp.of_bound (hH.continuous hK f).Icc_extend'.aestronglyMeasurable _
    (.of_forall fun s => hC f s)

/-- The inclusion of `H` in `L²(μ)`. -/
noncomputable def inclusion : H →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => (memLp_inclusion hμ hK hH f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun s => by simp [Set.IccExtend])
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun s => by simp [Set.IccExtend]) } (by
    have := hμ.finite
    obtain ⟨C, hC0, hC⟩ := exists_bound_inclusion hμ hK hH
    refine ⟨_, fun f => (Lp.norm_le_of_ae_bound (C := C * ‖f‖) (by positivity) ?_).trans
      (le_of_eq (mul_assoc _ _ _).symm)⟩
    filter_upwards [(memLp_inclusion hμ hK hH f).coeFn_toLp] with s hs
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hs]; exact hC f s)

lemma inclusion_ae_extend (f : H) : inclusion hμ hK hH f =ᵐ[μ] Set.IccExtend hμ.lt.le f :=
  (memLp_inclusion hμ hK hH f).coeFn_toLp

/-- The inclusion does not change the function: `ι f = f` almost everywhere on `[a, b]`. -/
theorem inclusion_ae (f : H) :
    ∀ᵐ s ∂μ, ∀ hs : s ∈ Set.Icc a b, inclusion hμ hK hH f s = f ⟨s, hs⟩ := by
  filter_upwards [inclusion_ae_extend hμ hK hH f] with s h1 hs
  rw [h1, Set.IccExtend_of_mem _ _ hs]

/-- The inclusion is injective, because the elements of `H` are continuous. -/
theorem inclusion_injective : Injective (inclusion hμ hK hH) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine eq_zero_of_apply fun t => ?_
  have h1 := inclusion_ae_extend hμ hK hH f
  rw [hf] at h1
  have h2 := hμ.eq_zero_of_ae (hH.continuous hK f).Icc_extend'.continuousOn (by
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 μ] with s h3 h4
    rw [← h3, h4]; rfl) t t.2
  rwa [Set.IccExtend_of_mem _ _ t.2] at h2

/-- `(ι* u)(t) = ∫ K(t, s) u(s) dμ(s)` for every `t ∈ [a, b]`. -/
theorem adjoint_inclusion_apply (u : Lp ℝ 2 μ) (t : Set.Icc a b)
    (hs : ∀ s ∈ Set.Icc a b, K s t = K t s) :
    (inclusion hμ hK hH).adjoint u t = ∫ s, K t s * u s ∂μ := by
  rw [← inner_kfun, ContinuousLinearMap.adjoint_inner_right, inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [inclusion_ae hμ hK hH (kfun H t), hμ.ae_mem] with s h1 h2
  rw [h1 h2, hH.kfun_apply, hs s h2]

/-- `ι ι* = T`, the integral operator with the kernel `K`. -/
theorem inclusion_adjoint [SFinite μ] (hq : SqKer μ K)
    (hs : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, K s t = K t s) (u : Lp ℝ 2 μ) :
    inclusion hμ hK hH ((inclusion hμ hK hH).adjoint u) = intOp μ K u := by
  refine Lp.ext ?_
  filter_upwards [inclusion_ae hμ hK hH ((inclusion hμ hK hH).adjoint u), intOp_ae hq u, hμ.ae_mem]
    with t h1 h2 h3
  rw [h1 h3, h2, adjoint_inclusion_apply hμ hK hH u ⟨t, h3⟩ (hs t h3)]

variable [SFinite μ] (hq : SqKer μ K)
  (hs : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, K s t = K t s) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ}
  (he : EigenSeq (intOp μ K) σ ψ) (hi : ∀ u, intOp μ K u = 0 → u = 0)

omit hμ hK hH [SFinite μ] in
/-- The element `σ_n^{-1/2} ι* ψ_n` of `H`, which is the function `σ_n^{1/2} ψ_n`. -/
noncomputable def hmode (ι : H →L[ℝ] Lp ℝ 2 μ) (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 μ) (n : ℕ) : H :=
  (√(σ n))⁻¹ • ι.adjoint (ψ n)

omit hμ hK hH [SFinite μ] in
lemma inner_hmode (ι : H →L[ℝ] Lp ℝ 2 μ) (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 μ) (n : ℕ) (f : H) :
    ⟪hmode ι σ ψ n, f⟫_ℝ = (√(σ n))⁻¹ * ⟪ψ n, ι f⟫_ℝ := by
  rw [hmode, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

include hq hs he in
lemma orthonormal_hmode : Orthonormal ℝ (hmode (inclusion hμ hK hH) σ ψ) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_hmode, hmode, map_smul, inclusion_adjoint hμ hK hH hq hs, he.eig,
    real_inner_smul_right, real_inner_smul_right, he.inner_eq]
  split_ifs with h
  · subst h
    have h1 := he.pos m
    have h2 := Real.mul_self_sqrt h1.le
    have h3 := (Real.sqrt_pos.2 h1).ne'
    field_simp
    rw [sq, h2]
  · simp

include hi he in
lemma span_hmode (hc : IsCompactOperator (intOp μ K)) :
    (Submodule.span ℝ (Set.range (hmode (inclusion hμ hK hH) σ ψ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  refine inclusion_injective hμ hK hH ?_
  rw [map_zero]
  refine he.eq_zero hc hi fun n => ?_
  have h1 := (Submodule.mem_orthogonal _ f).1 hf _ (Submodule.subset_span ⟨n, rfl⟩)
  rw [inner_hmode] at h1
  exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (Real.sqrt_pos.2 (he.pos n)).ne')

/-- The functions `σ_n^{1/2} ψ_n` are an orthonormal basis of `H`. -/
noncomputable def hbasis : HilbertBasis ℕ ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hmode hμ hK hH hq hs he)
    (span_hmode hμ hK hH he hi (intOp_isCompact hq))

lemma hbasis_apply (n : ℕ) :
    hbasis hμ hK hH hq hs he hi n = hmode (inclusion hμ hK hH) σ ψ n := by
  rw [hbasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

include hq hs he hi

/-- **The norm of the reproducing kernel space in the eigenbasis**: for `f ∈ H`,
`‖f‖²_H = ∑_n σ_n⁻¹ ⟨f, ψ_n⟩²`, with the inner products of `L²(μ)`. -/
theorem kernelSpace_norm_sq (f : H) :
    HasSum (fun n => ⟪ψ n, inclusion hμ hK hH f⟫_ℝ ^ 2 / σ n) (‖f‖ ^ 2) := by
  have h := (hbasis hμ hK hH hq hs he hi).hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun n => ?_
  have h1 := Real.sq_sqrt (he.pos n).le
  rw [hbasis_apply, real_inner_comm _ f, inner_hmode, ← sq, mul_pow, inv_pow, h1, div_eq_inv_mul]

/-- **Every `g ∈ L²(μ)` with `∑_n σ_n⁻¹ ⟨g, ψ_n⟩² < ∞` is an element of `H`**: there is exactly one
`f ∈ H` that agrees with `g` almost everywhere, and `‖f‖²_H` is this sum. -/
theorem exists_mem_kernelSpace {g : Lp ℝ 2 μ} (hg : Summable fun n => ⟪ψ n, g⟫_ℝ ^ 2 / σ n) :
    ∃! f : H, inclusion hμ hK hH f = g := by
  set c : ℕ → ℝ := fun n => (√(σ n))⁻¹ * ⟪ψ n, g⟫_ℝ with hc
  have hc2 : Memℓp c 2 := by
    refine memℓp_gen ?_
    refine hg.congr fun n => ?_
    have h1 := Real.sq_sqrt (he.pos n).le
    simp only [hc, ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
    rw [mul_pow, inv_pow, h1, div_eq_inv_mul]
  set B := hbasis hμ hK hH hq hs he hi with hB
  refine ⟨B.repr.symm ⟨c, hc2⟩, ?_, fun f' hf' => inclusion_injective hμ hK hH ?_⟩
  · refine sub_eq_zero.1 (he.eq_zero (intOp_isCompact hq) hi fun n => ?_)
    rw [inner_sub_right, sub_eq_zero]
    have h1 : ⟪B n, B.repr.symm ⟨c, hc2⟩⟫_ℝ = c n := by
      rw [← B.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hB, hbasis_apply, inner_hmode] at h1
    exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.2 (he.pos n)).ne') h1
  · rw [hf', eq_comm]
    refine sub_eq_zero.1 (he.eq_zero (intOp_isCompact hq) hi fun n => ?_)
    rw [inner_sub_right, sub_eq_zero]
    have h1 : ⟪B n, B.repr.symm ⟨c, hc2⟩⟫_ℝ = c n := by
      rw [← B.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hB, hbasis_apply, inner_hmode] at h1
    exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.2 (he.pos n)).ne') h1

/-- **Mercer's expansion** `K(t, s) = ∑_n σ_n ψ_n(t) ψ_n(s)` for all `t, s ∈ [a, b]`, where `ψ_n(t)`
is the continuous representative `σ_n⁻¹ ∫ K(t, s) ψ_n(s) dμ(s)`. It is proved from the existence of
`H`. -/
theorem mercer {t s : ℝ} (ht : t ∈ Set.Icc a b) (hs' : s ∈ Set.Icc a b) :
    HasSum (fun n => σ n * (efun μ K (σ n) (ψ n) t * efun μ K (σ n) (ψ n) s)) (K t s) := by
  have h := (hbasis hμ hK hH hq hs he hi).hasSum_inner_mul_inner (kfun H ⟨t, ht⟩) (kfun H ⟨s, hs'⟩)
  rw [hH.inner_kfun_kfun] at h
  refine h.congr_fun fun n => ?_
  have h1 := Real.sq_sqrt (he.pos n).le
  have h2 : ∀ {x : ℝ} (hx : x ∈ Set.Icc a b), hmode (inclusion hμ hK hH) σ ψ n ⟨x, hx⟩ =
      √(σ n) * efun μ K (σ n) (ψ n) x := fun {x} hx => by
    rw [hmode, RKHS.coe_smul, Pi.smul_apply, adjoint_inclusion_apply hμ hK hH _ _ (hs x hx), efun,
      smul_eq_mul, ← mul_assoc]
    congr 1
    have h3 := (Real.sqrt_pos.2 (he.pos n)).ne'
    have h4 := (he.pos n).ne'
    field_simp
    rw [h1]
  rw [hbasis_apply, inner_kfun, real_inner_comm, inner_kfun, h2 ht, h2 hs']
  linear_combination (-(efun μ K (σ n) (ψ n) t * efun μ K (σ n) (ψ n) s)) * h1

end

end ShadowTokens
