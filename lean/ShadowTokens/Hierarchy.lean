/-
"Shadow Tokens: Mathematical Proofs": Theorem 3.1(c), Theorem 4.1, Remark 4.2, the second half of
Theorem 5.1(c), Remark 5.2 and the text after Theorem 6.1. These are the statements about the modes
`ψ_n` of the kernel operators `T_PT` and `T_K` on a bounded history.

The spectral theory of the two operators is in the library `EichlerKernel`. This file adds functions
with values in `ℝ^d` and the reproducing kernel space `H`, which is the space of Mathlib here and
not a name for the sum `∑ σ_n⁻¹ ⟨f, ψ_n⟩²`; that the sum is the norm of `H` is `kernelSpace_norm_sq`
in `Mercer.lean`.

`opB k ε Y` is `T_PT` on `L²([ε, Y], y^{k-2} dy)`, with the kernel `(y y')^{1/2} (y + y')^{-k}`, and
`opK k ε Y` is `T_K`, with the kernel `(y + y')^{-k}`. `EigenSeq T σ ψ` says that `σ` and `ψ` are a
complete list of eigenvalues and orthonormal eigenfunctions, in decreasing order. Such lists exist
(`exists_eigenSeq_psiY`, `exists_eigenSeq_opK`), and the `σ_n` do not depend on the choice.
-/
import EichlerKernel.Truncation
import ShadowTokens.Mercer
import ShadowTokens.Accumulate

namespace ShadowTokens

open MeasureTheory Filter Topology Function EichlerKernel
open scoped InnerProductSpace

/-! ### Functions with values in `ℝ^d` -/

section Vector

variable {μ : Measure ℝ} {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}

/-- The component `g_i` of a square integrable function with values in `ℝ^d`. -/
noncomputable def component (hg : MemLp g 2 μ) (i : Fin d) : Lp ℝ 2 μ :=
  (memLp_piLp_iff.1 hg i).toLp _

lemma component_ae (hg : MemLp g 2 μ) (i : Fin d) : component hg i =ᵐ[μ] fun y => g y i :=
  MemLp.coeFn_toLp _

/-- The coefficient `c_n = ⟨g, ψ_n⟩ = ∫ ψ_n g dμ ∈ ℝ^d`. -/
noncomputable def modeCoeff (ψ : ℕ → Lp ℝ 2 μ) (g : ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    EuclideanSpace ℝ (Fin d) := ∫ y, ψ n y • g y ∂μ

/-- The truncation `g^(r) = ∑_{n<r} c_n ψ_n`. -/
noncomputable def modeTrunc (ψ : ℕ → Lp ℝ 2 μ) (g : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℕ) (y : ℝ) :
    EuclideanSpace ℝ (Fin d) := ∑ n ∈ Finset.range r, ψ n y • modeCoeff ψ g n

lemma integrable_smul_mode (hg : MemLp g 2 μ) (u : Lp ℝ 2 μ) : Integrable (fun y => u y • g y) μ :=
  memLp_one_iff_integrable.1 ((Lp.memLp u).smul hg)

lemma modeCoeff_apply (ψ : ℕ → Lp ℝ 2 μ) (hg : MemLp g 2 μ) (n : ℕ) (i : Fin d) :
    modeCoeff ψ g n i = ⟪ψ n, component hg i⟫_ℝ := by
  rw [modeCoeff, RecencyOperator.IsL2Basis.integral_apply (integrable_smul_mode hg (ψ n)),
    inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [component_ae hg i] with y hy
  rw [hy]; rfl

lemma norm_modeCoeff_sq (ψ : ℕ → Lp ℝ 2 μ) (hg : MemLp g 2 μ) (n : ℕ) :
    ‖modeCoeff ψ g n‖ ^ 2 = ∑ i, ⟪ψ n, component hg i⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [modeCoeff_apply ψ hg]

/-- `∫ ‖g‖² dμ` is the sum of the squared norms of the components. -/
lemma integral_norm_sq (hg : MemLp g 2 μ) :
    ∫ y, ‖g y‖ ^ 2 ∂μ = ∑ i, ‖component hg i‖ ^ 2 := by
  rw [RecencyOperator.IsL2Basis.integral_norm_sq hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [component_ae hg i] with y hy
  rw [hy, sq]

lemma memLp_modeTrunc (ψ : ℕ → Lp ℝ 2 μ) (g : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    MemLp (modeTrunc ψ g r) 2 μ := by
  refine memLp_finsetSum _ fun n _ => ?_
  rw [memLp_piLp_iff]
  exact fun i => by simpa [mul_comm] using (Lp.memLp (ψ n)).const_mul (modeCoeff ψ g n i)

/-- The components of the truncation are the truncations of the components. -/
lemma component_modeTrunc (ψ : ℕ → Lp ℝ 2 μ) (hg : MemLp g 2 μ) (r : ℕ) (i : Fin d) :
    component (memLp_modeTrunc ψ g r) i = trunc ψ r (component hg i) := by
  refine Lp.ext ?_
  have h1 : ∀ s : Finset ℕ, (∑ n ∈ s, ⟪ψ n, component hg i⟫_ℝ • ψ n : Lp ℝ 2 μ) =ᵐ[μ]
      fun y => ∑ n ∈ s, ψ n y * modeCoeff ψ g n i := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using! Lp.coeFn_zero ℝ 2 μ
    | insert n s hn ih =>
      rw [Finset.sum_insert hn]
      filter_upwards [ih, Lp.coeFn_add (⟪ψ n, component hg i⟫_ℝ • ψ n)
        (∑ n ∈ s, ⟪ψ n, component hg i⟫_ℝ • ψ n), Lp.coeFn_smul ⟪ψ n, component hg i⟫_ℝ (ψ n)]
        with y h2 h3 h4
      rw [h3, Pi.add_apply, h2, h4, Finset.sum_insert hn, modeCoeff_apply ψ hg, Pi.smul_apply,
        smul_eq_mul, mul_comm]
  filter_upwards [component_ae (memLp_modeTrunc ψ g r) i, h1 (Finset.range r)] with y h2 h3
  rw [h2, trunc, h3]
  simp [modeTrunc, WithLp.ofLp_sum, Finset.sum_apply]

/-- **Parseval's identity for the truncation in the basis `ψ_n`**:
`‖g - g^(r)‖² = ∑_{n ≥ r} ‖⟨g, ψ_n⟩‖²`. -/
theorem modeTrunc_parseval {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ}
    (he : EigenSeq T σ ψ) (hc : IsCompactOperator T) (hi : ∀ u, T u = 0 → u = 0)
    (hg : MemLp g 2 μ) (r : ℕ) :
    HasSum (fun n => ‖modeCoeff ψ g (n + r)‖ ^ 2) (∫ y, ‖g y - modeTrunc ψ g r y‖ ^ 2 ∂μ) := by
  have hm := hg.sub (memLp_modeTrunc ψ g r)
  have h1 : ∀ i, component hm i = component hg i - trunc ψ r (component hg i) := fun i => by
    rw [← component_modeTrunc ψ hg]
    exact MemLp.toLp_sub _ _
  have h2 := integral_norm_sq hm
  simp only [Pi.sub_apply, h1] at h2
  rw [h2]
  simp_rw [norm_modeCoeff_sq ψ hg]
  refine hasSum_sum fun i _ => ?_
  rw [he.norm_sub_trunc_sq hc hi]
  exact ((summable_nat_add_iff r).2 (he.hasSum_inner_sq hc hi (component hg i)).summable).hasSum

/-- The weighted combination `ĝ = ∑_j w_j g_j` of session shadows. -/
noncomputable def combination {N : ℕ} (w : Fin N → ℝ) (g : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (y : ℝ) : EuclideanSpace ℝ (Fin d) := ∑ j, w j • g j y

lemma memLp_combination {N : ℕ} (w : Fin N → ℝ) {g : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ j, MemLp (g j) 2 μ) : MemLp (combination w g) 2 μ :=
  memLp_finsetSum _ fun j _ => (hg j).const_smul (w j)

lemma modeCoeff_combination (ψ : ℕ → Lp ℝ 2 μ) {N : ℕ} (w : Fin N → ℝ)
    {g : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hg : ∀ j, MemLp (g j) 2 μ) (n : ℕ) :
    modeCoeff ψ (combination w g) n = ∑ j, w j • modeCoeff ψ (g j) n := by
  have h1 : ∀ y, ψ n y • combination w g y = ∑ j, w j • (ψ n y • g j y) := fun y => by
    rw [combination, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin N)), Integrable (fun y => w j • (ψ n y • g j y)) μ :=
    fun j _ => (integrable_smul_mode (hg j) (ψ n)).smul (w j)
  simp_rw [modeCoeff, h1]
  rw [integral_finsetSum _ h2]
  exact Finset.sum_congr rfl fun j _ => integral_smul _ _

/-- The Tikhonov reconstruction `g_λ = T (T + λ)⁻¹ g`, component by component. -/
noncomputable def tikhonov (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (lam : ℝ) (hg : MemLp g 2 μ)
    (i : Fin d) : Lp ℝ 2 μ := filterOp T lam (component hg i)

end Vector

/-- The step shadow is square integrable. -/
lemma memLp_stepShadow {k ε Y : ℝ} {d N : ℕ} (hε : 0 < ε) (hY : ε < Y) (y : ℕ → ℝ)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) : MemLp (stepShadow y h) 2 (measK k ε Y) := by
  have := (intervalMeasure_measK k hε hY).finite
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin N)), MemLp
      (fun z => (Set.Ico (y j) (y (j + 1))).indicator (fun _ => h j) z) 2 (measK k ε Y) :=
    fun j _ => (memLp_const (h j)).indicator measurableSet_Ico.nullMeasurableSet
  exact memLp_finsetSum _ h1

/-! ### The reproducing kernel space, for a general kernel -/

section General

variable {μ : Measure ℝ} {a b : ℝ} {K : ℝ → ℝ → ℝ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ]
  (hμ : IntervalMeasure μ a b) (hK : ContinuousOn (uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
  (hH : IsKernelSpace K a b H) [SFinite μ] (hq : SqKer μ K) (hs : ∀ t s, K t s = K s t)
  {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ} (he : EigenSeq (intOp μ K) σ ψ)
  (hi : ∀ u, intOp μ K u = 0 → u = 0) {d : ℕ}

include hμ hK hH hq hs he hi

/-- The reconstruction `T (T + λ)⁻¹ g` lies in `H`, with the squared norm
`∑_n σ_n / (σ_n + λ)² ‖c_n‖² ≤ ‖g‖² / 4λ`. -/
theorem tikhonov_mem_kernelSpace {lam : ℝ} (hl : 0 < lam) {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 μ) :
    ∃ f : Fin d → H, (∀ i, inclusion hμ hK hH (f i) = tikhonov (intOp μ K) lam hg i) ∧
      HasSum (fun n => σ n / (σ n + lam) ^ 2 * ‖modeCoeff ψ g n‖ ^ 2) (∑ i, ‖f i‖ ^ 2) ∧
      ∑ i, ‖f i‖ ^ 2 ≤ (∫ y, ‖g y‖ ^ 2 ∂μ) / (4 * lam) := by
  have hc := intOp_isCompact hq
  have hsy := intOp_isSymmetric hq hs
  have h1 := fun i => he.regular hc hsy hi hl (component hg i)
  have h2 := fun i => (exists_mem_kernelSpace hμ hK hH hq (fun t _ s _ => hs s t) he hi
    (h1 i).2.1).exists
  choose f hf using h2
  have h3 : ∀ i, HasSum (fun n => σ n / (σ n + lam) ^ 2 * ⟪ψ n, component hg i⟫_ℝ ^ 2)
      (‖f i‖ ^ 2) := fun i => by
    have h4 := kernelSpace_norm_sq hμ hK hH hq (fun t _ s _ => hs s t) he hi (f i)
    rw [hf i] at h4
    exact h4.congr_fun fun n => ((h1 i).1 n).symm
  refine ⟨f, hf, ?_, ?_⟩
  · simp_rw [norm_modeCoeff_sq ψ hg, Finset.mul_sum]
    exact hasSum_sum fun i _ => h3 i
  · rw [integral_norm_sq hg, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← (h3 i).tsum_eq, ← tsum_congr (h1 i).1]
    exact (h1 i).2.2

/-- For `g` with components in `H`, the truncation in the basis `ψ_n` leaves
`‖g - g^(r)‖² = ∑_{n ≥ r} ‖⟨g, ψ_n⟩‖² ≤ σ_r ‖g‖²_H`. -/
theorem tail_le_of_mem_kernelSpace (f : Fin d → H) {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ y (hy : y ∈ Set.Icc a b) i, g y i = f i ⟨y, hy⟩) (r : ℕ) :
    HasSum (fun n => ‖modeCoeff ψ g (n + r)‖ ^ 2) (∫ y, ‖g y - modeTrunc ψ g r y‖ ^ 2 ∂μ) ∧
      ∑' n, ‖modeCoeff ψ g (n + r)‖ ^ 2 ≤ σ r * ∑ i, ‖f i‖ ^ 2 := by
  have hc := intOp_isCompact hq
  have h0 : ∀ i, (fun y => g y i) =ᵐ[μ] inclusion hμ hK hH (f i) := fun i => by
    filter_upwards [inclusion_ae hμ hK hH (f i), hμ.ae_mem] with y h1 h2
    rw [h1 h2, hf y h2]
  have hg : MemLp g 2 μ := memLp_piLp_iff.2 fun i => (Lp.memLp _).ae_eq (h0 i).symm
  have hcomp : ∀ i, component hg i = inclusion hμ hK hH (f i) := fun i =>
    Lp.ext ((component_ae hg i).trans (h0 i))
  have h1 := fun i => kernelSpace_norm_sq hμ hK hH hq (fun t _ s _ => hs s t) he hi (f i)
  have h2 := fun i => he.tail_le (h1 i).summable r
  refine ⟨modeTrunc_parseval he hc hi hg r, ?_⟩
  simp_rw [norm_modeCoeff_sq ψ hg, hcomp]
  rw [Summable.tsum_finsetSum fun i _ => (h2 i).1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← (h1 i).tsum_eq]
  exact (h2 i).2

omit hμ hK hH hi in
/-- The reconstruction multiplies the mode `n` by `F_n = σ_n / (σ_n + λ)`, whatever the weights of
the combination are. -/
theorem tikhonov_mode {lam : ℝ} (hl : 0 < lam)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 μ) (n : ℕ) (i : Fin d) :
    ⟪ψ n, tikhonov (intOp μ K) lam hg i⟫_ℝ = fid (σ n) lam * modeCoeff ψ g n i := by
  rw [tikhonov, he.inner_filterOp (intOp_isCompact hq) (intOp_isSymmetric hq hs) hl,
    modeCoeff_apply ψ hg]

end General

/-! ### The kernels of `T_PT` and `T_K` -/

section Kernels

variable {k ε Y : ℝ}

lemma kerB_symm (k y y' : ℝ) : kerB k y y' = kerB k y' y := by
  rw [kerB, kerB, mul_comm y, add_comm y]

lemma kerK_symm (k y y' : ℝ) : kerK k y y' = kerK k y' y := by rw [kerK, kerK, add_comm]

lemma continuousOn_kerB (k : ℝ) (hε : 0 < ε) :
    ContinuousOn (uncurry (kerB k)) (Set.Icc ε Y ×ˢ Set.Icc ε Y) := by
  unfold uncurry kerB
  refine ContinuousOn.mul ?_ ?_
  · exact ContinuousOn.rpow_const (by fun_prop) fun p _ => .inr (by norm_num)
  · refine ContinuousOn.rpow_const (by fun_prop) fun p hp => .inl ?_
    have h1 := hp.1.1
    have h2 := hp.2.1
    exact (by linarith : 0 < p.1 + p.2).ne'

lemma continuousOn_kerK (k : ℝ) (hε : 0 < ε) :
    ContinuousOn (uncurry (kerK k)) (Set.Icc ε Y ×ˢ Set.Icc ε Y) := by
  unfold uncurry kerK
  refine ContinuousOn.rpow_const (by fun_prop) fun p hp => .inl ?_
  have h1 := hp.1.1
  have h2 := hp.2.1
  exact (by linarith : 0 < p.1 + p.2).ne'

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc ε Y) ℝ] {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (measK k ε Y)}

/-- For the eigenfunctions `psiY` of `T_PT` the coefficient `modeCoeff` is the integral
`∫_ε^Y ψ_n(y) g(y) y^{k-2} dy` of Theorem 2.1. -/
lemma modeCoeff_eq_coeff (hε : 0 < ε) (hY : ε < Y)
    (hψ : ∀ n, ψ n =ᵐ[measK k ε Y] psiY k ε Y n) (g : ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    modeCoeff ψ g n = coeff k ε Y (psiY k ε Y n) g := by
  rw [modeCoeff, coeff, integral_congr_ae (g := fun y => psiY k ε Y n y • g y) (by
    filter_upwards [hψ n] with y hy
    rw [hy]), measK_eq_muP, RecencyOperator.integral_muP_vec hε hY]
  simp_rw [smul_smul, mul_comm]

/-- **Theorem 3.1(c) (regularity of the reconstruction).** Let `H` be the reproducing kernel space
of `T_PT` on `[ε, Y]`. For every `g ∈ L²([ε, Y], μ_k; ℝ^d)` the Tikhonov reconstruction
`g_λ = T_PT (T_PT + λ)⁻¹ g` lies in `H`, and `‖g_λ‖²_H = ∑_n σ_n / (σ_n + λ)² ‖c_n‖² ≤ ‖g‖² / 4λ`
with `c_n = ⟨g, ψ_n⟩`. For values in `ℝ^d` the norm of `H` is the sum over the components `f_i`. -/
theorem petersson_regularity (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hH : IsKernelSpace (kerB k) ε Y H) (he : EigenSeq (opB k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 (measK k ε Y)) :
    ∃ f : Fin d → H,
      (∀ i, ∀ᵐ y ∂(measK k ε Y), ∀ hy : y ∈ Set.Icc ε Y,
        f i ⟨y, hy⟩ = tikhonov (opB k ε Y) lam hg i y) ∧
      HasSum (fun n => σ n / (σ n + lam) ^ 2 * ‖modeCoeff ψ g n‖ ^ 2) (∑ i, ‖f i‖ ^ 2) ∧
      ∑ i, ‖f i‖ ^ 2 ≤ (∫ y in ε..Y, ‖g y‖ ^ 2 * y ^ (k - 2)) / (4 * lam) := by
  have hμ := intervalMeasure_measK k hε hY
  obtain ⟨-, -, hp⟩ := opB_compact hk hε hY
  obtain ⟨f, h1, h2, h3⟩ := tikhonov_mem_kernelSpace hμ (continuousOn_kerB k hε) hH
    (sqKer_kerB hk.le hε hY) (kerB_symm k) he (eq_zero_of_form_pos hp) hl hg
  rw [integral_measK hY hε] at h3
  refine ⟨f, fun i => ?_, h2, h3⟩
  filter_upwards [inclusion_ae hμ (continuousOn_kerB k hε) hH (f i)] with y hy hy'
  rw [← hy hy', h1 i]; rfl

/-- **Theorem 3.1(c)** for the weighted combination `∑_j w_j g_j` of step shadows. -/
theorem petersson_regularity_combination (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hH : IsKernelSpace (kerB k) ε Y H) (he : EigenSeq (opB k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam)
    {N : ℕ} {M : Fin N → ℕ} (w : Fin N → ℝ) (y : Fin N → ℕ → ℝ)
    (h : ∀ j, Fin (M j) → EuclideanSpace ℝ (Fin d)) :
    ∃ f : Fin d → H,
      (∀ i, ∀ᵐ z ∂(measK k ε Y), ∀ hz : z ∈ Set.Icc ε Y, f i ⟨z, hz⟩ =
        tikhonov (opB k ε Y) lam
          (memLp_combination w fun j => memLp_stepShadow hε hY (y j) (h j)) i z) ∧
      HasSum (fun n => σ n / (σ n + lam) ^ 2 *
        ‖∑ j, w j • modeCoeff ψ (stepShadow (y j) (h j)) n‖ ^ 2) (∑ i, ‖f i‖ ^ 2) ∧
      ∑ i, ‖f i‖ ^ 2 ≤ (∫ z in ε..Y,
        ‖combination w (fun j => stepShadow (y j) (h j)) z‖ ^ 2 * z ^ (k - 2)) / (4 * lam) := by
  have hm := fun j => memLp_stepShadow (k := k) hε hY (y j) (h j)
  obtain ⟨f, h1, h2, h3⟩ := petersson_regularity hk hε hY hH he hl (memLp_combination w hm)
  simp_rw [modeCoeff_combination ψ w hm] at h2
  exact ⟨f, h1, h2, h3⟩

/-- **The end of the proof of Theorem 3.1(c)**, "the regularization is needed": a step shadow with a
jump is not in the reproducing kernel space `H` of a continuous kernel, in particular not in the
space of `T_PT` or `T_K`. If two consecutive intervals are nonempty and carry different vectors, no
element of `H` agrees almost everywhere with the component `l` of the shadow in which they
differ. -/
theorem stepShadow_not_mem_kernelSpace {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (uncurry K) (Set.Icc ε Y ×ˢ Set.Icc ε Y)) (hH : IsKernelSpace K ε Y H)
    {N : ℕ} {y : ℕ → ℝ} (hy : IsPartition ε Y N y) (h : Fin N → EuclideanSpace ℝ (Fin d))
    {i j : Fin N} (hij : (j : ℕ) = i + 1) (h1 : y i < y (i + 1)) (h2 : y (i + 1) < y (i + 2))
    (hne : h i ≠ h j) :
    ∃ l, ¬ ∃ f : H, ∀ᵐ z ∂volume.restrict (Set.Ioc ε Y), ∀ hz : z ∈ Set.Icc ε Y,
      f ⟨z, hz⟩ = stepShadow y h z l := by
  obtain ⟨l, hl⟩ : ∃ l, h i l ≠ h j l := by
    by_contra! hc
    exact hne (PiLp.ext hc)
  refine ⟨l, fun ⟨f, hf⟩ => hl ?_⟩
  have hY : ε ≤ Y := (hy.mem i).1.trans ((hy.mem i).2.1.trans (hy.mem i).2.2)
  have hF : Continuous (Set.IccExtend hY f) := (hH.continuous hK f).Icc_extend'
  have hj := hy.mem j
  rw [hij] at hj
  have key : ∀ {s t c : ℝ}, ε ≤ s → s < t → t ≤ Y → (∀ z ∈ Set.Ioo s t, stepShadow y h z l = c) →
      ∀ z ∈ Set.Icc s t, Set.IccExtend hY f z = c := fun {s t c} hs hst ht hc z hz => by
    refine sub_eq_zero.1 (RecencyOperator.eqOn_zero_of_ae hst
      (hF.continuousOn.sub continuousOn_const) ?_ z hz)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc hs ht) hf,
      RecencyOperator.ae_mem_Ioo s t] with x h3 h4
    have hx : x ∈ Set.Icc ε Y := ⟨hs.trans h4.1.le, h4.2.le.trans ht⟩
    change Set.IccExtend hY f x - c = 0
    rw [Set.IccExtend_of_mem _ _ hx, h3 hx, hc x h4, sub_self]
  refine (key (hy.mem i).1 h1 (h2.le.trans hj.2.2) (c := h i l) (fun z hz => ?_) (y (i + 1))
    ⟨h1.le, le_rfl⟩).symm.trans (key hj.1 h2 hj.2.2 (c := h j l) (fun z hz => ?_) (y (i + 1))
      ⟨le_rfl, h2.le⟩)
  · rw [stepShadow_eq hy h i ⟨hz.1.le, hz.2⟩]
  · rw [stepShadow_eq hy h j (z := z) (by rw [hij]; exact ⟨hz.1.le, hz.2⟩)]

/-- **Theorem 4.1 (fidelity hierarchy).** Let `ĝ = ∑_j w_j g_j` with any weights `w_j`, in
particular the Petersson weights. The coefficient of `ĝ` on `ψ_n` is `ĉ_n = ∑_j w_j ⟨g_j, ψ_n⟩`; the
reconstruction `T_PT (T_PT + λ)⁻¹ ĝ` has the coefficient `F_n ĉ_n` with `F_n = σ_n / (σ_n + λ)`; the
eigenvalues are positive and simple; and `F_0 > F_1 > F_2 > ⋯` for every `λ > 0`. -/
theorem fidelity_hierarchy_shadow (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (he : EigenSeq (opB k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam) {N : ℕ} (w : Fin N → ℝ)
    {g : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hg : ∀ j, MemLp (g j) 2 (measK k ε Y)) :
    (∀ n, modeCoeff ψ (combination w g) n = ∑ j, w j • modeCoeff ψ (g j) n) ∧
      (∀ n i, ⟪ψ n, tikhonov (opB k ε Y) lam (memLp_combination w hg) i⟫_ℝ =
        fid (σ n) lam * modeCoeff ψ (combination w g) n i) ∧
      StrictAnti σ ∧ (∀ n, 0 < σ n) ∧ StrictAnti fun n => fid (σ n) lam := by
  obtain ⟨-, h1, h2, -, h3⟩ := opB_hierarchy hk hε hY he
  exact ⟨modeCoeff_combination ψ w hg, tikhonov_mode (sqKer_kerB hk.le hε hY) (kerB_symm k) he hl
    (memLp_combination w hg), h1, h2, h3 lam hl⟩

/-- **Theorem 4.1 for `T_K`**, the statement that the proof establishes first. -/
theorem fidelity_hierarchy_shadow_K (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (he : EigenSeq (opK k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam) {N : ℕ} (w : Fin N → ℝ)
    {g : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hg : ∀ j, MemLp (g j) 2 (measK k ε Y)) :
    (∀ n, modeCoeff ψ (combination w g) n = ∑ j, w j • modeCoeff ψ (g j) n) ∧
      (∀ n i, ⟪ψ n, tikhonov (opK k ε Y) lam (memLp_combination w hg) i⟫_ℝ =
        fid (σ n) lam * modeCoeff ψ (combination w g) n i) ∧
      StrictAnti σ ∧ (∀ n, 0 < σ n) ∧ StrictAnti fun n => fid (σ n) lam := by
  obtain ⟨-, h1, h2, -, h3⟩ := opK_hierarchy hk hε hY he
  exact ⟨modeCoeff_combination ψ w hg, tikhonov_mode (sqKer_measK hk.le hε hY) (kerK_symm k) he hl
    (memLp_combination w hg), h1, h2, h3 lam hl⟩

/-- **Remark 4.2.** The reconstruction keeps a unit vector `φ` with the fidelity
`⟨T_PT (T_PT + λ)⁻¹ φ, φ⟩ = ∑_j F_j |⟨φ, ψ_j⟩|²`. This is at most `F_0`, with equality only for
`φ = ±ψ_0`. -/
theorem fidelity_of_unit_vector (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (he : EigenSeq (opB k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam) {φ : Lp ℝ 2 (measK k ε Y)}
    (hφ : ‖φ‖ = 1) :
    HasSum (fun j => fid (σ j) lam * |⟪φ, ψ j⟫_ℝ| ^ 2) ⟪filterOp (opB k ε Y) lam φ, φ⟫_ℝ ∧
      ⟪filterOp (opB k ε Y) lam φ, φ⟫_ℝ ≤ fid (σ 0) lam ∧
      (⟪filterOp (opB k ε Y) lam φ, φ⟫_ℝ = fid (σ 0) lam ↔ φ = ψ 0 ∨ φ = -ψ 0) := by
  obtain ⟨hc, hs, hp⟩ := opB_compact hk hε hY
  have hi := eq_zero_of_form_pos hp
  rw [← he.fidelity_eq hc hs hi hl]
  refine ⟨?_, he.fidelity_le hc hs hi hl hφ, he.fidelity_eq_iff hc hs hi hl
    ((opB_hierarchy hk hε hY he).2.1 Nat.zero_lt_one) hφ⟩
  rw [he.fidelity_eq hc hs hi hl]
  simp_rw [sq_abs]
  exact (he.hasSum_fidelity hc hs hi hl φ).congr_fun fun n => by rw [real_inner_comm]

/-- **Theorem 5.1(c), second half, for `T_PT`.** Let `g : [ε, Y] → ℝ^d` have components `f_i` in the
reproducing kernel space `H` of `T_PT`. The truncation in the eigenbasis `ψ_n` leaves
`‖g - g^(r)‖² = ∑_{n≥r} ‖⟨g, ψ_n⟩‖² ≤ σ_r ‖g‖²_H`, and `σ_r ≤ C q^r` with `q < 1`. -/
theorem truncation_kernelSpace (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hH : IsKernelSpace (kerB k) ε Y H) (he : EigenSeq (opB k ε Y) σ ψ) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ (∀ r, σ r ≤ C * q ^ r) ∧
      ∀ (f : Fin d → H) (g : ℝ → EuclideanSpace ℝ (Fin d)),
        (∀ y (hy : y ∈ Set.Icc ε Y) i, g y i = f i ⟨y, hy⟩) → ∀ r,
        HasSum (fun n => ‖modeCoeff ψ g (n + r)‖ ^ 2)
          (∫ y in ε..Y, ‖g y - modeTrunc ψ g r y‖ ^ 2 * y ^ (k - 2)) ∧
        ∑' n, ‖modeCoeff ψ g (n + r)‖ ^ 2 ≤ σ r * ∑ i, ‖f i‖ ^ 2 := by
  obtain ⟨C, q, h0, h1, h2⟩ := sigma_le_geometric hk (Real.log_lt_log hε hY) 0
  obtain ⟨-, -, hp⟩ := opB_compact hk hε hY
  refine ⟨C, q, h0, h1, fun r => ?_, fun f g hf r => ?_⟩
  · rw [(opB_hierarchy hk hε hY he).1]; exact h2 r
  · rw [← integral_measK hY hε]
    exact tail_le_of_mem_kernelSpace (intervalMeasure_measK k hε hY) (continuousOn_kerB k hε) hH
      (sqKer_kerB hk.le hε hY) (kerB_symm k) he (eq_zero_of_form_pos hp) f hf r

/-- **Theorem 5.1(c), second half, for `T_K`** with its own eigenbasis and its own space. -/
theorem truncation_kernelSpace_K (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hH : IsKernelSpace (kerK k) ε Y H) (he : EigenSeq (opK k ε Y) σ ψ) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ (∀ r, σ r ≤ C * q ^ r) ∧
      ∀ (f : Fin d → H) (g : ℝ → EuclideanSpace ℝ (Fin d)),
        (∀ y (hy : y ∈ Set.Icc ε Y) i, g y i = f i ⟨y, hy⟩) → ∀ r,
        HasSum (fun n => ‖modeCoeff ψ g (n + r)‖ ^ 2)
          (∫ y in ε..Y, ‖g y - modeTrunc ψ g r y‖ ^ 2 * y ^ (k - 2)) ∧
        ∑' n, ‖modeCoeff ψ g (n + r)‖ ^ 2 ≤ σ r * ∑ i, ‖f i‖ ^ 2 := by
  obtain ⟨C, q, h0, h1, h2⟩ := sigma_le_geometric hk (Real.log_lt_log hε hY) 1
  obtain ⟨-, -, hp⟩ := opK_compact hk hε hY
  refine ⟨C, q, h0, h1, fun r => ?_, fun f g hf r => ?_⟩
  · rw [(opK_hierarchy hk hε hY he).1]; exact h2 r
  · rw [← integral_measK hY hε]
    exact tail_le_of_mem_kernelSpace (intervalMeasure_measK k hε hY) (continuousOn_kerK k hε) hH
      (sqKer_measK hk.le hε hY) (kerK_symm k) he (eq_zero_of_form_pos hp) f hf r

/-- **Remark 5.2 (Galerkin interpretation)**, for one component `g` of the shadow. Over
`V_r = span {ψ_0, …, ψ_{r-1}}` the problem `⟨T_PT u, v⟩ + λ ⟨u, v⟩ = ⟨T_PT g, v⟩` for all `v ∈ V_r`
has exactly one solution `u ∈ V_r`. It is the truncated Wiener filter
`∑_{n<r} σ_n / (σ_n + λ) ⟨g, ψ_n⟩ ψ_n`. -/
theorem galerkin_solution (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (he : EigenSeq (opB k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam) (g : Lp ℝ 2 (measK k ε Y)) (r : ℕ) :
    ∀ u ∈ Submodule.span ℝ (ψ '' Set.Iio r),
      (∀ v ∈ Submodule.span ℝ (ψ '' Set.Iio r),
        ⟪opB k ε Y u, v⟫_ℝ + lam * ⟪u, v⟫_ℝ = ⟪opB k ε Y g, v⟫_ℝ) ↔
        u = ∑ n ∈ Finset.range r, (σ n / (σ n + lam) * ⟪ψ n, g⟫_ℝ) • ψ n := by
  obtain ⟨hc, hs, -⟩ := opB_compact hk hε hY
  have h := he.trunc_filterOp hc hs hl g r
  simp only [fid] at h
  rw [← h]
  exact (he.galerkin hc hs hl g r).2

/-- The Galerkin solution lies in `V_r`. -/
theorem galerkin_mem (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 (measK k ε Y)) (lam : ℝ)
    (g : Lp ℝ 2 (measK k ε Y)) (r : ℕ) :
    ∑ n ∈ Finset.range r, (σ n / (σ n + lam) * ⟪ψ n, g⟫_ℝ) • ψ n ∈
      Submodule.span ℝ (ψ '' Set.Iio r) :=
  Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨n, Finset.mem_range.1 hn, rfl⟩)

/-- **The text after Theorem 6.1.** Truncation in the eigenbasis `ψ_n` with `r ≥ 1` keeps the
coefficient on `ψ_0` exactly, and the reconstruction keeps it with the largest fidelity: `F_n < F_0`
for `n ≥ 1`. -/
theorem identity_retained (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (he : EigenSeq (opB k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 (measK k ε Y)) {r : ℕ} (hr : 1 ≤ r) :
    modeCoeff ψ (modeTrunc ψ g r) 0 = modeCoeff ψ g 0 ∧
      ∀ n, 1 ≤ n → fid (σ n) lam < fid (σ 0) lam := by
  refine ⟨?_, fun n hn => (opB_hierarchy hk hε hY he).2.2.2.2 lam hl (by omega)⟩
  ext i
  rw [modeCoeff_apply ψ (memLp_modeTrunc ψ g r), component_modeTrunc ψ hg, he.inner_trunc,
    ite_eq_left (by omega : 0 < r), modeCoeff_apply ψ hg]

end Kernels

end ShadowTokens
