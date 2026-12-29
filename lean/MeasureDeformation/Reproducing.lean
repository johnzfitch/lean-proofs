/-
The reproducing kernel space of the kernel `(y+y')^{-k}` on `[ε, Y]`, for "The Measure Deformation
Bridge", Section 1.5 and Proposition 6.3.

The space `H_K` is Mathlib's `RKHS`: a Hilbert space of functions on `[ε, Y]` whose kernel is
`(y+y')^{-k}`. It exists because the kernel is positive definite, by the integral
`Γ(k) (y+y')^{-k} = ∫_0^∞ r^{k-1} e^{-yr} e^{-y'r} dr`. For `g ∈ H_K` with coefficients
`c_n = ⟨ψ_n, g⟩` in the eigenbasis of `T_K` the file proves `‖g‖²_H = ∑ c_n²/σ_n`, so the functions
`√σ_n ψ_n` are an orthonormal basis of `H_K`. The library `EichlerKernel` uses the sum as the
definition of the norm. The bound for the truncation error follows.

Idea of the proof: `T_K ψ_n`, as an element of `H_K`, is the integral of `ψ_n(y) K_y` with the
kernel functions `K_y`, and the reproducing property turns inner products in `H_K` with it into
integrals.
-/
import EichlerKernel.Truncation
import Mathlib.Analysis.InnerProductSpace.Reproducing

namespace MeasureDeformation

open MeasureTheory Filter Topology Function Finset
open EichlerKernel (IntervalMeasure SqKer intOp EigenSeq trunc measK kerK opK)
open scoped InnerProductSpace

/-! ### The kernel is positive definite -/

/-- **`(y+y')^{-k}` is positive definite on `(0, ∞)`** (Section 1.5), for every `k > 0`. -/
theorem eichler_posDef {k : ℝ} (hk : 0 < k) {ι : Type*} (s : Finset ι) (y c : ι → ℝ)
    (hy : ∀ i ∈ s, 0 < y i) : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (y i + y j) ^ (-k) := by
  have hG := Real.Gamma_pos_of_pos hk
  have e : ∀ r : ℝ, r ^ (k - 1) * (∑ i ∈ s, c i * Real.exp (-(y i * r))) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * (r ^ (k - 1) * Real.exp (-((y i + y j) * r))) := fun r => by
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show -((y i + y j) * r) = -(y i * r) + -(y j * r) by ring, Real.exp_add]; ring
  have h1 : ∫ r in Set.Ioi (0 : ℝ), r ^ (k - 1) * (∑ i ∈ s, c i * Real.exp (-(y i * r))) ^ 2 =
      Real.Gamma k * ∑ i ∈ s, ∑ j ∈ s, c i * c j * (y i + y j) ^ (-k) := by
    simp_rw [e]
    have hi : ∀ i ∈ s, ∀ j ∈ s, IntegrableOn (fun r : ℝ =>
        c i * c j * (r ^ (k - 1) * Real.exp (-((y i + y j) * r)))) (Set.Ioi 0) :=
      fun i hi j hj =>
        (EichlerKernel.laplace_integrable hk (add_pos (hy i hi) (hy j hj))).const_mul _
    rw [integral_finsetSum _ fun i hi' => integrable_finsetSum _ fun j hj => hi i hi' j hj, mul_sum]
    refine sum_congr rfl fun i hi' => ?_
    rw [integral_finsetSum _ fun j hj => hi i hi' j hj, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [integral_const_mul, EichlerKernel.laplace hk (add_pos (hy i hi') (hy j hj))]; ring
  have h2 : 0 ≤ Real.Gamma k * ∑ i ∈ s, ∑ j ∈ s, c i * c j * (y i + y j) ^ (-k) := by
    rw [← h1]
    exact setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.1 hr).le _) (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right h2 hG

/-- The kernel `(y+y')^{-k}` on `[ε, Y]` as a matrix of operators on `ℝ`, the form in which Mathlib
takes kernels. -/
noncomputable def eichlerMatrix (k ε Y : ℝ) :
    Matrix (Set.Icc ε Y) (Set.Icc ε Y) (ℝ →L[ℝ] ℝ) :=
  .of fun y y' => ((y : ℝ) + y') ^ (-k) • (1 : ℝ →L[ℝ] ℝ)

lemma posSemidef_eichlerMatrix {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) (Y : ℝ) :
    (eichlerMatrix k ε Y).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  constructor
  · ext y y'
    simp [eichlerMatrix, add_comm]
  · intro vv
    have h := eichler_posDef hk vv.support (fun y => (y : ℝ)) vv fun y _ => hε.trans_le y.2.1
    simp only [Finsupp.sum, RCLike.re_to_real]
    refine h.trans_eq (sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_)
    simp only [eichlerMatrix, Matrix.of_apply, _root_.smul_apply, smul_eq_mul]
    rw [add_comm (y' : ℝ)]
    simp only [one_apply_eq_self, RCLike.inner_apply, conj_trivial]
    ring

/-- **The reproducing kernel space of `(y+y')^{-k}` on `[ε, Y]` exists.** -/
theorem exists_rkhs {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) (Y : ℝ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Set.Icc ε Y) ℝ),
      ∀ y y' : Set.Icc ε Y, RKHS.kernel H y y' 1 = ((y : ℝ) + y') ^ (-k) := by
  have : Fact (eichlerMatrix k ε Y).PosSemidef := ⟨posSemidef_eichlerMatrix hk hε Y⟩
  refine ⟨RKHS.OfKernel (eichlerMatrix k ε Y), inferInstance, inferInstance, inferInstance,
    inferInstance, fun y y' => ?_⟩
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp [eichlerMatrix]

/-! ### The norm in terms of the eigenbasis -/

section general

variable {a b : ℝ} {μ : Measure ℝ} {K : ℝ → ℝ → ℝ} {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc a b) ℝ]

/-- The kernel function `K_y`, extended to all real `y` by the values at the ends. -/
noncomputable def kerExt (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ] (hab : a ≤ b) (y : ℝ) : H :=
  RKHS.kerFun H (Set.projIcc a b hab y) 1

lemma continuous_kernel (hKc : ContinuousOn (uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
    (hK : ∀ x y : Set.Icc a b, RKHS.kernel H x y 1 = K x y) :
    Continuous fun p : Set.Icc a b × Set.Icc a b => RKHS.kernel H p.1 p.2 := by
  have h1 : (fun p : Set.Icc a b × Set.Icc a b => RKHS.kernel H p.1 p.2) =
      fun p => K p.1 p.2 • (1 : ℝ →L[ℝ] ℝ) := by
    funext p; ext; simp [hK]
  rw [h1]
  refine Continuous.smul (M := ℝ) (X := ℝ →L[ℝ] ℝ) ?_ continuous_const
  exact hKc.comp_continuous (by fun_prop : Continuous fun p : Set.Icc a b × Set.Icc a b =>
    ((p.1 : ℝ), (p.2 : ℝ))) fun p => ⟨p.1.2, p.2.2⟩

lemma continuous_kerExt (hab : a ≤ b) (hc : Continuous fun p : Set.Icc a b × Set.Icc a b =>
    RKHS.kernel H p.1 p.2) : Continuous (kerExt H hab) := by
  have h : Continuous fun x : Set.Icc a b => RKHS.kerFun H x :=
    (RKHS.continuous_kernel_iff_continuous_kerFun H).1 hc
  have h2 : Continuous (Set.projIcc a b hab) := continuous_projIcc
  exact (h.comp h2).clm_apply continuous_const

lemma continuous_ext (hab : a ≤ b) (hc : Continuous fun p : Set.Icc a b × Set.Icc a b =>
    RKHS.kernel H p.1 p.2) (g : H) : Continuous (Set.IccExtend hab g) :=
  (RKHS.continuous_of_continuous_kernel hc g).Icc_extend'

lemma inner_kerExt (hab : a ≤ b) (g : H) (y : ℝ) :
    ⟪g, kerExt H hab y⟫_ℝ = Set.IccExtend hab g y := by
  rw [kerExt, RKHS.inner_kerFun, Set.IccExtend, comp_apply]
  simp

lemma integrable_kerExt (hμ : IntervalMeasure μ a b) (hc : Continuous fun p :
    Set.Icc a b × Set.Icc a b => RKHS.kernel H p.1 p.2) (u : Lp ℝ 2 μ) :
    Integrable (fun y => u y • kerExt H hμ.lt.le y) μ := by
  have := hμ.finite
  have h1 := continuous_kerExt hμ.lt.le hc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h1.continuousOn (s := Set.Icc a b))
  have hu : Integrable u μ := (Lp.memLp u).integrable one_le_two
  refine (hu.norm.mul_const C).mono' (hu.aestronglyMeasurable.smul h1.aestronglyMeasurable) ?_
  filter_upwards [hμ.ae_mem] with y hy
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)

/-- `∫ u(y) K_y dμ(y)`, the function `T u` as an element of `H`. -/
noncomputable def lift (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc a b) ℝ] (hab : a ≤ b) (u : Lp ℝ 2 μ) : H :=
  ∫ y, u y • kerExt H hab y ∂μ

lemma inner_lift (hμ : IntervalMeasure μ a b) (hc : Continuous fun p :
    Set.Icc a b × Set.Icc a b => RKHS.kernel H p.1 p.2) (g : H) {f : Lp ℝ 2 μ}
    (hf : f =ᵐ[μ] Set.IccExtend hμ.lt.le g) (u : Lp ℝ 2 μ) :
    ⟪g, lift H hμ.lt.le u⟫_ℝ = ⟪u, f⟫_ℝ := by
  rw [lift, ← integral_inner (integrable_kerExt hμ hc u), EichlerKernel.inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf] with y hy
  rw [real_inner_smul_right, inner_kerExt, hy]

/-- `lift u` is the function `T u`. -/
lemma lift_ae [SFinite μ] (hμ : IntervalMeasure μ a b) (hsq : SqKer μ K)
    (hc : Continuous fun p : Set.Icc a b × Set.Icc a b => RKHS.kernel H p.1 p.2)
    (hK : ∀ x y : Set.Icc a b, RKHS.kernel H x y 1 = K x y) (u : Lp ℝ 2 μ) :
    intOp μ K u =ᵐ[μ] Set.IccExtend hμ.lt.le (lift H hμ.lt.le u) := by
  filter_upwards [EichlerKernel.intOp_ae hsq u, hμ.ae_mem] with y h1 hy
  rw [h1, ← inner_kerExt, real_inner_comm, lift, ← integral_inner (integrable_kerExt hμ hc u)]
  refine integral_congr_ae ?_
  filter_upwards [hμ.ae_mem] with s hs
  rw [real_inner_smul_right, kerExt, kerExt, RKHS.kerFun_inner, RKHS.kerFun_apply,
    Set.projIcc_of_mem _ hy, Set.projIcc_of_mem _ hs, hK]
  simp [mul_comm]

/-- **The reproducing kernel space in terms of the eigenbasis.** Let `H` be the reproducing kernel
space of a continuous kernel `K` on `[a, b]`, and `σ`, `ψ` the complete list of eigenvalues and
eigenfunctions of the integral operator, which is compact and injective. For `g ∈ H` the squared
norm is `∑ ⟨ψ_n, g⟩² / σ_n`. And if this sum is finite for some `f ∈ L²`, then `f` agrees almost
everywhere with an element of `H`. -/
theorem rkhs_norm_sq [SFinite μ] (hμ : IntervalMeasure μ a b) (hsq : SqKer μ K)
    (hKc : ContinuousOn (uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
    (hK : ∀ x y : Set.Icc a b, RKHS.kernel H x y 1 = K x y) (he : EigenSeq (intOp μ K) σ ψ)
    (hT : IsCompactOperator (intOp μ K)) (hi : ∀ u, intOp μ K u = 0 → u = 0) :
    (∀ (g : H) (f : Lp ℝ 2 μ), f =ᵐ[μ] Set.IccExtend hμ.lt.le g →
      HasSum (fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n) (‖g‖ ^ 2)) ∧
    ∀ f : Lp ℝ 2 μ, Summable (fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n) →
      ∃ g : H, f =ᵐ[μ] Set.IccExtend hμ.lt.le g := by
  have hc := continuous_kernel hKc hK
  have hfin := hμ.finite
  set v : ℕ → H := fun n => (√(σ n))⁻¹ • lift H hμ.lt.le (ψ n) with hv
  have hs : ∀ n, √(σ n) ≠ 0 := fun n => (Real.sqrt_pos.2 (he.pos n)).ne'
  have hss : ∀ n, √(σ n) * √(σ n) = σ n := fun n => Real.mul_self_sqrt (he.pos n).le
  have hin : ∀ (g : H) (f : Lp ℝ 2 μ), f =ᵐ[μ] Set.IccExtend hμ.lt.le g → ∀ n,
      ⟪v n, g⟫_ℝ = (√(σ n))⁻¹ * ⟪ψ n, f⟫_ℝ := fun g f hf n => by
    rw [hv, real_inner_smul_left, real_inner_comm, inner_lift hμ hc g hf]
  have hvo : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro m n
    have h1 := hin (v n) ((√(σ n))⁻¹ • intOp μ K (ψ n)) (by
      filter_upwards [Lp.coeFn_smul (√(σ n))⁻¹ (intOp μ K (ψ n)),
        lift_ae hμ hsq hc hK (ψ n)] with y h2 h3
      rw [h2, Pi.smul_apply, h3, hv]
      simp [Set.IccExtend]) m
    rw [h1, he.eig, real_inner_smul_right, real_inner_smul_right, he.inner_eq]
    split_ifs with h
    · subst h
      have := hs m
      field_simp
      rw [sq, hss]
    · ring
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    have hgc := continuous_ext hμ.lt.le hc g
    have hm := hμ.memLp hgc
    have h1 : hm.toLp _ = 0 := by
      refine he.eq_zero hT hi fun n => ?_
      have h2 := hin g _ hm.coeFn_toLp n
      rw [(Submodule.mem_orthogonal _ _).1 hg _ (Submodule.subset_span ⟨n, rfl⟩)] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (inv_ne_zero (hs n))
    have h2 := hμ.eq_zero_of_ae hgc.continuousOn (by
      filter_upwards [hm.coeFn_toLp, (Lp.eq_zero_iff_ae_eq_zero).1 h1] with y h3 h4
      rw [← h3, h4]; rfl)
    ext y
    have h3 := h2 y y.2
    rw [Set.IccExtend_val] at h3
    rw [h3, RKHS.coe_zero, Pi.zero_apply]
  set B := HilbertBasis.mkOfOrthogonalEqBot hvo hbot with hB
  have hBv : ∀ n, B n = v n := fun n =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hvo hbot) n
  constructor
  · intro g f hf
    have h1 := B.hasSum_inner_mul_inner g g
    rw [real_inner_self_eq_norm_sq] at h1
    refine h1.congr_fun fun n => ?_
    have h2 := hss n
    have h3 := hs n
    rw [hBv, real_inner_comm (v n) g, hin g f hf]
    nth_rw 1 [← h2]
    field_simp
  · intro f hf
    have h1 : Memℓp (fun n => (√(σ n))⁻¹ * ⟪ψ n, f⟫_ℝ) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      refine hf.congr fun n => ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
      rw [mul_pow, inv_pow, sq (√(σ n)), hss, div_eq_inv_mul]
    set c : lp (fun _ : ℕ => ℝ) 2 := ⟨_, h1⟩ with hcdef
    set g := B.repr.symm c with hg
    have hgc := continuous_ext hμ.lt.le hc g
    have hm := hμ.memLp hgc
    refine ⟨g, ?_⟩
    have h2 : f - hm.toLp _ = 0 := by
      refine he.eq_zero hT hi fun n => ?_
      have h3 := hin g _ hm.coeFn_toLp n
      have h4 : ⟪v n, g⟫_ℝ = (√(σ n))⁻¹ * ⟪ψ n, f⟫_ℝ := by
        rw [← hBv, ← B.repr_apply_apply, hg, LinearIsometryEquiv.apply_symm_apply]
      rw [h4] at h3
      rw [inner_sub_right, mul_left_cancel₀ (inv_ne_zero (hs n)) h3, sub_self]
    rw [sub_eq_zero.1 h2]
    exact hm.coeFn_toLp

end general

/-! ### The space `H_K` of the operator `T_K` -/

section eichler

variable {k ε Y : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc ε Y) ℝ]

lemma continuousOn_kerK (hε : 0 < ε) :
    ContinuousOn (uncurry (kerK k)) (Set.Icc ε Y ×ˢ Set.Icc ε Y) := by
  have h : ContinuousOn (fun p : ℝ × ℝ => (p.1 + p.2) ^ (-k)) (Set.Icc ε Y ×ˢ Set.Icc ε Y) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2).continuousOn.rpow_const
      fun p hp => .inl (add_pos (hε.trans_le hp.1.1) (hε.trans_le hp.2.1)).ne'
  exact h

/-- **The norm of the reproducing kernel space `H_K`.** For every `g ∈ H_K` and every complete list
of eigenvalues and eigenfunctions of `T_K`, `‖g‖²_{H_K} = ∑ ⟨ψ_n, g⟩²/σ_n`, and every `f ∈ L²` for
which this sum is finite belongs to `H_K`, up to a null set. -/
theorem rkhs_norm_eichler (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hK : ∀ y y' : Set.Icc ε Y, RKHS.kernel H y y' 1 = ((y : ℝ) + y') ^ (-k))
    {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opK k ε Y) σ ψ) :
    (∀ (g : H) (f : Lp ℝ 2 (measK k ε Y)), f =ᵐ[measK k ε Y] Set.IccExtend hY.le g →
      HasSum (fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n) (‖g‖ ^ 2)) ∧
    ∀ f : Lp ℝ 2 (measK k ε Y), Summable (fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n) →
      ∃ g : H, f =ᵐ[measK k ε Y] Set.IccExtend hY.le g := by
  obtain ⟨h1, -, h2⟩ := EichlerKernel.opK_compact hk hε hY
  exact rkhs_norm_sq (EichlerKernel.intervalMeasure_measK k hε hY)
    (EichlerKernel.sqKer_measK hk.le hε hY) (continuousOn_kerK hε) hK he h1
    (EichlerKernel.eq_zero_of_form_pos h2)

/-- **Proposition 6.3, last statement**: for `ĝ` in the reproducing kernel space `H_K` the
truncation in the basis `ψ_n` leaves a tail of at most `σ_r ‖ĝ‖²_{H_K}`. The number `σ_r` is
exponentially small: `σ_r ≤ C q^r` with `q < 1`, where `C` and `q` depend only on `k` and the
interval. -/
theorem rkhs_tail (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (measK k ε Y)},
      EigenSeq (opK k ε Y) σ ψ → (∀ r, σ r ≤ C * q ^ r) ∧
        ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
          [RKHS ℝ E (Set.Icc ε Y) ℝ],
          (∀ y y' : Set.Icc ε Y, RKHS.kernel E y y' 1 = ((y : ℝ) + y') ^ (-k)) →
          ∀ (g : E) (f : Lp ℝ 2 (measK k ε Y)), f =ᵐ[measK k ε Y] Set.IccExtend hY.le g → ∀ r,
            ‖f - ∑ n ∈ range r, ⟪ψ n, f⟫_ℝ • ψ n‖ ^ 2 ≤ σ r * ‖g‖ ^ 2 := by
  obtain ⟨C, q, h0, h1, h2⟩ := EichlerKernel.opK_trunc_le hk hε hY
  refine ⟨C, q, h0, h1, fun he => ⟨fun r => (h2 he 0 (by simp) r).2, ?_⟩⟩
  intro E _ _ _ _ hK g f hf r
  have h3 := (rkhs_norm_eichler hk hε hY hK he).1 g f hf
  have h4 := (h2 he f h3.summable r).1
  rwa [h3.tsum_eq] at h4

end eichler

end MeasureDeformation
