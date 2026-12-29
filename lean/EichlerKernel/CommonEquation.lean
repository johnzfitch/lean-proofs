/-
The eigenfunctions of `T_PT` have no common differential equation for `k ≠ 1`.

"Every Context Casts a Shadow", Section 8.8, item (iv), expected a commuting operator for `k = 3/2`,
and said that the eigenfunctions would then satisfy a known differential equation. By
`NoCommuting.lean` and `NoCommutingOrder.lean` no such operator commutes with `T_PT`. This file
shows that there is no equation either: if one differential operator `L` of finite order satisfies
`L ψ_n = m_n ψ_n` for every eigenfunction `ψ_n` of `T_PT`, then `L` is multiplication by a constant,
unless `k = 1`.

The proof. Let `L*` be the formal adjoint. For a test function `f` the coefficients of `L* f` in the
basis `ψ_n` are `m_n ⟨f, ψ_n⟩`. So `L*` is symmetric on the test functions, that is `L* = L`, and
`⟨L* f, T g⟩ = ∑ m_n σ_n ⟨f, ψ_n⟩ ⟨ψ_n, g⟩ = ⟨f, T L* g⟩`. Hence `L T g = T L g` for all test
functions `g`, and `const_of_commute` applies. The terms at the ends of the interval, for `ψ_0`,
then exclude every operator with constant coefficients except the constants.
-/
import EichlerKernel.NoCommutingOrder

namespace EichlerKernel

open MeasureTheory Filter Topology Set Finset
open scoped ContDiff InnerProductSpace

variable {k a b : ℝ} {N : ℕ} {c : ℕ → ℝ → ℝ}

/-! ### The formal adjoint -/

lemma hasCompactSupport_iteratedDeriv {w : ℝ → ℝ} (hw : HasCompactSupport w) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j w) := by
  induction j with
  | zero => simpa using hw
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Integration by parts, `j` times, for a function of class `C^j` with compact support. -/
lemma integral_mul_iteratedDeriv_smooth (j : ℕ) {w v : ℝ → ℝ} (hw : ContDiff ℝ j w)
    (hs : HasCompactSupport w) (hv : ContDiff ℝ ∞ v) :
    ∫ s, w s * iteratedDeriv j v s = (-1) ^ j * ∫ s, iteratedDeriv j w s * v s := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    have hv' := contDiff_deriv hv
    have h1 : ContDiff ℝ 1 (iteratedDeriv j w) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.1 hw).2
    have h2 := hasCompactSupport_iteratedDeriv hs j
    have h3 : Continuous (deriv (iteratedDeriv j w)) := h1.continuous_deriv le_rfl
    have h4 := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := iteratedDeriv j w) (v := v) (u' := deriv (iteratedDeriv j w)) (v' := deriv v)
      (fun x _ => (h1.differentiable one_ne_zero x).hasDerivAt)
      (fun x _ => (hv.differentiable (by simp) x).hasDerivAt)
      ((h1.continuous.mul hv'.continuous).integrable_of_hasCompactSupport h2.mul_right)
      ((h3.mul hv.continuous).integrable_of_hasCompactSupport h2.deriv.mul_right)
      ((h1.continuous.mul hv.continuous).integrable_of_hasCompactSupport h2.mul_right)
    rw [iteratedDeriv_succ', ih (hw.of_le (by exact_mod_cast Nat.le_succ j)) hv', h4,
      iteratedDeriv_succ, pow_succ]
    ring

/-- The formal adjoint `L* f = ∑_{j ≤ N} (-1)^j (c_j f)^{(j)}`. -/
noncomputable def adjOp (N : ℕ) (c : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (N + 1), (-1) ^ j * iteratedDeriv j (fun s => c j s * f s) x

/-- A function of class `C^j` on `(a, b)` times a test function is of class `C^j` on `ℝ`. -/
lemma IsTest.contDiff_mul {f u : ℝ → ℝ} {j : ℕ} (hf : IsTest a b f)
    (hu : ContDiffOn ℝ j u (Set.Ioo a b)) : ContDiff ℝ j fun s => u s * f s := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  by_cases hs : s ∈ tsupport f
  · exact (hu.contDiffAt (isOpen_Ioo.mem_nhds (hf.supp hs))).mul
      (hf.smooth.contDiffAt.of_le (by exact_mod_cast le_top))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hs] with t ht
    rw [ht]; simp

lemma continuous_adjOp (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) {f : ℝ → ℝ}
    (hf : IsTest a b f) : Continuous (adjOp N c f) :=
  continuous_finsetSum _ fun j hj => continuous_const.mul ((hf.contDiff_mul
    (hc j (Nat.lt_succ_iff.1 (mem_range.1 hj)))).continuous_iteratedDeriv j le_rfl)

lemma adjOp_eq_zero {f : ℝ → ℝ} (hf : IsTest a b f) {x : ℝ} (hx : x ∉ Set.Ioo a b) :
    adjOp N c f x = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have h1 : (fun s => c j s * f s) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hf.supp h)] with t ht
    rw [ht]; simp
  rw [h1.iteratedDeriv_eq]
  simp

/-- `⟨f, L v⟩ = ⟨L* f, v⟩` for a test function `f` and a smooth function `v`. -/
lemma integral_mul_diffOp (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) {f v : ℝ → ℝ}
    (hf : IsTest a b f) (hv : ContDiff ℝ ∞ v) :
    ∫ s, f s * diffOp N c v s = ∫ s, adjOp N c f s * v s := by
  have hj : ∀ j ∈ range (N + 1), ContDiffOn ℝ j (c j) (Set.Ioo a b) := fun j hj =>
    hc j (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have hs : ∀ j, HasCompactSupport fun s => c j s * f s := fun j => hf.compact.mul_left
  have e1 : ∀ s, f s * diffOp N c v s =
      ∑ j ∈ range (N + 1), c j s * f s * iteratedDeriv j v s := fun s => by
    rw [diffOp, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have i1 : ∀ j ∈ range (N + 1), Integrable fun s => c j s * f s * iteratedDeriv j v s :=
    fun j h => ((hf.contDiff_mul (hj j h)).continuous.mul
      (hv.continuous_iteratedDeriv j (by exact_mod_cast le_top))).integrable_of_hasCompactSupport
        (hs j).mul_right
  have i2 : ∀ j ∈ range (N + 1), Integrable fun s =>
      (-1) ^ j * iteratedDeriv j (fun s => c j s * f s) s * v s := fun j h =>
    ((continuous_const.mul ((hf.contDiff_mul (hj j h)).continuous_iteratedDeriv j le_rfl)).mul
      hv.continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_iteratedDeriv (hs j) j).mul_left.mul_right)
  simp only [e1, adjOp, sum_mul]
  rw [integral_finsetSum _ i1, integral_finsetSum _ i2]
  refine sum_congr rfl fun j h => ?_
  rw [integral_mul_iteratedDeriv_smooth j (hf.contDiff_mul (hj j h)) (hs j) hv,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun s => by ring)

/-! ### Expansions in the eigenfunctions -/

/-- A continuous function as an element of `L²([a, b], dt)`. -/
noncomputable def cls (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f) : Lp ℝ 2 (lebI a b) :=
  ((intervalMeasure_volume hab).memLp hf).toLp f

lemma inner_cls (hab : a < b) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ⟪cls hab hf, cls hab hg⟫_ℝ = ∫ s in Set.Ioc a b, f s * g s := inner_toLp _ _

lemma psi_eq_cls (hk : 0 < k) (hab : a < b) (n : ℕ) :
    psi k 0 a b n = cls hab (continuous_psiFun (k := k) (α := 0) hab n) :=
  Lp.ext ((psi_ae hk hab n).trans (MemLp.coeFn_toLp _).symm)

lemma continuous_Tint {f : ℝ → ℝ} (hf : Continuous f) : Continuous (Tint k a b f) :=
  (contDiff_Tint (n := 0) (hf.intervalIntegrable a b)).continuous

lemma Top_cls (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f) :
    Top k 0 a b (cls hab hf) = cls hab (continuous_Tint (k := k) (a := a) (b := b) hf) := by
  rw [Top, cls, intOp_toLp (sqKer_aKer k 0 a b)]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun t => ?_)
  rw [Tint, intervalIntegral.integral_of_le hab.le]
  simp only [aKer_zero]

/-- Parseval's identity for the eigenfunctions of `T_PT`. -/
lemma hasSum_psi (hk : 0 < k) (hab : a < b) (u v : Lp ℝ 2 (lebI a b)) :
    HasSum (fun n => ⟪u, psi k 0 a b n⟫_ℝ * ⟪psi k 0 a b n, v⟫_ℝ) ⟪u, v⟫_ℝ := by
  have h := ((eigenSeq_sigma hk hab 0).basis (Top_isCompact k 0 a b)
    fun u hu => Top_injective hk hab hu).hasSum_inner_mul_inner u v
  simpa only [EigenSeq.basis_apply] using h

lemma inner_eq_of_coeff (hk : 0 < k) (hab : a < b) {u v u' v' : Lp ℝ 2 (lebI a b)}
    (h : ∀ n, ⟪u, psi k 0 a b n⟫_ℝ * ⟪psi k 0 a b n, v⟫_ℝ =
      ⟪u', psi k 0 a b n⟫_ℝ * ⟪psi k 0 a b n, v'⟫_ℝ) : ⟪u, v⟫_ℝ = ⟪u', v'⟫_ℝ := by
  have h1 := hasSum_psi hk hab u v
  rw [funext h] at h1
  exact h1.unique (hasSum_psi hk hab u' v')

/-- The integral over `ℝ` of a function that is zero outside `(a, b)`. -/
lemma integral_eq_Ioc {g : ℝ → ℝ} (h : ∀ x ∉ Set.Ioo a b, g x = 0) :
    ∫ s, g s = ∫ s in Set.Ioc a b, g s :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    h x fun h1 => hx (Ioo_subset_Ioc_self h1)).symm

/-! ### No common differential equation -/

/-- If the eigenfunctions of `T_PT` satisfy `L ψ_n = m_n ψ_n`, then `L` commutes with `T_PT` on the
test functions. This holds for every `k > 0`. -/
theorem commute_of_eigen (hk : 0 < k) (hab : a < b)
    (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) {m : ℕ → ℝ}
    (h : ∀ n, ∀ x ∈ Set.Ioo a b, diffOp N c (psiFun k 0 a b n) x = m n * psiFun k 0 a b n x)
    {f : ℝ → ℝ} (hf : IsTest a b f) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    diffOp N c (Tint k a b f) x = Tint k a b (diffOp N c f) x := by
  have hcj : ∀ j ∈ range (N + 1), ContinuousOn (c j) (Set.Ioo a b) := fun j hj =>
    (hc j (Nat.lt_succ_iff.1 (mem_range.1 hj))).continuousOn
  -- the eigenfunctions are smooth
  have hψ : ∀ n, ContDiff ℝ ∞ (psiFun k 0 a b n) := fun n => by
    have h1 : psiFun k 0 a b n =
        fun t => (sigma k 0 a b n)⁻¹ * Tint k a b (psiFun k 0 a b n) t := by
      funext t
      have h2 := psiFun_eq (α := 0) hk hab n t
      simp only [aKer_zero] at h2
      rw [Tint, intervalIntegral.integral_of_le hab.le, h2,
        inv_mul_cancel_left₀ (sigma_pos hk hab 0 n).ne']
    rw [h1]
    exact contDiff_const.mul (contDiff_Tint ((continuous_psiFun hab n).intervalIntegrable a b))
  -- the coefficients of `L* g`
  have h1 : ∀ {g : ℝ → ℝ} (hg : IsTest a b g) (n : ℕ),
      ⟪cls hab (continuous_adjOp hc hg), psi k 0 a b n⟫_ℝ =
        m n * ⟪cls hab hg.smooth.continuous, psi k 0 a b n⟫_ℝ := fun {g} hg n => by
    rw [psi_eq_cls hk hab n, inner_cls, inner_cls, ← integral_eq_Ioc fun x hx => by
        rw [adjOp_eq_zero hg hx, zero_mul],
      ← integral_eq_Ioc fun x hx => by rw [hg.eq_zero hx, zero_mul],
      ← integral_mul_diffOp hc hg (hψ n), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Set.Ioo a b
    · simp only [h n s hs]; ring
    · simp only [hg.eq_zero hs]; ring
  -- `L*` is symmetric
  have h2 : ∀ {g u : ℝ → ℝ} (hg : IsTest a b g) (hu : IsTest a b u),
      ⟪cls hab (continuous_adjOp hc hg), cls hab hu.smooth.continuous⟫_ℝ =
        ⟪cls hab hg.smooth.continuous, cls hab (continuous_adjOp hc hu)⟫_ℝ := fun {g u} hg hu => by
    refine inner_eq_of_coeff hk hab fun n => ?_
    rw [h1 hg n, real_inner_comm (cls hab (continuous_adjOp hc hu)), h1 hu n,
      real_inner_comm (cls hab hu.smooth.continuous)]
    ring
  -- the operator `L` on test functions
  have hL : ∀ {g : ℝ → ℝ}, IsTest a b g → Continuous (diffOp N c g) := fun {g} hg =>
    continuous_finsetSum _ fun j hj => (hg.iteratedDeriv j).continuous_mul (hcj j hj)
  have hL0 : ∀ {g : ℝ → ℝ}, IsTest a b g → ∀ x ∉ Set.Ioo a b, diffOp N c g x = 0 :=
    fun {g} hg x hx => sum_eq_zero fun j _ => by rw [(hg.iteratedDeriv j).eq_zero hx, mul_zero]
  have hvan : ∀ {F : ℝ → ℝ}, ContinuousOn F (Set.Ioo a b) →
      (∀ g, IsTest a b g → ∫ s, g s * F s = 0) → ∀ x ∈ Set.Ioo a b, F x = 0 := fun {F} hF h3 => by
    have h4 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hF.locallyIntegrableOn measurableSet_Ioo) fun g h4 h5 h6 => by
        simpa only [smul_eq_mul] using h3 g ⟨h4, h5, h6⟩
    exact Measure.eqOn_open_of_ae_eq (μ := volume) (g := fun _ => 0)
      ((ae_restrict_iff' measurableSet_Ioo).2 h4) isOpen_Ioo hF continuousOn_const
  -- `L* = L` on test functions
  have h3 : ∀ {u : ℝ → ℝ}, IsTest a b u → adjOp N c u = diffOp N c u := fun {u} hu => by
    funext x
    by_cases hx : x ∈ Set.Ioo a b
    · refine sub_eq_zero.1 (hvan (F := fun x => adjOp N c u x - diffOp N c u x)
        ((continuous_adjOp hc hu).sub (hL hu)).continuousOn (fun g hg => ?_) x hx)
      have h4 := h2 hg hu
      rw [inner_cls, inner_cls, ← integral_eq_Ioc fun x hx => by
          rw [adjOp_eq_zero hg hx, zero_mul],
        ← integral_eq_Ioc fun x hx => by rw [hg.eq_zero hx, zero_mul],
        ← integral_mul_diffOp hc hg hu.smooth] at h4
      have i1 : Integrable fun s => g s * adjOp N c u s :=
        (hg.smooth.continuous.mul (continuous_adjOp hc hu)).integrable_of_hasCompactSupport
          hg.compact.mul_right
      have i2 : Integrable fun s => g s * diffOp N c u s :=
        (hg.smooth.continuous.mul (hL hu)).integrable_of_hasCompactSupport hg.compact.mul_right
      simp only [mul_sub]
      rw [integral_sub i1 i2, h4, sub_self]
    · rw [adjOp_eq_zero hu hx, hL0 hu x hx]
  -- `⟨L* g, T f⟩ = ⟨g, T L* f⟩`
  have h4 : ∀ {g : ℝ → ℝ} (hg : IsTest a b g),
      ⟪cls hab (continuous_adjOp hc hg), Top k 0 a b (cls hab hf.smooth.continuous)⟫_ℝ =
        ⟪cls hab hg.smooth.continuous, Top k 0 a b (cls hab (continuous_adjOp hc hf))⟫_ℝ :=
    fun {g} hg => by
      have h5 : ∀ (u : Lp ℝ 2 (lebI a b)) n, ⟪psi k 0 a b n, Top k 0 a b u⟫_ℝ =
          sigma k 0 a b n * ⟪u, psi k 0 a b n⟫_ℝ := fun u n => by
        have h6 : ⟪Top k 0 a b (psi k 0 a b n), u⟫_ℝ = ⟪psi k 0 a b n, Top k 0 a b u⟫_ℝ :=
          Top_isSymmetric k 0 a b (psi k 0 a b n) u
        rw [← h6, Top_psi hk hab 0 n, real_inner_smul_left, real_inner_comm]
      refine inner_eq_of_coeff hk hab fun n => ?_
      rw [h5, h5, h1 hg n, h1 hf n]
      ring
  have hTf : ContDiff ℝ ∞ (Tint k a b f) :=
    contDiff_Tint (hf.smooth.continuous.intervalIntegrable a b)
  have c1 : ContinuousOn (diffOp N c (Tint k a b f)) (Set.Ioo a b) :=
    continuousOn_finsetSum _ fun j hj => (hcj j hj).mul
      (hTf.continuous_iteratedDeriv j (by exact_mod_cast le_top)).continuousOn
  have c2 : Continuous (Tint k a b (diffOp N c f)) := continuous_Tint (hL hf)
  refine sub_eq_zero.1 (hvan (F := fun x => diffOp N c (Tint k a b f) x -
    Tint k a b (diffOp N c f) x) (c1.sub c2.continuousOn) (fun g hg => ?_) x hx)
  have h5 := h4 hg
  rw [Top_cls, Top_cls, inner_cls, inner_cls, ← integral_eq_Ioc fun x hx => by
      rw [adjOp_eq_zero hg hx, zero_mul],
    ← integral_eq_Ioc fun x hx => by rw [hg.eq_zero hx, zero_mul],
    ← integral_mul_diffOp hc hg hTf, h3 hf] at h5
  have i1 : Integrable fun s => g s * diffOp N c (Tint k a b f) s := by
    simpa only [mul_comm] using hg.integrable_mul c1
  have i2 : Integrable fun s => g s * Tint k a b (diffOp N c f) s := by
    simpa only [mul_comm] using hg.integrable_mul c2.continuousOn
  simp only [mul_sub]
  rw [integral_sub i1 i2, h5, sub_self]

/-- **For `k ≠ 1` the eigenfunctions of `T_PT` have no common differential equation.** If
`L = ∑_{j ≤ N} c_j D^j`, with real coefficients `c_j` of class `C^j` on `(a, b)`, satisfies
`L ψ_n = m_n ψ_n` on `(a, b)` for every eigenfunction `ψ_n` of `T_PT`, then `L` is multiplication by
a constant. Only the numbers `m_n` may depend on `n`. Nothing is assumed about commutation or about
the ends of the interval. This is the last statement of "Every Context Casts a Shadow", Section 8.8,
item (iv), which has a proof in Remark 5.14; an earlier text expected an equation for `k = 3/2`. -/
theorem no_common_equation (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b)
    (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) {m : ℕ → ℝ}
    (h : ∀ n, ∀ x ∈ Set.Ioo a b, diffOp N c (psiFun k 0 a b n) x = m n * psiFun k 0 a b n x) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioo a b, c 0 x = C ∧ ∀ j, 1 ≤ j → j ≤ N → c j x = 0 := by
  obtain ⟨C, hC⟩ := const_of_commute hk hk1 hab hc fun f hf x hx =>
    commute_of_eigen hk hab hc h hf hx
  set u := psiFun k 0 a b 0 with hu
  have huc : Continuous u := continuous_psiFun hab 0
  have hT : Tint k a b u = fun t => sigma k 0 a b 0 * u t := by
    funext t
    have h2 := psiFun_eq (α := 0) hk hab 0 t
    simp only [aKer_zero] at h2
    rw [Tint, intervalIntegral.integral_of_le hab.le, h2]
  have hσ := (sigma_pos hk hab 0 0).ne'
  have hus : ContDiff ℝ ∞ u := by
    have h1 : u = fun t => (sigma k 0 a b 0)⁻¹ * Tint k a b u t := by
      funext t; rw [hT, inv_mul_cancel_left₀ hσ]
    rw [h1]
    exact contDiff_const.mul (contDiff_Tint (huc.intervalIntegrable a b))
  have hub : u b ≠ 0 := by
    rcases psiFun_zero_sign (α := 0) hk hab with h1 | h1
    · exact (h1 b ⟨hab.le, le_rfl⟩).ne'
    · exact (h1 b ⟨hab.le, le_rfl⟩).ne
  have hC' : ∀ j ∈ range (N + 1), ∀ y ∈ Set.Ioo a b, c j y = C j := fun j hj =>
    hC j (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have hLu : ∀ s ∈ Set.Ioo a b, ∑ j ∈ range (N + 1), C j * iteratedDeriv j u s = m 0 * u s :=
    fun s hs => by
      rw [← h 0 s hs, diffOp]
      exact sum_congr rfl fun j hj => by rw [hC' j hj s hs]
  have h1 := coeff_zero_of_ends hk hab N (C := C) hus hub fun x hx => by
    have hK : Continuous fun s => ptFun k (x - s) :=
      (continuous_ptFun k).comp (continuous_const.sub continuous_id)
    have hi : ∀ j ∈ range (N + 1), IntervalIntegrable
        (fun s => C j * (ptFun k (x - s) * iteratedDeriv j u s)) volume a b := fun j _ =>
      (continuous_const.mul (hK.mul (hus.continuous_iteratedDeriv j
        (by exact_mod_cast le_top)))).intervalIntegrable _ _
    have e1 : ∑ j ∈ range (N + 1), C j * iteratedDeriv j (Tint k a b u) x =
        sigma k 0 a b 0 * (m 0 * u x) := by
      rw [← hLu x hx, mul_sum, hT]
      refine sum_congr rfl fun j _ => ?_
      rw [show iteratedDeriv j (fun t => sigma k 0 a b 0 * u t) x =
        sigma k 0 a b 0 * iteratedDeriv j u x from iteratedDeriv_const_mul_field _ _]
      ring
    have e2 : ∫ s in a..b, ∑ j ∈ range (N + 1), C j * (ptFun k (x - s) * iteratedDeriv j u s) =
        m 0 * Tint k a b u x := by
      rw [Tint, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have h2 : ∑ j ∈ range (N + 1), C j * (ptFun k (x - s) * iteratedDeriv j u s) =
          ptFun k (x - s) * ∑ j ∈ range (N + 1), C j * iteratedDeriv j u s := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      simp only [h2, hLu s hs, ptKer_eq_ptFun]
      ring
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum hi, e1, e2, hT]
    ring
  exact ⟨C 0, fun x hx => ⟨hC 0 (Nat.zero_le N) x hx, fun j hj hj' => by
    rw [hC j hj' x hx, h1 j hj hj']⟩⟩

/-- **The eigenfunctions of `T_PT` have a common differential equation only for `k = 1`.** For
`k > 0` there is an operator of positive finite order, with real coefficients `c_j` of class `C^j`
on `(a, b)`, such that every `ψ_n` is an eigenfunction of it, if and only if `k = 1`. -/
theorem common_equation_iff (hk : 0 < k) (hab : a < b) :
    (∃ (N : ℕ) (c : ℕ → ℝ → ℝ) (m : ℕ → ℝ), (∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) ∧
      (∃ j, 1 ≤ j ∧ j ≤ N ∧ ∃ x ∈ Set.Ioo a b, c j x ≠ 0) ∧
      ∀ n, ∀ x ∈ Set.Ioo a b, diffOp N c (psiFun k 0 a b n) x = m n * psiFun k 0 a b n x) ↔
    k = 1 := by
  constructor
  · rintro ⟨N, c, m, hc, ⟨j, hj, hjN, x, hx, hne⟩, h⟩
    by_contra hk1
    obtain ⟨C, hC⟩ := no_common_equation hk hk1 hab hc h
    exact hne ((hC x hx).2 j hj hjN)
  · rintro rfl
    choose m hm using psiFun_slOp hab
    obtain ⟨t, ht⟩ := exists_between hab
    refine ⟨2, coef2 (rho a b) (fun t => -2 * Real.sinh (2 * t - a - b))
      (fun t => -(3 / 4) * Real.cosh (2 * t - a - b)), m, fun j hj => ?_,
      ⟨2, by norm_num, le_rfl, t, ht, (rho_pos ht).ne'⟩, fun n x _ => ?_⟩
    · interval_cases j
      · exact (by fun_prop : ContDiff ℝ _ fun t => -(3 / 4) * Real.cosh (2 * t - a - b)).contDiffOn
      · exact (by fun_prop : ContDiff ℝ _ fun t => -2 * Real.sinh (2 * t - a - b)).contDiffOn
      · exact (by unfold rho; fun_prop : ContDiff ℝ _ (rho a b)).contDiffOn
    · rw [diffOp_coef2, ← hm n x]
      simp only [diffOp2, slOp]
      ring

end EichlerKernel
