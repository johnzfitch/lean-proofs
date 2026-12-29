/-
Integral operators on `L²(μ)` with a square-integrable kernel.

`intOp μ K` is the operator `f ↦ ∫ K(t,s) f(s) dμ(s)`. The papers use it for the interval
`[a, b]` with a continuous kernel, and once for a half-line. The file proves that it is bounded,
symmetric if the kernel is, and compact. Compactness is proved for every square-integrable kernel:
a weakly convergent sequence is mapped to a strongly convergent one, by dominated convergence, and
bounded sequences have weakly convergent subsequences.
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

namespace EichlerKernel

open MeasureTheory Filter Topology Function
open scoped InnerProductSpace

variable {μ : Measure ℝ}

/-! ### Square-integrable functions -/

lemma inner_toLp {u v : ℝ → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ s, u s * v s ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with s h1 h2
  rw [h1, h2]; simp [mul_comm]

lemma inner_eq_integral (u v : Lp ℝ 2 μ) : ⟪u, v⟫_ℝ = ∫ s, u s * v s ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun s => by simp [mul_comm])

lemma norm_sq_eq_integral (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ s, u s ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]; simp [sq]

lemma norm_sq_toLp {u : ℝ → ℝ} (hu : MemLp u 2 μ) : ‖hu.toLp u‖ ^ 2 = ∫ s, u s ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]; simp [sq]

lemma integrable_mul_of_sq {u v : ℝ → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun s => u s * v s) μ := hu.integrable_mul hv

/-- The Cauchy-Schwarz inequality for integrals. -/
lemma integral_mul_sq_le {u v : ℝ → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ s, u s * v s ∂μ) ^ 2 ≤ (∫ s, u s ^ 2 ∂μ) * ∫ s, v s ^ 2 ∂μ := by
  rw [← inner_toLp hu hv, ← norm_sq_toLp hu, ← norm_sq_toLp hv, ← mul_pow, sq_le_sq,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact abs_real_inner_le_norm _ _

/-! ### The operator -/

/-- The kernel is square-integrable on the product. -/
def SqKer (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) : Prop := MemLp (uncurry K) 2 (μ.prod μ)

section

variable [SFinite μ] {K M : ℝ → ℝ → ℝ}

omit [SFinite μ] in
lemma SqKer.integrable_sq (hK : SqKer μ K) :
    Integrable (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (μ.prod μ) := MemLp.integrable_sq hK

lemma SqKer.memLp_right (hK : SqKer μ K) : ∀ᵐ t ∂μ, MemLp (K t) 2 μ := by
  filter_upwards [hK.aestronglyMeasurable.prodMk_left, hK.integrable_sq.prod_right_ae] with t h1 h2
  exact (memLp_two_iff_integrable_sq h1).2 h2

/-- `∫ K(t,s)² ds`, an integrable function of `t`. -/
lemma SqKer.integrable_row (hK : SqKer μ K) : Integrable (fun t => ∫ s, K t s ^ 2 ∂μ) μ :=
  hK.integrable_sq.integral_prod_left

lemma SqKer.aesm_apply (hK : SqKer μ K) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun t => ∫ s, K t s * f s ∂μ) μ :=
  AEStronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => K p.1 p.2 * f p.2)
    (hK.aestronglyMeasurable.mul hf.comp_snd)

lemma SqKer.apply_sq_le (hK : SqKer μ K) {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    ∀ᵐ t ∂μ, (∫ s, K t s * f s ∂μ) ^ 2 ≤ (∫ s, K t s ^ 2 ∂μ) * ∫ s, f s ^ 2 ∂μ := by
  filter_upwards [hK.memLp_right] with t ht using integral_mul_sq_le ht hf

lemma SqKer.memLp_apply (hK : SqKer μ K) {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun t => ∫ s, K t s * f s ∂μ) 2 μ := by
  rw [memLp_two_iff_integrable_sq (hK.aesm_apply hf.aestronglyMeasurable)]
  refine (hK.integrable_row.mul_const (∫ s, f s ^ 2 ∂μ)).mono'
    ((hK.aesm_apply hf.aestronglyMeasurable).pow 2) ?_
  filter_upwards [hK.apply_sq_le hf] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ht

open Classical in
/-- **The integral operator** `f ↦ ∫ K(t,s) f(s) dμ(s)` on `L²(μ)`. It is defined for a
square-integrable kernel; for other kernels the value `0` is a convention. -/
noncomputable def intOp (μ : Measure ℝ) [SFinite μ] (K : ℝ → ℝ → ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  if hK : SqKer μ K then
    LinearMap.mkContinuous
      { toFun := fun f => (hK.memLp_apply (Lp.memLp f)).toLp _
        map_add' := fun f g => by
          rw [← MemLp.toLp_add]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [hK.memLp_right] with t ht
          rw [Pi.add_apply, ← integral_add (integrable_mul_of_sq ht (Lp.memLp f))
            (integrable_mul_of_sq ht (Lp.memLp g))]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add f g] with s hs
          rw [hs, Pi.add_apply, mul_add]
        map_smul' := fun c f => by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ (Eventually.of_forall fun t => ?_)
          rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c f] with s hs
          rw [hs, Pi.smul_apply, smul_eq_mul]; ring }
      (Real.sqrt (∫ t, ∫ s, K t s ^ 2 ∂μ ∂μ)) fun f => by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun t => integral_nonneg fun s => sq_nonneg _)]
        change ‖(hK.memLp_apply (Lp.memLp f)).toLp _‖ ^ 2 ≤ _
        rw [norm_sq_toLp, norm_sq_eq_integral, ← integral_mul_const]
        exact integral_mono_ae (hK.memLp_apply (Lp.memLp f)).integrable_sq
          (hK.integrable_row.mul_const _) (hK.apply_sq_le (Lp.memLp f))
  else 0

lemma intOp_eq (hK : SqKer μ K) (f : Lp ℝ 2 μ) :
    intOp μ K f = (hK.memLp_apply (Lp.memLp f)).toLp _ := by
  rw [intOp, dite_eq_left hK]; rfl

/-- The value of `intOp` is given by the integral. -/
theorem intOp_ae (hK : SqKer μ K) (f : Lp ℝ 2 μ) :
    intOp μ K f =ᵐ[μ] fun t => ∫ s, K t s * f s ∂μ := by
  rw [intOp_eq hK]; exact MemLp.coeFn_toLp _

omit [SFinite μ] in
lemma integral_congr_mul {f g : ℝ → ℝ} (h : f =ᵐ[μ] g) (k : ℝ → ℝ) :
    ∫ s, k s * f s ∂μ = ∫ s, k s * g s ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [h] with s hs
  rw [hs]

lemma intOp_toLp (hK : SqKer μ K) {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    intOp μ K (hf.toLp f) = (hK.memLp_apply hf).toLp _ := by
  rw [intOp_eq hK]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun t => integral_congr_mul hf.coeFn_toLp _)

/-- The bilinear form of the operator, as an iterated integral. -/
lemma inner_intOp (hK : SqKer μ K) (f g : Lp ℝ 2 μ) :
    ⟪intOp μ K f, g⟫_ℝ = ∫ t, (∫ s, K t s * f s ∂μ) * g t ∂μ := by
  rw [inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [intOp_ae hK f] with t ht
  rw [ht]

lemma inner_intOp_toLp (hK : SqKer μ K) {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪intOp μ K (hf.toLp f), hg.toLp g⟫_ℝ = ∫ t, (∫ s, K t s * f s ∂μ) * g t ∂μ := by
  rw [intOp_toLp hK, inner_toLp]

omit [SFinite μ] in
/-- The integrand of the bilinear form is integrable on the product. -/
lemma SqKer.integrable_form (hK : SqKer μ K) {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p : ℝ × ℝ => K p.1 p.2 * (g p.1 * f p.2)) (μ.prod μ) := by
  have h : MemLp (fun p : ℝ × ℝ => g p.1 * f p.2) 2 (μ.prod μ) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * f p.2) (μ.prod μ) :=
      hg.aestronglyMeasurable.comp_fst.mul hf.aestronglyMeasurable.comp_snd
    rw [memLp_two_iff_integrable_sq hm]
    simp_rw [mul_pow]
    exact hg.integrable_sq.mul_prod hf.integrable_sq
  exact MemLp.integrable_mul (p := 2) (q := 2) hK h

lemma form_eq_prod (hK : SqKer μ K) {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ t, (∫ s, K t s * f s ∂μ) * g t ∂μ = ∫ p : ℝ × ℝ, K p.1 p.2 * (g p.1 * f p.2) ∂(μ.prod μ) := by
  rw [integral_prod _ (hK.integrable_form hf hg)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun s => by simp only; ring)

/-- A symmetric kernel gives a symmetric operator. -/
theorem intOp_isSymmetric (hK : SqKer μ K) (hs : ∀ t s, K t s = K s t) :
    (intOp μ K).IsSymmetric := by
  intro f g
  change ⟪intOp μ K f, g⟫_ℝ = ⟪f, intOp μ K g⟫_ℝ
  rw [real_inner_comm _ f, inner_intOp hK, inner_intOp hK,
    form_eq_prod hK (Lp.memLp f) (Lp.memLp g), form_eq_prod hK (Lp.memLp g) (Lp.memLp f),
    ← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [hs, mul_comm (g _)]

/-! ### Compactness -/

/-- **An integral operator with a square-integrable kernel is compact.** -/
theorem intOp_isCompact (hK : SqKer μ K) : IsCompactOperator (intOp μ K) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hseq : IsSeqCompact (intOp μ K '' Metric.closedBall 0 1) := by
    intro x hx
    choose u hu hux using hx
    obtain ⟨φ, hφ, k, hk, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 μ) 0 1
      (x := fun n => (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (u n)).toWeakDual) fun n => by
        have := hu n
        rw [mem_closedBall_zero_iff] at this
        simpa using this
    set u0 := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (WeakDual.toStrongDual φ) with hu0
    have hu0n : ‖u0‖ ≤ 1 := by
      rw [hu0, LinearIsometryEquiv.norm_map]; simpa using hφ
    have hw : ∀ v : Lp ℝ 2 μ, Tendsto (fun n => ⟪u (k n), v⟫_ℝ) atTop (𝓝 ⟪u0, v⟫_ℝ) := by
      intro v
      have h1 := ((WeakDual.eval_continuous v).tendsto φ).comp hlim
      have h2 : ⟪u0, v⟫_ℝ = φ v := by
        rw [hu0, InnerProductSpace.toDual_symm_apply]; rfl
      rw [h2]
      exact h1
    refine ⟨intOp μ K u0, ⟨u0, by simpa using hu0n, rfl⟩, k, hk, ?_⟩
    have h3 : Tendsto (fun n => ‖intOp μ K (u (k n) - u0)‖ ^ 2) atTop (𝓝 0) := by
      have h4 : ∀ n, ‖intOp μ K (u (k n) - u0)‖ ^ 2 =
          ∫ t, (∫ s, K t s * (u (k n) - u0 : Lp ℝ 2 μ) s ∂μ) ^ 2 ∂μ := by
        intro n
        rw [norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [intOp_ae hK (u (k n) - u0)] with t ht
        rw [ht]
      simp_rw [h4]
      rw [show (0 : ℝ) = ∫ _t : ℝ, (0 : ℝ) ∂μ by simp]
      refine tendsto_integral_of_dominated_convergence (fun t => (∫ s, K t s ^ 2 ∂μ) * 2 ^ 2)
        (fun n => (hK.aesm_apply (Lp.memLp _).aestronglyMeasurable).pow 2)
        (hK.integrable_row.mul_const _) ?_ ?_
      · intro n
        filter_upwards [hK.apply_sq_le (Lp.memLp (u (k n) - u0))] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine ht.trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun s => sq_nonneg _))
        rw [← norm_sq_eq_integral]
        have h5 := hu (k n)
        rw [mem_closedBall_zero_iff] at h5
        have := norm_sub_le (u (k n)) u0
        exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
      · filter_upwards [hK.memLp_right] with t ht
        have h6 : ∀ n, ∫ s, K t s * (u (k n) - u0 : Lp ℝ 2 μ) s ∂μ =
            ⟪u (k n), ht.toLp _⟫_ℝ - ⟪u0, ht.toLp _⟫_ℝ := by
          intro n
          rw [← inner_sub_left, real_inner_comm, inner_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [ht.coeFn_toLp] with s hs
          rw [hs]
        simp_rw [h6]
        have h7 := (hw (ht.toLp _)).sub_const ⟪u0, ht.toLp _⟫_ℝ
        rw [sub_self] at h7
        simpa using h7.pow 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h8 := (Real.continuous_sqrt.tendsto 0).comp h3
    rw [Real.sqrt_zero] at h8
    refine h8.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Real.sqrt_sq (norm_nonneg _), map_sub, hux]
  refine ⟨_, hseq.isCompact, mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) ?_⟩
  exact fun u hu => ⟨u, hu, rfl⟩

end

end EichlerKernel
