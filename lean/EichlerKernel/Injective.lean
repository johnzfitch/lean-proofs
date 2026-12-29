/-
The kernel `(e^t + e^s)^{-k}` has a trivial null space on `L²` of an interval: if
`∫ (e^t + e^s)^{-k} g(s) dμ(s) = 0` for `t` in the interval, then `g = 0`.

The integral `F(y) = ∫ (y + e^s)^{-k} g(s) dμ(s)` can be differentiated under the integral sign, so
all integrals `∫ (y + e^s)^{-k-m} g(s) dμ(s)` vanish. At a fixed `y` these are the moments of
`(y + e^s)^{-k} g(s)` against the powers of `x = (y + e^s)^{-1}`, and polynomials in `x` are dense
in the continuous functions by the theorem of Stone and Weierstrass.
-/
import EichlerKernel.Interval
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

namespace EichlerKernel

open MeasureTheory Filter Topology Function Set
open scoped InnerProductSpace

variable {μ : Measure ℝ} {a b : ℝ}

lemma continuous_expRpow {y : ℝ} (hy : 0 < y) (p : ℝ) :
    Continuous fun s => (y + Real.exp s) ^ p :=
  (continuous_const.add Real.continuous_exp).rpow_const fun s =>
    Or.inl (add_pos hy (Real.exp_pos s)).ne'

/-- All derivatives of `F` vanish on the interval where `F` vanishes. -/
lemma moments_eq_zero (hμ : IntervalMeasure μ a b) {k : ℝ} (hk : 0 < k) {g : ℝ → ℝ}
    (hg : Integrable g μ) {c d : ℝ} (hc : 0 < c)
    (h : ∀ y ∈ Ioo c d, ∫ s, (y + Real.exp s) ^ (-k) * g s ∂μ = 0) (m : ℕ) :
    ∀ y ∈ Ioo c d, ∫ s, (y + Real.exp s) ^ (-k - m) * g s ∂μ = 0 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro y hy
    set p : ℝ := -k - m with hp
    have hp0 : p < 0 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have hpos : ∀ x ∈ Ioo c d, ∀ s, 0 < x + Real.exp s := fun x hx s =>
      add_pos (hc.trans hx.1) (Real.exp_pos s)
    have hmul : ∀ x ∈ Ioo c d, ∀ q : ℝ, Integrable (fun s => (x + Real.exp s) ^ q * g s) μ := by
      intro x hx q
      have hcont := continuous_expRpow (hc.trans hx.1) q
      obtain ⟨C, hC⟩ := hμ.bound hcont.continuousOn
      exact hg.bdd_mul hcont.aestronglyMeasurable hC
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ)
      (F := fun x s => (x + Real.exp s) ^ p * g s) (x₀ := y)
      (F' := fun x s => p * (x + Real.exp s) ^ (p - 1) * g s)
      (bound := fun s => |p| * c ^ (p - 1) * ‖g s‖) (isOpen_Ioo.mem_nhds hy)
      (by filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx using
        (hmul x hx p).aestronglyMeasurable)
      (hmul y hy p)
      (by simpa only [mul_assoc] using ((hmul y hy (p - 1)).const_mul p).aestronglyMeasurable)
      (Eventually.of_forall fun s x hx => by
        rw [norm_mul, norm_mul, Real.norm_eq_abs p,
          Real.norm_of_nonneg (Real.rpow_nonneg (hpos x hx s).le _)]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          (norm_nonneg _)
        exact Real.rpow_le_rpow_of_nonpos hc (by linarith [hx.1, Real.exp_pos s]) (by linarith))
      (hg.norm.const_mul _)
      (Eventually.of_forall fun s x hx => by
        have h1 := ((hasDerivAt_id x).add_const (Real.exp s)).rpow_const (p := p)
          (Or.inl (hpos x hx s).ne')
        simpa [mul_comm, mul_left_comm, mul_assoc] using h1.mul_const (g s))
    have hz : HasDerivAt (fun x => ∫ s, (x + Real.exp s) ^ p * g s ∂μ) 0 y :=
      (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx using ih x hx)
    have h1 := hd.2.unique hz
    simp_rw [mul_assoc] at h1
    rw [integral_const_mul] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left hp0.ne
    have h3 : -k - ((m + 1 : ℕ) : ℝ) = p - 1 := by rw [hp]; push_cast; ring
    rw [h3]
    exact h2

/-- A function that is orthogonal to all continuous functions on `[a, b]` is zero. -/
lemma ae_eq_zero_of_continuous (hμ : IntervalMeasure μ a b) {u : Lp ℝ 2 μ}
    (h : ∀ f : ℝ → ℝ, Continuous f → ∫ s, f s * u s ∂μ = 0) : u = 0 := by
  have := hμ.finite
  have hd := BoundedContinuousFunction.toLp_denseRange (α := ℝ) (E := ℝ) (p := 2) μ ℝ (by norm_num)
  refine hd.eq_zero_of_inner_right (𝕜 := ℝ) fun f => ?_
  rw [inner_eq_integral, ← h f f.continuous]
  refine integral_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f] with s hs
  rw [hs]

/-- **Moments determine a function.** Let `X` be continuous and injective on `[a, b]` and `W`
continuous and positive. If all moments `∫ X^m W u dμ` vanish, then `u = 0`. -/
theorem eq_zero_of_moments (hμ : IntervalMeasure μ a b) {u : Lp ℝ 2 μ} {x W : ℝ → ℝ}
    (hxc : Continuous x) (hx : InjOn x (Icc a b)) (hWc : Continuous W) (hW0 : ∀ s, 0 < W s)
    (hmon : ∀ m : ℕ, ∫ s, x s ^ m * (W s * u s) ∂μ = 0) : u = 0 := by
  have hfin := hμ.finite
  have hui : Integrable u μ := (Lp.memLp u).integrable one_le_two
  have hWu : Integrable (fun s => W s * u s) μ := by
    obtain ⟨C, hC⟩ := hμ.bound hWc.continuousOn
    exact hui.bdd_mul hWc.aestronglyMeasurable hC
  set X : C(Icc a b, ℝ) := ⟨fun s => x s, hxc.comp continuous_subtype_val⟩ with hX
  have hint : ∀ f : ℝ → ℝ, Continuous f → Integrable (fun s => f s * (W s * u s)) μ := by
    intro f hf
    obtain ⟨C, hC⟩ := hμ.bound hf.continuousOn
    exact hWu.bdd_mul hf.aestronglyMeasurable hC
  have hqc : ∀ q : Polynomial ℝ, Continuous fun s => q.eval (x s) := fun q =>
    q.continuous.comp hxc
  -- polynomials in `x`
  have hpoly : ∀ q : Polynomial ℝ, ∫ s, q.eval (x s) * (W s * u s) ∂μ = 0 := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add, add_mul]
      rw [integral_add (hint _ (hqc p)) (hint _ (hqc q)), hp, hq,
        add_zero]
    | monomial m r =>
      simp_rw [Polynomial.eval_monomial, mul_assoc]
      rw [integral_const_mul, hmon, mul_zero]
  have hsep : (Algebra.adjoin ℝ {X}).SeparatesPoints := by
    intro s t hst
    exact ⟨X, ⟨X, Algebra.subset_adjoin rfl, rfl⟩, fun e => hst (Subtype.ext (hx s.2 t.2 e))⟩
  -- all continuous functions
  have hall : ∀ f : ℝ → ℝ, Continuous f → ∫ s, f s * (W s * u s) ∂μ = 0 := by
    intro f hf
    set I := ∫ s, ‖W s * u s‖ ∂μ with hI
    have hI0 : 0 ≤ I := integral_nonneg fun s => norm_nonneg _
    by_contra hne
    have hpos : 0 < ‖∫ s, f s * (W s * u s) ∂μ‖ := norm_pos_iff.2 hne
    set ε := ‖∫ s, f s * (W s * u s) ∂μ‖ / (I + 1) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨⟨g, hgA⟩, hgf⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      _ hsep (fun s : Icc a b => f s) (hf.comp continuous_subtype_val) ε hε0
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hgA
    obtain ⟨q, rfl⟩ := hgA
    have hval : ∀ s : Icc a b, (Polynomial.aeval X q) s = q.eval (x s) := by
      intro s
      rw [Polynomial.aeval_continuousMap_apply]; rfl
    have h2 : ∫ s, f s * (W s * u s) ∂μ =
        ∫ s, (f s - q.eval (x s)) * (W s * u s) ∂μ := by
      simp_rw [sub_mul]
      rw [integral_sub (hint f hf) (hint _ (hqc q)), hpoly q, sub_zero]
    have h3 : ‖∫ s, f s * (W s * u s) ∂μ‖ ≤ ε * I := by
      rw [h2, hI, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hWu.norm.const_mul ε) ?_
      filter_upwards [hμ.ae_mem] with s hs
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h5 : ‖(Polynomial.aeval X q) ⟨s, hs⟩ - f s‖ < ε := hgf ⟨s, hs⟩
      rw [hval] at h5
      rw [norm_sub_rev]; exact h5.le
    have h4 : ε * (I + 1) = ‖∫ s, f s * (W s * u s) ∂μ‖ := by rw [hε]; field_simp
    nlinarith
  refine ae_eq_zero_of_continuous hμ fun f hf => ?_
  rw [← hall (fun s => f s * (W s)⁻¹) (hf.mul (hWc.inv₀ fun s => (hW0 s).ne'))]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have := (hW0 s).ne'
  simp only
  field_simp

/-- **The null space is trivial.** -/
theorem eq_zero_of_eichler (hμ : IntervalMeasure μ a b) {k : ℝ} (hk : 0 < k) {u : Lp ℝ 2 μ}
    {v : ℝ → ℝ} (hv : Continuous v) (hv0 : ∀ s, 0 < v s)
    (h : ∀ t ∈ Icc a b, ∫ s, (Real.exp t + Real.exp s) ^ (-k) * (v s * u s) ∂μ = 0) : u = 0 := by
  have hfin := hμ.finite
  have hui : Integrable u μ := (Lp.memLp u).integrable one_le_two
  have hg : Integrable (fun s => v s * u s) μ := by
    obtain ⟨C, hC⟩ := hμ.bound hv.continuousOn
    exact hui.bdd_mul hv.aestronglyMeasurable hC
  have hm := moments_eq_zero hμ hk hg (Real.exp_pos a) (d := Real.exp b) fun y hy => by
    have hy0 : 0 < y := (Real.exp_pos a).trans hy.1
    have := h (Real.log y) ⟨(Real.le_log_iff_exp_le hy0).2 hy.1.le,
      (Real.log_le_iff_le_exp hy0).2 hy.2.le⟩
    rwa [Real.exp_log hy0] at this
  obtain ⟨y, hy⟩ := exists_between (Real.exp_lt_exp.2 hμ.lt)
  have hy0 : 0 < y := (Real.exp_pos a).trans hy.1
  have hyp : ∀ s, 0 < y + Real.exp s := fun s => add_pos hy0 (Real.exp_pos s)
  -- the weight `W = (y + e^s)^{-k} v(s)` and the variable `x = (y + e^s)⁻¹`
  set W : ℝ → ℝ := fun s => (y + Real.exp s) ^ (-k) * v s with hW
  have hWc : Continuous W := (continuous_expRpow hy0 (-k)).mul hv
  have hW0 : ∀ s, 0 < W s := fun s => mul_pos (Real.rpow_pos_of_pos (hyp s) _) (hv0 s)
  have hxc : Continuous fun s => (y + Real.exp s)⁻¹ :=
    (continuous_const.add Real.continuous_exp).inv₀ fun s => (hyp s).ne'
  refine eq_zero_of_moments hμ hxc (fun s _ t _ e =>
    Real.exp_injective (add_left_cancel (inv_injective e))) hWc hW0 fun m => ?_
  rw [← hm m y hy]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [hW]
  rw [Real.rpow_sub (hyp s), Real.rpow_natCast, inv_pow]
  ring

end EichlerKernel
