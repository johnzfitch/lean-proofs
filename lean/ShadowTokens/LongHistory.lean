/-
"Shadow Tokens: Mathematical Proofs", Section 1, the paragraph "Two ground states", and "Shadow KV",
Section 2: on long histories the recency-invariant mode `v_0` is no longer the best-kept mode of
`L_k`. The papers cite this from "Every Context Casts a Shadow", Remark 5.4, which gives the reason.

The proof has three steps. The function `f(x) = x/(x + λ)` is concave, so the fidelity of a unit
vector `v` is at most `f(⟨T v, v⟩)`. For `v_0` this quadratic form is at most
`m = ∫ K(u) e^{-|k-1||u|/2} du < σ̂(0)`, on every interval. For `v_n` with `n ≥ 1` the form tends to
`σ̂(0)`, because `v_n` is spread over the whole interval and its derivative tends to `0`; as all
eigenvalues are below `σ̂(0)`, the fidelity tends to `f(σ̂(0))`. On short histories the order is the
other one (`ground_best_kept_short`).

The library `ContextShadow` has the case `k > 1`, `n = 1` in the variable `t = log y`, with the same
argument (`ContextShadow.robin_crossing`). Here `k` is any positive number other than `1`, `n ≥ 1`
is arbitrary, and the statements are about `T_PT` and the modes of `L_k` on
`L²([ε, Y], y^{k-2} dy)`.
-/
import EichlerKernel.Limits
import EichlerKernel.Filter
import EichlerKernel.Schur
import ShadowTokens.Modes
import ShadowTokens.KernelModes
import ShadowTokens.Bounded
import ShadowTokens.Hierarchy

namespace ShadowTokens

open MeasureTheory Filter Topology Function Set EichlerKernel
open scoped InnerProductSpace

/-! ### Bounds for the fidelity of a unit vector -/

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H →L[ℝ] H} {σ : ℕ → ℝ} {ψ : ℕ → H} {lam : ℝ}

/-- The tangent to the concave function `x/(x + λ)` lies above the graph. -/
lemma fid_le_tangent (hl : 0 < lam) {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    fid x lam ≤ fid m lam + lam / (m + lam) ^ 2 * (x - m) := by
  have h1 : 0 < x + lam := by linarith
  have h2 : 0 < m + lam := by linarith
  have h3 : fid m lam + lam / (m + lam) ^ 2 * (x - m) - fid x lam =
      lam * (x - m) ^ 2 / ((m + lam) ^ 2 * (x + lam)) := by
    rw [fid, fid]; field_simp; ring
  have h4 : 0 ≤ lam * (x - m) ^ 2 / ((m + lam) ^ 2 * (x + lam)) := by positivity
  linarith

/-- **Jensen's inequality for the fidelity**: a unit vector `φ` is kept with a fidelity of at most
`f(⟨T φ, φ⟩)`, `f(x) = x/(x + λ)`. -/
theorem fidelity_le_fid_form (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) {φ : H} (hφ : ‖φ‖ = 1) :
    fidelity σ ψ lam φ ≤ fid ⟪T φ, φ⟫_ℝ lam := by
  have h1 := h.hasSum_inner_sq hc hi φ
  rw [hφ, one_pow] at h1
  have h2 := h.hasSum_form hc hs hi φ
  set m := ⟪T φ, φ⟫_ℝ
  have hm : 0 ≤ m := h2.nonneg fun n => mul_nonneg (h.pos n).le (sq_nonneg _)
  have h3 := (h1.mul_left (fid m lam)).add ((h2.sub (h1.mul_left m)).mul_left
    (lam / (m + lam) ^ 2))
  rw [mul_one, mul_one, sub_self, mul_zero, add_zero] at h3
  rw [h.fidelity_eq hc hs hi hl]
  refine hasSum_le (fun n => ?_) (h.hasSum_fidelity hc hs hi hl φ) h3
  have h4 := mul_le_mul_of_nonneg_right (fid_le_tangent hl (h.pos n).le hm)
    (sq_nonneg ⟪ψ n, φ⟫_ℝ)
  refine h4.trans (le_of_eq ?_)
  ring

/-- If all eigenvalues are at most `S`, a vector `φ` is kept with a fidelity of at least
`⟨T φ, φ⟩ / (S + λ)`. -/
theorem form_div_le_fidelity (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) {S : ℝ} (hS : ∀ n, σ n ≤ S)
    (φ : H) : ⟪T φ, φ⟫_ℝ / (S + lam) ≤ fidelity σ ψ lam φ := by
  rw [h.fidelity_eq hc hs hi hl]
  refine hasSum_le (fun n => ?_) ((h.hasSum_form hc hs hi φ).div_const (S + lam))
    (h.hasSum_fidelity hc hs hi hl φ)
  have h1 := h.pos n
  rw [mul_div_right_comm, fid]
  gcongr
  exact hS n

end Abstract

variable {k a b lam : ℝ}

/-! ### The form of the ground state -/

/-- `m = ∫ K(u) e^{-|k-1||u|/2} du`, with `K(u) = (2 cosh(u/2))^{-k}`: the quadratic form of `T_PT`
on the whole line at the profile of the ground state `v_0`. -/
noncomputable def groundForm (k : ℝ) : ℝ := ∫ u, ptFun k u * Real.exp (-(|k - 1| / 2 * |u|))

/-- `m < σ̂(0)` for `k ≠ 1`. -/
lemma groundForm_lt (hk : 0 < k) (hk1 : k ≠ 1) : groundForm k < symb k 0 := by
  have h0 : 0 < |k - 1| := abs_pos.2 (sub_ne_zero.2 hk1)
  have hi : Integrable fun u => ptFun k u * Real.exp (-(|k - 1| / 2 * |u|)) :=
    (integrable_ptFun hk).mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  rw [groundForm, ← integral_ptFun hk, ← sub_pos, ← integral_sub (integrable_ptFun hk) hi]
  have h1 : Continuous fun u => ptFun k u - ptFun k u * Real.exp (-(|k - 1| / 2 * |u|)) :=
    (continuous_ptFun k).sub ((continuous_ptFun k).mul (by fun_prop))
  refine integral_pos_of_integrable_nonneg_nonzero h1 ((integrable_ptFun hk).sub hi) (x := 1)
    (fun u => ?_) ?_
  · have h2 : Real.exp (-(|k - 1| / 2 * |u|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 (ptFun_pos k u).le
    simp only [Pi.zero_apply, sub_nonneg]
    linarith
  · have h2 : Real.exp (-(|k - 1| / 2 * |1|)) < 1 :=
      Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by rw [abs_one]; positivity))
    have h3 := mul_lt_mul_of_pos_left h2 (ptFun_pos k 1)
    rw [mul_one] at h3
    exact (sub_pos.2 h3).ne'

/-- The part of `K(u) e^{-|k-1||u|/2}` on the half-line `(k-1) u ≥ 0`. -/
noncomputable def halfKer (k u : ℝ) : ℝ :=
  if 0 ≤ (k - 1) * u then ptFun k u * Real.exp (-(|k - 1| / 2 * |u|)) else 0

lemma halfKer_nonneg (k u : ℝ) : 0 ≤ halfKer k u := by
  rw [halfKer]; split_ifs
  · exact (mul_pos (ptFun_pos k u) (Real.exp_pos _)).le
  · exact le_rfl

lemma halfKer_le (k u : ℝ) : halfKer k u ≤ ptFun k u := by
  rw [halfKer]; split_ifs
  · exact mul_le_of_le_one_right (ptFun_pos k u).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  · exact (ptFun_pos k u).le

@[fun_prop] lemma measurable_halfKer (k : ℝ) : Measurable (halfKer k) := by
  have := (continuous_ptFun k).measurable
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop)
    measurable_const

lemma integrable_halfKer (hk : 0 < k) : Integrable (halfKer k) :=
  (integrable_ptFun hk).mono' (by fun_prop) (Eventually.of_forall fun u => by
    rw [Real.norm_of_nonneg (halfKer_nonneg k u)]; exact halfKer_le k u)

lemma two_mul_integral_halfKer (hk : 0 < k) (hk1 : k ≠ 1) :
    2 * ∫ u, halfKer k u = groundForm k := by
  have h1 := integral_neg_eq_self (halfKer k) volume
  have h2 := integral_add (integrable_halfKer hk) (integrable_halfKer hk).comp_neg
  rw [h1, ← two_mul] at h2
  rw [← h2, groundForm]
  have h0 := sub_ne_zero.2 hk1
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with u hu
  have hu0 : u ≠ 0 := hu
  simp only [halfKer]
  rcases lt_or_gt_of_ne (mul_ne_zero h0 hu0) with h | h
  · rw [ite_eq_right (not_le.2 h), ite_eq_left (by nlinarith), ptFun_neg, abs_neg, zero_add]
  · rw [ite_eq_left h.le, ite_eq_right (by nlinarith), add_zero]

/-- The quadratic form of `T_PT` at the profile `v(t) = c e^{(k-1)t/2}` of the ground state is at
most `m ‖v‖²`, on every interval. -/
lemma qform_ground_le (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) (c : ℝ) :
    qform (lebI a b) (ptKer k) (fun t => c * Real.exp ((k - 1) * t / 2)) ≤
      groundForm k * ∫ t, (c * Real.exp ((k - 1) * t / 2)) ^ 2 ∂(lebI a b) := by
  have hμ := intervalMeasure_volume hab
  set v : ℝ → ℝ := fun t => c * Real.exp ((k - 1) * t / 2) with hv
  have hvc : Continuous v := by fun_prop
  have hv2 : MemLp v 2 (lebI a b) := hμ.memLp hvc
  have hK := hμ.sqKer (continuous_ptKer k)
  -- the pointwise inequality
  have key : ∀ t s : ℝ, ptKer k t s * (v t * v s) ≤
      halfKer k (t - s) * v t ^ 2 + halfKer k (s - t) * v s ^ 2 := by
    have h1 : ∀ t s : ℝ, 0 ≤ (k - 1) * (t - s) →
        ptKer k t s * (v t * v s) = halfKer k (t - s) * v t ^ 2 := by
      intro t s h
      have h2 : |k - 1| / 2 * |t - s| = (k - 1) * (t - s) / 2 := by
        rw [div_mul_eq_mul_div, ← abs_mul, abs_of_nonneg h]
      have h3 : v s = Real.exp (-((k - 1) * (t - s) / 2)) * v t := by
        change c * _ = _ * (c * _)
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; ring
      rw [halfKer, ite_eq_left h, h2, ptKer_eq_ptFun, h3]
      ring
    intro t s
    rcases le_total 0 ((k - 1) * (t - s)) with h | h
    · rw [h1 t s h]
      exact le_add_of_nonneg_right (mul_nonneg (halfKer_nonneg _ _) (sq_nonneg _))
    · rw [ptKer_symm, mul_comm (v t), h1 s t (by linarith)]
      exact le_add_of_nonneg_left (mul_nonneg (halfKer_nonneg _ _) (sq_nonneg _))
  have hi1 : Integrable (fun p : ℝ × ℝ => halfKer k (p.1 - p.2) * v p.1 ^ 2)
      ((lebI a b).prod (lebI a b)) := by
    refine (hv2.integrable_sq.comp_fst (lebI a b)).bdd_mul (c := (2 : ℝ) ^ (-k))
      ((measurable_halfKer k).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (halfKer_nonneg _ _)]
    exact (halfKer_le _ _).trans (ptKer_le hk.le p.1 p.2)
  have hi2 : Integrable (fun p : ℝ × ℝ => halfKer k (p.2 - p.1) * v p.2 ^ 2)
      ((lebI a b).prod (lebI a b)) := hi1.swap
  have h3 : ∫ p : ℝ × ℝ, halfKer k (p.1 - p.2) * v p.1 ^ 2 ∂((lebI a b).prod (lebI a b)) ≤
      (∫ u, halfKer k u) * ∫ t, v t ^ 2 ∂(lebI a b) := by
    rw [integral_prod _ hi1, ← integral_const_mul]
    refine integral_mono hi1.integral_prod_left (hv2.integrable_sq.const_mul _) fun t => ?_
    simp only
    rw [integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← integral_sub_left_eq_self (halfKer k) volume t]
    exact setIntegral_le_integral ((integrable_halfKer hk).comp_sub_left t)
      (Eventually.of_forall fun s => halfKer_nonneg _ _)
  have h4 : ∫ p : ℝ × ℝ, halfKer k (p.2 - p.1) * v p.2 ^ 2 ∂((lebI a b).prod (lebI a b)) =
      ∫ p : ℝ × ℝ, halfKer k (p.1 - p.2) * v p.1 ^ 2 ∂((lebI a b).prod (lebI a b)) :=
    integral_prod_swap (μ := lebI a b) (ν := lebI a b)
      fun p : ℝ × ℝ => halfKer k (p.1 - p.2) * v p.1 ^ 2
  rw [qform, form_eq_prod hK hv2 hv2]
  calc _ ≤ ∫ p : ℝ × ℝ, (halfKer k (p.1 - p.2) * v p.1 ^ 2 + halfKer k (p.2 - p.1) * v p.2 ^ 2)
        ∂((lebI a b).prod (lebI a b)) :=
        integral_mono (hK.integrable_form hv2 hv2) (hi1.add hi2) fun p => key p.1 p.2
    _ ≤ _ := by
        rw [integral_add hi1 hi2, h4, ← two_mul_integral_halfKer hk hk1]; linarith

/-! ### The form of a function with a small derivative -/

/-- The second moment `∫ u² K(u) du` of the kernel. -/
noncomputable def moment2 (k : ℝ) : ℝ := ∫ u, u ^ 2 * ptFun k u

lemma integrable_moment2 (hk : 0 < k) : Integrable fun u => u ^ 2 * ptFun k u := by
  have h1 : ∀ u : ℝ, u ^ 2 * ptFun k u ≤ 32 / k ^ 2 * Real.exp (-(k / 4) * |u|) := by
    intro u
    have h2 : (k / 4 * |u|) ^ 2 / 2 ≤ Real.exp (k / 4 * |u|) := by
      have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ k / 4 * |u|)
      have h3 : 0 ≤ k / 4 * |u| := by positivity
      linarith
    calc u ^ 2 * ptFun k u ≤ u ^ 2 * Real.exp (-(k / 2) * |u|) := by
          gcongr; exact ptFun_le_exp hk.le u
      _ = 32 / k ^ 2 * ((k / 4 * |u|) ^ 2 / 2) * Real.exp (-(k / 2) * |u|) := by
          rw [mul_pow, sq_abs]; field_simp; ring
      _ ≤ 32 / k ^ 2 * Real.exp (k / 4 * |u|) * Real.exp (-(k / 2) * |u|) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2 : Integrable fun u : ℝ => Real.exp (-(k / 4) * |u|) := by
    refine ((integrable_ptFun (half_pos hk)).const_mul (2 ^ (k / 2))).mono' (by fun_prop)
      (Eventually.of_forall fun u => ?_)
    have h3 : 2 * Real.cosh (u / 2) ≤ 2 * Real.exp (|u| / 2) := by
      have h4 := Real.exp_le_exp.2 (by linarith [le_abs_self u] : u / 2 ≤ |u| / 2)
      have h5 := Real.exp_le_exp.2 (by linarith [neg_abs_le u] : -(u / 2) ≤ |u| / 2)
      rw [Real.cosh_eq]; linarith
    have h6 := Real.rpow_le_rpow_of_nonpos (two_cosh_pos (u / 2)) h3
      (by linarith : -(k / 2) ≤ 0)
    rw [Real.mul_rpow two_pos.le (Real.exp_pos _).le, ← Real.exp_mul] at h6
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ptFun]
    calc Real.exp (-(k / 4) * |u|)
        = 2 ^ (k / 2) * (2 ^ (-(k / 2)) * Real.exp (|u| / 2 * -(k / 2))) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
          congr 1; ring
      _ ≤ _ := by gcongr
  exact (h2.const_mul _).mono' ((by fun_prop : Continuous fun u : ℝ => u ^ 2).mul
    (continuous_ptFun k)).aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (ptFun_pos k u).le)]; exact h1 u)

/-- For `u` continuous with `∫ u² = 1`, `u² ≤ B` and `(u(t) - u(s))² ≤ D (t - s)²` on `[a, b]`, the
quadratic form of `T_PT` is at least `σ̂(0) - 8B/k² - D (b - a) M/2`, `M = ∫ u² K(u) du`. -/
lemma qform_ge (hk : 0 < k) (hab : a < b) {u : ℝ → ℝ} (hu : Continuous u) {B D : ℝ}
    (hB : ∀ t ∈ Icc a b, u t ^ 2 ≤ B)
    (hD : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, (u t - u s) ^ 2 ≤ D * (t - s) ^ 2)
    (h1 : ∫ t, u t ^ 2 ∂(lebI a b) = 1) :
    symb k 0 - 8 / k ^ 2 * B - D * (b - a) * moment2 k / 2 ≤ qform (lebI a b) (ptKer k) u := by
  have hμ := intervalMeasure_volume hab
  have hu2 : MemLp u 2 (lebI a b) := hμ.memLp hu
  have hK := hμ.sqKer (continuous_ptKer k)
  set w : ℝ → ℝ := fun t => ∫ s, ptKer k t s ∂(lebI a b) with hw
  have hwc : Continuous w := by
    have := hμ.continuous_integral (continuous_ptKer k) (integrable_const (1 : ℝ))
    simpa using this
  have hwu : Integrable (fun t => w t * u t ^ 2) (lebI a b) := hμ.integrable (by fun_prop)
  obtain ⟨h2, h3⟩ := schur_identity (h := fun _ => 1) hK (ptKer_symm k) (memLp_const 1)
    (Eventually.of_forall fun _ => one_ne_zero)
    (Eventually.of_forall fun p => by simpa using (ptKer_pos k p.1 p.2).le)
    (Eventually.of_forall fun t => by simp only [mul_one]; rfl) hu2 hwu
  simp only [mul_one, div_one] at h2 h3
  -- the first term
  have hB0 : 0 ≤ B := (sq_nonneg _).trans (hB a ⟨le_rfl, hab.le⟩)
  have h4 : symb k 0 - 8 / k ^ 2 * B ≤ ∫ t, w t * u t ^ 2 ∂(lebI a b) := by
    have h5 : ∫ t, (symb k 0 - w t) * u t ^ 2 ∂(lebI a b) ≤
        ∫ t, (symb k 0 - w t) * B ∂(lebI a b) := by
      refine integral_mono_ae (hμ.integrable (by fun_prop)) (hμ.integrable (by fun_prop)) ?_
      filter_upwards [hμ.ae_mem] with t ht
      exact mul_le_mul_of_nonneg_left (hB t ht) (sub_nonneg.2 (row_lt hk t).le)
    have h6 : ∫ t, (symb k 0 - w t) * u t ^ 2 ∂(lebI a b) =
        symb k 0 - ∫ t, w t * u t ^ 2 ∂(lebI a b) := by
      simp_rw [sub_mul]
      rw [integral_sub (hu2.integrable_sq.const_mul _) hwu, integral_const_mul, h1, mul_one]
    have h7 : ∫ t, (symb k 0 - w t) ∂(lebI a b) ≤ 8 / k ^ 2 := by
      rw [integral_sub (integrable_const _) (hμ.integrable hwc), setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      have := block_ge hk hab
      linarith
    rw [h6, integral_mul_const] at h5
    have := mul_le_mul_of_nonneg_right h7 hB0
    linarith
  -- the second term
  have h8 : ∫ p : ℝ × ℝ, ptKer k p.1 p.2 * (u p.1 - u p.2) ^ 2 ∂((lebI a b).prod (lebI a b)) ≤
      D * (b - a) * moment2 k := by
    have hcm : Continuous fun p : ℝ × ℝ => ptKer k p.1 p.2 * (p.1 - p.2) ^ 2 :=
      (continuous_ptKer k).mul (by fun_prop)
    have hD0 : 0 ≤ D := by
      have := (sq_nonneg _).trans (hD a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩)
      have h9 : 0 < (a - b) ^ 2 := by have := (sub_neg.2 hab).ne; positivity
      exact nonneg_of_mul_nonneg_left this h9
    have hrow : ∀ t, ∫ s, ptKer k t s * (t - s) ^ 2 ∂(lebI a b) ≤ moment2 k := by
      intro t
      rw [moment2, ← integral_sub_left_eq_self (fun u => u ^ 2 * ptFun k u) volume t]
      simp_rw [ptKer_eq_ptFun, mul_comm (ptFun k _)]
      exact setIntegral_le_integral ((integrable_moment2 hk).comp_sub_left t)
        (Eventually.of_forall fun s => mul_nonneg (sq_nonneg _) (ptFun_pos _ _).le)
    have hi : Integrable (fun p : ℝ × ℝ => ptKer k p.1 p.2 * (p.1 - p.2) ^ 2)
        ((lebI a b).prod (lebI a b)) :=
      (hμ.sqKer (K := fun t s => ptKer k t s * (t - s) ^ 2) hcm).integrable one_le_two
    calc _ ≤ ∫ p : ℝ × ℝ, D * (ptKer k p.1 p.2 * (p.1 - p.2) ^ 2)
          ∂((lebI a b).prod (lebI a b)) := by
          refine integral_mono_ae h2 (hi.const_mul D) ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.ae_mem,
            Measure.quasiMeasurePreserving_snd.ae hμ.ae_mem] with p hp1 hp2
          have := mul_le_mul_of_nonneg_left (hD p.1 hp1 p.2 hp2) (ptKer_pos k p.1 p.2).le
          linarith
      _ = D * ∫ t, ∫ s, ptKer k t s * (t - s) ^ 2 ∂(lebI a b) ∂(lebI a b) := by
          rw [integral_const_mul, integral_prod _ hi]
      _ ≤ D * ∫ _t, moment2 k ∂(lebI a b) := by
          refine mul_le_mul_of_nonneg_left (integral_mono hi.integral_prod_left
            (integrable_const _) hrow) hD0
      _ = _ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
  rw [qform, h3]
  linarith

/-! ### The modes -/

/-- The normalized eigenfunction `v_n / ‖v_n‖` of `-∂_t² + V_0` on `[a, b]`. -/
noncomputable def robinUnit (k a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  robinMode k a (b - a) n t / √(∫ t in a..b, robinMode k a (b - a) n t ^ 2)

lemma continuous_robinMode (k a L : ℝ) (n : ℕ) : Continuous (robinMode k a L n) := by
  unfold robinMode
  split_ifs <;> fun_prop

lemma continuous_robinUnit (k a b : ℝ) (n : ℕ) : Continuous (robinUnit k a b n) :=
  (continuous_robinMode k a (b - a) n).div_const _

lemma integral_robinUnit_sq (k : ℝ) (hab : a < b) (n : ℕ) :
    ∫ t, robinUnit k a b n t ^ 2 ∂(lebI a b) = 1 := by
  have h := integral_robinMode_sq_pos k hab n
  rw [integral_lebI hab.le]
  simp only [robinUnit, div_pow]
  rw [intervalIntegral.integral_div, Real.sq_sqrt h.le, div_self h.ne']

/-- On `[a, b]`, `v_n² ≤ (2/L) ‖v_n‖²` for `n ≥ 1`. -/
lemma robinUnit_sq_le (k : ℝ) (hab : a < b) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    robinUnit k a b n t ^ 2 ≤ 2 / (b - a) := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := integral_robinMode_sq_pos k hab n
  rw [robinUnit, div_pow, Real.sq_sqrt h.le, div_le_iff₀ h, (robinMode_norms k hab).2 n hn,
    robinMode, ite_eq_right hn]
  set θ := n * Real.pi * (t - a) / (b - a)
  set r := (k - 1) * (b - a) / (2 * n * Real.pi) with hr
  have h1 : 2 / (b - a) * ((b - a) / 2 * (1 + (k - 1) ^ 2 * (b - a) ^ 2 /
      (4 * n ^ 2 * Real.pi ^ 2))) = 1 + r ^ 2 := by
    rw [hr]; field_simp; ring
  rw [h1]
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ - r * Real.cos θ)]

/-- `(v_n(t) - v_n(s))² ≤ (2/L) (nπ/L)² (t - s)² ‖v_n‖²` for `n ≥ 1`. -/
lemma robinUnit_sub_sq_le (k : ℝ) (hab : a < b) {n : ℕ} (hn : n ≠ 0) (t s : ℝ) :
    (robinUnit k a b n t - robinUnit k a b n s) ^ 2 ≤
      2 / (b - a) * (n * Real.pi / (b - a)) ^ 2 * (t - s) ^ 2 := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := integral_robinMode_sq_pos k hab n
  set c := 2 / (b - a) * (n * Real.pi / (b - a)) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set r := (k - 1) * (b - a) / (2 * n * Real.pi) with hr
  set ω := n * Real.pi / (b - a) with hω
  have hd : ∀ x, HasDerivAt (robinUnit k a b n)
      ((-Real.sin (ω * (x - a)) * ω + r * (Real.cos (ω * (x - a)) * ω)) /
        √(∫ t in a..b, robinMode k a (b - a) n t ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x => ω * (x - a)) ω x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul ω
    have h2 := (h1.cos.add (h1.sin.const_mul r)).div_const
      √(∫ t in a..b, robinMode k a (b - a) n t ^ 2)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    rw [robinUnit, robinMode, ite_eq_right hn]
    simp only [Pi.add_apply]
    rw [show n * Real.pi * (y - a) / (b - a) = ω * (y - a) by rw [hω]; ring]
  have h3 : ∀ x, ‖(-Real.sin (ω * (x - a)) * ω + r * (Real.cos (ω * (x - a)) * ω)) /
      √(∫ t in a..b, robinMode k a (b - a) n t ^ 2)‖ ≤ √c := by
    intro x
    refine Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt h.le, div_le_iff₀ h,
      (robinMode_norms k hab).2 n hn]
    set θ := ω * (x - a)
    have h1 : c * ((b - a) / 2 * (1 + (k - 1) ^ 2 * (b - a) ^ 2 /
        (4 * n ^ 2 * Real.pi ^ 2))) = ω ^ 2 * (1 + r ^ 2) := by
      rw [hr, hc]; field_simp; ring
    rw [h1]
    have h4 : (-Real.sin θ + r * Real.cos θ) ^ 2 ≤ 1 + r ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ + r * Real.sin θ)]
    calc _ = ω ^ 2 * (-Real.sin θ + r * Real.cos θ) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h5 := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => h3 x) (mem_univ s) (mem_univ t)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h5
  calc (robinUnit k a b n t - robinUnit k a b n s) ^ 2
      = |robinUnit k a b n t - robinUnit k a b n s| ^ 2 := (sq_abs _).symm
    _ ≤ (√c * |t - s|) ^ 2 := by gcongr
    _ = c * (t - s) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc0, sq_abs]

/-- The normalized mode as an element of `L²([a, b], dt)`. -/
noncomputable def robinL2 (k : ℝ) (hab : a < b) (n : ℕ) : Lp ℝ 2 (lebI a b) :=
  ((intervalMeasure_volume hab).memLp (continuous_robinUnit k a b n)).toLp _

lemma norm_robinL2 (k : ℝ) (hab : a < b) (n : ℕ) : ‖robinL2 k hab n‖ = 1 := by
  have h := norm_sq_toLp ((intervalMeasure_volume hab).memLp (continuous_robinUnit k a b n))
  rw [integral_robinUnit_sq k hab n] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

lemma inner_robinL2 (hab : a < b) (n : ℕ) :
    ⟪EichlerKernel.Top k 0 a b (robinL2 k hab n), robinL2 k hab n⟫_ℝ =
      qform (lebI a b) (ptKer k) (robinUnit k a b n) := by
  rw [EichlerKernel.Top, aKer_zero_eq]
  exact inner_intOp_toLp_self ((intervalMeasure_volume hab).sqKer (continuous_ptKer k)) _

/-- The fidelity `∑_j F_j |⟨v_n, ψ_j⟩|²`, `F_j = σ_j/(σ_j + λ)`, with which the reconstruction with
`T_PT` on `[a, b]` keeps the normalized mode `v_n` of the recency operator. -/
noncomputable def modeFid (k lam : ℝ) (hab : a < b) (n : ℕ) : ℝ :=
  fidelity (sigma k 0 a b) (psi k 0 a b) lam (robinL2 k hab n)

/-- **The fidelity of the recency-invariant mode is bounded away from `f(σ̂(0))`** on all histories:
it is at most `f(m)` with `f(x) = x/(x + λ)` and `m = ∫ K(u) e^{-|k-1||u|/2} du < σ̂(0)`. -/
theorem modeFid_zero_le (hk : 0 < k) (hk1 : k ≠ 1) (hl : 0 < lam) (hab : a < b) :
    modeFid k lam hab 0 ≤ fid (groundForm k) lam := by
  refine (fidelity_le_fid_form (eigenSeq_sigma hk hab 0) (Top_isCompact k 0 a b)
    (Top_isSymmetric k 0 a b) (fun _ hu => Top_injective hk hab hu) hl
    (norm_robinL2 k hab 0)).trans ?_
  have h0 : 0 ≤ ⟪EichlerKernel.Top k 0 a b (robinL2 k hab 0), robinL2 k hab 0⟫_ℝ :=
    (Top_inner_pos hk hab 0 (norm_ne_zero_iff.1 (by rw [norm_robinL2]; exact one_ne_zero))).le
  refine fid_le_fid hl h0 ?_
  set N := √(∫ t in a..b, robinMode k a (b - a) 0 t ^ 2)
  have h1 : robinUnit k a b 0 = fun t =>
      Real.exp (-((k - 1) * a / 2)) / N * Real.exp ((k - 1) * t / 2) := by
    funext t
    rw [robinUnit, robinMode, ite_eq_left rfl, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; ring
  have h2 := qform_ground_le hk hk1 hab (Real.exp (-((k - 1) * a / 2)) / N)
  have h3 := integral_robinUnit_sq k hab 0
  rw [h1] at h3
  rw [h3, mul_one] at h2
  rwa [inner_robinL2, h1]

/-- A lower bound for the fidelity of `v_n`, `n ≥ 1`, with `L = b - a` and `M = ∫ u² K(u) du`. -/
theorem le_modeFid (hk : 0 < k) (hl : 0 < lam) (hab : a < b) {n : ℕ} (hn : n ≠ 0) :
    (symb k 0 - 16 / (k ^ 2 * (b - a)) - (n * Real.pi / (b - a)) ^ 2 * moment2 k) /
      (symb k 0 + lam) ≤ modeFid k lam hab n := by
  have hL : 0 < b - a := sub_pos.2 hab
  have h0 := symb_pos hk 0
  refine le_trans ?_ (form_div_le_fidelity (eigenSeq_sigma hk hab 0) (Top_isCompact k 0 a b)
    (Top_isSymmetric k 0 a b) (fun _ hu => Top_injective hk hab hu) hl
    (fun n => (sigma_lt_symb hk hab n).le) (robinL2 k hab n))
  have h1 := qform_ge hk hab (continuous_robinUnit k a b n)
    (fun t _ => robinUnit_sq_le k hab hn t) (fun t _ s _ => robinUnit_sub_sq_le k hab hn t s)
    (integral_robinUnit_sq k hab n)
  rw [inner_robinL2]
  gcongr
  refine le_trans (le_of_eq ?_) h1
  field_simp
  ring

/-- The fidelity of every unit vector is below `f(σ̂(0))`. -/
lemma modeFid_lt (hk : 0 < k) (hl : 0 < lam) (hab : a < b) (n : ℕ) :
    modeFid k lam hab n < fid (symb k 0) lam :=
  ((eigenSeq_sigma hk hab 0).fidelity_le (Top_isCompact k 0 a b) (Top_isSymmetric k 0 a b)
    (fun _ hu => Top_injective hk hab hu) hl (norm_robinL2 k hab n)).trans_lt
      (fid_lt_fid hl (sigma_pos hk hab 0 0).le (sigma_lt_symb hk hab 0))

/-- The fidelity of `v_n`, `n ≥ 1`, tends to `f(σ̂(0))`: for every `c < f(σ̂(0))` it is above `c` on
all intervals that are long enough. -/
theorem modeFid_eventually_gt (hk : 0 < k) (hl : 0 < lam) {n : ℕ} (hn : n ≠ 0) {c : ℝ}
    (hc : c < fid (symb k 0) lam) :
    ∃ L₀ : ℝ, ∀ {a b : ℝ} (hab : a < b), L₀ ≤ b - a → c < modeFid k lam hab n := by
  have h1 : Tendsto (fun L : ℝ => (symb k 0 - 16 / (k ^ 2 * L) -
      (n * Real.pi / L) ^ 2 * moment2 k) / (symb k 0 + lam)) atTop
      (𝓝 ((symb k 0 - 0 - 0 ^ 2 * moment2 k) / (symb k 0 + lam))) := by
    have h2 : Tendsto (fun L : ℝ => 16 / (k ^ 2 * L)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
    have h3 : Tendsto (fun L : ℝ => n * Real.pi / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact ((tendsto_const_nhds.sub h2).sub ((h3.pow 2).mul_const _)).div_const _
  rw [sub_zero, zero_pow two_ne_zero, zero_mul, sub_zero] at h1
  obtain ⟨L₀, hL⟩ := eventually_atTop.1 (h1.eventually (lt_mem_nhds hc))
  exact ⟨L₀, fun hab h => (hL _ h).trans_le (le_modeFid hk hl hab hn)⟩

/-- **On long histories `v_0` is no longer the best-kept mode.** Let `k ≠ 1`, `λ > 0` and `n ≥ 1`.
There is a length `L₀` such that on every interval `[a, b]` with `b - a ≥ L₀` the fidelity of the
recency-invariant mode `v_0` is below the fidelity of `v_n`, in particular of `v_1`. -/
theorem modeFid_zero_lt (hk : 0 < k) (hk1 : k ≠ 1) (hl : 0 < lam) {n : ℕ} (hn : n ≠ 0) :
    ∃ L₀ : ℝ, ∀ {a b : ℝ} (hab : a < b), L₀ ≤ b - a →
      modeFid k lam hab 0 < modeFid k lam hab n := by
  have h0 : 0 ≤ groundForm k := integral_nonneg fun u =>
    (mul_pos (ptFun_pos k u) (Real.exp_pos _)).le
  obtain ⟨L₀, h⟩ := modeFid_eventually_gt hk hl hn (fid_lt_fid hl h0 (groundForm_lt hk hk1))
  exact ⟨L₀, fun hab hL => (modeFid_zero_le hk hk1 hl hab).trans_lt (h hab hL)⟩

/-! ### Short histories -/

/-- `v_0` and `v_n`, `n ≥ 1`, are orthogonal. -/
lemma integral_robinUnit_zero_mul (k : ℝ) (hab : a < b) {n : ℕ} (hn : n ≠ 0) :
    ∫ t, robinUnit k a b 0 t * robinUnit k a b n t ∂(lebI a b) = 0 := by
  have h := RecencyOperator.integral_nmode_mul_nmode (RecencyOperator.shift k)
    (sub_pos.2 hab) 0 n
  rw [ite_eq_right (Ne.symm hn)] at h
  have h1 : ∀ n t, robinUnit k a b n t =
      RecencyOperator.nmode (RecencyOperator.shift k) (b - a) n (t - a) := fun n t => by
    rw [robinUnit, integral_robinMode_sq, robinMode_eq, RecencyOperator.nmode]
  rw [integral_lebI hab.le]
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_sub_right (fun t =>
    RecencyOperator.nmode (RecencyOperator.shift k) (b - a) 0 t *
      RecencyOperator.nmode (RecencyOperator.shift k) (b - a) n t) a, sub_self, h]

lemma robinUnit_zero (k a b t : ℝ) : robinUnit k a b 0 t =
    Real.exp ((k - 1) * (t - a) / 2) / √(∫ t in a..b, robinMode k a (b - a) 0 t ^ 2) := by
  rw [robinUnit, robinMode, ite_eq_left rfl]

lemma lebI_univ (hab : a < b) : (lebI a b).real univ = b - a := by
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)]

/-- The integral of `v_n`, `n ≥ 1`, is small on a short interval, because `v_n` is orthogonal to
`v_0`, which is nearly constant. -/
lemma sq_integral_robinUnit_le (k : ℝ) (hab : a < b) {n : ℕ} (hn : n ≠ 0) :
    (∫ t, robinUnit k a b n t ∂(lebI a b)) ^ 2 ≤
      (b - a) * (Real.exp (|k - 1| / 2 * (b - a)) - 1) ^ 2 := by
  have hμ := intervalMeasure_volume hab
  have hN := Real.sqrt_pos.2 (integral_robinMode_sq_pos k hab 0)
  have hc := continuous_robinUnit k a b n
  have h0 : ∫ t, Real.exp ((k - 1) * (t - a) / 2) * robinUnit k a b n t ∂(lebI a b) = 0 := by
    have h1 := integral_robinUnit_zero_mul k hab hn
    simp_rw [robinUnit_zero, div_mul_eq_mul_div] at h1
    rw [integral_div, div_eq_zero_iff] at h1
    exact h1.resolve_right hN.ne'
  have h1 : ∫ t, robinUnit k a b n t ∂(lebI a b) =
      ∫ t, robinUnit k a b n t * (1 - Real.exp ((k - 1) * (t - a) / 2)) ∂(lebI a b) := by
    have h2 : ∀ t, robinUnit k a b n t * (1 - Real.exp ((k - 1) * (t - a) / 2)) =
        robinUnit k a b n t - Real.exp ((k - 1) * (t - a) / 2) * robinUnit k a b n t :=
      fun t => by ring
    simp_rw [h2]
    rw [integral_sub (hμ.integrable hc) (hμ.integrable (by fun_prop)), h0, sub_zero]
  have h2 := integral_mul_sq_le (hμ.memLp hc)
    (hμ.memLp (by fun_prop : Continuous fun t => 1 - Real.exp ((k - 1) * (t - a) / 2)))
  rw [← h1, integral_robinUnit_sq k hab n, one_mul] at h2
  refine h2.trans ?_
  have h3 : ∀ᵐ t ∂(lebI a b), (1 - Real.exp ((k - 1) * (t - a) / 2)) ^ 2 ≤
      (Real.exp (|k - 1| / 2 * (b - a)) - 1) ^ 2 := by
    filter_upwards [hμ.ae_mem] with t ht
    have h4 : |(k - 1) * (t - a) / 2| ≤ |k - 1| / 2 * (b - a) := by
      rw [abs_div, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.1), abs_two, div_mul_eq_mul_div]
      gcongr; exact ht.2
    set x := (k - 1) * (t - a) / 2
    set y := |k - 1| / 2 * (b - a)
    have h5 := Real.exp_le_exp.2 ((le_abs_self x).trans h4)
    have h6 := Real.exp_le_exp.2 ((neg_le_abs x).trans h4)
    have h7 := Real.add_one_le_exp x
    have h8 := Real.add_one_le_exp (-x)
    have h9 := Real.add_one_le_exp y
    have h10 : 0 ≤ y := (abs_nonneg x).trans h4
    have h11 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h12 := Real.exp_pos x
    rw [← sq_abs (1 - Real.exp x)]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, ?_⟩) 2
    nlinarith [sq_nonneg (Real.exp x - 1), Real.exp_pos (-x)]
  refine (integral_mono_ae (hμ.integrable (by fun_prop)) (integrable_const _) h3).trans ?_
  rw [integral_const, smul_eq_mul, lebI_univ hab]

/-- On `[a, b]` the kernel is between `K(b - a)` and `2^{-k}`. -/
lemma le_ptKer (hk : 0 < k) {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    ptFun k (b - a) ≤ ptKer k t s := by
  have h : |(t - s) / 2| ≤ |(b - a) / 2| :=
    abs_le_abs (by linarith [ht.2, hs.1]) (by linarith [ht.1, hs.2])
  refine Real.rpow_le_rpow_of_nonpos (two_cosh_pos _) ?_ (by linarith)
  gcongr
  exact Real.cosh_le_cosh.2 h

/-- An upper bound for the form of `T_PT` at `v_n`, `n ≥ 1`, on a short interval. -/
lemma qform_robinUnit_le (hk : 0 < k) (hab : a < b) {n : ℕ} (hn : n ≠ 0) :
    qform (lebI a b) (ptKer k) (robinUnit k a b n) ≤ (b - a) *
      (2 ^ (-k) * (Real.exp (|k - 1| / 2 * (b - a)) - 1) ^ 2 +
        (2 ^ (-k) - ptFun k (b - a))) := by
  have hμ := intervalMeasure_volume hab
  have hc := continuous_robinUnit k a b n
  have hu := hμ.memLp hc
  have hK := hμ.sqKer (continuous_ptKer k)
  have h1 := integral_robinUnit_sq k hab n
  set u := robinUnit k a b n
  set e := 2 ^ (-k) - ptFun k (b - a)
  have i1 : Integrable (fun p : ℝ × ℝ => (2 : ℝ) ^ (-k) * (u p.1 * u p.2))
      ((lebI a b).prod (lebI a b)) :=
    ((hu.integrable one_le_two).mul_prod (hu.integrable one_le_two)).const_mul _
  have i2 : Integrable (fun p : ℝ × ℝ => e / 2 * u p.1 ^ 2) ((lebI a b).prod (lebI a b)) :=
    (hu.integrable_sq.comp_fst _).const_mul _
  have i4 : Integrable (fun p : ℝ × ℝ => (2 : ℝ) ^ (-k) * (u p.1 * u p.2) + e / 2 * u p.1 ^ 2)
      ((lebI a b).prod (lebI a b)) := i1.add i2
  have i3 : Integrable (fun p : ℝ × ℝ => e / 2 * u p.2 ^ 2) ((lebI a b).prod (lebI a b)) :=
    (hu.integrable_sq.comp_snd _).const_mul _
  rw [qform, form_eq_prod hK hu hu]
  calc _ ≤ ∫ p : ℝ × ℝ, (2 ^ (-k) * (u p.1 * u p.2) + e / 2 * u p.1 ^ 2 + e / 2 * u p.2 ^ 2)
        ∂((lebI a b).prod (lebI a b)) := by
        refine integral_mono_ae (hK.integrable_form hu hu) (i4.add i3) ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.ae_mem,
          Measure.quasiMeasurePreserving_snd.ae hμ.ae_mem] with p hp1 hp2
        have h2 := le_ptKer hk hp1 hp2
        have h3 := ptKer_le hk.le p.1 p.2
        have h4 : (2 ^ (-k) - ptKer k p.1 p.2) * -(u p.1 * u p.2) ≤
            e * ((u p.1 ^ 2 + u p.2 ^ 2) / 2) := by
          calc _ ≤ (2 ^ (-k) - ptKer k p.1 p.2) * ((u p.1 ^ 2 + u p.2 ^ 2) / 2) :=
                mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u p.1 + u p.2)])
                  (sub_nonneg.2 h3)
            _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left h2 _) (by positivity)
        linarith
    _ = 2 ^ (-k) * (∫ t, u t ∂(lebI a b)) ^ 2 + e * (b - a) := by
        have h2 := integral_prod_mul (μ := lebI a b) (ν := lebI a b) u u
        rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, h2,
          integral_const_mul, integral_const_mul, integral_fun_fst (fun t => u t ^ 2),
          integral_fun_snd (fun t => u t ^ 2), h1, lebI_univ hab]
        simp only [smul_eq_mul]
        ring
    _ ≤ _ := by
        have h2 := mul_le_mul_of_nonneg_left (sq_integral_robinUnit_le k hab hn)
          (Real.rpow_pos_of_pos two_pos (-k)).le
        linarith

/-- A lower bound for the form of `T_PT` at `v_0` on a short interval. -/
lemma le_qform_robinUnit_zero (hk : 0 < k) (hab : a < b) :
    (b - a) * (ptFun k (b - a) * Real.exp (-(|k - 1| / 2 * (b - a)))) ≤
      qform (lebI a b) (ptKer k) (robinUnit k a b 0) := by
  have hμ := intervalMeasure_volume hab
  have hc := continuous_robinUnit k a b 0
  have hu := hμ.memLp hc
  have hK := hμ.sqKer (continuous_ptKer k)
  have h1 := integral_robinUnit_sq k hab 0
  have hN := Real.sqrt_pos.2 (integral_robinMode_sq_pos k hab 0)
  have hpos : ∀ t, 0 < robinUnit k a b 0 t := fun t => by
    rw [robinUnit_zero]; positivity
  -- the values of `v_0` on the interval are comparable
  have h2 : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b,
      Real.exp (-(|k - 1| / 2 * (b - a))) * robinUnit k a b 0 s ≤ robinUnit k a b 0 t := by
    intro t ht s hs
    rw [robinUnit_zero, robinUnit_zero, mul_div_assoc', ← Real.exp_add]
    gcongr
    have h3 : |(k - 1) * (s - t)| ≤ |k - 1| * (b - a) := by
      rw [abs_mul]; gcongr
      exact abs_le.2 ⟨by linarith [ht.2, hs.1], by linarith [ht.1, hs.2]⟩
    have := (le_abs_self _).trans h3
    linarith
  set u := robinUnit k a b 0
  set c := Real.exp (-(|k - 1| / 2 * (b - a)))
  have hI : 0 ≤ ∫ t, u t ∂(lebI a b) := integral_nonneg fun t => (hpos t).le
  have h3 : ∀ s ∈ Icc a b, (b - a) * c * u s ≤ ∫ t, u t ∂(lebI a b) := by
    intro s hs
    have h4 : ∫ _t, c * u s ∂(lebI a b) ≤ ∫ t, u t ∂(lebI a b) := by
      refine integral_mono_ae (integrable_const _) (hμ.integrable hc) ?_
      filter_upwards [hμ.ae_mem] with t ht using h2 t ht s hs
    rwa [integral_const, smul_eq_mul, lebI_univ hab, ← mul_assoc] at h4
  have h5 : (b - a) * c ≤ (∫ t, u t ∂(lebI a b)) ^ 2 := by
    have h6 : ∫ s, (b - a) * c * u s ^ 2 ∂(lebI a b) ≤
        ∫ s, u s * ∫ t, u t ∂(lebI a b) ∂(lebI a b) := by
      refine integral_mono_ae (hu.integrable_sq.const_mul _) ((hμ.integrable hc).mul_const _) ?_
      filter_upwards [hμ.ae_mem] with s hs
      have := mul_le_mul_of_nonneg_left (h3 s hs) (hpos s).le
      linarith
    rwa [integral_const_mul, h1, mul_one, integral_mul_const, ← sq] at h6
  rw [qform, form_eq_prod hK hu hu]
  calc _ = ptFun k (b - a) * ((b - a) * c) := by ring
    _ ≤ ptFun k (b - a) * (∫ t, u t ∂(lebI a b)) ^ 2 :=
        mul_le_mul_of_nonneg_left h5 (ptFun_pos _ _).le
    _ = ∫ p : ℝ × ℝ, ptFun k (b - a) * (u p.1 * u p.2) ∂((lebI a b).prod (lebI a b)) := by
        have h6 := integral_prod_mul (μ := lebI a b) (ν := lebI a b) u u
        rw [integral_const_mul, h6, sq]
    _ ≤ _ := by
        refine integral_mono_ae (((hu.integrable one_le_two).mul_prod
          (hu.integrable one_le_two)).const_mul _) (hK.integrable_form hu hu) ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.ae_mem,
          Measure.quasiMeasurePreserving_snd.ae hμ.ae_mem] with p hp1 hp2
        exact mul_le_mul_of_nonneg_right (le_ptKer hk hp1 hp2)
          (mul_pos (hpos p.1) (hpos p.2)).le

/-- **On short histories the order is the other one.** Let `λ > 0`. There is a length `L₁ > 0` such
that on every interval `[a, b]` with `b - a ≤ L₁` the fidelity of `v_0` is above the fidelity of
every other mode `v_n`. With `modeFid_zero_lt`: the order of the two fidelities depends on the
length of the interval. -/
theorem modeFid_lt_zero (hk : 0 < k) (hl : 0 < lam) :
    ∃ L₁ > 0, ∀ {a b : ℝ} (hab : a < b), b - a ≤ L₁ → ∀ n, n ≠ 0 →
      modeFid k lam hab n < modeFid k lam hab 0 := by
  have h2 : (0 : ℝ) < 2 ^ (-k) := Real.rpow_pos_of_pos two_pos _
  have hK0 : ptFun k 0 = 2 ^ (-k) := by simp [ptFun]
  -- the two bounds, divided by the length
  have hc1 : ContinuousAt (fun L : ℝ => (2 ^ (-k) * (Real.exp (|k - 1| / 2 * L) - 1) ^ 2 +
      (2 ^ (-k) - ptFun k L)) / lam) 0 := by
    have := continuous_ptFun k
    fun_prop
  have hc2 : ContinuousAt (fun L : ℝ => ptFun k L * Real.exp (-(|k - 1| / 2 * L)) /
      (2 ^ (-k) * L + lam)) 0 := by
    have := (continuous_ptFun k).continuousAt (x := (0 : ℝ))
    refine (this.mul (by fun_prop)).div (by fun_prop) (by simpa using hl.ne')
  have h0 : (2 ^ (-k) * (Real.exp (|k - 1| / 2 * 0) - 1) ^ 2 + (2 ^ (-k) - ptFun k 0)) / lam <
      ptFun k 0 * Real.exp (-(|k - 1| / 2 * 0)) / (2 ^ (-k) * 0 + lam) := by
    rw [hK0]; simp only [mul_zero, Real.exp_zero, sub_self, neg_zero, zero_add]
    norm_num
    positivity
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff.1 (hc1.eventually_lt hc2 h0)
  refine ⟨r / 2, by positivity, fun {a b} hab hL n hn => ?_⟩
  have hab0 : 0 < b - a := sub_pos.2 hab
  have h3 := hr1 (y := b - a) (by rw [Real.dist_eq, sub_zero, abs_of_pos hab0]; linarith)
  have hF := eigenSeq_sigma hk hab 0
  have h4 : modeFid k lam hab n ≤ (b - a) * ((2 ^ (-k) *
      (Real.exp (|k - 1| / 2 * (b - a)) - 1) ^ 2 + (2 ^ (-k) - ptFun k (b - a))) / lam) := by
    refine (fidelity_le_fid_form hF (Top_isCompact k 0 a b) (Top_isSymmetric k 0 a b)
      (fun _ hu => Top_injective hk hab hu) hl (norm_robinL2 k hab n)).trans ?_
    have h5 : 0 ≤ ⟪EichlerKernel.Top k 0 a b (robinL2 k hab n), robinL2 k hab n⟫_ℝ :=
      (Top_inner_pos hk hab 0 (norm_ne_zero_iff.1 (by rw [norm_robinL2]; exact one_ne_zero))).le
    have h6 := qform_robinUnit_le hk hab hn
    rw [← inner_robinL2 hab n] at h6
    rw [fid, mul_div_assoc']
    calc _ ≤ ⟪EichlerKernel.Top k 0 a b (robinL2 k hab n), robinL2 k hab n⟫_ℝ / lam := by
          gcongr; linarith
      _ ≤ _ := by gcongr
  have h7 : (b - a) * (ptFun k (b - a) * Real.exp (-(|k - 1| / 2 * (b - a))) /
      (2 ^ (-k) * (b - a) + lam)) ≤ modeFid k lam hab 0 := by
    refine le_trans ?_ (form_div_le_fidelity hF (Top_isCompact k 0 a b)
      (Top_isSymmetric k 0 a b) (fun _ hu => Top_injective hk hab hu) hl
      (fun n => sigma_le_length hk hab n) (robinL2 k hab 0))
    rw [mul_div_assoc', inner_robinL2]
    gcongr
    exact le_qform_robinUnit_zero hk hab
  exact h4.trans_lt ((mul_lt_mul_of_pos_left h3 hab0).trans_le h7)

/-! ### The statement in the coordinate `y` -/

section Recency

variable {ε Y : ℝ}

/-- The normalized eigenfunction `v_n` of `L_k` as an element of `L²([ε, Y], y^{k-2} dy)`. For
`n = 0` this is `ground`, the recency-invariant mode. -/
noncomputable def recMode (k : ℝ) (hε : 0 < ε) (hY : ε < Y) (n : ℕ) : Lp ℝ 2 (measK k ε Y) :=
  ((RecencyOperator.isL2Basis_phi (k := k) hε hY).memLp n).toLp _

lemma recMode_zero (hε : 0 < ε) (hY : ε < Y) : recMode k hε hY 0 = ground k hε hY := rfl

/-- The fidelity of `v_n` does not depend on the coordinate. -/
lemma form_recMode (hk : 0 < k) (hl : 0 < lam) (hε : 0 < ε) (hY : ε < Y) (n : ℕ) :
    ⟪filterOp (opB k ε Y) lam (recMode k hε hY n), recMode k hε hY n⟫_ℝ =
      modeFid k lam (Real.log_lt_log hε hY) n := by
  have hab := Real.log_lt_log hε hY
  have hS := isSubst_measK k hε hY
  obtain ⟨hc, hs, hp⟩ := opB_compact hk hε hY
  have hF := (eigenSeq_sigma hk hab 0).transfer hS.equiv
    (hS.equiv_intOp (sqKer_kerB hk.le hε hY) (sqKer_aKer k 0 _ _) (aKer_zero_eq_kerB k))
  have h1 : hS.equiv (recMode k hε hY n) = robinL2 k hab n := by
    refine Lp.ext ((hS.equiv_ae _).trans (EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm))
    have h2 : recMode k hε hY n =ᵐ[measK k ε Y] RecencyOperator.phi k ε Y n := MemLp.coeFn_toLp _
    filter_upwards [hS.ae_iff.1 h2] with t ht
    rw [substFun, ht, phi_eq_robinMode hε hY n (Real.exp_pos t), Real.log_exp, ← Real.exp_mul,
      ← mul_assoc, ← Real.exp_add, robinUnit]
    rw [show (k - 1) * t / 2 + t * -((k - 1) / 2) = 0 by ring, Real.exp_zero, one_mul]
  rw [← EigenSeq.fidelity_eq (T := opB k ε Y) hF hc hs (eq_zero_of_form_pos hp) hl, modeFid,
    fidelity, fidelity, ← h1]
  refine tsum_congr fun j => ?_
  rw [comp_apply, ← hS.equiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

/-- **"On long histories `v_0` is no longer the best-kept mode"** ("Shadow KV", Section 2; "Shadow
Tokens: Mathematical Proofs", Section 1). Let `k > 0`, `k ≠ 1` and `λ > 0`, and let `n ≥ 1`, for
example `n = 1`. There is a length `L₀` such that for every history `[ε, Y]` with
`log(Y/ε) ≥ L₀` the filter `T_PT (T_PT + λ)⁻¹` keeps the recency-invariant mode `v_0` of `L_k`
with a smaller fidelity `⟨T_PT (T_PT + λ)⁻¹ v, v⟩ = ∑_j F_j |⟨v, ψ_j⟩|²` than `v_n`. The value
`8.5` of `L₀` for `k = 3/2`, `λ = 0.1`, `n = 1` is numerical and is not proved. -/
theorem ground_not_best_kept (hk : 0 < k) (hk1 : k ≠ 1) (hl : 0 < lam) {n : ℕ} (hn : n ≠ 0) :
    ∃ L₀ : ℝ, ∀ {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y), L₀ ≤ Real.log (Y / ε) →
      ⟪filterOp (opB k ε Y) lam (ground k hε hY), ground k hε hY⟫_ℝ <
        ⟪filterOp (opB k ε Y) lam (recMode k hε hY n), recMode k hε hY n⟫_ℝ := by
  obtain ⟨L₀, h⟩ := modeFid_zero_lt hk hk1 hl hn
  refine ⟨L₀, fun {ε Y} hε hY hL => ?_⟩
  rw [← recMode_zero, form_recMode hk hl, form_recMode hk hl]
  exact h _ (by rwa [Real.log_div (hε.trans hY).ne' hε.ne'] at hL)

/-- **The limits behind the crossing** ("Every Context Casts a Shadow", Remark 5.4). Let
`f(x) = x/(x + λ)`. The fidelity of `v_0` is at most `f(m) < f(σ̂(0))` on every history, where
`m = ∫ (2cosh(u/2))^{-k} e^{-|k-1||u|/2} du`. The fidelity of `v_n`, `n ≥ 1`, is below `f(σ̂(0))`
and tends to `f(σ̂(0))` as `log(Y/ε) → ∞`. -/
theorem long_history_limits (hk : 0 < k) (hk1 : k ≠ 1) (hl : 0 < lam) :
    fid (groundForm k) lam < fid (symb k 0) lam ∧
      (∀ {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y),
        ⟪filterOp (opB k ε Y) lam (ground k hε hY), ground k hε hY⟫_ℝ ≤
          fid (groundForm k) lam) ∧
      ∀ {n : ℕ}, n ≠ 0 → ∀ c < fid (symb k 0) lam, ∃ L₀ : ℝ,
        ∀ {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y), L₀ ≤ Real.log (Y / ε) →
          c < ⟪filterOp (opB k ε Y) lam (recMode k hε hY n), recMode k hε hY n⟫_ℝ ∧
          ⟪filterOp (opB k ε Y) lam (recMode k hε hY n), recMode k hε hY n⟫_ℝ <
            fid (symb k 0) lam := by
  refine ⟨fid_lt_fid hl (integral_nonneg fun u => (mul_pos (ptFun_pos k u) (Real.exp_pos _)).le)
    (groundForm_lt hk hk1), fun {ε Y} hε hY => ?_, fun {n} hn c hc => ?_⟩
  · rw [← recMode_zero, form_recMode hk hl]
    exact modeFid_zero_le hk hk1 hl _
  · obtain ⟨L₀, h⟩ := modeFid_eventually_gt hk hl hn hc
    refine ⟨L₀, fun {ε Y} hε hY hL => ?_⟩
    rw [form_recMode hk hl]
    exact ⟨h _ (by rwa [Real.log_div (hε.trans hY).ne' hε.ne'] at hL), modeFid_lt hk hl _ n⟩

/-- **Short histories.** There is a length `L₁ > 0` such that for every history with
`log(Y/ε) ≤ L₁` the recency-invariant mode `v_0` is kept with a larger fidelity than every other
mode `v_n` of `L_k`. So for `k ≠ 1` the order of the fidelities of `v_0` and `v_1` changes with the
length of the history. -/
theorem ground_best_kept_short (hk : 0 < k) (hl : 0 < lam) :
    ∃ L₁ > 0, ∀ {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y), Real.log (Y / ε) ≤ L₁ → ∀ n, n ≠ 0 →
      ⟪filterOp (opB k ε Y) lam (recMode k hε hY n), recMode k hε hY n⟫_ℝ <
        ⟪filterOp (opB k ε Y) lam (ground k hε hY), ground k hε hY⟫_ℝ := by
  obtain ⟨L₁, h0, h⟩ := modeFid_lt_zero hk hl
  refine ⟨L₁, h0, fun {ε Y} hε hY hL n hn => ?_⟩
  rw [← recMode_zero, form_recMode hk hl, form_recMode hk hl]
  exact h _ (by rwa [Real.log_div (hε.trans hY).ne' hε.ne'] at hL) n hn

end Recency

end ShadowTokens
