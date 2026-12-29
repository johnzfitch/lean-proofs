/-
"Shadow Tokens: Mathematical Proofs", the proof of Lemma 7.5 and the formula after Theorem 7.6: the
derivative of the symbol `σ̂(ξ) = |Γ(k/2 + iξ)|² / Γ(k)` in terms of the digamma function, the
series for the imaginary part of the digamma function, and the size of `σ̂(ξ)` for large `|ξ|`.
"Shadow KV", Sections 5 and 7.2, uses the same formulas.

Mathlib has the digamma function `ψ = Γ'/Γ` but not its series, and it does not have Stirling's
formula for the complex Gamma function. Both formulas are proved here from Euler's product. The
series is the derivative of the logarithm of the product, term by term. For the asymptotic formula
`|Γ(x + iξ)|²` is compared with `|Γ(1/2 + iξ)|² = π / cosh(πξ)`: with `h(u) = log(u² + ξ²)` the
logarithm of the quotient is `(2x - 1) log|ξ| - ∑_j a_j`, where
`a_j = h(x + j) - h(1/2 + j) - (x - 1/2) (h(j + 1) - h(j))`, and `|a_j| ≤ C/(j² + ξ²)`.
-/
import EichlerKernel.Symbol
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

namespace ShadowTokens

open Filter Topology EichlerKernel
open Complex (Gamma I digamma GammaSeq)

/-! ### Euler's product for `log |Γ(x + iξ)|²` -/

lemma sq_add_pos {x : ℝ} (hx : 0 < x) (ξ : ℝ) (j : ℕ) : 0 < (x + j) ^ 2 + ξ ^ 2 := by positivity

/-- Euler's product: `log |Γ(x + iξ)|²` is the limit of
`2x log n + 2 log n! - ∑_{j ≤ n} log((x + j)² + ξ²)`. -/
lemma tendsto_log_norm_Gamma {x : ℝ} (hx : 0 < x) (ξ : ℝ) :
    Tendsto (fun n : ℕ => 2 * x * Real.log n + 2 * Real.log n.factorial -
      ∑ j ∈ Finset.range (n + 1), Real.log ((x + j) ^ 2 + ξ ^ 2)) atTop
      (𝓝 (Real.log (‖Gamma (x + ξ * I)‖ ^ 2))) := by
  have h0 : ‖Gamma (x + ξ * I)‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 (Gamma_ne hx ξ); positivity
  refine (((Complex.GammaSeq_tendsto_Gamma (x + ξ * I)).norm.pow 2).log h0).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ‖(n : ℂ) ^ (x + ξ * I : ℂ)‖ = (n : ℝ) ^ x := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn', re_arg]
  have e2 : ∀ j : ℕ, ‖(x + ξ * I + j : ℂ)‖ ^ 2 = (x + j) ^ 2 + ξ ^ 2 := fun j => by
    rw [show (x + ξ * I + j : ℂ) = ((x + j : ℝ) : ℂ) + ξ * I by push_cast; ring,
      Complex.sq_norm, Complex.normSq_add_mul_I]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hp := Real.rpow_pos_of_pos hn' x
  rw [GammaSeq, norm_div, norm_mul, e, norm_prod, div_pow, ← Finset.prod_pow, Complex.norm_natCast]
  simp_rw [e2]
  rw [Real.log_div (by positivity) (Finset.prod_ne_zero_iff.2 fun j _ =>
    (sq_add_pos hx ξ j).ne'), Real.log_prod fun j _ => (sq_add_pos hx ξ j).ne', Real.log_pow,
    Real.log_mul hp.ne' hf.ne', Real.log_rpow hn']
  push_cast; ring

lemma summable_inv_sq (x : ℝ) : Summable fun j : ℕ => 1 / (x + j) ^ 2 := by
  have h := (Real.summable_one_div_nat_add_rpow x 2).2 one_lt_two
  refine h.congr fun j => ?_
  rw [Real.rpow_two, sq_abs, add_comm]

lemma summable_im_digamma {x : ℝ} (hx : 0 < x) (ξ : ℝ) :
    Summable fun j : ℕ => ξ / ((j + x) ^ 2 + ξ ^ 2) := by
  refine .of_norm_bounded ((summable_inv_sq x).mul_left |ξ|) fun j => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (j + x) ^ 2 + ξ ^ 2),
    mul_one_div, add_comm (j : ℝ)]
  gcongr
  nlinarith [sq_nonneg ξ]

/-- The derivative of `log |Γ(x + iξ)|²` in `ξ`, term by term in Euler's product. -/
theorem hasDerivAt_log_norm_Gamma {x : ℝ} (hx : 0 < x) (ξ : ℝ) :
    HasDerivAt (fun ξ : ℝ => Real.log (‖Gamma (x + ξ * I)‖ ^ 2))
      (-2 * ∑' j : ℕ, ξ / ((j + x) ^ 2 + ξ ^ 2)) ξ := by
  set R := |ξ| + 1
  have hu : TendstoUniformlyOn (fun (N : ℕ) (t : ℝ) => ∑ j ∈ Finset.range N,
      -2 * (t / ((j + x) ^ 2 + t ^ 2))) (fun t => ∑' j : ℕ, -2 * (t / ((j + x) ^ 2 + t ^ 2)))
      atTop (Set.Ioo (-R) R) := by
    refine tendstoUniformlyOn_tsum_nat ((summable_inv_sq x).mul_left (2 * R)) fun j t ht => ?_
    have ht' : |t| ≤ R := (abs_lt.2 ht).le
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < (j + x) ^ 2 + t ^ 2), abs_neg, abs_two, mul_assoc,
      mul_one_div, add_comm (j : ℝ)]
    gcongr
    nlinarith [sq_nonneg t]
  have h := hasDerivAt_of_tendstoUniformlyOn (l := atTop) (x := ξ) isOpen_Ioo
    (f := fun (n : ℕ) (t : ℝ) => 2 * x * Real.log n + 2 * Real.log n.factorial -
      ∑ j ∈ Finset.range (n + 1), Real.log ((x + j) ^ 2 + t ^ 2))
    (fun v hv => (tendsto_add_atTop_nat 1).eventually (hu v hv))
    (.of_forall fun n t _ => ?_) (fun t _ => tendsto_log_norm_Gamma hx t)
    (abs_lt.1 (lt_add_one |ξ|))
  · rwa [tsum_mul_left] at h
  · have h1 : ∀ j ∈ Finset.range (n + 1), HasDerivAt
        (fun t : ℝ => Real.log ((x + j) ^ 2 + t ^ 2)) (2 * t / ((x + j) ^ 2 + t ^ 2)) t :=
      fun j _ => by
        have h2 := ((hasDerivAt_pow 2 t).const_add ((x + j) ^ 2)).log (sq_add_pos hx t j).ne'
        simpa using h2
    refine ((HasDerivAt.fun_sum h1).const_sub _).congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (j : ℝ)]; ring

/-- The derivative of `log |Γ(x + iξ)|²` in `ξ` is
`-2 Im ψ(x + iξ)`, with the digamma function `ψ = Γ'/Γ`. -/
theorem hasDerivAt_log_norm_Gamma_digamma {x : ℝ} (hx : 0 < x) (ξ : ℝ) :
    HasDerivAt (fun ξ : ℝ => Real.log (‖Gamma (x + ξ * I)‖ ^ 2))
      (-2 * (digamma (x + ξ * I)).im) ξ := by
  have hne : ∀ m : ℕ, (x + ξ * I : ℂ) ≠ -m := fun m h => by
    have h1 := congrArg Complex.re h
    rw [re_arg, Complex.neg_re, Complex.natCast_re] at h1
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hG := (Complex.differentiableAt_Gamma _ hne).hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (x + t * I : ℂ)) I ξ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := ξ)).mul_const I).const_add (x : ℂ)
  have h2 := (hG.scomp ξ h1).norm_sq
  have h0 := Gamma_ne hx ξ
  have h3 := h2.log (by simpa using h0)
  refine h3.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [Complex.inner, digamma, logDeriv_apply, div_eq_iff (by simpa using h0), smul_eq_mul,
    ← Complex.normSq_eq_norm_sq]
  set A := Gamma (x + ξ * I)
  set B := deriv Gamma (x + ξ * I)
  have hA : Complex.normSq A ≠ 0 := by simpa using h0
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, Complex.div_im]
  field_simp
  ring

/-- `Im ψ(x + iξ) = ∑_{n ≥ 0} ξ/((n + x)² + ξ²)` for `x > 0`. -/
theorem im_digamma_series {x : ℝ} (hx : 0 < x) (ξ : ℝ) :
    HasSum (fun n : ℕ => ξ / ((n + x) ^ 2 + ξ ^ 2)) (digamma (x + ξ * I)).im := by
  have h := (hasDerivAt_log_norm_Gamma_digamma hx ξ).unique (hasDerivAt_log_norm_Gamma hx ξ)
  rw [mul_right_injective₀ (by norm_num : (-2 : ℝ) ≠ 0) h]
  exact (summable_im_digamma hx ξ).hasSum

/-- **Formula (7)**, in the proof of Lemma 7.5: `(d/dξ) log σ̂(ξ) = -2 Im ψ(k/2 + iξ)` for
`σ̂(ξ) = |Γ(k/2 + iξ)|² / Γ(k)`, where `ψ = Γ'/Γ` is the digamma function. -/
theorem deriv_log_symbol {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    HasDerivAt (fun ξ : ℝ => Real.log (‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k))
      (-2 * (digamma (k / 2 + ξ * I)).im) ξ := by
  have h := (hasDerivAt_log_norm_Gamma_digamma (half_pos hk) ξ).sub_const (Real.log (Real.Gamma k))
  have e : ((k / 2 : ℝ) : ℂ) = k / 2 := by push_cast; rfl
  rw [e] at h
  refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
  have h0 : ‖Gamma (k / 2 + t * I)‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 (Gamma_ne (half_pos hk) t)
    rw [e] at this
    positivity
  exact Real.log_div h0 (Real.Gamma_pos_of_pos hk).ne'

/-- **Formula (8)**, in the proof of Lemma 7.5: `Im ψ(k/2 + iξ) = ∑_{n ≥ 0} ξ/((n + k/2)² + ξ²)`,
and this is positive for `ξ > 0`. -/
theorem im_digamma {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    HasSum (fun n : ℕ => ξ / ((n + k / 2) ^ 2 + ξ ^ 2)) (digamma (k / 2 + ξ * I)).im ∧
      (0 < ξ → 0 < (digamma (k / 2 + ξ * I)).im) := by
  have h := im_digamma_series (half_pos hk) ξ
  rw [show ((k / 2 : ℝ) : ℂ) = k / 2 by push_cast; rfl] at h
  refine ⟨h, fun hξ => ?_⟩
  rw [← h.tsum_eq]
  exact h.summable.tsum_pos (fun n => by positivity) 0 (by positivity)

/-! ### The size of `|Γ(x + iξ)|` for large `ξ` -/

/-- The derivative `2v/(v² + ξ²)` of `log(v² + ξ²)` changes by at most `2|v - w|/(m² + ξ²)` between
two points `v, w ≥ m`. -/
lemma abs_slope_sub_le {m v w ξ : ℝ} (hm : 0 ≤ m) (hv : m ≤ v) (hw : m ≤ w) (hξ : ξ ≠ 0) :
    |2 * v / (v ^ 2 + ξ ^ 2) - 2 * w / (w ^ 2 + ξ ^ 2)| ≤ 2 * |v - w| / (m ^ 2 + ξ ^ 2) := by
  have h0 : 0 < ξ ^ 2 := by positivity
  have h1 : 0 < v ^ 2 + ξ ^ 2 := by positivity
  have h2 : 0 < w ^ 2 + ξ ^ 2 := by positivity
  have h3 : 0 < m ^ 2 + ξ ^ 2 := by positivity
  have hv2 : m ^ 2 ≤ v ^ 2 := by gcongr
  have hw2 : m ^ 2 ≤ w ^ 2 := by gcongr
  have hvw : m ^ 2 ≤ v * w := by nlinarith
  have e : 2 * v / (v ^ 2 + ξ ^ 2) - 2 * w / (w ^ 2 + ξ ^ 2) =
      2 * (v - w) * (ξ ^ 2 - v * w) / ((v ^ 2 + ξ ^ 2) * (w ^ 2 + ξ ^ 2)) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_mul, abs_two, abs_of_pos (mul_pos h1 h2),
    div_le_div_iff₀ (mul_pos h1 h2) h3, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h4 : |ξ ^ 2 - v * w| ≤ v * w + ξ ^ 2 :=
    abs_le.2 ⟨by nlinarith, by nlinarith [mul_nonneg (hm.trans hv) (hm.trans hw)]⟩
  refine (mul_le_mul_of_nonneg_right h4 h3.le).trans ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hvw) h0.le, mul_nonneg (sub_nonneg.2 hv2) (sq_nonneg w),
    mul_nonneg h0.le (sq_nonneg (v - w)), mul_nonneg (sub_nonneg.2 hvw) (sub_nonneg.2 hvw),
    mul_nonneg (sub_nonneg.2 hvw) (sq_nonneg m), mul_nonneg h0.le (sub_nonneg.2 hv2),
    mul_nonneg h0.le (sub_nonneg.2 hw2), mul_nonneg (sq_nonneg m) (sub_nonneg.2 hw2),
    mul_nonneg (mul_nonneg (hm.trans hv) (hm.trans hw)) (sub_nonneg.2 hvw)]

/-- The term number `j` in the comparison of `|Γ(x + iξ)|²` with `|Γ(1/2 + iξ)|²`. -/
noncomputable def cmpTerm (x ξ : ℝ) (j : ℕ) : ℝ :=
  Real.log ((x + j) ^ 2 + ξ ^ 2) - Real.log ((1 / 2 + j) ^ 2 + ξ ^ 2) -
    (x - 1 / 2) * (Real.log (((j + 1 : ℕ) : ℝ) ^ 2 + ξ ^ 2) - Real.log ((j : ℝ) ^ 2 + ξ ^ 2))

/-- `|a_j| ≤ C/(j² + ξ²)`, by the mean value theorem. -/
lemma abs_cmpTerm_le {x : ℝ} (hx : 0 < x) {ξ : ℝ} (hξ : ξ ≠ 0) (j : ℕ) :
    |cmpTerm x ξ j| ≤ 2 * |x - 1 / 2| * max x 1 * (1 / ((j : ℝ) ^ 2 + ξ ^ 2)) := by
  have h0 : 0 < ξ ^ 2 := by positivity
  set X := max x 1 with hX
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  set h : ℝ → ℝ := fun w => Real.log ((w + j) ^ 2 + ξ ^ 2) with hh
  have hd : ∀ w, HasDerivAt h (2 * (w + j) / ((w + j) ^ 2 + ξ ^ 2)) w := fun w => by
    have h1 : HasDerivAt (fun w : ℝ => (w + j) ^ 2 + ξ ^ 2) (2 * (w + j)) w := by
      simpa using! (((hasDerivAt_id w).add_const (j : ℝ)).pow 2).add_const (ξ ^ 2)
    exact h1.log (by positivity)
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope h _ (zero_lt_one' ℝ)
    (fun w _ => (hd w).continuousAt.continuousWithinAt) fun w _ => hd w
  rw [sub_zero, div_one] at hc'
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun w => h w - w * (h 1 - h 0))
    (f' := fun w => 2 * (w + j) / ((w + j) ^ 2 + ξ ^ 2) - 2 * (c + j) / ((c + j) ^ 2 + ξ ^ 2))
    (C := 2 * X * (1 / ((j : ℝ) ^ 2 + ξ ^ 2))) (s := Set.Icc 0 X) (x := 1 / 2) (y := x)
    (fun w _ => by
      have h1 := (hd w).fun_sub ((hasDerivAt_id' w).mul_const (h 1 - h 0))
      exact (h1.congr_deriv (by rw [one_mul, hc'])).hasDerivWithinAt) (fun w hw => ?_)
    (convex_Icc _ _)
    ⟨by norm_num, (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (le_max_right _ _)⟩
    ⟨hx.le, le_max_left _ _⟩
  · have e : cmpTerm x ξ j = h x - x * (h 1 - h 0) - (h (1 / 2) - 1 / 2 * (h 1 - h 0)) := by
      simp only [cmpTerm, hh]; push_cast; rw [zero_add, add_comm (1 : ℝ)]; ring
    rw [e]
    refine key.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs]; ring
  · rw [Real.norm_eq_abs]
    refine (abs_slope_sub_le hj (by linarith [hw.1]) (by linarith [hc.1]) hξ).trans ?_
    rw [add_sub_add_right_eq_sub, mul_one_div]
    have h1 : |w - c| ≤ X := abs_le.2 ⟨by linarith [hw.1, hc.2, le_max_right x 1],
      by linarith [hw.2, hc.1]⟩
    gcongr

lemma summable_inv_sq_add (ξ : ℝ) : Summable fun j : ℕ => 1 / ((j : ℝ) ^ 2 + ξ ^ 2) := by
  refine (summable_nat_add_iff 1).1 (.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (summable_inv_sq 1))
  push_cast
  rw [add_comm (j : ℝ)]
  gcongr
  linarith [sq_nonneg ξ]

/-- For `ξ ≠ 0` the logarithm of `|Γ(x + iξ)|² / (|Γ(1/2 + iξ)|² |ξ|^{2x-1})` is `-∑_j a_j`. -/
lemma log_norm_Gamma_eq {x : ℝ} (hx : 0 < x) {ξ : ℝ} (hξ : ξ ≠ 0) :
    Real.log (‖Gamma (x + ξ * I)‖ ^ 2) - Real.log (‖Gamma ((1 / 2 : ℝ) + ξ * I)‖ ^ 2) =
      (x - 1 / 2) * Real.log (ξ ^ 2) - ∑' j, cmpTerm x ξ j := by
  have h0 : 0 < ξ ^ 2 := by positivity
  have hs : Summable (cmpTerm x ξ) := .of_norm_bounded
    ((summable_inv_sq_add ξ).mul_left _) fun j => abs_cmpTerm_le hx hξ j
  have h1 := (tendsto_log_norm_Gamma hx ξ).sub (tendsto_log_norm_Gamma one_half_pos ξ)
  refine tendsto_nhds_unique h1 ?_
  have h2 := (tendsto_add_atTop_iff_nat 1).2 hs.hasSum.tendsto_sum_nat
  have h3 : Tendsto (fun n : ℕ => Real.log (((n : ℝ) + 1) ^ 2 + ξ ^ 2) - 2 * Real.log n) atTop
      (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ 2 + ξ ^ 2 * (1 / (n : ℝ)) ^ 2) atTop
        (𝓝 ((1 + 0) ^ 2 + ξ ^ 2 * 0 ^ 2)) :=
      ((tendsto_one_div_atTop_nhds_zero_nat.const_add 1).pow 2).add
        ((tendsto_one_div_atTop_nhds_zero_nat.pow 2).const_mul _)
    have h5 := h4.log (by norm_num)
    rw [show Real.log ((1 + 0) ^ 2 + ξ ^ 2 * 0 ^ 2) = 0 by norm_num] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (1 + 1 / (n : ℝ)) ^ 2 + ξ ^ 2 * (1 / (n : ℝ)) ^ 2 =
      (((n : ℝ) + 1) ^ 2 + ξ ^ 2) / (n : ℝ) ^ 2 by field_simp,
      Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have h6 := ((h3.const_mul (-(x - 1 / 2))).sub h2).const_add ((x - 1 / 2) * Real.log (ξ ^ 2))
  rw [mul_zero, zero_sub, ← sub_eq_add_neg] at h6
  refine h6.congr fun n => ?_
  have h7 : ∑ j ∈ Finset.range (n + 1), cmpTerm x ξ j =
      ∑ j ∈ Finset.range (n + 1), Real.log ((x + j) ^ 2 + ξ ^ 2) -
        ∑ j ∈ Finset.range (n + 1), Real.log ((1 / 2 + j) ^ 2 + ξ ^ 2) -
          (x - 1 / 2) * (Real.log (((n : ℝ) + 1) ^ 2 + ξ ^ 2) - Real.log (ξ ^ 2)) := by
    have h8 := Finset.sum_range_sub (fun j : ℕ => Real.log ((j : ℝ) ^ 2 + ξ ^ 2)) (n + 1)
    simp only [cmpTerm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h8]
    simp
  rw [h7]; ring

/-- `∑_j 1/(j² + ξ²) → 0` as `|ξ| → ∞`. -/
lemma tendsto_sum_inv_sq :
    Tendsto (fun ξ : ℝ => ∑' j : ℕ, 1 / ((j : ℝ) ^ 2 + ξ ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have h1 : Tendsto (fun ξ : ℝ => ξ ^ 2) (cocompact ℝ) atTop := by
    refine ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp
      (tendsto_norm_cocompact_atTop (E := ℝ))).congr fun ξ => ?_
    simp
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := cocompact ℝ)
    (f := fun (ξ : ℝ) (j : ℕ) => 1 / ((j : ℝ) ^ 2 + ξ ^ 2)) (g := fun _ => 0)
    (bound := fun j : ℕ => 1 / ((j : ℝ) ^ 2 + 1 ^ 2)) (summable_inv_sq_add 1)
    (fun j => (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ h1))) ?_
  · simpa using h
  · filter_upwards [h1.eventually_ge_atTop 1] with ξ hξ j
    rw [Real.norm_of_nonneg (by positivity), one_pow]
    gcongr

/-- `|Γ(1/2 + iξ)|² = π / cosh(πξ)`. -/
lemma norm_Gamma_half_sq (ξ : ℝ) :
    ‖Gamma ((1 / 2 : ℝ) + ξ * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * ξ) := by
  have h := Complex.Gamma_mul_Gamma_one_sub ((1 / 2 : ℝ) + ξ * I)
  have e1 : (1 : ℂ) - ((1 / 2 : ℝ) + ξ * I) = starRingEnd ℂ ((1 / 2 : ℝ) + ξ * I) := by
    apply Complex.ext
    · simp; norm_num
    · simp
  have e2 : (Real.pi : ℂ) * ((1 / 2 : ℝ) + ξ * I) = Real.pi * ξ * I + Real.pi / 2 := by
    push_cast; ring
  rw [e1, Complex.Gamma_conj, Complex.mul_conj, e2, Complex.sin_add_pi_div_two, Complex.cos_mul_I,
    ← Complex.sq_norm] at h
  exact_mod_cast h

/-- `|Γ(x + iξ)|² ~ 2π |ξ|^{2x-1} e^{-π|ξ|}` as `|ξ| → ∞`, for `x > 0`. -/
theorem norm_Gamma_sq_isEquivalent {x : ℝ} (hx : 0 < x) :
    Asymptotics.IsEquivalent (cocompact ℝ) (fun ξ : ℝ => ‖Gamma (x + ξ * I)‖ ^ 2)
      fun ξ => 2 * Real.pi * |ξ| ^ (2 * x - 1) * Real.exp (-(Real.pi * |ξ|)) := by
  have hπ := Real.pi_pos
  have hne : ∀ᶠ ξ : ℝ in cocompact ℝ, ξ ≠ 0 := by
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_gt_atTop 0] with ξ hξ
    exact norm_pos_iff.1 hξ
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hne.mono fun ξ hξ => by
    have := abs_pos.2 hξ; positivity)]
  have h1 : Tendsto (fun ξ : ℝ => ∑' j, cmpTerm x ξ j) (cocompact ℝ) (𝓝 0) := by
    have h2 := tendsto_sum_inv_sq.const_mul (2 * |x - 1 / 2| * max x 1)
    rw [mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hne] with ξ hξ
    exact (tsum_of_norm_bounded ((summable_inv_sq_add ξ).mul_left _).hasSum
      fun j => abs_cmpTerm_le hx hξ j).trans (le_of_eq tsum_mul_left)
  have h3 : Tendsto (fun ξ : ℝ => Real.exp (-(2 * (Real.pi * |ξ|)))) (cocompact ℝ) (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact ((tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop hπ).const_mul_atTop two_pos
  have h4 := (Real.continuous_exp.tendsto _).comp h1.neg
  have h5 := h4.div (h3.const_add 1) (by norm_num)
  simp only [neg_zero, Real.exp_zero, add_zero, div_one] at h5
  refine h5.congr' ?_
  filter_upwards [hne] with ξ hξ
  have h6 := log_norm_Gamma_eq hx hξ
  have h7 : 0 < ‖Gamma (x + ξ * I)‖ ^ 2 := by
    have := norm_pos_iff.2 (Gamma_ne hx ξ); positivity
  have h8 : 0 < ‖Gamma ((1 / 2 : ℝ) + ξ * I)‖ ^ 2 := by
    have := norm_pos_iff.2 (Gamma_ne one_half_pos ξ); positivity
  have hξ' := abs_pos.2 hξ
  have h9 : ‖Gamma (x + ξ * I)‖ ^ 2 = ‖Gamma ((1 / 2 : ℝ) + ξ * I)‖ ^ 2 * |ξ| ^ (2 * x - 1) *
      Real.exp (-∑' j, cmpTerm x ξ j) := by
    refine Real.log_injOn_pos h7 (Set.mem_Ioi.2 (by positivity)) ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul h8.ne' (by positivity),
      Real.log_exp, Real.log_rpow hξ', eq_add_of_sub_eq h6, ← sq_abs, Real.log_pow]
    push_cast; ring
  have h10 : Real.cosh (Real.pi * ξ) =
      Real.exp (Real.pi * |ξ|) * (1 + Real.exp (-(2 * (Real.pi * |ξ|)))) / 2 := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos hπ, Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
    ring_nf
  simp only [Function.comp_apply, Pi.div_apply]
  rw [h9, norm_Gamma_half_sq, h10, Real.exp_neg (Real.pi * |ξ|)]
  field_simp

/-- **The formula after the proof of Theorem 7.6**: `σ̂(ξ) ~ 2π Γ(k)⁻¹ |ξ|^{k-1} e^{-π|ξ|}` as
`|ξ| → ∞`: the quotient of the two sides tends to `1`. -/
theorem symbol_isEquivalent {k : ℝ} (hk : 0 < k) :
    Asymptotics.IsEquivalent (cocompact ℝ)
      (fun ξ : ℝ => ‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k)
      fun ξ => 2 * Real.pi * (Real.Gamma k)⁻¹ * |ξ| ^ (k - 1) * Real.exp (-(Real.pi * |ξ|)) := by
  have h := (norm_Gamma_sq_isEquivalent (half_pos hk)).mul
    (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ => (Real.Gamma k)⁻¹))
  refine (h.congr_left (.of_forall fun ξ => ?_)).congr_right (.of_forall fun ξ => ?_)
  · simp only [Pi.mul_apply, div_eq_mul_inv]; push_cast; rfl
  · simp only [Pi.mul_apply]
    rw [show 2 * (k / 2) - 1 = k - 1 by ring]; ring

/-- **"Shadow KV", Section 7.2.** The ratio `M(ξ) = |Γ(k₁/2 + iξ)|² / |Γ(k₂/2 + iξ)|²` of the
spectral densities of two layers satisfies `M(ξ) ~ C |ξ|^{k₁ - k₂}` for large `|ξ|`, and `C = 1`. -/
theorem layer_ratio_isEquivalent {k₁ k₂ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) :
    Asymptotics.IsEquivalent (cocompact ℝ)
      (fun ξ : ℝ => ‖Gamma (k₁ / 2 + ξ * I)‖ ^ 2 / ‖Gamma (k₂ / 2 + ξ * I)‖ ^ 2)
      fun ξ => |ξ| ^ (k₁ - k₂) := by
  have h := (norm_Gamma_sq_isEquivalent (half_pos h₁)).div
    (norm_Gamma_sq_isEquivalent (half_pos h₂))
  have hne : ∀ᶠ ξ : ℝ in cocompact ℝ, 0 < |ξ| := by
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_gt_atTop 0] with ξ hξ
    exact hξ
  refine (h.congr_left (.of_forall fun ξ => ?_)).congr_right (hne.mono fun ξ hξ => ?_)
  · simp only [Pi.div_apply]; push_cast; rfl
  · simp only [Pi.div_apply]
    have h1 := Real.exp_pos (-(Real.pi * |ξ|))
    have h2 := Real.rpow_pos_of_pos hξ (2 * (k₂ / 2) - 1)
    rw [mul_div_mul_right _ _ h1.ne', mul_div_mul_left _ _ (by positivity), ← Real.rpow_sub hξ]
    congr 1; ring

end ShadowTokens
