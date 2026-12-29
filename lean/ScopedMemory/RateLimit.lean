/-
"Scoped Spectral Memory", Appendix C: the exact second-order term of `σ_n` for a fixed `n`.

The appendix gives `σ_n ≈ σ̂(nπ/L)` for a fixed `n` and a large `L`. With
`M₂ = ∫ u² (2cosh(u/2))^{-k} du` this file proves

  `L² (σ̂(0) - σ_n) → M₂/2 · ((n+1)π)²`   (`sigma_second_order`).

Since `σ̂(ξ) = σ̂(0) - M₂ ξ²/2 + O(ξ⁴)`, the approximation by `σ̂(nπ/L)` has an error of exact order
`L⁻²`: `L² (σ̂(nπ/L) - σ_n) → M₂/2 · (2n+1)π²` (`sigma_sub_symb_limit`). The value
`σ̂((n+1)π/L)` is closer: its error is `o(L⁻²)` (`sigma_sub_symb_succ`).

Idea. The bound from above is `sigma_sandwich`. For the bound from below let `F` be a function on
`(0, L]`, extended by zero, let `Q = ½ ∫ K(u) ‖F(· + u) - F‖² du`, and take the mean
`g(t) = (1/R) ∫_0^R F(t - r) dr` over a fixed length `R`. It lives on `(0, L+R]`, and its
derivative is `(F(t) - F(t - R))/R`. If `g` is orthogonal to the first `n` sines of `(0, L+R]`, then
`‖g‖ ≤ (L+R)/((n+1)π) · ‖g'‖`. The triangle inequality for shifts gives `‖F - g‖² ≤ C_R Q` and
`‖g'‖² ≤ (1 + O(1/R)) · 2Q/M₂`. The `n` conditions on `g` can be met by a combination of the first
`n+1` eigenfunctions, and for it `Q ≤ (σ̂(0) - σ_n) ‖F‖²`. So the bound holds with a factor that
tends to `1` when first `L` and then `R` tends to infinity. No Fourier transform is used.
-/
import ScopedMemory.Rate
import Mathlib.Analysis.Complex.Trigonometric

namespace ScopedMemory

open MeasureTheory EichlerKernel Filter Topology Function Set
open RecencyOperator (nsin freq freq_pos freq_strictMono continuous_nsin isL2Basis_nsin)

variable {k L R : ℝ} {F : ℝ → ℝ}

/-! ### Shifts are controlled by the defect -/

lemma shiftSq_le_four (hF : Nice F) (u : ℝ) : shiftSq F u ≤ 4 * ∫ t, F t ^ 2 := by
  have h1 : ∫ t, (F (t + u) - F t) ^ 2 ≤ ∫ t, (2 * F (t + u) ^ 2 + 2 * F t ^ 2) := by
    refine integral_mono ((hF.shift u).sub hF).sq.int
      (((hF.shift u).sq.int.const_mul 2).fun_add (hF.sq.int.const_mul 2)) fun t => ?_
    have := sq_nonneg (F (t + u) + F t)
    simp only
    linarith [show (F (t + u) - F t) ^ 2 + (F (t + u) + F t) ^ 2 =
      2 * F (t + u) ^ 2 + 2 * F t ^ 2 by ring]
  rw [integral_add ((hF.shift u).sq.int.const_mul 2) (hF.sq.int.const_mul 2), integral_const_mul,
    integral_const_mul, integral_add_right_eq_self (fun t => F t ^ 2) u] at h1
  rw [shiftSq]
  linarith

lemma aestronglyMeasurable_shiftSq (hF : Nice F) : AEStronglyMeasurable (shiftSq F) volume := by
  have h1 := (integrable_ptFun_mul_shiftSq one_pos hF).aestronglyMeasurable
  have h2 : Continuous fun u => (ptFun 1 u)⁻¹ :=
    (continuous_ptFun 1).inv₀ fun u => (ptFun_pos 1 u).ne'
  refine (h2.aestronglyMeasurable.mul h1).congr (.of_forall fun u => ?_)
  simp only [Pi.mul_apply]
  rw [inv_mul_cancel_left₀ (ptFun_pos 1 u).ne']

lemma intervalIntegrable_shiftSq (hF : Nice F) (a b : ℝ) :
    IntervalIntegrable (shiftSq F) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 4 * ∫ t, F t ^ 2) (by simp)
    (aestronglyMeasurable_shiftSq hF) (.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (shiftSq_nonneg _ _)]
  exact shiftSq_le_four hF u

/-- The constant of the short shifts. -/
noncomputable def shortC (k : ℝ) : ℝ := 8 / ptFun k 2

lemma shortC_pos (k : ℝ) : 0 < shortC k := div_pos (by norm_num) (ptFun_pos _ _)

/-- **Short shifts**: `S(r) ≤ C Q` for `0 ≤ r ≤ 1`, by averaging `√S(r) ≤ √S(r+v) + √S(v)`. -/
lemma shiftSq_short (hk : 0 < k) (hF : Nice F) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    shiftSq F r ≤ shortC k * defect k F := by
  have hK := ptFun_pos k 2
  have hi := intervalIntegrable_shiftSq hF
  have h2 : ∀ v, shiftSq F r ≤ 2 * shiftSq F (r + v) + 2 * shiftSq F v := fun v => by
    have h3 := sqrt_shiftSq_add hF (r + v) (-v)
    rw [add_neg_cancel_right, shiftSq_neg] at h3
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rw [Real.sq_sqrt (shiftSq_nonneg _ _)] at h4
    have h5 := Real.sq_sqrt (shiftSq_nonneg F (r + v))
    have h6 := Real.sq_sqrt (shiftSq_nonneg F v)
    have h7 := sq_nonneg (√(shiftSq F (r + v)) - √(shiftSq F v))
    linarith [show (√(shiftSq F (r + v)) + √(shiftSq F v)) ^ 2 +
      (√(shiftSq F (r + v)) - √(shiftSq F v)) ^ 2 =
      2 * √(shiftSq F (r + v)) ^ 2 + 2 * √(shiftSq F v) ^ 2 by ring]
  -- the integral of `S` over `(0, 2]`
  have h8 : ∫ v in (0 : ℝ)..2, shiftSq F v ≤ 2 * defect k F / ptFun k 2 := by
    rw [le_div_iff₀ hK, mul_comm, ← intervalIntegral.integral_const_mul, defect,
      mul_div_cancel₀ _ two_ne_zero, intervalIntegral.integral_of_le zero_le_two]
    have h9 := integrable_ptFun_mul_shiftSq hk hF
    refine le_trans ?_ (setIntegral_le_integral (s := Ioc (0 : ℝ) 2) h9
      (.of_forall fun u => mul_nonneg (ptFun_pos _ _).le (shiftSq_nonneg _ _)))
    refine setIntegral_mono_on ((hi 0 2).1.const_mul _) h9.integrableOn measurableSet_Ioc
      fun u hu => mul_le_mul_of_nonneg_right (ptFun_le_of_abs_le hk.le ?_) (shiftSq_nonneg _ _)
    rw [abs_of_pos hu.1, abs_two]; exact hu.2
  have h10 : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 2 →
      ∫ v in a..b, shiftSq F v ≤ ∫ v in (0 : ℝ)..2, shiftSq F v := fun a b ha hab hb =>
    intervalIntegral.integral_mono_interval ha hab hb
      (.of_forall fun u => shiftSq_nonneg _ _) (hi 0 2)
  have h11 : ∫ _ in (0 : ℝ)..1, shiftSq F r ≤
      ∫ v in (0 : ℝ)..1, (2 * shiftSq F (r + v) + 2 * shiftSq F v) := by
    refine intervalIntegral.integral_mono_on zero_le_one (by simp) ?_ fun v _ => h2 v
    have := (hi (r + 0) (r + 1)).comp_add_left r
    simp only [add_sub_cancel_left] at this
    exact (this.const_mul 2).add ((hi 0 1).const_mul 2)
  have h12 : IntervalIntegrable (fun v => shiftSq F (r + v)) volume 0 1 := by
    have := (hi (r + 0) (r + 1)).comp_add_left r
    simpa only [add_sub_cancel_left] using this
  rw [intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_add (h12.const_mul 2) ((hi 0 1).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left, add_zero] at h11
  have h13 := h10 r (r + 1) h0 (by linarith) (by linarith)
  have h14 := h10 0 1 le_rfl zero_le_one one_le_two
  have h15 : shortC k * defect k F = 4 * (2 * defect k F / ptFun k 2) := by rw [shortC]; ring
  rw [h15]
  linarith

/-- `√S(r) ≤ (r+1) √(C Q)` for every `r ≥ 0`. -/
lemma sqrt_shiftSq_le (hk : 0 < k) (hF : Nice F) {r : ℝ} (h0 : 0 ≤ r) :
    √(shiftSq F r) ≤ (r + 1) * √(shortC k * defect k F) := by
  have h1 := Nat.floor_le h0
  have h2 := (Nat.lt_floor_add_one r).le
  have h3 := sqrt_shiftSq_add hF (⌊r⌋₊ * 1) (r - ⌊r⌋₊)
  have h4 := sqrt_shiftSq_nat_mul hF ⌊r⌋₊ 1
  have h5 := Real.sqrt_le_sqrt (shiftSq_short hk hF zero_le_one le_rfl)
  have h6 := Real.sqrt_le_sqrt (shiftSq_short hk hF (r := r - ⌊r⌋₊) (by linarith) (by linarith))
  rw [mul_one, add_sub_cancel] at h3
  rw [mul_one] at h4
  have h7 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) ⌊r⌋₊)
  have h8 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (shortC k * defect k F))
  linarith

/-- The constant of the long shifts, `∫ u² (|u|+1)² K(u) du` times the constant of the short
ones. -/
noncomputable def longC (k : ℝ) : ℝ := (∫ u, u ^ 2 * (|u| + 1) ^ 2 * ptFun k u) * shortC k

lemma longC_nonneg (k : ℝ) : 0 ≤ longC k :=
  mul_nonneg (integral_nonneg fun _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (ptFun_pos _ _).le) (shortC_pos k).le

lemma integrable_longC (hk : 0 < k) :
    Integrable fun u => u ^ 2 * (|u| + 1) ^ 2 * ptFun k u := by
  refine (((integrable_abs_pow_mul_ptFun hk 4).add
    ((integrable_abs_pow_mul_ptFun hk 3).const_mul 2)).add
    (integrable_abs_pow_mul_ptFun hk 2)).congr (.of_forall fun u => ?_)
  simp only [Pi.add_apply]
  rw [← sq_abs u]
  ring

/-- **Long shifts**: `M₂ S(R)/R² ≤ (1 + O(1/R)) 2Q`. For every `u` the shift by `R` consists of
`⌊R/|u|⌋` shifts by `u` and one that is shorter than `|u|`. -/
theorem moment2_mul_shiftSq_le (hk : 0 < k) (hF : Nice F) (hR : 0 < R) :
    moment2 k * shiftSq F R ≤ (1 + R) * (2 * R + longC k) * defect k F := by
  set A := shortC k * defect k F with hA
  have hA0 : 0 ≤ A := mul_nonneg (shortC_pos k).le (defect_nonneg k F)
  have key : ∀ u : ℝ, u ^ 2 * shiftSq F R ≤
      (R ^ 2 + R) * shiftSq F u + (1 + R) * (u ^ 2 * (|u| + 1) ^ 2 * A) := by
    intro u
    rw [← shiftSq_abs F u, ← sq_abs u]
    rcases (abs_nonneg u).eq_or_lt with hu | hu
    · rw [← hu]
      have := mul_nonneg (by positivity : 0 ≤ R ^ 2 + R) (shiftSq_nonneg F 0)
      simpa using this
    generalize |u| = u at hu
    set m := ⌊R / u⌋₊ with hm
    have h1 : m * u ≤ R := (le_div_iff₀ hu).1 (Nat.floor_le (div_pos hR hu).le)
    have h2 : R < (m + 1) * u := (div_lt_iff₀ hu).1 (Nat.lt_floor_add_one _)
    have h3 := sqrt_shiftSq_add hF (m * u) (R - m * u)
    rw [add_sub_cancel] at h3
    have h4 := sqrt_shiftSq_nat_mul hF m u
    have h5 := sqrt_shiftSq_le hk hF (r := R - m * u) (by linarith)
    have h6 : (R - m * u + 1) * √A ≤ (u + 1) * √A :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have h7 : u * √(shiftSq F R) ≤ R * √(shiftSq F u) + u * ((u + 1) * √A) := by
      have h8 : √(shiftSq F R) ≤ m * √(shiftSq F u) + (u + 1) * √A := by linarith
      have h9 := mul_le_mul_of_nonneg_left h8 hu.le
      have h10 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (shiftSq F u))
      linarith
    have h11 := pow_le_pow_left₀ (by positivity) h7 2
    rw [mul_pow, Real.sq_sqrt (shiftSq_nonneg _ _)] at h11
    refine h11.trans ?_
    have h12 := Real.sq_sqrt (shiftSq_nonneg F u)
    have h13 := Real.sq_sqrt hA0
    have h14 : 0 ≤ (√(shiftSq F u) - u * ((u + 1) * √A)) ^ 2 * R :=
      mul_nonneg (sq_nonneg _) hR.le
    calc (R * √(shiftSq F u) + u * ((u + 1) * √A)) ^ 2
        ≤ (R * √(shiftSq F u) + u * ((u + 1) * √A)) ^ 2 +
          (√(shiftSq F u) - u * ((u + 1) * √A)) ^ 2 * R := le_add_of_nonneg_right h14
      _ = (R ^ 2 + R) * √(shiftSq F u) ^ 2 +
          (1 + R) * (u ^ 2 * (u + 1) ^ 2 * √A ^ 2) := by ring
      _ = _ := by rw [h12, h13]
  have h1 : ∫ u, u ^ 2 * ptFun k u * shiftSq F R ≤
      ∫ u, ((R ^ 2 + R) * (ptFun k u * shiftSq F u) +
        (1 + R) * A * (u ^ 2 * (|u| + 1) ^ 2 * ptFun k u)) := by
    refine integral_mono ((integrable_sq_mul_ptFun hk).mul_const _)
      (((integrable_ptFun_mul_shiftSq hk hF).const_mul _).fun_add
        ((integrable_longC hk).const_mul _)) fun u => ?_
    have := mul_le_mul_of_nonneg_left (key u) (ptFun_pos k u).le
    simp only
    linarith
  rw [integral_mul_const, integral_add ((integrable_ptFun_mul_shiftSq hk hF).const_mul _)
    ((integrable_longC hk).const_mul _), integral_const_mul, integral_const_mul, ← moment2] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 : ∫ u, ptFun k u * shiftSq F u = 2 * defect k F := by rw [defect]; ring
  rw [h2, longC, hA]
  ring

/-! ### The mean over a fixed length -/

/-- `g(t) = (1/R) ∫_0^R F(t - r) dr`. -/
noncomputable def mean (R : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ := R⁻¹ * ∫ r in Ioc 0 R, F (t - r)

lemma integrable_prod_sub (hF : Nice F) (R : ℝ) :
    Integrable (fun p : ℝ × ℝ => F (p.1 - p.2)) (volume.prod (volume.restrict (Ioc 0 R))) := by
  simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using
    hF.integrable_prod (-1) (volume.restrict (Ioc 0 R))

lemma mean_nice (hF : Nice F) (hR : 0 < R) : Nice (mean R F) := by
  obtain ⟨C, hC⟩ := hF.bdd
  have hm : Measurable (uncurry fun t r => F (t - r)) :=
    hF.meas.comp (measurable_fst.sub measurable_snd)
  refine ⟨?_, ⟨C, fun t => ?_⟩, (integrable_prod_sub hF R).integral_prod_left.const_mul _⟩
  · exact (hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 R))).measurable
      |>.const_mul _
  · have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 R) (C := C)
      (f := fun r => F (t - r)) (by simp) fun r _ => hC _
    rw [Real.volume_real_Ioc_of_le hR.le, sub_zero, Real.norm_eq_abs] at h1
    rw [mean, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR, mul_comm R]
    exact h1

/-- The mean of a function on `(0, L]` lives on `(0, L+R]`. -/
lemma mean_eq_zero (hs : ∀ t, t ∉ Ioc 0 L → F t = 0) {t : ℝ} (ht : t ∉ Ioc 0 (L + R)) :
    mean R F t = 0 := by
  rw [mean, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc fun r hr => ?_]
  · simp
  · refine hs _ fun h => ht ⟨?_, ?_⟩
    · have := h.1; have := hr.1; linarith
    · have := h.2; have := hr.2; linarith

/-- `‖F - g‖ ≤ (R+1) √(C Q)`. -/
lemma sqrt_integral_sub_mean_le (hk : 0 < k) (hF : Nice F) (hR : 0 < R) :
    √(∫ t, (F t - mean R F t) ^ 2) ≤ (R + 1) * √(shortC k * defect k F) := by
  obtain ⟨C, hC⟩ := hF.bdd
  have hA0 : 0 ≤ shortC k * defect k F := mul_nonneg (shortC_pos k).le (defect_nonneg k F)
  have h1 : ∀ t, F t - mean R F t = R⁻¹ * ∫ r in Ioc 0 R, (F t - F (t - r)) := fun t => by
    have hi : IntegrableOn (fun r => F (t - r)) (Ioc 0 R) :=
      Measure.integrableOn_of_bounded (M := C) (by simp)
        (hF.meas.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun r => hC _)
    rw [integral_sub (integrable_const _) hi, setIntegral_const, Real.volume_real_Ioc_of_le hR.le,
      sub_zero, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hR.ne', mean]
  have hm : Measurable (uncurry fun t r => F t - F (t - r)) :=
    (hF.meas.comp measurable_fst).sub (hF.meas.comp (measurable_fst.sub measurable_snd))
  have hi : Integrable (fun p : ℝ × ℝ => (F p.1 - F (p.1 - p.2)) ^ 2)
      (volume.prod (volume.restrict (Ioc 0 R))) := by
    have a1 := hF.sq.integrable_prod 0 (volume.restrict (Ioc 0 R))
    have a2 := hF.sq.integrable_prod (-1) (volume.restrict (Ioc 0 R))
    simp only [zero_mul, add_zero, neg_mul, one_mul, ← sub_eq_add_neg] at a1 a2
    refine ((a1.const_mul 2).add (a2.const_mul 2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have := sq_nonneg (F p.1 + F (p.1 - p.2))
    linarith [show (F p.1 - F (p.1 - p.2)) ^ 2 + (F p.1 + F (p.1 - p.2)) ^ 2 =
      2 * F p.1 ^ 2 + 2 * F (p.1 - p.2) ^ 2 by ring]
  have h2 := integral_sq_setIntegral_le hR.le (H := fun t r => F t - F (t - r)) (C := C + C) hm
    (fun t r => (abs_sub _ _).trans (add_le_add (hC _) (hC _))) hi
  have h3 : ∀ r ∈ Ioc 0 R, ∫ t, (F t - F (t - r)) ^ 2 ≤
      (R + 1) ^ 2 * (shortC k * defect k F) := fun r hr => by
    have h4 : ∫ t, (F t - F (t - r)) ^ 2 = shiftSq F r := by
      rw [shiftSq, ← integral_add_right_eq_self _ r]
      simp only [add_sub_cancel_right]
    rw [h4]
    have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_shiftSq_le hk hF hr.1.le) 2
    rw [mul_pow, Real.sq_sqrt (shiftSq_nonneg _ _), Real.sq_sqrt hA0] at h5
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ hA0)
    exact pow_le_pow_left₀ (by linarith [hr.1]) (by linarith [hr.2]) 2
  have h6 : ∫ r in Ioc 0 R, ∫ t, (F t - F (t - r)) ^ 2 ≤
      R * ((R + 1) ^ 2 * (shortC k * defect k F)) := by
    have := setIntegral_mono_on (s := Ioc 0 R) (μ := volume) hi.integral_prod_right
      (integrable_const _) measurableSet_Ioc h3
    rwa [setIntegral_const, Real.volume_real_Ioc_of_le hR.le, sub_zero, smul_eq_mul] at this
  simp_rw [h1, mul_pow]
  rw [integral_const_mul]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hA0]
  calc R⁻¹ ^ 2 * ∫ t, (∫ r in Ioc 0 R, (F t - F (t - r))) ^ 2
      ≤ R⁻¹ ^ 2 * (R * (R * ((R + 1) ^ 2 * (shortC k * defect k F)))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h6 hR.le)) (by positivity)
    _ = _ := by field_simp

/-- The integral of the mean against a bounded function. -/
lemma integral_mean_mul (hF : Nice F) (R : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) {D : ℝ}
    (hD : ∀ t, |φ t| ≤ D) :
    ∫ t, mean R F t * φ t = R⁻¹ * ∫ s, F s * ∫ r in Ioc 0 R, φ (s + r) := by
  have hi : Integrable (fun p : ℝ × ℝ => F (p.1 - p.2) * φ p.1)
      (volume.prod (volume.restrict (Ioc 0 R))) :=
    (integrable_prod_sub hF R).mul_bdd (c := D) (by fun_prop) (.of_forall fun p => hD _)
  have hi' : Integrable (fun p : ℝ × ℝ => F p.1 * φ (p.1 + p.2))
      (volume.prod (volume.restrict (Ioc 0 R))) := by
    have := hF.integrable_prod 0 (volume.restrict (Ioc 0 R))
    simp only [zero_mul, add_zero] at this
    exact this.mul_bdd (c := D) (by fun_prop) (.of_forall fun p => hD _)
  have h1 : ∀ t, mean R F t * φ t = R⁻¹ * ∫ r in Ioc 0 R, F (t - r) * φ t := fun t => by
    rw [mean, integral_mul_const, mul_assoc]
  simp_rw [h1]
  rw [integral_const_mul, integral_integral_swap (f := fun t r => F (t - r) * φ t) hi]
  congr 1
  have h2 : ∀ r, ∫ t, F (t - r) * φ t = ∫ s, F s * φ (s + r) := fun r => by
    rw [← integral_add_right_eq_self (fun t => F (t - r) * φ t) r]
    simp only [add_sub_cancel_right]
  simp_rw [h2]
  rw [← integral_integral_swap (f := fun s r => F s * φ (s + r)) hi']
  simp_rw [integral_const_mul]

/-- **Integration by parts for the mean**: its derivative is `(F(t) - F(t-R))/R`. -/
lemma mul_integral_mean_sin (hF : Nice F) (hR : 0 < R) (ω c : ℝ) :
    ω * ∫ t, mean R F t * (c * Real.sin (ω * t)) =
      ∫ t, (F t - F (t - R)) / R * (c * Real.cos (ω * t)) := by
  have h1 : ∀ s, ω * ∫ r in Ioc 0 R, c * Real.sin (ω * (s + r)) =
      c * Real.cos (ω * s) - c * Real.cos (ω * (s + R)) := fun s => by
    rw [← intervalIntegral.integral_of_le hR.le, ← intervalIntegral.integral_const_mul]
    have hd : ∀ r, HasDerivAt (fun r => -(c * Real.cos (ω * (s + r))))
        (ω * (c * Real.sin (ω * (s + r)))) r := fun r => by
      have := (((((hasDerivAt_id r).const_add s).const_mul ω).cos).const_mul c).neg
      convert! this using 1
      simp only [id]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (Continuous.intervalIntegrable (by fun_prop) _ _), add_zero]
    ring
  have hb : ∀ x, |c * Real.sin (ω * x)| ≤ |c| := fun x => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hcos : ∀ a, Integrable fun t => F t * (c * Real.cos (ω * (t + a))) := fun a =>
    hF.int.mul_bdd (c := |c|) (by fun_prop) (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have h0 := hcos 0
  simp only [add_zero] at h0
  rw [integral_mean_mul hF R (φ := fun t => c * Real.sin (ω * t)) (by fun_prop) hb, mul_left_comm,
    ← integral_const_mul]
  have h2 : ∀ s, ω * (F s * ∫ r in Ioc 0 R, c * Real.sin (ω * (s + r))) =
      F s * (c * Real.cos (ω * s)) - F s * (c * Real.cos (ω * (s + R))) := fun s => by
    rw [mul_left_comm, h1]; ring
  simp_rw [h2]
  rw [integral_sub h0 (hcos R)]
  have h3 : ∫ s, F s * (c * Real.cos (ω * (s + R))) =
      ∫ t, F (t - R) * (c * Real.cos (ω * t)) := by
    rw [← integral_add_right_eq_self (fun t => F (t - R) * (c * Real.cos (ω * t))) R]
    simp only [add_sub_cancel_right]
  have h4 : Integrable fun t => F (t - R) * (c * Real.cos (ω * t)) := by
    have := (hcos R).comp_sub_right R
    simpa only [sub_add_cancel] using this
  rw [h3, ← integral_sub h0 h4, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  ring

/-- **The gap for the mean.** If `F` lives on `(0, L]` and the mean is orthogonal to the first `n`
sines of `(0, L+R]`, then `((n+1)π/(L+R))² ‖g‖² ≤ S(R)/R²`. -/
theorem mean_gap (hF : Nice F) (hs : ∀ t, t ∉ Ioc 0 L → F t = 0) (hL : 0 < L) (hR : 0 < R) {n : ℕ}
    (h : ∀ j < n, ∫ t, mean R F t * nsin (L + R) j t = 0) :
    freq (L + R) (n + 1) ^ 2 * (∫ t, mean R F t ^ 2) ≤ shiftSq F R / R ^ 2 := by
  have hM : 0 < L + R := by positivity
  have hg := mean_nice hF hR
  set h' : ℝ → ℝ := fun t => (F t - F (t - R)) / R with hh'
  have hn : Nice h' := by
    have h1 := hF.sub (hF.shift (-R))
    obtain ⟨C, hC⟩ := h1.bdd
    refine ⟨h1.meas.div_const R, ⟨C / R, fun t => ?_⟩, h1.int.div_const R⟩
    rw [hh']
    simp only [abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (hC t) hR.le
  have h0 : ∀ t, t ∉ Ioc 0 (L + R) → h' t = 0 := fun t ht => by
    simp only [hh']
    rw [hs t fun h1 => ht ⟨h1.1, h1.2.trans (by linarith)⟩,
      hs (t - R) fun h1 => ht ⟨by linarith [h1.1], by linarith [h1.2]⟩]
    simp
  -- integrals over the line and over the interval agree
  have hline : ∀ φ : ℝ → ℝ, (∀ t, t ∉ Ioc 0 (L + R) → φ t = 0) →
      ∫ t, φ t ∂(lebI 0 (L + R)) = ∫ t, φ t := fun φ hφ =>
    setIntegral_eq_integral_of_forall_compl_eq_zero hφ
  have hgm : MemLp (mean R F) 2 (lebI 0 (L + R)) := hg.memLp.restrict _
  have hhm : MemLp h' 2 (lebI 0 (L + R)) := hn.memLp.restrict _
  -- the coefficients
  have h1 : ∀ j, freq (L + R) (j + 1) * ∫ t, mean R F t * nsin (L + R) j t ∂(lebI 0 (L + R)) =
      ∫ t, h' t * cosN (L + R) (j + 1) t ∂(lebI 0 (L + R)) := fun j => by
    rw [hline _ fun t ht => by rw [mean_eq_zero hs ht, zero_mul],
      hline _ fun t ht => by rw [h0 t ht, zero_mul]]
    simp_rw [cosN_succ]
    exact mul_integral_mean_sin hF hR _ _
  have h2 : ∀ j, freq (L + R) (n + 1) ^ 2 *
      (∫ t, mean R F t * nsin (L + R) j t ∂(lebI 0 (L + R))) ^ 2 ≤
      (∫ t, h' t * cosN (L + R) (j + 1) t ∂(lebI 0 (L + R))) ^ 2 := fun j => by
    rcases lt_or_ge j n with hj | hj
    · rw [hline _ fun t ht => by rw [mean_eq_zero hs ht, zero_mul], h j hj]
      simpa using sq_nonneg _
    · rw [← h1 j, mul_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (freq_pos hM n).le ?_ 2) (sq_nonneg _)
      exact (freq_strictMono hM).monotone (by omega)
  -- Parseval's identity for the sines and Bessel's inequality for the cosines
  have h3 : ∀ s : Finset ℕ,
      ∑ j ∈ s, (∫ t, h' t * cosN (L + R) (j + 1) t ∂(lebI 0 (L + R))) ^ 2 ≤
        ∫ t, h' t ^ 2 ∂(lebI 0 (L + R)) := fun s => by
    have h4 := ((orthonormal_cosE hM).comp Nat.succ Nat.succ_injective).sum_inner_products_le
      (hhm.toLp h') (s := s)
    rw [norm_sq_toLp] at h4
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h4
    rw [Function.comp_apply, cosE, inner_toLp, Real.norm_eq_abs, sq_abs]
    congr 2
    funext t
    exact mul_comm _ _
  have h5 := ((isL2Basis_nsin hM).hasSum_sq hgm).mul_left (freq (L + R) (n + 1) ^ 2)
  have h6 := hasSum_le_of_sum_le h5 fun s =>
    (Finset.sum_le_sum fun j _ => h2 j).trans (h3 s)
  have h7 : ∫ t, h' t ^ 2 ∂(lebI 0 (L + R)) = shiftSq F R / R ^ 2 := by
    rw [hline _ fun t ht => by rw [h0 t ht]; ring, shiftSq,
      ← integral_add_right_eq_self (fun t => h' t ^ 2) R, ← integral_div]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [hh', add_sub_cancel_right]
    ring
  have h8 : ∫ t, mean R F t ^ 2 ∂(lebI 0 (L + R)) = ∫ t, mean R F t ^ 2 :=
    hline _ fun t ht => by rw [mean_eq_zero hs ht]; ring
  rw [h7] at h6
  rw [← h8]
  exact h6

/-! ### The bound from below -/

/-- **An explicit bound for every span.** For all `L, R > 0`, with `δ = σ̂(0) - σ_n`,
`1 ≤ √δ ((R+1) √C + (L+R)/((n+1)π) · √((1+R)(2R+B)/M₂)/R)`, where `B` and `C` depend on `k`
only. -/
theorem one_le_sqrt_gap (hk : 0 < k) (hL : 0 < L) (hR : 0 < R) (n : ℕ) :
    1 ≤ √(symb k 0 - sigma k 0 0 L n) * ((R + 1) * √(shortC k) +
      (L + R) / ((n + 1) * Real.pi) * (√((1 + R) * (2 * R + longC k) / moment2 k) / R)) := by
  have hM : 0 < L + R := by positivity
  have hμ := intervalMeasure_volume hL
  have hK := continuous_aKer k 0
  have hsq := sqKer_aKer k 0 0 L
  have he := eigenSeq_sigma hk hL 0
  -- the conditions on the combination of eigenfunctions
  let χ : ℕ → ℝ → ℝ := fun j s => R⁻¹ * ∫ r in Ioc 0 R, nsin (L + R) j (s + r)
  have hχ : ∀ j, Continuous (χ j) := fun j => by
    refine continuous_const.mul ?_
    simp_rw [← intervalIntegral.integral_of_le hR.le]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_linear (Nat.lt_succ_self n)
    fun (j : Fin n) (i : Fin (n + 1)) => ∫ s, psiFun k 0 0 L i s * χ j s ∂(lebI 0 L)
  set f : ℝ → ℝ := ecomb (lebI 0 L) (aKer k 0) (sigma k 0 0 L) (psi k 0 0 L) x with hf
  have hfe : ∀ t, f t = ∑ i, x i * psiFun k 0 0 L i t := fun t => rfl
  have hfc : Continuous f := continuous_ecomb hμ hK x
  have hF := Nice.indicator hfc L
  set F := (Ioc 0 L).indicator f with hFdef
  have hs : ∀ t, t ∉ Ioc 0 L → F t = 0 := fun t ht => indicator_of_notMem ht _
  set E := ∑ i, x i ^ 2 with hE
  have hE0 : 0 < E := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h => hx ?_
    rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.1 (h i (Finset.mem_univ i))
  have hFE : ∫ t, F t ^ 2 = E := by rw [hFdef, integral_line_sq]; exact integral_ecomb_sq hsq he x
  -- the defect of the combination
  have hQ : defect k F ≤ (symb k 0 - sigma k 0 0 L n) * E := by
    have h1 := qform_eq hk hF
    have h2 : qform (lebI 0 L) (aKer k 0) f = ∑ i : Fin (n + 1), sigma k 0 0 L i * x i ^ 2 :=
      qform_ecomb hsq he x
    have h3 : sigma k 0 0 L n * E ≤ ∑ i : Fin (n + 1), sigma k 0 0 L i * x i ^ 2 := by
      rw [hE, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (he.anti (Nat.lt_succ_iff.1 i.2)) (sq_nonneg _)
    rw [hFE, hFdef, ← qform_line, h2, ← hFdef] at h1
    linarith
  -- the mean is orthogonal to the first sines
  have hort : ∀ j < n, ∫ t, mean R F t * nsin (L + R) j t = 0 := fun j hj => by
    have h1 : ∀ t, |nsin (L + R) j t| ≤ √(2 / (L + R)) := fun t => by
      rw [nsin, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
    rw [integral_mean_mul hF R (continuous_nsin _ j) h1, ← integral_const_mul]
    have h2 : ∀ s, R⁻¹ * (F s * ∫ r in Ioc 0 R, nsin (L + R) j (s + r)) = F s * χ j s :=
      fun s => by simp only [χ]; ring
    simp_rw [h2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 L)
      fun t ht => by rw [hs t ht, zero_mul]]
    have h3 : ∫ s in Ioc 0 L, F s * χ j s = ∫ s in Ioc 0 L, f s * χ j s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs' => by
        simp only [hFdef, indicator_of_mem hs']
    rw [h3]
    have h4 : ∀ s, f s * χ j s = ∑ i, x i * (psiFun k 0 0 L i s * χ j s) := fun s => by
      rw [hfe, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h4]
    have h5 : ∀ i : Fin (n + 1),
        Integrable (fun s => x i * (psiFun k 0 0 L i s * χ j s)) (lebI 0 L) := fun i =>
      (hμ.integrable ((continuous_psiFun hL i).mul (hχ j))).const_mul (x i)
    rw [integral_finsetSum _ fun i _ => h5 i]
    simp_rw [integral_const_mul]
    exact hx0 ⟨j, hj⟩
  -- the three estimates
  set δ := symb k 0 - sigma k 0 0 L n with hδ
  have hδ0 : 0 < δ := sub_pos.2 (sigma_lt_symb hk hL n)
  have hQ' : √(defect k F) ≤ √δ * √E := by
    rw [← Real.sqrt_mul hδ0.le]; exact Real.sqrt_le_sqrt hQ
  have hω : freq (L + R) (n + 1) = (n + 1) * Real.pi / (L + R) := by
    rw [freq]; push_cast; rfl
  have hω0 := freq_pos hM n
  have e1 : √E ≤ √(∫ t, (F t - mean R F t) ^ 2) + √(∫ t, mean R F t ^ 2) := by
    have := sqrt_integral_add_le (hF.sub (mean_nice hF hR)).memLp (mean_nice hF hR).memLp
    simpa only [sub_add_cancel, hFE] using this
  have e2 : √(∫ t, (F t - mean R F t) ^ 2) ≤ (R + 1) * (√(shortC k) * √(defect k F)) := by
    rw [← Real.sqrt_mul (shortC_pos k).le]; exact sqrt_integral_sub_mean_le hk hF hR
  have e3 : √(∫ t, mean R F t ^ 2) ≤ (L + R) / ((n + 1) * Real.pi) *
      (√((1 + R) * (2 * R + longC k) / moment2 k) / R) * √(defect k F) := by
    have hB := longC_nonneg k
    have hM2 := moment2_pos hk
    have h1 : freq (L + R) (n + 1) ^ 2 * (∫ t, mean R F t ^ 2) ≤
        (1 + R) * (2 * R + longC k) / moment2 k * defect k F / R ^ 2 := by
      refine (mean_gap hF hs hL hR hort).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg R))
      rw [div_mul_eq_mul_div, le_div_iff₀ hM2, mul_comm]
      exact moment2_mul_shiftSq_le hk hF hR
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hω0.le, Real.sqrt_div' _ (sq_nonneg R),
      Real.sqrt_sq hR.le, Real.sqrt_mul (by positivity), hω] at h2
    have h3 : (L + R) / ((n + 1) * Real.pi) * ((n + 1) * Real.pi / (L + R)) = 1 := by
      have := Real.pi_pos.ne'
      field_simp
    calc √(∫ t, mean R F t ^ 2) = (L + R) / ((n + 1) * Real.pi) *
          ((n + 1) * Real.pi / (L + R) * √(∫ t, mean R F t ^ 2)) := by
          rw [← mul_assoc, h3, one_mul]
      _ ≤ (L + R) / ((n + 1) * Real.pi) *
          (√((1 + R) * (2 * R + longC k) / moment2 k) * √(defect k F) / R) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hE1 : 0 < √E := Real.sqrt_pos.2 hE0
  set X := (R + 1) * √(shortC k) + (L + R) / ((n + 1) * Real.pi) *
    (√((1 + R) * (2 * R + longC k) / moment2 k) / R) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 : √E ≤ X * √(defect k F) := by
    rw [hX, add_mul, mul_assoc (R + 1)]
    linarith
  have h2 : 1 * √E ≤ √δ * X * √E := by
    rw [one_mul]
    refine h1.trans ((mul_le_mul_of_nonneg_left hQ' hX0).trans (le_of_eq ?_))
    ring
  exact le_of_mul_le_mul_right h2 hE1

/-! ### The limits -/

lemma coeff_tendsto (hk : 0 < k) :
    Tendsto (fun R => √((1 + R) * (2 * R + longC k) / moment2 k) / R) atTop
      (𝓝 √(2 / moment2 k)) := by
  have h1 : Tendsto (fun R : ℝ => (1 / R + 1) * (2 + longC k / R) / moment2 k) atTop
      (𝓝 ((0 + 1) * (2 + 0) / moment2 k)) :=
    (((tendsto_const_nhds.div_atTop tendsto_id).add_const 1).mul
      ((tendsto_const_nhds.div_atTop tendsto_id).const_add 2)).div_const _
  rw [zero_add, one_mul, add_zero] at h1
  refine ((Real.continuous_sqrt.tendsto _).comp h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hB := longC_nonneg k
  have hM := moment2_pos hk
  have h2 : 0 ≤ (1 / R + 1) * (2 + longC k / R) / moment2 k := by positivity
  have h3 : √((1 / R + 1) * (2 + longC k / R) / moment2 k) * √(R ^ 2) =
      √((1 + R) * (2 * R + longC k) / moment2 k) := by
    rw [← Real.sqrt_mul h2]
    congr 1
    field_simp
  rw [Function.comp_apply, eq_div_iff hR.ne', ← h3, Real.sqrt_sq hR.le]

/-- **`L √(σ̂(0) - σ_n) → √(M₂/2) (n+1)π`.** -/
theorem sqrt_gap_tendsto (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => L * √(symb k 0 - sigma k 0 0 L n)) atTop
      (𝓝 (√(moment2 k / 2) * ((n + 1) * Real.pi))) := by
  have hM := moment2_pos hk
  have hn : 0 < ((n : ℝ) + 1) * Real.pi := by positivity
  set Λ := √(moment2 k / 2) * ((n + 1) * Real.pi) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · -- the bound from below, for `c' = max c 0` and a number between `c'` and `Λ`
    obtain ⟨c', h1, h2⟩ := exists_between (max_lt hc hΛ0)
    have hc0 : 0 < c' := (le_max_right c 0).trans_lt h1
    have hcc : c < c' := (le_max_left c 0).trans_lt h1
    -- `R` with `c' e_R < 1`
    have h3 : Tendsto (fun R => c' * (1 / ((n + 1) * Real.pi) *
        (√((1 + R) * (2 * R + longC k) / moment2 k) / R))) atTop
        (𝓝 (c' * (1 / ((n + 1) * Real.pi) * √(2 / moment2 k)))) :=
      ((coeff_tendsto hk).const_mul _).const_mul _
    have h4 : c' * (1 / ((n + 1) * Real.pi) * √(2 / moment2 k)) < 1 := by
      have h5 : 1 / ((n + 1) * Real.pi) * √(2 / moment2 k) = Λ⁻¹ := by
        rw [hΛ, mul_inv, ← Real.sqrt_inv, inv_div, one_div, mul_comm]
      rw [h5, ← div_eq_mul_inv, div_lt_one hΛ0]
      exact h2
    obtain ⟨R, hR1, hR⟩ := ((h3.eventually_lt_const h4).and (eventually_gt_atTop 0)).exists
    set e := 1 / ((n + 1) * Real.pi) * (√((1 + R) * (2 * R + longC k) / moment2 k) / R) with he
    have h6 : 0 < 1 - c' * e := by linarith
    filter_upwards [eventually_gt_atTop 0,
      eventually_ge_atTop (c' * ((R + 1) * √(shortC k) + R * e) / (1 - c' * e))] with L hL hL2
    rw [div_le_iff₀ h6] at hL2
    have h7 := one_le_sqrt_gap hk hL hR n
    have h8 : (L + R) / ((n + 1) * Real.pi) *
        (√((1 + R) * (2 * R + longC k) / moment2 k) / R) = (L + R) * e := by rw [he]; ring
    rw [h8] at h7
    have h9 : c' * ((R + 1) * √(shortC k) + (L + R) * e) ≤ L := by linarith
    have h10 := mul_le_mul_of_nonneg_left h7 hc0.le
    have h11 := mul_le_mul_of_nonneg_left h9 (Real.sqrt_nonneg (symb k 0 - sigma k 0 0 L n))
    linarith
  · filter_upwards [eventually_gt_atTop 0] with L hL
    refine lt_of_le_of_lt ?_ hc
    have h1 := (sigma_sandwich hk hL n).1
    have h2 : √(symb k 0 - sigma k 0 0 L n) ≤ √(moment2 k / 2) * ((n + 1) * Real.pi / L) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ((n : ℝ) + 1) * Real.pi / L),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    refine (mul_le_mul_of_nonneg_left h2 hL.le).trans (le_of_eq ?_)
    rw [hΛ]; field_simp

/-- **The second-order term of the eigenvalues**: `L² (σ̂(0) - σ_n) → M₂/2 · ((n+1)π)²` for a fixed
`n` and `L → ∞`. -/
theorem sigma_second_order (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => L ^ 2 * (symb k 0 - sigma k 0 0 L n)) atTop
      (𝓝 (moment2 k / 2 * ((n + 1) * Real.pi) ^ 2)) := by
  have h1 := (sqrt_gap_tendsto hk n).pow 2
  rw [mul_pow, Real.sq_sqrt (half_pos (moment2_pos hk)).le] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [mul_pow, Real.sq_sqrt (sub_pos.2 (sigma_lt_symb hk hL n)).le]

lemma cos_le_quartic (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + |x| ^ 4 := by
  rcases le_total |x| 1 with h | h
  · have h1 := (abs_le.1 (Real.cos_bound h)).2
    have h2 : 0 ≤ |x| ^ 4 := by positivity
    linarith
  · have h1 := Real.cos_le_one x
    have h2 : |x| ^ 2 ≤ |x| ^ 4 := pow_le_pow_right₀ h (by norm_num)
    rw [sq_abs] at h2
    linarith [sq_nonneg x]

/-- The symbol near `0` up to the fourth order: `σ̂(ξ) ≤ σ̂(0) - M₂ ξ²/2 + M₄ ξ⁴`. -/
lemma symb_le_quartic (hk : 0 < k) (ξ : ℝ) :
    symb k ξ ≤ symb k 0 - moment2 k / 2 * ξ ^ 2 + (∫ u, |u| ^ 4 * ptFun k u) * ξ ^ 4 := by
  have i1 := integrable_ptFun hk
  have i2 := (integrable_sq_mul_ptFun hk).const_mul (ξ ^ 2 / 2)
  have i3 := (integrable_abs_pow_mul_ptFun hk 4).mul_const (ξ ^ 4)
  have h1 : symb k 0 - moment2 k / 2 * ξ ^ 2 + (∫ u, |u| ^ 4 * ptFun k u) * ξ ^ 4 =
      ∫ u, (ptFun k u - ξ ^ 2 / 2 * (u ^ 2 * ptFun k u) + |u| ^ 4 * ptFun k u * ξ ^ 4) := by
    rw [integral_add (i1.sub' i2) i3, integral_sub i1 i2, integral_const_mul, integral_mul_const,
      integral_ptFun hk, moment2]
    ring
  rw [h1, ← integral_ptFun_cos hk ξ]
  refine integral_mono (integrable_ptFun_cos hk ξ) ((i1.sub' i2).fun_add i3) fun u => ?_
  have h2 := mul_le_mul_of_nonneg_left (cos_le_quartic (ξ * u)) (ptFun_pos k u).le
  refine h2.trans (le_of_eq ?_)
  have h3 : |ξ * u| ^ 4 = ξ ^ 4 * |u| ^ 4 := by
    rw [abs_mul, mul_pow, show |ξ| ^ 4 = (|ξ| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [h3]; ring

/-- `L² (σ̂(0) - σ̂(c/L)) → M₂/2 · c²`. -/
theorem symb_second_order (hk : 0 < k) (c : ℝ) :
    Tendsto (fun L => L ^ 2 * (symb k 0 - symb k (c / L))) atTop (𝓝 (moment2 k / 2 * c ^ 2)) := by
  set M4 := ∫ u, |u| ^ 4 * ptFun k u with hM4
  have h1 : Tendsto (fun L : ℝ => moment2 k / 2 * c ^ 2 - M4 * c ^ 4 / L ^ 2) atTop
      (𝓝 (moment2 k / 2 * c ^ 2 - 0)) :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).const_sub _
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    have h2 := symb_le_quartic hk (c / L)
    rw [← hM4] at h2
    have h3 : L ^ 2 * (moment2 k / 2 * (c / L) ^ 2 - M4 * (c / L) ^ 4) =
        moment2 k / 2 * c ^ 2 - M4 * c ^ 4 / L ^ 2 := by field_simp
    rw [← h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L)
  · filter_upwards [eventually_gt_atTop 0] with L hL
    have h2 := (symb_sandwich hk (c / L)).1
    have h3 : L ^ 2 * (moment2 k / 2 * (c / L) ^ 2) = moment2 k / 2 * c ^ 2 := by field_simp
    rw [← h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L)

/-- **The error of `σ_n ≈ σ̂(nπ/L)`** (Appendix C) is of exact order `L⁻²`:
`L² (σ̂(nπ/L) - σ_n) → M₂/2 · (2n+1)π²` for a fixed `n` and `L → ∞`. -/
theorem sigma_sub_symb_limit (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => L ^ 2 * (symb k (n * Real.pi / L) - sigma k 0 0 L n)) atTop
      (𝓝 (moment2 k / 2 * ((2 * n + 1) * Real.pi ^ 2))) := by
  have h1 := (sigma_second_order hk n).sub (symb_second_order hk (n * Real.pi))
  refine (h1.congr fun L => by ring).trans (le_of_eq ?_)
  congr 1; ring

/-- **`σ̂((n+1)π/L)` is closer than `σ̂(nπ/L)`**: `L² (σ̂((n+1)π/L) - σ_n) → 0` for a fixed `n` and
`L → ∞`. -/
theorem sigma_sub_symb_succ (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => L ^ 2 * (symb k ((n + 1) * Real.pi / L) - sigma k 0 0 L n)) atTop (𝓝 0) := by
  have h1 := (sigma_second_order hk n).sub (symb_second_order hk ((n + 1) * Real.pi))
  rw [sub_self] at h1
  exact h1.congr fun L => by ring

end ScopedMemory
