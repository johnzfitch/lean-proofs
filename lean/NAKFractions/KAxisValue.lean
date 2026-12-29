/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Theorem 3.2, last claim: the value
`7/4 + iξ` of the Gauss fraction is not the raw scalar `c^raw(ξ)`, for any real `ξ`.

The proof compares `c^raw(ξ)² D = 8π 16^{-iξ}` (Remark 5.1) with `(7/4 + iξ)² D`, where the bracket
`D` of Proposition 3.4 differs from `1 + 8iξ` by at most `1`: moduli for `ξ ≥ 1`, imaginary parts
for `1/5 ≤ ξ ≤ 1`, real parts for `0 ≤ ξ ≤ 1/5`, and complex conjugation for `ξ < 0`.
-/
import NAKFractions.CFunction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace NAKFractions

open Complex Filter Topology

lemma craw_conj (ξ : ℝ) : craw (-ξ : ℝ) = (starRingEnd ℂ) (craw ξ) := by
  rw [craw, craw, map_div₀, map_mul, ← Gamma_conj, ← Gamma_conj, ← Gamma_conj]
  simp only [map_add, map_mul, map_div₀, conj_I, conj_ofReal, map_ofNat, map_one, ofReal_neg]
  congr 2 <;> ring_nf

/-- Remark 5.1 as an equation: `c^raw(ξ)² D = 8π 16^{-iξ}`, where the bracket `D` of Proposition 3.4
satisfies `|D - (1 + 8iξ)| ≤ 1`. -/
lemma craw_sq_mul (ξ : ℝ) :
    ∃ e : ℂ, ‖e‖ ≤ 1 ∧
      craw ξ ^ 2 * (1 + 8 * I * ξ + e) = 8 * (Real.pi : ℂ) * 16 ^ (-(I * ξ)) := by
  set x : ℂ := 1 + 8 * I * ξ with hx
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h16 : (16 : ℂ) ^ (-(I * ξ)) ≠ 0 := by simp [cpow_eq_zero_iff]
  have h1 := (craw_sq_fraction ξ).inv₀ (pow_ne_zero 2 (craw_ne_zero ξ))
  have h2 := h1.const_mul (8 * Real.pi * (16 : ℂ) ^ (-(I * ξ)))
  have h3 : ∀ N, 8 * Real.pi * (16 : ℂ) ^ (-(I * ξ)) *
      (2 * Real.pi * 16 ^ (-(I * ξ)) * entryFrac (1 + 8 * I * ξ) 0 N)⁻¹ = entryBracket x 0 N := by
    intro N
    rw [entryBracket_eq, mul_inv]
    generalize (16 : ℂ) ^ (-(I * ξ)) = E at *
    field_simp
    ring
  simp_rw [h3] at h2
  set D := 8 * Real.pi * (16 : ℂ) ^ (-(I * ξ)) * (craw ξ ^ 2)⁻¹ with hD
  refine ⟨D - x, ?_, ?_⟩
  · have h4 : Tendsto (fun N => ‖entryBracket x 0 (N + 1) - x‖) atTop (𝓝 ‖D - x‖) :=
      ((h2.comp (tendsto_add_atTop_nat 1)).sub_const x).norm
    refine le_of_tendsto' h4 fun N => ?_
    set β : ℕ → ℝ := fun k => (2 * (k : ℝ) + 1) ^ 2 with hβ
    have e1 : (fun k : ℕ => ((2 * k + 1) ^ 2 - 0 ^ 2 : ℂ)) = fun k => (β k : ℂ) := by
      ext k; rw [hβ]; push_cast; ring
    have h5 := tail_re (β := β) (x := fun k : ℕ => if k = 0 then x else 2 * x) (r := 1)
      (fun k => by positivity) one_pos (fun k => by
        by_cases h : k = 0
        · simp [h, hx]
        · simp only [h, ite_false]
          simp [hx]) 1 N
    rw [entryBracket, e1, tail_succ, ite_eq_left rfl, add_sub_cancel_left, zero_add, norm_div]
    set t := tail (fun k : ℕ => if k = 0 then x else 2 * x) (fun k => (β k : ℂ)) 1 N
    have h6 : 1 ≤ ‖t‖ := h5.trans (re_le_norm t)
    have h7 : ‖(β 0 : ℂ)‖ = 1 := by simp [hβ]
    rw [h7, div_le_one (by linarith)]
    exact h6
  · rw [add_sub_cancel, hD, mul_comm, inv_mul_cancel_right₀ (pow_ne_zero 2 (craw_ne_zero ξ))]

/-- **Theorem 3.2**, last claim: the value of the fraction is not the raw scalar, for any real `ξ`.
-/
theorem craw_ne_value (ξ : ℝ) : craw ξ ≠ 7 / 4 + I * ξ := by
  -- the claim for `ξ ≥ 0`, from the square and the bracket `D ≈ 1 + 8iξ`
  have main : ∀ t : ℝ, 0 ≤ t → craw t ≠ 7 / 4 + I * t := by
    intro t ht h
    obtain ⟨e, he, h1⟩ := craw_sq_mul t
    have hπ1 := Real.pi_gt_three
    have hπ2 := Real.pi_lt_d2
    set θ := t * Real.log 16 with hθ
    have h16 : (16 : ℂ) ^ (-(I * t)) = cexp ((-θ : ℝ) * I) := by
      rw [cpow_def_of_ne_zero (by norm_num), hθ]
      have : Complex.log 16 = (Real.log 16 : ℝ) := by
        rw [ofReal_log (by norm_num)]; norm_num
      rw [this]; congr 1; push_cast; ring
    have hl1 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have hl2 := Real.log_two_lt_d9
    have hl3 := Real.log_two_gt_d9
    have hre : |e.re| ≤ 1 := (abs_re_le_norm e).trans he
    have him : |e.im| ≤ 1 := (abs_im_le_norm e).trans he
    rw [abs_le] at hre him
    rw [h, h16] at h1
    have h2 := congr_arg re h1
    have h3 := congr_arg im h1
    have e1 : (8 * (Real.pi : ℂ) * cexp ((-θ : ℝ) * I)) =
        ((8 * Real.pi : ℝ) : ℂ) * cexp ((-θ : ℝ) * I) := by push_cast; ring
    rw [e1, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg] at h2
    rw [e1, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg] at h3
    have e2 : ((7 / 4 + I * t) ^ 2 * (1 + 8 * I * t + e) : ℂ).re =
        (49 / 16 - t ^ 2) * (1 + e.re) - 7 / 2 * t * (8 * t + e.im) := by
      simp [pow_two]; ring
    have e3 : ((7 / 4 + I * t) ^ 2 * (1 + 8 * I * t + e) : ℂ).im =
        (49 / 16 - t ^ 2) * (8 * t + e.im) + 7 / 2 * t * (1 + e.re) := by
      simp [pow_two]; ring
    rw [e2] at h2
    rw [e3] at h3
    rcases le_total 1 t with h4 | h4
    · -- moduli
      have h5 := congr_arg norm h1
      rw [e1, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by positivity), norm_pow, ← normSq_eq_norm_sq] at h5
      have h6 : normSq (7 / 4 + I * t) = 49 / 16 + t ^ 2 := by simp [normSq_apply]; ring
      have h7 : 7 ≤ ‖(1 + 8 * I * t + e : ℂ)‖ := by
        refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
        have : (1 + 8 * I * t + e : ℂ).im = 8 * t + e.im := by simp
        rw [this]; linarith
      rw [h6] at h5
      have h8 : (65 / 16 : ℝ) * 7 ≤ (49 / 16 + t ^ 2) * ‖(1 + 8 * I * t + e : ℂ)‖ :=
        mul_le_mul (by linarith [one_le_pow₀ h4 (n := 2)]) h7 (by norm_num) (by positivity)
      linarith
    · have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht h4
      rcases le_total t (1 / 5) with h5 | h5
      · -- real parts
        have h6 := Real.one_sub_sq_div_two_le_cos (x := θ)
        have h7 : 0 ≤ θ := by positivity
        have h8 : θ ≤ 14 / 25 := by
          have : t * Real.log 16 ≤ 1 / 5 * (14 / 5) := by gcongr; linarith
          linarith
        have h9 : 4 / 5 ≤ Real.cos θ := by linarith [pow_le_pow_left₀ h7 h8 2]
        have h10 : 3 * (4 / 5) ≤ Real.pi * Real.cos θ := by gcongr
        have h11 : (49 / 16 - t ^ 2) * (1 + e.re) ≤ 49 / 16 * 2 :=
          mul_le_mul (by linarith [sq_nonneg t]) (by linarith) (by linarith) (by norm_num)
        have h12 : -(7 / 2 * t * (8 * t + e.im)) ≤ 7 / 10 := by
          have : 0 ≤ t * (1 + e.im) := mul_nonneg ht (by linarith)
          have h13 : -(7 / 2 * t * (8 * t + e.im)) =
              7 / 2 * t - 7 / 2 * (t * (1 + e.im)) - 28 * t ^ 2 := by ring
          linarith [sq_nonneg t]
        linarith
      · -- imaginary parts
        have h6 : 0 ≤ Real.sin θ :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            ((mul_le_of_le_one_left (by linarith) h4).trans (by linarith))
        have h7 : 0 ≤ Real.pi * Real.sin θ := by positivity
        have h8 : (49 / 16 - t ^ 2) * (8 * t - 1) ≤ (49 / 16 - t ^ 2) * (8 * t + e.im) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h9 : 0 ≤ 7 / 2 * t * (1 + e.re) := mul_nonneg (by linarith) (by linarith)
        have h10 : 0 < (49 / 16 - t ^ 2) * (8 * t - 1) := mul_pos (by linarith) (by linarith)
        linarith
  rcases le_total 0 ξ with h | h
  · exact main ξ h
  · intro h1
    refine main (-ξ) (by linarith) ?_
    rw [craw_conj, h1]
    simp only [map_add, map_mul, map_div₀, conj_I, conj_ofReal, map_ofNat, ofReal_neg]
    ring

end NAKFractions
