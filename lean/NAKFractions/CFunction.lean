/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity": Proposition 3.4, the c-function and
the Plancherel density from Ramanujan's fraction, and the formula for the square of the raw scalar
in Remark 5.1.
-/
import NAKFractions.Ramanujan
import NAKFractions.Scalars

namespace NAKFractions

open Filter Topology Complex
open scoped Real

/-- The truncations of the bracket `x + (1²-n²)/(2x + (3²-n²)/(2x + (5²-n²)/(2x + ⋯)))` in
Proposition 3.4, the denominator of the fraction of Entry 25. -/
noncomputable def entryBracket (x n : ℂ) (N : ℕ) : ℂ :=
  tail (fun k => if k = 0 then x else 2 * x) (fun k => (2 * k + 1) ^ 2 - n ^ 2) 0 N

lemma entryBracket_eq (x n : ℂ) (N : ℕ) : entryBracket x n N = 4 * (entryFrac x n N)⁻¹ := by
  rw [entryBracket, entryFrac, inv_div]
  ring

/-- **Remark 5.1**: `c^raw(ξ)² = 2π 16^{-iξ} · 4/(x + 1²/(2x + 3²/(2x + ⋯)))` with `x = 1 + 8iξ`,
for every real `ξ`. -/
theorem craw_sq_fraction (ξ : ℝ) :
    Tendsto (fun N => 2 * π * 16 ^ (-(I * ξ)) * entryFrac (1 + 8 * I * ξ) 0 N) atTop
      (𝓝 (craw ξ ^ 2)) := by
  have h := (entry25 (x := 1 + 8 * I * ξ) (n := 0) (by simp) (by simp)).const_mul
    (2 * π * (16 : ℂ) ^ (-(I * ξ)))
  have h1 : (16 : ℂ) ^ (-(I * ξ)) = (4 ^ (-(I * ξ))) ^ 2 := by
    rw [four_cpow, ← cpow_nat_mul, show (16 : ℂ) = ((4 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) by norm_num,
      mul_cpow_ofReal_nonneg (by norm_num) (by norm_num), ofReal_ofNat, four_cpow,
      ← cpow_add _ _ two_ne_zero]
    congr 1; push_cast; ring
  have h2 : (√(2 * π) : ℂ) ^ 2 = 2 * π := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  have h3 : craw ξ ^ 2 = 2 * π * (16 : ℂ) ^ (-(I * ξ)) *
      (Gamma ((1 + 8 * I * ξ + 0 + 1) / 4) * Gamma ((1 + 8 * I * ξ - 0 + 1) / 4) /
        (Gamma ((1 + 8 * I * ξ + 0 + 3) / 4) * Gamma ((1 + 8 * I * ξ - 0 + 3) / 4))) := by
    rw [craw_eq_duplication, h1, mul_pow, mul_pow, h2,
      show ((1 + 8 * I * ξ + 0 + 1) / 4 : ℂ) = 1 / 2 + 2 * I * ξ by ring,
      show ((1 + 8 * I * ξ - 0 + 1) / 4 : ℂ) = 1 / 2 + 2 * I * ξ by ring,
      show ((1 + 8 * I * ξ + 0 + 3) / 4 : ℂ) = 1 + 2 * I * ξ by ring,
      show ((1 + 8 * I * ξ - 0 + 3) / 4 : ℂ) = 1 + 2 * I * ξ by ring]
    ring
  rw [h3]
  exact h

/-- **Proposition 3.4**, equation (20): for real `ξ ≠ 0` and `x = 1 + 8iξ`,
`c(1/2 + iξ, 3/2)² = -π/(8ξ²) ((4iξ-1)/(4iξ+1))² (x + 1²/(2x + 3²/(2x + 5²/(2x + ⋯))))`. -/
theorem cFun_sq_fraction {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun N => -(π / (8 * ξ ^ 2)) * ((4 * I * ξ - 1) / (4 * I * ξ + 1)) ^ 2 *
      entryBracket (1 + 8 * I * ξ) 0 N) atTop (𝓝 (cFun (1 / 2 + I * ξ) (3 / 2) ^ 2)) := by
  have hξ' : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h16 : (16 : ℂ) ^ (-(I * ξ)) ≠ 0 := by simp [cpow_eq_zero_iff]
  have h4 : (16 : ℂ) ^ (-(I * ξ)) = (4 ^ (-(I * ξ))) ^ 2 := by
    rw [four_cpow, ← cpow_nat_mul, show (16 : ℂ) = ((4 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) by norm_num,
      mul_cpow_ofReal_nonneg (by norm_num) (by norm_num), ofReal_ofNat, four_cpow,
      ← cpow_add _ _ two_ne_zero]
    congr 1; push_cast; ring
  have h1 := (craw_sq_fraction ξ).inv₀ (pow_ne_zero 2 (craw_ne_zero ξ))
  have h2 := h1.const_mul ((craw ξ * cFun (1 / 2 + I * ξ) (3 / 2)) ^ 2)
  have h3 : (craw ξ * cFun (1 / 2 + I * ξ) (3 / 2)) ^ 2 * (craw ξ ^ 2)⁻¹ =
      cFun (1 / 2 + I * ξ) (3 / 2) ^ 2 := by
    have := craw_ne_zero ξ
    field_simp
  rw [h3, craw_mul_cFun hξ] at h2
  refine h2.congr fun N => ?_
  have a1 : (4 * I * ξ + 1 : ℂ) ≠ 0 := fun h => by
    have := congr_arg re h; simp at this
  have a2 : (I * ξ + 1 / 4 : ℂ) ≠ 0 := fun h => by
    have := congr_arg re h; simp at this
  have e1 : (I * ξ - 1 / 4 : ℂ) / (I * ξ + 1 / 4) = (4 * I * ξ - 1) / (4 * I * ξ + 1) := by
    rw [div_eq_div_iff a2 a1]; ring
  rw [e1, mul_pow, div_pow ((π : ℂ) * _), mul_pow (π : ℂ), ← h4, mul_pow I, I_sq, mul_inv,
    entryBracket_eq]
  generalize ((4 * I * ξ - 1 : ℂ) / (4 * I * ξ + 1)) ^ 2 = q
  generalize (16 : ℂ) ^ (-(I * ξ)) = E at *
  generalize entryFrac (1 + 8 * I * ξ) 0 N = F
  field_simp
  ring

/-! ### The Plancherel density -/

/-- `Γ(1/2 + w) Γ(1/2 - w)/(Γ(1 + w) Γ(1 - w)) = tan(πw)/w`. -/
lemma gamma_quotient_tan {w : ℂ} (hw : w ≠ 0) (hs : sin (π * w) ≠ 0) :
    Gamma (1 / 2 + w) * Gamma (1 / 2 - w) / (Gamma (1 + w) * Gamma (1 - w)) =
      sin (π * w) / (w * cos (π * w)) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h1 := Gamma_mul_Gamma_one_sub (1 / 2 + w)
  have h2 := Gamma_mul_Gamma_one_sub w
  rw [show (1 - (1 / 2 + w) : ℂ) = 1 / 2 - w by ring,
    show (π * (1 / 2 + w) : ℂ) = π * w + π / 2 by ring, sin_add_pi_div_two] at h1
  rw [h1, add_comm 1 w, Gamma_add_one _ hw, mul_assoc, h2]
  field_simp

/-- The value of Entry 25 at `x = 1`, `n = 8iξ`: `tanh(2πξ)/(2ξ)`. -/
lemma entry25_tanh {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (entryFrac 1 (8 * I * ξ)) atTop (𝓝 ((Real.tanh (2 * π * ξ) / (2 * ξ) : ℝ) : ℂ)) := by
  have h := entry25 (x := 1) (n := 8 * I * ξ) (by simp) (by simp)
  have hw : (2 * ξ * I : ℂ) ≠ 0 := by
    have : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
    simp [this]
  have hπ := Real.pi_pos
  have e1 : (π * (2 * ξ * I) : ℂ) = ((2 * π * ξ : ℝ) : ℂ) * I := by push_cast; ring
  have hsinh : Real.sinh (2 * π * ξ) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; positivity
  have hs : sin (π * (2 * ξ * I)) ≠ 0 := by
    rw [e1, sin_mul_I, ← ofReal_sinh]
    exact mul_ne_zero (by exact_mod_cast hsinh) I_ne_zero
  have h2 := gamma_quotient_tan hw hs
  rw [show ((1 + 8 * I * ξ + 1) / 4 : ℂ) = 1 / 2 + 2 * ξ * I by ring,
    show ((1 - 8 * I * ξ + 1) / 4 : ℂ) = 1 / 2 - 2 * ξ * I by ring,
    show ((1 + 8 * I * ξ + 3) / 4 : ℂ) = 1 + 2 * ξ * I by ring,
    show ((1 - 8 * I * ξ + 3) / 4 : ℂ) = 1 - 2 * ξ * I by ring, h2, e1, sin_mul_I, cos_mul_I] at h
  convert h using 2
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : cosh ((2 * π * ξ : ℝ) : ℂ) ≠ 0 := by
    rw [← ofReal_cosh]; exact_mod_cast (Real.cosh_pos _).ne'
  have hξ' : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  rw [ofReal_div, ofReal_div, ofReal_sinh, ofReal_cosh]
  push_cast at hc ⊢
  field_simp

/-- **Proposition 3.4**, equation (21): for real `ξ ≠ 0`,
`ξ tanh 2πξ = 8ξ²/(1 + (1²+64ξ²)/(2 + (3²+64ξ²)/(2 + (5²+64ξ²)/(2 + ⋯))))`. -/
theorem density_fraction {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun N => 8 * (ξ : ℂ) ^ 2 / tail (fun k => if k = 0 then 1 else 2)
      (fun k => (2 * k + 1) ^ 2 + 64 * ξ ^ 2) 0 N) atTop
      (𝓝 ((ξ * Real.tanh (2 * π * ξ) : ℝ) : ℂ)) := by
  have h := (entry25_tanh hξ).const_mul (2 * (ξ : ℂ) ^ 2)
  have hξ' : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  have e : 2 * (ξ : ℂ) ^ 2 * ((Real.tanh (2 * π * ξ) / (2 * ξ) : ℝ) : ℂ) =
      ((ξ * Real.tanh (2 * π * ξ) : ℝ) : ℂ) := by push_cast; field_simp
  rw [e] at h
  refine h.congr fun N => ?_
  have e1 : (fun k : ℕ => (2 * k + 1 : ℂ) ^ 2 - (8 * I * ξ) ^ 2) =
      fun k : ℕ => (2 * k + 1 : ℂ) ^ 2 + 64 * ξ ^ 2 := by
    ext k; rw [mul_pow, mul_pow, I_sq]; ring
  rw [entryFrac, e1, mul_one]
  ring

/-- `|c^raw(ξ)|² = π tanh(2πξ)/ξ`, from the proof of Proposition 3.4. -/
theorem norm_craw_sq {ξ : ℝ} (hξ : ξ ≠ 0) : ‖craw ξ‖ ^ 2 = π * Real.tanh (2 * π * ξ) / ξ := by
  have h := entry25 (x := 1) (n := 8 * I * ξ) (by simp) (by simp)
  have h1 := tendsto_nhds_unique h (entry25_tanh hξ)
  rw [show ((1 + 8 * I * ξ + 1) / 4 : ℂ) = 1 / 2 + 2 * I * ξ by ring,
    show ((1 - 8 * I * ξ + 1) / 4 : ℂ) = (starRingEnd ℂ) (1 / 2 + 2 * I * ξ) by
      simp only [map_add, map_mul, map_div₀, conj_I, conj_ofReal, map_ofNat, map_one]; ring,
    show ((1 + 8 * I * ξ + 3) / 4 : ℂ) = 1 + 2 * I * ξ by ring,
    show ((1 - 8 * I * ξ + 3) / 4 : ℂ) = (starRingEnd ℂ) (1 + 2 * I * ξ) by
      simp only [map_add, map_mul, conj_I, conj_ofReal, map_ofNat, map_one]; ring,
    Gamma_conj, Gamma_conj, mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq,
    ← ofReal_div, ofReal_inj] at h1
  have h4 : ‖(4 : ℂ) ^ (-(I * ξ))‖ = 1 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simp
  rw [craw_eq_duplication, norm_mul, norm_mul, h4, norm_div, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one, mul_pow, Real.sq_sqrt (by positivity),
    div_pow, h1]
  field_simp

/-- **Proposition 3.4**, the Plancherel density: `π |c(1/2 + iξ, 3/2)|^{-2} = ξ tanh 2πξ`. -/
theorem plancherel_density {ξ : ℝ} (hξ : ξ ≠ 0) :
    π * (‖cFun (1 / 2 + I * ξ) (3 / 2)‖ ^ 2)⁻¹ = ξ * Real.tanh (2 * π * ξ) := by
  have h1 := congr_arg (fun w => ‖w‖ ^ 2) (craw_mul_cFun hξ)
  have hπ := Real.pi_pos
  have h4 : ‖(4 : ℂ) ^ (-(I * ξ))‖ = 1 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simp
  have a2 : (I * ξ + 1 / 4 : ℂ) ≠ 0 := fun h => by
    have := congr_arg re h; simp at this
  have h5 : ‖(I * ξ - 1 / 4 : ℂ) / (I * ξ + 1 / 4)‖ = 1 := by
    have : (I * ξ - 1 / 4 : ℂ) = -(starRingEnd ℂ) (I * ξ + 1 / 4) := by
      simp only [map_add, map_mul, map_div₀, conj_I, conj_ofReal, map_ofNat, map_one]; ring
    rw [this, norm_div, norm_neg, norm_conj, div_self (norm_ne_zero_iff.2 a2)]
  rw [norm_mul, norm_mul, h5, one_mul, norm_div, norm_mul, h4, mul_one, norm_mul, norm_I, one_mul,
    norm_real, norm_real, mul_pow, norm_craw_sq hξ, div_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs] at h1
  have ht : Real.tanh (2 * π * ξ) ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    refine div_ne_zero ?_ (Real.cosh_pos _).ne'
    rw [Ne, Real.sinh_eq_zero]; positivity
  have hc : ‖cFun (1 / 2 + I * ξ) (3 / 2)‖ ^ 2 = π / (ξ * Real.tanh (2 * π * ξ)) := by
    generalize ‖cFun (1 / 2 + I * ξ) (3 / 2)‖ ^ 2 = M at h1
    generalize Real.tanh (2 * π * ξ) = t at h1 ht
    rw [eq_div_iff (mul_ne_zero hξ ht)]
    field_simp at h1
    linear_combination h1
  rw [hc]
  field_simp

end NAKFractions
