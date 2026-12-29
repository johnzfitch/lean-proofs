/-
"Three Models, One Forcing", Section 6, the comparison of the models: the action of `A` on the
characters of `N` (Proposition 6.5), the zero mode (Definition 6.7), the raw `K`-side scalars and
the normalization defect `Δ_{3/2}` (Definition 6.9, equation (K-c), Proposition 6.10), and the
identity of Theorem 7.1.

`Δ_{3/2}` is defined as a quotient, so Proposition 6.10 and the first display of Theorem 7.1 are
cancellations, as the paper says. The content is the closed form of `Δ_{3/2}`, its value at
`ξ = 0`, and that it is not `1`.
-/
import ThreeModels.CFunction
import ThreeModels.GammaQuarter
import ThreeModels.Metaplectic
import ThreeModels.Whittaker
import EichlerKernel.Symbol
import Mathlib.Analysis.Real.Pi.Bounds

namespace ThreeModels

open Complex Set Filter Topology ComplexConjugate EichlerKernel

/-! ### Proposition 6.5 -/

/-- The character `ψ_n(ñ(x)) = e^{2πinx}` as a function of `x`. -/
noncomputable def psiN (n x : ℝ) : ℂ := exp (2 * Real.pi * I * n * x)

/-- **Proposition 6.5**: conjugation by `ã(r)` sends `ψ_n` to `ψ_{rn}`. For every function `ψ` on
the group with `ψ(ñ(x)) = ψ_n(x)`, one has `ψ(ã(r) ñ(x) ã(r)^{-1}) = ψ_{rn}(x)`. -/
theorem psiN_conj (n x : ℝ) {r : ℝ} (hr : 0 < r) (ψ : Mp → ℂ)
    (hψ : ∀ x, ψ (Mp.nUp x) = psiN n x) :
    ψ (Mp.aUp r hr * Mp.nUp x * (Mp.aUp r hr)⁻¹) = psiN (r * n) x := by
  rw [Mp.conj_up, hψ, psiN, psiN]
  congr 1; push_cast; ring

/-- **Proposition 6.5, the coupling**: the radial function of the mode `n` depends on `n` and `y`
only through `|n| y`. The mode `rn` at `y` is the mode `n` at `ry`, for `r > 0`. -/
theorem radial_coupling (k n y : ℝ) (μ : ℂ) {r : ℝ} (hr : 0 < r) :
    whittaker (kap k (r * n)) μ (4 * Real.pi * |r * n| * y) =
      whittaker (kap k n) μ (4 * Real.pi * |n| * (r * y)) := by
  have h : kap k (r * n) = kap k n := by
    rcases lt_trichotomy n 0 with h | rfl | h
    · rw [kap_neg k h, kap_neg k (mul_neg_of_pos_of_neg hr h)]
    · rw [mul_zero]
    · rw [kap_pos k h, kap_pos k (mul_pos hr h)]
  rw [h, abs_mul, abs_of_pos hr]
  congr 1; ring

/-! ### Definition 6.7, the zero mode -/

/-- **Definition 6.7**: for `s ≠ 1/2` the solutions on `(0,∞)` of the radial equation of the zero
mode, `-y² w'' = s(1-s) w`, are the functions `C₊ y^s + C₋ y^{1-s}`. On the unitary axis
`s = 1/2 + iξ`, `ξ ≠ 0`, these are `C₊ y^{1/2+iξ} + C₋ y^{1/2-iξ}`. For `ξ = 0` there is also the
solution `y^{1/2} log y`. -/
theorem zero_mode {s : ℂ} (hs : s ≠ 1 / 2) {w w' w'' : ℝ → ℂ}
    (h1 : ∀ y, 0 < y → HasDerivAt w (w' y) y) (h2 : ∀ y, 0 < y → HasDerivAt w' (w'' y) y) :
    (∀ y : ℝ, 0 < y → -(y : ℂ) ^ 2 * w'' y = s * (1 - s) * w y) ↔
      ∃ C D : ℂ, ∀ y : ℝ, 0 < y → w y = C * (y : ℂ) ^ s + D * (y : ℂ) ^ (1 - s) := by
  have key : ∀ y : ℝ, 0 < y → ∀ a : ℂ, HasDerivAt (fun y : ℝ => (y : ℂ) ^ a)
      (a * (y : ℂ) ^ (a - 1)) y := fun y hy a => hasDerivAt_ofReal_cpow hy
  constructor
  · intro h
    have hc : ∀ a : ℂ, a * (1 - a) = s * (1 - s) →
        ∃ C : ℂ, ∀ y : ℝ, 0 < y → y * w' y - (1 - a) * w y = C * (y : ℂ) ^ a := by
      intro a ha
      have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt
          (fun y : ℝ => (y * w' y - (1 - a) * w y) * (y : ℂ) ^ (-a)) 0 y := by
        intro y hy
        have hy : 0 < y := hy
        have h0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
        have h3 := ((((hasDerivAt_id' y).ofReal_comp).fun_mul (h2 y hy)).fun_sub
          ((h1 y hy).const_mul (1 - a))).fun_mul (key y hy (-a))
        refine h3.congr_deriv ?_
        rw [cpow_sub _ _ h0, cpow_one]
        have h4 := h y hy
        field_simp
        push_cast
        linear_combination -((y : ℂ) ^ (-a)) * h4 + w y * (y : ℂ) ^ (-a) * ha
      obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
        fun y hy => (hd y hy).deriv
      refine ⟨C, fun y hy => ?_⟩
      have h0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
      have h4 : (y : ℂ) ^ (-a) * (y : ℂ) ^ a = 1 := by rw [← cpow_add _ _ h0]; simp
      rw [← hC y hy]
      linear_combination -(y * w' y - (1 - a) * w y) * h4
    obtain ⟨C, hC⟩ := hc s rfl
    obtain ⟨D, hD⟩ := hc (1 - s) (by ring)
    have h3 : 2 * s - 1 ≠ 0 := fun h => hs (by linear_combination h / 2)
    refine ⟨C / (2 * s - 1), -D / (2 * s - 1), fun y hy => ?_⟩
    field_simp
    linear_combination hC y hy - hD y hy
  · rintro ⟨C, D, h⟩ y hy
    have h0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    have e1 : ∀ y : ℝ, 0 < y →
        w' y = C * (s * (y : ℂ) ^ (s - 1)) + D * ((1 - s) * (y : ℂ) ^ (1 - s - 1)) := by
      intro y hy
      refine (h1 y hy).unique (HasDerivAt.congr_of_eventuallyEq
        (((key y hy s).const_mul C).fun_add ((key y hy (1 - s)).const_mul D)) ?_)
      filter_upwards [lt_mem_nhds hy] with t ht using h t ht
    have e2 : w'' y = C * (s * ((s - 1) * (y : ℂ) ^ (s - 1 - 1))) +
        D * ((1 - s) * ((1 - s - 1) * (y : ℂ) ^ (1 - s - 1 - 1))) := by
      refine (h2 y hy).unique (HasDerivAt.congr_of_eventuallyEq
        ((((key y hy (s - 1)).const_mul s).const_mul C).fun_add
          (((key y hy (1 - s - 1)).const_mul (1 - s)).const_mul D)) ?_)
      filter_upwards [lt_mem_nhds hy] with t ht using e1 t ht
    rw [e2, h y hy]
    simp only [cpow_sub _ _ h0, cpow_one]
    field_simp
    ring

/-! ### Definition 6.9 -/

/-- **The point `ξ = 0` in Definition 6.7**: `y^{1/2} log y` is a solution of the radial equation of
the zero mode with `s(1-s) = 1/4`, and it is not of the form `C₊ y^{1/2} + C₋ y^{1/2}`. -/
theorem zero_mode_log : ∃ w w' w'' : ℝ → ℂ, (∀ y, 0 < y → w y = ((√y * Real.log y : ℝ) : ℂ)) ∧
    (∀ y, 0 < y → HasDerivAt w (w' y) y) ∧ (∀ y, 0 < y → HasDerivAt w' (w'' y) y) ∧
    (∀ y : ℝ, 0 < y → -(y : ℂ) ^ 2 * w'' y = 1 / 4 * w y) ∧
    ¬ ∃ C D : ℂ, ∀ y : ℝ, 0 < y →
      w y = C * (y : ℂ) ^ (1 / 2 : ℂ) + D * (y : ℂ) ^ (1 / 2 : ℂ) := by
  refine ⟨fun y => ((√y * Real.log y : ℝ) : ℂ),
    fun y => (((Real.log y / 2 + 1) / √y : ℝ) : ℂ),
    fun y => ((-(√y * Real.log y) / (4 * y ^ 2) : ℝ) : ℂ), fun _ _ => rfl, fun y hy => ?_,
    fun y hy => ?_, fun y hy => ?_, ?_⟩
  · have hs : 0 < √y := Real.sqrt_pos.2 hy
    have hq := Real.sq_sqrt hy.le
    refine HasDerivAt.ofReal_comp (f := fun y : ℝ => √y * Real.log y) ?_
    convert (Real.hasDerivAt_sqrt hy.ne').mul (Real.hasDerivAt_log hy.ne') using 1
    field_simp
    linear_combination -2 * hq
  · have hs : 0 < √y := Real.sqrt_pos.2 hy
    have hq := Real.sq_sqrt hy.le
    refine HasDerivAt.ofReal_comp (f := fun y : ℝ => (Real.log y / 2 + 1) / √y) ?_
    convert (((Real.hasDerivAt_log hy.ne').div_const 2).add_const 1).div
      (Real.hasDerivAt_sqrt hy.ne') hs.ne' using 1
    field_simp
    rw [show √y ^ 4 = (√y ^ 2) ^ 2 by ring, hq]
    ring
  · push_cast
    have : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    field_simp
  · rintro ⟨C, D, h⟩
    have h1 := h 1 one_pos
    have h2 := h (Real.exp 1) (Real.exp_pos 1)
    simp only [Real.log_one, mul_zero, ofReal_zero, ofReal_one, one_cpow, mul_one] at h1
    rw [← add_mul, ← h1, zero_mul] at h2
    simp only [Real.log_exp, mul_one] at h2
    exact (Real.sqrt_pos.2 (Real.exp_pos 1)).ne' (by exact_mod_cast h2)

/-- The raw `K`-side scalar `Γ(3/4+iξ) Γ(1/4+iξ) / Γ(1+2iξ)`. -/
noncomputable def cRaw (ξ : ℝ) : ℂ :=
  Gamma (3 / 4 + ξ * I) * Gamma (1 / 4 + ξ * I) / Gamma (1 + 2 * ξ * I)

/-- The reflected companion `Γ(3/4-iξ) Γ(5/4-iξ) / Γ(1-2iξ)`. -/
noncomputable def cRawS (ξ : ℝ) : ℂ :=
  Gamma (3 / 4 - ξ * I) * Gamma (5 / 4 - ξ * I) / Gamma (1 - 2 * ξ * I)

/-- **Definition 6.9**, the normalization defect `Δ_{3/2} = a_{3/2} / (c^{raw} c^{raw,σ})`. -/
noncomputable def defect (ξ : ℝ) : ℂ := (symb (3 / 2) ξ : ℂ) / (cRaw ξ * cRawS ξ)

lemma Gamma_quarter_ne {a : ℂ} (ha : 0 < a.re) (b : ℝ) : Gamma (a + b * I) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by simpa using ha)

lemma Gamma_quarter_ne' {a : ℂ} (ha : 0 < a.re) (b : ℝ) : Gamma (a - b * I) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by simpa using ha)

lemma Gamma_two_ne (ξ : ℝ) : Gamma (1 + 2 * ξ * I) ≠ 0 := by
  have := Gamma_quarter_ne (a := 1) (by norm_num) (2 * ξ)
  push_cast at this; exact this

lemma Gamma_two_ne' (ξ : ℝ) : Gamma (1 - 2 * ξ * I) ≠ 0 := by
  have := Gamma_quarter_ne' (a := 1) (by norm_num) (2 * ξ)
  push_cast at this; exact this

/-- **Corollary 5.7**: `a_{3/2}(ξ) = |Γ(3/4+iξ)|² / Γ(3/2)`. -/
theorem symb_three_halves (ξ : ℝ) :
    symb (3 / 2) ξ = ‖Gamma (3 / 4 + ξ * I)‖ ^ 2 / Real.Gamma (3 / 2) := by
  rw [symb, show (((3 / 2 : ℝ) : ℂ) / 2 + ξ * I) = 3 / 4 + ξ * I by push_cast; ring]

lemma symb_three_halves' (ξ : ℝ) : (symb (3 / 2) ξ : ℂ) =
    Gamma (3 / 4 + ξ * I) * Gamma (3 / 4 - ξ * I) / Gamma (3 / 2) := by
  have h : Gamma (3 / 4 - ξ * I) = conj (Gamma (3 / 4 + ξ * I)) := by
    rw [← Gamma_conj]
    congr 1
    simp only [map_add, map_mul, map_div₀, conj_ofReal, conj_I, map_ofNat]
    ring
  rw [symb_three_halves, h, mul_conj, normSq_eq_norm_sq, ofReal_div, ← Gamma_ofReal]
  push_cast; rfl

/-- **Definition 6.9, the closed form of the defect**:
`Δ_{3/2}(ξ) = Γ(1+2iξ) Γ(1-2iξ) / (Γ(3/2) Γ(1/4+iξ) Γ(5/4-iξ))`. -/
theorem defect_eq (ξ : ℝ) : defect ξ = Gamma (1 + 2 * ξ * I) * Gamma (1 - 2 * ξ * I) /
    (Gamma (3 / 2) * Gamma (1 / 4 + ξ * I) * Gamma (5 / 4 - ξ * I)) := by
  have h1 := Gamma_quarter_ne (a := 3 / 4) (by norm_num) ξ
  have h2 := Gamma_quarter_ne' (a := 3 / 4) (by norm_num) ξ
  have h3 := Gamma_quarter_ne (a := 1 / 4) (by norm_num) ξ
  have h4 := Gamma_quarter_ne' (a := 5 / 4) (by norm_num) ξ
  have h5 := Gamma_two_ne ξ
  have h6 := Gamma_two_ne' ξ
  have h7 : Gamma (3 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  rw [defect, symb_three_halves', cRaw, cRawS]
  generalize Gamma (3 / 4 + ξ * I) = g1 at *
  generalize Gamma (3 / 4 - ξ * I) = g2 at *
  generalize Gamma (1 / 4 + ξ * I) = g3 at *
  generalize Gamma (5 / 4 - ξ * I) = g4 at *
  field_simp

/-- **Proposition 6.10** and equation (13) of **Theorem 7.1**:
`a_{3/2}(ξ) = Δ_{3/2}(ξ) c^{raw}(ξ) c^{raw,σ}(ξ)`. -/
theorem symb_eq_defect_mul (ξ : ℝ) : (symb (3 / 2) ξ : ℂ) = defect ξ * cRaw ξ * cRawS ξ := by
  have h1 : cRaw ξ ≠ 0 := div_ne_zero (mul_ne_zero
    (Gamma_quarter_ne (a := 3 / 4) (by norm_num) ξ) (Gamma_quarter_ne (a := 1 / 4) (by norm_num) ξ))
    (Gamma_two_ne ξ)
  have h2 : cRawS ξ ≠ 0 := div_ne_zero (mul_ne_zero
    (Gamma_quarter_ne' (a := 3 / 4) (by norm_num) ξ)
    (Gamma_quarter_ne' (a := 5 / 4) (by norm_num) ξ)) (Gamma_two_ne' ξ)
  rw [defect]
  field_simp

/-! ### Equation (K-c) -/

/-- **Equation (K-c), the first identity**:
`c^{raw}(ξ) c(1/2+iξ,3/2) = (iξ-1/4)/(iξ+1/4) · π 4^{-iξ}/(iξ)` for `ξ ≠ 0`. -/
theorem cRaw_mul_cStd {ξ : ℝ} (hξ : ξ ≠ 0) :
    cRaw ξ * cStd (1 / 2 + ξ * I) (3 / 2) =
      (I * ξ - 1 / 4) / (I * ξ + 1 / 4) * (Real.pi * 4 ^ (-(I * ξ)) / (I * ξ)) := by
  have h0 : (ξ : ℂ) ≠ 0 := ofReal_ne_zero.2 hξ
  have h2 := Gamma_mul_Gamma_add_half (1 / 4 + ξ * I)
  rw [show (1 / 4 + ξ * I + 1 / 2 : ℂ) = 3 / 4 + ξ * I by ring,
    show (2 * (1 / 4 + ξ * I) : ℂ) = 1 / 2 + 2 * I * ξ by ring,
    show (1 - (1 / 2 + 2 * I * ξ) : ℂ) = 1 / 2 + -(2 * (I * ξ)) by ring] at h2
  have h3 : Gamma (1 + 2 * ξ * I) = 2 * I * ξ * Gamma (2 * I * ξ) := by
    rw [show (1 + 2 * ξ * I : ℂ) = 2 * I * ξ + 1 by ring,
      Gamma_add_one _ (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h0)]
  have h4 : Gamma (2 * I * ξ) ≠ 0 := fun h => Gamma_two_ne ξ (by rw [h3, h, mul_zero])
  have h5 : Gamma (1 / 2 + 2 * I * ξ) ≠ 0 := by
    have := Gamma_quarter_ne (a := 1 / 2) (by norm_num) (2 * ξ)
    push_cast at this
    rwa [show (1 / 2 + 2 * ξ * I : ℂ) = 1 / 2 + 2 * I * ξ by ring] at this
  have h6 : (2 : ℂ) ^ (1 / 2 + -(2 * (I * ξ))) = (√2 : ℝ) * 4 ^ (-(I * ξ)) := by
    rw [cpow_add _ _ two_ne_zero]
    congr 1
    · rw [Real.sqrt_eq_rpow, ofReal_cpow two_pos.le]; push_cast; rfl
    · have h7 : log (4 : ℂ) = 2 * log 2 := by
        rw [show (4 : ℂ) = ((2 ^ 2 : ℝ) : ℂ) by norm_num, ← ofReal_log (by norm_num), Real.log_pow,
          show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_log (by norm_num)]
        push_cast; rfl
      rw [cpow_def_of_ne_zero two_ne_zero, cpow_def_of_ne_zero (by norm_num), h7]
      congr 1; ring
  have h8 : (√2 : ℝ) * √Real.pi * √(2 * Real.pi) = 2 * Real.pi := by
    rw [Real.sqrt_mul two_pos.le]
    have a1 := Real.mul_self_sqrt two_pos.le
    have a2 := Real.mul_self_sqrt Real.pi_pos.le
    linear_combination √Real.pi * √Real.pi * a1 + 2 * a2
  have h8' : ((√2 : ℝ) : ℂ) * (√Real.pi : ℝ) * (√(2 * Real.pi) : ℝ) = 2 * Real.pi := by
    rw [← ofReal_mul, ← ofReal_mul, h8]; push_cast; rfl
  rw [cStd_three_halves', cRaw, mul_comm (Gamma (3 / 4 + ξ * I)), h2, h3, h6]
  generalize ((√2 : ℝ) : ℂ) = r1 at *
  generalize ((√Real.pi : ℝ) : ℂ) = r2 at *
  generalize ((√(2 * Real.pi) : ℝ) : ℂ) = r3 at *
  generalize Gamma (1 / 2 + 2 * I * ξ) = g1 at *
  generalize Gamma (2 * I * ξ) = g2 at *
  generalize (I * ξ - 1 / 4) / (I * ξ + 1 / 4) = q at *
  generalize (4 : ℂ) ^ (-(I * ξ)) = f at *
  have hI := I_ne_zero
  field_simp
  linear_combination q * f * h8'

/-- **Equation (K-c), the second identity**: `|c^{raw}(ξ)|² = π tanh(2πξ)/ξ` for `ξ ≠ 0`. -/
theorem normSq_cRaw {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖cRaw ξ‖ ^ 2 = Real.pi * Real.tanh (2 * Real.pi * ξ) / ξ := by
  have h1 := congrArg (fun z : ℂ => ‖z‖ ^ 2) (cRaw_mul_cStd hξ)
  simp only [norm_mul, norm_div, mul_pow, div_pow] at h1
  have h2 := density_three_halves hξ
  have h3 : ‖(I * ξ - 1 / 4 : ℂ)‖ = ‖(I * ξ + 1 / 4 : ℂ)‖ := by
    rw [← norm_conj, ← norm_neg]
    congr 1
    simp only [map_sub, map_mul, map_div₀, conj_ofReal, conj_I, map_ofNat, map_one]
    ring
  have h4 : ‖(I * ξ + 1 / 4 : ℂ)‖ ≠ 0 := by
    refine norm_ne_zero_iff.2 fun h => ?_
    have := congrArg re h
    simp at this
  have h5 : ‖(4 : ℂ) ^ (-(I * ξ))‖ = 1 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simp
  have h6 : cStd (1 / 2 + ξ * I) (3 / 2) ≠ 0 := by
    intro h
    rw [h, norm_zero] at h2
    norm_num at h2
    have h7 : Real.tanh (2 * Real.pi * ξ) ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_ne_zero.2 (by positivity)) (Real.cosh_pos _).ne'
    exact h2.elim hξ h7
  have h7 : ‖cStd (1 / 2 + ξ * I) (3 / 2)‖ ≠ 0 := norm_ne_zero_iff.2 h6
  rw [h3, h5, norm_I, norm_real, norm_real, Real.norm_of_nonneg Real.pi_pos.le, one_pow,
    div_self (pow_ne_zero 2 h4), one_mul, one_mul, mul_one, Real.norm_eq_abs, sq_abs] at h1
  have h8 : ‖cRaw ξ‖ ^ 2 = Real.pi ^ 2 / ξ ^ 2 * (1 / ‖cStd (1 / 2 + ξ * I) (3 / 2)‖ ^ 2) := by
    rw [← h1]
    generalize ‖cStd (1 / 2 + ξ * I) (3 / 2)‖ = d at *
    field_simp
  rw [h8]
  have hp := Real.pi_ne_zero
  field_simp at h2 ⊢
  linear_combination h2

/-! ### The defect is not `1` -/

/-- **Theorem 7.1, the value at `ξ = 0`**: `Δ_{3/2}(0) = 1/(Γ(3/2) Γ(1/4) Γ(5/4))`. -/
theorem defect_zero : defect 0 =
    ((1 / (Real.Gamma (3 / 2) * Real.Gamma (1 / 4) * Real.Gamma (5 / 4)) : ℝ) : ℂ) := by
  have h : ∀ x : ℝ, ((Real.Gamma x : ℝ) : ℂ) = Gamma (x : ℂ) := fun x => (Gamma_ofReal x).symm
  rw [defect_eq]
  push_cast
  rw [h, h, h]
  push_cast
  simp

/-- **Theorem 7.1, the decimals**: `Δ_{3/2}(0) = 0.34336…`, that is, `Δ_{3/2}(0)` is a real number
between `0.34336` and `0.34337`. -/
theorem defect_num : ∃ x : ℝ, defect 0 = x ∧ 0.34336 < x ∧ x < 0.34337 := by
  refine ⟨_, defect_zero, ?_⟩
  have g1 : Real.Gamma (3 / 2) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have g2 : Real.Gamma (5 / 4) = 1 / 4 * Real.Gamma (1 / 4) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have p1 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  obtain ⟨h1, h2⟩ := Gamma_quarter_num
  have h3 := Real.pi_gt_d6
  have h4 := Real.pi_lt_d6
  rw [g1, g2]
  set x : ℝ := 1 / (√Real.pi / 2 * Real.Gamma (1 / 4) * (1 / 4 * Real.Gamma (1 / 4))) with hx
  have hx0 : 0 < x := by positivity
  have hx2 : x ^ 2 = 64 / (Real.pi * Real.Gamma (1 / 4) ^ 4) := by
    have h5 := Real.sq_sqrt Real.pi_pos.le
    have h6 : (√Real.pi / 2 * Real.Gamma (1 / 4) * (1 / 4 * Real.Gamma (1 / 4))) ^ 2 =
        Real.pi * Real.Gamma (1 / 4) ^ 4 / 64 := by
      linear_combination Real.Gamma (1 / 4) ^ 4 / 64 * h5
    rw [hx, div_pow, one_pow, h6, one_div_div]
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 hx0.le ?_
    rw [hx2, lt_div_iff₀ (by positivity)]
    nlinarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [hx2, div_lt_iff₀ (by positivity)]
    nlinarith

/-- **Theorem 7.1 and Proposition 6.10**: `Δ_{3/2}` is not `1` at `ξ = 0`. -/
theorem defect_ne_one : defect 0 ≠ 1 := by
  obtain ⟨x, h, -, h2⟩ := defect_num
  intro h3
  rw [h3] at h
  have : x = 1 := by exact_mod_cast h.symm
  norm_num [this] at h2

/-- **Theorem 7.1 (`K/A` comparison of the Γ-products at `k = 3/2`)**, written out:
`|Γ(3/4+iξ)|²/Γ(3/2) = Δ_{3/2}(ξ) · Γ(3/4+iξ)Γ(1/4+iξ)/Γ(1+2iξ) ·
Γ(3/4-iξ)Γ(5/4-iξ)/Γ(1-2iξ)`, and `Δ_{3/2}` is not the constant `1`. The value at `ξ = 0` is in
`defect_num`. -/
theorem knapp_stein :
    (∀ ξ : ℝ, ((‖Gamma (3 / 4 + ξ * I)‖ ^ 2 / Real.Gamma (3 / 2) : ℝ) : ℂ) =
      defect ξ * (Gamma (3 / 4 + ξ * I) * Gamma (1 / 4 + ξ * I) / Gamma (1 + 2 * ξ * I)) *
        (Gamma (3 / 4 - ξ * I) * Gamma (5 / 4 - ξ * I) / Gamma (1 - 2 * ξ * I))) ∧
    ¬ ∀ ξ, defect ξ = 1 :=
  ⟨fun ξ => by rw [← symb_three_halves]; exact symb_eq_defect_mul ξ,
    fun h => defect_ne_one (h 0)⟩

end ThreeModels
