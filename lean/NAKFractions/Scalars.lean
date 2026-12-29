/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity": identities between the closed
forms. Equation (2), the pole of the c-function, the first formula of Lemma 3.1, Corollary 3.3, and
the Knapp–Stein identity of Section 5 with its companion factor and normalization defect.
-/
import NAKFractions.Symbols

namespace NAKFractions

open Complex Filter Set Topology
open scoped Real

lemma four_cpow (w : ℂ) : (4 : ℂ) ^ w = 2 ^ (2 * w) := by
  have h : (4 : ℂ) = ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) := by norm_num
  rw [h, mul_cpow_ofReal_nonneg two_pos.le two_pos.le, ← cpow_add _ _ (by simp), two_mul]
  norm_num

/-! ### The raw scalar -/

/-- **Lemma 3.1**, equation (11): `c^raw(ξ) = B(3/4 + iξ, 1/4 + iξ)`. -/
theorem craw_eq_beta (ξ : ℝ) : craw ξ = betaIntegral (3 / 4 + I * ξ) (1 / 4 + I * ξ) := by
  rw [betaIntegral_eq_Gamma_mul_div _ _ (by simp) (by simp), craw]
  congr 2
  ring

/-- The duplication formula: `c^raw(ξ) = √(2π) 4^{-iξ} Γ(1/2 + 2iξ)/Γ(1 + 2iξ)`. -/
theorem craw_eq_duplication (ξ : ℝ) :
    craw ξ = √(2 * π) * 4 ^ (-(I * ξ)) * (Gamma (1 / 2 + 2 * I * ξ) / Gamma (1 + 2 * I * ξ)) := by
  have h := Gamma_mul_Gamma_add_half (1 / 4 + I * ξ)
  have h1 : (1 / 4 + I * ξ + 1 / 2 : ℂ) = 3 / 4 + I * ξ := by ring
  have h2 : (2 * (1 / 4 + I * ξ) : ℂ) = 1 / 2 + 2 * I * ξ := by ring
  have h3 : (2 : ℂ) ^ (1 - (1 / 2 + 2 * I * ξ)) = √2 * 4 ^ (-(I * ξ)) := by
    have h5 : (√2 : ℂ) = 2 ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow two_pos.le]; push_cast; rfl
    rw [h5, four_cpow, ← cpow_add _ _ two_ne_zero]
    congr 1; ring
  rw [h1, h2, h3] at h
  rw [craw, mul_comm (Gamma (3 / 4 + I * ξ)), h, Real.sqrt_mul two_pos.le]
  push_cast
  ring

lemma craw_ne_zero (ξ : ℝ) : craw ξ ≠ 0 := by
  rw [craw]
  exact div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos (by simp))
    (Gamma_ne_zero_of_re_pos (by simp))) (Gamma_ne_zero_of_re_pos (by simp))

/-! ### Equation (2) -/

/-- **Equation (2)**: `c^raw(ξ) c(1/2 + iξ, 3/2) = (iξ - 1/4)/(iξ + 1/4) · π 4^{-iξ}/(iξ)` for real
`ξ ≠ 0`. -/
theorem craw_mul_cFun {ξ : ℝ} (hξ : ξ ≠ 0) :
    craw ξ * cFun (1 / 2 + I * ξ) (3 / 2) =
      (I * ξ - 1 / 4) / (I * ξ + 1 / 4) * (π * 4 ^ (-(I * ξ)) / (I * ξ)) := by
  have hξ' : (I * ξ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hξ)
  have a1 : (I * ξ + 1 / 4 : ℂ) ≠ 0 := fun h => by
    have := congr_arg re h; simp at this
  have a2 : (I * ξ - 1 / 4 : ℂ) ≠ 0 := fun h => by
    have := congr_arg re h; simp at this
  have a3 : (2 * (I * ξ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hξ'
  have g1 := Gamma_add_one _ a1
  have g2 := Gamma_add_one _ a2
  have g3 := Gamma_add_one _ a3
  have n1 : Gamma (I * ξ + 1 / 4) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have n2 : Gamma (I * ξ - 1 / 4 + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; norm_num)
  have n3 : Gamma (2 * (I * ξ) + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have n2' : Gamma (I * ξ - 1 / 4) ≠ 0 := fun h => n2 (by rw [g2, h, mul_zero])
  have n3' : Gamma (2 * (I * ξ)) ≠ 0 := fun h => n3 (by rw [g3, h, mul_zero])
  have h4 : (2 : ℂ) ^ (2 - 2 * (1 / 2 + I * ξ)) = 2 * 4 ^ (-(I * ξ)) := by
    rw [four_cpow, show (2 - 2 * (1 / 2 + I * ξ) : ℂ) = 1 + 2 * -(I * ξ) by ring,
      cpow_add _ _ two_ne_zero, cpow_one]
  rw [craw, cFun, h4]
  rw [show (3 / 4 + I * ξ : ℂ) = I * ξ - 1 / 4 + 1 by ring,
    show (1 / 4 + I * ξ : ℂ) = I * ξ + 1 / 4 by ring,
    show (1 + 2 * I * ξ : ℂ) = 2 * (I * ξ) + 1 by ring,
    show (2 * (1 / 2 + I * ξ) - 1 : ℂ) = 2 * (I * ξ) by ring,
    show (1 / 2 + I * ξ + 3 / 2 / 2 : ℂ) = I * ξ + 1 / 4 + 1 by ring,
    show (1 / 2 + I * ξ - 3 / 2 / 2 : ℂ) = I * ξ - 1 / 4 by ring, g1, g2, g3]
  rw [g2] at n2
  rw [g3] at n3
  generalize Gamma (I * ξ + 1 / 4) = A at *
  generalize Gamma (I * ξ - 1 / 4) = B at *
  generalize Gamma (2 * (I * ξ)) = D at *
  generalize (4 : ℂ) ^ (-(I * ξ)) = F
  field_simp

/-! ### The pole of the c-function -/

/-- The c-function `c(s, 3/2)` has a simple pole at `s = 1/2`, that is at `ξ = 0`, as Section 1 says
after equation (2): `(s - 1/2) c(s, 3/2) → -1/√2`. -/
theorem cFun_pole : Tendsto (fun s : ℂ => (s - 1 / 2) * cFun s (3 / 2)) (𝓝[≠] (1 / 2))
    (𝓝 (-(1 / √2))) := by
  have hc : ∀ w : ℂ, (∀ m : ℕ, w ≠ -m) → ContinuousAt Gamma w := fun w h =>
    (differentiableAt_Gamma w h).continuousAt
  have hre : ∀ w : ℂ, 0 < w.re → ∀ m : ℕ, w ≠ -m := fun w hw m h => by
    rw [h] at hw; simp at hw; linarith [m.cast_nonneg (α := ℝ)]
  have hq : ∀ m : ℕ, (-(1 / 4) : ℂ) ≠ -m := fun m h => by
    have h1 : ((4 * m : ℕ) : ℂ) = (1 : ℕ) := by push_cast; linear_combination 4 * h
    have : 4 * m = 1 := by exact_mod_cast h1
    omega
  set f : ℂ → ℂ := fun s => π * 2 ^ (2 - 2 * s) * Gamma (2 * s) /
    (2 * (Gamma (s + 3 / 2 / 2) * Gamma (s - 3 / 2 / 2)))
  have hf : ContinuousAt f (1 / 2) := by
    have g1 : ContinuousAt (fun s : ℂ => Gamma (2 * s)) (1 / 2) :=
      ContinuousAt.comp (g := Gamma) (hc _ (hre _ (by norm_num))) (by fun_prop)
    have g2 : ContinuousAt (fun s : ℂ => Gamma (s + 3 / 2 / 2)) (1 / 2) :=
      ContinuousAt.comp (g := Gamma) (hc _ (hre _ (by norm_num))) (by fun_prop)
    have e : (1 / 2 - 3 / 2 / 2 : ℂ) = -(1 / 4) := by norm_num
    have g3 : ContinuousAt (fun s : ℂ => Gamma (s - 3 / 2 / 2)) (1 / 2) :=
      ContinuousAt.comp (g := Gamma) (hc _ (by rw [e]; exact hq)) (by fun_prop)
    refine ((continuousAt_const.mul ?_).mul g1).div (continuousAt_const.mul (g2.mul g3)) ?_
    · exact ContinuousAt.const_cpow (by fun_prop) (Or.inl two_ne_zero)
    · exact mul_ne_zero two_ne_zero (mul_ne_zero (Gamma_ne_zero (hre _ (by norm_num)))
        (Gamma_ne_zero (by rw [e]; exact hq)))
  have hv : f (1 / 2) = -(1 / √2) := by
    have h1 := Gamma_mul_Gamma_one_sub (1 / 4)
    have h2 : Gamma (1 / 2 + 3 / 2 / 2) = 1 / 4 * Gamma (1 / 4) := by
      rw [← Gamma_add_one _ (by norm_num)]; norm_num
    have h3 : Gamma (1 - 1 / 4) = -(1 / 4) * Gamma (1 / 2 - 3 / 2 / 2) := by
      rw [show (1 / 2 - 3 / 2 / 2 : ℂ) = -(1 / 4) by norm_num, ← Gamma_add_one _ (by norm_num)]
      norm_num
    have h4 : sin (π * (1 / 4)) = √2 / 2 := by
      rw [show (π * (1 / 4) : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_sin,
        Real.sin_pi_div_four]
      push_cast; rfl
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hs : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    rw [h3, h4] at h1
    have h5 : Gamma (1 / 2 + 3 / 2 / 2) * Gamma (1 / 2 - 3 / 2 / 2) = -(2 * π / √2) := by
      rw [h2]
      have : Gamma (1 / 4) * (-(1 / 4) * Gamma (1 / 2 - 3 / 2 / 2)) = 2 * π / √2 := by
        rw [h1]; field_simp
      linear_combination -this
    simp only [f]
    rw [h5, show (2 - 2 * (1 / 2) : ℂ) = 1 by norm_num, cpow_one,
      show (2 * (1 / 2) : ℂ) = 1 by norm_num, Gamma_one]
    have h6 : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt two_pos.le
    field_simp
    rw [h6]
  rw [← hv]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h1 : 2 * s - 1 ≠ 0 := fun h => hs (mem_singleton_iff.2 (by linear_combination h / 2))
  have h2 := Gamma_add_one _ h1
  rw [sub_add_cancel] at h2
  simp only [f]
  rw [h2, cFun]
  ring

/-! ### Corollary 3.3 -/

/-- **Corollary 3.3**, equation (18), the first shift recurrence: with `s = 1/2 + iξ`,
`c^raw(ξ - i)/c^raw(ξ) = (s² - 1/16)/(2s(2s+1))`, for every complex `ξ` that is neither a pole nor a
zero of `c^raw`. -/
theorem craw_shift {ξ : ℂ} (h1 : ∀ m : ℕ, 3 / 4 + I * ξ ≠ -m)
    (h2 : ∀ m : ℕ, 1 / 4 + I * ξ ≠ -m) (h3 : ∀ m : ℕ, 1 + 2 * I * ξ ≠ -m) :
    craw (ξ - I) / craw ξ =
      ((1 / 2 + I * ξ) ^ 2 - 1 / 16) / (2 * (1 / 2 + I * ξ) * (2 * (1 / 2 + I * ξ) + 1)) := by
  have m1 : 1 + 2 * I * ξ ≠ 0 := by simpa using h3 0
  have m2 : 1 + 2 * I * ξ + 1 ≠ 0 := fun h => h3 1 (by push_cast; linear_combination h)
  have g1 := Gamma_add_one _ (show 3 / 4 + I * ξ ≠ 0 by simpa using h1 0)
  have g2 := Gamma_add_one _ (show 1 / 4 + I * ξ ≠ 0 by simpa using h2 0)
  have g3 := Gamma_add_one _ m1
  have g4 := Gamma_add_one _ m2
  have n1 := Gamma_ne_zero h1
  have n2 := Gamma_ne_zero h2
  have n3 := Gamma_ne_zero h3
  have hI : I * (ξ - I) = I * ξ + 1 := by rw [mul_sub, I_mul_I]; ring
  rw [craw, craw, show (2 * I * (ξ - I) : ℂ) = 2 * (I * (ξ - I)) by ring, hI,
    show (3 / 4 + (I * ξ + 1) : ℂ) = 3 / 4 + I * ξ + 1 by ring,
    show (1 / 4 + (I * ξ + 1) : ℂ) = 1 / 4 + I * ξ + 1 by ring,
    show (1 + 2 * (I * ξ + 1) : ℂ) = 1 + 2 * I * ξ + 1 + 1 by ring, g1, g2, g4, g3,
    show (2 * (1 / 2 + I * ξ) : ℂ) = 1 + 2 * I * ξ by ring]
  generalize Gamma (3 / 4 + I * ξ) = A at *
  generalize Gamma (1 / 4 + I * ξ) = B at *
  generalize Gamma (1 + 2 * I * ξ) = D at *
  field_simp
  ring

/-- **Corollary 3.3**, equation (18), the second shift recurrence:
`c(s+1, 3/2)/c(s, 3/2) = s(2s-1)/(2(s² - 9/16))`, for every complex `s` that is neither a pole nor a
zero of `c(s, 3/2)`. -/
theorem cFun_shift {s : ℂ} (h1 : ∀ m : ℕ, 2 * s - 1 ≠ -m) (h2 : ∀ m : ℕ, s + 3 / 4 ≠ -m)
    (h3 : ∀ m : ℕ, s - 3 / 4 ≠ -m) :
    cFun (s + 1) (3 / 2) / cFun s (3 / 2) = s * (2 * s - 1) / (2 * (s ^ 2 - 9 / 16)) := by
  have m1 : 2 * s - 1 ≠ 0 := by simpa using h1 0
  have m1' : 2 * s - 1 + 1 ≠ 0 := fun h => h1 1 (by push_cast; linear_combination h)
  have m2 : s - 3 / 4 ≠ 0 := by simpa using h3 0
  have m3 : s ≠ 0 := fun h => m1' (by rw [h]; ring)
  have m4 : s + 3 / 4 ≠ 0 := by simpa using h2 0
  have g1 := Gamma_add_one _ m1
  have g1' := Gamma_add_one _ m1'
  have g2 := Gamma_add_one _ m2
  have g3 := Gamma_add_one _ m4
  have n1 := Gamma_ne_zero h1
  have n2 := Gamma_ne_zero h3
  have n3 := Gamma_ne_zero h2
  have h5 : (2 : ℂ) ^ (2 - 2 * (s + 1)) = 2 ^ (2 - 2 * s) / 4 := by
    rw [show (2 - 2 * (s + 1) : ℂ) = 2 - 2 * s - (2 : ℕ) by push_cast; ring,
      cpow_sub _ _ two_ne_zero, cpow_natCast]
    norm_num
  have h6 : (2 : ℂ) ^ (2 - 2 * s) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [cFun, cFun, h5, show (2 * (s + 1) - 1 : ℂ) = 2 * s - 1 + 1 + 1 by ring,
    show (s + 1 + 3 / 2 / 2 : ℂ) = s + 3 / 4 + 1 by ring,
    show (s + 1 - 3 / 2 / 2 : ℂ) = s - 3 / 4 + 1 by ring,
    show (s + 3 / 2 / 2 : ℂ) = s + 3 / 4 by ring,
    show (s - 3 / 2 / 2 : ℂ) = s - 3 / 4 by ring, g1', g1, g2, g3,
    show s ^ 2 - 9 / 16 = (s + 3 / 4) * (s - 3 / 4) by ring]
  generalize Gamma (2 * s - 1) = A at *
  generalize Gamma (s + 3 / 4) = B at *
  generalize Gamma (s - 3 / 4) = D at *
  generalize (2 : ℂ) ^ (2 - 2 * s) = F at *
  field_simp
  ring

/-- **Corollary 3.3** as printed, on the line `s = 1/2 + iξ` with `ξ` real. The second quotient
needs `ξ ≠ 0`, because `c(s, 3/2)` has its pole at `s = 1/2`. -/
theorem shift_recurrences (ξ : ℝ) :
    (craw (ξ - I) / craw ξ =
      ((1 / 2 + I * ξ) ^ 2 - 1 / 16) / (2 * (1 / 2 + I * ξ) * (2 * (1 / 2 + I * ξ) + 1))) ∧
    (ξ ≠ 0 → cFun (1 / 2 + I * ξ + 1) (3 / 2) / cFun (1 / 2 + I * ξ) (3 / 2) =
      (1 / 2 + I * ξ) * (2 * (1 / 2 + I * ξ) - 1) / (2 * ((1 / 2 + I * ξ) ^ 2 - 9 / 16))) := by
  have hp : ∀ w : ℂ, 0 < w.re → ∀ m : ℕ, w ≠ -m := fun w hw m h => by
    rw [h] at hw; simp at hw; linarith [m.cast_nonneg (α := ℝ)]
  refine ⟨craw_shift (hp _ (by simp)) (hp _ (by simp)) (hp _ (by simp)), fun hξ => ?_⟩
  refine cFun_shift (fun m h => hξ ?_) (hp _ (by simp; norm_num)) (fun m h => hξ ?_)
  · simpa using congr_arg im h
  · simpa using congr_arg im h

/-! ### The Knapp–Stein identity -/

/-- The companion factor `c^{raw,σ}(ξ) = Γ(3/4 - iξ) Γ(5/4 - iξ)/Γ(1 - 2iξ)` of Section 5. -/
noncomputable def crawSigma (ξ : ℂ) : ℂ :=
  Gamma (3 / 4 - I * ξ) * Gamma (5 / 4 - I * ξ) / Gamma (1 - 2 * I * ξ)

/-- The normalization defect
`Δ_{3/2}(ξ) = Γ(1 + 2iξ) Γ(1 - 2iξ)/(Γ(3/2) Γ(1/4 + iξ) Γ(5/4 - iξ))` of Section 5. -/
noncomputable def defect (ξ : ℂ) : ℂ :=
  Gamma (1 + 2 * I * ξ) * Gamma (1 - 2 * I * ξ) /
    (Gamma (3 / 2) * Gamma (1 / 4 + I * ξ) * Gamma (5 / 4 - I * ξ))

/-- The companion factor is `(1/4 - iξ)` times the conjugate of `c^raw(ξ)`. -/
theorem crawSigma_eq (ξ : ℝ) :
    crawSigma ξ = (1 / 4 - I * ξ) * (starRingEnd ℂ) (craw ξ) := by
  have h : (1 / 4 - I * ξ : ℂ) ≠ 0 := fun h => by
    have := congr_arg re h; simp at this
  rw [craw, crawSigma, map_div₀, map_mul, ← Gamma_conj, ← Gamma_conj, ← Gamma_conj,
    show (5 / 4 - I * ξ : ℂ) = 1 / 4 - I * ξ + 1 by ring, Gamma_add_one _ h]
  simp only [map_add, map_mul, map_div₀, conj_I, conj_ofReal, map_ofNat, map_one]
  rw [show (3 / 4 + -I * ξ : ℂ) = 3 / 4 - I * ξ by ring,
    show (1 / 4 + -I * ξ : ℂ) = 1 / 4 - I * ξ by ring,
    show (1 + 2 * -I * ξ : ℂ) = 1 - 2 * I * ξ by ring]
  ring

lemma crawSigma_ne_zero (ξ : ℝ) : crawSigma ξ ≠ 0 := by
  rw [crawSigma]
  exact div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos (by simp))
    (Gamma_ne_zero_of_re_pos (by simp))) (Gamma_ne_zero_of_re_pos (by simp))

/-- The Knapp–Stein identity, equation (31):
`T̃_{3/2}(ξ) = Δ_{3/2}(ξ) c^raw(ξ) c^{raw,σ}(ξ)`. -/
theorem knappStein (ξ : ℝ) : (symbolT ξ : ℂ) = defect ξ * craw ξ * crawSigma ξ := by
  have h1 := conj_Gamma_line (3 / 4) ξ
  have h2 : (symbolT ξ : ℂ) = Gamma (3 / 4 + I * ξ) * Gamma (3 / 4 - I * ξ) / Gamma (3 / 2) := by
    push_cast at h1
    rw [symbolT, ← h1, mul_conj, normSq_eq_norm_sq, ofReal_div, ← Gamma_ofReal]
    push_cast; rfl
  have n1 : Gamma (1 / 4 + I * ξ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have n2 : Gamma (5 / 4 - I * ξ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have n3 : Gamma (1 + 2 * I * ξ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have n4 : Gamma (1 - 2 * I * ξ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have n5 : Gamma (3 / 2 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  rw [h2, defect, craw, crawSigma]
  generalize Gamma (3 / 4 + I * ξ) = A at *
  generalize Gamma (3 / 4 - I * ξ) = A' at *
  generalize Gamma (1 / 4 + I * ξ) = B at *
  generalize Gamma (5 / 4 - I * ξ) = D at *
  generalize Gamma (1 + 2 * I * ξ) = E at *
  generalize Gamma (1 - 2 * I * ξ) = E' at *
  generalize Gamma (3 / 2 : ℂ) = F at *
  field_simp

end NAKFractions
