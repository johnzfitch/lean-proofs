/-
"Three Models, One Forcing", Theorem 3.4, Corollary 3.5 and the text around them: the
Harish-Chandra `c`-function at `K`-type `k`.

`c(s,k) = ∫ (1+x²)^{-s} ((1-ix)/(1+ix))^{k/2} dx` for `Re s > 1/2`. The integrand is
`(1+ix)^{-b} (1-ix)^{-a}` with `a = s - k/2`, `b = s + k/2`, so the value is that of `pairInt_zero`.
The other side of the formula is meromorphic in `s`; it is the function `cStd`, which is the
`c`-function on the unitary axis `s = 1/2 + iξ`.
-/
import ThreeModels.PairIntegral
import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Artanh

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology

/-- The integral of Definition 3.3. The number `(1-ix)/(1+ix)` is on the unit circle and is not
`-1`, so the principal power is the continuous branch, `e^{-ik arctan x}`. -/
noncomputable def cFn (s : ℂ) (k : ℝ) : ℂ :=
  ∫ x : ℝ, ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s) * ((1 - x * I) / (1 + x * I)) ^ ((k : ℂ) / 2)

/-- The closed form `π 2^{2-2s} Γ(2s-1) / (Γ(s+k/2) Γ(s-k/2))` of Theorem 3.4. -/
noncomputable def cStd (s : ℂ) (k : ℝ) : ℂ :=
  Real.pi * 2 ^ (2 - 2 * s) * Gamma (2 * s - 1) / (Gamma (s + k / 2) * Gamma (s - k / 2))

/-! ### Polar form of the integrand -/

lemma cpow_polar {r θ : ℝ} (hr : 0 < r) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) (c : ℂ) :
    ((r : ℂ) * exp (θ * I)) ^ c = (r : ℂ) ^ c * exp (c * θ * I) := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have h3 : (r : ℂ) * exp (θ * I) = exp (Real.log r + θ * I) := by
    rw [exp_add, ← ofReal_exp, Real.exp_log hr]
  have h4 : (Real.log r + θ * I : ℂ).im = θ := by simp
  rw [h3, cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by rwa [h4]) (by rwa [h4]),
    cpow_def_of_ne_zero hr0, ← ofReal_log hr.le, ← exp_add]
  congr 1; ring

lemma one_add_eq (x : ℝ) :
    (1 + x * I : ℂ) = (√(1 + x ^ 2) : ℝ) * exp (Real.arctan x * I) := by
  have h : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  have h' : ((√(1 + x ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h
  push_cast
  field_simp

lemma one_sub_eq (x : ℝ) :
    (1 - x * I : ℂ) = (√(1 + x ^ 2) : ℝ) * exp ((-Real.arctan x : ℝ) * I) := by
  have h := one_add_eq (-x)
  rw [Real.arctan_neg, neg_sq] at h
  rw [← h]
  push_cast
  ring

lemma sqrt_cpow (x : ℝ) (c : ℂ) :
    ((√(1 + x ^ 2) : ℝ) : ℂ) ^ c = ((1 + x ^ 2 : ℝ) : ℂ) ^ (c / 2) := by
  have h : 0 < 1 + x ^ 2 := by positivity
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 h).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.2 h.ne'), ← ofReal_log (Real.sqrt_nonneg _),
    ← ofReal_log h.le, Real.log_sqrt h.le]
  congr 1; push_cast; ring

lemma arctan_gt (x : ℝ) : -Real.pi < Real.arctan x := by
  linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_pos]

lemma arctan_lt (x : ℝ) : Real.arctan x < Real.pi := by
  linarith [Real.arctan_lt_pi_div_two x, Real.pi_pos]

/-- `(1+ix)^c = (1+x²)^{c/2} e^{ic arctan x}`. -/
lemma one_add_cpow (x : ℝ) (c : ℂ) :
    (1 + x * I : ℂ) ^ c = ((1 + x ^ 2 : ℝ) : ℂ) ^ (c / 2) * exp (c * Real.arctan x * I) := by
  rw [one_add_eq, cpow_polar (Real.sqrt_pos.2 (by positivity)) (arctan_gt x) (arctan_lt x).le,
    sqrt_cpow]

/-- `(1-ix)^c = (1+x²)^{c/2} e^{-ic arctan x}`. -/
lemma one_sub_cpow (x : ℝ) (c : ℂ) :
    (1 - x * I : ℂ) ^ c = ((1 + x ^ 2 : ℝ) : ℂ) ^ (c / 2) * exp (-(c * Real.arctan x * I)) := by
  rw [one_sub_eq, cpow_polar (Real.sqrt_pos.2 (by positivity)) (by linarith [arctan_lt x])
    (by linarith [arctan_gt x]), sqrt_cpow]
  congr 2; push_cast; ring

/-- `((1-ix)/(1+ix))^{k/2} = e^{-ik arctan x}`. -/
lemma quot_cpow (x k : ℝ) :
    ((1 - x * I : ℂ) / (1 + x * I)) ^ ((k : ℂ) / 2) = exp (-(k * Real.arctan x) * I) := by
  have h0 : ((√(1 + x ^ 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 : (1 - x * I : ℂ) / (1 + x * I) =
      ((1 : ℝ) : ℂ) * exp ((-(2 * Real.arctan x) : ℝ) * I) := by
    rw [one_add_eq, one_sub_eq, mul_div_mul_left _ _ h0, ← exp_sub, ofReal_one, one_mul]
    congr 1; push_cast; ring
  rw [h1, cpow_polar one_pos (by linarith [Real.arctan_lt_pi_div_two x])
    (by linarith [Real.neg_pi_div_two_lt_arctan x]), ofReal_one, one_cpow, one_mul]
  congr 1; push_cast; ring

/-- The integrand is `(1+x²)^{-s} e^{-ik arctan x}`. -/
lemma cFn_integrand (s : ℂ) (k x : ℝ) :
    ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s) * ((1 - x * I) / (1 + x * I)) ^ ((k : ℂ) / 2) =
      pairFn 1 1 (s + k / 2) (s - k / 2) 0 x := by
  have h : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [quot_cpow, pairFn, ofReal_one, one_add_cpow, one_sub_cpow, ofReal_zero, zero_mul, neg_zero,
    zero_mul, exp_zero, mul_one, mul_mul_mul_comm, ← cpow_add _ _ h, ← exp_add]
  congr 2 <;> ring

theorem cFn_eq_pairInt (s : ℂ) (k : ℝ) : cFn s k = pairInt 1 1 (s + k / 2) (s - k / 2) 0 :=
  integral_congr_ae (Eventually.of_forall fun x => cFn_integrand s k x)

/-! ### The closed form -/

/-- **Theorem 3.4, equation (3).** For `Re s > 1/2` and every real `k`,
`c(s,k) = π 2^{2-2s} Γ(2s-1) / (Γ(s+k/2) Γ(s-k/2))`. In Lean `1/Γ` is `0` at the poles of `Γ`, which
is its value as an entire function, so the formula includes the zeros of the `c`-function. -/
theorem cFn_eq {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) :
    cFn s k = Real.pi * 2 ^ (2 - 2 * s) * Gamma (2 * s - 1) /
      (Gamma (s + k / 2) * Gamma (s - k / 2)) := by
  have h : 1 < (s + k / 2 + (s - k / 2)).re := by
    rw [show s + k / 2 + (s - k / 2) = 2 * s by ring]; simp; linarith
  have h2 : (2 : ℂ) ^ (2 - 2 * s) = 2 * 2 ^ (1 - 2 * s) := by
    rw [show 2 - 2 * s = 1 + (1 - 2 * s) by ring, cpow_add _ _ two_ne_zero, cpow_one]
  rw [cFn_eq_pairInt, pairInt_zero one_pos one_pos h,
    show s + k / 2 + (s - k / 2) - 1 = 2 * s - 1 by ring,
    show 1 - (s + k / 2) - (s - k / 2) = 1 - 2 * s by ring, h2]
  push_cast
  rw [one_add_one_eq_two]
  ring

/-- **Theorem 3.4, the continuation.** The closed form is meromorphic in `s` on the whole plane, and
it agrees with the integral for `Re s > 1/2`. -/
theorem cFn_continuation (k : ℝ) :
    Meromorphic (fun s => cStd s k) ∧ ∀ s : ℂ, 1 / 2 < s.re → cFn s k = cStd s k := by
  refine ⟨?_, fun s hs => cFn_eq hs k⟩
  have hG : ∀ f : ℂ → ℂ, Differentiable ℂ f → Meromorphic fun s => Gamma (f s) := fun f hf =>
    meromorphicOn_univ.1 ((Meromorphic.Gamma.meromorphicOn (s := univ)).comp_analyticOnNhd
      (analyticOnNhd_univ_iff_differentiable.2 hf) fun _ _ => mem_univ _)
  have hp : Meromorphic fun s : ℂ => (Real.pi : ℂ) * 2 ^ (2 - 2 * s) := by
    have : Differentiable ℂ fun s : ℂ => (Real.pi : ℂ) * 2 ^ (2 - 2 * s) := by
      refine Differentiable.const_mul ?_ _
      exact Differentiable.const_cpow (by fun_prop) (Or.inl two_ne_zero)
    exact fun s => (this.analyticAt s).meromorphicAt
  exact (hp.mul (hG _ (by fun_prop))).div ((hG _ (by fun_prop)).mul (hG _ (by fun_prop)))

/-- The remark after Theorem 3.4: for `k = 0` the formula is `√π Γ(s-1/2)/Γ(s)`. -/
theorem cStd_zero {s : ℂ} (hs : 1 / 2 < s.re) :
    cStd s 0 = (√Real.pi : ℝ) * Gamma (s - 1 / 2) / Gamma s := by
  have h := Gamma_mul_Gamma_add_half (s - 1 / 2)
  rw [sub_add_cancel, show 2 * (s - 1 / 2) = 2 * s - 1 by ring,
    show 1 - (2 * s - 1) = 2 - 2 * s by ring] at h
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have hp : (Real.pi : ℂ) = (√Real.pi : ℝ) * (√Real.pi : ℝ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [cStd, ofReal_zero, zero_div, add_zero, sub_zero, div_eq_div_iff (mul_ne_zero hG hG) hG, hp]
  linear_combination -(√Real.pi : ℝ) * Gamma s * h

/-! ### The unitary axis -/

lemma normSq_Gamma_I {y : ℝ} (hy : y ≠ 0) :
    ‖Gamma (y * I)‖ ^ 2 = Real.pi / (y * Real.sinh (Real.pi * y)) := by
  have h1 := Gamma_mul_Gamma_one_sub (y * I)
  have hy' : (y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hy) I_ne_zero
  have h2 : Gamma (1 - y * I) = -(y * I) * (starRingEnd ℂ) (Gamma (y * I)) := by
    rw [← Gamma_conj, map_mul, conj_ofReal, conj_I, mul_neg, ← Gamma_add_one _ (neg_ne_zero.2 hy')]
    congr 1; ring
  have h3 : sin (Real.pi * (y * I)) = Real.sinh (Real.pi * y) * I := by
    rw [← mul_assoc, sin_mul_I]; push_cast; ring
  rw [h2, h3, mul_left_comm, mul_conj, normSq_eq_norm_sq] at h1
  have hs : Real.sinh (Real.pi * y) ≠ 0 := by
    exact Real.sinh_ne_zero.2 (mul_ne_zero Real.pi_ne_zero hy)
  have hs' : (Real.sinh (Real.pi * y) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have h4 : ((‖Gamma (y * I)‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi / (y * Real.sinh (Real.pi * y)) : ℝ) : ℂ) := by
    have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy
    push_cast at h1 hs' ⊢
    rw [eq_div_iff (mul_ne_zero hyc hs')]
    rw [eq_div_iff (mul_ne_zero hs' I_ne_zero)] at h1
    linear_combination h1 + (‖Gamma (y * I)‖ : ℂ) ^ 2 * y * sinh (Real.pi * y) * I_sq
  exact_mod_cast h4

lemma normSq_cos_add (a b : ℝ) :
    ‖cos (a + b * I)‖ ^ 2 = (Real.cosh (2 * b) + Real.cos (2 * a)) / 2 := by
  rw [cos_add_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_mul,
    ← ofReal_mul, ← normSq_eq_norm_sq, sub_eq_add_neg, ← neg_mul, ← ofReal_neg, normSq_add_mul_I,
    Real.cosh_two_mul, Real.cos_two_mul]
  have h1 := Real.sin_sq a
  have h2 := Real.cosh_sq b
  nlinarith [h1, h2]

lemma cosh_add_cos_pos {ξ : ℝ} (hξ : ξ ≠ 0) (t : ℝ) :
    0 < Real.cosh (2 * Real.pi * ξ) + Real.cos t := by
  have h1 : 1 < Real.cosh (2 * Real.pi * ξ) :=
    Real.one_lt_cosh.2 (mul_ne_zero (by positivity) hξ)
  linarith [Real.neg_one_le_cos t]

/-- The product of the two Gamma factors in the denominator on the unitary axis. -/
lemma normSq_Gamma_pair {ξ : ℝ} (hξ : ξ ≠ 0) (k : ℝ) :
    ‖Gamma (1 / 2 + ξ * I + k / 2) * Gamma (1 / 2 + ξ * I - k / 2)‖ ^ 2 =
      2 * Real.pi ^ 2 / (Real.cosh (2 * Real.pi * ξ) + Real.cos (Real.pi * k)) := by
  have h1 := Gamma_mul_Gamma_one_sub (1 / 2 + ξ * I + k / 2)
  have h2 : ‖Gamma (1 / 2 + ξ * I - k / 2)‖ = ‖Gamma (1 - (1 / 2 + ξ * I + k / 2))‖ := by
    rw [← norm_conj, ← Gamma_conj]
    congr 2
    simp only [map_sub, map_add, map_mul, map_div₀, conj_ofReal, conj_I, map_one, map_ofNat]
    ring
  have h3 : sin (Real.pi * (1 / 2 + ξ * I + k / 2)) =
      cos (((Real.pi * k / 2 : ℝ) : ℂ) + ((Real.pi * ξ : ℝ) : ℂ) * I) := by
    rw [← sin_add_pi_div_two]
    congr 1; push_cast; ring
  rw [norm_mul, h2, ← norm_mul, h1, h3, norm_div, div_pow, normSq_cos_add, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  rw [show 2 * (Real.pi * ξ) = 2 * Real.pi * ξ by ring,
    show 2 * (Real.pi * k / 2) = Real.pi * k by ring]
  have := cosh_add_cos_pos hξ (Real.pi * k)
  field_simp

/-- **Theorem 3.4, the unitary axis**: for `ξ ≠ 0`,
`|c(1/2+iξ, k)|^{-2} = ξ sinh(2πξ) / (π (cosh(2πξ) + cos(πk)))`. -/
theorem normSq_cStd {ξ : ℝ} (hξ : ξ ≠ 0) (k : ℝ) :
    1 / ‖cStd (1 / 2 + ξ * I) k‖ ^ 2 =
      ξ * Real.sinh (2 * Real.pi * ξ) /
        (Real.pi * (Real.cosh (2 * Real.pi * ξ) + Real.cos (Real.pi * k))) := by
  have h1 := normSq_Gamma_pair hξ k
  have h2 := normSq_Gamma_I (y := 2 * ξ) (mul_ne_zero two_ne_zero hξ)
  have h3 : ‖(2 : ℂ) ^ (2 - 2 * (1 / 2 + ξ * I))‖ = 2 := by
    have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [this, norm_cpow_eq_rpow_re_of_pos two_pos]
    simp
    norm_num
  have h4 : 2 * (1 / 2 + ξ * I) - 1 = ((2 * ξ : ℝ) : ℂ) * I := by push_cast; ring
  rw [cStd, h4, norm_div, div_pow, h1, norm_mul, norm_mul, h3, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, mul_pow, h2]
  have hs : Real.sinh (2 * Real.pi * ξ) ≠ 0 := by
    exact Real.sinh_ne_zero.2 (mul_ne_zero (by positivity) hξ)
  have hc := (cosh_add_cos_pos hξ (Real.pi * k)).ne'
  rw [show Real.pi * (2 * ξ) = 2 * Real.pi * ξ by ring]
  have hpi := Real.pi_ne_zero
  field_simp

/-! ### The three densities -/

lemma mul_normSq_cStd {ξ : ℝ} (hξ : ξ ≠ 0) (k : ℝ) :
    Real.pi * (1 / ‖cStd (1 / 2 + ξ * I) k‖ ^ 2) =
      ξ * Real.sinh (2 * Real.pi * ξ) /
        (Real.cosh (2 * Real.pi * ξ) + Real.cos (Real.pi * k)) := by
  have hc := (cosh_add_cos_pos hξ (Real.pi * k)).ne'
  have hpi := Real.pi_ne_zero
  rw [normSq_cStd hξ]
  field_simp

/-- **The densities after Theorem 3.4, `k` even**: `π |c(1/2+iξ, 2m)|^{-2} = ξ tanh(πξ)`. -/
theorem density_even {ξ : ℝ} (hξ : ξ ≠ 0) (m : ℤ) :
    Real.pi * (1 / ‖cStd (1 / 2 + ξ * I) (2 * m)‖ ^ 2) = ξ * Real.tanh (Real.pi * ξ) := by
  have h1 : Real.cos (Real.pi * (2 * m)) = 1 := by
    rw [show Real.pi * (2 * m) = m * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi]
  have h2 := (Real.cosh_pos (Real.pi * ξ)).ne'
  rw [mul_normSq_cStd hξ, h1, mul_assoc 2 Real.pi ξ, Real.sinh_two_mul, Real.cosh_two_mul,
    Real.tanh_eq_sinh_div_cosh]
  have h3 := Real.cosh_sq (Real.pi * ξ)
  have h4 : Real.cosh (Real.pi * ξ) ^ 2 + Real.sinh (Real.pi * ξ) ^ 2 + 1 =
      2 * Real.cosh (Real.pi * ξ) ^ 2 := by rw [h3]; ring
  rw [h4]
  field_simp

/-- **The densities after Theorem 3.4, `k` odd**: `π |c(1/2+iξ, 2m+1)|^{-2} = ξ coth(πξ)`. -/
theorem density_odd {ξ : ℝ} (hξ : ξ ≠ 0) (m : ℤ) :
    Real.pi * (1 / ‖cStd (1 / 2 + ξ * I) (2 * m + 1)‖ ^ 2) =
      ξ * (Real.cosh (Real.pi * ξ) / Real.sinh (Real.pi * ξ)) := by
  have h1 : Real.cos (Real.pi * (2 * m + 1)) = -1 := by
    rw [show Real.pi * (2 * m + 1) = m * (2 * Real.pi) + Real.pi by ring,
      Real.cos_int_mul_two_pi_add_pi]
  have h2 := Real.sinh_ne_zero.2 (mul_ne_zero Real.pi_ne_zero hξ)
  rw [mul_normSq_cStd hξ, h1, mul_assoc 2 Real.pi ξ, Real.sinh_two_mul, Real.cosh_two_mul]
  have h3 := Real.cosh_sq (Real.pi * ξ)
  have h4 : Real.cosh (Real.pi * ξ) ^ 2 + Real.sinh (Real.pi * ξ) ^ 2 + -1 =
      2 * Real.sinh (Real.pi * ξ) ^ 2 := by rw [h3]; ring
  rw [h4]
  field_simp

/-- **The densities after Theorem 3.4, `k ∈ 1/2 + ℤ`**:
`π |c(1/2+iξ, m+1/2)|^{-2} = ξ tanh(2πξ)`. -/
theorem density_half {ξ : ℝ} (hξ : ξ ≠ 0) (m : ℤ) :
    Real.pi * (1 / ‖cStd (1 / 2 + ξ * I) (m + 1 / 2)‖ ^ 2) = ξ * Real.tanh (2 * Real.pi * ξ) := by
  have h1 : Real.cos (Real.pi * (m + 1 / 2)) = 0 := by
    rw [Real.cos_eq_zero_iff]
    exact ⟨m, by ring⟩
  rw [mul_normSq_cStd hξ, h1, Real.tanh_eq_sinh_div_cosh, add_zero, mul_div_assoc]

/-- The density at `k = 3/2`. -/
theorem density_three_halves {ξ : ℝ} (hξ : ξ ≠ 0) :
    Real.pi * (1 / ‖cStd (1 / 2 + ξ * I) (3 / 2)‖ ^ 2) = ξ * Real.tanh (2 * Real.pi * ξ) := by
  have h := density_half hξ 1
  rwa [show ((1 : ℤ) : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h

lemma tanh_double (x : ℝ) : Real.tanh (2 * x) * (1 + Real.tanh x ^ 2) = 2 * Real.tanh x := by
  have h1 := (Real.cosh_pos x).ne'
  have h2 := (Real.cosh_pos (2 * x)).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp
  rw [Real.sinh_two_mul, Real.cosh_two_mul]
  ring

lemma tanh_pos' {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos x)

/-- **Theorem 3.7, the comparison of the scalars.** For a half-integer `k = m + 1/2` and an integer
`n` the functions `|c(1/2+iξ, k)|` and `|c(1/2+iξ, n)|` of `ξ > 0` are not proportional. -/
theorem half_integer_not_proportional (m n : ℤ) : ¬ ∃ C : ℝ, ∀ ξ : ℝ, 0 < ξ →
    ‖cStd (1 / 2 + ξ * I) (m + 1 / 2)‖ = C * ‖cStd (1 / 2 + ξ * I) n‖ := by
  rintro ⟨C, hC⟩
  have hinj : Real.tanh (Real.pi * 1) ≠ Real.tanh (Real.pi * 2) := fun h => by
    have := mul_left_cancel₀ Real.pi_ne_zero (Real.tanh_injective h)
    norm_num at this
  have pos : ∀ ξ : ℝ, 0 < ξ → 0 < Real.tanh (Real.pi * ξ) := fun ξ hξ =>
    tanh_pos' (mul_pos Real.pi_pos hξ)
  have half : ∀ ξ : ℝ, 0 < ξ → (1 / ‖cStd (1 / 2 + ξ * I) n‖ ^ 2) *
      (1 + Real.tanh (Real.pi * ξ) ^ 2) * Real.pi =
        C ^ 2 * (ξ * (2 * Real.tanh (Real.pi * ξ))) := by
    intro ξ hξ
    have h1 := density_half hξ.ne' m
    have h2 := tanh_double (Real.pi * ξ)
    have h3 : 0 < Real.tanh (2 * Real.pi * ξ) := tanh_pos' (by positivity)
    have h4 : C ≠ 0 := by
      rintro rfl
      rw [hC ξ hξ] at h1
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
        mul_zero] at h1
      exact (mul_pos hξ h3).ne h1
    rw [hC ξ hξ, mul_pow, one_div, mul_inv] at h1
    rw [← mul_assoc] at h2
    rw [← h2, one_div]
    have h5 : (‖cStd (1 / 2 + ξ * I) n‖ ^ 2)⁻¹ * Real.pi =
        C ^ 2 * (ξ * Real.tanh (2 * Real.pi * ξ)) := by
      rw [← h1]; field_simp
    linear_combination (1 + Real.tanh (Real.pi * ξ) ^ 2) * h5
  rcases Int.even_or_odd' n with ⟨j, hj | hj⟩
  · have key : ∀ ξ : ℝ, 0 < ξ → 1 + Real.tanh (Real.pi * ξ) ^ 2 = 2 * C ^ 2 := by
      intro ξ hξ
      have h1 := half ξ hξ
      have h2 := density_even hξ.ne' j
      have h3 := (pos ξ hξ).ne'
      rw [hj] at h1
      push_cast at h1
      have h4 : ξ * Real.tanh (Real.pi * ξ) ≠ 0 := mul_ne_zero hξ.ne' h3
      refine mul_left_cancel₀ h4 ?_
      linear_combination h1 - (1 + Real.tanh (Real.pi * ξ) ^ 2) * h2
    have h1 := (key 1 one_pos).trans (key 2 two_pos).symm
    rw [add_right_inj, sq_eq_sq₀ (pos 1 one_pos).le (pos 2 two_pos).le] at h1
    exact hinj h1
  · have key : ∀ ξ : ℝ, 0 < ξ → 1 + (Real.tanh (Real.pi * ξ))⁻¹ ^ 2 = 2 * C ^ 2 := by
      intro ξ hξ
      have h1 := half ξ hξ
      have h2 := density_odd hξ.ne' j
      have h3 := (pos ξ hξ).ne'
      rw [hj] at h1
      push_cast at h1
      have h5 : Real.cosh (Real.pi * ξ) / Real.sinh (Real.pi * ξ) =
          (Real.tanh (Real.pi * ξ))⁻¹ := by rw [Real.tanh_eq_sinh_div_cosh, inv_div]
      rw [h5] at h2
      have h4 : ξ * Real.tanh (Real.pi * ξ) ≠ 0 := mul_ne_zero hξ.ne' h3
      refine mul_left_cancel₀ h4 ?_
      have h6 : ∀ T : ℝ, T ≠ 0 → ξ * T * (1 + T⁻¹ ^ 2) = ξ * T⁻¹ * (1 + T ^ 2) := by
        intro T hT
        field_simp
        ring
      rw [h6 _ h3]
      linear_combination h1 - (1 + Real.tanh (Real.pi * ξ) ^ 2) * h2
    have h1 := (key 1 one_pos).trans (key 2 two_pos).symm
    rw [add_right_inj, sq_eq_sq₀ (inv_pos.2 (pos 1 one_pos)).le (inv_pos.2 (pos 2 two_pos)).le,
      inv_inj] at h1
    exact hinj h1

/-! ### The case `k = 3/2` -/

/-- **Corollary 3.5, equation (4).** For `Re s > 1/2`,
`c(s,3/2) = π 2^{2-2s} Γ(2s-1) / (Γ(s+3/4) Γ(s-3/4))`. -/
theorem cFn_three_halves {s : ℂ} (hs : 1 / 2 < s.re) :
    cFn s (3 / 2) = Real.pi * 2 ^ (2 - 2 * s) * Gamma (2 * s - 1) /
      (Gamma (s + 3 / 4) * Gamma (s - 3 / 4)) := by
  rw [cFn_eq hs, show (((3 / 2 : ℝ) : ℂ) / 2) = 3 / 4 by push_cast; norm_num]

/-- **Corollary 3.5, equation (5), the first form**: on the unitary axis
`c(1/2+iξ, 3/2) = π 2^{1-2iξ} Γ(2iξ) / (Γ(5/4+iξ) Γ(-1/4+iξ))`. -/
theorem cStd_three_halves (ξ : ℝ) :
    cStd (1 / 2 + ξ * I) (3 / 2) = Real.pi * 2 ^ (1 - 2 * ξ * I) * Gamma (2 * ξ * I) /
      (Gamma (5 / 4 + ξ * I) * Gamma (-1 / 4 + ξ * I)) := by
  rw [cStd, show 2 - 2 * (1 / 2 + ξ * I) = 1 - 2 * ξ * I by ring,
    show 2 * (1 / 2 + ξ * I) - 1 = 2 * ξ * I by ring,
    show 1 / 2 + ξ * I + ((3 / 2 : ℝ) : ℂ) / 2 = 5 / 4 + ξ * I by push_cast; ring,
    show 1 / 2 + ξ * I - ((3 / 2 : ℝ) : ℂ) / 2 = -1 / 4 + ξ * I by push_cast; ring]

lemma add_mul_I_ne {a : ℝ} (ha : a ≠ 0) (ξ : ℝ) : (a + ξ * I : ℂ) ≠ 0 := fun h => ha (by
  simpa using congrArg re h)

/-- **Corollary 3.5, equation (5), the second form**:
`c(1/2+iξ, 3/2) = (iξ-1/4)/(iξ+1/4) · √(2π) Γ(2iξ)/Γ(1/2+2iξ)`. -/
theorem cStd_three_halves' (ξ : ℝ) :
    cStd (1 / 2 + ξ * I) (3 / 2) = (I * ξ - 1 / 4) / (I * ξ + 1 / 4) *
      ((√(2 * Real.pi) : ℝ) * Gamma (2 * I * ξ) / Gamma (1 / 2 + 2 * I * ξ)) := by
  have n1 : (1 / 4 + ξ * I : ℂ) ≠ 0 := by
    have := add_mul_I_ne (a := 1 / 4) (by norm_num) ξ; push_cast at this; exact this
  have n2 : (-1 / 4 + ξ * I : ℂ) ≠ 0 := by
    have := add_mul_I_ne (a := -1 / 4) (by norm_num) ξ; push_cast at this; exact this
  have g1 : Gamma (5 / 4 + ξ * I) = (1 / 4 + ξ * I) * Gamma (1 / 4 + ξ * I) := by
    rw [← Gamma_add_one _ n1]; congr 1; ring
  have g2 : Gamma (3 / 4 + ξ * I) = (-1 / 4 + ξ * I) * Gamma (-1 / 4 + ξ * I) := by
    rw [← Gamma_add_one _ n2]; congr 1; ring
  have g3 := Gamma_mul_Gamma_add_half (1 / 4 + ξ * I)
  rw [show 1 / 4 + ξ * I + 1 / 2 = 3 / 4 + ξ * I by ring,
    show 2 * (1 / 4 + ξ * I) = 1 / 2 + 2 * I * ξ by ring, g2] at g3
  have p1 : Gamma (1 / 4 + ξ * I) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have p2 : Gamma (-1 / 4 + ξ * I) ≠ 0 := by
    intro h
    rw [h, mul_zero] at g2
    exact Gamma_ne_zero_of_re_pos (s := 3 / 4 + ξ * I) (by simp) g2
  have p3 : Gamma (1 / 2 + 2 * I * ξ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have e1 : (2 : ℂ) ^ (1 - 2 * ξ * I) = (√2 : ℝ) * 2 ^ (1 - (1 / 2 + 2 * I * ξ)) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow zero_le_two, ofReal_ofNat, ← cpow_add _ _ two_ne_zero]
    congr 1; push_cast; ring
  have e2 : (Real.pi : ℂ) = (√Real.pi : ℝ) * (√Real.pi : ℝ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have n3 : (I * ξ + 1 / 4 : ℂ) ≠ 0 := by rw [mul_comm, add_comm]; exact n1
  rw [cStd_three_halves, g1, e1, Real.sqrt_mul zero_le_two, ofReal_mul,
    show (2 * ξ * I : ℂ) = 2 * I * ξ by ring, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero n1 p1) p2) (mul_ne_zero n3 p3)]
  have e3 : (√Real.pi : ℂ) * (√Real.pi : ℂ) = Real.pi := e2.symm
  linear_combination -(I * ξ + 1 / 4) * (√2 : ℝ) * Gamma (2 * I * ξ) * (√Real.pi : ℝ) * g3 -
    (√2 : ℝ) * 2 ^ (1 - (1 / 2 + 2 * I * ξ)) * Gamma (2 * I * ξ) * (I * ξ + 1 / 4) *
      Gamma (1 / 2 + 2 * I * ξ) * e3

end ThreeModels
