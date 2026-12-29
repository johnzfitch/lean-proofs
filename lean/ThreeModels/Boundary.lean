/-
"Three Models, One Forcing", Definition 3.3: the two expressions for the `c`-function, and the
Fourier transform of the Poisson kernel in the boundary variable.

After the substitution `u = x + yt` the kernel is `y^{-s} (1+t²)^{-s} e^{-iπk/2} e^{-ik arctan t}`,
because `arg(i-t) = π/2 + arctan t`. This gives the limit in Definition 3.3 by dominated
convergence, the Poisson transform of `1`, and for a frequency `n ≠ 0` Whittaker's function, with
the constant of equation (N-C).
-/
import ThreeModels.Poisson
import ThreeModels.Whittaker

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology ComplexConjugate

/-! ### The kernel after the substitution -/

/-- `arg(i-t) = π/2 + arctan t`. -/
lemma arg_I_sub (t : ℝ) : arg (I - t) = Real.pi / 2 + Real.arctan t := by
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  have h3 : (I - t : ℂ) = (√(1 + t ^ 2) : ℝ) * (cos ((Real.pi / 2 + Real.arctan t : ℝ) : ℂ) +
      sin ((Real.pi / 2 + Real.arctan t : ℝ) : ℂ) * I) := by
    have h := one_add_eq t
    rw [exp_mul_I] at h
    rw [← ofReal_cos, ← ofReal_sin, add_comm (Real.pi / 2), Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
    push_cast at h ⊢
    linear_combination I * h + (-t + (√(1 + t ^ 2) : ℝ) * sin (Real.arctan t)) * I_sq
  rw [h3, arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.2 (by positivity))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

/-- The Poisson kernel at `u = x + yt`. -/
lemma poissonKernel_scaled (s : ℂ) (k : ℝ) {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    poissonKernel s k z (z.re + z.im * t) =
      (z.im : ℂ) ^ (-s) * exp (-(Real.pi * k / 2) * I) *
        pairFn 1 1 (s + k / 2) (s - k / 2) 0 t := by
  have e : (z - ((z.re + z.im * t : ℝ) : ℂ)) = z.im * (I - t) := by
    push_cast
    linear_combination -(re_add_im z)
  have hn : ‖(I - t : ℂ)‖ ^ 2 = 1 + t ^ 2 := by
    rw [← normSq_eq_norm_sq, show (I - t : ℂ) = ((-t : ℝ) : ℂ) + (1 : ℝ) * I by push_cast; ring,
      normSq_add_mul_I]
    ring
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have e2 : z.im / ‖(z.im * (I - t) : ℂ)‖ ^ 2 = (z.im * (1 + t ^ 2))⁻¹ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hz.le, mul_pow, hn]
    field_simp
  rw [poissonKernel, twist, e, e2, arg_real_mul _ hz, arg_I_sub, ← cFn_integrand, quot_cpow,
    ofReal_inv, inv_cpow _ _ (by
      rw [arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_ne_zero.symm),
    ← cpow_neg, ofReal_mul, mul_cpow_ofReal_nonneg hz.le h1.le,
    show (-(k * ((Real.pi / 2 + Real.arctan t : ℝ) : ℂ)) * I : ℂ) =
      -(Real.pi * k / 2) * I + -(k * Real.arctan t) * I by push_cast; ring, exp_add]
  ring

/-- The substitution `u = x + yt` in an integral over the line. -/
lemma integral_scaled (G : ℝ → ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ u, G u = y * ∫ t, G (x + y * t) := by
  have h1 := Measure.integral_comp_mul_left (fun u => G (x + u)) y
  rw [integral_add_left_eq_self (fun u => G u) x, abs_of_pos (by positivity), real_smul] at h1
  rw [h1, ofReal_inv, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hy.ne')]

/-! ### Definition 3.3 -/

/-- **The condition `Re s > 1/2` in Definition 3.1 and Proposition 3.2**: for `Re s ≤ 1/2`, in
particular on the unitary axis, the integral of the Poisson transform of `F = 1` at `z = i` does not
converge. -/
theorem not_integrable_poissonKernel {s : ℂ} (hs : s.re ≤ 1 / 2) (k : ℝ) :
    ¬ Integrable fun u : ℝ => poissonKernel s k I u := by
  intro h
  refine not_integrableOn_Ioi_inv (a := 1) ?_
  refine (h.norm.const_mul 2).integrableOn.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu : 1 < u := hu
  have hn : ‖(I - u : ℂ)‖ ^ 2 = 1 + u ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  have h1 : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have h2 : ‖poissonKernel s k I u‖ = (1 + u ^ 2) ^ (-s.re) := by
    rw [poissonKernel, twist, hn, norm_mul, I_im, norm_cpow_eq_rpow_re_of_pos (by positivity),
      show (-(k * arg (I - u)) * I : ℂ) = ((-(k * arg (I - u)) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one, one_div, Real.inv_rpow h1.le, Real.rpow_neg h1.le]
  have h3 : (1 + u ^ 2) ^ (-(1 / 2) : ℝ) ≤ (1 + u ^ 2) ^ (-s.re) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
  have h4 : (2 * u)⁻¹ ≤ (1 + u ^ 2) ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]
    refine inv_anti₀ (Real.sqrt_pos.2 h1) (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
  rw [h2, Real.norm_of_nonneg (by positivity)]
  have h5 : u⁻¹ = 2 * (2 * u)⁻¹ := by field_simp
  rw [h5]
  linarith

/-- **Definition 3.3 for `F = 1`**: for `Re s > 1/2`,
`(P_{s,k} 1)(x+iy) = e^{-iπk/2} c(s,k) y^{1-s}`. -/
theorem poisson_one (s : ℂ) (k : ℝ) {z : ℂ} (hz : 0 < z.im) :
    poisson s k (fun _ => 1) z =
      exp (-(Real.pi * k / 2) * I) * cFn s k * (z.im : ℂ) ^ (1 - s) := by
  have h0 : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hz.ne'
  rw [poisson, integral_scaled _ z.re hz]
  simp_rw [poissonKernel_scaled s k hz, mul_one]
  rw [integral_const_mul, cFn_eq_pairInt, pairInt, sub_eq_add_neg 1 s, cpow_add _ _ h0, cpow_one]
  ring

/-- **Definition 3.3**, the two expressions for the `c`-function: if `F` is continuous on
`∂ℍ = ℝ ∪ {∞}` with `F(∞) = 1` and `Re s > 1/2`, then
`e^{iπk/2} y^{s-1} (P_{s,k} F)(iy) → c(s,k)` as `y → ∞`. -/
theorem tendsto_poisson {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) (F : C(OnePoint ℝ, ℂ))
    (hF : F OnePoint.infty = 1) :
    Tendsto (fun y : ℝ => exp (Real.pi * k / 2 * I) * (y : ℂ) ^ (s - 1) *
      poisson s k (fun u => F u) (y * I)) atTop (𝓝 (cFn s k)) := by
  have hab : 1 < (s + k / 2 + (s - k / 2)).re := by
    rw [show s + k / 2 + (s - k / 2) = 2 * s by ring]; simp; linarith
  have hint := integrable_pairFn (A := 1) (B := 1) one_pos one_pos hab 0
  obtain ⟨-, M, hM⟩ := boundary_bounded F
  have hlim : Tendsto (fun y : ℝ => ∫ t : ℝ, pairFn 1 1 (s + k / 2) (s - k / 2) 0 t *
      F ((y * t : ℝ) : OnePoint ℝ)) atTop
      (𝓝 (∫ t : ℝ, pairFn 1 1 (s + k / 2) (s - k / 2) 0 t * 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖pairFn 1 1 (s + k / 2) (s - k / 2) 0 t‖ * M) ?_ ?_ (hint.norm.mul_const M) ?_
    · refine Eventually.of_forall fun y => hint.aestronglyMeasurable.mul ?_
      exact (F.continuous.comp (OnePoint.continuous_coe.comp (by fun_prop))).aestronglyMeasurable
    · refine Eventually.of_forall fun y => Eventually.of_forall fun t => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · have h0 : ∀ᵐ t : ℝ, t ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
      filter_upwards [h0] with t ht
      refine Tendsto.const_mul _ ?_
      rw [← hF]
      refine (F.continuous.tendsto _).comp ?_
      have h1 : Tendsto (fun y : ℝ => y * t) atTop (cocompact ℝ) := by
        rcases lt_or_gt_of_ne ht with h | h
        · exact (tendsto_id.atTop_mul_const_of_neg h).mono_right atBot_le_cocompact
        · exact (tendsto_id.atTop_mul_const h).mono_right atTop_le_cocompact
      have h2 := OnePoint.tendsto_coe_infty (X := ℝ)
      rw [coclosedCompact_eq_cocompact] at h2
      exact h2.comp h1
  simp only [mul_one] at hlim
  rw [show ∫ t : ℝ, pairFn 1 1 (s + k / 2) (s - k / 2) 0 t = cFn s k from
    (cFn_eq_pairInt s k).symm] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have h0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have him : (y * I : ℂ).im = y := by simp
  have hre : (y * I : ℂ).re = 0 := by simp
  have hk := fun t => poissonKernel_scaled s k (z := y * I) (by rwa [him]) t
  rw [him, hre] at hk
  rw [poisson, integral_scaled (fun u : ℝ => poissonKernel s k (y * I) u * F u) 0 hy]
  have e1 : ∀ t : ℝ, poissonKernel s k (y * I) (0 + y * t) * F ((0 + y * t : ℝ) : OnePoint ℝ) =
      (y : ℂ) ^ (-s) * exp (-(Real.pi * k / 2) * I) *
        (pairFn 1 1 (s + k / 2) (s - k / 2) 0 t * F ((y * t : ℝ) : OnePoint ℝ)) := by
    intro t
    have := hk t
    rw [this, zero_add]
    ring
  simp_rw [e1]
  rw [integral_const_mul]
  have e2 : exp (Real.pi * k / 2 * I) * exp (-(Real.pi * k / 2) * I) = 1 := by
    rw [← exp_add]; simp
  have e3 : (y : ℂ) ^ (s - 1) * y * (y : ℂ) ^ (-s) = 1 := by
    rw [cpow_sub _ _ h0, cpow_neg, cpow_one]
    have : (y : ℂ) ^ s ≠ 0 := by rw [cpow_def_of_ne_zero h0]; exact exp_ne_zero _
    field_simp
  generalize (∫ t : ℝ, pairFn 1 1 (s + k / 2) (s - k / 2) 0 t * F ((y * t : ℝ) : OnePoint ℝ)) = J
  linear_combination -J * (y : ℂ) ^ (s - 1) * y * (y : ℂ) ^ (-s) * e2 - J * e3

/-! ### The Fourier transform of the kernel -/

/-- Reflection `x ↦ -x`. -/
lemma pairInt_neg (A B : ℝ) (a b : ℂ) (h : ℝ) : pairInt A B a b (-h) = pairInt B A b a h := by
  rw [pairInt, pairInt, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [pairFn]
  push_cast
  rw [show (A + -x * I : ℂ) = A - x * I by ring, show (B - -x * I : ℂ) = B + x * I by ring,
    show (-(-h * -x) * I : ℂ) = -(h * x) * I by ring]
  ring

/-- `∫ P_s^{(k)}(z,-u) e^{-2πinu} du` in terms of the integral `pairInt`. -/
lemma fourier_poissonKernel_aux (s : ℂ) (k n : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ∫ u : ℝ, poissonKernel s k z (-u) * exp (-(2 * Real.pi * n * u) * I) =
      exp (-(Real.pi * k / 2) * I) * (z.im : ℂ) ^ (1 - s) * exp (2 * Real.pi * n * z.re * I) *
        pairInt 1 1 (s + k / 2) (s - k / 2) (-(2 * Real.pi * n * z.im)) := by
  have h0 : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hz.ne'
  rw [← integral_neg_eq_self, integral_scaled _ z.re hz, pairInt, sub_eq_add_neg 1 s,
    cpow_add _ _ h0, cpow_one, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [neg_neg]
  rw [poissonKernel_scaled s k hz]
  simp only [pairFn]
  have e : exp (-(2 * Real.pi * n * ((-(z.re + z.im * t) : ℝ) : ℂ)) * I) =
      exp (2 * Real.pi * n * z.re * I) *
        exp (-(((-(2 * Real.pi * n * z.im) : ℝ) : ℂ) * t) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [e]
  simp only [ofReal_zero, zero_mul, neg_zero, exp_zero, mul_one]
  ring

/-- `pairVal` in terms of Whittaker's function. -/
lemma pairVal_whittaker (s κ : ℂ) {h : ℝ} (hh : 0 < h) :
    pairVal 1 1 (s - κ) (s + κ) h = 2 * Real.pi * (h : ℂ) ^ (2 * s - 1) *
      ((2 * h : ℝ) : ℂ) ^ (-s) / Gamma (s + κ) * whittaker κ (s - 1 / 2) (2 * h) := by
  have h0 : ((2 * h : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h1 : ((2 * h : ℝ) : ℂ) ^ s ≠ 0 := by rw [cpow_def_of_ne_zero h0]; exact exp_ne_zero _
  rw [pairVal, whittaker, show s - κ + (s + κ) - 1 = 2 * s - 1 by ring,
    show s - 1 / 2 - κ + 1 / 2 = s - κ by ring, show s - 1 / 2 + κ - 1 / 2 = s + κ - 1 by ring,
    sub_add_cancel, cpow_neg, show (-((2 * h : ℝ) : ℂ) / 2) = -((1 : ℝ) * h) by push_cast; ring,
    show ((1 : ℝ) + 1) * h = 2 * h by ring]
  field_simp

/-- **The radial integral before equation (N-C)**: for `Re s > 1/2` and `h > 0`,
`∫ (1+ix)^{-(s-k/2)} (1-ix)^{-(s+k/2)} e^{-ihx} dx =
2π h^{2s-1} (2h)^{-s} / Γ(s+k/2) W_{k/2,s-1/2}(2h)`.
Here `k/2` may be any complex number `κ`. -/
theorem jacquet_radial {s : ℂ} (hs : 1 / 2 < s.re) (κ : ℂ) {h : ℝ} (hh : 0 < h) :
    ∫ x : ℝ, (1 + x * I : ℂ) ^ (-(s - κ)) * (1 - x * I) ^ (-(s + κ)) * exp (-(h * x) * I) =
      2 * Real.pi * (h : ℂ) ^ (2 * s - 1) * ((2 * h : ℝ) : ℂ) ^ (-s) / Gamma (s + κ) *
        whittaker κ (s - 1 / 2) (2 * h) := by
  have hab : 1 < (s - κ + (s + κ)).re := by
    rw [show s - κ + (s + κ) = 2 * s by ring]; simp; linarith
  rw [← pairVal_whittaker s κ hh, ← pairInt_pos one_pos one_pos hab hh, pairInt]
  simp only [pairFn, ofReal_one]

/-- The constant of equation (N-C): `C_{n,s,k} = e^{-iπk/2} π^s |n|^{s-1} / Γ(s + sgn(n) k/2)`. -/
noncomputable def jacquetConst (n : ℝ) (s : ℂ) (k : ℝ) : ℂ :=
  exp (-(Real.pi * k / 2) * I) * ((Real.pi : ℂ) ^ s * (|n| : ℝ) ^ (s - 1) / Gamma (s + kap k n))

/-- **The Fourier transform of the Poisson kernel**: for `Re s > 1/2` and `n ≠ 0`,
`∫ P_s^{(k)}(z,-u) e^{-2πinu} du = C_{n,s,k} e^{2πinx} W_{sgn(n)k/2, s-1/2}(4π|n|y)`, `z = x+iy`. -/
theorem fourier_poissonKernel {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) {n : ℝ} (hn : n ≠ 0) {z : ℂ}
    (hz : 0 < z.im) :
    ∫ u : ℝ, poissonKernel s k z (-u) * exp (-(2 * Real.pi * n * u) * I) =
      jacquetConst n s k * exp (2 * Real.pi * n * z.re * I) *
        whittaker (kap k n) (s - 1 / 2) (4 * Real.pi * |n| * z.im) := by
  set h := 2 * Real.pi * |n| * z.im with hh
  have h0 : 0 < h := by positivity
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hz.ne'
  have key : pairInt 1 1 (s + k / 2) (s - k / 2) (-(2 * Real.pi * n * z.im)) =
      2 * Real.pi * (h : ℂ) ^ (2 * s - 1) * ((2 * h : ℝ) : ℂ) ^ (-s) / Gamma (s + kap k n) *
        whittaker (kap k n) (s - 1 / 2) (2 * h) := by
    rw [← pairVal_whittaker s _ h0, ← pairInt_pos one_pos one_pos (by
      rw [show s - kap k n + (s + kap k n) = 2 * s by ring]; simp; linarith) h0]
    rcases lt_or_gt_of_ne hn with h1 | h1
    · rw [kap_neg k h1, hh, abs_of_neg h1]
      congr 1 <;> ring
    · rw [kap_pos k h1, pairInt_neg, hh, abs_of_pos h1]
  have c1 : (z.im : ℂ) ^ (1 - s) * (2 * Real.pi * (h : ℂ) ^ (2 * s - 1) *
      ((2 * h : ℝ) : ℂ) ^ (-s)) = (Real.pi : ℂ) ^ s * (|n| : ℝ) ^ (s - 1) := by
    have a0 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    have n0 : 0 < |n| := abs_pos.2 hn
    have b1 : ((2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 two_ne_zero
    have b2 : ((Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have b3 : ((|n| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 n0.ne'
    have ph : ∀ c : ℂ, (h : ℂ) ^ c = ((2 : ℝ) : ℂ) ^ c * (Real.pi : ℂ) ^ c * (|n| : ℝ) ^ c *
        (z.im : ℂ) ^ c := by
      intro c
      rw [hh, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) hz.le, ofReal_mul,
        mul_cpow_ofReal_nonneg (by positivity) n0.le, ofReal_mul,
        mul_cpow_ofReal_nonneg zero_le_two a0]
    have nz : ∀ (x c : ℂ), x ≠ 0 → x ^ c ≠ 0 := fun x c hx => by
      rw [cpow_def_of_ne_zero hx]; exact exp_ne_zero _
    rw [ofReal_mul 2 h, mul_cpow_ofReal_nonneg zero_le_two h0.le, ph, ph]
    simp only [cpow_sub _ _ b1, cpow_sub _ _ b2, cpow_sub _ _ b3, cpow_sub _ _ hy, cpow_neg,
      cpow_one, two_mul s, cpow_add _ _ b1, cpow_add _ _ b2, cpow_add _ _ b3, cpow_add _ _ hy]
    have n1 := nz _ s b1
    have n2 := nz _ s b2
    have n3 := nz _ s b3
    have n4 := nz _ s hy
    rw [ofReal_ofNat] at *
    field_simp
  rw [fourier_poissonKernel_aux s k n hz, key, jacquetConst, ← c1,
    show 2 * h = 4 * Real.pi * |n| * z.im by rw [hh]; ring]
  ring

end ThreeModels
