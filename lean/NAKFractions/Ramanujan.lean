/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Section 3.3: Entry 25 of Chapter 12
of Ramanujan's second notebook, for `Re x > 0` and purely imaginary `n`, and what Proposition 3.4
and Remark 5.1 draw from it.

The paper cites Entry 25. It is proved here in the range that the paper uses: with `p = (n-1)/2` the
integrals `∫₀^∞ e^{-xφ} (tanh φ)^{p+k} (sech φ)^{1-n} dφ` solve the recurrence of the fraction, and
the first of them, and the constant of `tendsto_approx_of_rec`, are Beta integrals (`hypI_beta`,
`hypI_beta'`).
-/
import NAKFractions.Symbols

namespace NAKFractions

open Filter Topology MeasureTheory Set Complex
open scoped Real

/-! ### Beta integrals over `(0, ∞)` -/

lemma image_exp_neg_four : (fun φ : ℝ => Real.exp (-4 * φ)) '' Ioi 0 = Ioo (0 : ℝ) 1 := by
  ext t
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨Real.exp_pos _, by simpa using hφ⟩
  · rintro ⟨h0, h1⟩
    refine ⟨-Real.log t / 4, ?_, ?_⟩
    · have := Real.log_neg h0 h1
      simp only [mem_Ioi]; linarith
    · simp only
      rw [show -4 * (-Real.log t / 4) = Real.log t by ring, Real.exp_log h0]

/-- The integrand `e^{-aφ} (1 - e^{-4φ})^{q-1}`. -/
noncomputable def betaExp (a q : ℂ) (φ : ℝ) : ℂ :=
  cexp (-a * φ) * ((1 - Real.exp (-4 * φ) : ℝ) : ℂ) ^ (q - 1)

lemma betaExp_subst (a q : ℂ) (φ : ℝ) :
    |-4 * Real.exp (-4 * φ)| • (((Real.exp (-4 * φ) : ℝ) : ℂ) ^ (a / 4 - 1) *
      (1 - ((Real.exp (-4 * φ) : ℝ) : ℂ)) ^ (q - 1)) = 4 * betaExp a q φ := by
  have h1 : |-4 * Real.exp (-4 * φ)| = 4 * Real.exp (-4 * φ) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]; norm_num
  rw [h1, ofReal_exp_cpow, betaExp, real_smul, ofReal_mul, ofReal_exp]
  push_cast
  rw [show 4 * cexp (-4 * φ) * (cexp (-4 * φ * (a / 4 - 1)) * (1 - cexp (-4 * φ)) ^ (q - 1)) =
    4 * ((cexp (-4 * φ) * cexp (-4 * φ * (a / 4 - 1))) * (1 - cexp (-4 * φ)) ^ (q - 1)) by ring,
    ← Complex.exp_add]
  congr 4
  ring

lemma betaExp_hyps : (∀ φ ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun φ => Real.exp (-4 * φ))
    (-4 * Real.exp (-4 * φ)) (Ioi 0) φ) ∧ InjOn (fun φ : ℝ => Real.exp (-4 * φ)) (Ioi 0) := by
  constructor
  · intro φ _
    have := ((hasDerivAt_id φ).const_mul (-4)).exp
    refine this.hasDerivWithinAt.congr_deriv ?_
    simp; ring
  · intro a _ b _ h
    have := Real.exp_injective h
    linarith

lemma integrableOn_betaExp {a q : ℂ} (ha : 0 < a.re) (hq : 0 < q.re) :
    IntegrableOn (betaExp a q) (Ioi 0) := by
  have h := betaIntegral_convergent (u := a / 4) (v := q) (by simpa using ha) hq
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one, ← image_exp_neg_four,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi betaExp_hyps.1
      betaExp_hyps.2] at h
  simp_rw [betaExp_subst] at h
  refine (h.const_mul (4⁻¹ : ℂ)).congr (Eventually.of_forall fun φ => ?_)
  simp only
  rw [← mul_assoc]; norm_num

/-- `∫₀^∞ e^{-aφ} (1 - e^{-4φ})^{q-1} dφ = B(a/4, q)/4`. -/
lemma integral_betaExp (a q : ℂ) :
    ∫ φ in Ioi (0 : ℝ), betaExp a q φ = betaIntegral (a / 4) q / 4 := by
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← image_exp_neg_four, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      betaExp_hyps.1 betaExp_hyps.2]
  simp_rw [betaExp_subst]
  rw [integral_const_mul]
  ring

/-! ### The first integral and the constant -/

/-- For `l = -2p` the integrand is `4^{-p} e^{-(x-2p)φ} (1 - e^{-4φ})^p`. -/
lemma hyp_eq_betaExp (p x : ℂ) {φ : ℝ} (hφ : 0 < φ) :
    hyp p (-2 * p) x φ = 4 ^ (-p) * betaExp (x - 2 * p) (p + 1) φ := by
  have hc := Real.cosh_pos φ
  have hA : 0 < 1 - Real.exp (-4 * φ) := by
    have : Real.exp (-4 * φ) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have h1 : Real.tanh φ = Real.exp (2 * φ + Real.log (1 - Real.exp (-4 * φ)) - Real.log 4 -
      2 * Real.log (Real.cosh φ)) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log hA, Real.exp_log (by norm_num),
      two_mul (Real.log _), Real.exp_add, Real.exp_log hc, Real.tanh_eq_sinh_div_cosh,
      div_div, div_eq_div_iff hc.ne' (by positivity)]
    have h2 : Real.exp (-4 * φ) = Real.exp (-φ) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : Real.exp (2 * φ) = Real.exp φ ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1
    have h4 : Real.exp φ * Real.exp (-φ) = 1 := by rw [← Real.exp_add]; simp
    rw [Real.sinh_eq, Real.cosh_eq, h2, h3]
    linear_combination (Real.exp φ + Real.exp (-φ)) / 2 *
      (Real.exp φ * Real.exp (-φ) + 1) * Real.exp (-φ) ^ 2 * h4
  have h5 : (4 : ℂ) = ((Real.exp (Real.log 4) : ℝ) : ℂ) := by
    rw [Real.exp_log (by norm_num)]; simp
  have h6 : (Real.cosh φ : ℂ) = ((Real.exp (Real.log (Real.cosh φ)) : ℝ) : ℂ) := by
    rw [Real.exp_log hc]
  have h7 : ((1 - Real.exp (-4 * φ) : ℝ) : ℂ) =
      ((Real.exp (Real.log (1 - Real.exp (-4 * φ))) : ℝ) : ℂ) := by rw [Real.exp_log hA]
  rw [hyp, betaExp, h7, h1, h5, h6, ofReal_exp_cpow, ofReal_exp_cpow, ofReal_exp_cpow,
    ofReal_exp_cpow, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma betaExp_add_two (a q : ℂ) (φ : ℝ) :
    betaExp (a + 2) q φ = (Real.exp (-2 * φ) : ℂ) * betaExp a q φ := by
  rw [betaExp, betaExp, ← mul_assoc, ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma tanh_eq_exp (φ : ℝ) : Real.tanh φ = (1 - Real.exp (-2 * φ)) / (1 + Real.exp (-2 * φ)) := by
  have h1 : Real.exp (-2 * φ) = Real.exp (-φ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Real.exp φ * Real.exp (-φ) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos φ
  have h4 := Real.exp_pos (-φ)
  rw [Real.tanh_eq, div_eq_div_iff (by positivity) (by positivity), h1]
  linear_combination 2 * Real.exp (-φ) * h2

lemma hyp_add_one (p l x : ℂ) {φ : ℝ} (hφ : 0 < φ) :
    hyp (p + 1) l x φ = Real.tanh φ * hyp p l x φ := by
  have ht' : (Real.tanh φ : ℂ) ≠ 0 := by exact_mod_cast (tanh_pos hφ).ne'
  rw [hyp, hyp, cpow_add _ _ ht', cpow_one]; ring

/-- `I_p = 4^{-p-1} B((x-2p)/4, p+1)` for `l = -2p`. -/
lemma hypI_beta (p x : ℂ) :
    hypI p (-2 * p) x = 4 ^ (-p) * (betaIntegral ((x - 2 * p) / 4) (p + 1) / 4) := by
  rw [hypI, ← integral_betaExp, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun φ hφ => hyp_eq_betaExp p x hφ

/-- `x I_p - 2p I_{p+1} = (x+2p+2) 4^{-p-1} B((x-2p+2)/4, p+1)` for `l = -2p`. -/
lemma hypI_beta' {p x : ℂ} (hp : -1 < p.re) (hx : 0 < (x - 2 * p).re)
    (hi1 : IntegrableOn (hyp p (-2 * p) x) (Ioi 0))
    (hi2 : IntegrableOn (hyp (p + 1) (-2 * p) x) (Ioi 0)) :
    x * hypI p (-2 * p) x - 2 * p * hypI (p + 1) (-2 * p) x =
      (x + 2 * p + 2) * (4 ^ (-p) * (betaIntegral ((x - 2 * p + 2) / 4) (p + 1) / 4)) := by
  have hp1 : 0 < (p + 1).re := by simp; linarith
  have hp0 : p + 1 ≠ 0 := fun h => by simp [h] at hp1
  have h4 : (4 : ℂ) ^ p ≠ 0 := by simp [cpow_eq_zero_iff]
  have h4' : (4 : ℂ) ^ (-p) * 4 ^ p = 1 := by rw [cpow_neg, inv_mul_cancel₀ h4]
  set G : ℝ → ℂ := fun φ => cexp (-(x - 2 * p) * φ) *
    ((1 - Real.exp (-4 * φ) : ℝ) : ℂ) ^ (p + 1) * ((1 + Real.exp (-2 * φ) : ℝ) : ℂ)⁻¹ with hG
  have e4 : ∀ φ : ℝ, Real.exp (-4 * φ) = Real.exp (-2 * φ) ^ 2 := fun φ => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hd1 : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => 1 - Real.exp (-4 * φ))
      (4 * Real.exp (-4 * φ)) φ := fun φ => by
    have := (((hasDerivAt_id φ).const_mul (-4)).exp).const_sub 1
    refine this.congr_deriv ?_
    simp; ring
  have hd2 : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => 1 + Real.exp (-2 * φ))
      (-2 * Real.exp (-2 * φ)) φ := fun φ => by
    have := (((hasDerivAt_id φ).const_mul (-2)).exp).const_add 1
    refine this.congr_deriv ?_
    simp; ring
  have hpos : ∀ φ : ℝ, 0 < 1 + Real.exp (-2 * φ) := fun φ => by positivity
  have hd : ∀ φ ∈ Ioi (0 : ℝ), HasDerivAt G
      (4 ^ p * (2 * p * hyp (p + 1) (-2 * p) x φ - x * hyp p (-2 * p) x φ) +
        (x + 2 * p + 2) * betaExp (x - 2 * p + 2) (p + 1) φ) φ := by
    intro φ hφ
    have hφ : 0 < φ := hφ
    have hA : 0 < 1 - Real.exp (-4 * φ) := by
      have : Real.exp (-4 * φ) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      linarith
    have hA' : ((1 - Real.exp (-4 * φ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    have h1 := (hasDerivAt_ofReal_cpow_const hA.ne' hp0).scomp φ (hd1 φ)
    have h2 := ((hd2 φ).inv (hpos φ).ne').ofReal_comp
    have h3 := ((hasDerivAt_exp_mul (x := x - 2 * p) φ).mul h1).mul h2
    have hu : (1 + Real.exp (-2 * φ) : ℂ) ≠ 0 := by exact_mod_cast (hpos φ).ne'
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [hG]
    rw [hyp_add_one _ _ _ hφ, hyp_eq_betaExp _ _ hφ, betaExp_add_two, betaExp, tanh_eq_exp]
    simp only [Pi.mul_apply, Pi.inv_apply, Function.comp, add_sub_cancel_right, real_smul]
    rw [cpow_add _ _ hA', cpow_one]
    set E := cexp (-(x - 2 * p) * φ)
    set W := ((1 - Real.exp (-4 * φ) : ℝ) : ℂ) ^ p
    rw [e4]
    set u := Real.exp (-2 * φ)
    push_cast at hu ⊢
    rw [show (4 : ℂ) ^ p * (2 * p * ((1 - u) / (1 + u) * (4 ^ (-p) * (E * W))) -
      x * (4 ^ (-p) * (E * W))) = (4 ^ (-p) * 4 ^ p) * (2 * p * ((1 - u) / (1 + u) * (E * W)) -
      x * (E * W)) by ring, h4']
    field_simp
    ring
  have h0 : G 0 = 0 := by simp [hG, zero_cpow hp0]
  have hc : ContinuousWithinAt G (Ici 0) 0 := by
    have c1 : ContinuousAt (fun φ : ℝ => ((1 - Real.exp (-4 * φ) : ℝ) : ℂ) ^ (p + 1)) 0 :=
      (continuousAt_ofReal_cpow_const _ (p + 1) (Or.inl hp1)).comp (hd1 0).continuousAt
    have c2 : ContinuousAt (fun φ : ℝ => ((1 + Real.exp (-2 * φ) : ℝ) : ℂ)⁻¹) 0 :=
      (continuous_ofReal.continuousAt.comp (hd2 0).continuousAt).inv₀
        (ofReal_ne_zero.2 (hpos 0).ne')
    have c3 : ContinuousAt (fun φ : ℝ => cexp (-(x - 2 * p) * φ)) 0 := by fun_prop
    exact ((c3.mul c1).mul c2).continuousWithinAt
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun φ : ℝ => Real.exp (-(x - 2 * p).re * φ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop 0] with φ hφ
    have hA1 : Real.exp (-4 * φ) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have hA2 := Real.exp_pos (-4 * φ)
    have hu := Real.exp_pos (-2 * φ)
    simp only [hG]
    rw [norm_mul, norm_mul, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos (by linarith), norm_inv,
      norm_real, Real.norm_of_nonneg (hpos φ).le]
    have b1 : (1 - Real.exp (-4 * φ)) ^ (p + 1).re ≤ 1 :=
      Real.rpow_le_one (by linarith) (by linarith) hp1.le
    have b2 : (1 + Real.exp (-2 * φ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have b3 : (-(x - 2 * p) * φ).re = -(x - 2 * p).re * φ := by simp
    rw [b3]
    calc _ ≤ Real.exp (-(x - 2 * p).re * φ) * 1 * 1 := by gcongr
      _ = _ := by ring
  have i3 : IntegrableOn (betaExp (x - 2 * p + 2) (p + 1)) (Ioi 0) :=
    integrableOn_betaExp (by rw [add_re]; simp only [re_ofNat]; linarith) hp1
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hc hd
    ((((hi2.const_mul (2 * p)).sub' (hi1.const_mul x)).const_mul (4 ^ p)).add
      (i3.const_mul (x + 2 * p + 2))) hlim
  rw [h0, sub_zero, integral_add
    (((hi2.const_mul (2 * p)).sub' (hi1.const_mul x)).const_mul (4 ^ p))
    (i3.const_mul (x + 2 * p + 2)), integral_const_mul,
    integral_sub (hi2.const_mul (2 * p)) (hi1.const_mul x), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_betaExp] at key
  rw [hypI, hypI]
  linear_combination (-(4 : ℂ) ^ (-p)) * key - (x * (∫ φ in Ioi (0 : ℝ), hyp p (-2 * p) x φ) -
    2 * p * ∫ φ in Ioi (0 : ℝ), hyp (p + 1) (-2 * p) x φ) * h4'

/-! ### Entry 25 -/

/-- The truncations of the fraction of Entry 25,
`4/(x + (1²-n²)/(2x + (3²-n²)/(2x + (5²-n²)/(2x + ⋯))))`. -/
noncomputable def entryFrac (x n : ℂ) (N : ℕ) : ℂ :=
  4 / tail (fun k => if k = 0 then x else 2 * x) (fun k => (2 * k + 1) ^ 2 - n ^ 2) 0 N

lemma entry_not_summable (t : ℝ) :
    ¬ Summable fun k : ℕ => 1 / √((2 * (k : ℝ) + 1) ^ 2 + t ^ 2) := by
  intro hs
  have h1 : Summable fun k : ℕ => 1 / ((k : ℝ) + (1 + |t|)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hs.mul_left 2)
    have h2 : 0 < √((2 * (k : ℝ) + 1) ^ 2 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h3 : √((2 * (k : ℝ) + 1) ^ 2 + t ^ 2) ≤ 2 * (k + (1 + |t|)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h4 : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith [abs_nonneg t, sq_abs t, mul_nonneg h4 (abs_nonneg t)]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) h2]
    linarith
  have h2 := (Real.summable_one_div_nat_add_rpow (1 + |t|) 1).1 (h1.congr fun n => by
    rw [Real.rpow_one, abs_of_pos (by positivity : 0 < (n : ℝ) + (1 + |t|))])
  exact lt_irrefl _ h2

/-- **Entry 25** of Chapter 12 of Ramanujan's second notebook, equation (19) of the paper,
for `Re x > 0` and `Re n = 0`. -/
theorem entry25 {x n : ℂ} (hx : 0 < x.re) (hn : n.re = 0) :
    Tendsto (entryFrac x n) atTop (𝓝 (Gamma ((x + n + 1) / 4) * Gamma ((x - n + 1) / 4) /
      (Gamma ((x + n + 3) / 4) * Gamma ((x - n + 3) / 4)))) := by
  set p : ℂ := (n - 1) / 2 with hp
  have hpre : p.re = -1 / 2 := by simp [hp, hn]
  have hl : 1 - n = -2 * p := by rw [hp]; ring
  have hlre : (-2 * p).re = 1 := by rw [← hl]; simp [hn]
  have hn2 : n ^ 2 = ((-(n.im ^ 2) : ℝ) : ℂ) := by
    have : n = n.im * I := by apply Complex.ext <;> simp [hn]
    rw [this, mul_pow, I_sq]; simp
  set β : ℕ → ℝ := fun k => (2 * (k : ℝ) + 1) ^ 2 + n.im ^ 2 with hβdef
  have hβ : (fun k : ℕ => ((2 * k + 1) ^ 2 - n ^ 2 : ℂ)) = fun k => (β k : ℂ) := by
    ext k; rw [hn2, hβdef]; push_cast; ring
  set X : ℕ → ℂ := fun k => if k = 0 then x else 2 * x with hX
  have hXre : ∀ k, x.re ≤ (X k).re := by
    intro k
    by_cases h : k = 0
    · simp [hX, h]
    · simp only [hX, h, ite_false, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith
  set J : ℕ → ℂ := fun k => hypI (p + k) (-2 * p) x with hJ
  have hJre : ∀ k : ℕ, (p + k).re = k - 1 / 2 := fun k => by
    rw [add_re, hpre, natCast_re]; ring
  -- the two Beta values
  have hx' : 0 < (x - 2 * p).re := by
    rw [sub_re, show 2 * p = -(-2 * p) by ring, neg_re, hlre]; linarith
  have i1 : IntegrableOn (hyp p (-2 * p) x) (Ioi 0) :=
    integrableOn_hyp hx (by rw [hpre]; norm_num) (by rw [hlre]; norm_num)
      (by rw [hpre, hlre]; norm_num)
  have i2 : IntegrableOn (hyp (p + 1) (-2 * p) x) (Ioi 0) :=
    integrableOn_hyp hx (by rw [add_re, hpre]; norm_num) (by rw [hlre]; norm_num)
      (by rw [add_re, hpre, hlre]; norm_num)
  have v0 := hypI_beta p x
  have v1 := hypI_beta' (by rw [hpre]; norm_num) hx' i1 i2
  have g0 : 0 < (p + 1).re := by rw [add_re, hpre]; norm_num
  have e0 : (x - 2 * p) / 4 = (x - n + 1) / 4 := by rw [hp]; ring
  have e1 : (x - 2 * p + 2) / 4 = (x - n + 3) / 4 := by rw [hp]; ring
  have e2 : (x - n + 1) / 4 + (p + 1) = (x + n + 3) / 4 := by rw [hp]; ring
  have e3 : (x - n + 3) / 4 + (p + 1) = (x + n + 1) / 4 + 1 := by rw [hp]; ring
  have r0 : 0 < ((x - n + 1) / 4).re := by simp [hn]; linarith
  have r1 : 0 < ((x - n + 3) / 4).re := by simp [hn]; linarith
  have r2 : 0 < ((x + n + 1) / 4).re := by simp [hn]; linarith
  have r3 : 0 < ((x + n + 3) / 4).re := by simp [hn]; linarith
  have r4 : (x + n + 1) / 4 ≠ 0 := fun h => by simp [h] at r2
  rw [e0, betaIntegral_eq_Gamma_mul_div _ _ r0 g0, e2] at v0
  rw [e1, betaIntegral_eq_Gamma_mul_div _ _ r1 g0, e3, Gamma_add_one _ r4] at v1
  have r5 : x + n + 1 ≠ 0 := fun h => r4 (by rw [h, zero_div])
  have n0 := Gamma_ne_zero_of_re_pos r0
  have n1 := Gamma_ne_zero_of_re_pos r1
  have n2 := Gamma_ne_zero_of_re_pos r2
  have n3 := Gamma_ne_zero_of_re_pos r3
  have n4 := Gamma_ne_zero_of_re_pos g0
  have h4 : (4 : ℂ) ^ (-p) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hc : X 0 * J 0 + (1 - n) * J 1 = 4 ^ (-p) * (Gamma ((x - n + 3) / 4) * Gamma (p + 1) /
      Gamma ((x + n + 1) / 4)) := by
    have : X 0 * J 0 + (1 - n) * J 1 =
        x * hypI p (-2 * p) x - 2 * p * hypI (p + 1) (-2 * p) x := by
      simp only [hX, hJ, ite_true, Nat.cast_zero, add_zero, Nat.cast_one, hl]; ring
    rw [this, v1, show x + 2 * p + 2 = 4 * ((x + n + 1) / 4) by rw [hp]; ring]
    field_simp
  have key := tendsto_approx_of_rec (β := β) (x := X) (P := fun k => (2 * k + 1 + n : ℂ))
    (Q := fun k => (2 * k + 1 - n : ℂ)) (J := J)
    (fun k => by positivity) (entry_not_summable n.im) hx hXre
    (fun k => by rw [← congr_fun hβ k]; ring) (fun k => ?_) ?_ ?_
  · have h5 : ∀ N, entryFrac x n N = 4 * approx X (fun k => (β k : ℂ)) N := by
      intro N; rw [entryFrac, hβ, approx, mul_one_div]
    refine ((key.const_mul 4).congr fun N => (h5 N).symm).trans (le_of_eq ?_)
    congr 1
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [hc]
    simp only [hJ, Nat.cast_zero, add_zero]
    rw [v0]
    field_simp
  · have h5 := hypI_rec (s := p + 1 + k) (l := -2 * p) (x := x) hx
      (by rw [add_re, add_re, hpre, natCast_re, one_re]; linarith [k.cast_nonneg (α := ℝ)])
      (by rw [hlre]; norm_num)
      (by rw [add_re, add_re, hpre, natCast_re, one_re, hlre]
          linarith [k.cast_nonneg (α := ℝ)])
    have a1 : p + 1 + k - 1 = p + k := by ring
    have a2 : p + 1 + k = p + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    have a3 : p + 1 + k + 1 = p + ((k + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [a1, a3] at h5
    simp only [hX, hJ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    rw [← a2]
    push_cast at h5 ⊢
    have a4 : (2 * k + 1 + n : ℂ) = 2 * (p + 1 + k) := by rw [hp]; ring
    have a5 : (2 * (k + 1) + 1 - n : ℂ) = 2 * (p + 1 + k + -2 * p) := by rw [hp]; ring
    rw [a4, a5]
    linear_combination 2 * h5
  · refine (summable_nat_add_iff 1).1 ?_
    have hw : ∀ k : ℕ, ∏ i ∈ Finset.range k, ‖(2 * i + 1 - n : ℂ)‖ / ‖(2 * i + 1 + n : ℂ)‖ = 1 := by
      intro k
      refine Finset.prod_eq_one fun i _ => ?_
      have b1 : (2 * i + 1 - n : ℂ) = (starRingEnd ℂ) (2 * i + 1 + n) := by
        apply Complex.ext <;> simp [hn]
      have b2 : (2 * i + 1 + n : ℂ) ≠ 0 := fun h => by
        have := congr_arg re h
        simp [hn] at this
        linarith [i.cast_nonneg (α := ℝ)]
      rw [b1, norm_conj, div_self (norm_ne_zero_iff.2 b2)]
    simp_rw [hw]
    refine summable_sq (C := 1) hx (w := fun _ => 1)
      (h := fun k φ => Real.tanh φ ^ ((k : ℝ) + 1 / 2) * Real.cosh φ ^ (-1 : ℝ))
      (fun _ => zero_le_one) (fun k => ?_) (fun k => ?_) ?_ (fun k => ?_)
    · exact integrableOn_exp_tanh_cosh hx (by linarith [k.cast_nonneg (α := ℝ)]) zero_le_one
        (by positivity)
    · refine (integrableOn_exp_tanh_cosh (σ := 2 * k + 1) (m := 2) hx
        (by linarith [k.cast_nonneg (α := ℝ)]) two_pos.le (by positivity)).congr_fun
        (fun φ hφ => ?_) measurableSet_Ioi
      simp only
      rw [mul_pow, ← Real.rpow_mul_natCast (tanh_pos hφ).le,
        ← Real.rpow_mul_natCast (Real.cosh_pos φ).le]
      push_cast
      ring_nf
    · intro N φ hφ
      have ht := tanh_pos hφ
      have ht1 := Real.tanh_lt_one φ
      have hc0 := Real.cosh_pos φ
      have b1 : ∀ k : ℕ, (1 : ℝ) * (Real.tanh φ ^ ((k : ℝ) + 1 / 2) * Real.cosh φ ^ (-1 : ℝ)) ^ 2 =
          Real.tanh φ * ((Real.tanh φ ^ 2) ^ k * (1 - Real.tanh φ ^ 2)) := by
        intro k
        rw [one_mul, mul_pow, ← Real.rpow_mul_natCast ht.le, one_sub_tanh_sq, Real.rpow_neg_one,
          inv_pow, show ((k : ℝ) + 1 / 2) * (2 : ℕ) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        ring
      simp_rw [b1]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have b2 : (∑ k ∈ Finset.range N, (Real.tanh φ ^ 2) ^ k) * (1 - Real.tanh φ ^ 2) =
          1 - (Real.tanh φ ^ 2) ^ N := geom_sum_mul_neg _ _
      rw [b2]
      have b3 : 0 ≤ (Real.tanh φ ^ 2) ^ N := by positivity
      have b4 : (Real.tanh φ ^ 2) ^ N ≤ 1 := pow_le_one₀ (by positivity) (Real.tanh_sq_lt_one φ).le
      nlinarith
    · have b1 := norm_hypI_le (s := p + ((k + 1 : ℕ) : ℂ)) (l := -2 * p) (x := x)
      rw [hJre, hlre] at b1
      refine b1.trans (le_of_eq ?_)
      congr 1
      ext φ
      push_cast
      ring_nf
  · simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [hc]
    positivity

end NAKFractions
