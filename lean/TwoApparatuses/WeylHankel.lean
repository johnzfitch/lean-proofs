/-
"Two Apparatuses", Section 6.3: the Weyl-Hankel operator `𝒲` on the Mellin-Schwartz functions.

For a function `f` that is smooth and decays with its derivatives, `𝒲f` is continuous and at most a
constant times `(1+y)^{-2}`: with `D = d/dt t d/dt` one has `D J₀(4π√(ty)) = -4π²y J₀(4π√(ty))`, and
two integrations by parts give `(4π²y)² 𝒲f = 𝒲(D²f)`. The constant depends only on the bounds for
`f`, so `𝒲` passes to dominated limits. Proposition 6.4, `𝒲² = id`, then follows from the case of
the exponentials (Lemma 6.9).
-/
import TwoApparatuses.Bessel
import TwoApparatuses.TestFunctions

namespace TwoApparatuses

open Complex MeasureTheory Set Filter Topology SchwartzMap
open scoped Real

/-! ### The weight `(1+t)^{-2}` -/

lemma integrableOn_wt : IntegrableOn (fun t : ℝ => 1 / (1 + t) ^ 2) (Ioi 0) := by
  have h := integrableOn_add_rpow_Ioi_of_lt (a := -2) (c := 0) (m := 1) (by norm_num) (by norm_num)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht : 0 < t := ht
  simp only
  rw [Real.rpow_neg (by linarith), Real.rpow_two, add_comm, one_div]

/-- The integral of the weight. Its value `1` is not needed. -/
noncomputable def wtInt : ℝ := ∫ t in Ioi (0 : ℝ), 1 / (1 + t) ^ 2

lemma wtInt_nonneg : 0 ≤ wtInt :=
  setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity

lemma div_pow_le_wt {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) {n : ℕ} (hn : 2 ≤ n) :
    C / (1 + t) ^ n ≤ C * (1 / (1 + t) ^ 2) := by
  rw [mul_one_div]
  have : (1 + t) ^ 2 ≤ (1 + t) ^ n := pow_le_pow_right₀ (by linarith) hn
  gcongr

lemma integrableOn_of_wt {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {C : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (h : ∀ t, 0 < t → ‖g t‖ ≤ C * (1 / (1 + t) ^ 2)) : IntegrableOn g (Ioi 0) :=
  (integrableOn_wt.const_mul C).mono' hg
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => h t ht))

lemma norm_integral_le_wt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {C : ℝ}
    (h : ∀ t, 0 < t → ‖g t‖ ≤ C * (1 / (1 + t) ^ 2)) :
    ‖∫ t in Ioi (0 : ℝ), g t‖ ≤ C * wtInt := by
  rw [wtInt, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (integrableOn_wt.const_mul C)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => h t ht))

/-! ### Integration by parts -/

lemma abs_mul_besOne_le {a : ℝ} (ha : 0 ≤ a) : |a * besOne a| ≤ 1 + a := by
  have h1 := bes_sq_add_le ha
  have h2 := sq_nonneg (bes a)
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  nlinarith

/-- With `D = d/dt t d/dt`, `∫ (Df) J₀(4π√(ty)) dt = -b ∫ f J₀(4π√(ty)) dt`, `b = 4π²y`. -/
lemma bessel_ibp {f f1 f2 : ℝ → ℂ} {C b : ℝ} (hb : 0 ≤ b) (h1 : ∀ t, HasDerivAt f (f1 t) t)
    (h2 : ∀ t, HasDerivAt f1 (f2 t) t) (c2 : Continuous f2)
    (b0 : ∀ t, 0 ≤ t → ‖f t‖ ≤ C / (1 + t) ^ 4) (b1 : ∀ t, 0 ≤ t → ‖f1 t‖ ≤ C / (1 + t) ^ 4)
    (b2 : ∀ t, 0 ≤ t → ‖f2 t‖ ≤ C / (1 + t) ^ 4) :
    ∫ t in Ioi (0 : ℝ), (f1 t + t * f2 t) * bes (b * t) =
      -b * ∫ t in Ioi (0 : ℝ), f t * bes (b * t) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (b0 0 le_rfl)
  have c0 : Continuous f := continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  have c1 : Continuous f1 := continuous_iff_continuousAt.2 fun t => (h2 t).continuousAt
  have cB : Continuous fun t : ℝ => (bes (b * t) : ℂ) :=
    continuous_ofReal.comp (continuous_bes.comp (by fun_prop))
  have hB : ∀ t : ℝ, 0 ≤ t → ‖(bes (b * t) : ℂ)‖ ≤ 1 := fun t ht => by
    rw [norm_real]; exact abs_bes_le (mul_nonneg hb ht)
  have ht4 : ∀ t : ℝ, 0 ≤ t → t * (C / (1 + t) ^ 4) ≤ C / (1 + t) ^ 3 := fun t ht => by
    have h3 : t ≤ 1 + t := by linarith
    calc t * (C / (1 + t) ^ 4) ≤ (1 + t) * (C / (1 + t) ^ 4) := by gcongr
      _ = C / (1 + t) ^ 3 := by field_simp
  have b3 : ∀ t : ℝ, 0 ≤ t → ‖f1 t + t * f2 t‖ ≤ 2 * C / (1 + t) ^ 3 := by
    intro t ht
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht]
    have h4 : C / (1 + t) ^ 4 ≤ C / (1 + t) ^ 3 := by
      have : (1 + t) ^ 3 ≤ (1 + t) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      gcongr
    calc _ ≤ C / (1 + t) ^ 3 + C / (1 + t) ^ 3 :=
          add_le_add ((b1 t ht).trans h4)
            ((mul_le_mul_of_nonneg_left (b2 t ht) ht).trans (ht4 t ht))
      _ = _ := by ring
  have i1 : IntegrableOn (fun t : ℝ => (f1 t + t * f2 t) * bes (b * t)) (Ioi 0) := by
    refine integrableOn_of_wt (C := 2 * C) (by fun_prop) fun t ht => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hB t ht.le)).trans ((b3 t ht.le).trans ?_)
    exact div_pow_le_wt (by positivity) ht.le (by norm_num)
  have i2 : IntegrableOn (fun t : ℝ => f t * bes (b * t)) (Ioi 0) := by
    refine integrableOn_of_wt (C := C) (by fun_prop) fun t ht => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hB t ht.le)).trans ((b0 t ht.le).trans ?_)
    exact div_pow_le_wt hC ht.le (by norm_num)
  set u : ℝ → ℂ := fun t => t * f1 t * bes (b * t) +
    f t * ((b * t * besOne (b * t) : ℝ) : ℂ) with hu
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt u
      ((f1 t + t * f2 t) * bes (b * t) + b * (f t * bes (b * t))) t := by
    intro t _
    have hl : HasDerivAt (fun t : ℝ => b * t) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    have d1 := ((hasDerivAt_bes (b * t)).comp t hl).ofReal_comp
    have d2 := ((hasDerivAt_mul_besOne (b * t)).comp t hl).ofReal_comp
    have d3 := (((hasDerivAt_id t).ofReal_comp.mul (h2 t)).mul d1).add ((h1 t).mul d2)
    refine d3.congr_deriv ?_
    simp only [id, Function.comp_apply, Pi.mul_apply]
    push_cast
    ring
  have hlim : Tendsto u atTop (𝓝 0) := by
    have h3 : Tendsto (fun t : ℝ => C * (2 + b) * (1 + t)⁻¹) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
      simpa using this.const_mul (C * (2 + b))
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_real t, Real.norm_of_nonneg ht, norm_real (_ * _),
      Real.norm_eq_abs]
    have hbt : 0 ≤ b * t := mul_nonneg hb ht
    have h4 : (1 + t) ^ 1 ≤ (1 + t) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h5 : t * ‖f1 t‖ * ‖(bes (b * t) : ℂ)‖ ≤ C * (1 + t)⁻¹ := by
      refine (mul_le_of_le_one_right (by positivity) (hB t ht)).trans ?_
      refine ((mul_le_mul_of_nonneg_left (b1 t ht) ht).trans (ht4 t ht)).trans ?_
      rw [← div_eq_mul_inv]
      rw [pow_one] at h4
      gcongr
    have h6 : ‖f t‖ * |b * t * besOne (b * t)| ≤ C * (1 + b) * (1 + t)⁻¹ := by
      calc ‖f t‖ * |b * t * besOne (b * t)| ≤ C / (1 + t) ^ 4 * ((1 + b) * (1 + t)) := by
            refine mul_le_mul (b0 t ht) ((abs_mul_besOne_le hbt).trans (by nlinarith))
              (abs_nonneg _) (by positivity)
        _ = C * (1 + b) / (1 + t) ^ 3 := by field_simp
        _ ≤ C * (1 + b) / (1 + t) := by
            rw [pow_one] at h4
            gcongr
        _ = _ := by rw [div_eq_mul_inv]
    calc _ ≤ C * (1 + t)⁻¹ + C * (1 + b) * (1 + t)⁻¹ := add_le_add h5 h6
      _ = _ := by ring
  have h7 := integral_Ioi_of_hasDerivAt_of_tendsto' hd (i1.add (i2.const_mul b)) hlim
  have h8 : u 0 = 0 := by simp [hu]
  rw [integral_add i1 (i2.const_mul b), integral_const_mul, h8, sub_zero] at h7
  linear_combination h7

/-! ### Bounds for `𝒲f` -/

lemma DecayBound.hasDerivAt {C : ℝ} {f : ℝ → ℂ} (h : DecayBound C f) {j : ℕ} (hj : j < 4)
    (t : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t := by
  have h1 : Differentiable ℝ (iteratedDeriv j f) :=
    h.smooth.differentiable_iteratedDeriv j (by exact_mod_cast hj)
  have h2 := (h1 t).hasDerivAt
  rwa [← iteratedDeriv_succ] at h2

lemma DecayBound.continuous {C : ℝ} {f : ℝ → ℂ} (h : DecayBound C f) {j : ℕ} (hj : j ≤ 4) :
    Continuous (iteratedDeriv j f) :=
  h.smooth.continuous_iteratedDeriv j (by exact_mod_cast hj)

lemma DecayBound.cont {C : ℝ} {f : ℝ → ℂ} (h : DecayBound C f) : Continuous f :=
  h.smooth.continuous

lemma DecayBound.norm_le_wt {C : ℝ} {f : ℝ → ℂ} (h : DecayBound C f) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t‖ ≤ C * (1 / (1 + t) ^ 2) :=
  (h.norm_le ht).trans (div_pow_le_wt h.nonneg ht (by norm_num))

lemma DecayBound.integrableOn {C : ℝ} {f : ℝ → ℂ} (h : DecayBound C f) :
    IntegrableOn f (Ioi 0) :=
  integrableOn_of_wt h.cont.aestronglyMeasurable fun _ ht => h.norm_le_wt ht.le

lemma continuous_J0 : Continuous J0 := by
  rw [funext J0_eq]; exact continuous_bes.comp (by fun_prop)

lemma norm_mul_J0_le (z : ℂ) (x : ℝ) : ‖z * (J0 x : ℂ)‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_J0_le x)

/-- `𝒲f` is continuous for integrable `f`. -/
lemma continuous_weylHankel {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) :
    Continuous (weylHankel f) := by
  refine continuous_const.mul (continuous_of_dominated (bound := fun t => ‖f t‖) (fun y => ?_)
    (fun y => .of_forall fun t => norm_mul_J0_le _ _) hf.norm (.of_forall fun t => ?_))
  · exact hf.aestronglyMeasurable.mul
      ((continuous_ofReal.comp (continuous_J0.comp (by fun_prop))).aestronglyMeasurable)
  · exact continuous_const.mul (continuous_ofReal.comp (continuous_J0.comp (by fun_prop)))

lemma norm_two_pi : ‖(2 * π : ℂ)‖ = 2 * π := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]

/-- The constant in the bound for `𝒲f`. -/
noncomputable def wConst : ℝ := 128 * π * wtInt

lemma wConst_nonneg : 0 ≤ wConst :=
  mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) wtInt_nonneg

/-- **The decay of `𝒲f`**: `|𝒲f(y)| ≤ K C (1+y)^{-2}` if the derivatives of `f` of order at most `4`
are bounded by `C (1+t)^{-6}`. -/
theorem norm_weylHankel_le {C : ℝ} {f : ℝ → ℂ} (h : DecayBound C f) {y : ℝ} (hy : 0 ≤ y) :
    ‖weylHankel f y‖ ≤ wConst * C / (1 + y) ^ 2 := by
  have hC := h.nonneg
  have hπ := Real.pi_pos
  have hJ := wtInt_nonneg
  -- the bound without decay
  have hA : ‖weylHankel f y‖ ≤ 2 * π * (C * wtInt) := by
    rw [weylHankel, norm_mul, norm_two_pi]
    gcongr
    exact norm_integral_le_wt fun t ht => (norm_mul_J0_le _ _).trans (h.norm_le_wt ht.le)
  rcases le_total y 1 with hy1 | hy1
  · refine hA.trans ?_
    rw [le_div_iff₀ (by positivity), wConst]
    have h1 : (1 + y) ^ 2 ≤ 4 := by nlinarith
    calc 2 * π * (C * wtInt) * (1 + y) ^ 2 ≤ 2 * π * (C * wtInt) * 4 := by gcongr
      _ ≤ 128 * π * wtInt * C := by
          have : 0 ≤ π * wtInt * C := by positivity
          nlinarith
  -- two integrations by parts
  set b : ℝ := 4 * π ^ 2 * y with hb
  have hb1 : y ≤ b := by
    have h3 : 1 ≤ 4 * π ^ 2 := by nlinarith [Real.two_le_pi]
    exact le_mul_of_one_le_left hy h3
  have hb0 : 0 ≤ b := hy.trans hb1
  set f0 := iteratedDeriv 0 f with hf0
  set f1 := iteratedDeriv 1 f with hf1
  set f2 := iteratedDeriv 2 f with hf2
  set f3 := iteratedDeriv 3 f with hf3
  set f4 := iteratedDeriv 4 f with hf4
  have d0 : ∀ t, HasDerivAt f0 (f1 t) t := h.hasDerivAt (by norm_num)
  have d1 : ∀ t, HasDerivAt f1 (f2 t) t := h.hasDerivAt (by norm_num)
  have d2 : ∀ t, HasDerivAt f2 (f3 t) t := h.hasDerivAt (by norm_num)
  have d3 : ∀ t, HasDerivAt f3 (f4 t) t := h.hasDerivAt (by norm_num)
  have c0 : Continuous f0 := h.continuous (by norm_num)
  have c1 : Continuous f1 := h.continuous (by norm_num)
  have c2 : Continuous f2 := h.continuous (by norm_num)
  have c3 : Continuous f3 := h.continuous (by norm_num)
  have c4 : Continuous f4 := h.continuous le_rfl
  have weak : ∀ t : ℝ, 0 ≤ t → C / (1 + t) ^ 6 ≤ C / (1 + t) ^ 4 := fun t ht => by
    have : (1 + t) ^ 4 ≤ (1 + t) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    gcongr
  have weak' : ∀ t : ℝ, 0 ≤ t → t * (C / (1 + t) ^ 6) ≤ C / (1 + t) ^ 4 := fun t ht => by
    calc t * (C / (1 + t) ^ 6) ≤ (1 + t) * (C / (1 + t) ^ 6) := by gcongr; linarith
      _ = C / (1 + t) ^ 5 := by field_simp
      _ ≤ _ := by
        have : (1 + t) ^ 4 ≤ (1 + t) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
        gcongr
  have b0 : ∀ t, 0 ≤ t → ‖f0 t‖ ≤ C / (1 + t) ^ 6 := h.bound 0 (by norm_num)
  have b1 : ∀ t, 0 ≤ t → ‖f1 t‖ ≤ C / (1 + t) ^ 6 := h.bound 1 (by norm_num)
  have b2 : ∀ t, 0 ≤ t → ‖f2 t‖ ≤ C / (1 + t) ^ 6 := h.bound 2 (by norm_num)
  have b3 : ∀ t, 0 ≤ t → ‖f3 t‖ ≤ C / (1 + t) ^ 6 := h.bound 3 (by norm_num)
  have b4 : ∀ t, 0 ≤ t → ‖f4 t‖ ≤ C / (1 + t) ^ 6 := h.bound 4 le_rfl
  have I1 := bessel_ibp hb0 d0 d1 c2 (fun t ht => (b0 t ht).trans (weak t ht))
    (fun t ht => (b1 t ht).trans (weak t ht)) (fun t ht => (b2 t ht).trans (weak t ht))
  set g0 : ℝ → ℂ := fun t => f1 t + t * f2 t with hg0
  set g1 : ℝ → ℂ := fun t => 2 * f2 t + t * f3 t with hg1
  set g2 : ℝ → ℂ := fun t => 3 * f3 t + t * f4 t with hg2
  have ho : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t => (hasDerivAt_id t).ofReal_comp
  have e0 : ∀ t, HasDerivAt g0 (g1 t) t := fun t => by
    refine ((d1 t).add ((ho t).mul (d2 t))).congr_deriv ?_
    simp only [hg1]; ring
  have e1 : ∀ t, HasDerivAt g1 (g2 t) t := fun t => by
    refine (((d2 t).const_mul 2).add ((ho t).mul (d3 t))).congr_deriv ?_
    simp only [hg2]; ring
  have two : ∀ (k : ℝ) (u v : ℝ → ℂ), 0 ≤ k → k ≤ 3 → (∀ t, 0 ≤ t → ‖u t‖ ≤ C / (1 + t) ^ 6) →
      (∀ t, 0 ≤ t → ‖v t‖ ≤ C / (1 + t) ^ 6) → ∀ t, 0 ≤ t →
      ‖(k : ℂ) * u t + t * v t‖ ≤ 4 * C / (1 + t) ^ 4 := by
    intro k u v hk0 hk hu hv t ht
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hk0, Real.norm_of_nonneg ht]
    have p1 : k * ‖u t‖ ≤ 3 * (C / (1 + t) ^ 4) :=
      mul_le_mul hk ((hu t ht).trans (weak t ht)) (norm_nonneg _) (by norm_num)
    have p2 : t * ‖v t‖ ≤ C / (1 + t) ^ 4 :=
      (mul_le_mul_of_nonneg_left (hv t ht) ht).trans (weak' t ht)
    calc _ ≤ 3 * (C / (1 + t) ^ 4) + C / (1 + t) ^ 4 := add_le_add p1 p2
      _ = _ := by ring
  have B0 : ∀ t, 0 ≤ t → ‖g0 t‖ ≤ 4 * C / (1 + t) ^ 4 := fun t ht => by
    simpa [hg0] using two 1 f1 f2 zero_le_one (by norm_num) b1 b2 t ht
  have B1 : ∀ t, 0 ≤ t → ‖g1 t‖ ≤ 4 * C / (1 + t) ^ 4 := fun t ht => by
    simpa [hg1] using two 2 f2 f3 zero_le_two (by norm_num) b2 b3 t ht
  have B2 : ∀ t, 0 ≤ t → ‖g2 t‖ ≤ 4 * C / (1 + t) ^ 4 := fun t ht => by
    simpa [hg2] using two 3 f3 f4 (by norm_num) le_rfl b3 b4 t ht
  have I2 := bessel_ibp hb0 e0 e1 (by fun_prop) B0 B1 B2
  have hW : (b : ℂ) ^ 2 * weylHankel f y =
      2 * π * ∫ t in Ioi (0 : ℝ), (g1 t + t * g2 t) * bes (b * t) := by
    rw [weylHankel_eq hy, ← hb, I2, I1]
    have : f0 = f := iteratedDeriv_zero
    rw [this]
    ring
  have hN : ‖∫ t in Ioi (0 : ℝ), (g1 t + t * g2 t) * bes (b * t)‖ ≤ 8 * C * wtInt := by
    refine norm_integral_le_wt fun t ht => ?_
    have hB : ‖(bes (b * t) : ℂ)‖ ≤ 1 := by
      rw [norm_real]; exact abs_bes_le (mul_nonneg hb0 ht.le)
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hB).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    have p1 : 4 * C / (1 + t) ^ 4 ≤ 4 * C * (1 / (1 + t) ^ 2) :=
      div_pow_le_wt (by positivity) ht.le (by norm_num)
    have p2 : t * ‖g2 t‖ ≤ 4 * C * (1 / (1 + t) ^ 2) := by
      calc t * ‖g2 t‖ ≤ (1 + t) * (4 * C / (1 + t) ^ 4) :=
            mul_le_mul (by linarith) (B2 t ht.le) (norm_nonneg _) (by linarith)
        _ = 4 * C / (1 + t) ^ 3 := by field_simp
        _ ≤ _ := div_pow_le_wt (by positivity) ht.le (by norm_num)
    linarith [B1 t ht.le]
  have hfin : b ^ 2 * ‖weylHankel f y‖ ≤ 2 * π * (8 * C * wtInt) := by
    have h1 := congrArg norm hW
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hb0, norm_mul, norm_two_pi] at h1
    rw [h1]
    gcongr
  rw [le_div_iff₀ (by positivity), wConst]
  have h2 : (1 + y) ^ 2 ≤ 4 * b ^ 2 := by nlinarith
  calc ‖weylHankel f y‖ * (1 + y) ^ 2 ≤ ‖weylHankel f y‖ * (4 * b ^ 2) := by gcongr
    _ = 4 * (b ^ 2 * ‖weylHankel f y‖) := by ring
    _ ≤ 4 * (2 * π * (8 * C * wtInt)) := by gcongr
    _ ≤ _ := by
        have : 0 ≤ π * wtInt * C := by positivity
        nlinarith

/-- `𝒲` passes to dominated limits. -/
theorem tendsto_weylHankel {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {C : ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)))
    (hb : ∀ n, ∀ t, 0 < t → ‖F n t‖ ≤ C * (1 / (1 + t) ^ 2))
    (hlim : ∀ t, 0 < t → Tendsto (fun n => F n t) atTop (𝓝 (f t))) (y : ℝ) :
    Tendsto (fun n => weylHankel (F n) y) atTop (𝓝 (weylHankel f y)) := by
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_of_dominated_convergence (fun t => C * (1 / (1 + t) ^ 2)) (fun n => ?_)
    (integrableOn_wt.const_mul C) (fun n => ?_) ?_
  · exact (hF n).mul
      ((continuous_ofReal.comp (continuous_J0.comp (by fun_prop))).aestronglyMeasurable)
  · exact (ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun t ht => (norm_mul_J0_le _ _).trans (hb n t ht))
  · exact (ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun t ht => (hlim t ht).mul_const _)

lemma DomLimit.tendsto_weylHankel {C : ℝ} {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} (h : DomLimit C F f)
    (y : ℝ) : Tendsto (fun n => weylHankel (F n) y) atTop (𝓝 (weylHankel f y)) :=
  TwoApparatuses.tendsto_weylHankel (fun n => (h.bound n).cont.aestronglyMeasurable)
    (fun n _ ht => (h.bound n).norm_le_wt ht.le) (fun t ht => h.tendsto t ht.le) y

lemma weylHankel_congr {f g : ℝ → ℂ} (h : ∀ t, 0 < t → f t = g t) (y : ℝ) :
    weylHankel f y = weylHankel g y := by
  rw [weylHankel, weylHankel]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [h t ht]

/-! ### Sums of exponentials -/

lemma integrableOn_exp {l : ℂ} (hl : 0 < l.re) :
    IntegrableOn (fun t : ℝ => exp (-l * t)) (Ioi 0) := by
  have h : (-l).re < 0 := by simpa using hl
  exact integrableOn_exp_mul_complex_Ioi h 0

/-- Lemma 6.9 for a finite sum of exponentials. -/
lemma weylHankel_sum (s : Finset ℕ) (c l : ℕ → ℂ) (hl : ∀ j ∈ s, 0 < (l j).re) {y : ℝ}
    (hy : 0 ≤ y) : weylHankel (fun t => ∑ j ∈ s, c j * exp (-l j * t)) y =
      ∑ j ∈ s, c j * (2 * π / l j * exp (-4 * π ^ 2 * y / l j)) := by
  have h1 : ∀ j ∈ s, Integrable (fun t : ℝ => c j * exp (-l j * t) * J0 (4 * π * √(t * y)))
      (volume.restrict (Ioi 0)) := by
    intro j hj
    have h2 := (integrableOn_exp (hl j hj)).const_mul (c j)
    refine h2.norm.mono' (h2.aestronglyMeasurable.mul
      ((continuous_ofReal.comp (continuous_J0.comp (by fun_prop))).aestronglyMeasurable))
      (.of_forall fun t => norm_mul_J0_le _ _)
  rw [weylHankel]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← weylHankel_exp (hl j hj) hy, weylHankel, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  congr 1
  funext t
  ring

/-! ### Proposition 6.4 -/

/-- The involution on finite sums of exponentials. -/
lemma involution_sum (s : Finset ℕ) (c : ℕ → ℂ) (hs : ∀ j ∈ s, 0 < j) {y : ℝ} (hy : 0 ≤ y) :
    weylHankel (weylHankel fun t => ∑ j ∈ s, c j * exp (-(j : ℂ) * t)) y =
      ∑ j ∈ s, c j * exp (-(j : ℂ) * y) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hj0 : ∀ j ∈ s, (j : ℂ) ≠ 0 := fun j hj => by exact_mod_cast (hs j hj).ne'
  have h1 : ∀ t : ℝ, 0 < t → weylHankel (fun t => ∑ j ∈ s, c j * exp (-(j : ℂ) * t)) t =
      ∑ j ∈ s, (c j * (2 * π / j)) * exp (-(4 * π ^ 2 / j : ℂ) * t) := by
    intro t ht
    rw [weylHankel_sum s c (fun j => j) (fun j hj => by simpa using hs j hj) ht.le]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : -4 * (π : ℂ) ^ 2 * t / j = -(4 * π ^ 2 / j) * t := by ring
    rw [e, mul_assoc]
  rw [weylHankel_congr h1 y, weylHankel_sum s _ (fun j => 4 * π ^ 2 / j) _ hy]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have := hj0 j hj
    have e1 : -4 * (π : ℂ) ^ 2 * y / (4 * π ^ 2 / j) = -(j : ℂ) * y := by field_simp
    have e2 : c j * (2 * π / j) * (2 * π / (4 * π ^ 2 / j)) = c j := by field_simp; ring
    rw [e1, ← mul_assoc, e2]
  · intro j hj
    have h2 : (4 * (π : ℂ) ^ 2 / j) = ((4 * π ^ 2 / j : ℝ) : ℂ) := by push_cast; ring
    have h3 : (0 : ℝ) < j := by exact_mod_cast hs j hj
    rw [h2, ofReal_re]
    positivity

/-- **Proposition 6.4** (Involution) for Schwartz functions: `𝒲𝒲φ = φ` on `[0,∞)`. -/
theorem weylHankel_involution_schwartz (φ : 𝓢(ℝ, ℂ)) : ∀ y : ℝ, 0 ≤ y →
    weylHankel (weylHankel φ) y = φ y := by
  refine schwartz_induction (P := fun f => ∀ y : ℝ, 0 ≤ y → weylHankel (weylHankel f) y = f y)
    (fun s c hs y hy => involution_sum s c hs hy) (fun F f C h hF y hy => ?_) φ
  have h1 : Tendsto (fun n => weylHankel (weylHankel (F n)) y) atTop
      (𝓝 (weylHankel (weylHankel f) y)) := by
    refine tendsto_weylHankel (C := wConst * C) (fun n => ?_) (fun n t ht => ?_)
      (fun t _ => h.tendsto_weylHankel t) y
    · exact (continuous_weylHankel (h.bound n).integrableOn).aestronglyMeasurable
    · rw [mul_one_div]
      exact norm_weylHankel_le (h.bound n) ht.le
  exact tendsto_nhds_unique (h1.congr fun n => hF n y hy) (h.tendsto y hy)

/-- **Proposition 6.4** (Involution). For a Mellin-Schwartz function `f` on `(0,∞)` the function
`𝒲f` is continuous and `O((1+y)^{-2})`, so that `𝒲(𝒲f)` is defined by an absolutely convergent
integral, and `𝒲(𝒲f) = f` on `(0,∞)`. -/
theorem weylHankel_involution {f : ℝ → ℂ} (hf : IsMellinSchwartz f) :
    Continuous (weylHankel f) ∧ (∃ K : ℝ, ∀ y, 0 ≤ y → ‖weylHankel f y‖ ≤ K / (1 + y) ^ 2) ∧
      ∀ y, 0 < y → weylHankel (weylHankel f) y = f y := by
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨C, hC⟩ := exists_decayBound φ
  have hd : DecayBound C φ := ⟨φ.smooth 4, hC⟩
  have h1 : weylHankel f = weylHankel φ := funext fun y => weylHankel_congr hφ y
  refine ⟨h1 ▸ continuous_weylHankel hd.integrableOn, ⟨wConst * C, fun y hy => ?_⟩,
    fun y hy => ?_⟩
  · rw [h1]; exact norm_weylHankel_le hd hy
  · rw [h1, weylHankel_involution_schwartz φ y hy.le, hφ y hy]

end TwoApparatuses
