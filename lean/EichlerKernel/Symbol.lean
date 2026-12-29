/-
The symbol of the Eichler kernel: the Fourier transform of `(2 cosh(u/2))^{-k}` is
`|Γ(k/2 + iξ)|² / Γ(k)`, a positive, even function that is strictly decreasing in `|ξ|`.

This is the computation in "Shadow Tokens: proofs", Proposition 7.3 and Lemma 7.5, and "Shadow KV",
Theorem A.6. The integral is the beta integral after the substitution
`x = e^u / (1 + e^u)`. The monotonicity is proved from Euler's product (`Complex.GammaSeq`) instead
of the series for the digamma function: every factor `1/|x + j + iξ|` decreases in `|ξ|`.
-/
import EichlerKernel.Kernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace EichlerKernel

open MeasureTheory Filter Topology Function Complex

/-- The symbol `σ̂(ξ) = |Γ(k/2 + iξ)|² / Γ(k)`. -/
noncomputable def symb (k ξ : ℝ) : ℝ := ‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k

/-- The kernel as a function of the difference `u = t - s`. -/
noncomputable def ptFun (k u : ℝ) : ℝ := (2 * Real.cosh (u / 2)) ^ (-k)

lemma ptKer_eq_ptFun (k t s : ℝ) : ptKer k t s = ptFun k (t - s) := rfl

lemma ptFun_pos (k u : ℝ) : 0 < ptFun k u := Real.rpow_pos_of_pos (two_cosh_pos _) _

lemma continuous_ptFun (k : ℝ) : Continuous (ptFun k) :=
  (by fun_prop : Continuous fun u : ℝ => 2 * Real.cosh (u / 2)).rpow_const
    fun _ => Or.inl (two_cosh_pos _).ne'

lemma ptFun_neg (k u : ℝ) : ptFun k (-u) = ptFun k u := by
  rw [ptFun, ptFun, neg_div, Real.cosh_neg]

/-! ### The integral -/

lemma log_sigmoid (t : ℝ) :
    Real.log (Real.sigmoid t) = t / 2 - Real.log (2 * Real.cosh (t / 2)) := by
  have h : Real.sigmoid t = Real.exp (t / 2) / (2 * Real.cosh (t / 2)) := by
    have h1 : 2 * Real.cosh (t / 2) = Real.exp (t / 2) * (1 + Real.exp (-t)) := by
      rw [Real.cosh_eq, mul_add, ← Real.exp_add]; ring_nf
    rw [h1, Real.sigmoid_def]
    have := Real.exp_pos (t / 2)
    field_simp
  rw [h, Real.log_div (Real.exp_pos _).ne' (two_cosh_pos _).ne', Real.log_exp]

/-- The substitution `x = e^t / (1 + e^t)` in the integrand of the beta function. -/
lemma sigmoid_cpow (k ξ t : ℝ) :
    (Real.sigmoid t : ℂ) ^ (k / 2 - ξ * I : ℂ) * (1 - Real.sigmoid t : ℂ) ^ (k / 2 + ξ * I : ℂ) =
      (ptFun k t : ℂ) * exp (-(ξ * t) * I) := by
  have h1 : (1 - Real.sigmoid t : ℂ) = (Real.sigmoid (-t) : ℂ) := by
    rw [Real.sigmoid_neg]; push_cast; ring
  have hc := two_cosh_pos (t / 2)
  rw [h1, cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.sigmoid_pos t).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.sigmoid_pos (-t)).ne'),
    ← ofReal_log (Real.sigmoid_pos t).le, ← ofReal_log (Real.sigmoid_pos (-t)).le,
    log_sigmoid, log_sigmoid, neg_div, Real.cosh_neg, ptFun, Real.rpow_def_of_pos hc,
    ofReal_exp, ← exp_add, ← exp_add]
  congr 1
  push_cast
  ring

/-- The beta integral on the whole line. -/
theorem integral_ptFun_exp_eq_beta (k ξ : ℝ) :
    ∫ t : ℝ, (ptFun k t : ℂ) * exp (-(ξ * t) * I) =
      betaIntegral (k / 2 - ξ * I) (k / 2 + ξ * I) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt) Real.sigmoid_injective.injOn
    (fun x : ℝ => (x : ℂ) ^ (k / 2 - ξ * I - 1 : ℂ) * (1 - x : ℂ) ^ (k / 2 + ξ * I - 1 : ℂ))
  rw [Set.image_univ, Real.range_sigmoid, setIntegral_univ] at h
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h0 := Real.sigmoid_pos t
  have h1 : 0 < 1 - Real.sigmoid t := sub_pos.2 (Real.sigmoid_lt_one t)
  have h2 : (1 - Real.sigmoid t : ℂ) ≠ 0 := by
    have := ofReal_ne_zero.2 h1.ne'; push_cast at this; exact this
  simp only
  rw [abs_of_pos (mul_pos h0 h1), cpow_sub _ _ (ofReal_ne_zero.2 h0.ne'), cpow_sub _ _ h2,
    cpow_one, cpow_one, ← sigmoid_cpow, real_smul]
  have := ofReal_ne_zero.2 h0.ne'
  push_cast
  field_simp

/-- **The symbol** ("Shadow Tokens: proofs", Proposition 7.3):
`∫ (2cosh(u/2))^{-k} e^{-iξu} du = |Γ(k/2 + iξ)|² / Γ(k)` for `k > 0`. -/
theorem integral_ptFun_exp {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    ∫ u : ℝ, (ptFun k u : ℂ) * exp (-(ξ * u) * I) = (symb k ξ : ℂ) := by
  have hre : ∀ s : ℝ, 0 < (k / 2 + s * I : ℂ).re := by
    intro s
    have : (k / 2 + s * I : ℂ).re = k / 2 := by simp
    rw [this]; positivity
  have e : (k / 2 - ξ * I : ℂ) = k / 2 + (-ξ : ℝ) * I := by push_cast; ring
  have h := Gamma_mul_Gamma_eq_betaIntegral (hre (-ξ)) (hre ξ)
  rw [show (k / 2 + (-ξ : ℝ) * I + (k / 2 + ξ * I) : ℂ) = (k : ℂ) by push_cast; ring,
    ← e, ← integral_ptFun_exp_eq_beta] at h
  have hG : (Real.Gamma k : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hk).ne'
  have hconj : Gamma (k / 2 - ξ * I) = (starRingEnd ℂ) (Gamma (k / 2 + ξ * I)) := by
    rw [← Gamma_conj]
    congr 1
    simp [map_ofNat]
    ring
  rw [hconj, mul_comm ((starRingEnd ℂ) _), mul_conj, Gamma_ofReal] at h
  rw [symb, ← normSq_eq_norm_sq, ofReal_div, eq_div_iff hG, h]
  ring

/-! ### Integrability -/

lemma exp_abs_le (u : ℝ) : Real.exp (|u| / 2) ≤ 2 * Real.cosh (u / 2) := by
  rw [Real.cosh_eq]
  rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · have := Real.exp_pos (-(u / 2)); linarith
  · have := Real.exp_pos (u / 2)
    rw [neg_div]; linarith

/-- The kernel is bounded by `e^{-k|u|/2}`. -/
lemma ptFun_le_exp {k : ℝ} (hk : 0 ≤ k) (u : ℝ) : ptFun k u ≤ Real.exp (-(k / 2) * |u|) := by
  have h := Real.rpow_le_rpow_of_nonpos (Real.exp_pos (|u| / 2)) (exp_abs_le u) (neg_nonpos.2 hk)
  rw [← Real.exp_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 1; ring

/-- The kernel is integrable on the line. -/
lemma integrable_ptFun {k : ℝ} (hk : 0 < k) : Integrable (ptFun k) := by
  have h1 : ∀ c, IntegrableOn (ptFun k) (Set.Ioi c) := by
    intro c
    refine (integrableOn_exp_mul_Ioi (a := -(k / 2)) (by linarith) c).mono'
      (continuous_ptFun k).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (ptFun_pos k u).le]
    refine (ptFun_le_exp hk.le u).trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left (le_abs_self u) (by positivity : 0 ≤ k / 2)
    linarith
  have h2 : IntegrableOn (ptFun k) (Set.Iic 0) := by
    have h3 := ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 (h1 0)).comp_neg
    rw [Set.neg_Ici, neg_zero] at h3
    exact h3.congr_fun (fun u _ => ptFun_neg k u) measurableSet_Iic
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union (h1 0)

/-- `∫ (2cosh(u/2))^{-k} du = σ̂(0)`. -/
theorem integral_ptFun {k : ℝ} (hk : 0 < k) : ∫ u, ptFun k u = symb k 0 := by
  have h := integral_ptFun_exp hk 0
  simp only [ofReal_zero, zero_mul, neg_zero, exp_zero, mul_one] at h
  have h1 : ∫ u : ℝ, (ptFun k u : ℂ) = ((∫ u, ptFun k u : ℝ) : ℂ) := integral_ofReal
  rw [h1] at h
  exact_mod_cast h

/-! ### Values and monotonicity -/

/-- `σ̂(0) = Γ(k/2)² / Γ(k)`. -/
theorem symb_zero (k : ℝ) : symb k 0 = Real.Gamma (k / 2) ^ 2 / Real.Gamma k := by
  rw [symb, ofReal_zero, zero_mul, add_zero, show (k / 2 : ℂ) = ((k / 2 : ℝ) : ℂ) by push_cast; rfl,
    Gamma_ofReal, norm_real, Real.norm_eq_abs, sq_abs]

lemma re_arg (x ξ : ℝ) : (x + ξ * I : ℂ).re = x := by simp

lemma Gamma_ne {x : ℝ} (hx : 0 < x) (ξ : ℝ) : Gamma (x + ξ * I) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by rw [re_arg]; exact hx)

lemma symb_pos {k : ℝ} (hk : 0 < k) (ξ : ℝ) : 0 < symb k ξ := by
  have h := Gamma_ne (half_pos hk) ξ
  rw [ofReal_div, ofReal_ofNat] at h
  exact div_pos (pow_pos (norm_pos_iff.2 h) 2) (Real.Gamma_pos_of_pos hk)

/-- The symbol is even. -/
theorem symb_neg (k ξ : ℝ) : symb k (-ξ) = symb k ξ := by
  rw [symb, symb]
  congr 2
  rw [← norm_conj (Gamma (k / 2 + ξ * I)), ← Gamma_conj]
  congr 2
  simp [map_ofNat]

lemma norm_add_mul_I_le {x ξ η : ℝ} (h : |ξ| ≤ |η|) : ‖(x + ξ * I : ℂ)‖ ≤ ‖(x + η * I : ℂ)‖ := by
  rw [norm_add_mul_I, norm_add_mul_I]
  have := sq_le_sq.2 h
  exact Real.sqrt_le_sqrt (by linarith)

/-- `|Γ(x + iξ)|` does not increase in `|ξ|`. -/
lemma norm_Gamma_le {x ξ η : ℝ} (hx : 0 < x) (h : |ξ| ≤ |η|) :
    ‖Gamma (x + η * I)‖ ≤ ‖Gamma (x + ξ * I)‖ := by
  refine le_of_tendsto_of_tendsto (GammaSeq_tendsto_Gamma _).norm (GammaSeq_tendsto_Gamma _).norm ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [GammaSeq, GammaSeq, norm_div, norm_div, norm_mul, norm_mul]
  have e : ∀ s : ℝ, ‖(n : ℂ) ^ (x + s * I : ℂ)‖ = (n : ℝ) ^ x := by
    intro s
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, norm_cpow_eq_rpow_re_of_pos hn', re_arg]
  rw [e, e]
  have hpos : 0 < ‖∏ j ∈ Finset.range (n + 1), (x + ξ * I + j : ℂ)‖ := by
    rw [norm_pos_iff, Finset.prod_ne_zero_iff]
    intro j _ h0
    have h1 := congrArg re h0
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, natCast_re, zero_re] at h1
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  refine div_le_div_of_nonneg_left (by positivity) hpos ?_
  rw [norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  have e2 : ∀ s : ℝ, (x + s * I + j : ℂ) = ((x + j : ℝ) : ℂ) + s * I := by
    intro s; push_cast; ring
  rw [e2, e2]
  exact norm_add_mul_I_le h

/-- `|Γ(x + iξ)|` is strictly decreasing in `|ξ|` for `x > 0`. -/
theorem norm_Gamma_lt {x ξ η : ℝ} (hx : 0 < x) (h : |ξ| < |η|) :
    ‖Gamma (x + η * I)‖ < ‖Gamma (x + ξ * I)‖ := by
  have hne : ∀ s : ℝ, (x + s * I : ℂ) ≠ 0 := by
    intro s h0
    have := congrArg re h0
    rw [re_arg, zero_re] at this
    exact hx.ne' this
  have hrec : ∀ s : ℝ, ‖Gamma (x + s * I)‖ = ‖Gamma (((x + 1 : ℝ) : ℂ) + s * I)‖ /
      ‖(x + s * I : ℂ)‖ := by
    intro s
    rw [show (((x + 1 : ℝ) : ℂ) + s * I) = (x + s * I) + 1 by push_cast; ring,
      Gamma_add_one _ (hne s), norm_mul]
    have := norm_pos_iff.2 (hne s)
    field_simp
  rw [hrec, hrec]
  have h1 := norm_Gamma_le (x := x + 1) (by linarith) h.le
  have h2 : 0 < ‖Gamma (((x + 1 : ℝ) : ℂ) + ξ * I)‖ :=
    norm_pos_iff.2 (Gamma_ne (by linarith) ξ)
  have h3 : ‖(x + ξ * I : ℂ)‖ < ‖(x + η * I : ℂ)‖ := by
    rw [norm_add_mul_I, norm_add_mul_I]
    have := sq_lt_sq.2 h
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact div_lt_div₀' h1 h3 h2 (norm_pos_iff.2 (hne ξ))

/-- **The symbol is strictly decreasing in `|ξ|`** ("Shadow Tokens: proofs", Lemma 7.5). -/
theorem symb_lt_symb {k ξ η : ℝ} (hk : 0 < k) (h : |ξ| < |η|) : symb k η < symb k ξ := by
  have h1 := norm_Gamma_lt (half_pos hk) h
  rw [ofReal_div, ofReal_ofNat] at h1
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero)
    (Real.Gamma_pos_of_pos hk)

theorem symb_strictAntiOn {k : ℝ} (hk : 0 < k) : StrictAntiOn (symb k) (Set.Ici 0) := by
  intro ξ hξ η hη h
  refine symb_lt_symb hk ?_
  rwa [abs_of_nonneg (Set.mem_Ici.1 hξ), abs_of_nonneg (Set.mem_Ici.1 hη)]

/-- The maximum of the symbol is `σ̂(0)`. -/
theorem symb_le_zero {k : ℝ} (hk : 0 < k) (ξ : ℝ) : symb k ξ ≤ symb k 0 := by
  rcases eq_or_ne ξ 0 with rfl | h
  · exact le_rfl
  · exact (symb_lt_symb hk (by simpa using h)).le

/-- `|Γ(x + iξ)|² ≤ 2^{-m} Γ(x)²` if `x + j ≤ |ξ|` for `j < m`: each of the first `m` factors of
Euler's product is at most `1/√2`. -/
lemma norm_Gamma_sq_le (ξ : ℝ) : ∀ (m : ℕ) {x : ℝ}, 0 < x → x + m ≤ |ξ| + 1 →
    ‖Gamma (x + ξ * I)‖ ^ 2 * 2 ^ m ≤ Real.Gamma x ^ 2
  | 0, x, hx, _ => by
    have h1 := norm_Gamma_le (ξ := 0) (η := ξ) hx (by simp)
    rw [ofReal_zero, zero_mul, add_zero, Gamma_ofReal, norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hx).le] at h1
    rw [pow_zero, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  | m + 1, x, hx, hm => by
    push_cast at hm
    have h1 := norm_Gamma_sq_le ξ m (x := x + 1) (by linarith) (by linarith)
    have hz : (x + ξ * I : ℂ) ≠ 0 := fun h => by
      have := congrArg re h
      rw [re_arg, zero_re] at this
      exact hx.ne' this
    have h2 : Gamma ((x + 1 : ℝ) + ξ * I) = (x + ξ * I) * Gamma (x + ξ * I) := by
      rw [← Gamma_add_one _ hz]; congr 1; push_cast; ring
    have h3 : ‖(x + ξ * I : ℂ)‖ ^ 2 = x ^ 2 + ξ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_add_mul_I]
    rw [h2, norm_mul, mul_pow, h3, Real.Gamma_add_one hx.ne', mul_pow] at h1
    have h4 : x ^ 2 ≤ ξ ^ 2 := by
      rw [← sq_abs ξ]
      exact pow_le_pow_left₀ hx.le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) 2
    have h5 : 0 ≤ ‖Gamma (x + ξ * I)‖ ^ 2 * 2 ^ m := by positivity
    have h6 : x ^ 2 * (‖Gamma (x + ξ * I)‖ ^ 2 * 2 ^ (m + 1)) ≤ x ^ 2 * Real.Gamma x ^ 2 := by
      refine le_trans ?_ h1
      calc _ = 2 * x ^ 2 * (‖Gamma (x + ξ * I)‖ ^ 2 * 2 ^ m) := by ring
        _ ≤ (x ^ 2 + ξ ^ 2) * (‖Gamma (x + ξ * I)‖ ^ 2 * 2 ^ m) :=
          mul_le_mul_of_nonneg_right (by linarith) h5
        _ = _ := by ring
    exact le_of_mul_le_mul_left h6 (by positivity)

/-- **Exponential decay of the symbol**: `σ̂(ξ) ≤ 2^{k/2 - |ξ|} σ̂(0)`. The true rate is `e^{-π|ξ|}`
up to a power of `|ξ|`; this bound is enough to see that the decay is exponential. -/
theorem symb_le_two_rpow {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    symb k ξ ≤ 2 ^ (k / 2 - |ξ|) * symb k 0 := by
  have hx : 0 < k / 2 := by positivity
  have h0 := symb_pos hk 0
  rcases le_total |ξ| (k / 2) with h | h
  · refine (symb_le_zero hk ξ).trans (le_mul_of_one_le_left h0.le ?_)
    exact Real.one_le_rpow one_le_two (sub_nonneg.2 h)
  · set m := ⌊|ξ| - k / 2⌋₊ + 1 with hm
    have h1 : (m : ℝ) - 1 ≤ |ξ| - k / 2 := by
      rw [hm]; push_cast
      linarith [Nat.floor_le (sub_nonneg.2 h)]
    have h2 : |ξ| - k / 2 ≤ m := by
      rw [hm]; push_cast
      exact (Nat.lt_floor_add_one _).le
    have h3 := norm_Gamma_sq_le ξ m hx (by linarith)
    push_cast at h3
    have h4 : (2 : ℝ) ^ (|ξ| - k / 2) ≤ 2 ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two h2
    have h5 : ‖Gamma (k / 2 + ξ * I)‖ ^ 2 * 2 ^ (|ξ| - k / 2) ≤ Real.Gamma (k / 2) ^ 2 :=
      (mul_le_mul_of_nonneg_left h4 (by positivity)).trans h3
    rw [symb_zero, symb, show k / 2 - |ξ| = -(|ξ| - k / 2) by ring, Real.rpow_neg zero_le_two,
      mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos hk).le
    rwa [inv_mul_eq_div, le_div_iff₀ (by positivity)]

end EichlerKernel
