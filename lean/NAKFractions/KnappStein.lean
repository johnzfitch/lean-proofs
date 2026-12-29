/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Theorem 5.1: the Knapp–Stein
symbol from the convergents of the A-side fraction.

The inner limit is Theorem 2.3. For the outer limit the paper quotes the Stieltjes–Perron inversion
formula. Here the Stieltjes transform is the Laplace integral of `cosh^{-3/2}`, so the limit at the
real axis is dominated convergence, and its value is the Fourier formula of Lemma 2.1.
-/
import NAKFractions.AAxis
import NAKFractions.RealAxis
import NAKFractions.Scalars

namespace NAKFractions

open Filter Topology Complex MeasureTheory Set

/-- With negative partial numerators and a fixed partial denominator `z` off the real axis, all
imaginary parts have the sign of `Im z`. -/
lemma im_tail_pos {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) {z : ℂ} (hz : z.im ≠ 0) (n k : ℕ) :
    0 < z.im * (tail (fun _ => z) (fun n => -(b n : ℂ)) n k).im := by
  have hz2 : 0 < z.im * z.im := mul_self_pos.2 hz
  induction k generalizing n with
  | zero => exact hz2
  | succ k ih =>
    have h1 := ih (n + 1)
    rw [tail_succ, add_im, div_im, neg_im, neg_re, ofReal_re, ofReal_im, neg_zero, zero_mul,
      zero_div, zero_sub, neg_mul, neg_div, neg_neg, mul_add]
    have h2 := hb n
    set t := tail (fun _ => z) (fun n => -(b n : ℂ)) (n + 1) k
    have h3 : z.im * (b n * t.im / normSq t) = b n * (z.im * t.im) / normSq t := by ring
    rw [h3]
    have h4 : 0 ≤ b n * (z.im * t.im) / normSq t :=
      div_nonneg (by positivity) (normSq_nonneg t)
    linarith

/-- The denominators with these coefficients do not vanish off the real axis. -/
lemma den_ne_zero_of_im {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    den (fun _ => z) (fun n => -(b n : ℂ)) n ≠ 0 := by
  have h : ∀ n, 0 < z.im * (den (fun _ => z) (fun n => -(b n : ℂ)) (n + 1) *
      (starRingEnd ℂ) (den (fun _ => z) (fun n => -(b n : ℂ)) n)).im := by
    intro n
    induction n with
    | zero => simpa using mul_self_pos.2 hz
    | succ n ih =>
      rw [den_add_two]
      set P := den (fun _ => z) (fun n => -(b n : ℂ)) (n + 1)
      set Q := den (fun _ => z) (fun n => -(b n : ℂ)) n
      have h1 : z.im * ((z * P + -(b n : ℂ) * Q) * (starRingEnd ℂ) P).im =
          z.im ^ 2 * normSq P + b n * (z.im * (P * (starRingEnd ℂ) Q).im) := by
        simp only [add_mul, add_im, mul_im, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, conj_re,
          conj_im, normSq_apply]
        ring
      rw [h1]
      have h2 := mul_pos (hb n) ih
      have h3 : 0 ≤ z.im ^ 2 * normSq P := mul_nonneg (sq_nonneg _) (normSq_nonneg _)
      linarith
  intro h0
  have h1 := h n
  rw [h0] at h1
  simp at h1

/-- The `n`-th convergent `A_n(z) = h₀ p_n(z)/P̂_n(z)` of the A-side fraction of Theorem 2.3, a
rational function of `z`. As in the paper its denominator is `P̂_n^{(3/4)}` (`convAt_eq`). -/
noncomputable def convAt (z : ℂ) (n : ℕ) : ℂ :=
  1 / (2 * √2) *
    (num (fun _ => z) (fun n => -(((n + 1 : ℕ) * (2 * (n + 1 : ℕ) + 1) / 8 : ℝ) : ℂ)) n /
      den (fun _ => z) (fun n => -(((n + 1 : ℕ) * (2 * (n + 1 : ℕ) + 1) / 8 : ℝ) : ℂ)) n)

/-- For `Im z ≠ 0` the truncation with the last coefficient `β_n` is the convergent `A_{n+1}(z)`. -/
theorem convAt_succ {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    convAt z (n + 1) =
      jfrac (1 / (2 * √2)) (fun _ => z) (fun n => ((n * (2 * n + 1) / 8 : ℝ) : ℂ)) n := by
  rw [convAt, jfrac_eq, approx_eq]
  intro j _ h
  have h1 := im_tail_pos (b := fun n : ℕ => (n + 1 : ℕ) * (2 * (n + 1 : ℕ) + 1) / 8)
    (fun n => by positivity) hz (j + 1) (n - 1 - j)
  rw [h] at h1
  simp at h1

lemma tendsto_convAt {z : ℂ} (hz : z.im ≠ 0) : Tendsto (convAt z) atTop (𝓝 (stieltjesA z)) :=
  (tendsto_add_atTop_iff_nat 1).1 ((A_jfraction hz).congr fun n => (convAt_succ hz n).symm)

/-- The denominator of `A_n(z)` is the polynomial `P̂_n^{(3/4)}` of Lemma 2.2, and it does not
vanish for `Im z ≠ 0`. -/
theorem convAt_eq (z : ℂ) (n : ℕ) :
    convAt z n = 1 / (2 * √2) *
      (num (fun _ => z) (fun n => -(((n + 1 : ℕ) * (2 * (n + 1 : ℕ) + 1) / 8 : ℝ) : ℂ)) n /
        (monicMP (3 / 4) n).aeval z) ∧ (z.im ≠ 0 → (monicMP (3 / 4) n).aeval z ≠ 0) := by
  refine ⟨by rw [convAt, den_eq_monicMP_A], fun hz h => ?_⟩
  rw [← den_eq_monicMP_A] at h
  exact den_ne_zero_of_im (b := fun n : ℕ => (n + 1 : ℕ) * (2 * (n + 1 : ℕ) + 1) / 8)
    (fun n => by positivity) hz n h

/-- At a real point the denominators in `convA` are the values of the monic polynomials of
Lemma 2.2, as in `convAt`. -/
theorem denA_eq_monicMP (ξ : ℝ) (n : ℕ) : denA ξ n = (monicMP (3 / 4) n).eval ξ := by
  induction n using Nat.twoStepInduction with
  | zero => simp [denA]
  | one => simp [denA]
  | more n h1 h2 =>
    rw [denA_rec, h1, h2, monicMP_rec, betaA]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    ring

/-- The numerators in `convA` are the values at a real point of the numerators in `convAt`. -/
theorem numA_eq (ξ : ℝ) (n : ℕ) :
    (numA ξ n : ℂ) =
      num (fun _ => (ξ : ℂ)) (fun n => -(((n + 1 : ℕ) * (2 * (n + 1 : ℕ) + 1) / 8 : ℝ) : ℂ)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [numA]
  | one => simp [numA]
  | more n h1 h2 =>
    rw [numA_rec, num_add_two, ← h1, ← h2, betaA]
    push_cast
    ring

/-- At a real point `A_n(ξ)` is the real number `h₀ p_n(ξ)/P̂_n(ξ)` of `convA`, when `P̂_n(ξ) ≠ 0`.
At the zeros of `P̂_n` it has a pole (`numA_ne_zero`). -/
theorem convAt_ofReal {ξ : ℝ} {n : ℕ} (h : denA ξ n ≠ 0) :
    ∃ x : ℝ, convAt ξ n = x ∧ convA ξ n = x := by
  refine ⟨1 / (2 * √2) * (numA ξ n / denA ξ n), ?_, by rw [convA, ite_eq_right h]⟩
  have h1 : (denA ξ n : ℂ) = den (fun _ => (ξ : ℂ))
      (fun n => -(((n + 1 : ℕ) * (2 * (n + 1 : ℕ) + 1) / 8 : ℝ) : ℂ)) n := by
    clear h
    induction n using Nat.twoStepInduction with
    | zero => simp [denA]
    | one => simp [denA]
    | more n h1 h2 =>
      rw [denA_rec, den_add_two, ← h1, ← h2, betaA]
      push_cast
      ring
  rw [convAt, ← numA_eq, ← h1]
  push_cast
  rfl

/-! ### Stieltjes inversion -/

/-- The boundary value of the Laplace integral at a point of the imaginary axis. -/
lemma tendsto_hypI_boundary {l : ℝ} (hl : 0 < l) (ξ : ℝ) :
    Tendsto (fun ε : ℝ => hypI 0 l (-2 * I * (ξ + ε * I))) (𝓝[>] 0)
      (𝓝 (hypI 0 l (-2 * I * ξ))) := by
  have e : ∀ x : ℂ, hyp 0 l x = fun φ : ℝ => cexp (-x * φ) * (Real.cosh φ : ℂ) ^ (-(l : ℂ)) := by
    intro x; ext φ; rw [hyp, cpow_zero, mul_one]
  simp only [hypI, e]
  refine tendsto_integral_filter_of_dominated_convergence (fun φ => Real.cosh φ ^ (-l)) ?_ ?_
    (integrable_cosh_rpow hl).integrableOn ?_
  · refine Eventually.of_forall fun ε => ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (((continuous_const.mul continuous_ofReal).cexp).mul
      (continuous_cosh_cpow l)).continuousOn
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (ae_restrict_mem measurableSet_Ioi).mono fun φ hφ => ?_
    rw [norm_mul, norm_exp, ← ofReal_neg, norm_cpow_eq_rpow_re_of_pos (Real.cosh_pos φ), ofReal_re]
    refine mul_le_of_le_one_left (Real.rpow_nonneg (Real.cosh_pos φ).le _)
      (Real.exp_le_one_iff.2 ?_)
    have h1 : (-(-2 * I * (ξ + ε * I)) * φ : ℂ).re = -(2 * ε * φ) := by simp
    rw [h1]
    have : 0 < ε := hε
    have : 0 < φ := hφ
    have : 0 ≤ 2 * ε * φ := by positivity
    linarith
  · refine Eventually.of_forall fun φ => ?_
    refine Tendsto.mul_const _ (Tendsto.cexp ?_)
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h2 : Continuous fun ε : ℝ => (-(-2 * I * (ξ + ε * I)) * φ : ℂ) := by fun_prop
    have h3 := h2.tendsto 0
    simpa using h3

/-- `T̃(ξ) = 4 · 2^{-2λ} Re ∫₀^∞ e^{2iξφ} (cosh φ)^{-2λ} dφ`. -/
lemma symb_eq_re {lam : ℝ} (h : 0 < lam) (ξ : ℝ) :
    symb lam ξ = 4 * 2 ^ (-(2 * lam)) * (hypI 0 (2 * lam) (-2 * I * ξ)).re := by
  have h1 := symb_eq_integral h ξ
  set f : ℝ → ℂ := fun φ => (Real.cosh φ : ℂ) ^ (-(2 * lam : ℂ)) * cexp (2 * I * ξ * φ) with hf
  have hfi : Integrable f := by
    refine (integrable_cosh_rpow (l := 2 * lam) (by positivity)).mono'
      (((continuous_cosh_cpow _).mul (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun φ => ?_)
    rw [hf]
    simp only
    rw [norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos (Real.cosh_pos φ)]
    simp
  have h2 : hypI 0 (2 * lam) (-2 * I * ξ) = ∫ φ in Ioi (0 : ℝ), f φ := by
    rw [hypI]
    refine setIntegral_congr_fun measurableSet_Ioi fun φ _ => ?_
    simp only [hyp, cpow_zero, mul_one, hf]
    rw [mul_comm]
    congr 2; ring
  have h3 : ∫ φ in Iic (0 : ℝ), f φ = (starRingEnd ℂ) (∫ φ in Ioi (0 : ℝ), f φ) := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun φ _ => ?_
    simp only [hf]
    have e : (-(2 * lam) : ℂ) = ((-(2 * lam) : ℝ) : ℂ) := by push_cast; rfl
    rw [map_mul, ← exp_conj, Real.cosh_neg, e, ← ofReal_cpow (Real.cosh_pos φ).le, conj_ofReal]
    congr 2
    simp only [map_mul, conj_I, conj_ofReal, map_ofNat]
    push_cast; ring
  have h4 : ∫ φ, f φ = ((2 * (∫ φ in Ioi (0 : ℝ), f φ).re : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hfi.integrableOn hfi.integrableOn, h3, add_comm,
      add_conj]
  have h5 : (2 : ℂ) ^ (1 - 2 * lam : ℂ) = ((2 * 2 ^ (-(2 * lam)) : ℝ) : ℂ) := by
    rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one, ofReal_mul, ofReal_cpow two_pos.le]
    push_cast; rfl
  rw [h4, h5, ← ofReal_mul, ofReal_inj] at h1
  rw [h1, h2]
  ring

/-- Stieltjes inversion for the measure with density `|Γ(λ + iξ)|²/(2π Γ(2λ))`. -/
theorem stieltjes_inversion {lam : ℝ} (h : 0 < lam) (ξ : ℝ) :
    Tendsto (fun ε : ℝ => -2 * (stieltjes lam (ξ + ε * I)).im) (𝓝[>] 0) (𝓝 (symb lam ξ)) := by
  have h1 := tendsto_hypI_boundary (l := 2 * lam) (by positivity) ξ
  have h2 := ((continuous_re.tendsto _).comp h1).const_mul (4 * (2 : ℝ) ^ (-(2 * lam)))
  push_cast at h2
  rw [← symb_eq_re h] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h3 : 0 < (ξ + ε * I : ℂ).im := by simpa using hε
  have h4 : (2 : ℂ) ^ (-(2 * lam : ℂ)) = ((2 ^ (-(2 * lam)) : ℝ) : ℂ) := by
    rw [ofReal_cpow two_pos.le]; push_cast; rfl
  rw [stieltjes_eq_hypI h h3, h4]
  simp only [Function.comp]
  generalize hypI 0 (2 * lam) (-2 * I * (ξ + ε * I)) = H
  rw [show -2 * I * (((2 : ℝ) ^ (-(2 * lam)) : ℝ) : ℂ) * H =
    (((-2) * (2 : ℝ) ^ (-(2 * lam)) : ℝ) : ℂ) * (I * H) by push_cast; ring, im_ofReal_mul,
    I_mul_im]
  ring

/-! ### Theorem 5.1 -/

/-- **Theorem 5.1**, equation (32): the inner limit `n → ∞` exists for every `ε > 0`, and
`T̃_{3/2}(ξ) = -2 lim_{ε↓0} lim_{n→∞} Im A_n(ξ + iε)`. -/
theorem symbolT_eq_limit (ξ : ℝ) :
    ∃ g : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → Tendsto (fun n => (convAt (ξ + ε * I) n).im) atTop (𝓝 (g ε))) ∧
      Tendsto (fun ε => -2 * g ε) (𝓝[>] 0) (𝓝 (symbolT ξ)) := by
  refine ⟨fun ε => (stieltjesA (ξ + ε * I)).im, fun ε hε => ?_, ?_⟩
  · exact (continuous_im.tendsto _).comp (tendsto_convAt (by simpa using hε.ne'))
  · rw [symbolT_eq]
    simp only [stieltjesA_eq]
    exact stieltjes_inversion (by norm_num) ξ

/-- **Theorem 5.1**, equation (33): the same iterated limit of
`-2 Im A_n(ξ + iε)/(c^raw(ξ) c^{raw,σ}(ξ))` is `Δ_{3/2}(ξ)`. The denominator is not zero
(`craw_ne_zero`, `crawSigma_ne_zero`). -/
theorem defect_eq_limit (ξ : ℝ) :
    ∃ g : ℝ → ℂ, (∀ ε : ℝ, 0 < ε → Tendsto
        (fun n => ((-2 * (convAt (ξ + ε * I) n).im : ℝ) : ℂ) / (craw ξ * crawSigma ξ)) atTop
        (𝓝 (g ε))) ∧
      Tendsto g (𝓝[>] 0) (𝓝 (defect ξ)) := by
  obtain ⟨g, h1, h2⟩ := symbolT_eq_limit ξ
  refine ⟨fun ε => ((-2 * g ε : ℝ) : ℂ) / (craw ξ * crawSigma ξ), fun ε hε => ?_, ?_⟩
  · exact ((continuous_ofReal.tendsto _).comp ((h1 ε hε).const_mul (-2))).div_const _
  · have h3 := ((continuous_ofReal.tendsto _).comp h2).div_const (craw ξ * crawSigma ξ)
    have h4 : (symbolT ξ : ℂ) / (craw ξ * crawSigma ξ) = defect ξ := by
      rw [knappStein, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (craw_ne_zero ξ) (crawSigma_ne_zero ξ))]
    rw [h4] at h3
    exact h3

end NAKFractions
