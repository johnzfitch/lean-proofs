/-
"Two Apparatuses", Definition 6.3: the two definitions of the Weyl-Hankel operator agree.

For a Mellin-Schwartz `f`, `0 < σ < 1` and `t > 0`,

  `(1/2πi) ∫_{(σ)} W(s) f̂(1-s) t^{-s} ds = 2π ∫_0^∞ f(x) J₀(4π√(tx)) dx`,

and the integral on the left converges absolutely. The paper refers to the Mellin transform of
`2πJ₀(4π√t)`, which converges absolutely only for `0 < Re s < 1/4`, conditionally up to
`Re s < 3/4`, and not beyond. Here both sides are compared for the exponentials `e^{-jt}`, where the
formula is the Mellin inversion of the Gamma function, and carried over by the approximation theorem
of `TestFunctions.lean`. The bound for this is `|W(s) f̂(1-s)| ≤ K |1-s|^{-2}`: three integrations
by parts give `f̂(1-s) = O(|1-s|^{-3})`, and Euler's beta integral gives `|Γ(s)/Γ(1-s)| ≤ K |1-s|`.
-/
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import ThreeModels.Laplace
import TwoApparatuses.WeylHankel

namespace TwoApparatuses

open Complex MeasureTheory Set Filter Topology SchwartzMap ComplexConjugate
open scoped Real

/-! ### The Mellin transform of a function with decay -/

lemma norm_mellin_integrand_le {f : ℝ → ℂ} {C : ℝ} (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ C / (1 + t) ^ 6)
    {w : ℂ} (h1 : 1 ≤ w.re) (h2 : w.re ≤ 5) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (w - 1) • f t‖ ≤ C * (1 / (1 + t) ^ 2) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0 le_rfl)
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  have h3 : t ^ (w.re - 1) ≤ (1 + t) ^ 4 := by
    calc t ^ (w.re - 1) ≤ (1 + t) ^ (w.re - 1) :=
          Real.rpow_le_rpow ht.le (by linarith) (by linarith)
      _ ≤ (1 + t) ^ ((4 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      _ = (1 + t) ^ 4 := Real.rpow_natCast _ _
  calc t ^ (w.re - 1) * ‖f t‖ ≤ (1 + t) ^ 4 * (C / (1 + t) ^ 6) :=
        mul_le_mul h3 (hb t ht.le) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

lemma mellinConvergent_of_decay {f : ℝ → ℂ} {C : ℝ} (hc : Continuous f)
    (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ C / (1 + t) ^ 6) {w : ℂ} (h1 : 0 < w.re) (h2 : w.re < 6) :
    MellinConvergent f w := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0 le_rfl)
  refine mellinConvergent_of_isBigO_rpow (a := 6) (b := 0)
    (hc.locallyIntegrable.locallyIntegrableOn _) ?_ h2 ?_ h1
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    refine (hb t ht.le).trans ?_
    have h3 : t ^ (-(6 : ℝ)) = 1 / t ^ 6 := by
      rw [Real.rpow_neg ht.le, one_div]; norm_cast
    rw [h3, Real.norm_of_nonneg (by positivity), mul_one_div]
    have : t ^ 6 ≤ (1 + t) ^ 6 := pow_le_pow_left₀ ht.le (by linarith) 6
    gcongr
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    refine (hb t ht.le).trans ?_
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact div_le_self hC (one_le_pow₀ (by linarith))

/-- Integration by parts: `w f̂(w) = -(f')^(w+1)`. -/
lemma mellin_ibp {f f1 : ℝ → ℂ} {C : ℝ} (hd : ∀ t, HasDerivAt f (f1 t) t) (c1 : Continuous f1)
    (b0 : ∀ t, 0 ≤ t → ‖f t‖ ≤ C / (1 + t) ^ 6) (b1 : ∀ t, 0 ≤ t → ‖f1 t‖ ≤ C / (1 + t) ^ 6)
    {w : ℂ} (h1 : 0 < w.re) (h2 : w.re < 5) : w * mellin f w = -mellin f1 (w + 1) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (b0 0 le_rfl)
  have c0 : Continuous f := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hw : w ≠ 0 := fun h => by simp [h] at h1
  have i0 := mellinConvergent_of_decay c0 b0 h1 (by linarith)
  have i1 := mellinConvergent_of_decay c1 b1 (w := w + 1)
    (by simp only [add_re, one_re]; linarith) (by simp only [add_re, one_re]; linarith)
  rw [MellinConvergent] at i0 i1
  rw [add_sub_cancel_right] at i1
  set u : ℝ → ℂ := fun t => (t : ℂ) ^ w * f t with hu
  have hu' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u
      (w * ((t : ℂ) ^ (w - 1) • f t) + (t : ℂ) ^ w • f1 t) t := by
    intro t ht
    refine ((hasDerivAt_ofReal_cpow_const (ne_of_gt ht) hw).mul (hd t)).congr_deriv ?_
    simp only [smul_eq_mul]; ring
  have hcont : ContinuousWithinAt u (Ici 0) 0 :=
    ((continuousAt_ofReal_cpow_const _ _ (Or.inl h1)).mul c0.continuousAt).continuousWithinAt
  have hlim : Tendsto u atTop (𝓝 0) := by
    have h3 : Tendsto (fun t : ℝ => C * (1 + t)⁻¹) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
      simpa using this.const_mul C
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [hu, norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
    have h4 : t ^ w.re ≤ (1 + t) ^ 5 := by
      calc t ^ w.re ≤ (1 + t) ^ w.re := Real.rpow_le_rpow ht.le (by linarith) h1.le
        _ ≤ (1 + t) ^ ((5 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
        _ = (1 + t) ^ 5 := Real.rpow_natCast _ _
    calc t ^ w.re * ‖f t‖ ≤ (1 + t) ^ 5 * (C / (1 + t) ^ 6) :=
          mul_le_mul h4 (b0 t ht.le) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have h3 := integral_Ioi_of_hasDerivAt_of_tendsto hcont hu' ((i0.const_mul w).add i1) hlim
  have h4 : u 0 = 0 := by simp [hu, zero_cpow hw]
  rw [integral_add (i0.const_mul w) i1, integral_const_mul, h4, sub_zero] at h3
  rw [mellin, mellin, add_sub_cancel_right]
  linear_combination h3

/-- `|f̂(w)| ≤ K C |w|^{-3}` for `0 < Re w ≤ 1`. -/
lemma norm_mellin_le {f : ℝ → ℂ} {C : ℝ} (h : DecayBound C f) {w : ℂ} (h1 : 0 < w.re)
    (h2 : w.re ≤ 1) : ‖mellin f w‖ ≤ C * wtInt / ‖w‖ ^ 3 := by
  have hf0 : iteratedDeriv 0 f = f := iteratedDeriv_zero
  have e0 := mellin_ibp (h.hasDerivAt (j := 0) (by norm_num)) (h.continuous (by norm_num))
    (h.bound 0 (by norm_num)) (h.bound 1 (by norm_num)) h1 (by linarith)
  have e1 := mellin_ibp (h.hasDerivAt (j := 1) (by norm_num)) (h.continuous (by norm_num))
    (h.bound 1 (by norm_num)) (h.bound 2 (by norm_num)) (w := w + 1)
    (by simp only [add_re, one_re]; linarith) (by simp only [add_re, one_re]; linarith)
  have e2 := mellin_ibp (h.hasDerivAt (j := 2) (by norm_num)) (h.continuous (by norm_num))
    (h.bound 2 (by norm_num)) (h.bound 3 (by norm_num)) (w := w + 1 + 1)
    (by simp only [add_re, one_re]; linarith) (by simp only [add_re, one_re]; linarith)
  rw [hf0] at e0
  simp only [zero_add, Nat.reduceAdd] at e0 e1 e2
  have h3 : w * (w + 1) * (w + 1 + 1) * mellin f w =
      -mellin (iteratedDeriv 3 f) (w + 1 + 1 + 1) := by
    linear_combination (w + 1) * (w + 1 + 1) * e0 - (w + 1 + 1) * e1 + e2
  have h4 : ‖mellin (iteratedDeriv 3 f) (w + 1 + 1 + 1)‖ ≤ C * wtInt :=
    norm_integral_le_wt fun t ht => norm_mellin_integrand_le (h.bound 3 (by norm_num))
      (by simp only [add_re, one_re]; linarith) (by simp only [add_re, one_re]; linarith) ht
  have hw : 0 < ‖w‖ := norm_pos_iff.2 fun h => by simp [h] at h1
  have key : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ‖z + 1‖ := fun z hz => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]
    nlinarith
  have h5 := key w h1.le
  have h6 := h5.trans (key (w + 1) (by simp only [add_re, one_re]; linarith))
  have h7 : ‖w‖ ^ 3 ≤ ‖w‖ * ‖w + 1‖ * ‖w + 1 + 1‖ := by
    calc ‖w‖ ^ 3 = ‖w‖ * ‖w‖ * ‖w‖ := by ring
      _ ≤ _ := by gcongr
  have h8 := congrArg norm h3
  rw [norm_neg, norm_mul, norm_mul, norm_mul] at h8
  rw [le_div_iff₀ (by positivity)]
  calc ‖mellin f w‖ * ‖w‖ ^ 3 ≤ ‖mellin f w‖ * (‖w‖ * ‖w + 1‖ * ‖w + 1 + 1‖) := by gcongr
    _ = _ := by rw [mul_comm]; exact h8
    _ ≤ _ := h4

/-- The Mellin transform passes to dominated limits. -/
lemma tendsto_mellin {C : ℝ} {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} (h : DomLimit C F f) {w : ℂ}
    (h1 : 0 < w.re) (h2 : w.re < 6) :
    Tendsto (fun n => mellin (F n) w) atTop (𝓝 (mellin f w)) := by
  -- a function that dominates all `F n`
  have hgc : Continuous fun t : ℝ => (C : ℂ) / ((1 + |t|) ^ 6 : ℝ) := by
    refine continuous_const.div (by fun_prop) fun t => ?_
    have : 0 < (1 + |t|) ^ 6 := by positivity
    exact_mod_cast this.ne'
  have hC := (h.bound 0).nonneg
  have hg : MellinConvergent (fun t : ℝ => (C : ℂ) / ((1 + |t|) ^ 6 : ℝ)) w := by
    refine mellinConvergent_of_decay (C := C) hgc (fun t ht => ?_) h1 h2
    rw [abs_of_nonneg ht, ← ofReal_div, norm_real, Real.norm_of_nonneg (by positivity)]
  refine tendsto_integral_of_dominated_convergence
    (fun t => ‖(t : ℂ) ^ (w - 1) • ((C : ℂ) / ((1 + |t|) ^ 6 : ℝ))‖) (fun n => ?_) hg.norm
    (fun n => ?_) ?_
  · exact (mellinConvergent_of_decay (h.bound n).cont (fun t ht => (h.bound n).norm_le ht)
      h1 h2).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_)
    rw [norm_smul, norm_smul, abs_of_pos ht, ← ofReal_div, norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((h.bound n).norm_le ht.le) (norm_nonneg _)
  · exact (ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun t (ht : 0 < t) => (h.tendsto t ht.le).const_smul _)

/-! ### The symbol on the line -/

/-- The constant in the bound for `W(s)` on the line `Re s = σ`. -/
noncomputable def symbolConst (σ : ℝ) : ℝ :=
  (∫ s in Ioi (0 : ℝ), s ^ (σ - 1) * (1 + s) ^ (-(2 - σ))) / ‖Gamma (2 - 2 * σ)‖ *
    (2 ^ (1 - 2 * σ) * π ^ (1 - 2 * σ))

/-- `|W(s)| ≤ K |1-s|` on the line `Re s = σ`, `0 < σ < 1`. -/
lemma norm_W_le {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    ‖W s‖ ≤ symbolConst s.re * ‖1 - s‖ := by
  set σ := s.re with hσ
  set a : ℂ := conj (1 - s) with ha
  have hare : a.re = 1 - σ := by simp [ha, hσ]
  have ha0 : a ≠ 0 := fun h => by rw [h] at hare; simp at hare; linarith
  have hGa : ‖Gamma (1 - s)‖ = ‖Gamma a‖ := by rw [ha, Gamma_conj, RCLike.norm_conj]
  have hna : ‖1 - s‖ = ‖a‖ := by rw [ha, RCLike.norm_conj]
  set q : ℂ := 2 - 2 * σ with hq
  have hqre : q.re = 2 - 2 * σ := by simp [hq]
  have hsq : s + q = a + 1 := by
    apply Complex.ext
    · simp only [add_re, one_re, hqre, hare, ← hσ]; ring
    · simp [hq, ha]
  have hb := ThreeModels.integral_beta (p := s) (q := q) h0 (by rw [hqre]; linarith)
  have hnb : ‖Gamma s * Gamma q / Gamma (s + q)‖ ≤
      ∫ x in Ioi (0 : ℝ), x ^ (σ - 1) * (1 + x) ^ (-(2 - σ)) := by
    rw [← hb]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : 0 < x := hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_cpow_eq_rpow_re_of_pos (by linarith),
      neg_re, add_re, sub_re, one_re, hqre, ← hσ]
    congr 3
    ring
  have hq0 : Gamma q ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [hqre]; linarith)
  have hGa0 : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [hare]; linarith)
  have hG : ‖Gamma s / Gamma (1 - s)‖ ≤
      (∫ x in Ioi (0 : ℝ), x ^ (σ - 1) * (1 + x) ^ (-(2 - σ))) / ‖Gamma q‖ * ‖a‖ := by
    rw [norm_div, hGa, ← norm_div]
    have h2 : Gamma s / Gamma a = Gamma s * Gamma q / Gamma (s + q) / Gamma q * a := by
      rw [hsq, Gamma_add_one a ha0]
      field_simp
    rw [h2, norm_mul, norm_div]
    gcongr
  have hp : ‖(2 : ℂ) ^ (1 - 2 * s) * (π : ℂ) ^ (1 - 2 * s)‖ =
      2 ^ (1 - 2 * σ) * π ^ (1 - 2 * σ) := by
    have h2 : (1 - 2 * s).re = 1 - 2 * σ := by simp [hσ]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos, h2]
    congr 1
    have := norm_cpow_eq_rpow_re_of_pos (x := 2) two_pos (1 - 2 * s)
    rw [h2] at this
    simpa using this
  rw [W, mul_div_assoc, norm_mul, hp, hna, symbolConst]
  calc _ ≤ 2 ^ (1 - 2 * σ) * π ^ (1 - 2 * σ) *
        ((∫ x in Ioi (0 : ℝ), x ^ (σ - 1) * (1 + x) ^ (-(2 - σ))) / ‖Gamma q‖ * ‖a‖) := by
        gcongr
    _ = _ := by ring

lemma symbolConst_nonneg (σ : ℝ) : 0 ≤ symbolConst σ := by
  refine mul_nonneg (div_nonneg (setIntegral_nonneg measurableSet_Ioi fun x hx => ?_)
    (norm_nonneg _)) (by positivity)
  have hx : 0 < x := hx
  positivity

/-- The integrand of the Mellin-Barnes integral, without the power of `t`. -/
noncomputable def barnes (f : ℝ → ℂ) (s : ℂ) : ℂ := W s * mellin f (1 - s)

lemma norm_barnes_le {f : ℝ → ℂ} {C : ℝ} (h : DecayBound C f) {s : ℂ} (h0 : 0 < s.re)
    (h1 : s.re < 1) : ‖barnes f s‖ ≤ symbolConst s.re * (C * wtInt) * (1 / ‖1 - s‖ ^ 2) := by
  have hs : 0 < ‖1 - s‖ := norm_pos_iff.2 fun h => by
    have := congrArg re h
    simp at this; linarith
  have h2 := norm_mellin_le h (w := 1 - s) (by simp; linarith) (by simp; linarith)
  have h3 := symbolConst_nonneg s.re
  rw [barnes, norm_mul]
  calc _ ≤ symbolConst s.re * ‖1 - s‖ * (C * wtInt / ‖1 - s‖ ^ 3) :=
        mul_le_mul (norm_W_le h0 h1) h2 (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

lemma integrable_line {σ : ℝ} (h1 : σ < 1) :
    Integrable fun y : ℝ => 1 / ‖1 - ((σ : ℂ) + y * I)‖ ^ 2 := by
  have h2 := (integrable_inv_one_add_sq.comp_mul_left' (R := (1 - σ)⁻¹)
    (inv_ne_zero (by linarith))).const_mul ((1 - σ) ^ 2)⁻¹
  refine h2.congr (.of_forall fun y => ?_)
  have h3 : ‖1 - ((σ : ℂ) + y * I)‖ ^ 2 = (1 - σ) ^ 2 + y ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  have h4 : 1 - σ ≠ 0 := by linarith
  have h5 : 0 < (1 - σ) ^ 2 + y ^ 2 := by positivity
  simp only
  rw [h3, one_div, ← mul_inv]
  congr 1
  field_simp

lemma line_re (σ y : ℝ) : ((σ : ℂ) + y * I).re = σ := by simp

lemma continuous_mellin_line {f : ℝ → ℂ} {C : ℝ} (h : DecayBound C f) {σ : ℝ} (h0 : 0 < σ)
    (h1 : σ < 1) : Continuous fun y : ℝ => mellin f (1 - ((σ : ℂ) + y * I)) := by
  have hr : ∀ y : ℝ, (1 - ((σ : ℂ) + y * I)).re = 1 - σ := fun y => by simp
  have hi := mellinConvergent_of_decay h.cont (fun t ht => h.norm_le ht) (w := (1 - σ : ℝ))
    (by simpa using h1) (by simp only [ofReal_re]; linarith)
  refine continuous_of_dominated (bound := fun t => ‖(t : ℂ) ^ (((1 - σ : ℝ) : ℂ) - 1) • f t‖)
    (fun y => ?_) (fun y => ?_) hi.norm ?_
  · exact (mellinConvergent_of_decay h.cont (fun t ht => h.norm_le ht)
      (by rw [hr]; linarith) (by rw [hr]; linarith)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => le_of_eq ?_)
    rw [norm_smul, norm_smul, norm_cpow_eq_rpow_re_of_pos ht, norm_cpow_eq_rpow_re_of_pos ht,
      sub_re, hr, sub_re, ofReal_re]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_)
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have h2 : Continuous fun y : ℝ => (t : ℂ) ^ (1 - ((σ : ℂ) + y * I) - 1) :=
      Continuous.const_cpow (by fun_prop) (Or.inl ht')
    exact h2.smul continuous_const

lemma continuous_W_line {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    Continuous fun y : ℝ => W ((σ : ℂ) + y * I) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG : ∀ z : ℂ, 0 < z.re → ContinuousAt Gamma z := fun z hz =>
    (differentiableAt_Gamma z fun m h => by
      rw [h] at hz; simp at hz; linarith [m.cast_nonneg (α := ℝ)]).continuousAt
  have e1 : Continuous fun y : ℝ => Gamma ((σ : ℂ) + y * I) :=
    continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (g := Gamma) (hG _ (by simpa using h0)) (by fun_prop)
  have e2 : Continuous fun y : ℝ => Gamma (1 - ((σ : ℂ) + y * I)) :=
    continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (g := Gamma) (hG _ (by simpa using h1)) (by fun_prop)
  unfold W
  refine Continuous.div (((Continuous.const_cpow (by fun_prop) (Or.inl two_ne_zero)).mul
    (Continuous.const_cpow (by fun_prop) (Or.inl hπ))).mul e1) e2 fun y => ?_
  exact Gamma_ne_zero_of_re_pos (by simpa using h1)

/-- The Mellin-Barnes integral converges absolutely. -/
lemma verticalIntegrable_barnes {f : ℝ → ℂ} {C : ℝ} (h : DecayBound C f) {σ : ℝ} (h0 : 0 < σ)
    (h1 : σ < 1) : VerticalIntegrable (barnes f) σ := by
  refine ((integrable_line h1).const_mul (symbolConst σ * (C * wtInt))).mono'
    ((continuous_W_line h0 h1).mul (continuous_mellin_line h h0 h1)).aestronglyMeasurable
    (.of_forall fun y => ?_)
  have h2 := norm_barnes_le h (s := (σ : ℂ) + y * I) (by simpa using h0) (by simpa using h1)
  rwa [line_re] at h2

/-! ### The two definitions -/

lemma mellin_exp {l : ℂ} (hl : 0 < l.re) {w : ℂ} (hw : 0 < w.re) :
    MellinConvergent (fun t : ℝ => exp (-l * t)) w ∧
      mellin (fun t : ℝ => exp (-l * t)) w = l ^ (-w) * Gamma w := by
  have e : ∀ t : ℝ, (t : ℂ) ^ (w - 1) • exp (-l * t) = (t : ℂ) ^ (w - 1) * exp (-(l * t)) :=
    fun t => by rw [smul_eq_mul, neg_mul]
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent]
    simp only [e]
    exact ThreeModels.integrableOn_cpow_exp hw hl
  · rw [mellin]
    simp only [e]
    exact ThreeModels.laplace_cpow hw hl

/-- The factor of one exponential: `W(s) j^{-(1-s)} Γ(1-s) = (2π/j) (4π²/j)^{-s} Γ(s)`. -/
lemma W_mul_exp_factor {j : ℕ} (hj : 0 < j) {s : ℂ} (h1 : s.re < 1) :
    W s * ((j : ℂ) ^ (-(1 - s)) * Gamma (1 - s)) =
      2 * π / j * (((4 * π ^ 2 / j : ℝ) : ℂ) ^ (-s) * Gamma s) := by
  have hπ := Real.pi_pos
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hG : Gamma (1 - s) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2 : ((4 * π ^ 2 / j : ℝ) : ℂ) ^ (-s) = 2 ^ (-(2 * s)) * π ^ (-(2 * s)) * (j : ℂ) ^ s := by
    have e2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    have e3 : (j : ℂ) = ((j : ℝ) : ℂ) := by norm_num
    rw [e2, e3, cpow_def_of_ne_zero (by exact_mod_cast (by positivity : 4 * π ^ 2 / j ≠ 0)),
      cpow_def_of_ne_zero (by exact_mod_cast (two_ne_zero : (2 : ℝ) ≠ 0)),
      cpow_def_of_ne_zero (by exact_mod_cast hπ.ne'),
      cpow_def_of_ne_zero (by exact_mod_cast hj'.ne'), ← ofReal_log (by positivity),
      ← ofReal_log two_pos.le, ← ofReal_log hπ.le, ← ofReal_log hj'.le, ← exp_add, ← exp_add]
    have h3 : Real.log (4 * π ^ 2 / j) = 2 * Real.log 2 + 2 * Real.log π - Real.log j := by
      rw [Real.log_div (by positivity) hj'.ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    rw [h3]
    congr 1
    push_cast
    ring
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have e4 : (1 : ℂ) - 2 * s = 1 + -(2 * s) := by ring
  have e5 : -(1 - s) = s + -1 := by ring
  rw [h2, W, e4, e5, cpow_add _ _ two_ne_zero, cpow_add _ _ hπ', cpow_add _ _ hj0, cpow_one,
    cpow_one, cpow_neg_one]
  field_simp

lemma barnes_sum (s : Finset ℕ) (c : ℕ → ℂ) (hs : ∀ j ∈ s, 0 < j) {σ : ℝ} (h0 : 0 < σ)
    (h1 : σ < 1) {f : ℝ → ℂ} (hf : f = fun t : ℝ => ∑ j ∈ s, c j * exp (-(j : ℂ) * t)) {C : ℝ}
    (h : DecayBound C f) {t : ℝ} (ht : 0 < t) : mellinInv σ (barnes f) t = weylHankel f t := by
  have hπ := Real.pi_pos
  have hre : ∀ j ∈ s, 0 < ((j : ℕ) : ℂ).re := fun j hj' => by simpa using hs j hj'
  have hjr : ∀ j ∈ s, (0 : ℝ) < j := fun j hj' => by exact_mod_cast hs j hj'
  have hre' : ∀ j ∈ s, 0 < (((4 * π ^ 2 / j : ℝ) : ℂ)).re := fun j hj' => by
    have := hjr j hj'
    rw [ofReal_re]; positivity
  set g : ℝ → ℂ := fun x =>
    ∑ j ∈ s, c j * (2 * π / j) * exp (-((4 * π ^ 2 / j : ℝ) : ℂ) * x) with hg
  have hterm : ∀ (d : ℕ → ℂ) (l : ℕ → ℂ), (∀ j ∈ s, 0 < (l j).re) → ∀ w : ℂ, 0 < w.re →
      MellinConvergent (fun x : ℝ => ∑ j ∈ s, d j * exp (-l j * x)) w ∧
      mellin (fun x : ℝ => ∑ j ∈ s, d j * exp (-l j * x)) w =
        ∑ j ∈ s, d j * (l j ^ (-w) * Gamma w) := by
    intro d l hl w hw
    have hi : ∀ j ∈ s, IntegrableOn
        (fun x : ℝ => d j * ((x : ℂ) ^ (w - 1) • exp (-l j * x))) (Ioi 0) := fun j hj =>
      Integrable.const_mul (mellin_exp (hl j hj) hw).1 (d j)
    have e : ∀ x : ℝ, (x : ℂ) ^ (w - 1) • ∑ j ∈ s, d j * exp (-l j * x) =
        ∑ j ∈ s, d j * ((x : ℂ) ^ (w - 1) • exp (-l j * x)) := fun x => by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [smul_eq_mul]; ring
    refine ⟨?_, ?_⟩
    · rw [MellinConvergent]
      simp only [e]
      exact integrable_finsetSum _ hi
    · rw [mellin]
      simp only [e]
      rw [integral_finsetSum _ hi]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_const_mul, ← (mellin_exp (hl j hj) hw).2, mellin]
  have hgW : ∀ x : ℝ, 0 ≤ x → weylHankel f x = g x := fun x hx => by
    rw [hf, weylHankel_sum s c (fun j => j) hre hx, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : -4 * (π : ℂ) ^ 2 * x / j = -((4 * π ^ 2 / j : ℝ) : ℂ) * x := by push_cast; ring
    rw [e, mul_assoc]
  have hM : ∀ y : ℝ, mellin g ((σ : ℂ) + y * I) = barnes f ((σ : ℂ) + y * I) := fun y => by
    set z : ℂ := (σ : ℂ) + y * I with hz
    have hz0 : 0 < z.re := by simpa [hz] using h0
    have hz1 : z.re < 1 := by simpa [hz] using h1
    rw [hg, (hterm _ _ hre' z hz0).2, barnes, hf,
      (hterm c (fun j => j) hre (1 - z) (by simp; linarith)).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h2 := W_mul_exp_factor (hs j hj) hz1
    linear_combination -(c j) * h2
  have h3 := mellinInv_mellin_eq σ g ht (hterm _ _ hre' σ (by simpa using h0)).1
    ((verticalIntegrable_barnes h h0 h1).congr (.of_forall fun y => (hM y).symm))
    (by rw [hg]; fun_prop)
  rw [hgW t ht.le, ← h3, mellinInv, mellinInv]
  simp only [hM]

lemma tendsto_mellinInv_barnes {C : ℝ} {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} (h : DomLimit C F f) {σ : ℝ}
    (h0 : 0 < σ) (h1 : σ < 1) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => mellinInv σ (barnes (F n)) t) atTop (𝓝 (mellinInv σ (barnes f) t)) := by
  refine Tendsto.const_smul ?_ _
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hc : Continuous fun y : ℝ => (t : ℂ) ^ (-((σ : ℂ) + y * I)) :=
    Continuous.const_cpow (by fun_prop) (Or.inl ht')
  refine tendsto_integral_of_dominated_convergence
    (fun y : ℝ => t ^ (-σ) * (symbolConst σ * (C * wtInt) *
      (1 / ‖1 - ((σ : ℂ) + y * I)‖ ^ 2))) (fun n => ?_)
    (((integrable_line h1).const_mul _).const_mul _) (fun n => .of_forall fun y => ?_)
    (.of_forall fun y => ?_)
  · exact (hc.smul ((continuous_W_line h0 h1).mul
      (continuous_mellin_line (h.bound n) h0 h1))).aestronglyMeasurable
  · rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, neg_re, line_re]
    have h2 := norm_barnes_le (h.bound n) (s := (σ : ℂ) + y * I) (by simpa using h0)
      (by simpa using h1)
    rw [line_re] at h2
    gcongr
  · exact ((tendsto_mellin h (by simpa using h1) (by simp; linarith)).const_mul _).const_smul _

/-- **Definition 6.3**, the equivalence of the two definitions. For a Mellin-Schwartz function `f`
and `0 < σ < 1` the integral `(1/2πi) ∫_{(σ)} W(s) f̂(1-s) t^{-s} ds` converges absolutely, and for
`t > 0` it is `𝒲f(t) = 2π ∫_0^∞ f(x) J₀(4π√(xt)) dx`. The operator `mellinInv σ` of Mathlib is
`g ↦ (1/2πi) ∫_{(σ)} g(s) t^{-s} ds`. -/
theorem weylHankel_eq_mellinBarnes {f : ℝ → ℂ} (hf : IsMellinSchwartz f) {σ : ℝ} (h0 : 0 < σ)
    (h1 : σ < 1) : VerticalIntegrable (fun s => W s * mellin f (1 - s)) σ ∧
      ∀ t : ℝ, 0 < t → mellinInv σ (fun s => W s * mellin f (1 - s)) t = weylHankel f t := by
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨C, hC⟩ := exists_decayBound φ
  have hd : DecayBound C φ := ⟨φ.smooth 4, hC⟩
  have hM : mellin f = mellin φ := funext fun w =>
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [hφ t ht]
  have key : ∀ t : ℝ, 0 < t → (∃ C, DecayBound C φ) →
      mellinInv σ (barnes φ) t = weylHankel φ t := by
    intro t ht
    refine schwartz_induction (P := fun f => (∃ C, DecayBound C f) →
      mellinInv σ (barnes f) t = weylHankel f t) (fun s c hs hb => ?_)
      (fun F f C h hF _ => ?_) φ
    · obtain ⟨B, hB⟩ := hb
      exact barnes_sum s c hs h0 h1 rfl hB ht
    · exact tendsto_nhds_unique ((tendsto_mellinInv_barnes h h0 h1 ht).congr
        fun n => hF n ⟨C, h.bound n⟩) (h.tendsto_weylHankel t)
  rw [hM]
  exact ⟨verticalIntegrable_barnes hd h0 h1, fun t ht =>
    (key t ht ⟨C, hd⟩).trans (weylHankel_congr hφ t).symm⟩

end TwoApparatuses
