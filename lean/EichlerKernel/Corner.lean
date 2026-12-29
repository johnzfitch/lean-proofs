/-
The difference between the operator on `[0, L]` and convolution over the whole line.

For an even function `g` of period `2L`, `∫_0^L K(t-s) g(s) ds` is the convolution `∫_ℝ K(t-s) g(s)
ds` minus two terms that are concentrated near the ends of the interval. `corner_bound` says that
these terms are small if the integrals of `g` over a number of short intervals at the two ends
vanish, and that this number does not depend on `L`. This gives the counting law of the eigenvalues
in `Counting.lean`.
-/
import EichlerKernel.Cosines

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset

variable {k L : ℝ} {g : ℝ → ℝ}

/-- Continuous even functions of period `2L`. -/
structure EvenPer (L : ℝ) (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  even : ∀ t, g (-t) = g t
  per : ∀ t, g (t + 2 * L) = g t

namespace EvenPer

lemma reflect_eq (h : EvenPer L g) (t : ℝ) : g (L + t) = g (L - t) := by
  rw [← h.even (L + t), ← h.per (-(L + t))]
  congr 1; ring

/-- The reflection in the midpoint. -/
lemma reflect (h : EvenPer L g) : EvenPer L fun t => g (L - t) where
  cont := h.cont.comp (by fun_prop)
  even t := by rw [sub_neg_eq_add, h.reflect_eq]
  per t := by
    rw [← h.per (L - (t + 2 * L))]
    congr 1; ring

lemma sq (h : EvenPer L g) : EvenPer L fun t => g t ^ 2 where
  cont := h.cont.pow 2
  even t := by simp only [h.even]
  per t := by simp only [h.per]

lemma exists_bound (h : EvenPer L g) (hL : 0 < L) : ∃ C, ∀ t, ‖g t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Periodic.isBounded_of_continuous (f := g) (c := 2 * L) h.per (by positivity)
    h.cont).exists_norm_le
  exact ⟨C, fun t => hC _ ⟨t, rfl⟩⟩

end EvenPer

lemma evenPer_cpoly (hL : 0 < L) (x : ℕ → ℝ) (M : ℕ) : EvenPer L (cpoly L x M) :=
  ⟨by fun_prop, cpoly_neg L x M, cpoly_add_period hL x M⟩

/-- Translation of a half-line. -/
lemma setIntegral_Ioi_add (f : ℝ → ℝ) (c d : ℝ) :
    ∫ x in Set.Ioi c, f (x + d) = ∫ x in Set.Ioi (c + d), f x := by
  have h := (measurePreserving_add_right volume d).setIntegral_preimage_emb
    (measurableEmbedding_addRight d) f (Set.Ioi (c + d))
  rwa [Set.preimage_add_const_Ioi, add_sub_cancel_right] at h

/-! ### The weighted integral of a periodic function -/

/-- For an even nonnegative function of period `2L`, the integral over the half-line against
`e^{-cs}` is controlled by the integral over `[0, L]`. -/
lemma exp_integral_le (h : EvenPer L g) (hL : 0 < L) (hg : ∀ t, 0 ≤ g t) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s => Real.exp (-c * s) * g s) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi 0, Real.exp (-c * s) * g s) * (1 - Real.exp (-c * (2 * L))) ≤
      2 * ∫ s in (0 : ℝ)..L, g s := by
  obtain ⟨C, hC⟩ := h.exists_bound hL
  have hi : ∀ a, IntegrableOn (fun s => Real.exp (-c * s) * g s) (Set.Ioi a) := fun a =>
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) a).mul_bdd h.cont.aestronglyMeasurable
      (.of_forall hC)
  refine ⟨hi 0, ?_⟩
  have h1 := intervalIntegral.integral_interval_add_Ioi (hi 0) (hi (2 * L))
  have h2 : ∫ s in Set.Ioi (2 * L), Real.exp (-c * s) * g s =
      Real.exp (-c * (2 * L)) * ∫ s in Set.Ioi 0, Real.exp (-c * s) * g s := by
    have h3 := setIntegral_Ioi_add (fun s => Real.exp (-c * s) * g s) 0 (2 * L)
    rw [zero_add] at h3
    rw [← h3, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [h.per]
    rw [mul_add, Real.exp_add]; ring
  have h4 : ∫ s in (0 : ℝ)..2 * L, Real.exp (-c * s) * g s ≤ ∫ s in (0 : ℝ)..2 * L, g s := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by have := h.cont; fun_prop) _ _)
      (h.cont.intervalIntegrable _ _) fun s hs => ?_
    have : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
    nlinarith [hg s]
  have h5 : ∫ s in (0 : ℝ)..2 * L, g s = 2 * ∫ s in (0 : ℝ)..L, g s := by
    have h6 := intervalIntegral.integral_add_adjacent_intervals
      (h.cont.intervalIntegrable (μ := volume) 0 L) (h.cont.intervalIntegrable L (2 * L))
    have h7 : ∫ s in L..2 * L, g s = ∫ s in (0 : ℝ)..L, g s := by
      have h8 := intervalIntegral.integral_comp_add_left (a := 0) (b := L) g L
      rw [add_zero, ← two_mul] at h8
      rw [← h8]
      simp_rw [h.reflect_eq]
      rw [intervalIntegral.integral_comp_sub_left]; simp
    rw [← h6, h7]; ring
  calc _ = ∫ s in (0 : ℝ)..2 * L, Real.exp (-c * s) * g s := by rw [h2] at h1; linarith
    _ ≤ _ := by rw [← h5]; exact h4

/-! ### The corner term -/

/-- The corner term `∫_0^∞ K(t+s) g(s) ds`. -/
noncomputable def cornerRow (k : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Set.Ioi 0, ptFun k (t + s) * g s

/-- The form `∫_0^L ∫_0^∞ K(t+s) g(s) g(t) ds dt`. -/
noncomputable def corner (k L : ℝ) (g : ℝ → ℝ) : ℝ := ∫ t, cornerRow k g t * g t ∂(lebI 0 L)

lemma integrable_ptFun_mul (hk : 0 < k) (h : EvenPer L g) (hL : 0 < L) (t : ℝ) :
    Integrable (fun s => ptFun k (t + s) * g s) := by
  obtain ⟨C, hC⟩ := h.exists_bound hL
  exact ((integrable_ptFun hk).comp_add_left t).mul_bdd h.cont.aestronglyMeasurable (.of_forall hC)

lemma aestronglyMeasurable_cornerRow (hg : Continuous g) (μ : Measure ℝ) [SFinite μ] :
    AEStronglyMeasurable (cornerRow k g) μ := by
  have h1 : Continuous fun p : ℝ × ℝ => ptFun k (p.1 + p.2) * g p.2 := by
    have := continuous_ptFun k
    fun_prop
  exact (h1.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Set.Ioi 0))).aestronglyMeasurable

lemma cornerRow_bound (hk : 0 < k) (h : EvenPer L g) (hL : 0 < L) :
    ∃ C, ∀ t, ‖cornerRow k g t‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.exists_bound hL
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨(∫ u, ptFun k u) * C, fun t => ?_⟩
  have hi := ((integrable_ptFun hk).comp_add_left t).mul_const C
  calc ‖cornerRow k g t‖ ≤ ∫ s in Set.Ioi 0, ptFun k (t + s) * C := by
        refine norm_integral_le_of_norm_le hi.integrableOn (.of_forall fun s => ?_)
        rw [norm_mul, Real.norm_of_nonneg (ptFun_pos _ _).le]
        exact mul_le_mul_of_nonneg_left (hC s) (ptFun_pos _ _).le
    _ ≤ ∫ s, ptFun k (t + s) * C :=
        setIntegral_le_integral hi (.of_forall fun s => mul_nonneg (ptFun_pos _ _).le hC0)
    _ = _ := by
        rw [integral_mul_const, integral_add_left_eq_self (ptFun k) t]

lemma integrable_cornerRow (hk : 0 < k) (h : EvenPer L g) (hL : 0 < L) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable (fun t => cornerRow k g t * f t) (lebI 0 L) := by
  obtain ⟨C, hC⟩ := cornerRow_bound hk h hL
  exact ((intervalMeasure_volume hL).integrable hf).bdd_mul
    (aestronglyMeasurable_cornerRow h.cont _) (.of_forall hC)

/-- **The operator on `[0, L]` and the whole-line convolution** differ by two corner terms. -/
theorem qform_eq_sub_corner (hk : 0 < k) (h : EvenPer L g) (hL : 0 < L)
    (hc : Continuous fun t => ∫ s, ptKer k t s * g s) :
    qform (lebI 0 L) (ptKer k) g = ∫ t, (∫ s, ptKer k t s * g s) * g t ∂(lebI 0 L) -
      corner k L g - corner k L fun t => g (L - t) := by
  have hμ := intervalMeasure_volume hL
  have hrow : ∀ t, ∫ s, ptKer k t s * g s = cornerRow k g t +
      ∫ s, ptKer k t s * g s ∂(lebI 0 L) + cornerRow k (fun t => g (L - t)) (L - t) := by
    intro t
    have hi : Integrable fun s => ptKer k t s * g s := by
      refine (integrable_ptFun_mul hk h hL (-t)).congr (.of_forall fun s => ?_)
      simp only
      rw [ptKer_eq_ptFun, ← ptFun_neg k (t - s)]; congr 2; ring
    have h1 : ∫ s in Set.Iic 0, ptKer k t s * g s = cornerRow k g t := by
      have h2 := integral_comp_neg_Ioi (0 : ℝ) (fun s => ptKer k t s * g s)
      rw [neg_zero] at h2
      rw [← h2, cornerRow]
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only [ptKer_eq_ptFun, sub_neg_eq_add, h.even]
    have h2 : ∫ s in Set.Ioi L, ptKer k t s * g s = cornerRow k (fun t => g (L - t)) (L - t) := by
      have h3 := setIntegral_Ioi_add (fun s => ptKer k t s * g s) 0 L
      rw [zero_add] at h3
      rw [← h3, cornerRow]
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only
      rw [add_comm s L, h.reflect_eq, ptKer_eq_ptFun, ← ptFun_neg]
      congr 2; ring
    have h3 := intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Set.Iic 0))
      (hi.integrableOn (s := Set.Iic L))
    rw [← integral_lebI hL.le] at h3
    have h4 := integral_add_compl (measurableSet_Iic (a := L)) hi
    rw [Set.compl_Iic, h2] at h4
    linarith
  have hrefl : ∫ t, cornerRow k (fun t => g (L - t)) (L - t) * g t ∂(lebI 0 L) =
      corner k L fun t => g (L - t) := by
    rw [corner, integral_lebI hL.le, integral_lebI hL.le]
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := L)
      (fun t => cornerRow k (fun t => g (L - t)) t * g (L - t)) L
    rw [sub_self, sub_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [sub_sub_cancel]
  have i1 := integrable_cornerRow hk h hL h.cont
  have i2 : Integrable (fun t => cornerRow k (fun t => g (L - t)) (L - t) * g t) (lebI 0 L) := by
    obtain ⟨C, hC⟩ := cornerRow_bound hk h.reflect hL
    refine (hμ.integrable h.cont).bdd_mul ?_ (.of_forall fun t => hC (L - t))
    have h1 : Continuous fun p : ℝ × ℝ => ptFun k (L - p.1 + p.2) * g (L - p.2) := by
      have := continuous_ptFun k
      have := h.cont
      fun_prop
    exact (h1.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Set.Ioi 0))).aestronglyMeasurable
  have i3 : Integrable (fun t => (∫ s, ptKer k t s * g s) * g t) (lebI 0 L) :=
    hμ.integrable (hc.mul h.cont)
  have i4 : Integrable (fun t => (∫ s, ptKer k t s * g s) * g t - cornerRow k g t * g t)
    (lebI 0 L) := i3.sub i1
  rw [← hrefl, corner, qform, ← integral_sub i3 i1, ← integral_sub i4 i2]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [hrow t]
  ring

/-! ### The bound -/

lemma abs_ptFun_sub_le (hk : 0 < k) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |ptFun k v - ptFun k u| ≤ k / 2 * Real.exp (-(k / 2) * u) * (v - u) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Ici u) (x := u) (y := v)
    (C := k / 2 * Real.exp (-(k / 2) * u)) (fun x _ => (hasDerivAt_ptFun k x).hasDerivWithinAt)
    (fun x hx => ?_) (convex_Ici u) Set.self_mem_Ici huv
  · rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 huv)] at h
  · refine (norm_deriv_ptFun_le hk x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (ptFun_le_exp hk.le x).trans (Real.exp_le_exp.2 ?_)
    have hx' : u ≤ x := hx
    rw [abs_of_nonneg (hu.trans hx')]
    nlinarith

/-- The Cauchy-Schwarz inequality on an interval. -/
lemma integral_abs_le_sqrt {a b N : ℝ} (hab : a ≤ b) (hg : Continuous g) (hN : 0 ≤ N)
    (h : ∫ s in a..b, g s ^ 2 ≤ N ^ 2) : ∫ s in a..b, |g s| ≤ Real.sqrt (b - a) * N := by
  have hm : MemLp (fun s => |g s|) 2 (volume.restrict (Set.Ioc a b)) := by
    rcases hab.eq_or_lt with rfl | hab
    · simp
    · exact (intervalMeasure_volume hab).memLp hg.abs
  have h1 := integral_mul_sq_le (μ := volume.restrict (Set.Ioc a b)) (memLp_const (1 : ℝ)) hm
  simp only [one_mul, one_pow, sq_abs] at h1
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hab),
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab] at h1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hab)]
  exact h1.trans (mul_le_mul_of_nonneg_left h (sub_nonneg.2 hab))

/-- The part of the corner term far from the corner. -/
lemma tail_le (hk : 0 < k) (h : EvenPer L g) (hL : 0 < L) {N : ℝ} (hN : 0 ≤ N)
    (hN2 : ∫ s in (0 : ℝ)..L, g s ^ 2 ≤ N ^ 2) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun s => Real.exp (-(k / 2) * s) * |g s|) (Set.Ioi R) ∧
    ∫ s in Set.Ioi R, Real.exp (-(k / 2) * s) * |g s| ≤
      Real.sqrt (4 / k * Real.exp (-(k / 2) * R) / (1 - Real.exp (-k * L))) * N := by
  obtain ⟨C, hC⟩ := h.exists_bound hL
  have hk2 : -(k / 2) < 0 := by linarith
  have hexp : ∀ s : ℝ, Real.exp (-(k / 4) * s) ^ 2 = Real.exp (-(k / 2) * s) := fun s => by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp' : ∀ s : ℝ, Real.exp (-(k / 4) * s) * (Real.exp (-(k / 4) * s) * |g s|) =
      Real.exp (-(k / 2) * s) * |g s| := fun s => by rw [← mul_assoc, ← sq, hexp]
  obtain ⟨hi, hJ⟩ := exp_integral_le h.sq hL (fun t => sq_nonneg _) (c := k / 2) (by positivity)
  have hq : Real.exp (-(k / 2) * (2 * L)) = Real.exp (-k * L) := by congr 1; ring
  rw [hq] at hJ
  have hq1 : 0 < 1 - Real.exp (-k * L) := by
    have : Real.exp (-k * L) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  have m1 : MemLp (fun s => Real.exp (-(k / 4) * s)) 2 (volume.restrict (Set.Ioi R)) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simp_rw [hexp]
    exact integrableOn_exp_mul_Ioi hk2 R
  have hiR : IntegrableOn (fun s => Real.exp (-(k / 2) * s) * g s ^ 2) (Set.Ioi R) :=
    hi.mono_set (Set.Ioi_subset_Ioi hR)
  have m2 : MemLp (fun s => Real.exp (-(k / 4) * s) * |g s|) 2 (volume.restrict (Set.Ioi R)) := by
    have hc : Continuous fun s => Real.exp (-(k / 4) * s) * |g s| := by
      have := h.cont; fun_prop
    rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    refine hiR.congr (.of_forall fun s => ?_)
    simp only [mul_pow, hexp, sq_abs]
  refine ⟨((integrable_mul_of_sq m1 m2).congr (.of_forall hexp')), ?_⟩
  have h1 := integral_mul_sq_le m1 m2
  simp_rw [hexp', mul_pow, hexp, sq_abs] at h1
  rw [integral_exp_mul_Ioi hk2] at h1
  have h2 : ∫ s in Set.Ioi R, Real.exp (-(k / 2) * s) * g s ^ 2 ≤
      2 * N ^ 2 / (1 - Real.exp (-k * L)) := by
    rw [le_div_iff₀ hq1]
    refine le_trans (mul_le_mul_of_nonneg_right (setIntegral_mono_set hi (.of_forall fun s =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Set.Ioi_subset_Ioi hR).eventuallyLE) hq1.le) ?_
    exact hJ.trans (by linarith)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 ?_).trans (le_of_eq ?_))
  · rw [neg_div_neg_eq]; positivity
  · rw [neg_div_neg_eq]; field_simp; ring

/-- **The corner term, row by row.** The cells are `(i/q, (i+1)/q]`, `i < R q`. -/
lemma cornerRow_le (hk : 0 < k) (h : EvenPer L g) (hL : 0 < L) {N : ℝ} (hN : 0 ≤ N)
    (hN2 : ∫ s in (0 : ℝ)..L, g s ^ 2 ≤ N ^ 2) {R q : ℕ} (hq : 0 < q) (hRL : (R : ℝ) ≤ L) {t : ℝ}
    (ht : 0 ≤ t) :
    |cornerRow k g t| ≤ Real.exp (-(k / 2) * t) * ((k / 2 / q * Real.sqrt R +
      Real.sqrt (4 / k * Real.exp (-(k / 2) * R) / (1 - Real.exp (-k * L)))) * N) +
      2 ^ (-k) * ∑ i ∈ range (R * q), |∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), g s| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hK := continuous_ptFun k
  have hgc := h.cont
  have hint := integrable_ptFun_mul hk h hL t
  have h1 := intervalIntegral.integral_interval_add_Ioi (hint.integrableOn (s := Set.Ioi 0))
    (hint.integrableOn (s := Set.Ioi (R : ℝ)))
  rw [cornerRow, ← h1]
  refine (abs_add_le _ _).trans ?_
  -- the cells
  have h2 : ∫ s in (0 : ℝ)..R, ptFun k (t + s) * g s = ∑ i ∈ range (R * q),
      ∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), ptFun k (t + s) * g s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i / q : ℝ))
      fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    push_cast
    rw [zero_div, mul_div_cancel_right₀ _ hq'.ne']
  have hab : ∫ s in (0 : ℝ)..R, |g s| = ∑ i ∈ range (R * q),
      ∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), |g s| := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i / q : ℝ))
      fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    push_cast
    rw [zero_div, mul_div_cancel_right₀ _ hq'.ne']
  have h3 : ∀ i : ℕ, |∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), ptFun k (t + s) * g s| ≤
      Real.exp (-(k / 2) * t) * (k / 2 / q) *
        (∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), |g s|) +
      2 ^ (-k) * |∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), g s| := by
    intro i
    have hi0 : (0 : ℝ) ≤ i / q := by positivity
    have hle : (i / q : ℝ) ≤ ((i + 1 : ℕ) / q : ℝ) := by
      push_cast; gcongr; linarith
    have h4 : ∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), ptFun k (t + s) * g s =
        (∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ),
          (ptFun k (t + s) - ptFun k (t + i / q)) * g s) +
        ptFun k (t + i / q) * ∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), g s := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      exact intervalIntegral.integral_congr fun s _ => by ring
    rw [h4]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hle (.of_forall fun s hs => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h5 := abs_ptFun_sub_le hk (u := t + i / q) (v := t + s) (by positivity)
        (by linarith [hs.1])
      have h6 : t + s - (t + i / q) ≤ 1 / q := by
        have h7 := hs.2
        push_cast at h7
        rw [add_div] at h7
        linarith
      have h7 : Real.exp (-(k / 2) * (t + i / q)) ≤ Real.exp (-(k / 2) * t) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h8 : 0 ≤ t + s - (t + i / q) := by linarith [hs.1]
      calc _ ≤ k / 2 * Real.exp (-(k / 2) * (t + i / q)) * (t + s - (t + i / q)) := h5
        _ ≤ k / 2 * Real.exp (-(k / 2) * t) * (1 / q) := by gcongr
        _ = _ := by ring
    · rw [abs_mul, abs_of_pos (ptFun_pos _ _)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := ptKer_le hk.le (t + i / q) 0
      rwa [ptKer_eq_ptFun, sub_zero] at this
  have h4 : |∫ s in (0 : ℝ)..R, ptFun k (t + s) * g s| ≤
      Real.exp (-(k / 2) * t) * (k / 2 / q) * (Real.sqrt R * N) +
      2 ^ (-k) * ∑ i ∈ range (R * q), |∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), g s| := by
    rw [h2]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h3 i).trans ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hab]
    gcongr
    have h5 := integral_abs_le_sqrt (a := 0) (b := R) hR0 hgc hN (by
      refine le_trans ?_ hN2
      exact intervalIntegral.integral_mono_interval le_rfl hR0 hRL (.of_forall fun s => sq_nonneg _)
        ((hgc.pow 2).intervalIntegrable _ _))
    rwa [sub_zero] at h5
  -- the tail
  obtain ⟨hti, htl⟩ := tail_le hk h hL hN hN2 hR0
  have h5 : |∫ s in Set.Ioi (R : ℝ), ptFun k (t + s) * g s| ≤ Real.exp (-(k / 2) * t) *
      (Real.sqrt (4 / k * Real.exp (-(k / 2) * R) / (1 - Real.exp (-k * L))) * N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left htl (Real.exp_pos _).le)
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hti.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := hR0.trans (le_of_lt hs)
    rw [norm_mul, Real.norm_of_nonneg (ptFun_pos _ _).le, Real.norm_eq_abs, ← mul_assoc,
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right ((ptFun_le_exp hk.le _).trans (le_of_eq ?_)) (abs_nonneg _)
    rw [abs_of_nonneg (by linarith)]
    congr 1; ring
  refine (add_le_add h4 h5).trans (le_of_eq ?_)
  ring

/-- **The corner term is small** up to finitely many linear functionals, whose number does not
depend on `L`. -/
theorem corner_bound (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ R q : ℕ, 0 < q ∧ 0 < R ∧ ∀ L : ℝ, (R : ℝ) ≤ L → ∀ g, EvenPer L g → ∀ N : ℝ, 0 ≤ N →
      ∫ s in (0 : ℝ)..L, g s ^ 2 ≤ N ^ 2 → |corner k L g| ≤ ε * N ^ 2 + 2 ^ (-k) *
        (∑ i ∈ range (R * q), |∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), g s|) *
          (Real.sqrt L * N) := by
  have hq1 : 0 < 1 - Real.exp (-k) := by
    have : Real.exp (-k) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  set e := ε * Real.sqrt k / 2 with he
  have he0 : 0 < e := by have := Real.sqrt_pos.2 hk; positivity
  -- the choice of `R`
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℕ, 0 < R ∧
      Real.sqrt (4 / k * Real.exp (-(k / 2) * R) / (1 - Real.exp (-k))) ≤ e := by
    have h1 : Tendsto (fun R : ℕ => Real.sqrt (4 / k * Real.exp (-(k / 2) * R) /
        (1 - Real.exp (-k)))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun R : ℕ => Real.exp (-(k / 2) * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
      have h3 := ((h2.const_mul (4 / k)).div_const (1 - Real.exp (-k))).sqrt
      simpa using h3
    obtain ⟨R, h2, h3⟩ := ((h1.eventually (ge_mem_nhds he0)).and (eventually_gt_atTop 0)).exists
    exact ⟨R, h3, h2⟩
  -- the choice of `q`
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℕ, 0 < q ∧ k / 2 / q * Real.sqrt R ≤ e := by
    have h1 : Tendsto (fun q : ℕ => k / 2 / q * Real.sqrt R) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (k / 2)).mul_const (Real.sqrt R)
    obtain ⟨q, h2, h3⟩ := ((h1.eventually (ge_mem_nhds he0)).and (eventually_gt_atTop 0)).exists
    exact ⟨q, h3, h2⟩
  refine ⟨R, q, hq0, hR0, fun L hRL g h N hN hN2 => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR0
  have hL1 : 1 ≤ L := hR1.trans hRL
  have hL : 0 < L := by linarith
  have hμ := intervalMeasure_volume hL
  have hgc := h.cont
  set S := ∑ i ∈ range (R * q), |∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), g s| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => abs_nonneg _
  set D := 2 * e * N with hD
  have hrow : ∀ t, 0 ≤ t → |cornerRow k g t| ≤ Real.exp (-(k / 2) * t) * D + 2 ^ (-k) * S := by
    intro t ht
    refine (cornerRow_le hk h hL hN hN2 hq0 hRL ht).trans ?_
    have h1 : Real.sqrt (4 / k * Real.exp (-(k / 2) * R) / (1 - Real.exp (-k * L))) ≤ e := by
      refine le_trans (Real.sqrt_le_sqrt ?_) hR
      have h2 : Real.exp (-k * L) ≤ Real.exp (-k) := Real.exp_le_exp.2 (by nlinarith)
      gcongr
    have h3 : (k / 2 / q * Real.sqrt R +
        Real.sqrt (4 / k * Real.exp (-(k / 2) * R) / (1 - Real.exp (-k * L)))) * N ≤ D := by
      rw [hD]
      exact mul_le_mul_of_nonneg_right (by linarith) hN
    gcongr
  have i1 : Integrable (fun t => Real.exp (-(k / 2) * t) * |g t|) (lebI 0 L) :=
    hμ.integrable (by fun_prop)
  have i2 : Integrable (fun t => |g t|) (lebI 0 L) := hμ.integrable (by fun_prop)
  have h1 : |corner k L g| ≤ ∫ t, (D * (Real.exp (-(k / 2) * t) * |g t|) + 2 ^ (-k) * S * |g t|)
      ∂(lebI 0 L) := by
    rw [corner, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((i1.const_mul D).add (i2.const_mul (2 ^ (-k) * S))) ?_
    filter_upwards [hμ.ae_mem] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ (Real.exp (-(k / 2) * t) * D + 2 ^ (-k) * S) * |g t| :=
          mul_le_mul_of_nonneg_right (hrow t ht.1) (abs_nonneg _)
      _ = _ := by ring
  rw [integral_add (i1.const_mul D) (i2.const_mul _), integral_const_mul, integral_const_mul] at h1
  have h2 : ∫ t, |g t| ∂(lebI 0 L) ≤ Real.sqrt L * N := by
    have := integral_abs_le_sqrt hL.le hgc hN hN2
    rwa [sub_zero, ← integral_lebI hL.le] at this
  have h3 : ∫ t, Real.exp (-(k / 2) * t) * |g t| ∂(lebI 0 L) ≤ (Real.sqrt k)⁻¹ * N := by
    have h4 := integral_mul_sq_le (μ := lebI 0 L)
      (hμ.memLp (by fun_prop : Continuous fun t : ℝ => Real.exp (-(k / 2) * t)))
      (hμ.memLp hgc.abs)
    have h5 : ∫ t, Real.exp (-(k / 2) * t) ^ 2 ∂(lebI 0 L) ≤ k⁻¹ := by
      have h6 : ∀ t : ℝ, Real.exp (-(k / 2) * t) ^ 2 = Real.exp (-k * t) := fun t => by
        rw [sq, ← Real.exp_add]; congr 1; ring
      simp_rw [h6]
      refine (setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hk) 0)
        (.of_forall fun t => (Real.exp_pos _).le) (Set.Ioc_subset_Ioi_self).eventuallyLE).trans
        (le_of_eq ?_)
      rw [integral_exp_mul_Ioi (neg_lt_zero.2 hk), mul_zero, Real.exp_zero]
      rw [neg_div_neg_eq, one_div]
    simp only [sq_abs] at h4
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, inv_pow, Real.sq_sqrt hk.le]
    refine h4.trans (mul_le_mul h5 ?_ (integral_nonneg fun t => sq_nonneg _) (by positivity))
    rwa [integral_lebI hL.le]
  refine h1.trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    have := (Real.sqrt_pos.2 hk).ne'
    rw [hD, he]; field_simp
  · exact mul_le_mul_of_nonneg_left h2 (by positivity)

end EichlerKernel
