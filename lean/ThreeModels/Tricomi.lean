/-
"Three Models, One Forcing": the confluent function behind Whittaker's `W_{κ,μ}`.

For `Re p > 0` the function `V(p,c,t) = Γ(p)^{-1} ∫_0^∞ s^{p-1} (1+s)^c e^{-ts} ds` is Tricomi's
`U(p, p+c+1, t)`. One integration by parts gives `V(p,c,t) = t V(p+1,c,t) - c V(p+1,c-1,t)`, and
this relation defines `V` for every complex `p`. All further relations are linear, so they follow
for every `p` from the case `Re p > 0`: a second relation between neighbours, the derivative in `t`,
the limit of `t^p V(p,c,t)` as `t → ∞`, and the Mellin transform of `e^{-t} V(p,c,t)`.

Mathlib has no confluent hypergeometric functions.
-/
import ThreeModels.Laplace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology

/-! ### The integral for `Re p > 0` -/

/-- The integrand `s^{p-1} (1+s)^c e^{-ts}`. -/
noncomputable def uInt (p c : ℂ) (t s : ℝ) : ℂ :=
  (s : ℂ) ^ (p - 1) * ((1 + s : ℝ) : ℂ) ^ c * exp (-(t * s))

lemma one_add_rpow_le_exp (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → (1 + s) ^ γ ≤ C * Real.exp (δ * s) := by
  rcases le_or_gt γ 0 with hγ | hγ
  · refine ⟨1, one_pos, fun s hs => ?_⟩
    have h1 : (1 + s) ^ γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hγ
    have h2 : 1 ≤ Real.exp (δ * s) := Real.one_le_exp (by positivity)
    linarith
  · set ε := min 1 (δ / γ) with hε
    have h0 : 0 < ε := lt_min one_pos (by positivity)
    have h1 : ε ≤ 1 := min_le_left _ _
    have h2 : ε * γ ≤ δ := by
      have := min_le_right 1 (δ / γ)
      calc ε * γ ≤ δ / γ * γ := mul_le_mul_of_nonneg_right this hγ.le
        _ = δ := div_mul_cancel₀ _ hγ.ne'
    refine ⟨(ε⁻¹) ^ γ, by positivity, fun s hs => ?_⟩
    have h3 : 1 + s ≤ ε⁻¹ * Real.exp (ε * s) := by
      rw [inv_mul_eq_div, le_div_iff₀ h0]
      nlinarith [Real.add_one_le_exp (ε * s)]
    calc (1 + s) ^ γ ≤ (ε⁻¹ * Real.exp (ε * s)) ^ γ :=
          Real.rpow_le_rpow (by linarith) h3 hγ.le
      _ = (ε⁻¹) ^ γ * Real.exp (ε * γ * s) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
          ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)

lemma norm_uInt {p c : ℂ} {t s : ℝ} (hs : 0 < s) :
    ‖uInt p c t s‖ = s ^ (p.re - 1) * (1 + s) ^ c.re * Real.exp (-(t * s)) := by
  rw [uInt, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs,
    norm_cpow_eq_rpow_re_of_pos (by linarith), norm_exp]
  simp

lemma norm_uInt_le {p c : ℂ} {δ : ℝ} (hδ : 0 < δ) : ∃ C, 0 < C ∧ ∀ t s : ℝ, 2 * δ ≤ t → 0 < s →
    ‖uInt p c t s‖ ≤ C * (s ^ (p.re - 1) * Real.exp (-(δ * s))) := by
  obtain ⟨C, hC, h⟩ := one_add_rpow_le_exp c.re hδ
  refine ⟨C, hC, fun t s ht hs => ?_⟩
  rw [norm_uInt hs]
  have h1 := h s hs.le
  have h2 : Real.exp (δ * s) * Real.exp (-(t * s)) ≤ Real.exp (-(δ * s)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : 0 ≤ s ^ (p.re - 1) := by positivity
  calc s ^ (p.re - 1) * (1 + s) ^ c.re * Real.exp (-(t * s))
      ≤ s ^ (p.re - 1) * (C * Real.exp (δ * s)) * Real.exp (-(t * s)) := by gcongr
    _ = C * (s ^ (p.re - 1) * (Real.exp (δ * s) * Real.exp (-(t * s)))) := by ring
    _ ≤ _ := by gcongr

lemma continuousOn_uInt (p c : ℂ) (t : ℝ) : ContinuousOn (uInt p c t) (Ioi 0) := by
  refine ContinuousOn.mul (ContinuousOn.mul (fun s hs => ?_) fun s hs => ?_) (by fun_prop)
  · exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hs))).continuousWithinAt
  · have hs : 0 < s := hs
    refine ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.comp (f := fun s : ℝ => 1 + s)
      (continuousAt_ofReal_cpow_const (1 + s) c (Or.inr (by linarith))) (by fun_prop)

lemma aesm_uInt (p c : ℂ) (t : ℝ) :
    AEStronglyMeasurable (uInt p c t) (volume.restrict (Ioi 0)) :=
  (continuousOn_uInt p c t).aestronglyMeasurable measurableSet_Ioi

lemma integrableOn_uInt {p : ℂ} (c : ℂ) {t : ℝ} (hp : 0 < p.re) (ht : 0 < t) :
    IntegrableOn (uInt p c t) (Ioi 0) := by
  obtain ⟨C, -, h⟩ := norm_uInt_le (p := p) (c := c) (half_pos ht)
  refine ((integrableOn_rpow_exp hp (half_pos ht)).const_mul C).mono' (aesm_uInt p c t) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact h t s (by linarith) hs

lemma hasDerivAt_ofReal_cpow {r : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ r) (r * (x : ℂ) ^ (r - 1)) x := by
  have h := (hasDerivAt_id (x : ℂ)).cpow_const (c := r) (Or.inl (by simpa using hx))
  simpa using h.comp_ofReal

lemma uInt_succ {p c : ℂ} {t s : ℝ} (hs : 0 < s) : uInt (p + 1) c t s = s * uInt p c t s := by
  have h : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  rw [uInt, uInt, show p + 1 - 1 = (p - 1) + 1 by ring, cpow_add _ _ h, cpow_one]
  ring

lemma uInt_sub_one {p c : ℂ} {t s : ℝ} (hs : 0 < s) :
    uInt p c t s = uInt p (c - 1) t s + uInt (p + 1) (c - 1) t s := by
  have h : ((1 + s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  rw [uInt_succ hs, uInt, uInt, show c = (c - 1) + 1 by ring, cpow_add _ _ h, cpow_one]
  push_cast
  ring_nf

/-- One integration by parts. -/
lemma integral_uInt_succ {p : ℂ} (c : ℂ) {t : ℝ} (hp : 0 < p.re) (ht : 0 < t) :
    p * ∫ s in Ioi (0 : ℝ), uInt p c t s =
      t * (∫ s in Ioi (0 : ℝ), uInt (p + 1) c t s) -
        c * ∫ s in Ioi (0 : ℝ), uInt (p + 1) (c - 1) t s := by
  have hp1 : 0 < (p + 1).re := by simp; linarith
  have i0 := (integrableOn_uInt c hp ht).const_mul p
  have i1 := (integrableOn_uInt c hp1 ht).const_mul (t : ℂ)
  have i2 := (integrableOn_uInt (c - 1) hp1 ht).const_mul c
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (uInt (p + 1) c t)
      (p * uInt p c t s + c * uInt (p + 1) (c - 1) t s - t * uInt (p + 1) c t s) s := by
    intro s hs
    have hs : 0 < s := hs
    have h1 := hasDerivAt_ofReal_cpow (r := p + 1 - 1) hs
    have h2 : HasDerivAt (fun y : ℝ => ((1 + y : ℝ) : ℂ) ^ c)
        (c * ((1 + s : ℝ) : ℂ) ^ (c - 1)) s :=
      (hasDerivAt_ofReal_cpow (r := c) (x := 1 + s) (by linarith)).comp_const_add 1 s
    have h3 : HasDerivAt (fun y : ℝ => exp (-((t : ℂ) * y))) (exp (-((t : ℂ) * s)) * -t) s := by
      have h : HasDerivAt (fun y : ℝ => -((t : ℂ) * y)) (-(t : ℂ)) s := by
        simpa using ((hasDerivAt_id' s).ofReal_comp.const_mul (t : ℂ)).fun_neg
      exact h.cexp
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    have e : (s : ℂ) ^ (p + 1 - 1 - 1) = (s : ℂ) ^ (p - 1) := by congr 1; ring
    simp only [uInt, e, Pi.mul_apply]
    ring_nf
  have hc : ContinuousWithinAt (uInt (p + 1) c t) (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) (by fun_prop)
    · exact continuousAt_ofReal_cpow_const _ _ (Or.inl (by simpa using hp))
    · exact ContinuousAt.comp (f := fun s : ℝ => 1 + s)
        (continuousAt_ofReal_cpow_const (1 + 0) c (Or.inr (by norm_num))) (by fun_prop)
  have hinf : Tendsto (uInt (p + 1) c t) atTop (𝓝 0) := by
    obtain ⟨C, -, h⟩ := norm_uInt_le (p := p + 1) (c := c) (half_pos ht)
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((p + 1).re - 1) _
      (half_pos ht)).const_mul C
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop 0] with s hs
    simpa [neg_mul] using h t s (by linarith) hs
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd ((i0.add i2).sub i1) hinf
  have h0 : uInt (p + 1) c t 0 = 0 := by
    rw [uInt, ofReal_zero, zero_cpow, zero_mul, zero_mul]
    intro h; rw [add_sub_cancel_right] at h; rw [h] at hp; simp at hp
  rw [h0, sub_zero] at h
  have e : ∫ s in Ioi (0 : ℝ), (p * uInt p c t s + c * uInt (p + 1) (c - 1) t s -
      t * uInt (p + 1) c t s) = p * (∫ s in Ioi (0 : ℝ), uInt p c t s) +
      c * (∫ s in Ioi (0 : ℝ), uInt (p + 1) (c - 1) t s) -
      t * ∫ s in Ioi (0 : ℝ), uInt (p + 1) c t s := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add i0 i2]
    exact integral_sub (i0.add i2) i1
  rw [e] at h
  linear_combination h

/-! ### The function for every `p` -/

/-- `V` after `m` integrations by parts. It is the right value for `Re p > -m`. -/
noncomputable def level : ℕ → ℂ → ℂ → ℝ → ℂ
  | 0, p, c, t => (Gamma p)⁻¹ * ∫ s in Ioi (0 : ℝ), uInt p c t s
  | m + 1, p, c, t => t * level m (p + 1) c t - c * level m (p + 1) (c - 1) t

/-- The function `V(p,c,t)`, which is Tricomi's `U(p, p+c+1, t)`: for `Re p > 0` it is
`Γ(p)^{-1} ∫_0^∞ s^{p-1} (1+s)^c e^{-ts} ds`, and in general the result of the least number of
integrations by parts that makes the integrals converge. -/
noncomputable def tricomi (p c : ℂ) (t : ℝ) : ℂ := level ⌊1 - p.re⌋₊ p c t

lemma level_succ_eq : ∀ (m : ℕ) {p : ℂ} (c : ℂ) {t : ℝ}, 0 < t → 0 < p.re + m →
    level (m + 1) p c t = level m p c t
  | 0, p, c, t, ht, hp => by
    have hp : 0 < p.re := by simpa using hp
    have hp0 : p ≠ 0 := fun h => by simp [h] at hp
    have h := integral_uInt_succ c hp ht
    have hG : Gamma p ≠ 0 := Gamma_ne_zero_of_re_pos hp
    simp only [level]
    rw [Gamma_add_one _ hp0]
    field_simp
    linear_combination -h
  | m + 1, p, c, t, ht, hp => by
    have hp1 : 0 < (p + 1).re + m := by push_cast at hp; simp; linarith
    rw [level, level_succ_eq m c ht hp1, level_succ_eq m (c - 1) ht hp1]
    rfl

lemma level_add (m n : ℕ) {p : ℂ} (c : ℂ) {t : ℝ} (ht : 0 < t) (hp : 0 < p.re + m) :
    level (m + n) p c t = level m p c t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := Nat.cast_nonneg (α := ℝ) n
    rw [← add_assoc, level_succ_eq _ c ht (by push_cast; linarith), ih]

lemma floor_pos (p : ℂ) : 0 < p.re + (⌊1 - p.re⌋₊ : ℝ) := by
  have := Nat.lt_floor_add_one (1 - p.re)
  linarith

/-- Every sufficient number of integrations by parts gives the same value. -/
theorem tricomi_eq_level (m : ℕ) {p : ℂ} (c : ℂ) {t : ℝ} (ht : 0 < t) (hp : 0 < p.re + m) :
    tricomi p c t = level m p c t := by
  rw [tricomi, ← level_add _ m c ht (floor_pos p), add_comm, level_add _ _ c ht hp]

theorem tricomi_of_pos {p : ℂ} (c : ℂ) {t : ℝ} (ht : 0 < t) (hp : 0 < p.re) :
    tricomi p c t = (Gamma p)⁻¹ * ∫ s in Ioi (0 : ℝ), uInt p c t s :=
  tricomi_eq_level 0 c ht (by simpa using hp)

/-- The relation of the integration by parts, for every `p`. -/
theorem tricomi_step (p c : ℂ) {t : ℝ} (ht : 0 < t) :
    tricomi p c t = t * tricomi (p + 1) c t - c * tricomi (p + 1) (c - 1) t := by
  set m := ⌊1 - p.re⌋₊
  have h := floor_pos p
  have h1 : 0 < (p + 1).re + m := by simp only [add_re, one_re]; linarith
  rw [tricomi_eq_level (m + 1) c ht (by push_cast; linarith), tricomi_eq_level m c ht h1,
    tricomi_eq_level m (c - 1) ht h1, level]

/-- A property of all pairs `(p,c)` holds if it holds for `Re p > 0` and passes from `p+1` to
`p`. -/
theorem half_plane_induction {P : ℂ → ℂ → Prop} (h0 : ∀ p c : ℂ, 0 < p.re → P p c)
    (h1 : ∀ p c, (∀ c', P (p + 1) c') → P p c) (p c : ℂ) : P p c := by
  have h : ∀ (m : ℕ) (p c : ℂ), 0 < p.re + m → P p c := by
    intro m
    induction m with
    | zero => intro p c hp; exact h0 p c (by simpa using hp)
    | succ m ih =>
      intro p c hp
      refine h1 p c fun c' => ih _ _ ?_
      push_cast at hp; simp; linarith
  exact h _ p c (floor_pos p)

/-- The relation from `(1+s)^c = (1+s)^{c-1} (1+s)`. -/
theorem tricomi_step' (p c : ℂ) {t : ℝ} (ht : 0 < t) :
    tricomi p c t = tricomi p (c - 1) t + p * tricomi (p + 1) (c - 1) t := by
  refine half_plane_induction (P := fun p c =>
    tricomi p c t = tricomi p (c - 1) t + p * tricomi (p + 1) (c - 1) t) ?_ ?_ p c
  · intro p c hp
    have hp1 : 0 < (p + 1).re := by simp; linarith
    have hp0 : p ≠ 0 := fun h => by simp [h] at hp
    have hG : Gamma p ≠ 0 := Gamma_ne_zero_of_re_pos hp
    rw [tricomi_of_pos _ ht hp, tricomi_of_pos _ ht hp, tricomi_of_pos _ ht hp1,
      setIntegral_congr_fun measurableSet_Ioi fun s hs => uInt_sub_one hs,
      integral_add (integrableOn_uInt _ hp ht) (integrableOn_uInt _ hp1 ht), Gamma_add_one _ hp0]
    field_simp
  · intro p c ih
    have e1 := tricomi_step p c ht
    have e2 := tricomi_step p (c - 1) ht
    have e3 := tricomi_step (p + 1) (c - 1) ht
    have e4 := ih c
    have e5 := ih (c - 1)
    linear_combination e1 - e2 + t * e4 - (p + 1) * e3 - (c - 1) * e5

/-! ### The derivative in `t` -/

lemma hasDerivAt_integral_uInt {p : ℂ} (c : ℂ) {t : ℝ} (hp : 0 < p.re) (ht : 0 < t) :
    HasDerivAt (fun t => ∫ s in Ioi (0 : ℝ), uInt p c t s)
      (-∫ s in Ioi (0 : ℝ), uInt (p + 1) c t s) t := by
  have hp1 : 0 < (p + 1).re := by simp; linarith
  have h4 : 0 < t / 4 := by linarith
  obtain ⟨C, -, h⟩ := norm_uInt_le (p := p + 1) (c := c) h4
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t s => uInt p c t s) (F' := fun t s => -uInt (p + 1) c t s)
    (bound := fun s => C * (s ^ ((p + 1).re - 1) * Real.exp (-(t / 4 * s))))
    (Ioi_mem_nhds (by linarith : t / 2 < t)) (Eventually.of_forall fun u => aesm_uInt p c u)
    (integrableOn_uInt c hp ht) (aesm_uInt (p + 1) c t).neg ?_
    ((integrableOn_rpow_exp hp1 h4).const_mul C) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs u hu
    have hu : t / 2 < u := hu
    rw [norm_neg]
    exact h u s (by linarith) hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs u _
    rw [uInt_succ hs]
    have h1 : HasDerivAt (fun y : ℝ => -((y : ℂ) * s)) (-(s : ℂ)) u := by
      simpa using ((hasDerivAt_id' u).ofReal_comp.mul_const (s : ℂ)).fun_neg
    refine (h1.cexp.const_mul ((s : ℂ) ^ (p - 1) * ((1 + s : ℝ) : ℂ) ^ c)).congr_deriv ?_
    rw [uInt]
    ring

/-- `∂_t V(p,c,t) = -p V(p+1,c,t)`. -/
theorem hasDerivAt_tricomi (p c : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (tricomi p c) (-(p * tricomi (p + 1) c t)) t := by
  refine half_plane_induction (P := fun p c =>
    ∀ t : ℝ, 0 < t → HasDerivAt (tricomi p c) (-(p * tricomi (p + 1) c t)) t) ?_ ?_ p c t ht
  · intro p c hp t ht
    have hp1 : 0 < (p + 1).re := by simp; linarith
    have hp0 : p ≠ 0 := fun h => by simp [h] at hp
    have hG : Gamma p ≠ 0 := Gamma_ne_zero_of_re_pos hp
    refine (((hasDerivAt_integral_uInt c hp ht).const_mul (Gamma p)⁻¹).congr_of_eventuallyEq
      ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with u hu using tricomi_of_pos c hu hp
    · rw [tricomi_of_pos _ ht hp1, Gamma_add_one _ hp0]
      field_simp
  · intro p c ih t ht
    have h1 := ((hasDerivAt_id' t).ofReal_comp.mul (ih c t ht)).sub
      ((ih (c - 1) t ht).const_mul c)
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with u hu using tricomi_step p c hu
    · have e := tricomi_step (p + 1) c ht
      push_cast
      linear_combination (p + 1) * e

/-! ### The limit at infinity -/

lemma tendsto_integral_uInt {p : ℂ} (c : ℂ) (hp : 0 < p.re) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ p * ∫ s in Ioi (0 : ℝ), uInt p c t s) atTop
      (𝓝 (Gamma p)) := by
  have e : ∀ t : ℝ, 0 < t → (t : ℂ) ^ p * ∫ s in Ioi (0 : ℝ), uInt p c t s =
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (p - 1) * ((1 + x / t : ℝ) : ℂ) ^ c * exp (-(1 * x)) := by
    intro t ht
    have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have h := integral_comp_mul_left_Ioi
      (fun x : ℝ => (x : ℂ) ^ (p - 1) * ((1 + x / t : ℝ) : ℂ) ^ c * exp (-(1 * x))) 0 ht
    rw [mul_zero, real_smul, eq_comm, ofReal_inv, inv_mul_eq_iff_eq_mul₀ h0] at h
    rw [h, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs : 0 < s := hs
    rw [uInt, ofReal_mul, mul_cpow_ofReal_nonneg ht.le hs.le, mul_div_cancel_left₀ _ ht.ne',
      show (t : ℂ) ^ p = t * (t : ℂ) ^ (p - 1) by
        rw [show p = (p - 1) + 1 by ring, cpow_add _ _ h0, cpow_one]; ring_nf]
    push_cast
    rw [one_mul]
    ring
  have hG : Gamma p = ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (p - 1) * 1 * exp (-(1 * x)) := by
    have h := laplace_cpow hp (r := 1) (by simp)
    rw [one_cpow, one_mul] at h
    simp only [mul_one]
    exact h.symm
  rw [hG]
  refine Tendsto.congr' (f₁ := fun t : ℝ => ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (p - 1) *
    ((1 + x / t : ℝ) : ℂ) ^ c * exp (-(1 * x))) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht using (e t ht).symm
  obtain ⟨C, hC, h⟩ := one_add_rpow_le_exp |c.re| (δ := 1 / 2) (by norm_num)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * (x ^ (p.re - 1) * Real.exp (-(1 / 2 * x)))) ?_ ?_
    ((integrableOn_rpow_exp hp (by norm_num)).const_mul C) ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (ContinuousOn.mul (fun s hs => ?_) fun s hs => ?_) (by fun_prop)
    · exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hs))).continuousWithinAt
    · have hs : 0 < s := hs
      refine ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.comp (f := fun s : ℝ => 1 + s / t)
        (continuousAt_ofReal_cpow_const (1 + s / t) c (Or.inr (by positivity))) (by fun_prop)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : 0 < x := hx
    have h0 : 0 < 1 + x / t := by positivity
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_cpow_eq_rpow_re_of_pos h0,
      norm_exp]
    have h1 : (1 + x / t) ^ c.re ≤ (1 + x) ^ |c.re| := by
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith [div_pos hx (by linarith : 0 < t)])
        (le_abs_self _)).trans (Real.rpow_le_rpow h0.le ?_ (abs_nonneg _))
      have := div_le_self hx.le ht
      linarith
    have h2 := h1.trans (h x hx.le)
    have h3 : Real.exp (1 / 2 * x) * Real.exp (-x) = Real.exp (-(1 / 2 * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : (-(1 * (x : ℂ))).re = -x := by simp
    rw [h4, sub_re, one_re, ← h3]
    calc x ^ (p.re - 1) * (1 + x / t) ^ c.re * Real.exp (-x)
        ≤ x ^ (p.re - 1) * (C * Real.exp (1 / 2 * x)) * Real.exp (-x) := by gcongr
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1 : Tendsto (fun t : ℝ => 1 + x / t) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).const_add 1
    have h2 := (continuousAt_ofReal_cpow_const (1 + 0) c (Or.inr (by norm_num))).tendsto.comp h1
    rw [add_zero, ofReal_one, one_cpow] at h2
    exact (h2.const_mul _).mul_const _

/-- `t^p V(p,c,t) → 1` as `t → ∞`, for every `p` and `c`. -/
theorem tendsto_tricomi (p c : ℂ) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ p * tricomi p c t) atTop (𝓝 1) := by
  refine half_plane_induction (P := fun p c =>
    Tendsto (fun t : ℝ => (t : ℂ) ^ p * tricomi p c t) atTop (𝓝 1)) ?_ ?_ p c
  · intro p c hp
    have hG : Gamma p ≠ 0 := Gamma_ne_zero_of_re_pos hp
    have h := (tendsto_integral_uInt c hp).const_mul (Gamma p)⁻¹
    rw [inv_mul_cancel₀ hG] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [tricomi_of_pos c ht hp]
    ring
  · intro p c ih
    have h0 : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      rw [← ofReal_zero]
      exact (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have h := (ih c).sub ((h0.const_mul c).mul (ih (c - 1)))
    rw [mul_zero, zero_mul, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    rw [tricomi_step p c ht, cpow_add _ _ ht0, cpow_one, ofReal_inv]
    field_simp

/-- `V(0,c,t) = 1`: its derivative vanishes and its limit is `1`. -/
theorem tricomi_zero (c : ℂ) {t : ℝ} (ht : 0 < t) : tricomi 0 c t = 1 := by
  have h1 : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (tricomi 0 c) 0 u := fun u hu => by
    simpa using hasDerivAt_tricomi 0 c hu
  have h2 : ∀ u ∈ Ioi (0 : ℝ), tricomi 0 c u = tricomi 0 c t := fun u hu =>
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
      (fun v hv => (h1 v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (h1 v hv).deriv) hu ht
  have h3 := tendsto_tricomi 0 c
  refine tendsto_nhds_unique (Tendsto.congr' ?_ h3) tendsto_const_nhds |>.symm
  filter_upwards [eventually_gt_atTop 0] with u hu
  simp [h2 u hu]

/-! ### The Mellin transform -/

lemma continuousOn_mellin_prod (p c q : ℂ) : ContinuousOn
    (fun z : ℝ × ℝ => (z.1 : ℂ) ^ (q - 1) * exp (-z.1) * uInt p c z.1 z.2)
    (Ioi 0 ×ˢ Ioi 0) := by
  intro z hz
  have h1 : 0 < z.1 := hz.1
  have h2 : 0 < z.2 := hz.2
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.mul (ContinuousAt.mul ?_ (by fun_prop))
    (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) (by fun_prop))
  · exact ContinuousAt.comp (f := fun z : ℝ × ℝ => z.1)
      (continuousAt_ofReal_cpow_const z.1 _ (Or.inr h1.ne')) (by fun_prop)
  · exact ContinuousAt.comp (f := fun z : ℝ × ℝ => z.2)
      (continuousAt_ofReal_cpow_const z.2 _ (Or.inr h2.ne')) (by fun_prop)
  · exact ContinuousAt.comp (f := fun z : ℝ × ℝ => 1 + z.2)
      (continuousAt_ofReal_cpow_const (1 + z.2) c (Or.inr (by linarith))) (by fun_prop)

lemma mellin_prod_eq (p c q : ℂ) (t s : ℝ) :
    (t : ℂ) ^ (q - 1) * exp (-t) * uInt p c t s = ((s : ℂ) ^ (p - 1) * ((1 + s : ℝ) : ℂ) ^ c) *
      ((t : ℂ) ^ (q - 1) * exp (-(((1 + s : ℝ) : ℂ) * t))) := by
  have : exp (-(((1 + s : ℝ) : ℂ) * t)) = exp (-t) * exp (-(t * s)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [this, uInt]
  ring

lemma integrable_mellin_prod {p c q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re)
    (h : 0 < (q - c - p).re) : Integrable
    (fun z : ℝ × ℝ => (z.1 : ℂ) ^ (q - 1) * exp (-z.1) * uInt p c z.1 z.2)
    ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm : AEStronglyMeasurable
      (fun z : ℝ × ℝ => (z.1 : ℂ) ^ (q - 1) * exp (-z.1) * uInt p c z.1 z.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    exact (continuousOn_mellin_prod p c q).aestronglyMeasurable
      (measurableSet_Ioi.prod measurableSet_Ioi)
  rw [integrable_prod_iff' hm]
  have h1 : ∀ s : ℝ, 0 < s → 0 < (((1 + s : ℝ) : ℂ)).re := fun s hs => by
    rw [ofReal_re]; linarith
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [mellin_prod_eq]
    exact (integrableOn_cpow_exp hq (h1 s hs)).const_mul _
  · have hr : 0 < ((q.re - c.re - p.re : ℝ) : ℂ).re := by simpa using h
    have hp' : 0 < ((p.re : ℝ) : ℂ).re := by simpa using hp
    refine ((integrableOn_beta hp' hr).norm.const_mul (Real.Gamma q.re)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs : 0 < s := hs
    have h2 : 0 < 1 + s := by linarith
    simp only [mellin_prod_eq]
    have e : ∀ t ∈ Ioi (0 : ℝ), ‖((s : ℂ) ^ (p - 1) * ((1 + s : ℝ) : ℂ) ^ c) *
        ((t : ℂ) ^ (q - 1) * exp (-(((1 + s : ℝ) : ℂ) * t)))‖ =
        (s ^ (p.re - 1) * (1 + s) ^ c.re) * (t ^ (q.re - 1) * Real.exp (-((1 + s) * t))) := by
      intro t ht
      rw [norm_mul, norm_cpow_exp ht, norm_mul, norm_cpow_eq_rpow_re_of_pos hs,
        norm_cpow_eq_rpow_re_of_pos h2, sub_re, one_re, ofReal_re]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hq h2, norm_mul, norm_cpow_eq_rpow_re_of_pos hs,
      norm_cpow_eq_rpow_re_of_pos h2, one_div, Real.inv_rpow h2.le, ← Real.rpow_neg h2.le]
    simp only [sub_re, one_re, ofReal_re, neg_re, add_re]
    rw [show -(p.re + (q.re - c.re - p.re)) = c.re + -q.re by ring, Real.rpow_add h2]
    ring

/-- **The Mellin transform** of `e^{-t} V(p,c,t)`, for every `p` and `c`:
`∫_0^∞ t^{q-1} e^{-t} V(p,c,t) dt = Γ(q) Γ(q-c-p) / Γ(q-c)`. -/
theorem mellin_tricomi (p c : ℂ) : ∀ q : ℂ, 0 < q.re → 0 < (q - c - p).re →
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (q - 1) * exp (-t) * tricomi p c t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (q - 1) * exp (-t) * tricomi p c t =
      Gamma q * Gamma (q - c - p) / Gamma (q - c) := by
  refine half_plane_induction (P := fun p c => ∀ q : ℂ, 0 < q.re → 0 < (q - c - p).re →
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (q - 1) * exp (-t) * tricomi p c t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (q - 1) * exp (-t) * tricomi p c t =
      Gamma q * Gamma (q - c - p) / Gamma (q - c)) ?_ ?_ p c
  · intro p c hp q hq h
    have hG : Gamma p ≠ 0 := Gamma_ne_zero_of_re_pos hp
    have hi := integrable_mellin_prod hp hq h
    have e : ∀ t ∈ Ioi (0 : ℝ), (Gamma p)⁻¹ * (∫ s in Ioi (0 : ℝ),
        (t : ℂ) ^ (q - 1) * exp (-t) * uInt p c t s) =
        (t : ℂ) ^ (q - 1) * exp (-t) * tricomi p c t := by
      intro t ht
      rw [integral_const_mul, tricomi_of_pos c ht hp]
      ring
    refine ⟨IntegrableOn.congr_fun (hi.integral_prod_left.const_mul (Gamma p)⁻¹) e
      measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_integral_swap hi]
    have e2 : ∀ s ∈ Ioi (0 : ℝ), (∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (q - 1) * exp (-t) * uInt p c t s) =
        Gamma q * ((s : ℂ) ^ (p - 1) * ((1 + s : ℝ) : ℂ) ^ (-(p + (q - c - p)))) := by
      intro s hs
      have hs : 0 < s := hs
      have h2 : ((1 + s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
      simp only [mellin_prod_eq]
      rw [integral_const_mul, laplace_cpow hq (by rw [ofReal_re]; linarith),
        show -(p + (q - c - p)) = c + -q by ring, cpow_add _ _ h2]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_const_mul, integral_beta hp h,
      show p + (q - c - p) = q - c by ring]
    field_simp
  · intro p c ih q hq h
    have hq1 : 0 < (q + 1).re := by simp; linarith
    obtain ⟨i1, e1⟩ := ih c (q + 1) hq1
      (by rwa [show q + 1 - c - (p + 1) = q - c - p by ring])
    obtain ⟨i2, e2⟩ := ih (c - 1) q hq
      (by rwa [show q - (c - 1) - (p + 1) = q - c - p by ring])
    have e : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (q + 1 - 1) * exp (-t) * tricomi (p + 1) c t -
        c * ((t : ℂ) ^ (q - 1) * exp (-t) * tricomi (p + 1) (c - 1) t) =
        (t : ℂ) ^ (q - 1) * exp (-t) * tricomi p c t := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
      rw [tricomi_step p c ht, show q + 1 - 1 = (q - 1) + 1 by ring, cpow_add _ _ ht0, cpow_one]
      ring
    refine ⟨(i1.sub (i2.const_mul c)).congr_fun e measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_sub i1 (i2.const_mul c),
      integral_const_mul, e1, e2, Gamma_add_one q (fun h => by simp [h] at hq),
      show q + 1 - c - (p + 1) = q - c - p by ring, show q - (c - 1) - (p + 1) = q - c - p by ring,
      show q + 1 - c = q - c + 1 by ring, show q - (c - 1) = q - c + 1 by ring]
    rcases eq_or_ne (q - c) 0 with h0 | h0
    · rw [h0, zero_add, Gamma_zero, Gamma_one, sub_eq_zero.1 h0]
      ring
    · rw [Gamma_add_one _ h0]
      rcases eq_or_ne (Gamma (q - c)) 0 with h1 | h1
      · simp [h1]
      · field_simp

end ThreeModels
