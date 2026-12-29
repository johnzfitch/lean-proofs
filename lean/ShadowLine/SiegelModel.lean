/-
"The Shadow Line", the geometric part of Proposition 1.1: horospherical coordinates of
`ℂHⁿ(-4)`.

Put `n = m + 2`. A point of `ℂHⁿ` is given by its height `t = log y`, a vector `ζ ∈ ℂ^{n-1}` and a
real number `v` (`lift`); the ideal point `p_∞` is `pInf`. The height is the Busemann function up to
sign and a constant (`mem_horosphere_iff`), so it is constant on the horospheres centred at `p_∞`.
The metric is `dt² + e^{-2t}|dζ|² + e^{-4t}(dv - Im⟨ζ, dζ⟩)²` (`cmet_lift`).
-/
import ShadowLine.HelixHorocycle

namespace ShadowLine

open Complex ComplexConjugate Filter Topology

variable {n m : ℕ}

/-! ### The Riemannian metric in the model -/

/-- The horizontal part of a vector `w` at the point `z`, `form z z = -1`. -/
noncomputable def hor (z w : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := w + form z w • z

/-- The Riemannian metric of `ℂHⁿ(-4)`, on tangent vectors of the lift: the real part of the form on
the horizontal parts. -/
noncomputable def cmet (z w w' : Fin (n + 1) → ℂ) : ℝ := (form (hor z w) (hor z w')).re

lemma cmet_self {z : Fin (n + 1) → ℂ} (hz : form z z = -1) (w : Fin (n + 1) → ℂ) :
    cmet z w w = (form w w).re + ‖form z w‖ ^ 2 := by
  have h1 : form (hor z w) (hor z w) = form w w + form z w * conj (form z w) := by
    rw [hor, form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
      form_smul_right, form_smul_right, hz, form_conj]
    have h2 : form w z = conj (form z w) := (form_conj _ _).symm
    rw [h2]; ring
  rw [cmet, h1, mul_conj, add_re, ofReal_re, normSq_eq_norm_sq]

/-- The metric belongs to the distance `hdist`: the curve `cosh t • z₀ + sinh t • u` has unit speed,
and the distance of its points is the difference of the parameters. -/
theorem geodesic {z₀ u : Fin (n + 1) → ℂ} (h0 : form z₀ z₀ = -1) (hu : form u u = 1)
    (h0u : form z₀ u = 0) :
    let c := fun t : ℝ => (Real.cosh t : ℂ) • z₀ + (Real.sinh t : ℂ) • u
    (∀ t, ∃ c', HasDerivAt c c' t ∧ cmet (c t) c' c' = 1) ∧ ∀ s t, hdist (c s) (c t) = |s - t| := by
  intro c
  have hu0 : form u z₀ = 0 := by rw [← form_conj, h0u, map_zero]
  have hf : ∀ a b a' b' : ℝ, form ((a : ℂ) • z₀ + (b : ℂ) • u) ((a' : ℂ) • z₀ + (b' : ℂ) • u) =
      ((b * b' - a * a' : ℝ) : ℂ) := fun a b a' b' => by
    simp only [form_smul_left, form_smul_right, form_add_left, form_add_right, h0, hu, h0u, hu0,
      conj_ofReal]
    push_cast; ring
  have hcs := fun t => Real.cosh_sq_sub_sinh_sq t
  refine ⟨fun t => ⟨(Real.sinh t : ℂ) • z₀ + (Real.cosh t : ℂ) • u, ?_, ?_⟩, fun s t => ?_⟩
  · exact ((Real.hasDerivAt_cosh t).ofReal_comp.smul_const z₀).add
      ((Real.hasDerivAt_sinh t).ofReal_comp.smul_const u)
  · rw [cmet_self, hf, hf, ofReal_re, norm_real, Real.norm_eq_abs, sq_abs]
    · nlinarith [hcs t]
    · rw [hf]; rw [show Real.sinh t * Real.sinh t - Real.cosh t * Real.cosh t = -1 by
        nlinarith [hcs t]]; simp
  · rw [hdist, hf, show Real.sinh s * Real.sinh t - Real.cosh s * Real.cosh t =
      -Real.cosh (s - t) by rw [Real.cosh_sub]; ring, norm_real, norm_neg,
      Real.norm_of_nonneg (Real.cosh_pos _).le, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]

/-! ### Horospherical coordinates -/

/-- The hermitian product `⟨a, b⟩ = ∑ conj aⱼ bⱼ` on `ℂ^{n-1}`. -/
def hip (a b : Fin (m + 1) → ℂ) : ℂ := ∑ j, conj (a j) * b j

lemma hip_conj (a b : Fin (m + 1) → ℂ) : conj (hip a b) = hip b a := by
  simp only [hip, map_sum, map_mul, conj_conj]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- `|a|²`. -/
noncomputable def nsq (a : Fin (m + 1) → ℂ) : ℝ := ∑ j, ‖a j‖ ^ 2

lemma hip_self (a : Fin (m + 1) → ℂ) : hip a a = (nsq a : ℝ) := by
  simp [hip, nsq, conj_mul']

/-- The vector of `ℂ^{1,n}` with the coordinates `U, Z, W` in which the form is
`-(conj U · W' + conj W · U') + ⟨Z, Z'⟩`. -/
noncomputable def siegel (U : ℂ) (Z : Fin (m + 1) → ℂ) (W : ℂ) : Fin (m + 2 + 1) → ℂ :=
  Fin.cons ((U + W) / √2) (Fin.cons ((U - W) / √2) Z)

lemma form_siegel (U W U' W' : ℂ) (Z Z' : Fin (m + 1) → ℂ) :
    form (siegel U Z W) (siegel U' Z' W') = -(conj U * W' + conj W * U') + hip Z Z' := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
  rw [form, Fin.sum_univ_succ]
  simp only [siegel, Fin.cons_zero, Fin.cons_succ, map_div₀, map_add, map_sub, conj_ofReal, hip]
  field_simp
  rw [h2]; ring

lemma siegel_smul (c U W : ℂ) (Z : Fin (m + 1) → ℂ) :
    c • siegel U Z W = siegel (c * U) (c • Z) (c * W) := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simp only [siegel, Pi.smul_apply, Fin.cons_zero, smul_eq_mul]; ring
  · simp only [siegel, Pi.smul_apply, Fin.cons_zero, Fin.cons_succ, smul_eq_mul]; ring
  · simp only [siegel, Pi.smul_apply, Fin.cons_succ]

/-- The vectors with these coordinates are all vectors. -/
lemma siegel_surj (z : Fin (m + 2 + 1) → ℂ) : ∃ U Z W, z = siegel U Z W := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
  refine ⟨(z 0 + z 1) / √2, fun j => z j.succ.succ, (z 0 - z 1) / √2, ?_⟩
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simp only [siegel, Fin.cons_zero]; field_simp; rw [h2]; ring
  · simp only [siegel, Fin.cons_zero, Fin.cons_succ]; field_simp
    rw [h2, Fin.succ_zero_eq_one]; ring
  · simp only [siegel, Fin.cons_succ]

/-- The coordinate `u = (|ζ|² + e^{2t})/2 + iv`. -/
noncomputable def ucoord (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) : ℂ :=
  (((nsq ζ + Real.exp t ^ 2) / 2 : ℝ) : ℂ) + v * I

/-- The point of `ℂHⁿ` with the horospherical coordinates `(t, ζ, v)`. -/
noncomputable def lift (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) : Fin (m + 2 + 1) → ℂ :=
  (Real.exp (-t) : ℂ) • siegel (ucoord t ζ v) ζ 1

/-- The ideal point `p_∞`. -/
noncomputable def pInf : Fin (m + 2 + 1) → ℂ := siegel 1 0 0

lemma form_lift (t t' : ℝ) (ζ ζ' : Fin (m + 1) → ℂ) (v v' : ℝ) :
    form (lift t ζ v) (lift t' ζ' v') = ((Real.exp (-t) * Real.exp (-t') : ℝ) : ℂ) *
      (-(conj (ucoord t ζ v) + ucoord t' ζ' v') + hip ζ ζ') := by
  rw [lift, lift, form_smul_left, form_smul_right, form_siegel, conj_ofReal]
  push_cast; simp; ring

lemma ucoord_add_conj (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) :
    conj (ucoord t ζ v) + ucoord t ζ v = ((nsq ζ + Real.exp t ^ 2 : ℝ) : ℂ) := by
  rw [ucoord]; simp only [map_add, map_mul, conj_ofReal, conj_I]; push_cast; ring

lemma exp_neg_mul (t : ℝ) : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp

lemma lift_point (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) :
    form (lift t ζ v) (lift t ζ v) = -1 := by
  have h := exp_neg_mul t
  rw [form_lift, ucoord_add_conj, hip_self]
  have h1 : Real.exp (-t) * Real.exp (-t) * (-(nsq ζ + Real.exp t ^ 2) + nsq ζ) = -1 := by
    linear_combination -(Real.exp (-t) * Real.exp t + 1) * h
  have h2 := congrArg (fun x : ℝ => (x : ℂ)) h1
  push_cast at h2 ⊢
  exact h2

lemma pInf_null :
    (pInf : Fin (m + 2 + 1) → ℂ) ≠ 0 ∧ form (pInf : Fin (m + 2 + 1) → ℂ) pInf = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 : form pInf (siegel 0 (0 : Fin (m + 1) → ℂ) 1) = -1 := by
      rw [pInf, form_siegel]; simp [hip]
    rw [h] at h1
    simp [form] at h1
  · rw [pInf, form_siegel]; simp [hip]

/-- The height: `|form p_∞ z| = e^{-t}`. -/
lemma form_pInf (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) :
    form pInf (lift t ζ v) = -(Real.exp (-t) : ℂ) := by
  rw [pInf, lift, form_smul_right, form_siegel]; simp [hip]

/-- `t = log y` is the signed distance between horospheres centred at `p_∞`: the point with the
height `t` lies on the horosphere at `log 2 - t`. -/
theorem mem_horosphere_iff (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v h : ℝ) :
    lift t ζ v ∈ horosphere pInf h ↔ t = Real.log 2 - h := by
  rw [horosphere, Set.mem_ofPred_eq, form_pInf, norm_neg, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_mul two_ne_zero (Real.exp_pos _).ne',
    Real.log_exp, and_iff_right (lift_point t ζ v)]
  constructor <;> intro h <;> linarith

/-- Every point of `ℂHⁿ` has horospherical coordinates. -/
theorem exists_coords {z : Fin (m + 2 + 1) → ℂ} (hz : form z z = -1) :
    ∃ (c : ℂ) (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ), ‖c‖ = 1 ∧ z = c • lift t ζ v := by
  obtain ⟨U, Z, W, rfl⟩ := siegel_surj z
  rw [form_siegel, hip_self] at hz
  have hW : W ≠ 0 := fun h => by
    rw [h] at hz
    have h1 := congrArg re hz
    simp only [mul_zero, map_zero, zero_mul, add_zero, neg_zero, zero_add, ofReal_re, neg_re,
      one_re] at h1
    have h2 : 0 ≤ nsq Z := Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  have hW0 : 0 < ‖W‖ := norm_pos_iff.2 hW
  have hexp : Real.exp (- -Real.log ‖W‖) = ‖W‖ := by rw [neg_neg, Real.exp_log hW0]
  have hexp' : Real.exp (-Real.log ‖W‖) = ‖W‖⁻¹ := by rw [Real.exp_neg, Real.exp_log hW0]
  refine ⟨W / ‖W‖, -Real.log ‖W‖, W⁻¹ • Z, (U / W).im, ?_, ?_⟩
  · rw [norm_div, norm_real, norm_norm, div_self hW0.ne']
  have hW0C : ((‖W‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW0.ne'
  have hu : ucoord (-Real.log ‖W‖) (W⁻¹ • Z) (U / W).im = U / W := by
    refine Complex.ext ?_ ?_
    · have h1 : nsq (W⁻¹ • Z) = ‖W‖⁻¹ ^ 2 * nsq Z := by
        simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, mul_pow, Finset.mul_sum]
      have h2 : (conj U * W + conj W * U).re = nsq Z + 1 := by
        have := congrArg re hz
        simp only [add_re, neg_re, ofReal_re, one_re] at this ⊢
        linarith
      have h3 : (U / W).re = ‖W‖⁻¹ ^ 2 * ((conj U * W + conj W * U).re / 2) := by
        rw [div_re, normSq_eq_norm_sq]
        simp only [add_re, mul_re, conj_re, conj_im]
        field_simp; ring
      rw [h3, h2, ucoord, hexp', h1]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      ring
    · simp only [ucoord, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
        zero_add, add_zero]
  rw [lift, hu, hexp, smul_smul, div_mul_cancel₀ _ hW0C, siegel_smul, mul_div_cancel₀ _ hW, mul_one,
    smul_inv_smul₀ hW]

lemma siegel_inj {U U' W W' : ℂ} {Z Z' : Fin (m + 1) → ℂ} (h : siegel U Z W = siegel U' Z' W') :
    U = U' ∧ Z = Z' ∧ W = W' := by
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have a0 := congrFun h 0
  have a1 := congrFun h (Fin.succ 0)
  simp only [siegel, Fin.cons_zero, Fin.cons_succ] at a0 a1
  rw [div_left_inj' h0] at a0 a1
  refine ⟨by linear_combination (1 / 2) * a0 + (1 / 2) * a1, funext fun j => ?_,
    by linear_combination (1 / 2) * a0 - (1 / 2) * a1⟩
  simpa only [siegel, Fin.cons_succ] using congrFun h j.succ.succ

/-- The coordinates are determined by the point. -/
theorem coords_unique {c c' : ℂ} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) {t t' v v' : ℝ}
    {ζ ζ' : Fin (m + 1) → ℂ} (h : c • lift t ζ v = c' • lift t' ζ' v') :
    t = t' ∧ ζ = ζ' ∧ v = v' := by
  rw [lift, lift, smul_smul, smul_smul, siegel_smul, siegel_smul] at h
  obtain ⟨h1, h2, h3⟩ := siegel_inj h
  rw [mul_one, mul_one] at h3
  have h4 := congrArg norm h3
  rw [norm_mul, norm_mul, hc, hc', one_mul, one_mul, norm_real, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_eq_exp, neg_inj] at h4
  have h5 : c * (Real.exp (-t) : ℂ) ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.1 (by rw [hc]; norm_num))
      (by exact_mod_cast (Real.exp_pos _).ne')
  rw [← h3] at h1 h2
  refine ⟨h4, smul_right_injective _ h5 h2, ?_⟩
  have h6 := congrArg im (mul_left_cancel₀ h5 h1)
  simpa [ucoord, ← ofReal_exp, ← ofReal_pow] using h6

/-! ### The metric in horospherical coordinates -/

lemma hasDerivAt_siegel {U W : ℝ → ℂ} {Z : ℝ → Fin (m + 1) → ℂ} {U' W' : ℂ}
    {Z' : Fin (m + 1) → ℂ} {s : ℝ} (hU : HasDerivAt U U' s) (hZ : HasDerivAt Z Z' s)
    (hW : HasDerivAt W W' s) :
    HasDerivAt (fun s => siegel (U s) (Z s) (W s)) (siegel U' Z' W') s := by
  refine hasDerivAt_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simp only [siegel, Fin.cons_zero]
    exact (hU.fun_add hW).div_const _
  · simp only [siegel, Fin.cons_zero, Fin.cons_succ]
    exact (hU.fun_sub hW).div_const _
  · simp only [siegel, Fin.cons_succ]
    exact hasDerivAt_pi.1 hZ i

lemma hasDerivAt_nsq {Z : ℝ → Fin (m + 1) → ℂ} {Z' : Fin (m + 1) → ℂ} {s : ℝ}
    (hZ : HasDerivAt Z Z' s) : HasDerivAt (fun s => nsq (Z s)) (2 * (hip (Z s) Z').re) s := by
  have h1 : ∀ j, HasDerivAt (fun s => ‖Z s j‖ ^ 2) (2 * (conj (Z s j) * Z' j).re) s := fun j => by
    have h2 := hasDerivAt_pi.1 hZ j
    have h3 : HasDerivAt (fun s => (Z s j).re) (Z' j).re s :=
      reCLM.hasFDerivAt.comp_hasDerivAt s h2
    have h4 : HasDerivAt (fun s => (Z s j).im) (Z' j).im s :=
      imCLM.hasFDerivAt.comp_hasDerivAt s h2
    have h5 := (h3.pow 2).add (h4.pow 2)
    have h6 : (fun s => ‖Z s j‖ ^ 2) = fun s => (Z s j).re ^ 2 + (Z s j).im ^ 2 := by
      funext s; rw [← normSq_eq_norm_sq, normSq_apply]; ring
    rw [h6]
    refine h5.congr_deriv ?_
    simp; ring
  refine (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h1 j).congr_deriv ?_
  rw [hip, re_sum, Finset.mul_sum]

/-- **Proposition 1.1**, the metric of `ℂHⁿ(-4)` in horospherical coordinates:
`dt² + e^{-2t}|dζ|² + e^{-4t}(dv - Im⟨ζ, dζ⟩)²`. -/
theorem cmet_lift {t v : ℝ → ℝ} {ζ : ℝ → Fin (m + 1) → ℂ} {t' v' : ℝ} {ζ' : Fin (m + 1) → ℂ}
    {s : ℝ} (ht : HasDerivAt t t' s) (hζ : HasDerivAt ζ ζ' s) (hv : HasDerivAt v v' s) :
    ∃ L, HasDerivAt (fun s => lift (t s) (ζ s) (v s)) L s ∧
      cmet (lift (t s) (ζ s) (v s)) L L = t' ^ 2 + Real.exp (-t s) ^ 2 * nsq ζ' +
        Real.exp (-t s) ^ 4 * (v' - (hip (ζ s) ζ').im) ^ 2 := by
  set E := Real.exp (-t s) with hE
  set e := Real.exp (t s) with he
  have hEe : E * e = 1 := exp_neg_mul _
  set h := hip (ζ s) ζ' with hh
  set u' : ℂ := ((h.re + e ^ 2 * t' : ℝ) : ℂ) + v' * I with hu'
  set X : Fin (m + 2 + 1) → ℂ := siegel u' ζ' 0 with hX
  have hu : HasDerivAt (fun s => ucoord (t s) (ζ s) (v s)) u' s := by
    refine (((((hasDerivAt_nsq hζ).add (ht.exp.pow 2)).div_const 2).ofReal_comp).add
      (hv.ofReal_comp.mul_const I)).congr_deriv ?_
    rw [hu']; congr 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hd : HasDerivAt (fun s => lift (t s) (ζ s) (v s))
      ((E : ℂ) • X + (-t' : ℂ) • lift (t s) (ζ s) (v s)) s := by
    have h1 : HasDerivAt (fun s => (Real.exp (-t s) : ℂ)) ((E * -t' : ℝ) : ℂ) s :=
      ht.neg.exp.ofReal_comp
    refine (h1.smul (hasDerivAt_siegel hu hζ (hasDerivAt_const s 1))).congr_deriv ?_
    have h6 : ((E * -t' : ℝ) : ℂ) = -t' * E := by push_cast; ring
    rw [h6, lift, smul_smul]
  refine ⟨_, hd, ?_⟩
  have hL := lift_point (t s) (ζ s) (v s)
  have hLX : form (lift (t s) (ζ s) (v s)) X = E * (-u' + h) := by
    rw [lift, form_smul_left, form_siegel, conj_ofReal]; simp [hE, hh]
  have hXL : form X (lift (t s) (ζ s) (v s)) = E * (-conj u' + conj h) := by
    rw [← form_conj, hLX]; simp
  have hXX : form X X = (nsq ζ' : ℝ) := by rw [form_siegel, hip_self]; simp
  have hEeC : (E : ℂ) * e = 1 := by exact_mod_cast hEe
  have hh1 : h = h.re + h.im * I := (re_add_im h).symm
  have h2 : form (lift (t s) (ζ s) (v s)) ((E : ℂ) • X + (-t' : ℂ) • lift (t s) (ζ s) (v s)) =
      ((E ^ 2 * (h.im - v') : ℝ) : ℂ) * I := by
    rw [form_add_right, form_smul_right, form_smul_right, hL, hLX, hu']
    push_cast
    linear_combination (-(E * e + 1) * t' : ℂ) * hEeC + (E ^ 2 : ℂ) * hh1
  have h3 : form ((E : ℂ) • X + (-t' : ℂ) • lift (t s) (ζ s) (v s))
      ((E : ℂ) • X + (-t' : ℂ) • lift (t s) (ζ s) (v s)) =
        ((t' ^ 2 + E ^ 2 * nsq ζ' : ℝ) : ℂ) := by
    have h4 : u' + conj u' = ((2 * (h.re + e ^ 2 * t') : ℝ) : ℂ) := by
      have h7 : u'.re = h.re + e ^ 2 * t' := by
        rw [hu', add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
      rw [add_conj, h7]
    have h5 : h + conj h = ((2 * h.re : ℝ) : ℂ) := add_conj h
    rw [form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
      form_smul_left, form_smul_left, form_smul_right, form_smul_right, form_smul_right,
      form_smul_right, hL, hLX, hXL, hXX]
    simp only [map_neg, conj_ofReal]
    push_cast at h4 h5 ⊢
    linear_combination (E ^ 2 * t' : ℂ) * h4 - (E ^ 2 * t' : ℂ) * h5 +
      (2 * (E * e + 1) * t' ^ 2 : ℂ) * hEeC
  rw [cmet_self hL, h2, h3, ofReal_re, norm_mul, norm_I, norm_real, Real.norm_eq_abs, mul_one,
    sq_abs]
  ring

end ShadowLine
