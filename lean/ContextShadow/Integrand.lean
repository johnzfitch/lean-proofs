/-
"Every Context Casts a Shadow", Lemmas A.1, B.1, B.2 and B.3: the derivatives of the Eichler
integrand `F(t,y) = conj(g(it)) i^{1-k} (t+y)^{-k}` and the trapezoidal error of the
differentiated integrands.

`∂_y^j F` is `(-1)^j k(k+1)⋯(k+j-1)` times the same expression with the exponent `-k-j`, so all
statements follow from one computation with a general exponent `-p`. Lemmas A.1, B.1 and B.2 need
`k ≥ 0`: the proof bounds `(t+y)^{-k}` by `(ε+y)^{-k}` for `t ≥ ε`, and for `k < 0` the right sides
can be negative (`integrand_bounds_fail`). Lemma B.3 holds for every real `k`.
-/
import ContextShadow.Axis
import ContextShadow.Trapezoid

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### The integrand -/

/-- `conj(g(it)) i^{1-k} (t+y)^{-p}`. For `p = k` this is the integrand `F` of Theorem 4.8. -/
noncomputable def eF (k p : ℝ) (g : ℂ → ℂ) (y t : ℝ) : ℂ :=
  conj (g (t * I)) * I ^ (1 - (k : ℂ)) * (((t + y) ^ (-p) : ℝ) : ℂ)

/-- The first derivative of `eF` in `t`. -/
noncomputable def eF₁ (k p : ℝ) (g : ℂ → ℂ) (y t : ℝ) : ℂ :=
  I ^ (1 - (k : ℂ)) * (conj (deriv g (t * I) * I) * (((t + y) ^ (-p) : ℝ) : ℂ) -
    p * conj (g (t * I)) * (((t + y) ^ (-p - 1) : ℝ) : ℂ))

/-- The second derivative of `eF` in `t`. -/
noncomputable def eF₂ (k p : ℝ) (g : ℂ → ℂ) (y t : ℝ) : ℂ :=
  I ^ (1 - (k : ℂ)) * (conj (deriv (deriv g) (t * I) * I * I) * (((t + y) ^ (-p) : ℝ) : ℂ) -
    2 * p * conj (deriv g (t * I) * I) * (((t + y) ^ (-p - 1) : ℝ) : ℂ) +
    p * (p + 1) * conj (g (t * I)) * (((t + y) ^ (-p - 1 - 1) : ℝ) : ℂ))

lemma axisIntegral_eq (k : ℝ) (g : ℂ → ℂ) {a y : ℝ} (ha : 0 ≤ a + y) :
    axisIntegral k g a y = ck k * ∫ t in Ioi a, eF k k g y t := by
  rw [axisIntegral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : a < t := ht
  simp only [eF]
  rw [ofReal_cpow (by linarith)]
  push_cast
  rfl

lemma norm_I_cpow_one_sub (k : ℝ) : ‖I ^ (1 - (k : ℂ))‖ = 1 := by
  have : (1 - (k : ℂ)) = ((1 - k : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_cpow_real, norm_I, Real.one_rpow]

lemma norm_eF (k p : ℝ) (g : ℂ → ℂ) {y t : ℝ} (h : 0 ≤ t + y) :
    ‖eF k p g y t‖ = ‖g (t * I)‖ * (t + y) ^ (-p) := by
  rw [eF, norm_mul, norm_mul, norm_I_cpow_one_sub, mul_one, norm_conj, norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg h _)]

lemma hasDerivAt_conj_axis {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {t : ℝ}
    (ht : 0 < t) : HasDerivAt (fun t : ℝ => conj (g (t * I))) (conj (deriv g (t * I) * I)) t := by
  have h1 : ((t : ℂ) * I) ∈ upperHalfPlaneSet := by rw [mem_uhp]; simpa using ht
  have h2 := (hg.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds h1)).hasDerivAt
  have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I t := by
    simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const I
  refine (HasDerivAt.star (h2.scomp t h3)).congr_deriv ?_
  rw [smul_eq_mul, mul_comm]
  rfl

lemma hasDerivAt_shift_rpow (p : ℝ) {t y : ℝ} (h : 0 < t + y) :
    HasDerivAt (fun t : ℝ => (((t + y) ^ (-p) : ℝ) : ℂ))
      (-p * (((t + y) ^ (-p - 1) : ℝ) : ℂ)) t := by
  have h1 := ((hasDerivAt_id t).add_const y).rpow_const (p := -p) (Or.inl h.ne')
  refine h1.ofReal_comp.congr_deriv ?_
  simp

/-- The two derivatives in `t`. -/
lemma hasDerivAt_eF (k p : ℝ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {t y : ℝ}
    (ht : 0 < t) (hy : 0 < t + y) : HasDerivAt (eF k p g y) (eF₁ k p g y t) t := by
  have h1 := ((hasDerivAt_conj_axis hg ht).mul_const (I ^ (1 - (k : ℂ)))).mul
    (hasDerivAt_shift_rpow p hy)
  refine h1.congr_deriv ?_
  rw [eF₁]; ring

lemma hasDerivAt_eF₁ (k p : ℝ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {t y : ℝ}
    (ht : 0 < t) (hy : 0 < t + y) : HasDerivAt (eF₁ k p g y) (eF₂ k p g y t) t := by
  have hg' : DifferentiableOn ℂ (deriv g) upperHalfPlaneSet := hg.deriv isOpen_upperHalfPlaneSet
  have e1 : HasDerivAt (fun t : ℝ => conj (deriv g (t * I) * I))
      (conj (deriv (deriv g) (t * I) * I * I)) t := by
    have h1 := (hasDerivAt_conj_axis hg' ht).mul_const (conj I)
    simpa only [map_mul] using h1
  have e2 := hasDerivAt_conj_axis hg ht
  have e3 := hasDerivAt_shift_rpow p hy
  have e4 := hasDerivAt_shift_rpow (p + 1) hy
  have e5 : ∀ t : ℝ, (t + y) ^ (-(p + 1)) = (t + y) ^ (-p - 1) := fun t => by congr 1; ring
  have e6 : (t + y) ^ (-(p + 1) - 1) = (t + y) ^ (-p - 1 - 1) := by congr 1; ring
  simp only [e5, e6] at e4
  refine (((e1.mul e3).sub ((e2.const_mul (p : ℂ)).mul e4)).const_mul
    (I ^ (1 - (k : ℂ)))).congr_deriv ?_
  rw [eF₂]; push_cast; ring

lemma continuousOn_eF₂ (k p : ℝ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {y : ℝ}
    (hy : 0 ≤ y) : ContinuousOn (eF₂ k p g y) (Ioi 0) := by
  have hg' : DifferentiableOn ℂ (deriv g) upperHalfPlaneSet := hg.deriv isOpen_upperHalfPlaneSet
  have hg'' : DifferentiableOn ℂ (deriv (deriv g)) upperHalfPlaneSet :=
    hg'.deriv isOpen_upperHalfPlaneSet
  have hc : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f upperHalfPlaneSet →
      ContinuousOn (fun t : ℝ => f (t * I)) (Ioi 0) := fun {f} hf => hf.continuousOn.comp
    (by fun_prop) fun t ht => by rw [mem_uhp]; simpa using ht
  have hr : ∀ q : ℝ, ContinuousOn (fun t : ℝ => (((t + y) ^ q : ℝ) : ℂ)) (Ioi 0) := by
    intro q t ht
    have ht : 0 < t := ht
    exact (continuous_ofReal.continuousAt.comp (ContinuousAt.rpow_const (f := fun t : ℝ => t + y)
      (by fun_prop) (Or.inl (by linarith : 0 < t + y).ne'))).continuousWithinAt
  have hcj := continuous_conj
  refine continuousOn_const.mul (ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_)
  · exact (hcj.comp_continuousOn (((hc hg'').mul continuousOn_const).mul continuousOn_const)).mul
      (hr _)
  · exact (continuousOn_const.mul (hcj.comp_continuousOn ((hc hg').mul continuousOn_const))).mul
      (hr _)
  · exact (continuousOn_const.mul (hcj.comp_continuousOn (hc hg))).mul (hr _)

lemma iteratedDeriv_two_eF (k p : ℝ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) : iteratedDeriv 2 (eF k p g y) t = eF₂ k p g y t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (eF k p g y) =ᶠ[𝓝 t] eF₁ k p g y := by
    filter_upwards [lt_mem_nhds ht] with s hs using (hasDerivAt_eF k p hg hs (by linarith)).deriv
  rw [h1.deriv_eq]
  exact (hasDerivAt_eF₁ k p hg ht (by linarith)).deriv

/-- The hypothesis of Lemma A.1: `|g^{(j)}(it)| ≤ B_j e^{-2πt}` on `[ε, Y]` for `j = 0, 1, 2`. -/
def AxisBound (g : ℂ → ℂ) (ε Y : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ j ≤ 2, ∀ t ∈ Icc ε Y, ‖iteratedDeriv j g (t * I)‖ ≤ B j * Real.exp (-(2 * Real.pi * t))

lemma AxisBound.nonneg {g : ℂ → ℂ} {ε Y : ℝ} {B : ℕ → ℝ} (h : AxisBound g ε Y B) (hY : ε ≤ Y)
    {j : ℕ} (hj : j ≤ 2) : 0 ≤ B j := by
  by_contra hB
  have h1 := h j hj ε (left_mem_Icc.2 hY)
  have h2 := mul_neg_of_neg_of_pos (not_le.1 hB) (Real.exp_pos (-(2 * Real.pi * ε)))
  linarith [norm_nonneg (iteratedDeriv j g (ε * I))]

/-- The bound of Lemmas A.1 and B.2 for the exponent `-p`, `p ≥ 0`. -/
lemma norm_eF₂_le (k : ℝ) {p : ℝ} (hp : 0 ≤ p) {g : ℂ → ℂ} {ε Y : ℝ} {B : ℕ → ℝ}
    (h : AxisBound g ε Y B) (hε : 0 < ε) {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : t ∈ Icc ε Y) :
    ‖eF₂ k p g y t‖ ≤ (B 2 + 2 * p * B 1 * (ε + y)⁻¹ + p * (p + 1) * B 0 * (ε + y)⁻¹ ^ 2) /
      (ε + y) ^ p * Real.exp (-(2 * Real.pi * ε)) := by
  have hY : ε ≤ Y := ht.1.trans ht.2
  have hB0 := h.nonneg hY (j := 0) (by norm_num)
  have hB1 := h.nonneg hY (j := 1) (by norm_num)
  have hB2 := h.nonneg hY (j := 2) le_rfl
  have ht0 : 0 < t := hε.trans_le ht.1
  have hs : 0 < ε + y := by linarith
  have hty : 0 < t + y := by linarith
  set e : ℝ := Real.exp (-(2 * Real.pi * ε)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hexp : Real.exp (-(2 * Real.pi * t)) ≤ e := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left ht.1 (by positivity : 0 ≤ 2 * Real.pi)
    linarith
  have h0 : ‖g (t * I)‖ ≤ B 0 * e := by
    have := h 0 (by norm_num) t ht
    rw [iteratedDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hexp hB0)
  have h1 : ‖deriv g (t * I) * I‖ ≤ B 1 * e := by
    have := h 1 (by norm_num) t ht
    rw [iteratedDeriv_one] at this
    rw [norm_mul, norm_I, mul_one]
    exact this.trans (mul_le_mul_of_nonneg_left hexp hB1)
  have h2 : ‖deriv (deriv g) (t * I) * I * I‖ ≤ B 2 * e := by
    have := h 2 le_rfl t ht
    rw [iteratedDeriv_succ, iteratedDeriv_one] at this
    rw [norm_mul, norm_mul, norm_I, mul_one, mul_one]
    exact this.trans (mul_le_mul_of_nonneg_left hexp hB2)
  have hpow : ∀ q : ℝ, q ≤ 0 → ‖(((t + y) ^ q : ℝ) : ℂ)‖ ≤ (ε + y) ^ q := by
    intro q hq
    rw [norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hty.le _)]
    exact Real.rpow_le_rpow_of_nonpos hs (by linarith [ht.1]) hq
  have hP : 0 < (ε + y) ^ p := Real.rpow_pos_of_pos hs _
  have p0 : (ε + y) ^ (-p) = ((ε + y) ^ p)⁻¹ := Real.rpow_neg hs.le _
  have p1 : (ε + y) ^ (-p - 1) = ((ε + y) ^ p)⁻¹ * (ε + y)⁻¹ := by
    rw [Real.rpow_sub_one hs.ne', p0]; rfl
  have p2 : (ε + y) ^ (-p - 1 - 1) = ((ε + y) ^ p)⁻¹ * (ε + y)⁻¹ ^ 2 := by
    rw [Real.rpow_sub_one hs.ne', p1, div_eq_mul_inv]; ring
  have a0 := hpow (-p) (by linarith)
  have a1 := hpow (-p - 1) (by linarith)
  have a2 := hpow (-p - 1 - 1) (by linarith)
  rw [p0] at a0
  rw [p1] at a1
  rw [p2] at a2
  have hpn : ‖(p : ℂ)‖ = p := by rw [norm_real, Real.norm_of_nonneg hp]
  have hpn1 : ‖(p : ℂ) + 1‖ = p + 1 := by
    have : (p : ℂ) + 1 = ((p + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_real, Real.norm_of_nonneg (by linarith)]
  rw [eF₂, norm_mul, norm_I_cpow_one_sub, one_mul]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  have n2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_conj, norm_conj,
    norm_conj, hpn, hpn1, n2]
  calc _ ≤ B 2 * e * ((ε + y) ^ p)⁻¹ + 2 * p * (B 1 * e) * (((ε + y) ^ p)⁻¹ * (ε + y)⁻¹) +
        p * (p + 1) * (B 0 * e) * (((ε + y) ^ p)⁻¹ * (ε + y)⁻¹ ^ 2) := by gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **Lemma A.1.** Let `k ≥ 0`, let `g` be holomorphic on the upper half-plane with
`|g^{(j)}(it)| ≤ B_j e^{-2πt}` for `j = 0, 1, 2` and `t ∈ [ε, Y]`, and let `y > 0`. Then on `[ε, Y]`
`|F''(t)| ≤ (B_2 + 2k B_1 (ε+y)^{-1} + k(k+1) B_0 (ε+y)^{-2}) (ε+y)^{-k} e^{-2πε}`. For the possible
constants `B_j` see `IsQSeries.bound`. -/
theorem second_derivative_bound {k : ℝ} (hk : 0 ≤ k) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {ε Y : ℝ} {B : ℕ → ℝ} (h : AxisBound g ε Y B)
    (hε : 0 < ε) {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : t ∈ Icc ε Y) :
    ‖iteratedDeriv 2 (eF k k g y) t‖ ≤
      (B 2 + 2 * k * B 1 * (ε + y)⁻¹ + k * (k + 1) * B 0 * (ε + y)⁻¹ ^ 2) /
        (ε + y) ^ k * Real.exp (-(2 * Real.pi * ε)) := by
  rw [iteratedDeriv_two_eF k k hg (hε.trans_le ht.1) hy.le]
  exact norm_eF₂_le k hk h hε hy ht

/-! ### Derivatives in `y` -/

lemma hasDerivAt_eF_y (k p : ℝ) (g : ℂ → ℂ) {t y : ℝ} (h : 0 < t + y) :
    HasDerivAt (fun y => eF k p g y t) (-p * eF k (p + 1) g y t) y := by
  have h1 := hasDerivAt_shift_rpow p (t := y) (y := t) (by linarith)
  have h2 := h1.const_mul (conj (g (t * I)) * I ^ (1 - (k : ℂ)))
  simp only [add_comm _ t] at h2
  refine h2.congr_deriv ?_
  rw [eF, show -(p + 1) = -p - 1 by ring]
  ring

/-- The factor `(-1)^j k(k+1)⋯(k+j-1)` of `∂_y^j (t+y)^{-k}`. -/
def yCoeff (k : ℝ) (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, -(k + i)

/-- `∂_y^j F(t,y) = (-1)^j k(k+1)⋯(k+j-1) conj(g(it)) i^{1-k} (t+y)^{-k-j}`. -/
theorem iteratedDeriv_eF_y (k : ℝ) (g : ℂ → ℂ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv j (fun y => eF k k g y t) y = yCoeff k j * eF k (k + j) g y t := by
  induction j generalizing y with
  | zero => simp [yCoeff, iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have h1 : iteratedDeriv j (fun y => eF k k g y t) =ᶠ[𝓝 y]
        fun y => yCoeff k j * eF k (k + j) g y t := by
      filter_upwards [lt_mem_nhds hy] with z hz using ih hz
    rw [h1.deriv_eq, ((hasDerivAt_eF_y k (k + j) g (by linarith)).const_mul _).deriv, yCoeff,
      yCoeff, Finset.prod_range_succ]
    push_cast
    rw [show k + ((j : ℝ) + 1) = k + j + 1 by ring]
    ring

lemma yCoeff_one (k : ℝ) : yCoeff k 1 = -k := by simp [yCoeff]

lemma yCoeff_two (k : ℝ) : yCoeff k 2 = k * (k + 1) := by
  simp [yCoeff, Finset.prod_range_succ]
  ring

/-- **Lemma B.1.** For `k ≥ 0`, under the hypotheses of Lemma A.1, on `[ε, Y]`
`|∂_y F| ≤ k (ε+y)^{-k-1} B_0 e^{-2πε}` and `|∂_y² F| ≤ k(k+1) (ε+y)^{-k-2} B_0 e^{-2πε}`. -/
theorem differentiated_integrand_bounds {k : ℝ} (hk : 0 ≤ k) {g : ℂ → ℂ} {ε Y : ℝ} {B : ℕ → ℝ}
    (h : AxisBound g ε Y B) (hε : 0 < ε) {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : t ∈ Icc ε Y) :
    ‖deriv (fun y => eF k k g y t) y‖ ≤
        k * (ε + y) ^ (-k - 1) * B 0 * Real.exp (-(2 * Real.pi * ε)) ∧
      ‖iteratedDeriv 2 (fun y => eF k k g y t) y‖ ≤
        k * (k + 1) * (ε + y) ^ (-k - 2) * B 0 * Real.exp (-(2 * Real.pi * ε)) := by
  have ht0 : 0 < t := hε.trans_le ht.1
  have hs : 0 < ε + y := by linarith
  have key : ∀ p : ℝ, 0 ≤ p →
      ‖eF k p g y t‖ ≤ (ε + y) ^ (-p) * B 0 * Real.exp (-(2 * Real.pi * ε)) := by
    intro p hp
    have h0 := h 0 (by norm_num) t ht
    rw [iteratedDeriv_zero] at h0
    have hexp : Real.exp (-(2 * Real.pi * t)) ≤ Real.exp (-(2 * Real.pi * ε)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left ht.1 (by positivity : 0 ≤ 2 * Real.pi)
      linarith
    have hB0 := h.nonneg (ht.1.trans ht.2) (j := 0) (by norm_num)
    rw [norm_eF _ _ _ (by linarith)]
    calc ‖g (t * I)‖ * (t + y) ^ (-p)
        ≤ (B 0 * Real.exp (-(2 * Real.pi * ε))) * (ε + y) ^ (-p) :=
          mul_le_mul (h0.trans (mul_le_mul_of_nonneg_left hexp hB0))
            (Real.rpow_le_rpow_of_nonpos hs (by linarith [ht.1]) (by linarith))
            (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = _ := by ring
  have h1 := iteratedDeriv_eF_y k g 1 ht0.le hy
  have h2 := iteratedDeriv_eF_y k g 2 ht0.le hy
  rw [iteratedDeriv_one] at h1
  constructor
  · rw [h1, norm_mul, norm_real, yCoeff_one, norm_neg, Real.norm_of_nonneg hk]
    have := mul_le_mul_of_nonneg_left (key (k + (1 : ℕ)) (by push_cast; linarith)) hk
    rw [show -(k + ((1 : ℕ) : ℝ)) = -k - 1 by push_cast; ring] at this
    linarith
  · rw [h2, norm_mul, norm_real, yCoeff_two, Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (key (k + (2 : ℕ)) (by positivity))
      (by positivity : 0 ≤ k * (k + 1))
    rw [show -(k + ((2 : ℕ) : ℝ)) = -k - 2 by push_cast; ring] at this
    linarith

lemma iteratedDeriv_mixed (k : ℝ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (j : ℕ)
    {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    iteratedDeriv 2 (fun t => iteratedDeriv j (fun y => eF k k g y t) y) t =
      yCoeff k j * eF₂ k (k + j) g y t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h0 : ∀ s : ℝ, 0 < s → deriv (fun t => iteratedDeriv j (fun y => eF k k g y t) y) s =
      yCoeff k j * eF₁ k (k + j) g y s := by
    intro s hs
    have h1 : (fun t => iteratedDeriv j (fun y => eF k k g y t) y) =ᶠ[𝓝 s]
        fun t => yCoeff k j * eF k (k + j) g y t := by
      filter_upwards [lt_mem_nhds hs] with z hz using iteratedDeriv_eF_y k g j hz.le hy
    rw [h1.deriv_eq]
    exact ((hasDerivAt_eF k (k + j) hg hs (by linarith)).const_mul _).deriv
  have h2 : deriv (fun t => iteratedDeriv j (fun y => eF k k g y t) y) =ᶠ[𝓝 t]
      fun t => yCoeff k j * eF₁ k (k + j) g y t := by
    filter_upwards [lt_mem_nhds ht] with s hs using h0 s hs
  rw [h2.deriv_eq]
  exact ((hasDerivAt_eF₁ k (k + j) hg ht (by linarith)).const_mul _).deriv

/-- **Lemma B.2.** For `k ≥ 0`, under the hypotheses of Lemma A.1, the mixed partial derivatives
`∂_t² ∂_y^j F`, `j = 0, 1, 2`, satisfy the three bounds of the paper on `[ε, Y]`. -/
theorem mixed_partial_bounds {k : ℝ} (hk : 0 ≤ k) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {ε Y : ℝ} {B : ℕ → ℝ} (h : AxisBound g ε Y B)
    (hε : 0 < ε) {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : t ∈ Icc ε Y) :
    ‖iteratedDeriv 2 (fun t => eF k k g y t) t‖ ≤
        (B 2 + 2 * k * B 1 * (ε + y)⁻¹ + k * (k + 1) * B 0 * (ε + y)⁻¹ ^ 2) /
          (ε + y) ^ k * Real.exp (-(2 * Real.pi * ε)) ∧
      ‖iteratedDeriv 2 (fun t => deriv (fun y => eF k k g y t) y) t‖ ≤
        k * (B 2 + 2 * (k + 1) * B 1 * (ε + y)⁻¹ + (k + 1) * (k + 2) * B 0 * (ε + y)⁻¹ ^ 2) /
          (ε + y) ^ (k + 1) * Real.exp (-(2 * Real.pi * ε)) ∧
      ‖iteratedDeriv 2 (fun t => iteratedDeriv 2 (fun y => eF k k g y t) y) t‖ ≤
        k * (k + 1) *
          (B 2 + 2 * (k + 2) * B 1 * (ε + y)⁻¹ + (k + 2) * (k + 3) * B 0 * (ε + y)⁻¹ ^ 2) /
          (ε + y) ^ (k + 2) * Real.exp (-(2 * Real.pi * ε)) := by
  have ht0 : 0 < t := hε.trans_le ht.1
  refine ⟨second_derivative_bound hk hg h hε hy ht, ?_, ?_⟩
  · have h1 := iteratedDeriv_mixed k hg 1 ht0 hy
    simp only [iteratedDeriv_one] at h1
    rw [h1, norm_mul, norm_real, yCoeff_one, norm_neg, Real.norm_of_nonneg hk]
    have h2 := norm_eF₂_le k (p := k + 1) (by linarith) h hε hy ht
    rw [Nat.cast_one]
    refine (mul_le_mul_of_nonneg_left h2 hk).trans (le_of_eq ?_)
    rw [show k + 1 + 1 = k + 2 by ring]; ring
  · rw [iteratedDeriv_mixed k hg 2 ht0 hy, norm_mul, norm_real, yCoeff_two,
      Real.norm_of_nonneg (by positivity)]
    have h2 := norm_eF₂_le k (p := k + 2) (by linarith) h hε hy ht
    rw [Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [show k + 2 + 1 = k + 3 by ring]; ring

/-- **Lemma B.3.** For every `j` (the paper has `j = 1, 2`) the trapezoidal sum of `∂_y^j F` over a
partition of `[ε, Y]` with steps at most `δ` differs from `∫_ε^Y ∂_y^j F dt` by at most
`(Y-ε)/12 ζ δ²`, where `ζ` bounds `|∂_t² ∂_y^j F|` on `[ε, Y]`. -/
theorem differentiated_trapezoid (k : ℝ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    (j : ℕ) {ε Y δ ζ : ℝ} (hε : 0 < ε) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ) {y : ℝ}
    (hy : 0 < y)
    (hζ : ∀ t ∈ Icc ε Y, ‖iteratedDeriv 2 (fun t => iteratedDeriv j (fun y => eF k k g y t) y) t‖
      ≤ ζ) :
    ‖trapSum M r (fun t => iteratedDeriv j (fun y => eF k k g y t) y) -
      ∫ t in ε..Y, iteratedDeriv j (fun y => eF k k g y t) y‖ ≤ (Y - ε) / 12 * ζ * δ ^ 2 := by
  have hpos : ∀ t ∈ Icc ε Y, 0 < t := fun t ht => hε.trans_le ht.1
  refine trap_error (F₁ := fun t => yCoeff k j * eF₁ k (k + j) g y t)
    (F₂ := fun t => yCoeff k j * eF₂ k (k + j) g y t) hr (fun t ht => ?_) (fun t ht => ?_) ?_
    fun t ht => ?_
  · refine ((hasDerivAt_eF k (k + j) hg (hpos t ht) (by linarith [hpos t ht])).const_mul
      (yCoeff k j : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (hpos t ht)] with z hz using iteratedDeriv_eF_y k g j hz.le hy
  · exact (hasDerivAt_eF₁ k (k + j) hg (hpos t ht) (by linarith [hpos t ht])).const_mul _
  · exact continuousOn_const.mul ((continuousOn_eF₂ k (k + j) hg hy.le).mono hpos)
  · rw [← iteratedDeriv_mixed k hg j (hpos t ht) hy]
    exact hζ t ht

/-- Lemmas A.1, B.1 and B.2 need `k ≥ 0`. For every `k < 0` their right sides can be negative. For
A.1 and B.2 take `g = 0` and `(B_0, B_1, B_2) = (0, 1, 0)` and `(0, 0, 1)`. The first bound of B.1
fails for every `g` and every `B_0 > 0`. -/
theorem integrand_bounds_fail {k : ℝ} (hk : k < 0) {ε Y y : ℝ} (hε : 0 < ε) (hy : 0 < y) :
    (∃ B : ℕ → ℝ, AxisBound 0 ε Y B ∧
      (B 2 + 2 * k * B 1 * (ε + y)⁻¹ + k * (k + 1) * B 0 * (ε + y)⁻¹ ^ 2) / (ε + y) ^ k *
        Real.exp (-(2 * Real.pi * ε)) < ‖iteratedDeriv 2 (eF k k 0 y) ε‖) ∧
    (∀ (g : ℂ → ℂ) (B : ℕ → ℝ) (t : ℝ), 0 < B 0 →
      k * (ε + y) ^ (-k - 1) * B 0 * Real.exp (-(2 * Real.pi * ε)) <
        ‖deriv (fun y => eF k k g y t) y‖) ∧
    ∃ B : ℕ → ℝ, AxisBound 0 ε Y B ∧
      k * (B 2 + 2 * (k + 1) * B 1 * (ε + y)⁻¹ + (k + 1) * (k + 2) * B 0 * (ε + y)⁻¹ ^ 2) /
        (ε + y) ^ (k + 1) * Real.exp (-(2 * Real.pi * ε)) <
          ‖iteratedDeriv 2 (fun t => deriv (fun y => eF k k 0 y t) y) ε‖ := by
  have hs : 0 < ε + y := by linarith
  have h0 : ∀ (j : ℕ) (z : ℂ), iteratedDeriv j (0 : ℂ → ℂ) z = 0 := fun j z => by
    simp [show (0 : ℂ → ℂ) = fun _ => 0 from rfl]
  have hB : ∀ B : ℕ → ℝ, (∀ j, 0 ≤ B j) → AxisBound 0 ε Y B := fun B hB j _ t _ => by
    rw [h0, norm_zero]
    exact mul_nonneg (hB j) (Real.exp_pos _).le
  have he := Real.exp_pos (-(2 * Real.pi * ε))
  refine ⟨⟨fun j => if j = 1 then 1 else 0, hB _ fun j => by split_ifs <;> norm_num, ?_⟩,
    fun g B t hB0 => ?_, fun j => if j = 2 then 1 else 0,
    hB _ fun j => by split_ifs <;> norm_num, ?_⟩
  · refine lt_of_lt_of_le (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos ?_
      (Real.rpow_pos_of_pos hs _)) he) (norm_nonneg _)
    simp only [OfNat.ofNat_ne_one, ite_true, zero_ne_one, ite_false]
    have := mul_neg_of_neg_of_pos hk (inv_pos.2 hs)
    linarith
  · refine lt_of_lt_of_le ?_ (norm_nonneg _)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hk
      (Real.rpow_pos_of_pos hs _)) hB0) he
  · refine lt_of_lt_of_le (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos ?_
      (Real.rpow_pos_of_pos hs _)) he) (norm_nonneg _)
    simp only [ite_true, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, ite_false]
    linarith

end ContextShadow
