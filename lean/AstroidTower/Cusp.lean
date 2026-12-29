/-
"The Astroid Tower", Section 4: the cusp constant `8/27` (Proposition 4.1), with its three
derivations, the case of several equal ordinates mentioned after it, and the cusp constant
`(2/(2k+1))^(2k+1)` of the tower (Remark 3.1).

`δ = 1 - X` and `Y` are the coordinates at the cusp `1` of the astroid in `ℂ`. The series comes from
the equation `(1 - δ)² = (1 - ε)³` for `ε = 1 - (1 - δ)^(2/3)`.
-/
import AstroidTower.Curves
import AstroidTower.Envelope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace AstroidTower

open Filter Topology Asymptotics

/-! ### The curve near the cusp -/

/-- On the Lamé curve of index `2/(2k+1)`, `Y² = (1 - |X|^p)^(2k+1)`. For the astroid `k = 1`. -/
lemma im_sq_of_mem (k : ℕ) {z : ℂ} (hz : z ∈ lameCurve (p k)) :
    z.im ^ 2 = (1 - |z.re| ^ p k) ^ (2 * k + 1) := by
  have h : |z.re| ^ p k + |z.im| ^ p k = 1 := hz
  have h1 : 1 - |z.re| ^ p k = |z.im| ^ p k := by linarith
  rw [h1, ← Real.rpow_natCast (|z.im| ^ p k), ← Real.rpow_mul (abs_nonneg _), ← sq_abs,
    ← Real.rpow_natCast]
  congr 1
  rw [p]; push_cast; field_simp

lemma p_one : p 1 = 2 / 3 := p_values.2.1

/-- The exact equation at the cusp: with `δ = 1 - X`, the points of the astroid near `1` satisfy
`Y² = (1 - (1 - δ)^(2/3))³`. -/
theorem astroid_cusp_eq {z : ℂ} (hz : z ∈ astroid) (h : 0 ≤ z.re) :
    z.im ^ 2 = (1 - (1 - (1 - z.re)) ^ (2 / 3 : ℝ)) ^ 3 := by
  have := im_sq_of_mem 1 (z := z) (by rw [p_one]; exact hz)
  rw [this, p_one, abs_of_nonneg h, sub_sub_cancel]

/-- `ε = 1 - (1 - δ)^(2/3) = ⅔ δ + ⅑ δ² + ⁴⁄₈₁ δ³ + O(δ⁴)`. -/
lemma eps_isBigO : (fun δ : ℝ => 1 - (1 - δ) ^ (2 / 3 : ℝ) -
    (2 / 3 * δ + 1 / 9 * δ ^ 2 + 4 / 81 * δ ^ 3)) =O[𝓝 0] fun δ => δ ^ 4 := by
  have hc : Tendsto (fun δ : ℝ => 1 - (1 - δ) ^ (2 / 3 : ℝ)) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun δ : ℝ => 1 - (1 - δ) ^ (2 / 3 : ℝ)) 0 :=
      continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (by norm_num)))
    simpa [ContinuousAt] using this
  refine IsBigO.of_bound 1 ?_
  have h1 : ∀ᶠ δ : ℝ in 𝓝 0, |1 - (1 - δ) ^ (2 / 3 : ℝ)| < 1 / 10 := by
    have := hc.abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ δ : ℝ in 𝓝 0, |δ| < 1 / 10 := by
    have : Tendsto (fun δ : ℝ => |δ|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
    exact this.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h1, h2] with δ h1 h2
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ δ ^ 4)]
  set e := 1 - (1 - δ) ^ (2 / 3 : ℝ) with he
  have hδ := abs_lt.1 h2
  have hrel : (1 - e) ^ 3 = (1 - δ) ^ 2 := by
    rw [he, sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      ← Real.rpow_natCast]
    norm_num
  set T := 2 / 3 * δ + 1 / 9 * δ ^ 2 + 4 / 81 * δ ^ 3 with hT
  have he' := abs_lt.1 h1
  have hpow : ∀ n : ℕ, |δ ^ (n + 1)| ≤ 1 / 10 := fun n => by
    rw [abs_pow, pow_succ]
    have : |δ| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg δ) (by linarith)
    nlinarith [abs_nonneg δ, pow_nonneg (abs_nonneg δ) n]
  have b2 := abs_le.1 (hpow 1)
  have b3 := abs_le.1 (hpow 2)
  have b4 := abs_le.1 (hpow 3)
  have b5 := abs_le.1 (hpow 4)
  simp only [Nat.reduceAdd] at b2 b3 b4 b5
  have hT1 : |T| < 1 / 10 := by
    rw [abs_lt, hT]; constructor <;> linarith
  have hT' := abs_lt.1 hT1
  -- the polynomial identity behind the estimate
  have hid : (e - T) * (3 - 3 * (e + T) + (e ^ 2 + e * T + T ^ 2)) =
      δ ^ 4 * ((45927 - 30618 * δ - 8505 * δ ^ 2 - 3564 * δ ^ 3 - 432 * δ ^ 4 - 64 * δ ^ 5) /
        531441) := by
    have h3 : (e - T) * (3 - 3 * (e + T) + (e ^ 2 + e * T + T ^ 2)) =
        1 - (1 - e) ^ 3 - (3 * T - 3 * T ^ 2 + T ^ 3) := by ring
    rw [h3, hrel, hT]; ring
  have hK : 1 ≤ 3 - 3 * (e + T) + (e ^ 2 + e * T + T ^ 2) := by
    nlinarith [sq_nonneg (e + T), sq_nonneg (e - T)]
  have hQ : |(45927 - 30618 * δ - 8505 * δ ^ 2 - 3564 * δ ^ 3 - 432 * δ ^ 4 - 64 * δ ^ 5) /
        531441| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have h4 : 0 ≤ δ ^ 4 := by positivity
  have h5 : |e - T| * 1 ≤ δ ^ 4 * 1 := by
    calc |e - T| * 1 ≤ |e - T| * |3 - 3 * (e + T) + (e ^ 2 + e * T + T ^ 2)| :=
          mul_le_mul_of_nonneg_left (hK.trans (le_abs_self _)) (abs_nonneg _)
      _ = δ ^ 4 * |(45927 - 30618 * δ - 8505 * δ ^ 2 - 3564 * δ ^ 3 - 432 * δ ^ 4 -
            64 * δ ^ 5) / 531441| := by rw [← abs_mul, hid, abs_mul, abs_of_nonneg h4]
      _ ≤ δ ^ 4 * 1 := mul_le_mul_of_nonneg_left hQ h4
  linarith

/-- `(1 - (1 - δ)^(2/3))³ = ⁸⁄₂₇ δ³ + ⁴⁄₂₇ δ⁴ + O(δ⁵)`. -/
lemma cusp_isBigO : (fun δ : ℝ => (1 - (1 - δ) ^ (2 / 3 : ℝ)) ^ 3 -
    (8 / 27 * δ ^ 3 + 4 / 27 * δ ^ 4)) =O[𝓝 0] fun δ => δ ^ 5 := by
  have hb : ∀ {f : ℝ → ℝ}, ContinuousAt f 0 → f =O[𝓝 0] fun _ => (1 : ℝ) := fun hf =>
    hf.tendsto.isBigO_one ℝ
  have h1 := eps_isBigO
  have hid : (fun δ : ℝ => δ) =O[𝓝 0] fun _ => (1 : ℝ) := hb continuousAt_id
  -- the difference of the cubes of `ε` and of its third-order part
  set T : ℝ → ℝ := fun δ => 2 / 3 * δ + 1 / 9 * δ ^ 2 + 4 / 81 * δ ^ 3 with hT
  set e : ℝ → ℝ := fun δ => 1 - (1 - δ) ^ (2 / 3 : ℝ) with he
  have hTO : T =O[𝓝 0] fun δ => δ := by
    have : T = fun δ => δ * (2 / 3 + 1 / 9 * δ + 4 / 81 * δ ^ 2) := by ext δ; simp only [hT]; ring
    rw [this]
    simpa using (isBigO_refl (fun δ : ℝ => δ) (𝓝 0)).mul
      (hb (f := fun δ : ℝ => 2 / 3 + 1 / 9 * δ + 4 / 81 * δ ^ 2)
        (Continuous.continuousAt (by fun_prop)))
  have h4 : (fun δ : ℝ => δ ^ 4) =O[𝓝 0] fun δ => δ := by
    have : (fun δ : ℝ => δ ^ 4) = fun δ => δ * δ ^ 3 := by ext δ; ring
    rw [this]
    simpa using (isBigO_refl (fun δ : ℝ => δ) (𝓝 0)).mul (hb (f := fun δ : ℝ => δ ^ 3)
        (Continuous.continuousAt (by fun_prop)))
  have heO : e =O[𝓝 0] fun δ => δ := by
    have : e = fun δ => (1 - (1 - δ) ^ (2 / 3 : ℝ) -
      (2 / 3 * δ + 1 / 9 * δ ^ 2 + 4 / 81 * δ ^ 3)) + T δ := by ext δ; simp only [he, hT]; ring
    rw [this]; exact (h1.trans h4).add hTO
  have hK : (fun δ => e δ ^ 2 + e δ * T δ + T δ ^ 2) =O[𝓝 0] fun δ => δ ^ 2 := by
    refine ((heO.pow 2).add ?_).add (hTO.pow 2)
    simpa [sq] using heO.mul hTO
  have h2 : (fun δ => (e δ - T δ) * (e δ ^ 2 + e δ * T δ + T δ ^ 2)) =O[𝓝 0] fun δ => δ ^ 5 := by
    have h3 := h1.mul hK
    have h6 : (fun δ : ℝ => δ ^ 4 * δ ^ 2) =O[𝓝 0] fun δ => δ ^ 5 := by
      have : (fun δ : ℝ => δ ^ 4 * δ ^ 2) = fun δ => δ ^ 5 * δ := by ext δ; ring
      rw [this]; simpa using (isBigO_refl (fun δ : ℝ => δ ^ 5) (𝓝 0)).mul hid
    exact h3.trans h6
  have h5 : (fun δ => T δ ^ 3 - (8 / 27 * δ ^ 3 + 4 / 27 * δ ^ 4)) =O[𝓝 0] fun δ => δ ^ 5 := by
    have : (fun δ => T δ ^ 3 - (8 / 27 * δ ^ 3 + 4 / 27 * δ ^ 4)) = fun δ => δ ^ 5 *
        (22 / 243 + 17 / 729 * δ + 44 / 6561 * δ ^ 2 + 16 / 19683 * δ ^ 3 +
          64 / 531441 * δ ^ 4) := by
      ext δ; simp only [hT]; ring
    rw [this]
    simpa using (isBigO_refl (fun δ : ℝ => δ ^ 5) (𝓝 0)).mul
      (hb (Continuous.continuousAt (by fun_prop)))
  have := h2.add h5
  refine this.congr_left fun δ => ?_
  simp only [he]; ring

/-- **Proposition 4.1**, the series: along the astroid at the cusp `(1, 0)`, with `δ = 1 - X`,
`Y² = ⁸⁄₂₇ δ³ + ⁴⁄₂₇ δ⁴ + O(δ⁵)`. -/
theorem cusp_series : (fun z : ℂ => z.im ^ 2 -
    (8 / 27 * (1 - z.re) ^ 3 + 4 / 27 * (1 - z.re) ^ 4)) =O[𝓝[astroid] 1]
      fun z => (1 - z.re) ^ 5 := by
  have h1 : Tendsto (fun z : ℂ => 1 - z.re) (𝓝[astroid] 1) (𝓝 0) := by
    have : Continuous fun z : ℂ => 1 - z.re := continuous_const.sub Complex.continuous_re
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine (cusp_isBigO.comp_tendsto h1).congr' ?_ (EventuallyEq.refl _ _)
  have h2 : ∀ᶠ z : ℂ in 𝓝[astroid] 1, 0 < z.re :=
    ((Complex.continuous_re.tendsto 1).mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simp))
  filter_upwards [h2, self_mem_nhdsWithin] with z hz hm
  simp only [Function.comp]
  rw [astroid_cusp_eq hm hz.le]

/-! ### The cusp constant of the tower -/

lemma tendsto_one_sub_rpow (r : ℝ) :
    Tendsto (fun x : ℝ => (1 - x ^ r) / (1 - x)) (𝓝[≠] 1) (𝓝 r) := by
  have h := Real.hasDerivAt_rpow_const (x := 1) (p := r) (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one, hasDerivAt_iff_tendsto_slope] at h
  refine h.congr fun x => ?_
  rw [slope_def_field, Real.one_rpow, ← neg_sub 1 x, ← neg_sub 1 (x ^ r), neg_div_neg_eq]

/-- Near the cusp, a point of `|x|^p + |y|^p = 1` other than `1` has `x ≠ 1`. -/
lemma tendsto_re_punctured {r : ℝ} (hr : 0 < r) :
    Tendsto Complex.re (𝓝[lameCurve r \ {1}] 1) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨by simpa using (Complex.continuous_re.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz h
  have h1 : |z.re| ^ r + |z.im| ^ r = 1 := hz.1
  have h2 : z.re = 1 := h
  rw [h2, abs_one, Real.one_rpow, add_eq_left, Real.rpow_eq_zero (abs_nonneg _) hr.ne',
    abs_eq_zero] at h1
  exact hz.2 (Complex.ext h2 h1)

/-- The point `1` is an accumulation point of the curve, so the limits along the curve below are not
statements about an empty set. -/
lemma neBot_cusp {r : ℝ} (hr : 0 < r) : (𝓝[lameCurve r \ {1}] 1).NeBot := by
  have h : Tendsto (fun ε : ℝ => (((1 - ε ^ r) ^ (1 / r) : ℝ) : ℂ) + ε * Complex.I) (𝓝[>] 0)
      (𝓝[lameCurve r \ {1}] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : ContinuousAt
          (fun ε : ℝ => (((1 - ε ^ r) ^ (1 / r) : ℝ) : ℂ) + ε * Complex.I) 0 := by
        refine ContinuousAt.add (Complex.continuous_ofReal.continuousAt.comp ?_) (by fun_prop)
        refine ContinuousAt.rpow_const (continuousAt_const.sub
          (Real.continuousAt_rpow_const _ _ (Or.inr hr.le))) (Or.inr (by positivity))
      have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [Real.zero_rpow hr.ne'] using h2
    · have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
      filter_upwards [h1, self_mem_nhdsWithin] with ε h1 h0
      have h0 : 0 < ε := h0
      have h2 : 0 ≤ 1 - ε ^ r := by linarith [Real.rpow_le_one h0.le h1.le hr.le]
      refine ⟨?_, fun h => ?_⟩
      · change |_| ^ r + |_| ^ r = 1
        have e1 : ((((1 - ε ^ r) ^ (1 / r) : ℝ) : ℂ) + ε * Complex.I).re =
            (1 - ε ^ r) ^ (1 / r) := by simp
        have e2 : ((((1 - ε ^ r) ^ (1 / r) : ℝ) : ℂ) + ε * Complex.I).im = ε := by simp
        rw [e1, e2, abs_of_pos h0, abs_of_nonneg (Real.rpow_nonneg h2 _), ← Real.rpow_mul h2,
          one_div_mul_cancel hr.ne', Real.rpow_one]
        ring
      · have := congrArg Complex.im h
        exact h0.ne' (by simpa using this)
  exact h.neBot

/-- **Remark 3.1**, the local cusp constant: on the tower curve of index `p_k = 2/(2k+1)`,
`Y² / δ^(2k+1) → (2/(2k+1))^(2k+1)` at the cusp `(1, 0)`. -/
theorem cusp_constant_tower (k : ℕ) :
    Tendsto (fun z : ℂ => z.im ^ 2 / (1 - z.re) ^ (2 * k + 1)) (𝓝[lameCurve (p k) \ {1}] 1)
      (𝓝 ((2 / (2 * k + 1) : ℝ) ^ (2 * k + 1))) := by
  have h1 := ((tendsto_one_sub_rpow (p k)).comp (tendsto_re_punctured (p_pos k))).pow (2 * k + 1)
  refine h1.congr' ?_
  have h2 : ∀ᶠ z : ℂ in 𝓝[lameCurve (p k) \ {1}] 1, 0 < z.re :=
    ((Complex.continuous_re.tendsto 1).mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simp))
  filter_upwards [h2, self_mem_nhdsWithin] with z hz hm
  simp only [Function.comp]
  rw [im_sq_of_mem k hm.1, abs_of_pos hz, div_pow]

/-- **Remark 3.1**, the Puiseux exponent: at the cusp `|Y|` is of the order `δ^((2k+1)/2)`, half the
odd integer `2k+1`. -/
theorem cusp_puiseux (k : ℕ) :
    Tendsto (fun z : ℂ => |z.im| / (1 - z.re) ^ ((2 * k + 1) / 2 : ℝ))
      (𝓝[lameCurve (p k) \ {1}] 1) (𝓝 (√((2 / (2 * k + 1) : ℝ) ^ (2 * k + 1)))) := by
  refine ((cusp_constant_tower k).sqrt).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hm
  have h1 : |z.re| ^ p k + |z.im| ^ p k = 1 := hm.1
  have h2 : |z.re| ≤ 1 := by
    by_contra h
    have h3 := Real.one_lt_rpow (not_le.1 h) (p_pos k)
    have h4 := Real.rpow_nonneg (abs_nonneg z.im) (p k)
    linarith
  have h3 : 0 ≤ 1 - z.re := by linarith [le_abs_self z.re]
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul h3]
  congr 2; push_cast; ring

/-- **Proposition 4.1**, the limit: `Y² / δ³ → 8/27` at the cusp of the astroid. -/
theorem cusp_constant : Tendsto (fun z : ℂ => z.im ^ 2 / (1 - z.re) ^ 3) (𝓝[astroid \ {1}] 1)
    (𝓝 (8 / 27)) := by
  have h := cusp_constant_tower 1
  rw [p_one, show (2 / (2 * ((1 : ℕ) : ℝ) + 1)) ^ (2 * 1 + 1) = 8 / 27 by norm_num] at h
  exact h

/-! ### First derivation: the cubic cover -/

/-- **Proposition 4.1**, cubic cover. The map `(u, v) ↦ (u³, v³)` sends the unit circle onto the
astroid. At `(1, 0)` the tangency is quadratic, `δ / v² → 3/2` for `δ = 1 - u³`, so for `Y = v³` one
has `Y² / δ³ → (2/3)³ = 8/27`. -/
theorem cusp_cubic_cover :
    astroid = (fun z : ℂ => (⟨z.re ^ 3, z.im ^ 3⟩ : ℂ)) '' Metric.sphere 0 1 ∧
    Tendsto (fun z : ℂ => (1 - z.re ^ 3) / z.im ^ 2) (𝓝[Metric.sphere 0 1 \ {1}] 1)
      (𝓝 (3 / 2)) ∧
    Tendsto (fun z : ℂ => (z.im ^ 3) ^ 2 / (1 - z.re ^ 3) ^ 3) (𝓝[Metric.sphere 0 1 \ {1}] 1)
      (𝓝 (8 / 27)) := by
  have hre : ∀ᶠ z : ℂ in 𝓝[Metric.sphere 0 1 \ {1}] 1, 0 < z.re :=
    ((Complex.continuous_re.tendsto 1).mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simp))
  have key : Tendsto (fun z : ℂ => (1 - z.re ^ 3) / z.im ^ 2) (𝓝[Metric.sphere 0 1 \ {1}] 1)
      (𝓝 (3 / 2)) := by
    have h1 : ContinuousAt (fun x : ℝ => (1 + x + x ^ 2) / (1 + x)) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h2 : Tendsto (fun z : ℂ => (1 + z.re + z.re ^ 2) / (1 + z.re))
        (𝓝[Metric.sphere 0 1 \ {1}] 1) (𝓝 (3 / 2)) := by
      have h3 : Tendsto Complex.re (𝓝[Metric.sphere 0 1 \ {1}] 1) (𝓝 1) := by
        simpa using (Complex.continuous_re.tendsto 1).mono_left nhdsWithin_le_nhds
      have h4 := h1.tendsto.comp h3
      rw [show ((1 + 1 + 1 ^ 2) / (1 + 1) : ℝ) = 3 / 2 by norm_num] at h4
      exact h4
    refine h2.congr' ?_
    filter_upwards [hre, self_mem_nhdsWithin] with z hz hm
    have h5 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := mem_sphere_zero_iff_norm.1 hm.1
      rw [← sq_eq_sq₀ (norm_nonneg _) one_pos.le, Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    have h6 : z.re ≠ 1 := fun h => hm.2 (Complex.ext h (by
      rw [h] at h5; simpa using (by linarith : z.im ^ 2 = 0)))
    have h7 : z.im ^ 2 = (1 - z.re) * (1 + z.re) := by linarith
    have h8 : 1 - z.re ≠ 0 := sub_ne_zero.2 (Ne.symm h6)
    have h9 : 1 + z.re ≠ 0 := by positivity
    rw [h7]; field_simp; ring
  refine ⟨astroid_eq_cubes, key, ?_⟩
  have := (key.inv₀ (by norm_num)).pow 3
  convert this using 2
  · rw [inv_div, div_pow]; ring
  · norm_num

/-! ### Second derivation: envelope degeneration -/

/-- **Proposition 4.1**, envelope degeneration. In the family of Corollary 2.2 take the first
semi-axis `1 - ε`. The point of contact with the envelope is `x = (1-ε)^(3/2)`, `y = ε^(3/2)`. As
`ε → 0` it goes to the cusp, `ε / δ → 2/3`, and `Y² / δ³ → 8/27`. -/
theorem cusp_envelope_degeneration :
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y →
      ((F 2 1 (1 - ε) (x, y) = 0 ∧ HasDerivAt (fun s => F 2 1 s (x, y)) 0 (1 - ε)) ↔
        x = (1 - ε) ^ (3 / 2 : ℝ) ∧ y = ε ^ (3 / 2 : ℝ))) ∧
    Tendsto (fun ε : ℝ => ((1 - ε) ^ (3 / 2 : ℝ), ε ^ (3 / 2 : ℝ))) (𝓝[>] 0) (𝓝 (1, 0)) ∧
    Tendsto (fun ε : ℝ => ε / (1 - (1 - ε) ^ (3 / 2 : ℝ))) (𝓝[>] 0) (𝓝 (2 / 3)) ∧
    Tendsto (fun ε : ℝ => (ε ^ (3 / 2 : ℝ)) ^ 2 / (1 - (1 - ε) ^ (3 / 2 : ℝ)) ^ 3) (𝓝[>] 0)
      (𝓝 (8 / 27)) := by
  refine ⟨fun ε hε x y hx hy => ?_, ?_, ?_⟩
  · have h1 : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have h2 : axis 1 (1 - ε) = ε := by rw [axis]; simp
    have key : ∀ {z ζ : ℝ}, 0 < z → 0 < ζ → ((z / ζ) ^ (2 : ℝ) = ζ ^ (1 : ℝ) ↔
        z = ζ ^ (3 / 2 : ℝ)) := by
      intro z ζ hz hζ
      rw [split_iff (μ := 2 / 3) two_pos one_pos (by norm_num) hz hζ, Real.rpow_one]
      constructor
      · intro h; rw [← h, ← Real.rpow_mul hz.le]; norm_num
      · intro h; rw [h, ← Real.rpow_mul hζ.le]; norm_num
    rw [envelope_split two_pos one_pos hx hy h1, h2, key hx h1.1, key hy hε.1]
  · have h1 : ContinuousAt (fun ε : ℝ => ((1 - ε) ^ (3 / 2 : ℝ), ε ^ (3 / 2 : ℝ))) 0 :=
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))).prodMk
        (continuousAt_id.rpow_const (Or.inr (by norm_num)))
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h2
  · have h1 : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun ε : ℝ => 1 - ε := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε h
        have h2 : (1 : ℝ) - ε = 1 := h
        have h3 : (0 : ℝ) < ε := hε
        linarith
    have h2 := ((tendsto_one_sub_rpow (3 / 2)).comp h1).inv₀ (by norm_num)
    have h3 : Tendsto (fun ε : ℝ => ε / (1 - (1 - ε) ^ (3 / 2 : ℝ))) (𝓝[>] 0) (𝓝 (2 / 3)) := by
      convert h2 using 2
      · simp only [Function.comp]; rw [inv_div, sub_sub_cancel]
      · norm_num
    refine ⟨h3, ?_⟩
    have h4 := h3.pow 3
    refine (h4.congr' ?_).trans_eq (by norm_num)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [div_pow, ← Real.rpow_natCast (ε ^ (3 / 2 : ℝ)), ← Real.rpow_mul (le_of_lt hε),
      ← Real.rpow_natCast ε]
    norm_num

/-! ### Third derivation: the boundary critical point -/

lemma laurent_four : laurent 4 = fun z => 3 / 4 * z + 1 / 4 * z ^ (-3 : ℤ) := by
  ext z
  rw [laurent]
  norm_num
  ring

lemma laurent_four_deriv {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (laurent 4) (3 / 4 * (1 - z ^ (-4 : ℤ))) z := by
  rw [laurent_four]
  refine (((hasDerivAt_id z).const_mul (3 / 4 : ℂ)).fun_add
    ((hasDerivAt_zpow (-3) z (Or.inl hz)).const_mul (1 / 4 : ℂ))).congr_deriv ?_
  norm_num; ring

lemma laurent_four_deriv2 {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (deriv (laurent 4)) (3 * z ^ (-5 : ℤ)) z := by
  have h : deriv (laurent 4) =ᶠ[𝓝 z] fun z => 3 / 4 * (1 - z ^ (-4 : ℤ)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using (laurent_four_deriv hw).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ h
  convert ((hasDerivAt_zpow (-4) z (Or.inl hz)).const_sub 1).const_mul (3 / 4 : ℂ) using 1
  norm_num; ring

lemma laurent_four_deriv3 {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (deriv (deriv (laurent 4))) (-15 * z ^ (-6 : ℤ)) z := by
  have h : deriv (deriv (laurent 4)) =ᶠ[𝓝 z] fun z => 3 * z ^ (-5 : ℤ) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using (laurent_four_deriv2 hw).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ h
  convert (hasDerivAt_zpow (-5) z (Or.inl hz)).const_mul (3 : ℂ) using 1
  norm_num; ring

/-- `f³ - g³` is small when `f - g` is: the bound used for both coordinates. -/
lemma isBigO_pow_three_sub {f g : ℝ → ℝ} {a b : ℕ}
    (h : (fun ω => f ω - g ω) =O[𝓝 0] fun ω => ω ^ a)
    (hf : f =O[𝓝 0] fun ω => ω ^ b) (hg : g =O[𝓝 0] fun ω => ω ^ b) :
    (fun ω => f ω ^ 3 - g ω ^ 3) =O[𝓝 0] fun ω => ω ^ (a + 2 * b) := by
  have h1 : (fun ω => f ω ^ 2 + f ω * g ω + g ω ^ 2) =O[𝓝 0] fun ω => ω ^ (2 * b) := by
    have e : ∀ ω : ℝ, (ω ^ b) ^ 2 = ω ^ (2 * b) := fun ω => by ring
    refine IsBigO.add (IsBigO.add ?_ ?_) ?_
    · simpa only [e] using hf.pow 2
    · simpa only [← sq, e] using hf.mul hg
    · simpa only [e] using hg.pow 2
  refine (h.mul h1).congr (fun ω => by ring) fun ω => by ring

lemma eventually_abs_le_one : ∀ᶠ ω : ℝ in 𝓝 0, |ω| ≤ 1 := by
  have : Tendsto (fun ω : ℝ => |ω|) (𝓝 0) (𝓝 0) := by simpa using continuous_abs.tendsto (0 : ℝ)
  exact (this.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le

/-- **Proposition 4.1**, boundary critical point. The map `w(z) = ¼(3z + z⁻³)` sends `|z| = 1` onto
the astroid. Its derivative `¾(1 - z⁻⁴)` vanishes exactly at `z⁴ = 1`, `w''(1) = 3` and
`w'''(1) = -15`. On the circle `z = e^{iω}`, `δ = (3/2) ω² + O(ω⁴)` and `Y = ω³ + O(ω⁵)`, and
hence `Y² / δ³ → 8/27`. -/
theorem cusp_critical_point :
    (∀ z, laurent 4 z = 1 / 4 * (3 * z + z ^ (-3 : ℤ))) ∧
    laurent 4 '' Metric.sphere 0 1 = astroid ∧
    (∀ z ≠ 0, deriv (laurent 4) z = 3 / 4 * (1 - z ^ (-4 : ℤ)) ∧
      (deriv (laurent 4) z = 0 ↔ z ^ 4 = 1)) ∧
    iteratedDeriv 2 (laurent 4) 1 = 3 ∧ iteratedDeriv 3 (laurent 4) 1 = -15 ∧
    (fun ω : ℝ => 1 - (laurent 4 (Complex.exp (ω * Complex.I))).re - 3 / 2 * ω ^ 2) =O[𝓝 0]
      (fun ω => ω ^ 4) ∧
    (fun ω : ℝ => (laurent 4 (Complex.exp (ω * Complex.I))).im - ω ^ 3) =O[𝓝 0]
      (fun ω => ω ^ 5) ∧
    Tendsto (fun ω : ℝ => (laurent 4 (Complex.exp (ω * Complex.I))).im ^ 2 /
      (1 - (laurent 4 (Complex.exp (ω * Complex.I))).re) ^ 3) (𝓝[≠] 0) (𝓝 (8 / 27)) := by
  have hpow : ∀ {a b : ℕ}, b ≤ a → (fun ω : ℝ => ω ^ a) =O[𝓝 0] fun ω => ω ^ b := by
    intro a b hab
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_abs_le_one] with ω hω
    rw [one_mul, norm_pow, norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg _) hω hab
  have hcos : (fun ω : ℝ => Real.cos ω - (1 - ω ^ 2 / 2)) =O[𝓝 0] fun ω => ω ^ 4 := by
    refine IsBigO.of_bound (5 / 96) ?_
    filter_upwards [eventually_abs_le_one] with ω hω
    rw [norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact Real.cos_bound hω
  have hsin : (fun ω : ℝ => Real.sin ω - ω) =O[𝓝 0] fun ω => ω ^ 3 := by
    have h1 : (fun ω : ℝ => Real.sin ω - (ω - ω ^ 3 / 6)) =O[𝓝 0] fun ω => ω ^ 5 := by
      refine IsBigO.of_bound (1 / 100) ?_
      filter_upwards [eventually_abs_le_one] with ω hω
      rw [norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm, mul_one_div]
      exact Real.sin_bound hω
    have h2 : (fun ω : ℝ => 1 / 6 * ω ^ 3) =O[𝓝 0] fun ω => ω ^ 3 :=
      (isBigO_refl (fun ω : ℝ => ω ^ 3) (𝓝 0)).const_mul_left (1 / 6)
    exact ((h1.trans (hpow (by norm_num))).sub h2).congr_left fun ω => by ring
  have hδ : (fun ω : ℝ => 1 - (laurent 4 (Complex.exp (ω * Complex.I))).re - 3 / 2 * ω ^ 2)
      =O[𝓝 0] (fun ω => ω ^ 4) := by
    have h1 : (fun ω : ℝ => Real.cos ω ^ 3 - (1 - ω ^ 2 / 2) ^ 3) =O[𝓝 0] fun ω => ω ^ 4 := by
      have := isBigO_pow_three_sub (b := 0) hcos
        (by simpa using (Real.continuous_cos.tendsto (0 : ℝ)).isBigO_one ℝ)
        (by simpa using ((by fun_prop : Continuous fun ω : ℝ => 1 - ω ^ 2 / 2).tendsto
          (0 : ℝ)).isBigO_one ℝ)
      simpa using this
    have h2 : (fun ω : ℝ => 3 / 4 * ω ^ 4 - 1 / 8 * ω ^ 6) =O[𝓝 0] fun ω => ω ^ 4 :=
      ((isBigO_refl _ _).const_mul_left _).sub ((hpow (by norm_num)).const_mul_left _)
    refine (h1.add h2).neg_left.congr_left fun ω => ?_
    simp only [laurent_four_exp]; ring
  have hY : (fun ω : ℝ => (laurent 4 (Complex.exp (ω * Complex.I))).im - ω ^ 3) =O[𝓝 0]
      (fun ω => ω ^ 5) := by
    have h1 : (fun ω : ℝ => ω) =O[𝓝 0] fun ω => ω ^ 1 := by simpa using isBigO_refl _ _
    have h2 : Real.sin =O[𝓝 0] fun ω => ω ^ 1 :=
      ((hsin.trans (hpow (by norm_num))).add h1).congr_left fun ω => by ring
    simpa only [laurent_four_exp] using isBigO_pow_three_sub hsin h2 h1
  refine ⟨fun z => by rw [laurent_four]; ring, ?_, fun z hz => ⟨(laurent_four_deriv hz).deriv, ?_⟩,
    ?_, ?_, hδ, hY, ?_⟩
  · rw [astroid_eq_hypocycloid, laurent_image (by norm_num)]
  · rw [(laurent_four_deriv hz).deriv, mul_eq_zero_iff_left (by norm_num), sub_eq_zero,
      zpow_neg, eq_comm, inv_eq_one]
    norm_cast
  · rw [iteratedDeriv_succ, iteratedDeriv_one, (laurent_four_deriv2 one_ne_zero).deriv]
    norm_num
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      (laurent_four_deriv3 one_ne_zero).deriv]
    norm_num
  · have small : ∀ {f : ℝ → ℝ} {a b : ℕ}, f =O[𝓝 0] (fun ω => ω ^ a) → b < a →
        Tendsto (fun ω => f ω / ω ^ b) (𝓝[≠] 0) (𝓝 0) := by
      intro f a b hf hab
      have h1 : (fun ω : ℝ => ω ^ a) =o[𝓝 0] fun ω => ω ^ b := isLittleO_pow_pow hab
      exact ((hf.trans_isLittleO h1).tendsto_div_nhds_zero).mono_left nhdsWithin_le_nhds
    have h1 := (small hδ (by norm_num : 2 < 4)).add_const (3 / 2)
    have h2 := (small hY (by norm_num : 3 < 5)).add_const 1
    have h3 := (h2.pow 2).div (h1.pow 3) (by norm_num)
    rw [show ((0 + 1) ^ 2 / (0 + 3 / 2) ^ 3 : ℝ) = 8 / 27 by norm_num] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω hω
    have hω : ω ≠ 0 := hω
    have e1 : ∀ x : ℝ, (x - ω ^ 3) / ω ^ 3 + 1 = x / ω ^ 3 := fun x => by field_simp; ring
    have e2 : ∀ x : ℝ, (x - 3 / 2 * ω ^ 2) / ω ^ 2 + 3 / 2 = x / ω ^ 2 := fun x => by
      field_simp; ring
    rw [Pi.div_apply, e1, e2, div_pow, div_pow, ← pow_mul, ← pow_mul,
      div_div_div_cancel_right₀ (by positivity)]

/-! ### Several equal ordinates -/

/-- The point `(1, 0)` is an accumulation point of the set in `cusp_equal_ordinates`. -/
lemma neBot_equal_ordinates {r : ℕ} (hr : r ≠ 0) :
    (𝓝[{q : ℝ × (Fin r → ℝ) | |q.1| ^ (2 / 3 : ℝ) + ∑ j, |q.2 j| ^ (2 / 3 : ℝ) = 1 ∧
        (∀ i j, |q.2 i| = |q.2 j|)} \ {(1, 0)}] (1, 0)).NeBot := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have h : Tendsto (fun ε : ℝ => ((1 - r * ε ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ), fun _ : Fin r => ε))
      (𝓝[>] 0) (𝓝[{q : ℝ × (Fin r → ℝ) | |q.1| ^ (2 / 3 : ℝ) + ∑ j, |q.2 j| ^ (2 / 3 : ℝ) = 1 ∧
        (∀ i j, |q.2 i| = |q.2 j|)} \ {(1, 0)}] (1, 0)) := by
    have hc : ContinuousAt (fun ε : ℝ => r * ε ^ (2 / 3 : ℝ)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : ContinuousAt (fun ε : ℝ => ((1 - r * ε ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ),
          fun _ : Fin r => ε)) 0 :=
        ContinuousAt.prodMk ((continuousAt_const.sub hc).rpow_const (Or.inr (by norm_num)))
          (continuousAt_pi.2 fun _ => continuousAt_id)
      have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simp only [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), mul_zero, sub_zero,
        Real.one_rpow] at h2
      exact h2
    · have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, r * ε ^ (2 / 3 : ℝ) < 1 := by
        refine nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds ?_))
        simp only
        rw [Real.zero_rpow (by norm_num), mul_zero]; exact one_pos
      filter_upwards [h1, self_mem_nhdsWithin] with ε h1 h0
      have h0 : 0 < ε := h0
      have h2 : 0 ≤ 1 - r * ε ^ (2 / 3 : ℝ) := by linarith
      refine ⟨⟨?_, fun _ _ => rfl⟩, fun h => ?_⟩
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [abs_of_pos h0, abs_of_nonneg (Real.rpow_nonneg h2 _), ← Real.rpow_mul h2,
          show (3 / 2 * (2 / 3) : ℝ) = 1 by norm_num, Real.rpow_one]
        ring
      · have := congrFun (congrArg Prod.snd h) ⟨0, Nat.pos_of_ne_zero hr⟩
        exact h0.ne' this
  exact h.neBot

/-- The remark after Proposition 4.1: on `|X|^(2/3) + ∑_{j=1}^r |Y_j|^(2/3) = 1` with all `|Y_j|`
equal, `∑ Y_j² / δ³ → 8/(27 r²)` as the point goes to `(1, 0)`. -/
theorem cusp_equal_ordinates {r : ℕ} (hr : r ≠ 0) :
    Tendsto (fun q : ℝ × (Fin r → ℝ) => (∑ j, q.2 j ^ 2) / (1 - q.1) ^ 3)
      (𝓝[{q | |q.1| ^ (2 / 3 : ℝ) + ∑ j, |q.2 j| ^ (2 / 3 : ℝ) = 1 ∧
        (∀ i j, |q.2 i| = |q.2 j|)} \ {(1, 0)}] (1, 0)) (𝓝 (8 / (27 * r ^ 2) : ℝ)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  set S : Set (ℝ × (Fin r → ℝ)) := {q | |q.1| ^ (2 / 3 : ℝ) + ∑ j, |q.2 j| ^ (2 / 3 : ℝ) = 1 ∧
        (∀ i j, |q.2 i| = |q.2 j|)} \ {(1, 0)} with hS
  have h1 : Tendsto Prod.fst (𝓝[S] ((1 : ℝ), (0 : Fin r → ℝ))) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq h
    have h2 : q.1 = 1 := h
    have h3 := hq.1.1
    rw [h2, abs_one, Real.one_rpow, add_eq_left,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _] at h3
    refine hq.2 (Prod.ext h2 (funext fun j => ?_))
    have h4 := h3 j (Finset.mem_univ j)
    rwa [Real.rpow_eq_zero (abs_nonneg _) (by norm_num), abs_eq_zero] at h4
  have h2 := (((tendsto_one_sub_rpow (2 / 3)).comp h1).pow 3).div_const ((r : ℝ) ^ 2)
  rw [show (2 / 3 : ℝ) ^ 3 / (r : ℝ) ^ 2 = 8 / (27 * r ^ 2) by field_simp; norm_num] at h2
  refine h2.congr' ?_
  have h3 : ∀ᶠ q : ℝ × (Fin r → ℝ) in 𝓝[S] (1, 0), 0 < q.1 :=
    ((continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds one_pos)
  filter_upwards [h3, self_mem_nhdsWithin] with q hq hm
  obtain ⟨h4, h5⟩ := hm.1
  have i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have h6 : ∑ j, |q.2 j| ^ (2 / 3 : ℝ) = r * |q.2 i0| ^ (2 / 3 : ℝ) := by
    rw [Finset.sum_congr rfl fun j _ => by rw [h5 j i0]]; simp
  have h7 : ∑ j, q.2 j ^ 2 = r * |q.2 i0| ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ => by rw [← sq_abs, h5 j i0]]; simp
  have h8 : |q.2 i0| ^ 2 = ((1 - q.1 ^ (2 / 3 : ℝ)) / r) ^ 3 := by
    rw [h6, abs_of_pos hq] at h4
    have : (1 - q.1 ^ (2 / 3 : ℝ)) / r = |q.2 i0| ^ (2 / 3 : ℝ) := by
      field_simp; linarith
    rw [this, ← Real.rpow_natCast (|q.2 i0| ^ (2 / 3 : ℝ)), ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_natCast]
    norm_num
  simp only [Function.comp]
  rw [h7, h8]
  field_simp

end AstroidTower
