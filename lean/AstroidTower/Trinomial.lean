/-
"The Astroid Tower", Remark 7.1, the last sentence: the trinomial curves `(x₁/a)^m + (x₂/b)^m +
(x₃/c)^m = 0` on a fundamental triangle, and their evolvents of constant width.

The file proves
  * for a positive integer `m` the trinomial curve is, over `ℂ`, the Fermat curve `X^m + Y^m =
    Z^m`, up to a diagonal change of the coordinates;
  * the hypocycloid with three cusps is the trinomial curve with the exponent `-1/2` on its cusp
    triangle: in the barycentric coordinates of this triangle its equation is
    `±X^(-1/2) ± Y^(-1/2) ± Z^(-1/2) = 0`, or without roots
    `X²Y² + Y²Z² + Z²X² = 2XYZ(X + Y + Z)`;
  * the curves with the support function `c + b cos 3φ` have constant width `2c`, are convex
    exactly for `8|b| ≤ c`, and have this hypocycloid, enlarged by `9b`, as their evolute. So the
    evolvents of a trinomial curve include orbiform curves, as the remark says. That the trinomial
    curves with other exponents have such evolvents is not claimed.

The coordinates of a point of the hypocycloid are the squares of `s_j = (1 + 2 cos (t - 2πj/3)) /
3`. The numbers `s_j` have the sum `1` and the sum of squares `1`, so `s₀s₁ + s₁s₂ + s₂s₀ = 0`, and
division by `s₀s₁s₂` gives the equation. Conversely the equation without roots is the product of
the four equations with signs, and the circle `s₀ + s₁ + s₂ = 1 = s₀² + s₁² + s₂²` has the
parameter `t`.
-/
import AstroidTower.Curves
import AstroidTower.Width
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace AstroidTower

open Complex Set
open scoped Real

/-! ### Integer exponents: Fermat curves -/

/-- **Remark 7.1**, "Fermat curves at integer `m ≥ 1`": for a positive integer `m` and `a, b, c ≠ 0`
there is an invertible diagonal change of the homogeneous coordinates that carries the curve
`(x₁/a)^m + (x₂/b)^m + (x₃/c)^m = 0` over `ℂ` to the Fermat curve `X^m + Y^m = Z^m`. -/
theorem trinomial_fermat {m : ℕ} (hm : 0 < m) {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ d : Fin 3 → ℂ, (∀ i, d i ≠ 0) ∧ ∀ x : Fin 3 → ℂ,
      ((x 0 / a) ^ m + (x 1 / b) ^ m + (x 2 / c) ^ m = 0 ↔
        (d 0 * x 0) ^ m + (d 1 * x 1) ^ m = (d 2 * x 2) ^ m) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hm
  have h0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hζ
    exact neg_ne_zero.2 one_ne_zero hζ.symm
  refine ⟨![a⁻¹, b⁻¹, ζ * c⁻¹], fun i => ?_, fun x => ?_⟩
  · fin_cases i
    · exact inv_ne_zero ha
    · exact inv_ne_zero hb
    · exact mul_ne_zero h0 (inv_ne_zero hc)
  · simp only [Matrix.cons_val]
    rw [mul_assoc ζ, mul_pow ζ, hζ, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h

/-! ### The hypocycloid with three cusps -/

/-- The barycentric coordinates `X_j` with respect to the triangle with the vertices `1, ω, ω²`, `ω
= e^{2πi/3}`: the affine functions with the value `1` at `ω^j` and `0` at the other two vertices.
-/
noncomputable def bary (j : Fin 3) (z : ℂ) : ℝ :=
  1 / 3 + 2 / 3 * (z.re * Real.cos (2 * π * j / 3) + z.im * Real.sin (2 * π * j / 3))

lemma cos_third : Real.cos (2 * π * 1 / 3) = -1 / 2 ∧ Real.sin (2 * π * 1 / 3) = √3 / 2 ∧
    Real.cos (2 * π * 2 / 3) = -1 / 2 ∧ Real.sin (2 * π * 2 / 3) = -(√3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 2 * π * 1 / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · rw [show 2 * π * 1 / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  · rw [show 2 * π * 2 / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  · rw [show 2 * π * 2 / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]

lemma bary_eq (z : ℂ) : bary 0 z = 1 / 3 + 2 / 3 * z.re ∧
    bary 1 z = 1 / 3 + 2 / 3 * (-(1 / 2) * z.re + √3 / 2 * z.im) ∧
    bary 2 z = 1 / 3 + 2 / 3 * (-(1 / 2) * z.re - √3 / 2 * z.im) := by
  obtain ⟨h1, h2, h3, h4⟩ := cos_third
  refine ⟨?_, ?_, ?_⟩
  · simp [bary]
  · rw [bary, Fin.val_one, Nat.cast_one, h1, h2]; ring
  · rw [bary, Fin.val_two, Nat.cast_ofNat, h3, h4]; ring

/-- The three coordinates have the sum `1`. -/
theorem bary_sum (z : ℂ) : bary 0 z + bary 1 z + bary 2 z = 1 := by
  obtain ⟨h0, h1, h2⟩ := bary_eq z
  rw [h0, h1, h2]; ring

lemma sq_sqrt_three : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- The coordinates determine the point. -/
lemma bary_inj {z w : ℂ} (h : ∀ j, bary j z = bary j w) : z = w := by
  obtain ⟨a0, a1, a2⟩ := bary_eq z
  obtain ⟨b0, b1, b2⟩ := bary_eq w
  have h0 := h 0
  have h1 := h 1
  rw [a0, b0] at h0
  rw [a1, b1] at h1
  have hre : z.re = w.re := by linarith
  have h3 : √3 ≠ 0 := by positivity
  refine Complex.ext hre (mul_left_cancel₀ h3 ?_)
  rw [hre] at h1
  linarith

/-- The cusps of the hypocycloid are the vertices of the triangle: `bary j` is `1` at the cusp
`ω^j` and `0` at the two others. -/
theorem bary_cusp (i j : Fin 3) :
    bary j (exp ((2 * π * i / 3 : ℝ) * I)) = if i = j then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := cos_third
  have hs := sq_sqrt_three
  obtain ⟨b0, b1, b2⟩ := bary_eq (exp ((2 * π * i / 3 : ℝ) * I))
  rw [Complex.exp_ofReal_mul_I_re] at b0
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at b1 b2
  have hi : (Real.cos (2 * π * i / 3) = 1 ∧ Real.sin (2 * π * i / 3) = 0 ∧ i = 0) ∨
      (Real.cos (2 * π * i / 3) = -1 / 2 ∧ Real.sin (2 * π * i / 3) = √3 / 2 ∧ i = 1) ∨
      (Real.cos (2 * π * i / 3) = -1 / 2 ∧ Real.sin (2 * π * i / 3) = -(√3 / 2) ∧ i = 2) := by
    fin_cases i
    · exact Or.inl ⟨by simp, by simp, rfl⟩
    · exact Or.inr (Or.inl ⟨by simpa using h1, by simpa using h2, rfl⟩)
    · exact Or.inr (Or.inr ⟨by simpa using h3, by simpa using h4, rfl⟩)
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ <;> rw [e1] at b0 <;>
    rw [e1, e2] at b1 b2 <;> rcases hj with rfl | rfl | rfl
  · rw [b0, ite_eq_left rfl]; norm_num
  · rw [b1, ite_eq_right (by decide)]; norm_num
  · rw [b2, ite_eq_right (by decide)]; norm_num
  · rw [b0, ite_eq_right (by decide)]; norm_num
  · rw [b1, ite_eq_left rfl]; linear_combination 1 / 6 * hs
  · rw [b2, ite_eq_right (by decide)]; linear_combination -1 / 6 * hs
  · rw [b0, ite_eq_right (by decide)]; norm_num
  · rw [b1, ite_eq_right (by decide)]; linear_combination -1 / 6 * hs
  · rw [b2, ite_eq_left rfl]; linear_combination 1 / 6 * hs

/-- The point of the hypocycloid with three cusps with the parameter `t`. -/
lemma rolling_three (t : ℝ) : rolling 1 (1 / (3 : ℕ)) t =
    ⟨(2 * Real.cos t + Real.cos (2 * t)) / 3, (2 * Real.sin t - Real.sin (2 * t)) / 3⟩ := by
  rw [← laurent_exp three_ne_zero, laurent, ← Complex.exp_int_mul,
    show ((1 - (3 : ℕ) : ℤ) : ℂ) * (t * I) = (-(2 * t) : ℝ) * I by push_cast; ring]
  have h3 : ((3 : ℕ) : ℂ) = (3 : ℝ) := by norm_num
  have h2 : (((3 : ℕ) : ℂ) - 1) = (2 : ℝ) := by norm_num
  rw [h2, h3]
  apply Complex.ext
  · rw [Complex.div_ofReal_re, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · rw [Complex.div_ofReal_im, Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, sub_eq_add_neg]

/-- The square roots of the coordinates of a point of the hypocycloid, with signs. -/
noncomputable def cuspRoot (t : ℝ) (j : Fin 3) : ℝ := (1 + 2 * Real.cos (t - 2 * π * j / 3)) / 3

lemma cuspRoot_eq (t : ℝ) : cuspRoot t 0 = (1 + 2 * Real.cos t) / 3 ∧
    cuspRoot t 1 = (1 - Real.cos t + √3 * Real.sin t) / 3 ∧
    cuspRoot t 2 = (1 - Real.cos t - √3 * Real.sin t) / 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := cos_third
  refine ⟨?_, ?_, ?_⟩
  · simp [cuspRoot]
  · rw [cuspRoot, Fin.val_one, Nat.cast_one, Real.cos_sub, h1, h2]; ring
  · rw [cuspRoot, Fin.val_two, Nat.cast_ofNat, Real.cos_sub, h3, h4]; ring

/-- `s₀ + s₁ + s₂ = 1` and `s₀ s₁ + s₁ s₂ + s₂ s₀ = 0`. -/
lemma cuspRoot_sum (t : ℝ) : cuspRoot t 0 + cuspRoot t 1 + cuspRoot t 2 = 1 ∧
    cuspRoot t 0 * cuspRoot t 1 + cuspRoot t 1 * cuspRoot t 2 +
      cuspRoot t 2 * cuspRoot t 0 = 0 := by
  obtain ⟨h0, h1, h2⟩ := cuspRoot_eq t
  rw [h0, h1, h2]
  refine ⟨by ring, ?_⟩
  linear_combination (-(Real.sin t) ^ 2 / 9) * sq_sqrt_three - 1 / 3 * Real.sin_sq_add_cos_sq t

/-- The coordinates of the point with the parameter `t` are `((1 + 2 cos (t - 2πj/3)) / 3)²`. -/
theorem bary_rolling (t : ℝ) (j : Fin 3) :
    bary j (rolling 1 (1 / (3 : ℕ)) t) = cuspRoot t j ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := cuspRoot_eq t
  obtain ⟨b0, b1, b2⟩ := bary_eq (rolling 1 (1 / (3 : ℕ)) t)
  have hs := sq_sqrt_three
  have hc := Real.sin_sq_add_cos_sq t
  rw [rolling_three] at b0 b1 b2 ⊢
  simp only [Real.cos_two_mul, Real.sin_two_mul] at b0 b1 b2 ⊢
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [b0, h0]; ring
  · simp only [Fin.mk_one, Fin.isValue]
    rw [b1, h1]
    linear_combination (-(Real.sin t) ^ 2 / 9) * hs - 1 / 3 * hc
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [b2, h2]
    linear_combination (-(Real.sin t) ^ 2 / 9) * hs - 1 / 3 * hc

/-- The product of the four equations with signs. -/
lemma signs_product (a b c : ℝ) :
    a ^ 4 + b ^ 4 + c ^ 4 - 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) =
      -((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) := by ring

/-- If `X, Y, Z ≥ 0` satisfy the equation without roots, they are the squares of numbers `s_j` with
`s₀ s₁ + s₁ s₂ + s₂ s₀ = 0`. -/
lemma exists_signed_roots {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : X ^ 2 * Y ^ 2 + Y ^ 2 * Z ^ 2 + Z ^ 2 * X ^ 2 = 2 * X * Y * Z * (X + Y + Z)) :
    ∃ p q r : ℝ, p ^ 2 = X ∧ q ^ 2 = Y ∧ r ^ 2 = Z ∧ p * q + q * r + r * p = 0 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ^ 2 = X := ⟨√X, Real.sqrt_nonneg X, Real.sq_sqrt hX⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ y ^ 2 = Y := ⟨√Y, Real.sqrt_nonneg Y, Real.sq_sqrt hY⟩
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, 0 ≤ z ∧ z ^ 2 = Z := ⟨√Z, Real.sqrt_nonneg Z, Real.sq_sqrt hZ⟩
  have h1 := signs_product (x * y) (y * z) (z * x)
  have h2 : (x * y + y * z + z * x) * (-(x * y) + y * z + z * x) * (x * y - y * z + z * x) *
      (x * y + y * z - z * x) = 0 := by linear_combination h1 - h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h3 | h3
    · rcases mul_eq_zero.1 h3 with h3 | h3
      · exact ⟨x, y, z, rfl, rfl, rfl, h3⟩
      · exact ⟨x, y, -z, rfl, rfl, by ring, by linear_combination -h3⟩
    · exact ⟨-x, y, z, by ring, rfl, rfl, by linear_combination -h3⟩
  · exact ⟨x, -y, z, rfl, by ring, rfl, by linear_combination -h3⟩

/-- Every point of the circle `s₀ + s₁ + s₂ = 1`, `s₀ s₁ + s₁ s₂ + s₂ s₀ = 0` has a parameter. -/
lemma exists_cuspRoot {p q r : ℝ} (h1 : p + q + r = 1) (h2 : p * q + q * r + r * p = 0) :
    ∃ t : ℝ, cuspRoot t 0 = p ∧ cuspRoot t 1 = q ∧ cuspRoot t 2 = r := by
  have hs := sq_sqrt_three
  have hn : ((3 * p - 1) / 2) ^ 2 + (√3 * (q - r) / 2) ^ 2 = 1 := by
    obtain rfl : r = 1 - p - q := by linarith
    linear_combination (((2 * q + p - 1) ^ 2) / 4) * hs - 3 * h2
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, Real.cos t = (3 * p - 1) / 2 ∧
      Real.sin t = √3 * (q - r) / 2 := by
    set w : ℂ := ⟨(3 * p - 1) / 2, √3 * (q - r) / 2⟩ with hw
    have hw1 : ‖w‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hn, Real.sqrt_one]
    refine ⟨arg w, ?_, ?_⟩
    · rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hw1]; exact one_ne_zero)), hw1, div_one]
    · rw [Complex.sin_arg, hw1, div_one]
  obtain ⟨e0, e1, e2⟩ := cuspRoot_eq t
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [e0, ht1]; ring
  · rw [e1, ht1, ht2]
    linear_combination (q - r) / 6 * hs - 1 / 2 * h1
  · rw [e2, ht1, ht2]
    linear_combination -(q - r) / 6 * hs - 1 / 2 * h1

/-- **Remark 7.1, a trinomial curve with a negative fractional exponent.** The hypocycloid with
three cusps is the set of the points of its cusp triangle whose barycentric coordinates satisfy
`X²Y² + Y²Z² + Z²X² = 2XYZ(X + Y + Z)`. -/
theorem hypocycloid_three_iff (z : ℂ) : z ∈ hypocycloid 3 ↔ (∀ j, 0 ≤ bary j z) ∧
    bary 0 z ^ 2 * bary 1 z ^ 2 + bary 1 z ^ 2 * bary 2 z ^ 2 + bary 2 z ^ 2 * bary 0 z ^ 2 =
      2 * bary 0 z * bary 1 z * bary 2 z * (bary 0 z + bary 1 z + bary 2 z) := by
  constructor
  · rintro ⟨t, rfl⟩
    simp only [bary_rolling]
    obtain ⟨-, h⟩ := cuspRoot_sum t
    refine ⟨fun j => sq_nonneg _, ?_⟩
    set p := cuspRoot t 0
    set q := cuspRoot t 1
    set r := cuspRoot t 2
    linear_combination (p * q + q * r - r * p) * (p * q - q * r + r * p) *
      (p * q - q * r - r * p) * h
  · rintro ⟨h0, h⟩
    obtain ⟨p, q, r, hp, hq, hr, h1⟩ := exists_signed_roots (h0 0) (h0 1) (h0 2) h
    have hsum := bary_sum z
    rw [← hp, ← hq, ← hr] at hsum
    have h2 : (p + q + r - 1) * (p + q + r + 1) = 0 := by linear_combination hsum + 2 * h1
    obtain ⟨p', q', r', hp', hq', hr', h1', h2'⟩ : ∃ p' q' r' : ℝ, p' ^ 2 = bary 0 z ∧
        q' ^ 2 = bary 1 z ∧ r' ^ 2 = bary 2 z ∧ p' + q' + r' = 1 ∧
          p' * q' + q' * r' + r' * p' = 0 := by
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact ⟨p, q, r, hp, hq, hr, by linarith, h1⟩
      · exact ⟨-p, -q, -r, by rw [neg_sq, hp], by rw [neg_sq, hq], by rw [neg_sq, hr], by linarith,
          by linear_combination h1⟩
    obtain ⟨t, e0, e1, e2⟩ := exists_cuspRoot h1' h2'
    refine ⟨t, bary_inj fun j => ?_⟩
    rw [bary_rolling]
    fin_cases j
    · exact (congrArg (· ^ 2) e0).trans hp'
    · exact (congrArg (· ^ 2) e1).trans hq'
    · exact (congrArg (· ^ 2) e2).trans hr'

/-- **Remark 7.1, the exponent `-1/2`.** A point with positive barycentric coordinates lies on the
hypocycloid with three cusps exactly when `±X^(-1/2) ± Y^(-1/2) ± Z^(-1/2) = 0` for some choice of
the signs. So the hypocycloid is the trinomial curve with `m = -1/2`, with all values of the square
roots, on its cusp triangle. -/
theorem hypocycloid_three_trinomial {z : ℂ} (hz : ∀ j, 0 < bary j z) :
    z ∈ hypocycloid 3 ↔ ∃ ε : Fin 3 → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ε 0 * bary 0 z ^ (-(1 / 2) : ℝ) + ε 1 * bary 1 z ^ (-(1 / 2) : ℝ) +
        ε 2 * bary 2 z ^ (-(1 / 2) : ℝ) = 0 := by
  have hpow : ∀ j, bary j z ^ (-(1 / 2) : ℝ) = (√(bary j z))⁻¹ := fun j => by
    rw [Real.rpow_neg (hz j).le, Real.sqrt_eq_rpow]
  have hsq : ∀ j, √(bary j z) ^ 2 = bary j z := fun j => Real.sq_sqrt (hz j).le
  have hne : ∀ j, √(bary j z) ≠ 0 := fun j => (Real.sqrt_pos.2 (hz j)).ne'
  have hsign : ∀ (p : ℝ) (j : Fin 3), p ^ 2 = bary j z →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ p = ε * √(bary j z) := fun p j hp => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hp.trans (hsq j).symm) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_mul]⟩
  rw [hypocycloid_three_iff, hpow, hpow, hpow]
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨p, q, r, hp, hq, hr, h1⟩ := exists_signed_roots (h0 0) (h0 1) (h0 2) h
    obtain ⟨e0, h0', rfl⟩ := hsign p 0 hp
    obtain ⟨e1, h1', rfl⟩ := hsign q 1 hq
    obtain ⟨e2, h2', rfl⟩ := hsign r 2 hr
    refine ⟨![e0, e1, e2], fun j => ?_, ?_⟩
    · fin_cases j
      exacts [h0', h1', h2']
    · simp only [Matrix.cons_val]
      have a0 := hne 0
      have a1 := hne 1
      have a2 := hne 2
      have h3 : e0 * (√(bary 1 z) * √(bary 2 z)) + e1 * (√(bary 0 z) * √(bary 2 z)) +
          e2 * (√(bary 0 z) * √(bary 1 z)) = 0 := by
        rcases h0' with rfl | rfl <;> rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;>
          first | linear_combination h1 | linear_combination -h1
      field_simp
      linear_combination h3
  · rintro ⟨ε, hε, h⟩
    refine ⟨fun j => (hz j).le, ?_⟩
    have a0 := hne 0
    have a1 := hne 1
    have a2 := hne 2
    have h1 : ε 0 * (√(bary 1 z) * √(bary 2 z)) + ε 1 * (√(bary 0 z) * √(bary 2 z)) +
        ε 2 * (√(bary 0 z) * √(bary 1 z)) = 0 := by
      field_simp at h
      linear_combination h
    have key := signs_product (√(bary 0 z) * √(bary 1 z)) (√(bary 1 z) * √(bary 2 z))
      (√(bary 2 z) * √(bary 0 z))
    rw [← hsq 0, ← hsq 1, ← hsq 2]
    set x := √(bary 0 z)
    set y := √(bary 1 z)
    set w := √(bary 2 z)
    have h2 : (x * y + y * w + w * x) * (-(x * y) + y * w + w * x) * (x * y - y * w + w * x) *
        (x * y + y * w - w * x) = 0 := by
      rcases hε 0 with e0 | e0 <;> rcases hε 1 with e1 | e1 <;> rcases hε 2 with e2 | e2 <;>
        rw [e0, e1, e2] at h1
      · have : x * y + y * w + w * x = 0 := by linear_combination h1
        rw [this]; ring
      · have : -(x * y) + y * w + w * x = 0 := by linear_combination h1
        rw [this]; ring
      · have : x * y + y * w - w * x = 0 := by linear_combination h1
        rw [this]; ring
      · have : x * y - y * w + w * x = 0 := by linear_combination -h1
        rw [this]; ring
      · have : x * y - y * w + w * x = 0 := by linear_combination h1
        rw [this]; ring
      · have : x * y + y * w - w * x = 0 := by linear_combination -h1
        rw [this]; ring
      · have : -(x * y) + y * w + w * x = 0 := by linear_combination -h1
        rw [this]; ring
      · have : x * y + y * w + w * x = 0 := by linear_combination -h1
        rw [this]; ring
    linear_combination key - h2

/-! ### Evolvents of constant width -/

/-- The support function `c + b cos 3φ`. -/
noncomputable def orbiSupport (c b φ : ℝ) : ℝ := c + b * Real.cos (3 * φ)

lemma hasDerivAt_orbiSupport (c b φ : ℝ) :
    HasDerivAt (orbiSupport c b) (-(3 * b) * Real.sin (3 * φ)) φ := by
  have := (((hasDerivAt_id φ).const_mul 3).cos.const_mul b).const_add c
  refine this.congr_deriv ?_
  simp; ring

lemma deriv_orbiSupport (c b : ℝ) :
    deriv (orbiSupport c b) = fun φ => -(3 * b) * Real.sin (3 * φ) :=
  funext fun φ => (hasDerivAt_orbiSupport c b φ).deriv

lemma contDiff_orbiSupport (c b : ℝ) : ContDiff ℝ 2 (orbiSupport c b) := by
  have : orbiSupport c b = fun φ => c + b * Real.cos (3 * φ) := rfl
  rw [this]; fun_prop

/-- The radius of curvature is `c - 8b cos 3φ`. -/
theorem orbiSupport_radius (c b φ : ℝ) :
    supportRadius (orbiSupport c b) φ = c - 8 * b * Real.cos (3 * φ) := by
  have := (((hasDerivAt_id φ).const_mul 3).sin.const_mul (-(3 * b)))
  have h1 : HasDerivAt (fun φ => -(3 * b) * Real.sin (3 * φ)) (-(9 * b) * Real.cos (3 * φ)) φ :=
    this.congr_deriv (by simp; ring)
  rw [supportRadius, deriv_orbiSupport, h1.deriv, orbiSupport]; ring

/-- The curve has constant width `2c`, and it is convex, `ρ ≥ 0`, exactly for `8|b| ≤ c`. -/
theorem orbiSupport_width (c b : ℝ) : (∀ φ, widthAt (orbiSupport c b) φ = 2 * c) ∧
    ((∀ φ, 0 ≤ supportRadius (orbiSupport c b) φ) ↔ 8 * |b| ≤ c) := by
  constructor
  · intro φ
    rw [widthAt, orbiSupport, orbiSupport, show 3 * (φ + π) = 3 * φ + π + 2 * π by ring,
      Real.cos_add_two_pi, Real.cos_add_pi]; ring
  · simp only [orbiSupport_radius]
    constructor
    · intro h
      rcases abs_cases b with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · have := h 0
        rw [mul_zero, Real.cos_zero] at this; linarith
      · have := h (π / 3)
        rw [show 3 * (π / 3) = π by ring, Real.cos_pi] at this; linarith
    · intro h φ
      have h1 : b * Real.cos (3 * φ) ≤ |b| := by
        calc b * Real.cos (3 * φ) ≤ |b * Real.cos (3 * φ)| := le_abs_self _
          _ = |b| * |Real.cos (3 * φ)| := abs_mul _ _
          _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg b)
          _ = |b| := mul_one _
      linarith

/-- The centre of curvature of the curve with the support function `h` at the angle `φ`: the point
at the distance `ρ` from the curve along the inner normal `-e^{iφ}`. -/
noncomputable def evoluteAt (h : ℝ → ℝ) (φ : ℝ) : ℂ :=
  supportCurve h φ - supportRadius h φ * exp (φ * I)

/-- The derivative of the curve is orthogonal to the tangent of the evolute: the curve is an
evolvent of its evolute. The tangent line of the evolute at `φ` is the normal of the curve. -/
theorem hasDerivAt_evoluteAt {h : ℝ → ℝ} (hh : ContDiff ℝ 3 h) (φ : ℝ) :
    HasDerivAt (evoluteAt h) (-(deriv (supportRadius h) φ : ℝ) * exp (φ * I)) φ := by
  have h2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  have h3 : ContDiff ℝ (2 + 1) h := by
    rw [show (2 + 1 : WithTop ℕ∞) = 3 by norm_num]; exact hh
  have h4 : ContDiff ℝ (1 + 1) (deriv h) := by
    rw [one_add_one_eq_two]; exact (contDiff_succ_iff_deriv.1 h3).2.2
  have h5 : Differentiable ℝ (deriv (deriv h)) :=
    ((contDiff_succ_iff_deriv.1 h4).2.2).differentiable one_ne_zero
  have h6 : DifferentiableAt ℝ (supportRadius h) φ :=
    ((h2.differentiable two_ne_zero).add h5) φ
  have hE : HasDerivAt (fun x : ℝ => exp (x * I)) (I * exp (φ * I)) φ := by
    simpa using hasDerivAt_unit_exp 1 1 φ
  refine ((hasDerivAt_supportCurve h2 φ).sub (h6.hasDerivAt.ofReal_comp.mul hE)).congr_deriv ?_
  ring

/-- **Remark 7.1, orbiform evolvents.** The evolute of the curve with the support function
`c + b cos 3φ` is the hypocycloid with three cusps, enlarged by the factor `9b`. For `8|b| ≤ c` the
curve itself is a convex curve of constant width `2c` (`orbiSupport_width`), so an evolvent of a
trinomial curve can be an orbiform curve. -/
theorem orbiform_evolute (c b : ℝ) :
    (∀ φ, evoluteAt (orbiSupport c b) φ = 9 * b * rolling 1 (1 / (3 : ℕ)) (-(2 * φ))) ∧
      range (evoluteAt (orbiSupport c b)) = (fun z : ℂ => 9 * b * z) '' hypocycloid 3 := by
  have h1 : ∀ φ, evoluteAt (orbiSupport c b) φ =
      9 * b * rolling 1 (1 / (3 : ℕ)) (-(2 * φ)) := by
    intro φ
    rw [evoluteAt, supportCurve, orbiSupport_radius, deriv_orbiSupport, orbiSupport, rolling_three]
    have e1 : Real.cos (2 * -(2 * φ)) = Real.cos (3 * φ + φ) := by
      rw [← Real.cos_neg]; congr 1; ring
    have e2 : Real.sin (2 * -(2 * φ)) = -Real.sin (3 * φ + φ) := by
      rw [← Real.sin_neg]; congr 1; ring
    have e3 : Real.cos (-(2 * φ)) = Real.cos (3 * φ - φ) := by
      rw [Real.cos_neg]; congr 1; ring
    have e4 : Real.sin (-(2 * φ)) = -Real.sin (3 * φ - φ) := by
      rw [Real.sin_neg]; congr 2; ring
    rw [e1, e2, e3, e4, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    · simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
  refine ⟨h1, ?_⟩
  ext z
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨_, ⟨-(2 * φ), rfl⟩, (h1 φ).symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨-(t / 2), ?_⟩
    rw [h1, show -(2 * -(t / 2)) = t by ring]

end AstroidTower
