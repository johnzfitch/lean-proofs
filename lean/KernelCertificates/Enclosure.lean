/-
From the numbers of a certificate to statements about the eigenvalues at `k = 3/2`.

A certificate contains approximations of `tanh(L/4)`, of `cosh(L/4)^{-2k}` and of `e^{αL/2}`. They
follow from an enclosure of `e^{L/4}`, and that from the Taylor polynomials of the exponential
function. The factor `2^k` and the length `L` are enclosed at the end.
-/
import EichlerKernel.Compare
import KernelCertificates.Soundness
import Mathlib.Analysis.Complex.ExponentialBounds

namespace KernelCertificates

open Finset EichlerKernel

/-! ### The exponential function -/

/-- A lower bound for `e^x = (e^{x/N})^N` by a Taylor polynomial. -/
lemma le_exp_of_taylor {x a : ℝ} (N n : ℕ) (hx : 0 ≤ x) (hN : N ≠ 0)
    (h : a ≤ (∑ i ∈ range n, (x / N) ^ i / i.factorial) ^ N) : a ≤ Real.exp x := by
  have h1 := Real.sum_le_exp_of_nonneg (x := x / N) (by positivity) n
  have h2 : Real.exp x = Real.exp (x / N) ^ N := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [h2]
  exact h.trans (by gcongr)

/-- An upper bound for `e^x = (e^{x/N})^N` by a Taylor polynomial with the remainder. -/
lemma exp_le_of_taylor {x b : ℝ} (N n : ℕ) (hx : 0 ≤ x) (hN : N ≠ 0) (hx1 : x / N ≤ 1)
    (hn : 0 < n) (h : (∑ i ∈ range n, (x / N) ^ i / i.factorial +
      (x / N) ^ n * (n + 1) / (n.factorial * n)) ^ N ≤ b) : Real.exp x ≤ b := by
  have h1 := Real.exp_bound' (x := x / N) (by positivity) hx1 hn
  have h2 : Real.exp x = Real.exp (x / N) ^ N := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [h2]
  exact le_trans (by gcongr) h

/-- An enclosure of `e^{(log a)/4}` from fourth powers. -/
lemma exp_log_quarter_bounds {a y₁ y₂ : ℝ} (ha : 0 < a) (hy₂ : 0 ≤ y₂)
    (h1 : y₁ ^ 4 ≤ a) (h2 : a ≤ y₂ ^ 4) :
    y₁ ≤ Real.exp (Real.log a / 4) ∧ Real.exp (Real.log a / 4) ≤ y₂ := by
  have h : Real.exp (Real.log a / 4) ^ 4 = a := by
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (Real.log a / 4) = Real.log a by push_cast; ring,
      Real.exp_log ha]
  constructor
  · exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le (h1.trans h.ge)
  · exact le_of_pow_le_pow_left₀ (by norm_num) hy₂ (h.le.trans h2)

/-! ### The hyperbolic functions at `L/4` -/

section

variable {L y₁ y₂ : ℝ}

lemma tanh_eq_exp (x : ℝ) :
    Real.tanh x = (Real.exp x ^ 2 - 1) / (Real.exp x ^ 2 + 1) := by
  have h := Real.exp_pos x
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp

lemma inv_cosh_eq_exp (x : ℝ) : (Real.cosh x)⁻¹ = 2 * Real.exp x / (Real.exp x ^ 2 + 1) := by
  have h := Real.exp_pos x
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp

/-- The map `y ↦ (y² - 1)/(y² + 1)` increases. -/
lemma tanh_bounds (h0 : 0 ≤ y₁) (h1 : y₁ ≤ Real.exp L) (h2 : Real.exp L ≤ y₂) :
    (y₁ ^ 2 - 1) / (y₁ ^ 2 + 1) ≤ Real.tanh L ∧ Real.tanh L ≤ (y₂ ^ 2 - 1) / (y₂ ^ 2 + 1) := by
  have h3 : y₁ ^ 2 ≤ Real.exp L ^ 2 := by gcongr
  have h4 : Real.exp L ^ 2 ≤ y₂ ^ 2 := by gcongr
  rw [tanh_eq_exp]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- The map `y ↦ 2y/(y² + 1)` decreases for `y ≥ 1`. -/
lemma inv_cosh_bounds (h0 : 1 ≤ y₁) (h1 : y₁ ≤ Real.exp L) (h2 : Real.exp L ≤ y₂) :
    2 * y₂ / (y₂ ^ 2 + 1) ≤ (Real.cosh L)⁻¹ ∧ (Real.cosh L)⁻¹ ≤ 2 * y₁ / (y₁ ^ 2 + 1) := by
  have key : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → 2 * b / (b ^ 2 + 1) ≤ 2 * a / (a ^ 2 + 1) := by
    intro a b ha hab
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (b - a) * (a * b - 1) := by
      refine mul_nonneg (by linarith) ?_
      nlinarith
    nlinarith
  rw [inv_cosh_eq_exp]
  exact ⟨key (h0.trans h1) h2, key h0 h1⟩

end

lemma cosh_rpow_three_halves (x : ℝ) :
    Real.cosh x ^ (-(2 * (3 / 2 : ℝ))) = (Real.cosh x)⁻¹ ^ 3 := by
  rw [Real.rpow_neg (Real.cosh_pos _).le, show 2 * (3 / 2 : ℝ) = (3 : ℕ) by norm_num,
    Real.rpow_natCast, inv_pow]

/-! ### The conditions of a certificate -/

/-- The conditions on the parameters follow from bounds `x₁ ≤ tanh(L/4) ≤ x₂`,
`z₁ ≤ cosh(L/4)^{-2k} ≤ z₂`, `1 ≤ w₁ ≤ e^{αL/2} ≤ w₂`. -/
lemma Params.fits_of_bounds {P : Params} {L x₁ x₂ z₁ z₂ w₁ w₂ L₂ : ℝ} (hL : 0 < L) (hL₂ : L ≤ L₂)
    (hp : 0 < P.p) (hq : 0 < P.q) (had : 0 < P.ad) (hS : 0 < P.S)
    (hx : x₁ ≤ Real.tanh (L / 4) ∧ Real.tanh (L / 4) ≤ x₂) (hz₁ : 0 ≤ z₁)
    (hz : z₁ ≤ Real.cosh (L / 4) ^ (-(2 * P.k)) ∧ Real.cosh (L / 4) ^ (-(2 * P.k)) ≤ z₂)
    (hw₁ : 1 ≤ w₁) (hw : w₁ ≤ Real.exp (P.α * L / 2) ∧ Real.exp (P.α * L / 2) ≤ w₂)
    (h1 : P.x.mid - P.x.rad ≤ P.S * x₁) (h2 : P.S * x₂ ≤ P.x.mid + P.x.rad)
    (h3 : P.be.mid - P.be.rad ≤ P.S * (z₂ * (w₂⁻¹ - w₂)))
    (h4 : P.S * (z₁ * (w₁⁻¹ - w₁)) ≤ P.be.mid + P.be.rad)
    (h5 : P.bo.mid - P.bo.rad ≤ P.S * (z₁ * (w₁⁻¹ + w₁)))
    (h6 : P.S * (z₂ * (w₂⁻¹ + w₂)) ≤ P.bo.mid + P.bo.rad) (hW : L₂ * w₂ ≤ P.W) : P.Fits L := by
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨w1, w2⟩ := hw
  have hS' : (0 : ℝ) ≤ P.S := Nat.cast_nonneg _
  have near : ∀ {x a b : ℝ} {B : Ball}, a ≤ x → x ≤ b → B.mid - B.rad ≤ P.S * a →
      P.S * b ≤ B.mid + B.rad → Near P.S x B := by
    intro x a b B ha hb h h'
    rw [Near, abs_le]
    have := mul_le_mul_of_nonneg_left ha hS'
    have := mul_le_mul_of_nonneg_left hb hS'
    constructor <;> linarith
  set z := Real.cosh (L / 4) ^ (-(2 * P.k)) with hzd
  set w := Real.exp (P.α * L / 2) with hwd
  have hw0 : (0 : ℝ) < w₁ := by linarith
  have hwp : 0 < w := hw0.trans_le w1
  have hz0 : 0 ≤ z := hz₁.trans z1
  have i1 : w₂⁻¹ ≤ w⁻¹ := by gcongr
  have i2 : w⁻¹ ≤ w₁⁻¹ := by gcongr
  have i3 : w₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw₁
  have e0 : bdry P.k P.α L 0 = z * (w⁻¹ - w) := by
    rw [bdry, Real.exp_neg, pow_zero, one_mul]
  have e1 : bdry P.k P.α L 1 = z * (w⁻¹ + w) := by
    rw [bdry, Real.exp_neg, pow_one, neg_one_mul, sub_neg_eq_add]
  -- `w ↦ w⁻¹ + w` increases for `w ≥ 1`
  have mono : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → a⁻¹ + a ≤ b⁻¹ + b := by
    intro a b ha hab
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have : b⁻¹ + b - (a⁻¹ + a) = (b - a) * (a * b - 1) / (a * b) := by field_simp; ring
    have h7 : 0 ≤ (b - a) * (a * b - 1) / (a * b) := by
      refine div_nonneg (mul_nonneg (by linarith) ?_) (by positivity)
      nlinarith
    linarith
  refine ⟨hL, hp, hq, had, hS, near x1 x2 h1 h2, ?_, ?_, ?_⟩
  · rw [e0]
    refine near ?_ ?_ h3 h4
    · have h7 : 0 ≤ w₂ - w₂⁻¹ := by linarith
      have h8 : z * (w - w⁻¹) ≤ z₂ * (w₂ - w₂⁻¹) :=
        mul_le_mul z2 (by linarith) (by linarith) (hz0.trans z2)
      linarith
    · have h8 : z₁ * (w₁ - w₁⁻¹) ≤ z * (w - w⁻¹) :=
        mul_le_mul z1 (by linarith) (by linarith) hz0
      linarith
  · rw [e1]
    refine near ?_ ?_ h5 h6
    · exact mul_le_mul z1 (mono hw₁ w1) (by positivity) hz0
    · exact mul_le_mul z2 (mono (hw₁.trans w1) w2) (by positivity) (hz0.trans z2)
  · exact (mul_le_mul hL₂ w2 hwp.le (hL.le.trans hL₂)).trans hW

/-- The case `k = 3/2`: `cosh(L/4)^{-3}` comes from an enclosure `y₁ ≤ e^{L/4} ≤ y₂`. -/
lemma Params.fits_three_halves {P : Params} {L α y₁ y₂ w₁ w₂ L₂ : ℝ} (hL : 0 < L) (hL₂ : L ≤ L₂)
    (hp : P.p = 3) (hq : P.q = 2) (had : 0 < P.ad) (hα : P.α = α) (hS : 0 < P.S)
    (hy₁ : 1 ≤ y₁) (hy : y₁ ≤ Real.exp (L / 4) ∧ Real.exp (L / 4) ≤ y₂)
    (hw₁ : 1 ≤ w₁) (hw : w₁ ≤ Real.exp (α * L / 2) ∧ Real.exp (α * L / 2) ≤ w₂)
    (h1 : P.x.mid - P.x.rad ≤ P.S * ((y₁ ^ 2 - 1) / (y₁ ^ 2 + 1)))
    (h2 : P.S * ((y₂ ^ 2 - 1) / (y₂ ^ 2 + 1)) ≤ P.x.mid + P.x.rad)
    (h3 : P.be.mid - P.be.rad ≤ P.S * ((2 * y₁ / (y₁ ^ 2 + 1)) ^ 3 * (w₂⁻¹ - w₂)))
    (h4 : P.S * ((2 * y₂ / (y₂ ^ 2 + 1)) ^ 3 * (w₁⁻¹ - w₁)) ≤ P.be.mid + P.be.rad)
    (h5 : P.bo.mid - P.bo.rad ≤ P.S * ((2 * y₂ / (y₂ ^ 2 + 1)) ^ 3 * (w₁⁻¹ + w₁)))
    (h6 : P.S * ((2 * y₁ / (y₁ ^ 2 + 1)) ^ 3 * (w₂⁻¹ + w₂)) ≤ P.bo.mid + P.bo.rad)
    (hW : L₂ * w₂ ≤ P.W) : P.Fits L := by
  have hk : P.k = 3 / 2 := by rw [Params.k, hp, hq]; norm_num
  have hy₂ : 0 ≤ y₂ := (Real.exp_pos _).le.trans hy.2
  obtain ⟨c1, c2⟩ := inv_cosh_bounds hy₁ hy.1 hy.2
  have hc : 0 ≤ 2 * y₂ / (y₂ ^ 2 + 1) := by positivity
  refine Params.fits_of_bounds hL hL₂ (by omega) (by omega) had hS
    (tanh_bounds (by linarith) hy.1 hy.2) (by positivity) ?_ hw₁ (by rwa [hα]) h1 h2 h3 h4 h5 h6 hW
  rw [hk, cosh_rpow_three_halves]
  exact ⟨by gcongr, by gcongr⟩

/-- The case `k = 3/2`, `α = 0`. -/
lemma Params.fits_pt {P : Params} {L y₁ y₂ L₂ : ℝ} (hL : 0 < L) (hL₂ : L ≤ L₂)
    (hp : P.p = 3) (hq : P.q = 2) (han : P.an = 0) (had : 0 < P.ad) (hS : 0 < P.S)
    (hy₁ : 1 ≤ y₁) (hy : y₁ ≤ Real.exp (L / 4) ∧ Real.exp (L / 4) ≤ y₂) (hbe : P.be = ⟨0, 0⟩)
    (h1 : P.x.mid - P.x.rad ≤ P.S * ((y₁ ^ 2 - 1) / (y₁ ^ 2 + 1)))
    (h2 : P.S * ((y₂ ^ 2 - 1) / (y₂ ^ 2 + 1)) ≤ P.x.mid + P.x.rad)
    (h5 : P.bo.mid - P.bo.rad ≤ P.S * ((2 * y₂ / (y₂ ^ 2 + 1)) ^ 3 * 2))
    (h6 : P.S * ((2 * y₁ / (y₁ ^ 2 + 1)) ^ 3 * 2) ≤ P.bo.mid + P.bo.rad) (hW : L₂ ≤ P.W) :
    P.Fits L := by
  have hα : P.α = 0 := by rw [Params.α, han]; simp
  refine Params.fits_three_halves (w₁ := 1) (w₂ := 1) hL hL₂ hp hq had hα hS hy₁ hy le_rfl
    (by simp) h1 h2 (by simp [hbe]) (by simp [hbe]) (h5.trans (le_of_eq (by norm_num)))
    (le_trans (le_of_eq (by norm_num)) h6) (by simpa using hW)

/-- Bounds for `cosh(x)^{-r/s}` from an enclosure of `e^x`. -/
lemma cosh_rpow_bounds {x y₁ y₂ z₁ z₂ : ℝ} (r s : ℕ) (hs : s ≠ 0) (hy₁ : 1 ≤ y₁)
    (hy : y₁ ≤ Real.exp x ∧ Real.exp x ≤ y₂) (hz₂ : 0 ≤ z₂)
    (h1 : z₁ ^ s ≤ (2 * y₂ / (y₂ ^ 2 + 1)) ^ r) (h2 : (2 * y₁ / (y₁ ^ 2 + 1)) ^ r ≤ z₂ ^ s) :
    z₁ ≤ Real.cosh x ^ (-((r : ℝ) / s)) ∧ Real.cosh x ^ (-((r : ℝ) / s)) ≤ z₂ := by
  obtain ⟨c1, c2⟩ := inv_cosh_bounds hy₁ hy.1 hy.2
  have hy₂ : 0 ≤ y₂ := (Real.exp_pos _).le.trans hy.2
  have hc : 0 ≤ 2 * y₂ / (y₂ ^ 2 + 1) := by positivity
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have h : (Real.cosh x ^ (-((r : ℝ) / s))) ^ s = (Real.cosh x)⁻¹ ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.cosh_pos _).le,
      show -((r : ℝ) / s) * s = -r by field_simp, Real.rpow_neg (Real.cosh_pos _).le,
      Real.rpow_natCast, inv_pow]
  have h0 : 0 ≤ Real.cosh x ^ (-((r : ℝ) / s)) := Real.rpow_nonneg (Real.cosh_pos _).le _
  have h3 : (2 * y₂ / (y₂ ^ 2 + 1)) ^ r ≤ (Real.cosh x)⁻¹ ^ r := by gcongr
  have h4 : (Real.cosh x)⁻¹ ^ r ≤ (2 * y₁ / (y₁ ^ 2 + 1)) ^ r := by
    have := inv_pos.2 (Real.cosh_pos x)
    gcongr
  constructor
  · exact le_of_pow_le_pow_left₀ hs h0 (h1.trans (h3.trans h.ge))
  · exact le_of_pow_le_pow_left₀ hs hz₂ (h.le.trans (h4.trans h2))

/-! ### The factor `2^k` and the final bounds -/

lemma two_rpow_three_halves_bounds :
    (2.828427124746190 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) ∧ (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2.828427124746191 := by
  have h : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
  have h0 : (0 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := by positivity
  constructor
  · refine le_of_sq_le_sq ?_ h0
    rw [h]; norm_num
  · refine le_of_sq_le_sq ?_ (by norm_num)
    rw [h]; norm_num

/-- Bounds for the eigenvalues of `T_PT` on an interval of length `L`, from `t₁ ≤ 2^k ≤ t₂`. -/
lemma Cert.sigma_zero_bounds {C : Cert} {l : List (ℕ × ℕ)} {k L L₂ t₁ t₂ lo hi : ℝ}
    (h : C.check l = true) (hL : C.toParams.Fits L) (hL₂ : L ≤ L₂) (hk : C.k = k)
    (han : C.an = 0) (ht : t₁ ≤ 2 ^ k ∧ 2 ^ k ≤ t₂) (n : ℕ) (hn : n < l.length) (hlo : 0 ≤ lo)
    (hhi : 0 ≤ hi) (h1 : lo * t₂ ≤ (l.getD n (0, 0)).1 / C.K)
    (h2 : (l.getD n (0, 0)).2 / C.K + L₂ - C.tr / (C.Sc * C.S * C.g) ≤ hi * t₁) :
    lo ≤ sigma k 0 0 L n ∧ sigma k 0 0 L n ≤ hi := by
  have hk0 : 0 < k := hk ▸ hL.k_pos
  have hα : C.α = 0 := by rw [Params.α, han]; simp
  obtain ⟨s1, s2⟩ := Cert.sound h hL hn
  have hLr : -L / 2 < L / 2 := by linarith [hL.pos]
  have e : sigma k 0 (-L / 2) (L / 2) n = sigma k 0 0 L n := by
    rw [sigma_zero_eq hk0 hLr, show L / 2 - -L / 2 = L by ring]
  have hi' : ∫ t in (-L / 2)..(L / 2), Real.exp (-C.α * t) = L := by
    simp only [hα, neg_zero, zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    ring
  rw [hk, hα, e] at s1
  rw [hi', hk, hα, e] at s2
  obtain ⟨t1, t2⟩ := ht
  constructor
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ k) (le_trans ?_ s1) (by positivity)
    refine le_trans ?_ h1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left t2 hlo
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ k) (s2.trans ?_) (by positivity)
    refine le_trans (by linarith) (h2.trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right t1 hhi

/-- The case `k = 3/2` of `Cert.sigma_zero_bounds`. -/
lemma Cert.sigma_pt_bounds {C : Cert} {l : List (ℕ × ℕ)} {L L₂ lo hi : ℝ}
    (h : C.check l = true) (hL : C.toParams.Fits L) (hL₂ : L ≤ L₂) (hp : C.p = 3) (hq : C.q = 2)
    (han : C.an = 0) (n : ℕ) (hn : n < l.length) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo * 2.828427124746191 ≤ (l.getD n (0, 0)).1 / C.K)
    (h2 : (l.getD n (0, 0)).2 / C.K + L₂ - C.tr / (C.Sc * C.S * C.g) ≤ hi * 2.828427124746190) :
    sigma (3 / 2) 0 0 L n ∈ Set.Icc lo hi :=
  Cert.sigma_zero_bounds h hL hL₂ (by rw [Params.k, hp, hq]; norm_num) han
    two_rpow_three_halves_bounds n hn hlo hhi h1 h2

/-- Bounds for the eigenvalues of `T_α` on `[-L, 0]`, `α > 0`, at `k = 3/2`. -/
lemma Cert.sigma_alpha_bounds {C : Cert} {l : List (ℕ × ℕ)} {α L w₁ w₂ lo hi : ℝ}
    (h : C.check l = true) (hL : C.toParams.Fits L) (hp : C.p = 3) (hq : C.q = 2)
    (hα : C.α = α) (hα0 : 0 < α)
    (hw : w₁ ≤ Real.exp (α * L / 2) ∧ Real.exp (α * L / 2) ≤ w₂)
    (n : ℕ) (hn : n < l.length) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo * 2.828427124746191 ≤ w₁ * ((l.getD n (0, 0)).1 / C.K))
    (h2 : w₂ * ((l.getD n (0, 0)).2 / C.K + (w₂ - w₂⁻¹) / α - C.tr / (C.Sc * C.S * C.g)) ≤
      hi * 2.828427124746190) : sigma (3 / 2) α (-L) 0 n ∈ Set.Icc lo hi := by
  have hk : C.k = 3 / 2 := by rw [Params.k, hp, hq]; norm_num
  obtain ⟨s1, s2⟩ := Cert.sound h hL hn
  have hLr : -L / 2 < L / 2 := by linarith [hL.pos]
  obtain ⟨w1, w2⟩ := hw
  obtain ⟨t1, t2⟩ := two_rpow_three_halves_bounds
  set w := Real.exp (α * L / 2) with hwd
  have hw0 : 0 < w := Real.exp_pos _
  have e : sigma (3 / 2) α (-L) 0 n = w * sigma (3 / 2) α (-L / 2) (L / 2) n := by
    have := sigma_translate (k := 3 / 2) (by norm_num) hLr α (-L / 2) n
    rw [show -L / 2 + -L / 2 = -L by ring, show L / 2 + -L / 2 = 0 by ring] at this
    rw [this, show -α * (-L / 2) = α * L / 2 by ring]
  have hi' : ∫ t in (-L / 2)..(L / 2), Real.exp (-C.α * t) = (w - w⁻¹) / α := by
    have h3 : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun t => -(Real.exp (-α * t) / α)) (Real.exp (-α * t)) t := by
      intro t _
      have h4 : HasDerivAt (fun t : ℝ => Real.exp (-α * t)) (Real.exp (-α * t) * -α) t := by
        simpa using ((hasDerivAt_id t).const_mul (-α)).exp
      refine ((h4.div_const α).neg).congr_deriv ?_
      field_simp
    rw [hα, intervalIntegral.integral_eq_sub_of_hasDerivAt h3
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-α * t)).intervalIntegrable _ _),
      hwd, ← Real.exp_neg, show -α * (L / 2) = -(α * L / 2) by ring,
      show -α * (-L / 2) = α * L / 2 by ring]
    ring
  rw [hk, hα] at s1
  rw [hi', hk, hα] at s2
  set s := sigma (3 / 2) α (-L / 2) (L / 2) n with hs
  have hs0 : 0 ≤ s := (sigma_pos (by norm_num) hLr α n).le
  have h5 : (w - w⁻¹) / α ≤ (w₂ - w₂⁻¹) / α := by
    have : w₂⁻¹ ≤ w⁻¹ := by gcongr
    gcongr
  have hc : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  rw [e]
  constructor
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ (3 / 2 : ℝ)) ?_ hc
    calc (2 : ℝ) ^ (3 / 2 : ℝ) * lo ≤ lo * 2.828427124746191 := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left t2 hlo
      _ ≤ w₁ * ((l.getD n (0, 0)).1 / C.K) := h1
      _ ≤ w * (2 ^ (3 / 2 : ℝ) * s) := by gcongr
      _ = 2 ^ (3 / 2 : ℝ) * (w * s) := by ring
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ (3 / 2 : ℝ)) ?_ hc
    have h6 := s2.trans (sub_le_sub_right (add_le_add_right h5 _) _)
    calc (2 : ℝ) ^ (3 / 2 : ℝ) * (w * s) = w * (2 ^ (3 / 2 : ℝ) * s) := by ring
      _ ≤ w₂ * ((l.getD n (0, 0)).2 / C.K + (w₂ - w₂⁻¹) / α - C.tr / (C.Sc * C.S * C.g)) :=
          mul_le_mul w2 h6 (by positivity) (hw0.le.trans w2)
      _ ≤ hi * 2.828427124746190 := h2
      _ ≤ 2 ^ (3 / 2 : ℝ) * hi := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right t1 hhi

/-- Bounds for a fidelity from bounds for the eigenvalue. -/
lemma fid_bounds {σ lo hi lam : ℝ} (hl : 0 < lam) (h0 : 0 ≤ lo) (h : lo ≤ σ ∧ σ ≤ hi) :
    lo / (lo + lam) ≤ fid σ lam ∧ fid σ lam ≤ hi / (hi + lam) :=
  ⟨fid_le_fid hl h0 h.1, fid_le_fid hl (h0.trans h.1) h.2⟩

end KernelCertificates
