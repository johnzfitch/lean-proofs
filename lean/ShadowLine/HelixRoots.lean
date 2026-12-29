/-
"The Shadow Line", Lemma 2.1 and Remark 2.1: the roots of the characteristic cubic
`λ³ - Kλ² + λ - κ₂²/K`, `K = √(κ₁² + κ₂²)`.

The cubic has three different real roots, or two non-real roots, or a repeated root
(`cubic_cases`), and these cases are `disc > 0`, `disc < 0` and `disc = 0` for the discriminant of
the cubic (`disc_pos_iff`, `disc_neg_iff`, `disc_zero_iff`). A triple root occurs exactly at the
cusp parameter `(2√6/3, 1/√3)` (`triple_root_iff`).

For Remark 2.1, with `S = K²` and `Q = κ₂²`, the discriminant is `Δ/S` with
`Δ = (1-4Q)S² + (18Q-4)S - 27Q²` (`disc_eq`), and the discriminant of `Δ` in `S` is `16(1-3Q)³`
(`bigDelta_disc`). It follows that only the non-real case occurs for `κ₂ > 1/√3`
(`regime_above_cusp`), and that all three cases occur for `κ₂ < 1/√3` (`regimes_below_cusp`). For
`1/4 < Q < 1/3` the curve `Δ = 0` has the two branches
`S = (9Q - 2 ± 2(1-3Q)^{3/2})/(4Q-1)`, which meet at `Q = 1/3`, `S = 3` (`branches`).
-/
import ShadowLine.Helix
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace ShadowLine

open Complex ComplexConjugate

/-! ### The three cases -/

/-- The roots of the cubic are real and distinct. -/
def RealDistinct (κ₁ κ₂ : ℝ) : Prop := ∃ a b c : ℝ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) * (x - b) * (x - c)

/-- The cubic has a non-real root. As its coefficients are real, it then has two. -/
def NonRealPair (κ₁ κ₂ : ℝ) : Prop := ∃ z : ℂ, z.im ≠ 0 ∧ helixCubic κ₁ κ₂ z = 0

/-- The cubic has a repeated root. -/
def RepeatedRoot (κ₁ κ₂ : ℝ) : Prop :=
  ∃ a b : ℂ, ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) ^ 2 * (x - b)

/-- The discriminant of the cubic. -/
noncomputable def disc (κ₁ κ₂ : ℝ) : ℝ :=
  Cubic.discr ⟨1, -bigK κ₁ κ₂, 1, -(κ₂ ^ 2 / bigK κ₁ κ₂)⟩

variable {κ₁ κ₂ : ℝ}

/-- Vieta's formulas. -/
lemma vieta {a b c : ℂ} (h : ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) * (x - b) * (x - c)) :
    a + b + c = bigK κ₁ κ₂ ∧ a * b + a * c + b * c = 1 ∧
      a * b * c = κ₂ ^ 2 / bigK κ₁ κ₂ := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  simp only [helixCubic] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (1 / 2) * h1 + (1 / 2) * h2 - h0
  · linear_combination (-1 / 2) * h1 + (1 / 2) * h2
  · linear_combination h0

lemma cubic_conj (x : ℂ) : helixCubic κ₁ κ₂ (conj x) = conj (helixCubic κ₁ κ₂ x) := by
  simp [helixCubic, map_div₀]

/-- Two different roots determine the third one. -/
lemma factor_of_two_roots {a b : ℂ} (hab : a ≠ b) (ha : helixCubic κ₁ κ₂ a = 0)
    (hb : helixCubic κ₁ κ₂ b = 0) (x : ℂ) :
    helixCubic κ₁ κ₂ x = (x - a) * (x - b) * (x - (bigK κ₁ κ₂ - a - b)) := by
  have h0 : a - b ≠ 0 := sub_ne_zero.2 hab
  have h1 : a ^ 2 + a * b + b ^ 2 - bigK κ₁ κ₂ * (a + b) + 1 = 0 := by
    refine mul_left_cancel₀ h0 ?_
    simp only [helixCubic] at ha hb
    linear_combination ha - hb
  simp only [helixCubic] at *
  linear_combination ha + (x - a) * h1

/-- The cubic has three complex roots. -/
lemma exists_roots (κ₁ κ₂ : ℝ) : ∃ a b c : ℂ,
    ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) * (x - b) * (x - c) := by
  set P : Cubic ℂ := ⟨1, -bigK κ₁ κ₂, 1, -(κ₂ ^ 2 / bigK κ₁ κ₂)⟩ with hP
  have ha : P.a ≠ 0 := one_ne_zero
  obtain ⟨a, b, c, h⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id ℂ) ha).1
    (IsAlgClosed.splits _)
  refine ⟨a, b, c, fun x => ?_⟩
  have h1 := congrArg (Polynomial.eval x) (Cubic.eq_prod_three_roots ha h)
  have h2 : Polynomial.eval x (P.map (RingHom.id ℂ)).toPoly = helixCubic κ₁ κ₂ x := by
    simp [Cubic.map, Cubic.toPoly, hP, helixCubic]
    ring
  rw [← h2, h1]
  simp [hP]

/-- There are three cases: different real roots, two non-real roots, a repeated root. -/
theorem cubic_cases (κ₁ κ₂ : ℝ) :
    RealDistinct κ₁ κ₂ ∨ NonRealPair κ₁ κ₂ ∨ RepeatedRoot κ₁ κ₂ := by
  obtain ⟨a, b, c, h⟩ := exists_roots κ₁ κ₂
  by_cases hab : a = b
  · exact Or.inr (Or.inr ⟨a, c, fun x => by rw [h, ← hab]; ring⟩)
  by_cases hac : a = c
  · exact Or.inr (Or.inr ⟨a, b, fun x => by rw [h, ← hac]; ring⟩)
  by_cases hbc : b = c
  · exact Or.inr (Or.inr ⟨b, a, fun x => by rw [h, ← hbc]; ring⟩)
  by_cases ha : a.im = 0
  swap
  · exact Or.inr (Or.inl ⟨a, ha, by rw [h]; ring⟩)
  by_cases hb : b.im = 0
  swap
  · exact Or.inr (Or.inl ⟨b, hb, by rw [h]; ring⟩)
  by_cases hc : c.im = 0
  swap
  · exact Or.inr (Or.inl ⟨c, hc, by rw [h]; ring⟩)
  have e : ∀ {z : ℂ}, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun {z} hz =>
    Complex.ext (ofReal_re _) (by rw [ofReal_im, hz])
  refine Or.inl ⟨a.re, b.re, c.re, fun h1 => hab ?_, fun h1 => hac ?_, fun h1 => hbc ?_, ?_⟩
  · rw [← e ha, ← e hb, h1]
  · rw [← e ha, ← e hc, h1]
  · rw [← e hb, ← e hc, h1]
  · rw [e ha, e hb, e hc]; exact h

/-- The discriminant is the product of the squares of the differences of the roots. -/
lemma disc_eq_prod {a b c : ℂ} (h : ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) * (x - b) * (x - c)) :
    (disc κ₁ κ₂ : ℂ) = ((a - b) * (a - c) * (b - c)) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := vieta h
  have h4 : (disc κ₁ κ₂ : ℂ) = bigK κ₁ κ₂ ^ 2 - 4 - 4 * bigK κ₁ κ₂ ^ 3 * (κ₂ ^ 2 / bigK κ₁ κ₂) -
      27 * (κ₂ ^ 2 / bigK κ₁ κ₂) ^ 2 + 18 * bigK κ₁ κ₂ * (κ₂ ^ 2 / bigK κ₁ κ₂) := by
    simp only [disc, Cubic.discr]
    push_cast; ring
  have h5 : (disc κ₁ κ₂ : ℂ) = bigK κ₁ κ₂ ^ 2 * 1 ^ 2 - 4 * 1 ^ 3 -
      4 * bigK κ₁ κ₂ ^ 3 * (κ₂ ^ 2 / bigK κ₁ κ₂) -
      27 * (κ₂ ^ 2 / bigK κ₁ κ₂) ^ 2 + 18 * bigK κ₁ κ₂ * 1 * (κ₂ ^ 2 / bigK κ₁ κ₂) := by
    rw [h4]; ring
  rw [h5, ← h3, ← h2, ← h1]
  ring

lemma disc_pos (h : RealDistinct κ₁ κ₂) : 0 < disc κ₁ κ₂ := by
  obtain ⟨a, b, c, hab, hac, hbc, h⟩ := h
  have h1 := disc_eq_prod h
  have h2 : disc κ₁ κ₂ = ((a - b) * (a - c) * (b - c)) ^ 2 := by exact_mod_cast h1
  rw [h2]
  have := sub_ne_zero.2 hab
  have := sub_ne_zero.2 hac
  have := sub_ne_zero.2 hbc
  positivity

lemma disc_neg (h : NonRealPair κ₁ κ₂) : disc κ₁ κ₂ < 0 := by
  obtain ⟨z, hz, h⟩ := h
  have hne : z ≠ conj z := fun h0 => hz (by
    have := congrArg im h0
    rw [conj_im] at this; linarith)
  have h1 := disc_eq_prod (factor_of_two_roots hne h (by rw [cubic_conj, h, map_zero]))
  set r : ℝ := bigK κ₁ κ₂ - 2 * z.re with hr
  have h2 : (bigK κ₁ κ₂ : ℂ) - z - conj z = r := by
    have h3 := add_conj z
    rw [hr]; push_cast at h3 ⊢; linear_combination -h3
  have h4 : disc κ₁ κ₂ = -(4 * z.im ^ 2 * ((z.re - r) ^ 2 + z.im ^ 2) ^ 2) := by
    have h5 : z - conj z = 2 * z.im * I := by
      rw [sub_conj]; push_cast; ring
    have h6 : (z - r) * (conj z - r) = (((z.re - r) ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
      have h7 : z = z.re + z.im * I := (re_add_im z).symm
      have h8 : conj z = z.re - z.im * I := by
        refine Complex.ext ?_ ?_ <;> simp
      rw [h8]
      conv_lhs => rw [h7]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      push_cast
      linear_combination (-(z.im : ℂ) ^ 2) * I_sq
    rw [h2, h5, mul_assoc, h6] at h1
    have h9 : (disc κ₁ κ₂ : ℂ) = ((-(4 * z.im ^ 2 * ((z.re - r) ^ 2 + z.im ^ 2) ^ 2) : ℝ) : ℂ) := by
      rw [h1]; push_cast
      linear_combination (4 * z.im ^ 2 * ((z.re - r) ^ 2 + z.im ^ 2) ^ 2 : ℂ) * I_sq
    exact_mod_cast h9
  rw [h4]
  have : 0 < z.im ^ 2 := by positivity
  have := sq_nonneg (z.re - r)
  have : 0 < 4 * z.im ^ 2 * ((z.re - r) ^ 2 + z.im ^ 2) ^ 2 := by positivity
  linarith

lemma disc_zero (h : RepeatedRoot κ₁ κ₂) : disc κ₁ κ₂ = 0 := by
  obtain ⟨a, b, h⟩ := h
  have h1 := disc_eq_prod (a := a) (b := a) (c := b) fun x => by rw [h]; ring
  rw [sub_self, zero_mul, zero_mul, zero_pow two_ne_zero] at h1
  exact_mod_cast h1

/-- The roots are real and distinct exactly if the discriminant is positive. -/
theorem disc_pos_iff : RealDistinct κ₁ κ₂ ↔ 0 < disc κ₁ κ₂ := by
  refine ⟨disc_pos, fun h => ?_⟩
  rcases cubic_cases κ₁ κ₂ with h1 | h1 | h1
  · exact h1
  · exact absurd (disc_neg h1) h.le.not_gt
  · exact absurd (disc_zero h1) h.ne'

/-- Two roots are non-real exactly if the discriminant is negative. -/
theorem disc_neg_iff : NonRealPair κ₁ κ₂ ↔ disc κ₁ κ₂ < 0 := by
  refine ⟨disc_neg, fun h => ?_⟩
  rcases cubic_cases κ₁ κ₂ with h1 | h1 | h1
  · exact absurd (disc_pos h1) h.le.not_gt
  · exact h1
  · exact absurd (disc_zero h1) h.ne

/-- A root is repeated exactly if the discriminant is zero. -/
theorem disc_zero_iff : RepeatedRoot κ₁ κ₂ ↔ disc κ₁ κ₂ = 0 := by
  refine ⟨disc_zero, fun h => ?_⟩
  rcases cubic_cases κ₁ κ₂ with h1 | h1 | h1
  · exact absurd h (disc_pos h1).ne'
  · exact absurd h (disc_neg h1).ne
  · exact h1

/-! ### The cusp parameter -/

/-- **Lemma 2.1**, equation (4): the cubic has a triple root exactly at the cusp parameter
`(κ₁, κ₂) = (2√6/3, 1/√3)`. -/
theorem triple_root_iff (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    (∃ a : ℂ, ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) ^ 3) ↔
      κ₁ = 2 * √6 / 3 ∧ κ₂ = 1 / √3 := by
  have hK := bigK_pos (κ₂ := κ₂) h1
  have hK2 := bigK_sq κ₁ κ₂
  have h6 : √6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨e1, e2, e3⟩ := vieta (a := a) (b := a) (c := a) fun x => by rw [h]; ring
    have hKC : (bigK κ₁ κ₂ : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    have e4 : (bigK κ₁ κ₂ : ℂ) ^ 2 = 3 := by linear_combination (-3 * a - bigK κ₁ κ₂) * e1 + 3 * e2
    have e5 : (κ₂ : ℂ) ^ 2 = 1 / 3 := by
      rw [eq_div_iff hKC] at e3
      have : a = bigK κ₁ κ₂ / 3 := by linear_combination (1 / 3) * e1
      rw [← e3, this]
      linear_combination ((bigK κ₁ κ₂ ^ 2 + 3) / 27 : ℂ) * e4
    have e6 : bigK κ₁ κ₂ ^ 2 = 3 := by exact_mod_cast e4
    have e7 : κ₂ ^ 2 = 1 / 3 := by
      have : ((κ₂ ^ 2 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; exact e5
      exact_mod_cast this
    constructor
    · refine (sq_eq_sq₀ h1.le (by positivity)).1 ?_
      rw [div_pow, mul_pow, h6]; linarith
    · refine (sq_eq_sq₀ h2.le (by positivity)).1 ?_
      rw [div_pow, h3, e7]; norm_num
  · rintro ⟨rfl, rfl⟩
    have e1 : bigK (2 * √6 / 3) (1 / √3) = √3 := by
      rw [bigK]; congr 1
      rw [div_pow, div_pow, mul_pow, h6, h3]; norm_num
    refine ⟨(1 / √3 : ℝ), fun x => ?_⟩
    have h3C : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast h3
    have h3C' : ((√3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3'.ne'
    rw [helixCubic, e1]
    push_cast
    rw [← sub_eq_zero]
    field_simp
    linear_combination (√3 * x - √3 ^ 2 * x ^ 2 : ℂ) * h3C

/-! ### Remark 2.1: the discriminant curve -/

/-- `Δ = (1 - 4Q) S² + (18Q - 4) S - 27 Q²`. -/
def bigDelta (S Q : ℝ) : ℝ := (1 - 4 * Q) * S ^ 2 + (18 * Q - 4) * S - 27 * Q ^ 2

/-- **Remark 2.1**: with `S = K²` and `Q = κ₂²` the discriminant of the cubic is `Δ/S`. -/
theorem disc_eq (h1 : 0 < κ₁) :
    disc κ₁ κ₂ = bigDelta (κ₁ ^ 2 + κ₂ ^ 2) (κ₂ ^ 2) / (κ₁ ^ 2 + κ₂ ^ 2) := by
  have hK := (bigK_pos (κ₂ := κ₂) h1).ne'
  rw [← bigK_sq]
  simp only [disc, Cubic.discr, bigDelta]
  field_simp
  ring

/-- **Remark 2.1**: the discriminant of `Δ` as a quadratic polynomial in `S` is `16(1-3Q)³`. -/
theorem bigDelta_disc (Q : ℝ) :
    discrim (1 - 4 * Q) (18 * Q - 4) (-(27 * Q ^ 2)) = 16 * (1 - 3 * Q) ^ 3 := by
  rw [discrim]; ring

lemma disc_sign (h1 : 0 < κ₁) :
    (disc κ₁ κ₂ < 0 ↔ bigDelta (κ₁ ^ 2 + κ₂ ^ 2) (κ₂ ^ 2) < 0) ∧
      (disc κ₁ κ₂ = 0 ↔ bigDelta (κ₁ ^ 2 + κ₂ ^ 2) (κ₂ ^ 2) = 0) ∧
      (0 < disc κ₁ κ₂ ↔ 0 < bigDelta (κ₁ ^ 2 + κ₂ ^ 2) (κ₂ ^ 2)) := by
  have hS : 0 < κ₁ ^ 2 + κ₂ ^ 2 := by positivity
  rw [disc_eq h1]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hS, zero_mul]
  · rw [div_eq_zero_iff, or_iff_left hS.ne']
  · rw [lt_div_iff₀ hS, zero_mul]

lemma sq_lt_third (h2 : 0 < κ₂) : (κ₂ < 1 / √3 ↔ κ₂ ^ 2 < 1 / 3) ∧
    (1 / √3 < κ₂ ↔ 1 / 3 < κ₂ ^ 2) := by
  have h3 : (1 / √3) ^ 2 = (1 : ℝ) / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have h4 : 0 ≤ 1 / √3 := by positivity
  constructor
  · rw [← h3, sq_lt_sq₀ h2.le h4]
  · rw [← h3, sq_lt_sq₀ h4 h2.le]

/-- **Remark 2.1**: for `κ₂ > 1/√3` the cubic has two non-real roots for every `κ₁`. -/
theorem regime_above_cusp (h1 : 0 < κ₁) (h2 : 1 / √3 < κ₂) : NonRealPair κ₁ κ₂ := by
  have h2' : 0 < κ₂ := lt_trans (by positivity) h2
  have hQ := (sq_lt_third h2').2.1 h2
  rw [disc_neg_iff, (disc_sign h1).1]
  set S := κ₁ ^ 2 + κ₂ ^ 2
  set Q := κ₂ ^ 2
  have h3 : 4 * (1 - 4 * Q) * bigDelta S Q =
      (2 * (1 - 4 * Q) * S + (18 * Q - 4)) ^ 2 + 16 * (3 * Q - 1) ^ 3 := by
    rw [bigDelta]; ring
  have h4 : 0 < 16 * (3 * Q - 1) ^ 3 := by
    have : 0 < 3 * Q - 1 := by linarith
    positivity
  have h5 : 0 < 4 * (1 - 4 * Q) * bigDelta S Q := by rw [h3]; positivity
  exact neg_of_mul_pos_right h5 (by linarith)

/-- **Remark 2.1**: for `κ₂ < 1/√3` all three cases occur: two non-real roots for all small `κ₁`, a
repeated root for some `κ₁`, and different real roots for some `κ₁`. -/
theorem regimes_below_cusp (h2 : 0 < κ₂) (h3 : κ₂ < 1 / √3) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ κ₁, 0 < κ₁ → κ₁ < δ → NonRealPair κ₁ κ₂) ∧
      (∃ κ₁ : ℝ, 0 < κ₁ ∧ RepeatedRoot κ₁ κ₂) ∧ ∃ κ₁ : ℝ, 0 < κ₁ ∧ RealDistinct κ₁ κ₂ := by
  have hQ := (sq_lt_third h2).1.1 h3
  have hQ0 : 0 < κ₂ ^ 2 := by positivity
  set F : ℝ → ℝ := fun x => bigDelta (x ^ 2 + κ₂ ^ 2) (κ₂ ^ 2) with hF
  have hcont : Continuous F := by simp only [hF, bigDelta]; fun_prop
  have h0 : F 0 < 0 := by
    have : F 0 = -(4 * κ₂ ^ 2 * (κ₂ ^ 2 + 1) ^ 2) := by simp only [hF, bigDelta]; ring
    rw [this]
    have : 0 < 4 * κ₂ ^ 2 * (κ₂ ^ 2 + 1) ^ 2 := by positivity
    linarith
  -- a value of `S` with `Δ > 0`
  obtain ⟨S, hS, hpos⟩ : ∃ S, κ₂ ^ 2 < S ∧ 0 < bigDelta S (κ₂ ^ 2) := by
    set Q := κ₂ ^ 2
    rcases lt_trichotomy Q (1 / 4) with h | h | h
    · have h4 : 0 < 1 - 4 * Q := by linarith
      have h5 : 6 ≤ 6 / (1 - 4 * Q) := by rw [le_div_iff₀ h4]; linarith
      refine ⟨6 / (1 - 4 * Q), by linarith, ?_⟩
      have h6 : bigDelta (6 / (1 - 4 * Q)) Q = 6 / (1 - 4 * Q) * (2 + 18 * Q) - 27 * Q ^ 2 := by
        rw [bigDelta]; field_simp; ring
      rw [h6]
      nlinarith
    · refine ⟨4, by linarith, ?_⟩
      rw [h, bigDelta]; norm_num
    · have h4 : 0 < 4 * Q - 1 := by linarith
      refine ⟨(9 * Q - 2) / (4 * Q - 1), ?_, ?_⟩
      · rw [lt_div_iff₀ h4]; nlinarith
      · have h5 : bigDelta ((9 * Q - 2) / (4 * Q - 1)) Q = 4 * (1 - 3 * Q) ^ 3 / (4 * Q - 1) := by
          rw [bigDelta]; field_simp; ring
        have h6 : 0 < 1 - 3 * Q := by linarith
        rw [h5]; positivity
  have hx : 0 < √(S - κ₂ ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hFx : 0 < F √(S - κ₂ ^ 2) := by
    simp only [hF]
    rw [Real.sq_sqrt (by linarith), sub_add_cancel]; exact hpos
  refine ⟨?_, ?_, √(S - κ₂ ^ 2), hx, disc_pos_iff.2 ((disc_sign hx).2.2.2 hFx)⟩
  · obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually_lt_const h0)
    refine ⟨δ, hδ, fun κ₁ h1 h5 => disc_neg_iff.2 ((disc_sign h1).1.2 (h4 ?_))⟩
    rw [dist_zero_right, Real.norm_of_nonneg h1.le]; exact h5
  · obtain ⟨x, ⟨hx0, -⟩, hx2⟩ := intermediate_value_Icc hx.le hcont.continuousOn ⟨h0.le, hFx.le⟩
    have hx1 : 0 < x := lt_of_le_of_ne hx0 fun h => h0.ne (h ▸ hx2)
    exact ⟨x, hx1, disc_zero_iff.2 ((disc_sign hx1).2.1.2 hx2)⟩

/-- **Remark 2.1**: for `1/4 < Q < 1/3` the curve `Δ = 0` has two branches, which differ by
`4(1-3Q)^{3/2}/(4Q-1)`; for `Q = 1/3` they meet at `S = 3`. This is a cusp of the curve. -/
theorem branches :
    (∀ Q S : ℝ, 1 / 4 < Q → Q < 1 / 3 → (bigDelta S Q = 0 ↔
      S = (9 * Q - 2 + 2 * √(1 - 3 * Q) ^ 3) / (4 * Q - 1) ∨
        S = (9 * Q - 2 - 2 * √(1 - 3 * Q) ^ 3) / (4 * Q - 1))) ∧
      ∀ S : ℝ, bigDelta S (1 / 3) = 0 ↔ S = 3 := by
  constructor
  · intro Q S h h'
    have h4 : 0 < 4 * Q - 1 := by linarith
    have h5 : √(1 - 3 * Q) ^ 2 = 1 - 3 * Q := Real.sq_sqrt (by linarith)
    have h6 : (4 * Q - 1) * bigDelta S Q =
        -((S * (4 * Q - 1) - (9 * Q - 2 + 2 * √(1 - 3 * Q) ^ 3)) *
          (S * (4 * Q - 1) - (9 * Q - 2 - 2 * √(1 - 3 * Q) ^ 3))) := by
      have h7 : √(1 - 3 * Q) ^ 6 = (1 - 3 * Q) ^ 3 := by
        calc √(1 - 3 * Q) ^ 6 = (√(1 - 3 * Q) ^ 2) ^ 3 := by ring
          _ = _ := by rw [h5]
      rw [bigDelta]
      linear_combination -4 * h7
    rw [eq_div_iff h4.ne', eq_div_iff h4.ne', ← sub_eq_zero (a := S * _),
      ← sub_eq_zero (a := S * _), ← mul_eq_zero, ← neg_eq_zero (a := _ * _), ← h6, mul_eq_zero,
      or_iff_right h4.ne']
  · intro S
    have h : bigDelta S (1 / 3) = -(1 / 3) * (S - 3) ^ 2 := by rw [bigDelta]; ring
    rw [h, mul_eq_zero, or_iff_right (by norm_num), sq_eq_zero_iff, sub_eq_zero]

end ShadowLine
