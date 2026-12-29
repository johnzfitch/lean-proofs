/-
"Reading the Residual", Sections 3.1 to 3.3: the numbers of the ten-step schedule that belong to
exact arithmetic. These are the floors `5.89e-5` and `3.39e-5` and what one more classical step
makes of them, the fixed points of the steps, the slope `9 317 915.9` at the origin and the value
`0.6357`, the bound `0.172` in equation (9), and the comparison of the reach (10) with classical
Newton-Schulz.

The paper does not print the coefficients. They are copied from `float64_checks.py`, which lies next
to the paper's source and is named in its last section.

All bounds come from one computation with whole numbers. On `0 ≤ p ≤ a/|b|` the map
`p ↦ p (a + b p)²` with `b < 0` increases up to `a/(3|b|)` and then decreases, so the image of an
interval has known ends, and ten steps give an enclosure of all values of the composite at once. The
gain in (9) is a product of ten factors, each monotone in its eigenvalue. It is bounded on small
intervals that are found by bisection.
-/
import ReadingTheResidual.Certificate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases

namespace ReadingTheResidual

open Finset Set

/-! ### Enclosures by whole numbers -/

/-- The unit of the coefficients, `10^16`. -/
def unitC : ℕ := 10 ^ 16

/-- The unit of the eigenvalues, `10^20`. -/
def unitP : ℕ := 10 ^ 20

/-- The unit of the gains, `10^9`. -/
def unitG : ℕ := 10 ^ 9

/-- `p (a - c p)²` rounded down, for `a = A/unitC`, `c = C/unitC` and `p = x/unitP`. -/
def stepFloor (A C x : ℕ) : ℕ := x * (A * unitP - C * x) ^ 2 / (unitC * unitP) ^ 2

/-- An enclosure of the image of the interval `x` under one step. -/
def encloseStep (A C : ℕ) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if C * x.2 ≤ A * unitP then
    if 3 * (C * x.2) ≤ A * unitP then some (stepFloor A C x.1, stepFloor A C x.2 + 1)
    else if A * unitP ≤ 3 * (C * x.1) then some (stepFloor A C x.2, stepFloor A C x.1 + 1)
    else some (min (stepFloor A C x.1) (stepFloor A C x.2),
      4 * A ^ 3 * unitP / (27 * C * unitC ^ 2) + 1)
  else none

/-- An enclosure of the eigenvalue after `k` steps, for a start in `[x.1, x.2]`. -/
def enclose (A C : ℕ → ℕ) (x : ℕ × ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => some x
  | k + 1 => (enclose A C x k).bind (encloseStep (A k) (C k))

/-- `p`, in units of `10^-20`, lies in the interval `x`. -/
def InBox (x : ℕ × ℕ) (p : ℝ) : Prop := (x.1 : ℝ) ≤ p * unitP ∧ p * unitP ≤ x.2

lemma unitC_pos : (0 : ℝ) < unitC := by unfold unitC; positivity

lemma unitP_pos : (0 : ℝ) < unitP := by unfold unitP; positivity

lemma unitG_pos : (0 : ℝ) < unitG := by unfold unitG; positivity

/-- `x (u - c x)²` increases on `[0, u/(3c)]`. -/
lemma cubic_mono {u c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 3 * (c * y) ≤ u) :
    x * (u - c * x) ^ 2 ≤ y * (u - c * y) ^ 2 := by
  have h1 : 0 ≤ y - x := by linarith
  have h2 : 0 ≤ u - 3 * (c * y) := by linarith
  have h3 : 0 ≤ c * y := mul_nonneg hc (hx.trans hxy)
  have h4 : 0 ≤ c * y - c * x := by rw [← mul_sub]; exact mul_nonneg hc h1
  have h : 0 ≤ (y - x) * (2 * (c * y) * (u - 3 * (c * y)) + (u - 3 * (c * y)) ^ 2 +
      3 * (c * y) * (c * y - c * x) + 2 * (u - 3 * (c * y)) * (c * y - c * x) +
      (c * y - c * x) ^ 2) := by positivity
  linarith

/-- `x (u - c x)²` decreases on `[u/(3c), u/c]`. -/
lemma cubic_anti {u c x y : ℝ} (hc : 0 ≤ c) (hx : u ≤ 3 * (c * x)) (hxy : x ≤ y)
    (hy : c * y ≤ u) : y * (u - c * y) ^ 2 ≤ x * (u - c * x) ^ 2 := by
  have h1 : 0 ≤ y - x := by linarith
  have h2 : c * x ≤ c * y := mul_le_mul_of_nonneg_left hxy hc
  have h5 : (u - c * x - c * y) ^ 2 ≤ (c * x) * (c * y) := by nlinarith
  nlinarith [mul_nonneg h1 (sub_nonneg.2 h5)]

/-- `4u³/(27c)` is the largest value of `x (u - c x)²` for `c x ≤ u`. -/
lemma cubic_le {u c x : ℝ} (hu : 0 ≤ u) (hx : c * x ≤ u) :
    27 * c * (x * (u - c * x) ^ 2) ≤ 4 * u ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (u - 3 * (c * x))) (by linarith : 0 ≤ 4 * u - 3 * (c * x))]

/-- The step in whole units. -/
lemma step_scaled (A C : ℕ) (p : ℝ) :
    scalarStep (A / unitC) (-(C / unitC)) p * unitP =
      p * unitP * (A * unitP - C * (p * unitP)) ^ 2 / (unitC * unitP) ^ 2 := by
  have h1 := unitC_pos.ne'
  have h2 := unitP_pos.ne'
  rw [scalarStep]
  field_simp
  ring

lemma div_le_natDiv_add_one (a b : ℕ) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [div_le_iff₀ (Nat.cast_pos.2 hb), mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a hb).le

lemma natDiv_le_div (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ a / b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.2 hb)]
    exact_mod_cast Nat.div_mul_le_self a b

lemma stepFloor_cast {A C x : ℕ} (h : C * x ≤ A * unitP) :
    (stepFloor A C x : ℝ) ≤ x * (A * unitP - C * x) ^ 2 / (unitC * unitP) ^ 2 ∧
      (x * (A * unitP - C * x) ^ 2 / (unitC * unitP) ^ 2 : ℝ) ≤ stepFloor A C x + 1 := by
  have h1 : ((x * (A * unitP - C * x) ^ 2 : ℕ) : ℝ) = x * (A * unitP - C * x) ^ 2 := by
    push_cast [Nat.cast_sub h]; ring
  have h2 : (((unitC * unitP) ^ 2 : ℕ) : ℝ) = (unitC * unitP) ^ 2 := by push_cast; ring
  rw [← h1, ← h2, stepFloor]
  exact ⟨natDiv_le_div _ _, div_le_natDiv_add_one _ _⟩

lemma encloseStep_sound {A C : ℕ} {x y : ℕ × ℕ} (h : encloseStep A C x = some y) {p : ℝ}
    (hp : InBox x p) : InBox y (scalarStep (A / unitC) (-(C / unitC)) p) := by
  obtain ⟨hl, hu⟩ := hp
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hx1 : (0 : ℝ) ≤ x.1 := Nat.cast_nonneg _
  have hE := unitP_pos
  have hK : (0 : ℝ) < (unitC * unitP) ^ 2 := by
    have := unitC_pos; positivity
  have hd : ∀ {s t : ℝ}, s ≤ t → s / (unitC * unitP) ^ 2 ≤ t / (unitC * unitP) ^ 2 :=
    fun h => div_le_div_of_nonneg_right h hK.le
  unfold encloseStep at h
  split_ifs at h with h1 h2 h3
  all_goals
    have h1' : (C : ℝ) * x.2 ≤ A * unitP := by exact_mod_cast h1
    have h12 : x.1 ≤ x.2 := by exact_mod_cast hl.trans hu
    have h0 : C * x.1 ≤ A * unitP := (Nat.mul_le_mul_left C h12).trans h1
    obtain ⟨a1, a1'⟩ := stepFloor_cast h0
    obtain ⟨a2, a2'⟩ := stepFloor_cast h1
    have b1 := mul_le_mul_of_nonneg_left hl hC
    have b2 := mul_le_mul_of_nonneg_left hu hC
    simp only [Option.some.injEq] at h
    subst h
    rw [InBox, step_scaled]
  · have h2' : 3 * ((C : ℝ) * x.2) ≤ A * unitP := by exact_mod_cast h2
    push_cast
    exact ⟨a1.trans (hd (cubic_mono hC hx1 hl (by linarith))),
      (hd (cubic_mono hC (hx1.trans hl) hu h2')).trans a2'⟩
  · have h3' : (A : ℝ) * unitP ≤ 3 * (C * x.1) := by exact_mod_cast h3
    push_cast
    exact ⟨a2.trans (hd (cubic_anti hC (by linarith) hu h1')),
      (hd (cubic_anti hC h3' hl (by linarith))).trans a1'⟩
  · have hC0 : C ≠ 0 := by rintro rfl; simp at h2
    have hC1 : (0 : ℝ) < C := Nat.cast_pos.2 (Nat.pos_of_ne_zero hC0)
    constructor
    · rw [Nat.cast_min]
      rcases le_total (3 * ((C : ℝ) * (p * unitP))) (A * unitP) with h4 | h4
      · exact (min_le_left _ _).trans (a1.trans (hd (cubic_mono hC hx1 hl h4)))
      · exact (min_le_right _ _).trans (a2.trans (hd (cubic_anti hC h4 hu h1')))
    · have h5 : (4 * (A : ℝ) ^ 3 * unitP / (27 * C * unitC ^ 2)) ≤
          ((4 * A ^ 3 * unitP / (27 * C * unitC ^ 2) + 1 : ℕ) : ℝ) := by
        exact_mod_cast div_le_natDiv_add_one (4 * A ^ 3 * unitP) (27 * C * unitC ^ 2)
      refine le_trans ?_ h5
      have h6 := cubic_le (u := (A : ℝ) * unitP) (by positivity) (b2.trans h1')
      have h7 := unitC_pos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = (27 * C * (p * unitP * (A * unitP - C * (p * unitP)) ^ 2)) * unitC ^ 2 := by ring
        _ ≤ (4 * (A * unitP) ^ 3) * unitC ^ 2 := by gcongr
        _ = _ := by ring

/-- `InBox` along the orbit: the eigenvalue after `k` steps lies in the enclosure. -/
lemma enclose_sound {A C : ℕ → ℕ} {a b : ℕ → ℝ} (ha : ∀ k, a k = A k / unitC)
    (hb : ∀ k, b k = -(C k / unitC)) {x : ℕ × ℕ} {p : ℝ} (hp : InBox x p) :
    ∀ {k : ℕ} {y : ℕ × ℕ}, enclose A C x k = some y → InBox y (orbit a b p k)
  | 0, y, h => by
    rw [enclose, Option.some.injEq] at h
    rwa [orbit, ← h]
  | k + 1, y, h => by
    rw [enclose, Option.bind_eq_some_iff] at h
    obtain ⟨z, h1, h2⟩ := h
    rw [orbit, ha, hb]
    exact encloseStep_sound h2 (enclose_sound ha hb hp h1)

/-! ### Enclosures of the gain -/

/-- An upper bound of `|(a - 3cp)/(a - cp)|` on the interval `x`, in units of `10^-9`. -/
def gainUp (A C : ℕ) (x : ℕ × ℕ) : ℕ :=
  max (if 3 * (C * x.1) ≤ A * unitP then
      (A * unitP - 3 * (C * x.1)) * unitG / (A * unitP - C * x.1) + 1 else 0)
    (if A * unitP ≤ 3 * (C * x.2) then
      (3 * (C * x.2) - A * unitP) * unitG / (A * unitP - C * x.2) + 1 else 0)

/-- A lower bound of `|(a - 3cp)/(a - cp)|` on the interval `x`, in units of `10^-9`. -/
def gainLow (A C : ℕ) (x : ℕ × ℕ) : ℕ :=
  if 3 * (C * x.2) ≤ A * unitP then
    (A * unitP - 3 * (C * x.2)) * unitG / (A * unitP - C * x.2)
  else if A * unitP ≤ 3 * (C * x.1) then
    (3 * (C * x.1) - A * unitP) * unitG / (A * unitP - C * x.1)
  else 0

/-- Bounds for the product of the first `k` factors, with `g` one of `gainUp` and `gainLow` and `r`
the rounding. The value is `none` if an eigenvalue may reach `a/|b|`. -/
def gainProd (g : ℕ → ℕ → ℕ × ℕ → ℕ) (r : ℕ) (A C : ℕ → ℕ) (x : ℕ × ℕ) : ℕ → Option ℕ
  | 0 => some unitG
  | k + 1 => (gainProd g r A C x k).bind fun G => (enclose A C x k).bind fun y =>
      if C k * y.2 < A k * unitP then some (G * g (A k) (C k) y / unitG + r) else none

lemma gain_scaled (A C : ℕ) (p : ℝ) :
    ((A : ℝ) / unitC + 3 * -(C / unitC) * p) / (A / unitC + -(C / unitC) * p) =
      (A * unitP - 3 * (C * (p * unitP))) / (A * unitP - C * (p * unitP)) := by
  have h1 := unitC_pos.ne'
  have h2 := unitP_pos.ne'
  rw [← mul_div_mul_right _ _ (mul_ne_zero h1 h2)]
  congr 1 <;> field_simp <;> ring

/-- `(u - 3s)/(u - s)` decreases for `s < u`. -/
lemma gain_anti {u s t : ℝ} (hu : 0 ≤ u) (hst : s ≤ t) (ht : t < u) :
    (u - 3 * t) / (u - t) ≤ (u - 3 * s) / (u - s) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma gainUp_sound {A C : ℕ} {x : ℕ × ℕ} (h : C * x.2 < A * unitP) {p : ℝ} (hp : InBox x p) :
    |((A : ℝ) * unitP - 3 * (C * (p * unitP))) / (A * unitP - C * (p * unitP))| * unitG ≤
      gainUp A C x := by
  obtain ⟨hl, hu⟩ := hp
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have b1 := mul_le_mul_of_nonneg_left hl hC
  have b2 := mul_le_mul_of_nonneg_left hu hC
  have h' : (C : ℝ) * x.2 < A * unitP := by exact_mod_cast h
  have hG := unitG_pos
  have h0 : (0 : ℝ) ≤ A * unitP := by positivity
  have h12 : C * x.1 ≤ C * x.2 := by exact_mod_cast b1.trans b2
  rw [gainUp, Nat.cast_max]
  rcases abs_cases (((A : ℝ) * unitP - 3 * (C * (p * unitP))) / (A * unitP - C * (p * unitP))) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine le_trans ?_ (le_max_left _ _)
    rw [h1]
    have h3 := gain_anti h0 b1 (b2.trans_lt h')
    split_ifs with h4
    · refine (mul_le_mul_of_nonneg_right h3 hG.le).trans ?_
      have h5 := div_le_natDiv_add_one ((A * unitP - 3 * (C * x.1)) * unitG) (A * unitP - C * x.1)
      push_cast [Nat.cast_sub h4, Nat.cast_sub (h12.trans h.le)] at h5 ⊢
      rwa [div_mul_eq_mul_div]
    · have h5 : (A : ℝ) * unitP < 3 * (C * x.1) := by exact_mod_cast not_le.1 h4
      have h6 : ((A : ℝ) * unitP - 3 * (C * x.1)) / (A * unitP - C * x.1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      rw [Nat.cast_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (h3.trans h6) hG.le
  · refine le_trans ?_ (le_max_right _ _)
    rw [h1]
    have h3 := gain_anti h0 b2 h'
    split_ifs with h4
    · refine (mul_le_mul_of_nonneg_right (neg_le_neg h3) hG.le).trans ?_
      have h5 := div_le_natDiv_add_one ((3 * (C * x.2) - A * unitP) * unitG) (A * unitP - C * x.2)
      push_cast [Nat.cast_sub h4, Nat.cast_sub h.le] at h5 ⊢
      rwa [← neg_div, neg_sub, div_mul_eq_mul_div]
    · have h5 : 3 * ((C : ℝ) * x.2) < A * unitP := by exact_mod_cast not_le.1 h4
      have h6 : 0 ≤ ((A : ℝ) * unitP - 3 * (C * x.2)) / (A * unitP - C * x.2) :=
        div_nonneg (by linarith) (by linarith)
      rw [Nat.cast_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hG.le

lemma gainLow_sound {A C : ℕ} {x : ℕ × ℕ} (h : C * x.2 < A * unitP) {p : ℝ} (hp : InBox x p) :
    (gainLow A C x : ℝ) ≤
      |((A : ℝ) * unitP - 3 * (C * (p * unitP))) / (A * unitP - C * (p * unitP))| * unitG := by
  obtain ⟨hl, hu⟩ := hp
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have b1 := mul_le_mul_of_nonneg_left hl hC
  have b2 := mul_le_mul_of_nonneg_left hu hC
  have h' : (C : ℝ) * x.2 < A * unitP := by exact_mod_cast h
  have hG := unitG_pos
  have h0 : (0 : ℝ) ≤ A * unitP := by positivity
  have h12 : C * x.1 ≤ C * x.2 := by exact_mod_cast b1.trans b2
  rw [gainLow]
  split_ifs with h4 h4'
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((gain_anti h0 b2 h').trans (le_abs_self _)) hG.le)
    have h5 := natDiv_le_div ((A * unitP - 3 * (C * x.2)) * unitG) (A * unitP - C * x.2)
    push_cast [Nat.cast_sub h4, Nat.cast_sub h.le] at h5 ⊢
    rwa [div_mul_eq_mul_div]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((neg_le_neg (gain_anti h0 b1 (b2.trans_lt h'))).trans (neg_le_abs _)) hG.le)
    have h5 := natDiv_le_div ((3 * (C * x.1) - A * unitP) * unitG) (A * unitP - C * x.1)
    push_cast [Nat.cast_sub h4', Nat.cast_sub (h12.trans h.le)] at h5 ⊢
    rwa [← neg_div, neg_sub, div_mul_eq_mul_div]
  · rw [Nat.cast_zero]
    positivity

/-- The factor `(a_j + 3 b_j p_j)/(a_j + b_j p_j)` of the gain. -/
noncomputable def gainFactor (a b : ℕ → ℝ) (p : ℝ) (j : ℕ) : ℝ :=
  (a j + 3 * b j * orbit a b p j) / (a j + b j * orbit a b p j)

section Sound

variable {A C : ℕ → ℕ} {a b : ℕ → ℝ} (ha : ∀ k, a k = A k / unitC)
  (hb : ∀ k, b k = -(C k / unitC)) {x : ℕ × ℕ} {p : ℝ} (hp : InBox x p)
include ha hb hp

omit hp in
lemma gainFactor_eq (j : ℕ) : gainFactor a b p j =
    (A j * unitP - 3 * (C j * (orbit a b p j * unitP))) /
      (A j * unitP - C j * (orbit a b p j * unitP)) := by
  rw [← gain_scaled, gainFactor, ha, hb]

/-- When the bound of the gain exists, every factor `a_j + b_j p_j` is positive. -/
lemma gainProd_pos {g : ℕ → ℕ → ℕ × ℕ → ℕ} {r : ℕ} : ∀ {N G : ℕ},
    gainProd g r A C x N = some G → ∀ j < N, 0 < a j + b j * orbit a b p j
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | N + 1, G, h, j, hj => by
    simp only [gainProd, Option.bind_eq_some_iff] at h
    obtain ⟨G', h1, y, h2, h3⟩ := h
    split_ifs at h3 with h4
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | h5
    · have h6 := (enclose_sound ha hb hp h2).2
      have h7 : (C j : ℝ) * y.2 < A j * unitP := by exact_mod_cast h4
      have h8 := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) (C j))
      have h9 := unitC_pos
      have h10 := unitP_pos
      have h11 : (C j : ℝ) * orbit a b p j < A j := by
        refine lt_of_mul_lt_mul_right (a := (unitP : ℝ)) ?_ h10.le
        linarith
      rw [ha, hb]
      have h12 : (A j : ℝ) / unitC + -(C j / unitC) * orbit a b p j =
          (A j - C j * orbit a b p j) / unitC := by ring
      rw [h12]
      exact div_pos (by linarith) h9
    · exact gainProd_pos h1 j h5

lemma gainUp_prod_sound : ∀ {N G : ℕ}, gainProd gainUp 1 A C x N = some G →
    |∏ j ∈ range N, gainFactor a b p j| * unitG ≤ G
  | 0, G, h => by
    rw [gainProd, Option.some.injEq] at h
    simp [← h]
  | N + 1, G, h => by
    simp only [gainProd, Option.bind_eq_some_iff] at h
    obtain ⟨G', h1, y, h2, h3⟩ := h
    split_ifs at h3 with h4
    rw [Option.some.injEq] at h3
    have h5 := gainUp_prod_sound h1
    have h6 := gainUp_sound h4 (enclose_sound ha hb hp h2)
    rw [← gainFactor_eq ha hb] at h6
    have hG := unitG_pos
    rw [prod_range_succ, abs_mul, ← h3]
    have h7 := div_le_natDiv_add_one (G' * gainUp (A N) (C N) y) unitG
    push_cast at h7 ⊢
    refine le_trans ?_ h7
    rw [le_div_iff₀ hG]
    calc _ = (|∏ j ∈ range N, gainFactor a b p j| * unitG) * (|gainFactor a b p N| * unitG) := by
          ring
      _ ≤ G' * gainUp (A N) (C N) y := by gcongr

lemma gainLow_prod_sound : ∀ {N G : ℕ}, gainProd gainLow 0 A C x N = some G →
    (G : ℝ) ≤ |∏ j ∈ range N, gainFactor a b p j| * unitG
  | 0, G, h => by
    rw [gainProd, Option.some.injEq] at h
    simp [← h]
  | N + 1, G, h => by
    simp only [gainProd, Option.bind_eq_some_iff] at h
    obtain ⟨G', h1, y, h2, h3⟩ := h
    split_ifs at h3 with h4
    rw [Option.some.injEq] at h3
    have h5 := gainLow_prod_sound h1
    have h6 := gainLow_sound h4 (enclose_sound ha hb hp h2)
    rw [← gainFactor_eq ha hb] at h6
    have hG := unitG_pos
    rw [prod_range_succ, abs_mul, ← h3]
    have h7 := natDiv_le_div (G' * gainLow (A N) (C N) y) unitG
    push_cast at h7 ⊢
    rw [add_zero]
    refine h7.trans ?_
    rw [div_le_iff₀ hG]
    calc _ ≤ (|∏ j ∈ range N, gainFactor a b p j| * unitG) * (|gainFactor a b p N| * unitG) := by
          gcongr
      _ = _ := by ring

/-- The gain of the composite of `N` steps is the product of the factors. -/
lemma logGain_orbit {g : ℕ → ℕ → ℕ × ℕ → ℕ} {r N G : ℕ} (hp0 : 0 < p)
    (h : gainProd g r A C x N = some G) :
    logGain (fun q => orbit a b q N) p = ∏ j ∈ range N, gainFactor a b p j := by
  have h1 := gainProd_pos ha hb hp h
  have h2 := logGain_composite a b (p := p) 0 N hp0
    (fun j hj => by rw [Nat.zero_add]; exact (h1 j (Finset.mem_range.1 hj)).ne')
  have h3 : compositeFrom a b 0 N = fun q => orbit a b q N := by
    ext q
    simp [compositeFrom]
  rw [h3] at h2
  simpa [gainFactor, orbit] using h2

end Sound

/-- The bisection: the gain is at most `T` on every piece of `[lo, hi]`, with at most `d`
halvings. -/
def coverOk (A C : ℕ → ℕ) (N T : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => (gainProd gainUp 1 A C (lo, hi) N).any (· ≤ T)
  | d + 1, lo, hi => (gainProd gainUp 1 A C (lo, hi) N).any (· ≤ T) ||
      (coverOk A C N T d lo ((lo + hi) / 2) && coverOk A C N T d ((lo + hi) / 2) hi)

lemma coverOk_sound {A C : ℕ → ℕ} {a b : ℕ → ℝ} (ha : ∀ k, a k = A k / unitC)
    (hb : ∀ k, b k = -(C k / unitC)) {N T : ℕ} : ∀ {d lo hi : ℕ}, coverOk A C N T d lo hi = true →
    ∀ {p : ℝ}, 0 < p → InBox (lo, hi) p → |logGain (fun q => orbit a b q N) p| * unitG ≤ T := by
  have key : ∀ {lo hi : ℕ}, (gainProd gainUp 1 A C (lo, hi) N).any (· ≤ T) = true →
      ∀ {p : ℝ}, 0 < p → InBox (lo, hi) p → |logGain (fun q => orbit a b q N) p| * unitG ≤ T := by
    intro lo hi h p hp0 hp
    rw [Option.any_eq_true] at h
    obtain ⟨G, h1, h2⟩ := h
    rw [logGain_orbit ha hb hp hp0 h1]
    exact (gainUp_prod_sound ha hb hp h1).trans (by exact_mod_cast of_decide_eq_true h2)
  intro d
  induction d with
  | zero => exact fun h => key h
  | succ d ih =>
    intro lo hi h p hp0 hp
    rw [coverOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact key h hp0 hp
    · rcases le_total (p * unitP) (((lo + hi) / 2 : ℕ) : ℝ) with h3 | h3
      · exact ih h1 hp0 ⟨hp.1, h3⟩
      · exact ih h2 hp0 ⟨h3, hp.2⟩

/-! ### The ten steps -/

/-- The coefficients `a_k` of the schedule; from `k = 9` on this is the classical `3/2`. -/
noncomputable def cansA : ℕ → ℝ
  | 0 => 5.182503604966906
  | 1 => 2.586120737395915
  | 2 => 2.567364126726186
  | 3 => 2.520560084348265
  | 4 => 2.410759275435182
  | 5 => 2.1883348130094173
  | 6 => 1.8595760874873613
  | 7 => 1.589020160467417
  | 8 => 1.5051653981684994
  | _ => 1.5

/-- The coefficients `b_k` of the schedule; from `k = 9` on this is the classical `-1/2`. -/
noncomputable def cansB : ℕ → ℝ
  | 0 => -5.178098480082684
  | 1 => -0.6479542005271643
  | 2 => -0.6454968804392178
  | 3 => -0.6393528082067044
  | 4 => -0.6248683598710716
  | 5 => -0.5952022073798908
  | 6 => -0.5504490972723968
  | 7 => -0.5126569802066718
  | 8 => -0.5007377068751799
  | _ => -0.5

/-- `a_k` in units of `10^-16`. -/
def cansNA : ℕ → ℕ
  | 0 => 51825036049669060
  | 1 => 25861207373959150
  | 2 => 25673641267261860
  | 3 => 25205600843482650
  | 4 => 24107592754351820
  | 5 => 21883348130094173
  | 6 => 18595760874873613
  | 7 => 15890201604674170
  | 8 => 15051653981684994
  | _ => 15000000000000000

/-- `-b_k` in units of `10^-16`. -/
def cansNC : ℕ → ℕ
  | 0 => 51780984800826840
  | 1 => 6479542005271643
  | 2 => 6454968804392178
  | 3 => 6393528082067044
  | 4 => 6248683598710716
  | 5 => 5952022073798908
  | 6 => 5504490972723968
  | 7 => 5126569802066718
  | 8 => 5007377068751799
  | _ => 5000000000000000

lemma cansA_eq (k : ℕ) : cansA k = cansNA k / unitC := by
  rcases lt_or_ge k 9 with h | h
  · interval_cases k <;> norm_num [cansA, cansNA, unitC]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    norm_num [cansA, cansNA, unitC]

lemma cansB_eq (k : ℕ) : cansB k = -(cansNC k / unitC) := by
  rcases lt_or_ge k 9 with h | h
  · interval_cases k <;> norm_num [cansB, cansNC, unitC]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    norm_num [cansB, cansNC, unitC]

lemma cover_cans :
    coverOk cansNA cansNC 10 172500000 24 (10 ^ 14) (10 ^ 22 / 101 + 1) = true := by
  decide +kernel

/-! ### Tolerances -/

/-- For every start in the interval `x` the value `y` after `N` steps has `|log y| ≤ s/t`: a check
of `e⁻¹ ≤ y ≤ e` with `e = 1 + s/t + (s/t)²/2`, which is at most `exp(s/t)`. -/
def withinTol (A C : ℕ → ℕ) (N s t : ℕ) (x : ℕ × ℕ) : Bool :=
  (enclose A C x N).any fun y =>
    decide (0 < y.1 ∧ unitP * (2 * t ^ 2) ≤ y.1 * (2 * t ^ 2 + 2 * t * s + s ^ 2) ∧
      y.2 * (2 * t ^ 2) ≤ unitP * (2 * t ^ 2 + 2 * t * s + s ^ 2))

/-- For every start in the interval `x` the value `y` after `N` steps has `|log y| > s/t`: a check
of `0 < y < 1 - s/t`. -/
def beyondTol (A C : ℕ → ℕ) (N s t : ℕ) (x : ℕ × ℕ) : Bool :=
  (enclose A C x N).any fun y => decide (0 < y.1 ∧ y.2 * t + unitP * s < unitP * t)

section Tolerance

variable {A C : ℕ → ℕ} {a b : ℕ → ℝ} (ha : ∀ k, a k = A k / unitC)
  (hb : ∀ k, b k = -(C k / unitC)) {x : ℕ × ℕ} {p : ℝ} (hp : InBox x p) {N s t : ℕ}
  (ht : 0 < t)
include ha hb hp ht

lemma withinTol_sound (h : withinTol A C N s t x = true) :
    |Real.log (orbit a b p N)| ≤ s / t := by
  rw [withinTol, Option.any_eq_true] at h
  obtain ⟨y, h1, h2⟩ := h
  obtain ⟨h3, h4, h5⟩ := of_decide_eq_true h2
  obtain ⟨h6, h7⟩ := enclose_sound ha hb hp h1
  set q := orbit a b p N
  have hE := unitP_pos
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have hs' : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h3' : (0 : ℝ) < y.1 := Nat.cast_pos.2 h3
  set e : ℝ := 2 * t ^ 2 + 2 * t * s + s ^ 2
  have he : e / (2 * t ^ 2) ≤ Real.exp (s / t) := by
    have h0 : (0 : ℝ) ≤ s / t := by positivity
    refine le_trans (le_of_eq ?_) (Real.quadratic_le_exp_of_nonneg h0)
    simp only [e]; field_simp
  have h4' : (unitP : ℝ) * (2 * t ^ 2) ≤ y.1 * e := by simp only [e]; exact_mod_cast h4
  have h5' : (y.2 : ℝ) * (2 * t ^ 2) ≤ unitP * e := by simp only [e]; exact_mod_cast h5
  have he0 : 0 < e := by positivity
  have hq : 0 < q := pos_of_mul_pos_left (h3'.trans_le h6) hE.le
  have h8 : 2 * (t : ℝ) ^ 2 ≤ q * e := by
    have := h4'.trans (mul_le_mul_of_nonneg_right h6 he0.le)
    nlinarith
  have h9 : q * (2 * t ^ 2) ≤ e := by
    have := (mul_le_mul_of_nonneg_right h7 (by positivity)).trans h5'
    nlinarith
  rw [abs_le]
  constructor
  · rw [neg_le, ← Real.log_inv]
    refine (Real.log_le_iff_le_exp (inv_pos.2 hq)).2 (le_trans ?_ he)
    rw [inv_eq_one_div, div_le_div_iff₀ hq (by positivity)]
    linarith
  · refine (Real.log_le_iff_le_exp hq).2 (le_trans ?_ he)
    rw [le_div_iff₀ (by positivity)]
    exact h9

lemma beyondTol_sound (h : beyondTol A C N s t x = true) :
    (s : ℝ) / t < |Real.log (orbit a b p N)| := by
  rw [beyondTol, Option.any_eq_true] at h
  obtain ⟨y, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := of_decide_eq_true h2
  obtain ⟨h6, h7⟩ := enclose_sound ha hb hp h1
  set q := orbit a b p N
  have hE := unitP_pos
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have h3' : (0 : ℝ) < y.1 := Nat.cast_pos.2 h3
  have h4' : (y.2 : ℝ) * t + unitP * s < unitP * t := by exact_mod_cast h4
  have hq : 0 < q := pos_of_mul_pos_left (h3'.trans_le h6) hE.le
  have h8 : q * t + s < t := by
    have := mul_le_mul_of_nonneg_right h7 ht'.le
    nlinarith
  have h9 : (s : ℝ) / t < 1 - q := by
    rw [div_lt_iff₀ ht']; linarith
  have h10 := Real.log_le_sub_one_of_pos hq
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

end Tolerance

/-- The point `1/(1.01 κ)` lies in the interval of its first twenty digits. -/
lemma inBox_inv (κ : ℕ) :
    InBox (10 ^ 22 / (101 * κ), 10 ^ 22 / (101 * κ) + 1) (1 / (1.01 * κ)) := by
  have h : 1 / (1.01 * (κ : ℝ)) * unitP = ((10 ^ 22 : ℕ) : ℝ) / ((101 * κ : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos κ with rfl | hκ
    · simp
    · have : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
      rw [unitP]; push_cast; field_simp; norm_num
  constructor
  · rw [h]; exact natDiv_le_div _ _
  · rw [h]; push_cast; exact_mod_cast div_le_natDiv_add_one (10 ^ 22) (101 * κ)

/-- The points of `[1/(1.01 κ), 1/1.01]`. -/
lemma inBox_Icc (κ : ℕ) {p : ℝ} (hp : p ∈ Icc (1 / (1.01 * (κ : ℝ))) (1 / 1.01)) :
    InBox (10 ^ 22 / (101 * κ), 10 ^ 22 / 101 + 1) p := by
  have h1 := inBox_inv κ
  have h2 := inBox_inv 1
  simp only [mul_one, Nat.cast_one] at h2
  exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right hp.1 unitP_pos.le),
    (mul_le_mul_of_nonneg_right hp.2 unitP_pos.le).trans h2.2⟩

/-! ### The statements -/

/-- Section 3.3: `P = I` is a fixed point of the last of the ten steps and of no other. -/
theorem cans_fixed_point {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {k : ℕ}
    (hk : k < 10) : step (cansA k) (cansB k) (1 : Matrix n n ℝ) = 1 ↔ k = 9 := by
  rw [step_one_iff]
  interval_cases k <;> norm_num [cansA, cansB]

/-- Section 3.3: `a_k + b_k = 1` holds approximately at the second-to-last step, and at none of the
earlier ones. -/
theorem cans_near_fixed_point : |cansA 8 + cansB 8 - 1| < 0.005 ∧
    ∀ k < 8, 0.07 < |cansA k + cansB k - 1| := by
  constructor
  · norm_num [cansA, cansB, abs_lt]
  · intro k hk
    interval_cases k <;> norm_num [cansA, cansB, lt_abs]

lemma prod_cansA : |∏ j ∈ Finset.range 10, cansA j ^ 2 - 9317915.91880| < 0.00001 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, cansA]
  norm_num [abs_lt]

/-- Section 3.3: the slope of the composite of the ten steps at the origin is
`∏ a_k² = 9 317 915.9`. -/
theorem cans_slope :
    deriv (fun p => orbit cansA cansB p 10) 0 = ∏ j ∈ Finset.range 10, cansA j ^ 2 ∧
      |deriv (fun p => orbit cansA cansB p 10) 0 - 9317915.9| < 0.05 := by
  rw [deriv_orbit_zero]
  refine ⟨rfl, ?_⟩
  have h := abs_lt.1 prod_cansA
  norm_num at h
  rw [abs_lt]
  constructor <;> norm_num <;> linarith

/-- Section 3.3: at `p₀ = 1/F'(0)` the composite returns `F = 0.6357`. The root `√F` is off by
`20.3 %`. -/
theorem cans_at_inverse_slope :
    |orbit cansA cansB (1 / ∏ j ∈ Finset.range 10, cansA j ^ 2) 10 - 0.6357| < 0.00005 ∧
      |1 - √(orbit cansA cansB (1 / ∏ j ∈ Finset.range 10, cansA j ^ 2) 10) - 0.203| < 0.0005 := by
  have h := abs_lt.1 prod_cansA
  set c := ∏ j ∈ Finset.range 10, cansA j ^ 2
  have hc : 0 < c := by norm_num at h; linarith
  have hp : InBox (10732013550000, 10732013570000) (1 / c) := by
    norm_num at h
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ hc]; norm_num [unitP]; linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ hc]; norm_num [unitP]; linarith
  have h1 : (enclose cansNA cansNC (10732013550000, 10732013570000) 10).any
      (fun y => decide (63565 * 10 ^ 15 < y.1 ∧ y.2 < 63575 * 10 ^ 15)) = true := by
    decide +kernel
  rw [Option.any_eq_true] at h1
  obtain ⟨y, h2, h3⟩ := h1
  obtain ⟨h4, h5⟩ := of_decide_eq_true h3
  obtain ⟨h6, h7⟩ := enclose_sound cansA_eq cansB_eq hp h2
  have h4' : (63565000000000000000 : ℝ) < y.1 := by exact_mod_cast h4
  have h5' : (y.2 : ℝ) < 63575000000000000000 := by exact_mod_cast h5
  set q := orbit cansA cansB (1 / c) 10
  norm_num [unitP] at h6 h7
  have h8 : 0.63565 < q := by norm_num; linarith
  have h9 : q < 0.63575 := by norm_num; linarith
  refine ⟨by rw [abs_lt]; constructor <;> norm_num at h8 h9 ⊢ <;> linarith, ?_⟩
  have h10 : 0.797 < √q := Real.lt_sqrt_of_sq_lt (by norm_num at h8 ⊢; linarith)
  have h11 : √q < 0.7974 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num at h9 ⊢; linarith)
  rw [abs_lt]
  constructor <;> norm_num at h10 h11 ⊢ <;> linarith

/-- Equation (9): over `p₀ ∈ [10^-6, 1/1.01]` the largest `|d log F / d log p|` of the ten steps is
`0.172` to three digits: it is between `0.1715` and `0.1725`. So the composite contracts small
perturbations of `log p₀` by a factor between `5.79` and `5.84`. -/
theorem cans_gain :
    (∀ p ∈ Icc (10 ^ (-6 : ℤ) : ℝ) (1 / 1.01),
      |logGain (fun q => orbit cansA cansB q 10) p| ≤ 0.1725) ∧
    ∃ p ∈ Icc (10 ^ (-6 : ℤ) : ℝ) (1 / 1.01),
      0.1715 ≤ |logGain (fun q => orbit cansA cansB q 10) p| := by
  constructor
  · intro p hp
    have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp.1
    have h1 : InBox (10 ^ 14, 10 ^ 22 / 101 + 1) p := by
      refine ⟨?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right hp.1 unitP_pos.le
        refine le_trans (le_of_eq ?_) this
        norm_num [unitP]
      · have h2 := (inBox_inv 1).2
        simp only [mul_one, Nat.cast_one] at h2
        exact (mul_le_mul_of_nonneg_right hp.2 unitP_pos.le).trans h2
    have h3 := coverOk_sound cansA_eq cansB_eq cover_cans hp0 h1
    norm_num [unitG] at h3 ⊢
    linarith
  · refine ⟨0.9900742574, ⟨by norm_num, by norm_num⟩, ?_⟩
    have h1 : InBox (99007425740000000000, 99007425740000000000) 0.9900742574 := by
      constructor <;> norm_num [unitP]
    have h2 : (gainProd gainLow 0 cansNA cansNC (99007425740000000000, 99007425740000000000)
        10).any (fun G => decide (171500000 ≤ G)) = true := by decide +kernel
    rw [Option.any_eq_true] at h2
    obtain ⟨G, h3, h4⟩ := h2
    rw [logGain_orbit cansA_eq cansB_eq h1 (by norm_num) h3]
    have h5 := gainLow_prod_sound cansA_eq cansB_eq h1 h3
    have h6 : (171500000 : ℝ) ≤ G := by exact_mod_cast of_decide_eq_true h4
    norm_num [unitG] at h5 ⊢
    linarith

/-- The largest `|log F(p)|` on `[1/(1.01 κ), 1/1.01]`, with `F` the composite of `N` steps of the
schedule. By Theorem 2.1 this is the backward error of the exact iteration, for the normaliser
`L = 1.01 λ_max(S)` and the worst spectrum in that interval. -/
noncomputable def scheduleFloor (N : ℕ) (κ : ℝ) : ℝ :=
  sSup ((fun p => |Real.log (orbit cansA cansB p N)|) '' Icc (1 / (1.01 * κ)) (1 / 1.01))

lemma floor_bounds {N s t s' t' : ℕ} (ht : 0 < t) (ht' : 0 < t') {κ : ℝ} (h1 : 100 ≤ κ)
    (h2 : κ ≤ 10 ^ 6)
    (h3 : withinTol cansNA cansNC N s t (10 ^ 22 / (101 * 10 ^ 6), 10 ^ 22 / 101 + 1) = true)
    (h4 : beyondTol cansNA cansNC N s' t' (8475759521981135429, 8475759521981135429) = true) :
    (s' : ℝ) / t' < scheduleFloor N κ ∧ scheduleFloor N κ ≤ s / t := by
  have h5 : ∀ y ∈ (fun p => |Real.log (orbit cansA cansB p N)|) ''
      Icc (1 / (1.01 * κ)) (1 / 1.01), y ≤ s / t := by
    rintro _ ⟨p, hp, rfl⟩
    refine withinTol_sound cansA_eq cansB_eq (inBox_Icc (10 ^ 6) ⟨le_trans ?_ hp.1, hp.2⟩) ht h3
    push_cast
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h6 : InBox (8475759521981135429, 8475759521981135429) 0.08475759521981135429 := by
    constructor <;> norm_num [unitP]
  have h7 := beyondTol_sound cansA_eq cansB_eq h6 ht' h4
  have h8 : (0.08475759521981135429 : ℝ) ∈ Icc (1 / (1.01 * κ)) (1 / 1.01) := by
    refine ⟨?_, by norm_num⟩
    calc 1 / (1.01 * κ) ≤ 1 / (1.01 * 100) := by gcongr
      _ ≤ _ := by norm_num
  exact ⟨h7.trans_le (le_csSup ⟨_, h5⟩ ⟨_, h8, rfl⟩), csSup_le ⟨_, _, h8, rfl⟩ h5⟩

/-- Sections 3.1 and 3.2: for every condition number from `100` to `10^6` the ten steps bottom out
at `5.89e-5` in exact arithmetic, and one more classical step brings this to `2.6e-9`. -/
theorem cans_floor {κ : ℝ} (h1 : 100 ≤ κ) (h2 : κ ≤ 10 ^ 6) :
    |scheduleFloor 10 κ - 5.89e-5| < 5e-8 ∧ |scheduleFloor 11 κ - 2.6e-9| < 1e-11 := by
  obtain ⟨a1, a2⟩ := floor_bounds (N := 10) (s := 58945) (t := 10 ^ 9) (s' := 58935) (t' := 10 ^ 9)
    (by norm_num) (by norm_num) h1 h2 (by decide +kernel) (by decide +kernel)
  obtain ⟨b1, b2⟩ := floor_bounds (N := 11) (s := 2606) (t := 10 ^ 12) (s' := 2605)
    (t' := 10 ^ 12) (by norm_num) (by norm_num) h1 h2 (by decide +kernel) (by decide +kernel)
  norm_num at a1 a2 b1 b2
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num <;> linarith

/-- Sections 3.1 and 3.2, the first row of the tables: for `S = I` the ten steps leave `3.39e-5`,
and one more classical step `8.61e-10`. -/
theorem cans_floor_identity :
    |(|Real.log (orbit cansA cansB (1 / 1.01) 10)|) - 3.39e-5| < 5e-8 ∧
      |(|Real.log (orbit cansA cansB (1 / 1.01) 11)|) - 8.61e-10| < 5e-13 := by
  have h := inBox_inv 1
  simp only [mul_one, Nat.cast_one] at h
  have a1 := beyondTol_sound cansA_eq cansB_eq h (N := 10) (s := 33885) (t := 10 ^ 9)
    (by norm_num) (by decide +kernel)
  have a2 := withinTol_sound cansA_eq cansB_eq h (N := 10) (s := 33888) (t := 10 ^ 9)
    (by norm_num) (by decide +kernel)
  have b1 := beyondTol_sound cansA_eq cansB_eq h (N := 11) (s := 8612) (t := 10 ^ 13)
    (by norm_num) (by decide +kernel)
  have b2 := withinTol_sound cansA_eq cansB_eq h (N := 11) (s := 8613) (t := 10 ^ 13)
    (by norm_num) (by decide +kernel)
  norm_num at a1 a2 b1 b2
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num <;> linarith

/-! ### The schedule on matrices -/

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- Section 3.1: the floor read as a certificate. Let `S` be positive definite, with the eigenvalues
of `S/L` between `1/(1.01 · 10^6)` and `1/1.01`. Then the matrix `W` returned by the ten steps in
exact arithmetic is positive definite, its backward error `d_T(S, W^{-2})` is at most `5.895e-5`,
and its forward error `d_T(W, S^{-1/2})` at most half of that. -/
theorem cans_backward_error {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosDef) {L : ℝ} (hL : 0 < L)
    (h : spectrum ℝ (L⁻¹ • S) ⊆ Icc (1 / (1.01 * 10 ^ 6)) (1 / 1.01)) :
    (iterW S L cansA cansB 10).PosDef ∧
      thompson S (iterW S L cansA cansB 10 ^ 2)⁻¹ ≤ 5.895e-5 ∧
      thompson (iterW S L cansA cansB 10) (CFC.sqrt S)⁻¹ ≤ 5.895e-5 / 2 := by
  have hbox : ∀ p ∈ spectrum ℝ (L⁻¹ • S),
      InBox (10 ^ 22 / (101 * 10 ^ 6), 10 ^ 22 / 101 + 1) p := fun p hp =>
    inBox_Icc (10 ^ 6) (by have := h hp; norm_num at this ⊢; exact this)
  have hsome : (gainProd gainUp 1 cansNA cansNC (10 ^ 22 / (101 * 10 ^ 6), 10 ^ 22 / 101 + 1)
      10).isSome = true := by decide +kernel
  obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 hsome
  have hW : (iterW S L cansA cansB 10).PosDef := by
    refine posDef_iterW S hL _ _ _ fun j hj => ?_
    rw [iterQ, posDef_smul_one_add (isHermitian_iterP hS.isHermitian _ _ _ _),
      spectrum_iterP hS.isHermitian]
    rintro _ ⟨p, hp, rfl⟩
    exact gainProd_pos cansA_eq cansB_eq (hbox p hp) hG j hj
  have hlog : ‖CFC.log (iterP S L cansA cansB 10)‖ ≤ 5.895e-5 := by
    refine norm_cfc_le (by norm_num) fun x hx => ?_
    rw [spectrum_iterP hS.isHermitian] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have h1 := withinTol_sound cansA_eq cansB_eq (hbox p hp) (N := 10) (s := 5895) (t := 10 ^ 8)
      (by norm_num) (by decide +kernel)
    refine h1.trans (by norm_num)
  obtain ⟨h1, h2⟩ := thompson_coupled hS hL cansA cansB 10 hW
  refine ⟨hW, h1.le.trans hlog, h2.le.trans ?_⟩
  linarith

/-! ### Reach at a tolerance -/

/-- The condition numbers `κ` for which a scheme `F` meets the tolerance `|log F(p)| ≤ 2ε` on all of
`[1/(1.01 κ), 1/1.01]`. -/
def reachSet (F : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {κ : ℝ | ∀ p ∈ Set.Icc (1 / (1.01 * κ)) (1 / 1.01), |Real.log (F p)| ≤ 2 * ε}

/-- Equation (10), `κ_max(ε) = sup {κ : sup |log F(p)| ≤ 2ε over p ∈ [1/(1.01 κ), 1/1.01]}`. -/
noncomputable def reach (F : ℝ → ℝ) (ε : ℝ) : ℝ := sSup (reachSet F ε)

/-- The composite of `n` classical Newton-Schulz steps. -/
noncomputable def classical (n : ℕ) (p : ℝ) : ℝ := orbit (fun _ => 3 / 2) (fun _ => -1 / 2) p n

section Reach

variable {F : ℝ → ℝ} {ε κ₀ : ℝ}

lemma half_mem_reach (F : ℝ → ℝ) (ε : ℝ) : (1 / 2 : ℝ) ∈ reachSet F ε := by
  intro p hp
  have := hp.1.trans hp.2
  norm_num at this

/-- A start at which the tolerance is missed bounds the reach. -/
lemma le_of_missed (h1 : 1 ≤ κ₀) (h : 2 * ε < |Real.log (F (1 / (1.01 * κ₀)))|) :
    κ₀ ∈ upperBounds (reachSet F ε) := by
  intro κ hκ
  by_contra! h2
  refine absurd (hκ (1 / (1.01 * κ₀)) ⟨?_, ?_⟩) (not_le.2 h)
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma reach_le (h1 : 1 ≤ κ₀) (h : 2 * ε < |Real.log (F (1 / (1.01 * κ₀)))|) : reach F ε ≤ κ₀ :=
  csSup_le ⟨_, half_mem_reach F ε⟩ (le_of_missed h1 h)

lemma classical_succ (n : ℕ) (p : ℝ) : classical (n + 1) p =
    classical n p * ((3 - classical n p) / 2) ^ 2 := by
  rw [classical, orbit, ← classical, scalarStep]; ring

/-- The classical composites increase with the number of steps, towards `1`. -/
lemma classical_bounds {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (n : ℕ) :
    0 < classical n p ∧ classical n p ≤ 1 ∧ classical n p ≤ classical (n + 1) p ∧
      classical n p ≤ (9 / 4) ^ n * p := by
  have key : ∀ q : ℝ, 0 < q → q ≤ 1 → q ≤ q * ((3 - q) / 2) ^ 2 ∧ q * ((3 - q) / 2) ^ 2 ≤ 1 ∧
      q * ((3 - q) / 2) ^ 2 ≤ 9 / 4 * q := by
    intro q hq hq1
    have e : 0 ≤ (1 - q) ^ 2 * (4 - q) := mul_nonneg (sq_nonneg _) (by linarith)
    refine ⟨?_, by nlinarith, ?_⟩
    · exact le_mul_of_one_le_right hq.le (one_le_pow₀ (by linarith))
    · nlinarith [mul_nonneg hq.le (mul_nonneg hq.le (by linarith : 0 ≤ 6 - q))]
  induction n with
  | zero =>
    have := key p h0 h1
    rw [classical_succ]
    exact ⟨h0, h1, this.1, by simp [classical, orbit]⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have h2 : 0 < classical (n + 1) p := i1.trans_le i3
    have h3 := key _ i1 i2
    rw [← classical_succ] at h3
    have h4 := key _ h2 h3.2.1
    refine ⟨h2, h3.2.1, by rw [classical_succ (n + 1)]; exact h4.1, h3.2.2.trans ?_⟩
    rw [pow_succ]
    linarith

lemma abs_log_classical {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) {n k : ℕ} (h : n ≤ k) :
    |Real.log (classical k p)| ≤ |Real.log (classical n p)| := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine le_trans ?_ ih
    obtain ⟨i1, i2, i3, -⟩ := classical_bounds h0 h1 k
    obtain ⟨j1, j2, -, -⟩ := classical_bounds h0 h1 (k + 1)
    rw [abs_of_nonpos (Real.log_nonpos j1.le j2), abs_of_nonpos (Real.log_nonpos i1.le i2)]
    exact neg_le_neg (Real.log_le_log i1 i3)

lemma bddAbove_reach_classical (hε : 0 ≤ ε) (n : ℕ) : BddAbove (reachSet (classical n) ε) := by
  have h1 : (1 : ℝ) ≤ (9 / 4) ^ n * Real.exp (2 * ε + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (Real.one_le_exp (by linarith))
  set κ₀ := (9 / 4 : ℝ) ^ n * Real.exp (2 * ε + 1) with hκ
  refine ⟨κ₀, le_of_missed h1 ?_⟩
  have h2 : 0 < 1 / (1.01 * κ₀) := by positivity
  have h3 : 1 / (1.01 * κ₀) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  obtain ⟨i1, i2, -, i4⟩ := classical_bounds h2 h3 n
  have h4 : (9 / 4 : ℝ) ^ n * (1 / (1.01 * κ₀)) ≤ Real.exp (-(2 * ε + 1)) := by
    rw [hκ, Real.exp_neg, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
    have h5 : 0 < Real.exp (2 * ε + 1) := Real.exp_pos _
    have h6 : 0 < (9 / 4 : ℝ) ^ n := by positivity
    calc (9 / 4 : ℝ) ^ n ≤ 1.01 * (9 / 4) ^ n := by linarith
      _ = _ := by field_simp
  have h5 := Real.log_le_log i1 (i4.trans h4)
  rw [Real.log_exp] at h5
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- The reach of `n` classical steps increases with `n`. -/
lemma reach_classical_mono (hε : 0 ≤ ε) {n k : ℕ} (h : n ≤ k) :
    reach (classical n) ε ≤ reach (classical k) ε := by
  refine csSup_le ⟨_, half_mem_reach _ ε⟩ fun κ hκ => ?_
  have hb := bddAbove_reach_classical hε k
  rcases le_or_gt κ 0 with h0 | h0
  · exact h0.trans ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_csSup hb (half_mem_reach _ ε)))
  · refine le_csSup hb fun p hp => ?_
    have h1 : 0 < p := lt_of_lt_of_le (by positivity) hp.1
    exact (abs_log_classical h1 (hp.2.trans (by norm_num)) h).trans (hκ p hp)

/-- The comparison of two schemes, reduced to four checks: `N` classical steps miss the tolerance
for the condition number `κ₁`, the ten steps meet it up to `κ₂ > κ₁` and miss it for `κ₃`, and
`N + 1` classical steps meet it up to `κ₃`. -/
lemma reach_compare {N s t κ₁ κ₂ κ₃ : ℕ} (ht : 0 < t) (hε : 2 * ε = s / t) (h0 : 0 < κ₁)
    (h12 : κ₁ < κ₂) (h03 : 0 < κ₃)
    (c1 : beyondTol (fun _ => 15 * 10 ^ 15) (fun _ => 5 * 10 ^ 15) N s t
      (10 ^ 22 / (101 * κ₁), 10 ^ 22 / (101 * κ₁) + 1) = true)
    (c2 : withinTol cansNA cansNC 10 s t (10 ^ 22 / (101 * κ₂), 10 ^ 22 / 101 + 1) = true)
    (c3 : beyondTol cansNA cansNC 10 s t
      (10 ^ 22 / (101 * κ₃), 10 ^ 22 / (101 * κ₃) + 1) = true)
    (c4 : withinTol (fun _ => 15 * 10 ^ 15) (fun _ => 5 * 10 ^ 15) (N + 1) s t
      (10 ^ 22 / (101 * κ₃), 10 ^ 22 / 101 + 1) = true) (n : ℕ) :
    reach (fun p => orbit cansA cansB p 10) ε ≤ reach (classical n) ε ↔ N + 1 ≤ n := by
  have e1 : ∀ k : ℕ, (fun _ : ℕ => (3 / 2 : ℝ)) k =
      ((fun _ => 15 * 10 ^ 15 : ℕ → ℕ) k : ℕ) / unitC := fun k => by norm_num [unitC]
  have e2 : ∀ k : ℕ, (fun _ : ℕ => (-1 / 2 : ℝ)) k =
      -(((fun _ => 5 * 10 ^ 15 : ℕ → ℕ) k : ℕ) / unitC) := fun k => by norm_num [unitC]
  have hε0 : 0 ≤ ε := by
    have : (0 : ℝ) ≤ s / t := by positivity
    linarith
  have d1 := beyondTol_sound e1 e2 (inBox_inv κ₁) ht c1
  have d3 := beyondTol_sound cansA_eq cansB_eq (inBox_inv κ₃) ht c3
  rw [← hε] at d1 d3
  have h1 : (1 : ℝ) ≤ κ₁ := by exact_mod_cast h0
  have h3 : (1 : ℝ) ≤ κ₃ := by exact_mod_cast h03
  -- the reach of `N` classical steps, of the schedule, and of `N + 1` classical steps
  have r1 : reach (classical N) ε ≤ κ₁ := reach_le h1 d1
  have r2 : (κ₂ : ℝ) ≤ reach (fun p => orbit cansA cansB p 10) ε := by
    refine le_csSup ⟨κ₃, le_of_missed (F := fun p => orbit cansA cansB p 10) h3 d3⟩ fun p hp => ?_
    rw [hε]
    exact withinTol_sound cansA_eq cansB_eq (inBox_Icc κ₂ hp) ht c2
  have r3 : reach (fun p => orbit cansA cansB p 10) ε ≤ κ₃ := reach_le h3 d3
  have r4 : (κ₃ : ℝ) ≤ reach (classical (N + 1)) ε := by
    refine le_csSup (bddAbove_reach_classical hε0 _) fun p hp => ?_
    rw [hε]
    exact withinTol_sound e1 e2 (inBox_Icc κ₃ hp) ht c4
  constructor
  · intro h
    by_contra! hn
    have h4 := reach_classical_mono hε0 (Nat.lt_succ_iff.1 hn)
    have h5 : (κ₁ : ℝ) < κ₂ := Nat.cast_lt.2 h12
    linarith
  · exact fun h => (r3.trans r4).trans (reach_classical_mono hε0 h)

end Reach

/-- Section 3.3, after equation (10): at the tolerances `10^-2`, `10^-3`, `10^-4` and `5e-5` the ten
steps are worth `21` classical steps, that is, `21` is the least number of classical steps with at
least the same reach. -/
theorem cans_worth_21 {ε : ℝ} (hε : ε ∈ ({1e-2, 1e-3, 1e-4, 5e-5} : Set ℝ)) (n : ℕ) :
    reach (fun p => orbit cansA cansB p 10) ε ≤ reach (classical n) ε ↔ 21 ≤ n := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hε
  rcases hε with rfl | rfl | rfl | rfl
  · exact reach_compare (N := 20) (s := 2) (t := 100) (κ₁ := 2500000) (κ₂ := 2520000)
      (κ₃ := 3000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) n
  · exact reach_compare (N := 20) (s := 2) (t := 1000) (κ₁ := 1600000) (κ₂ := 1700000)
      (κ₃ := 2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) n
  · exact reach_compare (N := 20) (s := 2) (t := 10000) (κ₁ := 1100000) (κ₂ := 1400000)
      (κ₃ := 1600000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) n
  · exact reach_compare (N := 20) (s := 1) (t := 10000) (κ₁ := 1000000) (κ₂ := 1300000)
      (κ₃ := 1500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) n

/-- Section 3.3, after equation (10): at the tolerance `10^-1` the ten steps are worth `20`
classical steps. -/
theorem cans_worth_20 (n : ℕ) :
    reach (fun p => orbit cansA cansB p 10) 1e-1 ≤ reach (classical n) 1e-1 ↔ 20 ≤ n :=
  reach_compare (N := 19) (s := 2) (t := 10) (κ₁ := 3000000) (κ₂ := 4000000)
    (κ₃ := 5900000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) n

end ReadingTheResidual
