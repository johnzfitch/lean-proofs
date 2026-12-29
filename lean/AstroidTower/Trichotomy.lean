/-
"The Astroid Tower", Theorem 6.2 (Cesàro trichotomy): a curve parametrized by arc length with the
natural equation `ρ² = as² + bs + c` is an arc of an epicycloid (`-1 < a < 0`), a cycloid
(`a = -1`), a hypocycloid (`a < -1`), the involute of a circle (`a = 0 ≠ b`), a pseudo-cycloid
(`a > 0`, `b² ≠ 4ac`) or a logarithmic spiral (`a > 0`, `b² = 4ac`), and all these cases occur. The
last sentence of the theorem, on the rolling circle of complex radius, is in `ComplexRolling.lean`.

For each curve the arc length is inverted explicitly, with `arccos`, a square root, a logarithm,
`arcosh` or `arsinh`. The rest is the congruence theorem of `Cesaro.lean`.

For `a < 0` and `b² > 4ac` the intrinsic curve is an ellipse. When `a < 0`, the condition `b² > 4ac`
holds as soon as there is a curve with this natural equation. See `IntrinsicConic.lean`.
-/
import AstroidTower.Cesaro
import AstroidTower.IntrinsicConic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace AstroidTower

open Complex Filter Topology Set
open scoped Real

/-- The conclusion for one of the named curves `m`: some arc of `m` has the natural equation on `J`,
and every curve with this natural equation on `J` is an arc of `m`. -/
def Classified (m : ℝ → ℂ) (J : Set ℝ) (a b c : ℝ) : Prop :=
  (∃ θ : ℝ → ℝ, NaturalArc (fun s => m (θ s)) J a b c) ∧
    ∀ γ, NaturalArc γ J a b c → IsArcOf γ J m

lemma pos_right {x y : ℝ} (hx : 0 ≤ x) (h : 0 < x * y) : 0 < y := by
  by_contra hy
  exact absurd (mul_nonpos_of_nonneg_of_nonpos hx (not_lt.1 hy)) (not_le.2 h)

/-- A shifted coordinate without zero on an interval has a constant sign there. -/
lemma sign_const {J : Set ℝ} (hJc : J.OrdConnected) {h : ℝ} (h0 : ∀ s ∈ J, s + h ≠ 0) :
    ∃ δ : ℝ, δ ^ 2 = 1 ∧ ∀ s ∈ J, 0 < δ * (s + h) := by
  by_cases hp : ∀ s ∈ J, 0 < s + h
  · exact ⟨1, by norm_num, fun s hs => by rw [one_mul]; exact hp s hs⟩
  · push Not at hp
    obtain ⟨s₁, h1, h2⟩ := hp
    refine ⟨-1, by norm_num, fun s hs => ?_⟩
    by_contra h3
    have h4 : -h ∈ J := hJc.out h1 hs ⟨by linarith, by linarith⟩
    exact h0 _ h4 (by ring)

/-! ### The six cases -/

lemma rolling_case {R r a b c : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected) (hR : R ≠ 0)
    (hr : r ≠ 0) (hRr : R - r ≠ 0) (h2 : R - 2 * r ≠ 0) (ha : a = -(R / (R - 2 * r)) ^ 2)
    (hD : c - b ^ 2 / (4 * a) = (4 * r * (R - r) / (R - 2 * r)) ^ 2)
    (hq : ∀ s ∈ J, 0 < a * s ^ 2 + b * s + c) : Classified (rolling R r) J a b c := by
  have ha0 : a ≠ 0 := by rw [ha]; exact neg_ne_zero.2 (pow_ne_zero 2 (div_ne_zero hR h2))
  set C := 4 * r * (R - r) / R with hC
  have hC0 : C ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr) hRr) hR
  set x : ℝ → ℝ := fun s => (s + b / (2 * a)) / C with hx
  have hqx : ∀ s, a * s ^ 2 + b * s + c =
      (4 * r * (R - r) / (R - 2 * r)) ^ 2 * (1 - x s ^ 2) := by
    intro s
    rw [complete_square ha0, hD, hx]
    simp only
    generalize s + b / (2 * a) = t
    rw [ha, hC]; field_simp; ring
  have hx1 : ∀ s ∈ J, x s ^ 2 < 1 := by
    intro s hs
    have h3 := hq s hs
    rw [hqx] at h3
    have := pos_right (sq_nonneg _) h3
    linarith
  set θ : ℝ → ℝ := fun s => 2 * r / R * Real.arccos (x s) with hθ
  have hσ : ∀ s, -2 * (R - r) * Real.sin (R / (2 * r) * θ s) =
      -2 * (R - r) * √(1 - x s ^ 2) := by
    intro s
    rw [hθ]; simp only
    rw [← mul_assoc, show R / (2 * r) * (2 * r / R) = 1 by field_simp, one_mul, Real.sin_arccos]
  have hsq : ∀ s ∈ J, 0 < √(1 - x s ^ 2) := fun s hs => Real.sqrt_pos.2 (by linarith [hx1 s hs])
  have hp : 1 - R / (2 * r) ≠ 0 := by
    rw [show 1 - R / (2 * r) = -(R - 2 * r) / (2 * r) by field_simp; ring]
    exact div_ne_zero (neg_ne_zero.2 h2) (mul_ne_zero two_ne_zero hr)
  have h := naturalArc_of (θ := θ) (ε := 1) (a := a) (b := b) (c := c) hJ (rolling_linearAngle hr)
    (by fun_prop) hp (by norm_num) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · exact ⟨⟨θ, h.1⟩, fun γ hγ => h.2 γ hγ hJc⟩
  · rw [hσ]; exact mul_ne_zero (mul_ne_zero (by norm_num) hRr) (hsq s hs).ne'
  · rw [hσ]
    obtain ⟨h3, h4⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (hx1 s hs))
    have h5 : HasDerivAt x (1 / C) s := ((hasDerivAt_id s).add_const _).div_const C
    refine (((Real.hasDerivAt_arccos h3.ne' h4.ne).comp s h5).const_mul (2 * r / R)).congr_deriv ?_
    have := (hsq s hs).ne'
    rw [hC]; field_simp; norm_num
  · rw [hσ, hqx, div_pow, mul_pow, Real.sq_sqrt (by linarith [hx1 s hs])]
    rw [show 1 - R / (2 * r) = -(R - 2 * r) / (2 * r) by field_simp; ring]
    field_simp; ring

lemma cycloid_case {r b c : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected) (hr : 0 < r)
    (hD : c + b ^ 2 / 4 = 16 * r ^ 2) (hq : ∀ s ∈ J, 0 < -1 * s ^ 2 + b * s + c) :
    Classified (cycloid r) J (-1) b c := by
  set x : ℝ → ℝ := fun s => (b / 2 - s) / (4 * r) with hx
  have hqx : ∀ s, -1 * s ^ 2 + b * s + c = 16 * r ^ 2 * (1 - x s ^ 2) := by
    intro s
    rw [hx]; simp only
    field_simp; linarith
  have hx1 : ∀ s ∈ J, x s ^ 2 < 1 := by
    intro s hs
    have h3 := hq s hs
    rw [hqx] at h3
    have := pos_right (by positivity) h3
    linarith
  set θ : ℝ → ℝ := fun s => 2 * Real.arccos (x s) with hθ
  have hσ : ∀ s, 2 * r * Real.sin (θ s / 2) = 2 * r * √(1 - x s ^ 2) := by
    intro s
    rw [hθ]; simp only
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos]
  have hsq : ∀ s ∈ J, 0 < √(1 - x s ^ 2) := fun s hs => Real.sqrt_pos.2 (by linarith [hx1 s hs])
  have h := naturalArc_of (θ := θ) (ε := 1) (a := -1) (b := b) (c := c) hJ (cycloid_linearAngle r)
    (by fun_prop) (by norm_num) (by norm_num) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · exact ⟨⟨θ, h.1⟩, fun γ hγ => h.2 γ hγ hJc⟩
  · rw [hσ]; have := hsq s hs; positivity
  · rw [hσ]
    obtain ⟨h3, h4⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (hx1 s hs))
    have h5 : HasDerivAt x (-1 / (4 * r)) s := ((hasDerivAt_id s).const_sub _).div_const _
    refine (((Real.hasDerivAt_arccos h3.ne' h4.ne).comp s h5).const_mul 2).congr_deriv ?_
    have := (hsq s hs).ne'
    field_simp; norm_num
  · rw [hσ, hqx, div_pow, mul_pow, Real.sq_sqrt (by linarith [hx1 s hs])]
    ring

lemma involute_case {b c : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected) (hb : b ≠ 0)
    (hq : ∀ s ∈ J, 0 < 0 * s ^ 2 + b * s + c) :
    Classified (circleInvolute (|b| / 2)) J 0 b c := by
  have hb' : 0 < |b| := abs_pos.2 hb
  set θ : ℝ → ℝ := fun s => 2 * √(b * s + c) / |b| with hθ
  have hq' : ∀ s ∈ J, 0 < b * s + c := fun s hs => by have := hq s hs; linarith
  have hσ : ∀ s, |b| / 2 * θ s = √(b * s + c) := fun s => by
    rw [hθ]; simp only
    field_simp
  have h := naturalArc_of (θ := θ) (ε := b / |b|) (a := 0) (b := b) (c := c) hJ
    (circleInvolute_linearAngle (|b| / 2)) (by fun_prop) one_ne_zero
    (by rw [div_pow, sq_abs]; exact div_self (pow_ne_zero 2 hb))
    (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · exact ⟨⟨θ, h.1⟩, fun γ hγ => h.2 γ hγ hJc⟩
  · rw [hσ]; exact (Real.sqrt_pos.2 (hq' s hs)).ne'
  · rw [hσ]
    have h5 : HasDerivAt (fun s => b * s + c) b s := by
      simpa using ((hasDerivAt_id s).const_mul b).add_const c
    refine (((h5.sqrt (hq' s hs).ne').const_mul 2).div_const |b|).congr_deriv ?_
    have := (Real.sqrt_pos.2 (hq' s hs)).ne'
    field_simp
  · rw [hσ, div_one, Real.sq_sqrt (hq' s hs).le]; ring

lemma logSpiral_case {A b c : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected) (hA : 0 < A)
    (hD : c - b ^ 2 / (4 * A ^ 2) = 0) (hq : ∀ s ∈ J, 0 < A ^ 2 * s ^ 2 + b * s + c) :
    Classified (logSpiral A) J (A ^ 2) b c := by
  have hqt : ∀ s, A ^ 2 * s ^ 2 + b * s + c = A ^ 2 * (s + b / (2 * A ^ 2)) ^ 2 := fun s => by
    rw [complete_square (pow_ne_zero 2 hA.ne'), hD, add_zero]
  obtain ⟨δ, hδ, hpos⟩ := sign_const hJc (h := b / (2 * A ^ 2)) fun s hs h => by
    have := hq s hs
    rw [hqt, h] at this; norm_num at this
  have hs1 : 0 < √(A ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  set y : ℝ → ℝ := fun s => A / √(A ^ 2 + 1) * (δ * (s + b / (2 * A ^ 2))) with hy
  have hy0 : ∀ s ∈ J, 0 < y s := fun s hs => mul_pos (by positivity) (hpos s hs)
  set θ : ℝ → ℝ := fun s => Real.log (y s) / A with hθ
  have hσ : ∀ s ∈ J, √(A ^ 2 + 1) * Real.exp (A * θ s) = A * (δ * (s + b / (2 * A ^ 2))) := by
    intro s hs
    rw [hθ]; simp only
    rw [mul_div_cancel₀ _ hA.ne', Real.exp_log (hy0 s hs), hy]
    field_simp
  have h := naturalArc_of (θ := θ) (ε := δ) (a := A ^ 2) (b := b) (c := c) hJ
    (logSpiral_linearAngle A) (by fun_prop) one_ne_zero hδ
    (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · exact ⟨⟨θ, h.1⟩, fun γ hγ => h.2 γ hγ hJc⟩
  · positivity
  · rw [hσ s hs]
    have h5 : HasDerivAt y (A / √(A ^ 2 + 1) * (δ * 1)) s :=
      ((((hasDerivAt_id s).add_const _).const_mul δ)).const_mul _
    refine ((h5.log (hy0 s hs).ne').div_const A).congr_deriv ?_
    have h6 := (hpos s hs).ne'
    rw [hy]; simp only
    generalize δ * (s + b / (2 * A ^ 2)) = t at *
    field_simp
  · rw [hσ s hs, hqt, div_one, mul_pow, mul_pow, hδ, one_mul]

lemma pseudoCycloid₁_case {α β b c : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hα : 0 < α) (hβ : 0 < β)
    (hD : c - b ^ 2 / (4 * (α / β) ^ 2) = -((α ^ 2 + β ^ 2) / β) ^ 2)
    (hq : ∀ s ∈ J, 0 < (α / β) ^ 2 * s ^ 2 + b * s + c) :
    Classified (pseudoCycloid₁ α β) J ((α / β) ^ 2) b c := by
  have ha0 : (α / β) ^ 2 ≠ 0 := by positivity
  set h₀ := b / (2 * (α / β) ^ 2) with hh
  have hN : 0 < α ^ 2 + β ^ 2 := by positivity
  have hqt : ∀ s, (α / β) ^ 2 * s ^ 2 + b * s + c =
      ((α ^ 2 + β ^ 2) / β) ^ 2 * ((α / (α ^ 2 + β ^ 2) * (s + h₀)) ^ 2 - 1) := fun s => by
    rw [complete_square ha0, hD, ← hh]; field_simp; ring
  obtain ⟨δ, hδ, hpos⟩ := sign_const hJc (h := h₀) fun s hs h => by
    have := hq s hs
    rw [hqt, h, mul_zero] at this
    have h3 : 0 < ((α ^ 2 + β ^ 2) / β) ^ 2 := by positivity
    nlinarith
  set y : ℝ → ℝ := fun s => α / (α ^ 2 + β ^ 2) * (δ * (s + h₀)) with hy
  have hy2 : ∀ s, y s ^ 2 = (α / (α ^ 2 + β ^ 2) * (s + h₀)) ^ 2 := fun s => by
    rw [hy]; simp only; rw [mul_pow, mul_pow δ, hδ]; ring
  have hy1 : ∀ s ∈ J, 1 < y s := by
    intro s hs
    have h1 : 0 < y s := mul_pos (by positivity) (hpos s hs)
    have h2 := hq s hs
    rw [hqt, ← hy2] at h2
    have h3 := pos_right (by positivity) h2
    nlinarith
  set θ : ℝ → ℝ := fun s => Real.arcosh (y s) / α with hθ
  have hσ : ∀ s ∈ J, (α ^ 2 + β ^ 2) * Real.sinh (α * θ s) =
      (α ^ 2 + β ^ 2) * √(y s ^ 2 - 1) := by
    intro s hs
    rw [hθ]; simp only
    rw [mul_div_cancel₀ _ hα.ne', Real.sinh_arcosh (hy1 s hs).le]
  have hsq : ∀ s ∈ J, 0 < √(y s ^ 2 - 1) := fun s hs =>
    Real.sqrt_pos.2 (by nlinarith [hy1 s hs])
  have h := naturalArc_of (θ := θ) (ε := δ) (a := (α / β) ^ 2) (b := b) (c := c) hJ
    (pseudoCycloid₁_linearAngle α β) (by fun_prop) (neg_ne_zero.2 hβ.ne') hδ
    (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · exact ⟨⟨θ, h.1⟩, fun γ hγ => h.2 γ hγ hJc⟩
  · rw [hσ s hs]; exact (mul_pos hN (hsq s hs)).ne'
  · rw [hσ s hs]
    have h5 : HasDerivAt y (α / (α ^ 2 + β ^ 2) * (δ * 1)) s :=
      ((((hasDerivAt_id s).add_const _).const_mul δ)).const_mul _
    refine (((Real.hasDerivAt_arcosh (hy1 s hs)).comp s h5).div_const α).congr_deriv ?_
    have h6 := (hsq s hs).ne'
    generalize √(y s ^ 2 - 1) = w at *
    field_simp
  · rw [hσ s hs, hqt, ← hy2, div_pow, mul_pow, Real.sq_sqrt (by nlinarith [hy1 s hs])]
    ring

lemma pseudoCycloid₂_case {α β b c : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hα : 0 < α) (hβ : 0 < β)
    (hD : c - b ^ 2 / (4 * (α / β) ^ 2) = ((α ^ 2 + β ^ 2) / β) ^ 2) :
    Classified (pseudoCycloid₂ α β) J ((α / β) ^ 2) b c := by
  have ha0 : (α / β) ^ 2 ≠ 0 := by positivity
  set h₀ := b / (2 * (α / β) ^ 2) with hh
  have hN : 0 < α ^ 2 + β ^ 2 := by positivity
  set y : ℝ → ℝ := fun s => α / (α ^ 2 + β ^ 2) * (s + h₀) with hy
  have hqt : ∀ s, (α / β) ^ 2 * s ^ 2 + b * s + c =
      ((α ^ 2 + β ^ 2) / β) ^ 2 * (1 + y s ^ 2) := fun s => by
    rw [complete_square ha0, hD, ← hh, hy]; simp only; field_simp; ring
  set θ : ℝ → ℝ := fun s => Real.arsinh (y s) / α with hθ
  have hσ : ∀ s, (α ^ 2 + β ^ 2) * Real.cosh (α * θ s) =
      (α ^ 2 + β ^ 2) * √(1 + y s ^ 2) := by
    intro s
    rw [hθ]; simp only
    rw [mul_div_cancel₀ _ hα.ne', Real.cosh_arsinh]
  have hsq : ∀ s, 0 < √(1 + y s ^ 2) := fun s => Real.sqrt_pos.2 (by positivity)
  have h := naturalArc_of (θ := θ) (ε := 1) (a := (α / β) ^ 2) (b := b) (c := c) hJ
    (pseudoCycloid₂_linearAngle α β) (by fun_prop) (neg_ne_zero.2 hβ.ne') (by norm_num)
    (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · exact ⟨⟨θ, h.1⟩, fun γ hγ => h.2 γ hγ hJc⟩
  · rw [hσ s]; exact (mul_pos hN (hsq s)).ne'
  · rw [hσ s]
    have h5 : HasDerivAt y (α / (α ^ 2 + β ^ 2) * 1) s :=
      ((hasDerivAt_id s).add_const _).const_mul _
    refine ((h5.arsinh).div_const α).congr_deriv ?_
    have h6 := (hsq s).ne'
    rw [smul_eq_mul]
    generalize √(1 + y s ^ 2) = w at *
    field_simp
  · rw [hσ s, hqt, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring

/-! ### The theorem -/

/-- For `a < 0`, `a ≠ -1` and `D > 0` the radii of the two circles. -/
lemma exists_radii {a D : ℝ} (ha : a < 0) (ha1 : a ≠ -1) (hD : 0 < D) : ∃ R r : ℝ, 0 < R ∧ r ≠ 0 ∧
    R - r ≠ 0 ∧ 0 < R - 2 * r ∧ a = -(R / (R - 2 * r)) ^ 2 ∧
      D = (4 * r * (R - r) / (R - 2 * r)) ^ 2 ∧ (-1 < a → r < 0) ∧ (a < -1 → 0 < r) := by
  set A := √(-a) with hA
  have hA0 : 0 < A := Real.sqrt_pos.2 (by linarith)
  have hA2 : A ^ 2 = -a := Real.sq_sqrt (by linarith)
  have hAd : A ^ 2 - 1 ≠ 0 := fun h => ha1 (by linarith)
  have hAd' : 0 < |A ^ 2 - 1| := abs_pos.2 hAd
  set R := √D * A / |A ^ 2 - 1| with hR
  have hR0 : 0 < R := div_pos (mul_pos (Real.sqrt_pos.2 hD) hA0) hAd'
  have hA1 : A - 1 ≠ 0 := fun h => hAd (by nlinarith)
  have e1 : R - 2 * (R * (A - 1) / (2 * A)) = R / A := by field_simp; ring
  have e2 : R - R * (A - 1) / (2 * A) = R * (A + 1) / (2 * A) := by field_simp; ring
  refine ⟨R, R * (A - 1) / (2 * A), hR0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero hR0.ne' hA1) (by positivity)
  · rw [e2]; positivity
  · rw [e1]; positivity
  · rw [e1, show R / (R / A) = A by field_simp, hA2, neg_neg]
  · rw [e1, e2]
    have h1 : 4 * (R * (A - 1) / (2 * A)) * (R * (A + 1) / (2 * A)) / (R / A) =
        R * (A ^ 2 - 1) / A := by field_simp; ring
    rw [h1, hR, div_pow, mul_pow, div_pow, mul_pow, sq_abs, Real.sq_sqrt hD.le]
    field_simp
  · intro h
    have : A < 1 := by nlinarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hR0 (by linarith)) (by positivity)
  · intro h
    have : 1 < A := by nlinarith
    have : 0 < A - 1 := by linarith
    positivity

/-- **Theorem 6.2** (Cesàro trichotomy). Let `J` be a nonempty open interval on which
`ρ² = as² + bs + c` is positive. A curve parametrized by arc length `s ∈ J` with this natural
equation exists in each of the following cases, and every such curve is an arc of
* an epicycloid if `-1 < a < 0`, a cycloid if `a = -1`, a hypocycloid if `a < -1`; in these cases
  `b² > 4ac`, so that the intrinsic curve is an ellipse,
* the involute of a circle if `a = 0` and `b ≠ 0`,
* a pseudo-cycloid if `a > 0` and `b² ≠ 4ac`, with a cusp for `b² > 4ac` and without for
  `b² < 4ac`,
* a logarithmic spiral if `a > 0` and `b² = 4ac`.
The radii `R` of the fixed and `r` of the rolling circle satisfy `a = -(R/(R ± 2r))²`. The two kinds
of pseudo-cycloids are the paper's para- and hyperzykloiden. -/
theorem cesaro_trichotomy {a b c : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hne : J.Nonempty) (hq : ∀ s ∈ J, 0 < a * s ^ 2 + b * s + c) :
    (a < 0 → 4 * a * c < b ^ 2) ∧
    (-1 < a → a < 0 → ∃ R r : ℝ, 0 < R ∧ 0 < r ∧ a = -(R / (R + 2 * r)) ^ 2 ∧
      Classified (rolling R (-r)) J a b c) ∧
    (a = -1 → ∃ r : ℝ, 0 < r ∧ Classified (cycloid r) J a b c) ∧
    (a < -1 → ∃ R r : ℝ, 0 < r ∧ 2 * r < R ∧ a = -(R / (R - 2 * r)) ^ 2 ∧
      Classified (rolling R r) J a b c) ∧
    (a = 0 → b ≠ 0 → ∃ k : ℝ, 0 < k ∧ Classified (circleInvolute k) J a b c) ∧
    (0 < a → 4 * a * c < b ^ 2 → ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      Classified (pseudoCycloid₁ α β) J a b c) ∧
    (0 < a → b ^ 2 < 4 * a * c → ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      Classified (pseudoCycloid₂ α β) J a b c) ∧
    (0 < a → b ^ 2 = 4 * a * c → ∃ A : ℝ, 0 < A ∧ Classified (logSpiral A) J a b c) := by
  obtain ⟨s₀, h0⟩ := hne
  have hdisc : a < 0 → 4 * a * c < b ^ 2 := by
    intro ha
    have h1 := hq s₀ h0
    nlinarith [sq_nonneg (2 * a * s₀ + b)]
  have hDpos : a < 0 → 0 < c - b ^ 2 / (4 * a) := by
    intro ha
    have h1 := hdisc ha
    have : c - b ^ 2 / (4 * a) = (b ^ 2 - 4 * a * c) / (4 * -a) := by
      have := ha.ne; field_simp; ring
    rw [this]; exact div_pos (by linarith) (by linarith)
  refine ⟨hdisc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2
    obtain ⟨R, r, hR, hr, hRr, hR2, ha, hD, hs, -⟩ := exists_radii h2 h1.ne' (hDpos h2)
    have hr0 := hs h1
    refine ⟨R, -r, hR, by linarith, by rw [mul_neg, ← sub_eq_add_neg]; exact ha, ?_⟩
    rw [neg_neg]
    exact rolling_case hJ hJc hR.ne' hr hRr hR2.ne' ha hD hq
  · rintro rfl
    have h1 := hDpos (by norm_num)
    have h2 : c + b ^ 2 / 4 = c - b ^ 2 / (4 * -1) := by ring
    refine ⟨√(c + b ^ 2 / 4) / 4, ?_, ?_⟩
    · have : 0 < √(c + b ^ 2 / 4) := Real.sqrt_pos.2 (by rw [h2]; exact h1)
      positivity
    · refine cycloid_case hJ hJc ?_ ?_ hq
      · have : 0 < √(c + b ^ 2 / 4) := Real.sqrt_pos.2 (by rw [h2]; exact h1)
        positivity
      · rw [div_pow, Real.sq_sqrt (by rw [h2]; exact h1.le)]; ring
  · intro h1
    have h2 : a < 0 := by linarith
    obtain ⟨R, r, hR, hr, hRr, hR2, ha, hD, -, hs⟩ := exists_radii h2 h1.ne (hDpos h2)
    exact ⟨R, r, hs h1, by linarith, ha, rolling_case hJ hJc hR.ne' hr hRr hR2.ne' ha hD hq⟩
  · rintro rfl hb
    exact ⟨|b| / 2, by have := abs_pos.2 hb; positivity, involute_case hJ hJc hb hq⟩
  · intro ha h1
    have hD : 0 < (b ^ 2 - 4 * a * c) / (4 * a) := div_pos (by linarith) (by linarith)
    set d := √((b ^ 2 - 4 * a * c) / (4 * a)) with hd
    have hd0 : 0 < d := Real.sqrt_pos.2 hD
    have hsa : 0 < √a := Real.sqrt_pos.2 ha
    have hsa2 : √a ^ 2 = a := Real.sq_sqrt ha.le
    refine ⟨√a * (d / (1 + a)), d / (1 + a), by positivity, by positivity, ?_⟩
    have hdβ : 0 < d / (1 + a) := by positivity
    have e : (√a * (d / (1 + a)) / (d / (1 + a))) ^ 2 = a := by
      rw [mul_div_cancel_right₀ _ hdβ.ne', hsa2]
    have := pseudoCycloid₁_case (α := √a * (d / (1 + a))) (β := d / (1 + a)) (b := b) (c := c)
      hJ hJc (by positivity) hdβ ?_ (by rw [e]; exact hq)
    · rwa [e] at this
    · rw [e, mul_pow, hsa2]
      have h3 : (a * (d / (1 + a)) ^ 2 + (d / (1 + a)) ^ 2) / (d / (1 + a)) = d := by
        have : (1 : ℝ) + a ≠ 0 := by positivity
        field_simp; ring
      rw [h3, hd, Real.sq_sqrt hD.le]
      field_simp; ring
  · intro ha h1
    have hD : 0 < (4 * a * c - b ^ 2) / (4 * a) := div_pos (by linarith) (by linarith)
    set d := √((4 * a * c - b ^ 2) / (4 * a)) with hd
    have hd0 : 0 < d := Real.sqrt_pos.2 hD
    have hsa : 0 < √a := Real.sqrt_pos.2 ha
    have hsa2 : √a ^ 2 = a := Real.sq_sqrt ha.le
    refine ⟨√a * (d / (1 + a)), d / (1 + a), by positivity, by positivity, ?_⟩
    have hdβ : 0 < d / (1 + a) := by positivity
    have e : (√a * (d / (1 + a)) / (d / (1 + a))) ^ 2 = a := by
      rw [mul_div_cancel_right₀ _ hdβ.ne', hsa2]
    have := pseudoCycloid₂_case (α := √a * (d / (1 + a))) (β := d / (1 + a)) (b := b) (c := c)
      hJ hJc (by positivity) hdβ ?_
    · rwa [e] at this
    · rw [e, mul_pow, hsa2]
      have h3 : (a * (d / (1 + a)) ^ 2 + (d / (1 + a)) ^ 2) / (d / (1 + a)) = d := by
        have : (1 : ℝ) + a ≠ 0 := by positivity
        field_simp; ring
      rw [h3, hd, Real.sq_sqrt hD.le]
      field_simp
  · intro ha h1
    have hsa2 : √a ^ 2 = a := Real.sq_sqrt ha.le
    refine ⟨√a, Real.sqrt_pos.2 ha, ?_⟩
    have := logSpiral_case (A := √a) (b := b) (c := c) hJ hJc (Real.sqrt_pos.2 ha)
      (by rw [hsa2, h1]; field_simp; ring) (by rw [hsa2]; exact hq)
    rwa [hsa2] at this

/-- On a curve with a natural equation the right side is positive, as `cesaro_trichotomy` asks. -/
lemma NaturalArc.quad_pos {γ : ℝ → ℂ} {J : Set ℝ} {a b c : ℝ} (h : NaturalArc γ J a b c) :
    ∀ s ∈ J, 0 < a * s ^ 2 + b * s + c := fun s hs => by
  rw [← h.radius s hs]; exact pow_pos (h.pos s hs) 2

end AstroidTower
