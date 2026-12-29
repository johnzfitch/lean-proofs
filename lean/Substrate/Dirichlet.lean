/-
"The Substrate" (paper 06 of the shadow series), Section 7.1: "with Dirichlet conditions the ground
state would depend on the interval".

With the conditions `u(a) = u(b) = 0` in the place of the Neumann conditions the lowest eigenvalue
of `L_k` on `X = [a, b]` is `V_0 + π² / T²`, `T = log (b / a)`, with the eigenfunction
`y^{-(k-1)/2} sin(π log(y/a) / T)`. It changes with the interval, and a ground state on `X_B` has no
zero inside `X_B`. So its restriction to a proper part `X_A` does not satisfy the Dirichlet
conditions on `X_A`, and there is no statement like Theorem 5.1 (3) or Corollary 6.1.

The lower bound for the eigenvalues is the weighted Wirtinger inequality of `RecencyOperator`. If an
eigenfunction had a zero inside the interval, the same inequality on the two parts would give a
larger eigenvalue.
-/
import Substrate.Matryoshka
import RecencyOperator.Dirichlet

namespace Substrate

open RecencyOperator Real Set MeasureTheory

/-- `u ≠ 0` is an eigenfunction of `L_k u = -y^{2-k} (y^k u')'` on `X` with the Dirichlet conditions
`u(a) = u(b) = 0` and the eigenvalue `l`. As for the Neumann conditions, `u` is differentiable on
`X`, one-sided at the ends, and `y^k u'` is absolutely continuous. -/
def IsDirichletEigen (k : ℝ) (X : Interval) (l : ℝ) (u : ℝ → ℝ) : Prop :=
  (∃ u' : ℝ → ℝ, (∀ y ∈ Icc X.a X.b, HasDerivWithinAt u (u' y) (Icc X.a X.b) y) ∧
    AbsolutelyContinuousOnInterval (fun y => y ^ k * u' y) X.a X.b ∧
    ∀ᵐ y ∂volume.restrict (Ioc X.a X.b), recencyOp k u' y = l * u y) ∧
  u X.a = 0 ∧ u X.b = 0 ∧ ∃ y ∈ Icc X.a X.b, u y ≠ 0

/-- The number `V_0 + π² / T²`. -/
noncomputable def dirichletEig (k : ℝ) (X : Interval) : ℝ := V0 k + π ^ 2 / X.len ^ 2

/-- The function `y^{-(k-1)/2} sin(π log(y/a) / T)`. -/
noncomputable def dirichletMode (k : ℝ) (X : Interval) (y : ℝ) : ℝ :=
  y ^ (-((k - 1) / 2)) * sin (π / X.len * log (y / X.a))

section

variable {k l : ℝ} {X : Interval} {u : ℝ → ℝ}

lemma dirichletEig_lt {A B : Interval} (k : ℝ) (h : A < B) :
    dirichletEig k B < dirichletEig k A := by
  have h1 := Interval.len_lt_len h
  have h2 := A.len_pos
  rw [dirichletEig, dirichletEig]
  gcongr

/-- The inequality `(V_0 + π²/T²) ∫ u² y^{k-2} dy ≤ ∫ y^k u'² dy` if `u` vanishes at both ends. -/
lemma dirichlet_le (k : ℝ) (X : Interval) (hu : AbsolutelyContinuousOnInterval u X.a X.b)
    (hi : IntervalIntegrable (fun y => y ^ k * deriv u y ^ 2) volume X.a X.b) (h0 : u X.a = 0)
    (h1 : u X.b = 0) : dirichletEig k X * ∫ y in X.a..X.b, y ^ (k - 2) * u y ^ 2 ≤
      ∫ y in X.a..X.b, y ^ k * deriv u y ^ 2 := by
  have h := weighted_wirtinger (k := 2 - k) X.pos X.lt hu
    (by simpa only [sub_sub_cancel] using hi) h0 h1
  rw [lam_of_ne_zero _ _ one_ne_zero] at h
  simp only [sub_sub_cancel, neg_sub] at h
  refine le_of_eq_of_le ?_ h
  rw [dirichletEig, V0, Interval.len]
  push_cast
  ring

/-- The facts about an eigenfunction that the proofs use: it is absolutely continuous, `y^k u'²` is
integrable, and `∫ y^k u'² dy = l ∫ u² y^{k-2} dy`. -/
lemma IsDirichletEigen.energy (h : IsDirichletEigen k X l u) :
    ContinuousOn u (Icc X.a X.b) ∧ AbsolutelyContinuousOnInterval u X.a X.b ∧
      IntervalIntegrable (fun y => y ^ k * deriv u y ^ 2) volume X.a X.b ∧
      ∫ y in X.a..X.b, y ^ k * deriv u y ^ 2 = l * ∫ y in X.a..X.b, y ^ (k - 2) * u y ^ 2 := by
  obtain ⟨⟨u', hd, hac, he⟩, h0, h1, -⟩ := h
  have hpos : ∀ y ∈ Icc X.a X.b, 0 < y := fun y hy => X.pos.trans_le hy.1
  have hpow : ∀ r : ℝ, ContinuousOn (fun y : ℝ => y ^ r) (Icc X.a X.b) := fun r y hy =>
    (continuousAt_rpow_const y r (Or.inl (hpos y hy).ne')).continuousWithinAt
  have hcu : ContinuousOn u (Icc X.a X.b) := fun y hy => (hd y hy).continuousWithinAt
  have hc : ContinuousOn u' (Icc X.a X.b) := by
    have h2 : ContinuousOn (fun y => y ^ k * u' y) (Icc X.a X.b) := by
      simpa [uIcc_of_le X.lt.le] using hac.continuousOn
    refine ((hpow (-k)).mul h2).congr fun y hy => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← rpow_add (hpos y hy), neg_add_cancel, rpow_zero, one_mul]
  have hau := ac_of_hasDerivWithinAt X.lt.le hd hc
  have hde := ae_deriv_eq hd
  refine ⟨hcu, hau, ?_, ?_⟩
  · have h3 : IntervalIntegrable (fun y => y ^ k * u' y ^ 2) volume X.a X.b :=
      ((hpow k).mul (hc.pow 2)).intervalIntegrable_of_Icc X.lt.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le X.lt.le] at h3 ⊢
    exact h3.congr (hde.mono fun y hy => by simp only [hy])
  · have h3 := integral_mul_deriv X.lt.le hau hac
    rw [h0, h1, zero_mul, zero_mul, sub_zero, zero_sub] at h3
    rw [intervalIntegral.integral_of_le X.lt.le, intervalIntegral.integral_of_le X.lt.le,
      ← integral_const_mul]
    have h4 : ∫ y in Ioc X.a X.b, y ^ k * deriv u y ^ 2 =
        ∫ y in Ioc X.a X.b, deriv u y * (y ^ k * u' y) := integral_congr_ae (by
      filter_upwards [hde] with y hy
      rw [hy]; ring)
    rw [h4, ← neg_eq_iff_eq_neg.2 h3, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [he, ae_restrict_mem measurableSet_Ioc] with y h5 h6
    have hy := hpos y (Ioc_subset_Icc_self h6)
    rw [recencyOp] at h5
    have h7 : deriv (fun z => z ^ k * u' z) y = -(y ^ (k - 2) * (l * u y)) := by
      rw [← h5, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← rpow_add hy]
      simp
    rw [h7]; ring

lemma IsDirichletEigen.sq_pos (h : IsDirichletEigen k X l u) :
    0 < ∫ y in X.a..X.b, y ^ (k - 2) * u y ^ 2 := by
  obtain ⟨y, hy, hy0⟩ := h.2.2.2
  have hpos : ∀ y ∈ Icc X.a X.b, 0 < y := fun y hy => X.pos.trans_le hy.1
  refine intervalIntegral.integral_pos X.lt (ContinuousOn.mul (fun z hz =>
    (continuousAt_rpow_const z _ (Or.inl (hpos z hz).ne')).continuousWithinAt) (h.energy.1.pow 2))
    (fun z hz => mul_nonneg (rpow_nonneg (hpos z (Ioc_subset_Icc_self hz)).le _) (sq_nonneg _))
    ⟨y, hy, mul_pos (rpow_pos_of_pos (hpos y hy) _) (by positivity)⟩

/-- Every eigenvalue for the Dirichlet conditions is at least `V_0 + π² / T²`. -/
lemma IsDirichletEigen.le (h : IsDirichletEigen k X l u) : dirichletEig k X ≤ l := by
  obtain ⟨-, h1, h2, h3⟩ := h.energy
  have h4 := dirichlet_le k X h1 h2 h.2.1 h.2.2.1
  rw [h3] at h4
  exact le_of_mul_le_mul_right h4 h.sq_pos

/-- `y^{-(k-1)/2} sin(π log(y/a) / T)` is an eigenfunction for `V_0 + π² / T²`. -/
lemma isDirichletEigen_mode (k : ℝ) (X : Interval) :
    IsDirichletEigen k X (dirichletEig k X) (dirichletMode k X) := by
  have hT := X.len_pos
  have ha := X.pos
  set w := π / X.len with hw
  set r := (k - 1) / 2 with hr
  have hθ : ∀ y, 0 < y → HasDerivAt (fun y => w * log (y / X.a)) (w / y) y := fun y hy => by
    have h1 := ((hasDerivAt_log (div_pos hy ha).ne').comp y
      ((hasDerivAt_id y).div_const X.a)).const_mul w
    exact h1.congr_deriv (by field_simp)
  -- the derivative of the function, and the derivative of `y^k u'`
  let u' : ℝ → ℝ := fun y => y ^ (-r - 1) *
    (w * cos (w * log (y / X.a)) - r * sin (w * log (y / X.a)))
  have h1 : ∀ y, 0 < y → HasDerivAt (dirichletMode k X) (u' y) y := fun y hy => by
    refine ((hasDerivAt_rpow_const (p := -r) (Or.inl hy.ne')).mul (hθ y hy).sin).congr_deriv ?_
    simp only [u']
    rw [rpow_sub_one hy.ne']
    field_simp
    ring
  let g : ℝ → ℝ := fun y => y ^ r * (w * cos (w * log (y / X.a)) - r * sin (w * log (y / X.a)))
  have hg : ∀ y, 0 < y → y ^ k * u' y = g y := fun y hy => by
    simp only [u', g]
    rw [← mul_assoc, ← rpow_add hy]
    congr 2
    rw [hr]; ring
  have h2 : ∀ y, 0 < y → HasDerivAt g
      (-(y ^ (r - 1) * ((r ^ 2 + w ^ 2) * sin (w * log (y / X.a))))) y := fun y hy => by
    refine ((hasDerivAt_rpow_const (p := r) (Or.inl hy.ne')).mul
      (((hθ y hy).cos.const_mul w).sub ((hθ y hy).sin.const_mul r))).congr_deriv ?_
    rw [rpow_sub_one hy.ne', Pi.sub_apply]
    field_simp
    ring
  have hpos : ∀ y ∈ Icc X.a X.b, 0 < y := fun y hy => ha.trans_le hy.1
  have hpow : ∀ q : ℝ, ContinuousOn (fun y : ℝ => y ^ q) (Icc X.a X.b) := fun q y hy =>
    (continuousAt_rpow_const y q (Or.inl (hpos y hy).ne')).continuousWithinAt
  have hcθ : ContinuousOn (fun y => w * log (y / X.a)) (Icc X.a X.b) := fun y hy =>
    (hθ y (hpos y hy)).continuousAt.continuousWithinAt
  refine ⟨⟨u', fun y hy => (h1 y (hpos y hy)).hasDerivWithinAt, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h3 : AbsolutelyContinuousOnInterval g X.a X.b :=
      ac_of_hasDerivWithinAt X.lt.le (fun y hy => (h2 y (hpos y hy)).hasDerivWithinAt) (by fun_prop)
    refine h3.congr fun y hy => ?_
    rw [uIcc_of_le X.lt.le] at hy
    exact (hg y (hpos y hy)).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 := hpos y (Ioc_subset_Icc_self hy)
    have h3 : (fun z => z ^ k * u' z) =ᶠ[nhds y] g :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy0) hg
    rw [recencyOp, h3.deriv_eq, (h2 y hy0).deriv, dirichletMode, ← hr, ← hw, neg_mul_neg,
      ← mul_assoc, ← rpow_add hy0, show 2 - k + (r - 1) = -r by rw [hr]; ring, dirichletEig, V0]
    rw [hr, hw, div_pow, div_pow]
    ring
  · simp [dirichletMode, ha.ne']
  · have h3 : w * log (X.b / X.a) = π := div_mul_cancel₀ _ hT.ne'
    rw [dirichletMode, ← hw, h3, sin_pi, mul_zero]
  · obtain ⟨y, hy⟩ := exists_between X.lt
    refine ⟨y, Ioo_subset_Icc_self hy, ?_⟩
    have hy0 := ha.trans hy.1
    have h3 : 0 < log (y / X.a) := log_pos ((one_lt_div ha).2 hy.1)
    have h4 : log (y / X.a) < X.len :=
      log_lt_log (div_pos hy0 ha) (div_lt_div_of_pos_right hy.2 ha)
    refine mul_ne_zero (rpow_pos_of_pos hy0 _).ne' (sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
    · rw [← hw]; have := pi_pos; positivity
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hT]
      exact mul_lt_mul_of_pos_left h4 pi_pos

/-- **The lowest eigenvalue for the Dirichlet conditions.** On `X`, of length `T`, it is
`V_0 + π² / T²`, and `y^{-(k-1)/2} sin(π log(y/a) / T)` is an eigenfunction. On a proper part of an
interval it is strictly larger. -/
theorem dirichlet_lowest (k : ℝ) (X : Interval) :
    IsLeast {l | ∃ u, IsDirichletEigen k X l u} (V0 k + π ^ 2 / X.len ^ 2) ∧
      IsDirichletEigen k X (V0 k + π ^ 2 / X.len ^ 2)
        (fun y => y ^ (-((k - 1) / 2)) * sin (π / X.len * log (y / X.a))) ∧
      ∀ Y : Interval, X < Y → V0 k + π ^ 2 / Y.len ^ 2 < V0 k + π ^ 2 / X.len ^ 2 :=
  ⟨⟨⟨_, isDirichletEigen_mode k X⟩, fun _ ⟨_, h⟩ => h.le⟩, isDirichletEigen_mode k X,
    fun _ h => dirichletEig_lt k h⟩

/-- A ground state for the Dirichlet conditions has no zero inside the interval. -/
lemma IsDirichletEigen.ne_zero (h : IsDirichletEigen k X (dirichletEig k X) u) {c : ℝ}
    (hc : c ∈ Ioo X.a X.b) : u c ≠ 0 := by
  intro h0
  obtain ⟨hcu, h1, h2, h3⟩ := h.energy
  -- the two parts
  let L : Interval := ⟨X.a, c, X.pos, hc.1⟩
  let R : Interval := ⟨c, X.b, X.pos.trans hc.1, hc.2⟩
  have hL : L < X := lt_of_le_of_ne (Interval.le_iff.2 ⟨le_rfl, hc.2.le⟩) fun e =>
    hc.2.ne (congrArg Interval.b e)
  have hR : R < X := lt_of_le_of_ne (Interval.le_iff.2 ⟨hc.1.le, le_rfl⟩) fun e =>
    hc.1.ne' (congrArg Interval.a e)
  have sL : uIcc X.a c ⊆ uIcc X.a X.b := uIcc_subset_uIcc_left (by
    rw [uIcc_of_le X.lt.le]; exact Ioo_subset_Icc_self hc)
  have sR : uIcc c X.b ⊆ uIcc X.a X.b := uIcc_subset_uIcc_right (by
    rw [uIcc_of_le X.lt.le]; exact Ioo_subset_Icc_self hc)
  have eL := dirichlet_le k L (h1.mono sL) (h2.mono_set sL) h.2.1 h0
  have eR := dirichlet_le k R (h1.mono sR) (h2.mono_set sR) h0 h.2.2.1
  have hq : ContinuousOn (fun y : ℝ => y ^ (k - 2) * u y ^ 2) (Icc X.a X.b) :=
    ContinuousOn.mul (fun z hz => (continuousAt_rpow_const z _
      (Or.inl (X.pos.trans_le hz.1).ne')).continuousWithinAt) (hcu.pow 2)
  have hqi : IntervalIntegrable (fun y : ℝ => y ^ (k - 2) * u y ^ 2) volume X.a X.b :=
    hq.intervalIntegrable_of_Icc X.lt.le
  have h4 := intervalIntegral.integral_add_adjacent_intervals (h2.mono_set sL) (h2.mono_set sR)
  have h5 := intervalIntegral.integral_add_adjacent_intervals (hqi.mono_set sL) (hqi.mono_set sR)
  have h6 : ∀ {p q : ℝ}, X.a ≤ p → p ≤ q → 0 ≤ ∫ y in p..q, y ^ (k - 2) * u y ^ 2 :=
    fun hp hpq => intervalIntegral.integral_nonneg hpq fun y hy =>
      mul_nonneg (rpow_nonneg (X.pos.le.trans (hp.trans hy.1)) _) (sq_nonneg _)
  have h7 := h6 le_rfl hc.1.le
  have h8 := h6 hc.1.le hc.2.le
  have h9 := h.sq_pos
  have lL := dirichletEig_lt k hL
  have lR := dirichletEig_lt k hR
  rw [← h4, ← h5] at h3
  rw [← h5] at h9
  change dirichletEig k L * ∫ y in X.a..c, y ^ (k - 2) * u y ^ 2 ≤
    ∫ y in X.a..c, y ^ k * deriv u y ^ 2 at eL
  change dirichletEig k R * ∫ y in c..X.b, y ^ (k - 2) * u y ^ 2 ≤
    ∫ y in c..X.b, y ^ k * deriv u y ^ 2 at eR
  rcases h7.lt_or_eq with h10 | h10
  · nlinarith [mul_pos (sub_pos.2 lL) h10, mul_nonneg (sub_pos.2 lR).le h8]
  · rw [← h10, zero_add] at h9
    nlinarith [mul_pos (sub_pos.2 lR) h9, mul_nonneg (sub_pos.2 lL).le h7]

/-- **Section 7.1**: "with Dirichlet conditions the ground state would depend on the interval". Let
`X_A ⊂ X_B`, and let `u` be a ground state on `X_B` for the Dirichlet conditions. Then `u` has no
zero inside `X_B`. So its restriction to `X_A` does not vanish at both ends of `X_A`, and it is not
an eigenfunction there for any eigenvalue. -/
theorem dirichlet_not_coherent {A B : Interval} (h : A < B)
    (hu : IsDirichletEigen k B (V0 k + π ^ 2 / B.len ^ 2) u) :
    (∀ y ∈ Ioo B.a B.b, u y ≠ 0) ∧ ∀ l, ¬ IsDirichletEigen k A l u := by
  have h1 : ∀ y ∈ Ioo B.a B.b, u y ≠ 0 := fun y hy => IsDirichletEigen.ne_zero hu hy
  refine ⟨h1, fun l hA => ?_⟩
  have hle := Interval.le_iff.1 h.le
  have hlt : B.a < A.a ∨ A.b < B.b := by
    by_contra hcon
    push Not at hcon
    exact h.ne (Interval.ext (le_antisymm hcon.1 hle.1) (le_antisymm hle.2 hcon.2))
  rcases hlt with h2 | h2
  · exact h1 A.a ⟨h2, A.lt.trans_le hle.2⟩ hA.2.1
  · exact h1 A.b ⟨hle.1.trans_lt A.lt, h2⟩ hA.2.2.1

end

end Substrate
