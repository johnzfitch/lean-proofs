/-
"The Astroid Tower", Proposition 7.2: for the index `m = p/q` in lowest terms with odd `p` the
diagonal `x = y` is the only symmetry axis of the Lamé curve, apart from the line `m = 1` and the
hyperbola `m = -1`.

The paper quotes this from Loria. The proof here: the product of the reflection in another axis with
the reflection in the diagonal is a direct motion that preserves the curve. The points of the curve
that go to infinity have diagonal directions for `m > 0` and the directions of the axes of
coordinates for `m < 0`, so the motion is a translation in the direction `(1, -1)` or a rotation by
a multiple of a right angle. In the second case the curve has a centre of symmetry, which has to lie
on the diagonal. A translation is excluded because `|x|^m` tends to `0` for `m < 0`, and because
`(u + X)^m - X^m` is strictly monotone in `X` for `m > 0`, `m ≠ 1`. A centre is excluded by the
images of the points `(1, 0)` and `(x, x)` for `m > 0`, and of the origin and the asymptote `x = 1`
for `m < 0`.
-/
import AstroidTower.LameSymmetry
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace AstroidTower

open Complex Filter Topology

/-- The real curve `x^m + y^m = 1` of a rational index with the origin added for `m < 0`. The origin
is then a point of the algebraic curve: with `x^p = A^{-q}`, `y^p = (1 - A)^{-q}` it belongs to
`A = ∞`. -/
def lameReal (m : ℚ) : Set ℂ := realLame m 1 ∪ {z | m < 0 ∧ z = 0}

lemma swap_mem_real {m : ℚ} {z : ℂ} (hz : z ∈ lameReal m) : (⟨z.im, z.re⟩ : ℂ) ∈ lameReal m := by
  rcases hz with hz | ⟨h, rfl⟩
  · exact Or.inl (swap_mem hz)
  · exact Or.inr ⟨h, rfl⟩

/-! ### The values of `x^m` -/

lemma pos_value {m : ℚ} {x : ℝ} (hx : 0 < x) : (x ^ (m : ℝ)) ^ m.den = x ^ m.num := by
  have h1 : (m : ℝ) * m.den = m.num := by exact_mod_cast Rat.mul_den_eq_num m
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, h1, Real.rpow_intCast]

lemma abs_value {m : ℚ} {x A : ℝ} (hx : x ≠ 0) (h : A ^ m.den = x ^ m.num) :
    |A| = |x| ^ (m : ℝ) := by
  refine (pow_left_inj₀ (abs_nonneg A) (Real.rpow_nonneg (abs_nonneg x) _) m.den_ne_zero).1 ?_
  rw [pos_value (abs_pos.2 hx), ← abs_pow, h, abs_zpow]

lemma abs_value' {m : ℚ} (hm : 0 < m) {x A : ℝ} (h : A ^ m.den = x ^ m.num) :
    |A| = |x| ^ (m : ℝ) := by
  by_cases hx : x = 0
  · rw [hx, zero_zpow _ (Rat.num_ne_zero.2 hm.ne')] at h
    rw [hx, abs_zero, pow_eq_zero_iff m.den_ne_zero |>.1 h, abs_zero,
      Real.zero_rpow (by exact_mod_cast hm.ne')]
  · exact abs_value hx h

/-- For even `q` and odd `p` the curve lies in the first quadrant. -/
lemma nonneg_value {m : ℚ} (hp : Odd m.num) (hq : Even m.den) {x A : ℝ}
    (h : A ^ m.den = x ^ m.num) : 0 ≤ x := by
  by_contra hx
  have h1 := hp.zpow_neg (not_le.1 hx)
  rw [← h] at h1
  exact absurd (hq.pow_nonneg A) (not_le.2 h1)

/-- For odd `p` and `q` the value `A` of `x^m` has the sign of `x`. -/
lemma value_pos {m : ℚ} (hp : Odd m.num) (hq : Odd m.den) {x A : ℝ} (hx : x ≠ 0)
    (h : A ^ m.den = x ^ m.num) : 0 < A ↔ 0 < x := by
  constructor
  · intro hA
    by_contra h1
    have h2 := hp.zpow_neg (lt_of_le_of_ne (not_lt.1 h1) hx)
    rw [← h] at h2
    linarith [pow_pos hA m.den]
  · intro h1
    by_contra hA
    have h2 := zpow_pos h1 m.num
    rw [← h] at h2
    linarith [hq.pow_nonpos (not_lt.1 hA)]

/-- For odd `p` and `q` the point `(x, x)` with `x^m = 1/2` is the only one on the diagonal. -/
lemma diag_unique {m : ℚ} (hp : Odd m.num) (hq : Odd m.den) {x y : ℝ} (hx : 0 < x)
    (hxp : (1 / 2 : ℝ) ^ m.den = x ^ m.num) (hy : (⟨y, y⟩ : ℂ) ∈ realLame m 1) : y = x := by
  obtain ⟨h1, A, B, hA, hB, h⟩ := hy
  simp only at h1 hA hB
  have hm : m ≠ 0 := by rintro rfl; simp at hp
  have hAB : A = B := hq.strictMono_pow.injective (hA.trans hB.symm)
  have hA2 : A = 1 / 2 := by linarith
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_zpow _ (Rat.num_ne_zero.2 hm), hA2] at hA
    exact absurd hA (by positivity)
  have hy1 : 0 < y := (value_pos hp hq hy0 hA).1 (by rw [hA2]; norm_num)
  rw [hA2, hxp] at hA
  exact (zpow_left_inj₀ hy1.le hx.le (Rat.num_ne_zero.2 hm)).1 hA.symm

/-! ### Directions at infinity -/

lemma exists_large {m : ℚ} (hp : Odd m.num) (N : ℝ) : ∃ z ∈ lameReal m, N ≤ ‖z‖ := by
  have hm : m ≠ 0 := by rintro rfl; simp at hp
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  set x : ℝ := max N 2 with hx
  have hx2 : 2 ≤ x := le_max_right _ _
  have hx0 : 0 < x := by linarith
  have hne : x ^ (m : ℝ) ≠ 1 := fun h =>
    hm' ((Real.rpow_right_inj hx0 (by linarith)).1 (h.trans (Real.rpow_zero x).symm))
  have hC : 0 < |1 - x ^ (m : ℝ)| := abs_pos.2 (sub_ne_zero.2 hne.symm)
  set y : ℝ := |1 - x ^ (m : ℝ)| ^ (1 / m : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hC _
  have hyp : |1 - x ^ (m : ℝ)| ^ m.den = y ^ m.num := by
    rw [← pos_value hy0, hy, ← Real.rpow_mul hC.le, one_div_mul_cancel hm', Real.rpow_one]
  have hsol : ∃ y' : ℝ, y' ≠ 0 ∧ (1 - x ^ (m : ℝ)) ^ m.den = y' ^ m.num := by
    rcases le_or_gt 0 (1 - x ^ (m : ℝ)) with h | h
    · exact ⟨y, hy0.ne', by rw [← hyp, abs_of_nonneg h]⟩
    · rcases Nat.even_or_odd m.den with hq | hq
      · exact ⟨y, hy0.ne', by rw [← hyp, hq.pow_abs]⟩
      · refine ⟨-y, neg_ne_zero.2 hy0.ne', ?_⟩
        rw [hp.neg_zpow, ← hyp, abs_of_neg h, hq.neg_pow, neg_neg]
  obtain ⟨y', hy', h⟩ := hsol
  refine ⟨⟨x, y'⟩, Or.inl ⟨fun _ => ⟨hx0.ne', hy'⟩, _, _, pos_value hx0, h, by ring⟩, ?_⟩
  exact (le_max_left N 2).trans ((le_abs_self x).trans (Complex.abs_re_le_norm ⟨x, y'⟩))

/-- A limit `v` of the directions `z/|z|` of points of the curve that go to infinity is a diagonal
direction for `m > 0` and the direction of an axis of coordinates for `m < 0`. -/
lemma direction {m : ℚ} (hm : m ≠ 0) {F : Filter ℂ} [F.NeBot] (hF : ∀ᶠ z in F, z ∈ lameReal m)
    (hn : Tendsto (fun z : ℂ => ‖z‖) F atTop) {v : ℂ}
    (hv : Tendsto (fun z : ℂ => z / (‖z‖ : ℂ)) F (𝓝 v)) : v ^ 4 = if 0 < m then -1 else 1 := by
  have hv1 : ‖v‖ = 1 := by
    refine tendsto_nhds_unique hv.norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [hn.eventually_gt_atTop 0] with z hz
    rw [norm_div, Complex.norm_real, norm_norm, div_self hz.ne']
  have hsq : v.re ^ 2 + v.im ^ 2 = 1 := by
    have := Complex.sq_norm v
    rw [hv1, Complex.normSq_apply] at this; linarith
  have hre : Tendsto (fun z : ℂ => |z.re| / ‖z‖) F (𝓝 |v.re|) := by
    refine ((Complex.continuous_re.tendsto v).comp hv).abs.congr fun z => ?_
    rw [Function.comp_apply, Complex.div_ofReal_re, abs_div, abs_norm]
  have him : Tendsto (fun z : ℂ => |z.im| / ‖z‖) F (𝓝 |v.im|) := by
    refine ((Complex.continuous_im.tendsto v).comp hv).abs.congr fun z => ?_
    rw [Function.comp_apply, Complex.div_ofReal_im, abs_div, abs_norm]
  split_ifs with h0
  · have hm' : (0 : ℝ) < m := by exact_mod_cast h0
    have h1 := (hre.rpow_const (p := (m : ℝ)) (Or.inr hm'.le)).sub
      (him.rpow_const (p := (m : ℝ)) (Or.inr hm'.le))
    have h2 : Tendsto (fun z : ℂ => ‖z‖ ^ (-(m : ℝ))) F (𝓝 0) :=
      (tendsto_rpow_neg_atTop hm').comp hn
    have h3 : |(|v.re| ^ (m : ℝ) - |v.im| ^ (m : ℝ))| ≤ 0 := by
      refine le_of_tendsto_of_tendsto h1.abs h2 ?_
      filter_upwards [hF, hn.eventually_gt_atTop 0] with z hz hz0
      obtain ⟨-, A, B, hA, hB, h⟩ : z ∈ realLame m 1 :=
        hz.resolve_right fun h => absurd h.1 h0.not_gt
      rw [Real.div_rpow (abs_nonneg _) hz0.le, Real.div_rpow (abs_nonneg _) hz0.le, ← sub_div,
        abs_div, abs_of_pos (Real.rpow_pos_of_pos hz0 _), Real.rpow_neg hz0.le, ← one_div,
        ← abs_value' h0 hA, ← abs_value' h0 hB]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hz0.le _)
      have h4 := abs_abs_sub_abs_le_abs_sub A (-B)
      rw [abs_neg, sub_neg_eq_add, show A + B = 1 by linarith, abs_one] at h4
      exact h4
    have h4 := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _)))
    have h5 : |v.re| = |v.im| :=
      (Real.rpow_left_inj (abs_nonneg _) (abs_nonneg _) hm'.ne').1 h4
    have h6 : v.re ^ 2 = v.im ^ 2 := by rw [← sq_abs, h5, sq_abs]
    have h7 : (v.re : ℂ) ^ 2 = 1 / 2 := by
      rw [← Complex.ofReal_pow, show v.re ^ 2 = 1 / 2 by linarith]; norm_num
    have h8 : (v.im : ℂ) ^ 2 = 1 / 2 := by
      rw [← Complex.ofReal_pow, show v.im ^ 2 = 1 / 2 by linarith]; norm_num
    have h10 : v ^ 2 = 2 * v.re * v.im * I := by
      conv_lhs => rw [← Complex.re_add_im v]
      linear_combination h7 - h8 + (v.im : ℂ) ^ 2 * I_sq
    rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, h10]
    linear_combination 4 * (v.im : ℂ) ^ 2 * I ^ 2 * h7 + 2 * I ^ 2 * h8 + I_sq
  · have hm0 : m < 0 := lt_of_le_of_ne (not_lt.1 h0) hm
    have hm' : (m : ℝ) < 0 := by exact_mod_cast hm0
    have hz : v.re = 0 ∨ v.im = 0 := by
      by_contra hcon
      obtain ⟨c1, c2⟩ := not_or.1 hcon
      have key : ∀ {f : ℂ → ℝ} {t : ℝ}, 0 < t → Tendsto (fun z => f z / ‖z‖) F (𝓝 t) →
          Tendsto (fun z => f z ^ (m : ℝ)) F (𝓝 0) := by
        intro f t ht hf
        have h1 : Tendsto f F atTop := by
          refine (hf.pos_mul_atTop ht hn).congr' ?_
          filter_upwards [hn.eventually_gt_atTop 0] with z hz
          rw [div_mul_cancel₀ _ hz.ne']
        have h2 := (tendsto_rpow_neg_atTop (neg_pos.2 hm')).comp h1
        simpa only [neg_neg, Function.comp_def] using h2
      have h1 := (key (abs_pos.2 c1) hre).add (key (abs_pos.2 c2) him)
      rw [add_zero] at h1
      refine absurd (ge_of_tendsto h1 (b := 1) ?_) (by norm_num)
      filter_upwards [hF, hn.eventually_gt_atTop 0] with z hz hz0
      obtain ⟨h2, A, B, hA, hB, h⟩ : z ∈ realLame m 1 :=
        hz.resolve_right fun h => hz0.ne' (by rw [h.2, norm_zero])
      rw [← abs_value (h2 hm0).1 hA, ← abs_value (h2 hm0).2 hB]
      calc (1 : ℝ) = |A + B| := by rw [show A + B = 1 by linarith, abs_one]
        _ ≤ _ := abs_add_le _ _
    rcases hz with h | h
    · have h7 : (v.im : ℂ) ^ 2 = 1 := by
        rw [h] at hsq; exact_mod_cast (by linarith : v.im ^ 2 = 1)
      rw [← Complex.re_add_im v, h, Complex.ofReal_zero, zero_add, mul_pow, I_pow_four]
      linear_combination ((v.im : ℂ) ^ 2 + 1) * h7
    · have h7 : (v.re : ℂ) ^ 2 = 1 := by
        rw [h] at hsq; exact_mod_cast (by linarith : v.re ^ 2 = 1)
      rw [← Complex.re_add_im v, h, Complex.ofReal_zero, zero_mul, add_zero]
      linear_combination ((v.re : ℂ) ^ 2 + 1) * h7

/-- A direct motion `z ↦ c z + d` that preserves the curve turns it by a multiple of a right
angle. -/
lemma turn_eq {m : ℚ} (hp : Odd m.num) {c d : ℂ} (hc : ‖c‖ = 1)
    (h : ∀ z ∈ lameReal m, c * z + d ∈ lameReal m) : c ^ 4 = 1 := by
  have hm : m ≠ 0 := by rintro rfl; simp at hp
  choose w hw hw' using fun n : ℕ => exists_large hp n
  have hwn : Tendsto (fun n => ‖w n‖) atTop atTop :=
    tendsto_atTop_mono hw' tendsto_natCast_atTop_atTop
  obtain ⟨v, -, φ, hφ, hv⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := fun n => w n / (‖w n‖ : ℂ)) fun n => by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, norm_norm]
      exact div_self_le_one _
  set u : ℕ → ℂ := w ∘ φ with hu
  have hun : Tendsto (fun n => ‖u n‖) atTop atTop := hwn.comp hφ.tendsto_atTop
  have hv : Tendsto (fun n => u n / (‖u n‖ : ℂ)) atTop (𝓝 v) := hv
  have h1 := direction hm (F := map u atTop)
    (eventually_map.2 (Eventually.of_forall fun n => hw (φ n))) hun hv
  set u' : ℕ → ℂ := fun n => c * u n + d with hu'
  have hun' : Tendsto (fun n => ‖u' n‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ (-‖d‖) hun)
    have := norm_sub_norm_le (c * u n) (-d)
    rw [norm_mul, hc, one_mul, norm_neg, sub_neg_eq_add] at this
    linarith
  have h2 : Tendsto (fun n => u' n / (‖u n‖ : ℂ)) atTop (𝓝 (c * v)) := by
    have h3 : Tendsto (fun n => d / (‖u n‖ : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine ((tendsto_const_nhds (x := ‖d‖)).div_atTop hun).congr fun n => ?_
      rw [norm_div, Complex.norm_real, norm_norm]
    have h4 := (hv.const_mul c).add h3
    rw [add_zero] at h4
    refine h4.congr fun n => ?_
    rw [hu', add_div, mul_div_assoc]
  have hv1 : ‖v‖ = 1 := by
    have h3 : ‖v ^ 4‖ = 1 := by rw [h1]; split_ifs <;> simp
    rw [norm_pow] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) (by norm_num)).1 h3
  have h3 : Tendsto (fun n => u' n / (‖u' n‖ : ℂ)) atTop (𝓝 (c * v)) := by
    have h4 : Tendsto (fun n => ((‖u' n / (‖u n‖ : ℂ)‖ : ℝ) : ℂ)) atTop (𝓝 1) := by
      have := (Complex.continuous_ofReal.tendsto _).comp h2.norm
      rwa [norm_mul, hc, hv1, one_mul, Complex.ofReal_one] at this
    have h5 := h2.div h4 one_ne_zero
    rw [div_one] at h5
    refine h5.congr' ?_
    filter_upwards [hun.eventually_gt_atTop 0] with n hn
    have hn' : (‖u n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
    rw [Pi.div_apply, norm_div, Complex.norm_real, norm_norm, Complex.ofReal_div,
      div_div_div_cancel_right₀ hn']
  have h4 := direction hm (F := map u' atTop)
    (eventually_map.2 (Eventually.of_forall fun n => h _ (hw (φ n)))) hun' h3
  rw [mul_pow, h1] at h4
  have h5 : (if 0 < m then (-1 : ℂ) else 1) ≠ 0 := by split_ifs <;> norm_num
  exact mul_right_cancel₀ h5 (h4.trans (one_mul _).symm)

/-! ### No translation and no centre -/

/-- For `m ≠ 0, 1` the difference `(u + X)^m - X^m` takes no value twice for `X > 0`. -/
lemma difference_ne {m u X Y : ℝ} (hm0 : 0 < m) (hm : m ≠ 1) (hu : 0 < u) (hX : 0 < X)
    (hXY : X < Y) : (u + X) ^ m - X ^ m ≠ (u + Y) ^ m - Y ^ m := by
  have hd : 0 < u + Y - X := by linarith
  set a : ℝ := u / (u + Y - X) with ha
  set b : ℝ := (Y - X) / (u + Y - X) with hb
  have ha0 : 0 < a := div_pos hu hd
  have hb0 : 0 < b := div_pos (by linarith) hd
  have hab : a + b = 1 := by rw [ha, hb, ← add_div, div_eq_one_iff_eq hd.ne']; ring
  have h1 : a * X + b * (u + Y) = Y := by rw [ha, hb]; field_simp; ring
  have h2 : b * X + a * (u + Y) = u + X := by rw [ha, hb]; field_simp; ring
  have h3 : a * X ^ m + b * (u + Y) ^ m + (b * X ^ m + a * (u + Y) ^ m) =
      X ^ m + (u + Y) ^ m := by linear_combination (X ^ m + (u + Y) ^ m) * hab
  have hXm : X ∈ Set.Ici (0 : ℝ) := hX.le
  have hYm : u + Y ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
  have hne : X ≠ u + Y := by intro h; linarith
  rcases lt_or_gt_of_ne hm with h | h
  · have hc := Real.strictConcaveOn_rpow hm0 h
    have e1 := hc.2 hXm hYm hne ha0 hb0 hab
    have e2 := hc.2 hXm hYm hne hb0 ha0 (by linarith)
    simp only [smul_eq_mul] at e1 e2
    rw [h1] at e1
    rw [h2] at e2
    intro h4
    linarith
  · have hc := strictConvexOn_rpow h
    have e1 := hc.2 hXm hYm hne ha0 hb0 hab
    have e2 := hc.2 hXm hYm hne hb0 ha0 (by linarith)
    simp only [smul_eq_mul] at e1 e2
    rw [h1] at e1
    rw [h2] at e2
    intro h4
    linarith

/-- The equation of the curve at a point `(u + X, -X)` with `y < 0`, for `m > 0` and odd `p` and
`q`. -/
lemma line_value {m : ℚ} (hp : Odd m.num) (hq : Odd m.den) (hm0 : 0 < m) {u X : ℝ}
    (hu : 0 < u) (hX : 0 < X) (h : (⟨u + X, -X⟩ : ℂ) ∈ realLame m 1) :
    (u + X) ^ (m : ℝ) - X ^ (m : ℝ) = 1 := by
  obtain ⟨-, A, B, hA, hB, h⟩ := h
  simp only at hA hB
  have hA0 : 0 < A := (value_pos hp hq (by linarith) hA).2 (by linarith)
  have hB0 : B ≤ 0 := not_lt.1 fun h1 => by
    have := (value_pos hp hq (by linarith) hB).1 h1; linarith
  have h1 := abs_value' hm0 hA
  have h2 := abs_value' hm0 hB
  rw [abs_of_pos hA0, abs_of_pos (by linarith)] at h1
  rw [abs_of_nonpos hB0, abs_neg, abs_of_pos hX] at h2
  rw [← h1, ← h2]; linarith

/-- No translation in the direction `(1, -1)` preserves the curve. -/
lemma no_translation {m : ℚ} (hp : Odd m.num) (hm1 : m ≠ 1) {s : ℝ}
    (h : ∀ z ∈ lameReal m, z + ⟨s, -s⟩ ∈ lameReal m) : s = 0 := by
  have hm : m ≠ 0 := by rintro rfl; simp at hp
  by_contra hs
  obtain ⟨x, hx, -, hmem⟩ := exists_half hm
  have hn : ∀ n : ℕ, (⟨x + n * s, x + n * -s⟩ : ℂ) ∈ lameReal m := fun n => by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, zero_mul, add_zero]; exact Or.inl hmem
    | succ n ih =>
      have := h _ ih
      have e : (⟨x + n * s, x + n * -s⟩ + ⟨s, -s⟩ : ℂ) =
          ⟨x + ((n + 1 : ℕ) : ℝ) * s, x + ((n + 1 : ℕ) : ℝ) * -s⟩ := by
        apply Complex.ext <;> simp <;> ring
      rwa [e] at this
  have hs' : -s ≠ 0 := neg_ne_zero.2 hs
  rcases Nat.even_or_odd m.den with hq | hq
  · obtain ⟨n, hn'⟩ := ((tendsto_abs_add 0 hs).eventually_gt_atTop x).exists
    rw [zero_add] at hn'
    have hpos : 0 ≤ x + n * s ∧ 0 ≤ x + n * -s := by
      rcases hn n with ⟨-, A, B, hA, hB, -⟩ | ⟨-, h0⟩
      · exact ⟨nonneg_value hp hq hA, nonneg_value hp hq hB⟩
      · exact ⟨(congrArg Complex.re h0).ge, (congrArg Complex.im h0).ge⟩
    have : |(n : ℝ) * s| ≤ x := abs_le.2 ⟨by linarith [hpos.1], by linarith [hpos.2]⟩
    linarith
  rcases lt_or_gt_of_ne hm with h0 | h0
  · have hm' : (m : ℝ) < 0 := by exact_mod_cast h0
    have h1 := (tendsto_translate hm' x hs).add (tendsto_translate hm' x hs')
    rw [add_zero] at h1
    refine absurd (ge_of_tendsto h1 (b := 1) ?_) (by norm_num)
    filter_upwards [(tendsto_abs_add x hs).eventually_gt_atTop 0] with n hn0
    obtain ⟨h2, A, B, hA, hB, h⟩ : _ ∈ realLame m 1 :=
      (hn n).resolve_right fun h => hn0.ne' (by
        rw [show x + n * s = 0 from congrArg re h.2, abs_zero])
    rw [← abs_value (h2 h0).1 hA, ← abs_value (h2 h0).2 hB]
    calc (1 : ℝ) = |A + B| := by rw [show A + B = 1 by linarith, abs_one]
      _ ≤ _ := abs_add_le _ _
  · have hS : ∀ n : ℕ, (⟨x + n * s, x + n * -s⟩ : ℂ) ∈ realLame m 1 := fun n =>
      (hn n).resolve_right fun h => absurd h.1 h0.not_gt
    have hT : ∀ n : ℕ, (⟨x + n * |s|, x - n * |s|⟩ : ℂ) ∈ realLame m 1 := fun n => by
      rcases abs_choice s with h1 | h1
      · rw [h1, sub_eq_add_neg, ← mul_neg]; exact hS n
      · have := swap_mem (hS n)
        simp only at this
        rw [h1, mul_neg, sub_neg_eq_add]
        rwa [mul_neg] at this
    have hval : ∀ n : ℕ, x < n * |s| →
        (2 * x + (n * |s| - x)) ^ (m : ℝ) - (n * |s| - x) ^ (m : ℝ) = 1 := fun n hn1 => by
      refine line_value hp hq h0 (by linarith) (by linarith) ?_
      convert! hT n using 2 <;> ring
    obtain ⟨n, hn'⟩ := ((tendsto_abs_add 0 hs).eventually_gt_atTop x).exists
    rw [zero_add, abs_mul, Nat.abs_cast] at hn'
    have hs0 := abs_pos.2 hs
    have h2 : (n : ℝ) * |s| < ((n + 1 : ℕ) : ℝ) * |s| := by push_cast; linarith
    refine difference_ne (m := m) (by exact_mod_cast h0) (by exact_mod_cast hm1)
      (u := 2 * x) (X := n * |s| - x) (Y := ((n + 1 : ℕ) : ℝ) * |s| - x) (by linarith)
      (by linarith) (by linarith) ?_
    rw [hval n hn', hval (n + 1) (hn'.trans h2)]

/-- The curve has no centre of symmetry on the diagonal, except for `m = 1` and `m = -1`. -/
lemma no_center {m : ℚ} (hp : Odd m.num) (hm1 : m ≠ 1) (hm2 : m ≠ -1) {k : ℝ}
    (h : ∀ z ∈ lameReal m, (⟨k - z.re, k - z.im⟩ : ℂ) ∈ lameReal m) : False := by
  have hm : m ≠ 0 := by rintro rfl; simp at hp
  have hnum := Rat.num_ne_zero.2 hm
  rcases Nat.even_or_odd m.den with hq | hq
  · have hpos : ∀ z ∈ lameReal m, 0 ≤ z.re ∧ 0 ≤ z.im := by
      rintro z (⟨-, A, B, hA, hB, -⟩ | ⟨-, rfl⟩)
      · exact ⟨nonneg_value hp hq hA, nonneg_value hp hq hB⟩
      · exact ⟨le_rfl, le_rfl⟩
    obtain ⟨z, hz, hz'⟩ := exists_large hp (2 * k + 1)
    obtain ⟨a1, a2⟩ := hpos z hz
    obtain ⟨b1, b2⟩ := hpos _ (h z hz)
    simp only at b1 b2
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg a1, abs_of_nonneg a2] at h1
    linarith
  obtain ⟨x, hx, hxp, hmem⟩ := exists_half hm
  have hk1 := h _ (Or.inl hmem)
  simp only at hk1
  rcases lt_or_gt_of_ne hm with h0 | h0
  · have hm' : (m : ℝ) < 0 := by exact_mod_cast h0
    have hk2 := h 0 (Or.inr ⟨h0, rfl⟩)
    simp only [Complex.zero_re, Complex.zero_im, sub_zero] at hk2
    have hkx : k = x := by
      rcases hk2 with hk2 | hk2
      · exact diag_unique hp hq hx hxp hk2
      · have hk0 : k = 0 := congrArg re hk2.2
        rw [hk0, zero_sub] at hk1
        rcases hk1 with hk1 | hk1
        · linarith [diag_unique hp hq hx hxp hk1]
        · linarith [show -x = 0 from congrArg re hk1.2]
    subst hkx
    have hxm : k ^ (m : ℝ) = 1 / 2 := by
      have h1 := pos_value (m := m) hx
      rw [← hxp] at h1
      exact (pow_left_inj₀ (Real.rpow_nonneg hx.le _) (by norm_num) m.den_ne_zero).1 h1
    have hk3 : 1 < k := by
      by_contra hk
      have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx (not_lt.1 hk) hm'.le
      rw [hxm] at this; norm_num at this
    -- the points `(X n, n)` of the curve tend to the asymptote `x = 1`
    set X : ℕ → ℝ := fun n => (1 - (n : ℝ) ^ (m : ℝ)) ^ (1 / m : ℝ) with hX
    have hn0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (m : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (neg_pos.2 hm')).comp tendsto_natCast_atTop_atTop
      simpa only [neg_neg, Function.comp_def] using this
    have hX1 : Tendsto X atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => 1 - (n : ℝ) ^ (m : ℝ)) atTop (𝓝 1) := by
        simpa using hn0.const_sub 1
      have h2 := h1.rpow_const (p := (1 / m : ℝ)) (Or.inl one_ne_zero)
      rwa [Real.one_rpow] at h2
    have hXm : ∀ᶠ n : ℕ in atTop, (⟨X n, n⟩ : ℂ) ∈ lameReal m := by
      filter_upwards [hn0.eventually_lt_const one_pos, eventually_gt_atTop 0] with n h1 h2
      have h2 : (0 : ℝ) < n := by exact_mod_cast h2
      have h3 : 0 < X n := Real.rpow_pos_of_pos (by linarith) _
      refine Or.inl ⟨fun _ => ⟨h3.ne', h2.ne'⟩, 1 - (n : ℝ) ^ (m : ℝ), _, ?_, pos_value h2, by ring⟩
      rw [← pos_value h3, hX]
      simp only
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hm'.ne, Real.rpow_one]
    have hlim : Tendsto (fun n => |k - X n| ^ (m : ℝ)) atTop (𝓝 (|k - 1| ^ (m : ℝ))) :=
      ((hX1.const_sub k).abs).rpow_const (Or.inl (abs_ne_zero.2 (by linarith)))
    have hlim2 : Tendsto (fun n : ℕ => |k - n| ^ (m : ℝ)) atTop (𝓝 0) := by
      refine (tendsto_translate hm' k (t := -1) (by norm_num)).congr fun n => ?_
      rw [mul_neg_one, ← sub_eq_add_neg]
    have h1 : |(|k - 1| ^ (m : ℝ) - 1)| ≤ 0 := by
      refine le_of_tendsto_of_tendsto (hlim.sub_const 1).abs hlim2 ?_
      have hne := (tendsto_abs_add k (t := -1) (by norm_num)).eventually_gt_atTop 0
      filter_upwards [hXm, hne] with n h2 h3
      rw [mul_neg_one, ← sub_eq_add_neg] at h3
      obtain ⟨h4, A, B, hA, hB, h5⟩ : (⟨k - X n, k - n⟩ : ℂ) ∈ realLame m 1 :=
        (h _ h2).resolve_right fun h => h3.ne' (by
          rw [show k - n = 0 from congrArg im h.2, abs_zero])
      rw [← abs_value (h4 h0).1 hA, ← abs_value (h4 h0).2 hB]
      have h6 := abs_abs_sub_abs_le_abs_sub A 1
      rwa [abs_one, show A - 1 = -B by linarith, abs_neg] at h6
    have h2 := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))
    rw [abs_of_pos (by linarith)] at h2
    have h3 : k = 2 := by
      by_contra hne
      refine hm'.ne ((Real.rpow_right_inj (by linarith : 0 < k - 1) fun h => hne (by linarith)).1
        (h2.trans (Real.rpow_zero _).symm))
    rw [h3, show (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num,
      Real.rpow_right_inj two_pos (by norm_num)] at hxm
    exact hm2 (by exact_mod_cast hxm)
  · have hm' : (0 : ℝ) < m := by exact_mod_cast h0
    have hS : ∀ z ∈ lameReal m, z ∈ realLame m 1 := fun z hz =>
      hz.resolve_right fun h => absurd h.1 h0.not_gt
    have hk : k = 2 * x := by linarith [diag_unique hp hq hx hxp (hS _ hk1)]
    obtain ⟨-, A, B, hA, hB, h1⟩ := hS _ (h 1 (Or.inl ⟨fun h => absurd h h0.not_gt, 1, 0, by simp,
      by simp [zero_zpow _ hnum, m.den_ne_zero], by norm_num⟩))
    simp only [Complex.one_re, Complex.one_im, sub_zero] at hA hB
    have hxm : x ^ (m : ℝ) = 1 / 2 := by
      have h1 := pos_value (m := m) hx
      rw [← hxp] at h1
      exact (pow_left_inj₀ (Real.rpow_nonneg hx.le _) (by norm_num) m.den_ne_zero).1 h1
    have hk0 : 0 < k := by linarith
    have hB0 : 0 < B := (value_pos hp hq hk0.ne' hB).2 hk0
    have hB1 := abs_value' h0 hB
    rw [abs_of_pos hB0, abs_of_pos hk0] at hB1
    rcases lt_trichotomy k 1 with h2 | h2 | h2
    · have h3 : B < 1 := hB1 ▸ Real.rpow_lt_one hk0.le h2 hm'
      linarith [(value_pos hp hq (by linarith) hA).1 (by linarith)]
    · rw [hk, Real.mul_rpow two_pos.le hx.le, hxm] at hB1
      have h3 : B = 1 := by
        have : A = 0 := by
          rw [h2, sub_self, zero_zpow _ hnum] at hA
          exact (pow_eq_zero_iff m.den_ne_zero).1 hA
        linarith
      have h4 : (2 : ℝ) ^ (m : ℝ) = 2 ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      exact hm1 (by exact_mod_cast (Real.rpow_right_inj two_pos (by norm_num)).1 h4)
    · have h3 : 1 < B := hB1 ▸ Real.one_lt_rpow h2 hm'
      linarith [(value_pos hp hq (by linarith) hA).2 (by linarith)]

/-- **Proposition 7.2**, the symmetry axis for odd `p`: for the index `m = p/q` in lowest terms with
odd `p`, apart from the line `m = 1` and the hyperbola `m = -1`, the diagonal `x = y` is the only
symmetry axis of the Lamé curve. -/
theorem lame_axis_odd {m : ℚ} (hp : Odd m.num) (hm1 : m ≠ 1) (hm2 : m ≠ -1) :
    ∃ e, axisReflections (lameReal m) = {e} ∧ ∀ z : ℂ, e z = ⟨z.im, z.re⟩ := by
  obtain ⟨i, hi⟩ := exists_swap
  refine ⟨dihedralHom 4 (.sr i), Set.Subset.antisymm ?_ ?_, hi⟩
  · rintro e ⟨he, a, b, ha, h⟩
    have he : e '' lameReal m = lameReal m := he
    set c : ℂ := -I * a ^ 2 with hc
    set d : ℂ := b - a ^ 2 * (starRingEnd ℂ) b with hd
    have hsw : ∀ z : ℂ, (starRingEnd ℂ) (⟨z.im, z.re⟩ : ℂ) = -I * z := fun z => by
      apply Complex.ext <;> simp
    -- the product of the reflection with the reflection in the diagonal is `z ↦ c z + d`
    have h1 : ∀ z ∈ lameReal m, c * z + d ∈ lameReal m := fun z hz => by
      have h2 : e ⟨z.im, z.re⟩ ∈ lameReal m := by
        rw [← he]; exact Set.mem_image_of_mem _ (swap_mem_real hz)
      rw [h, map_sub, hsw] at h2
      convert! h2 using 1
      rw [hc, hd]; ring
    have hcn : ‖c‖ = 1 := by
      rw [hc, norm_mul, norm_neg, Complex.norm_I, norm_pow, ha]; norm_num
    have hcenter : ∀ D : ℂ, ¬ ∀ z ∈ lameReal m, -z + D ∈ lameReal m := fun D hD => by
      have h2 : D.re - D.im = 0 := no_translation hp hm1 fun z hz => by
        have h3 := hD _ (swap_mem_real (hD _ (swap_mem_real hz)))
        convert! h3 using 1
        apply Complex.ext <;> simp <;> ring
      refine no_center hp hm1 hm2 (k := D.re) fun z hz => ?_
      convert! hD z hz using 1
      apply Complex.ext
      · simp; ring
      · simp; linarith
    have htwice : c ^ 2 = -1 → False := fun h2 => hcenter ((c + 1) * d) fun z hz => by
      have h3 := h1 _ (h1 z hz)
      convert! h3 using 1
      linear_combination -z * h2
    rcases fourth_root (turn_eq hp hcn h1) with h2 | h2 | h2 | h2
    · have ha2 : a ^ 2 = I := by linear_combination I * h2 - I * hc + a ^ 2 * I_sq
      have h3 : b.re - b.im = 0 := no_translation hp hm1 fun z hz => by
        have h4 := h1 z hz
        rw [h2, one_mul, hd, ha2] at h4
        convert! h4 using 2
        apply Complex.ext <;> simp
      refine IsometryEquiv.ext fun z => ?_
      rw [hi, h, ha2]
      apply Complex.ext
      · simp; linarith
      · simp; linarith
    · exact (hcenter d fun z hz => by
        have h4 := h1 z hz
        rwa [h2, neg_one_mul] at h4).elim
    · exact (htwice (by rw [h2, I_sq])).elim
    · exact (htwice (by rw [h2, neg_sq, I_sq])).elim
  · rintro _ rfl
    refine ⟨Set.Subset.antisymm ?_ fun z hz => ⟨_, swap_mem_real hz, ?_⟩,
      (isReflection_dihedral _).2 ⟨i, rfl⟩⟩
    · rintro _ ⟨z, hz, rfl⟩; rw [hi]; exact swap_mem_real hz
    · rw [hi]

end AstroidTower
