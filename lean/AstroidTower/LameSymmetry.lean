/-
"The Astroid Tower", Propositions 7.1 and 7.2 and Remark 7.1: the symmetries of the Lamé curves with
a negative index, the symmetry axes, and the curves `x^m - y^m = 1`.

For `r < 0` the curve `|x|^r + |y|^r = 1` is unbounded, and the argument of `Uniqueness.lean` with
the outermost points does not apply. Here two central symmetries of the curve with different centres
would give a translation that preserves it, but along a translation `|x|^r + |y|^r` tends to `0`,
`|x|^r` or `|y|^r`, and all three are smaller than 1. So a symmetry fixes `0`, and it permutes the
four points at the smallest distance from `0`.

For a rational index `m = p/q` the real points `(x, y)` at which `x^m` and `y^m` have real values
with the sum 1 are the set `realLame m 1`. For even `p` it is the curve `|x|^m + |y|^m = 1` with its
four axes. The case of odd `p` is in `LameAxes.lean`.
-/
import AstroidTower.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace AstroidTower

open Complex Filter Topology

/-! ### The curves with a negative index -/

lemma tendsto_abs_add (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => |x + n * t|) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => -|x| + n * |t|) (fun n => ?_)
    (tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 ht)))
  have := abs_sub_abs_le_abs_sub (n * t) (-x)
  rw [abs_neg, abs_mul, Nat.abs_cast, sub_neg_eq_add, add_comm _ x] at this
  linarith

section negative

variable {r : ℝ} (hr : r < 0)
include hr

/-- The points at the smallest distance from `0` are the points on the diagonals. -/
lemma lameNeg_bound {z : ℂ} (hz : z ∈ lameCurveNeg r) :
    diagSq r ≤ ‖z‖ ^ 2 ∧ (‖z‖ ^ 2 = diagSq r → z ^ 4 = ((-(diagSq r) ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨hz, h1, h2⟩ := hz
  have hz : |z.re| ^ r + |z.im| ^ r = 1 := hz
  have hx := abs_pos.2 h1
  have hy := abs_pos.2 h2
  have hxy : 0 < |z.re| * |z.im| := mul_pos hx hy
  have h3 : (|z.re| * |z.im|) ^ r ≤ 1 / 4 := by
    rw [Real.mul_rpow hx.le hy.le]
    nlinarith [sq_nonneg (|z.re| ^ r - |z.im| ^ r)]
  have h4 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hxy r) h3 (one_div_neg.2 hr).le
  rw [← Real.rpow_mul hxy.le, mul_one_div_cancel hr.ne, Real.rpow_one] at h4
  have h5 : diagSq r = 2 * (1 / 4 : ℝ) ^ (1 / r) := by
    rw [diagSq, Real.rpow_sub two_pos, Real.rpow_one, show (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) by
      rw [Real.rpow_neg two_pos.le, Real.rpow_two]; norm_num, ← Real.rpow_mul two_pos.le,
      show (-2 : ℝ) * (1 / r) = -(2 / r) by ring, Real.rpow_neg two_pos.le]
    ring
  have h6 : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  refine ⟨by rw [h5, h6]; nlinarith [sq_nonneg (|z.re| - |z.im|)], fun h => ?_⟩
  have h7 : (|z.re| - |z.im|) ^ 2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    rw [h6, h5] at h; nlinarith
  have h8 : z.re ^ 2 = z.im ^ 2 := by
    rw [← sq_abs z.re, ← sq_abs z.im, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7)]
  have h9 : diagSq r = 2 * z.im ^ 2 := by rw [← h, h6, sq_abs, sq_abs, h8]; ring
  rw [h9]
  have h8' : (z.re : ℂ) ^ 2 = (z.im : ℂ) ^ 2 := by exact_mod_cast h8
  have h10 : z ^ 2 = 2 * z.re * z.im * I := by
    conv_lhs => rw [← Complex.re_add_im z]
    linear_combination h8' + (z.im : ℂ) ^ 2 * I_sq
  rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, h10]
  push_cast
  linear_combination 4 * (z.im : ℂ) ^ 2 * I ^ 2 * h8' + 4 * (z.im : ℂ) ^ 4 * I_sq

lemma exists_diag_neg : ∃ z ∈ lameCurveNeg r, ‖z‖ ^ 2 = diagSq r := by
  have h0 : (0 : ℝ) < (1 / 2) ^ (1 / r) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : |(1 / 2 : ℝ) ^ (1 / r)| ^ r = 1 / 2 := by
    rw [abs_of_pos h0, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hr.ne, Real.rpow_one]
  refine ⟨⟨(1 / 2) ^ (1 / r), (1 / 2) ^ (1 / r)⟩, ⟨?_, h0.ne', h0.ne'⟩, ?_⟩
  · change |(1 / 2 : ℝ) ^ (1 / r)| ^ r + |(1 / 2 : ℝ) ^ (1 / r)| ^ r = 1
    rw [h1]; norm_num
  · rw [Complex.sq_norm, Complex.normSq_apply, diagSq, Real.rpow_sub two_pos, Real.rpow_one,
      one_div (2 : ℝ), Real.inv_rpow two_pos.le, ← mul_inv, ← Real.rpow_add two_pos]
    rw [show 1 / r + 1 / r = 2 / r by ring]
    ring

lemma tendsto_translate (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => |x + n * t| ^ r) atTop (𝓝 0) := by
  have h2 := (tendsto_rpow_neg_atTop (neg_pos.2 hr)).comp (tendsto_abs_add x ht)
  simpa only [neg_neg, Function.comp_def] using h2

/-- No translation maps the curve into itself. -/
lemma lameNeg_no_translation {b : ℂ} (h : ∀ z ∈ lameCurveNeg r, z + b ∈ lameCurveNeg r) :
    b = 0 := by
  obtain ⟨z, hz, -⟩ := exists_diag_neg hr
  have hn : ∀ n : ℕ, z + n * b ∈ lameCurveNeg r := fun n => by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [show z + ((n + 1 : ℕ) : ℂ) * b = z + n * b + b by push_cast; ring]
      exact h _ ih
  have h1 : ∀ n : ℕ, |z.re + n * b.re| ^ r + |z.im + n * b.im| ^ r = 1 := fun n => by
    have h2 : |(z + n * b).re| ^ r + |(z + n * b).im| ^ r = 1 := (hn n).1
    simpa using h2
  obtain ⟨hz0, hz1, hz2⟩ := hz
  have hz0 : |z.re| ^ r + |z.im| ^ r = 1 := hz0
  have hp1 := Real.rpow_pos_of_pos (abs_pos.2 hz1) r
  have hp2 := Real.rpow_pos_of_pos (abs_pos.2 hz2) r
  by_contra hb
  by_cases h2 : b.re = 0
  · have h3 : b.im ≠ 0 := fun h3 => hb (Complex.ext h2 h3)
    have h4 := (tendsto_const_nhds (x := |z.re| ^ r)).add (tendsto_translate hr z.im h3)
    have h5 : (fun n : ℕ => |z.re| ^ r + |z.im + n * b.im| ^ r) = fun _ => 1 := by
      funext n; have := h1 n; rwa [h2, mul_zero, add_zero] at this
    rw [h5] at h4
    linarith [tendsto_nhds_unique h4 tendsto_const_nhds]
  by_cases h3 : b.im = 0
  · have h4 := (tendsto_translate hr z.re h2).add (tendsto_const_nhds (x := |z.im| ^ r))
    have h5 : (fun n : ℕ => |z.re + n * b.re| ^ r + |z.im| ^ r) = fun _ => 1 := by
      funext n; have := h1 n; rwa [h3, mul_zero, add_zero] at this
    rw [h5] at h4
    linarith [tendsto_nhds_unique h4 tendsto_const_nhds]
  · have h4 := (tendsto_translate hr z.re h2).add (tendsto_translate hr z.im h3)
    rw [funext h1] at h4
    linarith [tendsto_nhds_unique h4 tendsto_const_nhds]

end negative

/-- **Proposition 7.1** for a negative index: the symmetry group of the Lamé curve
`|x|^r + |y|^r = 1`, `r < 0`, is the dihedral group `D₄`. -/
theorem lame_symmetryGroup_neg {r : ℝ} (hr : r < 0) :
    symmetryGroup (lameCurveNeg r) = (dihedralHom 4).range := by
  have hrot : ∀ a : ℂ, a ^ 4 = 1 → ∀ z ∈ lameCurveNeg r, a * z ∈ lameCurveNeg r := by
    rintro a ha z ⟨h1, h2, h3⟩
    refine ⟨lame_rot ha h1, ?_⟩
    rcases fourth_root ha with rfl | rfl | rfl | rfl <;> simp [h2, h3]
  have hconj : ∀ z ∈ lameCurveNeg r, (starRingEnd ℂ) z ∈ lameCurveNeg r := by
    rintro z ⟨h1, h2, h3⟩
    exact ⟨lame_conj h1, by simpa using h2, by simpa using h3⟩
  have hneg : ∀ z ∈ lameCurveNeg r, -z ∈ lameCurveNeg r := fun z hz => by
    have := hrot (-1) (by norm_num) z hz
    rwa [neg_one_mul] at this
  refine le_antisymm (fun e he => ?_) (dihedral_le hrot hconj)
  have he : e '' lameCurveNeg r = lameCurveNeg r := he
  obtain ⟨L, hL⟩ := isometry_affine e
  have h0 : 2 * e 0 = 0 := lameNeg_no_translation hr fun w hw => by
    have h1 := hneg w hw
    rw [← he] at h1
    obtain ⟨u, hu, hu'⟩ := h1
    have h2 : e (-u) ∈ lameCurveNeg r := by
      rw [← he]; exact Set.mem_image_of_mem _ (hneg u hu)
    rw [hL] at hu' h2
    rw [map_neg] at h2
    convert! h2 using 1
    linear_combination hu'
  have h0 : e 0 = 0 := (mul_eq_zero.1 h0).resolve_left two_ne_zero
  have hL' : ∀ z, e z = L z := fun z => by rw [hL z, h0, zero_add]
  obtain ⟨z₀, m1, m2⟩ := exists_diag_neg hr
  have h1 := (lameNeg_bound hr m1).2 m2
  have h2 : (L z₀) ^ 4 = ((-(diagSq r) ^ 2 : ℝ) : ℂ) := by
    refine (lameNeg_bound hr ?_).2 (by rw [L.norm_map, m2])
    rw [← hL', ← he]; exact Set.mem_image_of_mem _ m1
  have h3 : ((-(diagSq r) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (pow_ne_zero 2 (diagSq_pos r).ne'))
  obtain ⟨g, hg⟩ := exists_dihedral h3 (Complex.conj_ofReal _) h1 h2
  exact ⟨g, IsometryEquiv.ext fun z => (hg z).trans (hL' z).symm⟩

/-! ### Symmetry axes -/

/-- The reflection in the line through `b` with the direction `a`. -/
def IsReflection (e : ℂ ≃ᵢ ℂ) : Prop :=
  ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z, e z = b + a ^ 2 * (starRingEnd ℂ) (z - b)

/-- The reflections that map `S` onto itself. They correspond to the symmetry axes of `S`. -/
def axisReflections (S : Set ℂ) : Set (ℂ ≃ᵢ ℂ) := {e | e ∈ symmetryGroup S ∧ IsReflection e}

/-- The elements `r i` of a dihedral group are not reflections, the elements `sr i` are. -/
lemma isReflection_dihedral {n : ℕ} [NeZero n] (g : DihedralGroup n) :
    IsReflection (dihedralHom n g) ↔ ∃ i, g = .sr i := by
  constructor
  · rintro ⟨a, b, ha, h⟩
    rcases g with i | i
    · exfalso
      have h0 := h 0
      have h1 := h 1
      have h2 := h I
      rw [dihedralHom_r, map_sub] at h0 h1 h2
      rw [map_zero, mul_zero] at h0
      rw [map_one, mul_one] at h1
      rw [conj_I] at h2
      have h3 : 2 * a ^ 2 * I = 0 := by linear_combination h2 - h1 * I - (1 - I) * h0
      have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
      exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha0)) I_ne_zero h3
    · exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((starRingEnd ℂ) (ZMod.toCircle i : ℂ)) two_pos
    refine ⟨a, 0, ?_, fun z => ?_⟩
    · have h1 : ‖a‖ ^ 2 = 1 := by rw [← norm_pow, ha, RCLike.norm_conj, Circle.norm_coe]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).1 h1
    · rw [dihedralHom_sr, ha, map_mul, zero_add, sub_zero]

/-- A set with the symmetry group `D_n` has exactly `n` symmetry axes. -/
lemma ncard_axes {S : Set ℂ} {n : ℕ} [NeZero n] (h : symmetryGroup S = (dihedralHom n).range) :
    (axisReflections S).ncard = n := by
  have e : axisReflections S = (fun i : ZMod n => dihedralHom n (.sr i)) '' Set.univ := by
    ext f
    constructor
    · rintro ⟨h1, h2⟩
      rw [h] at h1
      obtain ⟨g, rfl⟩ := h1
      obtain ⟨i, rfl⟩ := (isReflection_dihedral g).1 h2
      exact ⟨i, trivial, rfl⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨h ▸ ⟨_, rfl⟩, (isReflection_dihedral _).2 ⟨i, rfl⟩⟩
  rw [e, Set.ncard_image_of_injective _ fun i j hij => by
    simpa using dihedralHom_injective n hij, Set.ncard_univ, Nat.card_zmod]

/-! ### The real curve of a rational index -/

/-- The Lamé curve `x^m + ε y^m = 1` of a rational index `m = p/q` in lowest terms: the real points
`(x, y)` for which `x^m` and `y^m` have real values `A` and `B`, that is `A^q = x^p`, `B^q = y^p`,
with `A + ε B = 1`. For `q` even both signs of the root are allowed. For `m < 0` the points with
`x = 0` or `y = 0` are excluded. The algebraic curve contains the origin in this case; for even `p`
it is an isolated real point, for odd `p` see `lameReal` in `LameAxes.lean`. The algebraic curve can
have other isolated real points, at which `x^m` and `y^m` are complex; they are left out. -/
def realLame (m : ℚ) (ε : ℝ) : Set ℂ :=
  {z | (m < 0 → z.re ≠ 0 ∧ z.im ≠ 0) ∧
    ∃ A B : ℝ, A ^ m.den = z.re ^ m.num ∧ B ^ m.den = z.im ^ m.num ∧ A + ε * B = 1}

lemma odd_den {m : ℚ} (h : Even m.num) : Odd m.den := by
  rw [← Nat.not_even_iff_odd]
  intro h2
  have h1 := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.2 h.two_dvd) h2.two_dvd
  rw [show m.num.natAbs.gcd m.den = 1 from m.reduced] at h1
  norm_num at h1

/-- For even `p` the only real value of `x^m` is `|x|^m`. -/
lemma root_even {m : ℚ} (h : Even m.num) {x A : ℝ} :
    A ^ m.den = x ^ m.num ↔ A = |x| ^ (m : ℝ) := by
  have hq := odd_den h
  have e : (|x| ^ (m : ℝ)) ^ m.den = x ^ m.num := by
    have h1 : (m : ℝ) * m.den = m.num := by exact_mod_cast Rat.mul_den_eq_num m
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x), h1, Real.rpow_intCast, h.zpow_abs]
  rw [← e]
  exact ⟨fun h => hq.strictMono_pow.injective h, fun h => by rw [h]⟩

/-- **Proposition 7.2**, `p` even: the curve of index `m = p/q` is `|x|^m + |y|^m = 1`. -/
theorem realLame_even {m : ℚ} (h : Even m.num) (hm : m ≠ 0) :
    realLame m 1 = if 0 < m then lameCurve m else lameCurveNeg m := by
  have key : ∀ z : ℂ, (∃ A B : ℝ, A ^ m.den = z.re ^ m.num ∧ B ^ m.den = z.im ^ m.num ∧
      A + 1 * B = 1) ↔ z ∈ lameCurve m := by
    intro z
    simp only [root_even h, one_mul]
    exact ⟨fun ⟨A, B, h1, h2, h3⟩ => by subst h1 h2; exact h3, fun h => ⟨_, _, rfl, rfl, h⟩⟩
  ext z
  split_ifs with h0
  · exact ⟨fun hz => (key z).1 hz.2, fun hz => ⟨fun h1 => absurd h1 h0.not_gt, (key z).2 hz⟩⟩
  · have h1 : m < 0 := lt_of_le_of_ne (not_lt.1 h0) hm
    exact ⟨fun hz => ⟨(key z).1 hz.2, hz.1 h1⟩, fun hz => ⟨fun _ => hz.2, (key z).2 hz.1⟩⟩

/-- **Proposition 7.2**, the symmetry axes for even `p`: apart from the circle `m = 2`, the Lamé
curve of index `m = p/q` in lowest terms with even `p ≠ 0` has exactly four symmetry axes. -/
theorem lame_axes_even {m : ℚ} (h : Even m.num) (hm : m ≠ 0) (hm2 : m ≠ 2) :
    (axisReflections (realLame m 1)).ncard = 4 := by
  refine ncard_axes ?_
  rw [realLame_even h hm]
  split_ifs with h0
  · exact lame_symmetryGroup (by exact_mod_cast h0) (by exact_mod_cast hm2)
  · exact lame_symmetryGroup_neg (by exact_mod_cast lt_of_le_of_ne (not_lt.1 h0) hm)

/-- The reflection `(x, y) ↦ (y, x)` in the diagonal, as an element of `D₄`. -/
lemma exists_swap : ∃ i : ZMod 4, ∀ z : ℂ, dihedralHom 4 (.sr i) z = ⟨z.im, z.re⟩ := by
  obtain ⟨i, hi⟩ := exists_toCircle 4 (a := -I) (by rw [neg_pow, I_pow_four]; norm_num)
  refine ⟨i, fun z => ?_⟩
  rw [dihedralHom_sr, hi]
  apply Complex.ext <;> simp

lemma swap_mem {m : ℚ} {z : ℂ} (hz : z ∈ realLame m 1) : (⟨z.im, z.re⟩ : ℂ) ∈ realLame m 1 := by
  obtain ⟨h1, A, B, hA, hB, h⟩ := hz
  exact ⟨fun h0 => (h1 h0).symm, B, A, hB, hA, by linarith⟩

/-- The point `(x, x)` with `x^m = 1/2`. -/
lemma exists_half {m : ℚ} (hm : m ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ (1 / 2 : ℝ) ^ m.den = x ^ m.num ∧ (⟨x, x⟩ : ℂ) ∈ realLame m 1 := by
  have hx : (0 : ℝ) < (1 / 2) ^ (1 / m : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hxp : (1 / 2 : ℝ) ^ m.den = ((1 / 2) ^ (1 / m : ℝ)) ^ m.num := by
    have h1 : (m : ℝ) * m.den = m.num := by exact_mod_cast Rat.mul_den_eq_num m
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← h1, ← mul_assoc,
      one_div_mul_cancel hm', one_mul, Real.rpow_natCast]
  exact ⟨_, hx, hxp, fun _ => ⟨hx.ne', hx.ne'⟩, 1 / 2, 1 / 2, hxp, hxp, by norm_num⟩

/-! ### Remark 7.1 -/

/-- **Remark 7.1**, `p` and `q` odd: `y ↦ -y` maps the curve `x^m + y^m = 1` onto
`x^m - y^m = 1`. -/
theorem minus_family_odd {m : ℚ} (hp : Odd m.num) (hq : Odd m.den) :
    realLame m (-1) = (starRingEnd ℂ) '' realLame m 1 := by
  have key : ∀ ε : ℝ, ∀ z ∈ realLame m ε, (starRingEnd ℂ) z ∈ realLame m (-ε) := by
    rintro ε z ⟨h1, A, B, hA, hB, h⟩
    refine ⟨by simpa using h1, A, -B, by simpa using hA, ?_, by linarith⟩
    rw [hq.neg_pow, hB, Complex.conj_im, hp.neg_zpow]
  ext z
  constructor
  · intro hz
    refine ⟨(starRingEnd ℂ) z, ?_, conj_conj z⟩
    have := key _ z hz
    rwa [neg_neg] at this
  · rintro ⟨w, hw, rfl⟩; exact key 1 w hw

/-- **Remark 7.1**, `q` even: `y^m` takes both signs, and `x^m + y^m = 1` and `x^m - y^m = 1` are
the same curve. -/
theorem minus_family_even_den {m : ℚ} (hq : Even m.den) : realLame m (-1) = realLame m 1 := by
  have key : ∀ ε : ℝ, ∀ z ∈ realLame m ε, z ∈ realLame m (-ε) := by
    rintro ε z ⟨h1, A, B, hA, hB, h⟩
    exact ⟨h1, A, -B, hA, by rw [hq.neg_pow, hB], by linarith⟩
  refine Set.Subset.antisymm (fun z hz => ?_) (key 1)
  have := key _ z hz
  rwa [neg_neg] at this

/-- **Remark 7.1**, `p ≠ 0` even: `x^m, y^m ≥ 0` on the curve `x^m - y^m = 1`, and the exchange of
the axes, which preserves `x^m + y^m = 1`, carries it to a curve without a common point with it. So
the two curves are different. -/
theorem minus_family_even_num {m : ℚ} (hp : Even m.num) (hm : m ≠ 0) :
    (∀ z ∈ realLame m (-1), |z.re| ^ (m : ℝ) = 1 + |z.im| ^ (m : ℝ)) ∧
      (∀ z ∈ realLame m (-1), (⟨z.im, z.re⟩ : ℂ) ∉ realLame m (-1)) ∧
        realLame m (-1) ≠ realLame m 1 := by
  have h1 : ∀ z ∈ realLame m (-1), |z.re| ^ (m : ℝ) = 1 + |z.im| ^ (m : ℝ) := by
    rintro z ⟨-, A, B, hA, hB, h⟩
    rw [← (root_even hp).1 hA, ← (root_even hp).1 hB]; linarith
  have h2 : ∀ z ∈ realLame m (-1), (⟨z.im, z.re⟩ : ℂ) ∉ realLame m (-1) := fun z hz hz' => by
    have h3 := h1 z hz
    have h4 := h1 _ hz'
    simp only at h4
    linarith
  refine ⟨h1, h2, fun h => ?_⟩
  obtain ⟨x, -, -, hx⟩ := exists_half hm
  have h3 := swap_mem hx
  rw [← h] at hx h3
  exact h2 _ hx h3

end AstroidTower
