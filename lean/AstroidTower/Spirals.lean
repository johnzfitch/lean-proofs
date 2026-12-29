/-
"The Astroid Tower", Proposition 5.1 (the monomial tower) and Remark 5.2: Maclaurin's substitution
`ρ' = ρ^n`, `ω' = nω`, the sinusoidal spirals `ρ^n = cos nω`, the six named members, the inversion
`n ↔ -n`, the proportional angle, the length of one loop, the Cassinoids, and the central force.

The proposition is quoted from Loria in the paper, without proof. The loop length is reduced to the
Beta integral by `t = (1 + sin x)/2`.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Distributions.Beta
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

namespace AstroidTower

open Complex MeasureTheory Set Filter Topology
open scoped Real

/-- Maclaurin's construction: in a polar equation, given as a set `P` of pairs `(ρ', ω')`, put
`ρ' = ρ^n` and `ω' = nω`. The angle `ω` runs over all of `ℝ`. -/
def maclaurin (n : ℝ) (P : Set (ℝ × ℝ)) : Set ℂ :=
  {z | ∃ ρ ω : ℝ, 0 < ρ ∧ (ρ ^ n, n * ω) ∈ P ∧ z = ρ * exp (ω * I)}

/-- The polar equation `ρ = cos ω` of the circle of diameter 1 through the pole. -/
def circlePolar : Set (ℝ × ℝ) := {q | q.1 = Real.cos q.2}

/-- The sinusoidal spiral `ρ^n = cos nω`, obtained from the circle `ρ' = cos ω'`. The pole, which
belongs to the closed loops for `n > 0`, is left out. -/
def sinSpiral (n : ℝ) : Set ℂ := maclaurin n circlePolar

lemma mem_sinSpiral {n : ℝ} {z : ℂ} : z ∈ sinSpiral n ↔
    ∃ ρ ω : ℝ, 0 < ρ ∧ ρ ^ n = Real.cos (n * ω) ∧ z = ρ * exp (ω * I) := Iff.rfl

lemma polar_re (ρ ω : ℝ) : (ρ * exp (ω * I) : ℂ).re = ρ * Real.cos ω := by
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma polar_im (ρ ω : ℝ) : (ρ * exp (ω * I) : ℂ).im = ρ * Real.sin ω := by
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

lemma exists_polar {z : ℂ} (hz : z ≠ 0) : ∃ ρ ω : ℝ, 0 < ρ ∧ -π < ω ∧ ω ≤ π ∧
    z = ρ * exp (ω * I) :=
  ⟨‖z‖, arg z, norm_pos_iff.2 hz, neg_pi_lt_arg z, arg_le_pi z, (norm_mul_exp_arg_mul_I z).symm⟩

lemma polar_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (ω : ℝ) : (ρ * exp (ω * I) : ℂ) ≠ 0 :=
  mul_ne_zero (by exact_mod_cast hρ.ne') (exp_ne_zero _)

/-- For an integer `n` the spiral is the pull-back of the circle `|z|² = Re z`, without the pole,
along `z ↦ zⁿ`. -/
theorem sinSpiral_int {n : ℤ} :
    sinSpiral n = {z : ℂ | z ≠ 0 ∧ normSq (z ^ n) = (z ^ n).re} := by
  have key : ∀ ρ ω : ℝ, 0 < ρ → ((normSq ((ρ * exp (ω * I) : ℂ) ^ n) = ((ρ * exp (ω * I)) ^ n).re) ↔
      ρ ^ (n : ℝ) = Real.cos (n * ω)) := by
    intro ρ ω hρ
    have hρn : 0 < ρ ^ n := zpow_pos hρ n
    have e : (ρ * exp (ω * I) : ℂ) ^ n = ((ρ ^ n : ℝ) : ℂ) * exp ((n * ω : ℝ) * I) := by
      rw [mul_zpow, ← Complex.exp_int_mul]; push_cast; ring_nf
    rw [e, polar_re, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, Real.rpow_intCast]
    constructor
    · intro h
      have : ρ ^ n * ρ ^ n = ρ ^ n * Real.cos (n * ω) := by linarith
      exact mul_left_cancel₀ hρn.ne' this
    · intro h; rw [← h]; ring
  ext z
  rw [mem_sinSpiral]
  constructor
  · rintro ⟨ρ, ω, hρ, h, rfl⟩
    exact ⟨polar_ne_zero hρ ω, (key ρ ω hρ).2 h⟩
  · rintro ⟨hz, h⟩
    obtain ⟨ρ, ω, hρ, -, -, rfl⟩ := exists_polar hz
    exact ⟨ρ, ω, hρ, (key ρ ω hρ).1 h, rfl⟩

/-! ### The six named members -/

/-- `n = -1`: the line `x = 1`. -/
theorem spiral_line : sinSpiral (-1) = {z | z.re = 1} := by
  ext z
  rw [mem_sinSpiral, mem_ofPred_eq]
  have key : ∀ ρ ω : ℝ, 0 < ρ → (ρ ^ (-1 : ℝ) = Real.cos (-1 * ω) ↔ ρ * Real.cos ω = 1) := by
    intro ρ ω hρ
    rw [Real.rpow_neg_one, neg_one_mul, Real.cos_neg, inv_eq_iff_eq_inv]
    constructor
    · intro h; rw [h]; refine inv_mul_cancel₀ fun h0 => ?_
      rw [h0, inv_zero] at h; exact hρ.ne' h
    · intro h; exact eq_inv_of_mul_eq_one_left h
  constructor
  · rintro ⟨ρ, ω, hρ, h, rfl⟩
    rw [polar_re]; exact (key ρ ω hρ).1 h
  · intro h
    obtain ⟨ρ, ω, hρ, -, -, rfl⟩ := exists_polar (z := z) (by rintro rfl; simp at h)
    rw [polar_re] at h
    exact ⟨ρ, ω, hρ, (key ρ ω hρ).2 h, rfl⟩

/-- `n = 1`: the circle `x² + y² = x`, without the pole. -/
theorem spiral_circle : sinSpiral 1 = {z | z.re ^ 2 + z.im ^ 2 = z.re} \ {0} := by
  ext z
  rw [mem_sinSpiral, Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
  have key : ∀ ρ ω : ℝ, 0 < ρ → (ρ ^ (1 : ℝ) = Real.cos (1 * ω) ↔
      (ρ * Real.cos ω) ^ 2 + (ρ * Real.sin ω) ^ 2 = ρ * Real.cos ω) := by
    intro ρ ω hρ
    rw [Real.rpow_one, one_mul]
    have e : (ρ * Real.cos ω) ^ 2 + (ρ * Real.sin ω) ^ 2 = ρ * ρ := by
      linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq ω
    rw [e, mul_right_inj' hρ.ne']
  constructor
  · rintro ⟨ρ, ω, hρ, h, rfl⟩
    rw [polar_re, polar_im]; exact ⟨(key ρ ω hρ).1 h, polar_ne_zero hρ ω⟩
  · rintro ⟨h, hz⟩
    obtain ⟨ρ, ω, hρ, -, -, rfl⟩ := exists_polar hz
    rw [polar_re, polar_im] at h
    exact ⟨ρ, ω, hρ, (key ρ ω hρ).2 h, rfl⟩

/-- `n = 2`: Bernoulli's lemniscate `(x² + y²)² = x² - y²`, without the pole. -/
theorem spiral_lemniscate :
    sinSpiral 2 = {z | (z.re ^ 2 + z.im ^ 2) ^ 2 = z.re ^ 2 - z.im ^ 2} \ {0} := by
  ext z
  rw [mem_sinSpiral, Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
  have key : ∀ ρ ω : ℝ, 0 < ρ → (ρ ^ (2 : ℝ) = Real.cos (2 * ω) ↔
      ((ρ * Real.cos ω) ^ 2 + (ρ * Real.sin ω) ^ 2) ^ 2 =
        (ρ * Real.cos ω) ^ 2 - (ρ * Real.sin ω) ^ 2) := by
    intro ρ ω hρ
    have e1 : ((ρ * Real.cos ω) ^ 2 + (ρ * Real.sin ω) ^ 2) ^ 2 = ρ ^ 2 * ρ ^ 2 := by
      have : (ρ * Real.cos ω) ^ 2 + (ρ * Real.sin ω) ^ 2 = ρ ^ 2 := by
        linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq ω
      rw [this]; ring
    have e2 : (ρ * Real.cos ω) ^ 2 - (ρ * Real.sin ω) ^ 2 = ρ ^ 2 * Real.cos (2 * ω) := by
      rw [Real.cos_two_mul']; ring
    rw [e1, e2, mul_right_inj' (pow_ne_zero 2 hρ.ne'), Real.rpow_two]
  constructor
  · rintro ⟨ρ, ω, hρ, h, rfl⟩
    rw [polar_re, polar_im]; exact ⟨(key ρ ω hρ).1 h, polar_ne_zero hρ ω⟩
  · rintro ⟨h, hz⟩
    obtain ⟨ρ, ω, hρ, -, -, rfl⟩ := exists_polar hz
    rw [polar_re, polar_im] at h
    exact ⟨ρ, ω, hρ, (key ρ ω hρ).2 h, rfl⟩

/-- `n = -2`: the equilateral hyperbola `x² - y² = 1`. -/
theorem spiral_hyperbola : sinSpiral (-2) = {z | z.re ^ 2 - z.im ^ 2 = 1} := by
  ext z
  rw [mem_sinSpiral, mem_ofPred_eq]
  have key : ∀ ρ ω : ℝ, 0 < ρ → (ρ ^ (-2 : ℝ) = Real.cos (-2 * ω) ↔
      (ρ * Real.cos ω) ^ 2 - (ρ * Real.sin ω) ^ 2 = 1) := by
    intro ρ ω hρ
    have e2 : (ρ * Real.cos ω) ^ 2 - (ρ * Real.sin ω) ^ 2 = ρ ^ 2 * Real.cos (2 * ω) := by
      rw [Real.cos_two_mul']; ring
    have h2 : (ρ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hρ.ne'
    rw [e2, Real.rpow_neg hρ.le, Real.rpow_two, neg_mul, Real.cos_neg]
    constructor
    · intro h; rw [← h]; exact mul_inv_cancel₀ h2
    · intro h; exact (eq_inv_of_mul_eq_one_right h).symm
  constructor
  · rintro ⟨ρ, ω, hρ, h, rfl⟩
    rw [polar_re, polar_im]; exact (key ρ ω hρ).1 h
  · intro h
    obtain ⟨ρ, ω, hρ, -, -, rfl⟩ := exists_polar (z := z) (by rintro rfl; norm_num at h)
    rw [polar_re, polar_im] at h
    exact ⟨ρ, ω, hρ, (key ρ ω hρ).2 h, rfl⟩

lemma cos_half_sq (ω : ℝ) : Real.cos (ω / 2) ^ 2 = (1 + Real.cos ω) / 2 := by
  have h := Real.cos_two_mul (ω / 2)
  rw [show 2 * (ω / 2) = ω by ring] at h; linarith

/-- `n = 1/2`: the cardioid `(x² + y² - x/2)² = (x² + y²)/4`, without the pole. -/
theorem spiral_cardioid : sinSpiral (1 / 2) =
    {z | (z.re ^ 2 + z.im ^ 2 - z.re / 2) ^ 2 = (z.re ^ 2 + z.im ^ 2) / 4} \ {0} := by
  have hr : ∀ ρ ω : ℝ, (ρ * Real.cos ω) ^ 2 + (ρ * Real.sin ω) ^ 2 = ρ ^ 2 := fun ρ ω => by
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq ω
  ext z
  rw [mem_sinSpiral, Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨ρ, ω, hρ, h, rfl⟩
    refine ⟨?_, polar_ne_zero hρ ω⟩
    rw [polar_re, polar_im, hr]
    rw [← Real.sqrt_eq_rpow, one_div_mul_eq_div] at h
    have h2 : ρ = (1 + Real.cos ω) / 2 := by rw [← cos_half_sq, ← h, Real.sq_sqrt hρ.le]
    have h3 : ρ ^ 2 - ρ * Real.cos ω / 2 = ρ / 2 := by
      have : Real.cos ω = 2 * ρ - 1 := by linarith
      rw [this]; ring
    rw [h3]; ring
  · rintro ⟨h, hz⟩
    obtain ⟨ρ, ω, hρ, h1, h2, rfl⟩ := exists_polar hz
    refine ⟨ρ, ω, hρ, ?_, rfl⟩
    rw [polar_re, polar_im, hr] at h
    have h3 : (ρ - (1 + Real.cos ω) / 2) * (ρ + (1 - Real.cos ω) / 2) = 0 := by
      have : ρ ^ 2 * ((ρ - (1 + Real.cos ω) / 2) * (ρ + (1 - Real.cos ω) / 2)) = 0 := by
        linear_combination h
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hρ.ne')
    have h4 : ρ = (1 + Real.cos ω) / 2 := by
      have := Real.cos_le_one ω
      rcases mul_eq_zero.1 h3 with h | h <;> linarith
    have h5 : 0 ≤ Real.cos (ω / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [← Real.sqrt_eq_rpow, one_div_mul_eq_div, h4, ← cos_half_sq, Real.sqrt_sq h5]

/-- `n = -1/2`: the parabola `y² = 4(1 - x)`, with focus at the pole. -/
theorem spiral_parabola : sinSpiral (-(1 / 2)) = {z | z.im ^ 2 = 4 * (1 - z.re)} := by
  have hr : ∀ ρ ω : ℝ, (ρ * Real.cos ω) ^ 2 + (ρ * Real.sin ω) ^ 2 = ρ ^ 2 := fun ρ ω => by
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq ω
  have ha : ∀ ω : ℝ, -(1 / 2) * ω = -(ω / 2) := fun ω => by ring
  ext z
  rw [mem_sinSpiral, mem_ofPred_eq]
  constructor
  · rintro ⟨ρ, ω, hρ, h, rfl⟩
    rw [polar_re, polar_im]
    rw [Real.rpow_neg hρ.le, ← Real.sqrt_eq_rpow, ha, Real.cos_neg] at h
    have h1 : ρ * ((1 + Real.cos ω) / 2) = 1 := by
      rw [← cos_half_sq, ← h, inv_pow, Real.sq_sqrt hρ.le]; exact mul_inv_cancel₀ hρ.ne'
    have h2 : ρ * Real.cos ω = 2 - ρ := by linarith
    have h3 := hr ρ ω
    rw [h2] at h3 ⊢
    linarith
  · intro h
    obtain ⟨ρ, ω, hρ, h1, h2, rfl⟩ := exists_polar (z := z) (by rintro rfl; norm_num at h)
    refine ⟨ρ, ω, hρ, ?_, rfl⟩
    rw [polar_re, polar_im] at h
    have h3 := hr ρ ω
    have h4 : (2 - ρ * Real.cos ω) ^ 2 = ρ ^ 2 := by linarith
    have h5 : ρ * Real.cos ω ≤ 1 := by nlinarith [sq_nonneg (ρ * Real.sin ω)]
    have h6 : 2 - ρ * Real.cos ω = ρ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h <;> linarith
    have h7 : 0 ≤ Real.cos (ω / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h8 : ρ * Real.cos (ω / 2) ^ 2 = 1 := by rw [cos_half_sq]; linarith
    rw [Real.rpow_neg hρ.le, ← Real.sqrt_eq_rpow, ha, Real.cos_neg, ← Real.sqrt_inv,
      inv_eq_of_mul_eq_one_right h8, Real.sqrt_sq h7]

/-! ### Inversion -/

/-- **Proposition 5.1**: the inversion `z ↦ 1/z̄` in the unit circle maps the spiral of index `n`
onto the spiral of index `-n`. -/
theorem spiral_inversion (n : ℝ) :
    (fun z : ℂ => (starRingEnd ℂ z)⁻¹) '' sinSpiral n = sinSpiral (-n) := by
  have key : ∀ (m : ℝ) (z : ℂ), z ∈ sinSpiral m → (starRingEnd ℂ z)⁻¹ ∈ sinSpiral (-m) := by
    rintro m z ⟨ρ, ω, hρ, h, rfl⟩
    refine ⟨ρ⁻¹, ω, inv_pos.2 hρ, ?_, ?_⟩
    · change ρ⁻¹ ^ (-m) = Real.cos (-m * ω)
      rw [Real.inv_rpow hρ.le, Real.rpow_neg hρ.le, inv_inv, neg_mul, Real.cos_neg]; exact h
    · rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, conj_I,
        mul_inv, ← Complex.exp_neg]
      push_cast; ring_nf
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩; exact key n w hw
  · intro hz
    refine ⟨(starRingEnd ℂ z)⁻¹, by simpa using key (-n) z hz, ?_⟩
    simp

/-! ### Cassinoids -/

/-- **Proposition 5.1**: for `n ≥ 1` the pull-back of the circle `|w - aⁿ| = c` along `z ↦ zⁿ` is
the Cassinoid with the `n` foci `ζ a`, `ζⁿ = 1`: the points for which the product of the distances
to the foci is `c`. For a circle with any centre see `cassinoid_general` in `TwoTowers.lean`. -/
theorem cassinoid {n : ℕ} (hn : 0 < n) (a : ℂ) (c : ℝ) : {z : ℂ | z ^ n ∈ Metric.sphere (a ^ n) c} =
    {z : ℂ | ∏ ζ ∈ Polynomial.nthRootsFinset n (1 : ℂ), dist z (ζ * a) = c} := by
  ext z
  have h := (Complex.isPrimitiveRoot_exp n hn.ne').pow_sub_pow_eq_prod_sub_mul (x := z) (y := a) hn
  rw [mem_ofPred_eq, mem_ofPred_eq, Metric.mem_sphere, dist_eq_norm, h, norm_prod]
  simp only [dist_eq_norm]

/-- The Cassinoid of `cassinoid` has `n` different foci when `a ≠ 0`. -/
theorem cassinoid_foci {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0) :
    ((fun ζ : ℂ => ζ * a) '' (Polynomial.nthRootsFinset n (1 : ℂ) : Set ℂ)).ncard = n := by
  rw [Set.ncard_image_of_injective _ (mul_left_injective₀ ha), Set.ncard_coe_finset,
    (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset]

/-! ### The proportional angle -/

/-- The branch `ω ↦ (cos nω)^{1/n} e^{iω}` of the spiral. -/
noncomputable def spiral (n ω : ℝ) : ℂ :=
  ((Real.cos (n * ω) ^ (1 / n) : ℝ) : ℂ) * exp (ω * I)

lemma spiral_mem {n ω : ℝ} (hn : n ≠ 0) (h : 0 < Real.cos (n * ω)) : spiral n ω ∈ sinSpiral n :=
  ⟨_, ω, Real.rpow_pos_of_pos h _, by
    change (Real.cos (n * ω) ^ (1 / n)) ^ n = Real.cos (n * ω)
    rw [← Real.rpow_mul h.le, one_div_mul_cancel hn, Real.rpow_one], rfl⟩

/-- Every point of the spiral lies on this branch. -/
theorem sinSpiral_eq_image {n : ℝ} (hn : n ≠ 0) :
    sinSpiral n = spiral n '' {ω | 0 < Real.cos (n * ω)} := by
  ext z
  constructor
  · rintro ⟨ρ, ω, hρ, h, rfl⟩
    have h : ρ ^ n = Real.cos (n * ω) := h
    refine ⟨ω, ?_, ?_⟩
    · change 0 < Real.cos (n * ω)
      rw [← h]; exact Real.rpow_pos_of_pos hρ n
    · rw [spiral, ← h, ← Real.rpow_mul hρ.le, mul_one_div_cancel hn, Real.rpow_one]
  · rintro ⟨ω, h, rfl⟩
    exact spiral_mem hn h

/-- **Proposition 5.1**, Fagnano's problem of the proportional angle: the tangent of the spiral at
the polar angle `ω` is a positive multiple of `i e^{inω}` times the radius vector. So the angle from
the radius vector to the tangent is `π/2 + nω`, and the angle to the normal is `n` times the polar
angle. -/
theorem hasDerivAt_spiral {n ω : ℝ} (hn : n ≠ 0) (h : 0 < Real.cos (n * ω)) :
    HasDerivAt (spiral n)
      (((Real.cos (n * ω))⁻¹ : ℝ) * (I * exp ((n * ω : ℝ) * I)) * spiral n ω) ω := by
  have h1 : HasDerivAt (fun ω : ℝ => Real.cos (n * ω)) (-Real.sin (n * ω) * n) ω := by
    simpa using ((hasDerivAt_id ω).const_mul n).cos
  have h2 := (h1.rpow_const (p := 1 / n) (Or.inl h.ne')).ofReal_comp
  have h3 : HasDerivAt (fun ω : ℝ => exp (ω * I)) (exp (ω * I) * I) ω := by
    simpa using ((hasDerivAt_id (ω : ℂ)).mul_const I).cexp.comp_ofReal
  refine (h2.mul h3).congr_deriv ?_
  have hc : ((Real.cos (n * ω) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have e : Real.cos (n * ω) ^ (1 / n - 1) = Real.cos (n * ω) ^ (1 / n) / Real.cos (n * ω) := by
    rw [Real.rpow_sub h, Real.rpow_one]
  rw [e, spiral, Complex.exp_mul_I ((n * ω : ℝ) : ℂ), ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [ofReal_mul, ofReal_div, ofReal_inv, ofReal_neg, ofReal_one]
  generalize ((Real.cos (n * ω) : ℝ) : ℂ) = c at *
  generalize ((Real.sin (n * ω) : ℝ) : ℂ) = s
  generalize ((Real.cos (n * ω) ^ (1 / n) : ℝ) : ℂ) = r
  field_simp
  linear_combination -(r * s) * I_sq

/-- The speed of the branch is `(cos nω)^{1/n - 1}`. -/
lemma norm_deriv_spiral {n ω : ℝ} (hn : n ≠ 0) (h : 0 < Real.cos (n * ω)) :
    ‖deriv (spiral n) ω‖ = Real.cos (n * ω) ^ (1 / n - 1) := by
  rw [(hasDerivAt_spiral hn h).deriv, norm_mul, norm_mul, norm_mul, norm_I, one_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, spiral, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h).le,
    Real.norm_of_nonneg (Real.rpow_nonneg h.le _), Real.rpow_sub h, Real.rpow_one,
    div_eq_inv_mul (Real.cos (n * ω) ^ (1 / n))]

/-! ### The length of a loop -/

/-- For `a > 0` the power `cos^(a-1)` is integrable on `(-π/2, π/2)`, with integral
`√π Γ(a/2)/Γ(a/2 + 1/2)`. -/
lemma integral_cos_rpow {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => Real.cos x ^ (a - 1)) (Ioo (-(π / 2)) (π / 2)) ∧
      ∫ x in Ioo (-(π / 2)) (π / 2), Real.cos x ^ (a - 1) =
        √π * Real.Gamma (a / 2) / Real.Gamma (a / 2 + 1 / 2) := by
  set α := a / 2 with hα
  have hα0 : 0 < α := by positivity
  set f : ℝ → ℝ := fun x => (1 + Real.sin x) / 2 with hf
  set g : ℝ → ℝ := fun t => t ^ (α - 1) * (1 - t) ^ (α - 1) with hg
  have hd : ∀ x ∈ Ioo (-(π / 2)) (π / 2), HasDerivWithinAt f (Real.cos x / 2)
      (Ioo (-(π / 2)) (π / 2)) x := fun x _ =>
    (((Real.hasDerivAt_sin x).const_add 1).div_const 2).hasDerivWithinAt
  have hinj : InjOn f (Ioo (-(π / 2)) (π / 2)) := by
    intro x hx y hy hxy
    have : Real.sin x = Real.sin y := by simp only [hf] at hxy; linarith
    exact Real.injOn_sin (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) this
  have himg : f '' Ioo (-(π / 2)) (π / 2) = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hs : Real.sin x < Real.sin (π / 2) :=
        Real.strictMonoOn_sin (Ioo_subset_Icc_self hx) ⟨by linarith [Real.pi_pos], le_rfl⟩ hx.2
      have hs' : Real.sin (-(π / 2)) < Real.sin x :=
        Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩ (Ioo_subset_Icc_self hx) hx.1
      rw [Real.sin_neg, Real.sin_pi_div_two] at hs'
      rw [Real.sin_pi_div_two] at hs
      exact ⟨by simp only [hf]; linarith, by simp only [hf]; linarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨Real.arcsin (2 * t - 1), ⟨Real.neg_pi_div_two_lt_arcsin.2 (by linarith),
        Real.arcsin_lt_pi_div_two.2 (by linarith)⟩, ?_⟩
      simp only [hf]
      rw [Real.sin_arcsin (by linarith) (by linarith)]; ring
  have hcos : ∀ x ∈ Ioo (-(π / 2)) (π / 2), |Real.cos x / 2| • g (f x) =
      (2 : ℝ) ^ (1 - a) * Real.cos x ^ (a - 1) := by
    intro x hx
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
    have h1 : f x * (1 - f x) = (Real.cos x / 2) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; simp only [hf]
      linear_combination -(1 / 4 : ℝ) * Real.sin_sq_add_cos_sq x
    have h2 : f x ∈ Ioo (0 : ℝ) 1 := himg ▸ mem_image_of_mem f hx
    have hc2 : 0 < Real.cos x / 2 := by positivity
    rw [abs_of_pos hc2, smul_eq_mul, hg]
    simp only
    rw [← Real.mul_rpow h2.1.le (by linarith [h2.2]), h1, ← Real.rpow_mul hc2.le]
    nth_rw 1 [← Real.rpow_one (Real.cos x / 2)]
    rw [← Real.rpow_add hc2, Real.div_rpow hc.le two_pos.le,
      show 1 + 2 * (α - 1) = a - 1 by rw [hα]; ring, show 1 - a = -(a - 1) by ring,
      Real.rpow_neg two_pos.le]
    ring
  have hbc : IntervalIntegrable
      (fun t : ℝ => (t : ℂ) ^ ((α : ℂ) - 1) * (1 - (t : ℂ)) ^ ((α : ℂ) - 1)) volume 0 1 :=
    betaIntegral_convergent (by simpa) (by simpa)
  have hge : ∀ t ∈ Ioo (0 : ℝ) 1, (t : ℂ) ^ ((α : ℂ) - 1) * (1 - (t : ℂ)) ^ ((α : ℂ) - 1) =
      ((g t : ℝ) : ℂ) := by
    intro t ht
    rw [hg]
    push_cast [Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow (by linarith [ht.2] : 0 ≤ 1 - t)]
    rfl
  have hgi : IntegrableOn g (Ioo 0 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbc
    have h2 := (integrableOn_congr_fun hge measurableSet_Ioo).1 hbc
    exact h2.re.congr (ae_of_all _ fun t => by simp)
  have hgv : ∫ t in Ioo (0 : ℝ) 1, g t = Real.Gamma α * Real.Gamma α / Real.Gamma a := by
    have h1 := ProbabilityTheory.beta_eq_betaIntegralReal α α hα0 hα0
    rw [ProbabilityTheory.beta, betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Ioc_eq_integral_Ioo.symm, setIntegral_congr_fun measurableSet_Ioo hge,
      integral_complex_ofReal, Complex.ofReal_re, show α + α = a by rw [hα]; ring] at h1
    exact h1.symm
  have h2a : (0 : ℝ) < 2 ^ (1 - a) := Real.rpow_pos_of_pos two_pos _
  have hint : IntegrableOn (fun x => (2 : ℝ) ^ (1 - a) * Real.cos x ^ (a - 1))
      (Ioo (-(π / 2)) (π / 2)) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj] at hgi
    exact (integrableOn_congr_fun hcos measurableSet_Ioo).1 hgi
  refine ⟨?_, ?_⟩
  · have := hint.const_mul ((2 : ℝ) ^ (1 - a))⁻¹
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ h2a.ne', one_mul]
  · have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj g
    rw [himg, hgv, setIntegral_congr_fun measurableSet_Ioo hcos, integral_const_mul] at h
    have h3 := Real.Gamma_mul_Gamma_add_half α
    rw [show 2 * α = a by rw [hα]; ring] at h3
    have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have hG2 : 0 < Real.Gamma (α + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [eq_div_iff hG2.ne']
    refine mul_left_cancel₀ h2a.ne' ?_
    rw [← mul_assoc, ← h, div_mul_eq_mul_div, div_eq_iff hG.ne', mul_assoc, h3]
    ring

/-- The length of the loop of the spiral over `|ω| ≤ π/(2n)`: the integral of the speed. -/
noncomputable def loopLength (n : ℝ) : ℝ :=
  ∫ ω in (-(π / (2 * n)))..(π / (2 * n)), ‖deriv (spiral n) ω‖

/-- For `n > 0` the branch over `|ω| ≤ π/(2n)` is a loop: it starts and ends at the pole. -/
lemma spiral_loop {n : ℝ} (hn : 0 < n) :
    spiral n (-(π / (2 * n))) = 0 ∧ spiral n (π / (2 * n)) = 0 := by
  have h : n * (π / (2 * n)) = π / 2 := by field_simp
  simp [spiral, h, Real.zero_rpow (inv_ne_zero hn.ne')]

/-- **Proposition 5.1**, the length of one loop for `n > 0`:
`(√π/n) Γ(1/(2n)) / Γ(1/2 + 1/(2n))`. The speed is integrable, though not bounded for `n > 1`. -/
theorem loopLength_eq {n : ℝ} (hn : 0 < n) :
    IntervalIntegrable (fun ω => ‖deriv (spiral n) ω‖) volume (-(π / (2 * n))) (π / (2 * n)) ∧
      loopLength n =
        √π / n * Real.Gamma (1 / (2 * n)) / Real.Gamma (1 / 2 + 1 / (2 * n)) := by
  have hb : -(π / (2 * n)) ≤ π / (2 * n) := by
    have : 0 < π / (2 * n) := by positivity
    linarith
  obtain ⟨h1, h2⟩ := integral_cos_rpow (a := 1 / n) (by positivity)
  have hle : -(π / 2) ≤ π / 2 := by linarith [Real.pi_pos]
  have hcong : ∀ ω ∈ Ioo (-(π / (2 * n))) (π / (2 * n)),
      Real.cos (n * ω) ^ (1 / n - 1) = ‖deriv (spiral n) ω‖ := by
    intro ω hω
    refine (norm_deriv_spiral hn.ne' (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)).symm
    · have := mul_lt_mul_of_pos_left hω.1 hn
      rwa [mul_neg, show n * (π / (2 * n)) = π / 2 by field_simp] at this
    · have := mul_lt_mul_of_pos_left hω.2 hn
      rwa [show n * (π / (2 * n)) = π / 2 by field_simp] at this
  have e1 : -(π / 2) / n = -(π / (2 * n)) := by field_simp
  have e2 : π / 2 / n = π / (2 * n) := by field_simp
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hle] at h1
  have h3 := h1.comp_mul_left (c := n)
  rw [e1, e2] at h3
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb] at h3 ⊢
    exact (integrableOn_congr_fun hcong measurableSet_Ioo).1 h3
  · have h4 := intervalIntegral.integral_comp_mul_left (a := -(π / (2 * n))) (b := π / (2 * n))
      (fun x => Real.cos x ^ (1 / n - 1)) hn.ne'
    rw [mul_neg, show n * (π / (2 * n)) = π / 2 by field_simp,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo, h2,
      intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcong] at h4
    rw [loopLength, intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo, h4,
      smul_eq_mul, show 1 / n / 2 = 1 / (2 * n) by field_simp, add_comm (1 / (2 * n))]
    ring

/-! ### Remark 5.2: the central force -/

/-- The inverse radius `u = 1/r` of the spiral. -/
noncomputable def invRadius (n ω : ℝ) : ℝ := (Real.cos (n * ω) ^ (1 / n))⁻¹

/-- **Remark 5.2**: `u'' + u = (n+1) u^(2n+1)` for the inverse radius of `r^n = cos nω`. -/
theorem binet_spiral {n ω : ℝ} (hn : n ≠ 0) (h : 0 < Real.cos (n * ω)) :
    deriv (deriv (invRadius n)) ω + invRadius n ω = (n + 1) * invRadius n ω ^ (2 * n + 1) := by
  have hopen : ∀ᶠ x in 𝓝 ω, 0 < Real.cos (n * x) := by
    have : Continuous fun x => Real.cos (n * x) := by fun_prop
    exact this.continuousAt.eventually (lt_mem_nhds h)
  have hu : ∀ x, 0 < Real.cos (n * x) → invRadius n x = Real.cos (n * x) ^ (-1 / n) := by
    intro x hx
    rw [invRadius, ← Real.rpow_neg hx.le, neg_div]
  have hc : ∀ x, HasDerivAt (fun ω : ℝ => Real.cos (n * ω)) (-Real.sin (n * x) * n) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul n).cos
  have hs : ∀ x, HasDerivAt (fun ω : ℝ => Real.sin (n * ω)) (Real.cos (n * x) * n) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul n).sin
  have hd1 : ∀ x, 0 < Real.cos (n * x) → HasDerivAt (invRadius n)
      (Real.sin (n * x) * Real.cos (n * x) ^ (-1 / n - 1)) x := by
    intro x hx
    have h1 := (hc x).rpow_const (p := -1 / n) (Or.inl hx.ne')
    have h2 : invRadius n =ᶠ[𝓝 x] fun x => Real.cos (n * x) ^ (-1 / n) := by
      have : Continuous fun x => Real.cos (n * x) := by fun_prop
      filter_upwards [this.continuousAt.eventually (lt_mem_nhds hx)] with y hy using hu y hy
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    field_simp
  have hd2 : deriv (invRadius n) =ᶠ[𝓝 ω]
      fun x => Real.sin (n * x) * Real.cos (n * x) ^ (-1 / n - 1) := by
    filter_upwards [hopen] with x hx using (hd1 x hx).deriv
  rw [hd2.deriv_eq,
    ((hs ω).fun_mul ((hc ω).rpow_const (p := -1 / n - 1) (Or.inl h.ne'))).deriv, hu ω h,
    ← Real.rpow_mul h.le]
  set C := Real.cos (n * ω) with hC
  have e1 : C ^ (-1 / n - 1) = C ^ (-1 / n) / C := by rw [Real.rpow_sub h, Real.rpow_one]
  have e2 : C ^ (-1 / n - 1 - 1) = C ^ (-1 / n) / C ^ 2 := by
    rw [Real.rpow_sub h, Real.rpow_sub h, Real.rpow_one]; field_simp
  have e3 : C ^ (-1 / n * (2 * n + 1)) = C ^ (-1 / n) / C ^ 2 := by
    rw [show -1 / n * (2 * n + 1) = -1 / n - 2 by field_simp; ring, Real.rpow_sub h, Real.rpow_two]
  have hsq : Real.sin (n * ω) ^ 2 = 1 - C ^ 2 := by rw [hC, Real.sin_sq]
  rw [e1, e2, e3]
  field_simp
  linear_combination (n + 1) * hsq

/-- **Remark 5.2**, the force. Let a point move on the spiral, `z(t) = r(ω(t)) e^{iω(t)}`, with
constant areal velocity, `r² ω' = h`; `force_on_spiral` in `TwoTowers.lean` derives this from the
assumption that the force points toward the pole. Then the acceleration
is `-h² (n+1) r^{-(2n+3)}` times the unit vector `e^{iω}` from the pole: the force is proportional
to `(n+1) r^{-(2n+3)}`, attractive for `n > -1` and zero for `n = -1`. -/
theorem central_force {n h t : ℝ} {ω : ℝ → ℝ} (hn : n ≠ 0)
    (hpos : ∀ᶠ s in 𝓝 t, 0 < Real.cos (n * ω s))
    (hω : ∀ᶠ s in 𝓝 t, HasDerivAt ω (h / (Real.cos (n * ω s) ^ (1 / n)) ^ 2) s) :
    deriv (deriv fun s => spiral n (ω s)) t =
      -(h ^ 2 * (n + 1) * (Real.cos (n * ω t) ^ (1 / n)) ^ (-(2 * n + 3)) : ℝ) *
        exp (ω t * I) := by
  have hexp : ∀ x : ℝ, HasDerivAt (fun x : ℝ => exp (((n + 1) * x : ℝ) * I))
      (((n + 1 : ℝ) : ℂ) * I * exp (((n + 1) * x : ℝ) * I)) x := by
    intro x
    have h1 := (((hasDerivAt_id (x : ℂ)).const_mul ((n + 1 : ℝ) : ℂ)).mul_const I).cexp.comp_ofReal
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · simp only [id]; push_cast; ring
    · simp only [id]; push_cast; ring_nf
  have hd1 : deriv (fun s => spiral n (ω s)) =ᶠ[𝓝 t] fun s =>
      (h : ℂ) * I * (((Real.cos (n * ω s) ^ (-1 / n - 1) : ℝ) : ℂ) *
        exp (((n + 1) * ω s : ℝ) * I)) := by
    filter_upwards [hpos, hω] with s hs hs'
    have h1 := (hasDerivAt_spiral hn hs).scomp s hs'
    have h2 : deriv (fun s => spiral n (ω s)) s = _ := h1.deriv
    rw [h2, Complex.real_smul, spiral]
    have e1 : Real.cos (n * ω s) ^ (-1 / n - 1) =
        (Real.cos (n * ω s) ^ (1 / n))⁻¹ / Real.cos (n * ω s) := by
      rw [Real.rpow_sub hs, Real.rpow_one, neg_div, Real.rpow_neg hs.le]
    have e2 : exp (((n + 1) * ω s : ℝ) * I) = exp ((n * ω s : ℝ) * I) * exp (ω s * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hc : ((Real.cos (n * ω s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hr : ((Real.cos (n * ω s) ^ (1 / n) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos hs _).ne'
    rw [e1, e2]
    simp only [ofReal_div, ofReal_inv, ofReal_pow]
    field_simp
  have hs := hpos.self_of_nhds
  have hs' := hω.self_of_nhds
  have hc1 : HasDerivAt (fun x : ℝ => Real.cos (n * x)) (-Real.sin (n * ω t) * n) (ω t) := by
    simpa using ((hasDerivAt_id (ω t)).const_mul n).cos
  have h3 := (((hc1.rpow_const (p := -1 / n - 1) (Or.inl hs.ne')).ofReal_comp).fun_mul
    (hexp (ω t))).scomp t hs'
  have h4 : HasDerivAt (fun s => (h : ℂ) * I * (((Real.cos (n * ω s) ^ (-1 / n - 1) : ℝ) : ℂ) *
        exp (((n + 1) * ω s : ℝ) * I))) _ t := h3.const_mul ((h : ℂ) * I)
  rw [hd1.deriv_eq, h4.deriv]
  set C := Real.cos (n * ω t) with hC
  set S := Real.sin (n * ω t) with hS
  have hr : 0 < C ^ (1 / n) := Real.rpow_pos_of_pos hs _
  have e1 : C ^ (-1 / n - 1) = (C ^ (1 / n))⁻¹ / C := by
    rw [Real.rpow_sub hs, Real.rpow_one, neg_div, Real.rpow_neg hs.le]
  have e2 : C ^ (-1 / n - 1 - 1) = (C ^ (1 / n))⁻¹ / C ^ 2 := by
    rw [Real.rpow_sub hs, e1, Real.rpow_one]; field_simp
  have e3 : (C ^ (1 / n)) ^ (-(2 * n + 3)) = ((C ^ (1 / n)) ^ 3)⁻¹ / C ^ 2 := by
    have h5 : (C ^ (1 / n)) ^ n = C := by
      rw [← Real.rpow_mul hs.le, one_div_mul_cancel hn, Real.rpow_one]
    rw [Real.rpow_neg hr.le, Real.rpow_add hr, mul_comm 2 n, Real.rpow_mul hr.le, h5, Real.rpow_two,
      show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp
  have e4 : exp (((n + 1) * ω t : ℝ) * I) = (C + S * I) * exp (ω t * I) := by
    rw [hC, hS, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hCS : (C : ℂ) ^ 2 + (S : ℂ) ^ 2 = 1 := by
    rw [hC, hS]; exact_mod_cast Real.cos_sq_add_sin_sq (n * ω t)
  have hc : (C : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hr' : ((C ^ (1 / n) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [e1, e2, e3, e4, Complex.real_smul]
  generalize C ^ (1 / n) = r at *
  push_cast
  field_simp
  linear_combination (h ^ 2 * (n + 1) * (I * S * C + 1) : ℂ) * I_sq +
    (h ^ 2 * (n + 1) * I ^ 2 : ℂ) * hCS

end AstroidTower
