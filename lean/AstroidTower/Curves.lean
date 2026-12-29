/-
"The Astroid Tower": the plane curves of the paper as subsets of `ℂ`. The Lamé curves
`|x|^r + |y|^r = 1`, the regular hypocycloids as traces of a rolling circle, the two-mode Laurent
map `w_ν(z) = ((ν-1)z + z^{1-ν})/ν` and its image of the unit circle (first sentence of
Proposition 5.2), and the astroid as cubic cover of the circle and as the four-cusped hypocycloid.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace AstroidTower

open Complex

/-- The Lamé curve `|x|^r + |y|^r = 1` with equal semi-axes, in the plane `ℂ`. -/
def lameCurve (r : ℝ) : Set ℂ := {z | |z.re| ^ r + |z.im| ^ r = 1}

/-- The regular astroid `|x|^(2/3) + |y|^(2/3) = 1`. -/
def astroid : Set ℂ := lameCurve (2 / 3)

/-- A circle of radius `r` rolls without slipping inside a fixed circle of radius `R` about `0`.
When the contact point is at the angle `θ`, the moving centre is `(R - r) e^{iθ}`. The arc `R θ`
covered on the fixed circle has the same length as the arc `r ψ` covered on the moving circle, so
the traced point, at `R` for `θ = 0`, is at the angle `θ - ψ = θ - R θ / r` as seen from the moving
centre. -/
noncomputable def rolling (R r θ : ℝ) : ℂ :=
  (R - r) * exp (θ * I) + r * exp ((θ - R * θ / r : ℝ) * I)

/-- The regular hypocycloid with `ν` cusps on the unit circle: the trace for `R = 1`, `r = 1/ν`. -/
noncomputable def hypocycloid (ν : ℕ) : Set ℂ := Set.range (rolling 1 (1 / ν))

/-- The two-mode Laurent map `w_ν(z) = ((ν-1) z + z^{1-ν})/ν`. -/
noncomputable def laurent (ν : ℕ) (z : ℂ) : ℂ := ((ν - 1) * z + z ^ (1 - ν : ℤ)) / ν

lemma mem_circle_iff {z : ℂ} : z ∈ Metric.sphere (0 : ℂ) 1 ↔ ∃ θ : ℝ, exp (θ * I) = z := by
  rw [mem_sphere_zero_iff_norm]
  exact Complex.norm_eq_one_iff z

lemma laurent_exp {ν : ℕ} (hν : ν ≠ 0) (θ : ℝ) :
    laurent ν (exp (θ * I)) = rolling 1 (1 / ν) θ := by
  have h : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  rw [laurent, rolling, ← Complex.exp_int_mul]
  push_cast
  have e : (1 - (ν : ℂ)) * (θ * I) = (θ - 1 * θ / (1 / ν)) * I := by field_simp
  rw [e]
  field_simp

/-- **Proposition 5.2**, first sentence: `w_ν` maps the circle `|z| = 1` onto the `ν`-cusped
hypocycloid. -/
theorem laurent_image {ν : ℕ} (hν : ν ≠ 0) :
    laurent ν '' Metric.sphere 0 1 = hypocycloid ν := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨θ, rfl⟩ := mem_circle_iff.1 hz
    exact ⟨θ, (laurent_exp hν θ).symm⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨exp (θ * I), mem_circle_iff.2 ⟨θ, rfl⟩, laurent_exp hν θ⟩

/-! ### The astroid -/

lemma exists_cube (x : ℝ) : ∃ u : ℝ, u ^ 3 = x := by
  have h : ∀ y : ℝ, 0 ≤ y → ∃ u : ℝ, u ^ 3 = y := fun y hy =>
    ⟨y ^ (1 / 3 : ℝ), by rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num⟩
  rcases le_total 0 x with hx | hx
  · exact h x hx
  · obtain ⟨u, hu⟩ := h (-x) (by linarith)
    exact ⟨-u, by rw [Odd.neg_pow (by decide), hu, neg_neg]⟩

lemma abs_cube_rpow (u : ℝ) : |u ^ 3| ^ (2 / 3 : ℝ) = u ^ 2 := by
  rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg u)]
  norm_num

/-- The cubic cover: `(u, v) ↦ (u³, v³)` maps the unit circle onto the astroid. -/
theorem astroid_eq_cubes :
    astroid = (fun z : ℂ => (⟨z.re ^ 3, z.im ^ 3⟩ : ℂ)) '' Metric.sphere 0 1 := by
  ext w
  constructor
  · intro hw
    obtain ⟨u, hu⟩ := exists_cube w.re
    obtain ⟨v, hv⟩ := exists_cube w.im
    refine ⟨⟨u, v⟩, ?_, Complex.ext hu hv⟩
    have h : |w.re| ^ (2 / 3 : ℝ) + |w.im| ^ (2 / 3 : ℝ) = 1 := hw
    rw [← hu, ← hv, abs_cube_rpow, abs_cube_rpow] at h
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) one_pos.le, Complex.sq_norm,
      Complex.normSq_mk]
    linarith
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) one_pos.le, Complex.sq_norm,
      Complex.normSq_apply] at hz
    change |z.re ^ 3| ^ (2 / 3 : ℝ) + |z.im ^ 3| ^ (2 / 3 : ℝ) = 1
    rw [abs_cube_rpow, abs_cube_rpow]
    linarith

/-- On the unit circle `w₄ = ¼(3z + z⁻³)` is `cos³ θ + i sin³ θ`. -/
theorem laurent_four_exp (θ : ℝ) :
    laurent 4 (exp (θ * I)) = ⟨Real.cos θ ^ 3, Real.sin θ ^ 3⟩ := by
  have h1 : exp (θ * I) ^ (1 - (4 : ℕ) : ℤ) = (exp ((3 * θ : ℝ) * I))⁻¹ := by
    rw [← Complex.exp_int_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
  rw [laurent, h1, ← Complex.exp_neg]
  have e : -(((3 * θ : ℝ) : ℂ) * I) = ((-(3 * θ) : ℝ) : ℂ) * I := by push_cast; ring
  rw [e]
  apply Complex.ext
  · have : ∀ a b : ℂ, ((((4 : ℕ) : ℂ) - 1) * a + b) / ((4 : ℕ) : ℂ) =
        ((3 / 4 : ℝ) : ℂ) * a + ((1 / 4 : ℝ) : ℂ) * b := by intro a b; push_cast; ring
    rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_three_mul]
    ring
  · have : ∀ a b : ℂ, ((((4 : ℕ) : ℂ) - 1) * a + b) / ((4 : ℕ) : ℂ) =
        ((3 / 4 : ℝ) : ℂ) * a + ((1 / 4 : ℝ) : ℂ) * b := by intro a b; push_cast; ring
    rw [this, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_three_mul]
    ring

/-- The parametrization `(cos³ θ, sin³ θ)` of the astroid. -/
theorem astroid_eq_range : astroid = Set.range fun θ : ℝ =>
    (⟨Real.cos θ ^ 3, Real.sin θ ^ 3⟩ : ℂ) := by
  rw [astroid_eq_cubes]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨θ, rfl⟩ := mem_circle_iff.1 hz
    exact ⟨θ, by simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨exp (θ * I), mem_circle_iff.2 ⟨θ, rfl⟩, by
      simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]⟩

/-- The astroid is the hypocycloid with four cusps (Proposition 5.2, the case `ν = 4`). -/
theorem astroid_eq_hypocycloid : astroid = hypocycloid 4 := by
  rw [astroid_eq_range, ← laurent_image (by norm_num : (4 : ℕ) ≠ 0)]
  ext w
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨exp (θ * I), mem_circle_iff.2 ⟨θ, rfl⟩, laurent_four_exp θ⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨θ, rfl⟩ := mem_circle_iff.1 hz
    exact ⟨θ, (laurent_four_exp θ).symm⟩

end AstroidTower
