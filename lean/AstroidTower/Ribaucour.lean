/-
"The Astroid Tower", Lemma 5.4: a sinusoidal spiral of index `n` that rolls on a Ribaucour curve of
index `2n - 1` keeps its pole on the directrix.

Follows the check in the paper, read in the other direction. The definition of the Ribaucour curve
gives `cos τ = k yⁿ` for the tangent angle `τ` and the distance `y` from the directrix. The spiral
of the size `k^(-1/n)`, turned so that its radius vector to the contact point is perpendicular to
the directrix, then has the radius `y`, the tangent `e^{iτ}` and the same arc length.
-/
import AstroidTower.Spirals

namespace AstroidTower

open Complex Set
open scoped Real

/-- An arc of a Ribaucour curve of index `m` with the real axis as directrix. The curve `β` is
parametrized by arc length and has the tangent angle `τ`. The normal up to the directrix has the
length `y / cos τ`, `y = Im β`, and the radius of curvature `-1/τ'` is `2/(m+1)` times this normal.
It is positive when the centre of curvature is on the side of the directrix. The equation is
written for the curvature: `-τ' = (m+1)/2 · cos τ / y`. -/
structure RibaucourArc (β : ℝ → ℂ) (τ : ℝ → ℝ) (m : ℝ) (J : Set ℝ) : Prop where
  tangent : ∀ s ∈ J, HasDerivAt β (exp (τ s * I)) s
  curvature : ∀ s ∈ J, HasDerivAt τ (-((m + 1) / 2 * (Real.cos (τ s) / (β s).im))) s
  height : ∀ s ∈ J, 0 < (β s).im
  normal : ∀ s ∈ J, 0 < Real.cos (τ s)

/-- The curve `γ` rolls on the curve `β`, which is parametrized by arc length. At the time `s` the
plane of `γ` is moved by `z ↦ e^{iα(s)} z + p(s)`. The point of `γ` with the parameter `ω(s)` is
then at the contact point `β(s)`, and the two curves are run through with the same velocity there,
so they have a common tangent and equal arc lengths. The origin of the plane of `γ` is at `p(s)`. -/
structure Rolls (γ β : ℝ → ℂ) (ω α : ℝ → ℝ) (p : ℝ → ℂ) (J : Set ℝ) : Prop where
  contact : ∀ s ∈ J, exp (α s * I) * γ (ω s) + p s = β s
  velocity : ∀ s ∈ J, ∃ v, HasDerivAt (fun x => γ (ω x)) v s ∧ HasDerivAt β (exp (α s * I) * v) s

/-- The first integral of a Ribaucour curve of index `2n - 1`: `cos τ = k yⁿ`. -/
lemma RibaucourArc.first_integral {β : ℝ → ℂ} {τ : ℝ → ℝ} {n : ℝ} {J : Set ℝ}
    (h : RibaucourArc β τ (2 * n - 1) J) (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hne : J.Nonempty) :
    ∃ k, 0 < k ∧ ∀ s ∈ J, Real.cos (τ s) = k * (β s).im ^ n := by
  have hd : ∀ s ∈ J, HasDerivAt (fun s => Real.cos (τ s) * (β s).im ^ (-n)) 0 s := by
    intro s hs
    have hy := h.height s hs
    have h1 : HasDerivAt (fun s => (β s).im) (Real.sin (τ s)) s := by
      have := (imCLM.hasFDerivAt.comp_hasDerivAt s (h.tangent s hs))
      simpa [Function.comp_def, exp_ofReal_mul_I_im] using this
    refine ((h.curvature s hs).cos.fun_mul (h1.rpow_const (p := -n) (.inl hy.ne'))).congr_deriv ?_
    rw [Real.rpow_sub_one hy.ne']
    field_simp
    ring
  obtain ⟨s₀, h0⟩ := hne
  refine ⟨Real.cos (τ s₀) * (β s₀).im ^ (-n),
    mul_pos (h.normal s₀ h0) (Real.rpow_pos_of_pos (h.height s₀ h0) _), fun s hs => ?_⟩
  have hc := hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) h0 hs
  have hy := h.height s hs
  rw [hc, Real.rpow_neg hy.le, mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hy n).ne', mul_one]

/-- The unit circle is a Ribaucour curve of index 1, as the paper says after Lemma 5.4. -/
lemma circle_ribaucour : RibaucourArc (fun s => exp ((π / 2 - s : ℝ) * I)) (fun s => -s) 1
    (Ioo (-(π / 2)) (π / 2)) := by
  have him : ∀ s : ℝ, (exp ((π / 2 - s : ℝ) * I)).im = Real.cos s := fun s => by
    rw [exp_ofReal_mul_I_im, Real.sin_pi_div_two_sub]
  have hc : ∀ s ∈ Ioo (-(π / 2)) (π / 2), 0 < Real.cos s := fun s hs => Real.cos_pos_of_mem_Ioo hs
  refine ⟨fun s _ => ?_, fun s hs => ?_, fun s hs => by rw [him]; exact hc s hs,
    fun s hs => by rw [Real.cos_neg]; exact hc s hs⟩
  · have h1 := (((hasDerivAt_id s).const_sub (π / 2)).ofReal_comp.mul_const I).cexp
    refine h1.congr_deriv ?_
    have e : ((π / 2 - s : ℝ) : ℂ) * I = π / 2 * I + ((-s : ℝ) : ℂ) * I := by push_cast; ring
    simp only [id]
    rw [e, Complex.exp_add, exp_pi_div_two_mul_I]
    push_cast
    linear_combination (-exp (-(s : ℂ) * I)) * I_mul_I
  · refine (hasDerivAt_neg s).congr_deriv ?_
    rw [him, Real.cos_neg, div_self (hc s hs).ne']
    norm_num

/-- **Lemma 5.4** (cross-tower morphism). On every arc of a Ribaucour curve of index `2n - 1`,
`n ≠ 0`, a sinusoidal spiral `rⁿ = cos nω` of a suitable size `c` rolls, from a suitable position,
in such a way that its pole `p(s)` stays on the directrix. The pole is always the foot of the
perpendicular from the contact point. -/
theorem spiral_rolls_on_ribaucour {β : ℝ → ℂ} {τ : ℝ → ℝ} {n : ℝ} {J : Set ℝ} (hn : n ≠ 0)
    (h : RibaucourArc β τ (2 * n - 1) J) (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hne : J.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∃ (ω α : ℝ → ℝ) (p : ℝ → ℂ), Rolls (fun x => c * spiral n x) β ω α p J ∧
      ∀ s ∈ J, 0 < Real.cos (n * ω s) ∧ (p s).im = 0 ∧ (p s).re = (β s).re := by
  obtain ⟨k, hk, hint⟩ := h.first_integral hJ hJc hne
  have hω : ∀ s, n * (τ s / n) = τ s := fun s => mul_div_cancel₀ _ hn
  -- the radius of the spiral is `y`
  have hr : ∀ s ∈ J, k ^ (-(1 / n)) * Real.cos (τ s) ^ (1 / n) = (β s).im := by
    intro s hs
    have hy := h.height s hs
    rw [hint s hs, Real.mul_rpow hk.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le,
      mul_one_div_cancel hn, Real.rpow_one, ← mul_assoc, ← Real.rpow_add hk, neg_add_cancel,
      Real.rpow_zero, one_mul]
  have he : ∀ s ∈ J, (((k ^ (-(1 / n)) : ℝ) : ℂ) * spiral n (τ s / n)) =
      (β s).im * exp ((τ s / n : ℝ) * I) := fun s hs => by
    rw [spiral, hω, ← mul_assoc, ← ofReal_mul, hr s hs]
  have hturn : ∀ x : ℝ, exp ((π / 2 - x : ℝ) * I) * exp (x * I) = I := by
    intro x
    rw [← Complex.exp_add, ← add_mul, ← ofReal_add, sub_add_cancel]
    push_cast
    exact exp_pi_div_two_mul_I
  refine ⟨k ^ (-(1 / n)), Real.rpow_pos_of_pos hk _, fun s => τ s / n, fun s => π / 2 - τ s / n,
    fun s => ((β s).re : ℂ), ⟨fun s hs => ?_, fun s hs => ?_⟩,
    fun s hs => ⟨by rw [hω]; exact h.normal s hs, ofReal_im _, ofReal_re _⟩⟩
  · rw [he s hs]
    calc _ = (β s).im * (exp ((π / 2 - τ s / n : ℝ) * I) * exp ((τ s / n : ℝ) * I)) + (β s).re := by
          ring
      _ = β s := by rw [hturn, add_comm, re_add_im]
  · have hy : ((β s).im : ℂ) ≠ 0 := ofReal_ne_zero.2 (h.height s hs).ne'
    have hc : ((Real.cos (τ s) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (h.normal s hs).ne'
    have h1 : HasDerivAt (fun s => τ s / n) (-(Real.cos (τ s) / (β s).im)) s :=
      ((h.curvature s hs).div_const n).congr_deriv (by field_simp; ring)
    have h2 := ((hasDerivAt_spiral hn (ω := τ s / n) (by rw [hω]; exact h.normal s hs)).scomp s
      h1).const_mul ((k ^ (-(1 / n)) : ℝ) : ℂ)
    have e := he s hs
    refine ⟨_, h2, (h.tangent s hs).congr_deriv ?_⟩
    rw [hω, real_smul]
    have h3 := hturn (τ s / n)
    generalize exp ((π / 2 - τ s / n : ℝ) * I) = A at h3 ⊢
    generalize exp ((τ s / n : ℝ) * I) = B at h3 e ⊢
    generalize spiral n (τ s / n) = S at e ⊢
    generalize exp (τ s * I) = E
    generalize ((k ^ (-(1 / n)) : ℝ) : ℂ) = c at e ⊢
    push_cast at hc ⊢
    calc E = -(I * I) * E := by rw [I_mul_I]; ring
      _ = -(I * E) * (A * B) := by rw [h3]; ring
      _ = -(I * E) * A * (((β s).im * B) / (β s).im) := by field_simp
      _ = -(I * E) * A * ((c * S) / (β s).im) := by rw [e]
      _ = _ := by field_simp

end AstroidTower
