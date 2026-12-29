/-
"The Shadow Line", Definition 1.2: the hypersurfaces `HR` and `M_r` in `ℂHⁿ(-4)`, `n = m + 2`.

`M_r` is the set `Re ζ₀ = e^t sinh r`, and `HR = M_0`. These sets are orbits of the group of the
isometries `an τ β b` with `Re β₀ = 0` (`Mr_eq_orbit`); this is the subgroup of `AN` of codimension
one in the paper. The points of `M_r` have the distance `|r|` from `HR` (`Mr_dist`), and the points
of `ℂHⁿ` with this distance lie on `M_r` or on `M_{-r}` (`dist_Mr`).
-/
import Mathlib.Analysis.SpecialFunctions.Arsinh
import ShadowLine.SiegelModel

namespace ShadowLine

open Complex ComplexConjugate

variable {n m : ℕ}

/-! ### The hypersurfaces `HR` and `M_r` -/

/-- **Definition 1.2**: the hypersurface `M_r` of `ℂHⁿ(-4)`, `n = m + 2`, as a set of lifts. `HR` is
`M_0`. -/
def Mr (m : ℕ) (r : ℝ) : Set (Fin (m + 2 + 1) → ℂ) :=
  {z | ∃ (c : ℂ) (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ), ‖c‖ = 1 ∧ z = c • lift t ζ v ∧
    (ζ 0).re = Real.exp t * Real.sinh r}

/-- Through each point of `ℂHⁿ` passes exactly one of the hypersurfaces `M_r`, `r ∈ ℝ`. -/
theorem existsUnique_Mr {z : Fin (m + 2 + 1) → ℂ} (hz : form z z = -1) : ∃! r, z ∈ Mr m r := by
  obtain ⟨c, t, ζ, v, hc, rfl⟩ := exists_coords hz
  have he := Real.exp_pos t
  refine ⟨Real.arsinh ((ζ 0).re / Real.exp t), ⟨c, t, ζ, v, hc, rfl, ?_⟩, ?_⟩
  · rw [Real.sinh_arsinh]; field_simp
  · rintro r ⟨c', t', ζ', v', hc', h, h1⟩
    obtain ⟨rfl, rfl, rfl⟩ := coords_unique hc hc' h
    rw [h1, mul_div_cancel_left₀ _ he.ne', Real.arsinh_sinh]

lemma nsq_sub (a b : Fin (m + 1) → ℂ) : nsq (a - b) = nsq a + nsq b - 2 * (hip a b).re := by
  simp only [nsq, hip, re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Pi.sub_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]
  ring

lemma sq_le_nsq (a : Fin (m + 1) → ℂ) : (a 0).re ^ 2 ≤ nsq a := by
  have h1 : ‖a 0‖ ^ 2 ≤ nsq a :=
    Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ 0)
  have h2 : (a 0).re ^ 2 ≤ ‖a 0‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; nlinarith [mul_self_nonneg (a 0).im]
  exact h2.trans h1

/-- The real and the imaginary part of the form in the coordinates. -/
lemma form_lift_eq (t t' : ℝ) (ζ ζ' : Fin (m + 1) → ℂ) (v v' : ℝ) :
    form (lift t ζ v) (lift t' ζ' v') = ((Real.exp (-t) * Real.exp (-t') : ℝ) : ℂ) *
      (((-(Real.exp t ^ 2 + Real.exp t' ^ 2 + nsq (ζ - ζ')) / 2 : ℝ) : ℂ) +
        ((v - v' + (hip ζ ζ').im : ℝ) : ℂ) * I) := by
  rw [form_lift, nsq_sub]
  congr 1
  have h1 := re_add_im (hip ζ ζ')
  conv_lhs => rw [← h1]
  simp only [ucoord, map_add, map_mul, conj_ofReal, conj_I]
  push_cast; ring

lemma abs_le_hdist {z w : Fin (n + 1) → ℂ} {r : ℝ} (h : Real.cosh r ≤ ‖form z w‖) :
    |r| ≤ hdist z w := by
  rw [hdist, ← Real.arcosh_cosh (abs_nonneg r), Real.cosh_abs]
  exact (Real.arcosh_le_arcosh (Real.cosh_pos r) ((Real.cosh_pos r).trans_le h)).2 h

/-- **Definition 1.2**: `M_r` is equidistant to `HR`: every point of `M_r` has the distance `|r|`
from `HR`, and the distance is attained. -/
theorem Mr_dist {r : ℝ} {z : Fin (m + 2 + 1) → ℂ} (hz : z ∈ Mr m r) :
    IsLeast {d | ∃ w ∈ Mr m 0, d = hdist z w} |r| := by
  obtain ⟨c, t, ζ, v, hc, rfl, hr⟩ := hz
  have hEe := exp_neg_mul t
  have hc0 := Real.cosh_pos r
  have hcs := Real.cosh_sq r
  constructor
  · -- the nearest point
    set ζ' : Fin (m + 1) → ℂ := ζ - Pi.single 0 (((ζ 0).re : ℝ) : ℂ) with hζ'
    refine ⟨lift (t + Real.log (Real.cosh r)) ζ' (v + (hip ζ ζ').im),
      ⟨1, _, _, _, norm_one, (one_smul _ _).symm, by simp [hζ']⟩, ?_⟩
    have h1 : nsq (ζ - ζ') = (Real.exp t * Real.sinh r) ^ 2 := by
      rw [hζ', sub_sub_cancel, nsq, Finset.sum_eq_single 0]
      · rw [Pi.single_eq_same, hr, norm_real, Real.norm_eq_abs, sq_abs]
      · intro j _ hj; rw [Pi.single_eq_of_ne hj]; simp
      · simp
    have h2 : Real.exp (t + Real.log (Real.cosh r)) = Real.exp t * Real.cosh r := by
      rw [Real.exp_add, Real.exp_log hc0]
    have h3 : Real.exp (-(t + Real.log (Real.cosh r))) = Real.exp (-t) / Real.cosh r := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hc0, div_eq_mul_inv]
    have h4 : ‖form (c • lift t ζ v) (lift (t + Real.log (Real.cosh r)) ζ' (v + (hip ζ ζ').im))‖ =
        Real.cosh r := by
      rw [form_smul_left, norm_mul, RCLike.norm_conj, hc, one_mul, form_lift_eq, h1, h2, h3,
        sub_add_cancel_left, neg_add_cancel, ofReal_zero, zero_mul, add_zero, ← ofReal_mul,
        norm_real]
      have h5 : Real.exp (-t) * (Real.exp (-t) / Real.cosh r) * (-(Real.exp t ^ 2 +
          (Real.exp t * Real.cosh r) ^ 2 + (Real.exp t * Real.sinh r) ^ 2) / 2) =
            -Real.cosh r := by
        field_simp
        rw [hcs]
        linear_combination (-2 * (Real.exp (-t) * Real.exp t + 1) * (Real.sinh r ^ 2 + 1)) * hEe
      rw [h5, norm_neg, Real.norm_of_nonneg hc0.le]
    rw [hdist, h4, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg r)]
  · rintro d ⟨w, ⟨c', t', ζ', v', hc', rfl, hr'⟩, rfl⟩
    rw [Real.sinh_zero, mul_zero] at hr'
    have hEe' := exp_neg_mul t'
    refine abs_le_hdist ?_
    rw [form_smul_left, form_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hc, hc', one_mul,
      one_mul, form_lift_eq, norm_mul, norm_real,
      Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
    have h1 := abs_re_le_norm
      (((-(Real.exp t ^ 2 + Real.exp t' ^ 2 + nsq (ζ - ζ')) / 2 : ℝ) : ℂ) +
        ((v - v' + (hip ζ ζ').im : ℝ) : ℂ) * I)
    rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero] at h1
    have h2 := (neg_le_abs _).trans h1
    have h3 := sq_le_nsq (ζ - ζ')
    rw [Pi.sub_apply, sub_re, hr, hr', sub_zero] at h3
    have h4 : Real.exp t * Real.exp t' * Real.cosh r ≤
        -(-(Real.exp t ^ 2 + Real.exp t' ^ 2 + nsq (ζ - ζ')) / 2) := by
      nlinarith [sq_nonneg (Real.exp t * Real.cosh r - Real.exp t')]
    calc Real.cosh r = Real.exp (-t) * Real.exp (-t') *
          (Real.exp t * Real.exp t' * Real.cosh r) := by
          linear_combination (-(Real.exp (-t') * Real.exp t') * Real.cosh r) * hEe -
            Real.cosh r * hEe'
      _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans h2)
          (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le

/-- The points of `ℂHⁿ` with the distance `|r|` from `HR` are the points of `M_r` and `M_{-r}`. -/
theorem dist_Mr {r : ℝ} {z : Fin (m + 2 + 1) → ℂ} (hz : form z z = -1) :
    IsLeast {d | ∃ w ∈ Mr m 0, d = hdist z w} |r| ↔ z ∈ Mr m r ∨ z ∈ Mr m (-r) := by
  constructor
  · intro h
    obtain ⟨r', hr', -⟩ := existsUnique_Mr hz
    rcases abs_eq_abs.1 (h.unique (Mr_dist hr')) with h1 | h1
    · exact .inl (h1 ▸ hr')
    · exact .inr (by rw [h1, neg_neg]; exact hr')
  · rintro (h | h)
    · exact Mr_dist h
    · rw [← abs_neg]; exact Mr_dist h

/-! ### The group `AN` -/

/-- The element of `AN` that is the product of the dilation by `e^τ` and the Heisenberg translation
by `(β, b)`. It is given on `ℂ^{1,n}`. -/
noncomputable def an (τ : ℝ) (β : Fin (m + 1) → ℂ) (b : ℝ) (z : Fin (m + 2 + 1) → ℂ) :
    Fin (m + 2 + 1) → ℂ :=
  let U := (z 0 + z 1) / √2
  let W := (z 0 - z 1) / √2
  let Z : Fin (m + 1) → ℂ := fun j => z j.succ.succ
  siegel (Real.exp τ * U + hip β Z + ((nsq β / 2 : ℝ) + b * I) * (Real.exp (-τ) * W))
    (Z + (Real.exp (-τ) * W : ℂ) • β) (Real.exp (-τ) * W)

lemma an_siegel (τ : ℝ) (β : Fin (m + 1) → ℂ) (b : ℝ) (U W : ℂ) (Z : Fin (m + 1) → ℂ) :
    an τ β b (siegel U Z W) =
      siegel (Real.exp τ * U + hip β Z + ((nsq β / 2 : ℝ) + b * I) * (Real.exp (-τ) * W))
        (Z + (Real.exp (-τ) * W : ℂ) • β) (Real.exp (-τ) * W) := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
  have e0 : siegel U Z W 0 = (U + W) / √2 := rfl
  have e1 : siegel U Z W 1 = (U - W) / √2 := rfl
  have e2 : (fun j : Fin (m + 1) => siegel U Z W j.succ.succ) = Z := rfl
  have e3 : ((U + W) / √2 + (U - W) / √2) / √2 = U := by
    field_simp; rw [h2]; ring
  have e4 : ((U + W) / √2 - (U - W) / √2) / √2 = W := by
    field_simp; rw [h2]; ring
  simp only [an, e0, e1, e2, e3, e4]

lemma hip_add_right (a b c : Fin (m + 1) → ℂ) : hip a (b + c) = hip a b + hip a c := by
  simp only [hip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma hip_smul_right (c : ℂ) (a b : Fin (m + 1) → ℂ) : hip a (c • b) = c * hip a b := by
  simp only [hip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma hip_add_left (a b c : Fin (m + 1) → ℂ) : hip (a + b) c = hip a c + hip b c := by
  rw [← hip_conj, hip_add_right, map_add, hip_conj, hip_conj]

lemma hip_smul_left (c : ℂ) (a b : Fin (m + 1) → ℂ) : hip (c • a) b = conj c * hip a b := by
  rw [← hip_conj, hip_smul_right, map_mul, hip_conj]

/-- The elements of `AN` preserve the form. So they are isometries of `ℂHⁿ`. -/
theorem an_form (τ : ℝ) (β : Fin (m + 1) → ℂ) (b : ℝ) (z w : Fin (m + 2 + 1) → ℂ) :
    form (an τ β b z) (an τ β b w) = form z w := by
  obtain ⟨U, Z, W, rfl⟩ := siegel_surj z
  obtain ⟨U', Z', W', rfl⟩ := siegel_surj w
  have h : (Real.exp (-τ) : ℂ) * Real.exp τ = 1 := by exact_mod_cast exp_neg_mul τ
  rw [an_siegel, an_siegel, form_siegel, form_siegel]
  simp only [hip_add_left, hip_add_right, hip_smul_left, hip_smul_right, map_add, map_mul,
    conj_ofReal, conj_I, hip_conj, hip_self]
  push_cast at h ⊢
  linear_combination (-(conj U * W' + conj W * U')) * h

/-- `AN` in the horospherical coordinates. The base point `(0, 0, 0)` is mapped to the point
`(τ, β, b)`. That `AN` is a group and acts simply transitively is proved in
`ShadowLine/SolvableGroup.lean`. -/
theorem an_lift (τ t v b : ℝ) (β ζ : Fin (m + 1) → ℂ) :
    an τ β b (lift t ζ v) = lift (t + τ) ((Real.exp τ : ℂ) • ζ + β)
      (Real.exp τ ^ 2 * v + b + (hip β ((Real.exp τ : ℂ) • ζ)).im) := by
  have hE : Real.exp (-(t + τ)) = Real.exp (-t) * Real.exp (-τ) := by
    rw [neg_add, Real.exp_add]
  have hC : (Real.exp (-τ) : ℂ) * Real.exp τ = 1 := by exact_mod_cast exp_neg_mul τ
  have hn : nsq ((Real.exp τ : ℂ) • ζ + β) = Real.exp τ ^ 2 * nsq ζ + nsq β +
      2 * (hip β ((Real.exp τ : ℂ) • ζ)).re := by
    have h1 := nsq_sub β (-((Real.exp τ : ℂ) • ζ))
    have h2 : nsq (-((Real.exp τ : ℂ) • ζ)) = Real.exp τ ^ 2 * nsq ζ := by
      simp only [nsq, Pi.neg_apply, norm_neg, Pi.smul_apply, smul_eq_mul, norm_mul, norm_real,
        Real.norm_of_nonneg (Real.exp_pos τ).le, mul_pow, Finset.mul_sum]
    have h3 : hip β (-((Real.exp τ : ℂ) • ζ)) = -hip β ((Real.exp τ : ℂ) • ζ) := by
      rw [← neg_one_smul ℂ ((Real.exp τ : ℂ) • ζ), hip_smul_right, neg_one_mul]
    rw [sub_neg_eq_add, h2, h3, neg_re, add_comm β] at h1
    rw [h1]; ring
  have hh := re_add_im (hip β ((Real.exp τ : ℂ) • ζ))
  rw [hip_smul_right] at hh hn ⊢
  rw [lift, siegel_smul, an_siegel, lift, siegel_smul, hE]
  congr 1
  · rw [hip_smul_right, ucoord, ucoord, hn, Real.exp_add]
    push_cast at hh hC ⊢
    linear_combination (-(exp (-t) * (exp τ * ((nsq ζ : ℂ) / 2 + exp t ^ 2 / 2 + v * I) +
      hip β ζ))) * hC - exp (-t) * exp (-τ) * hh
  · push_cast at hC ⊢
    rw [smul_add, smul_smul, mul_assoc, hC, mul_one, mul_comm (exp (-(τ : ℂ)))]
  · push_cast; ring

/-- The composition in `AN`, on the points of `ℂHⁿ`. The elements with `Re β₀ = 0` form a
subgroup, `codimOne` in `ShadowLine/SolvableGroup.lean`. -/
theorem an_comp (τ τ' b b' t v : ℝ) (β β' ζ : Fin (m + 1) → ℂ) :
    an τ β b (an τ' β' b' (lift t ζ v)) = an (τ + τ') ((Real.exp τ : ℂ) • β' + β)
      (Real.exp τ ^ 2 * b' + b + (hip β ((Real.exp τ : ℂ) • β')).im) (lift t ζ v) := by
  rw [an_lift, an_lift, an_lift]
  have h1 : t + τ' + τ = t + (τ + τ') := by ring
  have h2 : (Real.exp τ : ℂ) • ((Real.exp τ' : ℂ) • ζ + β') + β =
      (Real.exp (τ + τ') : ℂ) • ζ + ((Real.exp τ : ℂ) • β' + β) := by
    rw [Real.exp_add]; push_cast; module
  rw [h1, h2]
  congr 1
  rw [Real.exp_add]
  simp only [hip_add_left, hip_add_right, hip_smul_left, hip_smul_right, conj_ofReal, add_im,
    im_ofReal_mul, ofReal_mul, mul_assoc]
  ring

/-- **Definition 1.2**: `M_r` is an orbit of the subgroup of `AN` of codimension one that is given
by `Re β₀ = 0`. -/
theorem Mr_eq_orbit (r : ℝ) : Mr m r = {z | ∃ (c : ℂ) (τ : ℝ) (β : Fin (m + 1) → ℂ) (b : ℝ),
    ‖c‖ = 1 ∧ (β 0).re = 0 ∧
      z = c • an τ β b (lift 0 (Pi.single 0 ((Real.sinh r : ℝ) : ℂ)) 0)} := by
  ext z
  constructor
  · rintro ⟨c, t, ζ, v, hc, rfl, hr⟩
    refine ⟨c, t, ζ - (Real.exp t : ℂ) • Pi.single 0 ((Real.sinh r : ℝ) : ℂ),
      v - (hip (ζ - (Real.exp t : ℂ) • Pi.single 0 ((Real.sinh r : ℝ) : ℂ))
        ((Real.exp t : ℂ) • Pi.single 0 ((Real.sinh r : ℝ) : ℂ))).im, hc, ?_, ?_⟩
    · rw [Pi.sub_apply, sub_re, hr, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, re_ofReal_mul,
        ofReal_re, sub_self]
    · rw [an_lift, zero_add, mul_zero, zero_add, add_sub_cancel, sub_add_cancel]
  · rintro ⟨c, τ, β, b, hc, hβ, rfl⟩
    refine ⟨c, _, _, _, hc, by rw [an_lift], ?_⟩
    rw [Pi.add_apply, add_re, hβ, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, re_ofReal_mul,
      ofReal_re, add_zero, zero_add]

end ShadowLine
