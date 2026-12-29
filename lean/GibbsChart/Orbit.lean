/-
"Softmax Beyond the Simplex", Lemma 9.16: the curvature of an orthogonal orbit.

A curve `u` in a Euclidean space with `‖u t‖ = ‖u 0‖` satisfies `⟪u 0, u t⟫ = ‖u 0‖² - ‖u t - u
0‖²/2`. For a curve that is `C²` at `0` this gives the first and second derivative at `0` and the
expansion with a cubic remainder; the orbit `u t = ρ(g t) v` is the case of the lemma. For the orbit
of a one-parameter group `exp(t D)` with a skew operator `D` the remainder is bounded by a multiple
of `t⁴`, which is used in Proposition 9.21.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace GibbsChart

open scoped InnerProductSpace Topology
open Asymptotics Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a sphere, `⟪u, w⟫ = ‖u‖² - ‖w - u‖² / 2`. -/
lemma inner_eq_of_norm_eq {u w : H} (h : ‖w‖ = ‖u‖) :
    ⟪u, w⟫_ℝ = ‖u‖ ^ 2 - 1 / 2 * ‖w - u‖ ^ 2 := by
  have h1 := norm_sub_sq_real w u
  rw [h, real_inner_comm] at h1
  linarith

/-- The first order remainder of a curve that is `C²` at `0` is quadratic. -/
lemma sub_linear_isBigO {u : ℝ → H} (hu : ContDiffAt ℝ 2 u 0) :
    (fun t => u t - u 0 - t • deriv u 0) =O[𝓝 0] fun t => t ^ 2 := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (deriv u t) t := by
    filter_upwards [hu.eventually (by simp)] with t ht
    exact (ht.differentiableAt (by simp)).hasDerivAt
  have h2 : DifferentiableAt ℝ (deriv u) 0 :=
    (hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  obtain ⟨C, hC⟩ := h2.isBigO_sub.bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and hC)
  refine IsBigO.of_bound C (Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => ?_⟩)
  rw [Real.dist_eq, sub_zero] at ht
  have h3 : ∀ s ∈ Metric.closedBall (0 : ℝ) |t|,
      HasDerivWithinAt (fun s => u s - s • deriv u 0) (deriv u s - deriv u 0)
        (Metric.closedBall 0 |t|) s := fun s hs => by
    have hs' : dist s 0 < ε := lt_of_le_of_lt hs ht
    have := ((hball hs').1.fun_sub ((hasDerivAt_id' s).smul_const (deriv u 0))).hasDerivWithinAt
      (s := Metric.closedBall (0 : ℝ) |t|)
    rwa [one_smul] at this
  have h4 : ∀ s ∈ Metric.closedBall (0 : ℝ) |t|, ‖deriv u s - deriv u 0‖ ≤ C * |t| := fun s hs => by
    have hs' : dist s 0 < ε := lt_of_le_of_lt hs ht
    have h5 := (hball hs').2
    rw [sub_zero, Real.norm_eq_abs] at h5
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
    refine h5.trans ?_
    rcases eq_or_ne s 0 with rfl | hs0
    · have h6 : 0 ≤ C * |t| := by
        rcases eq_or_ne t 0 with rfl | ht0
        · simp
        · have h7 := (hball (y := t) (by rwa [Real.dist_eq, sub_zero])).2
          rw [sub_zero, Real.norm_eq_abs] at h7
          exact (norm_nonneg _).trans h7
      simpa using h6
    · have h7 : 0 ≤ C := by
        have h8 := (norm_nonneg _).trans h5
        exact nonneg_of_mul_nonneg_left h8 (abs_pos.2 hs0)
      exact mul_le_mul_of_nonneg_left hs h7
  have h5 := (convex_closedBall (0 : ℝ) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le h3 h4
    (Metric.mem_closedBall_self (abs_nonneg t)) (by simp : t ∈ Metric.closedBall (0 : ℝ) |t|)
  rw [zero_smul, sub_zero, sub_zero, Real.norm_eq_abs] at h5
  rw [norm_pow, Real.norm_eq_abs, pow_two, ← mul_assoc]
  convert h5 using 2
  abel

/-- The curvature of a curve on a sphere: for `u` of class `C²` at `0` with constant norm, the
function `f t = ⟪u 0, u t⟫` has `f'(0) = 0`, `f''(0) = -‖u'(0)‖²`, and
`f t = ‖u 0‖² - t²/2 ‖u'(0)‖² + O(t³)`. -/
theorem sphere_curvature {u : ℝ → H} (hu : ContDiffAt ℝ 2 u 0) (hn : ∀ t, ‖u t‖ = ‖u 0‖) :
    deriv (fun t => ⟪u 0, u t⟫_ℝ) 0 = 0 ∧
      deriv (deriv fun t => ⟪u 0, u t⟫_ℝ) 0 = -‖deriv u 0‖ ^ 2 ∧
      (fun t => ⟪u 0, u t⟫_ℝ - (‖u 0‖ ^ 2 - t ^ 2 / 2 * ‖deriv u 0‖ ^ 2)) =O[𝓝 0]
        fun t => t ^ 3 := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (deriv u t) t := by
    filter_upwards [hu.eventually (by simp)] with t ht
    exact (ht.differentiableAt (by simp)).hasDerivAt
  have h2 : DifferentiableAt ℝ (deriv u) 0 :=
    (hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have h3 : (fun t => ⟪u 0, u t⟫_ℝ) = fun t => ‖u 0‖ ^ 2 - 1 / 2 * ⟪u t - u 0, u t - u 0⟫_ℝ := by
    funext t; rw [inner_eq_of_norm_eq (hn t), real_inner_self_eq_norm_sq]
  have h4 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => ⟪u 0, u t⟫_ℝ)
      (-⟪u t - u 0, deriv u t⟫_ℝ) t := by
    filter_upwards [h1] with t ht
    have h5 := ht.sub_const (u 0)
    have h6 := ((h5.inner ℝ h5).const_mul (1 / 2 : ℝ)).const_sub (‖u 0‖ ^ 2)
    rw [h3]
    convert h6 using 1
    rw [real_inner_comm (deriv u t)]; ring
  have h5 : deriv (fun t => ⟪u 0, u t⟫_ℝ) =ᶠ[𝓝 0] fun t => -⟪u t - u 0, deriv u t⟫_ℝ := by
    filter_upwards [h4] with t ht; exact ht.deriv
  refine ⟨by rw [h5.eq_of_nhds]; simp, ?_, ?_⟩
  · rw [h5.deriv_eq]
    have h6 := ((h1.self_of_nhds.sub_const (u 0)).inner ℝ h2.hasDerivAt).fun_neg
    rw [h6.deriv, sub_self, inner_zero_left, zero_add, real_inner_self_eq_norm_sq]
  · have h6 : (fun t => ⟪u 0, u t⟫_ℝ - (‖u 0‖ ^ 2 - t ^ 2 / 2 * ‖deriv u 0‖ ^ 2)) = fun t =>
        -(1 / 2 * ⟪u t - u 0 - t • deriv u 0, u t - u 0 + t • deriv u 0⟫_ℝ) := by
      funext t
      rw [inner_eq_of_norm_eq (hn t), ← real_inner_self_eq_norm_sq (deriv u 0)]
      generalize u t - u 0 = w
      rw [← real_inner_self_eq_norm_sq w]
      simp only [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm w (deriv u 0)]
      ring
    have h7 := sub_linear_isBigO hu
    have h8 : (fun t => u t - u 0 + t • deriv u 0) =O[𝓝 0] fun t : ℝ => t := by
      have e1 : (fun t => u t - u 0) =O[𝓝 0] fun t : ℝ => t := by
        simpa using h1.self_of_nhds.differentiableAt.isBigO_sub
      have e2 : (fun t : ℝ => t • deriv u 0) =O[𝓝 0] fun t : ℝ => t :=
        IsBigO.of_bound ‖deriv u 0‖ (Eventually.of_forall fun t => by
          rw [norm_smul, mul_comm])
      exact e1.add e2
    rw [h6]
    have h9 : (fun t => ⟪u t - u 0 - t • deriv u 0, u t - u 0 + t • deriv u 0⟫_ℝ) =O[𝓝 0]
        fun t : ℝ => t ^ 2 * t :=
      (IsBigO.of_bound (g := fun t => ‖u t - u 0 - t • deriv u 0‖ * ‖u t - u 0 + t • deriv u 0‖)
        1 (Eventually.of_forall fun t => by
          rw [one_mul, norm_mul, norm_norm, norm_norm]
          exact norm_inner_le_norm _ _)).trans (h7.norm_left.mul h8.norm_left)
    refine ((h9.const_mul_left (1 / 2)).neg_left).congr_right fun t => by ring

/-- Lemma 9.16 (curvature of an orthogonal orbit): let `U t = ρ(g(t))` be a curve of orthogonal
operators with `U 0 = 1`, of class `C²` at `0`, `X = U'(0)`, and `f t = ⟪v, U t v⟫`. Then
`f'(0) = 0`, `f''(0) = -‖X v‖² ≤ 0`, which is zero exactly if `X v = 0`, and
`f t = ‖v‖² - t²/2 ‖X v‖² + O(t³)`. The curve `U` is the composite of the representation with the
curve in the group; only this composite enters. -/
theorem orbit_curvature {U : ℝ → H →L[ℝ] H} (hU : ContDiffAt ℝ 2 U 0) (h0 : U 0 = 1)
    (ho : ∀ t x, ‖U t x‖ = ‖x‖) (v : H) :
    deriv (fun t => ⟪v, U t v⟫_ℝ) 0 = 0 ∧
      deriv (deriv fun t => ⟪v, U t v⟫_ℝ) 0 = -‖deriv U 0 v‖ ^ 2 ∧
      deriv (deriv fun t => ⟪v, U t v⟫_ℝ) 0 ≤ 0 ∧
      (deriv (deriv fun t => ⟪v, U t v⟫_ℝ) 0 = 0 ↔ deriv U 0 v = 0) ∧
      (fun t => ⟪v, U t v⟫_ℝ - (‖v‖ ^ 2 - t ^ 2 / 2 * ‖deriv U 0 v‖ ^ 2)) =O[𝓝 0]
        fun t => t ^ 3 := by
  have h1 : ContDiffAt ℝ 2 (fun t => U t v) 0 := hU.clm_apply contDiffAt_const
  have h2 : deriv (fun t => U t v) 0 = deriv U 0 v := by
    have h3 := (hU.differentiableAt (by simp)).hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) v)
    rw [h3.deriv]; simp
  have h3 : U 0 v = v := by rw [h0]; rfl
  have h4 := sphere_curvature h1 fun t => by rw [ho, ho]
  rw [h2, h3] at h4
  refine ⟨h4.1, h4.2.1, ?_, ?_, h4.2.2⟩
  · rw [h4.2.1]; exact neg_nonpos.2 (sq_nonneg _)
  · rw [h4.2.1, neg_eq_zero, sq_eq_zero_iff, norm_eq_zero]

/-- Lemma 9.16, the last clause: for a one-parameter group of orthogonal operators the function
`t ↦ ⟪v, U t v⟫` is even. -/
theorem orbit_even {U : ℝ → H →L[ℝ] H} (hU : ∀ s t, U (s + t) = U s * U t) (h0 : U 0 = 1)
    (ho : ∀ t x, ‖U t x‖ = ‖x‖) (v : H) : Function.Even fun t => ⟪v, U t v⟫_ℝ := fun t => by
  have h1 : U t (U (-t) v) = v := by
    have := congrArg (fun A : H →L[ℝ] H => A v) (hU t (-t))
    rw [add_neg_cancel, h0] at this
    exact this.symm
  have h2 : ∀ x y, ⟪U t x, U t y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    have e1 := norm_add_sq_real (U t x) (U t y)
    rw [← map_add, ho, ho, ho, norm_add_sq_real] at e1
    linarith
  change ⟪v, U (-t) v⟫_ℝ = ⟪v, U t v⟫_ℝ
  rw [← h2 v, h1, real_inner_comm]

/-- If `h 0 = 0` and `|h'(t)| ≤ C |t|^k` for all `t`, then `|h(t)| ≤ C |t|^{k+1}`. -/
lemma abs_le_of_deriv_bound {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t) (h0 : h 0 = 0) {C : ℝ}
    (hC : 0 ≤ C) {k : ℕ} (hb : ∀ t, |h' t| ≤ C * |t| ^ k) (t : ℝ) : |h t| ≤ C * |t| ^ (k + 1) := by
  have h1 : ∀ s ∈ Metric.closedBall (0 : ℝ) |t|, ‖h' s‖ ≤ C * |t| ^ k := fun s hs => by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
    exact (hb s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs k) hC)
  have h2 := (convex_closedBall (0 : ℝ) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) h1
    (Metric.mem_closedBall_self (abs_nonneg t)) (by simp : t ∈ Metric.closedBall (0 : ℝ) |t|)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  rw [pow_succ, ← mul_assoc]; exact h2

/-- For the one-parameter group of a skew operator `D`, `⟪v, exp(tD) v⟫` differs from
`‖v‖² - t²/2 ‖D v‖²` by at most `‖v‖ ‖D⁴ v‖ t⁴`, for every `t`. -/
theorem orbit_quartic [CompleteSpace H] {D : H →L[ℝ] H} (hD : ∀ x y, ⟪D x, y⟫_ℝ = -⟪x, D y⟫_ℝ)
    (ho : ∀ (t : ℝ) x, ‖NormedSpace.exp (t • D) x‖ = ‖x‖) (v : H) (t : ℝ) :
    |⟪v, NormedSpace.exp (t • D) v⟫_ℝ - (‖v‖ ^ 2 - t ^ 2 / 2 * ‖D v‖ ^ 2)| ≤
      ‖v‖ * ‖D (D (D (D v)))‖ * t ^ 4 := by
  have hd : ∀ w t, HasDerivAt (fun t : ℝ => ⟪v, NormedSpace.exp (t • D) w⟫_ℝ)
      ⟪v, NormedSpace.exp (t • D) (D w)⟫_ℝ t := fun w t => by
    have h1 := (hasDerivAt_exp_smul_const D t).clm_apply (hasDerivAt_const t w)
    have h2 := (hasDerivAt_const t v).inner ℝ h1
    convert h2 using 1
    simp
  have e0 : ∀ w, ⟪v, NormedSpace.exp ((0 : ℝ) • D) w⟫_ℝ = ⟪v, w⟫_ℝ := fun w => by simp
  have hskew : ∀ x, ⟪x, D x⟫_ℝ = 0 := fun x => by
    have := hD x x; rw [real_inner_comm] at this; linarith
  have h2 : ⟪v, D (D v)⟫_ℝ = -‖D v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hD, neg_neg]
  have h3 : ⟪v, D (D (D v))⟫_ℝ = 0 := by
    have h4 := hD v (D (D v)); rw [hskew] at h4; linarith
  set C := ‖v‖ * ‖D (D (D (D v)))‖ with hC
  have hC0 : 0 ≤ C := by positivity
  have b0 : ∀ t : ℝ, |⟪v, NormedSpace.exp (t • D) (D (D (D (D v))))⟫_ℝ| ≤ C * |t| ^ 0 := fun t => by
    rw [pow_zero, mul_one]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [ho]
  have b1 := abs_le_of_deriv_bound (hd (D (D (D v)))) (by rw [e0, h3]) hC0 b0
  have b2 := abs_le_of_deriv_bound
    (h := fun t => ⟪v, NormedSpace.exp (t • D) (D (D v))⟫_ℝ + ‖D v‖ ^ 2)
    (fun t => (hd (D (D v)) t).add_const _) (by rw [e0, h2, neg_add_cancel]) hC0 b1
  have b3 := abs_le_of_deriv_bound
    (h := fun t => ⟪v, NormedSpace.exp (t • D) (D v)⟫_ℝ + t * ‖D v‖ ^ 2)
    (fun t => by
      have := (hd (D v) t).fun_add ((hasDerivAt_id' t).mul_const (‖D v‖ ^ 2))
      rwa [one_mul] at this)
    (by rw [e0, hskew]; simp) hC0 b2
  have b4 := abs_le_of_deriv_bound
    (h := fun t => ⟪v, NormedSpace.exp (t • D) v⟫_ℝ - (‖v‖ ^ 2 - t ^ 2 / 2 * ‖D v‖ ^ 2))
    (fun t => by
      have := (hd v t).fun_sub ((((hasDerivAt_id' t).fun_pow 2).div_const 2).mul_const (‖D v‖ ^ 2)
        |>.const_sub (‖v‖ ^ 2))
      refine this.congr_deriv ?_
      push_cast; ring)
    (by rw [e0, real_inner_self_eq_norm_sq]; ring) hC0 b3 t
  have h5 : |t| ^ (0 + 1 + 1 + 1 + 1) = t ^ 4 := by
    rw [show 0 + 1 + 1 + 1 + 1 = 4 from rfl, ← abs_pow, abs_of_nonneg (by positivity)]
  rwa [h5] at b4

end GibbsChart
