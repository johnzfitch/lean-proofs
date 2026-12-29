/-
"The Astroid Tower", Section 5: the Cassinoids of a circle in general position (Proposition 5.1),
the common member of the sinusoidal spirals and the epicycloids (Remark 5.1), and the central-force
orbits (Remark 5.2).

The cardioid is the spiral of index `1/2`, and it is the trace of a point on a circle of radius
`1/4` that rolls outside on a circle of the same radius. For the force, a force toward the pole
leaves the areal velocity `r² ω'` constant, and Binet's equation gives the size of the force.
-/
import AstroidTower.Curves
import AstroidTower.Spirals
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace AstroidTower

open Complex Set Filter Topology
open scoped Real

/-! ### Circles in general position -/

/-- **Proposition 5.1**: for `n ≥ 1` the pull-back of any circle `|w - w₀| = c` with `w₀ ≠ 0` along
`z ↦ zⁿ` is a Cassinoid with `n` different foci, the `n`-th roots of `w₀`: the points for which the
product of the distances to the foci is `c`. -/
theorem cassinoid_general {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w ≠ 0) (c : ℝ) :
    ∃ F : Finset ℂ, F.card = n ∧ (∀ f, f ∈ F ↔ f ^ n = w) ∧
      {z : ℂ | z ^ n ∈ Metric.sphere w c} = {z : ℂ | ∏ f ∈ F, dist z f = c} := by
  obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w hn
  have ha : a ≠ 0 := by rintro rfl; exact hw (zero_pow hn.ne')
  have hinj : Function.Injective fun ζ : ℂ => ζ * a := mul_left_injective₀ ha
  classical
  refine ⟨(Polynomial.nthRootsFinset n (1 : ℂ)).image fun ζ => ζ * a, ?_, fun f => ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj,
      (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset]
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      rw [mul_pow, (Polynomial.mem_nthRootsFinset hn _).1 hζ, one_mul]
    · intro hf
      refine ⟨f / a, (Polynomial.mem_nthRootsFinset hn _).2 ?_, div_mul_cancel₀ _ ha⟩
      rw [div_pow, hf, div_self (pow_ne_zero n ha)]
  · rw [cassinoid hn]
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, Finset.prod_image fun _ _ _ _ h => hinj h]

/-! ### Remark 5.1: the cardioid -/

/-- **Remark 5.1**: the cardioid is a common member of the sinusoidal spirals and the epicycloids.
The spiral of index `1/2`, with the pole, is the trace of a point on a circle of radius `1/4` that
rolls outside on a circle of radius `1/4`, up to the point reflection `z ↦ 1/4 - z`. A negative
radius in `rolling` stands for a circle that rolls outside. -/
theorem cardioid_epicycloid :
    insert 0 (sinSpiral (1 / 2)) = (fun z => 1 / 4 - z) '' range (rolling (1 / 4) (-(1 / 4))) := by
  have key : ∀ θ : ℝ, 1 / 4 - rolling (1 / 4) (-(1 / 4)) θ =
      ((Real.cos ((θ - π) / 2) ^ 2 : ℝ) : ℂ) * exp ((θ - π : ℝ) * I) := by
    intro θ
    have h1 : exp ((θ - π : ℝ) * I) = -exp (θ * I) := by
      push_cast; rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    have h2 : ((Real.cos (θ - π) : ℝ) : ℂ) = -(exp (θ * I) + (exp (θ * I))⁻¹) / 2 := by
      rw [Real.cos_sub_pi, Complex.ofReal_neg, Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg]
      ring_nf
    have h3 : exp (((θ : ℝ) - (1 / 4 : ℝ) * θ / (-(1 / 4) : ℝ) : ℝ) * I) = exp (θ * I) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h0 := Complex.exp_ne_zero (θ * I)
    rw [cos_half_sq, rolling, h3, h1]
    push_cast [h2]
    field_simp
    ring
  have hcos : ∀ ω : ℝ, 0 < Real.cos (1 / 2 * ω) →
      spiral (1 / 2) ω = ((Real.cos (ω / 2) ^ 2 : ℝ) : ℂ) * exp (ω * I) := by
    intro ω h
    rw [spiral, one_div_one_div, Real.rpow_two, one_div_mul_eq_div]
  ext z
  constructor
  · intro hz
    rcases mem_insert_iff.1 hz with rfl | hz
    · refine ⟨_, ⟨0, rfl⟩, ?_⟩
      simp only [rolling]; simp
    · rw [sinSpiral_eq_image (by norm_num)] at hz
      obtain ⟨ω, hω, rfl⟩ := hz
      refine ⟨_, ⟨ω + π, rfl⟩, ?_⟩
      simp only
      rw [key, add_sub_cancel_right, hcos ω hω]
  · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
    simp only
    rw [key]
    rcases eq_or_ne (Real.cos ((θ - π) / 2)) 0 with h | h
    · rw [h]; simp
    · right
      have hs : 0 < Real.cos ((θ - π) / 2) ^ 2 := by positivity
      have hr : (Real.cos ((θ - π) / 2) ^ 2) ^ (1 / 2 : ℝ) = |Real.cos ((θ - π) / 2)| := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
      rcases lt_or_gt_of_ne h with h' | h'
      · refine ⟨_, θ - π + 2 * π, hs, ?_, ?_⟩
        · change _ = Real.cos _
          rw [hr, abs_of_neg h', show 1 / 2 * (θ - π + 2 * π) = (θ - π) / 2 + π by ring,
            Real.cos_add_pi]
        · rw [show ((θ - π + 2 * π : ℝ) * I : ℂ) = (θ - π : ℝ) * I + 2 * π * I by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      · refine ⟨_, θ - π, hs, ?_, rfl⟩
        change _ = Real.cos _
        rw [hr, abs_of_pos h', one_div_mul_eq_div]

/-! ### Remark 5.2: central-force orbits -/

/-- **Remark 5.2**: let a point move on the spiral `r^n = cos nω`, `n ≠ 0`, in the open time
interval `J`, `z(t) = r(ω(t)) e^{iω(t)}`, such that its acceleration is `f(t) e^{iω(t)}`: the force
points toward the pole or away from it. Then the areal velocity is constant, `r² ω' = h`, and the
force is `f = -h² (n+1) r^{-(2n+3)}`. -/
theorem force_on_spiral {n : ℝ} (hn : n ≠ 0) {J : Set ℝ} (hJ : IsOpen J) (hJ' : IsPreconnected J)
    {ω ω' f : ℝ → ℝ} (hpos : ∀ t ∈ J, 0 < Real.cos (n * ω t))
    (hω : ∀ t ∈ J, HasDerivAt ω (ω' t) t) (hω' : DifferentiableOn ℝ ω' J)
    (hf : ∀ t ∈ J, deriv (deriv fun s => spiral n (ω s)) t = f t * exp (ω t * I)) :
    ∃ h : ℝ, ∀ t ∈ J, (Real.cos (n * ω t) ^ (1 / n)) ^ 2 * ω' t = h ∧
      f t = -(h ^ 2 * (n + 1) * (Real.cos (n * ω t) ^ (1 / n)) ^ (-(2 * n + 3))) := by
  set z : ℝ → ℂ := fun s => spiral n (ω s) with hz
  set v : ℝ → ℂ := fun s => ω' s * (((Real.cos (n * ω s))⁻¹ : ℝ) *
    (I * exp ((n * ω s : ℝ) * I)) * z s) with hv
  have hzd : ∀ t ∈ J, HasDerivAt z (v t) t := fun t ht => by
    have h := (hasDerivAt_spiral hn (hpos t ht)).scomp t (hω t ht)
    refine h.congr_deriv ?_
    rw [Complex.real_smul]
  have hev : ∀ t ∈ J, deriv z =ᶠ[𝓝 t] v := fun t ht => by
    filter_upwards [hJ.mem_nhds ht] with s hs using (hzd s hs).deriv
  have hvd : ∀ t ∈ J, HasDerivAt v (f t * exp (ω t * I)) t := fun t ht => by
    have h1 : DifferentiableAt ℝ v t := by
      have h2 : DifferentiableAt ℝ ω' t := (hω' t ht).differentiableAt (hJ.mem_nhds ht)
      have h3 : DifferentiableAt ℝ ω t := (hω t ht).differentiableAt
      have h4 : DifferentiableAt ℝ (fun s => (Real.cos (n * ω s))⁻¹) t :=
        DifferentiableAt.fun_inv (by fun_prop) (hpos t ht).ne'
      have h5 : DifferentiableAt ℝ (fun s => ((ω' s : ℝ) : ℂ)) t :=
        h2.hasDerivAt.ofReal_comp.differentiableAt
      have h6 : DifferentiableAt ℝ (fun s => (((Real.cos (n * ω s))⁻¹ : ℝ) : ℂ)) t :=
        h4.hasDerivAt.ofReal_comp.differentiableAt
      have h7 : DifferentiableAt ℝ (fun s => ((n * ω s : ℝ) : ℂ)) t :=
        (h3.const_mul n).hasDerivAt.ofReal_comp.differentiableAt
      have h8 := (hzd t ht).differentiableAt
      simp only [hv]
      fun_prop
    rw [← hf t ht, (hev t ht).deriv_eq]
    exact h1.hasDerivAt
  -- the areal velocity
  set A : ℝ → ℝ := fun s => (Real.cos (n * ω s) ^ (1 / n)) ^ 2 * ω' s with hA
  have hAv : ∀ t ∈ J, A t = (starRingEnd ℂ (z t) * v t).im := fun t ht => by
    have hc := hpos t ht
    have h1 : starRingEnd ℂ (z t) * v t = ((A t * (Real.cos (n * ω t))⁻¹ : ℝ) : ℂ) *
        (I * exp ((n * ω t : ℝ) * I)) := by
      have h2 : starRingEnd ℂ (z t) * z t = (((Real.cos (n * ω t) ^ (1 / n)) ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
        simp only [hz]
        rw [spiral, Complex.normSq_mul, Complex.normSq_ofReal,
          Complex.normSq_eq_norm_sq (exp _), Complex.norm_exp_ofReal_mul_I]
        push_cast; ring
      simp only [hv, hA]
      push_cast at h2 ⊢
      linear_combination (ω' t * ((Complex.cos (n * ω t))⁻¹ *
        (I * exp (n * ω t * I))) : ℂ) * h2
    rw [h1, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.exp_ofReal_mul_I_re]
    field_simp
  have hconst : ∃ h, ∀ t ∈ J, A t = h := by
    have hd : ∀ t ∈ J, HasDerivAt A 0 t := fun t ht => by
      have h1 : HasDerivAt (fun s => starRingEnd ℂ (z s)) (starRingEnd ℂ (v t)) t :=
        (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hzd t ht) :)
      have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h1.mul (hvd t ht))
      refine (h2.congr_deriv ?_).congr_of_eventuallyEq ?_
      · have h3 : starRingEnd ℂ (z t) * (f t * exp (ω t * I)) =
            ((Real.cos (n * ω t) ^ (1 / n) * f t : ℝ) : ℂ) := by
          have h4 : starRingEnd ℂ (exp (ω t * I)) * exp (ω t * I) = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.norm_exp_ofReal_mul_I]
            norm_num
          simp only [hz, spiral, map_mul, Complex.conj_ofReal]
          push_cast
          linear_combination (((Real.cos (n * ω t) ^ (1 / n) : ℝ) : ℂ) * f t) * h4
        rw [h3, mul_comm (starRingEnd ℂ (v t)), Complex.mul_conj, ← Complex.ofReal_add,
          Complex.imCLM_apply, Complex.ofReal_im]
      · filter_upwards [hJ.mem_nhds ht] with s hs using hAv s hs
    exact hJ.exists_is_const_of_deriv_eq_zero hJ'
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) fun t ht => (hd t ht).deriv
  obtain ⟨h, hh⟩ := hconst
  refine ⟨h, fun t ht => ⟨hh t ht, ?_⟩⟩
  have hω2 : ∀ᶠ s in 𝓝 t, HasDerivAt ω (h / (Real.cos (n * ω s) ^ (1 / n)) ^ 2) s := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    have hr := Real.rpow_pos_of_pos (hpos s hs) (1 / n)
    refine (hω s hs).congr_deriv ?_
    rw [← hh s hs]
    simp only [hA]
    field_simp
  have hpos2 : ∀ᶠ s in 𝓝 t, 0 < Real.cos (n * ω s) := by
    filter_upwards [hJ.mem_nhds ht] with s hs using hpos s hs
  have h1 := central_force hn hpos2 hω2
  rw [hf t ht] at h1
  exact_mod_cast mul_right_cancel₀ (Complex.exp_ne_zero _) h1

/-- **Remark 5.2**, the reciprocal convention: `r^n cos nω = 1` is the equation of the spiral of
index `-n`, and for this index the power of the radius in the force is `r^{2n-3}`. -/
theorem reciprocal_convention (n : ℝ) :
    sinSpiral (-n) = {z | ∃ ρ ω : ℝ, 0 < ρ ∧ ρ ^ n * Real.cos (n * ω) = 1 ∧ z = ρ * exp (ω * I)} ∧
      ∀ r : ℝ, r ^ (-(2 * -n + 3)) = r ^ (2 * n - 3) := by
  refine ⟨?_, fun r => by congr 1; ring⟩
  ext z
  refine exists_congr fun ρ => exists_congr fun ω => and_congr_right fun hρ =>
    and_congr_left fun _ => ?_
  change ρ ^ (-n) = Real.cos (-n * ω) ↔ _
  rw [Real.rpow_neg hρ.le, neg_mul, Real.cos_neg, inv_eq_iff_eq_inv, eq_comm (b := (_ : ℝ)⁻¹)]
  have h := (Real.rpow_pos_of_pos hρ n).ne'
  constructor
  · intro h1; rw [← h1] at h ⊢; exact inv_mul_cancel₀ fun h0 => h (by rw [h0, inv_zero])
  · intro h1; exact (eq_inv_of_mul_eq_one_left h1).symm

end AstroidTower
