/-
"Three Models, One Forcing", Theorem 4.10: the Eichler kernel `(z-τ)^{-1/2} dz` intertwines the
weight-`3/2` slash action in `z` with the weight-`1/2` slash action in `τ`, and neither action
descends from `Mp₂(ℝ)` to `SL₂(ℝ)`.

The square root on the left side of the kernel identity is "continued along the image contour from a
suitable choice of sign". Here this is a statement about every continuous branch of
`(γz-γτ)^{-1/2}` on the contour: it equals the right side up to one constant sign. A continuous
square root of a function without zeros on a connected set is unique up to such a sign.
-/
import ThreeModels.Metaplectic
import Mathlib.Topology.Algebra.Field

namespace ThreeModels

open Complex Set Filter Topology Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I I_re I_im re im re_add_im
open scoped MatrixGroups

/-! ### The slash action of half-integral weight -/

/-- The slash action of weight `m/2` of `Mp₂(ℝ)` on functions on the upper half-plane,
`(f|g)(τ) = j̃(g,τ)^{-m} f(gτ)`. -/
noncomputable def slash (m : ℤ) (g : Mp) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  g.root τ ^ (-m) * f (g.mat • τ)

lemma slash_one (m : ℤ) (f : ℍ → ℂ) : slash m 1 f = f := by
  funext τ; simp [slash]

/-- The slash action is a right action. -/
theorem slash_mul (m : ℤ) (g h : Mp) (f : ℍ → ℂ) :
    slash m (g * h) f = slash m h (slash m g f) := by
  funext τ
  simp only [slash, Mp.root_mul, Mp.mat_mul, mul_smul, mul_zpow]
  ring

/-- The non-trivial element of the kernel of `Mp₂(ℝ) → SL₂(ℝ)` acts by `(-1)^m` in weight `m/2`. -/
theorem slash_eps (m : ℤ) (f : ℍ → ℂ) : slash m Mp.eps f = fun τ => (-1) ^ m * f τ := by
  funext τ
  simp only [slash, Mp.root_eps, Mp.mat_eps, one_smul, zpow_neg]
  rw [← inv_zpow]; norm_num

/-- **Theorem 4.10**, second statement: in weight `m/2` with `m` odd, in particular in the weights
`3/2` and `1/2`, the kernel element acts by `-1`, and the slash action is not the pull-back of any
map from `SL₂(ℝ)` to operators. -/
theorem slash_not_descend {m : ℤ} (hm : Odd m) :
    (∀ f : ℍ → ℂ, slash m Mp.eps f = fun τ => -f τ) ∧
    ¬ ∃ A : SL(2, ℝ) → (ℍ → ℂ) → ℍ → ℂ, ∀ (g : Mp) (f : ℍ → ℂ), slash m g f = A (Mp.proj g) f := by
  have h1 : ∀ f : ℍ → ℂ, slash m Mp.eps f = fun τ => -f τ := fun f => by
    rw [slash_eps, hm.neg_one_zpow]; funext τ; ring
  refine ⟨h1, ?_⟩
  rintro ⟨A, hA⟩
  have h2 := hA Mp.eps fun _ => 1
  have h3 := hA 1 fun _ => 1
  rw [Mp.proj_apply, Mp.mat_eps] at h2
  rw [Mp.proj_apply, Mp.mat_one, ← h2, h1, slash_one] at h3
  have h4 := congrFun h3 UpperHalfPlane.I
  norm_num at h4

/-- For even `m` (integral weight) the slash action does factor through `SL₂(ℝ)`. -/
theorem slash_descends {m : ℤ} (hm : Even m) {g h : Mp} (hgh : g.mat = h.mat) (f : ℍ → ℂ) :
    slash m g f = slash m h f := by
  rcases Mp.eq_or_eq_mul_eps hgh with rfl | rfl
  · rfl
  · rw [slash_mul, slash_eps]
    simp [hm.neg_one_zpow]

/-! ### The transformation of the kernel -/

/-- `γz - γτ = (z-τ) / (j(γ,z) j(γ,τ))`. -/
theorem act_sub_act (γ : SL(2, ℝ)) (z τ : ℍ) :
    ((γ • z : ℍ) : ℂ) - ((γ • τ : ℍ) : ℂ) = (z - τ) / (jac γ z * jac γ τ) := by
  have h1 := jac_ne_zero γ z
  have h2 := jac_ne_zero γ τ
  have hd : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  rw [coe_act, coe_act, div_sub_div _ _ h1 h2]
  congr 1
  simp only [jac]
  linear_combination ((z : ℂ) - τ) * hd

/-- `d(γz) = j(γ,z)^{-2} dz`. -/
theorem hasDerivAt_act (γ : SL(2, ℝ)) (z : ℍ) :
    HasDerivAt (fun w : ℂ => ((γ 0 0 : ℂ) * w + γ 0 1) / ((γ 1 0 : ℂ) * w + γ 1 1))
      ((jac γ z ^ 2)⁻¹) z := by
  have h1 : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 := jac_ne_zero γ z
  have hd : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have h2 := (((hasDerivAt_id' (z : ℂ)).const_mul (γ 0 0 : ℂ)).add_const (γ 0 1 : ℂ)).fun_div
    (((hasDerivAt_id' (z : ℂ)).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)) h1
  convert h2 using 1
  rw [jac, inv_eq_one_div]
  congr 1
  linear_combination -hd

/-- The point `τ + it` of the vertical contour. -/
noncomputable def ray (τ : ℍ) (t : ℝ) (ht : 0 ≤ t) : ℍ :=
  ⟨τ + t * I, by simpa using add_pos_of_pos_of_nonneg τ.im_pos ht⟩

/-- The right side of the kernel identity without `d(γz)`: the function
`j̃(g,z) j̃(g,τ) (z-τ)^{-1/2}`, with the principal branch of `(z-τ)^{-1/2}`. -/
noncomputable def kernelBranch (g : Mp) (τ z : ℍ) : ℂ :=
  g.root z * g.root τ * (z - τ : ℂ) ^ (-(1 / 2) : ℂ)

lemma tI_cpow_sq (t : ℝ) : ((t * I : ℂ) ^ (-(1 / 2) : ℂ)) ^ 2 = (t * I : ℂ)⁻¹ := by
  rw [← cpow_nat_mul, ← cpow_neg_one]
  norm_num

lemma ray_sub (τ : ℍ) {t : ℝ} (ht : 0 ≤ t) : ((ray τ t ht : ℍ) : ℂ) - τ = t * I := by
  simp [ray]

/-- `j̃(g,z) j̃(g,τ) (z-τ)^{-1/2}` is a square root of `(γz-γτ)^{-1}` on the contour. -/
theorem kernelBranch_sq (g : Mp) (τ : ℍ) {t : ℝ} (ht : 0 < t) :
    kernelBranch g τ (ray τ t ht.le) ^ 2 =
      (((g.mat • ray τ t ht.le : ℍ) : ℂ) - ((g.mat • τ : ℍ) : ℂ))⁻¹ := by
  rw [act_sub_act, kernelBranch, mul_pow, mul_pow, g.sq, g.sq, ray_sub, tI_cpow_sq t, inv_div,
    div_eq_mul_inv]

lemma continuous_ray (τ : ℍ) : Continuous fun t : Ioi (0 : ℝ) => ray τ t t.2.le := by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  simp only [Function.comp_def, ray]
  fun_prop

lemma continuous_kernelBranch (g : Mp) (τ : ℍ) :
    Continuous fun t : Ioi (0 : ℝ) => kernelBranch g τ (ray τ t t.2.le) := by
  have h1 : Continuous g.root := g.holo.continuous
  simp only [kernelBranch, ray_sub]
  refine ((h1.comp (continuous_ray τ)).mul continuous_const).mul ?_
  rw [continuous_iff_continuousAt]
  intro t
  have ht : (0 : ℝ) < t := t.2
  have h2 : ContinuousAt (fun t : Ioi (0 : ℝ) => (((t : ℝ) : ℂ) * I)) t := by fun_prop
  exact h2.cpow continuousAt_const (Or.inr (by simpa using ht.ne'))

/-- **Theorem 4.10, the kernel identity.** Let `g ∈ Mp₂(ℝ)` lie over `γ`, and let `b(t)` be any
continuous branch of `(γz-γτ)^{-1/2}` along the contour `z = τ + it`, `t > 0`. Then for one of the
two choices of sign, `ε = ±1`, on the whole contour
`ε b(t) d(γz)/dz = j̃(g,z)^{-3} j̃(g,τ) (z-τ)^{-1/2}`,
with the principal branch of `(z-τ)^{-1/2}`. -/
theorem kernel_identity (g : Mp) (τ : ℍ) (b : Ioi (0 : ℝ) → ℂ) (hb : Continuous b)
    (hb2 : ∀ t : Ioi (0 : ℝ), b t ^ 2 =
      (((g.mat • ray τ t t.2.le : ℍ) : ℂ) - ((g.mat • τ : ℍ) : ℂ))⁻¹) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ t : Ioi (0 : ℝ),
      ε * b t * deriv (fun w : ℂ => ((g.mat 0 0 : ℂ) * w + g.mat 0 1) /
        ((g.mat 1 0 : ℂ) * w + g.mat 1 1)) (ray τ t t.2.le) =
      g.root (ray τ t t.2.le) ^ (-3 : ℤ) * g.root τ *
        (ray τ t t.2.le - τ : ℂ) ^ (-(1 / 2) : ℂ) := by
  have key : ∀ (t : Ioi (0 : ℝ)) (ε : ℂ), ε * b t = kernelBranch g τ (ray τ t t.2.le) →
      ε * b t * deriv (fun w : ℂ => ((g.mat 0 0 : ℂ) * w + g.mat 0 1) /
        ((g.mat 1 0 : ℂ) * w + g.mat 1 1)) (ray τ t t.2.le) =
      g.root (ray τ t t.2.le) ^ (-3 : ℤ) * g.root τ *
        (ray τ t t.2.le - τ : ℂ) ^ (-(1 / 2) : ℂ) := by
    intro t ε h
    have h0 := g.root_ne_zero (ray τ t t.2.le)
    rw [h, (hasDerivAt_act g.mat _).deriv, kernelBranch, ← g.sq, ray_sub, zpow_neg]
    have : g.root (ray τ t t.2.le) ^ (3 : ℤ) = g.root (ray τ t t.2.le) ^ 3 := by norm_cast
    rw [this]
    field_simp
  have hne : ∀ t : Ioi (0 : ℝ), t ∈ (univ : Set (Ioi (0 : ℝ))) →
      kernelBranch g τ (ray τ t t.2.le) ≠ 0 := by
    intro t _
    have ht : (0 : ℝ) < t := t.2
    refine mul_ne_zero (mul_ne_zero (g.root_ne_zero _) (g.root_ne_zero _)) ?_
    rw [ray_sub, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 ht.ne') I_ne_zero)]
    exact exp_ne_zero _
  have hsq : EqOn (b ^ 2)
      ((fun t : Ioi (0 : ℝ) => kernelBranch g τ (ray τ t t.2.le)) ^ 2) univ := by
    intro t _
    simp only [Pi.pow_apply]
    rw [hb2, kernelBranch_sq g τ t.2]
  have hconn : IsPreconnected (univ : Set (Ioi (0 : ℝ))) :=
    (isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi).isPreconnected_univ
  rcases hconn.eq_or_eq_neg_of_sq_eq hb.continuousOn (continuous_kernelBranch g τ).continuousOn hsq
    (fun {t} => hne t) with h | h
  · exact ⟨1, Or.inl rfl, fun t => key t 1 (by rw [one_mul]; exact h (mem_univ t))⟩
  · refine ⟨-1, Or.inr rfl, fun t => key t (-1) ?_⟩
    have := h (mem_univ t)
    simp only [Pi.neg_apply] at this
    rw [this]; ring

/-- **Theorem 4.10, first statement**, in terms of the slash actions: with the branch `b` and the
sign `ε` of `kernel_identity`, the integrand of the Eichler integral of `f|g` in weight `3/2` at `τ`
is `j̃(g,τ)^{-1}` times the pull-back of the integrand of `f` at `γτ`. This is the weight-`1/2`
slash action in `τ`. -/
theorem kernel_intertwines (g : Mp) (τ : ℍ) (b : Ioi (0 : ℝ) → ℂ) (hb : Continuous b)
    (hb2 : ∀ t : Ioi (0 : ℝ), b t ^ 2 =
      (((g.mat • ray τ t t.2.le : ℍ) : ℂ) - ((g.mat • τ : ℍ) : ℂ))⁻¹) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ (f : ℍ → ℂ) (t : Ioi (0 : ℝ)),
      slash 3 g f (ray τ t t.2.le) * (ray τ t t.2.le - τ : ℂ) ^ (-(1 / 2) : ℂ) =
      g.root τ ^ (-1 : ℤ) * (f (g.mat • ray τ t t.2.le) * (ε * b t) *
        deriv (fun w : ℂ => ((g.mat 0 0 : ℂ) * w + g.mat 0 1) /
          ((g.mat 1 0 : ℂ) * w + g.mat 1 1)) (ray τ t t.2.le)) := by
  obtain ⟨ε, h1, h2⟩ := kernel_identity g τ b hb hb2
  refine ⟨ε, h1, fun f t => ?_⟩
  have h0 := g.root_ne_zero τ
  rw [mul_assoc (f _), h2 t, slash, zpow_neg_one]
  field_simp

end ThreeModels
