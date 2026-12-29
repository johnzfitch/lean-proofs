/-
"How many points can a rotation separate?", the formulas of Section 2 and of Example 6.2 in the
printed coordinates of `H₃(ℂ)`: the defect of `exp(t)` (equation (3)), the spectral measure of an
idempotent with the diagonal `a` (Definition 2.1) and its form along the vertex `ω₁₂`
(Example 6.2). Also the number of atoms in Proposition 9.3, for all three algebras.
-/
import RotationSeparation.SixPoints

namespace RotationSeparation

open Finset MeasureTheory

variable {K : Alg} {m : Pl → ℝ}

/-- Equation (3): `Δ(exp t) = (1/4) ∑_{i<j} (1 - cos (t_i - t_j))` on `H₃(ℂ)`. -/
theorem defectJ_torAut_C (t : Fin 4 → ℝ) : defectJ (torAut .C t) =
    1 / 4 * ((1 - Real.cos (t 1 - t 2)) + (1 - Real.cos (t 1 - t 3)) +
      (1 - Real.cos (t 2 - t 3))) := by
  obtain ⟨h1, h2, h3, -⟩ := ang_values t
  rw [defectJ_torAut, defT_eq, planes_C, sum_insert (by decide), sum_insert (by decide),
    sum_singleton, h1, h2, h3, ← Real.cos_neg (t 3 - t 1), neg_sub]
  norm_num [Alg.d, Alg.h, Alg.n]; ring

/-- On `H₃(ℂ)` the squared length of `x̂` in the plane of the entry `(i, j)` is `3 a_i a_j`, where
`a` is the diagonal of the idempotent. -/
lemma massV_xhat_C {p : H3 .C} (hp : IsPrimIdem p) : massV (xhat p) = massC (dg p.1) := by
  funext v
  obtain ⟨k, s⟩ := v
  rw [massV_xhat, massC]
  have hs : ∀ s : Fin 4, s ≠ 0 → co (k, s) p.1 = 0 := fun s hs =>
    co_eq_zero p.2 fun hm => hs (by
      have h6 : s.val < 1 := mem_planes.1 hm
      exact Fin.ext (by omega))
  by_cases h : s = 0
  · subst h
    have hn := hp.normSq_entry.2.2 k
    have e : ∀ s, cpt s (p.1 (k + 1) (k + 2)) = co (k, s) p.1 := fun _ => rfl
    rw [normSq_eq_sum, Fin.sum_univ_four, e, e, e, e, hs 1 (by decide), hs 2 (by decide),
      hs 3 (by decide)] at hn
    simp only [map_zero, add_zero] at hn
    rw [hn, ite_eq_left rfl]; ring
  · rw [hs s h, ite_eq_right h, map_zero, mul_zero]

/-- **Definition 2.1** as it is printed: for a primitive idempotent `p` of `H₃(ℂ)` with the
diagonal `a`, the measure `ν` of `p` under `exp(t)` is
`(3/2 ∑ a_i² - 1/2) δ₀ + ∑_{i<j} (3 a_i a_j / 2) (δ_{t_i - t_j} + δ_{t_j - t_i})`. The indices of
`a` start at `0`, those of `t` at `1`. With a unit vector `u` in place of `t` it is the measure
`μ_{u,p}` of Definition 6.1. -/
theorem nu_xhat_C {p : H3 .C} (hp : IsPrimIdem p) (t : Fin 4 → ℝ) :
    nu (massV (xhat p)) t = ENNReal.ofReal
        (3 / 2 * (dg p.1 0 ^ 2 + dg p.1 1 ^ 2 + dg p.1 2 ^ 2) - 1 / 2) • Measure.dirac 0 +
      (ENNReal.ofReal (3 * dg p.1 0 * dg p.1 1 / 2) •
          (Measure.dirac (t 1 - t 2) + Measure.dirac (t 2 - t 1)) +
        ENNReal.ofReal (3 * dg p.1 0 * dg p.1 2 / 2) •
          (Measure.dirac (t 1 - t 3) + Measure.dirac (t 3 - t 1)) +
        ENNReal.ofReal (3 * dg p.1 1 * dg p.1 2 / 2) •
          (Measure.dirac (t 2 - t 3) + Measure.dirac (t 3 - t 2))) := by
  rw [massV_xhat_C hp]
  refine nu_massC ?_ t
  rw [← hp.normSq_entry.2.1, Fin.sum_univ_three]

/-- **Example 6.2**: for `u = ω₁₂` and an idempotent of `H₃(ℂ)` with the diagonal `a`,
`μ_{u,p} = (3/2 ∑ a_i² - 1/2) δ₀ + (3 a₁ a₂ / 2) (δ₁ + δ_{-1})
+ (3 a₃ (a₁ + a₂) / 2) (δ_{1/2} + δ_{-1/2})`. -/
theorem nu_om_xhat_C {p : H3 .C} (hp : IsPrimIdem p) :
    nu (massV (xhat p)) om = ENNReal.ofReal
        (3 / 2 * (dg p.1 0 ^ 2 + dg p.1 1 ^ 2 + dg p.1 2 ^ 2) - 1 / 2) • Measure.dirac 0 +
      ENNReal.ofReal (3 * dg p.1 0 * dg p.1 1 / 2) •
          (Measure.dirac 1 + Measure.dirac (-1)) +
      ENNReal.ofReal (3 * dg p.1 2 * (dg p.1 0 + dg p.1 1) / 2) •
          (Measure.dirac (1 / 2) + Measure.dirac (-1 / 2)) := by
  have h0 := hp.normSq_entry.1
  have e1 : om 1 = 1 / 2 := rfl
  have e2 : om 2 = -1 / 2 := rfl
  have e3 : om 3 = 0 := rfl
  have h2 : 3 * dg p.1 2 * (dg p.1 0 + dg p.1 1) / 2 =
      3 * dg p.1 0 * dg p.1 2 / 2 + 3 * dg p.1 1 * dg p.1 2 / 2 := by ring
  have p1 : 0 ≤ 3 * dg p.1 0 * dg p.1 2 / 2 := by
    have := mul_nonneg (h0 0) (h0 2); linarith
  have p2 : 0 ≤ 3 * dg p.1 1 * dg p.1 2 / 2 := by
    have := mul_nonneg (h0 1) (h0 2); linarith
  rw [nu_xhat_C hp, e1, e2, e3, h2, ENNReal.ofReal_add p1 p2, add_smul]
  have e4 : (1 / 2 : ℝ) - -1 / 2 = 1 := by norm_num
  have e5 : (-1 / 2 : ℝ) - 1 / 2 = -1 := by norm_num
  have e6 : (0 : ℝ) - 1 / 2 = -1 / 2 := by norm_num
  have e7 : (0 : ℝ) - -1 / 2 = 1 / 2 := by norm_num
  rw [e4, e5, e6, e7, sub_zero, sub_zero,
    add_comm (Measure.dirac (-1 / 2 : ℝ)) (Measure.dirac (1 / 2))]
  abel

/-- **Proposition 9.3 (Long orbits)**, first clause: the measure `μ_{u,p}` has at most `3 d + 1`
atoms: it is carried by a finite set of at most `3 d + 1` points, and at most `3 d + 1` points have
a positive mass. Here `m` is the distribution of mass of any unit vector of `V`, and `u` any vector
of the torus. -/
theorem atoms_nu (hm : IsMass K m) (u : Fin 4 → ℝ) :
    (∃ F : Finset ℝ, #F ≤ 3 * K.d + 1 ∧ nu m u (F : Set ℝ)ᶜ = 0) ∧
      {x | nu m u {x} ≠ 0}.Finite ∧ {x | nu m u {x} ≠ 0}.ncard ≤ 3 * K.d + 1 := by
  set F : Finset ℝ := insert 0 (((planes K).image fun w => ang w u) ∪
    ((planes K).image fun w => -ang w u)) with hF
  have h1 : #F ≤ 3 * K.d + 1 := by
    refine (card_insert_le _ _).trans ?_
    have h1 := card_union_le ((planes K).image fun w => ang w u)
      ((planes K).image fun w => -ang w u)
    have h2 := card_image_le (s := planes K) (f := fun w => ang w u)
    have h3 := card_image_le (s := planes K) (f := fun w => -ang w u)
    have h4 := card_planes K
    omega
  have h2 : nu m u (F : Set ℝ)ᶜ = 0 := by
    have : ∀ᵐ x ∂(nu m u), x ∈ F := by
      refine ae_nu (by simp [hF]) fun w hw => ?_
      have hw' : w ∈ planes K := by by_contra hc; exact hw (hm.supp w hc)
      simp only [hF, mem_insert, mem_union, mem_image]
      exact ⟨Or.inr (Or.inl ⟨w, hw', rfl⟩), Or.inr (Or.inr ⟨w, hw', rfl⟩)⟩
    rwa [ae_iff] at this
  have h3 : {x | nu m u {x} ≠ 0} ⊆ (F : Set ℝ) := fun x hx => by
    by_contra hc
    exact hx (measure_mono_null (Set.singleton_subset_iff.2 hc) h2)
  refine ⟨⟨F, h1, h2⟩, F.finite_toSet.subset h3, ?_⟩
  refine (Set.ncard_le_ncard h3 F.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]; exact h1

end RotationSeparation
