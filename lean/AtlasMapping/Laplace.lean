/-
"A Mapping Calculus for the Hyperbolic Atlas", the eigenvalue `s (2ρ - s)` of Sections 3.4 and 5.2.

In the upper half space `{(x, y) : x ∈ ℝᵈ, y > 0}`, which is `ℍᵈ⁺¹` with `2ρ = d`, the Laplacian is
`Δ f = -(y² (∑ ∂ᵢ² f + ∂_y² f) - (d - 1) y ∂_y f)`. The file proves `Δ u = s (d - s) u` for
`u = y^s` and for the Poisson kernel `u = (y / (|x|² + y²))^s`, for every complex `s`, by
differentiation.
-/
import AtlasMapping.Ladder
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace AtlasMapping

open Complex

variable {d : ℕ}

/-- The second derivative of `f` in the horizontal coordinate `x_i`. -/
noncomputable def partialSq (f : (Fin d → ℝ) → ℝ → ℂ) (i : Fin d) (x : Fin d → ℝ) (y : ℝ) : ℂ :=
  deriv (deriv fun t => f (Function.update x i t) y) (x i)

/-- The Laplacian of the upper half space `ℍᵈ⁺¹`, with the sign for which it is positive. -/
noncomputable def lap (f : (Fin d → ℝ) → ℝ → ℂ) (x : Fin d → ℝ) (y : ℝ) : ℂ :=
  -((y : ℂ) ^ 2 * (∑ i, partialSq f i x y + deriv (deriv (f x)) y) -
    ((d : ℂ) - 1) * y * deriv (f x) y)

/-- Derivative of a complex power of a positive function. -/
theorem hasDerivAt_ofReal_cpow {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) (h : 0 < u t)
    (c : ℂ) : HasDerivAt (fun t => (u t : ℂ) ^ c) (c * (u t : ℂ) ^ (c - 1) * u') t := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ c) (c * (u t : ℂ) ^ (c - 1)) (u t : ℂ) := by
    simpa using (hasDerivAt_id (u t : ℂ)).cpow_const (c := c) (Or.inl (by simpa using h))
  exact h1.comp t hu.ofReal_comp

theorem hasDerivAt_height {y : ℝ} (hy : 0 < y) (c : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ c) (c * (y : ℂ) ^ (c - 1)) y := by
  simpa using hasDerivAt_ofReal_cpow (hasDerivAt_id y) hy c

/-- The function `y^s`. -/
noncomputable def height (s : ℂ) (_x : Fin d → ℝ) (y : ℝ) : ℂ := (y : ℂ) ^ s

/-- **Section 5.2**, "the eigenvalue of `y^s` on `ℍⁿ` is `s (2ρ_n - s)`", for `n = d + 1`. -/
theorem lap_height (s : ℂ) (x : Fin d → ℝ) {y : ℝ} (hy : 0 < y) :
    lap (height s) x y = s * (2 * (rho (d + 1) : ℂ) - s) * height s x y := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h1 (i : Fin d) : partialSq (height s) i x y = 0 := by
    simp [partialSq, height]
  have h2 : deriv (height s x) y = s * (y : ℂ) ^ (s - 1) := (hasDerivAt_height hy s).deriv
  have h3 : deriv (deriv (height s x)) y = s * ((s - 1) * (y : ℂ) ^ (s - 1 - 1)) := by
    have h4 : deriv (height s x) =ᶠ[nhds y] fun t => s * (t : ℂ) ^ (s - 1) := by
      filter_upwards [lt_mem_nhds hy] with t ht
      exact (hasDerivAt_height ht s).deriv
    rw [h4.deriv_eq]
    exact ((hasDerivAt_height hy (s - 1)).const_mul s).deriv
  have e1 : (y : ℂ) ^ (s - 1 - 1) * (y : ℂ) ^ 2 = (y : ℂ) ^ s := by
    rw [← cpow_natCast, ← cpow_add _ _ hy0]
    congr 1
    push_cast
    ring
  have e2 : (y : ℂ) ^ (s - 1) * (y : ℂ) = (y : ℂ) ^ s := by
    nth_rewrite 2 [← cpow_one (y : ℂ)]
    rw [← cpow_add _ _ hy0, sub_add_cancel]
  simp only [lap, h1, Finset.sum_const_zero, h2, h3, height, rho]
  push_cast
  linear_combination (-(s * (s - 1))) * e1 + ((d : ℂ) - 1) * s * e2

/-- "`y^s` on `ℍⁿ⁺¹` restricts to `y^s` on `ℍⁿ`": the ladder map is `(x, y) ↦ ((x, 0), y)`. -/
theorem height_restrict (s : ℂ) (x : Fin d → ℝ) (y : ℝ) :
    height s (Fin.snoc x 0 : Fin (d + 1) → ℝ) y = height s x y := rfl

/-! ### The Poisson kernel -/

/-- The Poisson kernel `P_s = (y / (y² + |x|²))^s` of `ℍᵈ⁺¹`, with its pole at `x = 0`. -/
noncomputable def poisson (s : ℂ) (x : Fin d → ℝ) (y : ℝ) : ℂ :=
  ((y / (y ^ 2 + ∑ j, x j ^ 2) : ℝ) : ℂ) ^ s

theorem poisson_eq (s : ℂ) (x : Fin d → ℝ) {y : ℝ} (hy : 0 < y) :
    poisson s x y = (y : ℂ) ^ s * ((y ^ 2 + ∑ j, x j ^ 2 : ℝ) : ℂ) ^ (-s) := by
  have hN : 0 < y ^ 2 + ∑ j, x j ^ 2 := by positivity
  rw [poisson, div_eq_mul_inv, ofReal_mul, mul_cpow_ofReal_nonneg hy.le (by positivity),
    ofReal_inv, inv_cpow _ _ (by
      rw [arg_ofReal_of_nonneg hN.le]
      exact Real.pi_ne_zero.symm), cpow_neg]

/-- The second horizontal derivative of the Poisson kernel. -/
theorem partialSq_poisson (s : ℂ) (x : Fin d → ℝ) {y : ℝ} (hy : 0 < y) (i : Fin d) :
    partialSq (poisson s) i x y = (y : ℂ) ^ s * (-s * ((-s - 1) *
      ((y ^ 2 + ∑ j, x j ^ 2 : ℝ) : ℂ) ^ (-s - 1 - 1) * (4 * (x i : ℂ) ^ 2) +
        ((y ^ 2 + ∑ j, x j ^ 2 : ℝ) : ℂ) ^ (-s - 1) * 2)) := by
  set A : ℝ := y ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have hsum (t : ℝ) : y ^ 2 + ∑ j, Function.update x i t j ^ 2 = A + t ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, hA]
    have : ∑ j ∈ Finset.univ.erase i, Function.update x i t j ^ 2 =
        ∑ j ∈ Finset.univ.erase i, x j ^ 2 :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]
    ring
  have hx : y ^ 2 + ∑ j, x j ^ 2 = A + x i ^ 2 := by
    have := hsum (x i)
    rwa [Function.update_eq_self] at this
  have hu (t : ℝ) : HasDerivAt (fun t => A + t ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add A
  have hpow (c : ℂ) (t : ℝ) := hasDerivAt_ofReal_cpow (hu t) (by positivity) c
  have h1 : (fun t => poisson s (Function.update x i t) y) =
      fun t => (y : ℂ) ^ s * ((A + t ^ 2 : ℝ) : ℂ) ^ (-s) :=
    funext fun t => by rw [poisson_eq s _ hy, hsum]
  have h2 : deriv (fun t => (y : ℂ) ^ s * ((A + t ^ 2 : ℝ) : ℂ) ^ (-s)) =
      fun t : ℝ => (y : ℂ) ^ s * (-s * (((A + t ^ 2 : ℝ) : ℂ) ^ (-s - 1) * ((2 * t : ℝ) : ℂ))) :=
    funext fun t => by
      rw [((hpow (-s) t).const_mul _).deriv]
      ring
  have h3 : HasDerivAt (fun t : ℝ => ((2 * t : ℝ) : ℂ)) 2 (x i) := by
    simpa using (((hasDerivAt_id (x i)).const_mul 2).ofReal_comp)
  have h4 := ((((hpow (-s - 1) (x i)).mul h3).const_mul (-s)).const_mul ((y : ℂ) ^ s)).deriv
  rw [partialSq, h1, h2]
  refine h4.trans ?_
  rw [hx]
  push_cast
  ring

/-- Derivative of `t^a (t² + B)^b`. -/
theorem hasDerivAt_mix {B y : ℝ} (hB : 0 ≤ B) (hy : 0 < y) (a b : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ a * ((t ^ 2 + B : ℝ) : ℂ) ^ b)
      (a * ((y : ℂ) ^ (a - 1) * ((y ^ 2 + B : ℝ) : ℂ) ^ b) +
        2 * b * ((y : ℂ) ^ (a + 1) * ((y ^ 2 + B : ℝ) : ℂ) ^ (b - 1))) y := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hu : HasDerivAt (fun t => t ^ 2 + B) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).add_const B
  have h := (hasDerivAt_height hy a).mul (hasDerivAt_ofReal_cpow hu (by positivity) b)
  convert h using 1
  rw [cpow_add _ _ hy0, cpow_one]
  push_cast
  ring

/-- **Section 3.4**, `Δ P_s = s (2ρ - s) P_s`, for `ℍᵈ⁺¹`. -/
theorem lap_poisson (s : ℂ) (x : Fin d → ℝ) {y : ℝ} (hy : 0 < y) :
    lap (poisson s) x y = s * (2 * (rho (d + 1) : ℂ) - s) * poisson s x y := by
  set B : ℝ := ∑ j, x j ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hN : 0 < y ^ 2 + B := by positivity
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hN0 : ((y ^ 2 + B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h0 {t : ℝ} (ht : 0 < t) :
      poisson s x =ᶠ[nhds t] fun t : ℝ => (t : ℂ) ^ s * ((t ^ 2 + B : ℝ) : ℂ) ^ (-s) := by
    filter_upwards [lt_mem_nhds ht] with r hr using poisson_eq s x hr
  have h1 {t : ℝ} (ht : 0 < t) := (h0 ht).deriv_eq.trans (hasDerivAt_mix hB0 ht s (-s)).deriv
  have h2 := (Filter.EventuallyEq.deriv_eq (by
    filter_upwards [lt_mem_nhds hy] with t ht using h1 ht)).trans
      (((hasDerivAt_mix hB0 hy (s - 1) (-s)).const_mul s).add
        ((hasDerivAt_mix hB0 hy (s + 1) (-s - 1)).const_mul (2 * -s))).deriv
  have h3 : ∑ i, partialSq (poisson s) i x y = (y : ℂ) ^ s * (-s * ((-s - 1) *
      ((y ^ 2 + B : ℝ) : ℂ) ^ (-s - 1 - 1) * (4 * (B : ℂ)) +
        ((y ^ 2 + B : ℝ) : ℂ) ^ (-s - 1) * (2 * d))) := by
    rw [Finset.sum_congr rfl fun i _ => partialSq_poisson s x hy i, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hB]
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [lap, h3, h2, h1 hy, poisson_eq s x hy]
  have hBN : (B : ℂ) = ((y ^ 2 + B : ℝ) : ℂ) - (y : ℂ) ^ 2 := by push_cast; ring
  simp only [cpow_sub _ _ hy0, cpow_add _ _ hy0, cpow_sub _ _ hN0, cpow_one, rho]
  rw [hBN]
  set N : ℂ := ((y ^ 2 + B : ℝ) : ℂ)
  push_cast
  field_simp
  ring

end AtlasMapping
