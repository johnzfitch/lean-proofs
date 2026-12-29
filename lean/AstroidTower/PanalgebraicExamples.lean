/-
"The Astroid Tower", Proposition 8.2 and the text after it: curves that are panalgebraic. Algebraic
curves are (Bernoulli's lemniscate is one), and so is the graph of the lemniscatic sine, with the
equation `y'² = 1 - y⁴`.

The lemniscatic sine is defined here as the inverse of the elliptic integral `∫₀ᵗ ds / √(1 - s⁴)` on
`(-1, 1)`.
-/
import AstroidTower.Panalgebraic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Basic

namespace AstroidTower

open MvPolynomial Set Filter Topology MeasureTheory

/-! ### Irreducibility after a change of the variables -/

/-- An irreducible polynomial in `y'` over the polynomials in `x` and `y` gives an irreducible
polynomial in `x, y, y'`. -/
lemma exists_irreducible_of_finSucc {p : Polynomial (MvPolynomial (Fin 2) ℝ)} (hp : Irreducible p) :
    ∃ F : MvPolynomial (Fin 3) ℝ, Irreducible F ∧
      ∀ u v w : ℝ, eval ![u, v, w] F = Polynomial.eval w (p.map (eval ![u, v])) := by
  set e : Fin 3 ≃ Fin 3 := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩ with he
  refine ⟨renameEquiv ℝ e ((finSuccEquiv ℝ 2).symm p), ?_, fun u v w => ?_⟩
  · exact (MulEquiv.irreducible_iff (renameEquiv ℝ e)).2
      ((MulEquiv.irreducible_iff (finSuccEquiv ℝ 2).symm).2 hp)
  · have e1 : (![u, v, w] ∘ e : Fin 3 → ℝ) = Fin.cons w ![u, v] := by
      funext i; fin_cases i <;> rfl
    rw [renameEquiv_apply, eval_rename, e1, eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply]

/-- **Proposition 8.2, algebraic curves are panalgebraic.** If a differentiable function satisfies
an algebraic equation `P (x, y) = 0` with an irreducible `P`, its graph is panalgebraic. -/
theorem panalgebraic_of_algebraic {y : ℝ → ℝ} {a b : ℝ}
    (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x) {P : MvPolynomial (Fin 2) ℝ} (hP : Irreducible P)
    (h : ∀ x ∈ Ioo a b, eval ![x, y x] P = 0) : Panalgebraic y a b := by
  have h1 : Irreducible (Polynomial.C P) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.2
      (Polynomial.prime_C_iff.2 (UniqueFactorizationMonoid.irreducible_iff_prime.1 hP))
  obtain ⟨F, hF, hFe⟩ := exists_irreducible_of_finSucc h1
  refine ⟨hy, F, hF, fun x hx => ?_⟩
  rw [hFe, Polynomial.map_C, Polynomial.eval_C]
  exact h x hx

/-- `Z² + Y⁴ - 1` is irreducible: `1 - y⁴` is not a square of a real polynomial, as it is negative
for `y = 2`. -/
lemma irreducible_lemniscate :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C (X 1 ^ 4 - 1 : MvPolynomial (Fin 2) ℝ)) := by
  have hm := Polynomial.monic_X_pow_add_C (X 1 ^ 4 - 1 : MvPolynomial (Fin 2) ℝ) two_ne_zero
  have hd := Polynomial.natDegree_X_pow_add_C (n := 2) (r := (X 1 ^ 4 - 1 : MvPolynomial (Fin 2) ℝ))
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hd]) (by rw [hd]; norm_num),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have h1 := (Polynomial.mem_roots'.1 hr).2
  rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at h1
  have h2 := congrArg (eval ![0, 2]) h1
  simp only [map_add, map_sub, map_pow, eval_X, map_one, map_zero] at h2
  have h3 : (![(0 : ℝ), 2] : Fin 2 → ℝ) 1 = 2 := rfl
  rw [h3] at h2
  nlinarith [sq_nonneg (eval ![0, 2] r)]

/-- **After Proposition 8.2.** Every solution of `y'² = 1 - y⁴` is panalgebraic. -/
theorem panalgebraic_of_lemniscate_eq {y : ℝ → ℝ} {a b : ℝ}
    (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x)
    (h : ∀ x ∈ Ioo a b, deriv y x ^ 2 = 1 - y x ^ 4) : Panalgebraic y a b := by
  obtain ⟨F, hF, hFe⟩ := exists_irreducible_of_finSucc irreducible_lemniscate
  refine ⟨hy, F, hF, fun x hx => ?_⟩
  have h3 : (![x, y x] : Fin 2 → ℝ) 1 = y x := rfl
  rw [hFe, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, map_sub,
    map_pow, eval_X, map_one, h3, h x hx]
  ring

/-! ### The lemniscatic sine -/

/-- The integral `∫₀ᵗ ds / √(1 - s⁴)`, the arc length of the lemniscate up to the chord `t`. -/
noncomputable def lemniscateArc (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (√(1 - s ^ 4))⁻¹

lemma one_sub_pow_four_pos {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - s ^ 4 := by
  have h1 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
  nlinarith [sq_nonneg s]

lemma hasStrictDerivAt_lemniscateArc {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasStrictDerivAt lemniscateArc (√(1 - t ^ 4))⁻¹ t := by
  have hc : ContinuousOn (fun s : ℝ => (√(1 - s ^ 4))⁻¹) (Ioo (-1) 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_
    exact (Real.sqrt_pos.2 (one_sub_pow_four_pos hs)).ne'
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine intervalIntegral.integral_hasStrictDerivAt_right ?_
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine (hc.mono ?_).intervalIntegrable
  exact (ordConnected_Ioo.uIcc_subset h0 ht)

lemma strictMonoOn_lemniscateArc : StrictMonoOn lemniscateArc (Ioo (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (hasStrictDerivAt_lemniscateArc ht).hasDerivAt.continuousAt.continuousWithinAt)
    fun t ht => ?_
  rw [interior_Ioo] at ht
  rw [(hasStrictDerivAt_lemniscateArc ht).hasDerivAt.deriv]
  exact inv_pos.2 (Real.sqrt_pos.2 (one_sub_pow_four_pos ht))

/-- The lemniscatic sine between `-ϖ/2` and `ϖ/2`: the inverse of `lemniscateArc` on `(-1, 1)`. -/
noncomputable def lemniscateSin : ℝ → ℝ := Function.invFunOn lemniscateArc (Ioo (-1) 1)

lemma lemniscateSin_mem {x : ℝ} (hx : x ∈ lemniscateArc '' Ioo (-1) 1) :
    lemniscateSin x ∈ Ioo (-1 : ℝ) 1 := Function.invFunOn_mem hx

lemma lemniscateArc_sin {x : ℝ} (hx : x ∈ lemniscateArc '' Ioo (-1) 1) :
    lemniscateArc (lemniscateSin x) = x := Function.invFunOn_eq hx

lemma lemniscateSin_arc {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : lemniscateSin (lemniscateArc t) = t :=
  strictMonoOn_lemniscateArc.injOn (lemniscateSin_mem ⟨t, ht, rfl⟩) ht
    (lemniscateArc_sin ⟨t, ht, rfl⟩)

/-- The derivative of the lemniscatic sine is `√(1 - y⁴)`. -/
theorem hasDerivAt_lemniscateSin {x : ℝ} (hx : x ∈ lemniscateArc '' Ioo (-1) 1) :
    HasDerivAt lemniscateSin √(1 - lemniscateSin x ^ 4) x := by
  obtain ⟨t, ht, rfl⟩ := hx
  have h1 := hasStrictDerivAt_lemniscateArc ht
  have h2 : (√(1 - t ^ 4))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (one_sub_pow_four_pos ht)).ne'
  have h3 := h1.to_local_left_inverse h2
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => lemniscateSin_arc hs)
  rw [inv_inv] at h3
  rw [lemniscateSin_arc ht]
  exact h3.hasDerivAt

/-- **After Proposition 8.2, the lemniscatic sine is panalgebraic.** On every interval in the range
of the elliptic integral. -/
theorem panalgebraic_lemniscateSin {a b : ℝ} (h : Ioo a b ⊆ lemniscateArc '' Ioo (-1) 1) :
    Panalgebraic lemniscateSin a b := by
  refine panalgebraic_of_lemniscate_eq
    (fun x hx => (hasDerivAt_lemniscateSin (h hx)).differentiableAt) fun x hx => ?_
  rw [(hasDerivAt_lemniscateSin (h hx)).deriv,
    Real.sq_sqrt (one_sub_pow_four_pos (lemniscateSin_mem (h hx))).le]

/-- The range of the integral contains the intervals between its values. -/
lemma Ioo_subset_range {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Ioo (lemniscateArc (-r)) (lemniscateArc r) ⊆ lemniscateArc '' Ioo (-1) 1 := by
  have hsub : Icc (-r) r ⊆ Ioo (-1 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc : ContinuousOn lemniscateArc (Icc (-r) r) := fun s hs =>
    (hasStrictDerivAt_lemniscateArc (hsub hs)).hasDerivAt.continuousAt.continuousWithinAt
  exact (intermediate_value_Ioo (by linarith) hc).trans
    (image_mono (Ioo_subset_Icc_self.trans hsub))

end AstroidTower
