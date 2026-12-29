/-
"Every Context Casts a Shadow", Section 2.3, the text after equation (7): for an integer weight
`k = -n ≤ 0` the period function `Φ_m` is a polynomial in `τ` of degree at most `n`, the classical
period polynomial.

`(z+τ)^n` is a polynomial in `τ` of degree at most `n`, so by Lagrange's formula it is a fixed
linear combination of its values at `n + 1` points of the upper half-plane. The integral is the same
linear combination of the integrals at these points, which converge.
-/
import ContextShadow.Mock
import Mathlib.LinearAlgebra.Lagrange

namespace ContextShadow

open MeasureTheory Set Complex ComplexConjugate Polynomial
open scoped MatrixGroups

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {g : ℂ → ℂ}

/-- For `k = -n` every value `P_γ` of the Eichler cocycle of a cusp form is a polynomial in `τ` of
degree at most `n`. -/
theorem cocycle_polynomial [Γ.FiniteIndex] {n : ℕ} (hk : k = -n)
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = P.eval τ := by
  by_cases hc : γ 1 0 = 0
  · exact ⟨0, by simp, fun τ _ => by simp [cocycle, hc]⟩
  obtain ⟨h1, h2⟩ := hg.toIsModular.shadowLaw hγ
  have h3 : ShadowDecay k g := hg.toIsModular.shadowDecay (.inl hg)
  -- the nodes `i, 2i, …, (n+1)i`
  set v : ℕ → ℂ := fun j => (j + 1 : ℝ) * I with hv
  have hv0 : ∀ j, 0 < (v j).im := fun j => by
    have : (0 : ℝ) < j + 1 := by positivity
    simpa [hv] using this
  have hvi : Set.InjOn v (Finset.range (n + 1)) := fun i _ j _ hij => by
    have := congrArg Complex.im hij
    simpa [hv] using this
  set B : ℕ → ℂ[X] := Lagrange.basis (Finset.range (n + 1)) v with hB
  refine ⟨∑ j ∈ Finset.range (n + 1), Polynomial.C (cocycle k g γ (v j)) * B j, ?_, fun τ hτ => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [hB, Lagrange.natDegree_basis hvi hj]
    simp
  -- Lagrange's formula for `(z + τ)^n`
  have h4 : ∀ z : ℂ, form k g τ z =
      ∑ j ∈ Finset.range (n + 1), (B j).eval τ * form k g (v j) z := fun z => by
    have e1 : ∀ w : ℂ, form k g w z = conj (g (-conj z)) * (z + w) ^ n := fun w => by
      rw [form, hk]; push_cast; rw [neg_neg, cpow_natCast]
    have e2 : ((Polynomial.C z + Polynomial.X) ^ n : ℂ[X]).degree <
        (Finset.range (n + 1)).card := by
      rw [Finset.card_range, Polynomial.degree_pow, add_comm, Polynomial.degree_X_add_C]
      simp only [nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.lt_succ_self n
    have e3 := congrArg (Polynomial.eval τ) (Lagrange.eq_interpolate hvi e2)
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at e3
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_mul] at e3
    rw [e1, e3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e1]; ring
  have h5 : rayInt (form k g τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (n + 1), (B j).eval τ *
        rayInt (form k g (v j)) ((γ 1 1 / γ 1 0 : ℝ) : ℂ) := by
    simp only [rayInt, h4, Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_const_mul]
      simp only [mul_assoc]
    · simp only [mul_assoc]
      exact ((integrableOn_form_cusp h3 h3 h1 h2 hc (hv0 j)).mul_const I).const_mul _
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, cocycle,
    ite_eq_right hc]
  rw [h5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Section 2.3, the period polynomial.** For `k = -n`, `n ≥ 0`, and a cusp form `g` of weight
`2 - k` for a group that contains `γ_m`, `m ≥ 1`, the period function `Φ_m` of equation (7) is a
polynomial in `τ` of degree at most `n = -k`. -/
theorem period_polynomial [Γ.FiniteIndex] {n : ℕ} (hk : k = -n)
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) {m : ℕ} (hm : 1 ≤ m) (hγ : shift m ∈ Γ) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ τ : ℂ, 0 < τ.im → periodFun k g m τ = P.eval τ := by
  obtain ⟨P, h1, h2⟩ := cocycle_polynomial hk hg hγ
  exact ⟨P, h1, fun τ hτ => by rw [← cocycle_shift k g hm, h2 τ hτ]⟩

end ContextShadow
