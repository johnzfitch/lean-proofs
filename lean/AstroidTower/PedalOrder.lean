/-
"The Astroid Tower", Proposition 5.3: the pedal `ρ = a cos 2ω - c cos ω` is a curve of order 6.

The equation of degree 6 is `skarabae_eq` of `Pedal.lean`. That there is none of smaller degree is
proved as in `ParallelOrder.lean`: with `t = e^{iω}` and
`f(t) = (a/2) t⁴ - (c/2) t³ - (c/2) t + a/2` one has `z = t⁻¹ f(t)` and `z̄ = t⁻³ f(t)`, and the
highest poles in a polynomial relation have to cancel at `t = 0` and at `t = ∞`.
-/
import AstroidTower.ParallelOrder
import AstroidTower.Pedal

namespace AstroidTower

open Complex Set MvPolynomial
open scoped Real

/-- **Proposition 5.3**: for `a ≠ 0` the pedal is a sextic, a curve of order 6. The equation
`(x² + y²)(x² + y² + cx)² = a²(x² - y²)²` has the smallest possible degree. -/
theorem skarabae_order {a : ℝ} (ha : a ≠ 0) (c : ℝ) : HasOrder (skarabae a c) 6 := by
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  set f : Polynomial ℂ := Polynomial.C (a / 2 : ℂ) * Polynomial.X ^ 4 -
    Polynomial.C (c / 2 : ℂ) * Polynomial.X ^ 3 - Polynomial.C (c / 2 : ℂ) * Polynomial.X +
      Polynomial.C (a / 2 : ℂ) with hf
  have hfe : ∀ t, f.eval t = a / 2 * t ^ 4 - c / 2 * t ^ 3 - c / 2 * t + a / 2 := fun t => by
    simp [hf]
  have hf0 : f.eval 0 ≠ 0 := by rw [hfe]; simp [hac]
  -- the point with the polar angle `ω` in terms of `t = e^{iω}`
  have hz : ∀ ω : ℝ, ((a * Real.cos (2 * ω) - c * Real.cos ω : ℝ) : ℂ) * exp (ω * I) =
      (exp (ω * I) ^ 1)⁻¹ * f.eval (exp (ω * I)) := by
    intro ω
    have ht0 : exp (ω * I) ≠ 0 := exp_ne_zero _
    have e1 : exp (2 * ω * I) = exp (ω * I) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : exp (-(2 * ω) * I) = (exp (ω * I) ^ 2)⁻¹ := by
      rw [← e1, ← Complex.exp_neg]; congr 1; ring
    have e3 : exp (-ω * I) = (exp (ω * I))⁻¹ := by rw [← Complex.exp_neg]; congr 1; ring
    rw [hfe]
    push_cast
    rw [Complex.cos, Complex.cos, e1, e2, e3]
    field_simp
    ring
  have hzc : ∀ ω : ℝ, starRingEnd ℂ (((a * Real.cos (2 * ω) - c * Real.cos ω : ℝ) : ℂ) *
      exp (ω * I)) = (exp (ω * I) ^ 3)⁻¹ * f.eval (exp (ω * I)) := by
    intro ω
    have ht0 : exp (ω * I) ≠ 0 := exp_ne_zero _
    have hc : starRingEnd ℂ (exp (ω * I)) = (exp (ω * I))⁻¹ := by
      rw [← Complex.exp_conj, ← Complex.exp_neg, map_mul, conj_I, Complex.conj_ofReal, mul_neg]
    have h1 := hz ω
    rw [map_mul, Complex.conj_ofReal, hc]
    field_simp at h1 ⊢
    exact h1
  have hlow : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 →
      (∀ z ∈ skarabae a c, eval ![z.re, z.im] P = 0) → 6 ≤ P.totalDegree := by
    intro P hP h
    obtain ⟨Q, hQ, hdeg, hv⟩ := exists_conj hP h
    refine le_trans ?_ hdeg
    have hpar : ∀ t : ℂ, ‖t‖ = 1 → ∃ φ : ℝ, exp (φ * I) = t := fun t ht =>
      (Complex.norm_eq_one_iff t).1 ht
    obtain ⟨d, hd, e, he, hne, heq, hmax⟩ := two_terms hQ 1 3 hf0 hf0 (by
      intro t ht
      obtain ⟨ω, rfl⟩ := hpar t ht
      rw [← hz, ← hzc]
      exact hv _ ⟨ω, rfl⟩)
    -- the same at infinity, with `t⁻¹` in place of `t`
    obtain ⟨d', hd', e', he', hne', heq', hmax'⟩ := two_terms hQ 3 1 hf0 hf0 (by
      intro t ht
      obtain ⟨ω, hω⟩ := hpar t ht
      have ht0 : t ≠ 0 := by rw [← hω]; exact exp_ne_zero _
      have hω' : exp ((-ω : ℝ) * I) = t⁻¹ := by
        rw [← hω, ← Complex.exp_neg]; congr 1; push_cast; ring
      have h1 := hv _ ⟨-ω, rfl⟩
      simp only at h1
      rw [hzc, hz, hω', hfe] at h1
      rw [hfe, ← h1]
      congr 2
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; field_simp; ring_nf
      · simp only [Fin.mk_one, Matrix.cons_val_one]; field_simp; ring_nf)
    have hd6 : ∀ k ∈ Q.support, k 0 + k 1 ≤ Q.totalDegree := fun k hk => by
      have := le_totalDegree hk
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this
    have hext : ∀ {u v : Fin 2 →₀ ℕ}, u ≠ v → u 0 ≠ v 0 ∨ u 1 ≠ v 1 := fun {u v} huv => by
      by_contra hcon
      push Not at hcon
      exact huv (Finsupp.ext fun i => by fin_cases i; exacts [hcon.1, hcon.2])
    have n1 := hext hne
    have n2 := hext hne'
    have m1 := hmax d' hd'
    have m2 := hmax e' he'
    have m3 := hmax' d hd
    have m4 := hmax' e he
    have k1 := hd6 d' hd'
    have k2 := hd6 e' he'
    omega
  have hv : ∀ z ∈ skarabae a c, eval ![z.re, z.im] (skarabPoly a c) = 0 := fun z hz => by
    rw [skarabae_eq_zeros ha] at hz; exact hz
  have hne : skarabPoly a c ≠ 0 := fun h0 => by
    have := skarab_totalDegree a c
    rw [h0, totalDegree_zero] at this
    omega
  exact ⟨⟨_, hne, skarab_totalDegree a c, hv⟩, by rintro k ⟨P, hP, rfl, h⟩; exact hlow P hP h⟩

end AstroidTower
