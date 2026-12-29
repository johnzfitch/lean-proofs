/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Corollary 6.20, the relations between the traces: the four class features `tr 𝒰^m`,
`m = 1, …, 4`, satisfy two independent relations.

The relations are polynomials and hold for all pairs of `Ω × Ω`. The paper writes them out in
Corollary 6.27. Every
`tr 𝒰^m` is a polynomial in two numbers `s` and `r`, with `r = tr 𝒰 - 3s`, and `s` is a root of a
monic cubic polynomial with coefficients in `ℝ[tr 𝒰, tr 𝒰²]`. So `tr 𝒰^m` is integral over
`ℝ[tr 𝒰, tr 𝒰²]`.
-/
import AlbertPairChannels.ClassWitness
import Mathlib.RingTheory.AdjoinRoot

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-- The constant coefficient `(y₂ - y₁² + 2 y₁) / 2` of the cubic polynomial of `s`. -/
noncomputable def cubicC : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (1 / 2) * (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 0)

lemma eval_cubicC (a b : ℝ) :
    MvPolynomial.eval ![a, b] cubicC = 1 / 2 * (b - a ^ 2 + 2 * a) := by
  simp only [cubicC, map_mul, map_add, map_sub, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, map_ofNat]
  rfl

/-- For every `m` there is a monic polynomial `P` with coefficients in `ℝ[y₁, y₂]` such that
`tr 𝒰^m` is a root of `P(tr 𝒰, tr 𝒰²)` for every pair of `Ω × Ω`. -/
theorem trace_integral (m : ℕ) : ∃ P : Polynomial (MvPolynomial (Fin 2) ℝ), P.Monic ∧
    ∀ p ∈ Om ×ˢ Om, (P.map (MvPolynomial.eval ![trU 1 p, trU 2 p])).eval (trU m p) = 0 := by
  let R := MvPolynomial (Fin 2) ℝ
  let χ : Polynomial R := Polynomial.X ^ 3 + (3 * Polynomial.X ^ 2 + Polynomial.C cubicC)
  have hχ : χ.Monic := Polynomial.monic_X_pow_add (by
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      rw [Polynomial.degree_X_pow]
      have h1 : (3 : Polynomial R).degree ≤ 0 := Polynomial.degree_natCast_le 3
      calc (3 : Polynomial R).degree + (2 : ℕ) ≤ 0 + (2 : ℕ) := by gcongr
        _ < (3 : ℕ) := by norm_num
    · exact Polynomial.degree_C_le.trans_lt (by norm_num))
  have hfin : Module.Finite R (AdjoinRoot χ) := hχ.finite_adjoinRoot
  let y : AdjoinRoot χ := MvPolynomial.aeval ![AdjoinRoot.root χ,
    AdjoinRoot.of χ (MvPolynomial.X 0) - 3 * AdjoinRoot.root χ] (trPoly m)
  obtain ⟨P, hP, h0⟩ := IsIntegral.of_finite R y
  refine ⟨P, hP, fun p hp => ?_⟩
  obtain ⟨w, hw⟩ := exists_polarEig hp.1 hp.2
  obtain ⟨h1, h2⟩ := trace_Uc hw
  have h3 : trU 1 p = rR w + 3 * sR w := by rw [← h1, trU, pow_one]
  have h4 : trU 2 p = trU 1 p ^ 2 - 2 * trU 1 p - 2 * sR w ^ 2 * (sR w + 3) := by
    rw [h3, ← h1, ← h2]; rfl
  -- the specialization at the pair
  let i : R →+* ℝ := MvPolynomial.eval ![trU 1 p, trU 2 p]
  have h5 : χ.eval₂ i (sR w) = 0 := by
    have h6 : i cubicC = 1 / 2 * (trU 2 p - trU 1 p ^ 2 + 2 * trU 1 p) :=
      eval_cubicC _ _
    simp only [χ, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_ofNat, h6, h4]
    ring
  let φ : AdjoinRoot χ →+* ℝ := AdjoinRoot.lift i (sR w) h5
  have h6 : φ y = trU m p := by
    have h7 : φ y = MvPolynomial.aeval ![sR w, rR w] (trPoly m) := by
      have h8 := MvPolynomial.comp_aeval_apply (f := ![AdjoinRoot.root χ,
        AdjoinRoot.of χ (MvPolynomial.X 0) - 3 * AdjoinRoot.root χ]) φ.toIntAlgHom (trPoly m)
      refine h8.trans ?_
      congr 2
      funext k
      fin_cases k
      · exact AdjoinRoot.lift_root h5
      · change φ (AdjoinRoot.of χ (MvPolynomial.X 0) - 3 * AdjoinRoot.root χ) = rR w
        rw [map_sub, map_mul, map_ofNat, AdjoinRoot.lift_root h5, AdjoinRoot.lift_of h5]
        change MvPolynomial.eval ![trU 1 p, trU 2 p] (MvPolynomial.X 0) - 3 * sR w = rR w
        rw [MvPolynomial.eval_X]
        change trU 1 p - _ = _
        rw [h3]; ring
    rw [h7, ← trace_Uc_pow_poly hw m]; rfl
  have h7 := congrArg φ h0
  rw [map_zero, Polynomial.hom_eval₂, h6] at h7
  rw [Polynomial.eval_map]
  convert h7 using 2
  exact RingHom.ext fun x => (AdjoinRoot.lift_of h5).symm

/-- **Corollary 6.20**, the relations: the four class features `tr 𝒰^m`, `m = 1, …, 4`, satisfy
two polynomial relations at every pair of `Ω × Ω`. The first one is monic in `tr 𝒰³` and does not
contain `tr 𝒰⁴`, the second one is monic in `tr 𝒰⁴` and does not contain `tr 𝒰³`; the other
coefficients are polynomials in `tr 𝒰` and `tr 𝒰²`. So the relations are independent: for given
values of `tr 𝒰` and `tr 𝒰²` they leave finitely many values of `(tr 𝒰³, tr 𝒰⁴)`. -/
theorem trace_relations : ∃ P Q : Polynomial (MvPolynomial (Fin 2) ℝ), P.Monic ∧ Q.Monic ∧
    (∀ p ∈ Om ×ˢ Om, (P.map (MvPolynomial.eval ![trU 1 p, trU 2 p])).eval (trU 3 p) = 0 ∧
      (Q.map (MvPolynomial.eval ![trU 1 p, trU 2 p])).eval (trU 4 p) = 0) ∧
    ∀ y : Fin 2 → ℝ, {z : ℝ × ℝ | (P.map (MvPolynomial.eval y)).eval z.1 = 0 ∧
      (Q.map (MvPolynomial.eval y)).eval z.2 = 0}.Finite := by
  obtain ⟨P, hP, h1⟩ := trace_integral 3
  obtain ⟨Q, hQ, h2⟩ := trace_integral 4
  refine ⟨P, Q, hP, hQ, fun p hp => ⟨h1 p hp, h2 p hp⟩, fun y => ?_⟩
  refine (((P.map (MvPolynomial.eval y)).roots.toFinset.finite_toSet).prod
    ((Q.map (MvPolynomial.eval y)).roots.toFinset.finite_toSet)).subset fun z hz => ⟨?_, ?_⟩
  · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hP.map _).ne_zero).2 hz.1)
  · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hQ.map _).ne_zero).2 hz.2)

end AlbertPairChannels
