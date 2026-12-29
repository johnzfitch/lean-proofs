/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 6.14 (the statements on `J`), Theorem 6.15(3) and Corollary 6.17 for the compact factor
of a pair.

For `(q, K)` in `Ω × Ω` choose an automorphism `g` that maps the pair into the copy of `H₃(ℂ)`, and
let `W` in `SU(3)` be the unitary factor in the polar decomposition of `q^{1/2} K^{1/2}`. Its
eigenvalues `w₁, w₂, w₃` determine the spectrum of `𝒰(q, K)` on `J`. All statements hold for every
pair of `Ω × Ω`.
-/
import AlbertPairChannels.ClassSpectra

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder

/-- `w₁, w₂, w₃` are the eigenvalues of the unitary factor `W` in the polar decomposition
`q^{1/2} K^{1/2} = S^{1/2} W`, computed in a copy of `H₃(ℂ)` that contains the pair: here
`g` maps the pair to `(a², b²)` with positive definite matrices `a, b`, and `a b = s W`. -/
def PolarEig (q K : J) (w : Fin 3 → ℂ) : Prop :=
  ∃ (g : F4) (a b s : M3) (W : SU3), a.PosDef ∧ b.PosDef ∧ s.PosDef ∧ a * b = s * (W : M3) ∧
    g q = phi (a * a) ∧ g K = phi (b * b) ∧ IsEig W w

/-- Every pair of `Ω × Ω` has such eigenvalues. -/
theorem exists_polarEig {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) : ∃ w, PolarEig q K w := by
  obtain ⟨g, a, b, s, W, ha, hb, hs, h, hq, hK, -⟩ := exists_Uc_copy hq hK
  obtain ⟨w, -, hw⟩ := exists_isEig W
  exact ⟨w, g, a, b, s, W, ha, hb, hs, h, hq, hK, hw⟩

variable {q K : J} {w : Fin 3 → ℂ}

/-- The numbers `w_k` have modulus one and the product one. -/
lemma PolarEig.isTor (h : PolarEig q K w) : IsTor w := by
  obtain ⟨-, -, -, -, W, -, -, -, -, -, -, h⟩ := h
  exact h.isTor

/-- The compact factor is conjugate to the action of an element of `SU(3)` with the eigenvalues
`w`. -/
lemma PolarEig.conj (h : PolarEig q K w) :
    ∃ (g : F4) (W : SU3), g * Uc q K * g⁻¹ = act (W, 1) ∧ IsEig W w := by
  obtain ⟨g, a, b, s, W, ha, hb, hs, h, hq, hK, hw⟩ := h
  exact ⟨g, W, by rw [← Uc_map, hq, hK, Uc_copy ha hb hs h], hw⟩

lemma PolarEig.hasSpec (h : PolarEig q K w) : HasSpec (F4.toEnd (Uc q K)) w := by
  obtain ⟨g, W, h1, hw⟩ := h.conj
  have h2 := hw.hasSpec.conj g⁻¹
  rw [← h1] at h2
  have h3 : g⁻¹ * (g * Uc q K * g⁻¹) * g⁻¹⁻¹ = Uc q K := by group
  rwa [h3] at h2

lemma PolarEig.mul_conj (h : PolarEig q K w) (k : Fin 3) : w k * conj (w k) = 1 := h.isTor.1 k

lemma PolarEig.conj_eq (h : PolarEig q K w) (k : Fin 3) : conj (w k) = (w k)⁻¹ :=
  eq_inv_of_mul_eq_one_right (h.mul_conj k)

open Polynomial in
/-- **Theorem 6.15**(3) and **Proposition 6.14**: over `ℂ` the eigenvalues of `𝒰(q, K)` are `1`
with multiplicity three, the ratios `w_i / w_j`, `i ≠ j`, with multiplicity one and the numbers
`w_k` and `w_k⁻¹` with multiplicity three. -/
theorem polar_charpoly (h : PolarEig q K w) :
    (F4.toEnd (Uc q K)).charpoly.map (algebraMap ℝ ℂ) =
      (X - 1) ^ 3 * ((∏ k, ((X - C (w (k + 1) / w (k + 2))) * (X - C (w (k + 2) / w (k + 1))))) *
        (∏ k, ((X - C (w k)) * (X - C (w k)⁻¹))) ^ 3) := by
  have h1 : ∀ k, (quadP (w (k + 1) * conj (w (k + 2)))).map (algebraMap ℝ ℂ) =
      (X - C (w (k + 1) / w (k + 2))) * (X - C (w (k + 2) / w (k + 1))) := fun k => by
    rw [quadP_map, _root_.map_mul conj, Complex.conj_conj, h.conj_eq, h.conj_eq, div_eq_mul_inv,
      div_eq_mul_inv, mul_comm (w (k + 1))⁻¹]
  have h2 : ∀ k, (quadP (w k)).map (algebraMap ℝ ℂ) = (X - C (w k)) * (X - C (w k)⁻¹) :=
    fun k => by rw [quadP_map, h.conj_eq]
  rw [h.hasSpec.charpoly, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_one, prod_congr rfl fun k _ => h1 k,
    prod_congr rfl fun k _ => h2 k]

/-- The three pairs of different indices. -/
lemma ne_ratio_iff {w : Fin 3 → ℂ} :
    (∀ k, w (k + 1) ≠ w (k + 2)) ↔ ∀ i j, i ≠ j → w i ≠ w j := by
  constructor
  · intro h i j hij
    rcases (by decide : ∀ i j : Fin 3, i ≠ j →
      (∃ k, i = k + 1 ∧ j = k + 2) ∨ ∃ k, j = k + 1 ∧ i = k + 2) i j hij with
      ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · exact h k
    · exact (h k).symm
  · intro h k; exact h _ _ ((by decide : ∀ k : Fin 3, k + 1 ≠ k + 2) k)

/-- **Proposition 6.14**, the fixed space: for `w_k = e^{2πi t_k}` the fixed space of `𝒰(q, K)` has
dimension three exactly if no `t_k` and no `t_i - t_j`, `i ≠ j`, is an integer. -/
theorem finrank_fix_eq_three_iff (h : PolarEig q K w) :
    Module.finrank ℝ (LinearMap.ker (F4.toEnd (Uc q K) - 1)) = 3 ↔
      (∀ k, w k ≠ 1) ∧ ∀ i j, i ≠ j → w i ≠ w j := by
  rw [h.hasSpec.finrank_fix h.mul_conj]
  rw [← ne_ratio_iff]
  constructor
  · intro h2
    have h3 : #{k | w (k + 1) = w (k + 2)} = 0 := by omega
    have h4 : #{k | w k = 1} = 0 := by omega
    rw [card_eq_zero, filter_eq_empty_iff] at h3 h4
    exact ⟨fun k => h4 (mem_univ k), fun k => h3 (mem_univ k)⟩
  · rintro ⟨h2, h3⟩
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => h2 k),
      card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => h3 k)]

/-- The fixed space of the compact factor always has dimension at least three. -/
theorem three_le_finrank_fix (h : PolarEig q K w) :
    3 ≤ Module.finrank ℝ (LinearMap.ker (F4.toEnd (Uc q K) - 1)) := by
  rw [h.hasSpec.finrank_fix h.mul_conj]; omega

/-- **Corollary 6.17**: `𝒰(q, K)` has at most `13` distinct eigenvalues over `ℂ`, and its minimal
polynomial has degree at most `13`. -/
theorem polar_minpoly (hq : q ∈ Om) (hK : K ∈ Om) :
    (((F4.toEnd (Uc q K)).charpoly.map (algebraMap ℝ ℂ)).roots.toFinset).card ≤ 13 ∧
      (minpoly ℝ (F4.toEnd (Uc q K))).natDegree ≤ 13 := by
  obtain ⟨w, h⟩ := exists_polarEig hq hK
  exact ⟨h.hasSpec.card_roots_le, h.hasSpec.minpoly_le⟩

/-- **Corollary 6.17**: every power of `𝒰(q, K)`, and more generally every polynomial in it, is a
polynomial of degree at most `12` in `𝒰(q, K)`. -/
theorem polar_poly_mem (hq : q ∈ Om) (hK : K ∈ Om) (p : Polynomial ℝ) :
    Polynomial.aeval (F4.toEnd (Uc q K)) p ∈ poly12 (F4.toEnd (Uc q K)) := by
  obtain ⟨w, h⟩ := exists_polarEig hq hK
  exact h.hasSpec.aeval_mem p

/-- **Corollary 6.17**: every limit of polynomials in `𝒰(q, K)`, for example the sum of a convergent
power series in `𝒰(q, K)`, is a polynomial of degree at most `12` in `𝒰(q, K)`. -/
theorem polar_closure_mem (hq : q ∈ Om) (hK : K ∈ Om) {Z : J →L[ℝ] J}
    (hZ : Z ∈ closure {A : J →L[ℝ] J | ∃ p : Polynomial ℝ,
      A = Polynomial.aeval (F4.toCLM (Uc q K)) p}) :
    ∃ p : Polynomial ℝ, p.degree < 13 ∧ Z = Polynomial.aeval (F4.toCLM (Uc q K)) p := by
  have h1 : F4.toCLM (Uc q K) = toC (F4.toEnd (Uc q K)) := rfl
  have h2 : ∀ p : Polynomial ℝ, Polynomial.aeval (F4.toCLM (Uc q K)) p =
      toC (Polynomial.aeval (F4.toEnd (Uc q K)) p) := fun p => by
    rw [h1, Polynomial.aeval_algHom_apply]
  have h3 : {A : J →L[ℝ] J | ∃ p : Polynomial ℝ, A = Polynomial.aeval (F4.toCLM (Uc q K)) p} ⊆
      ((poly12 (F4.toEnd (Uc q K))).map toC.toLinearMap : Set (J →L[ℝ] J)) := by
    rintro A ⟨p, rfl⟩
    exact ⟨_, polar_poly_mem hq hK p, (h2 p).symm⟩
  have h4 := closure_minimal h3 (Submodule.closed_of_finiteDimensional _) hZ
  obtain ⟨A, hA, rfl⟩ := h4
  obtain ⟨p, hp, rfl⟩ := mem_poly12.1 hA
  exact ⟨p, hp, (h2 p).symm⟩

/-- **Corollary 6.17**: the traces of the powers of `𝒰(q, K)` satisfy the linear recurrence whose
coefficients are those of the minimal polynomial; its order is at most `13`. -/
theorem polar_trace_recurrence (hq : q ∈ Om) (hK : K ∈ Om) :
    (minpoly ℝ (F4.toEnd (Uc q K))).natDegree ≤ 13 ∧
    (minpoly ℝ (F4.toEnd (Uc q K))).Monic ∧ ∀ m,
      ∑ i ∈ range ((minpoly ℝ (F4.toEnd (Uc q K))).natDegree + 1),
        (minpoly ℝ (F4.toEnd (Uc q K))).coeff i *
          LinearMap.trace ℝ J (F4.toEnd (Uc q K) ^ (m + i)) = 0 :=
  ⟨(polar_minpoly hq hK).2, minpoly.monic (Algebra.IsIntegral.isIntegral _),
    trace_recurrence (minpoly.aeval _ _)⟩

end AlbertPairChannels
