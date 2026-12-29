/-
"The Shadow Line", Table 3 and Table 4: the dimensions that belong to the four normed division
algebras `𝕂 = ℝ, ℂ, ℍ, 𝕆`.

Table 3 uses the dimensions `1, 2, 4, 8` of `𝕂` (`hurwitz_dims`). In Table 4 the space `𝔭` is the
space of the hermitian `3 × 3` matrices over `𝕂` with trace zero. Its dimension is `3 dim 𝕂 + 2`,
which is `5, 8, 14, 26` (`table_dims`). For `𝕂 = ℝ, ℂ, ℍ` this is computed from the entries of the
matrices; for `𝕂 = 𝕆` it is `TripleCoincidence.finrank_V`. The groups and the symmetric spaces of
the rows for `ℝ`, `ℂ` and `ℍ` are not treated.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import ShadowLine.WeylVector
import TripleCoincidence.Frame

namespace ShadowLine

open Matrix Module
open scoped Quaternion

/-- The dimensions `1, 2, 4, 8` of `ℝ`, `ℂ`, `ℍ`, `𝕆`. -/
theorem hurwitz_dims : hurwitzDim 0 = finrank ℝ ℝ ∧ hurwitzDim 1 = finrank ℝ ℂ ∧
    hurwitzDim 2 = finrank ℝ ℍ[ℝ] ∧ hurwitzDim 3 = finrank ℝ RotationSeparation.Oct :=
  ⟨hurwitzDim_eq.1, hurwitzDim_eq.2.1, hurwitzDim_eq.2.2, by
    rw [AlbertPairChannels.finrank_Oct]; rfl⟩

section Herm

variable (K : Type*) [Ring K] [Algebra ℝ K] [StarRing K] [StarModule ℝ K]

/-- The hermitian `3 × 3` matrices with trace zero. -/
def tracelessHerm : Submodule ℝ (Matrix (Fin 3) (Fin 3) K) where
  carrier := {A | Aᴴ = A ∧ A.trace = 0}
  zero_mem' := ⟨conjTranspose_zero, trace_zero _ _⟩
  add_mem' h h' := ⟨by rw [conjTranspose_add, h.1, h'.1], by rw [trace_add, h.2, h'.2, add_zero]⟩
  smul_mem' r A h := ⟨by rw [conjTranspose_smul, h.1, star_trivial], by
    rw [trace_smul, h.2, smul_zero]⟩

/-- The matrix with two real entries on the diagonal and three entries above it. -/
def hermOf : (ℝ × ℝ) × K × K × K →ₗ[ℝ] Matrix (Fin 3) (Fin 3) K where
  toFun x := !![algebraMap ℝ K x.1.1, x.2.1, x.2.2.1; star x.2.1, algebraMap ℝ K x.1.2, x.2.2.2;
    star x.2.2.1, star x.2.2.2, -algebraMap ℝ K x.1.1 - algebraMap ℝ K x.1.2]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  map_smul' r x := by
    have hs : ∀ y : K, star (algebraMap ℝ K r * y) = algebraMap ℝ K r * star y := fun y => by
      rw [← Algebra.smul_def, star_smul, star_trivial r, Algebra.smul_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [-star_mul, hs, Algebra.smul_def, mul_sub]

/-- If the selfadjoint elements of `K` are the real numbers, the space of the hermitian `3 × 3`
matrices with trace zero has the dimension `3 dim K + 2`. -/
theorem finrank_tracelessHerm [Nontrivial K] [Module.Finite ℝ K]
    (h : ∀ a : K, star a = a → ∃ r : ℝ, algebraMap ℝ K r = a) :
    finrank ℝ (tracelessHerm K) = 3 * finrank ℝ K + 2 := by
  have hinj : Function.Injective (hermOf K) := (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨⟨a, b⟩, x, y, z⟩ := x
    have e : ∀ i j, hermOf K ((a, b), x, y, z) i j = 0 := fun i j => by rw [hx]; rfl
    have h00 : algebraMap ℝ K a = 0 := e 0 0
    have h11 : algebraMap ℝ K b = 0 := e 1 1
    have h01 : x = 0 := e 0 1
    have h02 : y = 0 := e 0 2
    have h12 : z = 0 := e 1 2
    rw [map_eq_zero_iff _ (algebraMap ℝ K).injective] at h00 h11
    rw [h00, h11, h01, h02, h12]; rfl
  have hr : LinearMap.range (hermOf K) = tracelessHerm K := by
    ext A
    constructor
    · rintro ⟨x, rfl⟩
      have hs : ∀ r : ℝ, star (algebraMap ℝ K r) = algebraMap ℝ K r := fun r => by
        rw [← algebraMap_star_comm, star_trivial]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [hermOf, hs]
      · simp [hermOf, trace_fin_three]
    · rintro ⟨h1, h2⟩
      have e : ∀ i j, star (A j i) = A i j := fun i j => congrFun (congrFun h1 i) j
      obtain ⟨a, ha⟩ := h _ (e 0 0)
      obtain ⟨b, hb⟩ := h _ (e 1 1)
      refine ⟨((a, b), A 0 1, A 0 2, A 1 2), ?_⟩
      rw [trace_fin_three] at h2
      have h3 : -A 0 0 - A 1 1 = A 2 2 := by rw [← sub_eq_zero, ← neg_eq_zero, ← h2]; abel
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hermOf, ha, hb, e, h3]
  rw [← hr, LinearMap.finrank_range_of_inj hinj]
  simp only [finrank_prod, finrank_self]
  ring

end Herm

instance : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [Quaternion.star_smul, star_trivial s]⟩

/-- **Table 4**: the dimensions of the spaces `𝔭` of the traceless hermitian `3 × 3` matrices over
`ℝ`, `ℂ`, `ℍ` and `𝕆` are `5`, `8`, `14` and `26`. -/
theorem table_dims : finrank ℝ (tracelessHerm ℝ) = 5 ∧ finrank ℝ (tracelessHerm ℂ) = 8 ∧
    finrank ℝ (tracelessHerm ℍ[ℝ]) = 14 ∧ finrank ℝ AlbertPairChannels.V = 26 := by
  refine ⟨?_, ?_, ?_, TripleCoincidence.finrank_V⟩
  · rw [finrank_tracelessHerm ℝ fun a _ => ⟨a, rfl⟩, finrank_self]
  · rw [finrank_tracelessHerm ℂ fun a h => ⟨a.re, Complex.conj_eq_iff_re.1 h⟩,
      Complex.finrank_real_complex]
  · rw [finrank_tracelessHerm ℍ[ℝ] fun a h => ⟨a.re, (Quaternion.star_eq_self.1 h).symm⟩,
      Quaternion.finrank_eq_four]

end ShadowLine
