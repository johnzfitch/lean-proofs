/-
"The Scalar Residue Completion Theorem", Section 5: families of invertible linear maps
`R_{i←j}` that compose up to scalars, `R_{i←j} R_{j←k} = ω_{ijk} R_{i←k}`.

The map `R i j` goes from the space `V j` to the space `V i`. This covers maps between the fibres of
a bundle, and maps of one space when `V` is constant. The scalars form a 2-cocycle as soon as the
spaces are not zero; on the zero space every family of scalars is allowed, so this hypothesis,
which the paper does not state, is needed.

The file also shows what the cocycle identity gives for a family that is defined for all pairs, as
in Proposition 5.1: after division of `R_{i←j}` by `ω_{ijo}`, with a fixed index `o`, the maps
compose strictly.
-/
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.PUnit
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

namespace ScalarResidue

variable {ι 𝕜 : Type*} [Field 𝕜] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module 𝕜 (V i)]

/-- **Section 5**: invertible linear maps `R i j : V j → V i` with
`R_{i←j} R_{j←k} = ω_{ijk} R_{i←k}` for scalars `ω_{ijk} ≠ 0`. -/
def ProjTransport (R : ∀ i j, V j ≃ₗ[𝕜] V i) (ω : ι → ι → ι → 𝕜ˣ) : Prop :=
  ∀ i j k, ∀ x : V k, R i j (R j k x) = (ω i j k : 𝕜) • R i k x

/-- The two ways to compose three maps, for six invertible maps between four spaces with the four
relations `f_{ij} f_{jk} = a f_{ik}`, `f_{ik} f_{kl} = b f_{il}`, `f_{jk} f_{kl} = c f_{jl}` and
`f_{ij} f_{jl} = d f_{il}`: then `a b = c d`. This applies to families that are given for some pairs
of indices only. -/
theorem cocycle_four {V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
    [AddCommGroup V₄] [Module 𝕜 V₁] [Module 𝕜 V₂] [Module 𝕜 V₃] [Module 𝕜 V₄] [Nontrivial V₄]
    (f₁₂ : V₂ ≃ₗ[𝕜] V₁) (f₂₃ : V₃ ≃ₗ[𝕜] V₂) (f₃₄ : V₄ ≃ₗ[𝕜] V₃) (f₁₃ : V₃ ≃ₗ[𝕜] V₁)
    (f₂₄ : V₄ ≃ₗ[𝕜] V₂) (f₁₄ : V₄ ≃ₗ[𝕜] V₁) {a b c d : 𝕜}
    (ha : ∀ x, f₁₂ (f₂₃ x) = a • f₁₃ x) (hb : ∀ x, f₁₃ (f₃₄ x) = b • f₁₄ x)
    (hc : ∀ x, f₂₃ (f₃₄ x) = c • f₂₄ x) (hd : ∀ x, f₁₂ (f₂₄ x) = d • f₁₄ x) : a * b = c * d := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V₄)
  have h : (a * b) • f₁₄ x = (c * d) • f₁₄ x := by
    rw [mul_smul, ← hb, ← ha, hc, map_smul, hd, mul_smul]
  exact smul_left_injective 𝕜 (fun h0 => hx (f₁₄.map_eq_zero_iff.1 h0)) h

/-- **Proposition 5.1** (Projective transport residues form a scalar 2-cocycle):
`ω_{ijk} ω_{ikl} = ω_{jkl} ω_{ijl}`. The spaces must not be zero, see `transport_zero_space`. It
is enough that one of them is not, as they are all isomorphic. -/
theorem transport_cocycle {R : ∀ i j, V j ≃ₗ[𝕜] V i} {ω : ι → ι → ι → 𝕜ˣ}
    (h : ProjTransport R ω) {o : ι} [Nontrivial (V o)] (i j k l : ι) :
    ω i j k * ω i k l = ω j k l * ω i j l := by
  have : Nontrivial (V l) := (R l o).symm.toEquiv.nontrivial
  exact Units.ext (cocycle_four (R i j) (R j k) (R k l) (R i k) (R j l) (R i l)
    (h i j k) (h i k l) (h j k l) (h i j l))

/-- "One scalar per pairing", in Theorem 6.1 (E): the maps determine the scalars. For spaces other
than zero there is only one family `ω` with `R_{i←j} R_{j←k} = ω_{ijk} R_{i←k}`. -/
theorem transport_residue_unique {R : ∀ i j, V j ≃ₗ[𝕜] V i} {ω ω' : ι → ι → ι → 𝕜ˣ}
    (h : ProjTransport R ω) (h' : ProjTransport R ω') {o : ι} [Nontrivial (V o)] : ω = ω' := by
  funext i j k
  have : Nontrivial (V k) := (R k o).symm.toEquiv.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : V k)
  exact Units.ext (smul_left_injective 𝕜 (fun h0 => hx ((R i k).map_eq_zero_iff.1 h0))
    ((h i j k x).symm.trans (h' i j k x)))

/-- Proposition 5.1 is false for the zero space: there every family of scalars satisfies the
relation, and with two indices, `ω_{010} = 2` and all other `ω = 1`, the identity for `(0, 1, 0, 1)`
would say `2 = 1`. -/
theorem transport_zero_space :
    ∃ (R : ∀ _ _ : Fin 2, PUnit.{1} ≃ₗ[ℝ] PUnit.{1}) (ω : Fin 2 → Fin 2 → Fin 2 → ℝˣ),
      ProjTransport (V := fun _ : Fin 2 => PUnit.{1}) R ω ∧
        ¬ ∀ i j k l, ω i j k * ω i k l = ω j k l * ω i j l := by
  refine ⟨fun _ _ => LinearEquiv.refl ℝ _,
    fun i j k => if i = 0 ∧ j = 1 ∧ k = 0 then Units.mk0 2 two_ne_zero else 1,
    fun _ _ _ _ => Subsingleton.elim _ _, fun h => ?_⟩
  have h1 := congrArg (Units.val) (h 0 1 0 1)
  norm_num at h1

/-! ### Rescaling -/

/-- If invertible maps `S_{i←j}` compose strictly, the maps `φ_{ij} S_{i←j}` compose up to the
scalars `ω_{ijk} = φ_{ij} φ_{jk} / φ_{ik}`. -/
theorem transport_of_strict {S : ∀ i j, V j ≃ₗ[𝕜] V i}
    (h : ∀ i j k, ∀ x : V k, S i j (S j k x) = S i k x) (φ : ι → ι → 𝕜ˣ) :
    ProjTransport (fun i j => (S i j).trans (LinearEquiv.smulOfUnit (φ i j)))
      fun i j k => φ i j * φ j k * (φ i k)⁻¹ := by
  intro i j k x
  change φ i j • S i j (φ j k • S j k x) = ((φ i j * φ j k * (φ i k)⁻¹ : 𝕜ˣ) : 𝕜) • φ i k • S i k x
  simp only [Units.smul_def, map_smul, h, smul_smul]
  congr 1
  rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]

/-- For a family that is given for all pairs of indices the scalars can always be removed: with a
fixed index `o` and `φ_{ij} = ω_{ijo}`, one has `ω_{ijk} = φ_{ij} φ_{jk} / φ_{ik}`, and the maps
`R_{i←j} / φ_{ij}` compose strictly. So `ω` is a coboundary on the index set. -/
theorem transport_strict {R : ∀ i j, V j ≃ₗ[𝕜] V i} {ω : ι → ι → ι → 𝕜ˣ}
    (h : ProjTransport R ω) (o : ι) [Nontrivial (V o)] :
    (∀ i j k, ω i j k = ω i j o * ω j k o * (ω i k o)⁻¹) ∧
      ∀ i j k, ∀ x : V k, (ω i j o)⁻¹ • R i j ((ω j k o)⁻¹ • R j k x) =
        (ω i k o)⁻¹ • R i k x := by
  have h1 : ∀ i j k, ω i j k = ω i j o * ω j k o * (ω i k o)⁻¹ := fun i j k => by
    rw [eq_mul_inv_iff_mul_eq, transport_cocycle h (o := o) i j k o, mul_comm]
  refine ⟨h1, fun i j k x => ?_⟩
  simp only [Units.smul_def, map_smul, h i j k x, smul_smul]
  congr 1
  rw [← Units.val_mul, ← Units.val_mul, h1 i j k]
  congr 1
  rw [mul_comm (ω j k o)⁻¹, mul_assoc, mul_assoc (ω i j o), inv_mul_cancel_left,
    mul_comm (ω i k o)⁻¹, mul_inv_cancel_left]

end ScalarResidue
