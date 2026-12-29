/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 7.1: a quadratic form
that is invariant under an irreducible group of orthogonal matrices is a multiple of `‖u‖²`, so the
square of a family of such forms is `c(y) ‖u‖⁴` with `c(y) > 0`.

The proof is the one of the paper: the symmetric matrix of the form commutes with the group, so an
eigenspace is invariant, and irreducibility makes it the whole space. The irreducibility of `O(m)`
is proved with the reflectors: `H(u) w ∈ W` for `w ∈ W` gives `u ∈ W` as soon as `u · w ≠ 0`.
-/
import HouseholderSeam.Reflector
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.Matrix.Spectrum

namespace HouseholderSeam

open Matrix

variable {m : ℕ}

/-- The group `G ⊂ O(m)` acts irreducibly on `ℝ^m`: the only invariant subspaces are `0` and
`ℝ^m`. -/
def ActsIrreducibly (G : Subgroup (orthogonalGroup (Fin m) ℝ)) : Prop :=
  ∀ W : Submodule ℝ (Fin m → ℝ), (∀ g ∈ G, ∀ w ∈ W, g.1 *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤

/-- A quadratic form on `ℝ^m` that is invariant under an irreducible group `G ⊂ O(m)` is a multiple
of `u · u`. -/
theorem invariant_form {G : Subgroup (orthogonalGroup (Fin m) ℝ)} (hG : ActsIrreducibly G)
    (S : QuadraticForm ℝ (Fin m → ℝ)) (hS : ∀ g ∈ G, ∀ u, S (g.1 *ᵥ u) = S u) :
    ∃ s : ℝ, ∀ u, S u = s * (u ⬝ᵥ u) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact ⟨0, fun u => by rw [Subsingleton.elim u 0, map_zero, zero_mul]⟩
  -- the symmetric matrix of the form
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin m) (Fin m) ℝ, A = QuadraticForm.toMatrix' S := ⟨_, rfl⟩
  have hq : ∀ u, S u = u ⬝ᵥ A *ᵥ u := fun u => by
    rw [hA, QuadraticForm.toMatrix', ← Matrix.toLinearMap₂'_apply',
      Matrix.toLinearMap₂'_toMatrix', QuadraticMap.associated_eq_self_apply]
  have hsymm : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
    exact QuadraticForm.isSymm_toMatrix' S
  -- `A` commutes with the group
  have hcomm : ∀ g ∈ G, A * g.1 = g.1 * A := fun g hg => by
    have h1 : S.comp (Matrix.toLin' g.1) = S := QuadraticMap.ext fun u => hS g hg u
    have h2 := QuadraticForm.toMatrix'_comp S (Matrix.toLin' g.1)
    rw [h1, LinearMap.toMatrix'_toLin', ← hA] at h2
    have h3 := (mem_orthogonalGroup_iff (Fin m) ℝ).1 g.2
    calc A * g.1 = g.1 * (g.1)ᵀ * (A * g.1) := by rw [h3, Matrix.one_mul]
      _ = g.1 * ((g.1)ᵀ * A * g.1) := by simp only [Matrix.mul_assoc]
      _ = g.1 * A := by rw [← h2]
  -- an eigenspace of `A` is invariant and not zero
  let j : Fin m := ⟨0, hm⟩
  let s : ℝ := hsymm.eigenvalues j
  let v : Fin m → ℝ := (hsymm.eigenvectorBasis j).ofLp
  have hv : A *ᵥ v = s • v := hsymm.mulVec_eigenvectorBasis j
  have hv0 : v ≠ 0 := fun h => hsymm.eigenvectorBasis.toBasis.ne_zero j (by
    rw [OrthonormalBasis.coe_toBasis]
    exact WithLp.ofLp_injective 2 h)
  let E : Submodule ℝ (Fin m → ℝ) := LinearMap.ker (A - s • 1).mulVecLin
  have hE : ∀ w, w ∈ E ↔ A *ᵥ w = s • w := fun w => by
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  have h1 : E = ⊥ ∨ E = ⊤ := hG E fun g hg w hw => by
    rw [hE] at hw ⊢
    rw [mulVec_mulVec, hcomm g hg, ← mulVec_mulVec, hw, mulVec_smul]
  have h2 : E = ⊤ := h1.resolve_left fun h => hv0 (by
    have : v ∈ E := (hE v).2 hv
    rwa [h, Submodule.mem_bot] at this)
  refine ⟨s, fun u => ?_⟩
  have h3 : A *ᵥ u = s • u := (hE u).1 (h2 ▸ Submodule.mem_top)
  rw [hq, h3, dotProduct_smul, smul_eq_mul]

/-- `O(m)` acts irreducibly on `ℝ^m`. -/
theorem orthogonal_irreducible : ActsIrreducibly (⊤ : Subgroup (orthogonalGroup (Fin m) ℝ)) := by
  intro W hW
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  -- if `u · w ≠ 0` then `u ∈ W`
  have key : ∀ u, u ⬝ᵥ w ≠ 0 → u ∈ W := by
    intro u hu
    have hu0 : u ≠ 0 := fun h => hu (by rw [h, zero_dotProduct])
    have h1 := hW ⟨hou u, hou_mem_orthogonalGroup u⟩ (Subgroup.mem_top _) w hw
    change hou u *ᵥ w ∈ W at h1
    rw [hou_mulVec] at h1
    have h2 := W.sub_mem hw h1
    rw [sub_sub_cancel] at h2
    exact (W.smul_mem_iff (div_ne_zero (mul_ne_zero two_ne_zero hu) (dot_self_pos hu0).ne')).1 h2
  refine Submodule.eq_top_iff'.2 fun u => ?_
  by_cases hu : u ⬝ᵥ w = 0
  · have h1 := key (u + w) (by rw [add_dotProduct, hu, zero_add]; exact (dot_self_pos h0).ne')
    simpa using W.sub_mem h1 hw
  · exact key u hu

/-- **Proposition 7.1**: let `G ⊂ O(m)` act irreducibly on `ℝ^m`, and for each `y` let `S(·, y)` be
a nonzero `G`-invariant quadratic form in `u`. Then `Φ = S²` is `c(y) (u₁² + ⋯ + u_m²)²` with
`c(y) > 0`, and its zero locus is `u = 0`. -/
theorem quartic_normal_form {G : Subgroup (orthogonalGroup (Fin m) ℝ)} (hG : ActsIrreducibly G)
    {Y : Type*} (S : Y → QuadraticForm ℝ (Fin m → ℝ)) (h0 : ∀ y, S y ≠ 0)
    (hS : ∀ y, ∀ g ∈ G, ∀ u, S y (g.1 *ᵥ u) = S y u) :
    ∃ c : Y → ℝ, (∀ y, 0 < c y) ∧ (∀ y u, S y u ^ 2 = c y * (∑ i, u i ^ 2) ^ 2) ∧
      ∀ y u, S y u ^ 2 = 0 ↔ u = 0 := by
  choose s hs using fun y => invariant_form hG (S y) (hS y)
  have hs0 : ∀ y, s y ≠ 0 := fun y h => h0 y (QuadraticMap.ext fun u => by
    rw [hs, h, zero_mul]; rfl)
  have hd : ∀ u : Fin m → ℝ, ∑ i, u i ^ 2 = u ⬝ᵥ u := fun u =>
    Finset.sum_congr rfl fun i _ => pow_two _
  refine ⟨fun y => s y ^ 2, fun y => by have := hs0 y; positivity, fun y u => by
    rw [hs, hd, mul_pow], fun y u => ?_⟩
  rw [hs, pow_eq_zero_iff two_ne_zero, mul_eq_zero, or_iff_right (hs0 y)]
  exact dotProduct_self_eq_zero

/-- **Proposition 7.1** for `G = O(m)`. -/
theorem quartic_normal_form_orthogonal {Y : Type*} (S : Y → QuadraticForm ℝ (Fin m → ℝ))
    (h0 : ∀ y, S y ≠ 0) (hS : ∀ y, ∀ g ∈ orthogonalGroup (Fin m) ℝ, ∀ u, S y (g *ᵥ u) = S y u) :
    ∃ c : Y → ℝ, (∀ y, 0 < c y) ∧ (∀ y u, S y u ^ 2 = c y * (∑ i, u i ^ 2) ^ 2) ∧
      ∀ y u, S y u ^ 2 = 0 ↔ u = 0 :=
  quartic_normal_form orthogonal_irreducible S h0 fun y g _ u => hS y g.1 g.2 u

end HouseholderSeam
