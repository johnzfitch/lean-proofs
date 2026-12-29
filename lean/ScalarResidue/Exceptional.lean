/-
"The Scalar Residue Completion Theorem", Definition 2.1: `H₃(𝕆)` is called "the exceptional Albert
algebra". Exceptional means that `J` does not embed in an associative algebra with the product
`(ab + ba) / 2`.

The library `EiconalAlgebra` proves this for its own type `Herm3 ℝ` of the hermitian `3 × 3`
matrices of octonions, by a value of Glennie's polynomial that is not zero. The octonions there and
the ones used here are the same pairs of quaternions with the same product, so the two algebras of
matrices are isomorphic by the identity on the entries, and the result carries over.
-/
import EiconalAlgebra.Glennie
import ScalarResidue.Albert

namespace ScalarResidue

open AlbertPairChannels AlbertPairChannels.J
open RotationSeparation (Oct)
open EiconalAlgebra (Herm3)

/-- The octonions of `EiconalAlgebra` and those of `RotationSeparation`: both are pairs of
quaternions, and the map is the identity. -/
noncomputable def octEquiv : EiconalAlgebra.Oct ℝ ≃ₗ[ℝ] Oct where
  toFun x := Oct.mk x.1 x.2
  invFun x := (x.fst, x.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma octEquiv_mul (x y : EiconalAlgebra.Oct ℝ) :
    octEquiv (x * y) = octEquiv x * octEquiv y := rfl

lemma octEquiv_star (x : EiconalAlgebra.Oct ℝ) : octEquiv (star x) = star (octEquiv x) := rfl

/-- The two types of hermitian `3 × 3` matrices of octonions, identified entry by entry. -/
noncomputable def hermEquiv : Herm3 ℝ ≃ₗ[ℝ] J where
  toFun X := ⟨X.1.map octEquiv, by
    refine Matrix.ext fun i j => ?_
    change star (octEquiv (X.1 j i)) = octEquiv (X.1 i j)
    rw [← octEquiv_star, Herm3.star_apply], fun _ _ => Submodule.mem_top⟩
  invFun X := ⟨X.mat.map octEquiv.symm, by
    refine Matrix.ext fun i j => octEquiv.injective ?_
    change octEquiv (star (octEquiv.symm (X.mat j i))) = octEquiv (octEquiv.symm (X.mat i j))
    rw [octEquiv_star, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact congrFun (congrFun X.2.1 i) j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma mat_hermEquiv (X : Herm3 ℝ) (i j : Fin 3) : (hermEquiv X).mat i j = octEquiv (X.1 i j) := rfl

/-- `hermEquiv` respects the Jordan products. -/
lemma hermEquiv_mul (X Y : Herm3 ℝ) : hermEquiv (X * Y) = hermEquiv X * hermEquiv Y := by
  refine Subtype.val_injective (Matrix.ext fun i j => ?_)
  change octEquiv ((X * Y).1 i j) = (hermEquiv X * hermEquiv Y).mat i j
  rw [mat_mul, Herm3.mul_entry, map_smul, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three, one_div]
  simp only [map_add, octEquiv_mul, mat_hermEquiv]

/-- **Definition 2.1**, "exceptional": there is no injective linear map `φ` from `J = H₃(𝕆)` to an
associative algebra with `φ(X ∘ Y) = (φ(X) φ(Y) + φ(Y) φ(X)) / 2`. -/
theorem albert_exceptional {A : Type*} [Ring A] [Algebra ℝ A] (φ : J →ₗ[ℝ] A)
    (hφ : Function.Injective φ) :
    ¬ ∀ X Y, φ (X * Y) = (1 / 2 : ℝ) • (φ X * φ Y + φ Y * φ X) := by
  intro h
  refine EiconalAlgebra.Herm3.glennie_ne_zero (k := ℝ)
    (EiconalAlgebra.glennie_eq_zero_of_map (φ ∘ₗ hermEquiv.toLinearMap) (fun x y => ?_)
      (hφ.comp hermEquiv.injective) _ _ _)
  change (2 : ℝ) • φ (hermEquiv (x * y)) = φ (hermEquiv x) * φ (hermEquiv y) +
    φ (hermEquiv y) * φ (hermEquiv x)
  rw [hermEquiv_mul, h, smul_smul]
  norm_num

end ScalarResidue
