/-
Sections 3.1, 3.2 and 5.1 of "A Mapping Calculus for the Hyperbolic Atlas": the family M1 for
`ℝ, ℂ, ℍ` and the family M2, as maps of symmetric pairs.

For a field `𝔽` of the paper let `𝔰𝔲(n,1;𝔽)` be the Lie algebra of the matrices `X` over `𝔽` with
`X* J + J X = 0`, where `J = diag(1, …, 1, -1)`, and with a trace in the span of the commutators of
`𝔽`. This is `𝔰𝔬(n,1)`, `𝔰𝔲(n,1)` and `𝔰𝔭(n,1)` for `𝔽 = ℝ, ℂ, ℍ`, the algebra of the group `G` in
Table 1. The involution is the conjugation by `J`. One construction gives both families: a
homomorphism `φ : 𝔽 → 𝔽'` and an isometric embedding `P : ℝⁿ → ℝⁿ'` give the map
`X ↦ P φ(X) P*`. All these maps lie in the category `Emb` of `NoColimit.lean`, they commute with
each other, and M2 maps the real ladder into the complex and the quaternionic one.
-/
import AtlasMapping.NoColimit
import Mathlib.Analysis.Quaternion

namespace AtlasMapping

open Matrix CategoryTheory Limits
open LieAlgebra.Orthogonal (so')

attribute [local instance 100] LieRing.ofAssociativeRing

section Field

variable (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽]
variable (m : Type) [Fintype m] [DecidableEq m]

/-- The real span of the commutators `a b - b a`: zero for `ℝ` and `ℂ`, and the imaginary
quaternions for `ℍ`. -/
def commutators : Submodule ℝ 𝔽 := Submodule.span ℝ {x | ∃ a b : 𝔽, x = a * b - b * a}

/-- `J = diag(1, …, 1, -1)`. The last index is the coordinate `x₀` of the paper. -/
def formJ : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) 𝔽 := diagonal (Sum.elim (fun _ => 1) fun _ => -1)

omit [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽] in
theorem formJ_mul_self : formJ 𝔽 m * formJ 𝔽 m = 1 := by
  rw [formJ, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun i => by rcases i with i | i <;> simp)

omit [Algebra ℝ 𝔽] [StarModule ℝ 𝔽] [Fintype m] in
theorem formJ_star : (formJ 𝔽 m)ᴴ = formJ 𝔽 m := by
  rw [formJ, diagonal_conjTranspose]
  exact congrArg diagonal (funext fun i => by rcases i with i | i <;> simp)

variable {𝔽 m}

omit [StarRing 𝔽] [StarModule ℝ 𝔽] in
theorem trace_lie_mem {n : Type} [Fintype n] (X Y : Matrix n n 𝔽) :
    trace (X * Y - Y * X) ∈ commutators 𝔽 := by
  have h : trace (X * Y - Y * X) = ∑ i, ∑ j, (X i j * Y j i - Y j i * X i j) := by
    simp only [Finset.sum_sub_distrib]
    rw [trace_sub, Finset.sum_comm (f := fun i j => Y j i * X i j)]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.subset_span ⟨_, _, rfl⟩

variable (𝔽 m)

/-- `𝔰𝔲(n,1;𝔽)`: the matrices with `X* J = -J X` and with a trace in the span of the commutators.
For `𝔽 = ℝ, ℂ, ℍ` this is `𝔰𝔬(n,1)`, `𝔰𝔲(n,1)`, `𝔰𝔭(n,1)`. -/
def su1 : LieSubalgebra ℝ (Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) 𝔽) where
  carrier := {X | Xᴴ * formJ 𝔽 m = -(formJ 𝔽 m * X) ∧ trace X ∈ commutators 𝔽}
  add_mem' {X Y} hX hY := by
    refine ⟨?_, by rw [trace_add]; exact Submodule.add_mem _ hX.2 hY.2⟩
    rw [conjTranspose_add, Matrix.add_mul, hX.1, hY.1, Matrix.mul_add, neg_add]
  zero_mem' := by simp
  smul_mem' c X hX := by
    refine ⟨?_, by rw [trace_smul]; exact Submodule.smul_mem _ c hX.2⟩
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, hX.1, Matrix.mul_smul, smul_neg]
  lie_mem' {X Y} hX hY := by
    refine ⟨?_, trace_lie_mem X Y⟩
    change (X * Y - Y * X)ᴴ * _ = -(_ * (X * Y - Y * X))
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, hX.1, hY.1, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hX.1, hY.1]
    simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel

variable {𝔽 m}

theorem mem_su1 (X : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) 𝔽) :
    X ∈ su1 𝔽 m ↔ Xᴴ * formJ 𝔽 m = -(formJ 𝔽 m * X) ∧ trace X ∈ commutators 𝔽 := Iff.rfl

/-- The Cartan involution `X ↦ J X J`. -/
def cartanF : su1 𝔽 m ≃ₗ⁅ℝ⁆ su1 𝔽 m :=
  have hJ (M : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) 𝔽) : formJ 𝔽 m * (formJ 𝔽 m * M) = M := by
    rw [← Matrix.mul_assoc, formJ_mul_self, Matrix.one_mul]
  have hmem (X : su1 𝔽 m) : formJ 𝔽 m * X.1 * formJ 𝔽 m ∈ su1 𝔽 m := by
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_mul, conjTranspose_mul, formJ_star, X.2.1]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    · have h : trace (formJ 𝔽 m * X.1 * formJ 𝔽 m) = trace X.1 := by
        rw [formJ, trace, trace]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [diag_apply, diag_apply, mul_diagonal, diagonal_mul]
        rcases i with i | i <;> simp
      rw [h]
      exact X.2.2
  have hinv (X : su1 𝔽 m) : (⟨_, hmem ⟨_, hmem X⟩⟩ : su1 𝔽 m) = X := Subtype.ext (by
    change formJ 𝔽 m * (formJ 𝔽 m * X.1 * formJ 𝔽 m) * formJ 𝔽 m = X.1
    simp only [Matrix.mul_assoc, hJ, formJ_mul_self, Matrix.mul_one])
  { toFun := fun X => ⟨_, hmem X⟩
    invFun := fun X => ⟨_, hmem X⟩
    left_inv := hinv
    right_inv := hinv
    map_add' := fun X Y => Subtype.ext (by
      change formJ 𝔽 m * (X.1 + Y.1) * formJ 𝔽 m = _ * _ * _ + _ * _ * _
      rw [Matrix.mul_add, Matrix.add_mul])
    map_smul' := fun c X => Subtype.ext (by
      change formJ 𝔽 m * (c • X.1) * formJ 𝔽 m = c • (_ * _ * _)
      rw [Matrix.mul_smul, Matrix.smul_mul])
    map_lie' := fun {X Y} => Subtype.ext (by
      change formJ 𝔽 m * (X.1 * Y.1 - Y.1 * X.1) * formJ 𝔽 m =
        formJ 𝔽 m * X.1 * formJ 𝔽 m * (formJ 𝔽 m * Y.1 * formJ 𝔽 m) -
          formJ 𝔽 m * Y.1 * formJ 𝔽 m * (formJ 𝔽 m * X.1 * formJ 𝔽 m)
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hJ]) }

theorem cartanF_coe (X : su1 𝔽 m) : (cartanF X).1 = formJ 𝔽 m * X.1 * formJ 𝔽 m := rfl

theorem cartanF_cartanF (X : su1 𝔽 m) : cartanF (cartanF X) = X := cartanF.left_inv X

/-! ### The maps -/

variable {𝔽' : Type} [Ring 𝔽'] [StarRing 𝔽'] [Algebra ℝ 𝔽'] [StarModule ℝ 𝔽']
  {m' : Type} [Fintype m'] [DecidableEq m']

/-- The matrix `[P, 0; 0, 1]` over `𝔽` of a real matrix `P`. -/
def hat (𝔽 : Type) [Ring 𝔽] [Algebra ℝ 𝔽] (P : Matrix m' m ℝ) :
    Matrix (m' ⊕ Fin 1) (m ⊕ Fin 1) 𝔽 := (fromBlocks P 0 0 1).map (algebraMap ℝ 𝔽)

omit [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] in
theorem hat_star (P : Matrix m' m ℝ) : (hat 𝔽 P)ᴴ = hat 𝔽 Pᵀ := by
  ext i j
  rw [conjTranspose_apply, hat, hat, map_apply, map_apply, ← algebraMap_star_comm, star_trivial]
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · rfl
  · simp [Subsingleton.elim i j]

omit [StarRing 𝔽] [StarModule ℝ 𝔽] [DecidableEq m] [Fintype m'] [DecidableEq m'] in
theorem hat_mul {k : Type} (P : Matrix m' m ℝ) (Q : Matrix m k ℝ) :
    hat 𝔽 P * hat 𝔽 Q = hat 𝔽 (P * Q) := by
  rw [hat, hat, hat, ← Matrix.map_mul, fromBlocks_multiply]
  simp

omit [StarRing 𝔽] [StarModule ℝ 𝔽] [Fintype m] in
theorem hat_one : hat 𝔽 (1 : Matrix m m ℝ) = 1 := by
  rw [hat, fromBlocks_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)

omit [StarRing 𝔽] [StarModule ℝ 𝔽] in
theorem formJ_mul_hat (P : Matrix m' m ℝ) : formJ 𝔽 m' * hat 𝔽 P = hat 𝔽 P * formJ 𝔽 m := by
  ext i j
  rw [formJ, formJ, diagonal_mul, mul_diagonal]
  rcases i with i | i <;> rcases j with j | j <;> simp [hat]

omit [StarRing 𝔽] [StarModule ℝ 𝔽] [DecidableEq m] [DecidableEq m'] in
theorem trace_hat_mul (P : Matrix m' m ℝ) (Y : Matrix (m ⊕ Fin 1) (m' ⊕ Fin 1) 𝔽) :
    trace (hat 𝔽 P * Y) = trace (Y * hat 𝔽 P) := by
  simp only [trace, diag_apply, mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Algebra.commutes _ _

omit [StarModule ℝ 𝔽] [StarModule ℝ 𝔽'] [Fintype m] in
theorem map_formJ (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') : (formJ 𝔽 m).map φ = formJ 𝔽' m := by
  rw [formJ, diagonal_map (map_zero φ), formJ]
  exact congrArg diagonal (funext fun i => by rcases i with i | i <;> simp)

omit [StarModule ℝ 𝔽] [StarModule ℝ 𝔽'] [Fintype m] [DecidableEq m] in
theorem map_star' (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (X : Matrix m m 𝔽) : (X.map φ)ᴴ = Xᴴ.map φ := by
  ext i j
  exact (map_star φ (X j i)).symm

/-- The homomorphism `X ↦ P φ(X) P*`. -/
def mapF (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (P : Matrix m' m ℝ) (hP : Pᵀ * P = 1) :
    su1 𝔽 m →ₗ⁅ℝ⁆ su1 𝔽' m' where
  toFun X := ⟨hat 𝔽' P * X.1.map φ * hat 𝔽' Pᵀ, by
    refine ⟨?_, ?_⟩
    · have h1 : (X.1.map φ)ᴴ * formJ 𝔽' m = -(formJ 𝔽' m * X.1.map φ) := by
        rw [map_star', ← map_formJ φ, ← Matrix.map_mul, X.2.1, ← Matrix.map_mul]
        ext i j
        exact map_neg φ _
      rw [conjTranspose_mul, conjTranspose_mul, hat_star, hat_star, transpose_transpose,
        Matrix.mul_assoc, Matrix.mul_assoc,
        ← formJ_mul_hat, ← Matrix.mul_assoc _ (formJ 𝔽' m), h1]
      simp only [← Matrix.mul_assoc, formJ_mul_hat, Matrix.mul_neg, Matrix.neg_mul]
    · rw [Matrix.mul_assoc, trace_hat_mul, Matrix.mul_assoc, hat_mul, hP, hat_one, Matrix.mul_one]
      have h1 : trace (X.1.map φ) = φ (trace X.1) := by
        simp [trace, map_sum]
      rw [h1]
      refine (Submodule.map_span_le φ.toAlgHom.toLinearMap _ (commutators 𝔽')).2 ?_
        (Submodule.mem_map_of_mem X.2.2)
      rintro _ ⟨a, b, rfl⟩
      exact Submodule.subset_span ⟨φ a, φ b, by simp⟩⟩
  map_add' X Y := Subtype.ext (by
    change hat 𝔽' P * (X.1 + Y.1).map φ * _ = _ * _ * _ + _ * _ * _
    rw [Matrix.map_add _ (map_add φ), Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by
    change hat 𝔽' P * (c • X.1).map φ * _ = c • (_ * _ * _)
    rw [Matrix.map_smul _ _ (map_smul φ c), Matrix.mul_smul, Matrix.smul_mul])
  map_lie' {X Y} := Subtype.ext (by
    have h (M : Matrix (m ⊕ Fin 1) (m' ⊕ Fin 1) 𝔽') : hat 𝔽' Pᵀ * (hat 𝔽' P * M) = M := by
      rw [← Matrix.mul_assoc, hat_mul, hP, hat_one, Matrix.one_mul]
    change hat 𝔽' P * (X.1 * Y.1 - Y.1 * X.1).map φ * hat 𝔽' Pᵀ =
      hat 𝔽' P * X.1.map φ * hat 𝔽' Pᵀ * (hat 𝔽' P * Y.1.map φ * hat 𝔽' Pᵀ) -
        hat 𝔽' P * Y.1.map φ * hat 𝔽' Pᵀ * (hat 𝔽' P * X.1.map φ * hat 𝔽' Pᵀ)
    rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h])

theorem mapF_coe (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (P : Matrix m' m ℝ) (hP : Pᵀ * P = 1) (X : su1 𝔽 m) :
    (mapF φ P hP X).1 = hat 𝔽' P * X.1.map φ * hat 𝔽' Pᵀ := rfl

/-- The homomorphism commutes with the Cartan involutions. -/
theorem mapF_cartanF (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (P : Matrix m' m ℝ) (hP : Pᵀ * P = 1) (X : su1 𝔽 m) :
    mapF φ P hP (cartanF X) = cartanF (mapF φ P hP X) := by
  refine Subtype.ext ?_
  rw [mapF_coe, cartanF_coe, cartanF_coe, mapF_coe, Matrix.map_mul, Matrix.map_mul, map_formJ]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    formJ_mul_hat, Matrix.mul_assoc _ (formJ 𝔽' m) (hat 𝔽' Pᵀ), formJ_mul_hat, ← Matrix.mul_assoc]

theorem mapF_injective (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (hφ : Function.Injective φ) (P : Matrix m' m ℝ)
    (hP : Pᵀ * P = 1) : Function.Injective (mapF (𝔽 := 𝔽) φ P hP) := by
  intro X Y h
  have h1 (X : su1 𝔽 m) : hat 𝔽' Pᵀ * (mapF φ P hP X).1 * hat 𝔽' P = X.1.map φ := by
    rw [mapF_coe, Matrix.mul_assoc, Matrix.mul_assoc, hat_mul, hP, hat_one, Matrix.mul_one,
      ← Matrix.mul_assoc, hat_mul, hP, hat_one, Matrix.one_mul]
  refine Subtype.ext (Matrix.map_injective hφ ?_)
  change X.1.map φ = Y.1.map φ
  rw [← h1 X, h, h1 Y]

/-- The composite of two of the maps. -/
theorem mapF_mapF {𝔽'' : Type} [Ring 𝔽''] [StarRing 𝔽''] [Algebra ℝ 𝔽''] [StarModule ℝ 𝔽'']
    {m'' : Type} [Fintype m''] [DecidableEq m''] (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (ψ : 𝔽' →⋆ₐ[ℝ] 𝔽'')
    (P : Matrix m' m ℝ) (hP : Pᵀ * P = 1) (Q : Matrix m'' m' ℝ) (hQ : Qᵀ * Q = 1)
    (X : su1 𝔽 m) : (mapF ψ Q hQ (mapF φ P hP X)).1 =
      hat 𝔽'' (Q * P) * X.1.map (ψ ∘ φ) * hat 𝔽'' (Q * P)ᵀ := by
  have h (P : Matrix m' m ℝ) : (hat 𝔽' P).map ψ = hat 𝔽'' P := by
    ext i j
    exact AlgHomClass.commutes ψ _
  have h' (P : Matrix m m' ℝ) : (hat 𝔽' P).map ψ = hat 𝔽'' P := by
    ext i j
    exact AlgHomClass.commutes ψ _
  rw [mapF_coe, mapF_coe, Matrix.map_mul, Matrix.map_mul, h, h', transpose_mul, ← hat_mul,
    ← hat_mul, Matrix.map_map]
  simp only [Matrix.mul_assoc]

/-! ### The three fields -/

omit [DecidableEq m] [Fintype m] in
/-- `ℝ` and `ℂ` have no commutators. -/
theorem commutators_eq_bot (K : Type) [CommRing K] [Algebra ℝ K] : commutators K = ⊥ := by
  rw [commutators, Submodule.span_eq_bot]
  rintro _ ⟨a, b, rfl⟩
  rw [mul_comm, sub_self]

/-- For `𝔽 = ℂ` the algebra is `𝔰𝔲(n,1)`. -/
theorem mem_su1_complex (X : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) ℂ) :
    X ∈ su1 ℂ m ↔ Xᴴ * formJ ℂ m = -(formJ ℂ m * X) ∧ trace X = 0 := by
  rw [mem_su1, commutators_eq_bot, Submodule.mem_bot]

/-- For `𝔽 = ℝ` the algebra is `𝔰𝔬(n,1)`. -/
theorem su1_real : su1 ℝ m = so' m (Fin 1) ℝ := by
  ext X
  have h : X ∈ so' m (Fin 1) ℝ ↔ Xᴴ * formJ ℝ m = -(formJ ℝ m * X) := by
    rw [so', mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg,
      conjTranspose_eq_transpose_of_trivial]
    rfl
  rw [h, mem_su1, commutators_eq_bot, Submodule.mem_bot, and_iff_left_iff_imp]
  intro h1
  rw [← h] at h1
  have h2 := (mem_so'_iff X).1 h1
  rw [trace, Fintype.sum_sum_type, Fin.sum_univ_one, diag_apply, h2.2.2, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := h2.1 i i
  rw [diag_apply]
  linarith

end Field

section Quaternions

open Quaternion

variable {m : Type} [Fintype m] [DecidableEq m]

instance : StarModule ℝ ℍ[ℝ] := ⟨fun r q => by ext <;> simp⟩

/-- For `ℍ` the span of the commutators is the space of the imaginary quaternions. -/
theorem mem_commutators_quaternion (q : ℍ[ℝ]) : q ∈ commutators ℍ[ℝ] ↔ q.re = 0 := by
  let reL : ℍ[ℝ] →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  constructor
  · intro h
    have h1 : commutators ℍ[ℝ] ≤ LinearMap.ker reL := by
      rw [commutators, Submodule.span_le]
      rintro _ ⟨a, b, rfl⟩
      change (a * b - b * a).re = 0
      simp
      ring
    exact h1 h
  · intro h
    let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    let k : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
    have h1 (a b : ℍ[ℝ]) (c : ℝ) : c • (a * b - b * a) ∈ commutators ℍ[ℝ] :=
      Submodule.smul_mem _ c (Submodule.subset_span ⟨a, b, rfl⟩)
    have h2 : q = (q.imI / 2) • (j * k - k * j) + (q.imJ / 2) • (k * i - i * k) +
        (q.imK / 2) • (i * j - j * i) := by
      ext <;> simp [h, i, j, k] <;> ring
    rw [h2]
    exact Submodule.add_mem _ (Submodule.add_mem _ (h1 _ _ _) (h1 _ _ _)) (h1 _ _ _)

/-- For `𝔽 = ℍ` the condition on the trace holds by itself, and the algebra is `𝔰𝔭(n,1)`. -/
theorem mem_su1_quaternion (X : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) ℍ[ℝ]) :
    X ∈ su1 ℍ[ℝ] m ↔ Xᴴ * formJ ℍ[ℝ] m = -(formJ ℍ[ℝ] m * X) := by
  rw [mem_su1, and_iff_left_iff_imp, mem_commutators_quaternion]
  intro h
  let reA : ℍ[ℝ] →+ ℝ := { toFun := fun q => q.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h1 (i : m ⊕ Fin 1) : reA (X i i) = 0 := by
    have h2 := congrArg reA (congrFun (congrFun h i) i)
    rw [formJ, mul_diagonal, conjTranspose_apply, Matrix.neg_apply, diagonal_mul] at h2
    change (X i i).re = 0
    rcases i with i | i
    · have h3 : (star (X (.inl i) (.inl i)) * 1).re = (-(1 * X (.inl i) (.inl i))).re := h2
      simp at h3
      linarith
    · have h3 : (star (X (.inr i) (.inr i)) * -1).re = (-(-1 * X (.inr i) (.inr i))).re := h2
      simp at h3
      linarith
  change reA (∑ i, X i i) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => h1 i

end Quaternions

/-! ### The spaces and the families M1 and M2 -/

section Families

variable (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽] [FiniteDimensional ℝ 𝔽]
variable {𝔽' : Type} [Ring 𝔽'] [StarRing 𝔽'] [Algebra ℝ 𝔽'] [StarModule ℝ 𝔽']
  [FiniteDimensional ℝ 𝔽']

/-- The object `ℍⁿ_𝔽`: the pair of `𝔰𝔲(n,1;𝔽)` and its Cartan involution. -/
def hypF (n : ℕ) : SymPair where
  alg := su1 𝔽 (Fin n)
  finiteDimensional := FiniteDimensional.finiteDimensional_submodule (su1 𝔽 (Fin n)).toSubmodule
  θ := cartanF
  θ_θ := cartanF_cartanF

variable {𝔽}

/-- The map `ℍⁿ_𝔽 → ℍⁿ'_𝔽'` of `φ : 𝔽 → 𝔽'` and an isometric embedding `P : ℝⁿ → ℝⁿ'`. -/
def pairMap (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') {n n' : ℕ} (P : Matrix (Fin n') (Fin n) ℝ) (hP : Pᵀ * P = 1) :
    hypF 𝔽 n ⟶ hypF 𝔽' n' where
  toLie := mapF φ P hP
  map_fixed X h := (mapF_cartanF φ P hP X).symm.trans (congrArg (mapF φ P hP) h)

theorem pairMap_immersion (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (hφ : Function.Injective φ) {n n' : ℕ}
    (P : Matrix (Fin n') (Fin n) ℝ) (hP : Pᵀ * P = 1) : immersion (pairMap φ P hP) :=
  immersion_of_injective _ (mapF_injective φ hφ P hP) (mapF_cartanF φ P hP)

variable (𝔽)

/-- **Section 3.1**, M1 for `𝔽 = ℝ, ℂ, ℍ`: `ι_n : ℍⁿ_𝔽 → ℍⁿ⁺¹_𝔽`, which adds a coordinate `0`. -/
def M1 (n : ℕ) : hypF 𝔽 n ⟶ hypF 𝔽 (n + 1) :=
  pairMap (.id ℝ 𝔽) (incl n) (incl_transpose_mul n)

variable {𝔽}

/-- **Section 3.2**, M2: `ℍⁿ_𝔽 → ℍⁿ_𝔽'` for `φ : 𝔽 → 𝔽'`, applied to the entries. -/
def M2 (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (n : ℕ) : hypF 𝔽 n ⟶ hypF 𝔽' n :=
  pairMap φ 1 (by rw [transpose_one, Matrix.one_mul])

/-- M1 and M2 commute. -/
theorem M1_M2 (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (n : ℕ) : M1 𝔽 n ≫ M2 φ (n + 1) = M2 φ n ≫ M1 𝔽' n := by
  refine SymPair.hom_ext fun X => Subtype.ext ?_
  have h1 (k : ℕ) : (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1 = 1 := by
    rw [transpose_one, Matrix.one_mul]
  refine (mapF_mapF (.id ℝ 𝔽) φ _ (incl_transpose_mul n) 1 (h1 _) X).trans
    (Eq.trans ?_ (mapF_mapF φ (.id ℝ 𝔽') 1 (h1 _) _ (incl_transpose_mul n) X).symm)
  rw [Matrix.one_mul, Matrix.mul_one]
  rfl

/-- The arrow M1 of `Emb`. -/
def M1E (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽] [FiniteDimensional ℝ 𝔽]
    (n : ℕ) : (⟨hypF 𝔽 n⟩ : Emb) ⟶ ⟨hypF 𝔽 (n + 1)⟩ :=
  ⟨M1 𝔽 n, pairMap_immersion _ Function.injective_id _ _⟩

/-- The arrow M2 of `Emb`. -/
def M2E (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (hφ : Function.Injective φ) (n : ℕ) :
    (⟨hypF 𝔽 n⟩ : Emb) ⟶ ⟨hypF 𝔽' n⟩ :=
  ⟨M2 φ n, pairMap_immersion _ hφ _ _⟩

/-- **Section 5.1**: the ladder `ℍ²_𝔽 → ℍ³_𝔽 → …`. -/
def ladderF (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽]
    [FiniteDimensional ℝ 𝔽] : ℕ ⥤ Emb := Functor.ofSequence fun k => M1E 𝔽 (k + 2)

theorem ladderF_map_succ (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽]
    [FiniteDimensional ℝ 𝔽] (k : ℕ) :
    (ladderF 𝔽).map (homOfLE (Nat.le_add_right k 1)) = M1E 𝔽 (k + 2) :=
  Functor.ofSequence_map_homOfLE_succ _ k

/-- **Section 5.1**, "M2 maps the real ladder into them": M2 is a map of ladders. -/
def M2Ladder (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (hφ : Function.Injective φ) : ladderF 𝔽 ⟶ ladderF 𝔽' :=
  NatTrans.ofSequence (fun k => M2E φ hφ (k + 2)) fun k => by
    rw [ladderF_map_succ, ladderF_map_succ]
    exact WideSubcategory.hom_ext immersion (M1_M2 φ (k + 2))

end Families

/-! ### The real case -/

/-- The object `ℍⁿ_ℝ` of this file is the object `hyp n` of `Pairs.lean`. -/
def realIso (n : ℕ) : hyp n ≅ hypF ℝ n :=
  have hmem (X : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) :
      X ∈ so' (Fin n) (Fin 1) ℝ ↔ X ∈ su1 ℝ (Fin n) := by rw [su1_real]
  have hθ (X : so1 n) : (cartan X).1 = formJ ℝ (Fin n) * X.1 * formJ ℝ (Fin n) := by
    rw [cartan_coe]
    ext i j
    rw [formJ, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul]
    rcases i with i | i <;> rcases j with j | j <;> simp
  { hom :=
      { toLie :=
          { toFun := fun X : so1 n => (⟨X.1, (hmem _).1 X.2⟩ : su1 ℝ (Fin n))
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            map_lie' := rfl }
        map_fixed := fun X h => Subtype.ext ((hθ X).symm.trans (congrArg Subtype.val h)) }
    inv :=
      { toLie :=
          { toFun := fun X : su1 ℝ (Fin n) => (⟨X.1, (hmem _).2 X.2⟩ : so1 n)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            map_lie' := rfl }
        map_fixed := fun X h => Subtype.ext ((hθ _).trans (congrArg Subtype.val h)) }
    hom_inv_id := rfl
    inv_hom_id := rfl }

/-- Under this identification the ladder map `ladderMap n` is M1. -/
theorem realIso_ladderMap (n : ℕ) :
    ladderMap n ≫ (realIso (n + 1)).hom = (realIso n).hom ≫ M1 ℝ n := by
  refine SymPair.hom_ext fun X => Subtype.ext ?_
  obtain ⟨A, v, rfl⟩ : ∃ A v, X = el A v := ⟨_, _, (el_parts (m := Fin n) X).symm⟩
  change elMat (incl n * A.1 * (incl n)ᵀ) (incl n *ᵥ v) =
    hat ℝ (incl n) * (elMat A.1 v).map (StarAlgHom.id ℝ ℝ) * hat ℝ (incl n)ᵀ
  have h {k l : ℕ} (P : Matrix (Fin k) (Fin l) ℝ) : hat ℝ P = fromBlocks P 0 0 1 := by
    ext i j
    rfl
  have h1 : (elMat A.1 v).map (StarAlgHom.id ℝ ℝ) = elMat A.1 v := by
    ext i j
    rfl
  rw [h1, h, h, elMat, elMat, fromBlocks_multiply, fromBlocks_multiply, replicateCol_mulVec]
  simp [← Matrix.vecMul_transpose, replicateRow_vecMul]

/-! ### The ladders over `ℝ`, `ℂ` and `ℍ` -/

/-- The inclusion `ℝ → 𝔽`. -/
def ofRealF (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽] : ℝ →⋆ₐ[ℝ] 𝔽 :=
  { Algebra.ofId ℝ 𝔽 with
    map_star' := fun r => by
      change algebraMap ℝ 𝔽 (star r) = star (algebraMap ℝ 𝔽 r)
      rw [algebraMap_star_comm] }

theorem ofRealF_injective (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽]
    [Nontrivial 𝔽] : Function.Injective (ofRealF 𝔽) := (algebraMap ℝ 𝔽).injective

open Quaternion in
/-- The inclusion `ℂ → ℍ`. -/
noncomputable def complexToQuaternion : ℂ →⋆ₐ[ℝ] ℍ[ℝ] :=
  { ofComplex with
    map_star' := fun z => by
      change ((star z : ℂ) : ℍ[ℝ]) = star (z : ℍ[ℝ])
      ext <;> simp }

theorem complexToQuaternion_injective : Function.Injective complexToQuaternion :=
  complexToQuaternion.toRingHom.injective

section Real

variable (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽] [FiniteDimensional ℝ 𝔽]
  [Nontrivial 𝔽]

/-- **Section 3.2**, the first step of M2: `ℍⁿ_ℝ → ℍⁿ_𝔽`, as an arrow of `Emb`. -/
def realM2 (n : ℕ) : hypE n ⟶ (⟨hypF 𝔽 n⟩ : Emb) :=
  ⟨(realIso n).hom ≫ M2 (ofRealF 𝔽) n, immersion.comp_mem _ _
    (fun _ hx => (realIso n).inv.map_fixed _ hx)
    (pairMap_immersion _ (ofRealF_injective 𝔽) _ _)⟩

/-- **Section 5.1**: M2 maps the real ladder into the ladder over `𝔽`. -/
def realLadder : ladderE ⟶ ladderF 𝔽 :=
  NatTrans.ofSequence (fun k => realM2 𝔽 (k + 2)) fun k => by
    rw [ladderE_map_succ, ladderF_map_succ]
    refine WideSubcategory.hom_ext immersion ?_
    change ladderMap (k + 2) ≫ (realIso (k + 3)).hom ≫ M2 (ofRealF 𝔽) (k + 3) =
      ((realIso (k + 2)).hom ≫ M2 (ofRealF 𝔽) (k + 2)) ≫ M1 𝔽 (k + 2)
    rw [← Category.assoc, realIso_ladderMap, Category.assoc, M1_M2, Category.assoc]

/-- So the ladder over `𝔽` has no cocone in `Emb` either. -/
theorem ladderF_no_cocone : IsEmpty (Cocone (ladderF 𝔽)) :=
  ⟨fun c => ladderE_no_colimit.1.false ((Cocone.precompose (realLadder 𝔽)).obj c)⟩

end Real

end AtlasMapping
