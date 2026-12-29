/-
Section 2 of "A Mapping Calculus for the Hyperbolic Atlas": the category of symmetric pairs, on the
level of Lie algebras, and the ladder `ℍ² → ℍ³ → …` in it.

A morphism of the paper's category `ℋ` is "a smooth equivariant map of pairs
`(G_X, K_X) → (G_Y, K_Y)`" whose map `X → Y` is a totally geodesic isometric embedding. The proof of
Proposition 5.1 uses of a morphism only the homomorphism of Lie algebras that it induces. This file
defines the category `SymPair` of all symmetric pairs `(𝔤, θ)` with `𝔤` finite-dimensional, and all
homomorphisms that map `𝔨_X` into `𝔨_Y`. The object `𝔰𝔬(n,1)` with its Cartan involution is `hyp n`,
and the ladder maps come from the inclusions `ℝⁿ → ℝⁿ⁺¹`.
-/
import AtlasMapping.Lorentz
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Widesubcategory

namespace AtlasMapping

open Matrix Module CategoryTheory
open LieAlgebra.Orthogonal (so so' mem_so)

/-! ### Isometric embeddings give homomorphisms -/

section Embed

variable {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

/-- The skew matrix `P A Pᵀ`. -/
def conjSo (P : Matrix m' m ℝ) (A : so m ℝ) : so m' ℝ :=
  ⟨P * A.1 * Pᵀ, by
    have h := (mem_so m ℝ A.1).1 A.2
    rw [mem_so, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]⟩

/-- The homomorphism `𝔰𝔬(n,1) → 𝔰𝔬(n',1)`, `[A, v] ↦ [P A Pᵀ, P v]`, of an isometric embedding
`P : ℝⁿ → ℝⁿ'`. -/
def embed (P : Matrix m' m ℝ) (hP : Pᵀ * P = 1) : so' m (Fin 1) ℝ →ₗ⁅ℝ⁆ so' m' (Fin 1) ℝ where
  toFun X := el (conjSo P (skewPart X)) (P *ᵥ vecPart X)
  map_add' X Y := by
    rw [el_add, el_inj]
    refine ⟨Subtype.ext ?_, by rw [← mulVec_add]; rfl⟩
    change P * ((skewPart X).1 + (skewPart Y).1) * Pᵀ = P * _ * Pᵀ + P * _ * Pᵀ
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    rw [RingHom.id_apply, smul_el, el_inj]
    refine ⟨Subtype.ext ?_, by rw [← mulVec_smul]; rfl⟩
    change P * (c • (skewPart X).1) * Pᵀ = c • (P * _ * Pᵀ)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  map_lie' {X Y} := by
    obtain ⟨A, v, rfl⟩ : ∃ A v, X = el A v := ⟨_, _, (el_parts X).symm⟩
    obtain ⟨B, w, rfl⟩ : ∃ A v, Y = el A v := ⟨_, _, (el_parts Y).symm⟩
    have hP' (M : Matrix m m' ℝ) : Pᵀ * (P * M) = M := by
      rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
    have hvec (v w : m → ℝ) : P * (vecMulVec v w * Pᵀ) = vecMulVec (P *ᵥ v) (P *ᵥ w) := by
      rw [vecMulVec_mul, mul_vecMulVec, vecMul_transpose]
    simp only [lie_el, skewPart_el, vecPart_el, el_inj]
    constructor
    · refine Subtype.ext ?_
      change P * (A.1 * B.1 - B.1 * A.1 + (vecMulVec v w - vecMulVec w v)) * Pᵀ =
        P * A.1 * Pᵀ * (P * B.1 * Pᵀ) - P * B.1 * Pᵀ * (P * A.1 * Pᵀ) +
          (vecMulVec (P *ᵥ v) (P *ᵥ w) - vecMulVec (P *ᵥ w) (P *ᵥ v))
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        hP', hvec]
    · change P *ᵥ (A.1 *ᵥ w - B.1 *ᵥ v) = (P * A.1 * Pᵀ) *ᵥ (P *ᵥ w) - (P * B.1 * Pᵀ) *ᵥ (P *ᵥ v)
      simp only [mulVec_mulVec, mulVec_sub, Matrix.mul_assoc, hP, Matrix.mul_one]

theorem embed_el (P : Matrix m' m ℝ) (hP : Pᵀ * P = 1) (A : so m ℝ) (v : m → ℝ) :
    embed P hP (el A v) = el (conjSo P A) (P *ᵥ v) := rfl

/-- The homomorphism commutes with the Cartan involutions. -/
theorem embed_cartan (P : Matrix m' m ℝ) (hP : Pᵀ * P = 1) (X : so' m (Fin 1) ℝ) :
    embed P hP (cartan X) = cartan (embed P hP X) := by
  obtain ⟨A, v, rfl⟩ : ∃ A v, X = el A v := ⟨_, _, (el_parts X).symm⟩
  rw [cartan_el, embed_el, embed_el, cartan_el, mulVec_neg]

theorem embed_injective (P : Matrix m' m ℝ) (hP : Pᵀ * P = 1) :
    Function.Injective (embed P hP) := by
  rw [injective_iff_map_eq_zero]
  intro X h
  obtain ⟨A, v, rfl⟩ : ∃ A v, X = el A v := ⟨_, _, (el_parts X).symm⟩
  rw [embed_el, el_eq_zero] at h
  rw [el_eq_zero]
  constructor
  · have h1 : P * A.1 * Pᵀ = 0 := congrArg Subtype.val h.1
    refine Subtype.ext ?_
    have h2 : Pᵀ * (P * A.1 * Pᵀ) * P = A.1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hP, Matrix.mul_one, ← Matrix.mul_assoc, hP,
        Matrix.one_mul]
    rw [← h2, h1, Matrix.mul_zero, Matrix.zero_mul]
    rfl
  · have h2 : Pᵀ *ᵥ (P *ᵥ v) = v := by rw [mulVec_mulVec, hP, one_mulVec]
    rw [← h2, h.2, mulVec_zero]

end Embed

/-- The inclusion `ℝⁿ → ℝⁿ⁺¹` that adds a last coordinate `0`. -/
def incl (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ := fun i j => if i = j.castSucc then 1 else 0

theorem incl_transpose_mul (n : ℕ) : (incl n)ᵀ * incl n = 1 := by
  ext i j
  simp [Matrix.mul_apply, incl, Matrix.one_apply, Fin.castSucc_inj, eq_comm]

/-- The Lie algebra homomorphism `𝔰𝔬(n,1) → 𝔰𝔬(n+1,1)` of the ladder map M1. -/
def up (n : ℕ) : so1 n →ₗ⁅ℝ⁆ so1 (n + 1) := embed (incl n) (incl_transpose_mul n)

theorem up_cartan (n : ℕ) (X : so1 n) : up n (cartan X) = cartan (up n X) := embed_cartan _ _ X

/-! ### The category of symmetric pairs -/

/-- A symmetric pair on the level of Lie algebras: a finite-dimensional real Lie algebra `𝔤` with
an involutive automorphism `θ`. The subalgebra `𝔨` is the fixed space of `θ`. This keeps `G`, `K`
and `θ` of the paper's tuple; the other entries are read off from them. -/
structure SymPair where
  /-- the Lie algebra -/
  alg : Type
  [lieRing : LieRing alg]
  [lieAlgebra : LieAlgebra ℝ alg]
  [finiteDimensional : FiniteDimensional ℝ alg]
  /-- the involution -/
  θ : alg ≃ₗ⁅ℝ⁆ alg
  θ_θ : ∀ x, θ (θ x) = x

namespace SymPair

attribute [instance] lieRing lieAlgebra finiteDimensional

/-- A homomorphism of pairs: a Lie algebra homomorphism that maps `𝔨_X` into `𝔨_Y`. -/
@[ext] structure Hom (X Y : SymPair) where
  /-- the homomorphism of Lie algebras -/
  toLie : X.alg →ₗ⁅ℝ⁆ Y.alg
  map_fixed : ∀ x, X.θ x = x → Y.θ (toLie x) = toLie x

instance : Category SymPair where
  Hom := Hom
  id X := ⟨LieHom.id, fun _ h => h⟩
  comp f g := ⟨g.toLie.comp f.toLie, fun x h => g.map_fixed _ (f.map_fixed x h)⟩

theorem hom_ext {X Y : SymPair} {f g : X ⟶ Y} (h : ∀ x, f.toLie x = g.toLie x) : f = g :=
  Hom.ext (LieHom.ext h)

theorem comp_toLie {X Y Z : SymPair} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.alg) :
    (f ≫ g).toLie x = g.toLie (f.toLie x) := rfl

/-- The map `X → Y` of symmetric spaces that belongs to `f` is constant when `f` maps all of `𝔤_X`
into `𝔨_Y`. -/
def IsConst {X Y : SymPair} (f : X ⟶ Y) : Prop := ∀ x, Y.θ (f.toLie x) = f.toLie x

theorem isConst_of_eq_zero {X Y : SymPair} {f : X ⟶ Y} (h : f.toLie = 0) : IsConst f := by
  intro x
  rw [h, _root_.zero_apply, map_zero]

end SymPair

/-- The object `ℍⁿ_ℝ`: the pair of `𝔰𝔬(n,1)` and its Cartan involution. -/
def hyp (n : ℕ) : SymPair where
  alg := so1 n
  θ := cartan
  θ_θ := cartan_cartan

/-- The ladder map M1, `ι_n : ℍⁿ → ℍⁿ⁺¹`. -/
def ladderMap (n : ℕ) : hyp n ⟶ hyp (n + 1) where
  toLie := up n
  map_fixed x h := (up_cartan n x).symm.trans (congrArg (up n) h)

/-- The directed system `ℍ² → ℍ³ → ℍ⁴ → …` of Section 5. The object with index `k` is `ℍᵏ⁺²`. -/
def ladder : ℕ ⥤ SymPair := Functor.ofSequence fun k => ladderMap (k + 2)

theorem ladder_obj (k : ℕ) : ladder.obj k = hyp (k + 2) := rfl

theorem ladder_map_succ (k : ℕ) : ladder.map (homOfLE (Nat.le_add_right k 1)) = ladderMap (k + 2) :=
  Functor.ofSequence_map_homOfLE_succ _ k

/-- The ladder maps are not constant, already for `n ≥ 1`. -/
theorem ladderMap_not_isConst (n : ℕ) [NeZero n] : ¬SymPair.IsConst (ladderMap n) := by
  intro h
  have h1 := h (el 0 (Pi.single 0 1))
  change cartan (up n _) = up n _ at h1
  rw [up, embed_el, cartan_el, el_inj] at h1
  have h2 := congrFun h1.2 (Fin.castSucc 0)
  simp [incl] at h2
  linarith

end AtlasMapping
