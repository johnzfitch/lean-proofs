/-
The Lie algebra `𝔰𝔬(n,1)`, for Propositions 4.1 and 5.1 of "A Mapping Calculus for the Hyperbolic
Atlas".

An element of `𝔰𝔬(n,1)` is a pair of a skew matrix `A` and a vector `v`, `el A v = [A, v; vᵀ, 0]`,
with `⁅el A v, el B w⁆ = el (⁅A, B⁆ + v ∧ w) (A w - B v)`. From this formula the file proves
that `𝔰𝔬(n,1)` is simple for `n ≥ 2`, that its dimension is `n (n + 1) / 2`, that `𝔨 = 𝔰𝔬(n)` and
`𝔭 = {el 0 v}` are the eigenspaces of the Cartan involution, and that the restricted root has
multiplicity `n - 1`, so that `ρ = (n - 1) / 2`.

Simplicity: if `el A v ≠ 0` lies in an ideal, two brackets with a boost `H = el 0 e` give a root
vector `el (w ∧ e) w` with `w ≠ 0` in the ideal, one more gives `H`, and `H` generates everything.
The proof works for `𝔰𝔬(3,1)`, whose complexification is not simple.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

namespace AtlasMapping

open Matrix Module
open LieAlgebra.Orthogonal (so so' mem_so)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `𝔰𝔬(n,1)`: the real matrices that are skew for the form `diag(1, …, 1, -1)`. The last index,
of type `Fin 1`, is the coordinate `x₀` of the paper. -/
abbrev so1 (n : ℕ) := so' (Fin n) (Fin 1) ℝ

section Blocks

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `v ∧ w = v wᵀ - w vᵀ`. -/
def wedge (v w : m → ℝ) : so m ℝ :=
  ⟨vecMulVec v w - vecMulVec w v, by
    rw [mem_so, transpose_sub, transpose_vecMulVec, transpose_vecMulVec, neg_sub]⟩

@[simp] theorem wedge_self (v : m → ℝ) : wedge v v = 0 := Subtype.ext (sub_self _)

@[simp] theorem wedge_zero (v : m → ℝ) : wedge v 0 = 0 := Subtype.ext (by simp [wedge])

theorem wedge_mulVec (v w x : m → ℝ) :
    (wedge v w).1 *ᵥ x = (w ⬝ᵥ x) • v - (v ⬝ᵥ x) • w := by
  simp only [wedge, sub_mulVec, vecMulVec_mulVec]
  simp

/-- The matrix `[A, v; vᵀ, 0]`. -/
def elMat (A : Matrix m m ℝ) (v : m → ℝ) : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) ℝ :=
  fromBlocks A (replicateCol (Fin 1) v) (replicateRow (Fin 1) v) 0

theorem mem_so'_iff (X : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) ℝ) :
    X ∈ so' m (Fin 1) ℝ ↔ (∀ i j, X (.inl j) (.inl i) = -X (.inl i) (.inl j)) ∧
      (∀ i, X (.inr 0) (.inl i) = X (.inl i) (.inr 0)) ∧ X (.inr 0) (.inr 0) = 0 := by
  have hneg (i j) : (-X) i j = -X i j := rfl
  rw [so', mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, LieAlgebra.Orthogonal.indefiniteDiagonal,
    ← Matrix.ext_iff]
  simp only [mul_diagonal, diagonal_mul, transpose_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Fin.forall_fin_one, hneg, mul_one, one_mul, mul_neg, neg_neg, neg_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j => (h1 i).1 j, fun i => (h2.1 i).symm ▸ by have := (h1 i).2; linarith,
      by linarith [h2.2]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i => ⟨fun j => h1 i j, by linarith [h2 i]⟩, fun i => by linarith [h2 i],
      by linarith⟩

theorem elMat_mem (A : so m ℝ) (v : m → ℝ) : elMat A.1 v ∈ so' m (Fin 1) ℝ := by
  rw [mem_so'_iff]
  refine ⟨fun i j => ?_, fun i => rfl, rfl⟩
  have h := congrFun (congrFun ((mem_so m ℝ A.1).1 A.2) i) j
  exact h

/-- The element `[A, v; vᵀ, 0]` of `𝔰𝔬(n,1)`, for a skew matrix `A` and a vector `v`. -/
def el (A : so m ℝ) (v : m → ℝ) : so' m (Fin 1) ℝ := ⟨elMat A.1 v, elMat_mem A v⟩

/-- The skew part `A` of `el A v`. -/
def skewPart (X : so' m (Fin 1) ℝ) : so m ℝ :=
  ⟨X.1.toBlocks₁₁, by
    rw [mem_so]
    ext i j
    exact ((mem_so'_iff X.1).1 X.2).1 i j⟩

/-- The vector `v` of `el A v`. -/
def vecPart (X : so' m (Fin 1) ℝ) : m → ℝ := fun i => X.1 (.inl i) (.inr 0)

@[simp] theorem skewPart_el (A : so m ℝ) (v : m → ℝ) : skewPart (el A v) = A := rfl

@[simp] theorem vecPart_el (A : so m ℝ) (v : m → ℝ) : vecPart (el A v) = v := rfl

@[simp] theorem el_parts (X : so' m (Fin 1) ℝ) : el (skewPart X) (vecPart X) = X := by
  have h := (mem_so'_iff X.1).1 X.2
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rw [Subsingleton.elim j 0]; rfl
  · rw [Subsingleton.elim i 0]; exact (h.2.1 j).symm
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h.2.2.symm

/-- `𝔰𝔬(n,1)` is the sum of `𝔨 = 𝔰𝔬(n)` and `𝔭 = ℝⁿ` as a vector space. -/
def elEquiv : (so m ℝ × (m → ℝ)) ≃ₗ[ℝ] so' m (Fin 1) ℝ where
  toFun p := el p.1 p.2
  invFun X := (skewPart X, vecPart X)
  left_inv _ := rfl
  right_inv := el_parts
  map_add' p q := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rcases i with i | i <;> rcases j with j | j <;> simp [el, elMat]
  map_smul' c p := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rcases i with i | i <;> rcases j with j | j <;> simp [el, elMat]

theorem elEquiv_apply (A : so m ℝ) (v : m → ℝ) : elEquiv (A, v) = el A v := rfl

theorem el_add (A B : so m ℝ) (v w : m → ℝ) : el A v + el B w = el (A + B) (v + w) :=
  (map_add elEquiv (A, v) (B, w)).symm

theorem el_sub (A B : so m ℝ) (v w : m → ℝ) : el A v - el B w = el (A - B) (v - w) :=
  (map_sub elEquiv (A, v) (B, w)).symm

theorem smul_el (c : ℝ) (A : so m ℝ) (v : m → ℝ) : c • el A v = el (c • A) (c • v) :=
  (map_smul elEquiv c (A, v)).symm

theorem el_eq_zero {A : so m ℝ} {v : m → ℝ} : el A v = 0 ↔ A = 0 ∧ v = 0 := by
  rw [← elEquiv_apply, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]

theorem el_inj {A B : so m ℝ} {v w : m → ℝ} : el A v = el B w ↔ A = B ∧ v = w := by
  rw [← elEquiv_apply, ← elEquiv_apply, elEquiv.injective.eq_iff, Prod.mk.injEq]

theorem so_apply (A : so m ℝ) (i j : m) : A.1 j i = -A.1 i j :=
  congrFun (congrFun ((mem_so m ℝ A.1).1 A.2) i) j

/-- The bracket of `𝔰𝔬(n,1)`. -/
theorem lie_el (A B : so m ℝ) (v w : m → ℝ) :
    ⁅el A v, el B w⁆ = el (⁅A, B⁆ + wedge v w) (A.1 *ᵥ w - B.1 *ᵥ v) := by
  refine Subtype.ext ?_
  change elMat A.1 v * elMat B.1 w - elMat B.1 w * elMat A.1 v = elMat (⁅A, B⁆ + wedge v w).1 _
  rw [elMat, elMat, elMat, fromBlocks_multiply, fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [wedge, LieRing.of_associative_ring_bracket, Matrix.mul_apply, vecMulVec_apply]
    ring
  · simp [Matrix.mul_apply, mulVec, dotProduct]
  · simp [Matrix.mul_apply, mulVec, dotProduct, so_apply _ _ j, mul_comm]
    ring
  · simp [Matrix.mul_apply, mul_comm]

theorem lie_boost (e : m → ℝ) (A : so m ℝ) (v : m → ℝ) :
    ⁅el 0 e, el A v⁆ = el (wedge e v) (-(A.1 *ᵥ e)) := by
  rw [lie_el, zero_lie, zero_add]
  simp

/-! ### Simplicity -/

theorem dotProduct_so_mulVec (A : so m ℝ) (e : m → ℝ) : (A.1 *ᵥ e) ⬝ᵥ e = 0 := by
  have h1 : (A.1 *ᵥ e) ⬝ᵥ e = e ⬝ᵥ (A.1 *ᵥ e) := dotProduct_comm _ _
  have h2 : e ⬝ᵥ (A.1 *ᵥ e) = (A.1ᵀ *ᵥ e) ⬝ᵥ e := by
    rw [dotProduct_mulVec, mulVec_transpose]
  rw [(mem_so m ℝ A.1).1 A.2, neg_mulVec, neg_dotProduct] at h2
  linarith

/-- For a skew matrix, `2 A = ∑ e_i ∧ A_i`, where `A_i` is the `i`-th row. -/
theorem two_smul_eq_sum_wedge (A : so m ℝ) :
    (2 : ℝ) • A = ∑ i, wedge (Pi.single i 1) (A.1 i) := by
  refine Subtype.ext (Matrix.ext fun j k => ?_)
  rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  have h (i : m) : (wedge (Pi.single i 1) (A.1 i)).1 j k =
      (if j = i then A.1 i k else 0) - if k = i then A.1 i j else 0 := by
    simp [wedge, vecMulVec_apply, Pi.single_apply]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change 2 * A.1 j k = _
  rw [so_apply A j k]
  ring

section Ideal

variable (I : LieIdeal ℝ (so' m (Fin 1) ℝ))

/-- An ideal that contains a boost along a unit vector is everything. -/
theorem eq_top_of_boost_mem {e : m → ℝ} (he : e ⬝ᵥ e = 1) (h : el 0 e ∈ I) : I = ⊤ := by
  have h1 (u : m → ℝ) : el 0 u ∈ I := by
    have h2 : ⁅el 0 e, ⁅el 0 e, el 0 u⁆⁆ = el 0 (u - (u ⬝ᵥ e) • e) := by
      rw [lie_boost, lie_boost, wedge_mulVec, he]
      simp
    have h3 : el 0 u = ⁅el 0 e, ⁅el 0 e, el 0 u⁆⁆ + (u ⬝ᵥ e) • el 0 e := by
      rw [h2, smul_el, el_add, smul_zero, add_zero, sub_add_cancel]
    rw [h3]
    exact I.add_mem (lie_mem_left _ _ I _ _ h) (I.smul_mem _ h)
  have h2 (u v : m → ℝ) : el (wedge u v) 0 ∈ I := by
    have h3 : ⁅el 0 u, el 0 v⁆ = el (wedge u v) 0 := by rw [lie_boost]; simp
    rw [← h3]
    exact lie_mem_left _ _ I _ _ (h1 u)
  have h3 (A : so m ℝ) : el A 0 ∈ I := by
    have h4 : el A 0 = (1 / 2 : ℝ) • ∑ i, el (wedge (Pi.single i 1) (A.1 i)) 0 := by
      have h5 : ∑ i, el (wedge (Pi.single i 1) (A.1 i)) 0 = el ((2 : ℝ) • A) 0 := by
        rw [two_smul_eq_sum_wedge]
        exact (map_sum (elEquiv.toLinearMap ∘ₗ LinearMap.inl ℝ (so m ℝ) (m → ℝ)) _ _).symm
      rw [h5, smul_el, smul_smul, smul_zero]
      norm_num
    rw [h4]
    exact I.smul_mem _ (I.sum_mem fun i _ => h2 _ _)
  rw [eq_top_iff]
  intro X _
  rw [← el_parts X, show el (skewPart X) (vecPart X) = el (skewPart X) 0 + el 0 (vecPart X) by
    rw [el_add, add_zero, zero_add]]
  exact I.add_mem (h3 _) (h1 _)

/-- An ideal that contains a root vector is everything. -/
theorem eq_top_of_root_mem {e w : m → ℝ} (he : e ⬝ᵥ e = 1) (hwe : w ⬝ᵥ e = 0) (hw : w ≠ 0)
    (h : el (wedge w e) w ∈ I) : I = ⊤ := by
  refine eq_top_of_boost_mem I he ?_
  have h1 : ⁅el 0 w, el (wedge w e) w⁆ = (w ⬝ᵥ w) • el 0 e := by
    rw [lie_boost, wedge_mulVec, dotProduct_comm e w, hwe, smul_el]
    simp
  have h2 : w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_self_eq_zero.1 h)
  have h3 : (w ⬝ᵥ w)⁻¹ • ⁅el 0 w, el (wedge w e) w⁆ = el 0 e := by
    rw [h1, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [← h3]
  exact I.smul_mem _ (lie_mem_right _ _ I _ _ h)

/-- An ideal of `𝔰𝔬(n,1)`, `n ≥ 2`, is zero or everything. -/
theorem ideal_eq_top [Nontrivial m] (hI : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨X, hX, hX0⟩ : ∃ X ∈ I, X ≠ 0 := by
    by_contra h
    push Not at h
    exact hI ((LieSubmodule.eq_bot_iff I).2 h)
  obtain ⟨A, v, rfl⟩ : ∃ A v, X = el A v := ⟨_, _, (el_parts X).symm⟩
  -- a unit vector `e` that is not an eigenvector
  obtain ⟨e, he, hpq⟩ : ∃ e : m → ℝ, e ⬝ᵥ e = 1 ∧ (A.1 *ᵥ e ≠ 0 ∨ v - (v ⬝ᵥ e) • e ≠ 0) := by
    by_cases hA : A = 0
    · have hv : v ≠ 0 := fun h => hX0 (el_eq_zero.2 ⟨hA, h⟩)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
      obtain ⟨j, hj⟩ := exists_ne i
      refine ⟨Pi.single j 1, by simp, Or.inr fun h => hi ?_⟩
      have := congrFun h i
      simpa [hj.symm] using this
    · have h : ∃ i, A.1 *ᵥ Pi.single i 1 ≠ 0 := by
        by_contra h
        push Not at h
        refine hA (Subtype.ext (Matrix.ext fun i j => ?_))
        have := congrFun (h j) i
        simpa using this
      obtain ⟨i, hi⟩ := h
      exact ⟨Pi.single i 1, by simp, Or.inl hi⟩
  set p := A.1 *ᵥ e with hp
  set q := v - (v ⬝ᵥ e) • e with hq
  have hpe : p ⬝ᵥ e = 0 := dotProduct_so_mulVec A e
  have hqe : q ⬝ᵥ e = 0 := by rw [hq, sub_dotProduct, smul_dotProduct, he]; simp
  have hY1 : ⁅el 0 e, el A v⁆ = el (wedge e v) (-p) := lie_boost e A v
  have hY2 : ⁅el 0 e, ⁅el 0 e, el A v⁆⁆ = el (wedge p e) q := by
    rw [hY1, lie_boost, wedge_mulVec, he, el_inj]
    refine ⟨Subtype.ext ?_, by rw [hq, one_smul, neg_sub]⟩
    simp [wedge]
    abel
  have hm1 : ⁅el 0 e, el A v⁆ ∈ I := lie_mem_right _ _ I _ _ hX
  have hm2 : ⁅el 0 e, ⁅el 0 e, el A v⁆⁆ ∈ I := lie_mem_right _ _ I _ _ hm1
  have hev : wedge e v = wedge e q := by
    refine Subtype.ext ?_
    simp [wedge, hq, vecMulVec_sub, sub_vecMulVec]
  by_cases h : q + p = 0
  · -- then `q - p ≠ 0`
    have h' : q - p ≠ 0 := by
      intro h'
      have h1 : q = 0 := by
        have : (2 : ℝ) • q = 0 := by
          rw [show (2 : ℝ) • q = (q + p) + (q - p) by module, h, h', add_zero]
        exact (smul_eq_zero.1 this).resolve_left two_ne_zero
      have h2 : p = 0 := by rwa [h1, zero_add] at h
      rcases hpq with h3 | h3
      · exact h3 h2
      · exact h3 h1
    refine eq_top_of_root_mem I (e := -e) (w := q - p) (by simpa using he)
      (by rw [dotProduct_neg, sub_dotProduct, hqe, hpe]; simp) h' ?_
    have h1 : el (wedge (q - p) (-e)) (q - p) =
        ⁅el 0 e, ⁅el 0 e, el A v⁆⁆ + ⁅el 0 e, el A v⁆ := by
      rw [hY2, hY1, hev, el_add, el_inj]
      refine ⟨Subtype.ext ?_, by rw [sub_eq_add_neg]⟩
      simp [wedge, vecMulVec_sub, sub_vecMulVec]
      abel
    rw [h1]
    exact I.add_mem hm2 hm1
  · refine eq_top_of_root_mem I (e := e) (w := q + p) he
      (by rw [add_dotProduct, hqe, hpe, add_zero]) h ?_
    have h1 : el (wedge (q + p) e) (q + p) =
        ⁅el 0 e, ⁅el 0 e, el A v⁆⁆ - ⁅el 0 e, el A v⁆ := by
      rw [hY2, hY1, hev, el_sub, el_inj]
      refine ⟨Subtype.ext ?_, by rw [sub_neg_eq_add]⟩
      simp [wedge, vecMulVec_add, add_vecMulVec]
      abel
    rw [h1]
    exact I.sub_mem hm2 hm1

end Ideal

/-- `𝔰𝔬(n,1)` is simple for `n ≥ 2`, as used in the proof of Proposition 5.1. -/
instance so1_isSimple [Nontrivial m] : LieAlgebra.IsSimple ℝ (so' m (Fin 1) ℝ) where
  eq_bot_or_eq_top I := or_iff_not_imp_left.2 (ideal_eq_top I)
  non_abelian := by
    intro h
    obtain ⟨i, j, hij⟩ := exists_pair_ne m
    have h1 := h.trivial (el 0 (Pi.single i 1)) (el (wedge (Pi.single i 1) (Pi.single j 1)) 0)
    rw [lie_boost, el_eq_zero, neg_eq_zero, wedge_mulVec] at h1
    have h2 := congrFun h1.2 j
    simp [hij] at h2

/-- For `n ≥ 2`, a homomorphism from `𝔰𝔬(n,1)` that is not zero is injective. -/
theorem injective_of_ne_zero [Nontrivial m] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (f : so' m (Fin 1) ℝ →ₗ⁅ℝ⁆ 𝔤) (hf : f ≠ 0) : Function.Injective f := by
  rw [← LieHom.ker_eq_bot]
  refine (LieAlgebra.IsSimple.eq_bot_or_eq_top f.ker).resolve_right fun h => hf ?_
  ext x
  exact LieHom.mem_ker.1 (h ▸ LieSubmodule.mem_top x)

/-! ### The Cartan involution -/

/-- The Cartan involution, `A + v ↦ A - v`. By `cartan_coe` it is the conjugation by
`diag(-1, …, -1, 1)`. -/
def cartan : so' m (Fin 1) ℝ ≃ₗ⁅ℝ⁆ so' m (Fin 1) ℝ where
  toFun X := el (skewPart X) (-vecPart X)
  invFun X := el (skewPart X) (-vecPart X)
  left_inv X := by simp
  right_inv X := by simp
  map_add' X Y := by
    rw [el_add, ← neg_add]
    rfl
  map_smul' c X := by
    rw [smul_el, smul_neg]
    rfl
  map_lie' {X Y} := by
    obtain ⟨A, v, rfl⟩ : ∃ A v, X = el A v := ⟨_, _, (el_parts X).symm⟩
    obtain ⟨B, w, rfl⟩ : ∃ A v, Y = el A v := ⟨_, _, (el_parts Y).symm⟩
    simp only [lie_el, skewPart_el, vecPart_el, el_inj]
    refine ⟨Subtype.ext ?_, by simp [mulVec_neg]; abel⟩
    simp [wedge, vecMulVec_neg, neg_vecMulVec]

@[simp] theorem cartan_el (A : so m ℝ) (v : m → ℝ) : cartan (el A v) = el A (-v) := rfl

/-- The Cartan involution is the conjugation by the geodesic symmetry `diag(-1, …, -1, 1)`. -/
theorem cartan_coe (X : so' m (Fin 1) ℝ) :
    (cartan X).1 = diagonal (Sum.elim (fun _ => -1) fun _ => 1) * X.1 *
      diagonal (Sum.elim (fun _ => -1) fun _ => 1) := by
  obtain ⟨A, v, rfl⟩ : ∃ A v, X = el A v := ⟨_, _, (el_parts X).symm⟩
  rw [cartan_el]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [el, elMat]

theorem cartan_cartan (X : so' m (Fin 1) ℝ) : cartan (cartan X) = X :=
  cartan.left_inv X

/-- `𝔨` is the fixed space of the Cartan involution: the matrices `[A, 0; 0, 0]`. -/
theorem cartan_eq_self_iff (X : so' m (Fin 1) ℝ) : cartan X = X ↔ X = el (skewPart X) 0 := by
  obtain ⟨A, v, rfl⟩ : ∃ A v, X = el A v := ⟨_, _, (el_parts X).symm⟩
  rw [cartan_el, el_inj, skewPart_el, el_inj]
  simp [neg_eq_self]

/-- `𝔭` is the `-1`-eigenspace of the Cartan involution: the boosts `[0, v; vᵀ, 0]`. -/
theorem cartan_eq_neg_iff (X : so' m (Fin 1) ℝ) : cartan X = -X ↔ X = el 0 (vecPart X) := by
  obtain ⟨A, v, rfl⟩ : ∃ A v, X = el A v := ⟨_, _, (el_parts X).symm⟩
  have h : -el A v = el (-A) (-v) := by simpa using smul_el (-1) A v
  have h2 : A = -A ↔ A = 0 := by
    constructor
    · intro h3
      have h4 : (2 : ℝ) • A = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h3]
        exact add_neg_cancel A
      exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
    · rintro rfl
      exact neg_zero.symm
  rw [cartan_el, h, el_inj, vecPart_el, el_inj, h2]
  simp

/-! ### The restricted root -/

/-- `𝔞 = ℝ H` is maximal abelian in `𝔭`: a boost that commutes with the boost along `e` is a
multiple of it. -/
theorem boost_commute {e : m → ℝ} (he : e ⬝ᵥ e = 1) (v : m → ℝ) :
    ⁅el (0 : so m ℝ) e, el 0 v⁆ = 0 ↔ ∃ c : ℝ, v = c • e := by
  constructor
  · intro h
    rw [lie_boost, el_eq_zero] at h
    have h1 := congrArg (fun A : so m ℝ => A.1 *ᵥ e) h.1
    simp only [wedge_mulVec, he, one_smul, ZeroMemClass.coe_zero, zero_mulVec, sub_eq_zero] at h1
    exact ⟨_, h1.symm⟩
  · rintro ⟨c, rfl⟩
    rw [lie_boost, el_eq_zero]
    exact ⟨Subtype.ext (by simp [wedge, vecMulVec_smul, smul_vecMulVec]), by simp⟩

/-- The eigenvalues of `ad H` on `𝔰𝔬(n,1)`, for the boost `H` along a unit vector, are among `0`,
`1` and `-1`. -/
theorem eigenvalue_ad_boost {e : m → ℝ} (he : e ⬝ᵥ e = 1) {X : so' m (Fin 1) ℝ} (hX : X ≠ 0)
    {c : ℝ} (h : ⁅el 0 e, X⁆ = c • X) : c = 0 ∨ c = 1 ∨ c = -1 := by
  obtain ⟨A, v, rfl⟩ : ∃ A v, X = el A v := ⟨_, _, (el_parts X).symm⟩
  rw [lie_boost, smul_el, el_inj] at h
  obtain ⟨h1, h2⟩ := h
  by_contra! hc
  have hve : v ⬝ᵥ e = 0 := by
    have h3 : (c • v) ⬝ᵥ e = 0 := by rw [← h2, neg_dotProduct, dotProduct_so_mulVec, neg_zero]
    rw [smul_dotProduct, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left hc.1
  have h4 : (c * c) • v = v := by
    have h5 := congrArg (fun A : so m ℝ => A.1 *ᵥ e) h1
    simp only [wedge_mulVec, he, one_smul, hve, zero_smul, zero_sub] at h5
    have h6 : (c • A).1 *ᵥ e = c • (A.1 *ᵥ e) := smul_mulVec c A.1 e
    rw [h6, ← neg_eq_iff_eq_neg.2 h2.symm, smul_neg, smul_smul] at h5
    exact (neg_injective h5).symm
  have h7 : (c * c - 1) • v = 0 := by rw [sub_smul, h4, one_smul, sub_self]
  have hv : v = 0 := by
    refine (smul_eq_zero.1 h7).resolve_left fun h8 => ?_
    have : (c - 1) * (c + 1) = 0 := by linear_combination h8
    rcases mul_eq_zero.1 this with h9 | h9
    · exact hc.2.1 (by linarith)
    · exact hc.2.2 (by linarith)
  refine hX (el_eq_zero.2 ⟨?_, hv⟩)
  rw [hv, wedge_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left hc.1

/-- The root space `𝔫 = {X | [H, X] = X}` for the boost `H` along `e`. -/
def rootSpace (e : m → ℝ) : Submodule ℝ (so' m (Fin 1) ℝ) where
  carrier := {X | ⁅el 0 e, X⁆ = X}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at *
    rw [lie_add, hX, hY]
  zero_mem' := lie_zero _
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred_eq] at *
    rw [lie_smul, hX]

theorem mem_rootSpace_iff {e : m → ℝ} (he : e ⬝ᵥ e = 1) (X : so' m (Fin 1) ℝ) :
    X ∈ rootSpace e ↔ ∃ w : m → ℝ, w ⬝ᵥ e = 0 ∧ X = el (wedge e w) w := by
  constructor
  · intro h
    obtain ⟨A, v, rfl⟩ : ∃ A v, X = el A v := ⟨_, _, (el_parts X).symm⟩
    have h' : ⁅el 0 e, el A v⁆ = el A v := h
    rw [lie_boost, el_inj] at h'
    refine ⟨v, ?_, by rw [h'.1]⟩
    rw [← h'.2, neg_dotProduct, dotProduct_so_mulVec, neg_zero]
  · rintro ⟨w, hw, rfl⟩
    change ⁅el 0 e, el (wedge e w) w⁆ = el (wedge e w) w
    rw [lie_boost, el_inj, wedge_mulVec, he, hw]
    simp

/-- The multiplicity of the restricted root is `n - 1`. So the half-sum
`ρ = ½ ∑ m_α α` of the paper takes the value `(n - 1) / 2` on `H`. -/
theorem finrank_rootSpace {e : m → ℝ} (he : e ⬝ᵥ e = 1) :
    finrank ℝ (rootSpace e) + 1 = Fintype.card m := by
  let φ : (m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => w ⬝ᵥ e
      map_add' := fun v w => add_dotProduct v w e
      map_smul' := fun c w => smul_dotProduct c w e }
  have h1 : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨c • e, by simp [φ, he]⟩
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  rw [h1, finrank_top, finrank_self, finrank_fintype_fun_eq_card] at h2
  have h3 : finrank ℝ (LinearMap.ker φ) = finrank ℝ (rootSpace e) := by
    let ψ : (m → ℝ) →ₗ[ℝ] so' m (Fin 1) ℝ :=
      { toFun := fun w => el (wedge e w) w
        map_add' := fun v w => by
          rw [el_add, el_inj]
          refine ⟨Subtype.ext ?_, rfl⟩
          simp [wedge, vecMulVec_add, add_vecMulVec]
          abel
        map_smul' := fun c w => by
          rw [RingHom.id_apply, smul_el, el_inj]
          refine ⟨Subtype.ext ?_, rfl⟩
          simp [wedge, vecMulVec_smul, smul_vecMulVec, smul_sub] }
    have hψ : Function.Injective ψ := fun v w h => (el_inj.1 h).2
    have h4 : rootSpace e = (LinearMap.ker φ).map ψ := by
      ext X
      rw [mem_rootSpace_iff he, Submodule.mem_map]
      exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩, fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩⟩
    rw [h4]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ψ hψ _))
  omega

/-! ### No homomorphisms into compact algebras -/

/-- Every homomorphism from `𝔰𝔬(n,1)`, `n ≥ 2`, into a compact algebra `𝔰𝔬(N)` is zero. -/
theorem eq_zero_of_compact [Nontrivial m] {k : Type*} [Fintype k] [DecidableEq k]
    (f : so' m (Fin 1) ℝ →ₗ⁅ℝ⁆ so k ℝ) : f = 0 := by
  by_contra hf
  have hinj := injective_of_ne_zero f hf
  obtain ⟨i, j, hij⟩ := exists_pair_ne m
  set e : m → ℝ := Pi.single i 1 with he
  set w : m → ℝ := Pi.single j 1 with hw
  have hE : el (wedge e w) w ∈ rootSpace e :=
    (mem_rootSpace_iff (by simp [he]) _).2 ⟨w, by simp [he, hw, hij], rfl⟩
  have hE0 : el (wedge e w) w ≠ 0 := by
    rw [Ne, el_eq_zero]
    intro h
    have := congrFun h.2 j
    simp [hw] at this
  set T := (f (el 0 e)).1 with hT
  set S := (f (el (wedge e w) w)).1 with hS
  have h1 : T * S - S * T = S := by
    have h2 : ⁅f (el 0 e), f (el (wedge e w) w)⁆ = f (el (wedge e w) w) := by
      rw [← LieHom.map_lie]
      exact congrArg f hE
    exact congrArg Subtype.val h2
  have hSt : Sᵀ = -S := (mem_so k ℝ S).1 (f (el (wedge e w) w)).2
  have h3 : trace (S * Sᵀ) = 0 := by
    rw [hSt, mul_neg, trace_neg]
    nth_rewrite 1 [← h1]
    rw [sub_mul, trace_sub, Matrix.mul_assoc S T S, trace_mul_comm S (T * S), sub_self, neg_zero]
  have h4 : S = 0 := by
    simp only [trace, diag_apply, mul_apply, transpose_apply] at h3
    ext a b
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => mul_self_nonneg (S a b)).1 h3 a (Finset.mem_univ a)
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (S a b)).1 h5 b
      (Finset.mem_univ b)
    exact mul_self_eq_zero.1 h6
  exact hE0 (hinj (by rw [map_zero]; exact Subtype.ext h4))

end Blocks

/-! ### The dimension -/

/-- A skew matrix is given by its entries above the diagonal. -/
def soEquiv (n : ℕ) : so (Fin n) ℝ ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 < p.2} → ℝ) where
  toFun A p := A.1 p.1.1 p.1.2
  invFun f := ⟨Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else
      if h : j < i then -f ⟨(j, i), h⟩ else 0, by
    rw [mem_so]
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt]⟩
  left_inv A := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · have := so_apply A i i
      simp
      linarith
    · simp [h, h.not_gt, so_apply A i j]
  right_inv f := by
    ext ⟨p, hp⟩
    simp [hp]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_so (n : ℕ) : finrank ℝ (so (Fin n) ℝ) = n * (n - 1) / 2 := by
  rw [(soEquiv n).finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_subtype,
    Finset.card_filter, Fintype.sum_prod_type_right, ← Finset.sum_range_id,
    ← Fin.sum_univ_eq_sum_range (fun i => i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.card_filter]
  exact (congrArg Finset.card (by ext; simp)).trans (Fin.card_Iio j)

/-- `dim 𝔰𝔬(n,1) = n (n + 1) / 2`. -/
theorem finrank_so1 (n : ℕ) : finrank ℝ (so1 n) = n * (n + 1) / 2 := by
  rw [← (elEquiv (m := Fin n)).finrank_eq, finrank_prod, finrank_so, finrank_fintype_fun_eq_card,
    Fintype.card_fin]
  have h := Nat.triangle_succ n
  rw [Nat.add_sub_cancel] at h
  rw [← h, mul_comm]

end AtlasMapping
