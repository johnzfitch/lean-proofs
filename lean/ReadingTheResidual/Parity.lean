/-
"Reading the Residual", Section 4.1 and parts of Section 4.3: partial transpose, the decomposition
(12) of the symmetric matrices into an even and an odd sector, Theorem 4.1, the share of the odd
sector in Figure 2 (left), and single Kronecker products of antisymmetric or symmetric factors.

A matrix on `ℝᵐ ⊗ ℝⁿ` has rows `(i, k)` and columns `(j, l)`. Theorem 4.1 follows from the
description of the even sector as the symmetric matrices fixed by partial transpose; the
dimensions are counted by writing such a matrix as a function of the two unordered pairs `{i, j}`
and `{k, l}`.
-/
import ReadingTheResidual.Frobenius
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric

namespace ReadingTheResidual

open Matrix Finset Filter Topology
open scoped Kronecker

variable {m n : Type*}

/-! ### Partial transpose -/

/-- Partial transpose `T₁`: the `m`-leg is transposed, the `n`-leg is not. -/
def pt1 (M : Matrix (m × n) (m × n) ℝ) : Matrix (m × n) (m × n) ℝ :=
  Matrix.of fun p q => M (q.1, p.2) (p.1, q.2)

/-- `Π₋ Σ = ½ (Σ - T₁ Σ)`. -/
noncomputable def oddPart (M : Matrix (m × n) (m × n) ℝ) : Matrix (m × n) (m × n) ℝ :=
  (1 / 2 : ℝ) • (M - pt1 M)

/-- `Π₊ Σ = ½ (Σ + T₁ Σ)`. -/
noncomputable def evenPart (M : Matrix (m × n) (m × n) ℝ) : Matrix (m × n) (m × n) ℝ :=
  (1 / 2 : ℝ) • (M + pt1 M)

/-- The even sector `Sym_m ⊗ Sym_n`: the span of the products `A ⊗ B` with symmetric factors. This
is the subspace `𝓔` of Theorem 4.1. -/
def evenSpan (m n : Type*) : Submodule ℝ (Matrix (m × n) (m × n) ℝ) :=
  Submodule.span ℝ {K | ∃ (A : Matrix m m ℝ) (B : Matrix n n ℝ), A.IsSymm ∧ B.IsSymm ∧ K = A ⊗ₖ B}

/-- The odd sector `Skew_m ⊗ Skew_n`. -/
def oddSpan (m n : Type*) : Submodule ℝ (Matrix (m × n) (m × n) ℝ) :=
  Submodule.span ℝ {K | ∃ (A : Matrix m m ℝ) (B : Matrix n n ℝ), Aᵀ = -A ∧ Bᵀ = -B ∧ K = A ⊗ₖ B}

/-- The symmetric matrices of a given size, as a subspace. -/
def symSpace (ι : Type*) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {K | K.IsSymm}
  add_mem' := IsSymm.add
  zero_mem' := isSymm_zero
  smul_mem' c _ h := IsSymm.smul h c

lemma mem_symSpace {ι : Type*} {K : Matrix ι ι ℝ} : K ∈ symSpace ι ↔ K.IsSymm := Iff.rfl

variable {M N K : Matrix (m × n) (m × n) ℝ}

@[simp] lemma pt1_apply (p q : m × n) : pt1 M p q = M (q.1, p.2) (p.1, q.2) := rfl

lemma pt1_pt1 : pt1 (pt1 M) = M := rfl

lemma pt1_add : pt1 (M + N) = pt1 M + pt1 N := rfl

lemma pt1_sub : pt1 (M - N) = pt1 M - pt1 N := rfl

lemma pt1_smul (c : ℝ) : pt1 (c • M) = c • pt1 M := rfl

lemma pt1_zero : pt1 (0 : Matrix (m × n) (m × n) ℝ) = 0 := rfl

lemma pt1_isSymm (h : M.IsSymm) : (pt1 M).IsSymm := by
  ext p q; exact h.apply _ _

/-- Partial transpose of a Kronecker product transposes the first factor. -/
lemma pt1_kronecker (A : Matrix m m ℝ) (B : Matrix n n ℝ) : pt1 (A ⊗ₖ B) = Aᵀ ⊗ₖ B := rfl

lemma evenPart_add_oddPart : evenPart M + oddPart M = M := by
  rw [evenPart, oddPart]; module

lemma sub_evenPart : M - evenPart M = oddPart M := by
  rw [evenPart, oddPart]; module

lemma pt1_oddPart : pt1 (oddPart M) = -oddPart M := by
  rw [oddPart, pt1_smul, pt1_sub, pt1_pt1]; module

lemma pt1_evenPart : pt1 (evenPart M) = evenPart M := by
  rw [evenPart, pt1_smul, pt1_add, pt1_pt1]; module

lemma oddPart_isSymm (h : M.IsSymm) : (oddPart M).IsSymm := (h.sub (pt1_isSymm h)).smul _

lemma evenPart_isSymm (h : M.IsSymm) : (evenPart M).IsSymm := (h.add (pt1_isSymm h)).smul _

lemma oddPart_eq_zero_iff : oddPart M = 0 ↔ pt1 M = M := by
  rw [oddPart, smul_eq_zero_iff_right (by norm_num), sub_eq_zero, eq_comm]

lemma oddPart_sub : oddPart (M - N) = oddPart M - oddPart N := by
  simp only [oddPart, pt1_sub]; module

lemma oddPart_add : oddPart (M + N) = oddPart M + oddPart N := by
  simp only [oddPart, pt1_add]; module

lemma oddPart_smul (c : ℝ) : oddPart (c • M) = c • oddPart M := by
  simp only [oddPart, pt1_smul]; module

/-! ### The two sectors are the eigenspaces of partial transpose -/

lemma isSymm_kronecker {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (A ⊗ₖ B).IsSymm := by
  rw [IsSymm, ← kroneckerMap_transpose, hA.eq, hB.eq]

/-- Section 4.3, first point: a product of two antisymmetric matrices is a Kronecker product, is
symmetric, and lies in the odd sector. -/
theorem skew_kronecker_skew {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    (A ⊗ₖ B).IsSymm ∧ pt1 (A ⊗ₖ B) = -(A ⊗ₖ B) ∧ A ⊗ₖ B ∈ oddSpan m n := by
  refine ⟨?_, ?_, Submodule.subset_span ⟨A, B, hA, hB, rfl⟩⟩
  · rw [IsSymm, ← kroneckerMap_transpose, hA, hB]
    ext p q; simp
  · rw [pt1_kronecker, hA]
    ext p q; simp

/-- A nonzero antisymmetric matrix has a nonzero entry off the diagonal. -/
lemma exists_off_diag {ι : Type*} {D : Matrix ι ι ℝ} (h : Dᵀ = -D) (h0 : D ≠ 0) :
    ∃ i j, i ≠ j ∧ D i j ≠ 0 := by
  by_contra! hne
  refine h0 (Matrix.ext fun i j => ?_)
  rcases eq_or_ne i j with rfl | hij
  · have h1 : D i i = -D i i := congrFun (congrFun h i) i
    rw [Matrix.zero_apply]; linarith
  · exact hne i j hij

/-- Section 4.3, last point: for antisymmetric `A, B ≠ 0` the operator `A ⊗ B` of the skew sandwich
`N ↦ A N Bᵀ` is not of the form `X ⊗ I + I ⊗ Y`, which is the operator of the infinitesimal action
`N ↦ X N + N Yᵀ`. -/
theorem skew_sandwich_not_rotation [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ}
    {B : Matrix n n ℝ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (X : Matrix m m ℝ) (Y : Matrix n n ℝ) : A ⊗ₖ B ≠ X ⊗ₖ 1 + 1 ⊗ₖ Y := by
  obtain ⟨i, j, hij, h1⟩ := exists_off_diag hA hA0
  obtain ⟨k, l, hkl, h2⟩ := exists_off_diag hB hB0
  intro h
  have h3 := congrFun (congrFun h (i, k)) (j, l)
  simp only [kroneckerMap_apply, Matrix.add_apply, one_apply_ne hij, one_apply_ne hkl, mul_zero,
    zero_mul, add_zero] at h3
  exact mul_ne_zero h1 h2 h3

/-- Section 4.3, third point: the inverse of a single Kronecker product of symmetric factors is even
again, so the obstruction binds the inverse of a model such as that of OKLS too. -/
theorem oddPart_inv_kronecker [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} (hA : A.IsSymm) (B : Matrix n n ℝ) : oddPart (A ⊗ₖ B)⁻¹ = 0 := by
  rw [oddPart_eq_zero_iff, inv_kronecker, pt1_kronecker, transpose_nonsing_inv, hA.eq]

/-- A matrix as a sum of Kronecker products of matrix units. -/
lemma eq_sum_single [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (K : Matrix (m × n) (m × n) ℝ) :
    K = ∑ i, ∑ j, ∑ k, ∑ l, K (i, k) (j, l) • (single i j (1 : ℝ) ⊗ₖ single k l (1 : ℝ)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (by intros; simp_all) (by simp),
    Finset.sum_eq_single j (by intros; simp_all) (by simp),
    Finset.sum_eq_single k (by intros; simp_all) (by simp),
    Finset.sum_eq_single l (by intros; simp_all) (by simp)]
  simp

lemma single_swap {ι : Type*} [DecidableEq ι] (i j a b : ι) :
    single j i (1 : ℝ) a b = single i j (1 : ℝ) b a := by
  simp only [single_apply, and_comm]

/-- A symmetric matrix with `T₁ K = ε K`, where `ε = ±1`, is a combination of the products
`(E_{ij} + ε E_{ji}) ⊗ (E_{kl} + ε E_{lk})`. -/
lemma eq_sum_of_pt1 [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {ε : ℝ}
    (hε : ε * ε = 1) (h1 : K.IsSymm) (h2 : pt1 K = ε • K) :
    K = ∑ i, ∑ j, ∑ k, ∑ l, (1 / 4 * K (i, k) (j, l)) •
      ((single i j (1 : ℝ) + ε • single j i (1 : ℝ)) ⊗ₖ
        (single k l (1 : ℝ) + ε • single l k (1 : ℝ))) := by
  have e : ∀ a c b d, K (a, c) (b, d) = ∑ i, ∑ j, ∑ k, ∑ l,
      K (i, k) (j, l) * (single i j (1 : ℝ) a b * single k l (1 : ℝ) c d) := by
    intro a c b d
    have h := congrFun (congrFun (eq_sum_single K) (a, c)) (b, d)
    simpa only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul] using h
  ext ⟨a, c⟩ ⟨b, d⟩
  have e1 : K (b, c) (a, d) = ε * K (a, c) (b, d) := congrFun (congrFun h2 (a, c)) (b, d)
  have e2 : K (b, d) (a, c) = K (a, c) (b, d) := h1.apply _ _
  have e3 : K (a, d) (b, c) = ε * K (a, c) (b, d) := by rw [← e1]; exact h1.apply _ _
  have e4 : K (a, c) (b, d) = 1 / 4 * K (a, c) (b, d) + 1 / 4 * (ε * K (b, c) (a, d)) +
      1 / 4 * (ε * K (a, d) (b, c)) + 1 / 4 * (ε * ε * K (b, d) (a, c)) := by
    rw [e1, e2, e3]
    linear_combination (-(3 / 4) * K (a, c) (b, d)) * hε
  rw [e4, e a c b d, e b c a d, e a d b c, e b d a c]
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.add_apply, smul_eq_mul,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  rw [single_swap i j a b, single_swap k l c d]
  ring

/-- The even sector is the `+1` eigenspace of partial transpose on symmetric matrices. -/
theorem mem_evenSpan_iff [Finite m] [Finite n] :
    K ∈ evenSpan m n ↔ K.IsSymm ∧ pt1 K = K := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, B, hA, hB, rfl⟩ := hx
      exact ⟨isSymm_kronecker hA hB, by rw [pt1_kronecker, hA.eq]⟩
    | zero => exact ⟨isSymm_zero, pt1_zero⟩
    | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, by rw [pt1_add, hx.2, hy.2]⟩
    | smul c x _ hx => exact ⟨hx.1.smul c, by rw [pt1_smul, hx.2]⟩
  · rintro ⟨h1, h2⟩
    rw [eq_sum_of_pt1 (one_mul (1 : ℝ)) h1 (by rw [h2, one_smul])]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, _, ?_, ?_, rfl⟩)
    all_goals
      rw [IsSymm, one_smul, transpose_add, transpose_single, transpose_single, add_comm]

/-- The odd sector is the `-1` eigenspace of partial transpose on symmetric matrices. -/
theorem mem_oddSpan_iff [Finite m] [Finite n] :
    K ∈ oddSpan m n ↔ K.IsSymm ∧ pt1 K = -K := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, B, hA, hB, rfl⟩ := hx
      exact ⟨(skew_kronecker_skew hA hB).1, (skew_kronecker_skew hA hB).2.1⟩
    | zero => exact ⟨isSymm_zero, by rw [pt1_zero, neg_zero]⟩
    | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, by rw [pt1_add, hx.2, hy.2, neg_add]⟩
    | smul c x _ hx => exact ⟨hx.1.smul c, by rw [pt1_smul, hx.2, smul_neg]⟩
  · rintro ⟨h1, h2⟩
    rw [eq_sum_of_pt1 (ε := -1) (by norm_num) h1 (by rw [h2, neg_one_smul])]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, _, ?_, ?_, rfl⟩)
    all_goals
      rw [neg_one_smul, transpose_add, transpose_neg, transpose_single, transpose_single,
        neg_add_rev, neg_neg]

/-- For a symmetric `Σ`, `Π₊ Σ` lies in the even sector. -/
theorem evenPart_mem [Finite m] [Finite n] (h : M.IsSymm) : evenPart M ∈ evenSpan m n :=
  mem_evenSpan_iff.2 ⟨evenPart_isSymm h, pt1_evenPart⟩

/-- For a symmetric `Σ`, `Π₋ Σ` lies in the odd sector. -/
theorem oddPart_mem [Finite m] [Finite n] (h : M.IsSymm) : oddPart M ∈ oddSpan m n :=
  mem_oddSpan_iff.2 ⟨oddPart_isSymm h, pt1_oddPart⟩

/-- Equation (11): the splitting does not depend on the coordinates. Under linear maps `G` of the
first leg and `H` of the second, `K ↦ (G ⊗ H) K (G ⊗ H)ᵀ` maps each sector into itself. -/
theorem sectors_invariant {m' n' : Type*} [Fintype m] [Fintype n] (G : Matrix m' m ℝ)
    (H : Matrix n' n ℝ) :
    (∀ K ∈ evenSpan m n, (G ⊗ₖ H) * K * (G ⊗ₖ H)ᵀ ∈ evenSpan m' n') ∧
      ∀ K ∈ oddSpan m n, (G ⊗ₖ H) * K * (G ⊗ₖ H)ᵀ ∈ oddSpan m' n' := by
  have e : ∀ (A : Matrix m m ℝ) (B : Matrix n n ℝ),
      (G ⊗ₖ H) * (A ⊗ₖ B) * (G ⊗ₖ H)ᵀ = (G * A * Gᵀ) ⊗ₖ (H * B * Hᵀ) := fun A B => by
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul]
  constructor <;> intro K hK
  · induction hK using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, B, hA, hB, rfl⟩ := hx
      refine Submodule.subset_span ⟨_, _, ?_, ?_, e A B⟩ <;>
        simp [IsSymm, transpose_mul, hA.eq, hB.eq, Matrix.mul_assoc]
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hx
  · induction hK using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, B, hA, hB, rfl⟩ := hx
      refine Submodule.subset_span ⟨_, _, ?_, ?_, e A B⟩ <;>
        simp [transpose_mul, hA, hB, Matrix.mul_assoc]
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

/-! ### The decomposition (12) -/

/-- Equation (12): `Sym(mn) = (Sym_m ⊗ Sym_n) ⊕ (Skew_m ⊗ Skew_n)`. The two sectors span the
symmetric matrices and meet only in zero. -/
theorem cauchy_decomposition [Finite m] [Finite n] :
    evenSpan m n ⊔ oddSpan m n = symSpace (m × n) ∧ Disjoint (evenSpan m n) (oddSpan m n) := by
  constructor
  · refine le_antisymm (sup_le ?_ ?_) fun K hK => ?_
    · exact fun K hK => (mem_evenSpan_iff.1 hK).1
    · exact fun K hK => (mem_oddSpan_iff.1 hK).1
    · rw [← evenPart_add_oddPart (M := K)]
      exact Submodule.add_mem_sup (evenPart_mem hK) (oddPart_mem hK)
  · rw [Submodule.disjoint_def]
    intro K h1 h2
    have h3 := (mem_evenSpan_iff.1 h1).2.symm.trans (mem_oddSpan_iff.1 h2).2
    ext p q
    have h4 : K p q = -K p q := congrFun (congrFun h3 p) q
    rw [Matrix.zero_apply]
    linarith

variable [Fintype m] [Fintype n]

/-- The exchange of the two `m`-legs, as a permutation of the index pairs. -/
def legSwap (m n : Type*) : (m × n) × (m × n) ≃ (m × n) × (m × n) where
  toFun x := ((x.2.1, x.1.2), (x.1.1, x.2.2))
  invFun x := ((x.2.1, x.1.2), (x.1.1, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Partial transpose is self-adjoint and an isometry for the Frobenius product. -/
lemma sum_pt1_mul_pt1 : ∑ p, ∑ q, pt1 M p q * pt1 N p q = ∑ p, ∑ q, M p q * N p q := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (legSwap m n) fun x => M x.1 x.2 * N x.1 x.2

/-- A matrix fixed by partial transpose is Frobenius-orthogonal to one that changes sign. -/
lemma sum_mul_eq_zero (hM : pt1 M = M) (hN : pt1 N = -N) : ∑ p, ∑ q, M p q * N p q = 0 := by
  have h := sum_pt1_mul_pt1 (M := M) (N := N)
  rw [hM, hN] at h
  simp only [Matrix.neg_apply, mul_neg, sum_neg_distrib] at h
  linarith

/-- The two sectors are Frobenius-orthogonal. -/
theorem sectors_orthogonal (hM : M ∈ evenSpan m n) (hN : N ∈ oddSpan m n) :
    ∑ p, ∑ q, M p q * N p q = 0 :=
  sum_mul_eq_zero (mem_evenSpan_iff.1 hM).2 (mem_oddSpan_iff.1 hN).2

lemma frobSq_add (M N : Matrix (m × n) (m × n) ℝ) :
    frobSq (M + N) = frobSq M + 2 * ∑ p, ∑ q, M p q * N p q + frobSq N := by
  simp only [frobSq, mul_sum, ← sum_add_distrib, Matrix.add_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-! ### Theorem 4.1 -/

/-- Pythagoras: `‖Σ - K‖² = ‖Π₋ Σ‖² + ‖Π₊ Σ - K‖²` for every even `K`. -/
lemma frobSq_sub_even (hK : K ∈ evenSpan m n) :
    frobSq (M - K) = frobSq (evenPart M - K) + frobSq (oddPart M) := by
  have h : M - K = (evenPart M - K) + oddPart M := by
    rw [← sub_evenPart]; abel
  rw [h, frobSq_add, sum_mul_eq_zero _ pt1_oddPart, mul_zero, add_zero]
  rw [pt1_sub, pt1_evenPart, (mem_evenSpan_iff.1 hK).2]

lemma frob_oddPart_le (hK : K ∈ evenSpan m n) : frob (oddPart M) ≤ frob (M - K) := by
  rw [frob_le_frob_iff, frobSq_sub_even hK]
  linarith [frobSq_nonneg (evenPart M - K)]

/-- The energy of `Σ` is the sum of the energies of its two parts. -/
theorem frobSq_split : frobSq M = frobSq (evenPart M) + frobSq (oddPart M) := by
  conv_lhs => rw [← evenPart_add_oddPart (M := M)]
  rw [frobSq_add, sum_mul_eq_zero pt1_evenPart pt1_oddPart, mul_zero, add_zero]

/-- Theorem 4.1. For a symmetric `Σ`, the distance to the even sector is `‖Π₋ Σ‖_F`: this is the
least value of `‖Σ - K‖_F` over `K ∈ 𝓔`, and `Π₊ Σ` is the only point where it is attained. -/
theorem parity_obstruction (hM : M.IsSymm) :
    IsLeast ((fun K => frob (M - K)) '' (evenSpan m n : Set (Matrix (m × n) (m × n) ℝ)))
      (frob (oddPart M)) ∧
    ∀ K ∈ evenSpan m n, frob (M - K) = frob (oddPart M) ↔ K = evenPart M := by
  refine ⟨⟨⟨evenPart M, evenPart_mem hM, by simp only [sub_evenPart]⟩, ?_⟩, fun K hK => ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    exact frob_oddPart_le hK
  · constructor
    · intro h
      have h1 : frobSq (M - K) = frobSq (oddPart M) :=
        le_antisymm (frob_le_frob_iff.1 h.le) (frob_le_frob_iff.1 h.ge)
      rw [frobSq_sub_even hK, add_eq_right, frobSq_eq_zero_iff, sub_eq_zero] at h1
      exact h1.symm
    · rintro rfl
      rw [sub_evenPart]

/-- Theorem 4.1, equation (13), written with an infimum. -/
theorem parity_iInf (hM : M.IsSymm) :
    ⨅ K : evenSpan m n, frob (M - (K : Matrix (m × n) (m × n) ℝ)) = frob (oddPart M) := by
  have h := (parity_obstruction hM).1.csInf_eq
  rwa [sInf_image'] at h

omit [Fintype m] [Fintype n] in
/-- Theorem 4.1, the consequence: if `Π₋ Σ ≠ 0`, no sum of Kronecker products of symmetric factors
equals `Σ`, whatever the number of terms. -/
theorem not_sum_kronecker [Finite m] [Finite n] (h : oddPart M ≠ 0) {ι : Type*} (s : Finset ι)
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (hA : ∀ i ∈ s, (A i).IsSymm)
    (hB : ∀ i ∈ s, (B i).IsSymm) :
    ∑ i ∈ s, A i ⊗ₖ B i ≠ M := by
  rintro rfl
  have h1 : ∑ i ∈ s, A i ⊗ₖ B i ∈ evenSpan m n := Submodule.sum_mem _ fun i hi =>
    Submodule.subset_span ⟨A i, B i, hA i hi, hB i hi, rfl⟩
  exact h (oddPart_eq_zero_iff.2 (mem_evenSpan_iff.1 h1).2)

/-- Theorem 4.1, last clause: the bound persists for every smaller family of models. -/
theorem parity_bound_subset (F : Set (Matrix (m × n) (m × n) ℝ)) (hF : F ⊆ evenSpan m n)
    [Nonempty F] : frob (oddPart M) ≤ ⨅ K : F, frob (M - (K : Matrix (m × n) (m × n) ℝ)) :=
  le_ciInf fun K => frob_oddPart_le (hF K.2)

/-- Theorem 4.1, last clause, for the two constraints of the paper separately: the bound holds for
every positive definite `K ∈ 𝓔`, and for every sum of a fixed number `r` of Kronecker products of
symmetric factors. -/
theorem parity_bound_constrained :
    (∀ K ∈ evenSpan m n, K.PosDef → frob (oddPart M) ≤ frob (M - K)) ∧
    ∀ (r : ℕ) (A : Fin r → Matrix m m ℝ) (B : Fin r → Matrix n n ℝ), (∀ i, (A i).IsSymm) →
      (∀ i, (B i).IsSymm) → frob (oddPart M) ≤ frob (M - ∑ i, A i ⊗ₖ B i) :=
  ⟨fun _ hK _ => frob_oddPart_le hK, fun _ A B hA hB => frob_oddPart_le
    (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨A i, B i, hA i, hB i, rfl⟩)⟩

/-! ### The dimensions -/

/-- The symmetric matrix with entries `f {i, j}`. -/
def ofSym2 (ι : Type*) : (Sym2 ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun f := Matrix.of fun i j => f s(i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The even matrix with entry `f ({i, j}, {k, l})` in row `(i, k)` and column `(j, l)`. -/
def ofSym2Prod (m n : Type*) : (Sym2 m × Sym2 n → ℝ) →ₗ[ℝ] Matrix (m × n) (m × n) ℝ where
  toFun f := Matrix.of fun p q => f (s(p.1, q.1), s(p.2, q.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype m] in
lemma range_ofSym2 : LinearMap.range (ofSym2 m) = symSpace m := by
  ext K
  constructor
  · rintro ⟨f, rfl⟩
    ext i j
    exact congrArg f Sym2.eq_swap
  · intro hK
    refine ⟨fun z => Sym2.lift ⟨fun i j => K i j, fun i j => hK.apply j i⟩ z, ?_⟩
    ext i j; rfl

lemma finrank_symSpace :
    Module.finrank ℝ (symSpace m) = Fintype.card m * (Fintype.card m + 1) / 2 := by
  classical
  have hinj : Function.Injective (ofSym2 m) := fun f g h => by
    ext z
    induction z with | _ i j => exact congrFun (congrFun h i) j
  rw [← range_ofSym2, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

omit [Fintype m] [Fintype n] in
lemma range_ofSym2Prod [Finite m] [Finite n] : LinearMap.range (ofSym2Prod m n) = evenSpan m n := by
  ext K
  rw [mem_evenSpan_iff]
  constructor
  · rintro ⟨f, rfl⟩
    constructor
    · ext p q
      exact congrArg f (Prod.ext Sym2.eq_swap Sym2.eq_swap)
    · ext p q
      exact congrArg f (Prod.ext Sym2.eq_swap rfl)
  · rintro ⟨h1, h2⟩
    have hm : ∀ i j k l, K (i, k) (j, l) = K (j, k) (i, l) := fun i j k l =>
      (congrFun (congrFun h2 (i, k)) (j, l)).symm
    have hn : ∀ i j k l, K (i, k) (j, l) = K (i, l) (j, k) := fun i j k l => by
      rw [hm]; exact h1.apply _ _
    refine ⟨fun z => Sym2.lift ⟨fun i j => Sym2.lift ⟨fun k l => K (i, k) (j, l), fun k l =>
      hn i j k l⟩ z.2, fun i j => ?_⟩ z.1, ?_⟩
    · exact congrArg (fun F => Sym2.lift F z.2) (Subtype.ext (funext₂ fun k l => hm i j k l))
    · ext p q; rfl

/-- The dimension of the even sector is `m(m+1)/2 · n(n+1)/2`. -/
theorem finrank_evenSpan : Module.finrank ℝ (evenSpan m n) =
    (Fintype.card m * (Fintype.card m + 1) / 2) * (Fintype.card n * (Fintype.card n + 1) / 2) := by
  classical
  have hinj : Function.Injective (ofSym2Prod m n) := fun f g h => by
    funext z
    obtain ⟨z, w⟩ := z
    induction z with | _ i j =>
    induction w with | _ k l => exact congrFun (congrFun h (i, k)) (j, l)
  rw [← range_ofSym2Prod, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Sym2.card, Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (Fintype.card m), mul_comm (Fintype.card n)]

/-- The dimension of the odd sector is `m(m-1)/2 · n(n-1)/2`. -/
theorem finrank_oddSpan : Module.finrank ℝ (oddSpan m n) =
    (Fintype.card m * (Fintype.card m - 1) / 2) * (Fintype.card n * (Fintype.card n - 1) / 2) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (evenSpan m n) (oddSpan m n)
  rw [(cauchy_decomposition (m := m) (n := n)).1,
    (cauchy_decomposition (m := m) (n := n)).2.eq_bot, finrank_bot, add_zero, finrank_symSpace,
    finrank_evenSpan, Fintype.card_prod] at h
  have key : ∀ a : ℕ, ∃ x, a * (a - 1) / 2 = x ∧ a * a = 2 * x + a := by
    intro a
    obtain ⟨x, hx⟩ := (Nat.even_mul_pred_self a).two_dvd
    refine ⟨x, by omega, ?_⟩
    rw [← hx, Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_self a)]
  obtain ⟨x, hx, hx'⟩ := key (Fintype.card m)
  obtain ⟨y, hy, hy'⟩ := key (Fintype.card n)
  set a := Fintype.card m
  set b := Fintype.card n
  have h1 : a * (a + 1) / 2 = x + a := by
    rw [mul_add, hx', mul_one]; omega
  have h2 : b * (b + 1) / 2 = y + b := by
    rw [mul_add, hy', mul_one]; omega
  have h3 : a * b * (a * b + 1) = 2 * ((x + a) * (y + b) + x * y) := by
    calc a * b * (a * b + 1) = (a * a) * (b * b) + a * b := by ring
      _ = _ := by rw [hx', hy']; ring
  rw [h1, h2, h3, Nat.mul_div_cancel_left _ two_pos] at h
  rw [hx, hy]
  omega

/-- "The dimensions close": the identity printed after (12). -/
theorem dimensions_close (a b : ℝ) :
    a * (a + 1) * b * (b + 1) / 4 + a * (a - 1) * b * (b - 1) / 4 = a * b * (a * b + 1) / 2 := by
  ring

/-- Figure 2, left: the odd sector is `(m - 1)(n - 1) / (2(mn + 1))` of the symmetric
dimensions. -/
theorem odd_share [Nonempty m] [Nonempty n] :
    (Module.finrank ℝ (oddSpan m n) : ℝ) / Module.finrank ℝ (symSpace (m × n)) =
      ((Fintype.card m : ℝ) - 1) * ((Fintype.card n : ℝ) - 1) /
        (2 * (Fintype.card m * Fintype.card n + 1)) := by
  have hc : ∀ a : ℕ, ((a * (a - 1) / 2 : ℕ) : ℝ) = a * (a - 1) / 2 := by
    intro a
    rw [Nat.cast_div (Nat.even_mul_pred_self a).two_dvd (by norm_num)]
    rcases a with _ | a
    · simp
    · push_cast [Nat.add_sub_cancel]; ring
  have hm : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  rw [finrank_oddSpan, finrank_symSpace, Fintype.card_prod, Nat.cast_mul, hc, hc,
    Nat.cast_div (Nat.even_mul_succ_self _).two_dvd (by norm_num)]
  push_cast
  field_simp

/-- Figure 2, left: the odd sector is empty exactly when `m = 1` or `n = 1`, the vector-shaped
parameters. -/
theorem oddSpan_eq_bot_iff [Nonempty m] [Nonempty n] :
    oddSpan m n = ⊥ ↔ Fintype.card m = 1 ∨ Fintype.card n = 1 := by
  have h : ∀ a : ℕ, 0 < a → (a * (a - 1) / 2 = 0 ↔ a = 1) := by
    intro a ha
    obtain ⟨x, hx⟩ := (Nat.even_mul_pred_self a).two_dvd
    constructor
    · intro h0
      have h1 : a * (a - 1) = 0 := by omega
      rcases Nat.mul_eq_zero.1 h1 with h2 | h2 <;> omega
    · rintro rfl; rfl
  rw [← Submodule.finrank_eq_zero (R := ℝ), finrank_oddSpan, Nat.mul_eq_zero,
    h _ Fintype.card_pos, h _ Fintype.card_pos]

/-- For a vector-shaped parameter, `m = 1` or `n = 1`, every covariance is even. -/
theorem oddPart_eq_zero_of_vector [Nonempty m] [Nonempty n] (hM : M.IsSymm)
    (h : Fintype.card m = 1 ∨ Fintype.card n = 1) : oddPart M = 0 := by
  have h1 := oddPart_mem hM
  rwa [oddSpan_eq_bot_iff.2 h, Submodule.mem_bot] at h1

/-- Figure 2, left: the share rises to one half as both sides grow. -/
theorem tendsto_odd_share :
    Tendsto (fun x : ℝ × ℝ => (x.1 - 1) * (x.2 - 1) / (2 * (x.1 * x.2 + 1))) (atTop ×ˢ atTop)
      (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun x : ℝ × ℝ => x.1⁻¹) (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_fst
  have h2 : Tendsto (fun x : ℝ × ℝ => x.2⁻¹) (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_snd
  have h3 : Tendsto (fun x : ℝ × ℝ => (1 - x.1⁻¹) * (1 - x.2⁻¹) / (2 * (1 + x.1⁻¹ * x.2⁻¹)))
      (atTop ×ˢ atTop) (𝓝 ((1 - 0) * (1 - 0) / (2 * (1 + 0 * 0)))) :=
    ((h1.const_sub 1).mul (h2.const_sub 1)).div (((h1.mul h2).const_add 1).const_mul 2)
      (by norm_num)
  norm_num at h3
  norm_num
  refine h3.congr' ?_
  have hp : ∀ᶠ x : ℝ × ℝ in atTop ×ˢ atTop, 0 < x.1 ∧ 0 < x.2 :=
    (eventually_gt_atTop 0).prod_mk (eventually_gt_atTop 0)
  filter_upwards [hp] with x hx
  have := hx.1.ne'
  have := hx.2.ne'
  field_simp

end ReadingTheResidual
