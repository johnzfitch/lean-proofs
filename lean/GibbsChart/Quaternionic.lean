/-
"Softmax Beyond the Simplex", the quaternionic carrier `Herm_n(ℍ)` of Example 2.1, and the
quaternionic clause of Proposition 9.3(b).

The Hermitian `n × n` matrices over the quaternions with `A ∘ B = (AB + BA)/2` and
`⟨A, B⟩ = Re tr (AB)` are a Euclidean Jordan algebra. Mathlib has no spectral theorem for them; the
one of the library applies. That `⟨A, B⟩` is the canonical trace form is read off the standard frame
of the diagonal matrix units, by `traceForm_of_frame`. The Peirce multiplicity is four, and the
transporter is the conjugation by the compact-symplectic polar factor of `q^{1/2} K^{1/2}`.
-/
import GibbsChart.CanonicalTrace
import GibbsChart.Transporter
import GibbsChart.Dimension
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace

namespace GibbsChart

open scoped InnerProductSpace Matrix
open Finset Module Quaternion

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The Hermitian matrices over the quaternions. -/
def QHerm : Type _ := selfAdjoint (Matrix n n ℍ[ℝ])

instance : StarModule ℝ ℍ[ℝ] := ⟨Quaternion.star_smul⟩

noncomputable instance : AddCommGroup (QHerm n) :=
  inferInstanceAs (AddCommGroup (selfAdjoint (Matrix n n ℍ[ℝ])))

noncomputable instance : Module ℝ (QHerm n) :=
  inferInstanceAs (Module ℝ (selfAdjoint (Matrix n n ℍ[ℝ])))

/-- The underlying matrix. -/
def QHerm.mat (A : QHerm n) : Matrix n n ℍ[ℝ] := A.1

/-- A Hermitian matrix as an element of the algebra. -/
def QHerm.of (A : Matrix n n ℍ[ℝ]) (h : A.IsHermitian) : QHerm n := ⟨A, h⟩

omit [Fintype n] [DecidableEq n] in
@[simp] lemma QHerm.mat_of (A : Matrix n n ℍ[ℝ]) (h : A.IsHermitian) : (of A h).mat = A := rfl

omit [Fintype n] [DecidableEq n] in
lemma QHerm.isHermitian (A : QHerm n) : A.mat.IsHermitian := A.2

omit [Fintype n] [DecidableEq n] in
@[ext] lemma QHerm.ext {A B : QHerm n} (h : A.mat = B.mat) : A = B := Subtype.ext h

variable (n) in
/-- The inclusion into the matrices, as a linear map. -/
noncomputable def QHerm.matL : QHerm n →ₗ[ℝ] Matrix n n ℍ[ℝ] where
  toFun := mat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] in
@[simp] lemma QHerm.mat_add (A B : QHerm n) : (A + B).mat = A.mat + B.mat := rfl
omit [Fintype n] [DecidableEq n] in
@[simp] lemma QHerm.mat_sub (A B : QHerm n) : (A - B).mat = A.mat - B.mat := rfl
omit [Fintype n] [DecidableEq n] in
@[simp] lemma QHerm.mat_smul (t : ℝ) (A : QHerm n) : (t • A).mat = t • A.mat := rfl
omit [Fintype n] [DecidableEq n] in
@[simp] lemma QHerm.mat_zero : (0 : QHerm n).mat = 0 := rfl
omit [Fintype n] [DecidableEq n] in
lemma QHerm.mat_sum {ι : Type*} (s : Finset ι) (A : ι → QHerm n) :
    (∑ i ∈ s, A i).mat = ∑ i ∈ s, (A i).mat := map_sum (matL n) A s

omit [Fintype n] [DecidableEq n] in
instance [Finite n] : FiniteDimensional ℝ (QHerm n) :=
  Module.Finite.of_injective (QHerm.matL n) fun _ _ h => QHerm.ext h

/-! ### The real part of the trace -/

/-- The real part of the trace of a quaternionic matrix, a linear form. -/
noncomputable def QHerm.reTr (A : Matrix n n ℍ[ℝ]) : ℝ := ∑ i, (A i i).re

omit [DecidableEq n] in
lemma QHerm.reTr_add (A B : Matrix n n ℍ[ℝ]) : reTr (A + B) = reTr A + reTr B := by
  simp only [reTr, Matrix.add_apply, Quaternion.re_add, sum_add_distrib]

omit [DecidableEq n] in
lemma QHerm.reTr_smul (t : ℝ) (A : Matrix n n ℍ[ℝ]) : reTr (t • A) = t * reTr A := by
  simp only [reTr, Matrix.smul_apply, Quaternion.re_smul, smul_eq_mul, mul_sum]

lemma QHerm.re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (⟨⟨fun q => q.re, Quaternion.re_zero⟩, Quaternion.re_add⟩ : ℍ[ℝ] →+ ℝ) f s

omit [DecidableEq n] in
/-- `Re tr (AB) = Re tr (BA)`, although the entries do not commute. -/
lemma QHerm.reTr_mul_comm (A B : Matrix n n ℍ[ℝ]) : reTr (A * B) = reTr (B * A) := by
  simp only [reTr, Matrix.mul_apply, re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Quaternion.re_mul, Quaternion.re_mul]; ring

omit [DecidableEq n] in
lemma QHerm.reTr_self (A : QHerm n) :
    reTr (A.mat * A.mat) = ∑ i, ∑ j, Quaternion.normSq (A.mat i j) := by
  simp only [reTr, Matrix.mul_apply, re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← A.isHermitian.apply j i, Quaternion.normSq_def]

/-- The inner product `⟨A, B⟩ = Re tr (AB)`. -/
@[instance_reducible] noncomputable def QHerm.core : InnerProductSpace.Core ℝ (QHerm n) where
  inner A B := reTr (A.mat * B.mat)
  conj_inner_symm A B := by rw [RCLike.conj_to_real, reTr_mul_comm]
  re_inner_nonneg A := by
    change 0 ≤ reTr (A.mat * A.mat)
    rw [reTr_self]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => Quaternion.normSq_nonneg
  add_left A B C := by rw [mat_add, Matrix.add_mul, reTr_add]
  smul_left A B t := by rw [mat_smul, Matrix.smul_mul, reTr_smul]; rfl
  definite A h := by
    change reTr (A.mat * A.mat) = 0 at h
    rw [reTr_self] at h
    refine ext (Matrix.ext fun i j => ?_)
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ =>
      sum_nonneg fun j _ => Quaternion.normSq_nonneg).1 h i (mem_univ i)
    have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => Quaternion.normSq_nonneg).1 h1 j (mem_univ j)
    exact Quaternion.normSq_eq_zero.1 h2

open QHerm

noncomputable instance : NormedAddCommGroup (QHerm n) := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ (QHerm n) := .ofCore core.toCore

omit [DecidableEq n] in
/-- `⟨A, B⟩ = Re tr (AB)`. -/
theorem QHerm.inner_eq (A B : QHerm n) : ⟪A, B⟫_ℝ = reTr (A.mat * B.mat) := rfl

/-- The product `A ∘ B = (AB + BA)/2`. -/
noncomputable def QHerm.mulL : QHerm n →ₗ[ℝ] QHerm n →ₗ[ℝ] QHerm n :=
  LinearMap.mk₂ ℝ (fun A B => of ((1 / 2 : ℝ) • (A.mat * B.mat + B.mat * A.mat)) (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, A.isHermitian, B.isHermitian,
        star_trivial, add_comm]))
    (fun A A' B => ext (by simp only [mat_of, mat_add, Matrix.add_mul, Matrix.mul_add]; module))
    (fun t A B => ext (by
      simp only [mat_of, mat_smul, Matrix.smul_mul, Matrix.mul_smul]; module))
    (fun A B B' => ext (by simp only [mat_of, mat_add, Matrix.add_mul, Matrix.mul_add]; module))
    (fun t A B => ext (by
      simp only [mat_of, mat_smul, Matrix.smul_mul, Matrix.mul_smul]; module))

omit [DecidableEq n] in
lemma QHerm.mat_mulL (A B : QHerm n) :
    (mulL A B).mat = (1 / 2 : ℝ) • (A.mat * B.mat + B.mat * A.mat) := rfl

/-- The quaternionic Hermitian matrices are a Euclidean Jordan algebra. -/
noncomputable instance : EuclideanJordan (QHerm n) where
  L := mulL
  e := of 1 Matrix.isHermitian_one
  comm' A B := ext (by rw [mat_mulL, mat_mulL, add_comm])
  one' A := ext (by rw [mat_mulL, mat_of, one_mul, mul_one]; module)
  jordan' A B := ext (by
    simp only [mat_mulL, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]
    module)
  symm' A B C := by
    rw [inner_eq, inner_eq, mat_mulL, mat_mulL, Matrix.smul_mul, Matrix.mul_smul, reTr_smul,
      reTr_smul, Matrix.add_mul, Matrix.mul_add, reTr_add, reTr_add, Matrix.mul_assoc A.mat,
      reTr_mul_comm A.mat, Matrix.mul_assoc B.mat, Matrix.mul_assoc B.mat, add_comm]

/-- `A ∘ B = (AB + BA)/2`. -/
theorem QHerm.mat_jmul (A B : QHerm n) :
    (A ∘ⱼ B).mat = (1 / 2 : ℝ) • (A.mat * B.mat + B.mat * A.mat) := rfl

@[simp] theorem QHerm.mat_e : (e : QHerm n).mat = 1 := rfl

lemma QHerm.mat_sq (A : QHerm n) : (A ∘ⱼ A).mat = A.mat * A.mat := by rw [mat_jmul]; module

/-- The trace is the real part of the matrix trace. -/
theorem QHerm.tr_eq (A : QHerm n) : tr A = reTr A.mat := by rw [tr, inner_eq, mat_e, mul_one]

/-- The quadratic representation is `P(A) X = A X A`. -/
theorem QHerm.mat_P (A X : QHerm n) : (P A X).mat = A.mat * X.mat * A.mat := by
  rw [P_apply, mat_sub, mat_smul, mat_jmul, mat_jmul, mat_jmul, mat_sq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  module

/-! ### The standard frame -/

omit [Fintype n] in
lemma QHerm.single_isHermitian (i : n) : (Matrix.single i i (1 : ℍ[ℝ])).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_single, star_one]

/-- `(e_i ∘ A)_{kl} = (δ_ik + δ_il) A_kl / 2`. -/
lemma QHerm.mat_single_mul (i : n) (A : QHerm n) (k l : n) :
    (of _ (single_isHermitian i) ∘ⱼ A).mat k l =
      (1 / 2 : ℝ) • (((if k = i then 1 else 0) + if l = i then 1 else 0 : ℝ) • A.mat k l) := by
  rw [mat_jmul, mat_of, Matrix.smul_apply, Matrix.add_apply]
  congr 1
  rw [add_smul]
  congr 1
  · split_ifs with h
    · rw [h, Matrix.single_mul_apply_same, one_mul, one_smul]
    · rw [zero_smul]; exact Matrix.single_mul_apply_of_ne _ _ _ _ _ h _
  · split_ifs with h
    · rw [h, Matrix.mul_single_apply_same, mul_one, one_smul]
    · rw [zero_smul]; exact Matrix.mul_single_apply_of_ne _ _ _ _ _ h _

/-- The standard frame of the diagonal matrix units. -/
noncomputable def QHerm.diagFrame : Frame (QHerm n) n where
  c i := of _ (single_isHermitian i)
  prim i := by
    refine isPrim_of_line (ext ?_) (fun h => ?_) fun x hx => ?_
    · rw [mat_sq, mat_of, Matrix.single_mul_single_same, one_mul]
    · have := congrFun (congrFun (congrArg mat h) i) i
      rw [mat_of, Matrix.single_apply_same] at this
      exact one_ne_zero this
    · refine ⟨(x.mat i i).re, ext (Matrix.ext fun k l => ?_)⟩
      have h1 := congrFun (congrFun (congrArg mat hx) k) l
      rw [mat_single_mul] at h1
      rw [mat_smul, Matrix.smul_apply, mat_of, Matrix.single_apply]
      by_cases hk : k = i
      · by_cases hl : l = i
        · rw [hk, hl]
          have h2 := Quaternion.star_eq_self.1 (x.isHermitian.apply i i)
          simp only [and_self, ite_true]
          rw [h2, Quaternion.re_coe]
          ext <;> simp
        · simp only [hk, hl, ite_true, ite_false, Ne.symm hl, and_false, smul_zero] at h1 ⊢
          have h2 : (1 / 2 : ℝ) • x.mat i l = 0 := by
            linear_combination (norm := module) (-1 : ℝ) • h1
          exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
      · by_cases hl : l = i
        · simp only [hk, hl, ite_true, ite_false, Ne.symm hk, false_and, smul_zero] at h1 ⊢
          have h2 : (1 / 2 : ℝ) • x.mat k i = 0 := by
            linear_combination (norm := module) (-1 : ℝ) • h1
          exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
        · simp only [hk, hl, ite_false, Ne.symm hk, false_and, smul_zero, add_zero, zero_smul]
            at h1 ⊢
          exact h1.symm
  orth i j hij := ext (by
    rw [mat_jmul, mat_of, mat_of, Matrix.single_mul_single_of_ne _ _ _ _ hij,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, smul_zero, mat_zero])
  sum_eq := ext (by
    rw [mat_sum, mat_e]
    exact Matrix.sum_single_one)

lemma QHerm.inner_diagFrame (i : n) :
    ⟪(diagFrame : Frame (QHerm n) n).c i, (diagFrame : Frame (QHerm n) n).c i⟫_ℝ = 1 := by
  change reTr (Matrix.single i i (1 : ℍ[ℝ]) * Matrix.single i i (1 : ℍ[ℝ])) = 1
  rw [Matrix.single_mul_single_same, one_mul, reTr, Finset.sum_eq_single i]
  · rw [Matrix.single_apply_same, Quaternion.re_one]
  · intro j _ hj
    rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hj h.1.symm), Quaternion.re_zero]
  · exact fun h => absurd (mem_univ i) h

/-- `Re tr (AB)` is the canonical trace form. -/
instance : TraceForm (QHerm n) := traceForm_of_frame diagFrame inner_diagFrame

/-- `Herm_n(ℍ)` has rank `n`. -/
theorem QHerm.rank_eq : rank (QHerm n) = Fintype.card n :=
  (card_eq_rank (diagFrame : Frame (QHerm n) n)).symm

/-! ### Proposition 9.3(b), the compact-symplectic case -/

/-- Orthogonal idempotents have matrix product zero. -/
lemma QHerm.mat_mul_eq_zero {a b : QHerm n} (ha : IsIdem a) (h : a ∘ⱼ b = 0) :
    a.mat * b.mat = 0 := by
  have h1 : a.mat * a.mat = a.mat := by rw [← mat_sq]; exact congrArg mat ha
  have h2 : a.mat * b.mat + b.mat * a.mat = 0 := by
    have := congrArg mat h
    rw [mat_jmul, mat_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have h3 : a.mat * b.mat = -(a.mat * b.mat * a.mat) := by
    have := congrArg (a.mat * ·) h2
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, h1, Matrix.mul_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have h4 : b.mat * a.mat = -(a.mat * b.mat * a.mat) := by
    have := congrArg (· * a.mat) h2
    simp only [Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.zero_mul] at this
    rw [Matrix.mul_assoc]
    exact eq_neg_of_add_eq_zero_right this
  rw [h4, ← h3, ← two_smul ℝ] at h2
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)

/-- Diagonal elements of a frame multiply as matrices entrywise. -/
lemma QHerm.mat_diag_mul {ι : Type*} [Fintype ι] (F : Frame (QHerm n) ι) (a b : ι → ℝ) :
    (F.diag a).mat * (F.diag b).mat = (F.diag fun i => a i * b i).mat := by
  classical
  rw [Frame.diag_def, Frame.diag_def, Frame.diag_def, mat_sum, mat_sum, mat_sum, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, sum_eq_single i]
  · rw [mat_smul, mat_smul, mat_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mat_sq, F.sq]
  · intro j _ hj
    rw [mat_smul, mat_smul, Matrix.smul_mul, Matrix.mul_smul,
      mat_mul_eq_zero (F.prim i).idem (F.orth i j hj.symm), smul_zero, smul_zero]
  · exact fun h => absurd (mem_univ i) h

/-- `S^{1/2} S^{-1/2} = 1` and `S^{-1/2} S^{1/2} = 1` as products of matrices. -/
lemma QHerm.jsqrt_mul_jisqrt {S : QHerm n} (hS : S ∈ ocone (QHerm n)) :
    (jsqrt S).mat * (jisqrt S).mat = 1 ∧ (jisqrt S).mat * (jsqrt S).mat = 1 := by
  obtain ⟨F, a, rfl⟩ := exists_frame_rank S
  rw [F.diag_mem_ocone] at hS
  rw [jsqrt_diag, jisqrt_diag, mat_diag_mul, mat_diag_mul]
  constructor <;> rw [← mat_e, ← F.diag_one] <;> congr 2 <;> funext i
  · exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hS i)).ne'
  · exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hS i)).ne'

/-- Proposition 9.3(b) over the quaternions: with `S = q^{1/2} K q^{1/2}`, the matrix
`u = S^{-1/2} q^{1/2} K^{1/2}` lies in the compact symplectic group, the unitary elements of
`M_n(ℍ)`, and `U(q, K) X = u X u*`; it is the unitary factor of the polar decomposition
`q^{1/2} K^{1/2} = S^{1/2} u`, which is unique. -/
theorem QHerm.transporter_eq {q K : QHerm n} (hq : q ∈ ocone (QHerm n)) (hK : K ∈ ocone (QHerm n)) :
    let S := score (QHerm n) q K
    let u := (jisqrt S).mat * (jsqrt q).mat * (jsqrt K).mat
    S.mat = (jsqrt q).mat * K.mat * (jsqrt q).mat ∧
      u ∈ unitary (Matrix n n ℍ[ℝ]) ∧
      (∀ X, (transporter q K X).mat = u * X.mat * uᴴ) ∧
      (jsqrt q).mat * (jsqrt K).mat = (jsqrt S).mat * u ∧
      ∀ (H : QHerm n) (v : Matrix n n ℍ[ℝ]), H ∈ cone (QHerm n) →
        v ∈ unitary (Matrix n n ℍ[ℝ]) →
        (jsqrt q).mat * (jsqrt K).mat = H.mat * v → H = jsqrt S ∧ v = u := by
  intro S u
  have hS : S ∈ ocone (QHerm n) := score_mem hq hK
  have hSm : S.mat = (jsqrt q).mat * K.mat * (jsqrt q).mat := mat_P _ _
  have hKK : (jsqrt K).mat * (jsqrt K).mat = K.mat := by
    rw [← mat_sq, jsqrt_mul_self (ocone_subset hK)]
  have hSS : (jsqrt S).mat * (jsqrt S).mat = S.mat := by
    rw [← mat_sq, jsqrt_mul_self (ocone_subset hS)]
  obtain ⟨hSi, hSi'⟩ := jsqrt_mul_jisqrt hS
  have huH : uᴴ = (jsqrt K).mat * ((jsqrt q).mat * (jisqrt S).mat) := by
    simp only [u]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, isHermitian, isHermitian, isHermitian]
  have hu : u * uᴴ = 1 := by
    rw [huH]
    calc u * ((jsqrt K).mat * ((jsqrt q).mat * (jisqrt S).mat))
        = (jisqrt S).mat * ((jsqrt q).mat * ((jsqrt K).mat * (jsqrt K).mat) * (jsqrt q).mat) *
            (jisqrt S).mat := by simp only [u, Matrix.mul_assoc]
      _ = ((jisqrt S).mat * (jsqrt S).mat) * ((jsqrt S).mat * (jisqrt S).mat) := by
          rw [hKK, ← hSm, ← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSi, hSi', Matrix.one_mul]
  have hpol : (jsqrt q).mat * (jsqrt K).mat = (jsqrt S).mat * u := by
    calc _ = ((jsqrt S).mat * (jisqrt S).mat) * ((jsqrt q).mat * (jsqrt K).mat) := by
          rw [hSi, Matrix.one_mul]
      _ = _ := by simp only [u, Matrix.mul_assoc]
  refine ⟨hSm, Unitary.mem_iff.2 ⟨mul_eq_one_comm.1 hu, hu⟩, fun X => ?_, hpol,
    fun H v hH hv h => ?_⟩
  · rw [transporter_apply, mat_P, mat_P, mat_P, huH]
    simp only [u, Matrix.mul_assoc]
    rfl
  · have h1 : H.mat * H.mat = S.mat := by
      have h2 : ((jsqrt q).mat * (jsqrt K).mat) * ((jsqrt q).mat * (jsqrt K).mat)ᴴ = S.mat := by
        rw [Matrix.conjTranspose_mul, isHermitian, isHermitian, hSm, ← hKK]
        simp only [Matrix.mul_assoc]
      rw [← h2, h, Matrix.conjTranspose_mul, isHermitian]
      calc _ = H.mat * (v * vᴴ) * H.mat := by
            rw [← Matrix.star_eq_conjTranspose, (Unitary.mem_iff.1 hv).2, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have h3 : H = jsqrt S := by
      have h4 : S = H ∘ⱼ H := ext (by rw [mat_sq, h1])
      rw [h4]
      obtain ⟨F, a, rfl⟩ := exists_frame_rank H
      rw [F.diag_mul, jsqrt_diag]
      congr 1; funext i
      exact (Real.sqrt_mul_self (F.diag_mem_cone.1 hH i)).symm
    refine ⟨h3, ?_⟩
    have h6 : (jsqrt S).mat * v = (jsqrt S).mat * u := by rw [← hpol, h, h3]
    calc v = ((jisqrt S).mat * (jsqrt S).mat) * v := by rw [hSi', Matrix.one_mul]
      _ = ((jisqrt S).mat * (jsqrt S).mat) * u := by rw [Matrix.mul_assoc, h6, Matrix.mul_assoc]
      _ = u := by rw [hSi', Matrix.one_mul]

/-! ### Multiplicity four -/

/-- The Peirce block `J_ij` of the standard frame is a copy of `ℍ`. -/
noncomputable def QHerm.blkEquiv {i j : n} (hij : i ≠ j) :
    (diagFrame : Frame (QHerm n) n).blk i j ≃ₗ[ℝ] ℍ[ℝ] where
  toFun v := (v : QHerm n).mat i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨of (Matrix.single i j z + Matrix.single j i (star z)) (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
        Matrix.conjTranspose_single, star_star, add_comm]), by
    rw [Frame.mem_blk]
    constructor <;> refine ext (Matrix.ext fun k l => (mat_single_mul _ _ k l).trans ?_) <;>
      rw [mat_smul, Matrix.smul_apply, mat_of, Matrix.add_apply,
        Matrix.single_apply, Matrix.single_apply] <;> congr 1
    all_goals
      by_cases h1 : i = k ∧ j = l
      · obtain ⟨rfl, rfl⟩ := h1
        simp [hij, hij.symm]
      · by_cases h2 : j = k ∧ i = l
        · obtain ⟨rfl, rfl⟩ := h2
          simp [hij, hij.symm]
        · simp [h1, h2]⟩
  left_inv v := by
    obtain ⟨h1, h2⟩ := Frame.mem_blk.1 v.2
    refine Subtype.ext (ext (Matrix.ext fun k l => ?_))
    change (Matrix.single i j ((v : QHerm n).mat i j) +
      Matrix.single j i (star ((v : QHerm n).mat i j))) k l = (v : QHerm n).mat k l
    rw [Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    have e1 := (mat_single_mul i _ k l).symm.trans (congrFun (congrFun (congrArg mat h1) k) l)
    have e2 := (mat_single_mul j _ k l).symm.trans (congrFun (congrFun (congrArg mat h2) k) l)
    have e1' : ((if k = i then 1 else 0) + if l = i then 1 else 0 : ℝ) • (v : QHerm n).mat k l =
        (v : QHerm n).mat k l := smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) e1
    have e2' : ((if k = j then 1 else 0) + if l = j then 1 else 0 : ℝ) • (v : QHerm n).mat k l =
        (v : QHerm n).mat k l := smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) e2
    by_cases h3 : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h3
      simp [hij]
    · by_cases h4 : j = k ∧ i = l
      · obtain ⟨rfl, rfl⟩ := h4
        simp only [h3, ite_false, and_self, ite_true, zero_add]
        exact (v : QHerm n).isHermitian.apply j i
      · rw [ite_eq_right h3, ite_eq_right h4, add_zero]
        by_contra h5
        have key : ∀ t : ℝ, t • (v : QHerm n).mat k l = (v : QHerm n).mat k l → t = 1 := by
          intro t ht
          have : (t - 1) • (v : QHerm n).mat k l = 0 := by rw [sub_smul, ht, one_smul, sub_self]
          exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right (Ne.symm h5))
        have e3 := key _ e1'
        have e4 := key _ e2'
        by_cases a1 : k = i <;> by_cases a2 : l = i <;> by_cases a3 : k = j <;>
          by_cases a4 : l = j <;> simp_all
  right_inv z := by
    change (Matrix.single i j z + Matrix.single j i (star z)) i j = z
    rw [Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    simp [hij, hij.symm]

/-- The quaternionic matrix algebras are simple. -/
theorem QHerm.isSimple [Nonempty n] : IsSimple (QHerm n) := by
  have : Nontrivial (QHerm n) := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact ⟨⟨diagFrame.c i, 0, (diagFrame.prim i).ne_zero⟩⟩
  refine isSimple_of_connected diagFrame fun i j => ?_
  rcases eq_or_ne i j with rfl | hij
  · exact .refl
  · refine .single ⟨hij, fun h => ?_⟩
    have h1 : (blkEquiv hij).symm 1 = 0 := by
      refine Subtype.ext ?_
      exact (Submodule.eq_bot_iff _).1 h _ ((blkEquiv hij).symm 1).2
    exact one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 h1)

/-- The Peirce multiplicity of `Herm_n(ℍ)` is four. -/
theorem QHerm.finrank_blk {i j : n} (hij : i ≠ j) :
    finrank ℝ ((diagFrame : Frame (QHerm n) n).blk i j) = 4 := by
  rw [(blkEquiv hij).finrank_eq, Quaternion.finrank_eq_four]

end GibbsChart
