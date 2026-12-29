/-
"Softmax Beyond the Simplex", the matrix carriers `Sym_n(ℝ)` and `Herm_n(ℂ)`, and Proposition
9.3(b).

The Hermitian `n × n` matrices over `𝕜 = ℝ` or `ℂ` with `A ∘ B = (AB + BA)/2` and
`⟨A, B⟩ = Re tr (AB)` are a Euclidean Jordan algebra with its canonical trace form, so that all
theorems of the library apply to them. The abstract functional calculus is the usual one for
Hermitian matrices, the cones are the positive semidefinite and the positive definite matrices,
`jexp` is the matrix exponential, the Gibbs chart is the Gibbs state, the relative entropy is
Umegaki's, and the transporter is the conjugation by the unitary polar factor of `q^{1/2} K^{1/2}`.
-/
import GibbsChart.Transporter
import GibbsChart.Variational
import GibbsChart.FrameTransitive
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Trace

namespace GibbsChart

open scoped InnerProductSpace Matrix ComplexOrder
open Finset Module

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

variable (n 𝕜) in
/-- The Hermitian matrices over `𝕜 = ℝ` or `ℂ`. -/
def Herm : Type _ := selfAdjoint (Matrix n n 𝕜)

noncomputable instance : AddCommGroup (Herm n 𝕜) :=
  inferInstanceAs (AddCommGroup (selfAdjoint (Matrix n n 𝕜)))

noncomputable instance : Module ℝ (Herm n 𝕜) :=
  inferInstanceAs (Module ℝ (selfAdjoint (Matrix n n 𝕜)))

/-- The underlying matrix. -/
def Herm.mat (A : Herm n 𝕜) : Matrix n n 𝕜 := A.1

/-- A Hermitian matrix as an element of the algebra. -/
def Herm.of (A : Matrix n n 𝕜) (h : A.IsHermitian) : Herm n 𝕜 := ⟨A, h⟩

omit [Fintype n] [DecidableEq n] in
@[simp] lemma Herm.mat_of (A : Matrix n n 𝕜) (h : A.IsHermitian) : (of A h).mat = A := rfl

omit [Fintype n] [DecidableEq n] in
lemma Herm.isHermitian (A : Herm n 𝕜) : A.mat.IsHermitian := A.2

omit [Fintype n] [DecidableEq n] in
@[ext] lemma Herm.ext {A B : Herm n 𝕜} (h : A.mat = B.mat) : A = B := Subtype.ext h

variable (n 𝕜) in
/-- The inclusion into the matrices, as a linear map. -/
noncomputable def Herm.matL : Herm n 𝕜 →ₗ[ℝ] Matrix n n 𝕜 where
  toFun := mat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] in
@[simp] lemma Herm.matL_apply (A : Herm n 𝕜) : matL n 𝕜 A = A.mat := rfl

omit [Fintype n] [DecidableEq n] in
@[simp] lemma Herm.mat_add (A B : Herm n 𝕜) : (A + B).mat = A.mat + B.mat := rfl
omit [Fintype n] [DecidableEq n] in
@[simp] lemma Herm.mat_sub (A B : Herm n 𝕜) : (A - B).mat = A.mat - B.mat := rfl
omit [Fintype n] [DecidableEq n] in
@[simp] lemma Herm.mat_smul (t : ℝ) (A : Herm n 𝕜) : (t • A).mat = t • A.mat := rfl
omit [Fintype n] [DecidableEq n] in
@[simp] lemma Herm.mat_zero : (0 : Herm n 𝕜).mat = 0 := rfl
omit [Fintype n] [DecidableEq n] in
lemma Herm.mat_sum {ι : Type*} (s : Finset ι) (A : ι → Herm n 𝕜) :
    (∑ i ∈ s, A i).mat = ∑ i ∈ s, (A i).mat := map_sum (matL n 𝕜) A s

omit [Fintype n] [DecidableEq n] in
instance [Finite n] : FiniteDimensional ℝ (Herm n 𝕜) :=
  Module.Finite.of_injective (Herm.matL n 𝕜) fun _ _ h => Herm.ext h

/-- The inner product `⟨A, B⟩ = Re tr (AB)`. -/
@[instance_reducible] noncomputable def Herm.core : InnerProductSpace.Core ℝ (Herm n 𝕜) where
  inner A B := RCLike.re (A.mat * B.mat).trace
  conj_inner_symm A B := by
    rw [RCLike.conj_to_real, Matrix.trace_mul_comm]
  re_inner_nonneg A := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self A.mat).trace_nonneg
    rw [A.isHermitian] at h
    exact (RCLike.nonneg_iff.1 h).1
  add_left A B C := by
    rw [mat_add, Matrix.add_mul, Matrix.trace_add, map_add]
  smul_left A B t := by
    rw [mat_smul, Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re]; rfl
  definite A h := by
    have h1 := (Matrix.posSemidef_conjTranspose_mul_self A.mat).trace_nonneg
    have h2 : (A.matᴴ * A.mat).trace = 0 := by
      refine RCLike.ext ?_ ?_
      · rw [A.isHermitian, map_zero]; exact h
      · rw [map_zero]; exact (RCLike.nonneg_iff.1 h1).2
    exact ext (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h2)

open Herm

noncomputable instance : NormedAddCommGroup (Herm n 𝕜) := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ (Herm n 𝕜) := .ofCore core.toCore

omit [DecidableEq n] in
/-- `⟨A, B⟩ = Re tr (AB)`. -/
theorem Herm.inner_eq (A B : Herm n 𝕜) : ⟪A, B⟫_ℝ = RCLike.re (A.mat * B.mat).trace := rfl

omit [DecidableEq n] in
/-- The trace of a product of Hermitian matrices is real, so `⟨A, B⟩ = tr (AB)`. -/
theorem Herm.inner_eq' (A B : Herm n 𝕜) : ((⟪A, B⟫_ℝ : ℝ) : 𝕜) = (A.mat * B.mat).trace := by
  rw [inner_eq, ← RCLike.conj_eq_iff_re, ← RCLike.star_def, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, A.isHermitian, B.isHermitian, Matrix.trace_mul_comm]

/-- The product `A ∘ B = (AB + BA)/2`. -/
noncomputable def Herm.mulL : Herm n 𝕜 →ₗ[ℝ] Herm n 𝕜 →ₗ[ℝ] Herm n 𝕜 :=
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
lemma Herm.mat_mulL (A B : Herm n 𝕜) :
    (mulL A B).mat = (1 / 2 : ℝ) • (A.mat * B.mat + B.mat * A.mat) := rfl

/-- The Hermitian matrices are a Euclidean Jordan algebra. -/
noncomputable instance : EuclideanJordan (Herm n 𝕜) where
  L := mulL
  e := of 1 Matrix.isHermitian_one
  comm' A B := ext (by rw [mat_mulL, mat_mulL, add_comm])
  one' A := ext (by rw [mat_mulL, mat_of, one_mul, mul_one]; module)
  jordan' A B := ext (by
    simp only [mat_mulL, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]
    module)
  symm' A B C := by
    rw [inner_eq, inner_eq, mat_mulL, mat_mulL, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_mul_cycle, add_comm, Matrix.mul_assoc B.mat,
      Matrix.trace_mul_comm (C.mat * A.mat)]

/-- `A ∘ B = (AB + BA)/2`. -/
theorem Herm.mat_jmul (A B : Herm n 𝕜) :
    (A ∘ⱼ B).mat = (1 / 2 : ℝ) • (A.mat * B.mat + B.mat * A.mat) := rfl

@[simp] theorem Herm.mat_e : (e : Herm n 𝕜).mat = 1 := rfl

lemma Herm.mat_sq (A : Herm n 𝕜) : (A ∘ⱼ A).mat = A.mat * A.mat := by rw [mat_jmul]; module

/-- The trace is the matrix trace. -/
theorem Herm.tr_eq (A : Herm n 𝕜) : tr A = RCLike.re A.mat.trace := by
  rw [tr, inner_eq, mat_e, mul_one]

/-- The quadratic representation is `P(A) X = A X A`. -/
theorem Herm.mat_P (A X : Herm n 𝕜) : (P A X).mat = A.mat * X.mat * A.mat := by
  rw [P_apply, mat_sub, mat_smul, mat_jmul, mat_jmul, mat_jmul, mat_sq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  module

lemma Herm.isIdem_iff {A : Herm n 𝕜} : IsIdem A ↔ A.mat * A.mat = A.mat :=
  ⟨fun h => by rw [← mat_sq]; exact congrArg mat h, fun h => ext (by rw [mat_sq, h])⟩

/-- The rank-one projection onto the line of `x`. -/
noncomputable def Herm.lineProj (x : n → 𝕜) : Herm n 𝕜 :=
  of ((RCLike.re (star x ⬝ᵥ x))⁻¹ • Matrix.vecMulVec x (star x)) (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_vecMulVec,
      star_star])

/-- A primitive idempotent is a projection of rank one, so its norm is one. -/
instance : TraceForm (Herm n 𝕜) where
  prim_norm c hc := by
    have h2 := isIdem_iff.1 hc.idem
    obtain ⟨w, hw⟩ : ∃ w, c.mat *ᵥ w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hc.ne_zero (ext ?_)
      ext i j
      have := congrFun (hcon (Pi.single j 1)) i
      rwa [Matrix.mulVec_single_one] at this
    set x := c.mat *ᵥ w with hx
    have hcx : c.mat *ᵥ x = x := by rw [hx, Matrix.mulVec_mulVec, h2]
    have hx0 : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.2 hw
    obtain ⟨hr, him⟩ := RCLike.pos_iff.1 hx0
    have hxx : ((RCLike.re (star x ⬝ᵥ x) : ℝ) : 𝕜) = star x ⬝ᵥ x := by
      refine RCLike.ext ?_ ?_
      · simp
      · rw [him]; simp
    set r := RCLike.re (star x ⬝ᵥ x) with hr'
    have h3 : c.mat * (lineProj x).mat = (lineProj x).mat := by
      rw [lineProj, mat_of, Matrix.mul_smul, Matrix.mul_vecMulVec, hcx]
    have h4 : (lineProj x).mat * c.mat = (lineProj x).mat := by
      have := congrArg Matrix.conjTranspose h3
      rwa [Matrix.conjTranspose_mul, c.isHermitian, (lineProj x).isHermitian] at this
    have h5 : (lineProj x).mat * (lineProj x).mat = (lineProj x).mat := by
      rw [lineProj, mat_of, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, ← hr',
        ← hxx, Matrix.vecMulVec_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
        inv_smul_smul₀ hr.ne']
    have h6 : (lineProj x).mat.trace = 1 := by
      rw [lineProj, mat_of, Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm x (star x),
        ← hr', ← hxx, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv,
        inv_mul_cancel₀ (RCLike.ofReal_ne_zero.2 hr.ne')]
    have h7 : lineProj x ≠ 0 := fun h => by
      rw [h, mat_zero, Matrix.trace_zero] at h6; exact zero_ne_one h6
    have h8 : lineProj x + (c - lineProj x) = c := by abel
    rcases hc.indec _ _ (isIdem_iff.2 h5) (isIdem_iff.2 (by
        rw [mat_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2, h3, h4, h5]; abel))
      (ext (by
        rw [mat_jmul, mat_sub, Matrix.sub_mul, Matrix.mul_sub, h3, h4, h5, sub_self, add_zero,
          smul_zero, mat_zero])) h8 with h | h
    · exact absurd h h7
    · have h9 : c = lineProj x := sub_eq_zero.1 h
      rw [inner_eq, h2, h9, h6, RCLike.one_re]

/-! ### Unitary conjugation and the spectral theorem -/

omit [DecidableEq n] in
lemma Herm.conj_isHermitian (u : Matrix n n 𝕜) (A : Herm n 𝕜) : (u * A.mat * uᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, A.isHermitian, Matrix.mul_assoc]

/-- The linear map `X ↦ u X u*`. -/
noncomputable def Herm.conjL (u : Matrix n n 𝕜) : Herm n 𝕜 →ₗ[ℝ] Herm n 𝕜 where
  toFun A := of (u * A.mat * uᴴ) (conj_isHermitian u A)
  map_add' A B := ext (by simp only [mat_of, mat_add, Matrix.mul_add, Matrix.add_mul])
  map_smul' t A := ext (by
    simp only [mat_of, mat_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply])

omit [DecidableEq n] in
@[simp] lemma Herm.mat_conjL (u : Matrix n n 𝕜) (A : Herm n 𝕜) :
    (conjL u A).mat = u * A.mat * uᴴ := rfl

omit [DecidableEq n] in
lemma Herm.conjL_conjL (u v : Matrix n n 𝕜) (A : Herm n 𝕜) :
    conjL u (conjL v A) = conjL (u * v) A :=
  ext (by simp only [mat_conjL, Matrix.conjTranspose_mul, Matrix.mul_assoc])

lemma Herm.conjL_one (A : Herm n 𝕜) : conjL 1 A = A := ext (by simp)

/-- The conjugation `X ↦ u X u*` by a unitary matrix, an automorphism. -/
noncomputable def Herm.conjAut (u : Matrix.unitaryGroup n 𝕜) : JAut (Herm n 𝕜) :=
  ⟨LinearEquiv.ofLinearMap (conjL u.1) (conjL (star u.1))
      (LinearMap.ext fun A => by
        rw [LinearMap.comp_apply, conjL_conjL, Matrix.mem_unitaryGroup_iff.1 u.2, conjL_one]; rfl)
      (LinearMap.ext fun A => by
        rw [LinearMap.comp_apply, conjL_conjL, Matrix.mem_unitaryGroup_iff'.1 u.2, conjL_one]; rfl),
    mem_autGroup.2 fun A B => ext (by
      have h : u.1ᴴ * u.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 u.2
      have key : ∀ A B : Herm n 𝕜, u.1 * A.mat * u.1ᴴ * (u.1 * B.mat * u.1ᴴ) =
          u.1 * (A.mat * B.mat) * u.1ᴴ := fun A B => by
        calc _ = u.1 * A.mat * (u.1ᴴ * u.1) * B.mat * u.1ᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [mat_jmul]
      simp only [LinearEquiv.coe_ofLinearMap, mat_conjL]
      rw [key, key, mat_jmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul])⟩

@[simp] lemma Herm.mat_conjAut (u : Matrix.unitaryGroup n 𝕜) (A : Herm n 𝕜) :
    ((conjAut u).1 A).mat = u.1 * A.mat * u.1ᴴ := rfl

/-- The real diagonal matrix with entries `a`. -/
noncomputable def Herm.diagonal (a : n → ℝ) : Herm n 𝕜 :=
  of (Matrix.diagonal fun i => (a i : 𝕜)) (by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; funext i; simp)

omit [Fintype n] in
lemma Herm.mat_diagonal (a : n → ℝ) :
    (diagonal a : Herm n 𝕜).mat = Matrix.diagonal fun i => (a i : 𝕜) := rfl

/-- The standard frame of the diagonal matrix units. -/
noncomputable def Herm.diagFrame : Frame (Herm n 𝕜) n where
  c i := diagonal (Pi.single i 1)
  prim i := by
    refine isPrim_iff.2 ⟨isIdem_iff.2 ?_, ?_⟩
    · rw [mat_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext j
      rcases eq_or_ne j i with rfl | h
      · simp
      · simp [h]
    · rw [tr_eq, mat_diagonal, Matrix.trace_diagonal, ← RCLike.ofReal_sum, RCLike.ofReal_re]
      simp
  orth i j hij := ext (by
    rw [mat_jmul, mat_diagonal, mat_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    have : (fun k => ((Pi.single i (1 : ℝ) : n → ℝ) k : 𝕜) * ((Pi.single j (1 : ℝ) : n → ℝ) k : 𝕜) +
        ((Pi.single j (1 : ℝ) : n → ℝ) k : 𝕜) * ((Pi.single i (1 : ℝ) : n → ℝ) k : 𝕜)) = 0 := by
      funext k
      rcases eq_or_ne k i with rfl | h
      · simp [hij]
      · simp [h]
    rw [this]
    exact (congrArg _ Matrix.diagonal_zero).trans (smul_zero _))
  sum_eq := ext (by
    rw [mat_sum, mat_e, ← Matrix.diagonal_one]
    ext i j
    rw [Matrix.sum_apply]
    simp only [mat_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · rw [← RCLike.ofReal_sum]; simp [Pi.single_apply]
    · simp)

lemma Herm.diagFrame_diag (a : n → ℝ) : (diagFrame : Frame (Herm n 𝕜) n).diag a = diagonal a := by
  refine ext ?_
  rw [Frame.diag_def, mat_sum]
  ext i j
  rw [Matrix.sum_apply]
  simp only [diagFrame, mat_smul, mat_diagonal, Matrix.smul_apply, Matrix.diagonal_apply]
  split_ifs with h
  · simp only [RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul]
    rw [← RCLike.ofReal_sum]; simp [Pi.single_apply]
  · simp

/-- The frame of the eigenprojections of `A` onto an orthonormal basis of eigenvectors. -/
noncomputable def Herm.eigFrame (A : Herm n 𝕜) : Frame (Herm n 𝕜) n :=
  diagFrame.map (conjAut A.isHermitian.eigenvectorUnitary)

lemma Herm.mat_eigFrame_diag (A : Herm n 𝕜) (a : n → ℝ) : (A.eigFrame.diag a).mat =
    Unitary.conjStarAlgAut 𝕜 _ A.isHermitian.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ a)) := by
  rw [eigFrame, Frame.map_diag, diagFrame_diag, mat_conjAut, mat_diagonal,
    Unitary.conjStarAlgAut_apply]
  rfl

/-- The spectral theorem of matrices in the form of the algebra. -/
theorem Herm.eq_diag (A : Herm n 𝕜) : A = A.eigFrame.diag A.isHermitian.eigenvalues :=
  ext ((mat_eigFrame_diag A _).trans A.isHermitian.spectral_theorem.symm).symm

/-- The functional calculus of the Jordan algebra is that of Hermitian matrices. -/
theorem Herm.mat_jfun (f : ℝ → ℝ) (A : Herm n 𝕜) : (jfun f A).mat = cfc f A.mat := by
  conv_lhs => rw [eq_diag A, jfun_diag, mat_eigFrame_diag]
  rw [A.isHermitian.cfc_eq]; rfl

/-- The closed cone consists of the positive semidefinite matrices. -/
theorem Herm.mem_cone_iff {A : Herm n 𝕜} : A ∈ cone (Herm n 𝕜) ↔ A.mat.PosSemidef := by
  conv_lhs => rw [eq_diag A, Frame.diag_mem_cone]
  exact (A.isHermitian.posSemidef_iff_eigenvalues_nonneg).symm

/-- The open cone consists of the positive definite matrices. -/
theorem Herm.mem_ocone_iff {A : Herm n 𝕜} : A ∈ ocone (Herm n 𝕜) ↔ A.mat.PosDef := by
  conv_lhs => rw [eq_diag A, Frame.diag_mem_ocone]
  exact (A.isHermitian.posDef_iff_eigenvalues_pos).symm

/-- `jexp` is the matrix exponential. -/
theorem Herm.mat_jexp (A : Herm n 𝕜) : (jexp A).mat = NormedSpace.exp A.mat := by
  have h : IsUnit (A.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) :=
    (Unitary.toUnits A.isHermitian.eigenvectorUnitary).isUnit
  have h1 : (A.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)⁻¹ =
      star (A.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) :=
    Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.1 A.isHermitian.eigenvectorUnitary.2)
  conv_rhs => rw [A.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, ← h1,
    Matrix.exp_conj _ _ h, Matrix.exp_diagonal]
  conv_lhs => rw [eq_diag A, jexp_diag, mat_eigFrame_diag, Unitary.conjStarAlgAut_apply, ← h1]
  congr 3
  funext i
  change ((Real.exp (A.isHermitian.eigenvalues i) : ℝ) : 𝕜) = _
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  exact NormedSpace.algebraMap_exp_comm (𝔸 := 𝕜) _

/-- The Gibbs chart is the Gibbs state `exp A / tr exp A`. -/
theorem Herm.mat_gibbs (A : Herm n 𝕜) : (gibbs A).mat =
    (RCLike.re (NormedSpace.exp A.mat).trace)⁻¹ • NormedSpace.exp A.mat := by
  rw [gibbs, normalize, mat_smul, tr_eq, mat_jexp]

/-- The relative entropy is Umegaki's: `D(p ‖ q) = Re tr (p (log p - log q))`. -/
theorem Herm.relEnt_eq (p q : Herm n 𝕜) : relEnt p q =
    RCLike.re (p.mat * (cfc Real.log p.mat - cfc Real.log q.mat)).trace := by
  have h : eta p = ⟪p, jlog p⟫_ℝ := by
    have e1 : (fun t : ℝ => t * Real.log t) = id * Real.log := rfl
    rw [eta, e1, jfun_mul, jfun_id, inner_eq_tr]; rfl
  rw [relEnt, h, ← inner_sub_right, inner_eq, mat_sub, jlog, jlog, mat_jfun, mat_jfun]

/-! ### Proposition 9.3(b) -/

lemma Herm.mat_eigFrame_mul (A : Herm n 𝕜) (a b : n → ℝ) :
    (A.eigFrame.diag a).mat * (A.eigFrame.diag b).mat = (A.eigFrame.diag (a * b)).mat := by
  rw [mat_eigFrame_diag, mat_eigFrame_diag, mat_eigFrame_diag, ← map_mul,
    Matrix.diagonal_mul_diagonal]
  congr 2; funext i; simp

/-- `S^{1/2} S^{-1/2} = 1` as a product of matrices. -/
lemma Herm.jsqrt_mul_jisqrt {S : Herm n 𝕜} (hS : S ∈ ocone (Herm n 𝕜)) :
    (jsqrt S).mat * (jisqrt S).mat = 1 := by
  have h0 := hS
  rw [eq_diag S, Frame.diag_mem_ocone] at h0
  have h1 : jsqrt S = S.eigFrame.diag fun i => √(S.isHermitian.eigenvalues i) := by
    conv_lhs => rw [eq_diag S, jsqrt_diag]
  have h2 : jisqrt S = S.eigFrame.diag fun i => (√(S.isHermitian.eigenvalues i))⁻¹ := by
    conv_lhs => rw [eq_diag S, jisqrt_diag]
  rw [h1, h2, mat_eigFrame_mul, ← mat_e, ← S.eigFrame.diag_one]
  congr 2; funext i
  exact mul_inv_cancel₀ (Real.sqrt_pos.2 (h0 i)).ne'

/-- Proposition 9.3(b): over `𝕜 = ℝ` or `ℂ`, with `S = q^{1/2} K q^{1/2}`, the matrix
`u = S^{-1/2} q^{1/2} K^{1/2}` is unitary and `U(q, K) X = u X u*`; it is the unitary factor of the
polar decomposition `q^{1/2} K^{1/2} = S^{1/2} u`, which is unique. For `𝕜 = ℝ` the matrix is
orthogonal. The quaternionic case is `QHerm.transporter_eq`. -/
theorem Herm.transporter_eq {q K : Herm n 𝕜} (hq : q.mat.PosDef) (hK : K.mat.PosDef) :
    let S := score (Herm n 𝕜) q K
    let u := (jisqrt S).mat * (jsqrt q).mat * (jsqrt K).mat
    S.mat = (jsqrt q).mat * K.mat * (jsqrt q).mat ∧
      u ∈ Matrix.unitaryGroup n 𝕜 ∧
      (∀ X, (transporter q K X).mat = u * X.mat * uᴴ) ∧
      (jsqrt q).mat * (jsqrt K).mat = (jsqrt S).mat * u ∧
      ∀ (H : Herm n 𝕜) (v : Matrix n n 𝕜), H.mat.PosSemidef → v ∈ Matrix.unitaryGroup n 𝕜 →
        (jsqrt q).mat * (jsqrt K).mat = H.mat * v → H = jsqrt S ∧ v = u := by
  intro S u
  have hq' := mem_ocone_iff.2 hq
  have hK' := mem_ocone_iff.2 hK
  have hS : S ∈ ocone (Herm n 𝕜) := score_mem hq' hK'
  have hSm : S.mat = (jsqrt q).mat * K.mat * (jsqrt q).mat := mat_P _ _
  have hKK : (jsqrt K).mat * (jsqrt K).mat = K.mat := by
    rw [← mat_sq, jsqrt_mul_self (ocone_subset hK')]
  have hSS : (jsqrt S).mat * (jsqrt S).mat = S.mat := by
    rw [← mat_sq, jsqrt_mul_self (ocone_subset hS)]
  have hSi : (jsqrt S).mat * (jisqrt S).mat = 1 := jsqrt_mul_jisqrt hS
  have hSi' : (jisqrt S).mat * (jsqrt S).mat = 1 := by
    have := congrArg Matrix.conjTranspose hSi
    rwa [Matrix.conjTranspose_mul, isHermitian, isHermitian, Matrix.conjTranspose_one] at this
  have huH : uᴴ = (jsqrt K).mat * ((jsqrt q).mat * (jisqrt S).mat) := by
    simp only [u]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, isHermitian, isHermitian, isHermitian]
  have hu : u ∈ Matrix.unitaryGroup n 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, huH]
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
  refine ⟨hSm, hu, fun X => ?_, hpol, fun H v hH hv h => ?_⟩
  · rw [transporter_apply, mat_P, mat_P, mat_P, huH]
    simp only [u, Matrix.mul_assoc]
    rfl
  · have h1 : H.mat * H.mat = S.mat := by
      have h2 : ((jsqrt q).mat * (jsqrt K).mat) * ((jsqrt q).mat * (jsqrt K).mat)ᴴ = S.mat := by
        rw [Matrix.conjTranspose_mul, isHermitian, isHermitian, hSm, ← hKK]
        simp only [Matrix.mul_assoc]
      rw [← h2, h, Matrix.conjTranspose_mul, isHermitian]
      calc _ = H.mat * (v * vᴴ) * H.mat := by
            rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 hv, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have h3 : H = jsqrt S := by
      have h4 : S = H ∘ⱼ H := ext (by rw [mat_sq, h1])
      have h5 := mem_cone_iff.2 hH
      rw [h4]
      obtain ⟨F, a, rfl⟩ := exists_frame_rank H
      rw [F.diag_mul, jsqrt_diag]
      congr 1; funext i
      exact (Real.sqrt_mul_self (F.diag_mem_cone.1 h5 i)).symm
    refine ⟨h3, ?_⟩
    have h6 : (jsqrt S).mat * v = (jsqrt S).mat * u := by rw [← hpol, h, h3]
    calc v = ((jisqrt S).mat * (jsqrt S).mat) * v := by rw [hSi', Matrix.one_mul]
      _ = ((jisqrt S).mat * (jsqrt S).mat) * u := by rw [Matrix.mul_assoc, h6, Matrix.mul_assoc]
      _ = u := by rw [hSi', Matrix.one_mul]

/-! ### Rank and multiplicity -/

theorem Herm.rank_eq : rank (Herm n 𝕜) = Fintype.card n :=
  (card_eq_rank (diagFrame : Frame (Herm n 𝕜) n)).symm

/-- `(A ∘ e_i)_{kl} = (δ_ik + δ_il) A_kl / 2`. -/
lemma Herm.mat_diagFrame_mul (i : n) (A : Herm n 𝕜) (k l : n) : ((diagFrame.c i) ∘ⱼ A).mat k l =
    (1 / 2 : ℝ) • (((if k = i then 1 else 0) + if l = i then 1 else 0 : ℝ) • A.mat k l) := by
  change ((1 / 2 : ℝ) • ((Matrix.diagonal fun j => ((Pi.single i (1 : ℝ) : n → ℝ) j : 𝕜)) * A.mat +
    A.mat * Matrix.diagonal fun j => ((Pi.single i (1 : ℝ) : n → ℝ) j : 𝕜))) k l = _
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  congr 1
  rw [add_smul, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_comm (A.mat k l)]
  simp only [Pi.single_apply]

/-- The Peirce block `J_ij` of the standard frame is a copy of `𝕜`: the matrices whose only
nonzero entries are at `(i, j)` and `(j, i)`. -/
noncomputable def Herm.blkEquiv {i j : n} (hij : i ≠ j) :
    (diagFrame : Frame (Herm n 𝕜) n).blk i j ≃ₗ[ℝ] 𝕜 where
  toFun v := (v : Herm n 𝕜).mat i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨of (Matrix.single i j z + Matrix.single j i (star z)) (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
        Matrix.conjTranspose_single, star_star, add_comm]), by
    rw [Frame.mem_blk]
    constructor <;> refine ext (Matrix.ext fun k l => ?_) <;>
      rw [mat_diagFrame_mul, mat_smul, Matrix.smul_apply, mat_of, Matrix.add_apply,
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
    change (Matrix.single i j ((v : Herm n 𝕜).mat i j) +
      Matrix.single j i (star ((v : Herm n 𝕜).mat i j))) k l = (v : Herm n 𝕜).mat k l
    rw [Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    have e1 := congrFun (congrFun (congrArg mat h1) k) l
    have e2 := congrFun (congrFun (congrArg mat h2) k) l
    rw [mat_diagFrame_mul, mat_smul, Matrix.smul_apply] at e1 e2
    have e1' : ((if k = i then 1 else 0) + if l = i then 1 else 0 : ℝ) • (v : Herm n 𝕜).mat k l =
        (v : Herm n 𝕜).mat k l := smul_right_injective 𝕜 (by norm_num : (1 / 2 : ℝ) ≠ 0) e1
    have e2' : ((if k = j then 1 else 0) + if l = j then 1 else 0 : ℝ) • (v : Herm n 𝕜).mat k l =
        (v : Herm n 𝕜).mat k l := smul_right_injective 𝕜 (by norm_num : (1 / 2 : ℝ) ≠ 0) e2
    by_cases h3 : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h3
      simp [hij]
    · by_cases h4 : j = k ∧ i = l
      · obtain ⟨rfl, rfl⟩ := h4
        simp only [h3, ite_false, and_self, ite_true, zero_add]
        exact (v : Herm n 𝕜).isHermitian.apply j i
      · rw [ite_eq_right h3, ite_eq_right h4, add_zero]
        by_contra h5
        have key : ∀ t : ℝ, t • (v : Herm n 𝕜).mat k l = (v : Herm n 𝕜).mat k l → t = 1 := by
          intro t ht
          have : (t - 1) • (v : Herm n 𝕜).mat k l = 0 := by rw [sub_smul, ht, one_smul, sub_self]
          exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right (Ne.symm h5))
        have e3 := key _ e1'
        have e4 := key _ e2'
        by_cases a1 : k = i <;> by_cases a2 : l = i <;> by_cases a3 : k = j <;>
          by_cases a4 : l = j <;> simp_all
  right_inv z := by
    change (Matrix.single i j z + Matrix.single j i (star z)) i j = z
    rw [Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    simp [hij, hij.symm]

/-- The matrix algebras are simple. -/
theorem Herm.isSimple [Nonempty n] : IsSimple (Herm n 𝕜) := by
  have : Nontrivial (Herm n 𝕜) := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact ⟨⟨diagFrame.c i, 0, (diagFrame.prim i).ne_zero⟩⟩
  refine isSimple_of_connected diagFrame fun i j => ?_
  rcases eq_or_ne i j with rfl | hij
  · exact .refl
  · refine .single ⟨hij, fun h => ?_⟩
    have h1 : (blkEquiv (𝕜 := 𝕜) hij).symm 1 = 0 := by
      refine Subtype.ext ?_
      exact (Submodule.eq_bot_iff _).1 h _ ((blkEquiv (𝕜 := 𝕜) hij).symm 1).2
    exact one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 h1)

/-- The Peirce multiplicity is `1` for `Sym_n(ℝ)` and `2` for `Herm_n(ℂ)`. -/
theorem Herm.finrank_blk {i j : n} (hij : i ≠ j) :
    finrank ℝ ((diagFrame : Frame (Herm n 𝕜) n).blk i j) = finrank ℝ 𝕜 :=
  (blkEquiv hij).finrank_eq

end GibbsChart
