/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6.5: linear algebra for the spectrum of the compact factor.

The multiplication `z ↦ (c i z i)` on `ℂ^I`, as a real linear map: its characteristic polynomial
is the product of the quadratic polynomials `T² - 2 Re(c i) T + |c i|²`, and the dimension of its
fixed space is `2 #{i | c i = 1}`.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace AlbertPairChannels

open Finset Matrix Polynomial

variable {I : Type*}

/-- The real linear map `z ↦ (c i z i)` of `ℂ^I`. -/
def mulV (c : I → ℂ) : (I → ℂ) →ₗ[ℝ] (I → ℂ) where
  toFun z i := c i * z i
  map_add' x y := funext fun i => mul_add _ _ _
  map_smul' r x := funext fun i => by simp [mul_left_comm]

@[simp] lemma mulV_apply (c z : I → ℂ) (i : I) : mulV c z i = c i * z i := rfl

/-- The real polynomial with the roots `z` and its conjugate. -/
noncomputable def quadP (z : ℂ) : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)

variable [Fintype I]

/-- The real basis of `ℂ^I`. -/
noncomputable def cBasis (I : Type*) [Fintype I] : Module.Basis (Fin 2 × I) ℝ (I → ℂ) :=
  (Pi.basis fun _ : I => Complex.basisOneI).reindex
    ((Equiv.sigmaEquivProd I (Fin 2)).trans (Equiv.prodComm I (Fin 2)))

lemma cBasis_repr (z : I → ℂ) (p : Fin 2 × I) :
    (cBasis I).repr z p = Complex.basisOneI.repr (z p.2) p.1 := by
  simp [cBasis, Pi.basis_repr]

variable [DecidableEq I]

lemma cBasis_apply (p : Fin 2 × I) :
    cBasis I p = Pi.single p.2 (Complex.basisOneI p.1) := by
  simp [cBasis, Pi.basis_apply]

lemma toMatrix_mulV (c : I → ℂ) : LinearMap.toMatrix (cBasis I) (cBasis I) (mulV c) =
    blockDiagonal fun i => !![(c i).re, -(c i).im; (c i).im, (c i).re] := by
  ext ⟨k, i⟩ ⟨l, j⟩
  rw [LinearMap.toMatrix_apply, cBasis_repr, cBasis_apply]
  simp only [blockDiagonal_apply, mulV_apply]
  by_cases h : i = j
  · subst h
    rw [Pi.single_eq_same]
    fin_cases k <;> fin_cases l <;> simp [Complex.coe_basisOneI_repr]
  · rw [Pi.single_eq_of_ne h, mul_zero, map_zero]
    simp [h]

omit [DecidableEq I] in
/-- The characteristic polynomial of `z ↦ (c i z i)`. -/
theorem charpoly_mulV (c : I → ℂ) : (mulV c).charpoly = ∏ i, quadP (c i) := by
  classical
  rw [← LinearMap.charpoly_toMatrix _ (cBasis I), toMatrix_mulV, Matrix.charpoly, charmatrix]
  have h : (Matrix.scalar (Fin 2 × I)) (X : ℝ[X]) =
      blockDiagonal fun _ => Matrix.scalar (Fin 2) X := by
    ext ⟨k, i⟩ ⟨l, j⟩
    simp only [scalar_apply, blockDiagonal_apply, diagonal_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h, RingHom.mapMatrix_apply, blockDiagonal_map _ _ (map_zero C), ← blockDiagonal_sub,
    det_blockDiagonal]
  refine prod_congr rfl fun i _ => ?_
  have h2 : (C 2 : ℝ[X]) = 2 := rfl
  rw [Pi.sub_apply, det_fin_two, quadP, C_mul, h2]
  simp
  ring

omit [DecidableEq I] in
/-- The determinant of `z ↦ (c i z i)`. -/
theorem det_mulV (c : I → ℂ) : LinearMap.det (mulV c) = ∏ i, Complex.normSq (c i) := by
  classical
  rw [← LinearMap.det_toMatrix (cBasis I), toMatrix_mulV, det_blockDiagonal]
  refine prod_congr rfl fun i _ => ?_
  rw [det_fin_two, Complex.normSq_apply]
  simp

omit [DecidableEq I] in
/-- The trace of `z ↦ (c i z i)`. -/
theorem trace_mulV (c : I → ℂ) : LinearMap.trace ℝ (I → ℂ) (mulV c) = ∑ i, 2 * (c i).re := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (cBasis I), toMatrix_mulV, trace_blockDiagonal]
  refine sum_congr rfl fun i _ => ?_
  rw [trace_fin_two]; simp; ring

omit [DecidableEq I] in
/-- The dimension of the fixed space of `z ↦ (c i z i)`. -/
theorem finrank_fix_mulV (c : I → ℂ) :
    Module.finrank ℝ (LinearMap.ker (mulV c - LinearMap.id)) = 2 * #{i | c i = 1} := by
  have h : ∀ z, z ∈ LinearMap.ker (mulV c - LinearMap.id) ↔ ∀ i, c i ≠ 1 → z i = 0 := fun z => by
    rw [LinearMap.mem_ker, funext_iff]
    refine forall_congr' fun i => ?_
    change c i * z i - z i = 0 ↔ _
    rw [show c i * z i - z i = (c i - 1) * z i by ring, mul_eq_zero, sub_eq_zero]
    tauto
  let e : LinearMap.ker (mulV c - LinearMap.id) ≃ₗ[ℝ] ({i // c i = 1} → ℂ) :=
    { toFun := fun z i => z.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => ⟨fun i => if h : c i = 1 then z ⟨i, h⟩ else 0,
        (h _).2 fun i hi => dite_eq_right hi⟩
      left_inv := fun z => Subtype.ext (funext fun i => by
        by_cases hi : c i = 1
        · exact dite_eq_left hi
        · exact (dite_eq_right hi).trans ((h _).1 z.2 i hi).symm)
      right_inv := fun z => funext fun i => dite_eq_left i.2 }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, sum_const, card_univ, smul_eq_mul]
  rw [Fintype.card_subtype, mul_comm]

/-! ### Values of the quadratic polynomials -/

lemma quadP_eval (z : ℂ) (r : ℝ) :
    (quadP z).eval r = r ^ 2 - 2 * z.re * r + (z.re ^ 2 + z.im ^ 2) := by
  simp [quadP]

lemma quadP_natDegree (z : ℂ) : (quadP z).natDegree = 2 := by
  rw [quadP]; compute_degree!

lemma quadP_monic (z : ℂ) : (quadP z).Monic := by
  rw [quadP]; monicity!

/-- The factorization over `ℂ`. -/
lemma quadP_map (z : ℂ) : (quadP z).map (algebraMap ℝ ℂ) =
    (X - C z) * (X - C (starRingEnd ℂ z)) := by
  have h1 : ((2 * z.re : ℝ) : ℂ) = z + starRingEnd ℂ z := by rw [Complex.add_conj]
  have h2 : ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
  rw [quadP]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_mul, map_C, Complex.coe_algebraMap]
  rw [h1, h2, C_add, C_mul]; ring

lemma quadP_conj (z : ℂ) : quadP (starRingEnd ℂ z) = quadP z := by simp [quadP]

lemma quadP_root (z : ℂ) : ((quadP z).map (algebraMap ℝ ℂ)).eval z = 0 := by
  rw [quadP_map]; simp

lemma quadP_eval_zero (z : ℂ) : (quadP z).eval 0 = Complex.normSq z := by
  rw [quadP_eval, Complex.normSq_apply]; ring

omit [Fintype I] [DecidableEq I] in
/-- A polynomial in `z ↦ (c i z i)`. -/
lemma aeval_mulV (c : I → ℂ) (p : ℝ[X]) :
    aeval (mulV c) p = mulV fun i => (p.map (algebraMap ℝ ℂ)).eval (c i) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    refine LinearMap.ext fun z => funext fun i => ?_
    simp [Module.algebraMap_end_apply]
  | add p q hp hq =>
    rw [map_add, hp, hq]
    refine LinearMap.ext fun z => funext fun i => ?_
    simp [add_mul]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, h, aeval_X]
    refine LinearMap.ext fun z => funext fun i => ?_
    simp [mul_assoc]

/-! ### A trivial summand -/

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [Module.Finite ℝ F]

omit [DecidableEq I] in
/-- The characteristic polynomial of the sum of an identity and `z ↦ (c i z i)`. -/
lemma charpoly_id_prodMap (c : I → ℂ) :
    (LinearMap.prodMap (LinearMap.id : Module.End ℝ F) (mulV c)).charpoly =
      (X - 1) ^ Module.finrank ℝ F * ∏ i, quadP (c i) := by
  rw [LinearMap.charpoly_prodMap, charpoly_mulV]
  congr 1
  exact LinearMap.charpoly_one (R := ℝ) (M := F)

omit [DecidableEq I] in
/-- The dimension of the fixed space of the sum of an identity and `z ↦ (c i z i)`. -/
lemma finrank_fix_id_prodMap (c : I → ℂ) :
    Module.finrank ℝ (LinearMap.ker
      (LinearMap.prodMap (LinearMap.id : Module.End ℝ F) (mulV c) - LinearMap.id)) =
      Module.finrank ℝ F + 2 * #{i | c i = 1} := by
  let e : LinearMap.ker (LinearMap.prodMap (LinearMap.id : Module.End ℝ F) (mulV c) -
      LinearMap.id) ≃ₗ[ℝ] F × LinearMap.ker (mulV c - LinearMap.id) :=
    { toFun := fun z => (z.1.1, ⟨z.1.2, congrArg Prod.snd (LinearMap.mem_ker.1 z.2)⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨(p.1, p.2.1), Prod.ext (sub_self p.1) p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod, finrank_fix_mulV]

/-- The kernel of `f - 1` for conjugate operators. -/
lemma finrank_ker_conj {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
    (e : G ≃ₗ[ℝ] E) (A : Module.End ℝ G) :
    Module.finrank ℝ (LinearMap.ker (e.conj A - LinearMap.id)) =
      Module.finrank ℝ (LinearMap.ker (A - LinearMap.id)) := by
  have h : LinearMap.ker (e.conj A - LinearMap.id) =
      (LinearMap.ker (A - LinearMap.id)).map e.toLinearMap := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · intro h
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      have h1 : e (A (e.symm x)) - x = 0 := h
      change A (e.symm x) - e.symm x = 0
      rw [← e.symm_apply_apply (A (e.symm x)), ← map_sub, h1, map_zero]
    · rintro ⟨y, hy, rfl⟩
      have h1 : A y - y = 0 := hy
      change e (A (e.symm (e y))) - e y = 0
      rw [e.symm_apply_apply, ← map_sub, h1, map_zero]
  rw [h, LinearEquiv.finrank_map_eq]

end AlbertPairChannels
