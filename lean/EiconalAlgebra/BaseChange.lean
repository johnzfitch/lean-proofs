/-
"Eiconal Algebras in Dimension Twenty-Six": extension of scalars. For a field extension `K/k` the
space `K ⊗ V` is an eiconal algebra over `K`. Its form is nondegenerate when `B` is, its metric
trace vector is `1 ⊗ ρ`, and its unitization is `K ⊗ J`.
-/
import EiconalAlgebra.Contraction
import EiconalAlgebra.Unitization
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.CharP.Algebra

namespace EiconalAlgebra

open TensorProduct
open LinearMap (trace)
open Module (Basis finrank)

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  (E : EiconalAlgebra k V) (K : Type*) [Field K] [Algebra k K]

/-- Extension of scalars of an eiconal algebra. The form and the product are the bilinear
extensions of `B` and `⋆`. -/
noncomputable def baseChange : EiconalAlgebra K (K ⊗[k] V) where
  B := LinearMap.BilinForm.baseChange K E.B
  mul := LinearMap.BilinMap.baseChange K E.mul
  symm x y := (LinearMap.BilinForm.IsSymm.baseChange (A := K) (B₂ := E.B)
    ⟨fun x y => E.symm x y⟩).eq x y
  comm := LinearMap.BilinMap.baseChange_isSymm E.comm
  assoc_form x y z := by
    induction x with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul a x =>
    induction y with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul b y =>
    induction z with
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul c z => simp [E.assoc_form, mul_assoc]
  eiconal x := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have key : ∀ x y z : K ⊗[k] V,
        LinearMap.BilinMap.baseChange K E.mul x (LinearMap.BilinMap.baseChange K E.mul y z) +
          LinearMap.BilinMap.baseChange K E.mul y (LinearMap.BilinMap.baseChange K E.mul z x) +
          LinearMap.BilinMap.baseChange K E.mul z (LinearMap.BilinMap.baseChange K E.mul x y) =
        (6 : K)⁻¹ • (LinearMap.BilinForm.baseChange K E.B x y • z +
          LinearMap.BilinForm.baseChange K E.B y z • x +
          LinearMap.BilinForm.baseChange K E.B z x • y) := by
      intro x y z
      induction x with
      | add x x' hx hx' =>
        simp only [map_add, LinearMap.add_apply]
        linear_combination (norm := module) hx + hx'
      | tmul a x =>
      induction y with
      | add x x' hx hx' =>
        simp only [map_add, LinearMap.add_apply]
        linear_combination (norm := module) hx + hx'
      | tmul b y =>
      induction z with
      | add x x' hx hx' =>
        simp only [map_add, LinearMap.add_apply]
        linear_combination (norm := module) hx + hx'
      | tmul c z =>
        simp only [LinearMap.BilinMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul]
        rw [show b * (c * a) = a * (b * c) by ring, show c * (a * b) = a * (b * c) by ring,
          ← tmul_add, ← tmul_add, E.polarized x y z]
        have h6 : (6 : K)⁻¹ = algebraMap k K (6⁻¹) := by rw [map_inv₀, map_ofNat]
        simp only [tmul_smul, tmul_add, smul_add, smul_tmul', h6, smul_eq_mul,
          algebraMap_smul, smul_mul_assoc, ← mul_assoc]
        rw [show b * c * a = a * b * c by ring, show c * a * b = a * b * c by ring]
    have h := key x x x
    refine smul_right_injective _ (three_ne (k := K)) ?_
    linear_combination (norm := module) h

@[simp] lemma baseChange_B_tmul (a b : K) (x y : V) :
    (E.baseChange K).B (a ⊗ₜ x) (b ⊗ₜ y) = algebraMap k K (E.B x y) * (a * b) := by
  rw [← Algebra.smul_def]; rfl

@[simp] lemma baseChange_mul_tmul (a b : K) (x y : V) :
    (E.baseChange K).mul (a ⊗ₜ x) (b ⊗ₜ y) = (a * b) ⊗ₜ E.mul x y := rfl

variable [FiniteDimensional k V] {E} (hB : E.B.Nondegenerate)

include hB in
/-- The extension of a nondegenerate eiconal algebra is nondegenerate. -/
theorem baseChange_nondegenerate : (E.baseChange K).B.Nondegenerate := by
  let b := Module.finBasis k V
  have key : ∀ x, (∀ y, (E.baseChange K).B x y = 0) → x = 0 := by
    intro x hx
    rw [← (Algebra.TensorProduct.basis K b).sum_repr x] at hx ⊢
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := hx (1 ⊗ₜ E.B.dualBasis hB b j)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Algebra.TensorProduct.basis_apply, baseChange_B_tmul,
      LinearMap.BilinForm.apply_dualBasis_right hB E.isSymm] at h
    simp only [mul_one, smul_eq_mul, apply_ite (algebraMap k K), map_one, map_zero, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h, zero_smul]
  exact ⟨key, fun y hy => key y fun x => by rw [(E.baseChange K).symm]; exact hy x⟩

omit [CharZero k] [FiniteDimensional k V] in
theorem finrank_baseChange : finrank K (K ⊗[k] V) = finrank k V := Module.finrank_baseChange

/-- The metric trace vector of the extension is `1 ⊗ ρ`. -/
theorem baseChange_rho :
    (E.baseChange K).rho (baseChange_nondegenerate K hB) = 1 ⊗ₜ E.rho hB := by
  refine MetricAlgebra.eq_of_form (baseChange_nondegenerate K hB) fun x => ?_
  rw [MetricAlgebra.form_rho]
  induction x with
  | add x y hx hy => rw [MetricAlgebra.L, map_add, map_add, map_add, ← hx, ← hy]
  | tmul a x =>
    have h : (E.baseChange K).L (a ⊗ₜ x) = a • (E.L x).baseChange K := by
      ext y
      simp [smul_tmul']
    rw [h, map_smul, LinearMap.trace_baseChange, baseChange_B_tmul, MetricAlgebra.form_rho,
      smul_eq_mul, one_mul, mul_comm]

theorem baseChange_rho_eq_zero (h : E.rho hB = 0) :
    (E.baseChange K).rho (baseChange_nondegenerate K hB) = 0 := by
  rw [baseChange_rho K hB, h, tmul_zero]

/-! ### The unitization of the extension -/

variable (E)

omit [FiniteDimensional k V] in
/-- `K ⊗ J` is the unitization of `K ⊗ V`, as a vector space over `K`. The map is
`a ⊗ (r e + x) ↦ (r a) e + a ⊗ x`. -/
noncomputable def baseChangeJ : K ⊗[k] E.J ≃ₗ[K] (E.baseChange K).J :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) (J.linProd E)) ≪≫ₗ
    TensorProduct.prodRight k K K k V ≪≫ₗ
    ((TensorProduct.AlgebraTensorModule.rid k K K).prodCongr (LinearEquiv.refl K (K ⊗[k] V))) ≪≫ₗ
    (J.linProd (E.baseChange K)).symm

omit [FiniteDimensional k V] in
lemma baseChangeJ_tmul (a : K) (z : E.J) :
    E.baseChangeJ K (a ⊗ₜ z) = ⟨z.re • a, a ⊗ₜ z.im⟩ := rfl

omit [FiniteDimensional k V] in
/-- The map `baseChangeJ` is an isomorphism of algebras. -/
theorem baseChangeJ_mul (z w : K ⊗[k] E.J) :
    E.baseChangeJ K (z * w) = E.baseChangeJ K z * E.baseChangeJ K w := by
  induction z with
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
  | tmul a z =>
  induction w with
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]
  | tmul b w =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, baseChangeJ_tmul, baseChangeJ_tmul, baseChangeJ_tmul]
    ext
    · simp only [J.mul_re, baseChange_B_tmul, Algebra.smul_def, map_add, map_mul, map_inv₀,
        map_ofNat]
      ring
    · simp only [J.mul_im, baseChange_mul_tmul, tmul_add, tmul_smul, smul_tmul', smul_mul_assoc,
        smul_eq_mul]
      rw [mul_comm b a]

/-- `K ⊗ J` and the unitization of `K ⊗ V` are isomorphic rings. -/
noncomputable def baseChangeRing : K ⊗[k] E.J ≃+* (E.baseChange K).J :=
  { E.baseChangeJ K with
    map_mul' := E.baseChangeJ_mul K }

end EiconalAlgebra
