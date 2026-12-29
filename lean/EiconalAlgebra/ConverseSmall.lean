/-
"Eiconal Algebras in Dimension Twenty-Six", the text after Proposition 10.14: in dimensions 1 and 2
the defect identity (D) and `D_c R_* = 0` do not imply (E). The converse for `n ≥ 3` is
`MetricAlgebra.defect_converse` in `EiconalAlgebra.Converse`.

For `n = 1` both conditions are empty, since `so(V,B) = 0`. For `n = 2` the algebra `so(V,B)` is a
line, so (D) is one scalar equation, the trace of (26). The example below has curvature zero.
-/
import EiconalAlgebra.DefectIdentity
import Mathlib.LinearAlgebra.Basis.Prod

namespace EiconalAlgebra

open Module (Basis finrank)
open MetricAlgebra

variable {k : Type*} [Field k]

/-- Two endomorphisms are equal on `so(V,B)` if they agree after the inclusion in `End V`. -/
private lemma end_so_ext {V : Type*} [AddCommGroup V] [Module k V] {A : MetricAlgebra k V}
    {S T : Module.End k A.so} (h : ∀ (X : A.so) (v : V), (S X : Module.End k V) v =
      (T X : Module.End k V) v) : S = T :=
  LinearMap.ext fun X => Subtype.ext (LinearMap.ext (h X))

namespace DimOne

variable (k) in
/-- The zero product on the line, with `B(x,y) = xy`. -/
def alg : MetricAlgebra k k where
  B := LinearMap.mul k k
  mul := 0
  symm x y := by simp only [LinearMap.mul_apply']; ring
  comm _ _ := rfl
  assoc_form _ _ _ := by simp

lemma nondegenerate : (alg k).B.Nondegenerate := by
  have key : ∀ x, (∀ y, (alg k).B x y = 0) → x = 0 := fun x h => by
    simpa [alg] using h 1
  exact ⟨key, fun y h => key y fun x => by rw [(alg k).symm]; exact h x⟩

lemma so_zero [CharZero k] (X : (alg k).so) (v : k) : (X : Module.End k k) v = 0 := by
  have h := (alg k).so_self X 1
  simp only [alg, LinearMap.mul_apply', one_mul] at h
  rw [← mul_one v, ← smul_eq_mul, map_smul, h, smul_zero]

end DimOne

/-- The converse to the defect identity fails for `dim V = 1`: `so(V,B) = 0`, so (D) and
`D_c R_* = 0` hold for every product on the line, for instance for the zero product, and (E) does
not. -/
theorem defect_converse_fails_one [CharZero k] :
    ∃ (A : MetricAlgebra k k) (hA : A.B.Nondegenerate),
      DstarD hA = (((finrank k k : k) + 10) / 2) • (1 : Module.End k A.so) -
        (12 : k) • Rstar hA - (3 / 2 : k) • antiComm (A.L (A.rho hA)) (A.mul_adj (A.rho hA)) ∧
      A.DcSo ∘ₗ Rstar hA = 0 ∧ ¬ ∀ x, A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x := by
  refine ⟨DimOne.alg k, DimOne.nondegenerate, end_so_ext fun X v => ?_, ?_, fun h => ?_⟩
  · rw [DimOne.so_zero, DimOne.so_zero]
  · refine LinearMap.ext fun X => ?_
    have h : Rstar DimOne.nondegenerate X = 0 := Subtype.ext (LinearMap.ext (DimOne.so_zero _))
    rw [LinearMap.comp_apply, h, map_zero, LinearMap.zero_apply]
  · have h1 := h 1
    simp [DimOne.alg] at h1

namespace DimTwo

/-- `B((u,v),(u',v')) = uv' + vu'` on `k²`. -/
def form : LinearMap.BilinForm k (k × k) :=
  LinearMap.mk₂ k (fun x y => x.1 * y.2 + x.2 * y.1)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The product of the cubic form `u³ + 3u²v + ⅓v³`. -/
def prod : (k × k) →ₗ[k] (k × k) →ₗ[k] (k × k) :=
  LinearMap.mk₂ k (fun x y => (x.1 * y.1 + 3⁻¹ * (x.2 * y.2), x.1 * y.1 + x.1 * y.2 + x.2 * y.1))
    (fun x x' y => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun a x y => by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
    (fun x y y' => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun a x y => by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)

variable (k) in
/-- The metric algebra of the cubic form `C(u,v) = ⅓(u³ + 3u²v + ⅓v³)` on the hyperbolic plane. -/
def alg : MetricAlgebra k (k × k) where
  B := form
  mul := prod
  symm x y := by simp only [form, LinearMap.mk₂_apply]; ring
  comm x y := by
    ext <;> simp only [prod, LinearMap.mk₂_apply] <;> ring
  assoc_form x y z := by simp only [form, prod, LinearMap.mk₂_apply]; ring

lemma B_apply (x y : k × k) : (alg k).B x y = x.1 * y.2 + x.2 * y.1 := rfl

lemma mul_apply (x y : k × k) : (alg k).mul x y =
    (x.1 * y.1 + 3⁻¹ * (x.2 * y.2), x.1 * y.1 + x.1 * y.2 + x.2 * y.1) := rfl

lemma nondegenerate : (alg k).B.Nondegenerate := by
  have key : ∀ x, (∀ y, (alg k).B x y = 0) → x = 0 := fun x h => by
    ext
    · simpa [B_apply] using h (0, 1)
    · simpa [B_apply] using h (1, 0)
  exact ⟨key, fun y h => key y fun x => by rw [(alg k).symm]; exact h x⟩

/-- The dual basis of `(1,0), (0,1)` is `(0,1), (1,0)`. -/
lemma dual (i : Fin 2) : (alg k).B.dualBasis nondegenerate (Basis.finTwoProd k) i =
    (![(0, 1), (1, 0)] : Fin 2 → k × k) i := by
  refine MetricAlgebra.eq_of_form nondegenerate fun z => ?_
  refine LinearMap.congr_fun ((Basis.finTwoProd k).ext fun j => ?_) z
  rw [LinearMap.BilinForm.apply_dualBasis_left]
  fin_cases i <;> fin_cases j <;> simp [B_apply]

lemma rho_eq : (alg k).rho nondegenerate = (0, 2) := by
  rw [rho_eq_sum nondegenerate (Basis.finTwoProd k), Fin.sum_univ_two, dual, dual]
  ext
  · simp [mul_apply]
  · simp [mul_apply]; norm_num

variable [CharZero k]

lemma Mop_eq (x : k × k) : (alg k).Mop nondegenerate x =
    (3⁻¹ * (x.1 + 2 * x.2), 2 * x.1 + 3⁻¹ * x.2) := by
  rw [Mop_eq_sum nondegenerate (Basis.finTwoProd k), Fin.sum_univ_two, dual, dual]
  ext
  · simp [mul_apply, L]; ring
  · simp [mul_apply, L]; ring

lemma delta_eq (x y z : k × k) : (alg k).delta x y z = 0 := by
  rw [delta_apply]
  ext
  · simp [mul_apply, B_apply]; ring
  · simp [mul_apply, B_apply]; ring

lemma Rstar_eq : Rstar (E := alg k) nondegenerate = 0 :=
  (Rstar_unique nondegenerate 0 fun x y =>
    (Subtype.ext (LinearMap.ext (delta_eq x y)) : (alg k).deltaSo x y = 0).symm).symm

/-- `so(V,B)` is the line of the maps `(u,v) ↦ (au, -av)`. -/
lemma so_apply (X : (alg k).so) : ∃ a : k, ∀ v, (X : Module.End k (k × k)) v =
    (a * v.1, -a * v.2) := by
  have h1 := (alg k).so_self X (1, 0)
  have h2 := (alg k).so_self X (0, 1)
  have h3 := (alg k).so_skew X (1, 0) (0, 1)
  simp only [B_apply, one_mul, zero_mul, add_zero, zero_add, mul_one, mul_zero] at h1 h2 h3
  refine ⟨((X : Module.End k (k × k)) (1, 0)).1, fun v => ?_⟩
  have h4 : v = v.1 • ((1, 0) : k × k) + v.2 • ((0, 1) : k × k) := by ext <;> simp
  conv_lhs => rw [h4, map_add, map_smul, map_smul]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, h2]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h1, h3]; ring

end DimTwo

/-- The converse to the defect identity fails for `dim V = 2`. On the hyperbolic plane with
`B((u,v),(u',v')) = uv' + vu'` the product of the cubic form `u³ + 3u²v + ⅓v³` has curvature zero,
so `D_c R_* = 0`, and the defect identity (D), one scalar equation here, holds. Axiom (E) fails. -/
theorem defect_converse_fails_two [CharZero k] :
    ∃ (A : MetricAlgebra k (k × k)) (hA : A.B.Nondegenerate),
      DstarD hA = (((finrank k (k × k) : k) + 10) / 2) • (1 : Module.End k A.so) -
        (12 : k) • Rstar hA - (3 / 2 : k) • antiComm (A.L (A.rho hA)) (A.mul_adj (A.rho hA)) ∧
      A.DcSo ∘ₗ Rstar hA = 0 ∧ ¬ ∀ x, A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x := by
  refine ⟨DimTwo.alg k, DimTwo.nondegenerate, ?_, ?_, fun h => ?_⟩
  · rw [DstarD_general, DimTwo.Rstar_eq]
    refine end_so_ext fun X v => ?_
    obtain ⟨a, ha⟩ := DimTwo.so_apply X
    have hn : (finrank k (k × k) : k) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]; norm_num
    rw [hn]
    change (4 : k) • (X : Module.End k (k × k)) v - (12 : k) • (0 : k × k) + (3 : k) •
      ((DimTwo.alg k).Mop DimTwo.nondegenerate ((X : Module.End k (k × k)) v) +
        (X : Module.End k (k × k)) ((DimTwo.alg k).Mop DimTwo.nondegenerate v)) =
      (((2 : k) + 10) / 2) • (X : Module.End k (k × k)) v - (12 : k) • (0 : k × k) - (3 / 2 : k) •
        ((DimTwo.alg k).mul ((DimTwo.alg k).rho DimTwo.nondegenerate)
          ((X : Module.End k (k × k)) v) + (X : Module.End k (k × k))
          ((DimTwo.alg k).mul ((DimTwo.alg k).rho DimTwo.nondegenerate) v))
    rw [DimTwo.rho_eq, DimTwo.Mop_eq, DimTwo.Mop_eq, DimTwo.mul_apply, DimTwo.mul_apply, ha, ha, ha]
    ext
    · simp; ring
    · simp; ring
  · rw [DimTwo.Rstar_eq, LinearMap.comp_zero]
  · have h1 := h (0, 1)
    simp [DimTwo.mul_apply, DimTwo.B_apply] at h1

end EiconalAlgebra
