/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", Remark
2.5 and items (1) to (4) of Proposition 2.9: the traceless module `V = ker tr` with the product `x
* y = π₀(x ∘ y)`, the form `q(x, y) = ⟨x, y⟩` and the cubic form `d(x, y, z)`.

`V` with this product and `q` is an eiconal algebra in the sense of the library `EiconalAlgebra`:
`x * (x * x) = q(x, x) x / 6`. This follows from the Cayley-Hamilton relation.
-/
import AlbertPairChannels.Frames
import EiconalAlgebra.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-- The traceless module `V`, the kernel of the trace. -/
noncomputable def V : Submodule ℝ J := LinearMap.ker tr

lemma mem_V {x : J} : x ∈ V ↔ tr x = 0 := LinearMap.mem_ker

lemma tr_coe (x : V) : tr (x : J) = 0 := x.2

/-- The projection `π₀(z) = z - (tr z / 3) e` of `J` to `V`. -/
noncomputable def pi0 : J →ₗ[ℝ] V where
  toFun z := ⟨z - (tr z / 3) • (1 : J), by
    rw [mem_V, map_sub, map_smul, tr_one, smul_eq_mul]; ring⟩
  map_add' x y := Subtype.ext (by
    change x + y - (tr (x + y) / 3) • (1 : J) =
      x - (tr x / 3) • (1 : J) + (y - (tr y / 3) • (1 : J))
    rw [map_add]; module)
  map_smul' r x := Subtype.ext (by
    change r • x - (tr (r • x) / 3) • (1 : J) = r • (x - (tr x / 3) • (1 : J))
    rw [map_smul, smul_eq_mul]; module)

lemma coe_pi0 (z : J) : (pi0 z : J) = z - (tr z / 3) • (1 : J) := rfl

@[simp] lemma pi0_coe (x : V) : pi0 (x : J) = x := Subtype.ext (by
  rw [coe_pi0, tr_coe]; simp)

@[simp] lemma pi0_one : pi0 1 = 0 := Subtype.ext (by
  rw [coe_pi0, tr_one]; norm_num)

lemma inner_one_coe (x : V) : inner ℝ (1 : J) (x : J) = 0 := by rw [inner_one_left, tr_coe]

lemma inner_pi0_left (z : J) (x : V) : inner ℝ (pi0 z) x = inner ℝ z (x : J) := by
  rw [Submodule.coe_inner, coe_pi0, inner_sub_left, real_inner_smul_left, inner_one_coe]; ring

lemma inner_pi0_right (x : V) (z : J) : inner ℝ x (pi0 z) = inner ℝ (x : J) z := by
  rw [real_inner_comm, inner_pi0_left, real_inner_comm]

/-- The product `x * y = π₀(x ∘ y)` of `V`. -/
noncomputable def vm : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun x y => pi0 ((x : J) * (y : J)))
    (fun x y z => by rw [Submodule.coe_add, add_mul, map_add])
    (fun r x y => by rw [Submodule.coe_smul, smul_mul_assoc, map_smul])
    (fun x y z => by rw [Submodule.coe_add, mul_add, map_add])
    (fun r x y => by rw [Submodule.coe_smul, mul_smul_comm, map_smul])

lemma vm_eq (x y : V) : vm x y = pi0 ((x : J) * (y : J)) := rfl

lemma coe_vm (x y : V) :
    (vm x y : J) = (x : J) * (y : J) - (inner ℝ x y / 3) • (1 : J) := rfl

lemma vm_comm (x y : V) : vm x y = vm y x := by rw [vm_eq, vm_eq, mul_comm]

lemma inner_vm_left (x y z : V) : inner ℝ (vm x y) z = inner ℝ ((x : J) * (y : J)) (z : J) :=
  inner_pi0_left _ _

/-- Multiplication by an element of `V` is self-adjoint for `q`. -/
lemma inner_vm (x y z : V) : inner ℝ (vm x y) z = inner ℝ y (vm x z) := by
  rw [inner_vm_left, inner_mul_left, vm_eq, inner_pi0_right]

/-! ### Automorphisms on `V` -/

/-- An automorphism maps `V` to `V`. -/
noncomputable def F4.onV (g : F4) : V ≃ₗᵢ[ℝ] V where
  toFun x := ⟨g x, by rw [mem_V, F4.tr_map, tr_coe]⟩
  invFun x := ⟨g⁻¹ x, by rw [mem_V, F4.tr_map, tr_coe]⟩
  map_add' x y := Subtype.ext (F4.map_add g x y)
  map_smul' r x := Subtype.ext (F4.map_smul g x r)
  left_inv x := Subtype.ext (F4.inv_apply g x)
  right_inv x := Subtype.ext (F4.apply_inv g x)
  norm_map' x := F4.norm_map g x

@[simp] lemma F4.coe_onV (g : F4) (x : V) : (F4.onV g x : J) = g x := rfl

lemma F4.onV_mul (g h : F4) (x : V) : F4.onV (g * h) x = F4.onV g (F4.onV h x) := rfl
@[simp] lemma F4.onV_inv_apply (g : F4) (x : V) : F4.onV g⁻¹ (F4.onV g x) = x :=
  Subtype.ext (F4.inv_apply g x)
@[simp] lemma F4.onV_apply_inv (g : F4) (x : V) : F4.onV g (F4.onV g⁻¹ x) = x :=
  Subtype.ext (F4.apply_inv g x)

lemma F4.pi0_map (g : F4) (z : J) : pi0 (g z) = F4.onV g (pi0 z) := Subtype.ext (by
  rw [coe_pi0, F4.coe_onV, coe_pi0, F4.map_sub, F4.map_smul, F4.map_one, F4.tr_map])

lemma F4.vm_map (g : F4) (x y : V) : vm (F4.onV g x) (F4.onV g y) = F4.onV g (vm x y) := by
  rw [vm_eq, vm_eq, ← F4.pi0_map, F4.map_mul]; rfl

/-- The cubic form `d(x, y, z) = q(x * y, z)`. -/
noncomputable def dV (x y z : V) : ℝ := inner ℝ (vm x y) z

lemma d_comm (x y z : V) : dV x y z = dV y x z := by rw [dV, dV, vm_comm]
lemma d_rotate (x y z : V) : dV x y z = dV y z x := by
  rw [dV, dV, vm_comm, inner_vm, real_inner_comm]

/-- **Proposition 2.9** (1), reconstruction:
`(a e + x) ∘ (b e + y) = (a b + q(x, y) / 3) e + a y + b x + x * y`. -/
theorem reconstruction (a b : ℝ) (x y : V) :
    (a • (1 : J) + x) * (b • (1 : J) + y) =
      (a * b + inner ℝ x y / 3) • (1 : J) + a • (y : J) + b • (x : J) + vm x y := by
  rw [coe_vm]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

lemma sig_coe (x : V) : sig (x : J) = -(inner ℝ x x / 2) := by
  rw [sig, tr_coe, Submodule.coe_inner, inner_eq]; ring

lemma sharp_coe (x : V) : sharp (x : J) = (x : J) * x - (inner ℝ x x / 2) • (1 : J) := by
  rw [sharp_eq, sig_coe, tr_coe]; module

/-- **Proposition 2.9** (2), the radial split: `N(a e + x) = a³ - (a / 2) q(x, x) + N(x)`. -/
theorem radial_split (a : ℝ) (x : V) :
    nrm (a • (1 : J) + x) = a ^ 3 - a / 2 * inner ℝ x x + nrm (x : J) := by
  have h1 : sharp (1 : J) = 1 := by
    rw [sharp_eq, sig, mul_one, tr_one]; module
  rw [nrm_add, sharp_smul, nrm_smul, nrm_one, real_inner_smul_left, real_inner_smul_left, h1,
    inner_one_coe, inner_one_left, tr_sharp, sig_coe]
  ring

/-- **Remark 2.5**: `d = 3 d_N` on `V`. -/
theorem d_eq (x y z : V) : dV x y z = 3 * dN (x : J) y z := by
  rw [dV, inner_vm_left, dN, inner_cross, tr_coe, tr_coe, tr_coe, inner_eq]; ring

/-- **Proposition 2.9** (3), second part: `d(x, x, x) = 3 N(x)`. -/
theorem d_self (x : V) : dV x x x = 3 * nrm (x : J) := by rw [d_eq, dN_self]

/-- **Remark 2.5**, the expansion of the cubic form:
`N(x + y) - N(x) - N(y) = d(x, x, y) + d(x, y, y)`. -/
theorem nrm_add_coe (x y : V) :
    nrm ((x + y : V) : J) - nrm (x : J) - nrm (y : J) = dV x x y + dV x y y := by
  have h : ∀ x y : V, dV x x y = inner ℝ (sharp (x : J)) (y : J) := fun x y => by
    rw [dV, inner_vm_left, sharp_coe, inner_sub_left, real_inner_smul_left, inner_one_coe]; ring
  rw [Submodule.coe_add, nrm_add, d_rotate x y y, h, h, real_inner_comm (x : J) (sharp (y : J))]
  ring

/-- **Proposition 2.9** (4), the eikonal reduction `(x * x) * x = q(x, x) x / 6`. -/
theorem vm_vm_self (x : V) : vm x (vm x x) = (inner ℝ x x / 6 : ℝ) • x := by
  refine Subtype.ext ?_
  have h := cayley_hamilton (x : J)
  rw [tr_coe, sig_coe] at h
  have h1 : inner ℝ x (vm x x) = 3 * nrm (x : J) := by
    rw [real_inner_comm]; exact d_self x
  rw [coe_vm, h1, coe_vm, mul_sub, mul_smul_comm, mul_one, Submodule.coe_smul]
  rw [← sub_eq_zero] at h ⊢
  rw [← h]; module

/-- `V` with the product `x * y` and the form `q` as an eiconal algebra. -/
noncomputable def eic : EiconalAlgebra ℝ V where
  B := LinearMap.mk₂ ℝ (fun x y => inner ℝ x y) inner_add_left
    (fun _ _ _ => real_inner_smul_left _ _ _) inner_add_right
    fun _ _ _ => real_inner_smul_right _ _ _
  mul := vm
  symm x y := real_inner_comm y x
  comm := vm_comm
  assoc_form x y z := by
    change inner ℝ (vm x y) z = inner ℝ x (vm y z)
    rw [vm_comm, inner_vm]
  eiconal x := by
    change vm x (vm x x) = (6⁻¹ * inner ℝ x x : ℝ) • x
    rw [vm_vm_self]; congr 1; ring

@[simp] lemma eic_B (x y : V) : eic.B x y = inner ℝ x y := rfl
@[simp] lemma eic_mul (x y : V) : eic.mul x y = vm x y := rfl

/-- **Proposition 2.9** (4), the polarized form
`(x * y) * z + (y * z) * x + (z * x) * y = (q(x, y) z + q(y, z) x + q(z, x) y) / 6`. -/
theorem eikonal_polarized (x y z : V) :
    vm (vm x y) z + vm (vm y z) x + vm (vm z x) y =
      (1 / 6 : ℝ) • (inner ℝ x y • z + inner ℝ y z • x + inner ℝ z x • y) := by
  have h := eic.polarized z x y
  simp only [eic_mul, eic_B] at h
  rw [vm_comm _ z, vm_comm (vm y z) x, vm_comm (vm z x) y, h, one_div]
  congr 1
  module

/-- **Proposition 2.9** (4), the eikonal reduction `q(x * x, x * x) = q(x, x)² / 6`. -/
theorem inner_vm_vm (x : V) : inner ℝ (vm x x) (vm x x) = inner ℝ x x ^ 2 / 6 := by
  rw [inner_vm, vm_vm_self, real_inner_smul_right]; ring

/-- **Proposition 2.9** (3), first part: the gradient of `N|_V` at `x`, with respect to `q`, is
`x * x`. -/
theorem hasGradientAt_nrm (x : V) :
    HasGradientAt (fun x : V => nrm (x : J)) (vm x x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : (fun x : V => nrm (x : J)) =
      fun x => (1 / 3 : ℝ) * inner ℝ (vm.toContinuousBilinearMap x x) x := funext fun x => by
    have := d_self x
    change _ = (1 / 3 : ℝ) * dV x x x
    rw [this]; ring
  rw [h0]
  have h1 := (vm.toContinuousBilinearMap.hasFDerivAt_of_bilinear (hasFDerivAt_id x)
    (hasFDerivAt_id x)).inner ℝ (hasFDerivAt_id x)
  refine (h1.const_mul (1 / 3 : ℝ)).congr_fderiv ?_
  ext h
  change (1 / 3 : ℝ) * (inner ℝ (vm x x) h + inner ℝ (vm x h + vm h x) x) = inner ℝ (vm x x) h
  rw [vm_comm h x, inner_add_left, inner_vm x h x, real_inner_comm]
  ring

end AlbertPairChannels
