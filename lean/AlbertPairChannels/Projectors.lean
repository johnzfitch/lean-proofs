/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", Appendix
A and Theorem 4.3: the maps `C` and `β`, the five projectors on `V ⊗ V`, and the moment map.

`V ⊗ V` carries the tensor product of the trace forms and `Der(J)` the form `⟨D, E⟩ = -tr (D E)`.
With `C(x ⊗ y) = Π_V(x × y)` and `β(x ⊗ y) = [L_x, L_y]` the projectors are `Π₁ = δ δᵀ`,
`Π₂₆ = (3/28) C* C`, `Π₅₂ = (1/9) β* β`, `Π₂₇₃ = Π_{Λ²} - Π₅₂` and `Π₃₂₄ = Π_{Sym²} - Π₁ - Π₂₆`.
The two constants `C C* = 28/3` and `β β* = 9` follow from the contractions of Proposition 2.9 and
from `tr (D [L_x, L_y]) = 3 ⟨D x, y⟩`. The paper gets that they are scalars from Schur's lemma;
here they are calculated. The trace of `β β*` gives `dim Der(J) = 52`.
-/
import AlbertPairChannels.Derivations
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Projection

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An orthonormal basis of `V`. -/
noncomputable abbrev bV : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V

/-! ### The trace form of the derivations -/

lemma DerJ.trace_mul_self {D : Module.End ℝ J} (hD : D ∈ DerJ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ J) (E : Module.End ℝ J) :
    LinearMap.trace ℝ J (D ∘ₗ E) = -∑ i, ⟪D (b i), E (b i)⟫ := by
  rw [LinearMap.trace_eq_sum_inner _ b, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by
    rw [LinearMap.comp_apply, real_inner_comm, DerJ.inner_left hD, real_inner_comm]

/-- The invariant form `⟨D, E⟩ = -tr (D E)` of `Der(J)`, as an inner product. -/
@[instance_reducible] noncomputable def derCore : InnerProductSpace.Core ℝ DerJ where
  inner D E := -LinearMap.trace ℝ J (D.1 ∘ₗ E.1)
  conj_inner_symm D E := by rw [LinearMap.trace_comp_comm']; rfl
  re_inner_nonneg D := by
    change 0 ≤ -LinearMap.trace ℝ J (D.1 ∘ₗ D.1)
    rw [DerJ.trace_mul_self D.2 (stdOrthonormalBasis ℝ J), neg_neg]
    exact sum_nonneg fun i _ => real_inner_self_nonneg
  add_left D E F := by
    change -LinearMap.trace ℝ J ((D.1 + E.1) ∘ₗ F.1) = _
    rw [LinearMap.add_comp, map_add, neg_add]
  smul_left D E r := by
    change -LinearMap.trace ℝ J ((r • D.1) ∘ₗ E.1) = r * _
    rw [LinearMap.smul_comp, map_smul, smul_eq_mul, mul_neg]
  definite D h := by
    change -LinearMap.trace ℝ J (D.1 ∘ₗ D.1) = 0 at h
    rw [DerJ.trace_mul_self D.2 (stdOrthonormalBasis ℝ J), neg_neg,
      sum_eq_zero_iff_of_nonneg fun i _ => real_inner_self_nonneg] at h
    exact Subtype.ext ((stdOrthonormalBasis ℝ J).toBasis.ext fun i => by
      rw [OrthonormalBasis.coe_toBasis]
      exact inner_self_eq_zero.1 (h i (mem_univ i)))

noncomputable instance : NormedAddCommGroup DerJ := derCore.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ DerJ := InnerProductSpace.ofCore derCore.toCore

/-- `⟨D, E⟩ = -tr (D E)`. -/
lemma inner_der (D E : DerJ) : ⟪D, E⟫ = -LinearMap.trace ℝ J (D.1 ∘ₗ E.1) := rfl

instance : FiniteDimensional ℝ DerJ :=
  inferInstanceAs (FiniteDimensional ℝ DerJ.toSubmodule)

/-- A derivation maps `V` to `V`. -/
noncomputable def derV (D : DerJ) : V →ₗ[ℝ] V :=
  (D.1 ∘ₗ V.subtype).codRestrict V fun x => DerJ.apply_mem_V D.2 x

@[simp] lemma coe_derV (D : DerJ) (x : V) : (derV D x : J) = D.1 x := rfl

/-- The form of `Der(J)` as a sum over a basis of `V`. -/
lemma inner_der_sum (D E : DerJ) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    ⟪D, E⟫ = ∑ i, ⟪derV D (b i), derV E (b i)⟫ := by
  rw [inner_der, trace_J _ b, LinearMap.comp_apply, DerJ.map_one E.2, map_zero, inner_zero_right,
    zero_div, zero_add, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by
    rw [LinearMap.comp_apply, real_inner_comm, DerJ.inner_left D.2, neg_neg, real_inner_comm]; rfl

/-! ### The maps `C`, `β` and `δ` -/

/-- The cross product `C : V ⊗ V → V`, `x ⊗ y ↦ Π_V(x × y)`. -/
noncomputable def crossT : V ⊗[ℝ] V →ₗ[ℝ] V :=
  TensorProduct.lift ((crossL.compl₁₂ V.subtype V.subtype).compr₂ pi0)

@[simp] lemma crossT_tmul (x y : V) : crossT (x ⊗ₜ y) = pi0 (cross (x : J) y) := rfl

/-- `C(x ⊗ y) = 2 x * y`. -/
lemma crossT_eq (x y : V) : crossT (x ⊗ₜ y) = (2 : ℝ) • vm x y := by
  rw [crossT_tmul, cross_eq, tr_coe, tr_coe, map_add, map_sub, map_sub, map_smul, map_smul,
    map_smul, map_smul, pi0_one, vm_eq]
  module

/-- The bracket map `β : V ⊗ V → Der(J)`, `x ⊗ y ↦ [L_x, L_y]`. -/
noncomputable def brT : V ⊗[ℝ] V →ₗ[ℝ] DerJ :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun x y : V => (⟨br (x : J) y, br_mem_DerJ _ _⟩ : DerJ))
    (fun x y z => Subtype.ext (by simp)) (fun r x y => Subtype.ext (by simp))
    (fun x y z => Subtype.ext (by simp)) fun r x y => Subtype.ext (by simp))

@[simp] lemma coe_brT_tmul (x y : V) : (brT (x ⊗ₜ y) : Module.End ℝ J) = br (x : J) y := rfl

/-- `β(x ⊗ y)` as a map of `V`: `z ↦ x * (y * z) - y * (x * z) + (⟨y, z⟩ x - ⟨x, z⟩ y) / 3`. -/
lemma derV_brT (x y z : V) : derV (brT (x ⊗ₜ y)) z =
    vm x (vm y z) - vm y (vm x z) + (1 / 3 : ℝ) • (⟪y, z⟫ • x - ⟪x, z⟫ • y) := by
  refine Subtype.ext ?_
  have h1 : ⟪x, vm y z⟫ = ⟪y, vm x z⟫ := by rw [← inner_vm, vm_comm y x, inner_vm]
  rw [coe_derV, coe_brT_tmul, br_apply, coe_mul_coe y z, coe_mul_coe x z, mul_add, mul_add,
    coe_mul_coe, coe_mul_coe, mul_smul_comm, mul_smul_comm, mul_one, mul_one, h1]
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul]
  module

/-- The vector `δ = (1/√26) ∑ b_i ⊗ b_i`. -/
noncomputable def delta : V ⊗[ℝ] V := (1 / √26 : ℝ) • ∑ i, bV i ⊗ₜ[ℝ] bV i

lemma inner_delta_tmul (x y : V) : ⟪delta, x ⊗ₜ[ℝ] y⟫ = ⟪x, y⟫ / √26 := by
  rw [delta, real_inner_smul_left, sum_inner]
  simp only [inner_tmul]
  rw [← bV.sum_inner_mul_inner x y, one_div_mul_eq_div]
  refine congrArg (· / √26) ?_
  exact sum_congr rfl fun i _ => by rw [real_inner_comm x]

lemma sqrt26 : (√26 : ℝ) * √26 = 26 := Real.mul_self_sqrt (by norm_num)
lemma sqrt26_ne : (√26 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'

lemma card_bV : (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ) = 26 := by
  rw [Fintype.card_fin, finrank_V]; norm_num

lemma inner_delta_delta : ⟪delta, delta⟫ = 1 := by
  conv_lhs => arg 3; rw [delta]
  rw [real_inner_smul_right, inner_sum]
  simp only [inner_delta_tmul, real_inner_self_eq_norm_sq, bV.norm_eq_one]
  rw [sum_const, card_univ, nsmul_eq_mul, card_bV]
  have := sqrt26
  have := sqrt26_ne
  field_simp
  linarith

/-- A form on `V ⊗ V` determines the map. -/
lemma ext_form {A B : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V}
    (h : ∀ x y z w, ⟪A (x ⊗ₜ y), z ⊗ₜ[ℝ] w⟫ = ⟪B (x ⊗ₜ y), z ⊗ₜ[ℝ] w⟫) : A = B :=
  TensorProduct.ext' fun x y => TensorProduct.ext_iff_inner_right.2 fun z w => h x y z w

/-- The orthonormal basis `b_i ⊗ b_j` of `V ⊗ V`. -/
noncomputable abbrev bVV := bV.tensorProduct bV

lemma bVV_apply (p) : bVV p = bV p.1 ⊗ₜ[ℝ] bV p.2 := by
  rw [bVV, OrthonormalBasis.tensorProduct_apply']

/-- The inner product of `V ⊗ V` in the basis `b_i ⊗ b_j`. -/
lemma inner_VV (θ η : V ⊗[ℝ] V) :
    ⟪θ, η⟫ = ∑ i, ∑ j, ⟪θ, bV i ⊗ₜ[ℝ] bV j⟫ * ⟪η, bV i ⊗ₜ[ℝ] bV j⟫ := by
  rw [← bVV.sum_inner_mul_inner θ η, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [bVV_apply, real_inner_comm η]

/-! ### The constants of `C` and `β` -/

open LinearMap (adjoint)

/-- `C C* = 28/3`. -/
theorem crossT_adjoint : crossT ∘ₗ adjoint crossT = (28 / 3 : ℝ) • LinearMap.id := by
  refine LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_right, inner_VV]
  have h : ∀ i j, ⟪adjoint crossT x, bV i ⊗ₜ[ℝ] bV j⟫ * ⟪adjoint crossT y, bV i ⊗ₜ[ℝ] bV j⟫ =
      4 * (⟪vm x (bV i), bV j⟫ * ⟪bV j, vm y (bV i)⟫) := fun i j => by
    have h' : ∀ z : V, ⟪adjoint crossT z, bV i ⊗ₜ[ℝ] bV j⟫ = 2 * ⟪vm z (bV i), bV j⟫ := fun z => by
      rw [LinearMap.adjoint_inner_left, crossT_eq, real_inner_smul_right, vm_comm z, inner_vm,
        real_inner_comm]
    rw [h', h', real_inner_comm (vm y (bV i))]; ring
  simp only [h, ← mul_sum, OrthonormalBasis.sum_inner_mul_inner]
  have h2 := congrArg (fun z => ⟪z, y⟫) (contraction_two bV x)
  simp only [sum_inner, real_inner_smul_left] at h2
  rw [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left]
  have h3 : ∀ i, ⟪vm x (bV i), vm y (bV i)⟫ = ⟪vm (bV i) (vm x (bV i)), y⟫ := fun i => by
    rw [real_inner_comm, inner_vm, inner_vm, real_inner_comm, vm_comm (bV i) y, inner_vm]
  simp only [h3, h2]; ring

lemma inner_adjoint_brT (D : DerJ) (x y : V) :
    ⟪adjoint brT D, x ⊗ₜ[ℝ] y⟫ = -3 * ⟪derV D x, y⟫ := by
  rw [LinearMap.adjoint_inner_left, inner_der, coe_brT_tmul, trace_der_br D.2]
  change _ = -3 * ⟪D.1 (x : J), (y : J)⟫
  ring

/-- `β β* = 9`. -/
theorem brT_adjoint : brT ∘ₗ adjoint brT = (9 : ℝ) • LinearMap.id := by
  refine LinearMap.ext fun D => ext_inner_right ℝ fun E => ?_
  rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_right, inner_VV]
  have h : ∀ i j, ⟪adjoint brT D, bV i ⊗ₜ[ℝ] bV j⟫ * ⟪adjoint brT E, bV i ⊗ₜ[ℝ] bV j⟫ =
      9 * (⟪derV D (bV i), bV j⟫ * ⟪bV j, derV E (bV i)⟫) := fun i j => by
    rw [inner_adjoint_brT, inner_adjoint_brT, real_inner_comm (derV E (bV i))]; ring
  simp only [h, ← mul_sum, OrthonormalBasis.sum_inner_mul_inner]
  rw [← inner_der_sum, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left]

/-- Every derivation of `J` is a combination of brackets `[L_x, L_y]` with `x, y ∈ V`. -/
theorem range_brT : LinearMap.range brT = ⊤ := by
  refine LinearMap.range_eq_top.2 fun D => ⟨(1 / 9 : ℝ) • adjoint brT D, ?_⟩
  have h := LinearMap.congr_fun brT_adjoint D
  rw [LinearMap.comp_apply] at h
  rw [map_smul, h, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]; norm_num

/-- `C` is surjective. -/
theorem range_crossT : LinearMap.range crossT = ⊤ := by
  refine LinearMap.range_eq_top.2 fun x => ⟨(3 / 28 : ℝ) • adjoint crossT x, ?_⟩
  have h := LinearMap.congr_fun crossT_adjoint x
  rw [LinearMap.comp_apply] at h
  rw [map_smul, h, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]; norm_num

/-- `dim Der(J) = 52`. -/
theorem finrank_DerJ : Module.finrank ℝ DerJ = 52 := by
  -- `9 dim Der(J) = tr (β* β) = ∑ |[L_i, L_j]|²`
  have h1 : LinearMap.trace ℝ _ (adjoint brT ∘ₗ brT) = 9 * (Module.finrank ℝ DerJ : ℝ) := by
    rw [LinearMap.trace_comp_comm', brT_adjoint, map_smul, LinearMap.trace_id, smul_eq_mul]
  have h2 : LinearMap.trace ℝ _ (adjoint brT ∘ₗ brT) = 468 := by
    rw [LinearMap.trace_eq_sum_inner _ bVV, Fintype.sum_prod_type]
    have h : ∀ i j, ⟪bVV (i, j), (adjoint brT ∘ₗ brT) (bVV (i, j))⟫ =
        3 * ⟪vm (bV i) (bV i), vm (bV j) (bV j)⟫ - 3 * ⟪vm (bV i) (bV j), vm (bV i) (bV j)⟫ +
          (⟪bV i, bV i⟫ * ⟪bV j, bV j⟫ - ⟪bV i, bV j⟫ * ⟪bV j, bV i⟫) := fun i j => by
      rw [bVV_apply, LinearMap.comp_apply, real_inner_comm, inner_adjoint_brT, derV_brT,
        inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, inner_vm, vm_comm (bV j) (bV i),
        inner_vm (bV j) (vm (bV i) (bV i)), real_inner_comm (bV i) (bV j)]
      ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← inner_sum, ← sum_inner,
      OrthonormalBasis.sum_inner_mul_inner, contraction_one, inner_zero_left]
    have h3 : ∀ i, ∑ j, ⟪vm (bV i) (bV j), vm (bV i) (bV j)⟫ = 7 / 3 := fun i => by
      have h2 := congrArg (fun z => ⟪z, bV i⟫) (contraction_two bV (bV i))
      simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, bV.norm_eq_one] at h2
      rw [one_pow, mul_one] at h2
      rw [← h2]
      exact sum_congr rfl fun j _ => by rw [inner_vm (bV j), vm_comm (bV j) (bV i)]
    have h4 : ∀ i, ⟪bV i, bV i⟫ = 1 := fun i => by
      rw [real_inner_self_eq_norm_sq, bV.norm_eq_one, one_pow]
    simp only [h3, h4, sum_const, card_univ, nsmul_eq_mul, card_bV]
    norm_num
  rw [h1] at h2
  have h3 : (Module.finrank ℝ DerJ : ℝ) = 52 := by linarith
  exact_mod_cast h3

/-! ### The moment map -/

/-- The moment map `μ`, defined by `⟨μ(u ⊗ v), D⟩ = ⟨D u, v⟩`. -/
noncomputable def moment : V ⊗[ℝ] V →ₗ[ℝ] DerJ :=
  adjoint (-(1 / 3 : ℝ) • adjoint brT)

/-- The defining property of the moment map. -/
theorem inner_moment (u v : V) (D : DerJ) :
    ⟪moment (u ⊗ₜ v), D⟫ = ⟪D.1 (u : J), (v : J)⟫ := by
  rw [moment, LinearMap.adjoint_inner_left, LinearMap.smul_apply, real_inner_smul_right,
    real_inner_comm, inner_adjoint_brT]
  change -(1 / 3) * (-3 * ⟪D.1 (u : J), (v : J)⟫) = _
  ring

/-- The moment map is the only linear map with this property. -/
theorem moment_unique (m : V ⊗[ℝ] V →ₗ[ℝ] DerJ)
    (h : ∀ (u v : V) (D : DerJ), ⟪m (u ⊗ₜ v), D⟫ = ⟪D.1 (u : J), (v : J)⟫) : m = moment :=
  TensorProduct.ext' fun u v => ext_inner_right ℝ fun D => by rw [h, inner_moment]

/-- **Theorem 4.3**: `μ = -β / 3`. -/
theorem moment_eq : moment = -(1 / 3 : ℝ) • brT := by
  rw [moment, map_smulₛₗ, LinearMap.adjoint_adjoint]; rfl

/-- **Theorem 4.3**: `μ μ* = 1`. -/
theorem moment_adjoint : moment ∘ₗ adjoint moment = LinearMap.id := by
  rw [moment_eq, map_smulₛₗ, LinearMap.comp_smul, LinearMap.smul_comp, brT_adjoint, conj_trivial,
    smul_smul, smul_smul]
  norm_num

/-- **Theorem 4.3**: `ker μ = ker β`. -/
theorem ker_moment : LinearMap.ker moment = LinearMap.ker brT := by
  rw [moment_eq, LinearMap.ker_smul _ _ (by norm_num)]

/-! ### The five projectors -/

/-- The exchange of the two factors of `V ⊗ V`. -/
noncomputable def swapT : Module.End ℝ (V ⊗[ℝ] V) := (TensorProduct.comm ℝ V V).toLinearMap

@[simp] lemma swapT_tmul (x y : V) : swapT (x ⊗ₜ y) = y ⊗ₜ x := rfl

/-- `Π₁ = δ δᵀ`. -/
noncomputable def Pi1 : Module.End ℝ (V ⊗[ℝ] V) :=
  LinearMap.toSpanSingleton ℝ _ delta ∘ₗ (innerₛₗ ℝ delta)

/-- `Π₂₆ = (3/28) C* C`. -/
noncomputable def Pi26 : Module.End ℝ (V ⊗[ℝ] V) := (3 / 28 : ℝ) • (adjoint crossT ∘ₗ crossT)

/-- `Π₅₂ = (1/9) β* β`. -/
noncomputable def Pi52 : Module.End ℝ (V ⊗[ℝ] V) := (1 / 9 : ℝ) • (adjoint brT ∘ₗ brT)

/-- The symmetrizer. -/
noncomputable def PiSym : Module.End ℝ (V ⊗[ℝ] V) := (1 / 2 : ℝ) • (1 + swapT)

/-- The antisymmetrizer. -/
noncomputable def PiAlt : Module.End ℝ (V ⊗[ℝ] V) := (1 / 2 : ℝ) • (1 - swapT)

/-- `Π₂₇₃ = Π_{Λ²} - Π₅₂`. -/
noncomputable def Pi273 : Module.End ℝ (V ⊗[ℝ] V) := PiAlt - Pi52

/-- `Π₃₂₄ = Π_{Sym²} - Π₁ - Π₂₆`. -/
noncomputable def Pi324 : Module.End ℝ (V ⊗[ℝ] V) := PiSym - Pi1 - Pi26

/-- The five projectors, in the order `1, 26, 52, 273, 324`. -/
noncomputable def Pr : Fin 5 → Module.End ℝ (V ⊗[ℝ] V) := ![Pi1, Pi26, Pi52, Pi273, Pi324]

lemma Pi1_apply (θ : V ⊗[ℝ] V) : Pi1 θ = ⟪delta, θ⟫ • delta := rfl

lemma inner_swapT (θ η : V ⊗[ℝ] V) : ⟪swapT θ, η⟫ = ⟪θ, swapT η⟫ := by
  have h : ∀ x y z w : V, ⟪swapT (x ⊗ₜ[ℝ] y), z ⊗ₜ[ℝ] w⟫ = ⟪x ⊗ₜ[ℝ] y, swapT (z ⊗ₜ[ℝ] w)⟫ :=
    fun x y z w => by
      rw [swapT_tmul, swapT_tmul, inner_tmul, inner_tmul, mul_comm]
  have h2 : adjoint swapT = swapT := by
    refine ext_form fun x y z w => ?_
    rw [LinearMap.adjoint_inner_left, h]
  rw [← LinearMap.adjoint_inner_right, h2]

lemma adjoint_swapT : adjoint swapT = swapT :=
  LinearMap.ext fun θ => ext_inner_right ℝ fun η => by
    rw [LinearMap.adjoint_inner_left, inner_swapT]

lemma swapT_mul_self : swapT * swapT = 1 := TensorProduct.ext' fun _ _ => rfl

lemma crossT_swap : crossT ∘ₗ swapT = crossT := TensorProduct.ext' fun x y => by
  rw [LinearMap.comp_apply, swapT_tmul, crossT_eq, crossT_eq, vm_comm]

lemma brT_swap : brT ∘ₗ swapT = -brT := TensorProduct.ext' fun x y => Subtype.ext (by
  rw [LinearMap.comp_apply, swapT_tmul, LinearMap.neg_apply]
  exact br_swap _ _)

lemma swap_crossT : swapT ∘ₗ adjoint crossT = adjoint crossT := by
  conv_rhs => rw [← crossT_swap]
  rw [LinearMap.adjoint_comp, adjoint_swapT]

lemma swap_brT : swapT ∘ₗ adjoint brT = -adjoint brT := by
  have := congrArg (fun f => adjoint f) brT_swap
  simp only [LinearMap.adjoint_comp, adjoint_swapT, map_neg] at this
  exact this

lemma swapT_delta : swapT delta = delta := by
  rw [delta, map_smul, map_sum]; rfl

lemma crossT_delta : crossT delta = 0 := by
  rw [delta, map_smul, map_sum]
  simp only [crossT_eq]
  rw [← smul_sum, contraction_one, smul_zero, smul_zero]

lemma eq_zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module ℝ M] {x : M} (h : x = -x) : x = 0 := by
  have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel x
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

lemma brT_delta : brT delta = 0 := by
  refine eq_zero_of_eq_neg ?_
  conv_lhs => rw [← swapT_delta]
  exact LinearMap.congr_fun brT_swap delta

lemma crossT_brT : crossT ∘ₗ adjoint brT = 0 := by
  refine eq_zero_of_eq_neg ?_
  conv_lhs => rw [← crossT_swap, LinearMap.comp_assoc, swap_brT, LinearMap.comp_neg]

lemma brT_crossT : brT ∘ₗ adjoint crossT = 0 := by
  refine eq_zero_of_eq_neg ?_
  conv_lhs => rw [← swap_crossT, ← LinearMap.comp_assoc, brT_swap, LinearMap.neg_comp]

lemma p11 : Pi1 * Pi1 = Pi1 := LinearMap.ext fun θ => by
  rw [Module.End.mul_apply, Pi1_apply, Pi1_apply, inner_smul_right, inner_delta_delta, mul_one]

lemma p22 : Pi26 * Pi26 = Pi26 := by
  have h : (adjoint crossT ∘ₗ crossT) ∘ₗ (adjoint crossT ∘ₗ crossT) =
      (28 / 3 : ℝ) • (adjoint crossT ∘ₗ crossT) := by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc crossT, crossT_adjoint, LinearMap.smul_comp,
      LinearMap.id_comp, LinearMap.comp_smul]
  rw [Pi26, smul_mul_smul_comm, Module.End.mul_eq_comp, h, smul_smul]; norm_num

lemma p33 : Pi52 * Pi52 = Pi52 := by
  have h : (adjoint brT ∘ₗ brT) ∘ₗ (adjoint brT ∘ₗ brT) = (9 : ℝ) • (adjoint brT ∘ₗ brT) := by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc brT, brT_adjoint, LinearMap.smul_comp,
      LinearMap.id_comp, LinearMap.comp_smul]
  rw [Pi52, smul_mul_smul_comm, Module.End.mul_eq_comp, h, smul_smul]; norm_num

lemma p12 : Pi1 * Pi26 = 0 := LinearMap.ext fun θ => by
  rw [Module.End.mul_apply, Pi1_apply, Pi26, LinearMap.smul_apply, inner_smul_right,
    LinearMap.comp_apply, LinearMap.adjoint_inner_right, crossT_delta, inner_zero_left, mul_zero,
    zero_smul]; rfl

lemma p21 : Pi26 * Pi1 = 0 := LinearMap.ext fun θ => by
  rw [Module.End.mul_apply, Pi1_apply, map_smul, Pi26, LinearMap.smul_apply, LinearMap.comp_apply,
    crossT_delta, map_zero, smul_zero, smul_zero]; rfl

lemma p13 : Pi1 * Pi52 = 0 := LinearMap.ext fun θ => by
  rw [Module.End.mul_apply, Pi1_apply, Pi52, LinearMap.smul_apply, inner_smul_right,
    LinearMap.comp_apply, LinearMap.adjoint_inner_right, brT_delta, inner_zero_left, mul_zero,
    zero_smul]; rfl

lemma p31 : Pi52 * Pi1 = 0 := LinearMap.ext fun θ => by
  rw [Module.End.mul_apply, Pi1_apply, map_smul, Pi52, LinearMap.smul_apply, LinearMap.comp_apply,
    brT_delta, map_zero, smul_zero, smul_zero]; rfl

lemma p23 : Pi26 * Pi52 = 0 := by
  rw [Pi26, Pi52, smul_mul_smul_comm, Module.End.mul_eq_comp, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc brT, crossT_brT, LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]

lemma p32 : Pi52 * Pi26 = 0 := by
  rw [Pi26, Pi52, smul_mul_smul_comm, Module.End.mul_eq_comp, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc crossT, brT_crossT, LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]

lemma s1 : swapT * Pi1 = Pi1 := LinearMap.ext fun θ => by
  rw [Module.End.mul_apply, Pi1_apply, map_smul, swapT_delta]

lemma s1' : Pi1 * swapT = Pi1 := LinearMap.ext fun θ => by
  rw [Module.End.mul_apply, Pi1_apply, ← inner_swapT, swapT_delta, Pi1_apply]

lemma s2 : swapT * Pi26 = Pi26 := by
  rw [Pi26, mul_smul_comm, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, swap_crossT]

lemma s2' : Pi26 * swapT = Pi26 := by
  rw [Pi26, smul_mul_assoc, Module.End.mul_eq_comp, LinearMap.comp_assoc, crossT_swap]

lemma s3 : swapT * Pi52 = -Pi52 := by
  rw [Pi52, mul_smul_comm, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, swap_brT,
    LinearMap.neg_comp, smul_neg]

lemma s3' : Pi52 * swapT = -Pi52 := by
  rw [Pi52, smul_mul_assoc, Module.End.mul_eq_comp, LinearMap.comp_assoc, brT_swap,
    LinearMap.comp_neg, smul_neg]

/-- The five projectors are orthogonal idempotents. -/
theorem Pr_mul (i j : Fin 5) : Pr i * Pr j = if i = j then Pr i else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [Pr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi273, Pi324, PiAlt, PiSym, mul_sub,
      sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, p11, p22, p33,
      p12, p21, p13, p31, p23, p32, s1, s1', s2, s2', s3, s3', swapT_mul_self, reduceIte,
      Fin.reduceEq] <;> module

/-- The sum of the five projectors is the identity. -/
theorem Pr_sum : ∑ i, Pr i = 1 := by
  simp only [Fin.sum_univ_five, Pr, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi273, Pi324, PiAlt, PiSym]
  module

/-- The five projectors are self-adjoint. -/
theorem Pr_symm (i : Fin 5) (θ η : V ⊗[ℝ] V) : ⟪Pr i θ, η⟫ = ⟪θ, Pr i η⟫ := by
  have h1 : ∀ θ η, ⟪Pi1 θ, η⟫ = ⟪θ, Pi1 η⟫ := fun θ η => by
    rw [Pi1_apply, Pi1_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm θ]; ring
  have h2 : ∀ θ η, ⟪Pi26 θ, η⟫ = ⟪θ, Pi26 η⟫ := fun θ η => by
    rw [Pi26, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  have h3 : ∀ θ η, ⟪Pi52 θ, η⟫ = ⟪θ, Pi52 η⟫ := fun θ η => by
    rw [Pi52, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  fin_cases i
  · exact h1 θ η
  · exact h2 θ η
  · exact h3 θ η
  · change ⟪((1 / 2 : ℝ) • (θ - swapT θ)) - Pi52 θ, η⟫ = ⟪θ, ((1 / 2 : ℝ) • (η - swapT η)) - Pi52 η⟫
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_sub_right, inner_swapT, h3]
  · change ⟪((1 / 2 : ℝ) • (θ + swapT θ)) - Pi1 θ - Pi26 θ, η⟫ =
      ⟪θ, ((1 / 2 : ℝ) • (η + swapT η)) - Pi1 η - Pi26 η⟫
    rw [inner_sub_left, inner_sub_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, inner_add_right, inner_swapT, h1, h2]

/-- The dimensions `1, 26, 52, 273, 324`. -/
def rk : Fin 5 → ℕ := ![1, 26, 52, 273, 324]

/-- The traces of the five projectors are `1, 26, 52, 273, 324`. -/
theorem trace_Pr (i : Fin 5) : LinearMap.trace ℝ _ (Pr i) = rk i := by
  have h1 : LinearMap.trace ℝ _ Pi1 = 1 := by
    rw [Pi1, LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _
      (OrthonormalBasis.singleton (Fin 1) ℝ), Fintype.sum_unique, OrthonormalBasis.singleton_apply,
      LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul]
    change ⟪(1 : ℝ), ⟪delta, delta⟫⟫ = 1
    rw [inner_delta_delta]; simp
  have h2 : LinearMap.trace ℝ _ Pi26 = 26 := by
    rw [Pi26, map_smul, LinearMap.trace_comp_comm', crossT_adjoint, map_smul, LinearMap.trace_id,
      finrank_V]; norm_num
  have h3 : LinearMap.trace ℝ _ Pi52 = 52 := by
    rw [Pi52, map_smul, LinearMap.trace_comp_comm', brT_adjoint, map_smul, LinearMap.trace_id,
      finrank_DerJ]; norm_num
  have h4 : LinearMap.trace ℝ _ swapT = 26 := by
    rw [LinearMap.trace_eq_sum_inner _ bVV, Fintype.sum_prod_type]
    have h : ∀ i j, ⟪bVV (i, j), swapT (bVV (i, j))⟫ = ⟪bV i, bV j⟫ * ⟪bV j, bV i⟫ := fun i j => by
      rw [bVV_apply, swapT_tmul, inner_tmul]
    have h' : ∀ i, ⟪bV i, bV i⟫ = 1 := fun i => by
      rw [real_inner_self_eq_norm_sq, bV.norm_eq_one, one_pow]
    simp only [h, OrthonormalBasis.sum_inner_mul_inner, h', sum_const, card_univ, nsmul_eq_mul,
      card_bV]
    norm_num
  have h5 : LinearMap.trace ℝ _ (1 : Module.End ℝ (V ⊗[ℝ] V)) = 676 := by
    rw [LinearMap.trace_one, Module.finrank_tensorProduct, finrank_V]; norm_num
  fin_cases i
  · exact h1.trans (by norm_num [rk])
  · exact h2.trans (by norm_num [rk])
  · exact h3.trans (by norm_num [rk])
  · change LinearMap.trace ℝ _ ((1 / 2 : ℝ) • (1 - swapT) - Pi52) = _
    rw [map_sub, map_smul, map_sub, h3, h4, h5]; norm_num [rk]
  · change LinearMap.trace ℝ _ ((1 / 2 : ℝ) • (1 + swapT) - Pi1 - Pi26) = _
    rw [map_sub, map_sub, map_smul, map_add, h1, h2, h4, h5]; norm_num [rk]

/-- The dimensions of the images of the five projectors are `1, 26, 52, 273, 324`. -/
theorem finrank_Pr (i : Fin 5) : Module.finrank ℝ (LinearMap.range (Pr i)) = rk i := by
  have h : LinearMap.IsProj (LinearMap.range (Pr i)) (Pr i) := by
    refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    have := LinearMap.congr_fun (Pr_mul i i) x
    rwa [ite_eq_left rfl] at this
  have h2 := h.trace
  rw [trace_Pr] at h2
  exact_mod_cast h2.symm

end AlbertPairChannels
