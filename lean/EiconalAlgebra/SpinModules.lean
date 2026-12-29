/-
"Eiconal Algebras in Dimension Twenty-Six", Section 9, equation (24): the modules `V`, `Sym²V` and
`Λ²V` on the spin branch, `ρ ≠ 0`, for `𝔤 = Der(J) = ker D_c`. There
`𝔤 = {A ∈ so(V, B) : A ρ = 0} = so(W)` with `W = ρ^⊥` (`mem_kerDefect_iff`, `kerDefectEquivSo`).

The file proves, over every field of characteristic zero and for every `n ≥ 6`,

* `V = kρ ⊕ W`,
* `Λ²V = (ρ ∧ W) ⊕ Λ²W`,
* `Sym²V = k ρ² ⊕ k g_W ⊕ ρ·W ⊕ Sym²₀W`, where `g_W` is the tensor of `B|_W` and `Sym²₀W` consists
  of the symmetric tensors in `W ⊗ W` with contraction zero.

The one-dimensional summands are trivial, the others are irreducible. For `n = 26` the dimensions
are `1 + 25`, `25 + 300` and `1 + 1 + 25 + 324`.

The paper reads this off from the representation theory of `so(25)`. The proof here is elementary
and uses the isolation of coefficients in `TensorFrames`.
-/
import EiconalAlgebra.TensorFrames
import EiconalAlgebra.TraceVector
import Mathlib.Algebra.Lie.Semisimple.Basic

namespace EiconalAlgebra

open scoped TensorProduct
open TensorProduct (comm)
open Module (finrank Basis)
open MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TwoTensor

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)

/-! ### The modules -/

/-- `kρ` as a submodule of `V` for `Der(J) = ker D_c`. -/
def rhoLine : LieSubmodule k E.kerDefect V where
  toSubmodule := Submodule.span k {E.rho hB}
  lie_mem {X x} hx := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    change (X : Module.End k V) (a • E.rho hB) ∈ _
    rw [map_smul, kerDefect_rho _ hB X.2, smul_zero]
    exact Submodule.zero_mem _

/-- `W = ρ^⊥` as a submodule of `V` for `Der(J) = ker D_c`. -/
def rhoPerpLie : LieSubmodule k E.kerDefect V where
  toSubmodule := rhoPerp hB
  lie_mem {X x} hx := kerDefect_mapsTo hB X x hx

lemma form_rho_act (X : E.kerDefect) (x : V) : E.B (E.rho hB) ((X : Module.End k V) x) = 0 := by
  have := mem_so.1 X.2.1 (E.rho hB) x
  rw [kerDefect_rho _ hB X.2, map_zero, LinearMap.zero_apply] at this
  exact neg_eq_zero.1 this.symm

/-- `W ⊗ W` as a submodule of `V ⊗ V`. -/
def perpTensors : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := LinearMap.range (TensorProduct.mapIncl (rhoPerp hB) (rhoPerp hB))
  lie_mem {X t} ht := by
    obtain ⟨s, rfl⟩ := ht
    change ⁅X, _⁆ ∈ LinearMap.range _
    rw [lie_eq_act]
    induction s using TensorProduct.inductionOn with
    | tmul x y =>
      refine Submodule.add_mem _ ?_ ?_
      · exact ⟨⟨_, kerDefect_mapsTo hB X x x.2⟩ ⊗ₜ y, rfl⟩
      · exact ⟨x ⊗ₜ ⟨_, kerDefect_mapsTo hB X y y.2⟩, rfl⟩
    | add s t hs ht => rw [map_add, map_add]; exact Submodule.add_mem _ hs ht

/-- `Λ²W`, the antisymmetric tensors in `W ⊗ W`. -/
def altPerp : LieSubmodule k E.kerDefect (V ⊗[k] V) := altSq E.kerDefect ⊓ perpTensors hB

omit [CharZero k] [FiniteDimensional k V] in
/-- The contraction with `B` is invariant under `so(V, B)`. -/
lemma con_act {A : MetricAlgebra k V} {X : Module.End k V} (hX : X ∈ A.so) (t : V ⊗[k] V) :
    con A (act X t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [act_tmul, map_add, con, TensorProduct.lift.tmul, TensorProduct.lift.tmul, mem_so.1 hX,
      neg_add_cancel]
  | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]

/-- `Sym²₀W`, the symmetric tensors in `W ⊗ W` whose contraction with `B` is zero. -/
noncomputable def symPerpZero : LieSubmodule k E.kerDefect (V ⊗[k] V) :=
  symSq E.kerDefect ⊓ perpTensors hB ⊓
    { LinearMap.ker (con E.toMetricAlgebra) with
      lie_mem := fun {X t} _ => by
        change con E.toMetricAlgebra ⁅X, t⁆ = 0
        rw [lie_eq_act]; exact con_act X.2.1 t }

/-- The map `w ↦ ρ ⊗ w + ε w ⊗ ρ`. -/
noncomputable def mixMap (ε : k) : V →ₗ[k] V ⊗[k] V :=
  TensorProduct.mk k V V (E.rho hB) + ε • (TensorProduct.mk k V V).flip (E.rho hB)

omit [CharZero k] in
lemma mixMap_apply (ε : k) (w : V) :
    mixMap hB ε w = E.rho hB ⊗ₜ w + ε • (w ⊗ₜ[k] E.rho hB) := rfl

lemma act_mixMap (ε : k) (X : E.kerDefect) (w : V) :
    act (X : Module.End k V) (mixMap hB ε w) = mixMap hB ε ((X : Module.End k V) w) := by
  rw [mixMap_apply, mixMap_apply, map_add, map_smul, act_tmul, act_tmul, kerDefect_rho _ hB X.2,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]

/-- The tensors `ρ ⊗ w + ε w ⊗ ρ` with `w ∈ W`. This is `ρ·W` in `Sym²V` for `ε = 1`, and `ρ ∧ W` in
`Λ²V` for `ε = -1`. -/
noncomputable def mixed (ε : k) : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := (rhoPerp hB).map (mixMap hB ε)
  lie_mem {X t} ht := by
    obtain ⟨w, hw, rfl⟩ := ht
    refine ⟨(X : Module.End k V) w, kerDefect_mapsTo hB X w hw, ?_⟩
    rw [lie_eq_act, act_mixMap]

/-- `k ρ²`. -/
def rhoSq : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := Submodule.span k {E.rho hB ⊗ₜ[k] E.rho hB}
  lie_mem {X t} ht := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht
    change ⁅X, a • (E.rho hB ⊗ₜ[k] E.rho hB)⁆ ∈ Submodule.span k _
    rw [lie_eq_act, map_smul, act_tmul, kerDefect_rho _ hB X.2, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, smul_zero]
    exact Submodule.zero_mem _

/-- The orthogonal projection `x ↦ x - (B(ρ,x)/B(ρ,ρ)) ρ` onto `W`. -/
noncomputable def toPerp : Module.End k V :=
  LinearMap.id - ((E.B (E.rho hB) (E.rho hB))⁻¹ • E.B (E.rho hB)).smulRight (E.rho hB)

omit [CharZero k] in
lemma toPerp_apply (x : V) : toPerp hB x =
    x - ((E.B (E.rho hB) (E.rho hB))⁻¹ * E.B (E.rho hB) x) • E.rho hB := rfl

omit [CharZero k] in
lemma form_toPerp (x y : V) : E.B (toPerp hB x) y = E.B x (toPerp hB y) := by
  rw [toPerp_apply, toPerp_apply, map_sub, map_sub, map_smul, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, E.symm x (E.rho hB)]
  ring

/-- The tensor `g_W = ∑ e_i ⊗ e^i` of the form `B|_W`; under `V ⊗ V = End V` it is the orthogonal
projection onto `W`, see `perpFormTensor_eq_sum`. -/
noncomputable def perpFormTensor : V ⊗[k] V := (tensorEnd hB).symm (toPerp hB)

lemma act_perpFormTensor (X : E.kerDefect) :
    act (X : Module.End k V) (perpFormTensor hB) = 0 := by
  refine (tensorEnd hB).injective ?_
  rw [tensorEnd_act hB X.2.1, perpFormTensor, LinearEquiv.apply_symm_apply, map_zero]
  refine LinearMap.ext fun x => ?_
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    toPerp_apply, toPerp_apply, map_sub, map_smul, kerDefect_rho _ hB X.2, smul_zero, sub_zero,
    form_rho_act, mul_zero, zero_smul, sub_zero, sub_self]
  rfl

/-- `k g_W`. -/
def perpForm : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := Submodule.span k {perpFormTensor hB}
  lie_mem {X t} ht := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht
    change ⁅X, a • perpFormTensor hB⁆ ∈ Submodule.span k _
    rw [lie_eq_act, map_smul, act_perpFormTensor, smul_zero]
    exact Submodule.zero_mem _

/-! ### Projections -/

section Projections

/-- The coefficient of `ρ` in a vector. -/
noncomputable def rhoCoef : V →ₗ[k] k := (E.B (E.rho hB) (E.rho hB))⁻¹ • E.B (E.rho hB)

/-- `x ⊗ y ↦ λ(x) P y` for the coefficient `λ` of `ρ` and the projection `P` onto `W`. -/
noncomputable def mixPart : V ⊗[k] V →ₗ[k] V :=
  TensorProduct.lift ((LinearMap.lsmul k V).compl₁₂ (rhoCoef hB) (toPerp hB))

/-- `x ⊗ y ↦ λ(x) λ(y)`. -/
noncomputable def rhoPart : V ⊗[k] V →ₗ[k] k :=
  TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (rhoCoef hB) (rhoCoef hB))

/-- `x ⊗ y ↦ P x ⊗ P y`. -/
noncomputable def perpPart : Module.End k (V ⊗[k] V) := TensorProduct.map (toPerp hB) (toPerp hB)

omit [CharZero k] in
lemma mixPart_tmul (x y : V) : mixPart hB (x ⊗ₜ y) = rhoCoef hB x • toPerp hB y := rfl
omit [CharZero k] in
lemma rhoPart_tmul (x y : V) : rhoPart hB (x ⊗ₜ y) = rhoCoef hB x * rhoCoef hB y := rfl
omit [CharZero k] in
lemma perpPart_tmul (x y : V) : perpPart hB (x ⊗ₜ y) = toPerp hB x ⊗ₜ toPerp hB y := rfl

omit [CharZero k] in
lemma eq_toPerp_add (x : V) : x = toPerp hB x + rhoCoef hB x • E.rho hB := by
  rw [toPerp_apply]; exact (sub_add_cancel _ _).symm

omit [CharZero k] in
lemma rhoCoef_of_mem {w : V} (hw : w ∈ rhoPerp hB) : rhoCoef hB w = 0 := by
  change _ * E.B (E.rho hB) w = 0
  rw [(mem_rhoPerp hB).1 hw, mul_zero]

omit [CharZero k] in
lemma toPerp_of_mem {w : V} (hw : w ∈ rhoPerp hB) : toPerp hB w = w := by
  conv_rhs => rw [eq_toPerp_add hB w, rhoCoef_of_mem hB hw, zero_smul, add_zero]

omit [CharZero k] in
/-- The parts of a tensor. -/
lemma eq_parts (t : V ⊗[k] V) : t = perpPart hB t + E.rho hB ⊗ₜ mixPart hB t +
    mixPart hB (comm k V V t) ⊗ₜ E.rho hB + rhoPart hB t • (E.rho hB ⊗ₜ[k] E.rho hB) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.comm_tmul, mixPart_tmul, mixPart_tmul, perpPart_tmul, rhoPart_tmul]
    conv_lhs => rw [eq_toPerp_add hB x, eq_toPerp_add hB y]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    module
  | add s t hs ht =>
    conv_lhs => rw [hs, ht]
    simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, add_smul]
    abel

omit [CharZero k] in
/-- The parts of a tensor with `comm t = ε t`. -/
lemma eq_parts_of_comm {ε : k} {t : V ⊗[k] V} (ht : comm k V V t = ε • t) :
    t = perpPart hB t + mixMap hB ε (mixPart hB t) +
      rhoPart hB t • (E.rho hB ⊗ₜ[k] E.rho hB) := by
  conv_lhs => rw [eq_parts hB t, ht]
  rw [mixMap_apply, map_smul, ← TensorProduct.smul_tmul']
  abel

omit [CharZero k] in
lemma perpPart_comm (t : V ⊗[k] V) :
    comm k V V (perpPart hB t) = perpPart hB (comm k V V t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add s t hs ht => simp only [map_add, hs, ht]

omit [CharZero k] in
lemma rhoPart_comm (t : V ⊗[k] V) : rhoPart hB (comm k V V t) = rhoPart hB t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [TensorProduct.comm_tmul, rhoPart_tmul, rhoPart_tmul, mul_comm]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- On `W ⊗ W` only the part in `W ⊗ W` is present. -/
lemma parts_of_perp {t : V ⊗[k] V} (ht : t ∈ perpTensors hB) :
    perpPart hB t = t ∧ mixPart hB t = 0 ∧ rhoPart hB t = 0 := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.inductionOn with
  | tmul x y =>
    change perpPart hB ((x : V) ⊗ₜ (y : V)) = (x : V) ⊗ₜ (y : V) ∧
      mixPart hB ((x : V) ⊗ₜ (y : V)) = 0 ∧ rhoPart hB ((x : V) ⊗ₜ (y : V)) = 0
    rw [perpPart_tmul, mixPart_tmul, rhoPart_tmul, toPerp_of_mem hB x.2, toPerp_of_mem hB y.2,
      rhoCoef_of_mem hB x.2, zero_smul, zero_mul]
    exact ⟨rfl, rfl, rfl⟩
  | add s t hs ht =>
    rw [map_add, map_add, map_add, map_add, hs.1, ht.1, hs.2.1, ht.2.1, hs.2.2, ht.2.2, add_zero,
      add_zero]
    exact ⟨rfl, rfl, rfl⟩

variable (h0 : E.B (E.rho hB) (E.rho hB) ≠ 0)

include h0

omit [CharZero k] in
lemma rhoCoef_rho : rhoCoef hB (E.rho hB) = 1 := inv_mul_cancel₀ h0

omit [CharZero k] in
lemma toPerp_rho : toPerp hB (E.rho hB) = 0 := by
  rw [toPerp_apply, inv_mul_cancel₀ h0, one_smul, sub_self]

omit [CharZero k] in
lemma toPerp_mem (x : V) : toPerp hB x ∈ rhoPerp hB := by
  refine (mem_rhoPerp hB).2 ?_
  rw [E.symm, form_toPerp, toPerp_rho hB h0, map_zero]

omit [CharZero k] in
lemma mixPart_mem (t : V ⊗[k] V) : mixPart hB t ∈ rhoPerp hB := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact Submodule.smul_mem _ _ (toPerp_mem hB h0 y)
  | add s t hs ht => rw [map_add]; exact Submodule.add_mem _ hs ht

lemma perpPart_mem (t : V ⊗[k] V) : perpPart hB t ∈ perpTensors hB := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact ⟨⟨_, toPerp_mem hB h0 x⟩ ⊗ₜ ⟨_, toPerp_mem hB h0 y⟩, rfl⟩
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

omit [CharZero k] in
/-- The parts of `ρ ⊗ w + ε w ⊗ ρ`. -/
lemma parts_mixMap (ε : k) {w : V} (hw : w ∈ rhoPerp hB) : perpPart hB (mixMap hB ε w) = 0 ∧
    mixPart hB (mixMap hB ε w) = w ∧ rhoPart hB (mixMap hB ε w) = 0 := by
  rw [mixMap_apply]
  simp only [map_add, map_smul, perpPart_tmul, mixPart_tmul, rhoPart_tmul, toPerp_rho hB h0,
    toPerp_of_mem hB hw, rhoCoef_rho hB h0, rhoCoef_of_mem hB hw, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, smul_zero, add_zero, one_smul, mul_zero, zero_mul, and_self]

omit [CharZero k] in
/-- The parts of `ρ ⊗ ρ`. -/
lemma parts_rho : perpPart hB (E.rho hB ⊗ₜ E.rho hB) = 0 ∧
    mixPart hB (E.rho hB ⊗ₜ E.rho hB) = 0 ∧ rhoPart hB (E.rho hB ⊗ₜ E.rho hB) = 1 := by
  rw [perpPart_tmul, mixPart_tmul, rhoPart_tmul, toPerp_rho hB h0, rhoCoef_rho hB h0,
    TensorProduct.zero_tmul, smul_zero, mul_one]
  exact ⟨rfl, rfl, rfl⟩

end Projections

/-! ### The decompositions -/

section Decomposition

lemma mem_mixed {ε : k} {t : V ⊗[k] V} :
    t ∈ mixed hB ε ↔ ∃ w ∈ rhoPerp hB, mixMap hB ε w = t := Iff.rfl

omit [CharZero k] [FiniteDimensional k V] in
lemma comm_mix {r w : V} {ε : k} (hε : ε * ε = 1) : comm k V V (r ⊗ₜ w + ε • (w ⊗ₜ[k] r)) =
    ε • (r ⊗ₜ w + ε • (w ⊗ₜ[k] r)) := by
  rw [map_add, map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul, smul_add, smul_smul, hε,
    one_smul, add_comm]

lemma altPerp_le : altPerp hB ≤ altSq E.kerDefect := inf_le_left

lemma mixed_le_altSq : mixed hB (-1) ≤ altSq E.kerDefect := by
  rintro _ ⟨w, -, rfl⟩
  have h := comm_mix (r := E.rho hB) (w := w) (ε := (-1 : k)) (by ring)
  rw [neg_one_smul k (_ + _)] at h
  exact h

variable (h0 : E.B (E.rho hB) (E.rho hB) ≠ 0)

include h0

/-- `Λ²V = (ρ ∧ W) ⊕ Λ²W`. -/
theorem altSq_eq : Disjoint (mixed hB (-1)) (altPerp hB) ∧
    mixed hB (-1) ⊔ altPerp hB = altSq E.kerDefect := by
  constructor
  · rw [← LieSubmodule.disjoint_toSubmodule, Submodule.disjoint_def]
    rintro _ ⟨w, hw, rfl⟩ h
    have h1 := (parts_of_perp hB h.2).2.1
    rw [(parts_mixMap hB h0 _ hw).2.1] at h1
    rw [h1, map_zero]
  · refine le_antisymm (sup_le (mixed_le_altSq hB) (altPerp_le hB)) fun t ht => ?_
    have h1 : comm k V V t = (-1 : k) • t := by rw [neg_one_smul]; exact ht
    have h2 : rhoPart hB t = 0 := by
      have h3 := rhoPart_comm hB t
      rw [h1, map_smul, smul_eq_mul] at h3
      have h4 : (2 : k) * rhoPart hB t = 0 := by linear_combination -h3
      exact (mul_eq_zero.1 h4).resolve_left two_ne
    rw [eq_parts_of_comm hB h1, h2, zero_smul, add_zero, add_comm]
    refine add_mem ?_ ?_
    · exact (le_sup_left : mixed hB (-1) ≤ _) ⟨_, mixPart_mem hB h0 t, rfl⟩
    · refine (le_sup_right : altPerp hB ≤ _) ⟨?_, perpPart_mem hB h0 t⟩
      change comm k V V _ = -_
      rw [perpPart_comm, show comm k V V t = -t from ht, map_neg]

end Decomposition

/-! ### The symmetric tensors -/

section Symmetric

variable {ι : Type*} [Fintype ι] (F : Frame E.toMetricAlgebra (E.rho hB) ι)

include F

omit [CharZero k] [Fintype ι] in
lemma frame_ne : E.B (E.rho hB) (E.rho hB) ≠ 0 := by
  have h := F.self_ne none
  rwa [F.b_none] at h

omit [CharZero k] [Fintype ι] in
lemma frame_mem (a : ι) : F.b (some a) ∈ rhoPerp hB := by
  have h := F.ortho none (some a) (by simp)
  rw [F.b_none] at h
  exact (mem_rhoPerp hB).2 h

omit [Fintype ι] in
lemma frame_tmul_mem (a b : ι) : F.b (some a) ⊗ₜ F.b (some b) ∈ perpTensors hB :=
  ⟨⟨_, frame_mem hB F a⟩ ⊗ₜ ⟨_, frame_mem hB F b⟩, rfl⟩

omit [CharZero k] in
/-- `g_W = ∑ e_a ⊗ e^a` for an orthogonal basis `e_a` of `W`, with `e^a = e_a / B(e_a, e_a)`. -/
theorem perpFormTensor_eq_sum : perpFormTensor hB =
    ∑ a, (E.B (F.b (some a)) (F.b (some a)))⁻¹ • (F.b (some a) ⊗ₜ[k] F.b (some a)) := by
  classical
  refine (tensorEnd hB).injective (F.b.ext fun p => ?_)
  rw [perpFormTensor, LinearEquiv.apply_symm_apply, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, tensorEnd_tmul]
  rcases p with _ | c
  · rw [F.b_none, toPerp_rho hB (frame_ne hB F)]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [E.symm (F.b (some a)) (E.rho hB), (mem_rhoPerp hB).1 (frame_mem hB F a), zero_smul,
      smul_zero]
  · rw [toPerp_of_mem hB (frame_mem hB F c), Finset.sum_eq_single c]
    · rw [smul_smul, inv_mul_cancel₀ (F.self_ne (some c)), one_smul]
    · intro a _ ha
      rw [F.ortho (some a) (some c) (by simpa using ha), zero_smul, smul_zero]
    · exact fun h => absurd (Finset.mem_univ c) h

omit [Fintype ι] in
lemma perpFormTensor_mem [Finite ι] : perpFormTensor hB ∈ symSq E.kerDefect ∧
    perpFormTensor hB ∈ perpTensors hB := by
  have := Fintype.ofFinite ι
  rw [perpFormTensor_eq_sum hB F]
  constructor
  · refine sum_mem fun a _ => (symSq E.kerDefect).smul_mem _ ?_
    exact TensorProduct.comm_tmul _ _ _ _ _
  · exact sum_mem fun a _ => (perpTensors hB).smul_mem _ (frame_tmul_mem hB F a a)

omit [CharZero k] in
/-- `B(g_W) = dim W`. -/
lemma con_perpFormTensor : con E.toMetricAlgebra (perpFormTensor hB) = Fintype.card ι := by
  rw [perpFormTensor_eq_sum hB F, map_sum]
  have h : ∀ a, con E.toMetricAlgebra ((E.B (F.b (some a)) (F.b (some a)))⁻¹ •
      (F.b (some a) ⊗ₜ[k] F.b (some a))) = 1 := fun a => by
    rw [map_smul, con, TensorProduct.lift.tmul, smul_eq_mul, inv_mul_cancel₀ (F.self_ne (some a))]
  rw [Finset.sum_congr rfl fun a _ => h a]
  simp

end Symmetric

/-- The four summands of `Sym²V`: `k ρ²`, `k g_W`, `ρ·W` and `Sym²₀W`. -/
noncomputable def symParts : Fin 4 → LieSubmodule k E.kerDefect (V ⊗[k] V) :=
  ![rhoSq hB, perpForm hB, mixed hB 1, symPerpZero hB]

omit [CharZero k] [FiniteDimensional k V] in
/-- Independence of subspaces from a system of projections. -/
lemma iSupIndep_of_proj {M ι : Type*} [AddCommGroup M] [Module k M] {S : ι → Submodule k M}
    (p : ι → Module.End k M) (h1 : ∀ i, ∀ x ∈ S i, p i x = x)
    (h2 : ∀ i j, j ≠ i → ∀ x ∈ S j, p i x = 0) : iSupIndep S := by
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h3 : (⨆ j, ⨆ _ : j ≠ i, S j) ≤ LinearMap.ker (p i) :=
    iSup₂_le fun j hj y hy => h2 i j hj y hy
  rw [← h1 i x hx]
  exact h3 hx'

omit [CharZero k] in
/-- The dimension of a sum of independent subspaces. -/
lemma finrank_iSup_of_indep {ι : Type*} [Fintype ι] {S : ι → Submodule k V} (h : iSupIndep S) :
    finrank k (⨆ i, S i : Submodule k V) = ∑ i, finrank k (S i) := by
  classical
  rw [Submodule.iSup_eq_range_dfinsupp_lsum,
    LinearMap.finrank_range_of_inj h.dfinsupp_lsum_injective]
  exact Module.finrank_directSum (R := k) fun i => S i

section SymDecomposition

variable {ι : Type*} [Finite ι] [Nonempty ι] (F : Frame E.toMetricAlgebra (E.rho hB) ι)

include F

/-- `Sym²V = k ρ² ⊕ k g_W ⊕ ρ·W ⊕ Sym²₀W`. -/
theorem symSq_eq : iSupIndep (fun i => (symParts hB i).toSubmodule) ∧
    (⨆ i, (symParts hB i).toSubmodule) = (symSq E.kerDefect).toSubmodule := by
  have := Fintype.ofFinite ι
  have h0 := frame_ne hB F
  have hm : (Fintype.card ι : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hg := perpFormTensor_mem hB F
  have cg := con_perpFormTensor hB F
  let g := perpFormTensor hB
  -- the projection onto `k g_W`
  let p₁ : Module.End k (V ⊗[k] V) :=
    ((Fintype.card ι : k)⁻¹ • (con E.toMetricAlgebra ∘ₗ perpPart hB)).smulRight g
  have p1 : ∀ t, p₁ t = ((Fintype.card ι : k)⁻¹ * con E.toMetricAlgebra (perpPart hB t)) • g :=
    fun t => rfl
  -- the values on the four summands
  have s0 : ∀ x ∈ rhoSq hB, perpPart hB x = 0 ∧ mixPart hB x = 0 ∧
      rhoPart hB x • (E.rho hB ⊗ₜ[k] E.rho hB) = x := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨h1, h2, h3⟩ := parts_rho hB h0
    rw [map_smul, map_smul, map_smul, h1, h2, h3, smul_zero, smul_zero, smul_eq_mul, mul_one]
    exact ⟨rfl, rfl, rfl⟩
  have s1 : ∀ x ∈ perpForm hB, perpPart hB x = x ∧ mixPart hB x = 0 ∧ rhoPart hB x = 0 ∧
      p₁ x = x := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨h1, h2, h3⟩ := parts_of_perp hB hg.2
    rw [p1, map_smul, map_smul, map_smul, h1, h2, h3, map_smul, cg, smul_zero, smul_zero,
      smul_eq_mul]
    refine ⟨rfl, rfl, rfl, ?_⟩
    congr 1
    field_simp
  have s2 : ∀ x ∈ mixed hB 1, perpPart hB x = 0 ∧ mixMap hB 1 (mixPart hB x) = x ∧
      rhoPart hB x = 0 := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨h1, h2, h3⟩ := parts_mixMap hB h0 1 hw
    rw [h1, h2, h3]
    exact ⟨rfl, rfl, rfl⟩
  have s3 : ∀ x ∈ symPerpZero hB, perpPart hB x = x ∧ mixPart hB x = 0 ∧ rhoPart hB x = 0 ∧
      p₁ x = 0 := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := parts_of_perp hB hx.1.2
    have h4 : con E.toMetricAlgebra x = 0 := hx.2
    rw [p1, h1, h2, h3, h4, mul_zero, zero_smul]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have p1z : ∀ x, perpPart hB x = 0 → p₁ x = 0 := fun x hx => by
    rw [p1, hx, map_zero, mul_zero, zero_smul]
  constructor
  · refine iSupIndep_of_proj ![(rhoPart hB).smulRight (E.rho hB ⊗ₜ[k] E.rho hB), p₁,
      mixMap hB 1 ∘ₗ mixPart hB, perpPart hB - p₁] ?_ ?_
    · intro i x hx
      fin_cases i
      · exact (s0 x hx).2.2
      · exact (s1 x hx).2.2.2
      · exact (s2 x hx).2.1
      · change perpPart hB x - p₁ x = x
        rw [(s3 x hx).1, (s3 x hx).2.2.2, sub_zero]
    · have r0 : ∀ x, rhoPart hB x = 0 → rhoPart hB x • (E.rho hB ⊗ₜ[k] E.rho hB) = 0 :=
        fun x hx => by rw [hx, zero_smul]
      have r2 : ∀ x, mixPart hB x = 0 → mixMap hB 1 (mixPart hB x) = 0 :=
        fun x hx => by rw [hx, map_zero]
      have r3 : ∀ x, perpPart hB x = 0 → perpPart hB x - p₁ x = 0 := fun x hx => by
        rw [p1z x hx, hx, sub_zero]
      intro i j hij x hx
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact r0 x (s1 x hx).2.2.1
      · exact r0 x (s2 x hx).2.2
      · exact r0 x (s3 x hx).2.2.1
      · exact p1z x (s0 x hx).1
      · exact absurd rfl hij
      · exact p1z x (s2 x hx).1
      · exact (s3 x hx).2.2.2
      · exact r2 x (s0 x hx).2.1
      · exact r2 x (s1 x hx).2.1
      · exact absurd rfl hij
      · exact r2 x (s3 x hx).2.1
      · exact r3 x (s0 x hx).1
      · change perpPart hB x - p₁ x = 0
        rw [(s1 x hx).1, (s1 x hx).2.2.2, sub_self]
      · exact r3 x (s2 x hx).1
      · exact absurd rfl hij
  · refine le_antisymm (iSup_le fun i => ?_) fun t ht => ?_
    · fin_cases i
      · intro x hx
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
        exact (symSq E.kerDefect).smul_mem _ (TensorProduct.comm_tmul _ _ _ _ _)
      · intro x hx
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
        exact (symSq E.kerDefect).smul_mem _ hg.1
      · rintro _ ⟨w, -, rfl⟩
        have h := comm_mix (r := E.rho hB) (w := w) (ε := (1 : k)) (by ring)
        rw [one_smul k (_ + _)] at h
        exact h
      · exact fun x hx => hx.1.1
    · have h1 : comm k V V t = (1 : k) • t := by rw [one_smul]; exact ht
      have h2 := eq_parts_of_comm hB h1
      have m : ∀ (i : Fin 4) (x : V ⊗[k] V), x ∈ symParts hB i →
          x ∈ (⨆ i, (symParts hB i).toSubmodule) := fun i x hx =>
        Submodule.mem_iSup_of_mem i hx
      have h3 : t = (perpPart hB t - p₁ t) + p₁ t + mixMap hB 1 (mixPart hB t) +
          rhoPart hB t • (E.rho hB ⊗ₜ[k] E.rho hB) := by rw [sub_add_cancel]; exact h2
      rw [h3]
      refine add_mem (add_mem (add_mem (m 3 _ ⟨⟨?_, ?_⟩, ?_⟩) (m 1 _ ?_)) (m 2 _ ?_)) (m 0 _ ?_)
      · refine (symSq E.kerDefect).sub_mem ?_ ((symSq E.kerDefect).smul_mem _ hg.1)
        change comm k V V _ = _
        rw [perpPart_comm, show comm k V V t = t from ht]
      · exact (perpTensors hB).sub_mem (perpPart_mem hB h0 t) ((perpTensors hB).smul_mem _ hg.2)
      · change con E.toMetricAlgebra (perpPart hB t - p₁ t) = 0
        rw [map_sub, p1, map_smul, cg, smul_eq_mul]
        field_simp
        ring
      · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · exact ⟨_, mixPart_mem hB h0 t, rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end SymDecomposition

/-! ### Irreducibility -/

omit [CharZero k] in
/-- A submodule is irreducible if every nonzero stable subspace of it is the whole submodule. -/
lemma irreducible_of {L M : Type*} [LieRing L] [AddCommGroup M] [Module k M] [LieRingModule L M]
    {S : LieSubmodule k L M} (h0 : S ≠ ⊥) (h : ∀ U ≤ S, U ≠ ⊥ → S ≤ U) :
    LieModule.IsIrreducible k L S := by
  have : Nontrivial S := (LieSubmodule.nontrivial_iff_ne_bot k L M).2 h0
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  have h1 := h (N.map S.incl) LieSubmodule.map_incl_le fun h2 => hN ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hyx⟩ := h1 x.2
    rwa [← Subtype.ext hyx]
  · rw [LieSubmodule.eq_bot_iff] at h2 ⊢
    exact fun x hx => Subtype.ext (h2 _ ⟨x, hx, rfl⟩)

omit [CharZero k] in
lemma exists_ne_zero_of_ne_bot {L M : Type*} [LieRing L] [AddCommGroup M] [Module k M]
    [LieRingModule L M] {U : LieSubmodule k L M} (h : U ≠ ⊥) : ∃ t ∈ U, t ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h ((LieSubmodule.eq_bot_iff U).2 hc)

section Irreducible

variable (hn : 6 ≤ finrank k V) (hr : E.rho hB ≠ 0)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Frame E.toMetricAlgebra (E.rho hB) ι)

omit [Fintype ι] [DecidableEq ι] in
include hn hr in
lemma frame_Y_mem (i j : ι) : F.Y i j ∈ E.kerDefect := by
  refine (mem_kerDefect_iff hB (by omega) hr _).2 ⟨wedge_mem _ _ _, ?_⟩
  rw [Frame.Y, wedge_apply, E.symm, (mem_rhoPerp hB).1 (frame_mem hB F j), E.symm,
    (mem_rhoPerp hB).1 (frame_mem hB F i), zero_smul, zero_smul, sub_zero]

omit [Fintype ι] [DecidableEq ι] in
include hn hr in
lemma inv_lieSubmodule (U : LieSubmodule k E.kerDefect (V ⊗[k] V)) : F.Inv U.toSubmodule := by
  intro i j _ t ht
  have h := U.lie_mem (x := ⟨F.Y i j, frame_Y_mem hB hn hr F i j⟩) ht
  rwa [lie_eq_act] at h

omit [CharZero k] [Fintype ι] [DecidableEq ι] in
lemma coord_none {w : V} (hw : w ∈ rhoPerp hB) : F.b.coord none w = 0 := by
  classical
  have h : E.B (E.rho hB) = E.B (E.rho hB) (E.rho hB) • F.b.coord none := by
    refine F.b.ext fun p => ?_
    rcases p with _ | a
    · rw [LinearMap.smul_apply, smul_eq_mul, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_same, mul_one, F.b_none]
    · rw [(mem_rhoPerp hB).1 (frame_mem hB F a)]; simp
  have h1 := LinearMap.congr_fun h w
  rw [(mem_rhoPerp hB).1 hw, LinearMap.smul_apply, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (frame_ne hB F)

omit [Fintype ι] [DecidableEq ι] in
lemma coef_none {t : V ⊗[k] V} (ht : t ∈ perpTensors hB) :
    (∀ q, F.coef none q t = 0) ∧ ∀ p, F.coef p none t = 0 := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.inductionOn with
  | tmul x y =>
    change (∀ q, F.coef none q ((x : V) ⊗ₜ (y : V)) = 0) ∧
      ∀ p, F.coef p none ((x : V) ⊗ₜ (y : V)) = 0
    exact ⟨fun q => by rw [F.coef_tmul', coord_none hB F x.2, zero_mul],
      fun p => by rw [F.coef_tmul', coord_none hB F y.2, mul_zero]⟩
  | add s t hs ht =>
    exact ⟨fun q => by rw [map_add, map_add, hs.1, ht.1, add_zero],
      fun p => by rw [map_add, map_add, hs.2, ht.2, add_zero]⟩

omit [DecidableEq ι] in
include hn hr in
/-- A stable subspace that contains `t` with `comm t = ε t` and a nonzero coefficient at
`e_a ⊗ e_b`, `a ≠ b`, contains all `e_c ⊗ e_d + ε e_d ⊗ e_c`. -/
lemma off_mem_of_coef (hι : 5 ≤ Fintype.card ι) (U : LieSubmodule k E.kerDefect (V ⊗[k] V))
    {ε : k} (hε : ε * ε = 1) {t : V ⊗[k] V} (ht : t ∈ U) (hc : comm k V V t = ε • t) {a b : ι}
    (hab : a ≠ b) (h : F.coef (some a) (some b) t ≠ 0) {c d : ι} (hcd : c ≠ d) :
    F.b (some c) ⊗ₜ F.b (some d) + ε • (F.b (some d) ⊗ₜ[k] F.b (some c)) ∈ U := by
  classical
  have hU := inv_lieSubmodule hB hn hr F U
  have h1 := hU.pair_mem F hι hab ht
  have h2 : F.coef (some b) (some a) t = ε * F.coef (some a) (some b) t := by
    rw [← F.coef_comm, hc, map_smul, smul_eq_mul]
  rw [h2, mul_comm ε, mul_smul, ← smul_add] at h1
  exact hU.off_mem hε hab ((U.toSubmodule.smul_mem_iff h).1 h1) hcd

omit [DecidableEq ι] in
include hn hr F in
/-- `Λ²W` is irreducible. -/
lemma altPerp_irreducible (hι : 5 ≤ Fintype.card ι) :
    LieModule.IsIrreducible k E.kerDefect (altPerp hB) := by
  classical
  have h2 := two_ne (k := k)
  have hm : ((-1 : k) * -1) = 1 := by ring
  refine irreducible_of ?_ fun U hU hne => ?_
  · obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
    intro h
    have h1 : F.b (some a) ⊗ₜ F.b (some b) + (-1 : k) • (F.b (some b) ⊗ₜ[k] F.b (some a)) ∈
        altPerp hB := by
      refine ⟨?_, (perpTensors hB).add_mem (frame_tmul_mem hB F a b)
        ((perpTensors hB).smul_mem _ (frame_tmul_mem hB F b a))⟩
      have h3 := comm_mix (r := F.b (some a)) (w := F.b (some b)) hm
      rw [neg_one_smul k (_ + _)] at h3
      exact h3
    rw [h, LieSubmodule.mem_bot] at h1
    have h3 := congrArg (F.coef (some a) (some b)) h1
    rw [map_add, map_smul, F.coef_tmul, F.coef_tmul, map_zero] at h3
    simp [hab.symm] at h3
  · obtain ⟨t, ht, ht0⟩ := exists_ne_zero_of_ne_bot hne
    have hta : comm k V V t = (-1 : k) • t := by rw [neg_one_smul]; exact (hU ht).1
    have hp := coef_none hB F (hU ht).2
    obtain ⟨a, b, hc⟩ : ∃ a b : ι, F.coef (some a) (some b) t ≠ 0 := by
      by_contra hc
      push Not at hc
      refine ht0 (F.eq_zero_of_coef fun p q => ?_)
      rcases p with _ | a
      · exact hp.1 q
      · rcases q with _ | b
        · exact hp.2 _
        · exact hc a b
    have hab : a ≠ b := by
      rintro rfl
      have h1 := F.coef_comm (some a) (some a) t
      rw [hta, map_smul, smul_eq_mul] at h1
      have h3 : (2 : k) * F.coef (some a) (some a) t = 0 := by linear_combination -h1
      exact hc ((mul_eq_zero.1 h3).resolve_left h2)
    intro s hs
    have hs1 := coef_none hB F hs.2
    have e1 := F.eq_sum hs1.1 hs1.2
    have e2 : comm k V V s = -s := hs.1
    have e3 : (2 : k) • s = ∑ a : ι, ∑ b : ι, F.coef (some a) (some b) s •
        (F.b (some a) ⊗ₜ[k] F.b (some b) + (-1 : k) • (F.b (some b) ⊗ₜ[k] F.b (some a))) := by
      have e4 : (2 : k) • s = s + (-1 : k) • comm k V V s := by rw [e2]; module
      rw [e4]
      conv_lhs => rw [e1]
      simp only [map_sum, map_smul, TensorProduct.comm_tmul, Finset.smul_sum, smul_add,
        Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _
    refine (U.toSubmodule.smul_mem_iff h2).1 ?_
    rw [e3]
    refine sum_mem fun c _ => sum_mem fun d _ => U.smul_mem _ ?_
    by_cases hcd : c = d
    · rw [hcd, neg_one_smul, add_neg_cancel]; exact U.zero_mem
    · exact off_mem_of_coef hB hn hr F hι U hm ht hta hab hc hcd

omit [DecidableEq ι] in
include hn hr F in
/-- `Sym²₀W` is irreducible. -/
lemma symPerpZero_irreducible (hι : 5 ≤ Fintype.card ι) :
    LieModule.IsIrreducible k E.kerDefect (symPerpZero hB) := by
  classical
  have h2 := two_ne (k := k)
  have h11 : ((1 : k) * 1) = 1 := one_mul 1
  refine irreducible_of ?_ fun U hU hne => ?_
  · obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
    intro h
    have h1 : F.b (some a) ⊗ₜ F.b (some b) + (1 : k) • (F.b (some b) ⊗ₜ[k] F.b (some a)) ∈
        symPerpZero hB := by
      refine ⟨⟨?_, (perpTensors hB).add_mem (frame_tmul_mem hB F a b)
        ((perpTensors hB).smul_mem _ (frame_tmul_mem hB F b a))⟩, ?_⟩
      · have h3 := comm_mix (r := F.b (some a)) (w := F.b (some b)) h11
        rw [one_smul k (_ + _)] at h3
        exact h3
      · change con E.toMetricAlgebra _ = 0
        rw [map_add, map_smul, con, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
          F.ortho _ _ (by simpa using hab), F.ortho _ _ (by simpa using hab.symm), smul_zero,
          add_zero]
    rw [h, LieSubmodule.mem_bot] at h1
    have h3 := congrArg (F.coef (some a) (some b)) h1
    rw [map_add, map_smul, F.coef_tmul, F.coef_tmul, map_zero] at h3
    simp [hab.symm] at h3
  have hI := inv_lieSubmodule hB hn hr F U
  have sy : ∀ {t}, t ∈ U → comm k V V t = (1 : k) • t := fun ht => by
    rw [one_smul]; exact (hU ht).1.1
  -- a tensor in `U` with a nonzero coefficient off the diagonal
  obtain ⟨t, ht, a, b, hab, hc⟩ : ∃ t ∈ U, ∃ a b : ι, a ≠ b ∧ F.coef (some a) (some b) t ≠ 0 := by
    obtain ⟨t, ht, ht0⟩ := exists_ne_zero_of_ne_bot hne
    by_cases hoff : ∃ a b : ι, a ≠ b ∧ F.coef (some a) (some b) t ≠ 0
    · exact ⟨t, ht, hoff⟩
    push Not at hoff
    have hp := coef_none hB F (hU ht).1.2
    obtain ⟨i, j, hij, hx⟩ : ∃ i j : ι, i ≠ j ∧
        E.B (F.b (some j)) (F.b (some j)) * F.coef (some j) (some j) t -
          E.B (F.b (some i)) (F.b (some i)) * F.coef (some i) (some i) t ≠ 0 := by
      by_contra hx
      push Not at hx
      have hcon : con E.toMetricAlgebra t = 0 := (hU ht).2
      rw [F.con_eq_sum, Fintype.sum_option, hp.1, mul_zero, zero_add] at hcon
      have hall : ∀ i, E.B (F.b (some i)) (F.b (some i)) * F.coef (some i) (some i) t = 0 := by
        intro i
        have h3 : ∀ j ∈ (Finset.univ : Finset ι), E.B (F.b (some j)) (F.b (some j)) *
            F.coef (some j) (some j) t =
              E.B (F.b (some i)) (F.b (some i)) * F.coef (some i) (some i) t := fun j _ => by
          by_cases hij : i = j
          · rw [hij]
          · exact sub_eq_zero.1 (hx i j hij)
        rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcon
        exact (mul_eq_zero.1 hcon).resolve_left (Nat.cast_ne_zero.2 (by omega))
      refine ht0 (F.eq_zero_of_coef fun p q => ?_)
      rcases p with _ | a
      · exact hp.1 q
      · rcases q with _ | b
        · exact hp.2 _
        · by_cases hab : a = b
          · rw [← hab]
            exact (mul_eq_zero.1 (hall a)).resolve_left (F.self_ne (some a))
          · exact hoff a b hab
    exact ⟨_, hI i j hij t ht, i, j, hij, by rw [F.coef_act hij]; exact hx⟩
  have hoff : ∀ {c d : ι}, c ≠ d →
      F.b (some c) ⊗ₜ F.b (some d) + (1 : k) • (F.b (some d) ⊗ₜ[k] F.b (some c)) ∈ U :=
    fun hcd => off_mem_of_coef hB hn hr F hι U h11 ht (sy ht) hab hc hcd
  -- the diagonal tensors
  have hdiag : ∀ c d : ι, E.B (F.b (some d)) (F.b (some d)) • (F.b (some c) ⊗ₜ[k] F.b (some c)) -
      E.B (F.b (some c)) (F.b (some c)) • (F.b (some d) ⊗ₜ[k] F.b (some d)) ∈ U := by
    intro c d
    by_cases hcd : c = d
    · rw [hcd, sub_self]; exact U.zero_mem
    · have h3 := hI c d hcd _ (hoff hcd)
      have h4 : act (F.Y c d) (F.b (some c) ⊗ₜ F.b (some d) +
          (1 : k) • (F.b (some d) ⊗ₜ[k] F.b (some c))) = (2 : k) •
          (E.B (F.b (some d)) (F.b (some d)) • (F.b (some c) ⊗ₜ[k] F.b (some c)) -
            E.B (F.b (some c)) (F.b (some c)) • (F.b (some d) ⊗ₜ[k] F.b (some d))) := by
        rw [map_add, map_smul, act_tmul, act_tmul, F.Y_left hcd, F.Y_right hcd]
        simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        module
      rw [h4] at h3
      exact (U.toSubmodule.smul_mem_iff h2).1 h3
  intro s hs
  have hs1 := coef_none hB F hs.1.2
  have e1 := F.eq_sum hs1.1 hs1.2
  have e2 : comm k V V s = s := hs.1.1
  have e3 : (2 : k) • s = ∑ a : ι, ∑ b : ι, F.coef (some a) (some b) s •
      (F.b (some a) ⊗ₜ[k] F.b (some b) + (1 : k) • (F.b (some b) ⊗ₜ[k] F.b (some a))) := by
    have e4 : (2 : k) • s = s + (1 : k) • comm k V V s := by rw [e2]; module
    rw [e4]
    conv_lhs => rw [e1]
    simp only [map_sum, map_smul, TensorProduct.comm_tmul, Finset.smul_sum, smul_add,
      Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _
  have e5 : (2 : k) • s = (∑ a : ι, ∑ b : ι, if a = b then 0 else F.coef (some a) (some b) s •
      (F.b (some a) ⊗ₜ[k] F.b (some b) + (1 : k) • (F.b (some b) ⊗ₜ[k] F.b (some a)))) +
      (2 : k) • ∑ a : ι, F.coef (some a) (some a) s • (F.b (some a) ⊗ₜ[k] F.b (some a)) := by
    rw [e3, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ (fun b => ite (a = b) _ _) (Finset.mem_univ a),
      ite_eq_left rfl, zero_add, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun b hb => (ite_eq_right (Finset.ne_of_mem_erase hb).symm).symm
    · module
  refine (U.toSubmodule.smul_mem_iff h2).1 ?_
  rw [e5]
  refine add_mem (sum_mem fun c _ => sum_mem fun d _ => ?_) (U.smul_mem _ ?_)
  · split_ifs with hcd
    · exact U.zero_mem
    · exact U.smul_mem _ (hoff hcd)
  · have hcon : con E.toMetricAlgebra s = 0 := hs.2
    rw [F.con_eq_sum, Fintype.sum_option, hs1.1, mul_zero, zero_add] at hcon
    have ha := F.self_ne (some a)
    have e6 : ∑ c : ι, F.coef (some c) (some c) s • (F.b (some c) ⊗ₜ[k] F.b (some c)) =
        ∑ c : ι, ((E.B (F.b (some a)) (F.b (some a)))⁻¹ * F.coef (some c) (some c) s) •
          (E.B (F.b (some a)) (F.b (some a)) • (F.b (some c) ⊗ₜ[k] F.b (some c)) -
            E.B (F.b (some c)) (F.b (some c)) • (F.b (some a) ⊗ₜ[k] F.b (some a))) := by
      have e7 : ∀ c, F.coef (some c) (some c) s • (F.b (some c) ⊗ₜ[k] F.b (some c)) =
          ((E.B (F.b (some a)) (F.b (some a)))⁻¹ * F.coef (some c) (some c) s) •
            (E.B (F.b (some a)) (F.b (some a)) • (F.b (some c) ⊗ₜ[k] F.b (some c)) -
              E.B (F.b (some c)) (F.b (some c)) • (F.b (some a) ⊗ₜ[k] F.b (some a))) +
          ((E.B (F.b (some a)) (F.b (some a)))⁻¹ * (E.B (F.b (some c)) (F.b (some c)) *
            F.coef (some c) (some c) s)) • (F.b (some a) ⊗ₜ[k] F.b (some a)) := fun c => by
        match_scalars
        · field_simp
        · ring
      rw [Finset.sum_congr rfl fun c _ => e7 c, Finset.sum_add_distrib, ← Finset.sum_smul,
        ← Finset.mul_sum, hcon, mul_zero, zero_smul, add_zero]
    rw [e6]
    exact sum_mem fun c _ => U.smul_mem _ (hdiag c a)

omit [DecidableEq ι] in
include hn hr F in
/-- `W` is irreducible. -/
lemma rhoPerpLie_irreducible (hι : 5 ≤ Fintype.card ι) :
    LieModule.IsIrreducible k E.kerDefect (rhoPerpLie hB) := by
  classical
  refine irreducible_of ?_ fun U hU hne => ?_
  · obtain ⟨a⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    intro h
    have h1 : F.b (some a) ∈ rhoPerpLie hB := frame_mem hB F a
    rw [h, LieSubmodule.mem_bot] at h1
    exact F.b.ne_zero _ h1
  have hI : ∀ i j, ∀ u ∈ U, F.Y i j u ∈ U := fun i j u hu =>
    U.lie_mem (x := ⟨F.Y i j, frame_Y_mem hB hn hr F i j⟩) hu
  obtain ⟨u, hu, hu0⟩ := exists_ne_zero_of_ne_bot hne
  obtain ⟨a, ha⟩ : ∃ a : ι, F.b.coord (some a) u ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hu0 (F.b.ext_elem_iff.2 fun p => ?_)
    rw [map_zero, Finsupp.zero_apply]
    rcases p with _ | a
    · exact coord_none hB F (hU hu)
    · exact hc a
  obtain ⟨b, c, hb, hc, hbc⟩ : ∃ b c : ι, b ∈ ({a} : Finset ι)ᶜ ∧ c ∈ ({a} : Finset ι)ᶜ ∧ b ≠ c :=
    Finset.one_lt_card_iff.1 (by rw [Finset.card_compl, Finset.card_singleton]; omega)
  simp only [Finset.mem_compl, Finset.mem_singleton] at hb hc
  have key : F.Y a c ∘ₗ F.Y a c ∘ₗ F.Y a b ∘ₗ F.Y a b =
      ((E.B (F.b (some a)) (F.b (some a)) ^ 2 * E.B (F.b (some b)) (F.b (some b)) *
        E.B (F.b (some c)) (F.b (some c))) • F.b.coord (some a)).smulRight (F.b (some a)) := by
    refine F.b.ext fun p => ?_
    simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
      Basis.coord_apply, Basis.repr_self]
    have y1 := F.Y_left (Ne.symm hb)
    have y2 := F.Y_right (Ne.symm hb)
    by_cases h1 : p = some a
    · subst h1
      simp only [map_smul, y1, y2, F.Y_left (Ne.symm hc), F.Y_right (Ne.symm hc),
        Finsupp.single_eq_same]
      module
    · rw [Finsupp.single_eq_of_ne (Ne.symm h1), mul_zero, zero_smul]
      by_cases h2 : p = some b
      · subst h2
        have y3 : F.Y a c (F.b (some b)) = 0 := F.Y_other h1 (by simpa using hbc)
        simp only [map_smul, y1, y2, y3, smul_zero, map_zero]
      · rw [F.Y_other h1 h2, map_zero, map_zero, map_zero]
  have hea : F.b (some a) ∈ U := by
    have h1 := hI a c _ (hI a c _ (hI a b _ (hI a b _ hu)))
    have h2 := LinearMap.congr_fun key u
    simp only [LinearMap.comp_apply] at h2
    rw [h2] at h1
    refine (U.toSubmodule.smul_mem_iff ?_).1 h1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (F.self_ne _)) (F.self_ne _))
      (F.self_ne _)) ha
  have hall : ∀ c, F.b (some c) ∈ U := by
    intro c
    by_cases hca : c = a
    · rw [hca]; exact hea
    · have h1 := hI c a _ hea
      rw [F.Y_right hca] at h1
      exact (U.toSubmodule.smul_mem_iff (F.self_ne _)).1 h1
  intro w hw
  rw [← F.b.sum_repr w, Fintype.sum_option]
  refine add_mem ?_ (sum_mem fun c _ => U.smul_mem _ (hall c))
  have h1 : F.b.repr w none = 0 := coord_none hB F hw
  rw [h1, zero_smul]
  exact U.zero_mem

end Irreducible

/-- `w ↦ ρ ⊗ w + ε w ⊗ ρ` is an isomorphism of `W` with `mixed ε`. -/
noncomputable def mixedEquiv (h0 : E.B (E.rho hB) (E.rho hB) ≠ 0) (ε : k) :
    rhoPerpLie hB ≃ₗ⁅k, E.kerDefect⁆ mixed hB ε where
  toFun w := ⟨mixMap hB ε w, w, w.2, rfl⟩
  map_add' x y := Subtype.ext (map_add (mixMap hB ε) (x : V) (y : V))
  map_smul' a x := Subtype.ext (map_smul (mixMap hB ε) a (x : V))
  map_lie' {X x} := Subtype.ext (by
    change mixMap hB ε ((X : Module.End k V) (x : V)) = ⁅X, mixMap hB ε (x : V)⁆
    rw [lie_eq_act, act_mixMap])
  invFun t := ⟨mixPart hB t, mixPart_mem hB h0 t⟩
  left_inv w := Subtype.ext (parts_mixMap hB h0 ε w.2).2.1
  right_inv t := by
    obtain ⟨_, w, hw, rfl⟩ := t
    exact Subtype.ext (congrArg (mixMap hB ε) (parts_mixMap hB h0 ε hw).2.1)

/-- An isomorphic copy of an irreducible module is irreducible. -/
lemma mixed_irreducible (h0 : E.B (E.rho hB) (E.rho hB) ≠ 0) (ε : k)
    (h : LieModule.IsIrreducible k E.kerDefect (rhoPerpLie hB)) :
    LieModule.IsIrreducible k E.kerDefect (mixed hB ε) :=
  (LieSubmodule.orderIsoMapComap (mixedEquiv hB h0 ε)).symm.isSimpleOrder

end TwoTensor

/-! ### Equation (24) -/

open TwoTensor

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)

section Main

variable (hn : 6 ≤ finrank k V) (hr : E.rho hB ≠ 0)

include hn hr

/-- Equation (24), the module `V = 1 ⊕ W` on the spin branch, for `n ≥ 6`: `V = kρ ⊕ W` with
`W = ρ^⊥`, the line `kρ` is trivial and `W` is irreducible of dimension `n - 1`. -/
theorem spin_vector :
    IsCompl (rhoLine hB) (rhoPerpLie hB) ∧
    (finrank k (rhoLine hB) = 1 ∧ finrank k (rhoPerpLie hB) = finrank k V - 1) ∧
    (∀ (X : E.kerDefect), ∀ x ∈ rhoLine hB, ⁅X, x⁆ = 0) ∧
    LieModule.IsIrreducible k E.kerDefect (rhoPerpLie hB) := by
  have h0 := form_rho_rho_ne hB (by omega) hr
  obtain ⟨F⟩ := exists_frame hB h0
  refine ⟨?_, ⟨finrank_span_singleton hr, finrank_rhoPerp hB hr⟩, ?_,
    rhoPerpLie_irreducible hB hn hr F (by rw [Fintype.card_fin]; omega)⟩
  · constructor
    · rw [← LieSubmodule.disjoint_toSubmodule, Submodule.disjoint_def]
      intro x hx hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have h1 := toPerp_of_mem hB hw
      rw [map_smul, toPerp_rho hB h0, smul_zero] at h1
      exact h1.symm
    · rw [← LieSubmodule.codisjoint_toSubmodule, codisjoint_iff, eq_top_iff]
      rintro x -
      rw [eq_toPerp_add hB x, add_comm]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (toPerp_mem hB h0 x)
  · intro X x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    change (X : Module.End k V) (a • E.rho hB) = 0
    rw [map_smul, kerDefect_rho _ hB X.2, smul_zero]

/-- Equation (24), the module `Λ²V = W ⊕ Λ²W` on the spin branch, for `n ≥ 6`. `Λ²V` is the module
of antisymmetric tensors, the first summand is `ρ ∧ W ≅ W` (`mixedEquiv`) of dimension `n - 1`, the
second is `Λ²W` of dimension `(n-1)(n-2)/2`. Both are irreducible for `Der(J) = ker D_c`, and they
are not isomorphic. -/
theorem spin_altSq :
    (Disjoint (mixed hB (-1)) (altPerp hB) ∧ mixed hB (-1) ⊔ altPerp hB = altSq E.kerDefect) ∧
    (finrank k (mixed hB (-1)) = finrank k V - 1 ∧
      finrank k (altPerp hB) = (finrank k V - 1) * (finrank k V - 2) / 2) ∧
    (LieModule.IsIrreducible k E.kerDefect (mixed hB (-1)) ∧
      LieModule.IsIrreducible k E.kerDefect (altPerp hB)) ∧
    ¬ Nonempty (mixed hB (-1) ≃ₗ⁅k, E.kerDefect⁆ altPerp hB) := by
  have h0 := form_rho_rho_ne hB (by omega) hr
  obtain ⟨F⟩ := exists_frame hB h0
  have hι : 5 ≤ Fintype.card (Fin (finrank k V - 1)) := by rw [Fintype.card_fin]; omega
  have hd := altSq_eq hB h0
  have d1 : finrank k (mixed hB (-1)) = finrank k V - 1 :=
    (mixedEquiv hB h0 (-1)).toLinearEquiv.finrank_eq.symm.trans (finrank_rhoPerp hB hr)
  have d2 : finrank k (altPerp hB) = (finrank k V - 1) * (finrank k V - 2) / 2 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (mixed hB (-1)).toSubmodule
      (altPerp hB).toSubmodule
    have h2 : (mixed hB (-1)).toSubmodule ⊓ (altPerp hB).toSubmodule = ⊥ :=
      disjoint_iff.1 (LieSubmodule.disjoint_toSubmodule.2 hd.1)
    have h3 : (mixed hB (-1)).toSubmodule ⊔ (altPerp hB).toSubmodule =
        (altSq E.kerDefect).toSubmodule := by rw [← hd.2, LieSubmodule.sup_toSubmodule]
    have h4 : finrank k (altSq E.kerDefect).toSubmodule = _ := finrank_altSq (L := E.kerDefect) hB
    have d1' : finrank k (mixed hB (-1)).toSubmodule = _ := d1
    rw [h2, h3, finrank_bot, h4, d1', add_zero] at h1
    change finrank k (altPerp hB).toSubmodule = _
    obtain ⟨m, hm⟩ : ∃ m, finrank k V = m + 2 := ⟨finrank k V - 2, by omega⟩
    rw [hm] at h1 ⊢
    have h5 : (m + 2) * (m + 2 - 1) = (m + 2 - 1) * (m + 2 - 2) + (m + 1) * 2 := by
      simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]; ring
    rw [h5, Nat.add_mul_div_right _ _ two_pos] at h1
    omega
  refine ⟨hd, ⟨d1, d2⟩, ⟨mixed_irreducible hB h0 _ (rhoPerpLie_irreducible hB hn hr F hι),
    altPerp_irreducible hB hn hr F hι⟩, ?_⟩
  rintro ⟨e⟩
  have h1 := e.toLinearEquiv.finrank_eq
  rw [d1, d2] at h1
  obtain ⟨m, hm⟩ : ∃ m, finrank k V = m + 6 := ⟨finrank k V - 6, by omega⟩
  rw [hm, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show (m + 5) * (m + 4) = m * m + 7 * m + 8 + (m + 6) * 2 by ring,
    Nat.add_mul_div_right _ _ two_pos] at h1
  omega

/-- Equation (24), the module `Sym²V = 2·1 ⊕ W ⊕ Sym²₀W` on the spin branch, for `n ≥ 6`. `Sym²V` is
the module of symmetric tensors. The summands are the lines `k ρ²` and `k g_W`, on which
`Der(J) = ker D_c` acts by zero, `ρ·W ≅ W` (`mixedEquiv`) and the trace-free part `Sym²₀W` of
`Sym²W`. The last two are irreducible, of dimensions `n - 1` and `n(n-1)/2 - 1`. -/
theorem spin_symSq :
    (iSupIndep (symParts hB) ∧ ⨆ i, symParts hB i = symSq E.kerDefect) ∧
    (finrank k (rhoSq hB) = 1 ∧ finrank k (perpForm hB) = 1 ∧
      finrank k (mixed hB 1) = finrank k V - 1 ∧
      finrank k (symPerpZero hB) = finrank k V * (finrank k V - 1) / 2 - 1) ∧
    (∀ X : E.kerDefect, (∀ t ∈ rhoSq hB, ⁅X, t⁆ = 0) ∧ ∀ t ∈ perpForm hB, ⁅X, t⁆ = 0) ∧
    LieModule.IsIrreducible k E.kerDefect (mixed hB 1) ∧
    LieModule.IsIrreducible k E.kerDefect (symPerpZero hB) := by
  have h0 := form_rho_rho_ne hB (by omega) hr
  obtain ⟨F⟩ := exists_frame hB h0
  have hι : 5 ≤ Fintype.card (Fin (finrank k V - 1)) := by rw [Fintype.card_fin]; omega
  have : Nonempty (Fin (finrank k V - 1)) := Fintype.card_pos_iff.1 (by omega)
  have hd := symSq_eq hB F
  have d0 : finrank k (rhoSq hB) = 1 := by
    refine finrank_span_singleton fun h => ?_
    have h1 := (parts_rho hB h0).2.2
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have d1 : finrank k (perpForm hB) = 1 := by
    refine finrank_span_singleton fun h => ?_
    have h1 := con_perpFormTensor hB F
    rw [h, map_zero] at h1
    exact Nat.cast_ne_zero.2 (by omega) h1.symm
  have d2 : finrank k (mixed hB 1) = finrank k V - 1 :=
    (mixedEquiv hB h0 1).toLinearEquiv.finrank_eq.symm.trans (finrank_rhoPerp hB hr)
  refine ⟨⟨LieSubmodule.iSupIndep_toSubmodule.1 hd.1, ?_⟩, ⟨d0, d1, d2, ?_⟩, fun X => ⟨?_, ?_⟩,
    mixed_irreducible hB h0 _ (rhoPerpLie_irreducible hB hn hr F hι),
    symPerpZero_irreducible hB hn hr F hι⟩
  · rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.iSup_toSubmodule]; exact hd.2
  · have h1 := finrank_iSup_of_indep hd.1
    have h2 : finrank k (symSq E.kerDefect).toSubmodule = _ := finrank_symSq (L := E.kerDefect) hB
    rw [hd.2, h2, Fin.sum_univ_four] at h1
    change _ = finrank k (rhoSq hB) + finrank k (perpForm hB) + finrank k (mixed hB 1) +
      finrank k (symPerpZero hB) at h1
    rw [d0, d1, d2] at h1
    obtain ⟨m, hm⟩ : ∃ m, finrank k V = m + 1 := ⟨finrank k V - 1, by omega⟩
    rw [hm] at h1 ⊢
    have h5 : (m + 1) * (m + 1 + 1) = (m + 1) * (m + 1 - 1) + (m + 1) * 2 := by
      simp only [Nat.add_sub_cancel]; ring
    rw [h5, Nat.add_mul_div_right _ _ two_pos] at h1
    omega
  · intro t ht
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht
    change ⁅X, a • (E.rho hB ⊗ₜ[k] E.rho hB)⁆ = 0
    rw [lie_eq_act, map_smul, act_tmul, kerDefect_rho _ hB X.2, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, smul_zero]
  · intro t ht
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht
    change ⁅X, a • perpFormTensor hB⁆ = 0
    rw [lie_eq_act, map_smul, act_perpFormTensor, smul_zero]

end Main

/-- Equation (24): on the spin branch in dimension 26, with `W = ρ^⊥` and `𝔤 = Der(J) = so(W)`,

* `V = 1 ⊕ 25`,
* `Sym²V = 1 ⊕ 1 ⊕ 25 ⊕ 324`,
* `Λ²V = 25 ⊕ 300`,

all summands irreducible, `1` the trivial module, the three modules `25` isomorphic to `W`, and the
two summands of the 325-dimensional module `Λ²V` not isomorphic. The field is any field of
characteristic zero. -/
theorem spin_decomposition (hn : finrank k V = 26) (hr : E.rho hB ≠ 0) :
    (IsCompl (rhoLine hB) (rhoPerpLie hB) ∧ finrank k (rhoLine hB) = 1 ∧
      finrank k (rhoPerpLie hB) = 25 ∧ (∀ X : E.kerDefect, ∀ x ∈ rhoLine hB, ⁅X, x⁆ = 0) ∧
      LieModule.IsIrreducible k E.kerDefect (rhoPerpLie hB)) ∧
    ((iSupIndep (symParts hB) ∧ ⨆ i, symParts hB i = symSq E.kerDefect) ∧
      (finrank k (rhoSq hB) = 1 ∧ finrank k (perpForm hB) = 1 ∧ finrank k (mixed hB 1) = 25 ∧
        finrank k (symPerpZero hB) = 324) ∧
      (∀ X : E.kerDefect, (∀ t ∈ rhoSq hB, ⁅X, t⁆ = 0) ∧ ∀ t ∈ perpForm hB, ⁅X, t⁆ = 0) ∧
      LieModule.IsIrreducible k E.kerDefect (mixed hB 1) ∧
      LieModule.IsIrreducible k E.kerDefect (symPerpZero hB)) ∧
    ((Disjoint (mixed hB (-1)) (altPerp hB) ∧ mixed hB (-1) ⊔ altPerp hB = altSq E.kerDefect) ∧
      (finrank k (altSq E.kerDefect) = 325 ∧ finrank k (mixed hB (-1)) = 25 ∧
        finrank k (altPerp hB) = 300) ∧
      LieModule.IsIrreducible k E.kerDefect (mixed hB (-1)) ∧
      LieModule.IsIrreducible k E.kerDefect (altPerp hB) ∧
      ¬ Nonempty (mixed hB (-1) ≃ₗ⁅k, E.kerDefect⁆ altPerp hB)) ∧
    Nonempty (rhoPerpLie hB ≃ₗ⁅k, E.kerDefect⁆ mixed hB 1) ∧
    Nonempty (rhoPerpLie hB ≃ₗ⁅k, E.kerDefect⁆ mixed hB (-1)) := by
  have h0 := form_rho_rho_ne hB (by omega) hr
  obtain ⟨a1, ⟨a2, a3⟩, a5, a4⟩ := spin_vector hB (by omega) hr
  obtain ⟨b1, ⟨b2, b3, b4, b5⟩, b6, b7, b8⟩ := spin_symSq hB (by omega) hr
  obtain ⟨c1, ⟨c2, c3⟩, ⟨c4, c5⟩, c6⟩ := spin_altSq hB (by omega) hr
  have d := finrank_altSq (L := E.kerDefect) hB
  rw [hn] at a3 b4 b5 c2 c3 d
  exact ⟨⟨a1, a2, a3, a5, a4⟩, ⟨b1, ⟨b2, b3, b4, b5⟩, b6, b7, b8⟩,
    ⟨c1, ⟨d, c2, c3⟩, c4, c5, c6⟩, ⟨mixedEquiv hB h0 1⟩, ⟨mixedEquiv hB h0 (-1)⟩⟩

end EiconalAlgebra
