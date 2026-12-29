/-
"Eiconal Algebras in Dimension Twenty-Six", Section 9, the tensors of degree two on `V`.

`Sym²V` and `Λ²V` are the symmetric and the antisymmetric tensors in `V ⊗ V`. The file proves
`V ⊗ V = Λ²V ⊕ Sym²V` with the dimensions `n(n-1)/2` and `n(n+1)/2`, and that the map
`x ⊗ y ↦ B(x, ·) y` takes `V ⊗ V` onto `End V`, antisymmetric tensors onto `so(V, B)`, which is the
identification of `Λ²V` with `so(V, B)` in (19) and (20), and the action of an operator `X` of
`so(V, B)` to the commutator with `X`.
-/
import EiconalAlgebra.Defect
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.Contraction

namespace EiconalAlgebra.TwoTensor

open scoped TensorProduct
open TensorProduct (comm)
open Module (finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-! ### The action on `V ⊗ V` -/

/-- The action `X ⊗ 1 + 1 ⊗ X` of an operator `X` on `V ⊗ V`. -/
noncomputable def act (X : Module.End k V) : Module.End k (V ⊗[k] V) :=
  TensorProduct.map X LinearMap.id + TensorProduct.map LinearMap.id X

lemma act_tmul (X : Module.End k V) (x y : V) : act X (x ⊗ₜ[k] y) = X x ⊗ₜ y + x ⊗ₜ X y := rfl

lemma act_comm (X : Module.End k V) (t : V ⊗[k] V) :
    act X (comm k V V t) = comm k V V (act X t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.comm_tmul, act_tmul, act_tmul, map_add, TensorProduct.comm_tmul,
      TensorProduct.comm_tmul, add_comm]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-- The action of a Lie algebra of operators on `V ⊗ V`. -/
lemma lie_eq_act {L : LieSubalgebra k (Module.End k V)} (X : L) (t : V ⊗[k] V) :
    ⁅X, t⁆ = act (X : Module.End k V) t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    exact TensorProduct.LieModule.lie_tmul_right (L := Module.End k V) (X : Module.End k V) x y
  | add s t hs ht => rw [lie_add, hs, ht, map_add]

/-! ### Symmetric and antisymmetric tensors -/

/-- `Λ²V`: the antisymmetric tensors in `V ⊗ V`, as a module over a Lie algebra `L` of operators
on `V`. -/
def altSq (L : LieSubalgebra k (Module.End k V)) : LieSubmodule k L (V ⊗[k] V) where
  carrier := {t | comm k V V t = -t}
  add_mem' {s t} hs ht := by
    change comm k V V (s + t) = -(s + t)
    rw [map_add, show comm k V V s = -s from hs, show comm k V V t = -t from ht]; abel
  zero_mem' := by change comm k V V 0 = -0; simp
  smul_mem' a t ht := by
    change comm k V V (a • t) = -(a • t)
    rw [map_smul, show comm k V V t = -t from ht, smul_neg]
  lie_mem {X t} ht := by
    change comm k V V ⁅X, t⁆ = -⁅X, t⁆
    rw [lie_eq_act, ← act_comm, show comm k V V t = -t from ht, map_neg]

/-- `Sym²V`: the symmetric tensors in `V ⊗ V`, as a module over a Lie algebra `L` of operators
on `V`. -/
def symSq (L : LieSubalgebra k (Module.End k V)) : LieSubmodule k L (V ⊗[k] V) where
  carrier := {t | comm k V V t = t}
  add_mem' {s t} hs ht := by
    change comm k V V (s + t) = s + t
    rw [map_add, show comm k V V s = s from hs, show comm k V V t = t from ht]
  zero_mem' := by change comm k V V 0 = 0; simp
  smul_mem' a t ht := by
    change comm k V V (a • t) = a • t
    rw [map_smul, show comm k V V t = t from ht]
  lie_mem {X t} ht := by
    change comm k V V ⁅X, t⁆ = ⁅X, t⁆
    rw [lie_eq_act, ← act_comm, show comm k V V t = t from ht]

variable {L : LieSubalgebra k (Module.End k V)}

lemma mem_altSq {t : V ⊗[k] V} : t ∈ altSq L ↔ comm k V V t = -t := Iff.rfl
lemma mem_symSq {t : V ⊗[k] V} : t ∈ symSq L ↔ comm k V V t = t := Iff.rfl

variable [CharZero k]

/-- `V ⊗ V = Λ²V ⊕ Sym²V`. -/
theorem isCompl_altSq_symSq : IsCompl (altSq L) (symSq L) := by
  have h2 := two_ne (k := k)
  constructor
  · rw [← LieSubmodule.disjoint_toSubmodule, Submodule.disjoint_def]
    intro t h1 h3
    have h4 : (2 : k) • t = 0 := by
      have h5 : -t = t := (mem_altSq.1 h1).symm.trans (mem_symSq.1 h3)
      rw [two_smul]
      nth_rw 1 [← h5]
      exact neg_add_cancel t
    exact (smul_eq_zero.1 h4).resolve_left h2
  · rw [← LieSubmodule.codisjoint_toSubmodule, codisjoint_iff, eq_top_iff]
    rintro t -
    refine Submodule.mem_sup.2 ⟨(2⁻¹ : k) • (t - comm k V V t), ?_,
      (2⁻¹ : k) • (t + comm k V V t), ?_, ?_⟩
    · change comm k V V _ = -_
      rw [map_smul, map_sub, TensorProduct.comm_comm]; module
    · change comm k V V _ = _
      rw [map_smul, map_add, TensorProduct.comm_comm]; module
    · match_scalars <;> field_simp <;> norm_num

/-! ### The identification with operators -/

section Operators

variable [FiniteDimensional k V] {A : MetricAlgebra k V} (hB : A.B.Nondegenerate)

/-- `x ⊗ y ↦ B(x, ·) y`, a linear isomorphism `V ⊗ V ≃ End V`. -/
noncomputable def tensorEnd : V ⊗[k] V ≃ₗ[k] Module.End k V :=
  (TensorProduct.congr (A.B.toDual hB) (LinearEquiv.refl k V)).trans (dualTensorHomEquiv k V V)

omit [CharZero k] in
lemma tensorEnd_tmul (x y z : V) : tensorEnd hB (x ⊗ₜ y) z = A.B x z • y := by
  simp [tensorEnd, dualTensorHomEquiv, LinearMap.BilinForm.toDual_def]

omit [CharZero k] in
/-- The antisymmetric tensor `y ⊗ x - x ⊗ y` is the operator `x ∧ y` of (19). -/
lemma tensorEnd_wedge (x y : V) : tensorEnd hB (y ⊗ₜ x - x ⊗ₜ y) = A.wedge x y := by
  refine LinearMap.ext fun z => ?_
  rw [map_sub, LinearMap.sub_apply, tensorEnd_tmul, tensorEnd_tmul]; rfl

omit [CharZero k] in
/-- An operator `X` of `so(V, B)` acts on `V ⊗ V = End V` by the commutator. -/
lemma tensorEnd_act {X : Module.End k V} (hX : X ∈ A.so) (t : V ⊗[k] V) :
    tensorEnd hB (act X t) = ⁅X, tensorEnd hB t⁆ := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    refine LinearMap.ext fun z => ?_
    rw [act_tmul, map_add, LinearMap.add_apply, tensorEnd_tmul, tensorEnd_tmul, Ring.lie_def,
      LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, tensorEnd_tmul,
      tensorEnd_tmul, map_smul, MetricAlgebra.mem_so.1 hX]
    module
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, lie_add]

omit [CharZero k] in
lemma form_tensorEnd (t : V ⊗[k] V) (z w : V) :
    A.B (tensorEnd hB t z) w = A.B z (tensorEnd hB (comm k V V t) w) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.comm_tmul, tensorEnd_tmul, tensorEnd_tmul, map_smul, map_smul,
      LinearMap.smul_apply, A.symm z x, smul_eq_mul, smul_eq_mul, mul_comm]
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, hs, ht]

omit [CharZero k] in
/-- Under `V ⊗ V = End V` the antisymmetric tensors are the elements of `so(V, B)`. -/
theorem tensorEnd_mem_so (t : V ⊗[k] V) : tensorEnd hB t ∈ A.so ↔ t ∈ altSq L := by
  rw [MetricAlgebra.mem_so, mem_altSq]
  constructor
  · intro h
    refine (tensorEnd hB).injective (LinearMap.ext fun w => ?_)
    refine sub_eq_zero.1 (MetricAlgebra.eq_zero hB fun z => ?_)
    have h1 := h z w
    rw [form_tensorEnd] at h1
    rw [A.symm, map_sub, h1, map_neg, LinearMap.neg_apply, map_neg, sub_self]
  · intro h z w
    rw [form_tensorEnd, h, map_neg, LinearMap.neg_apply, map_neg]

include hB

/-- `dim Λ²V = n(n-1)/2`. -/
theorem finrank_altSq : finrank k (altSq L) = finrank k V * (finrank k V - 1) / 2 := by
  have h1 : (altSq L).toSubmodule.map (tensorEnd hB).toLinearMap = A.so.toSubmodule := by
    ext X
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (tensorEnd_mem_so hB t).2 ht
    · intro hX
      refine ⟨(tensorEnd hB).symm X, (tensorEnd_mem_so (L := L) hB _).1 ?_, ?_⟩
      · rw [LinearEquiv.apply_symm_apply]; exact hX
      · exact (tensorEnd hB).apply_symm_apply X
  have h2 : finrank k (altSq L) = finrank k A.so := by
    have h3 := LinearEquiv.finrank_map_eq (tensorEnd hB) (altSq L).toSubmodule
    rw [h1] at h3
    exact h3.symm
  have h4 := MetricAlgebra.finrank_so (E := A) hB
  rw [h2]
  rcases Nat.eq_zero_or_pos (finrank k V) with h0 | h0
  · rw [h0] at h4 ⊢
    simp only [Nat.cast_zero, zero_mul, zero_div] at h4
    exact_mod_cast h4
  · have h5 : ((finrank k A.so * 2 : ℕ) : k) = ((finrank k V * (finrank k V - 1) : ℕ) : k) := by
      push_cast [Nat.cast_sub h0]
      rw [h4, div_mul_cancel₀ _ (two_ne (k := k))]
    have h6 : finrank k A.so * 2 = finrank k V * (finrank k V - 1) := by exact_mod_cast h5
    omega

/-- `dim Sym²V = n(n+1)/2`. -/
theorem finrank_symSq : finrank k (symSq L) = finrank k V * (finrank k V + 1) / 2 := by
  have h1 := Submodule.finrank_add_eq_of_isCompl
    (LieSubmodule.isCompl_toSubmodule.2 (isCompl_altSq_symSq (L := L)))
  have h2 : finrank k (altSq L).toSubmodule = _ := finrank_altSq (L := L) hB
  rw [h2, Module.finrank_tensorProduct] at h1
  change finrank k (symSq L).toSubmodule = _
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self (finrank k V)
  rcases Nat.eq_zero_or_pos (finrank k V) with h0 | h0
  · rw [h0] at h1 ⊢; simpa using h1
  · obtain ⟨n, hn⟩ : ∃ n, finrank k V = n + 1 := ⟨finrank k V - 1, by omega⟩
    obtain ⟨m', hm'⟩ := Nat.even_mul_succ_self n
    rw [hn] at h1 hm ⊢
    have e1 : (n + 1) * (n + 1 - 1) = m' + m' := by rw [← hm']; simp; ring
    have e2 : (n + 1) * (n + 1) + (n + 1) * (n + 1 - 1) = 2 * ((n + 1) * (n + 1)) - (n + 1) := by
      simp only [Nat.add_sub_cancel]
      zify [show n + 1 ≤ 2 * ((n + 1) * (n + 1)) by nlinarith]
      ring
    have e3 : (n + 1) * (n + 1 + 1) = (n + 1) * (n + 1) + (n + 1) := by ring
    have e4 : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
    have e5 : (n + 1) * (n + 1 - 1) = (n + 1) * n := by simp
    rw [e3]
    rw [e5] at h1 e1
    omega

end Operators

end EiconalAlgebra.TwoTensor
