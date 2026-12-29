/-
"Albert 27", auxiliary facts for Propositions 5.4, 7.5 and Theorem 7.8.

The space `Sym² W` is taken as the space of the symmetric tensors in `W ⊗ W`; its dimension is
`d(d+1)/2`. For a symmetric nondegenerate form on `W` a tensor `x ⊗ y` is the operator
`z ↦ B(y,z) x`; the symmetric tensors are the self-adjoint operators, and an isometry `g ⊗ g` acts
on operators by conjugation.

`zonal` is the irreducibility criterion used for the modules of dimension 126, 273 and 324. Let `K`
be a real space with a positive definite form and a group of isometries, and `ℓ` a linear form on
`K`. If no vector other than 0 is killed by all `ℓ ∘ g`, and no vector other than 0 is killed by
`ℓ` and fixed by all `g` with `ℓ ∘ g = ℓ`, then `K` has no invariant subspace. Proof: in an
invariant subspace `U ≠ 0` the vector that represents `ℓ` on `U` is not 0 and is fixed by the
stabilizer of `ℓ`; so is the one in the orthogonal complement of `U`, and by the second condition
the two are proportional.
-/
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Data.Sym.Card
import Mathlib.RepresentationTheory.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Albert27

open Module (Basis finrank)
open TensorProduct

section Dim

variable (k W : Type*) [Field k] [AddCommGroup W] [Module k W]

/-- The symmetric tensors in `W ⊗ W`: this is `Sym² W`. -/
def symTensor : Submodule k (W ⊗[k] W) :=
  LinearMap.ker ((TensorProduct.comm k W W).toLinearMap - LinearMap.id)

variable {k W}

lemma mem_symTensor {t : W ⊗[k] W} : t ∈ symTensor k W ↔ TensorProduct.comm k W W t = t := by
  rw [symTensor, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl

lemma add_comm_mem (t : W ⊗[k] W) : t + TensorProduct.comm k W W t ∈ symTensor k W := by
  rw [mem_symTensor, map_add]
  have : TensorProduct.comm k W W (TensorProduct.comm k W W t) = t :=
    (TensorProduct.comm k W W).symm_apply_apply t
  rw [this, add_comm]

section Basis

variable {ι : Type*} (b : Basis ι k W)

lemma repr_comm (t : W ⊗[k] W) (i j : ι) :
    (b.tensorProduct b).repr (TensorProduct.comm k W W t) (i, j) =
      (b.tensorProduct b).repr t (j, i) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

lemma repr_equivFun_symm [Finite ι] (f : ι × ι → k) (p : ι × ι) :
    (b.tensorProduct b).repr ((b.tensorProduct b).equivFun.symm f) p = f p := by
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

lemma repr_symm_of_mem {t : W ⊗[k] W} (ht : t ∈ symTensor k W) (i j : ι) :
    (b.tensorProduct b).repr t (i, j) = (b.tensorProduct b).repr t (j, i) := by
  conv_lhs => rw [← mem_symTensor.1 ht, repr_comm]

variable [Fintype ι] [DecidableEq ι]

/-- A symmetric tensor is given by a function on the unordered pairs of basis vectors. -/
noncomputable def symTensorEquiv : symTensor k W ≃ₗ[k] (Sym2 ι → k) where
  toFun t := Sym2.lift ⟨fun i j => (b.tensorProduct b).repr t.1 (i, j),
    fun i j => repr_symm_of_mem b t.2 i j⟩
  map_add' s t := by
    funext z; induction z with | _ i j => simp
  map_smul' a t := by
    funext z; induction z with | _ i j => simp
  invFun f := ⟨(b.tensorProduct b).equivFun.symm fun p => f s(p.1, p.2), by
    rw [mem_symTensor]
    refine (b.tensorProduct b).ext_elem fun p => ?_
    rw [show p = (p.1, p.2) from rfl, repr_comm, repr_equivFun_symm, repr_equivFun_symm]
    exact congrArg f Sym2.eq_swap⟩
  left_inv t := by
    refine Subtype.ext ((b.tensorProduct b).ext_elem fun p => ?_)
    exact repr_equivFun_symm b _ p
  right_inv f := by
    funext z
    induction z with
    | _ i j => exact repr_equivFun_symm b _ (i, j)

end Basis

/-- `dim Sym² W = d(d+1)/2`. -/
theorem finrank_symTensor [FiniteDimensional k W] :
    2 * finrank k (symTensor k W) = finrank k W * (finrank k W + 1) := by
  have h := (symTensorEquiv (Module.finBasis k W)).finrank_eq
  rw [h, Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (finrank k W + 1)]
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd

end Dim

/-! ### Tensors as operators -/

section Op

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W] (B : LinearMap.BilinForm k W)

/-- The operator `z ↦ B(y,z) x` of a tensor `x ⊗ y`. -/
noncomputable def op : W ⊗[k] W →ₗ[k] Module.End k W :=
  TensorProduct.lift (LinearMap.mk₂ k (fun x y => (B y).smulRight x)
    (fun x x' y => by ext z; simp) (fun a x y => by
      ext z; simp only [LinearMap.smulRight_apply, LinearMap.smul_apply]; exact smul_comm _ _ _)
    (fun x y y' => by ext z; simp [add_smul]) (fun a x y => by
      ext z; simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
        mul_smul]))

lemma op_tmul (x y z : W) : op B (x ⊗ₜ y) z = B y z • x := by simp [op]

/-- An isometry acts on the operators by conjugation. -/
lemma op_map {g : W →ₗ[k] W} (hg : ∀ x y, B (g x) (g y) = B x y) (t : W ⊗[k] W) (z : W) :
    op B (TensorProduct.map g g t) (g z) = g (op B t z) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [TensorProduct.map_tmul, op_tmul, op_tmul, hg, map_smul]
  | add s t hs ht =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hs, ht, map_add]

/-- The transposed tensor gives the adjoint operator. -/
lemma op_comm (hB : ∀ x y, B x y = B y x) (t : W ⊗[k] W) (x y : W) :
    B (op B (TensorProduct.comm k W W t) x) y = B x (op B t y) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.comm_tmul, op_tmul, op_tmul, map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, hB x u, mul_comm]
  | add s t hs ht =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
      LinearMap.add_apply, hs, ht]

lemma op_self_adjoint (hB : ∀ x y, B x y = B y x) {t : W ⊗[k] W} (ht : t ∈ symTensor k W)
    (x y : W) : B (op B t x) y = B x (op B t y) := by
  conv_lhs => rw [← mem_symTensor.1 ht]
  exact op_comm B hB t x y

variable [FiniteDimensional k W]

/-- The value on `t` of the linear map given by `(x,y) ↦ B(Lx,y)` is a trace. -/
lemma lift_eq_trace (hB : ∀ x y, B x y = B y x) (L : Module.End k W) (f : W →ₗ[k] W →ₗ[k] k)
    (hf : ∀ x y, f x y = B (L x) y) (t : W ⊗[k] W) :
    TensorProduct.lift f t = LinearMap.trace k W (L * op B t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    have h : L * op B (x ⊗ₜ y) = (B y).smulRight (L x) := by
      ext z
      rw [Module.End.mul_apply, op_tmul, map_smul]; rfl
    rw [h, LinearMap.trace_smulRight, TensorProduct.lift.tmul, hf, hB]
  | add s t hs ht => rw [map_add, map_add, mul_add, map_add, hs, ht]

lemma op_injective (hB : B.Nondegenerate) : Function.Injective (op B) := by
  have h : op B = (dualTensorHom k W W) ∘ₗ (TensorProduct.map B LinearMap.id) ∘ₗ
      (TensorProduct.comm k W W).toLinearMap := by
    ext x y z
    simp [op_tmul]
  rw [h]
  have h1 : Function.Injective (TensorProduct.map B (LinearMap.id : W →ₗ[k] W)) :=
    (TensorProduct.congr (B.toDual hB) (LinearEquiv.refl k W)).injective
  have h2 : Function.Injective (dualTensorHom k W W) := (dualTensorHomEquiv k W W).injective
  exact h2.comp (h1.comp (TensorProduct.comm k W W).injective)

end Op

/-! ### An irreducibility criterion -/

section Zonal

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Let a group act by isometries on a space `K` with a positive definite form, and let `ℓ` be a
linear form such that (1) a vector killed by all `ℓ ∘ g` is 0, and (2) a vector killed by `ℓ` and
fixed by all `g` with `ℓ ∘ g = ℓ` is 0. Then `K` has no invariant subspace other than 0 and `K`. -/
theorem zonal {Γ : Type*} [Group Γ] (ρ : Representation ℝ Γ M) (K : Submodule ℝ M)
    [FiniteDimensional ℝ K] (β : LinearMap.BilinForm ℝ M) (hs : ∀ s t, β s t = β t s)
    (hp : ∀ t ∈ K, t ≠ 0 → 0 < β t t) (hK : ∀ g, ∀ t ∈ K, ρ g t ∈ K)
    (hβ : ∀ g, ∀ s ∈ K, ∀ t ∈ K, β (ρ g s) (ρ g t) = β s t) (ℓ : M →ₗ[ℝ] ℝ)
    (h1 : ∀ t ∈ K, (∀ g, ℓ (ρ g t) = 0) → t = 0)
    (h2 : ∀ t ∈ K, (∀ g, (∀ s ∈ K, ℓ (ρ g s) = ℓ s) → ρ g t = t) → ℓ t = 0 → t = 0)
    (U : Submodule ℝ M) (hU : U ≤ K) (hinv : ∀ g, ∀ t ∈ U, ρ g t ∈ U) : U = ⊥ ∨ U = K := by
  have hinv' : ∀ g t, ρ g (ρ g⁻¹ t) = t := fun g t => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  -- the vector of an invariant subspace that represents `ℓ`
  have key : ∀ S : Submodule ℝ M, S ≤ K → (∀ g, ∀ t ∈ S, ρ g t ∈ S) → S ≠ ⊥ →
      ∃ z ∈ S, z ≠ 0 ∧ ∀ g, (∀ s ∈ K, ℓ (ρ g s) = ℓ s) → ρ g z = z := by
    intro S hS hg hS0
    have := Submodule.finiteDimensional_of_le hS
    have hB : (β.restrict S).Nondegenerate := by
      have h : ∀ x : S, (∀ y, β.restrict S x y = 0) → x = 0 := fun x h => by
        by_contra h0
        exact (hp x (hS x.2) fun h3 => h0 (Subtype.ext h3)).ne' (h x)
      exact ⟨h, fun x h3 => h x fun y => (hs x y).trans (h3 y)⟩
    obtain ⟨z, hz⟩ : ∃ z : S, ∀ t : S, β z t = ℓ t :=
      ⟨((β.restrict S).toDual hB).symm (ℓ.domRestrict S), fun t => by
        have h := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) (ℓ.domRestrict S) t
        exact h⟩
    refine ⟨z, z.2, fun h0 => hS0 ?_, fun g hg1 => ?_⟩
    · rw [eq_bot_iff]
      intro t ht
      refine (Submodule.mem_bot ℝ).2 (h1 t (hS ht) fun g => ?_)
      have h := hz ⟨ρ g t, hg g t ht⟩
      rw [h0, map_zero, LinearMap.zero_apply] at h
      exact h.symm
    · have h3 : ∀ t ∈ S, β (ρ g z) t = β z t := fun t ht => by
        have h4 := hz ⟨_, hg g⁻¹ t ht⟩
        have h5 := hz ⟨t, ht⟩
        have h6 := hg1 _ (hK g⁻¹ t (hS ht))
        rw [hinv'] at h6
        rw [show β z t = ℓ t from h5, h6, ← show β z (ρ g⁻¹ t) = ℓ (ρ g⁻¹ t) from h4,
          ← hβ g z (hS z.2) _ (hK _ _ (hS ht)), hinv']
      have h4 : ρ g z - z ∈ S := sub_mem (hg g z z.2) z.2
      by_contra h5
      refine (hp _ (hS h4) (sub_ne_zero.2 h5)).ne' ?_
      rw [LinearMap.BilinForm.sub_left]
      rw [h3 _ h4, sub_self]
  by_cases hU0 : U = ⊥
  · exact Or.inl hU0
  refine Or.inr ?_
  by_contra hne
  -- the orthogonal complement of `U` in `K`
  let U' : Submodule ℝ M := K ⊓ β.orthogonal U
  have hU'0 : U' ≠ ⊥ := by
    intro h0
    refine hne (le_antisymm hU fun x hx => ?_)
    have := Submodule.finiteDimensional_of_le hU
    have hB : (β.restrict U).Nondegenerate := by
      have h : ∀ x : U, (∀ y, β.restrict U x y = 0) → x = 0 := fun x h => by
        by_contra h0
        exact (hp x (hU x.2) fun h3 => h0 (Subtype.ext h3)).ne' (h x)
      exact ⟨h, fun x h3 => h x fun y => (hs x y).trans (h3 y)⟩
    let z : U := ((β.restrict U).toDual hB).symm ((β x).domRestrict U)
    have hz : ∀ t : U, β z t = β x t := fun t =>
      LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) ((β x).domRestrict U) t
    have h3 : x - z ∈ U' := by
      refine ⟨sub_mem hx (hU z.2), LinearMap.BilinForm.mem_orthogonal_iff.2 fun t ht => ?_⟩
      change β t (x - z) = 0
      rw [hs, map_sub, LinearMap.sub_apply, hz ⟨t, ht⟩, sub_self]
    rw [h0, Submodule.mem_bot, sub_eq_zero] at h3
    exact h3 ▸ z.2
  have hU' : ∀ g, ∀ t ∈ U', ρ g t ∈ U' := fun g t ht => by
    refine ⟨hK g t ht.1, LinearMap.BilinForm.mem_orthogonal_iff.2 fun s hs' => ?_⟩
    change β s (ρ g t) = 0
    rw [← hinv' g s, hβ g _ (hK _ _ (hU hs')) t ht.1]
    exact LinearMap.BilinForm.mem_orthogonal_iff.1 ht.2 _ (hinv _ _ hs')
  obtain ⟨z, hz, hz0, hzg⟩ := key U hU hinv hU0
  obtain ⟨z', hz', hz0', hzg'⟩ := key U' inf_le_left hU' hU'0
  have h3 : ℓ z' • z - ℓ z • z' = 0 := by
    refine h2 _ (sub_mem (K.smul_mem _ (hU hz)) (K.smul_mem _ hz'.1)) (fun g hg => ?_) ?_
    · rw [map_sub, map_smul, map_smul, hzg g hg, hzg' g hg]
    · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have h4 : β z z' = 0 := LinearMap.BilinForm.mem_orthogonal_iff.1 hz'.2 z hz
  have h5 : ℓ z' = 0 := by
    have h6 := congrArg (β z) h3
    rw [map_sub, map_smul, map_smul, h4, smul_zero, sub_zero, map_zero, smul_eq_mul] at h6
    exact (mul_eq_zero.1 h6).resolve_right (hp z (hU hz) hz0).ne'
  exact hz0' (h2 z' hz'.1 hzg' h5)

end Zonal

end Albert27
