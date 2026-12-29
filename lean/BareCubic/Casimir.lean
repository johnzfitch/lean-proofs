/-
Section 13 of "Eiconal Algebras in Dimension Twenty-Six": the Casimir operators that the proof of
Theorem 13.1 uses.

Let `t` be a symmetric invariant bilinear form on a finite-dimensional Lie algebra `L`. Two families
`b` and `c` in `L` are dual for `t` (`IsDual`) if `∑ t(x, c_i) b_i = x = ∑ t(b_i, x) c_i` for all
`x`. A sum `∑ f(b_i, c_i)` with a bilinear map `f` does not depend on the choice of the dual
families. The Casimir operator of a module `M` is `Ω_M = ∑ b_i c_i`. It commutes with `L` and with
all homomorphisms of modules. The file has the formulas for the dual module, for a tensor product
and for `End M`, and the traces that are needed later.
-/
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace

namespace BareCubic

open Module LieModule TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L ι ι' : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι] [Fintype ι']

/-! ### Dual families -/

/-- The families `b` and `c` in `L` are dual for the bilinear form `t`. They need not be bases, but
each of them spans `L`. -/
structure IsDual (t : LinearMap.BilinForm k L) (b c : ι → L) : Prop where
  left : ∀ x, ∑ i, t x (c i) • b i = x
  right : ∀ x, ∑ i, t (b i) x • c i = x

/-- A nondegenerate form on a finite-dimensional Lie algebra has dual families. -/
theorem exists_isDual [FiniteDimensional k L] (t : LinearMap.BilinForm k L) (ht : t.Nondegenerate) :
    ∃ b c : Fin (finrank k L) → L, IsDual t b c := by
  classical
  let c := finBasis k L
  let b := t.dualBasis ht c
  refine ⟨b, c, fun x => ?_, fun x => ?_⟩
  · conv_rhs => rw [← b.sum_repr x]
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.BilinForm.dualBasis_repr_apply]
  · conv_rhs => rw [← c.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    conv_lhs => rw [← c.sum_repr x]
    simp only [map_sum, map_smul, b, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

namespace IsDual

variable {t : LinearMap.BilinForm k L} {b c : ι → L} {b' c' : ι' → L}
  {P : Type*} [AddCommGroup P] [Module k P]

lemma symm (h : IsDual t b c) (hs : ∀ x y, t x y = t y x) : IsDual t c b :=
  ⟨fun x => by simpa only [hs x] using h.right x, fun x => by simpa only [hs _ x] using h.left x⟩

/-- The sum `∑ f(b_i, c_i)` does not depend on the dual families. -/
theorem sum_eq (h : IsDual t b c) (h' : IsDual t b' c') (f : L →ₗ[k] L →ₗ[k] P) :
    ∑ i, f (b i) (c i) = ∑ j, f (b' j) (c' j) := by
  calc ∑ i, f (b i) (c i) = ∑ i, ∑ j, t (b i) (c' j) • f (b' j) (c i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← h'.left (b i)]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    _ = ∑ j, ∑ i, t (b i) (c' j) • f (b' j) (c i) := Finset.sum_comm
    _ = ∑ j, f (b' j) (c' j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [← h.right (c' j)]
        simp only [map_sum, map_smul]

/-- The two families can be exchanged in `∑ f(b_i, c_i)`, if `t` is symmetric. -/
lemma sum_swap (h : IsDual t b c) (hs : ∀ x y, t x y = t y x) (f : L →ₗ[k] L →ₗ[k] P) :
    ∑ i, f (c i) (b i) = ∑ i, f (b i) (c i) := (h.symm hs).sum_eq h f

/-- The tensor `∑ b_i ⊗ c_i` is invariant, if `t` is invariant. -/
theorem sum_lie (h : IsDual t b c) (hi : t.lieInvariant L)
    (f : L →ₗ[k] L →ₗ[k] P) (x : L) :
    ∑ i, f ⁅x, b i⁆ (c i) = - ∑ i, f (b i) ⁅x, c i⁆ := by
  calc ∑ i, f ⁅x, b i⁆ (c i) = ∑ i, ∑ j, t ⁅x, b i⁆ (c j) • f (b j) (c i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← h.left ⁅x, b i⁆]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    _ = ∑ j, ∑ i, t ⁅x, b i⁆ (c j) • f (b j) (c i) := Finset.sum_comm
    _ = ∑ j, - f (b j) ⁅x, c j⁆ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [← h.right ⁅x, c j⁆]
        simp only [map_sum, map_smul, hi x, neg_smul, Finset.sum_neg_distrib]
    _ = _ := Finset.sum_neg_distrib _

/-- The trace of an operator on `L` in dual families. -/
theorem trace_eq [FiniteDimensional k L] (h : IsDual t b c) (A : Module.End k L) :
    LinearMap.trace k L A = ∑ i, t (A (b i)) (c i) := by
  have h1 : A = ∑ i, (t.flip (c i)).smulRight (A (b i)) := by
    refine LinearMap.ext fun x => ?_
    conv_lhs => rw [← h.left x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smulRight_apply]
    rfl
  conv_lhs => rw [h1]
  simp only [map_sum, LinearMap.trace_smulRight]
  rfl

lemma sum_form [FiniteDimensional k L] (h : IsDual t b c) :
    ∑ i, t (b i) (c i) = (finrank k L : k) := by
  rw [← LinearMap.trace_one k L, h.trace_eq]
  rfl

end IsDual

/-! ### The Casimir operator -/

section Casimir

variable (k) (b c : ι → L) (M N : Type*) [AddCommGroup M] [Module k M] [LieRingModule L M]
  [LieModule k L M] [AddCommGroup N] [Module k N] [LieRingModule L N] [LieModule k L N]

/-- The Casimir operator `Ω_M = ∑ b_i c_i` of the module `M`. -/
def casimir : Module.End k M := ∑ i, toEnd k L M (b i) * toEnd k L M (c i)

/-- The operator `ψ = ∑ b_i ⊗ c_i` on `M ⊗ N`. -/
def psi : Module.End k (M ⊗[k] N) :=
  ∑ i, TensorProduct.map (toEnd k L M (b i)) (toEnd k L N (c i))

variable {M N}

lemma casimir_apply (m : M) : casimir k b c M m = ∑ i, ⁅b i, ⁅c i, m⁆⁆ := by
  simp only [casimir, LinearMap.sum_apply, Module.End.mul_apply, toEnd_apply_apply]

lemma psi_tmul (m : M) (n : N) : psi k b c M N (m ⊗ₜ n) = ∑ i, ⁅b i, m⁆ ⊗ₜ[k] ⁅c i, n⁆ := by
  simp only [psi, LinearMap.sum_apply, TensorProduct.map_tmul, toEnd_apply_apply]

variable {k b c}

lemma map_casimir (f : M →ₗ⁅k,L⁆ N) (m : M) : f (casimir k b c M m) = casimir k b c N (f m) := by
  simp only [casimir_apply, map_sum, LieModuleHom.map_lie]

variable {t : LinearMap.BilinForm k L}

/-- The bilinear map `(x, y) ↦ φ(x) φ(y)` for the action `φ` on `M`. -/
def actMul (M : Type*) [AddCommGroup M] [Module k M] [LieRingModule L M]
    [LieModule k L M] : L →ₗ[k] L →ₗ[k] Module.End k M :=
  (LinearMap.mul k (Module.End k M)).compl₁₂ (toEnd k L M).toLinearMap (toEnd k L M).toLinearMap

omit [Fintype ι] in
lemma actMul_apply (x y : L) (m : M) : actMul (k := k) M x y m = ⁅x, ⁅y, m⁆⁆ := rfl

lemma casimir_eq : casimir k b c M = ∑ i, actMul M (b i) (c i) := rfl

/-- The Casimir operator depends only on the form `t`. -/
theorem casimir_eq_casimir {b' c' : ι' → L} (h : IsDual t b c) (h' : IsDual t b' c') :
    casimir k b c M = casimir k b' c' M := h.sum_eq h' (actMul M)

lemma casimir_swap (h : IsDual t b c) (hs : ∀ x y, t x y = t y x) :
    casimir k c b M = casimir k b c M := h.sum_swap hs (actMul M)

/-- The Casimir operator commutes with the action of `L`. -/
theorem lie_casimir (h : IsDual t b c) (hi : t.lieInvariant L) (x : L) (m : M) :
    ⁅x, casimir k b c M m⁆ = casimir k b c M ⁅x, m⁆ := by
  have h1 := LinearMap.congr_fun (h.sum_lie hi (actMul M) x) m
  simp only [LinearMap.sum_apply, LinearMap.neg_apply, actMul_apply] at h1
  rw [casimir_apply, casimir_apply, lie_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have h2 : ∀ i, ⁅x, ⁅b i, ⁅c i, m⁆⁆⁆ - ⁅b i, ⁅c i, ⁅x, m⁆⁆⁆ =
      ⁅⁅x, b i⁆, ⁅c i, m⁆⁆ + ⁅b i, ⁅⁅x, c i⁆, m⁆⁆ := fun i => by
    rw [leibniz_lie x (b i), leibniz_lie x (c i), lie_add]
    abel
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, h1, neg_add_cancel]

/-- The Casimir operator as a homomorphism of modules. -/
def casimirHom (h : IsDual t b c) (hi : t.lieInvariant L) (M : Type*)
    [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M] : M →ₗ⁅k,L⁆ M :=
  { casimir k b c M with map_lie' := fun {x m} => (lie_casimir h hi x m).symm }

/-- An operator that commutes with `L` commutes with the Casimir operator. -/
lemma commute_casimir {A : Module.End k M} (hA : ∀ x : L, ∀ m, A ⁅x, m⁆ = ⁅x, A m⁆) :
    Commute A (casimir k b c M) := by
  refine LinearMap.ext fun m => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, casimir_apply, casimir_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hA, hA]

/-- On the dual module the Casimir operator is the transposed operator. -/
lemma casimir_dual (h : IsDual t b c) (hs : ∀ x y, t x y = t y x) (f : Module.Dual k M) (m : M) :
    casimir k b c (Module.Dual k M) f m = f (casimir k b c M m) := by
  rw [← casimir_swap h hs, casimir_apply, casimir_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Module.Dual.lie_apply, Module.Dual.lie_apply, neg_neg]

/-- The Casimir operator of a tensor product: `Ω_{M ⊗ N} = Ω_M ⊗ 1 + 1 ⊗ Ω_N + 2 ψ`. -/
theorem casimir_tensor (h : IsDual t b c) (hs : ∀ x y, t x y = t y x) :
    casimir k b c (M ⊗[k] N) = TensorProduct.map (casimir k b c M) LinearMap.id +
      TensorProduct.map LinearMap.id (casimir k b c N) + (2 : k) • psi k b c M N := by
  have h1 := h.sum_swap hs ((TensorProduct.mapBilinear (.id k) M N M N).compl₁₂
    (toEnd k L M).toLinearMap (toEnd k L N).toLinearMap)
  refine TensorProduct.ext' fun m n => ?_
  have h2 := LinearMap.congr_fun h1 (m ⊗ₜ n)
  simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, TensorProduct.mapBilinear_apply,
    TensorProduct.map_tmul, LieHom.coe_toLinearMap, toEnd_apply_apply] at h2
  simp only [LinearMap.add_apply, casimir_apply, psi_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.LieModule.lie_tmul_right, lie_add,
    Finset.sum_add_distrib, TensorProduct.sum_tmul, TensorProduct.tmul_sum, h2, two_smul]
  abel

/-- The Casimir operator of `End M`: `Ω(A) = Ω_M A + A Ω_M - 2 ∑ b_i A c_i`. -/
theorem casimir_end (h : IsDual t b c) (hs : ∀ x y, t x y = t y x) (A : Module.End k M) :
    casimir k b c (Module.End k M) A = casimir k b c M * A + A * casimir k b c M -
      (2 : k) • ∑ i, toEnd k L M (b i) * A * toEnd k L M (c i) := by
  let f : L →ₗ[k] L →ₗ[k] Module.End k M :=
    (LinearMap.mul k (Module.End k M)).compl₁₂
      ((LinearMap.mulRight k A).comp (toEnd k L M).toLinearMap) (toEnd k L M).toLinearMap
  have h1 : ∑ i, toEnd k L M (c i) * A * toEnd k L M (b i) =
      ∑ i, toEnd k L M (b i) * A * toEnd k L M (c i) := h.sum_swap hs f
  have h2 : casimir k b c (Module.End k M) A = ∑ i, (toEnd k L M (b i) * toEnd k L M (c i) * A -
      toEnd k L M (b i) * A * toEnd k L M (c i) - toEnd k L M (c i) * A * toEnd k L M (b i) +
      A * (toEnd k L M (c i) * toEnd k L M (b i))) := by
    rw [casimir_apply]
    refine Finset.sum_congr rfl fun i _ => LinearMap.ext fun m => ?_
    simp only [LieHom.lie_apply, lie_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Module.End.mul_apply, toEnd_apply_apply]
    abel
  rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h1]
  change casimir k b c M * A - _ - _ + A * casimir k c b M = _
  rw [casimir_swap h hs, two_smul]
  abel

end Casimir

end BareCubic
