/-
"Eiconal Algebras in Dimension Twenty-Six", Remark 10.1 (Why the coefficients are what they are),
the part about the Casimir operator. Let `B` be a nondegenerate symmetric form on `V`, `n = dim V`,
over a field of characteristic zero.

The Casimir operator of a representation `π` of `so(V, B)` is `-∑ π(X_a) π(X^a)` for a basis `X_a`
and its dual basis `X^a` for the form `⟨x ∧ y, z ∧ w⟩ = B(x,z) B(y,w) - B(x,w) B(y,z)` of (20). The
sign makes the eigenvalue on `V` positive. It is `-½ ∑_{i,j} π(e_i ∧ e_j) π(e^i ∧ e^j)`.

The file proves that it is `n - 1` on `V` and `d (d + n - 2)` on the harmonic tensors of degree `d`,
the symmetric `d`-linear forms on `V` all of whose contractions with `B` vanish. For the cubic
tensor `c = h + c_tr` it is `3(n+1)` on `h` and `n - 1` on `c_tr`, and `Tr(D_c* D_c)` is the
contraction of `c` with its image under the Casimir operator.
-/
import EiconalAlgebra.Projectors
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open Function (update)
open MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-! ### Tensors of degree `d` -/

/-- The `d`-linear forms on `V`. -/
abbrev Ten (k V : Type*) [Field k] [AddCommGroup V] [Module k V] (d : ℕ) : Type _ :=
  MultilinearMap k (fun _ : Fin d => V) k

variable {d : ℕ}

/-- The action of an operator `X` on `d`-linear forms,
`(X·t)(v_1,...,v_d) = -∑_s t(v_1,...,X v_s,...,v_d)`. -/
def tensorAct (d : ℕ) : Module.End k V →ₗ[k] Module.End k (Ten k V d) :=
  -∑ s, (MultilinearMap.compLinearMapMultilinear (R := k) (ι := Fin d) (M₁ := fun _ => V)
    (M₁' := fun _ => V) (M₂ := k)).toLinearMap (fun _ => LinearMap.id) s

lemma tensorAct_apply (X : Module.End k V) (t : Ten k V d) (v : Fin d → V) :
    tensorAct d X t v = -∑ s, t (update v s (X (v s))) := by
  simp only [tensorAct, LinearMap.neg_apply, LinearMap.sum_apply, neg_apply,
    sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  change t (fun i => (update (fun _ => LinearMap.id) s X : Fin d → Module.End k V) i (v i)) = _
  congr 1
  funext i
  by_cases h : i = s
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Two operators one after the other. -/
lemma tensorAct_act (X Y : Module.End k V) (t : Ten k V d) (v : Fin d → V) :
    tensorAct d X (tensorAct d Y t) v = ∑ s, t (update v s (Y (X (v s)))) +
      ∑ s, ∑ r, if r = s then 0 else t (update (update v s (X (v s))) r (Y (v r))) := by
  rw [tensorAct_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [tensorAct_apply, neg_neg, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    ← Finset.add_sum_erase (a := s) _ (fun r => if r = s then _ else _) (Finset.mem_univ s),
    ite_eq_left rfl, zero_add, Function.update_self, Function.update_idem]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hr), Function.update_of_ne (Finset.ne_of_mem_erase hr)]

/-- The action respects the brackets. -/
lemma tensorAct_lie (X Y : Module.End k V) :
    tensorAct d ⁅X, Y⁆ = ⁅tensorAct d X, tensorAct d Y⁆ := by
  refine LinearMap.ext fun t => MultilinearMap.ext fun v => ?_
  rw [Ring.lie_def (tensorAct d X), LinearMap.sub_apply, sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, tensorAct_act, tensorAct_act, tensorAct_apply]
  have h1 : (∑ s, ∑ r, if r = s then 0 else t (update (update v s (X (v s))) r (Y (v r)))) =
      ∑ s, ∑ r, if r = s then 0 else t (update (update v s (Y (v s))) r (X (v r))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases h : s = r
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Function.update_comm h]
  have h2 : ∀ s, t (update v s (⁅X, Y⁆ (v s))) =
      t (update v s (X (Y (v s)))) - t (update v s (Y (X (v s)))) := fun s => by
    rw [← MultilinearMap.map_update_sub]; rfl
  rw [h1]
  simp only [h2, Finset.sum_sub_distrib]
  ring

/-- The representation of `so(V, B)` on the `d`-linear forms. -/
def tensorRep (A : MetricAlgebra k V) (d : ℕ) : A.so →ₗ⁅k⁆ Module.End k (Ten k V d) :=
  { tensorAct d ∘ₗ soVal with
    map_lie' := fun {X Y} => tensorAct_lie (X : Module.End k V) (Y : Module.End k V) }

lemma tensorRep_apply (A : MetricAlgebra k V) (X : A.so) :
    tensorRep A d X = tensorAct d (X : Module.End k V) := rfl

/-- The representation of `so(V, B)` on `V`. -/
def vectorRep (A : MetricAlgebra k V) : A.so →ₗ⁅k⁆ Module.End k V := A.so.incl

/-! ### The Casimir operator -/

section Casimir

variable [CharZero k] [FiniteDimensional k V] {A : MetricAlgebra k V} (hB : A.B.Nondegenerate)
  {M : Type*} [AddCommGroup M] [Module k M]

/-- The Casimir operator of a representation `π` of `so(V, B)` for the form (20) with the sign
changed: `-∑_a π(X_a) π(X^a)` for a basis `X_a` of `so(V, B)` and its dual basis `X^a`. By
`casimir_eq_sum` it does not depend on the basis. -/
noncomputable def casimir (π : A.so →ₗ⁅k⁆ Module.End k M) : Module.End k M :=
  -∑ a, π (Module.finBasis k A.so a) *
    π (A.pair.dualBasis (MetricAlgebra.pair_nondegenerate hB) (Module.finBasis k A.so) a)

/-- A sum over dual bases of `so(V, B)`, written with the operators `e_i ∧ e_j`. -/
lemma sum_pair {κ ι N : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommGroup N] [Module k N] (X : Basis κ k A.so) (b : Basis ι k V)
    (F : A.so →ₗ[k] A.so →ₗ[k] N) :
    ∑ a, F (X a) (A.pair.dualBasis (MetricAlgebra.pair_nondegenerate hB) X a) =
      (2⁻¹ : k) • ∑ i, ∑ j, F (A.wedgeSo (b i) (b j))
        (A.wedgeSo (A.B.dualBasis hB b i) (A.B.dualBasis hB b j)) := by
  have hP := MetricAlgebra.pair_nondegenerate hB
  have e1 : ∀ Y : A.so, Y = (2⁻¹ : k) • ∑ i, ∑ j, A.pair Y
      (A.wedgeSo (A.B.dualBasis hB b i) (A.B.dualBasis hB b j)) • A.wedgeSo (b i) (b j) := by
    intro Y
    apply soVal_injective
    conv_lhs => rw [soVal_apply, so_eq_sum hB b Y.2]
    simp only [map_sum, map_smul, soVal_apply, wedgeSo_coe, pair_wedge, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring
  have e2 : ∀ Y : A.so, ∑ a, A.pair (X a) Y • A.pair.dualBasis hP X a = Y := by
    intro Y
    have h := (A.pair.dualBasis hP X).sum_repr Y
    conv_rhs => rw [← h]
    exact Finset.sum_congr rfl fun a _ => by
      rw [LinearMap.BilinForm.dualBasis_repr_apply, pair_symm]
  have e3 : ∀ a, F (X a) (A.pair.dualBasis hP X a) = (2⁻¹ : k) • ∑ i, ∑ j,
      F (A.wedgeSo (b i) (b j)) (A.pair (X a)
        (A.wedgeSo (A.B.dualBasis hB b i) (A.B.dualBasis hB b j)) • A.pair.dualBasis hP X a) := by
    intro a
    conv_lhs => rw [e1 (X a)]
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [e3, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sum, e2]

/-- `Cas = -½ ∑_{i,j} π(e_i ∧ e_j) π(e^i ∧ e^j)` for every basis `e_i` of `V`. -/
theorem casimir_eq_wedge {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V)
    (π : A.so →ₗ⁅k⁆ Module.End k M) : casimir hB π = -((2⁻¹ : k) • ∑ i, ∑ j,
      π (A.wedgeSo (b i) (b j)) * π (A.wedgeSo (A.B.dualBasis hB b i) (A.B.dualBasis hB b j))) :=
  congrArg Neg.neg (sum_pair hB (Module.finBasis k A.so) b
    ((LinearMap.mul k (Module.End k M)).compl₁₂ (π : A.so →ₗ[k] Module.End k M)
      (π : A.so →ₗ[k] Module.End k M)))

/-- The Casimir operator does not depend on the basis of `so(V, B)`. -/
theorem casimir_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Basis κ k A.so)
    (π : A.so →ₗ⁅k⁆ Module.End k M) : casimir hB π =
      -∑ a, π (X a) * π (A.pair.dualBasis (MetricAlgebra.pair_nondegenerate hB) X a) := by
  have h := sum_pair hB X (Module.finBasis k V)
    ((LinearMap.mul k (Module.End k M)).compl₁₂ (π : A.so →ₗ[k] Module.End k M)
      (π : A.so →ₗ[k] Module.End k M))
  rw [casimir_eq_wedge hB (Module.finBasis k V)]
  exact congrArg Neg.neg h.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V)

omit [CharZero k] in
/-- `∑_{i,j} (e^i ∧ e^j)(e_i ∧ e_j) x = -2(n-1) x`. -/
lemma sum_wedge_wedge (x : V) :
    ∑ i, ∑ j, A.wedge (A.B.dualBasis hB b i) (A.B.dualBasis hB b j) (A.wedge (b i) (b j) x) =
      (-(2 * ((finrank k V : k) - 1))) • x := by
  let b' := A.B.dualBasis hB b
  have hn : ∑ j, A.B (b' j) (b j) = (finrank k V : k) := by
    rw [← sum_form_self hB b]; exact Finset.sum_congr rfl fun j _ => A.symm _ _
  have h1 : ∀ i, ∑ j, A.B (b j) x • A.wedge (b' i) (b' j) (b i) = A.wedge (b' i) x (b i) :=
    fun i => by
      have h := sum_left hB b ((A.B (b i)).smulRight (b' i) - A.B (b' i) (b i) • LinearMap.id) x
      simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
        LinearMap.id_apply, A.symm (b i)] at h
      exact h
  have h2 : ∀ i, ∑ j, A.wedge (b' i) (b' j) (b j) = ((finrank k V : k) - 1) • b' i := fun i => by
    have h := sum_left' hB b LinearMap.id (b' i)
    simp only [LinearMap.id_apply] at h
    simp only [wedge_apply, Finset.sum_sub_distrib, ← Finset.sum_smul, hn]
    rw [h]; module
  have h3 : ∀ i, ∑ j, A.wedge (b' i) (b' j) (A.wedge (b i) (b j) x) =
      A.B x (b i) • b' i - A.B (b' i) (b i) • x - ((finrank k V : k) - 1) • (A.B x (b i) • b' i) :=
    fun i => by
      have h4 : ∀ j, A.wedge (b' i) (b' j) (A.wedge (b i) (b j) x) =
          A.B (b j) x • A.wedge (b' i) (b' j) (b i) -
            A.B (b i) x • A.wedge (b' i) (b' j) (b j) := fun j => by
        rw [wedge_apply A (b i), map_sub, map_smul, map_smul]
      simp only [h4, Finset.sum_sub_distrib, ← Finset.smul_sum, h1, h2]
      rw [wedge_apply, A.symm (b i) x]; module
  have h5 := sum_left' hB b LinearMap.id x
  simp only [LinearMap.id_apply] at h5
  change ∑ i, ∑ j, A.wedge (b' i) (b' j) (A.wedge (b i) (b j) x) = _
  simp only [h3, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul, hn]
  rw [h5]; module

omit [CharZero k] [FiniteDimensional k V] in
/-- `∑_{i,j} F((e_i ∧ e_j) x, (e^i ∧ e^j) y) = 2 (B(x,y) ∑_i F(e_i, e^i) - F(y, x))`. -/
lemma sum_wedge_pair {N : Type*} [AddCommGroup N] [Module k N] (F : V →ₗ[k] V →ₗ[k] N) (x y : V) :
    ∑ i, ∑ j, F (A.wedge (b i) (b j) x)
      (A.wedge (A.B.dualBasis hB b i) (A.B.dualBasis hB b j) y) =
      (2 : k) • (A.B x y • ∑ i, F (b i) (A.B.dualBasis hB b i) - F y x) := by
  let b' := A.B.dualBasis hB b
  have h1 : ∀ i, ∑ j, F (A.wedge (b i) (b j) x) (A.wedge (b' i) (b' j) y) =
      A.B x y • F (b i) (b' i) - A.B y (b' i) • F (b i) x - A.B x (b i) • F y (b' i) +
        (A.B x (b i) * A.B y (b' i)) • ∑ j, F (b j) (b' j) := fun i => by
    have e1 : ∀ j, F (A.wedge (b i) (b j) x) (A.wedge (b' i) (b' j) y) =
        (A.B x (b j) * A.B y (b' j)) • F (b i) (b' i) -
          A.B y (b' i) • (A.B x (b j) • F (b i) (b' j)) -
          A.B x (b i) • (A.B y (b' j) • F (b j) (b' i)) +
          (A.B x (b i) * A.B y (b' i)) • F (b j) (b' j) := fun j => by
      rw [wedge_apply, wedge_apply, A.symm (b j) x, A.symm (b i) x, A.symm (b' j) y,
        A.symm (b' i) y]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
      module
    have e2 : ∑ j, A.B y (b' j) • F (b j) (b' i) = F y (b' i) :=
      sum_right' hB b (F.flip (b' i)) y
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
      ← Finset.sum_smul]
    rw [sum_form hB b x y, sum_left' hB b (F (b i)) x, e2]
  have h2 : ∑ i, A.B y (b' i) • F (b i) x = F y x := sum_right' hB b (F.flip x) y
  have h3 : ∑ i, A.B x (b i) • F y (b' i) = F y x := sum_left' hB b (F y) x
  change ∑ i, ∑ j, F (A.wedge (b i) (b j) x) (A.wedge (b' i) (b' j) y) = _
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul]
  rw [h2, h3, sum_form hB b x y]; module

/-- Remark 10.1: the Casimir operator acts by `n - 1` on the vector module `V`. -/
theorem casimir_vector : casimir hB (vectorRep A) =
    ((finrank k V : k) - 1) • (1 : Module.End k V) := by
  let b := Module.finBasis k V
  let b' := A.B.dualBasis hB b
  refine LinearMap.ext fun x => ?_
  have h : ∑ i, ∑ j, A.wedge (b i) (b j) (A.wedge (b' i) (b' j) x) =
      (-(2 * ((finrank k V : k) - 1))) • x := by
    have h1 := sum_wedge_wedge hB b' x
    simp only [b', dual_dual] at h1
    exact h1
  rw [casimir_eq_wedge hB b]
  simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.one_apply]
  change -((2⁻¹ : k) • ∑ i, ∑ j, A.wedge (b i) (b j) (A.wedge (b' i) (b' j) x)) = _
  rw [h]
  match_scalars; ring

private lemma sum_rot3 {ι κ N : Type*} [Fintype ι] [Fintype κ] [AddCommGroup N]
    (f : ι → ι → κ → N) :
    ∑ i, ∑ j, ∑ s, f i j s = ∑ s, ∑ i, ∑ j, f i j s :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- The Casimir operator on a `d`-linear form `t`. The terms with two slots `s ≠ r` exchange the
arguments and contract `t` with `B`. -/
theorem casimir_tensor (t : Ten k V d) (v : Fin d → V) :
    casimir hB (tensorRep A d) t v = d * ((finrank k V : k) - 1) * t v +
      ∑ s, ∑ r, if r = s then 0 else t (update (update v s (v r)) r (v s)) -
        A.B (v s) (v r) * ∑ i, t (update (update v s (b i)) r (A.B.dualBasis hB b i)) := by
  let b' := A.B.dualBasis hB b
  have e : ∀ i j, (tensorRep A d (A.wedgeSo (b i) (b j)) *
      tensorRep A d (A.wedgeSo (b' i) (b' j))) t v =
      ∑ s, t (update v s (A.wedge (b' i) (b' j) (A.wedge (b i) (b j) (v s)))) +
        ∑ s, ∑ r, if r = s then 0 else t (update (update v s (A.wedge (b i) (b j) (v s))) r
          (A.wedge (b' i) (b' j) (v r))) := fun i j => tensorAct_act _ _ _ _
  have h1 : ∀ s, ∑ i, ∑ j, t (update v s (A.wedge (b' i) (b' j) (A.wedge (b i) (b j) (v s)))) =
      (-(2 * ((finrank k V : k) - 1))) * t v := fun s => by
    have h := congrArg (t.toLinearMap v s) (sum_wedge_wedge hB b (v s))
    simp only [map_sum, map_smul, MultilinearMap.toLinearMap_apply, Function.update_eq_self,
      smul_eq_mul] at h
    exact h
  have h2 : ∀ s r, (∑ i, ∑ j, if r = s then 0 else
      t (update (update v s (A.wedge (b i) (b j) (v s))) r (A.wedge (b' i) (b' j) (v r)))) =
      if r = s then 0 else (2 : k) * (A.B (v s) (v r) *
        ∑ i, t (update (update v s (b i)) r (b' i)) - t (update (update v s (v r)) r (v s))) := by
    intro s r
    by_cases hsr : r = s
    · simp [hsr]
    · simp only [ite_eq_right hsr]
      let F : V →ₗ[k] V →ₗ[k] k := LinearMap.mk₂ k (fun x y => t (update (update v s x) r y))
        (fun x x' y => by
          simp only [Function.update_comm (Ne.symm hsr) _ _ v]; exact t.map_update_add _ _ _ _)
        (fun a x y => by
          simp only [Function.update_comm (Ne.symm hsr) _ _ v]; exact t.map_update_smul _ _ _ _)
        (fun x y y' => t.map_update_add _ _ _ _) (fun a x y => t.map_update_smul _ _ _ _)
      exact sum_wedge_pair hB b F (v s) (v r)
  rw [casimir_eq_wedge hB b]
  simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    neg_apply, smul_apply, sum_apply]
  change -((2⁻¹ : k) • ∑ i, ∑ j, (tensorRep A d (A.wedgeSo (b i) (b j)) *
      tensorRep A d (A.wedgeSo (b' i) (b' j))) t v) = _
  have h3 : ∑ i, ∑ j, (tensorRep A d (A.wedgeSo (b i) (b j)) *
      tensorRep A d (A.wedgeSo (b' i) (b' j))) t v =
      ∑ s, (∑ i, ∑ j, t (update v s (A.wedge (b' i) (b' j) (A.wedge (b i) (b j) (v s))))) +
      ∑ s, ∑ r, ∑ i, ∑ j, if r = s then 0 else
        t (update (update v s (A.wedge (b i) (b j) (v s))) r (A.wedge (b' i) (b' j) (v r))) := by
    simp only [e, Finset.sum_add_distrib]
    congr 1
    · exact sum_rot3 _
    · exact (sum_rot3 _).trans (Finset.sum_congr rfl fun s _ => sum_rot3 _)
  rw [h3]
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [smul_eq_mul, mul_add, neg_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · ring
    · ring

/-! ### Harmonic tensors -/

variable (A) in
/-- The harmonic tensors of degree `d` for `B`: the symmetric `d`-linear forms on `V` whose
contraction with `B` in any two slots vanishes. -/
structure IsHarmonic (t : Ten k V d) : Prop where
  /-- `t` is symmetric -/
  symm : ∀ (σ : Equiv.Perm (Fin d)) (v : Fin d → V), t (v ∘ σ) = t v
  /-- all contractions of `t` with `B` vanish -/
  traceFree : ∀ (v : Fin d → V) (s r : Fin d), s ≠ r → ∑ i, t (update (update v s
    (Module.finBasis k V i)) r (A.B.dualBasis hB (Module.finBasis k V) i)) = 0

/-- Remark 10.1: the Casimir operator of `so(V, B)`, in the normalization where it is `n - 1` on `V`
(`casimir_vector`), acts by `d (d + n - 2)` on the harmonic tensors of degree `d`. -/
theorem casimir_harmonic {t : Ten k V d} (ht : IsHarmonic A hB t) :
    casimir hB (tensorRep A d) t = ((d : k) * (d + finrank k V - 2)) • t := by
  refine MultilinearMap.ext fun v => ?_
  rw [casimir_tensor hB (Module.finBasis k V), smul_apply, smul_eq_mul]
  have h1 : ∀ s r : Fin d, (if r = s then 0 else t (update (update v s (v r)) r (v s)) -
      A.B (v s) (v r) * ∑ i, t (update (update v s (Module.finBasis k V i)) r
        (A.B.dualBasis hB (Module.finBasis k V) i))) = if r = s then 0 else t v := by
    intro s r
    by_cases h : r = s
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ht.traceFree v s r (Ne.symm h), mul_zero, sub_zero,
        ← ht.symm (Equiv.swap s r) v]
      congr 1
      funext i
      by_cases h2 : i = r
      · subst h2; simp
      · by_cases h3 : i = s
        · subst h3; simp [Function.update_of_ne h2]
        · simp [Function.update_of_ne h2, Function.update_of_ne h3,
            Equiv.swap_apply_of_ne_of_ne h3 h2]
  have h2 : ∀ s : Fin d, (∑ r, if r = s then 0 else t v) = ((d : k) - 1) * t v := by
    intro s
    have h3 : (∑ r, if r = s then 0 else t v) = ∑ r : Fin d, (t v - if r = s then t v else 0) :=
      Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    rw [h3, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ s,
      ite_eq_left (Finset.mem_univ s), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### The cubic tensor -/

/-- The cubic tensor `c` of a metric algebra as a 3-linear form. -/
def cubicTen (A : MetricAlgebra k V) : Ten k V 3 :=
  MultilinearMap.mk' (fun v => A.c (v 0) (v 1) (v 2))
    (fun v i x y => by fin_cases i <;> simp [c])
    (fun v i a x => by fin_cases i <;> simp [c])

omit [CharZero k] [FiniteDimensional k V] in
lemma cubicTen_apply (v : Fin 3 → V) : cubicTen A v = A.c (v 0) (v 1) (v 2) := rfl

section Contract

variable (x : V)

omit [CharZero k]

lemma sum_c_one : ∑ i, A.c (b i) (A.B.dualBasis hB b i) x = A.B (A.rho hB) x := by
  rw [rho_eq_sum hB b, map_sum, LinearMap.sum_apply]; rfl

lemma sum_c_two : ∑ i, A.c (A.B.dualBasis hB b i) (b i) x = A.B (A.rho hB) x := by
  rw [← sum_c_one hB b]; exact Finset.sum_congr rfl fun i _ => A.c_swap _ _ _

lemma sum_c_three : ∑ i, A.c (b i) x (A.B.dualBasis hB b i) = A.B (A.rho hB) x := by
  rw [← sum_c_one hB b]; exact Finset.sum_congr rfl fun i _ => A.c_swap' _ _ _

lemma sum_c_four : ∑ i, A.c (A.B.dualBasis hB b i) x (b i) = A.B (A.rho hB) x := by
  rw [← sum_c_two hB b]; exact Finset.sum_congr rfl fun i _ => A.c_swap' _ _ _

lemma sum_c_five : ∑ i, A.c x (b i) (A.B.dualBasis hB b i) = A.B (A.rho hB) x := by
  rw [← sum_c_three hB b]; exact Finset.sum_congr rfl fun i _ => A.c_swap _ _ _

lemma sum_c_six : ∑ i, A.c x (A.B.dualBasis hB b i) (b i) = A.B (A.rho hB) x := by
  rw [← sum_c_four hB b]; exact Finset.sum_congr rfl fun i _ => A.c_swap _ _ _

end Contract

/-- The Casimir operator on the cubic tensor of any commutative product with associative `B`:
`Cas c = 3(n+1) c - 2 (B ⊗ ρ + cyclic)`. -/
theorem casimir_cubic (v : Fin 3 → V) : casimir hB (tensorRep A 3) (cubicTen A) v =
    3 * ((finrank k V : k) + 1) * A.c (v 0) (v 1) (v 2) - 2 * (A.B (v 0) (v 1) *
      A.B (A.rho hB) (v 2) + A.B (v 1) (v 2) * A.B (A.rho hB) (v 0) +
      A.B (v 0) (v 2) * A.B (A.rho hB) (v 1)) := by
  let b := Module.finBasis k V
  rw [casimir_tensor hB b]
  simp only [cubicTen_apply, Fin.sum_univ_three, Function.update_apply, Fin.isValue, Fin.reduceEq,
    ite_true, ite_false,
    sum_c_one hB b, sum_c_two hB b, sum_c_three hB b, sum_c_four hB b, sum_c_five hB b,
    sum_c_six hB b]
  have c1 := A.c_swap (v 1) (v 0) (v 2)
  have c2 := A.c_swap' (v 0) (v 2) (v 1)
  have c3 : A.c (v 2) (v 1) (v 0) = A.c (v 0) (v 1) (v 2) := by
    rw [A.c_swap, A.c_swap', A.c_swap]
  rw [c1, c2, c3, A.symm (v 1) (v 0), A.symm (v 2) (v 0), A.symm (v 2) (v 1)]
  push_cast
  ring

/-- `Cas c = 3(n+1) c - 2(n+2) c_tr`, where `c_tr` is the trace part of `c`. -/
theorem casimir_cubic_eq : casimir hB (tensorRep A 3) (cubicTen A) =
    (3 * ((finrank k V : k) + 1)) • cubicTen A -
      (2 * ((finrank k V : k) + 2)) • cubicTen (A.tracePart hB) := by
  have hn : (finrank k V : k) + 2 ≠ 0 := by exact_mod_cast (by omega : finrank k V + 2 ≠ 0)
  refine MultilinearMap.ext fun v => ?_
  rw [casimir_cubic, sub_apply, smul_apply, smul_apply, cubicTen_apply, cubicTen_apply,
    tracePart_c, smul_eq_mul, smul_eq_mul]
  field_simp

omit [CharZero k] in
/-- If the metric trace vector is zero, the cubic tensor is a harmonic tensor of degree 3. -/
theorem cubicTen_isHarmonic (h0 : A.rho hB = 0) : IsHarmonic A hB (cubicTen A) := by
  have h3 : ∀ x y z, A.c z y x = A.c x y z := fun x y z => by
    rw [A.c_swap, A.c_swap', A.c_swap]
  have h1 : ∀ x y : Fin 3, x ≠ y → ∀ v : Fin 3 → V,
      cubicTen A (v ∘ Equiv.swap x y) = cubicTen A v := by
    intro x y
    fin_cases x <;> fin_cases y <;> intro h v <;>
      first
        | exact absurd rfl h
        | exact A.c_swap _ _ _
        | exact A.c_swap' _ _ _
        | exact h3 _ _ _
  constructor
  · intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact fun v => rfl
    | swap_mul f x y hxy ih => exact fun v => (ih (v ∘ Equiv.swap x y)).trans (h1 x y hxy v)
  · let b := Module.finBasis k V
    have h4 : ∀ x, A.B (A.rho hB) x = 0 := fun x => by rw [h0]; simp
    intro v s r
    fin_cases s <;> fin_cases r <;> intro h <;>
      first
        | exact absurd rfl h
        | exact (sum_c_one hB b _).trans (h4 _)
        | exact (sum_c_two hB b _).trans (h4 _)
        | exact (sum_c_three hB b _).trans (h4 _)
        | exact (sum_c_four hB b _).trans (h4 _)
        | exact (sum_c_five hB b _).trans (h4 _)
        | exact (sum_c_six hB b _).trans (h4 _)

/-- The harmonic part `h` of the cubic tensor `c` is a harmonic tensor of degree 3. -/
theorem harmonicPart_isHarmonic : IsHarmonic A hB (cubicTen (A.harmonicPart hB)) := by
  have h := cubicTen_isHarmonic (A := A.harmonicPart hB) hB (rho_harmonicPart hB)
  exact ⟨h.symm, h.traceFree⟩

/-- Remark 10.1, the Casimir reading of the trace formula. Let `c = h + c_tr` be the splitting of
the cubic tensor into the harmonic part and the trace part. The Casimir operator of `so(V, B)` acts
by `3(n+1)` on `h` and by `n - 1` on `c_tr`, and `Tr(D_c* D_c)` is the contraction of `c` with its
image under the Casimir operator. With `‖c‖² = ‖h‖² + ‖c_tr‖²` this is the formula
`Tr(D_c* D_c) = 3(n+1) ‖h‖² + (n-1) ‖c_tr‖²` of `defect_trace_split`. -/
theorem casimir_defect :
    casimir hB (tensorRep A 3) (cubicTen (A.harmonicPart hB)) =
      (3 * ((finrank k V : k) + 1)) • cubicTen (A.harmonicPart hB) ∧
    casimir hB (tensorRep A 3) (cubicTen (A.tracePart hB)) =
      ((finrank k V : k) - 1) • cubicTen (A.tracePart hB) ∧
    trace k A.so (DstarD hB) = ∑ i, ∑ j, ∑ l, A.c (b i) (b j) (b l) *
      casimir hB (tensorRep A 3) (cubicTen A)
        ![A.B.dualBasis hB b i, A.B.dualBasis hB b j, A.B.dualBasis hB b l] := by
  have hn : (finrank k V : k) + 2 ≠ 0 := by exact_mod_cast (by omega : finrank k V + 2 ≠ 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [casimir_harmonic hB (harmonicPart_isHarmonic hB)]
    congr 1
    push_cast
    ring
  · have h := casimir_cubic_eq (A := A.tracePart hB) hB
    have h2 : cubicTen ((A.tracePart hB).tracePart hB) = cubicTen (A.tracePart hB) := by
      refine MultilinearMap.ext fun v => ?_
      rw [cubicTen_apply, cubicTen_apply]
      exact (tracePart_c (A := A.tracePart hB) hB _ _ _).trans ((congrArg (fun r =>
        ((finrank k V : k) + 2)⁻¹ * (A.B (v 0) (v 1) * A.B r (v 2) + A.B r (v 0) * A.B (v 1) (v 2) +
          A.B r (v 1) * A.B (v 0) (v 2))) (rho_tracePart hB)).trans (tracePart_c hB _ _ _).symm)
    rw [h2, ← sub_smul] at h
    refine Eq.trans h ?_
    congr 1
    ring
  · have h1 : triPair hB A.cTri A.cTri = ∑ i, ∑ j, ∑ l, A.c (b i) (b j) (b l) *
        A.c (A.B.dualBasis hB b i) (A.B.dualBasis hB b j) (A.B.dualBasis hB b l) :=
      triPair_eq_sum hB b _ _
    have h2 : triPair hB A.cTri (A.tracePart hB).cTri = ∑ i, ∑ j, ∑ l, A.c (b i) (b j) (b l) *
        (A.tracePart hB).c (A.B.dualBasis hB b i) (A.B.dualBasis hB b j)
          (A.B.dualBasis hB b l) := triPair_eq_sum hB b _ _
    have h3 : ∀ i j l, A.c (b i) (b j) (b l) * casimir hB (tensorRep A 3) (cubicTen A)
        ![A.B.dualBasis hB b i, A.B.dualBasis hB b j, A.B.dualBasis hB b l] =
        3 * ((finrank k V : k) + 1) * (A.c (b i) (b j) (b l) *
          A.c (A.B.dualBasis hB b i) (A.B.dualBasis hB b j) (A.B.dualBasis hB b l)) -
        2 * ((finrank k V : k) + 2) * (A.c (b i) (b j) (b l) *
          (A.tracePart hB).c (A.B.dualBasis hB b i) (A.B.dualBasis hB b j)
            (A.B.dualBasis hB b l)) := fun i j l => by
      rw [casimir_cubic_eq, sub_apply, smul_apply, smul_apply, cubicTen_apply, cubicTen_apply,
        smul_eq_mul, smul_eq_mul]
      change _ * (_ * A.c (A.B.dualBasis hB b i) (A.B.dualBasis hB b j) (A.B.dualBasis hB b l) -
        _ * (A.tracePart hB).c (A.B.dualBasis hB b i) (A.B.dualBasis hB b j)
          (A.B.dualBasis hB b l)) = _
      ring
    simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← h1, ← h2, triPair_tracePart hB A rfl hB, trace_DstarD_general hB, normSq_eq_triPair hB]
    field_simp
    ring

end Casimir

end EiconalAlgebra
