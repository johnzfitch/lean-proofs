/-
"Eiconal Algebras in Dimension Twenty-Six", Section 8 and Proposition 10.3: the Lie algebra
`so(V, B)`, the operators `x ∧ y`, the curvature `δ_{x,y}` and the operator `R_*`.

The paper identifies `Λ²V` with `so(V, B)` through `(x ∧ y) z = B(y,z) x - B(x,z) y`. Here
`so(V, B)` is used throughout, and `R_*` is the linear map `A ↦ ∑ L_{A e_i} L_{e^i} + ⅓ A` on it.
`Rstar_wedge` shows that it sends `x ∧ y` to `δ_{x,y}`, and since the `x ∧ y` span `so(V, B)`
(`span_wedge`) it is the only linear map that does (`Rstar_unique`).
-/
import EiconalAlgebra.Contraction
import EiconalAlgebra.Unitization
import Mathlib.Algebra.Lie.SkewAdjoint

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- If `x = ∑ φ_a(x) u_a` for all `x`, then `Tr T = ∑ φ_a(T u_a)`. -/
lemma trace_of_frame {k W κ : Type*} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Fintype κ] (φ : κ → W →ₗ[k] k) (u : κ → W)
    (h : ∀ x, ∑ a, φ a x • u a = x) (T : Module.End k W) :
    trace k W T = ∑ a, φ a (T (u a)) := by
  have hT : T = ∑ a, (φ a).smulRight (T (u a)) := by
    ext x
    conv_lhs => rw [← h x, map_sum]
    simp
  conv_lhs => rw [hT]
  simp [LinearMap.trace_smulRight]

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace MetricAlgebra

variable (E : MetricAlgebra k V)

/-- `so(V, B)`, the Lie algebra of `B`-skew operators. -/
abbrev so : LieSubalgebra k (Module.End k V) := skewAdjointLieSubalgebra E.B

variable {E} in
lemma mem_so {A : Module.End k V} : A ∈ E.so ↔ ∀ x y, E.B (A x) y = -E.B x (A y) := by
  change A ∈ E.B.skewAdjointSubmodule ↔ _
  rw [LinearMap.mem_skewAdjointSubmodule]
  exact forall₂_congr fun x y => by
    rw [Pi.neg_apply, map_neg]

variable {E} in
/-- The inclusion of `so(V, B)` in `End V`. -/
def soVal : E.so →ₗ[k] Module.End k V := E.so.toSubmodule.subtype

variable {E} in
lemma soVal_apply (A : E.so) : soVal A = (A : Module.End k V) := rfl

variable {E} in
lemma soVal_injective : Function.Injective (soVal (E := E)) := Subtype.val_injective

lemma so_skew (A : E.so) (x y : V) : E.B ((A : Module.End k V) x) y =
    -E.B x ((A : Module.End k V) y) := mem_so.1 A.2 x y

lemma so_self [CharZero k] (A : E.so) (x : V) : E.B x ((A : Module.End k V) x) = 0 := by
  have h := E.so_skew A x x
  rw [E.symm] at h
  linear_combination (2⁻¹ : k) * h

/-- `(x ∧ y) z = B(y,z) x - B(x,z) y`, equation (19). -/
def wedge (x y : V) : Module.End k V := (E.B y).smulRight x - (E.B x).smulRight y

@[simp] lemma wedge_apply (x y z : V) : E.wedge x y z = E.B y z • x - E.B x z • y := rfl

lemma wedge_mem (x y : V) : E.wedge x y ∈ E.so := by
  rw [mem_so]
  intro z w
  simp only [wedge_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, E.symm z]
  ring

/-- `x ∧ y` as an element of `so(V, B)`. -/
def wedgeSo (x y : V) : E.so := ⟨E.wedge x y, E.wedge_mem x y⟩

@[simp] lemma wedgeSo_coe (x y : V) : (E.wedgeSo x y : Module.End k V) = E.wedge x y := rfl

/-- The curvature `δ_{x,y} = [L_x, L_y] + ⅓ x ∧ y` of Definition 8.1. -/
def delta (x y : V) : Module.End k V := ⁅E.L x, E.L y⁆ + (3⁻¹ : k) • E.wedge x y

/-- Equation (21) written out. -/
lemma delta_apply (x y z : V) : E.delta x y z = E.mul x (E.mul y z) - E.mul y (E.mul x z) +
    (3⁻¹ : k) • (E.B y z • x - E.B x z • y) := rfl

lemma delta_swap (x y : V) : E.delta y x = -E.delta x y := by
  ext z; simp only [delta_apply, LinearMap.neg_apply]; module

/-- Equation (22) with the wedge term added: `B(δ_{x,y} z, w)` in terms of products. -/
lemma form_delta (x y z w : V) : E.B (E.delta x y z) w =
    E.B (E.mul y z) (E.mul x w) - E.B (E.mul x z) (E.mul y w) +
      3⁻¹ * (E.B y z * E.B x w - E.B x z * E.B y w) := by
  simp only [delta_apply, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, E.mul_adj x (E.mul y z), E.mul_adj y (E.mul x z)]

lemma delta_mem (x y : V) : E.delta x y ∈ E.so := by
  rw [mem_so]
  intro z w
  rw [E.symm z, form_delta, form_delta, E.symm (E.mul y w), E.symm (E.mul x w)]
  ring

/-- Theorem 8.1 (ii): the four-tensor `R_*(x,y,z,w) = B(δ_{x,y} z, w)` has the symmetries of an
algebraic curvature tensor, including the first Bianchi identity. -/
theorem curvature_symmetries (x y z w : V) :
    E.B (E.delta y x z) w = -E.B (E.delta x y z) w ∧
    E.B (E.delta x y w) z = -E.B (E.delta x y z) w ∧
    E.B (E.delta z w x) y = E.B (E.delta x y z) w ∧
    E.B (E.delta x y z) w + E.B (E.delta y z x) w + E.B (E.delta z x y) w = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [delta_swap]; simp
  · rw [form_delta, form_delta, E.symm (E.mul y w), E.symm (E.mul x w)]; ring
  · rw [form_delta, form_delta, E.comm w x, E.comm z y, E.comm z x, E.comm w y, E.symm w x,
      E.symm z y, E.symm z x, E.symm w y, E.symm (E.mul x w)]; ring
  · rw [form_delta, form_delta, form_delta, E.comm z x, E.comm z y, E.comm y x, E.symm z x,
      E.symm z y, E.symm y x]; ring

/-! ### The operators `x ∧ y` span `so(V, B)` -/

section Span

variable {E} [CharZero k] (hB : E.B.Nondegenerate) (b : Basis ι k V)

/-- `A = -½ ∑_{i,j} B(A e^i, e^j) e_i ∧ e_j` for `A` in `so(V, B)`. -/
lemma so_eq_sum {A : Module.End k V} (hA : A ∈ E.so) :
    A = ∑ i, ∑ j, (-(2⁻¹) * E.B (A (E.B.dualBasis hB b i)) (E.B.dualBasis hB b j)) •
      E.wedge (b i) (b j) := by
  ext v
  have h1 : ∀ i, ∑ j, (-(2⁻¹) * E.B (A (E.B.dualBasis hB b i)) (E.B.dualBasis hB b j)) •
      E.wedge (b i) (b j) v = (-(2⁻¹) : k) • (E.B (A (E.B.dualBasis hB b i)) v • b i -
        E.B (b i) v • A (E.B.dualBasis hB b i)) := by
    intro i
    have e1 := sum_right' hB b (E.B v) (A (E.B.dualBasis hB b i))
    have e2 := sum_right' hB b LinearMap.id (A (E.B.dualBasis hB b i))
    simp only [LinearMap.id_apply, smul_eq_mul] at e1 e2
    rw [E.symm _ v, ← e1]
    conv_rhs => enter [2, 2, 2]; rw [← e2]
    simp only [wedge_apply, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul,
      Finset.smul_sum, E.symm v]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> module
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, h1, ← Finset.smul_sum,
    Finset.sum_sub_distrib]
  have h2 := sum_left hB b A v
  have h3 := sum_right hB b LinearMap.id (A v)
  have h4 : ∀ i, E.B (A (E.B.dualBasis hB b i)) v = -E.B (E.B.dualBasis hB b i) (A v) :=
    fun i => mem_so.1 hA _ _
  simp only [LinearMap.id_apply] at h3
  simp only [h4, neg_smul, Finset.sum_neg_distrib, h2, h3]
  module

variable [FiniteDimensional k V]

include hB in
/-- The operators `x ∧ y` span `so(V, B)`. -/
theorem span_wedge : Submodule.span k (Set.range fun p : V × V => E.wedgeSo p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  rintro A -
  have h : A = ∑ i, ∑ j, (-(2⁻¹) * E.B ((A : Module.End k V)
      (E.B.dualBasis hB (Module.finBasis k V) i)) (E.B.dualBasis hB (Module.finBasis k V) j)) •
        E.wedgeSo (Module.finBasis k V i) (Module.finBasis k V j) := by
    apply soVal_injective
    conv_lhs => rw [soVal_apply, so_eq_sum hB (Module.finBasis k V) A.2]
    simp only [map_sum, map_smul, soVal_apply, wedgeSo_coe]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩)

include hB in
/-- Two linear maps on `so(V, B)` that agree on all `x ∧ y` are equal. -/
lemma so_ext {W : Type*} [AddCommGroup W] [Module k W] {S T : E.so →ₗ[k] W}
    (h : ∀ x y, S (E.wedgeSo x y) = T (E.wedgeSo x y)) : S = T :=
  LinearMap.ext_on_range (span_wedge hB) fun p => h p.1 p.2

/-- The trace of an operator on `so(V, B)` as a sum over dual bases. -/
lemma trace_so (T : Module.End k E.so) : trace k E.so T = -(2⁻¹) * ∑ i, ∑ j,
    E.B ((T (E.wedgeSo (b i) (b j)) : Module.End k V) (E.B.dualBasis hB b i))
      (E.B.dualBasis hB b j) := by
  let φ : ι × ι → E.so →ₗ[k] k := fun p =>
    { toFun := fun A => -(2⁻¹) *
        E.B ((A : Module.End k V) (E.B.dualBasis hB b p.1)) (E.B.dualBasis hB b p.2)
      map_add' := fun A A' => by simp; ring
      map_smul' := fun a A => by simp; ring }
  rw [trace_of_frame φ (fun p => E.wedgeSo (b p.1) (b p.2)) ?_ T, Fintype.sum_prod_type,
    Finset.mul_sum]
  · exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; rfl
  · intro A
    apply soVal_injective
    conv_rhs => rw [soVal_apply, so_eq_sum hB b A.2]
    rw [Fintype.sum_prod_type]
    simp only [map_sum, map_smul, soVal_apply, wedgeSo_coe]
    rfl

omit [CharZero k] in
lemma sum_form_self : ∑ i, E.B (b i) (E.B.dualBasis hB b i) = (finrank k V : k) := by
  have := trace_eq_sum hB b 1
  rw [LinearMap.trace_one] at this
  exact this.symm

omit [CharZero k] in
lemma sum_wedge (j : V) : ∑ i, E.wedge (b i) j (E.B.dualBasis hB b i) =
    (1 - (finrank k V : k)) • j := by
  have h := sum_right' hB b LinearMap.id j
  simp only [LinearMap.id_apply] at h
  simp only [wedge_apply, Finset.sum_sub_distrib, ← Finset.sum_smul, h, sum_form_self]
  module

include hB in
/-- `dim so(V, B) = n(n-1)/2`. -/
theorem finrank_so : (finrank k E.so : k) = (finrank k V : k) * (finrank k V - 1) / 2 := by
  let b := Module.finBasis k V
  rw [← LinearMap.trace_one k E.so, trace_so hB b, Finset.sum_comm]
  simp only [Module.End.one_apply, wedgeSo_coe]
  simp only [← LinearMap.sum_apply, ← map_sum, sum_wedge]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_form_self]
  ring

end Span

/-! ### The invariant form on `so(V, B)` -/

/-- The form `⟨A, A'⟩ = -½ Tr(A A')` on `so(V, B)`, equation (20). -/
noncomputable def pair : LinearMap.BilinForm k E.so :=
  LinearMap.mk₂ k (fun A A' => -(2⁻¹) * trace k V ((A : Module.End k V) * A'))
    (fun _ _ _ => by simp [add_mul]; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring)

lemma pair_apply (A A' : E.so) :
    E.pair A A' = -(2⁻¹) * trace k V ((A : Module.End k V) * A') := rfl

lemma pair_symm (A A' : E.so) : E.pair A A' = E.pair A' A := by
  rw [pair_apply, pair_apply, LinearMap.trace_mul_comm]

variable [CharZero k] [FiniteDimensional k V]

/-- `⟨A, z ∧ w⟩ = -B(A z, w)`. -/
lemma pair_wedge (A : E.so) (z w : V) :
    E.pair A (E.wedgeSo z w) = -E.B ((A : Module.End k V) z) w := by
  have h : (A : Module.End k V) * E.wedge z w =
      (E.B w).smulRight ((A : Module.End k V) z) - (E.B z).smulRight ((A : Module.End k V) w) := by
    ext v; simp
  rw [pair_apply, wedgeSo_coe, h, map_sub, LinearMap.trace_smulRight, LinearMap.trace_smulRight,
    E.symm w, E.so_skew]
  ring

/-- Equation (20): `⟨x ∧ y, z ∧ w⟩ = B(x,z) B(y,w) - B(x,w) B(y,z)`. -/
theorem pair_wedge_wedge (x y z w : V) : E.pair (E.wedgeSo x y) (E.wedgeSo z w) =
    E.B x z * E.B y w - E.B x w * E.B y z := by
  rw [pair_wedge]; simp; ring

variable {E}

theorem pair_nondegenerate (hB : E.B.Nondegenerate) : E.pair.Nondegenerate := by
  have key : ∀ A : E.so, (∀ A', E.pair A A' = 0) → A = 0 := by
    intro A hA
    apply Subtype.ext
    ext z
    refine eq_zero hB fun w => ?_
    have := hA (E.wedgeSo z w)
    rwa [pair_wedge, neg_eq_zero] at this
  exact ⟨key, fun A hA => key A fun A' => by rw [pair_symm]; exact hA A'⟩

lemma pair_ext (hB : E.B.Nondegenerate) {A A' : E.so} (h : ∀ X, E.pair A X = E.pair A' X) :
    A = A' := by
  rw [← sub_eq_zero]
  exact (pair_nondegenerate hB).1 _ fun X => by
    rw [map_sub, LinearMap.sub_apply, h, sub_self]

/-! ### The curvature operator -/

/-- `A ↦ ∑ L_{A e_i} L_{e^i} + ⅓ A` on all of `End V`. -/
noncomputable def RstarEnd (hB : E.B.Nondegenerate) : Module.End k V →ₗ[k] Module.End k V :=
  ∑ i, (LinearMap.mulRight k (E.L (E.B.dualBasis hB (Module.finBasis k V) i))) ∘ₗ E.mul ∘ₗ
    (LinearMap.applyₗ (Module.finBasis k V i)) + (3⁻¹ : k) • LinearMap.id

variable (hB : E.B.Nondegenerate) (b : Basis ι k V)

omit [CharZero k] in
lemma RstarEnd_apply (A : Module.End k V) : RstarEnd hB A =
    ∑ i, E.L (A (b i)) * E.L (E.B.dualBasis hB b i) + (3⁻¹ : k) • A := by
  have h := sum_indep hB (Module.finBasis k V) b
    ((LinearMap.mul k (Module.End k V)).compl₁₂ (E.mul ∘ₗ A) E.mul)
  simp only [RstarEnd, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  congr 1

omit [CharZero k] in
/-- `R_*(x ∧ y) = δ_{x,y}`. -/
lemma RstarEnd_wedge (x y : V) : RstarEnd hB (E.wedge x y) = E.delta x y := by
  let b := Module.finBasis k V
  rw [RstarEnd_apply hB b, delta]
  congr 1
  have h1 := sum_left' hB b ((LinearMap.mulLeft k (E.L x)) ∘ₗ E.mul) y
  have h2 := sum_left' hB b ((LinearMap.mulLeft k (E.L y)) ∘ₗ E.mul) x
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h1 h2
  rw [Ring.lie_def, ← h1, ← h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wedge_apply, map_sub, map_smul, sub_mul, smul_mul_assoc]

lemma RstarEnd_mem {A : Module.End k V} (hA : A ∈ E.so) : RstarEnd hB A ∈ E.so := by
  rw [so_eq_sum hB (Module.finBasis k V) hA]
  simp only [map_sum, map_smul, RstarEnd_wedge]
  exact sum_mem fun i _ => sum_mem fun j _ => E.so.smul_mem _ (E.delta_mem _ _)

/-- The Jordan curvature operator `R_*` of Definition 8.1, as an operator on `so(V, B)`. It is the
linear map with `R_*(x ∧ y) = δ_{x,y}`; see `Rstar_wedge` and `Rstar_unique`. -/
noncomputable def Rstar : Module.End k E.so :=
  (RstarEnd hB).restrict (p := E.so.toSubmodule) (q := E.so.toSubmodule)
    fun _ hA => RstarEnd_mem hB hA

@[simp] lemma Rstar_coe (A : E.so) :
    (Rstar hB A : Module.End k V) = RstarEnd hB (A : Module.End k V) := rfl

/-- `δ_{x,y}` as an element of `so(V, B)`. -/
def _root_.EiconalAlgebra.MetricAlgebra.deltaSo (E : MetricAlgebra k V) (x y : V) : E.so :=
  ⟨E.delta x y, E.delta_mem x y⟩

/-- Definition 8.1: `R_*(x ∧ y) = δ_{x,y}`. -/
theorem Rstar_wedge (x y : V) : Rstar hB (E.wedgeSo x y) = E.deltaSo x y :=
  Subtype.ext (RstarEnd_wedge hB x y)

/-- `R_*` is the only linear map with `x ∧ y ↦ δ_{x,y}`. -/
theorem Rstar_unique (T : Module.End k E.so) (h : ∀ x y, T (E.wedgeSo x y) = E.deltaSo x y) :
    T = Rstar hB :=
  so_ext hB fun x y => by rw [h, Rstar_wedge]

/-- Theorem 8.1 (ii): `R_*` is self-adjoint for the form (20). -/
theorem Rstar_selfAdjoint (A A' : E.so) : E.pair (Rstar hB A) A' = E.pair A (Rstar hB A') := by
  have h : E.pair ∘ₗ Rstar hB = E.pair.compl₂ (Rstar hB) := by
    refine so_ext hB fun x y => so_ext hB fun z w => ?_
    rw [LinearMap.comp_apply, LinearMap.compl₂_apply, Rstar_wedge, Rstar_wedge, pair_wedge,
      pair_symm, pair_wedge]
    exact congrArg Neg.neg (E.curvature_symmetries x y z w).2.2.1.symm
  exact LinearMap.congr_fun (LinearMap.congr_fun h A) A'

/-- `⟨δ_{x,y}, A⟩ = ⟨x ∧ y, R_* A⟩`: the form in which self-adjointness is used. -/
lemma pair_delta (x y : V) (A : E.so) :
    E.pair (E.deltaSo x y) A = -E.B ((Rstar hB A : Module.End k V) x) y := by
  rw [← Rstar_wedge hB, Rstar_selfAdjoint, pair_symm, pair_wedge]

/-- Identity (R) before (E) is used: `∑ δ_{e_i,z} e^i = (M - L_ρ - (n-1)/3) z`. -/
lemma sum_delta (z : V) : ∑ i, E.delta (b i) z (E.B.dualBasis hB b i) =
    E.Mop hB z - E.mul (E.rho hB) z - (((finrank k V : k) - 1) / 3) • z := by
  have h1 : ∑ i, E.mul (b i) (E.mul z (E.B.dualBasis hB b i)) = E.Mop hB z := by
    rw [Mop_apply hB b]; exact Finset.sum_congr rfl fun i _ => by rw [E.comm z]
  have h2 := sum_wedge hB b z
  simp only [wedge_apply] at h2
  simp only [delta_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, ← map_sum,
    ← Finset.smul_sum, ← rho_eq_sum]
  rw [← Finset.sum_sub_distrib, h2, E.comm z]
  module

/-- The first form of Proposition 10.3: `Tr R_* = ½ (B(ρ,ρ) - Tr M) + n(n-1)/6`. -/
theorem trace_Rstar_general : trace k E.so (Rstar hB) =
    2⁻¹ * (E.B (E.rho hB) (E.rho hB) - trace k V (E.Mop hB)) +
      (finrank k V : k) * (finrank k V - 1) / 6 := by
  let b := Module.finBasis k V
  rw [trace_so hB b, Finset.sum_comm]
  simp only [Rstar_wedge]
  have h : ∀ j, ∑ i, E.B ((E.deltaSo (b i) (b j) : Module.End k V) (E.B.dualBasis hB b i))
      (E.B.dualBasis hB b j) = E.B ((E.Mop hB - E.L (E.rho hB) -
        (((finrank k V : k) - 1) / 3) • (1 : Module.End k V)) (b j)) (E.B.dualBasis hB b j) := by
    intro j
    rw [← LinearMap.sum_apply, ← map_sum]
    exact congrArg (fun v => E.B v (E.B.dualBasis hB b j)) (sum_delta hB b (b j))
  simp only [h]
  rw [← trace_eq_sum, map_sub, map_sub, map_smul, LinearMap.trace_one, trace_L_rho, smul_eq_mul]
  ring

end MetricAlgebra

open MetricAlgebra

variable [CharZero k] [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)

/-- Proposition 10.3 (Curvature trace), for every nondegenerate eiconal algebra:
`Tr R_* = ½ (B(ρ,ρ) - Tr M) + n(n-1)/6 = n(n-2)/8 + ¾ B(ρ,ρ)`. -/
theorem trace_Rstar : trace k E.so (Rstar hB) =
      2⁻¹ * (E.B (E.rho hB) (E.rho hB) - trace k V (E.Mop hB)) +
        (finrank k V : k) * (finrank k V - 1) / 6 ∧
    trace k E.so (Rstar hB) =
      (finrank k V : k) * (finrank k V - 2) / 8 + 3 / 4 * E.B (E.rho hB) (E.rho hB) := by
  refine ⟨trace_Rstar_general hB, ?_⟩
  rw [trace_Rstar_general, trace_Mop]; ring

/-- Identity (R) of the proof of Theorem 10.7, for every `ρ`:
`∑ δ_{e_i,z} e^i = -((n-2)/4) z - (3/2) ρ⋆z`. -/
theorem ricci (b : Basis ι k V) (z : V) : ∑ i, E.delta (b i) z (E.B.dualBasis hB b i) =
    -((((finrank k V : k) - 2) / 4) • z) - (3 / 2 : k) • E.mul (E.rho hB) z := by
  rw [sum_delta, Mop_eq]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  module

omit [FiniteDimensional k V] in
/-- Theorem 8.1 (i): for `X = (0, x)`, `Y = (0, y)` in `J`, `[L_X, L_Y] e = 0` and
`[L_X, L_Y]` is `δ_{x,y}` on `V`. -/
theorem lie_mulLeft (E : EiconalAlgebra k V) (x y : V) :
    ⁅LinearMap.mulLeft k (J.ofV E x), LinearMap.mulLeft k (J.ofV E y)⁆ (1 : E.J) = 0 ∧
    ∀ z : V, ⁅LinearMap.mulLeft k (J.ofV E x), LinearMap.mulLeft k (J.ofV E y)⁆ (J.ofV E z) =
      J.ofV E (E.delta x y z) := by
  constructor
  · rw [Ring.lie_def]
    ext
    · simp [E.symm x y]
    · simp [E.comm x y]
  · intro z
    rw [Ring.lie_def]
    ext
    · have : E.B x (E.mul y z) = E.B y (E.mul x z) := by rw [← E.mul_adj, ← E.mul_adj, E.comm]
      simp [this]
    · simp [delta_apply]; module

/-- Definition 8.1 and Theorem 8.1 (ii): `R_*` is the only linear operator on `so(V, B)` with
`R_*(x ∧ y) = δ_{x,y}`; it is self-adjoint for the form (20); and `R_*(x,y,z,w) = B(δ_{x,y} z, w)`
has the symmetries of an algebraic curvature tensor, first Bianchi identity included. -/
theorem curvature_operator :
    (∀ x y, Rstar hB (E.wedgeSo x y) = E.deltaSo x y) ∧
      (∀ T : Module.End k E.so, (∀ x y, T (E.wedgeSo x y) = E.deltaSo x y) → T = Rstar hB) ∧
      (∀ A A', E.pair (Rstar hB A) A' = E.pair A (Rstar hB A')) ∧
      ∀ x y z w, E.B (E.delta y x z) w = -E.B (E.delta x y z) w ∧
        E.B (E.delta x y w) z = -E.B (E.delta x y z) w ∧
        E.B (E.delta z w x) y = E.B (E.delta x y z) w ∧
        E.B (E.delta x y z) w + E.B (E.delta y z x) w + E.B (E.delta z x y) w = 0 :=
  ⟨Rstar_wedge hB, Rstar_unique hB, Rstar_selfAdjoint hB, E.curvature_symmetries⟩

end EiconalAlgebra
