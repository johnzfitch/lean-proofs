/-
"Eiconal Algebras in Dimension Twenty-Six", Section 10, the first part: sums over a pair of dual
bases, the metric trace vector (Definition 10.1), Lemma 10.1 and Lemma 10.2.

`b` is a basis of `V` and `E.B.dualBasis hB b` its dual basis for `B`; in the comments they are
`e_i` and `e^i`. The metric trace vector and the operator `M` are defined without a choice of basis
or shown to be independent of it.
-/
import EiconalAlgebra.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace MetricAlgebra

variable (E : MetricAlgebra k V)

/-! ### Dual bases -/

section DualBasis

variable {E} (hB : E.B.Nondegenerate) (b : Basis ι k V)

/-- `∑ B(e_i, u) g(e^i) = g(u)`. -/
lemma sum_left (g : V →ₗ[k] W) (u : V) :
    ∑ i, E.B (b i) u • g (E.B.dualBasis hB b i) = g u := by
  conv_rhs => rw [← (E.B.dualBasis hB b).sum_repr u, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.BilinForm.dualBasis_repr_apply, E.symm]

omit [Fintype ι] in
lemma dual_dual [Finite ι] : E.B.dualBasis hB (E.B.dualBasis hB b) = b :=
  LinearMap.BilinForm.dualBasis_dualBasis hB E.isSymm b

/-- `∑ B(e^i, u) g(e_i) = g(u)`. -/
lemma sum_right (g : V →ₗ[k] W) (u : V) :
    ∑ i, E.B (E.B.dualBasis hB b i) u • g (b i) = g u := by
  simpa only [dual_dual] using sum_left hB (E.B.dualBasis hB b) g u

lemma sum_left' (g : V →ₗ[k] W) (u : V) :
    ∑ i, E.B u (b i) • g (E.B.dualBasis hB b i) = g u := by
  simpa only [E.symm u] using sum_left hB b g u

lemma sum_right' (g : V →ₗ[k] W) (u : V) :
    ∑ i, E.B u (E.B.dualBasis hB b i) • g (b i) = g u := by
  simpa only [E.symm u] using sum_right hB b g u

/-- `∑ B(u, e_i) B(v, e^i) = B(u, v)`. -/
lemma sum_form (u v : V) :
    ∑ i, E.B u (b i) * E.B v (E.B.dualBasis hB b i) = E.B u v := by
  rw [E.symm u v]; simpa only [smul_eq_mul] using sum_left' hB b (E.B v) u

/-- `Tr T = ∑ B(T e_i, e^i)`. -/
lemma trace_eq_sum (T : Module.End k V) :
    trace k V T = ∑ i, E.B (T (b i)) (E.B.dualBasis hB b i) := by
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  conv_lhs => rw [← dual_dual hB b]
  rw [LinearMap.BilinForm.dualBasis_repr_apply, dual_dual]

/-- A sum over dual bases does not depend on the basis. -/
lemma sum_indep {κ : Type*} [Fintype κ] [DecidableEq κ] (b' : Basis κ k V)
    (f : V →ₗ[k] V →ₗ[k] W) : ∑ i, f (b i) (E.B.dualBasis hB b i) =
      ∑ j, f (b' j) (E.B.dualBasis hB b' j) := by
  have h1 : ∀ i, f (b i) (E.B.dualBasis hB b i) =
      ∑ j, f (b' j) (E.B (b i) (E.B.dualBasis hB b' j) • E.B.dualBasis hB b i) := by
    intro i
    simp only [map_smul]
    exact (sum_right' hB b' (f.flip (E.B.dualBasis hB b i)) (b i)).symm
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sum]
  exact congrArg _ (sum_left hB b LinearMap.id _)

/-- `∑ f(e_i, e^i) = ∑ f(e^i, e_i)`. -/
lemma sum_swap (f : V →ₗ[k] V →ₗ[k] W) :
    ∑ i, f (b i) (E.B.dualBasis hB b i) = ∑ i, f (E.B.dualBasis hB b i) (b i) := by
  have := sum_indep hB b (E.B.dualBasis hB b) f
  rwa [dual_dual] at this

/-- `∑ f(A e_i, e^i) = ∑ f(e_i, A* e^i)` for an adjoint pair `A, A*`. -/
lemma sum_adj {A A' : Module.End k V} (h : ∀ x y, E.B (A x) y = E.B x (A' y))
    (f : V →ₗ[k] V →ₗ[k] W) : ∑ i, f (A (b i)) (E.B.dualBasis hB b i) =
      ∑ i, f (b i) (A' (E.B.dualBasis hB b i)) := by
  have h1 : ∀ i, f (A (b i)) (E.B.dualBasis hB b i) =
      ∑ j, f (b j) (E.B (b i) (A' (E.B.dualBasis hB b j)) • E.B.dualBasis hB b i) := by
    intro i
    simp only [map_smul, ← h]
    exact (sum_right' hB b (f.flip (E.B.dualBasis hB b i)) (A (b i))).symm
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sum]
  exact congrArg _ (sum_left hB b LinearMap.id _)

end DualBasis

/-! ### The metric trace vector -/

variable [FiniteDimensional k V] {E} (hB : E.B.Nondegenerate) (b : Basis ι k V)

include hB in
/-- Two operators adjoint to each other have the same trace. -/
lemma trace_adj {A A' : Module.End k V} (h : ∀ x y, E.B (A x) y = E.B x (A' y)) :
    trace k V A = trace k V A' := by
  classical
  let b := Module.finBasis k V
  rw [trace_eq_sum hB b, trace_eq_sum hB b, sum_adj hB b h]
  refine (sum_swap hB b (E.B.compl₂ A')).trans ?_
  exact Finset.sum_congr rfl fun i _ => E.symm _ _

variable (E) in
/-- Definition 10.1: the metric trace vector, the vector `ρ` with `B(ρ, x) = Tr L_x`. It is
`∑ e_i ⋆ e^i` by `rho_eq_sum`. -/
noncomputable def rho (hB : E.B.Nondegenerate) : V :=
  (E.B.toDual hB).symm (trace k V ∘ₗ E.mul)

/-- `B(ρ, x) = Tr L_x`. -/
theorem form_rho (x : V) : E.B (E.rho hB) x = trace k V (E.L x) :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) _ x

theorem rho_eq_zero_iff : E.rho hB = 0 ↔ ∀ x, trace k V (E.L x) = 0 := by
  constructor
  · intro h x; rw [← form_rho hB, h, map_zero, LinearMap.zero_apply]
  · intro h; exact eq_zero hB fun y => by rw [form_rho hB, h]

/-- Definition 10.1, the other description: `ρ = ∑ e_i ⋆ e^i` for every pair of dual bases. -/
theorem rho_eq_sum : E.rho hB = ∑ i, E.mul (b i) (E.B.dualBasis hB b i) := by
  refine eq_of_form hB fun x => ?_
  rw [form_rho, trace_eq_sum hB b, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [L, E.assoc_form, E.symm]

variable (E) in
/-- Definition 10.1: the operator `M = ∑ L_{e_i} L_{e^i}`, written with a fixed basis. By
`Mop_eq_sum` every pair of dual bases gives the same operator. -/
noncomputable def Mop (hB : E.B.Nondegenerate) : Module.End k V :=
  ∑ i, E.L (Module.finBasis k V i) * E.L (E.B.dualBasis hB (Module.finBasis k V) i)

theorem Mop_eq_sum : E.Mop hB = ∑ i, E.L (b i) * E.L (E.B.dualBasis hB b i) :=
  sum_indep hB (Module.finBasis k V) b ((LinearMap.mul k (Module.End k V)).compl₁₂ E.mul E.mul)

lemma Mop_apply (x : V) :
    E.Mop hB x = ∑ i, E.mul (b i) (E.mul (E.B.dualBasis hB b i) x) := by
  rw [Mop_eq_sum hB b, LinearMap.sum_apply]; rfl

lemma Mop_apply' (x : V) :
    E.Mop hB x = ∑ i, E.mul (E.B.dualBasis hB b i) (E.mul (b i) x) := by
  have h := sum_swap hB b ((LinearMap.mul k (Module.End k V)).compl₁₂ E.mul E.mul)
  rw [Mop_eq_sum hB b]
  refine (LinearMap.congr_fun h x).trans ?_
  rw [LinearMap.sum_apply]
  rfl

lemma Mop_adj (x y : V) : E.B (E.Mop hB x) y = E.B x (E.Mop hB y) := by
  let b := Module.finBasis k V
  rw [Mop_apply hB b, Mop_apply' hB b, map_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [E.mul_adj, E.mul_adj]

/-- `∑_{j,l} c(x, e_j, e_l) c(y, e^j, e^l) = B(M x, y)`. -/
lemma sum_c_c (x y : V) :
    ∑ j, ∑ l, E.c x (b j) (b l) * E.c y (E.B.dualBasis hB b j) (E.B.dualBasis hB b l) =
      E.B (E.Mop hB x) y := by
  simp only [c, sum_form]
  rw [Mop_apply' hB b, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [E.mul_adj (E.B.dualBasis hB b j), E.comm x, E.comm y]

/-- The Gram form `G(x, y) = ∑_{j,l} c(x, e_j, e_l) c(y, e^j, e^l)` of Lemma 10.2. -/
noncomputable def gram (hB : E.B.Nondegenerate) (x y : V) : k :=
  ∑ j, ∑ l, E.c x (Module.finBasis k V j) (Module.finBasis k V l) *
    E.c y (E.B.dualBasis hB (Module.finBasis k V) j) (E.B.dualBasis hB (Module.finBasis k V) l)

/-- The full contraction `‖c‖² = ∑ c_{ijl} c^{ijl}`. -/
noncomputable def normSq (hB : E.B.Nondegenerate) : k :=
  ∑ i, ∑ j, ∑ l, E.c (Module.finBasis k V i) (Module.finBasis k V j) (Module.finBasis k V l) *
    E.c (E.B.dualBasis hB (Module.finBasis k V) i) (E.B.dualBasis hB (Module.finBasis k V) j)
      (E.B.dualBasis hB (Module.finBasis k V) l)

/-- The Gram form is computed by every pair of dual bases. -/
theorem gram_eq_sum (x y : V) : E.gram hB x y =
    ∑ j, ∑ l, E.c x (b j) (b l) * E.c y (E.B.dualBasis hB b j) (E.B.dualBasis hB b l) := by
  rw [gram, sum_c_c, sum_c_c]

/-- `‖c‖²` is computed by every pair of dual bases. -/
theorem normSq_eq_sum : E.normSq hB = ∑ i, ∑ j, ∑ l, E.c (b i) (b j) (b l) *
    E.c (E.B.dualBasis hB b i) (E.B.dualBasis hB b j) (E.B.dualBasis hB b l) := by
  simp only [normSq, sum_c_c]
  rw [← trace_eq_sum, ← trace_eq_sum]

/-- Lemma 10.2, first part: `Tr(L_x L_y) = G(x, y)`. It needs only axiom (M). -/
theorem trace_mul_L (x y : V) : trace k V (E.L x * E.L y) = E.gram hB x y := by
  let b := Module.finBasis k V
  rw [LinearMap.trace_mul_comm, trace_eq_sum hB b, gram]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [c]
  rw [sum_form]
  change E.B (E.mul y (E.mul x (b j))) _ = _
  rw [E.mul_adj]

/-- `‖c‖² = Tr M`, for every product with (M). -/
theorem normSq_eq_trace : E.normSq hB = trace k V (E.Mop hB) := by
  rw [trace_eq_sum hB (Module.finBasis k V), normSq]
  simp only [sum_c_c]

lemma trace_L_rho : trace k V (E.L (E.rho hB)) = E.B (E.rho hB) (E.rho hB) :=
  (form_rho hB _).symm

end MetricAlgebra

/-! ### Contraction of the polarized identity -/

open MetricAlgebra

variable [FiniteDimensional k V] {E : EiconalAlgebra k V} [CharZero k] (hB : E.B.Nondegenerate)

/-- Lemma 10.1, equation (26): `L_ρ + 2M = ((n + 2)/6) I`. -/
theorem contraction : E.L (E.rho hB) + (2 : k) • E.Mop hB =
    (((finrank k V : k) + 2) / 6) • (1 : Module.End k V) := by
  classical
  let b := Module.finBasis k V
  let b' := E.B.dualBasis hB b
  ext x
  have h : ∑ i, (E.mul x (E.mul (b i) (b' i)) + E.mul (b i) (E.mul (b' i) x) +
      E.mul (b' i) (E.mul x (b i))) =
      ∑ i, (6 : k)⁻¹ • (E.B x (b i) • b' i + E.B (b i) (b' i) • x + E.B (b' i) x • b i) :=
    Finset.sum_congr rfl fun i _ => E.polarized x (b i) (b' i)
  have h1 : ∑ i, E.B (b i) (b' i) • x = (finrank k V : k) • x := by
    rw [← Finset.sum_smul]
    congr 1
    have := trace_eq_sum hB b 1
    rw [LinearMap.trace_one] at this
    exact this.symm
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, h1] at h
  have s1 := sum_left' hB b LinearMap.id x
  have s2 := sum_right hB b LinearMap.id x
  simp only [LinearMap.id_apply] at s1 s2
  rw [← map_sum, ← rho_eq_sum, ← Mop_apply, s1, s2] at h
  have h2 : ∑ i, E.mul (b' i) (E.mul x (b i)) = E.Mop hB x := by
    rw [Mop_apply' hB b]; exact Finset.sum_congr rfl fun i _ => by rw [E.comm x]
  rw [h2] at h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
  rw [L, E.comm]
  linear_combination (norm := module) h

/-- Lemma 10.1 solved for `M`: `M = ((n+2)/12) I - ½ L_ρ`. -/
theorem Mop_eq : E.Mop hB = (((finrank k V : k) + 2) / 12) • (1 : Module.End k V) -
    (2⁻¹ : k) • E.L (E.rho hB) := by
  linear_combination (norm := module) (2⁻¹ : k) • contraction hB

/-- Equation (27): `Tr M = n(n+2)/12 - ½ B(ρ,ρ)`. -/
theorem trace_Mop : trace k V (E.Mop hB) =
    (finrank k V : k) * (finrank k V + 2) / 12 - 2⁻¹ * E.B (E.rho hB) (E.rho hB) := by
  rw [Mop_eq hB, map_sub, map_smul, map_smul, LinearMap.trace_one, trace_L_rho, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Lemma 10.2: `Tr(L_a L_b) = G(a,b)` for all `a, b`, and
`‖c‖² = Tr M = n(n+2)/12 - ½ B(ρ,ρ)`. -/
theorem gram_form : (∀ x y, trace k V (E.L x * E.L y) = E.gram hB x y) ∧
    E.normSq hB = trace k V (E.Mop hB) ∧
    E.normSq hB = (finrank k V : k) * (finrank k V + 2) / 12 -
      2⁻¹ * E.B (E.rho hB) (E.rho hB) :=
  ⟨trace_mul_L hB, normSq_eq_trace hB, by rw [normSq_eq_trace, trace_Mop]⟩

omit [CharZero k] in
/-- Definition 10.1: for every basis `e_i` with dual basis `e^i`, `ρ = ∑ e_i ⋆ e^i`, equivalently
`B(ρ, x) = Tr L_x` for every `x` (equation (25)); `M = ∑ L_{e_i} L_{e^i}`; and
`‖c‖² = ∑ c_{ijl} c^{ijl}`. -/
theorem definition_ten_one {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V) :
    E.rho hB = ∑ i, E.mul (b i) (E.B.dualBasis hB b i) ∧
      (∀ x, E.B (E.rho hB) x = trace k V (E.L x)) ∧
      E.Mop hB = ∑ i, E.L (b i) * E.L (E.B.dualBasis hB b i) ∧
      E.normSq hB = ∑ i, ∑ j, ∑ l, E.c (b i) (b j) (b l) *
        E.c (E.B.dualBasis hB b i) (E.B.dualBasis hB b j) (E.B.dualBasis hB b l) :=
  ⟨rho_eq_sum hB b, form_rho hB, Mop_eq_sum hB b, normSq_eq_sum hB b⟩

end EiconalAlgebra
