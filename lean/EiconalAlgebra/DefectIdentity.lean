/-
"Eiconal Algebras in Dimension Twenty-Six", Proposition 10.4: the adjoint `D_c*`, the operator
identity (D) for `D_c* D_c` on `so(V, B)`, and its trace.

`D_c*` is the adjoint of `D_c` for the form (20) on `so(V, B)` and the full contraction with `B⁻¹`
on trilinear forms. The nine terms of the paper's proof are grouped by the symmetry of `D_c A`
first, so that only three sums are left. The identity (32) is proved for every commutative
`B`-associative product, as the paper remarks; (E) is used once, through Lemma 10.1.
-/
import EiconalAlgebra.Defect

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace MetricAlgebra

variable {E : MetricAlgebra k V} (hB : E.B.Nondegenerate) (b : Basis ι k V)

/-! ### The full contraction of trilinear forms -/

omit [FiniteDimensional k V] [DecidableEq ι] in
private lemma sum_rot {κ : Type*} [Fintype κ] (f : κ → ι → ι → k) :
    ∑ i, ∑ j, ∑ l, f i j l = ∑ j, ∑ l, ∑ i, f i j l := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- The full contraction `⟨F, G⟩ = ∑ F(e_i,e_j,e_l) G(e^i,e^j,e^l)` of two trilinear forms, written
with a fixed basis; `triPair_eq_sum` gives it for every basis. -/
noncomputable def triPair : LinearMap.BilinForm k E.Tri :=
  LinearMap.mk₂ k (fun F G => ∑ i, ∑ j, ∑ l, F (Module.finBasis k V i) (Module.finBasis k V j)
      (Module.finBasis k V l) * G (E.B.dualBasis hB (Module.finBasis k V) i)
      (E.B.dualBasis hB (Module.finBasis k V) j) (E.B.dualBasis hB (Module.finBasis k V) l))
    (fun F F' G => by simp [add_mul, Finset.sum_add_distrib])
    (fun a F G => by simp [mul_assoc, Finset.mul_sum])
    (fun F G G' => by simp [mul_add, Finset.sum_add_distrib])
    (fun a F G => by simp [mul_left_comm, Finset.mul_sum])

/-- The full contraction does not depend on the pair of dual bases. -/
theorem triPair_eq_sum (F G : E.Tri) : triPair hB F G = ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) *
    G (E.B.dualBasis hB b i) (E.B.dualBasis hB b j) (E.B.dualBasis hB b l) := by
  let β := Module.finBasis k V
  let β' := E.B.dualBasis hB β
  let b' := E.B.dualBasis hB b
  have h3 : ∀ x y x' y', ∑ l, F x y (β l) * G x' y' (β' l) = ∑ l, F x y (b l) * G x' y' (b' l) :=
    fun x y x' y' => sum_indep hB β b
      ((LinearMap.mul k k).compl₁₂ (F x y) (G x' y'))
  have h2 : ∀ x x', ∑ j, ∑ l, F x (β j) (b l) * G x' (β' j) (b' l) =
      ∑ j, ∑ l, F x (b j) (b l) * G x' (b' j) (b' l) := fun x x' => by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => sum_indep hB β b
      ((LinearMap.mul k k).compl₁₂ ((F x).flip (b l)) ((G x').flip (b' l)))
  have h1 : ∑ i, ∑ j, ∑ l, F (β i) (b j) (b l) * G (β' i) (b' j) (b' l) =
      ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) * G (b' i) (b' j) (b' l) := by
    rw [sum_rot, sum_rot (κ := ι)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    exact sum_indep hB β b ((LinearMap.mul k k).compl₁₂
      ((LinearMap.applyₗ (b l)) ∘ₗ (F.flip (b j))) ((LinearMap.applyₗ (b' l)) ∘ₗ (G.flip (b' j))))
  change ∑ i, ∑ j, ∑ l, F (β i) (β j) (β l) * G (β' i) (β' j) (β' l) = _
  simp only [h3, h2]
  exact h1

/-- `‖c‖²` is the full contraction of `c` with itself. -/
theorem normSq_eq_triPair : E.normSq hB = triPair hB E.cTri E.cTri := rfl

/-! ### The adjoint of `D_c` -/

variable [CharZero k]

/-- The adjoint `D_c*`, from trilinear forms to `so(V, B)`: the operator with
`⟨D_c* F, A⟩ = ⟨F, D_c A⟩` (`pair_Dstar`). -/
noncomputable def Dstar : E.Tri →ₗ[k] E.so :=
  (E.pair.toDual (pair_nondegenerate hB)).symm.toLinearMap ∘ₗ (triPair hB).compl₂ E.DcSo

/-- The defining property of the adjoint. -/
theorem pair_Dstar (F : E.Tri) (A : E.so) :
    E.pair (Dstar hB F) A = triPair hB F (E.DcSo A) :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := pair_nondegenerate hB) _ A

/-- The operator `D_c* D_c` on `so(V, B)`. -/
noncomputable def DstarD : Module.End k E.so := Dstar hB ∘ₗ E.DcSo

theorem pair_DstarD (A A' : E.so) :
    E.pair (DstarD hB A) A' = triPair hB (E.DcSo A) (E.DcSo A') := pair_Dstar hB _ _

omit [FiniteDimensional k V] [CharZero k] in
/-- `S A + A S` is `B`-skew for self-adjoint `S` and skew `A`. -/
lemma antiComm_mem {S : Module.End k V} (hS : ∀ x y, E.B (S x) y = E.B x (S y)) (A : E.so) :
    S * (A : Module.End k V) + (A : Module.End k V) * S ∈ E.so := by
  rw [mem_so]
  intro x y
  simp only [LinearMap.add_apply, Module.End.mul_apply, map_add, hS, E.so_skew]
  ring

/-- The operator `{S, ·}`: `A ↦ S A + A S` on `so(V, B)`, for `B`-self-adjoint `S`. -/
def antiComm (S : Module.End k V) (hS : ∀ x y, E.B (S x) y = E.B x (S y)) :
    Module.End k E.so :=
  (LinearMap.mulLeft k S + LinearMap.mulRight k S).restrict (p := E.so.toSubmodule)
    (q := E.so.toSubmodule) fun A hA => antiComm_mem hS ⟨A, hA⟩

omit [FiniteDimensional k V] [CharZero k] in
@[simp] lemma antiComm_coe (S : Module.End k V) (hS : ∀ x y, E.B (S x) y = E.B x (S y))
    (A : E.so) : (antiComm S hS A : Module.End k V) =
      S * (A : Module.End k V) + (A : Module.End k V) * S := rfl

/-! ### The three sums -/

variable (A A' : E.so)

omit [CharZero k] in
/-- `∑ L_{e^i} L_{A e_i} = -∑ L_{A e_i} L_{e^i}` for skew `A`. -/
lemma sum_L_L (A : E.so) : ∑ i, E.L (E.B.dualBasis hB b i) * E.L ((A : Module.End k V) (b i)) =
    -(RstarEnd hB (A : Module.End k V) - (3⁻¹ : k) • (A : Module.End k V)) := by
  let f := (LinearMap.mul k (Module.End k V)).compl₁₂ E.mul E.mul
  have h1 := sum_adj hB b (A := (A : Module.End k V)) (A' := -(A : Module.End k V))
    (fun x y => by rw [E.so_skew, LinearMap.neg_apply, map_neg]) f
  have h2 := sum_swap hB b (f.compl₂ (A : Module.End k V))
  have h3 : ∑ i, f (b i) ((-(A : Module.End k V)) (E.B.dualBasis hB b i)) =
      -∑ i, f.compl₂ (A : Module.End k V) (b i) (E.B.dualBasis hB b i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.neg_apply, map_neg, LinearMap.compl₂_apply]
  rw [h3, h2] at h1
  rw [RstarEnd_apply hB b, add_sub_cancel_right]
  exact (neg_eq_iff_eq_neg.2 h1).symm

omit [CharZero k] in
/-- The "same slot" sum: `∑ c(Ae_i,e_j,e_l) c(A'e^i,e^j,e^l) = -Tr(A' M A)`. -/
lemma sum_same : ∑ i, ∑ j, ∑ l, E.c ((A : Module.End k V) (b i)) (b j) (b l) *
      E.c ((A' : Module.End k V) (E.B.dualBasis hB b i)) (E.B.dualBasis hB b j)
        (E.B.dualBasis hB b l) =
    -trace k V ((A' : Module.End k V) * E.Mop hB * (A : Module.End k V)) := by
  simp only [sum_c_c]
  rw [trace_eq_sum hB b, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Module.End.mul_apply, Module.End.mul_apply, E.so_skew, neg_neg]

omit [CharZero k] in
/-- The "different slot" sum: `∑ c(e_i,Ae_j,e_l) c(A'e^i,e^j,e^l) = Tr(A' (R_*A - ⅓A))`. -/
lemma sum_diff : ∑ i, ∑ j, ∑ l, E.c (b i) ((A : Module.End k V) (b j)) (b l) *
      E.c ((A' : Module.End k V) (E.B.dualBasis hB b i)) (E.B.dualBasis hB b j)
        (E.B.dualBasis hB b l) =
    trace k V ((A' : Module.End k V) *
      (RstarEnd hB (A : Module.End k V) - (3⁻¹ : k) • (A : Module.End k V))) := by
  have h := sum_L_L hB b A
  rw [← neg_neg (RstarEnd hB (A : Module.End k V) - _), ← h, trace_eq_sum hB b]
  simp only [c, sum_form]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.End.mul_apply, E.so_skew, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, neg_neg,
    LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Module.End.mul_apply, L, L, E.mul_adj (E.B.dualBasis hB b j), E.comm _ (b i),
    E.comm (E.B.dualBasis hB b j)]

omit [FiniteDimensional k V] [CharZero k] in
/-- By the symmetry of `F`, the pairing of `F` with `D_c A'` is three times one sum. -/
lemma sum_sym (F : E.Tri) (h1 : ∀ x y z, F x y z = F y x z) (h2 : ∀ x y z, F x y z = F x z y) :
    ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) * E.Dc (A' : Module.End k V) (E.B.dualBasis hB b i)
      (E.B.dualBasis hB b j) (E.B.dualBasis hB b l) =
    3 * ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) *
      E.c ((A' : Module.End k V) (E.B.dualBasis hB b i)) (E.B.dualBasis hB b j)
        (E.B.dualBasis hB b l) := by
  let b' := E.B.dualBasis hB b
  let T := (A' : Module.End k V)
  have e1 : ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) * E.c (b' i) (T (b' j)) (b' l) =
      ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) * E.c (T (b' i)) (b' j) (b' l) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun l _ => by rw [h1, E.c_swap]
  have e2 : ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) * E.c (b' i) (b' j) (T (b' l)) =
      ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) * E.c (b' i) (T (b' j)) (b' l) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by rw [h2, E.c_swap']
  simp only [Dc_apply, mul_add, Finset.sum_add_distrib]
  change ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) * E.c (T (b' i)) (b' j) (b' l) +
    ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) * E.c (b' i) (T (b' j)) (b' l) +
    ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) * E.c (b' i) (b' j) (T (b' l)) = _
  rw [e2, e1]; ring

omit [CharZero k] in
/-- The nine terms of `⟨D_c A, D_c A'⟩`. -/
lemma triPair_Dc : triPair hB (E.DcSo A) (E.DcSo A') =
    -3 * trace k V ((A' : Module.End k V) * E.Mop hB * (A : Module.End k V)) +
    6 * trace k V ((A' : Module.End k V) *
      (RstarEnd hB (A : Module.End k V) - (3⁻¹ : k) • (A : Module.End k V))) := by
  let b := Module.finBasis k V
  rw [triPair_eq_sum hB b]
  simp only [DcSo_apply]
  rw [sum_sym hB b A' (E.Dc A) (E.Dc_swap A) (E.Dc_swap' A)]
  have e3 : ∑ i, ∑ j, ∑ l, E.c (b i) (b j) ((A : Module.End k V) (b l)) *
      E.c ((A' : Module.End k V) (E.B.dualBasis hB b i)) (E.B.dualBasis hB b j)
        (E.B.dualBasis hB b l) = ∑ i, ∑ j, ∑ l, E.c (b i) ((A : Module.End k V) (b j)) (b l) *
      E.c ((A' : Module.End k V) (E.B.dualBasis hB b i)) (E.B.dualBasis hB b j)
        (E.B.dualBasis hB b l) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
      rw [E.c_swap', E.c_swap' ((A' : Module.End k V) _)]
  simp only [Dc_apply, add_mul, Finset.sum_add_distrib]
  rw [e3, sum_same, sum_diff]; ring

omit [CharZero k] in
/-- `Tr(A S A') = Tr(A' S A)` for skew `A, A'` and self-adjoint `S`. -/
lemma trace_adj3 {S : Module.End k V} (hB : E.B.Nondegenerate)
    (hS : ∀ x y, E.B (S x) y = E.B x (S y)) (A A' : E.so) :
    trace k V ((A : Module.End k V) * S * (A' : Module.End k V)) =
      trace k V ((A' : Module.End k V) * S * (A : Module.End k V)) :=
  trace_adj hB fun x y => by simp only [Module.End.mul_apply, E.so_skew, hS, neg_neg]

/-- Equation (32): `D_c* D_c = 4 I - 12 R_* + 3 {M, ·}` on `so(V, B)`, for every commutative
`B`-associative product with `B` nondegenerate. Axiom (E) is not used. -/
theorem DstarD_general : DstarD hB =
    (4 : k) • (1 : Module.End k E.so) - (12 : k) • Rstar hB +
      (3 : k) • antiComm (E.Mop hB) (Mop_adj hB) := by
  refine LinearMap.ext fun A => pair_ext hB fun A' => ?_
  rw [pair_DstarD, triPair_Dc]
  have h1 : trace k V ((A' : Module.End k V) * E.Mop hB * (A : Module.End k V)) =
      trace k V (E.Mop hB * (A : Module.End k V) * (A' : Module.End k V)) := by
    rw [LinearMap.trace_mul_cycle, LinearMap.trace_mul_cycle]
  have h2 := trace_adj3 hB (Mop_adj hB) A A'
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub,
    map_smul, Module.End.one_apply, pair_apply, antiComm_coe, Rstar_coe, smul_eq_mul, add_mul,
    mul_sub, mul_smul_comm]
  rw [h2, ← h1, LinearMap.trace_mul_comm k (RstarEnd hB (A : Module.End k V)),
    LinearMap.trace_mul_comm k (A : Module.End k V)]
  ring

/-- `Tr {S, ·} = (n - 1) Tr S` on `so(V, B)`. -/
theorem trace_antiComm (hB : E.B.Nondegenerate) (S : Module.End k V)
    (hS : ∀ x y, E.B (S x) y = E.B x (S y)) :
    trace k E.so (antiComm S hS) = ((finrank k V : k) - 1) * trace k V S := by
  let b := Module.finBasis k V
  let b' := E.B.dualBasis hB b
  rw [trace_so hB b, Finset.sum_comm]
  have h : ∀ j, ∑ i, E.B ((antiComm S hS (E.wedgeSo (b i) (b j)) : Module.End k V) (b' i))
      (b' j) = (2 - (finrank k V : k)) * E.B (S (b j)) (b' j) -
        trace k V S * E.B (b j) (b' j) := by
    intro j
    have e1 := sum_wedge hB b (b j)
    have e2 : ∑ i, E.wedge (b i) (b j) (S (b' i)) = S (b j) - trace k V S • b j := by
      have s1 := sum_right' hB b LinearMap.id (S (b j))
      have s2 : ∑ i, E.B (b i) (S (b' i)) = trace k V S := by
        rw [trace_eq_sum hB b]; exact Finset.sum_congr rfl fun i _ => (hS _ _).symm
      simp only [LinearMap.id_apply, hS] at s1
      simp only [wedge_apply, Finset.sum_sub_distrib, ← Finset.sum_smul, s2]
      exact congrArg (· - _) s1
    simp only [antiComm_coe, wedgeSo_coe, LinearMap.add_apply, Module.End.mul_apply]
    rw [← LinearMap.sum_apply, ← map_sum, Finset.sum_add_distrib, ← map_sum, e1, e2]
    simp only [map_smul, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  change -(2⁻¹) * ∑ j, ∑ i, E.B ((antiComm S hS (E.wedgeSo (b i) (b j)) : Module.End k V) (b' i))
      (b' j) = _
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← trace_eq_sum hB b, sum_form_self]
  ring

/-- The first form of the defect trace, for every commutative `B`-associative product:
`Tr(D_c* D_c) = 3(n+1) ‖c‖² - 6 B(ρ,ρ)`. -/
theorem trace_DstarD_general : trace k E.so (DstarD hB) =
    3 * ((finrank k V : k) + 1) * E.normSq hB - 6 * E.B (E.rho hB) (E.rho hB) := by
  rw [DstarD_general, map_add, map_sub, map_smul, map_smul, map_smul, LinearMap.trace_one,
    finrank_so hB, trace_Rstar_general, trace_antiComm hB, normSq_eq_trace]
  simp only [smul_eq_mul]
  ring

end MetricAlgebra

open MetricAlgebra

variable [CharZero k] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)

/-- Proposition 10.4, the defect identity (D): in every nondegenerate eiconal algebra
`D_c* D_c = ((n+10)/2) I - 12 R_* - (3/2) {L_ρ, ·}` on `so(V, B)`. -/
theorem defect_identity : DstarD hB =
    (((finrank k V : k) + 10) / 2) • (1 : Module.End k E.so) - (12 : k) • Rstar hB -
      (3 / 2 : k) • antiComm (E.L (E.rho hB)) (E.mul_adj (E.rho hB)) := by
  rw [DstarD_general]
  refine LinearMap.ext fun A => Subtype.ext ?_
  have h : ((antiComm (E.Mop hB) (Mop_adj hB) A : E.so) : Module.End k V) =
      (((finrank k V : k) + 2) / 6) • (A : Module.End k V) -
        (2⁻¹ : k) • (antiComm (E.L (E.rho hB)) (E.mul_adj (E.rho hB)) A : Module.End k V) := by
    rw [antiComm_coe, antiComm_coe, Mop_eq hB]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  change (4 : k) • (A : Module.End k V) - (12 : k) • (Rstar hB A : Module.End k V) +
      (3 : k) • ((antiComm (E.Mop hB) (Mop_adj hB) A : E.so) : Module.End k V) =
    (((finrank k V : k) + 10) / 2) • (A : Module.End k V) -
      (12 : k) • (Rstar hB A : Module.End k V) -
      (3 / 2 : k) • (antiComm (E.L (E.rho hB)) (E.mul_adj (E.rho hB)) A : Module.End k V)
  rw [h]; module

/-- Proposition 10.4, the defect trace:
`Tr(D_c* D_c) = 3(n+1) ‖c‖² - 6 B(ρ,ρ) = n(n+1)(n+2)/4 - (3(n+5)/2) B(ρ,ρ)`. -/
theorem trace_DstarD : trace k E.so (DstarD hB) =
      3 * ((finrank k V : k) + 1) * E.normSq hB - 6 * E.B (E.rho hB) (E.rho hB) ∧
    trace k E.so (DstarD hB) =
      (finrank k V : k) * (finrank k V + 1) * (finrank k V + 2) / 4 -
        3 * ((finrank k V : k) + 5) / 2 * E.B (E.rho hB) (E.rho hB) := by
  refine ⟨trace_DstarD_general hB, ?_⟩
  rw [trace_DstarD_general, (gram_form hB).2.2]; ring

/-- What `D_c* D_c` is: the operator on `so(V, B)` with
`⟨D_c* D_c A, A'⟩ = ∑ (D_c A)(e_i,e_j,e_l) (D_c A')(e^i,e^j,e^l)` for every pair of dual bases. -/
theorem DstarD_spec {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V) (A A' : E.so) :
    E.pair (DstarD hB A) A' = ∑ i, ∑ j, ∑ l, E.DcSo A (b i) (b j) (b l) *
      E.DcSo A' (E.B.dualBasis hB b i) (E.B.dualBasis hB b j) (E.B.dualBasis hB b l) :=
  (pair_DstarD hB A A').trans (triPair_eq_sum hB b _ _)

omit E hB in
/-- Equation (32) of the proof of Proposition 10.4: `D_c* D_c = 4 I - 12 R_* + 3 {M, ·}` for every
commutative `B`-associative product with `B` nondegenerate; axiom (E) is not used. -/
theorem defect_identity_general (A : MetricAlgebra k V) (hA : A.B.Nondegenerate) :
    DstarD hA = (4 : k) • (1 : Module.End k A.so) - (12 : k) • Rstar hA +
      (3 : k) • antiComm (A.Mop hA) (Mop_adj hA) := DstarD_general hA

end EiconalAlgebra
