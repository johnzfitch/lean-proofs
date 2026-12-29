/-
"The Weight-Four Datum", Section 2.2, for Lemma 2.2: the space `Sy` of symmetric operators on `𝔣₄`,
which stands for `Sym² 𝔣₄`, with its Casimir operator.

`C₂ S = 36 S - 2 A S` with `A S = -∑_C ad T_C S ad T_C` (`casimir_opA`), and on the operators of
trace zero `(A + 2)(A - 5) = 0` (`opA_quadratic`). The file also has the traces of `A`, of the
transpose and of their product on the space of all operators on `𝔣₄`. They are computed with the
operators `Z ↦ ⟨T_d, Z⟩ T_c`.
-/
import WeightFourDatum.Branching

namespace WeightFourDatum

noncomputable section

open Albert
open LinearMap (trace)
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The space of symmetric operators on `𝔣₄`, which stands for `Sym² 𝔣₄`. -/
def Sy : Submodule ℝ (Module.End ℝ f4) where
  carrier := {S | ∀ X Y, (inner ℝ (S X) Y : ℝ) = inner ℝ X (S Y)}
  add_mem' {S S'} h h' X Y := by
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right, h X Y, h' X Y]
  zero_mem' X Y := by simp
  smul_mem' r S h X Y := by
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, h X Y]

/-- The action of `Z` on operators, `S ↦ [ad Z, S]`. -/
def lieE (Z : f4) : Module.End ℝ (Module.End ℝ f4) :=
  LinearMap.mulLeft ℝ (LieAlgebra.ad ℝ f4 Z) - LinearMap.mulRight ℝ (LieAlgebra.ad ℝ f4 Z)

lemma lieE_apply (Z : f4) (S : Module.End ℝ f4) (X : f4) :
    lieE Z S X = ⁅Z, S X⁆ - S ⁅Z, X⁆ := rfl

/-- `A S = -∑_C ad T_C S ad T_C`. -/
def opA : Module.End ℝ (Module.End ℝ f4) :=
  -∑ c, LinearMap.mulLeft ℝ (LieAlgebra.ad ℝ f4 (stdOrthonormalBasis ℝ f4 c)) *
    LinearMap.mulRight ℝ (LieAlgebra.ad ℝ f4 (stdOrthonormalBasis ℝ f4 c))

lemma opA_apply (S : Module.End ℝ f4) (X : f4) : opA S X =
    -∑ c, ⁅stdOrthonormalBasis ℝ f4 c, S ⁅stdOrthonormalBasis ℝ f4 c, X⁆⁆ := by
  rw [opA, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

/-- The Casimir operator on `𝔣₄ ⊗ 𝔣₄`, written on operators: `C₂ = -∑_C T_C T_C = 36 - 2 A`. -/
theorem casimir_opA (S : Module.End ℝ f4) :
    (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) * lieE (stdOrthonormalBasis ℝ f4 c)) S =
      (36 : ℝ) • S - (2 : ℝ) • opA S := by
  let t := stdOrthonormalBasis ℝ f4
  refine LinearMap.ext fun X => ?_
  have h : ∀ c, (lieE (t c) * lieE (t c)) S X =
      ⁅t c, ⁅t c, S X⁆⁆ - (2 : ℝ) • ⁅t c, S ⁅t c, X⁆⁆ + S ⁅t c, ⁅t c, X⁆⁆ := fun c => by
    rw [Module.End.mul_apply]
    simp only [lieE_apply, lie_sub]; module
  rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_congr rfl fun c _ => h c, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_lie_lie, ← map_sum, sum_lie_lie, ← Finset.smul_sum, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, opA_apply, map_neg, map_smul]
  module

lemma opA_mem {S : Module.End ℝ f4} (hS : S ∈ Sy) : opA S ∈ Sy := fun X Y => by
  rw [opA_apply, opA_apply, inner_neg_left, inner_neg_right, sum_inner, inner_sum]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  have h : ∀ U W : f4, (inner ℝ ⁅stdOrthonormalBasis ℝ f4 c, U⁆ W : ℝ) =
      -inner ℝ U ⁅stdOrthonormalBasis ℝ f4 c, W⁆ := fun U W => by
    rw [← lie_skew, inner_neg_left, inner_lie]
  have h' := h X (S ⁅stdOrthonormalBasis ℝ f4 c, Y⁆)
  rw [h, hS, h', neg_neg]

lemma lieE_mem (Z : f4) {S : Module.End ℝ f4} (hS : S ∈ Sy) : lieE Z S ∈ Sy := fun X Y => by
  have h : ∀ U W : f4, (inner ℝ ⁅Z, U⁆ W : ℝ) = -inner ℝ U ⁅Z, W⁆ := fun U W => by
    rw [← lie_skew, inner_neg_left, inner_lie]
  have h1 := h X (S Y)
  rw [lieE_apply, lieE_apply, inner_sub_left, inner_sub_right, h, hS, hS, h1]
  ring

/-- The part of `Sym² 𝔣₄` with trace zero. -/
def Sy0 : Submodule ℝ (Module.End ℝ f4) := Sy ⊓ LinearMap.ker (trace ℝ f4)

lemma opA_mem0 {S : Module.End ℝ f4} (hS : S ∈ Sy0) : opA S ∈ Sy0 := by
  refine ⟨opA_mem hS.1, LinearMap.mem_ker.2 ?_⟩
  rw [trace_eighteen (stdOrthonormalBasis ℝ f4) hS.1 (S' := opA S) fun X => by
    rw [opA_apply, neg_neg], LinearMap.mem_ker.1 hS.2, mul_zero]

/-- On the part with trace zero, `A² = 3 A + 10`, that is `(A + 2)(A - 5) = 0`. -/
theorem opA_quadratic {S : Module.End ℝ f4} (hS : S ∈ Sy0) :
    opA (opA S) = (3 : ℝ) • opA S + (10 : ℝ) • S := by
  let t := stdOrthonormalBasis ℝ f4
  have hA : ∀ (S : Module.End ℝ f4) (X : f4), ∑ c, ⁅t c, S ⁅t c, X⁆⁆ = -opA S X := fun S X => by
    rw [opA_apply, neg_neg]
  have h1 := con_five t hS.1 (opA_mem hS.1) (hA S) (LinearMap.mem_ker.1 hS.2)
  have h2 : opA S - (5 : ℝ) • S ∈ Sy := sub_mem (opA_mem hS.1) (Sy.smul_mem _ hS.1)
  have h3 := eq_of_con_eq_zero t h2 (opA_mem h2) (hA _) h1
  rw [map_sub, map_smul] at h3
  linear_combination (norm := module) h3

/-! ### Traces of maps on operators -/

/-- The trace of a map that is given by its values on a finite family with dual forms. -/
lemma trace_eq_sum_dual {E ι : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] (u : ι → E) (φ : ι → E →ₗ[ℝ] ℝ) (h : ∀ x, ∑ i, φ i x • u i = x)
    (f : Module.End ℝ E) : trace ℝ E f = ∑ i, φ i (f (u i)) := by
  have h1 : f = ∑ i, LinearMap.toSpanSingleton ℝ E (f (u i)) ∘ₗ φ i := LinearMap.ext fun x => by
    conv_lhs => rw [← h x]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  conv_lhs => rw [h1]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ (.singleton Unit ℝ)]
  simp

/-- The operator `Z ↦ ⟨T_d, Z⟩ T_c`. -/
def mu (p : Fin (finrank ℝ f4) × Fin (finrank ℝ f4)) : Module.End ℝ f4 :=
  LinearMap.toSpanSingleton ℝ f4 (stdOrthonormalBasis ℝ f4 p.1) ∘ₗ
    innerₗ f4 (stdOrthonormalBasis ℝ f4 p.2)

lemma mu_apply (p : Fin (finrank ℝ f4) × Fin (finrank ℝ f4)) (Z : f4) : mu p Z =
    (inner ℝ (stdOrthonormalBasis ℝ f4 p.2) Z : ℝ) • stdOrthonormalBasis ℝ f4 p.1 := rfl

/-- The form `S ↦ ⟨T_c, S T_d⟩`. -/
def nu (p : Fin (finrank ℝ f4) × Fin (finrank ℝ f4)) : Module.End ℝ f4 →ₗ[ℝ] ℝ :=
  innerₗ f4 (stdOrthonormalBasis ℝ f4 p.1) ∘ₗ LinearMap.applyₗ (stdOrthonormalBasis ℝ f4 p.2)

lemma nu_apply (p : Fin (finrank ℝ f4) × Fin (finrank ℝ f4)) (S : Module.End ℝ f4) :
    nu p S = inner ℝ (stdOrthonormalBasis ℝ f4 p.1) (S (stdOrthonormalBasis ℝ f4 p.2)) := rfl

lemma sum_nu_mu (S : Module.End ℝ f4) : ∑ p, nu p S • mu p = S := by
  let t := stdOrthonormalBasis ℝ f4
  refine t.toBasis.ext fun d => ?_
  rw [OrthonormalBasis.coe_toBasis, LinearMap.sum_apply, Fintype.sum_prod_type]
  have h : ∀ c d', (nu (c, d') S • mu (c, d')) (t d) =
      if d' = d then (inner ℝ (t c) (S (t d')) : ℝ) • t c else 0 := fun c d' => by
    rw [LinearMap.smul_apply, mu_apply, nu_apply, t.inner_eq_ite]
    split_ifs <;> simp [t]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_rhs => rw [← t.sum_repr (S (t d))]
  simp only [t.repr_apply_apply]

/-- The transpose. -/
def tp : Module.End ℝ (Module.End ℝ f4) where
  toFun S := LinearMap.adjoint S
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma tp_apply (S : Module.End ℝ f4) : tp S = LinearMap.adjoint S := rfl

lemma tp_mu (c d : Fin (finrank ℝ f4)) : tp (mu (c, d)) = mu (d, c) := by
  refine LinearMap.ext fun Z => ext_inner_right ℝ fun W => ?_
  rw [tp_apply, LinearMap.adjoint_inner_left, mu_apply, mu_apply, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm Z]
  ring

lemma inner_lie_self (Z X : f4) : (inner ℝ X ⁅Z, X⁆ : ℝ) = 0 := by
  rw [← lie_skew, inner_neg_right, ← inner_lie, lie_self, inner_zero_left, neg_zero]

lemma trace_opA : trace ℝ (Module.End ℝ f4) opA = 0 := by
  rw [trace_eq_sum_dual mu nu sum_nu_mu]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [nu_apply, opA_apply, inner_neg_right, inner_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [mu_apply, lie_smul, real_inner_smul_right, inner_lie_self, zero_mul]

lemma trace_opA_tp : trace ℝ (Module.End ℝ f4) (opA * tp) = -936 := by
  let t := stdOrthonormalBasis ℝ f4
  rw [trace_eq_sum_dual mu nu sum_nu_mu, Fintype.sum_prod_type_right]
  have h1 : ∀ X : f4, ∑ c, (inner ℝ ⁅t c, X⁆ ⁅t c, X⁆ : ℝ) = 18 * inner ℝ X X := fun X => by
    have h : ∀ c, (inner ℝ ⁅t c, X⁆ ⁅t c, X⁆ : ℝ) = -inner ℝ ⁅t c, ⁅t c, X⁆⁆ X := fun c => by
      rw [← inner_lie, ← lie_skew ⁅t c, X⁆ (t c), inner_neg_left]
    rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_neg_distrib, ← sum_inner, sum_lie_lie,
      inner_neg_left, neg_neg, real_inner_smul_left]
  have h2 : ∀ d, ∑ c, nu (c, d) ((opA * tp) (mu (c, d))) = -18 := fun d => by
    have h3 : ∀ c, nu (c, d) ((opA * tp) (mu (c, d))) =
        -∑ e, inner ℝ ⁅t e, t d⁆ (t c) * inner ℝ ⁅t e, t d⁆ (t c) := fun c => by
      rw [Module.End.mul_apply, tp_mu, nu_apply, opA_apply, inner_neg_right, inner_sum]
      refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
      rw [mu_apply, lie_smul, real_inner_smul_right, real_inner_comm ⁅t e, t d⁆ (t c)]
    rw [Finset.sum_congr rfl fun c _ => h3 c, Finset.sum_neg_distrib, Finset.sum_comm]
    simp only [sum_inner_mul_inner', h1]
    rw [inner_self_eq_one]; norm_num
  rw [Finset.sum_congr rfl fun d _ => h2 d, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_f4]
  norm_num

lemma trace_tp : trace ℝ (Module.End ℝ f4) tp = 52 := by
  let t := stdOrthonormalBasis ℝ f4
  rw [trace_eq_sum_dual mu nu sum_nu_mu, Fintype.sum_prod_type_right]
  have h : ∀ d, ∑ c, nu (c, d) (tp (mu (c, d))) = 1 := fun d => by
    have h3 : ∀ c, nu (c, d) (tp (mu (c, d))) = inner ℝ (t d) (t c) * inner ℝ (t d) (t c) :=
      fun c => by
        rw [tp_mu, nu_apply, mu_apply, real_inner_smul_right, real_inner_comm (t d) (t c)]
    rw [Finset.sum_congr rfl fun c _ => h3 c, sum_inner_mul_inner', inner_self_eq_one]
  rw [Finset.sum_congr rfl fun d _ => h d, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_f4]
  norm_num

end

end WeightFourDatum
