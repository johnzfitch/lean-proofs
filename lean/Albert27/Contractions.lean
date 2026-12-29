/-
"Albert 27", Corollary 4.4 and Lemma 9.8: the contractions of the cubic tensor and of the inner
derivations.

`e_i` is an orthonormal basis of a carrier of dimension `n`. All sums come from the polarized
eiconal identity by substitution, as in the paper. The derivation `D_{y,z} = [L_y, L_z]` of `J` acts
on `V` as `E.delta y z`; `inner_der` is the comparison.
-/
import Albert27.CartanCubic

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open LinearMap (trace)

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ V} (hE : IsCarrier E) (hb : IsONB E b)

include hb

omit [DecidableEq ι] hb in
lemma card_eq (b : Basis ι ℝ V) : (Fintype.card ι : ℝ) = finrank ℝ V := by
  rw [Module.finrank_eq_card_basis b]

/-- `Σ B(x, e_i) T e_i = T x`. -/
lemma sum_form_map {W : Type*} [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W) (x : V) :
    ∑ i, E.B x (b i) • T (b i) = T x := by
  conv_rhs => rw [← hb.sum_form x, map_sum]
  simp only [map_smul]

include hE

/-- Corollary 4.4, first contraction: `Σ e_i * e_i = 0`. -/
theorem contr_zero : ∑ i, E.mul (b i) (b i) = 0 := by
  refine eq_zero hE.nondeg fun z => ?_
  rw [map_sum, LinearMap.sum_apply, ← hE.tensor_trace hb z]
  exact Finset.sum_congr rfl fun i _ => (E.c_rot _ _ _).trans (E.c_rot _ _ _)

/-- Corollary 4.4, second contraction: `Σ e_i * (x * e_i) = ((n+2)/12) x`. -/
theorem contr_two (x : V) :
    ∑ i, E.mul (b i) (E.mul x (b i)) = (((finrank ℝ V : ℝ) + 2) / 12) • x := by
  have h : ∀ i, E.mul x (E.mul (b i) (b i)) + (2 : ℝ) • E.mul (b i) (E.mul x (b i)) =
      (6⁻¹ : ℝ) • ((2 : ℝ) • E.B x (b i) • b i + x) := fun i => by
    have h1 := E.polarized x (b i) (b i)
    rw [E.comm (b i) x, E.symm (b i) x, hb i i, ite_eq_left rfl] at h1
    linear_combination (norm := module) h1
  have h2 := Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib, ← map_sum, contr_zero hE hb, map_zero, zero_add, ← Finset.smul_sum,
    ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum, hb.sum_form, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, card_eq b] at h2
  linear_combination (norm := module) (2⁻¹ : ℝ) • h2

lemma contr_three_symm (x y : V) : ∑ i, E.mul (b i) (E.mul x (E.mul y (b i))) =
    ∑ i, E.mul (b i) (E.mul y (E.mul x (b i))) := by
  have := hE.finite
  have key : ∀ x y z, E.B (∑ i, E.mul (b i) (E.mul x (E.mul y (b i)))) z =
      trace ℝ V (E.L z * (E.L x * E.L y)) := fun x y z => by
    rw [hb.trace, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = E.B (E.mul z (E.mul x (E.mul y (b i)))) (b i)
    rw [E.mul_adj z, E.mul_adj (b i), E.comm (b i) z]
  refine eq_of_form hE.nondeg fun z => ?_
  rw [key, key]
  have h := trace_adj hE.nondeg (A := E.L z * (E.L x * E.L y)) (A' := E.L y * E.L x * E.L z)
    fun u v => by
      change E.B (E.mul z (E.mul x (E.mul y u))) v = E.B u (E.mul y (E.mul x (E.mul z v)))
      rw [E.mul_adj, E.mul_adj, E.mul_adj]
  rw [h, LinearMap.trace_mul_comm]

/-- Corollary 4.4, third contraction, second form: `Σ e_i * (x * (y * e_i)) = ((2-n)/24) x*y`. -/
theorem contr_three (x y : V) : ∑ i, E.mul (b i) (E.mul x (E.mul y (b i))) =
    ((2 - (finrank ℝ V : ℝ)) / 24) • E.mul x y := by
  have h : ∀ i, E.mul (b i) (E.mul x (E.mul y (b i))) + E.mul (b i) (E.mul y (E.mul x (b i))) +
      E.mul (b i) (E.mul (E.mul x y) (b i)) = (6⁻¹ : ℝ) • (E.B x y • E.mul (b i) (b i) +
        E.B y (b i) • E.mul x (b i) + E.B x (b i) • E.mul y (b i)) := fun i => by
    have h1 := congrArg (E.mul (b i)) (E.polarized x y (b i))
    simp only [map_add, map_smul] at h1
    rw [E.comm (b i) x, E.symm (b i) x, E.comm (b i) (E.mul x y), E.comm (b i) y] at h1
    exact h1
  have h2 := Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← contr_three_symm hE hb x y,
    contr_two hE hb, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, contr_zero hE hb, sum_form_map hb (E.mul x), sum_form_map hb (E.mul y),
    E.comm y x] at h2
  linear_combination (norm := module) (2⁻¹ : ℝ) • h2

/-- Corollary 4.4, third contraction, first form: `Σ (x * e_i) * (y * e_i) = ((2-n)/24) x*y`. -/
theorem contr_three' (x y : V) : ∑ i, E.mul (E.mul x (b i)) (E.mul y (b i)) =
    ((2 - (finrank ℝ V : ℝ)) / 24) • E.mul x y := by
  have h : ∀ i, E.mul x (E.mul (b i) (E.mul y (b i))) + E.mul (b i) (E.mul x (E.mul y (b i))) +
      E.mul (E.mul x (b i)) (E.mul y (b i)) = (6⁻¹ : ℝ) • (E.B x (b i) • E.mul y (b i) +
        E.c y (b i) (b i) • x + E.B (E.mul x y) (b i) • b i) := fun i => by
    have h1 := E.polarized x (b i) (E.mul y (b i))
    rw [E.comm (E.mul y (b i)) x, E.comm (E.mul y (b i)) (E.mul x (b i)), E.symm (b i),
      E.symm (E.mul y (b i)) x, ← E.mul_adj y x (b i), E.comm y x] at h1
    exact h1
  have h2 := Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← map_sum, contr_two hE hb,
    contr_three hE hb, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_smul, hE.tensor_trace hb, sum_form_map hb (E.mul y), hb.sum_form, E.comm y x,
    map_smul] at h2
  linear_combination (norm := module) h2

/-- Corollary 4.4, last formula: `d_{ipq} d_j^{pq} = ((n+2)/12) g_{ij}`. -/
theorem contr_gram (x y : V) : ∑ p, ∑ q, E.c x (b p) (b q) * E.c y (b p) (b q) =
    ((finrank ℝ V : ℝ) + 2) / 12 * E.B x y := by
  have h : ∀ p, ∑ q, E.c x (b p) (b q) * E.c y (b p) (b q) =
      E.B (E.mul (b p) (E.mul x (b p))) y := fun p => by
    have h := MetricAlgebra.sum_form hb.nondeg b (E.mul x (b p)) (E.mul y (b p))
    rw [hb.dualBasis] at h
    rw [E.mul_adj, E.comm (b p) y]; exact h
  simp only [h]
  rw [← LinearMap.sum_apply, ← map_sum, contr_two hE hb, map_smul, LinearMap.smul_apply,
    smul_eq_mul]

/-- Corollary 4.4 for `n = 26`: the constants are `0`, `7/3`, `-1`, and
`d_{ipq} d_j^{pq} = (7/3) g_{ij}`. -/
theorem contractions_26 (hn : finrank ℝ V = 26) (x y : V) :
    ∑ i, E.mul (b i) (b i) = 0 ∧ ∑ i, E.mul (b i) (E.mul x (b i)) = (7 / 3 : ℝ) • x ∧
      ∑ i, E.mul (E.mul x (b i)) (E.mul y (b i)) = -E.mul x y ∧
      ∑ i, E.mul (b i) (E.mul x (E.mul y (b i))) = -E.mul x y ∧
      ∀ i j, ∑ p, ∑ q, E.c (b i) (b p) (b q) * E.c (b j) (b p) (b q) =
        7 / 3 * E.B (b i) (b j) := by
  refine ⟨contr_zero hE hb, ?_, ?_, ?_, fun i j => ?_⟩
  · rw [contr_two hE hb, hn]; norm_num
  · rw [contr_three' hE hb, hn]; norm_num
  · rw [contr_three hE hb, hn]; norm_num
  · rw [contr_gram hE hb, hn]; norm_num

/-! ### Lemma 9.8 -/

omit hb hE [Fintype ι] [DecidableEq ι] in
/-- Lemma 9.8, equation (34): the derivation `D_{y,z} = [L_y, L_z]` of `J` maps `V` into `V`, and
there `D_{y,z}u = y*(z*u) - z*(y*u) + ⅓(q(z,u)y - q(y,u)z)`. -/
theorem inner_der (y z u : V) :
    J.ofV E y * (J.ofV E z * J.ofV E u) - J.ofV E z * (J.ofV E y * J.ofV E u) =
        J.ofV E (E.delta y z u) ∧
      E.delta y z u = E.mul y (E.mul z u) - E.mul z (E.mul y u) +
        (1 / 3 : ℝ) • (E.B z u • y - E.B y u • z) := by
  refine ⟨?_, by rw [delta_apply, one_div]⟩
  have h := (lie_mulLeft E y z).2 u
  rw [← h]; rfl

/-- Lemma 9.8, first contraction: `Σ D_{y,e_i} e_i = ((n-2)/4) y`. -/
theorem contr_der_one (y : V) :
    ∑ i, E.delta y (b i) (b i) = (((finrank ℝ V : ℝ) - 2) / 4) • y := by
  have h : ∀ i, E.delta y (b i) (b i) = E.mul y (E.mul (b i) (b i)) -
      E.mul (b i) (E.mul y (b i)) + (3⁻¹ : ℝ) • (y - E.B y (b i) • b i) := fun i => by
    rw [delta_apply, hb i i, ite_eq_left rfl, one_smul]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← map_sum, contr_zero hE hb, contr_two hE hb, ← Finset.smul_sum, Finset.sum_sub_distrib,
    hb.sum_form, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, card_eq b,
    map_zero]
  module

/-- Lemma 9.8, second contraction: `Σ D_{y,e_i}(x*e_i) = ((n-2)/8) x*y`. -/
theorem contr_der_two (x y : V) :
    ∑ i, E.delta y (b i) (E.mul x (b i)) = (((finrank ℝ V : ℝ) - 2) / 8) • E.mul x y := by
  have h : ∀ i, E.delta y (b i) (E.mul x (b i)) = E.mul y (E.mul (b i) (E.mul x (b i))) -
      E.mul (b i) (E.mul y (E.mul x (b i))) +
        (3⁻¹ : ℝ) • (E.c x (b i) (b i) • y - E.B (E.mul x y) (b i) • b i) := fun i => by
    rw [delta_apply, E.symm (b i), E.mul_adj x y (b i)]; rfl
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← map_sum, contr_two hE hb, contr_three hE hb, ← Finset.smul_sum, Finset.sum_sub_distrib,
    hb.sum_form, ← Finset.sum_smul, hE.tensor_trace hb, map_smul, E.comm y x]
  module

/-- Lemma 9.8, third contraction: `Σ D_{y,x*e_i} e_i = ((n-2)/8) x*y`. -/
theorem contr_der_three (x y : V) :
    ∑ i, E.delta y (E.mul x (b i)) (b i) = (((finrank ℝ V : ℝ) - 2) / 8) • E.mul x y := by
  have h : ∀ i, E.delta y (E.mul x (b i)) (b i) = E.mul y (E.mul (b i) (E.mul x (b i))) -
      E.mul (E.mul x (b i)) (E.mul y (b i)) +
        (3⁻¹ : ℝ) • (E.c x (b i) (b i) • y - E.B y (b i) • E.mul x (b i)) := fun i => by
    rw [delta_apply, E.comm (b i) (E.mul x (b i)), E.comm (E.mul x (b i)) (b i)]; rfl
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← map_sum, contr_two hE hb, contr_three' hE hb, ← Finset.smul_sum, Finset.sum_sub_distrib,
    sum_form_map hb (E.mul x), ← Finset.sum_smul, hE.tensor_trace hb, map_smul, E.comm y x]
  module

/-- Lemma 9.8, the constants: `6, 3, 3` for `n = 26`, and `3δ/4, 3δ/8, 3δ/8` for `n = 3δ + 2`. -/
theorem der_constants {δ : ℕ} (hn : finrank ℝ V = 3 * δ + 2) (x y : V) :
    ∑ i, E.delta y (b i) (b i) = (3 * (δ : ℝ) / 4) • y ∧
      ∑ i, E.delta y (b i) (E.mul x (b i)) = (3 * (δ : ℝ) / 8) • E.mul x y ∧
      ∑ i, E.delta y (E.mul x (b i)) (b i) = (3 * (δ : ℝ) / 8) • E.mul x y ∧
      (δ = 8 → ∑ i, E.delta y (b i) (b i) = (6 : ℝ) • y ∧
        ∑ i, E.delta y (b i) (E.mul x (b i)) = (3 : ℝ) • E.mul x y ∧
        ∑ i, E.delta y (E.mul x (b i)) (b i) = (3 : ℝ) • E.mul x y) := by
  rw [contr_der_one hE hb, contr_der_two hE hb, contr_der_three hE hb, hn]
  push_cast
  refine ⟨by congr 1; ring, by congr 1; ring, by congr 1; ring, ?_⟩
  rintro rfl
  norm_num

end Real

end Albert27
