/-
"The Triple Coincidence at c = 26", Section 8.6, Steps 1 and 2 of the proof of Theorem 8.4: a vertex
subalgebra that contains the cubic state `W = (1/6) ∑ d_{ijl} a^i_{-1} a^j_{-1} a^l_{-1} 1` contains
`T`, `Q = x_1 · x_3`, and all the states `x_p · x_q`.

The computations are for any symmetric `d` in any number of free bosons. Two identities are used:
`∑ d_{imn} d_{jmn} = C δ_{ij}` and `|x * x|² = |x|⁴ / 6`. For the Albert algebra they are proved in
`Lift.lean` and `Eiconal.lean`.
-/
import TripleCoincidence.Modes

namespace TripleCoincidence

open MvPolynomial

variable {ι k : Type*} [Field k]

/-! ### Products with states in the variables `X (i, 0)` only -/

/-- `v` involves only the variables `X (i, 0)`. -/
def Low (v : Fock ι k) : Prop := ∀ i m, 1 ≤ m → pderiv (i, m) v = 0

lemma Low.pderiv {v : Fock ι k} (h : Low v) (a : ι × ℕ) : Low (pderiv a v) := fun i m hm => by
  rw [pderiv_comm, h i m hm, _root_.map_zero]

lemma low_X (i : ι) : Low (X (i, 0) : Fock ι k) := fun j m hm => by
  rw [pderiv_X_of_ne]; simp; omega

lemma low_C (r : k) : Low (C r : Fock ι k) := fun _ _ _ => pderiv_C

lemma Low.mul {v w : Fock ι k} (hv : Low v) (hw : Low w) : Low (v * w) := fun i m hm => by
  rw [Derivation.leibniz, hv i m hm, hw i m hm, smul_zero, smul_zero, add_zero]

lemma Low.sum {A : Type*} {s : Finset A} {f : A → Fock ι k} (h : ∀ a, Low (f a)) :
    Low (∑ a ∈ s, f a) := fun i m hm => by
  rw [_root_.map_sum]; exact Finset.sum_eq_zero fun a _ => h a i m hm

lemma ann_zero : (ann ι 0 0 : Ser ι k) = HahnSeries.single (-2) 1 := by
  rw [ann, cof]; congr 1; simp

lemma Y_low {i : ι} {f v : Fock ι k} (hv : Low v) :
    Y (X (i, 0) * f) v = cre (i, 0) * Y f v +
      HahnSeries.single (-2) 1 * Y f (pderiv (i, 0) v) := by
  rw [Y_X_mul (i, 0) f (M := 1) (hv i), Finset.sum_range_one, ann_zero]

lemma coeff_z (s : Ser ι k) (N : ℤ) :
    (HahnSeries.single (-2) 1 * s).coeff N = s.coeff (N + 2) := by
  rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]

lemma coeff_C' (w : Fock ι k) (N : ℤ) (hN : N ≠ 0) : (HahnSeries.C w : Ser ι k).coeff N = 0 :=
  HahnSeries.coeff_single_of_ne hN

lemma coeff_C_zero' (w : Fock ι k) : (HahnSeries.C w : Ser ι k).coeff 0 = w :=
  HahnSeries.coeff_single_same _ _

/-- The series has no poles. -/
def Reg (s : Ser ι k) : Prop := ∀ N < 0, s.coeff N = 0

lemma reg_C (w : Fock ι k) : Reg (HahnSeries.C w : Ser ι k) := fun N hN => coeff_C' w N hN.ne

lemma Reg.mul {s : Ser ι k} (hs : Reg s) (a : ι × ℕ) : Reg (cre a * s) := fun N hN => by
  rw [coeff_cre_mul a s N (K := 0) fun j _ => hs _ (by omega), Finset.sum_range_zero]

lemma Reg.coeff_zero {s : Ser ι k} (hs : Reg s) (a : ι × ℕ) :
    (cre a * s).coeff 0 = X a * s.coeff 0 := by
  rw [coeff_cre_mul a s 0 (K := 1) fun j _ => hs _ (by omega), Finset.sum_range_one]
  simp

lemma coeff_cre_C (i : ι) (w : Fock ι k) :
    (cre (i, 0) * HahnSeries.C w).coeff 2 = X (i, 2) * w := by
  rw [coeff_cre_mul (i, 0) _ 2 (K := 3) fun j _ => coeff_C' w _ (by omega),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    coeff_C' w _ (by norm_num), coeff_C' w _ (by norm_num)]
  have : ((2 : ℤ) - ((2 : ℕ) : ℤ)) = 0 := by norm_num
  rw [this, coeff_C_zero']
  simp

lemma Y_X0 {i : ι} {v : Fock ι k} (hv : Low v) : Y (X (i, 0)) v = cre (i, 0) * HahnSeries.C v +
    HahnSeries.single (-2) 1 * HahnSeries.C (pderiv (i, 0) v) := by
  rw [← mul_one (X (i, 0)), Y_low hv, Y_one, Y_one]

/-- `Y(X_i X_j, z) v` for `v` in the variables `X (i, 0)`. -/
lemma Y_two {i j : ι} {v : Fock ι k} (hv : Low v) : Y (X (i, 0) * X (j, 0)) v =
    cre (i, 0) * (cre (j, 0) * HahnSeries.C v) +
      HahnSeries.single (-2) 1 * (cre (i, 0) * HahnSeries.C (pderiv (j, 0) v) +
        cre (j, 0) * HahnSeries.C (pderiv (i, 0) v) +
        HahnSeries.single (-2) 1 * HahnSeries.C (pderiv (i, 0) (pderiv (j, 0) v))) := by
  rw [Y_low hv, Y_X0 hv, Y_X0 (hv.pderiv _), pderiv_comm (i, 0)]
  ring

/-- `Y(X_i X_j X_l, z) v` for `v` in the variables `X (i, 0)`. -/
lemma Y_three {i j l : ι} {v : Fock ι k} (hv : Low v) : Y (X (i, 0) * (X (j, 0) * X (l, 0))) v =
    cre (i, 0) * (cre (j, 0) * (cre (l, 0) * HahnSeries.C v)) +
      HahnSeries.single (-2) 1 * (cre (i, 0) * (cre (j, 0) * HahnSeries.C (pderiv (l, 0) v)) +
        cre (i, 0) * (cre (l, 0) * HahnSeries.C (pderiv (j, 0) v)) +
        cre (j, 0) * (cre (l, 0) * HahnSeries.C (pderiv (i, 0) v)) +
        HahnSeries.single (-2) 1 * (cre (i, 0) * HahnSeries.C (pderiv (j, 0) (pderiv (l, 0) v)) +
          cre (j, 0) * HahnSeries.C (pderiv (i, 0) (pderiv (l, 0) v)) +
          cre (l, 0) * HahnSeries.C (pderiv (i, 0) (pderiv (j, 0) v)) +
          HahnSeries.single (-2) 1 *
            HahnSeries.C (pderiv (i, 0) (pderiv (j, 0) (pderiv (l, 0) v))))) := by
  rw [Y_low hv, Y_two hv, Y_two (hv.pderiv _), pderiv_comm (l, 0) (i, 0) v,
    pderiv_comm (j, 0) (i, 0) v, pderiv_comm (j, 0) (i, 0) (pderiv (l, 0) v)]
  ring

/-! ### The cubic state -/

variable [Fintype ι]

/-- The state `W = (1/6) ∑ d_{ijl} a^i_{-1} a^j_{-1} a^l_{-1} 1`. -/
noncomputable def cubicState (d : ι → ι → ι → k) : Fock ι k :=
  ∑ i, ∑ j, ∑ l, (6⁻¹ * d i j l) • (X (i, 0) * (X (j, 0) * X (l, 0)))

/-- The conformal state `T = (1/2) x_1 · x_1`. -/
noncomputable def stateT (ι k : Type*) [Field k] [Fintype ι] : Fock ι k := (2⁻¹ : k) • dot ι k 0 0

lemma low_dot : Low (dot ι k 0 0) := Low.sum fun i => (low_X i).mul (low_X i)

omit [Fintype ι] in
lemma Low.smul {v : Fock ι k} (hv : Low v) (r : k) : Low (r • v) := fun i m hm => by
  rw [Derivation.map_smul, hv i m hm, smul_zero]

lemma low_T : Low (stateT ι k) := low_dot.smul _

lemma low_cubic (d : ι → ι → ι → k) : Low (cubicState d) :=
  Low.sum fun i => Low.sum fun j => Low.sum fun l =>
    ((low_X i).mul ((low_X j).mul (low_X l))).smul _

section cubic

variable {d : ι → ι → ι → k} (h1 : ∀ i j l, d i j l = d j i l) (h2 : ∀ i j l, d i j l = d i l j)
include h1 h2

omit [Field k] [Fintype ι] in
lemma d_cyc (i j l : ι) : d i j l = d l i j := by rw [h2, h1]

lemma sum_sym (F : ι → ι → ι → Fock ι k) :
    ∑ i, ∑ j, ∑ l, d i j l • F l i j = ∑ i, ∑ j, ∑ l, d i j l • F i j l ∧
      ∑ i, ∑ j, ∑ l, d i j l • F j i l = ∑ i, ∑ j, ∑ l, d i j l • F i j l := by
  constructor
  · calc ∑ i, ∑ j, ∑ l, d i j l • F l i j = ∑ i, ∑ l, ∑ j, d i j l • F l i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ j, d i j l • F l i j := Finset.sum_comm
      _ = _ := by simp only [d_cyc h1 h2]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by rw [h1]

/-- The coefficients of `Y(W, z) v` at `z^{-2}` and `z^{-4}`. -/
lemma nprod_cubic [CharZero k] {v : Fock ι k} (hv : Low v) :
    nprod 1 (cubicState d) v =
        (2⁻¹ : k) • ∑ i, ∑ j, ∑ l, d i j l • (X (i, 0) * (X (j, 0) * pderiv (l, 0) v)) +
          (2⁻¹ : k) • ∑ i, ∑ j, ∑ l, d i j l • (X (i, 2) * pderiv (j, 0) (pderiv (l, 0) v)) ∧
      nprod 3 (cubicState d) v =
        (2⁻¹ : k) • ∑ i, ∑ j, ∑ l, d i j l • (X (i, 0) * pderiv (j, 0) (pderiv (l, 0) v)) := by
  have hr : ∀ N : ℤ, (Y (cubicState d) v).coeff N = (6⁻¹ : k) • ∑ i, ∑ j, ∑ l, d i j l •
      (Y (X (i, 0) * (X (j, 0) * X (l, 0))) v).coeff N := fun N => by
    rw [cubicState]
    simp only [_root_.map_sum, LinearMap.sum_apply, HahnSeries.coeff_sum, _root_.map_smul,
      LinearMap.smul_apply, HahnSeries.coeff_smul, Finset.smul_sum, smul_smul]
  have h6 : (6⁻¹ : k) = 2⁻¹ * 3⁻¹ := by norm_num
  have h3 : ∀ S : Fock ι k, (6⁻¹ : k) • (S + S + S) = (2⁻¹ : k) • S := fun S => by
    rw [show S + S + S = (3 : k) • S by module, smul_smul, h6, mul_assoc,
      inv_mul_cancel₀ (by norm_num : (3 : k) ≠ 0), mul_one]
  constructor
  · rw [nprod_apply, hr]
    have h4 : ∀ i j l, (Y (X (i, 0) * (X (j, 0) * X (l, 0))) v).coeff (-1 - 1) =
        (X (i, 0) * (X (j, 0) * pderiv (l, 0) v) + X (i, 0) * (X (l, 0) * pderiv (j, 0) v) +
          X (j, 0) * (X (l, 0) * pderiv (i, 0) v)) +
        (X (i, 2) * pderiv (j, 0) (pderiv (l, 0) v) + X (j, 2) * pderiv (i, 0) (pderiv (l, 0) v) +
          X (l, 2) * pderiv (i, 0) (pderiv (j, 0) v)) := by
      intro i j l
      rw [Y_three hv]
      simp only [HahnSeries.coeff_add, coeff_z]
      rw [(((reg_C v).mul _).mul _).mul _ _ (by norm_num), zero_add]
      rw [show (-1 - 1 + 2 : ℤ) = 0 by norm_num, show (0 + 2 : ℤ) = 2 by norm_num,
        show (2 + 2 : ℤ) = 4 by norm_num]
      rw [((reg_C _).mul _).coeff_zero, ((reg_C _).mul _).coeff_zero, ((reg_C _).mul _).coeff_zero,
        (reg_C _).coeff_zero, (reg_C _).coeff_zero, (reg_C _).coeff_zero, coeff_C_zero',
        coeff_C_zero', coeff_C_zero', coeff_cre_C, coeff_cre_C, coeff_cre_C,
        coeff_C' _ 4 (by norm_num), add_zero]
    simp only [h4, smul_add, Finset.sum_add_distrib]
    have s1 := sum_sym h1 h2 fun i j l => X (j, 0) * (X (l, 0) * pderiv (i, 0) v)
    have s2 := sum_sym h1 h2 fun i j l => X (i, 2) * pderiv (j, 0) (pderiv (l, 0) v)
    have s3 : ∑ i, ∑ j, ∑ l, d i j l • (X (i, 0) * (X (l, 0) * pderiv (j, 0) v)) =
        ∑ i, ∑ j, ∑ l, d i j l • (X (j, 0) * (X (l, 0) * pderiv (i, 0) v)) := s1.2
    rw [s3, s1.1, s2.1, s2.2]
    simp only [← smul_add, h3]
  · rw [nprod_apply, hr]
    have h4 : ∀ i j l, (Y (X (i, 0) * (X (j, 0) * X (l, 0))) v).coeff (-3 - 1) =
        (X (i, 0) * pderiv (j, 0) (pderiv (l, 0) v) + X (j, 0) * pderiv (i, 0) (pderiv (l, 0) v) +
          X (l, 0) * pderiv (i, 0) (pderiv (j, 0) v)) := by
      intro i j l
      rw [Y_three hv]
      simp only [HahnSeries.coeff_add, coeff_z]
      rw [(((reg_C v).mul _).mul _).mul _ _ (by norm_num), zero_add,
        ((reg_C _).mul _).mul _ _ (by norm_num), ((reg_C _).mul _).mul _ _ (by norm_num),
        ((reg_C _).mul _).mul _ _ (by norm_num), zero_add, zero_add, zero_add,
        show (-3 - 1 + 2 + 2 : ℤ) = 0 by norm_num, show (0 + 2 : ℤ) = 2 by norm_num,
        (reg_C _).coeff_zero, (reg_C _).coeff_zero, (reg_C _).coeff_zero, coeff_C_zero',
        coeff_C_zero', coeff_C_zero', coeff_C' _ 2 (by norm_num), add_zero]
    simp only [h4, smul_add, Finset.sum_add_distrib]
    have s2 := sum_sym h1 h2 fun i j l => X (i, 0) * pderiv (j, 0) (pderiv (l, 0) v)
    rw [s2.1, s2.2, ← smul_add, ← smul_add, h3]

/-! ### The products of `W` with itself -/

omit h1 h2 [Fintype ι] in
lemma pderiv_X_ite [DecidableEq ι] (l i : ι) (m p : ℕ) :
    pderiv (l, m) (X (i, p) : Fock ι k) = if i = l ∧ p = m then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]
  simp only [Prod.mk.injEq]

/-- `∂W/∂X_l = (1/2) ∑ d_{lij} X_i X_j`. -/
lemma pderiv_cubic [CharZero k] (l : ι) : pderiv (l, 0) (cubicState d) =
    (2⁻¹ : k) • ∑ i, ∑ j, d l i j • (X (i, 0) * X (j, 0)) := by
  classical
  have h3 : ∀ S : Fock ι k, (6⁻¹ : k) • (S + (S + S)) = (2⁻¹ : k) • S := fun S => by
    rw [show S + (S + S) = (3 : k) • S by module, smul_smul]; norm_num
  have e : ∀ i j n, pderiv (l, 0)
      ((6⁻¹ * d i j n) • (X (i, 0) * (X (j, 0) * X (n, 0))) : Fock ι k) =
      (6⁻¹ : k) • ((if i = l then d l j n • (X (j, 0) * X (n, 0)) else 0) +
        ((if j = l then d l i n • (X (i, 0) * X (n, 0)) else 0) +
          if n = l then d l i j • (X (i, 0) * X (j, 0)) else 0)) := by
    intro i j n
    rw [Derivation.map_smul, Derivation.leibniz, Derivation.leibniz, pderiv_X_ite, pderiv_X_ite,
      pderiv_X_ite, mul_smul]
    congr 1
    simp only [and_true, smul_eq_mul, mul_ite, mul_one, mul_zero, mul_add, smul_add, smul_ite,
      smul_zero]
    have a1 : (if n = l then d i j n • (X (i, 0) * X (j, 0) : Fock ι k) else 0) =
        if n = l then d l i j • (X (i, 0) * X (j, 0)) else 0 := by
      split_ifs with h
      · rw [h, d_cyc h1 h2]
      · rfl
    have a2 : (if j = l then d i j n • (X (i, 0) * X (n, 0) : Fock ι k) else 0) =
        if j = l then d l i n • (X (i, 0) * X (n, 0)) else 0 := by
      split_ifs with h
      · rw [h, h1]
      · rfl
    have a3 : (if i = l then d i j n • (X (j, 0) * X (n, 0) : Fock ι k) else 0) =
        if i = l then d l j n • (X (j, 0) * X (n, 0)) else 0 := by
      split_ifs with h
      · rw [h]
      · rfl
    rw [a1, a2, a3]
    abel
  rw [cubicState, _root_.map_sum, ← h3]
  simp only [_root_.map_sum, e, ← Finset.smul_sum, Finset.sum_add_distrib]
  congr 2
  · simp [Finset.sum_ite_irrel]
  · congr 1
    · simp [Finset.sum_ite_irrel]
    · simp

/-- `∂²W/∂X_j∂X_l = ∑ d_{jln} X_n`. -/
lemma pderiv_pderiv_cubic [CharZero k] (j l : ι) : pderiv (j, 0) (pderiv (l, 0) (cubicState d)) =
    ∑ n, d j l n • X (n, 0) := by
  classical
  have e : ∀ m n, pderiv (j, 0) (d l m n • (X (m, 0) * X (n, 0)) : Fock ι k) =
      (if m = j then d j l n • X (n, 0) else 0) + if n = j then d j l m • X (m, 0) else 0 := by
    intro m n
    rw [Derivation.map_smul, Derivation.leibniz, pderiv_X_ite, pderiv_X_ite]
    simp only [and_true, smul_eq_mul, mul_ite, mul_one, mul_zero, smul_add, smul_ite, smul_zero]
    rw [add_comm]
    congr 1
    · split_ifs with h
      · rw [h, h1]
      · rfl
    · split_ifs with h
      · rw [h, d_cyc h1 h2]
      · rfl
  rw [pderiv_cubic h1 h2, Derivation.map_smul]
  simp only [_root_.map_sum, e, Finset.sum_add_distrib]
  have e2 : ∀ S : Fock ι k, (2⁻¹ : k) • (S + S) = S := fun S => by
    rw [show S + S = (2 : k) • S by module, smul_smul]; norm_num
  conv_rhs => rw [← e2 (∑ n, d j l n • X (n, 0))]
  congr 2
  · simp [Finset.sum_ite_irrel]
  · simp

variable [DecidableEq ι] {c : k} (hC : ∀ i j, ∑ m, ∑ n, d i m n * d j m n = if i = j then c else 0)
  (hE : ∑ l, (∑ i, ∑ j, d l i j • (X (i, 0) * X (j, 0) : Fock ι k)) ^ 2 =
    (2 / 3 : k) • dot ι k 0 0 ^ 2)

include hC in
lemma contract (F : ι → Fock ι k) :
    ∑ i, ∑ j, ∑ l, d i j l • (F i * ∑ n, d j l n • X (n, 0)) = c • ∑ i, F i * X (i, 0) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ j l, d i j l • (F i * ∑ n, d j l n • X (n, 0)) =
      ∑ n, (d i j l * d n j l) • (F i * X (n, 0)) := fun j l => by
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_smul_comm, smul_smul, d_cyc h1 h2 j l n]
  simp only [e]
  have e2 : ∀ j, ∑ l, ∑ n, (d i j l * d n j l) • (F i * X (n, 0)) =
      ∑ n, ∑ l, (d i j l * d n j l) • (F i * X (n, 0)) := fun j => Finset.sum_comm
  simp only [e2]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hC, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

include hC in
/-- **Step 1** of Theorem 8.4: `W_(3) W = C T`. -/
theorem nprod_three_cubic [CharZero k] :
    nprod 3 (cubicState d) (cubicState d) = c • stateT ι k := by
  rw [(nprod_cubic h1 h2 (low_cubic d)).2]
  simp only [pderiv_pderiv_cubic h1 h2]
  rw [contract h1 h2 hC fun i => X (i, 0), stateT, smul_comm]; rfl

include hC hE in
/-- **Step 1** of Theorem 8.4: `W_(1) W = (1/6) (x_1 · x_1)² + (C/2) x_1 · x_3`. -/
theorem nprod_one_cubic [CharZero k] : nprod 1 (cubicState d) (cubicState d) =
    (6⁻¹ : k) • dot ι k 0 0 ^ 2 + (c / 2) • dot ι k 2 0 := by
  rw [(nprod_cubic h1 h2 (low_cubic d)).1]
  simp only [pderiv_pderiv_cubic h1 h2]
  simp only [pderiv_cubic h1 h2]
  rw [contract h1 h2 hC fun i => X (i, 2)]
  congr 1
  · have e : ∀ i j, ∑ l, d i j l • (X (i, 0) * (X (j, 0) * (2⁻¹ : k) • ∑ m, ∑ n, d l m n •
        (X (m, 0) * X (n, 0) : Fock ι k))) = ∑ l, (d l i j • (X (i, 0) * X (j, 0))) *
          ((2⁻¹ : k) • ∑ m, ∑ n, d l m n • (X (m, 0) * X (n, 0) : Fock ι k)) := fun i j =>
      Finset.sum_congr rfl fun l _ => by rw [← d_cyc h1 h2 i j l, smul_mul_assoc, mul_assoc]
    simp only [e]
    have e2 : ∀ G : ι → ι → ι → Fock ι k, ∑ i, ∑ j, ∑ l, G i j l = ∑ l, ∑ i, ∑ j, G i j l :=
      fun G => (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
    rw [e2]
    simp only [← Finset.sum_mul, mul_smul_comm, ← Finset.smul_sum]
    have e3 : ∀ q : Fock ι k, q * q = q ^ 2 := fun q => (sq q).symm
    simp only [e3]
    rw [hE, smul_smul, smul_smul]
    norm_num
  · rw [smul_smul, div_eq_inv_mul]; rfl

end cubic

lemma pderiv_T_aux [CharZero k] (l : ι) : pderiv (l, 0) (stateT ι k) = X (l, 0) := by
  classical
  have e : ∀ i, pderiv (l, 0) (X (i, 0) * X (i, 0) : Fock ι k) =
      if i = l then (2 : k) • X (l, 0) else 0 := fun i => by
    rw [Derivation.leibniz, pderiv_X_ite]
    split_ifs with h1 h2 h2
    · rw [h2, two_smul, smul_eq_mul, mul_one]
    · exact absurd h1.1 h2
    · exact absurd ⟨h2, rfl⟩ h1
    · simp
  rw [stateT, Derivation.map_smul, dot, _root_.map_sum]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul]
  norm_num

/-- `T_(-1) T = (1/4) (x_1 · x_1)² + x_1 · x_3`. -/
theorem nprod_T_T [CharZero k] :
    nprod (-1) (stateT ι k) (stateT ι k) = (4⁻¹ : k) • dot ι k 0 0 ^ 2 + dot ι k 2 0 := by
  classical
  have e : ∀ i, (Y (X (i, 0) * X (i, 0)) (stateT ι k)).coeff (- -1 - 1) =
      X (i, 0) * X (i, 0) * stateT ι k + (2 : k) • (X (i, 2) * X (i, 0)) := fun i => by
    rw [Y_two low_T]
    simp only [HahnSeries.coeff_add, coeff_z]
    rw [show (- -1 - 1 : ℤ) = 0 by norm_num, show (0 + 2 : ℤ) = 2 by norm_num,
      show (2 + 2 : ℤ) = 4 by norm_num, ((reg_C _).mul _).coeff_zero, (reg_C _).coeff_zero,
      coeff_C_zero', coeff_cre_C, coeff_C' _ 4 (by norm_num), pderiv_T_aux, two_smul, add_zero,
      mul_assoc]
  have h0 : nprod (-1) (stateT ι k) (stateT ι k) = (2⁻¹ : k) • ∑ i,
      (Y (X (i, 0) * X (i, 0)) (stateT ι k)).coeff (- -1 - 1) := by
    conv_lhs => rw [nprod_apply]; enter [1, 1, 2]; rw [stateT, dot]
    rw [_root_.map_smul, _root_.map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      HahnSeries.coeff_smul, HahnSeries.coeff_sum]
  rw [h0]
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.smul_sum]
  change (2⁻¹ : k) • (dot ι k 0 0 * stateT ι k + (2 : k) • dot ι k 2 0) = _
  rw [stateT, smul_add, smul_smul, mul_smul_comm, smul_smul, sq]
  norm_num

/-- **Step 1** of Theorem 8.4: `W_(1) W - (2/3) T_(-1) T = (C/2 - 2/3) x_1 · x_3`. -/
theorem nprod_difference [CharZero k] {d : ι → ι → ι → k} (h1 : ∀ i j l, d i j l = d j i l)
    (h2 : ∀ i j l, d i j l = d i l j) [DecidableEq ι] {c : k}
    (hC : ∀ i j, ∑ m, ∑ n, d i m n * d j m n = if i = j then c else 0)
    (hE : ∑ l, (∑ i, ∑ j, d l i j • (X (i, 0) * X (j, 0) : Fock ι k)) ^ 2 =
      (2 / 3 : k) • dot ι k 0 0 ^ 2) :
    nprod 1 (cubicState d) (cubicState d) - (2 / 3 : k) • nprod (-1) (stateT ι k) (stateT ι k) =
      (c / 2 - 2 / 3) • dot ι k 2 0 := by
  rw [nprod_one_cubic h1 h2 hC hE, nprod_T_T, smul_add, smul_smul,
    show (2 / 3 * 4⁻¹ : k) = 6⁻¹ by norm_num, sub_smul]
  abel

/-! ### All the quadratic states -/

lemma pol_dot (j m a b : ℕ) : pol j m (dot ι k a b) =
    (if m = a then dot ι k j b else 0) + if m = b then dot ι k a j else 0 := by
  classical
  have e : ∀ i, pderiv (i, m) (dot ι k a b) =
      (if m = a then X (i, b) else 0) + if m = b then X (i, a) else 0 := fun i => by
    rw [dot, _root_.map_sum]
    simp only [Derivation.leibniz, pderiv_X_ite, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [add_comm]
    simp only [eq_comm]
  rw [pol_apply]
  simp only [e, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
  congr 1
  · split_ifs
    · rfl
    · exact Finset.sum_const_zero
  · split_ifs
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · exact Finset.sum_const_zero

lemma pol_eq_zero {M : ℕ} {v : Fock ι k} (hM : ∀ i m, M ≤ m → pderiv (i, m) v = 0) {j m : ℕ}
    (hm : M ≤ m) : pol j m v = 0 := by
  rw [pol_apply]; exact Finset.sum_eq_zero fun i _ => by rw [hM i m hm, mul_zero]

/-- The value of the term of a mode at a creation node, for a positive mode. -/
lemma term_inl (v : Fock ι k) (s : ℤ) (J q : ℕ) (h : (q : ℤ) = J - s - 2) :
    term s v (.inl J) = (q + 1 : k) • pol J q v := by
  change ∑ i, X (i, J) * mode i (J - s - 1) v = _
  rw [pol_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mode_of_nonneg i (by omega), show ((J : ℤ) - s - 1 - 1).toNat = q by omega, mul_smul_comm,
    show (J : ℤ) - s - 1 = q + 1 by omega]
  push_cast; rfl

/-- The value of the term of a mode at an annihilation node, for a negative mode. -/
lemma term_inr (v : Fock ι k) (s : ℤ) (m J : ℕ) (h : (J : ℤ) = m + s + 2) :
    term s v (.inr m) = (m + 1 : k) • pol J m v := by
  change (m + 1 : k) • ∑ i, mode i (-m - s - 3) (pderiv (i, m) v) = _
  rw [pol_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mode_of_neg i (by omega), show (-(-(m : ℤ) - s - 3) - 1).toNat = J by omega]

/-- `T_(0)` is the derivation `x_p ↦ p x_{p+1}`: here `T = (1/2) x_1 · x_1`. -/
theorem nprod_zero_dot {v : Fock ι k} {M : ℕ} (hM : ∀ i m, M ≤ m → pderiv (i, m) v = 0) :
    nprod 0 (dot ι k 0 0) v = (2 : k) • ∑ m ∈ Finset.range M, (m + 1 : k) • pol (m + 1) m v := by
  rw [nprod_dot 0 0 hM (K := M + 1) (by push_cast; omega), Finset.sum_disjSum, two_smul]
  simp only [CharP.cast_eq_zero, sub_zero, zero_sub, add_zero]
  congr 1
  · rw [Finset.sum_range_succ']
    have h0 : term (-1) v (.inl 0) = 0 := Finset.sum_eq_zero fun i _ => by
      rw [show ((0 : ℕ) : ℤ) - (-1) - 1 = 0 by norm_num, mode_of_nonneg i le_rfl]; simp
    rw [h0, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [term_inl v (-1) (m + 1) m (by push_cast; ring)]
    simp [binPoly]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [term_inr v (-1) m (m + 1) (by push_cast; ring)]
    simp [binPoly]

/-- `Q_(1)` is the derivation `x_p ↦ p (p + 1)² x_{p+2}`, for `Q = x_1 · x_3`. -/
theorem nprod_one_dot [CharZero k] {v : Fock ι k} {M : ℕ}
    (hM : ∀ i m, M ≤ m → pderiv (i, m) v = 0) :
    nprod 1 (dot ι k 2 0) v =
      ∑ m ∈ Finset.range M, ((m + 1) * (m + 2) ^ 2 : k) • pol (m + 2) m v := by
  have h2 : ∀ n : ℕ, (((n + 2).choose 2 : ℕ) : k) = (n + 2) * (n + 1) / 2 := fun n => by
    rw [Nat.cast_choose_two]; push_cast; ring
  rw [nprod_dot 2 1 hM (K := M + 2) (by push_cast; omega), Finset.sum_disjSum,
    show ((2 : ℕ) : ℤ) - 1 - 1 = 0 by norm_num, show M + 2 + 2 = M + 2 + 1 + 1 by ring,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : ∀ j < 2, binPoly k 2 (.inl j) = 0 := fun j hj => by
    simp [binPoly, Nat.choose_eq_zero_of_lt hj]
  rw [h0 0 (by norm_num), h0 1 (by norm_num), zero_smul, zero_smul, add_zero, add_zero,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have h3 : ∀ m, term 0 v (.inl (m + 1 + 1)) = (m + 1 : k) • pol (m + 2) m v := fun m =>
    term_inl v 0 (m + 2) m (by push_cast; ring)
  rw [h3, h3, pol_eq_zero hM le_rfl, pol_eq_zero hM (Nat.le_succ M), smul_zero, smul_zero,
    smul_zero, smul_zero, add_zero, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [h3, term_inr v 0 m (m + 2) (by push_cast; ring), smul_smul, smul_smul, ← add_smul]
  congr 1
  change ((m + 2).choose 2 : k) * (m + 1) + (-1) ^ 2 * ((m + 1 + 2).choose 2 : k) * (m + 1) = _
  rw [h2, h2]
  push_cast
  ring

/-- **Step 2** of Theorem 8.4: a subspace that contains `x_1 · x_1` and is closed under the
derivations `T_(0)` and `Q_(1)` contains all the states `x_p · x_q`. -/
theorem dot_mem [CharZero k] (U : Submodule k (Fock ι k)) (h0 : dot ι k 0 0 ∈ U)
    (hT : ∀ v ∈ U, nprod 0 (dot ι k 0 0) v ∈ U) (hQ : ∀ v ∈ U, nprod 1 (dot ι k 2 0) v ∈ U)
    (p q : ℕ) : dot ι k p q ∈ U := by
  have bd : ∀ a b i m, a + b + 1 ≤ m → pderiv (i, m) (dot ι k a b) = 0 := fun a b i m hm => by
    classical
    rw [dot, _root_.map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Derivation.leibniz, pderiv_X_ite, pderiv_X_ite, ite_eq_right (by omega),
      ite_eq_right (by omega), smul_zero, smul_zero, add_zero]
  -- the derivation `T_(0)`
  have dT : ∀ a b, dot ι k a b ∈ U →
      (a + 1 : k) • dot ι k (a + 1) b + (b + 1 : k) • dot ι k a (b + 1) ∈ U := fun a b h => by
    have h1 := hT _ h
    rw [nprod_zero_dot (bd a b), U.smul_mem_iff two_ne_zero] at h1
    simp only [pol_dot, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_range] at h1
    rwa [ite_eq_left (by omega), ite_eq_left (by omega)] at h1
  have dQ : ∀ a b, dot ι k a b ∈ U → ((a + 1) * (a + 2) ^ 2 : k) • dot ι k (a + 2) b +
      ((b + 1) * (b + 2) ^ 2 : k) • dot ι k a (b + 2) ∈ U := fun a b h => by
    have h1 := hQ _ h
    rw [nprod_one_dot (bd a b)] at h1
    simp only [pol_dot, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_range] at h1
    rwa [ite_eq_left (by omega), ite_eq_left (by omega)] at h1
  suffices H : ∀ w a, a ≤ w → dot ι k a (w - a) ∈ U by
    have := H (p + q) p (by omega)
    rwa [Nat.add_sub_cancel_left] at this
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  rcases w with - | w
  · intro a ha
    rw [Nat.le_zero.1 ha]; exact h0
  -- modulo `U` all the states of this weight are multiples of `x_1 · x_{w+2}`
  have key : ∀ a ≤ w + 1, dot ι k a (w + 1 - a) -
      ((-1) ^ a * ((w + 1).choose a : k)) • dot ι k 0 (w + 1) ∈ U := by
    intro a
    induction a with
    | zero => intro _; simp
    | succ a iha =>
      intro ha
      have h1 := iha (by omega)
      have h2 := dT a (w - a) (ih w (by omega) a (by omega))
      rw [show w - a + 1 = w + 1 - a by omega] at h2
      have h3 : (((w + 1).choose (a + 1) : ℕ) : k) * (a + 1) = (w + 1).choose a * (w - a + 1) := by
        have h4 := Nat.choose_succ_right_eq (w + 1) a
        have h5 : (((w + 1).choose (a + 1) * (a + 1) : ℕ) : k) =
          ((w + 1).choose a * (w + 1 - a) : ℕ) := by rw [h4]
        push_cast [Nat.cast_sub (show a ≤ w + 1 by omega)] at h5
        rw [h5]; ring
      rw [Nat.cast_sub (show a ≤ w by omega)] at h2
      rw [show w + 1 - (a + 1) = w - a by omega]
      refine (U.smul_mem_iff (Nat.cast_add_one_ne_zero (R := k) a)).1 ?_
      have h6 := U.sub_mem h2 (U.smul_mem ((w : k) - a + 1) h1)
      refine (congrArg (· ∈ U) ?_).mp h6
      rw [smul_sub, smul_sub, smul_smul, smul_smul]
      have h7 : ((a : k) + 1) * ((-1) ^ (a + 1) * (w + 1).choose (a + 1)) =
          -(((w : k) - a + 1) * ((-1) ^ a * (w + 1).choose a)) := by
        rw [pow_succ]; linear_combination -(-1) ^ a * h3
      rw [h7]; module
  -- so it is enough to have that one
  have last : dot ι k 0 (w + 1) ∈ U := by
    rcases Nat.even_or_odd (w + 1) with he | ho
    · obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by obtain ⟨r, hr⟩ := he; omega⟩
      have h1 := dQ 0 u (by simpa using ih u (by omega) 0 (by omega))
      have h2 := key 2 (by omega)
      rw [show u + 1 + 1 - 2 = u by omega] at h2
      have h3 := U.sub_mem h1 (U.smul_mem (4 : k) h2)
      have h4 : (4 * ((u + 2).choose 2 : k) + (u + 1) * (u + 2) ^ 2) •
          dot ι k 0 (u + 1 + 1) ∈ U := by
        refine (congrArg (· ∈ U) ?_).mp h3
        push_cast
        rw [smul_sub, smul_smul]
        have : ((0 : k) + 1) * (0 + 2) ^ 2 = 4 := by norm_num
        rw [this]
        module
      refine (U.smul_mem_iff ?_).1 h4
      have h5 : (4 * ((u + 2).choose 2 : k) + (u + 1) * (u + 2) ^ 2) =
          ((4 * (u + 2).choose 2 + (u + 1) * (u + 2) ^ 2 : ℕ) : k) := by push_cast; rfl
      rw [h5, Nat.cast_ne_zero]
      positivity
    · have h1 := key (w + 1) le_rfl
      rw [Nat.sub_self, ho.neg_one_pow, Nat.choose_self, dot_comm (w + 1) 0] at h1
      have h2 : (2 : k) • dot ι k 0 (w + 1) ∈ U := by
        refine (congrArg (· ∈ U) ?_).mp h1
        push_cast; module
      exact (U.smul_mem_iff two_ne_zero).1 h2
  intro a ha
  have h1 := U.add_mem (key a ha) (U.smul_mem ((-1) ^ a * ((w + 1).choose a : k)) last)
  rwa [sub_add_cancel] at h1

end TripleCoincidence
