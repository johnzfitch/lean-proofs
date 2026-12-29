/-
"The Triple Coincidence at c = 26", Theorem 8.3 (i) and (ii), for a symmetric cubic form `d` on a
space of any dimension: the products of the conformal state `T` with the states of the Fock space.

`T_(0)` is the translation operator `x_p ↦ p x_{p+1}` (`nprod_zero_T`), and `T_(1)` is the weight,
for the grading in which `x_p` has the weight `p` (`nprod_one_T`). The central charge is the
dimension: `T_(3) T = (n/2) 1` (`T_conformal`). If `∑ d_{ijj} = 0`, the cubic state `W_d` is primary
of weight 3 (`cubic_primary`).
-/
import TripleCoincidence.Degree
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

namespace TripleCoincidence

open MvPolynomial

variable {ι k : Type*} [Field k] [Fintype ι]

/-! ### Translation and weight -/

/-- The translation operator: the derivation with `x_{p+1} ↦ (p + 1) x_{p+2}`. -/
noncomputable def trans (ι k : Type*) [Field k] : Derivation k (Fock ι k) (Fock ι k) :=
  mkDerivation k fun a => ((a.2 : k) + 1) • X (a.1, a.2 + 1)

/-- The weight of the variables: `x_p` has weight `p`. -/
def wt (a : ι × ℕ) : ℕ := a.2 + 1

omit [Fintype ι] in
lemma exists_bound_vars (v : Fock ι k) :
    ∃ M, (∀ a ∈ v.vars, a.2 < M) ∧ ∀ i m, M ≤ m → pderiv (i, m) v = 0 :=
  ⟨v.vars.sup Prod.snd + 1, fun a ha => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) ha),
    fun i m hm => pderiv_eq_zero_of_notMem_vars fun h => by
      have := Finset.le_sup (f := Prod.snd) h
      simp only at this
      omega⟩

lemma trans_eq {M : ℕ} {v : Fock ι k} (hM : ∀ a ∈ v.vars, a.2 < M) :
    trans ι k v = ∑ m ∈ Finset.range M, ((m : k) + 1) • pol (m + 1) m v := by
  classical
  let D : Derivation k (Fock ι k) (Fock ι k) := ∑ m ∈ Finset.range M,
    ((m : k) + 1) • ∑ i, (X (i, m + 1) : Fock ι k) • pderiv (i, m)
  have hD : ∀ w, D w = ∑ m ∈ Finset.range M, ((m : k) + 1) • pol (m + 1) m w := fun w => by
    simp only [D, pol_apply]
    rw [← Derivation.coeFnAddMonoidHom_apply, _root_.map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply,
      ← Derivation.coeFnAddMonoidHom_apply, _root_.map_sum, Finset.sum_apply]
    rfl
  rw [← hD]
  refine derivation_eq_of_forall_mem_vars fun a ha => ?_
  rw [hD, trans, mkDerivation_X]
  have e : ∀ m : ℕ, ((m : k) + 1) • pol (m + 1) m (X a : Fock ι k) =
      if a.2 = m then ((a.2 : k) + 1) • X (a.1, a.2 + 1) else 0 := fun m => by
    rw [pol_apply]
    have : ∀ i, X (i, m + 1) * pderiv (i, m) (X a : Fock ι k) =
        if a.1 = i then (if a.2 = m then X (a.1, a.2 + 1) else 0) else 0 := fun i => by
      rw [show (X a : Fock ι k) = X (a.1, a.2) from rfl, pderiv_X_ite, ite_and]
      split_ifs with h h'
      · rw [h, h', mul_one]
      · rw [mul_zero]
      · rw [mul_zero]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs with h
    · rw [h]
    · rw [smul_zero]
  simp only [e, Finset.sum_ite_eq, Finset.mem_range, hM a ha, ite_true]

/-- `T_(0)` is the translation operator. -/
theorem nprod_zero_T [CharZero k] (v : Fock ι k) : nprod 0 (stateT ι k) v = trans ι k v := by
  obtain ⟨M, h1, h2⟩ := exists_bound_vars v
  rw [stateT, _root_.map_smul, LinearMap.smul_apply, nprod_zero_dot h2, trans_eq h1, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- `T_(1)` is the derivation `x_p ↦ p x_p`. -/
theorem nprod_one_T_eq [CharZero k] {v : Fock ι k} {M : ℕ}
    (hM : ∀ i m, M ≤ m → pderiv (i, m) v = 0) :
    nprod 1 (stateT ι k) v = ∑ m ∈ Finset.range M, ((m : k) + 1) • pol m m v := by
  have h : nprod 1 (dot ι k 0 0) v =
      (2 : k) • ∑ m ∈ Finset.range M, ((m : k) + 1) • pol m m v := by
    rw [nprod_dot 0 1 hM (K := M) (by push_cast; omega), Finset.sum_disjSum, two_smul]
    simp only [CharP.cast_eq_zero, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [term_inl v _ m m (by push_cast; ring)]
      simp [binPoly]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [term_inr v _ m m (by push_cast; ring)]
      simp [binPoly]
  rw [stateT, _root_.map_smul, LinearMap.smul_apply, h, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

/-- `T_(1) v = w v` for a state `v` of weight `w`. -/
theorem nprod_one_T [CharZero k] {v : Fock ι k} {w : ℕ} (hv : IsWeightedHomogeneous wt v w) :
    nprod 1 (stateT ι k) v = (w : k) • v := by
  obtain ⟨M, h1, h2⟩ := exists_bound_vars v
  rw [nprod_one_T_eq h2]
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [MvPolynomial.coeff_sum, coeff_smul, smul_eq_mul]
  simp only [coeff_smul, pol_apply, MvPolynomial.coeff_sum, coeff_X_mul_pderiv, ← Finset.sum_mul,
    smul_eq_mul, ← mul_assoc]
  by_cases h : v.coeff s = 0
  · rw [h, mul_zero, mul_zero]
  congr 1
  have h3 : ∀ a, s a ≠ 0 → a.2 < M := fun a ha => h1 a
    ((mem_vars_iff_mem_support a).2 ⟨s, mem_support_iff.2 h, Finsupp.mem_support_iff.2 ha⟩)
  have h4 : w = ∑ m ∈ Finset.range M, (m + 1) * ∑ i, s (i, m) := by
    rw [← hv h, Finsupp.weight_apply, Finsupp.sum]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine (Finset.sum_of_injOn (fun a : ι × ℕ => (a.2, a.1)) ?_ ?_ ?_ fun a _ => ?_)
    · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro a ha
      simpa using h3 a (Finsupp.mem_support_iff.1 ha)
    · rintro ⟨m, i⟩ _ hn
      by_contra h5
      exact hn ⟨(i, m), Finset.mem_coe.2 (Finsupp.mem_support_iff.2 fun h6 => h5 (by simp [h6])),
        rfl⟩
    · simp [wt, mul_comm]
  rw [h4]; push_cast; rfl

/-! ### The products of `T` with states in the variables `X (i, 0)` -/

lemma nprod_T_coeff (n : ℤ) (v : Fock ι k) : nprod n (stateT ι k) v =
    (2⁻¹ : k) • ∑ i, (Y (X (i, 0) * X (i, 0)) v).coeff (-n - 1) := by
  conv_lhs => rw [nprod_apply]; enter [1, 1, 2]; rw [stateT, dot]
  rw [_root_.map_smul, _root_.map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    HahnSeries.coeff_smul, HahnSeries.coeff_sum]

/-- `T_(n) v` for `n ≥ 2` and a state `v` in the variables `X (i, 0)`: only `T_(3) v = (1/2) Δ v`
can be different from zero. -/
theorem nprod_T_low {v : Fock ι k} (hv : Low v) {n : ℤ} (hn : 2 ≤ n) : nprod n (stateT ι k) v =
    if n = 3 then (2⁻¹ : k) • ∑ i, pderiv (i, 0) (pderiv (i, 0) v) else 0 := by
  have e : ∀ i, (Y (X (i, 0) * X (i, 0)) v).coeff (-n - 1) =
      if n = 3 then pderiv (i, 0) (pderiv (i, 0) v) else 0 := fun i => by
    rw [Y_two hv]
    simp only [HahnSeries.coeff_add, coeff_z]
    rw [((reg_C _).mul _).mul _ _ (by omega), (reg_C _).mul _ _ (by omega)]
    split_ifs with h
    · subst h
      rw [show (-3 - 1 + 2 + 2 : ℤ) = 0 by norm_num, coeff_C_zero']
      simp
    · rw [coeff_C' _ _ (by omega)]
      simp
  rw [nprod_T_coeff]
  simp only [e]
  split_ifs with h
  · rfl
  · rw [Finset.sum_const_zero, smul_zero]

/-! ### Theorem 8.3 (i) and (ii) -/

omit [Fintype ι] in
lemma wt_X (i : ι) (p : ℕ) : IsWeightedHomogeneous wt (X (i, p) : Fock ι k) (p + 1) :=
  isWeightedHomogeneous_X _ _ _

lemma wt_dot (p q : ℕ) : IsWeightedHomogeneous wt (dot ι k p q) (p + 1 + (q + 1)) :=
  IsWeightedHomogeneous.sum _ _ _ fun i _ => (wt_X i p).mul (wt_X i q)

lemma wt_T : IsWeightedHomogeneous wt (stateT ι k) 2 :=
  (weightedHomogeneousSubmodule k wt 2).smul_mem _ (wt_dot 0 0)

lemma wt_cubic (d : ι → ι → ι → k) : IsWeightedHomogeneous wt (cubicState d) 3 :=
  IsWeightedHomogeneous.sum _ _ _ fun i _ => IsWeightedHomogeneous.sum _ _ _ fun j _ =>
    IsWeightedHomogeneous.sum _ _ _ fun l _ => (weightedHomogeneousSubmodule k wt 3).smul_mem _
      ((wt_X i 0).mul ((wt_X j 0).mul (wt_X l 0)))

/-- **Theorem 8.3 (i)**: the products `T_(n) T` are those of a conformal vector whose central charge
is the number `n = card ι` of bosons: `T_(3) T = (n/2) 1`, `T_(2) T = 0`, `T_(1) T = 2 T`,
`T_(0) T = ∂T`, and `T_(m) T = 0` for `m ≥ 4`. -/
theorem T_conformal [CharZero k] :
    nprod 3 (stateT ι k) (stateT ι k) = ((Fintype.card ι : k) / 2) • 1 ∧
      nprod 2 (stateT ι k) (stateT ι k) = 0 ∧
      nprod 1 (stateT ι k) (stateT ι k) = (2 : k) • stateT ι k ∧
      nprod 0 (stateT ι k) (stateT ι k) = trans ι k (stateT ι k) ∧
      ∀ m, 4 ≤ m → nprod m (stateT ι k) (stateT ι k) = 0 := by
  refine ⟨?_, ?_, ?_, nprod_zero_T _, fun m hm => ?_⟩
  · rw [nprod_T_low low_T (by norm_num), ite_eq_left rfl]
    simp only [pderiv_T_aux, pderiv_X_self, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, div_eq_inv_mul]
  · rw [nprod_T_low low_T le_rfl, ite_eq_right (by norm_num)]
  · exact_mod_cast nprod_one_T (wt_T (ι := ι) (k := k))
  · rw [nprod_T_low low_T (by omega), ite_eq_right (by omega)]

/-- **Theorem 8.3 (ii)**: if `∑ⱼ d_{ijj} = 0`, the cubic state `W_d` is primary of weight 3:
`T_(1) W = 3 W`, `T_(0) W = ∂W` and `T_(m) W = 0` for `m ≥ 2`. -/
theorem cubic_primary [CharZero k] {d : ι → ι → ι → k} (h1 : ∀ i j l, d i j l = d j i l)
    (h2 : ∀ i j l, d i j l = d i l j) (hd : ∀ i, ∑ j, d i j j = 0) :
    nprod 1 (stateT ι k) (cubicState d) = (3 : k) • cubicState d ∧
      nprod 0 (stateT ι k) (cubicState d) = trans ι k (cubicState d) ∧
      ∀ m, 2 ≤ m → nprod m (stateT ι k) (cubicState d) = 0 := by
  refine ⟨?_, nprod_zero_T _, fun m hm => ?_⟩
  · exact_mod_cast nprod_one_T (wt_cubic d)
  · rw [nprod_T_low (low_cubic d) hm]
    simp only [pderiv_pderiv_cubic h1 h2]
    rw [Finset.sum_comm]
    have : ∀ n, ∑ j, d j j n = 0 := fun n => by
      rw [← hd n]
      exact Finset.sum_congr rfl fun j _ => by rw [d_cyc h1 h2]
    simp only [← Finset.sum_smul, this, zero_smul, Finset.sum_const_zero, smul_zero, ite_self]

end TripleCoincidence
