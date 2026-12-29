/-
"Albert 27", Section 8 and Appendix B: the states of weight three in a Heisenberg algebra.

`W` is a space with a form `q` and an orthonormal basis `e_i`, and `Fock ι k` is the Fock space of
`Fock.lean`. A state of weight three is determined by three tensors: a symmetric trilinear form
`t`, a bilinear form `β` and a linear form `μ`. It is the element `state t β μ`, which is

  `⅙ Σ t_{ijl} a^i_{-1}a^j_{-1}a^l_{-1} + ½ Σ β_{ij} a^i_{-2}a^j_{-1} + ⅓ Σ μ_i a^i_{-3}`

on the vacuum. The tensors are read off by the positive modes. This gives the decomposition
`Sym³W ⊕ (W ⊗ W) ⊕ W` of the paper without a choice of monomials, and it is compatible with
isometries. We compute the action of `L_n^η = L_n - η(n+1)a_n(e)` for a vector `e` and a number `η`
(a background charge along `e`), and find the condition for a primary state.
-/
import Albert27.Fock

namespace Albert27

open Module (Basis)
open MvPolynomial
open AddMonoidAlgebra (coeff)

noncomputable section

variable {k W ι : Type*} [Field k] [CharZero k] [AddCommGroup W] [Module k W]

/-! ### Elements killed by all positive modes, and weights -/

section Weights

variable (b : Basis ι k W)

/-- The weight of a monomial. -/
def monWeight (s : ι × ℕ →₀ ℕ) : ℕ := s.sum fun v c => c * (v.2 + 1)

omit [CharZero k] in
lemma dil_zero_monomial (s : ι × ℕ →₀ ℕ) (a : k) :
    dil ι k 0 (monomial s a) = (monWeight s : k) • monomial s a := by
  rw [dil, mkDerivation_monomial, monWeight, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h1 : (0 : ℤ) ≤ (v.2 : ℤ) := by positivity
  have h2 : ((v.2 : ℤ) - 0).toNat = v.2 := by omega
  have h3 : s - Finsupp.single v 1 + Finsupp.single v 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2
      (Finsupp.mem_support_iff.1 hv)))
  rw [ite_eq_left h1, h2, smul_eq_mul, mul_smul_comm, X, monomial_mul_monomial, h3, smul_monomial,
    smul_monomial, smul_monomial]
  congr 1
  push_cast
  simp only [smul_eq_mul]
  ring

omit [CharZero k] in
lemma coeff_dil_zero (s : ι × ℕ →₀ ℕ) (p : Fock ι k) :
    coeff (dil ι k 0 p) s = (monWeight s : k) * coeff p s := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [dil_zero_monomial, coeff_smul, smul_eq_mul, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  | add p r hp hr =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hr, mul_add]

lemma monWeight_eq_zero {s : ι × ℕ →₀ ℕ} (h : monWeight s = 0) : s = 0 := by
  ext v
  by_contra hv
  have h1 := (Finset.sum_eq_zero_iff.1 h) v (Finsupp.mem_support_iff.2 hv)
  exact hv ((mul_eq_zero.1 h1).resolve_right (Nat.succ_ne_zero _))

variable [Fintype ι]

/-- A state of negative weight is 0. -/
lemma eq_zero_of_neg_weight {p : Fock ι k} {m : ℤ} (hm : m < 0) (h : vir b 0 p = (m : k) • p) :
    p = 0 := by
  ext s
  have h1 := congrArg (coeff · s) h
  rw [vir_zero, coeff_dil_zero, coeff_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left fun h2 => ?_
  have h3 : (((monWeight s : ℤ) - m : ℤ) : k) = 0 := by push_cast; exact h2
  have h4 := Int.cast_eq_zero.1 h3
  omega

/-- A state of weight 0 is a multiple of the vacuum. -/
lemma eq_const_of_weight_zero {p : Fock ι k} (h : vir b 0 p = 0) : p = C (constantCoeff p) := by
  classical
  ext s
  rw [coeff_C]
  split_ifs with h0
  · rw [← h0, constantCoeff_eq]
  · have h1 := congrArg (coeff · s) h
    rw [vir_zero, coeff_dil_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun h2 => h0 ?_
    exact (monWeight_eq_zero (Nat.cast_eq_zero.1 h2)).symm

/-- A state of nonzero weight that is killed by all positive modes is 0. -/
lemma eq_zero_of_modes {p : Fock ι k} {m : ℤ} (hm : m ≠ 0) (h : vir b 0 p = (m : k) • p)
    (h' : ∀ n : ℤ, 0 < n → ∀ x, mode b n x p = 0) : p = 0 := by
  classical
  have key : ∀ s : ι × ℕ →₀ ℕ, s ≠ 0 → coeff p s = 0 := fun s hs => by
    obtain ⟨v, hv⟩ : ∃ v, s v ≠ 0 := by
      by_contra h0
      exact hs (Finsupp.ext fun v => not_not.1 (not_exists.1 h0 v))
    have h1 : pderiv v p = 0 := by
      have h2 := h' ((v.2 : ℤ) + 1) (by positivity) (b v.1)
      rw [mode_basis] at h2
      change ((v.2 : k) + 1) • pderiv v p = 0 at h2
      exact (smul_eq_zero.1 h2).resolve_left (Nat.cast_add_one_ne_zero _)
    have h3 : s - Finsupp.single v 1 + Finsupp.single v 1 = s :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hv))
    have h4 := congrArg (coeff · (s - Finsupp.single v 1)) h1
    rw [coeff_pderiv, h3, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h4
    exact (mul_eq_zero.1 h4).resolve_right (Nat.cast_add_one_ne_zero _)
  have hp : p = C (coeff p 0) := by
    ext s
    rw [coeff_C]
    split_ifs with h0
    · rw [h0]
    · exact key s fun h => h0 h.symm
  have h1 : vir b 0 p = 0 := by rw [vir_zero, hp, derivation_C]
  rw [h1] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (Int.cast_ne_zero.2 hm)

end Weights

/-! ### The states with given tensors -/

section States

variable [Fintype ι] (b : Basis ι k W)

/-- `Σ μ_i a^i_m|0⟩`. -/
def linSt (m : ℤ) (μ : W →ₗ[k] k) : Fock ι k := ∑ i, μ (b i) • mode b m (b i) 1

/-- `Σ β_{ij} a^i_m a^j_{-1}|0⟩`. -/
def quadSt (m : ℤ) (β : W →ₗ[k] W →ₗ[k] k) : Fock ι k :=
  ∑ i, ∑ j, β (b i) (b j) • mode b m (b i) (mode b (-1) (b j) 1)

/-- `Σ t_{ijl} a^i_{-1}a^j_{-1}a^l_{-1}|0⟩`. -/
def cubSt (t : W →ₗ[k] W →ₗ[k] W →ₗ[k] k) : Fock ι k :=
  ∑ i, ∑ j, ∑ l, t (b i) (b j) (b l) •
    mode b (-1) (b i) (mode b (-1) (b j) (mode b (-1) (b l) 1))

/-- The state of weight three with the tensors `t`, `β`, `μ`. -/
def state (t : W →ₗ[k] W →ₗ[k] W →ₗ[k] k) (β : W →ₗ[k] W →ₗ[k] k) (μ : W →ₗ[k] k) : Fock ι k :=
  (6 : k)⁻¹ • cubSt b t + (2 : k)⁻¹ • quadSt b (-2) β + (3 : k)⁻¹ • linSt b (-3) μ

/-- The mode `L_n^η = L_n - η(n+1)a_n(e)` of the conformal vector `ω + η∂a(e)`. -/
def virB (e : W) (η : k) (n : ℤ) : Module.End k (Fock ι k) :=
  vir b n - (η * ((n : k) + 1)) • mode b n e

variable {b}

omit [CharZero k] in
lemma virB_apply (e : W) (η : k) (n : ℤ) (p : Fock ι k) :
    virB b e η n p = vir b n p - (η * ((n : k) + 1)) • mode b n e p := rfl

omit [CharZero k] in
lemma linSt_add (m : ℤ) (μ ν : W →ₗ[k] k) : linSt b m (μ + ν) = linSt b m μ + linSt b m ν := by
  simp only [linSt, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]

omit [CharZero k] in
lemma linSt_smul (m : ℤ) (a : k) (μ : W →ₗ[k] k) : linSt b m (a • μ) = a • linSt b m μ := by
  simp only [linSt, LinearMap.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

omit [CharZero k] in
lemma quadSt_add (m : ℤ) (β γ : W →ₗ[k] W →ₗ[k] k) :
    quadSt b m (β + γ) = quadSt b m β + quadSt b m γ := by
  simp only [quadSt, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]

omit [CharZero k] in
lemma quadSt_smul (m : ℤ) (a : k) (β : W →ₗ[k] W →ₗ[k] k) :
    quadSt b m (a • β) = a • quadSt b m β := by
  simp only [quadSt, LinearMap.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

omit [CharZero k] in
lemma cubSt_smul (a : k) (t : W →ₗ[k] W →ₗ[k] W →ₗ[k] k) : cubSt b (a • t) = a • cubSt b t := by
  simp only [cubSt, LinearMap.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

variable [DecidableEq ι] {q : LinearMap.BilinForm k W}
  (hb : ∀ i j, q (b i) (b j) = if i = j then 1 else 0)

include hb

omit [CharZero k] in
/-- `Σ_i q(x, e_i) f(e_i) = f(x)` for linear `f`. -/
lemma sum_coord {M : Type*} [AddCommGroup M] [Module k M] (f : W →ₗ[k] M) (x : W) :
    ∑ i, q x (b i) • f (b i) = f x := by
  induction x using basis_induction b with
  | h0 => simp
  | hadd x y hx hy =>
    simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
  | hsmul a x hx =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]
  | hb j =>
    simp only [hb, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [CharZero k] in
lemma mode_linSt {n : ℤ} (hn : 0 < n) (m : ℤ) (μ : W →ₗ[k] k) (x : W) :
    mode b n x (linSt b m μ) = if n + m = 0 then ((n : k) * μ x) • (1 : Fock ι k) else 0 := by
  have h : ∀ i, mode b n x (μ (b i) • mode b m (b i) (1 : Fock ι k)) =
      if n + m = 0 then (n : k) • (q x (b i) • μ (b i)) • (1 : Fock ι k) else 0 := fun i => by
    rw [map_smul, mode_comm hb, mode_vac b hn.le, map_zero, zero_add]
    split_ifs
    · rw [smul_eq_mul]; module
    · rw [zero_smul, smul_zero]
  rw [linSt, map_sum]
  simp only [h]
  split_ifs
  · rw [← Finset.smul_sum, ← Finset.sum_smul, sum_coord hb, smul_smul]
  · exact Finset.sum_const_zero

omit [CharZero k] [Fintype ι] in
/-- `a_n(x)a_{-1}(y)|0⟩ = q(x,y)δ_{n,1}|0⟩` for `n > 0`. -/
lemma mode_mode_vac {n : ℤ} (hn : 0 < n) (x y : W) :
    mode b n x (mode b (-1) y (1 : Fock ι k)) = (if n = 1 then q x y else 0) • 1 := by
  rw [mode_comm hb, mode_vac b hn.le, map_zero, zero_add]
  by_cases h : n = 1
  · subst h; rw [ite_eq_left (by norm_num), ite_eq_left rfl, Int.cast_one, one_mul]
  · rw [ite_eq_right (by omega), ite_eq_right h]

omit [CharZero k] in
lemma mode_quadSt {n : ℤ} (hn : 0 < n) (m : ℤ) (β : W →ₗ[k] W →ₗ[k] k) (x : W) :
    mode b n x (quadSt b m β) = (if n + m = 0 then (n : k) • linSt b (-1) (β x) else 0) +
      if n = 1 then linSt b m (β.flip x) else 0 := by
  have h : ∀ i j, mode b n x (β (b i) (b j) • mode b m (b i) (mode b (-1) (b j) (1 : Fock ι k))) =
      (if n + m = 0 then (n : k) • (q x (b i) • β (b i) (b j)) • mode b (-1) (b j) 1 else 0) +
        if n = 1 then (q x (b j) • β (b i) (b j)) • mode b m (b i) 1 else 0 := fun i j => by
    rw [map_smul, mode_comm hb, mode_mode_vac hb hn, map_smul, smul_add, add_comm]
    congr 1
    · split_ifs
      · rw [smul_eq_mul]; module
      · rw [zero_smul, smul_zero]
    · split_ifs
      · rw [smul_eq_mul]; module
      · rw [zero_smul, smul_zero]
  simp only [quadSt, map_sum, h, Finset.sum_add_distrib]
  congr 1
  · split_ifs
    · rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact sum_coord hb (β.flip (b j)) x
    · simp only [Finset.sum_const_zero]
  · split_ifs
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul, sum_coord hb (β (b i)) x]
      rfl
    · simp only [Finset.sum_const_zero]

omit [CharZero k] in
lemma mode_cubSt {t : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} (h1 : ∀ x y z, t x y z = t y x z)
    (h2 : ∀ x y z, t x y z = t x z y) {n : ℤ} (hn : 0 < n) (x : W) :
    mode b n x (cubSt b t) = if n = 1 then (3 : k) • quadSt b (-1) (t x) else 0 := by
  have h : ∀ i j l, mode b n x (t (b i) (b j) (b l) •
      mode b (-1) (b i) (mode b (-1) (b j) (mode b (-1) (b l) (1 : Fock ι k)))) =
      if n = 1 then (q x (b i) • t (b i) (b j) (b l)) • mode b (-1) (b j) (mode b (-1) (b l) 1) +
        (q x (b j) • t (b j) (b i) (b l)) • mode b (-1) (b i) (mode b (-1) (b l) 1) +
        (q x (b l) • t (b l) (b i) (b j)) • mode b (-1) (b i) (mode b (-1) (b j) 1) else 0 :=
    fun i j l => by
      rw [map_smul, mode_comm hb n (-1) x (b i), mode_comm hb n (-1) x (b j),
        mode_mode_vac hb hn, h1 (b j) (b i), h1 (b l), h2 (b i) (b l)]
      by_cases hn1 : n = 1
      · subst hn1
        rw [ite_eq_left rfl, ite_eq_left (by norm_num), ite_eq_left (by norm_num), ite_eq_left rfl]
        simp only [map_add, map_smul, smul_eq_mul, Int.cast_one, one_mul]
        module
      · have hn2 : ¬n + -1 = 0 := by omega
        simp only [hn1, hn2, ite_false, zero_smul, map_zero, add_zero, smul_zero]
  simp only [cubSt, map_sum, h]
  split_ifs
  · simp only [Finset.sum_add_distrib]
    have e1 : ∑ i, ∑ j, ∑ l, (q x (b i) • t (b i) (b j) (b l)) •
        mode b (-1) (b j) (mode b (-1) (b l) (1 : Fock ι k)) = quadSt b (-1) (t x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      exact sum_coord hb ((t.flip (b j)).flip (b l)) x
    have e2 : ∑ i, ∑ j, ∑ l, (q x (b j) • t (b j) (b i) (b l)) •
        mode b (-1) (b i) (mode b (-1) (b l) (1 : Fock ι k)) = quadSt b (-1) (t x) := by
      rw [← e1, Finset.sum_comm]
    have e3 : ∑ i, ∑ j, ∑ l, (q x (b l) • t (b l) (b i) (b j)) •
        mode b (-1) (b i) (mode b (-1) (b j) (1 : Fock ι k)) = quadSt b (-1) (t x) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      exact sum_coord hb ((t.flip (b i)).flip (b j)) x
    rw [e1, e2, e3]
    module
  · simp only [Finset.sum_const_zero]

/-! ### The Virasoro modes on the states -/

lemma vir_linSt {n : ℤ} (hn : -1 ≤ n) (m : ℤ) (μ : W →ₗ[k] k) :
    vir b n (linSt b m μ) = -(m : k) • linSt b (m + n) μ := by
  simp only [linSt, map_sum, map_smul, vir_comm hb, vir_vac hn, map_zero, zero_sub,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by module

lemma vir_quadSt {n : ℤ} (hn : 1 ≤ n) (m : ℤ) (β : W →ₗ[k] W →ₗ[k] k) :
    vir b n (quadSt b m β) = -(m : k) • quadSt b (m + n) β := by
  simp only [quadSt, map_sum, map_smul, vir_comm hb, vir_vac (by omega : -1 ≤ n), map_zero,
    zero_sub, mode_vac b (by omega : 0 ≤ -1 + n), smul_zero, neg_zero, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by module

omit hb in
omit [CharZero k] [DecidableEq ι] in
variable (b) in
/-- The contraction `x ↦ Σ_i t(e_i, e_i, x)`. -/
def contr (t : W →ₗ[k] W →ₗ[k] W →ₗ[k] k) : W →ₗ[k] k := ∑ i, t (b i) (b i)

lemma vir_cubSt {t : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} (h1 : ∀ x y z, t x y z = t y x z)
    (h2 : ∀ x y z, t x y z = t x z y) {n : ℤ} (hn : 1 ≤ n) :
    vir b n (cubSt b t) = if n = 2 then (3 : k) • linSt b (-1) (contr b t) else 0 := by
  have h : ∀ x y z, vir b n (mode b (-1) x (mode b (-1) y (mode b (-1) z (1 : Fock ι k)))) =
      if n = 2 then q y z • mode b (-1) x (1 : Fock ι k) + q x z • mode b (-1) y (1 : Fock ι k) +
        q x y • mode b (-1) z (1 : Fock ι k) else 0 := fun x y z => by
    have e0 : vir b n (mode b (-1) z (1 : Fock ι k)) = 0 := by
      rw [vir_comm hb, vir_vac (by omega), mode_vac b (by omega : 0 ≤ -1 + n), map_zero, smul_zero,
        sub_zero]
    rw [vir_comm hb, vir_comm hb n (-1) y, e0, map_zero, zero_sub]
    rcases eq_or_lt_of_le hn with rfl | hn'
    · rw [show (-1 : ℤ) + 1 = 0 by norm_num, mode_zero, mode_zero, ite_eq_right (by norm_num)]
      simp only [smul_zero, neg_zero, map_zero, sub_zero]
    · have h3 : 0 < -1 + n := by omega
      rw [mode_comm hb (-1 + n) (-1) x y, mode_mode_vac hb h3, mode_mode_vac hb h3]
      by_cases h4 : n = 2
      · subst h4
        rw [ite_eq_left (by norm_num), ite_eq_left (by norm_num), ite_eq_left (by norm_num),
          ite_eq_left rfl]
        simp only [map_neg, map_smul]
        push_cast
        module
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right h4]
        simp only [zero_smul, map_zero, smul_zero, neg_zero, add_zero, sub_zero]
  simp only [cubSt, map_sum, map_smul, h]
  split_ifs
  · simp only [smul_add, Finset.sum_add_distrib, hb, ite_smul, one_smul, zero_smul, smul_ite,
      smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e : ∀ x, contr b t x = ∑ i, t (b i) (b i) x := fun x => by
      rw [contr, LinearMap.sum_apply]
    have e1 : ∑ i, ∑ j, t (b i) (b j) (b j) • mode b (-1) (b i) (1 : Fock ι k) =
        linSt b (-1) (contr b t) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul, e]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [h1, h2]
    have e2 : ∑ i, ∑ j, t (b i) (b j) (b i) • mode b (-1) (b j) (1 : Fock ι k) =
        linSt b (-1) (contr b t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul, e]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [h2]
    have e3 : ∑ i, ∑ j, ∑ l, (if i = j then t (b i) (b j) (b l) • mode b (-1) (b l) (1 : Fock ι k)
        else 0) = linSt b (-1) (contr b t) := by
      have : ∀ i j, (∑ l, if i = j then t (b i) (b j) (b l) • mode b (-1) (b l) (1 : Fock ι k)
          else 0) = if i = j then ∑ l, t (b i) (b j) (b l) • mode b (-1) (b l) (1 : Fock ι k)
            else 0 := fun i j => by
        split_ifs
        · rfl
        · exact Finset.sum_const_zero
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul, e]
    rw [e1, e2, e3]
    module
  · simp only [smul_zero, Finset.sum_const_zero]

end States

end

end Albert27
