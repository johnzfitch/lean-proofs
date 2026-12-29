/-
"Albert 27", Section 8: the Heisenberg algebra on its Fock space.

Let `W` be a vector space with a symmetric form `q` and an orthonormal basis `e_i`. The vacuum
module of the Heisenberg algebra of `(W, q)` is the polynomial ring `Fock ι k` in the variables
`X (i, m) = a^i_{-m-1}`. The mode `a_n(x)` is multiplication by a variable for `n < 0`, zero for
`n = 0` and a derivation for `n > 0`. We prove the commutation relations
`[a_m(x), a_n(y)] = m q(x,y) δ_{m+n,0}`.

The Virasoro modes of `ω = ½ Σ (a^i_{-1})²` are `L_n = ½ Σ_i Σ_j :a^i_j a^i_{n-j}:`. The terms in
which one mode creates and the other annihilates add up to the derivation `dil n`, the others are a
finite sum. We prove `[L_n, a_m(x)] = -m a_{m+n}(x)` and `L_n|0⟩ = 0` for `n ≥ -1`. These relations
determine `L_n`, because the `a_m(x)` generate the module from the vacuum.
-/
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

namespace Albert27

open Module (Basis)
open MvPolynomial

noncomputable section

variable {k W ι : Type*} [Field k] [CharZero k] [AddCommGroup W] [Module k W]

/-- The Fock space: polynomials in the variables `X (i, m) = a^i_{-m-1}`. The vacuum is `1`. -/
abbrev Fock (ι k : Type*) [Field k] : Type _ := MvPolynomial (ι × ℕ) k

/-- The mode `a_n(e_i)` for a basis vector `e_i`: multiplication by the variable `(i, m)` for
`n = -m-1`, zero for `n = 0`, and `n ∂/∂X(i, n-1)` for `n > 0`. -/
def genMode (k : Type*) [Field k] (i : ι) : ℤ → Module.End k (Fock ι k)
  | Int.ofNat 0 => 0
  | Int.ofNat (m + 1) => ((m : k) + 1) • (pderiv (i, m)).toLinearMap
  | Int.negSucc m => LinearMap.mulLeft k (X (i, m))

/-- The mode `a_n(x)`, linear in `x`. -/
def mode (b : Basis ι k W) (n : ℤ) : W →ₗ[k] Module.End k (Fock ι k) :=
  b.constr k fun i => genMode k i n

section Modes

variable (b : Basis ι k W)

omit [CharZero k] in
lemma mode_basis (n : ℤ) (i : ι) : mode b n (b i) = genMode k i n := b.constr_basis k _ i

omit [CharZero k] in
/-- Induction on `x` for statements that are linear in `x`. -/
lemma basis_induction {P : W → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (a : k) x, P x → P (a • x)) (hb : ∀ i, P (b i)) (x : W) : P x := by
  have hx : x ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨i, rfl⟩ := h; exact hb i
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul a x _ hx => exact hsmul a x hx

omit [CharZero k] in
lemma mode_zero (x : W) (p : Fock ι k) : mode b 0 x p = 0 := by
  induction x using basis_induction b with
  | h0 => rw [map_zero, LinearMap.zero_apply]
  | hadd x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | hsmul a x hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  | hb i => rw [mode_basis]; rfl

omit [CharZero k] in
/-- The positive modes annihilate the vacuum. -/
lemma mode_vac {n : ℤ} (hn : 0 ≤ n) (x : W) : mode b n x (1 : Fock ι k) = 0 := by
  induction x using basis_induction b with
  | h0 => rw [map_zero, LinearMap.zero_apply]
  | hadd x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | hsmul a x hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  | hb i =>
    rw [mode_basis]
    match n, hn with
    | Int.ofNat 0, _ => rfl
    | Int.ofNat (m + 1), _ =>
      change ((m : k) + 1) • pderiv (i, m) (1 : Fock ι k) = 0
      rw [pderiv_one, smul_zero]

omit [CharZero k] in
/-- `a_{-m-1}(e_i)` is multiplication by the variable `(i, m)`. -/
lemma mode_neg_basis (m : ℕ) (i : ι) (p : Fock ι k) :
    mode b (-(m : ℤ) - 1) (b i) p = X (i, m) * p := by
  rw [mode_basis, show -(m : ℤ) - 1 = Int.negSucc m by rw [Int.negSucc_eq]; ring]
  rfl

omit [CharZero k] in
/-- The modes `a_n(x)`, `n > 0`, are derivations. -/
lemma mode_pos_mul {n : ℤ} (hn : 0 < n) (x : W) (p r : Fock ι k) :
    mode b n x (p * r) = p * mode b n x r + r * mode b n x p := by
  induction x using basis_induction b with
  | h0 => simp
  | hadd x y hx hy =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
    ring
  | hsmul a x hx =>
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, hx, smul_add,
      mul_smul_comm, mul_smul_comm]
  | hb i =>
    rw [mode_basis]
    match n, hn with
    | Int.ofNat (m + 1), _ =>
      change ((m : k) + 1) • pderiv (i, m) (p * r) =
        p * ((m : k) + 1) • pderiv (i, m) r + r * ((m : k) + 1) • pderiv (i, m) p
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_add, mul_smul_comm, mul_smul_comm]

variable [DecidableEq ι]

omit [CharZero k] in
lemma mode_pos_X (m l : ℕ) (i j : ι) : mode b ((m : ℤ) + 1) (b i) (X (j, l) : Fock ι k) =
    if i = j ∧ m = l then C ((m : k) + 1) else 0 := by
  rw [mode_basis]
  change ((m : k) + 1) • pderiv (i, m) (X (j, l) : Fock ι k) = _
  rw [pderiv_X]
  by_cases h : i = j ∧ m = l
  · obtain ⟨rfl, rfl⟩ := h
    rw [Pi.single_eq_same, ite_eq_left ⟨rfl, rfl⟩, smul_eq_C_mul, mul_one]
  · rw [ite_eq_right h, Pi.single_eq_of_ne, smul_zero]
    intro h'
    rw [Prod.mk.injEq] at h'
    exact h ⟨h'.1.symm, h'.2.symm⟩

variable {b} {q : LinearMap.BilinForm k W}
  (hb : ∀ i j, q (b i) (b j) = if i = j then 1 else 0)

include hb

omit [CharZero k] in
private lemma comm_basis (m n : ℤ) (i j : ι) (p : Fock ι k) :
    mode b m (b i) (mode b n (b j) p) = mode b n (b j) (mode b m (b i) p) +
      (if m + n = 0 then (m : k) * q (b i) (b j) else 0) • p := by
  have key : ∀ (m l : ℕ) (i j : ι) (p : Fock ι k),
      mode b ((m : ℤ) + 1) (b i) (mode b (-(l : ℤ) - 1) (b j) p) =
        mode b (-(l : ℤ) - 1) (b j) (mode b ((m : ℤ) + 1) (b i) p) +
          (if i = j ∧ m = l then (m : k) + 1 else 0) • p := fun m l i j p => by
    rw [mode_neg_basis, mode_neg_basis, mode_pos_mul b (by positivity), mode_pos_X]
    split_ifs with h
    · rw [smul_eq_C_mul, mul_comm p]
    · rw [mul_zero, zero_smul]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = -(m' : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = -(n' : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
      rw [mode_neg_basis, mode_neg_basis, mode_neg_basis, mode_neg_basis, ite_eq_right (by omega),
        zero_smul, add_zero]
      ring
    · rw [mode_zero, mode_zero, map_zero, ite_eq_right (by omega), zero_smul, add_zero]
    · obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = (n' : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
      rw [key n' m' j i p, add_assoc, ← add_smul]
      by_cases h : n' = m'
      · subst h
        have e : -(n' : ℤ) - 1 + ((n' : ℤ) + 1) = 0 := by ring
        rw [ite_eq_left e, hb]
        by_cases h' : i = j
        · rw [ite_eq_left (⟨h'.symm, rfl⟩ : j = i ∧ n' = n'), ite_eq_left h']
          push_cast
          rw [show ((n' : k) + 1) + (-(n' : k) - 1) * 1 = 0 by ring, zero_smul, add_zero]
        · rw [ite_eq_right (fun h => h' h.1.symm : ¬ (j = i ∧ n' = n')), ite_eq_right h',
            mul_zero, add_zero, zero_smul, add_zero]
      · rw [ite_eq_right fun h' => h h'.2, ite_eq_right (by omega), add_zero, zero_smul, add_zero]
  · rw [mode_zero, mode_zero, map_zero, zero_add]
    simp
  · obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = (m' : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = -(n' : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
      rw [key m' n' i j p]
      congr 2
      by_cases h : m' = n'
      · subst h
        have e : (m' : ℤ) + 1 + (-(m' : ℤ) - 1) = 0 := by ring
        rw [ite_eq_left e, hb]
        by_cases h' : i = j
        · rw [ite_eq_left (⟨h', rfl⟩ : i = j ∧ m' = m'), ite_eq_left h']; push_cast; ring
        · rw [ite_eq_right (fun h => h' h.1 : ¬ (i = j ∧ m' = m')), ite_eq_right h', mul_zero]
      · rw [ite_eq_right fun h' => h h'.2, ite_eq_right (by omega)]
    · rw [mode_zero, mode_zero, map_zero, ite_eq_right (by omega), zero_smul, add_zero]
    · obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = (n' : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
      rw [ite_eq_right (by omega), zero_smul, add_zero, mode_basis, mode_basis]
      change ((m' : k) + 1) • pderiv (i, m') (((n' : k) + 1) • pderiv (j, n') p) =
        ((n' : k) + 1) • pderiv (j, n') (((m' : k) + 1) • pderiv (i, m') p)
      rw [Derivation.map_smul, Derivation.map_smul, pderiv_comm, smul_comm]

omit [CharZero k] in
/-- The Heisenberg relations `[a_m(x), a_n(y)] = m q(x,y) δ_{m+n,0}`. -/
theorem mode_comm (m n : ℤ) (x y : W) (p : Fock ι k) :
    mode b m x (mode b n y p) = mode b n y (mode b m x p) +
      (if m + n = 0 then (m : k) * q x y else 0) • p := by
  induction x using basis_induction b with
  | h0 => simp
  | hadd x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hx', map_add,
      LinearMap.add_apply]
    split_ifs
    · module
    · module
  | hsmul a x hx =>
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hx, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    split_ifs
    · module
    · module
  | hb i =>
    induction y using basis_induction b with
    | h0 => simp
    | hadd y y' hy hy' =>
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hy, hy', map_add]
      split_ifs
      · module
      · module
    | hsmul a y hy =>
      rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hy, map_smul,
        smul_eq_mul]
      split_ifs
      · module
      · module
    | hb j => exact comm_basis hb m n i j p

end Modes

/-! ### The Virasoro modes -/

section Virasoro

/-- The indices `j` for which `a_j` and `a_{n-j}` are both creation operators or both annihilation
operators: `0 < j < n` or `n < j < 0`. -/
def sameSign (n : ℤ) : Finset ℤ := Finset.Ioo 0 n ∪ Finset.Ioo n 0

lemma mem_sameSign {n j : ℤ} : j ∈ sameSign n ↔ 0 < j ∧ j < n ∨ n < j ∧ j < 0 := by
  rw [sameSign, Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioo]

/-- The part of `L_n` in which one factor creates and one annihilates. It is the derivation with
`a^i_{-l-1} ↦ (l+1)a^i_{n-l-1}` if `n ≤ l`, and `a^i_{-l-1} ↦ 0` otherwise. -/
def dil (ι k : Type*) [Field k] (n : ℤ) : Derivation k (Fock ι k) (Fock ι k) :=
  mkDerivation k fun v => if n ≤ v.2 then ((v.2 : k) + 1) • X (v.1, ((v.2 : ℤ) - n).toNat) else 0

variable (b : Basis ι k W) [Fintype ι]

/-- The part of `L_n` in which both factors create or both annihilate. -/
def quad (n : ℤ) : Module.End k (Fock ι k) :=
  (2 : k)⁻¹ • ∑ j ∈ sameSign n, ∑ i, mode b j (b i) ∘ₗ mode b (n - j) (b i)

/-- The Virasoro mode `L_n = ½ Σ_i Σ_j :a^i_j a^i_{n-j}:`. -/
def vir (n : ℤ) : Module.End k (Fock ι k) := (dil ι k n).toLinearMap + quad b n

variable {b}

omit [CharZero k] in
lemma vir_apply (n : ℤ) (p : Fock ι k) : vir b n p = dil ι k n p +
    (2 : k)⁻¹ • ∑ j ∈ sameSign n, ∑ i, mode b j (b i) (mode b (n - j) (b i) p) := by
  rw [vir, LinearMap.add_apply, quad, LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  rfl

omit [CharZero k] in
/-- `L_n|0⟩ = 0` for `n ≥ -1`. -/
theorem vir_vac {n : ℤ} (hn : -1 ≤ n) : vir b n (1 : Fock ι k) = 0 := by
  rw [vir_apply, Derivation.map_one_eq_zero, zero_add]
  rw [Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i _ => ?_, smul_zero]
  have h : 0 ≤ n - j := by
    rcases mem_sameSign.1 hj with h | h <;> omega
  rw [mode_vac b h, map_zero]

omit [CharZero k] in
lemma vir_zero (p : Fock ι k) : vir b 0 p = dil ι k 0 p := by
  rw [vir_apply, show sameSign 0 = ∅ from rfl, Finset.sum_empty, smul_zero, add_zero]

omit [CharZero k] in
lemma vir_one (p : Fock ι k) : vir b 1 p = dil ι k 1 p := by
  rw [vir_apply, show sameSign 1 = ∅ from rfl, Finset.sum_empty, smul_zero, add_zero]

variable [DecidableEq ι]

omit [CharZero k] [Fintype ι] [DecidableEq ι] in
private lemma dil_mode (n m : ℤ) (x : W) (p : Fock ι k) :
    dil ι k n (mode b m x p) = mode b m x (dil ι k n p) +
      (if -m ∈ sameSign n then (0 : k) else -(m : k)) • mode b (m + n) x p := by
  classical
  induction x using basis_induction b with
  | h0 => simp
  | hadd x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy, smul_add]; abel
  | hsmul a x hx =>
    simp only [map_smul, LinearMap.smul_apply, hx, smul_add, Derivation.map_smul]
    rw [smul_comm a]
  | hb i =>
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · obtain ⟨l, rfl⟩ : ∃ l : ℕ, m = -(l : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
      rw [mode_neg_basis, mode_neg_basis, Derivation.leibniz, dil, mkDerivation_X]
      dsimp only
      by_cases h : n ≤ l
      · rw [ite_eq_left h, ite_eq_right (by rw [mem_sameSign]; omega)]
        obtain ⟨s, hs⟩ : ∃ s : ℕ, (l : ℤ) - n = s := ⟨((l : ℤ) - n).toNat, by omega⟩
        rw [show -(l : ℤ) - 1 + n = -(s : ℤ) - 1 by omega, mode_neg_basis, hs, Int.toNat_natCast,
          smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_comm p]
        congr 2
        push_cast; ring
      · rw [ite_eq_right h, smul_zero, smul_eq_mul]
        by_cases h' : n = l + 1
        · rw [show -(l : ℤ) - 1 + n = 0 by omega, mode_zero, smul_zero]
        · rw [ite_eq_left (by rw [mem_sameSign]; omega), zero_smul]
    · rw [mode_zero, mode_zero, map_zero, Int.cast_zero, neg_zero (G := k), ite_self, zero_smul,
        add_zero]
    · obtain ⟨l, rfl⟩ : ∃ l : ℕ, m = (l : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
      have e1 : ∀ (t : ℕ) (r : Fock ι k),
          mode b ((t : ℤ) + 1) (b i) r = ((t : k) + 1) • pderiv (i, t) r := fun t r => by
        rw [mode_basis]; rfl
      have e2 : ∀ (r : ι × ℕ), dil ι k n (((l : k) + 1) • pderiv (i, l) (X r)) = 0 := fun r => by
        rw [Derivation.map_smul, pderiv_X]
        rcases eq_or_ne r (i, l) with rfl | h
        · rw [Pi.single_eq_same, Derivation.map_one_eq_zero, smul_zero]
        · rw [Pi.single_eq_of_ne h, map_zero, smul_zero]
      by_cases h : 0 < (l : ℤ) + 1 + n
      · obtain ⟨t, ht⟩ : ∃ t : ℕ, (l : ℤ) + 1 + n = t + 1 := ⟨((l : ℤ) + n).toNat, by omega⟩
        rw [ite_eq_right (by rw [mem_sameSign]; omega), ht, e1, e1, e1, ← sub_eq_iff_eq_add']
        have key : ⁅dil ι k n, ((l : k) + 1) • pderiv (R := k) (i, l)⁆ =
            (-(((l : ℤ) + 1 : ℤ) : k)) • (((t : k) + 1) • pderiv (R := k) (i, t)) := by
          refine derivation_ext fun r => ?_
          rw [Derivation.commutator_apply, Derivation.smul_apply, e2, zero_sub, dil, mkDerivation_X,
            Derivation.smul_apply, Derivation.smul_apply, Derivation.smul_apply, pderiv_X]
          obtain ⟨j, s⟩ := r
          dsimp only
          by_cases hr : (j, s) = (i, t)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
            rw [ite_eq_left (by omega), show ((s : ℤ) - n).toNat = l by omega, Derivation.map_smul,
              pderiv_X_self, Pi.single_eq_same]
            push_cast; module
          · rw [Pi.single_eq_of_ne hr, smul_zero, smul_zero]
            split_ifs with h1
            · rw [Derivation.map_smul, pderiv_X_of_ne, smul_zero, smul_zero, neg_zero]
              intro h2
              obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
              exact hr (Prod.ext rfl (by dsimp only; omega))
            · rw [map_zero, smul_zero, neg_zero]
        have := congrArg (fun D : Derivation k (Fock ι k) (Fock ι k) => D p) key
        rw [Derivation.commutator_apply] at this
        exact this
      · have e3 : (if -((l : ℤ) + 1) ∈ sameSign n then (0 : k) else -(((l : ℤ) + 1 : ℤ) : k)) •
            mode b ((l : ℤ) + 1 + n) (b i) p = 0 := by
          by_cases h' : (l : ℤ) + 1 + n = 0
          · rw [h', mode_zero, smul_zero]
          · rw [ite_eq_left (by rw [mem_sameSign]; omega), zero_smul]
        rw [e3, add_zero, e1, e1, ← sub_eq_zero]
        have key : ⁅dil ι k n, ((l : k) + 1) • pderiv (R := k) (i, l)⁆ = 0 := by
          refine derivation_ext fun r => ?_
          rw [Derivation.commutator_apply, Derivation.smul_apply, e2, zero_sub, dil, mkDerivation_X,
            Derivation.smul_apply, Derivation.zero_apply]
          obtain ⟨j, s⟩ := r
          dsimp only
          split_ifs with h1
          · rw [Derivation.map_smul, pderiv_X_of_ne, smul_zero, smul_zero, neg_zero]
            intro h2
            obtain ⟨-, h3⟩ := Prod.mk.inj h2
            omega
          · rw [map_zero, smul_zero, neg_zero]
        have := congrArg (fun D : Derivation k (Fock ι k) (Fock ι k) => D p) key
        rw [Derivation.commutator_apply] at this
        exact this

variable {q : LinearMap.BilinForm k W} (hb : ∀ i j, q (b i) (b j) = if i = j then 1 else 0)

include hb

omit [CharZero k] in
/-- `Σ_i q(e_i, x)a_n(e_i) = a_n(x)`. -/
lemma sum_mode (n : ℤ) (x : W) (p : Fock ι k) :
    ∑ i, q (b i) x • mode b n (b i) p = mode b n x p := by
  induction x using basis_induction b with
  | h0 => simp
  | hadd x y hx hy =>
    simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy, LinearMap.add_apply]
  | hsmul a x hx =>
    simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx, LinearMap.smul_apply]
  | hb j =>
    simp only [hb, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [CharZero k] in
/-- `Σ_i q(x, e_i)a_n(e_i) = a_n(x)`. -/
lemma sum_mode' (n : ℤ) (x : W) (p : Fock ι k) :
    ∑ i, q x (b i) • mode b n (b i) p = mode b n x p := by
  induction x using basis_induction b with
  | h0 => simp
  | hadd x y hx hy =>
    simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
  | hsmul a x hx =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]
  | hb j =>
    simp only [hb, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma quad_mode (n m : ℤ) (x : W) (p : Fock ι k) :
    quad b n (mode b m x p) = mode b m x (quad b n p) +
      (if -m ∈ sameSign n then -(m : k) else 0) • mode b (m + n) x p := by
  have h1 : ∀ j i, mode b j (b i) (mode b (n - j) (b i) (mode b m x p)) =
      mode b m x (mode b j (b i) (mode b (n - j) (b i) p)) +
        (if j + m = 0 then (j : k) else 0) • (q (b i) x • mode b (n - j) (b i) p) +
          (if n - j + m = 0 then ((n - j : ℤ) : k) else 0) • (q (b i) x • mode b j (b i) p) :=
    fun j i => by
      rw [mode_comm hb (n - j), map_add, mode_comm hb j, map_smul]
      congr 1
      · congr 1
        split_ifs
        · rw [mul_smul]
        · rw [zero_smul, zero_smul]
      · split_ifs
        · rw [mul_smul]
        · rw [zero_smul, zero_smul]
  have h2 : ∀ j, ∑ i, mode b j (b i) (mode b (n - j) (b i) (mode b m x p)) =
      mode b m x (∑ i, mode b j (b i) (mode b (n - j) (b i) p)) +
        (if j = -m then -(m : k) • mode b (m + n) x p else 0) +
          (if j = m + n then -(m : k) • mode b (m + n) x p else 0) := fun j => by
    simp only [h1, Finset.sum_add_distrib, ← Finset.smul_sum, sum_mode hb, map_sum]
    congr 1
    · congr 1
      by_cases h : j = -m
      · subst h
        rw [ite_eq_left (by ring), ite_eq_left rfl, Int.cast_neg, show n - -m = m + n by ring]
      · rw [ite_eq_right (by omega), ite_eq_right h, zero_smul]
    · by_cases h : j = m + n
      · subst h
        rw [ite_eq_left (by ring), ite_eq_left rfl, show n - (m + n) = -m by ring, Int.cast_neg]
      · rw [ite_eq_right (by omega), ite_eq_right h, zero_smul]
  have h3 : (m + n ∈ sameSign n) ↔ (-m ∈ sameSign n) := by
    rw [mem_sameSign, mem_sameSign]; omega
  simp only [quad, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', h3, map_smul, map_sum]
  split_ifs
  · module
  · module

/-- `[L_n, a_m(x)] = -m a_{m+n}(x)`. -/
theorem vir_comm (n m : ℤ) (x : W) (p : Fock ι k) :
    vir b n (mode b m x p) = mode b m x (vir b n p) - (m : k) • mode b (m + n) x p := by
  have h1 := dil_mode (b := b) n m x p
  have h2 := quad_mode hb n m x p
  change dil ι k n _ + quad b n _ = mode b m x (dil ι k n p + quad b n p) - _
  rw [h1, h2, map_add]
  split_ifs
  · module
  · module

end Virasoro

end

end Albert27
