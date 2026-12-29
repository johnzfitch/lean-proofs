/-
"The Scalar Residue Completion Theorem", the last sentence of Proposition 4.1: an example of a
projective action of the Witt algebra whose defect cannot be removed. It is not in the paper. It
shows that `projective_action` is not only about representations of the Witt algebra itself, for
which `c = 0`.

The space is `ℂ[x₀, x₁, x₂, …]`, with the operators `a_{i+1} = (i+1) ∂/∂x_i`, `a_{-(i+1)} = x_i` and
`a_0 = 0`, and `L_n = ½ ∑ :a_j a_{n-j}:`. Written out, `L_n` is the derivation
`x_i ↦ (i+1) x_{i-n}`, plus a differential operator of order two for `n ≥ 2`, plus the
multiplication by a quadratic polynomial for `n ≤ -2`. From this one gets `[L_n, a_k] = -k a_{n+k}`.
So `[L_m, L_n] - (m - n) L_{m+n}` commutes with all `a_k`, and such an operator is a multiple of the
identity. The number `c` is read off at the polynomial `1`: `L_0 1 = 0`, `[L_1, L_{-1}] 1 = 0` and
`[L_2, L_{-2}] 1 = 1/2` give `c = 1`.
-/
import ScalarResidue.ProjectiveAction
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie

namespace ScalarResidue

open MvPolynomial Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The operators -/

/-- The space `ℂ[x₀, x₁, x₂, …]`. -/
abbrev Fock : Type := MvPolynomial ℕ ℂ

/-- `x_j`, and `0` for `j < 0`. -/
noncomputable def xz : ℤ → Fock
  | .ofNat k => X k
  | .negSucc _ => 0

/-- `(j + 1) ∂/∂x_j`, and `0` for `j < 0`. -/
noncomputable def dz : ℤ → Module.End ℂ Fock
  | .ofNat k => ((k : ℂ) + 1) • (pderiv k : Derivation ℂ Fock Fock).toLinearMap
  | .negSucc _ => 0

/-- Multiplication by a polynomial. -/
noncomputable def mulP (p : Fock) : Module.End ℂ Fock := LinearMap.mul ℂ Fock p

lemma mulP_apply (p q : Fock) : mulP p q = p * q := rfl

/-- The operators `a_k`: `a_{i+1} = (i + 1) ∂/∂x_i`, `a_{-(i+1)} = x_i` and `a_0 = 0`. -/
noncomputable def osc (k : ℤ) : Module.End ℂ Fock := mulP (xz (-k - 1)) + dz (k - 1)

/-- The derivation `x_i ↦ (i + 1) x_{i - n}`. -/
noncomputable def shift (n : ℤ) : Derivation ℂ Fock Fock :=
  mkDerivation ℂ fun i : ℕ => ((i : ℂ) + 1) • xz (i - n)

/-- Half the sum of `(p + 1) (q + 1) ∂²/∂x_p ∂x_q` over `p + q = m`. -/
noncomputable def ddz : ℤ → Module.End ℂ Fock
  | .ofNat N => (1 / 2 : ℂ) • ∑ q ∈ Finset.antidiagonal N, dz q.1 * dz q.2
  | .negSucc _ => 0

/-- Half the sum of `x_p x_q` over `p + q = m`. -/
noncomputable def xxz : ℤ → Fock
  | .ofNat N => (1 / 2 : ℂ) • ∑ q ∈ Finset.antidiagonal N, X q.1 * X q.2
  | .negSucc _ => 0

/-- The operator `L_n = ½ ∑ :a_j a_{n-j}:` in the form of three finite sums. -/
noncomputable def ell (n : ℤ) : Module.End ℂ Fock :=
  (shift n).toLinearMap + ddz (n - 2) + mulP (xxz (-n - 2))

lemma ell_apply (n : ℤ) (p : Fock) :
    ell n p = shift n p + ddz (n - 2) p + xxz (-n - 2) * p := rfl

lemma dz_nat (k : ℕ) (p : Fock) : dz k p = ((k : ℂ) + 1) • pderiv k p := rfl

lemma xz_nat (k : ℕ) : xz k = X k := rfl

lemma dz_neg {j : ℤ} (h : j < 0) : dz j = 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero h; rfl
lemma xz_neg {j : ℤ} (h : j < 0) : xz j = 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero h; rfl
lemma ddz_neg {j : ℤ} (h : j < 0) : ddz j = 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero h; rfl
lemma xxz_neg {j : ℤ} (h : j < 0) : xxz j = 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero h; rfl

/-! ### The commutators with `x_i` and `∂/∂x_i` -/

lemma sum_fst {E : Type*} [AddCommMonoid E] (N i : ℕ) (g : ℕ → ℕ → E) :
    ∑ q ∈ Finset.antidiagonal N, (if q.1 = i then g q.1 q.2 else 0) =
      if i ≤ N then g i (N - i) else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => if a = i then g a b else 0),
    Finset.sum_ite_eq']
  simp

lemma sum_snd {E : Type*} [AddCommMonoid E] (N i : ℕ) (g : ℕ → ℕ → E) :
    ∑ q ∈ Finset.antidiagonal N, (if q.2 = i then g q.2 q.1 else 0) =
      if i ≤ N then g i (N - i) else 0 := by
  rw [← sum_fst, ← Finset.Nat.sum_antidiagonal_swap]; rfl

lemma dz_X (k i : ℕ) (p : Fock) :
    dz k (X i * p) = X i * dz k p + if k = i then ((k : ℂ) + 1) • p else 0 := by
  rw [dz_nat, dz_nat, Derivation.leibniz, pderiv_X, Pi.single_apply]
  by_cases h : k = i
  · subst h; simp [smul_add]
  · simp [h, Ne.symm h]

lemma ddz_X (m : ℤ) (i : ℕ) (p : Fock) :
    ddz m (X i * p) - X i * ddz m p = ((i : ℂ) + 1) • dz (m - i) p := by
  obtain N | k := m
  · have h1 : ∀ q : ℕ × ℕ, (dz q.1 * dz q.2) (X i * p) = X i * (dz q.1 * dz q.2) p +
        ((if q.1 = i then ((q.1 : ℂ) + 1) • dz q.2 p else 0) +
          if q.2 = i then ((q.2 : ℂ) + 1) • dz q.1 p else 0) := fun q => by
      rw [Module.End.mul_apply, Module.End.mul_apply, dz_X, map_add, dz_X]
      split_ifs <;> simp [add_assoc]
    change ((1 / 2 : ℂ) • ∑ q ∈ Finset.antidiagonal N, dz q.1 * dz q.2) (X i * p) -
      X i * ((1 / 2 : ℂ) • ∑ q ∈ Finset.antidiagonal N, dz q.1 * dz q.2) p = _
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_fst N i fun a b => ((a : ℂ) + 1) • dz b p,
      sum_snd N i fun a b => ((a : ℂ) + 1) • dz b p, mul_smul_comm, smul_add, add_sub_cancel_left,
      Int.ofNat_eq_natCast]
    split_ifs with h
    · rw [Nat.cast_sub h]; module
    · rw [dz_neg (by omega), LinearMap.zero_apply]; simp
  · rw [ddz_neg (Int.negSucc_lt_zero k), dz_neg (by omega)]; simp

lemma dz_comm (k i : ℕ) (p : Fock) : dz k (pderiv i p) = pderiv i (dz k p) := by
  rw [dz_nat, dz_nat, Derivation.map_smul, pderiv_comm]

lemma ddz_pderiv (m : ℤ) (i : ℕ) (p : Fock) : ddz m (pderiv i p) = pderiv i (ddz m p) := by
  obtain N | k := m
  · change ((1 / 2 : ℂ) • ∑ q ∈ Finset.antidiagonal N, dz q.1 * dz q.2) (pderiv i p) =
      pderiv i (((1 / 2 : ℂ) • ∑ q ∈ Finset.antidiagonal N, dz q.1 * dz q.2) p)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      Derivation.map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, dz_comm, dz_comm]
  · rw [ddz_neg (Int.negSucc_lt_zero k)]; simp

lemma pderiv_xxz (m : ℤ) (i : ℕ) : pderiv i (xxz m) = xz (m - i) := by
  obtain N | k := m
  · change pderiv i ((1 / 2 : ℂ) • ∑ q ∈ Finset.antidiagonal N, X q.1 * X q.2) = _
    have h1 : ∀ q : ℕ × ℕ, pderiv i (X q.1 * X q.2 : Fock) =
        (if q.1 = i then (X q.2 : Fock) else 0) + if q.2 = i then (X q.1 : Fock) else 0 :=
      fun q => by
        rw [Derivation.leibniz, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
        simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [add_comm]
    rw [Derivation.map_smul, map_sum, Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_add_distrib,
      sum_fst N i fun _ b => (X b : Fock), sum_snd N i fun _ b => (X b : Fock),
      Int.ofNat_eq_natCast]
    split_ifs with h
    · rw [← Nat.cast_sub h, xz_nat]; module
    · rw [xz_neg (by omega)]; simp
  · rw [xxz_neg (Int.negSucc_lt_zero k), xz_neg (by omega), map_zero]

lemma shift_X (n : ℤ) (i : ℕ) : shift n (X i) = ((i : ℂ) + 1) • xz (i - n) := mkDerivation_X _ _ _

lemma pderiv_xz (i : ℕ) (j : ℤ) : pderiv i (xz j) = if j = i then 1 else 0 := by
  obtain N | k := j
  · change pderiv i (X N : Fock) = _
    rw [pderiv_X, Pi.single_apply]
    simp [Int.ofNat_eq_natCast]
  · rw [xz_neg (Int.negSucc_lt_zero k), map_zero, ite_eq_right (by omega)]

lemma shift_pderiv (n : ℤ) (i : ℕ) (p : Fock) :
    shift n (pderiv i p) - pderiv i (shift n p) = -dz (n + i) p := by
  have h0 : ∀ k : ℕ, shift n (if i = k then (1 : Fock) else 0) = 0 := fun k => by
    split_ifs <;> simp
  have h1 : ∀ k : ℕ, ⁅shift n, (pderiv i : Derivation ℂ Fock Fock)⁆ (X k) =
      -(((k : ℂ) + 1) • if (k : ℤ) - n = i then (1 : Fock) else 0) := fun k => by
    rw [Derivation.commutator_apply, pderiv_X, shift_X, Derivation.map_smul, pderiv_xz,
      Pi.single_apply]
    simp only [eq_comm (a := k)]
    rw [h0, zero_sub]
  change ⁅shift n, (pderiv i : Derivation ℂ Fock Fock)⁆ p = _
  rcases lt_or_ge (n + i) 0 with h | h
  · rw [dz_neg h]
    have h2 : ⁅shift n, (pderiv i : Derivation ℂ Fock Fock)⁆ = 0 := derivation_ext fun k => by
      rw [h1, ite_eq_right (by omega)]; simp
    rw [h2]; simp
  · obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h
    have h2 : ⁅shift n, (pderiv i : Derivation ℂ Fock Fock)⁆ =
        (-((N : ℂ) + 1)) • (pderiv N : Derivation ℂ Fock Fock) := derivation_ext fun k => by
      rw [h1, Derivation.smul_apply, pderiv_X, Pi.single_apply]
      by_cases hk : k = N
      · subst hk
        rw [ite_eq_left (by omega), ite_eq_left rfl, neg_smul]
      · rw [ite_eq_right (by omega), ite_eq_right hk]; simp
    rw [h2, hN, dz_nat, Derivation.smul_apply, neg_smul]

/-- `[L_n, x_i] = (i + 1) a_{n-i-1}`. -/
lemma ell_X (n : ℤ) (i : ℕ) (p : Fock) :
    ell n (X i * p) - X i * ell n p = ((i : ℂ) + 1) • osc (n - i - 1) p := by
  have h1 := ddz_X (n - 2) i p
  have h2 : osc (n - i - 1) p = xz (i - n) * p + dz (n - 2 - i) p := by
    rw [osc, show -(n - i - 1) - 1 = i - n by ring, show n - i - 1 - 1 = n - 2 - i by ring]; rfl
  rw [h2, smul_add, ← h1, ell_apply, ell_apply, Derivation.leibniz, shift_X, smul_eq_mul,
    smul_eq_mul, ← smul_mul_assoc]
  ring

/-- `[L_n, ∂/∂x_i] = -a_{n+i+1}`. -/
lemma ell_pderiv (n : ℤ) (i : ℕ) (p : Fock) :
    ell n (pderiv i p) - pderiv i (ell n p) = -osc (n + i + 1) p := by
  have h1 := shift_pderiv n i p
  have h2 : osc (n + i + 1) p = xz (-n - 2 - i) * p + dz (n + i) p := by
    rw [osc, show -(n + i + 1) - 1 = -n - 2 - i by ring, add_sub_cancel_right]; rfl
  rw [h2, neg_add, ← h1, ell_apply, ell_apply, map_add, map_add, ddz_pderiv, Derivation.leibniz,
    pderiv_xxz, smul_eq_mul, smul_eq_mul]
  ring

lemma osc_neg (i : ℕ) : osc (-(i + 1 : ℤ)) = mulP (X i) := by
  rw [osc, dz_neg (by omega), add_zero, show -(-((i : ℤ) + 1)) - 1 = i by ring, xz_nat]

lemma osc_pos (i : ℕ) (p : Fock) : osc (i + 1 : ℤ) p = ((i : ℂ) + 1) • pderiv i p := by
  rw [osc, xz_neg (by omega), add_sub_cancel_right, ← dz_nat]
  change (0 : Fock) * p + _ = _
  rw [zero_mul, zero_add]

lemma osc_zero : osc 0 = 0 := by
  rw [osc, xz_neg (by omega), dz_neg (by omega), add_zero]
  exact LinearMap.ext fun p => zero_mul p

/-- `[L_n, a_k] = -k a_{n+k}`. -/
lemma ell_osc (n k : ℤ) : ⁅ell n, osc k⁆ = (-(k : ℂ)) • osc (n + k) := by
  refine LinearMap.ext fun p => ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, LinearMap.smul_apply]
  rcases lt_trichotomy k 0 with h | rfl | h
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = -(i + 1 : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    rw [osc_neg, mulP_apply, mulP_apply, ell_X, show n + -((i : ℤ) + 1) = n - i - 1 by ring]
    push_cast; module
  · rw [osc_zero]; simp
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = (i + 1 : ℤ) := ⟨(k - 1).toNat, by omega⟩
    rw [osc_pos, osc_pos, map_smul, ← smul_sub, ell_pderiv, ← add_assoc]
    push_cast; module

/-! ### The defects are scalars -/

/-- An operator that commutes with all `a_k` is a multiple of the identity. -/
lemma scalar_of_commute {S : Module.End ℂ Fock} (h : ∀ k, ⁅S, osc k⁆ = 0) :
    ∃ a : ℂ, S = a • (1 : Module.End ℂ Fock) := by
  have h' : ∀ k p, S (osc k p) = osc k (S p) := fun k p => by
    have h1 := LinearMap.congr_fun (h k) p
    rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply] at h1
    exact sub_eq_zero.1 h1
  have hX : ∀ i p, S (X i * p) = X i * S p := fun i p => by
    have h1 := h' (-(i + 1 : ℤ)) p
    rwa [osc_neg, mulP_apply, mulP_apply] at h1
  have hD : ∀ i, pderiv i (S 1) = 0 := fun i => by
    have h1 := h' (i + 1 : ℤ) 1
    rw [osc_pos, osc_pos, pderiv_one, smul_zero, map_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast i.succ_ne_zero)
  have hC : S 1 = MvPolynomial.C ((S 1).coeff 0) := by
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Ne.symm hm)
      have h1 := congrArg (fun q : Fock => q.coeff (m - Finsupp.single i 1)) (hD i)
      simp only [coeff_pderiv] at h1
      have h2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
      rw [h2] at h1
      exact (mul_eq_zero.1 h1).resolve_right (Nat.cast_add_one_ne_zero _)
  refine ⟨(S 1).coeff 0, LinearMap.ext fun p => ?_⟩
  have h2 : ∀ p : Fock, S p = p * S 1 := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => rw [← mul_one (MvPolynomial.C a), ← smul_eq_C_mul, map_smul, smul_mul_assoc, one_mul]
    | add p q hp hq => rw [map_add, hp, hq, add_mul]
    | mul_X p i hp => rw [mul_comm p, hX, hp, mul_assoc]
  rw [h2, hC, mul_comm, ← smul_eq_C_mul, MvPolynomial.coeff_C, ite_eq_left rfl]; rfl

/-- The defect of `L_m` and `L_n` is a multiple of the identity. -/
lemma ell_defect (m n : ℤ) : ∃ a : ℂ,
    ⁅ell m, ell n⁆ - ((m : ℂ) - n) • ell (m + n) = a • (1 : Module.End ℂ Fock) := by
  refine scalar_of_commute fun k => ?_
  rw [sub_lie, smul_lie, lie_lie, ell_osc, ell_osc, ell_osc, lie_smul, lie_smul, ell_osc, ell_osc,
    show m + (n + k) = m + n + k by ring, show n + (m + k) = m + n + k by ring]
  push_cast; module

/-- The linear map `L_n ↦ ½ ∑ :a_j a_{n-j}:`. -/
noncomputable def rhoF : Witt →ₗ[ℂ] Module.End ℂ Fock := wittBasis.constr ℂ ell

lemma rhoF_L (n : ℤ) : rhoF (L n) = ell n := constr_L _ _

lemma rhoF_projective : IsProjectiveAction rhoF := by
  intro x y
  refine witt_induction x (fun m => ?_) ⟨0, by simp⟩ (fun a b ha hb => ?_) (fun r a ha => ?_)
  · refine witt_induction y (fun n => ?_) ⟨0, by simp⟩ (fun a b ha hb => ?_) (fun r a ha => ?_)
    · rw [witt_bracket, map_smul, rhoF_L, rhoF_L, rhoF_L]
      exact ell_defect m n
    · obtain ⟨s, hs⟩ := ha
      obtain ⟨t, ht⟩ := hb
      refine ⟨s + t, ?_⟩
      rw [add_smul, ← hs, ← ht, map_add, lie_add, lie_add, map_add]; abel
    · obtain ⟨s, hs⟩ := ha
      refine ⟨r * s, ?_⟩
      rw [mul_smul, ← hs, map_smul, lie_smul, lie_smul, map_smul, smul_sub]
  · obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    refine ⟨s + t, ?_⟩
    rw [add_smul, ← hs, ← ht, map_add, add_lie, add_lie, map_add]; abel
  · obtain ⟨s, hs⟩ := ha
    refine ⟨r * s, ?_⟩
    rw [mul_smul, ← hs, map_smul, smul_lie, smul_lie, map_smul, smul_sub]

/-! ### The number `c` -/

lemma ell_one (n : ℤ) : ell n 1 = xxz (-n - 2) := by
  have h1 : ddz (n - 2) 1 = 0 := by
    obtain N | k := n - 2
    · change ((1 / 2 : ℂ) • ∑ q ∈ Finset.antidiagonal N, dz q.1 * dz q.2) 1 = 0
      rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
      intro q _
      rw [Module.End.mul_apply, dz_nat q.2, pderiv_one, smul_zero, map_zero]
    · rw [ddz_neg (Int.negSucc_lt_zero k)]; rfl
  rw [ell_apply, h1, Derivation.map_one_eq_zero, zero_add, zero_add, mul_one]

/-- The values at the polynomial `1`: `L_0 1 = 0`, `[L_1, L_{-1}] 1 = 0` and
`[L_2, L_{-2}] 1 = 1/2`. -/
lemma ell_vacuum : ell 0 1 = 0 ∧ ⁅ell 1, ell (-1)⁆ 1 = 0 ∧
    ⁅ell 2, ell (-2)⁆ 1 = (1 / 2 : ℂ) • (1 : Fock) := by
  have e : ∀ n : ℤ, -2 < n → ell n 1 = 0 := fun n hn => by rw [ell_one, xxz_neg (by omega)]
  have e2 : ell (-2) 1 = (1 / 2 : ℂ) • (X 0 * X 0 : Fock) := by
    rw [ell_one]
    change (1 / 2 : ℂ) • ∑ q ∈ Finset.antidiagonal 0, (X q.1 * X q.2 : Fock) = _
    simp
  refine ⟨e 0 (by norm_num), ?_, ?_⟩
  · rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, e 1 (by norm_num), e (-1) (by norm_num), map_zero, map_zero, sub_zero]
  · have h1 : ell 2 (X 0 * X 0) = 1 := by
      have h2 := ell_X 2 0 (X 0)
      have h3 := ell_X 2 0 1
      rw [mul_one, e 2 (by norm_num), mul_zero, sub_zero] at h3
      rw [h3, show (2 : ℤ) - (0 : ℕ) - 1 = ((0 : ℕ) : ℤ) + 1 by norm_num, osc_pos, osc_pos,
        pderiv_one, smul_zero, smul_zero, mul_zero, sub_zero, pderiv_X_self] at h2
      rw [h2]; simp
    rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, e 2 (by norm_num), map_zero, sub_zero, e2, map_smul, h1]

/-- A projective action of the Witt algebra that is not a representation up to scalars. There is a
projective action `ρ` on `ℂ[x₀, x₁, …]` for which the number `c` of `projective_action` is `1`: with
a linear form `f`, `L_n ↦ ρ(L_n) + f(L_n)`, `C ↦ 1` is a representation of `Vir 1`, the Virasoro
algebra with the bracket `(m - n) L_{m+n} + (1/12)(m³ - m) δ_{m+n,0} C`. For no linear form `f` is
`ρ + f` a representation of the Witt algebra. This example is not in the paper. -/
theorem oscillator : ∃ ρ : Witt →ₗ[ℂ] Module.End ℂ (MvPolynomial ℕ ℂ), IsProjectiveAction ρ ∧
    (∃ (f : Witt →ₗ[ℂ] ℂ) (π : Vir 1 →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial ℕ ℂ)),
      (∀ x, π (iota 1 x) = ρ x + f x • (1 : Module.End ℂ (MvPolynomial ℕ ℂ))) ∧ π (C 1) = 1) ∧
    ¬ ∃ (f : Witt →ₗ[ℂ] ℂ) (σ : Witt →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial ℕ ℂ)),
      ∀ x, σ x = ρ x + f x • (1 : Module.End ℂ (MvPolynomial ℕ ℂ)) := by
  obtain ⟨⟨c, f⟩, hq, hu⟩ := projective_defect rhoF_projective
  have hc : c = 1 := by
    have h : ∀ m n : ℤ, ⁅ell m, ell n⁆ 1 - ((m : ℂ) - n) • ell (m + n) 1 =
        (c * om (L m) (L n) + ((m : ℂ) - n) * f (L (m + n))) • (1 : Fock) := fun m n => by
      have h1 := LinearMap.congr_fun (hq (L m) (L n)) 1
      rw [witt_bracket, map_smul, map_smul, rhoF_L, rhoF_L, rhoF_L] at h1
      exact h1
    obtain ⟨v0, v1, v2⟩ := ell_vacuum
    have h1 := h 1 (-1)
    have h2 := h 2 (-2)
    rw [v1, add_neg_cancel, v0, smul_zero, sub_zero, eq_comm, smul_eq_zero, om_L] at h1
    rw [v2, add_neg_cancel, v0, smul_zero, sub_zero, om_L] at h2
    have h3 := smul_left_injective ℂ (one_ne_zero (α := Fock)) h2
    have h4 := h1.resolve_right one_ne_zero
    norm_num at h3 h4
    rw [h4] at h3
    linear_combination -2 * h3
  subst hc
  refine ⟨rhoF, rhoF_projective, ⟨f, ?_⟩, ?_⟩
  · obtain ⟨π, h1, h2⟩ := (extends_iff rhoF f 1 1).2 (by simpa using hq)
    exact ⟨π, h1, h2.trans (one_smul _ _)⟩
  · rintro ⟨g, σ, hσ⟩
    have h := hu (0, g) fun x y => by
      have h1 := σ.map_lie x y
      rw [hσ, hσ, hσ, add_lie, lie_add, lie_smul_one, smul_one_lie, add_zero, add_zero] at h1
      rw [← h1, add_sub_cancel_left, zero_mul, zero_add]
    exact zero_ne_one (congrArg Prod.fst h)

end ScalarResidue
