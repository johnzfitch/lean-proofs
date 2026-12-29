/-
"The Weight-Four Datum", Definition 3.1: the Heisenberg vertex algebra exists.

For a Euclidean space `E` with an orthonormal basis `(eᵢ)`, `i ∈ ι`, let `Fock ι` be the polynomial
algebra over `ℝ` in the variables `x_{i,k}`, `i ∈ ι`, `k = 0, 1, 2, …`. The variable `x_{i,k}`
stands for `hᵢ(-k-1) vac`. The modes are

`hᵢ(-k-1) = ` multiplication by `x_{i,k}`, `hᵢ(k+1) = (k+1) ∂/∂x_{i,k}`, `hᵢ(0) = 0`,

and `T` is the derivation with `T x_{i,k} = (k+1) x_{i,k+1}`. The theorem of `Reconstruction.lean`
makes `Fock ι` into a vertex algebra, which is a Heisenberg vertex algebra on `E` in the sense of
`IsHeisenberg` (`exists_heisenberg`). For the paper's `V` this gives the vertex algebra `𝒲` of
Definition 3.1 (`exists_carrier_heisenberg`).
-/
import WeightFourDatum.Reconstruction
import WeightFourDatum.Heisenberg
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Derivation.Lie

namespace WeightFourDatum

noncomputable section

open MvPolynomial
open Module (finrank)

/-- The Fock space, the polynomials in the variables `x_{i,k}`. -/
abbrev Fock (ι : Type*) : Type _ := MvPolynomial (ι × ℕ) ℝ

namespace Fock

variable {ι : Type*}

/-- The variable `x_{i,k}`. -/
def x (i : ι) (k : ℕ) : Fock ι := X (R := ℝ) (i, k)

/-- The derivative `∂/∂x_{i,k}`. -/
def pd (i : ι) (k : ℕ) : Derivation ℝ (Fock ι) (Fock ι) := pderiv (R := ℝ) (i, k)

/-- The operator `T`, the derivation with `T x_{i,k} = (k+1) x_{i,k+1}`. -/
def tr' : Derivation ℝ (Fock ι) (Fock ι) :=
  mkDerivation ℝ fun p : ι × ℕ => (((p.2 : ℝ) + 1) • x p.1 (p.2 + 1) : Fock ι)

lemma tr'_x (i : ι) (k : ℕ) : tr' (x i k) = ((k : ℝ) + 1) • x i (k + 1) :=
  mkDerivation_X ℝ (fun p : ι × ℕ => (((p.2 : ℝ) + 1) • x p.1 (p.2 + 1) : Fock ι)) (i, k)

lemma pd_x [DecidableEq ι] (i j : ι) (k l : ℕ) :
    pd i k (x j l) = if i = j ∧ k = l then 1 else 0 := by
  refine (pderiv_X (R := ℝ) (i, k) (j, l)).trans ?_
  rw [Pi.single_apply]
  congr 1
  simp only [Prod.mk.injEq, eq_comm]

/-- Two derivations that agree on the variables are equal. -/
lemma derivation_ext {D D' : Derivation ℝ (Fock ι) (Fock ι)}
    (h : ∀ i k, D (x i k) = D' (x i k)) : D = D' :=
  MvPolynomial.derivation_ext fun p => h p.1 p.2

lemma pd_comm (i j : ι) (k l : ℕ) (p : Fock ι) : pd i k (pd j l p) = pd j l (pd i k p) := by
  classical
  have h : ⁅pd i k, pd j l⁆ = 0 := derivation_ext fun a b => by
    rw [Derivation.commutator_apply, pd_x, pd_x]
    split <;> split <;> simp
  have h1 := congrArg (fun D : Derivation ℝ (Fock ι) (Fock ι) => D p) h
  rwa [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at h1

/-- `[T, ∂/∂x_{i,k}] = -k ∂/∂x_{i,k-1}`. -/
lemma tr'_pd (i : ι) (k : ℕ) (p : Fock ι) :
    tr' (pd i k p) - pd i k (tr' p) = -((k : ℝ) • pd i (k - 1) p) := by
  classical
  have h : ⁅tr', pd i k⁆ = -((k : ℝ) • pd i (k - 1)) := derivation_ext fun a b => by
    rw [Derivation.commutator_apply, pd_x, tr'_x, Derivation.map_smul, pd_x, Derivation.neg_apply,
      Derivation.smul_apply, pd_x]
    have h0 : tr' (if i = a ∧ k = b then (1 : Fock ι) else 0) = 0 := by split <;> simp
    rw [h0, zero_sub]
    congr 1
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ite_eq_right (fun h => absurd h.2 (by omega)), smul_zero, Nat.cast_zero, zero_smul]
    · by_cases hc : i = a ∧ k = b + 1
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega⟩, hc.2]; push_cast; rfl
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, by omega⟩), smul_zero, smul_zero]
  have h1 := congrArg (fun D : Derivation ℝ (Fock ι) (Fock ι) => D p) h
  rwa [Derivation.commutator_apply, Derivation.neg_apply, Derivation.smul_apply] at h1

/-- The modes `hᵢ(n)`. -/
def mode (i : ι) : ℤ → Module.End ℝ (Fock ι)
  | .negSucc k => LinearMap.mulLeft ℝ (x i k)
  | .ofNat 0 => 0
  | .ofNat (k + 1) => ((k : ℝ) + 1) • (pd i k).toLinearMap

lemma mode_neg (i : ι) (k : ℕ) (p : Fock ι) : mode i (-1 - k) p = x i k * p := by
  rw [show (-1 - (k : ℤ)) = Int.negSucc k by omega]; rfl

lemma mode_zero (i : ι) : mode i 0 = 0 := rfl

lemma mode_pos (i : ι) (k : ℕ) (p : Fock ι) :
    mode i ((k : ℤ) + 1) p = ((k : ℝ) + 1) • pd i k p := rfl

/-- The three cases for a mode. -/
lemma int_cases (n : ℤ) : (∃ k : ℕ, n = -1 - k) ∨ n = 0 ∨ ∃ k : ℕ, n = (k : ℤ) + 1 := by
  rcases lt_trichotomy n 0 with h | h | h
  · exact .inl ⟨(-1 - n).toNat, by omega⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨(n - 1).toNat, by omega⟩)

/-- `[hᵢ(m), hⱼ(n)] = m δᵢⱼ δ_{m+n,0}`. -/
lemma mode_comm [DecidableEq ι] (i j : ι) (m n : ℤ) (p : Fock ι) :
    mode i m (mode j n p) - mode j n (mode i m p) =
      if m + n = 0 ∧ i = j then (m : ℝ) • p else 0 := by
  obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := int_cases m <;>
    obtain ⟨l, rfl⟩ | rfl | ⟨l, rfl⟩ := int_cases n
  · rw [mode_neg, mode_neg, mode_neg, mode_neg, ite_eq_right (by omega)]; ring
  · rw [ite_eq_right (by omega)]; simp [mode_zero]
  · rw [mode_neg, mode_neg, mode_pos, mode_pos, Derivation.leibniz, pd_x, smul_eq_mul, smul_eq_mul,
      mul_smul_comm, smul_add]
    by_cases h : j = i ∧ l = k
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, h.1.symm⟩, h.2]
      push_cast
      rw [mul_one]
      module
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2.symm, by omega⟩)]
      simp
  · simp [mode_zero]
  · simp [mode_zero]
  · simp [mode_zero]
  · rw [mode_neg, mode_neg, mode_pos, mode_pos, Derivation.leibniz, pd_x, smul_eq_mul, smul_eq_mul,
      mul_smul_comm, smul_add]
    by_cases h : i = j ∧ k = l
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, h.1⟩]
      push_cast
      rw [mul_one]
      module
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2, by omega⟩)]
      simp
  · rw [ite_eq_right (by omega)]; simp [mode_zero]
  · rw [mode_pos, mode_pos, mode_pos, mode_pos, Derivation.map_smul, Derivation.map_smul,
      pd_comm, smul_comm, sub_self, ite_eq_right (by omega)]

/-- The modes are fields. -/
lemma isField_mode (i : ι) : Field.IsField (mode i) := fun p => by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k, N ≤ k → pd i k p = 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨0, fun k _ => pderiv_C⟩
    | add p q hp hq =>
      obtain ⟨N, hN⟩ := hp
      obtain ⟨M, hM⟩ := hq
      refine ⟨max N M, fun k hk => ?_⟩
      rw [map_add, hN k (le_trans (le_max_left N M) hk), hM k (le_trans (le_max_right N M) hk),
        add_zero]
    | mul_X p a hp =>
      obtain ⟨N, hN⟩ := hp
      refine ⟨max N (a.2 + 1), fun k hk => ?_⟩
      have h := Derivation.leibniz (pd i k) (p : Fock ι) (x a.1 a.2)
      rw [hN k (le_trans (le_max_left N _) hk), pd_x, ite_eq_right (by
        have := le_trans (le_max_right N (a.2 + 1)) hk; omega)] at h
      refine h.trans ?_
      simp
  refine ⟨(N : ℤ) + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  rw [mode_pos, hN k (by omega), smul_zero]

/-- The modes generate a vertex algebra. -/
theorem generating : Field.Generating (mode (ι := ι)) (1 : Fock ι) tr'.toLinearMap where
  isField := isField_mode
  isLocal i j := by
    classical
    refine ⟨2, fun m n => LinearMap.ext fun p => ?_⟩
    have h : ∀ m n, Field.dif (mode i) (mode j) 0 m n p =
        if m + n = 0 ∧ i = j then (m : ℝ) • p else 0 := fun m n => mode_comm i j m n p
    simp only [Field.dif, LinearMap.sub_apply] at h ⊢
    rw [h, h, h, LinearMap.zero_apply]
    by_cases h1 : m + n + 2 = 0 ∧ i = j
    · rw [ite_eq_left ⟨by omega, h1.2⟩, ite_eq_left ⟨by omega, h1.2⟩, ite_eq_left ⟨by omega, h1.2⟩]
      push_cast
      module
    · rw [ite_eq_right (fun h2 => h1 ⟨by omega, h2.2⟩),
        ite_eq_right (fun h2 => h1 ⟨by omega, h2.2⟩), ite_eq_right (fun h2 => h1 ⟨by omega, h2.2⟩)]
      simp
  creation i n hn := by
    rcases eq_or_ne n 0 with rfl | h0
    · rfl
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
      rw [mode_pos, Derivation.map_one_eq_zero, smul_zero]
  transl i n p := by
    change tr' (mode i n p) - mode i n (tr' p) = _
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := int_cases n
    · rw [show (-1 - (k : ℤ) - 1) = -1 - ((k + 1 : ℕ) : ℤ) by push_cast; ring, mode_neg, mode_neg,
        mode_neg, Derivation.leibniz, tr'_x, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, smul_eq_mul,
        mul_smul_comm, mul_comm p]
      push_cast
      module
    · simp [mode_zero]
    · rw [mode_pos, mode_pos, Derivation.map_smul, ← smul_sub, tr'_pd, add_sub_cancel_right,
        ← Int.cast_smul_eq_zsmul ℝ]
      rcases k with _ | k
      · simp [mode_zero]
      · rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl, mode_pos, Nat.add_sub_cancel]
        push_cast
        module
  transl_vac := Derivation.map_one_eq_zero _
  generates S h1 h2 := by
    refine Submodule.eq_top_iff'.2 fun p => ?_
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h : (C a : MvPolynomial (ι × ℕ) ℝ) = a • (1 : MvPolynomial (ι × ℕ) ℝ) := by
        rw [MvPolynomial.smul_eq_C_mul, mul_one]
      exact h ▸ S.smul_mem a h1
    | add p q hp hq => exact S.add_mem hp hq
    | mul_X p a hp =>
      have h := h2 a.1 (-1 - (a.2 : ℤ)) _ hp
      rw [mode_neg] at h
      exact (mul_comm _ _ : p * X a = X a * p) ▸ h

instance : VertexAlgebra (Fock ι) := Field.ofFields generating

lemma vac_eq : (VertexAlgebra.vac : Fock ι) = 1 := rfl

lemma prod_x (i : ι) (n : ℤ) (p : Fock ι) :
    VertexAlgebra.prod n (x i 0) p = mode i n p := by
  have h := Field.ofFields_prod (generating (ι := ι)) i n p
  rwa [show mode i (-1) (1 : Fock ι) = x i 0 from (mode_neg i 0 1).trans (mul_one _)] at h

variable [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The map `a ↦ h_a = ∑ᵢ ⟨eᵢ, a⟩ x_{i,0}`. -/
def heis (e : OrthonormalBasis ι ℝ E) : E →ₗ[ℝ] Fock ι := e.toBasis.constr ℝ fun i => x i 0

lemma heis_apply (e : OrthonormalBasis ι ℝ E) (a : E) :
    heis e a = ∑ i, (inner ℝ (e i) a : ℝ) • x i 0 := by
  rw [heis, Module.Basis.constr_apply_fintype]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Module.Basis.equivFun_apply, e.coe_toBasis_repr_apply, e.repr_apply_apply]

lemma heis_basis (e : OrthonormalBasis ι ℝ E) (i : ι) : heis e (e i) = x i 0 := by
  rw [heis, ← e.coe_toBasis, Module.Basis.constr_basis]

/-- The Fock space is a Heisenberg vertex algebra on `E`. -/
theorem isHeisenberg (e : OrthonormalBasis ι ℝ E) : IsHeisenberg (heis e) := by
  classical
  have h1 : ∀ (n : ℤ) a b, 0 ≤ n → VertexAlgebra.prod n (heis e a) (heis e b) =
      if n = 1 then (inner ℝ a b : ℝ) • (VertexAlgebra.vac : Fock ι) else 0 := fun n a b hn => by
    have h2 : ∀ i j, VertexAlgebra.prod n (x i 0) (x j 0) =
        if n = 1 then (if i = j then (1 : Fock ι) else 0) else 0 := fun i j => by
      have h3 := mode_comm i j n (-1) (1 : Fock ι)
      have h4 : mode j (-1) (1 : Fock ι) = x j 0 := (mode_neg j 0 1).trans (mul_one _)
      rw [generating.creation i n hn, map_zero, sub_zero, h4] at h3
      rw [prod_x, h3]
      by_cases hn1 : n = 1
      · subst hn1; by_cases hij : i = j <;> simp [hij]
      · rw [ite_eq_right (by omega), ite_eq_right hn1]
    rw [heis_apply e a, heis_apply e b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h2]
    by_cases hn1 : n = 1
    · simp only [hn1, ite_true, smul_ite, smul_zero]
      rw [← e.sum_inner_mul_inner a b, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj]) (by simp),
        ite_eq_left rfl, smul_smul, real_inner_comm a, mul_comm]
      rfl
    · simp [hn1]
  refine ⟨fun a b => ?_, fun a b => ?_, fun n a b hn => ?_, fun S hv hS => ?_, ?_⟩
  · rw [h1 1 a b zero_le_one, ite_eq_left rfl]
  · rw [h1 0 a b le_rfl, ite_eq_right (by decide)]
  · rw [h1 n a b (by omega), ite_eq_right (by omega)]
  · exact generating.generates S hv fun i n u hu => by
      have h := hS (e i) n u hu
      rwa [heis_basis, prod_x] at h
  · exact one_ne_zero (α := MvPolynomial (ι × ℕ) ℝ)

end Fock

/-- The Heisenberg vertex algebra on a Euclidean space of finite dimension exists. -/
theorem exists_heisenberg (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℝ U)
      (_ : VertexAlgebra U) (h : E →ₗ[ℝ] U), IsHeisenberg h :=
  ⟨Fock (Fin (finrank ℝ E)), inferInstance, inferInstance, inferInstance, _,
    Fock.isHeisenberg (stdOrthonormalBasis ℝ E)⟩

/-- Definition 3.1, the vertex algebra `𝒲`, with Proposition 3.1 (ii), (iii): there is a Heisenberg
vertex algebra on `V` with the trace form, of rank 26. Its vector `ω` has `ω_(3) ω = (26/2) vac`, so
the central charge is 26, and the cubic state `W_d` of the norm is not zero and is primary of weight
three. The last statements hold for every Heisenberg vertex algebra on `V` (`central_charge`,
`cubic_primary`). -/
theorem exists_carrier_heisenberg : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℝ U)
    (_ : VertexAlgebra U) (h : V →ₗ[ℝ] U), IsHeisenberg h ∧
      ∀ (ι : Type) [Fintype ι] (v : OrthonormalBasis ι ℝ V),
        VertexAlgebra.prod 3 (omega v h) (omega v h) = (26 / 2 : ℝ) • (VertexAlgebra.vac : U) ∧
        cubicState v h dV ≠ 0 ∧
        VertexAlgebra.prod 1 (omega v h) (cubicState v h dV) = (3 : ℝ) • cubicState v h dV ∧
        ∀ n : ℤ, 2 ≤ n → VertexAlgebra.prod n (omega v h) (cubicState v h dV) = 0 := by
  obtain ⟨U, _, _, _, h, H⟩ := exists_heisenberg V
  exact ⟨U, _, _, _, h, H, fun ι _ v => ⟨(central_charge H v).1, cubic_primary H v⟩⟩

end

end WeightFourDatum
