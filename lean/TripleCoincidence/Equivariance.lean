/-
"The Triple Coincidence at c = 26", Section 8.6: the orthogonal group acts on the Fock space by
automorphisms of the products `u_(n) v` (`nprod_rot`), so the fixed points of any set of orthogonal
matrices form a vertex subalgebra (`fixed_isVertexSubalgebra`). The cubic state `W_d` is fixed by a
matrix that preserves `d` (`cubicState_mem_fixed`).
-/
import TripleCoincidence.Generation
import Mathlib.LinearAlgebra.UnitaryGroup

namespace TripleCoincidence

open MvPolynomial Matrix

variable {ι k : Type*} [Field k] [Fintype ι]

/-- The action of a matrix on the Fock space: `a^i_n ↦ ∑ⱼ g_{ji} a^j_n`. -/
noncomputable def rot (g : Matrix ι ι k) : Fock ι k →ₐ[k] Fock ι k :=
  aeval fun a => ∑ j, g j a.1 • X (j, a.2)

lemma rot_X (g : Matrix ι ι k) (a : ι × ℕ) : rot g (X a) = ∑ j, g j a.1 • X (j, a.2) :=
  aeval_X _ _

lemma pderiv_rot (g : Matrix ι ι k) (j : ι) (m : ℕ) (v : Fock ι k) :
    pderiv (j, m) (rot g v) = ∑ i, g j i • rot g (pderiv (i, m) v) := by
  classical
  induction v using MvPolynomial.induction_on with
  | C r =>
    rw [rot, algHom_C]
    simp
  | add p q hp hq =>
    simp only [_root_.map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p a hp =>
    rw [_root_.map_mul, Derivation.leibniz, hp, rot_X, _root_.map_sum]
    have h1 : ∑ l, pderiv (j, m) (g l a.1 • X (l, a.2) : Fock ι k) =
        ∑ i, g j i • rot g (pderiv (i, m) (X a)) := by
      have e1 : ∀ l, pderiv (j, m) (g l a.1 • X (l, a.2) : Fock ι k) =
          if l = j then (if a.2 = m then C (g j a.1) else 0) else 0 := fun l => by
        rw [Derivation.map_smul, pderiv_X_ite, ite_and, smul_ite, smul_ite, smul_zero,
          smul_eq_C_mul, mul_one]
        split_ifs with h
        · rw [h]
        · rfl
        · rfl
      have e2 : ∀ i, g j i • rot g (pderiv (i, m) (X a)) =
          if a.1 = i then (if a.2 = m then C (g j a.1) else 0) else 0 := fun i => by
        rw [show (X a : Fock ι k) = X (a.1, a.2) from rfl, pderiv_X_ite, ite_and]
        split_ifs with h h'
        · rw [_root_.map_one, smul_eq_C_mul, mul_one, h]
        · rw [_root_.map_zero, smul_zero]
        · rw [_root_.map_zero, smul_zero]
      simp only [e1, e2, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, _root_.map_add, smul_eq_mul, smul_eq_mul, _root_.map_mul,
      _root_.map_mul, rot_X, smul_add, mul_smul_comm, mul_smul_comm]

variable [DecidableEq ι]

/-- For an orthogonal matrix the derivatives transform like the variables. -/
lemma sum_pderiv_rot {g : Matrix ι ι k} (hg : gᵀ * g = 1) (i : ι) (m : ℕ) (v : Fock ι k) :
    ∑ j, g j i • pderiv (j, m) (rot g v) = rot g (pderiv (i, m) v) := by
  simp only [pderiv_rot, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h : ∀ i', ∑ j, g j i * g j i' = if i = i' then 1 else 0 := fun i' => by
    have := congrFun (congrFun hg i) i'
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  simp [h]

/-- An orthogonal matrix acts by an automorphism of the state-field map. -/
theorem coeff_Y_rot {g : Matrix ι ι k} (hg : gᵀ * g = 1) (f : Fock ι k) :
    ∀ (v : Fock ι k) (N : ℤ), (Y (rot g f) (rot g v)).coeff N = rot g ((Y f v).coeff N) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    intro v N
    rw [show (C r : Fock ι k) = r • 1 by rw [smul_eq_C_mul, mul_one], _root_.map_smul,
      _root_.map_one, _root_.map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      HahnSeries.coeff_smul, HahnSeries.coeff_smul, _root_.map_smul, Y_one, Y_one,
      HahnSeries.C_apply, HahnSeries.C_apply]
    congr 1
    by_cases h : N = 0
    · rw [h, HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    · rw [HahnSeries.coeff_single_of_ne h, HahnSeries.coeff_single_of_ne h, _root_.map_zero]
  | add p q hp hq =>
    intro v N
    simp only [_root_.map_add, LinearMap.add_apply, HahnSeries.coeff_add, hp, hq]
  | mul_X f a hf =>
    intro v N
    obtain ⟨M, hM⟩ := exists_bound v
    have hM' : ∀ i m, M ≤ m → pderiv (i, m) (rot g v) = 0 := fun i m hm => by
      rw [pderiv_rot]
      exact Finset.sum_eq_zero fun j _ => by rw [hM j m hm, _root_.map_zero, smul_zero]
    obtain ⟨K, hK⟩ := exists_coeff_bound (Y f v) N
    have hK' : ∀ j : ℕ, K ≤ j → (Y (rot g f) (rot g v)).coeff (N - j) = 0 := fun j hj => by
      rw [hf, hK j hj, _root_.map_zero]
    rw [mul_comm f, _root_.map_mul, rot_X, Finset.sum_mul, _root_.map_sum, LinearMap.sum_apply,
      HahnSeries.coeff_sum, coeff_Y_X_mul a f (hM a.1) N hK]
    have e : ∀ j, (Y (g j a.1 • X (j, a.2) * rot g f) (rot g v)).coeff N =
        g j a.1 • ((∑ l ∈ Finset.range K, ((l + a.2).choose a.2 : Fock ι k) * X (j, l + a.2) *
          rot g ((Y f v).coeff (N - l))) +
        ∑ m ∈ Finset.range M, cof k a.2 m •
          (Y (rot g f) (pderiv (j, m) (rot g v))).coeff (N + a.2 + m + 2)) := fun j => by
      rw [smul_mul_assoc, _root_.map_smul, LinearMap.smul_apply, HahnSeries.coeff_smul,
        coeff_Y_X_mul (j, a.2) _ (hM' j) N hK']
      simp only [hf]
    simp only [e, smul_add, Finset.sum_add_distrib, _root_.map_add, _root_.map_sum,
      _root_.map_mul, _root_.map_smul, _root_.map_natCast, Finset.smul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [rot_X, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, smul_mul_assoc]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← hf, ← sum_pderiv_rot hg, _root_.map_sum, HahnSeries.coeff_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.map_smul, HahnSeries.coeff_smul, smul_comm]

theorem nprod_rot {g : Matrix ι ι k} (hg : gᵀ * g = 1) (n : ℤ) (u v : Fock ι k) :
    nprod n (rot g u) (rot g v) = rot g (nprod n u v) := coeff_Y_rot hg u v _

/-- The fixed points of a set of matrices in the Fock space. -/
def fixedBy (S : Set (Matrix ι ι k)) : Submodule k (Fock ι k) where
  carrier := {v | ∀ g ∈ S, rot g v = v}
  add_mem' hu hv g hg := by rw [_root_.map_add, hu g hg, hv g hg]
  zero_mem' _ _ := _root_.map_zero _
  smul_mem' r v hv g hg := by rw [_root_.map_smul, hv g hg]

omit [DecidableEq ι] in
lemma mem_fixedBy {S : Set (Matrix ι ι k)} {v : Fock ι k} :
    v ∈ fixedBy S ↔ ∀ g ∈ S, rot g v = v := Iff.rfl

/-- The fixed points of a set of orthogonal matrices form a vertex subalgebra. -/
theorem fixed_isVertexSubalgebra {S : Set (Matrix ι ι k)} (hS : ∀ g ∈ S, gᵀ * g = 1) :
    IsVertexSubalgebra (fixedBy S) where
  vacuum g _ := _root_.map_one _
  nprod_mem u hu v hv n g hg := by rw [← nprod_rot (hS g hg), hu g hg, hv g hg]

/-- The orthogonal matrices that preserve the cubic form with the coefficients `d`. -/
def stab (d : ι → ι → ι → k) : Set (Matrix ι ι k) :=
  {g | gᵀ * g = 1 ∧ ∀ i j l, ∑ a, ∑ b, ∑ c, g i a * g j b * g l c * d a b c = d i j l}

lemma sum_reorder {ι E : Type*} [Fintype ι] [AddCommMonoid E] (F : ι → ι → ι → ι → ι → ι → E) :
    ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ l, F a b c i j l = ∑ i, ∑ j, ∑ l, ∑ a, ∑ b, ∑ c, F a b c i j l := by
  have h1 := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (p q : ι × ι × ι) => F p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2)
  simpa only [Fintype.sum_prod_type] using h1

/-- The cubic state is fixed by the matrices that preserve `d`. -/
theorem cubicState_mem_fixed (d : ι → ι → ι → k) : cubicState d ∈ fixedBy (stab d) := by
  intro g hg
  have e : ∀ a b c, rot g ((6⁻¹ * d a b c) • (X (a, 0) * (X (b, 0) * X (c, 0)))) =
      ∑ i, ∑ j, ∑ l, (6⁻¹ * (g i a * g j b * g l c * d a b c)) •
        (X (i, 0) * (X (j, 0) * X (l, 0)) : Fock ι k) := fun a b c => by
    rw [_root_.map_smul, _root_.map_mul, _root_.map_mul, rot_X, rot_X, rot_X, Finset.sum_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul,
      smul_smul, smul_smul]
    congr 1
    ring
  rw [cubicState]
  simp only [_root_.map_sum, e]
  rw [sum_reorder]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp only [← Finset.sum_smul, ← Finset.mul_sum]
  rw [hg.2 i j l]

end TripleCoincidence
