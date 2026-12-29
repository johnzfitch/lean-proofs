/-
"Eiconal Algebras in Dimension Twenty-Six", preparation for Proposition 9.1: polynomials on `V` in
the coordinates of a basis, their derivatives in the direction of a vector and along a linear vector
field `x ↦ A x`, and their values along the curves `x + T y + T² z`.
-/
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.LinearCombination

namespace EiconalAlgebra

open Module (Basis)
open MvPolynomial (C X eval aeval mkDerivation homogeneousComponent)

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]

/-! ### Polynomials on `V` and vector fields -/

section Calculus

variable (b : Basis ι k V)

/-- The value at the vector `x` of a polynomial in the coordinates of the basis `b`. -/
noncomputable def ev (x : V) : MvPolynomial ι k →ₐ[k] k :=
  aeval fun i => b.repr x i

omit [Fintype ι] in
@[simp] lemma ev_X (x : V) (i : ι) : ev b x (X i) = b.repr x i :=
  MvPolynomial.aeval_X _ _

omit [Fintype ι] in
@[simp] lemma ev_C (x : V) (a : k) : ev b x (C a) = a := by
  rw [ev, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]

omit [Fintype ι] in
/-- A polynomial is determined by its values at the vectors of `V`. -/
lemma eq_of_ev [Finite ι] [Infinite k] {p q : MvPolynomial ι k}
    (h : ∀ x, ev b x p = ev b x q) : p = q := by
  refine MvPolynomial.funext fun x => ?_
  have h1 := h (b.equivFun.symm x)
  have h2 : (fun i => b.repr (b.equivFun.symm x) i) = x := b.equivFun.apply_symm_apply x
  simp only [ev, h2] at h1
  exact h1

/-- The derivative in the direction of the vector `v`. -/
noncomputable def dirDer (v : V) : Derivation k (MvPolynomial ι k) (MvPolynomial ι k) :=
  mkDerivation k fun i => C (b.repr v i)

/-- The derivative along the linear vector field `x ↦ A x`. A polynomial `p` is invariant under the
operator `A` if `lieDer b A p = 0`; see `ev_lieDer`. -/
noncomputable def lieDer (A : Module.End k V) :
    Derivation k (MvPolynomial ι k) (MvPolynomial ι k) :=
  mkDerivation k fun i => ∑ j, C (b.repr (A (b j)) i) * X j

omit [Fintype ι] in
@[simp] lemma dirDer_X (v : V) (i : ι) : dirDer b v (X i) = C (b.repr v i) :=
  MvPolynomial.mkDerivation_X _ _ _

@[simp] lemma lieDer_X (A : Module.End k V) (i : ι) :
    lieDer b A (X i) = ∑ j, C (b.repr (A (b j)) i) * X j := MvPolynomial.mkDerivation_X _ _ _

lemma repr_apply (A : Module.End k V) (x : V) (i : ι) :
    ∑ j, b.repr (A (b j)) i * b.repr x j = b.repr (A x) i := by
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The derivative along `x ↦ A x`, at the point `x`, is the derivative in the direction `A x`. -/
theorem ev_lieDer (A : Module.End k V) (x : V) (p : MvPolynomial ι k) :
    ev b x (lieDer b A p) = ev b x (dirDer b (A x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, lieDer_X, dirDer_X, map_sum,
      ev_X, ev_C, repr_apply]

/-- `[A, ∂_v] = -∂_{A v}`. -/
lemma lieDer_dirDer (A : Module.End k V) (v : V) (p : MvPolynomial ι k) :
    lieDer b A (dirDer b v p) = dirDer b v (lieDer b A p) - dirDer b (A v) p := by
  have h : ⁅lieDer b A, dirDer b v⁆ = -dirDer b (A v) := by
    refine MvPolynomial.derivation_ext fun i => ?_
    rw [Derivation.commutator_apply, dirDer_X, MvPolynomial.derivation_C, zero_sub, lieDer_X,
      map_sum, Derivation.neg_apply, dirDer_X, ← repr_apply, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [Derivation.leibniz, dirDer_X, MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul,
      ← C.map_mul]
  have h1 := congrArg (fun D : Derivation k (MvPolynomial ι k) (MvPolynomial ι k) => D p) h
  simp only [Derivation.commutator_apply, Derivation.neg_apply] at h1
  linear_combination h1

omit [Fintype ι] in
lemma dirDer_smul (a : k) (v : V) (p : MvPolynomial ι k) :
    dirDer b (a • v) p = a • dirDer b v p := by
  have h : dirDer b (a • v) = a • dirDer b v := by
    refine MvPolynomial.derivation_ext fun i => ?_
    rw [Derivation.smul_apply, dirDer_X, dirDer_X, map_smul, Finsupp.smul_apply, smul_eq_mul,
      C.map_mul, MvPolynomial.smul_eq_C_mul]
  rw [h, Derivation.smul_apply]

omit [Fintype ι] in
lemma dirDer_add (v w : V) (p : MvPolynomial ι k) :
    dirDer b (v + w) p = dirDer b v p + dirDer b w p := by
  have h : dirDer b (v + w) = dirDer b v + dirDer b w := by
    refine MvPolynomial.derivation_ext fun i => ?_
    rw [Derivation.add_apply, dirDer_X, dirDer_X, dirDer_X, map_add, Finsupp.add_apply, C.map_add]
  rw [h, Derivation.add_apply]

omit [Fintype ι] in
lemma dirDer_basis (i : ι) (p : MvPolynomial ι k) :
    dirDer b (b i) p = MvPolynomial.pderiv i p := by
  classical
  have h : dirDer b (b i) = MvPolynomial.pderiv i := by
    refine MvPolynomial.derivation_ext fun j => ?_
    rw [dirDer_X, b.repr_self, MvPolynomial.pderiv_X, Finsupp.single_apply, Pi.single_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), C.map_zero]
  rw [h]

omit [Fintype ι] in
/-- The derivative in the direction `x`, at the point `x`: Euler's identity. -/
lemma ev_dirDer_self [Finite ι] {p : MvPolynomial ι k} {d : ℕ} (hp : p.IsHomogeneous d)
    (x : V) : ev b x (dirDer b x p) = d * ev b x p := by
  classical
  cases nonempty_fintype ι
  have h1 : dirDer b x p = ∑ i, b.repr x i • MvPolynomial.pderiv i p := by
    have h2 : ∀ s : Finset ι, dirDer b (∑ i ∈ s, b.repr x i • b i) p =
        ∑ i ∈ s, b.repr x i • MvPolynomial.pderiv i p := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        have := dirDer_smul b 0 0 p
        rw [zero_smul, zero_smul] at this
        simpa using this
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, dirDer_add, dirDer_smul, ih, dirDer_basis]
    rw [← h2, b.sum_repr]
  have h3 := congrArg (ev b x) hp.sum_X_mul_pderiv
  rw [map_sum, map_nsmul, nsmul_eq_mul] at h3
  rw [h1, map_sum, ← h3]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_mul, ev_X, smul_eq_mul]

omit [Fintype ι] in
lemma ev_smul [Finite ι] {p : MvPolynomial ι k} {d : ℕ} (hp : p.IsHomogeneous d) (a : k) (x : V) :
    ev b (a • x) p = a ^ d * ev b x p := by
  cases nonempty_fintype ι
  have h1 : ∀ x, ev b x p = eval (fun i => b.repr x i) p := fun x => rfl
  rw [h1, h1, MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h2 : ∑ i, m i = d := by
    have h3 := hp (MvPolynomial.mem_support_iff.1 hm)
    rw [← h3, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have h4 : ∏ i ∈ m.support, a ^ m i = a ^ d := by
    rw [← h2, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, h4]
  ring

lemma lieDer_add [Infinite k] (A A' : Module.End k V) (p : MvPolynomial ι k) :
    lieDer b (A + A') p = lieDer b A p + lieDer b A' p := by
  refine eq_of_ev b fun x => ?_
  rw [map_add, ev_lieDer, ev_lieDer, ev_lieDer, LinearMap.add_apply, dirDer_add, map_add]

lemma lieDer_smul [Infinite k] (a : k) (A : Module.End k V) (p : MvPolynomial ι k) :
    lieDer b (a • A) p = a • lieDer b A p := by
  refine eq_of_ev b fun x => ?_
  rw [map_smul, ev_lieDer, ev_lieDer, LinearMap.smul_apply, dirDer_smul, map_smul]

/-! ### Polynomials along a curve -/

/-- The value of a polynomial along the curve `x + T y + T² z`. -/
noncomputable def curve (x y z : V) : MvPolynomial ι k →ₐ[k] Polynomial k :=
  aeval fun i => Polynomial.C (b.repr x i) + Polynomial.C (b.repr y i) * Polynomial.X +
    Polynomial.C (b.repr z i) * Polynomial.X ^ 2

omit [Fintype ι] in
lemma curve_eval (x y z : V) (r : k) (p : MvPolynomial ι k) :
    (curve b x y z p).eval r = ev b (x + r • y + r ^ 2 • z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [curve]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, ev_X, curve, MvPolynomial.aeval_X]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring

omit [Fintype ι] in
/-- The chain rule along the curve `x + T y + T² z`. -/
lemma curve_derivative (x y z : V) (r : k) (p : MvPolynomial ι k) :
    (Polynomial.derivative (curve b x y z p)).eval r =
      ev b (x + r • y + r ^ 2 • z) (dirDer b (y + (2 * r) • z) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [curve]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    have h1 : (Polynomial.derivative (curve b x y z (X i))).eval r =
        b.repr (y + (2 * r) • z) i := by
      rw [curve, MvPolynomial.aeval_X]
      simp
      ring
    rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, h1, curve_eval, curve_eval, Derivation.leibniz, dirDer_X,
      smul_eq_mul, smul_eq_mul, map_add (ev b _), map_mul (ev b _), map_mul (ev b _), ev_X, ev_C]
    ring

omit [Fintype ι] in
/-- A polynomial that vanishes on the line `x + T y`, except possibly at one point, vanishes on
the line. -/
lemma ev_line [Infinite k] {p : MvPolynomial ι k} {x y : V} (r₀ : k)
    (h : ∀ r, (r - r₀) * ev b (x + r • y) p = 0) (r : k) : ev b (x + r • y) p = 0 := by
  have h1 : (Polynomial.X - Polynomial.C r₀) * curve b x y 0 p = 0 := by
    refine Polynomial.funext fun s => ?_
    rw [Polynomial.eval_mul, curve_eval, smul_zero, add_zero]
    simpa using h s
  have h2 := (mul_eq_zero.1 h1).resolve_left (Polynomial.X_sub_C_ne_zero r₀)
  have h3 := curve_eval b x y 0 r p
  rw [h2, Polynomial.eval_zero, smul_zero, add_zero] at h3
  exact h3.symm

omit [Fintype ι] in
/-- If a polynomial vanishes on a line then so does its derivative along the line. -/
lemma ev_dirDer_line [Infinite k] {p : MvPolynomial ι k} {x y : V}
    (h : ∀ r : k, ev b (x + r • y) p = 0) : ev b x (dirDer b y p) = 0 := by
  have h1 : curve b x y 0 p = 0 := by
    refine Polynomial.funext fun s => ?_
    rw [curve_eval, smul_zero, add_zero, h, Polynomial.eval_zero]
  have h2 := curve_derivative b x y 0 0 p
  rw [h1, Polynomial.derivative_zero, Polynomial.eval_zero] at h2
  simpa using h2.symm

omit [Fintype ι] in
/-- A polynomial is zero if at the origin all its derivatives `∂_x ⋯ ∂_x p` are zero. -/
lemma eq_zero_of_iterate [Finite ι] [CharZero k] {p : MvPolynomial ι k}
    (h : ∀ x n, ev b 0 ((dirDer b x)^[n] p) = 0) : p = 0 := by
  refine eq_of_ev b fun x => ?_
  have h1 : ∀ q, Polynomial.derivative (curve b 0 x 0 q) = curve b 0 x 0 (dirDer b x q) := by
    refine fun q => Polynomial.funext fun r => ?_
    rw [curve_derivative, curve_eval, smul_zero, smul_zero, add_zero, add_zero]
  have h2 : ∀ n q, Polynomial.derivative^[n] (curve b 0 x 0 q) =
      curve b 0 x 0 ((dirDer b x)^[n] q) := by
    intro n
    induction n with
    | zero => exact fun q => rfl
    | succ n ih => intro q; rw [Function.iterate_succ_apply, h1, ih, ← Function.iterate_succ_apply]
  have h3 : curve b 0 x 0 p = 0 := by
    ext n
    have h4 := h x n
    have h5 := curve_eval b 0 x 0 0 ((dirDer b x)^[n] p)
    rw [← h2, zero_smul, smul_zero, add_zero, add_zero, h4, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul] at h5
    rw [Polynomial.coeff_zero]
    exact (mul_eq_zero.1 h5).resolve_left (Nat.cast_ne_zero.2 n.factorial_ne_zero)
  have h4 := curve_eval b 0 x 0 1 p
  rw [h3, Polynomial.eval_zero, zero_add, one_smul, smul_zero, add_zero] at h4
  rw [← h4, map_zero]

/-! ### Degrees -/

omit [Fintype ι] in
lemma sum_derivation_apply {κ : Type*} (s : Finset κ)
    (D : κ → Derivation k (MvPolynomial ι k) (MvPolynomial ι k)) (p : MvPolynomial ι k) :
    (∑ i ∈ s, D i) p = ∑ i ∈ s, D i p := by
  have h := LinearMap.congr_fun (Derivation.coe_sum_linearMap s D) p
  rwa [LinearMap.sum_apply] at h

/-- The derivative along a linear vector field does not change the degree. -/
lemma lieDer_isHomogeneous (A : Module.End k V)
    {p : MvPolynomial ι k} {d : ℕ} (hp : p.IsHomogeneous d) :
    (lieDer b A p).IsHomogeneous d := by
  classical
  have h : lieDer b A p = ∑ i, (∑ j, C (b.repr (A (b j)) i) * X j) * MvPolynomial.pderiv i p := by
    have h1 : lieDer b A = ∑ i, (∑ j, C (b.repr (A (b j)) i) * X j : MvPolynomial ι k) •
        MvPolynomial.pderiv i := by
      refine MvPolynomial.derivation_ext fun i => ?_
      rw [lieDer_X, sum_derivation_apply]
      simp only [Derivation.smul_apply, MvPolynomial.pderiv_X, smul_eq_mul]
      symm
      rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [Pi.single_eq_of_ne (Ne.symm hj), mul_zero]) (by simp), Pi.single_eq_same, mul_one]
    rw [h1, sum_derivation_apply]; rfl
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp, MvPolynomial.derivation_C]
    exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [h]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    have h2 : (∑ j, C (b.repr (A (b j)) i) * X j : MvPolynomial ι k).IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _
    have h3 := h2.mul (hp.pderiv (i := i))
    rwa [Nat.add_sub_cancel' hd] at h3

/-- The homogeneous components of an invariant polynomial are invariant. -/
lemma lieDer_component (A : Module.End k V) {p : MvPolynomial ι k}
    (h : lieDer b A p = 0) (d : ℕ) : lieDer b A (homogeneousComponent d p) = 0 := by
  have h1 : ∑ n ∈ Finset.range (p.totalDegree + 1),
      lieDer b A (homogeneousComponent n p) = 0 := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, h]
  by_cases hd : d ∈ Finset.range (p.totalDegree + 1)
  · have h2 := congrArg (homogeneousComponent d) h1
    rw [map_sum, map_zero, Finset.sum_eq_single d] at h2
    · rwa [MvPolynomial.homogeneousComponent_eq_self
        (lieDer_isHomogeneous b A (MvPolynomial.homogeneousComponent_isHomogeneous d p))] at h2
    · intro n _ hn
      rw [MvPolynomial.homogeneousComponent_of_mem (lieDer_isHomogeneous b A
        (MvPolynomial.homogeneousComponent_isHomogeneous n p)), ite_eq_right (Ne.symm hn)]
    · exact fun h => absurd hd h
  · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by simpa using hd), map_zero]

end Calculus

end EiconalAlgebra
