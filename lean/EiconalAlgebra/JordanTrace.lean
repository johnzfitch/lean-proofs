/-
"Eiconal Algebras in Dimension Twenty-Six", Proposition 10.14 (Converse to the defect identity), the
part of the proof about Jordan algebras: Steps 3 to 6, for any form with the trace identity (T).

Let `J` be a commutative Jordan algebra with unit, of finite dimension over a field `k` of
characteristic zero, with a nondegenerate symmetric form `T` such that `T(xy,z) = T(x,yz)` and
`T(1,1) = 3`, and suppose that

  `4 Tr(L_x L_y) + 2 Tr L_{xy} = (n+4) T(x,y) + 2 (T(x) Tr L_y + T(y) Tr L_x) - (n+2) T(x) T(y)`

with `T(x) = T(x,1)` and a natural number `n`. For the unitization `ke ⊕ V` with `dim V = n` this is
the contracted identity (26). The theorem is: over an algebraically closed field every `x` has three
eigenvalues `a, b, c` with `T(p(x)) = p(a) + p(b) + p(c)` for all polynomials `p`. In particular
`T(x²,x²) = ½ T(x,x)²` if `T(x) = 0`, and for the unitization this is (E).

The proof counts traces of idempotents. If `f` is idempotent, `2L² - L` and `4L - 4L²` are
projections for `L = L_f`, so their traces `d` and `D` are natural numbers. For a primitive
idempotent `d = 1`, and the trace identity becomes `(T(f) - 1) ((n+2) T(f) - (6 + 2D)) = 0`. Say
that `f` is of the second kind if the second factor vanishes. For orthogonal idempotents `f, g` the
number `4 Tr(L_f L_g)` is a natural number as well, and the trace identity makes it negative if both
are of the second kind. So of the orthogonal primitive idempotents with sum 1 at most one is of the
second kind; the others have `T = 1`, and `T(1) = 3` gives an integer for the last one too.
-/
import Mathlib.Algebra.Jordan.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Idempotents
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace EiconalAlgebra

open LinearMap (trace mulLeft)
open Module (finrank)
open Polynomial (aeval)

namespace JordanTrace

variable {k J : Type*} [Field k] [CharZero k] [NonAssocCommRing J] [Module k J]
  [IsScalarTower k J J] [SMulCommClass k J J] [IsCommJordan J]

variable (k) in
include k in
omit [IsScalarTower k J J] [SMulCommClass k J J] in
/-- The linearized Jordan identity. -/
lemma four (a b c d : J) : a * ((b * c) * d) + b * ((c * a) * d) + c * ((a * b) * d) =
    (b * c) * (a * d) + (c * a) * (b * d) + (a * b) * (c * d) := by
  have h := DFunLike.congr_fun (two_nsmul_lie_lmul_lmul_add_add_eq_zero a b c) d
  have h' : (2 : k) • (a * ((b * c) * d) - (b * c) * (a * d) + (b * ((c * a) * d) -
      (c * a) * (b * d)) + (c * ((a * b) * d) - (a * b) * (c * d))) = (2 : k) • (0 : J) := by
    rw [smul_zero, ofNat_smul_eq_nsmul k 2]
    exact h
  have h2 := smul_right_injective J (two_ne_zero (α := k)) h'
  rw [← sub_eq_zero, ← h2]; abel

omit [IsScalarTower k J J] in
/-- `L_{(ab)d} = L_{ad} L_b + L_{bd} L_a + L_{ab} L_d - L_a L_d L_b - L_b L_d L_a`. -/
lemma mulLeft_mul_mul (a b d : J) : mulLeft k ((a * b) * d) =
    mulLeft k (a * d) * mulLeft k b + mulLeft k (b * d) * mulLeft k a +
      mulLeft k (a * b) * mulLeft k d - mulLeft k a * mulLeft k d * mulLeft k b -
      mulLeft k b * mulLeft k d * mulLeft k a := by
  ext v
  have h := four k a b v d
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
    LinearMap.mulLeft_apply]
  rw [mul_comm v a, mul_comm v d, mul_comm v (a * b * d), mul_comm (b * v) (a * d),
    mul_comm (a * v) (b * d), mul_comm (b * v) d, mul_comm (a * v) d] at h
  linear_combination (norm := abel) h

omit [CharZero k] [IsScalarTower k J J] [IsCommJordan J] in
lemma commute_iff (a b : J) :
    Commute (mulLeft k a) (mulLeft k b) ↔ ∀ v, a * (b * v) = b * (a * v) :=
  ⟨fun h v => LinearMap.congr_fun h v, fun h => LinearMap.ext h⟩

variable (k) in
include k in
omit [IsScalarTower k J J] in
/-- An idempotent commutes with the elements of its Peirce space for the eigenvalue 1. -/
lemma commute_of_mul_eq {f y : J} (hf : f * f = f) (hy : f * y = y) :
    Commute (mulLeft k f) (mulLeft k y) := by
  rw [commute_iff]
  intro v
  have h := four k f f y v
  rw [hf, hy, mul_comm y f, hy] at h
  linear_combination (norm := abel) h

variable (k) in
include k in
omit [IsScalarTower k J J] in
/-- An idempotent commutes with the elements of its Peirce space for the eigenvalue 0. -/
lemma commute_of_mul_eq_zero {f y : J} (hf : f * f = f) (hy : f * y = 0) :
    Commute (mulLeft k f) (mulLeft k y) := by
  rw [commute_iff]
  intro v
  have h := four k f f y v
  rw [hf, hy, mul_comm y f, hy] at h
  simp only [zero_mul, mul_zero, zero_add] at h
  exact h.symm

variable (k) in
include k in
omit [IsScalarTower k J J] in
lemma commute_sq (y : J) : Commute (mulLeft k y) (mulLeft k (y * y)) := by
  rw [commute_iff]
  intro v
  have h := four k y y y v
  have h3 : (3 : k) • (y * (y * y * v)) = (3 : k) • (y * y * (y * v)) := by
    linear_combination (norm := module) h
  exact smul_right_injective J (by norm_num : (3 : k) ≠ 0) h3

variable (k) in
include k in
omit [IsScalarTower k J J] in
/-- The Peirce space for the eigenvalue 1 is closed under products. -/
lemma mul_mem_one {f y w : J} (hf : f * f = f) (hy : f * y = y) (hw : f * w = w) :
    f * (y * w) = y * w := by
  rw [(commute_iff _ _).1 (commute_of_mul_eq k hf hy), hw]

variable (k) in
include k in
omit [IsScalarTower k J J] in
/-- The Peirce spaces for the eigenvalues 1 and 0 annihilate each other. -/
lemma mul_eq_zero_of_mem {f y w : J} (hf : f * f = f) (hy : f * y = y) (hw : f * w = 0) :
    y * w = 0 := by
  have h1 := (commute_iff _ _).1 (commute_of_mul_eq k hf hy) w
  have h2 := (commute_iff _ _).1 (commute_of_mul_eq_zero k hf hw) y
  rw [hw, mul_zero] at h1
  rw [hy, mul_comm w y] at h2
  rw [← h2, h1]

/-! ### Polynomials in an element -/

omit [CharZero k] [IsScalarTower k J J] [SMulCommClass k J J] [IsCommJordan J] in
lemma commute_aeval {a b : Module.End k J} (h : Commute a b) (p : Polynomial k) :
    Commute a (aeval b p) :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute
    (Polynomial.aeval_mem_adjoin_singleton k b) h

/-- `p(y)`, computed in the Peirce space `{y | f y = y}` with unit `f`. -/
noncomputable def ev (f y : J) : Polynomial k →ₗ[k] J :=
  (LinearMap.applyₗ f) ∘ₗ (aeval (mulLeft k y)).toLinearMap

omit [CharZero k] [IsScalarTower k J J] [IsCommJordan J] in
lemma ev_apply (f y : J) (p : Polynomial k) : ev f y p = aeval (mulLeft k y) p f := rfl

omit [CharZero k] [IsScalarTower k J J] [IsCommJordan J] in
lemma ev_one (f y : J) : ev f y (1 : Polynomial k) = f := by simp [ev_apply]

omit [CharZero k] [IsScalarTower k J J] [IsCommJordan J] in
lemma ev_X_mul (f y : J) (p : Polynomial k) : ev f y (Polynomial.X * p) = y * ev f y p := by
  simp [ev_apply]

section Powers

variable {f y : J} (hf : f * f = f) (hy : f * y = y)

include hf hy

omit [IsScalarTower k J J] in
lemma ev_mem (p : Polynomial k) : f * ev f y p = ev f y p := by
  have h : Commute (mulLeft k f) (aeval (mulLeft k y) p) :=
    commute_aeval (commute_of_mul_eq k hf hy) p
  have h1 := LinearMap.congr_fun h f
  simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, hf] at h1
  exact h1

omit [IsScalarTower k J J] in
lemma commute_pow (n : ℕ) : Commute (mulLeft k (ev f y ((Polynomial.X : Polynomial k) ^ n)))
      (mulLeft k y) ∧
    Commute (mulLeft k (ev f y ((Polynomial.X : Polynomial k) ^ n))) (mulLeft k (y * y)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      rw [pow_zero, ev_one]
      exact ⟨commute_of_mul_eq k hf hy, commute_of_mul_eq k hf (mul_mem_one k hf hy hy)⟩
    | 1 =>
      rw [pow_one, ← mul_one Polynomial.X, ev_X_mul, ev_one, mul_comm y f, hy]
      exact ⟨Commute.refl _, commute_sq k y⟩
    | m + 2 =>
      obtain ⟨h1, h2⟩ := ih m (by omega)
      obtain ⟨h3, h4⟩ := ih (m + 1) (by omega)
      have e1 : ev f y ((Polynomial.X : Polynomial k) ^ (m + 1)) =
          ev f y ((Polynomial.X : Polynomial k) ^ m) * y := by
        rw [pow_succ', ev_X_mul, mul_comm]
      have e2 : ev f y ((Polynomial.X : Polynomial k) ^ (m + 2)) =
          (ev f y ((Polynomial.X : Polynomial k) ^ m) * y) * y := by
        rw [pow_succ', ev_X_mul, e1, mul_comm]
      rw [e2, mulLeft_mul_mul, ← e1]
      have hyy := commute_sq k y
      constructor
      · exact ((((h3.mul_left (Commute.refl _)).add_left (hyy.symm.mul_left h1)).add_left
          (h3.mul_left (Commute.refl _))).sub_left
          ((h1.mul_left (Commute.refl _)).mul_left (Commute.refl _))).sub_left
          (((Commute.refl _).mul_left (Commute.refl _)).mul_left h1)
      · exact ((((h4.mul_left hyy).add_left ((Commute.refl _).mul_left h2)).add_left
          (h4.mul_left hyy)).sub_left ((h2.mul_left hyy).mul_left hyy)).sub_left
          ((hyy.mul_left hyy).mul_left h2)

lemma commute_ev (p : Polynomial k) : Commute (mulLeft k (ev f y p)) (mulLeft k y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, show mulLeft k (ev f y p + ev f y q) =
      mulLeft k (ev f y p) + mulLeft k (ev f y q) from map_add (LinearMap.mul k J) _ _]
    exact hp.add_left hq
  | monomial n a =>
    rw [← Polynomial.smul_X_eq_monomial, map_smul, show mulLeft k (a • ev f y (Polynomial.X ^ n)) =
      a • mulLeft k (ev f y (Polynomial.X ^ n)) from map_smul (LinearMap.mul k J) _ _]
    exact ((commute_pow hf hy n).1).smul_left a

/-- `p(y) q(y) = (p q)(y)`: a Jordan algebra is power-associative. -/
lemma ev_mul (p q : Polynomial k) : ev f y p * ev f y q = ev f y (p * q) := by
  have h : Commute (mulLeft k (ev f y p)) (aeval (mulLeft k y) q) :=
    commute_aeval (commute_ev hf hy p) q
  have h1 := LinearMap.congr_fun h f
  simp only [Module.End.mul_apply, LinearMap.mulLeft_apply] at h1
  rw [ev_apply f y q, h1, mul_comm _ f, ev_mem hf hy, ev_apply, ev_apply, mul_comm p q, map_mul,
    Module.End.mul_apply]

end Powers

/-! ### Nilpotent elements -/

section Nilpotent

omit [CharZero k] [IsScalarTower k J J] [IsCommJordan J] in
lemma ev_one_X_pow (z : J) (n : ℕ) :
    ev 1 z ((Polynomial.X : Polynomial k) ^ n) = (mulLeft k z ^ n) 1 := by
  simp [ev_apply]

/-- If a power of `z` is zero, then `L_{z^m}` is nilpotent for all `m ≥ 1`. -/
lemma isNilpotent_mulLeft {z : J} {N : ℕ} (hN : ev 1 z ((Polynomial.X : Polynomial k) ^ N) = 0)
    (m : ℕ) (hm : 1 ≤ m) :
    IsNilpotent (mulLeft k (ev 1 z ((Polynomial.X : Polynomial k) ^ m))) := by
  have h1 : (1 : J) * 1 = 1 := one_mul 1
  have hz : (1 : J) * z = z := one_mul z
  have hzero : ∀ m, N ≤ m → ev 1 z ((Polynomial.X : Polynomial k) ^ m) = 0 := fun m h => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← ev_mul h1 hz, hN, zero_mul]
  induction hd : N - m using Nat.strong_induction_on generalizing m with
  | _ d ih =>
    by_cases h : N ≤ m
    · rw [hzero m h, show mulLeft k (0 : J) = 0 from map_zero (LinearMap.mul k J)]
      exact IsNilpotent.zero
    · set w := ev 1 z ((Polynomial.X : Polynomial k) ^ m) with hw
      have e2 : w * w = ev 1 z ((Polynomial.X : Polynomial k) ^ (2 * m)) := by
        rw [hw, ev_mul h1 hz, ← pow_add, two_mul]
      have e3 : (w * w) * w = ev 1 z ((Polynomial.X : Polynomial k) ^ (3 * m)) := by
        rw [e2, hw, ev_mul h1 hz, ← pow_add]; congr 2; ring
      have n2 := ih (N - 2 * m) (by omega) (2 * m) (by omega) rfl
      have n3 := ih (N - 3 * m) (by omega) (3 * m) (by omega) rfl
      rw [← e2] at n2
      rw [← e3] at n3
      have hc : Commute (mulLeft k w) (mulLeft k (w * w)) := commute_sq k w
      have h3 : mulLeft k ((w * w) * w) =
          (3 : k) • (mulLeft k (w * w) * mulLeft k w) - (2 : k) • mulLeft k w ^ 3 := by
        rw [mulLeft_mul_mul, pow_three, mul_assoc]; module
      have h4 : (2 : k) • mulLeft k w ^ 3 =
          (3 : k) • (mulLeft k (w * w) * mulLeft k w) - mulLeft k ((w * w) * w) := by
        rw [h3]; module
      have hc3 : Commute ((3 : k) • (mulLeft k (w * w) * mulLeft k w))
          (mulLeft k ((w * w) * w)) := by
        rw [h3]
        have c1 : Commute (mulLeft k (w * w) * mulLeft k w) (mulLeft k w) :=
          hc.symm.mul_left (Commute.refl _)
        exact ((((Commute.refl _).smul_right (3 : k)).sub_right
          ((c1.pow_right 3).smul_right (2 : k)))).smul_left (3 : k)
      have n4 : IsNilpotent ((2 : k) • mulLeft k w ^ 3) := by
        rw [h4]
        exact hc3.isNilpotent_sub ((hc.symm.isNilpotent_mul_right n2).smul (3 : k)) n3
      have n5 : IsNilpotent (mulLeft k w ^ 3) := by
        have := n4.smul (2⁻¹ : k)
        rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
      obtain ⟨r, hr⟩ := n5
      exact ⟨3 * r, by rw [pow_mul, hr]⟩

end Nilpotent

/-! ### The trace identity -/

/-- The hypotheses on the form `T` and on the traces of multiplications. The last condition is what
the contracted identity (26) says on the unitization, see `MetricAlgebra.Uni.traceData`. -/
structure TraceData (T : LinearMap.BilinForm k J) (n : ℕ) : Prop where
  symm : ∀ x y, T x y = T y x
  assoc : ∀ x y z, T (x * y) z = T x (y * z)
  nondeg : ∀ x, (∀ y, T x y = 0) → x = 0
  one : T 1 1 = 3
  tr : ∀ x y, 4 * trace k J (mulLeft k x * mulLeft k y) + 2 * trace k J (mulLeft k (x * y)) =
    (n + 4) * T x y + 2 * (T x 1 * trace k J (mulLeft k y) + T y 1 * trace k J (mulLeft k x)) -
      (n + 2) * (T x 1 * T y 1)

variable {T : LinearMap.BilinForm k J} {n : ℕ} (hT : TraceData T n)

omit [CharZero k] [IsScalarTower k J J] [IsCommJordan J] in
include hT in
lemma TraceData.mul_one_apply (x y : J) : T (x * y) 1 = T x y := by rw [hT.assoc, mul_one]

variable [FiniteDimensional k J]

omit [FiniteDimensional k J] in
include hT in
/-- A nilpotent element has trace zero. -/
lemma TraceData.nil {z : J} {N : ℕ} (hN : ev 1 z ((Polynomial.X : Polynomial k) ^ N) = 0) :
    T z 1 = 0 := by
  have h1 : (1 : J) * 1 = 1 := one_mul 1
  have hz : (1 : J) * z = z := one_mul z
  have hzero : ∀ m, N ≤ m → ev 1 z ((Polynomial.X : Polynomial k) ^ m) = 0 := fun m h => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← ev_mul h1 hz, hN, zero_mul]
  have key : ∀ m, 1 ≤ m → T (ev 1 z ((Polynomial.X : Polynomial k) ^ m)) 1 = 0 := by
    intro m hm
    induction hd : N - m using Nat.strong_induction_on generalizing m with
    | _ d ih =>
      by_cases h : N ≤ m
      · rw [hzero m h, map_zero, LinearMap.zero_apply]
      · have h2 := ih (N - 2 * m) (by omega) (2 * m) (by omega) rfl
        have n1 := isNilpotent_mulLeft hN m hm
        have n2 := isNilpotent_mulLeft hN (2 * m) (by omega)
        set w := ev 1 z ((Polynomial.X : Polynomial k) ^ m) with hw
        have e2 : ev 1 z ((Polynomial.X : Polynomial k) ^ (2 * m)) = w * w := by
          rw [hw, ev_mul h1 hz, ← pow_add, two_mul]
        rw [e2] at h2 n2
        have t1 := (LinearMap.isNilpotent_trace_of_isNilpotent n1).eq_zero
        have t2 := (LinearMap.isNilpotent_trace_of_isNilpotent n2).eq_zero
        have t3 := (LinearMap.isNilpotent_trace_of_isNilpotent
          ((Commute.refl _).isNilpotent_mul_right n1 :
            IsNilpotent (mulLeft k w * mulLeft k w))).eq_zero
        have h3 := hT.tr w w
        rw [t1, t2, t3, ← hT.mul_one_apply w w, h2] at h3
        have hn : (n : k) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
        have h4 : ((n : k) + 2) * (T w 1 * T w 1) = 0 := by linear_combination h3
        exact mul_self_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hn)
  have h := key 1 le_rfl
  rwa [pow_one, ← mul_one Polynomial.X, ev_X_mul, ev_one, mul_one] at h

/-! ### Idempotents -/

omit [CharZero k] [IsScalarTower k J J] [SMulCommClass k J J] [IsCommJordan J] in
variable (k) in
/-- An idempotent operator has a natural number as its trace. -/
lemma trace_idem {P : Module.End k J} (h : P * P = P) :
    trace k J P = (finrank k (LinearMap.range P) : k) :=
  (LinearMap.IsIdempotentElem.isProj_range P h).trace

omit [FiniteDimensional k J] [IsScalarTower k J J] in
variable (k) in
/-- The minimal equation of the multiplication by an idempotent: `2 L³ = 3 L² - L`. -/
lemma idem_cube {f : J} (hf : f * f = f) : mulLeft k f * mulLeft k f * mulLeft k f =
    (3 / 2 : k) • (mulLeft k f * mulLeft k f) - (1 / 2 : k) • mulLeft k f := by
  have h := mulLeft_mul_mul (k := k) f f f
  rw [hf, hf] at h
  linear_combination (norm := module) (1 / 2 : k) • h

omit [FiniteDimensional k J] [IsScalarTower k J J] in
variable (k) in
/-- `2 L² - L` is the projection onto the Peirce space for the eigenvalue 1. -/
lemma proj_one {f : J} (hf : f * f = f) :
    ((2 : k) • (mulLeft k f * mulLeft k f) - mulLeft k f) *
      ((2 : k) • (mulLeft k f * mulLeft k f) - mulLeft k f) =
      (2 : k) • (mulLeft k f * mulLeft k f) - mulLeft k f := by
  have h3 := idem_cube k hf
  set L := mulLeft k f
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h3]
  module

omit [FiniteDimensional k J] [IsScalarTower k J J] in
variable (k) in
/-- `4 L - 4 L²` is the projection onto the Peirce space for the eigenvalue ½. -/
lemma proj_half {f : J} (hf : f * f = f) :
    ((4 : k) • mulLeft k f - (4 : k) • (mulLeft k f * mulLeft k f)) *
      ((4 : k) • mulLeft k f - (4 : k) • (mulLeft k f * mulLeft k f)) =
      (4 : k) • mulLeft k f - (4 : k) • (mulLeft k f * mulLeft k f) := by
  have h3 := idem_cube k hf
  set L := mulLeft k f
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h3]
  module

omit [FiniteDimensional k J] [IsScalarTower k J J] in
lemma mem_range_proj_one {f : J} (hf : f * f = f) (y : J) :
    y ∈ LinearMap.range ((2 : k) • (mulLeft k f * mulLeft k f) - mulLeft k f) ↔ f * y = y := by
  constructor
  · rintro ⟨x, rfl⟩
    have h := LinearMap.congr_fun (idem_cube k hf) x
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply] at h ⊢
    rw [mul_sub, mul_smul_comm, h]
    module
  · intro h
    refine ⟨y, ?_⟩
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, h]
    module

omit [FiniteDimensional k J] in
variable (k) in
/-- For orthogonal idempotents `2 L_f² L_g = L_f L_g`. -/
lemma orth_sq {f g : J} (hf : f * f = f) (h : f * g = 0) :
    (2 : k) • (mulLeft k f * mulLeft k f * mulLeft k g) = mulLeft k f * mulLeft k g := by
  have hc : Commute (mulLeft k f) (mulLeft k g) := commute_of_mul_eq_zero k hf h
  have h0 : mulLeft k (0 : J) = 0 := map_zero (LinearMap.mul k J)
  have h1 := mulLeft_mul_mul (k := k) f f g
  rw [hf, h, h0, mul_assoc (mulLeft k f) (mulLeft k g), ← hc.eq, ← mul_assoc,
    zero_mul, zero_add] at h1
  linear_combination (norm := module) h1

/-- For orthogonal idempotents `4 Tr(L_f L_g)` is a natural number. -/
lemma trace_orth {f g : J} (hf : f * f = f) (hg : g * g = g) (h : f * g = 0) :
    ∃ m : ℕ, 4 * trace k J (mulLeft k f * mulLeft k g) = m := by
  have hc : mulLeft k f * mulLeft k g = mulLeft k g * mulLeft k f :=
    commute_of_mul_eq_zero k hf h
  have e1 := orth_sq k hf h
  have e2 := orth_sq k hg (by rw [mul_comm, h] : g * f = 0)
  have hP : ((4 : k) • (mulLeft k f * mulLeft k g)) * ((4 : k) • (mulLeft k f * mulLeft k g)) =
      (4 : k) • (mulLeft k f * mulLeft k g) := by
    set F := mulLeft k f
    set G := mulLeft k g
    have e3 : F * G * (F * G) = F * (F * G * G) := by rw [mul_assoc F G, ← mul_assoc G, ← hc]
    have e4 : (2 : k) • (F * G * G) = F * G := by
      have h1 : F * G * G = G * G * F := by rw [hc, mul_assoc, hc, mul_assoc]
      rw [h1, e2, hc]
    have e5 : (4 : k) • (F * G * (F * G)) = F * G := by
      rw [e3, show (4 : k) = 2 * 2 by norm_num, ← smul_smul, ← mul_smul_comm, e4, ← mul_assoc, e1]
    rw [smul_mul_smul_comm, ← smul_smul, e5]
  have h1 := trace_idem k hP
  rw [map_smul, smul_eq_mul] at h1
  exact ⟨_, h1⟩

/-! ### The spectral decomposition of an element -/

omit [CharZero k] [IsScalarTower k J J] [SMulCommClass k J J] [IsCommJordan J]
  [FiniteDimensional k J] in
/-- A polynomial that vanishes at the roots of `m` has a power divisible by `m`. -/
lemma dvd_pow_of_roots [IsAlgClosed k] {m p : Polynomial k} (hm : m.Monic)
    (h : ∀ a, m.IsRoot a → p.IsRoot a) : ∃ N, m ∣ p ^ N := by
  refine ⟨Multiset.card m.roots, ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits m).eq_prod_roots_of_monic hm]
  have h1 := Multiset.prod_dvd_prod_of_dvd (S := m.roots)
    (fun a => Polynomial.X - Polynomial.C a) (fun _ => p) fun a ha =>
      Polynomial.dvd_iff_isRoot.2 (h a (Polynomial.isRoot_of_mem_roots ha))
  rwa [Multiset.map_const', Multiset.prod_replicate] at h1

variable [IsAlgClosed k]

include hT in
/-- For `y` in the Peirce space `{y | f y = y}` of an idempotent `f` there are orthogonal
idempotents `e_i` with sum `f` and scalars `a_i` with `T(p(y)) = ∑ p(a_i) T(e_i)` for every
polynomial `p`. -/
lemma TraceData.spectral {f y : J} (hf : f * f = f) (hy : f * y = y) :
    ∃ (S : Finset k) (e : S → J), (∀ i, e i * e i = e i) ∧ (∀ i, f * e i = e i) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧ ∑ i, e i = f ∧
      ∀ p : Polynomial k, T (ev f y p) 1 = ∑ i : S, p.eval (i : k) * T (e i) 1 := by
  classical
  let m := minpoly k (mulLeft k y)
  have hm : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hm0 : aeval (mulLeft k y) m = 0 := minpoly.aeval _ _
  let S := m.roots.toFinset
  have hS : ∀ a, a ∈ S ↔ m.IsRoot a := fun a => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hm.ne_zero]
  let I : Ideal (Polynomial k) := Ideal.span {m}
  have hev : ∀ p, p ∈ I → ev f y p = 0 := fun p hp => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hp
    rw [ev_apply, map_mul, hm0, zero_mul, LinearMap.zero_apply]
  have hev' : ∀ p q, Ideal.Quotient.mk I p = Ideal.Quotient.mk I q → ev f y p = ev f y q :=
    fun p q h => by
      rw [← sub_eq_zero, ← map_sub]
      exact hev _ (Ideal.Quotient.eq.1 h)
  let ε : Polynomial k →+* (S → k) := RingHom.pi fun a => Polynomial.evalRingHom (a : k)
  have hε : ∀ p a, ε p a = p.eval (a : k) := fun _ _ => rfl
  have hI : ∀ p, p ∈ I → ε p = 0 := fun p hp => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hp
    funext a
    rw [hε, Polynomial.eval_mul, ((hS a).1 a.2 : m.eval (a : k) = 0), zero_mul, Pi.zero_apply]
  let π : Polynomial k ⧸ I →+* (S → k) := Ideal.Quotient.lift I ε hI
  have hπ : ∀ p, π (Ideal.Quotient.mk I p) = ε p := fun p => Ideal.Quotient.lift_mk _ _ _
  have hker : ∀ p, ε p = 0 → ∃ N, p ^ N ∈ I := fun p hp => by
    obtain ⟨N, hN⟩ := dvd_pow_of_roots hm (p := p) fun a ha =>
      (hε p ⟨a, (hS a).2 ha⟩).symm.trans (congrFun hp _)
    exact ⟨N, Ideal.mem_span_singleton.2 hN⟩
  have hnil : ∀ x ∈ RingHom.ker π, IsNilpotent x := fun x hx => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨N, hN⟩ := hker p ((hπ p).symm.trans hx)
    exact ⟨N, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 hN⟩
  have hsurj : ∀ a : S, (Pi.single a 1 : S → k) ∈ π.range := fun a => by
    refine ⟨Ideal.Quotient.mk I (Lagrange.basis Finset.univ (fun b : S => (b : k)) a), ?_⟩
    rw [hπ]
    funext b
    rw [hε]
    by_cases h : b = a
    · subst h
      rw [Pi.single_eq_same]
      exact Lagrange.eval_basis_self (fun x _ y _ h => Subtype.ext h) (Finset.mem_univ _)
    · rw [Pi.single_eq_of_ne h]
      exact Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ _)
  obtain ⟨e', he, he'⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker π hnil
    (CompleteOrthogonalIdempotents.single fun _ : S => k) hsurj
  choose q hq using fun a => Ideal.Quotient.mk_surjective (e' a)
  have hqε : ∀ a, ε (q a) = Pi.single a 1 := fun a => by
    rw [← hπ, hq]; exact congrFun he' a
  refine ⟨S, fun a => ev f y (q a), fun a => ?_, fun a => ev_mem hf hy _, fun a b hab => ?_, ?_,
    fun p => ?_⟩
  · rw [ev_mul hf hy]
    refine hev' _ _ ?_
    rw [map_mul, hq]; exact he.idem a
  · rw [ev_mul hf hy]
    refine hev _ (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    rw [map_mul, hq, hq]; exact he.ortho hab
  · refine (map_sum (ev f y) q Finset.univ).symm.trans ((hev' _ 1 ?_).trans (ev_one f y))
    rw [map_sum, map_one, ← he.complete]
    exact Finset.sum_congr rfl fun a _ => hq a
  · -- the difference `r` of `p` and its interpolation is nilpotent
    let r := p - ∑ a : S, Polynomial.C (p.eval (a : k)) * q a
    have hr : ε r = 0 := by
      funext b
      have h1 : ∀ a : S, (q a).eval (b : k) = if a = b then 1 else 0 := fun a => by
        rw [← hε, hqε, Pi.single_apply]
        exact if_congr eq_comm rfl rfl
      rw [hε, Pi.zero_apply, Polynomial.eval_sub, Polynomial.eval_finsetSum]
      simp [h1]
    obtain ⟨N, hN⟩ := hker r hr
    have hpow : ∀ n, ev f y (r ^ n) = (mulLeft k (ev f y r) ^ n) f := fun n => by
      induction n with
      | zero => rw [pow_zero, pow_zero, ev_one]; rfl
      | succ n ih =>
        rw [pow_succ' r, ← ev_mul hf hy, ih, pow_succ' (mulLeft k (ev f y r))]; rfl
    have h0 : T (ev f y r) 1 = 0 := by
      refine hT.nil (N := N + 1) ?_
      have h1 : (mulLeft k (ev f y r)) 1 = (mulLeft k (ev f y r)) f := by
        rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_one, mul_comm, ev_mem hf hy]
      rw [ev_one_X_pow, pow_succ, Module.End.mul_apply, h1, ← Module.End.mul_apply, ← pow_succ,
        pow_succ', Module.End.mul_apply, ← hpow, hev _ hN, map_zero]
    have h2 : ev f y p = ev f y r + ∑ a : S, p.eval (a : k) • ev f y (q a) := by
      simp only [← map_smul, ← map_sum, ← map_add, Polynomial.smul_eq_C_mul]
      congr 1
      exact (sub_add_cancel _ _).symm
    rw [h2, map_add, LinearMap.add_apply, h0, zero_add, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-! ### Primitive idempotents -/

/-- `f` is a primitive idempotent: nonzero, and the only idempotents `g` with `f g = g` are `0`
and `f`. -/
def Prim (f : J) : Prop := f * f = f ∧ f ≠ 0 ∧ ∀ g, g * g = g → f * g = g → g = 0 ∨ g = f

include hT in
/-- The Peirce space of a primitive idempotent `f` for the eigenvalue 1 is the line through `f`,
and `T(f) ≠ 0`. -/
lemma TraceData.prim_line {f : J} (hf : Prim f) :
    T f 1 ≠ 0 ∧ ∀ y, f * y = y → ∃ a : k, y = a • f := by
  obtain ⟨hff, hf0, hp⟩ := hf
  -- `T(p(y)) = p(a) T(f)`
  have h1 : ∀ y, f * y = y → ∃ a : k, ∀ p : Polynomial k, T (ev f y p) 1 = p.eval a * T f 1 := by
    intro y hy
    obtain ⟨S, e, e1, e2, e3, e4, e5⟩ := hT.spectral hff hy
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra h
      push Not at h
      exact hf0 (by rw [← e4]; exact Finset.sum_eq_zero fun i _ => h i)
    have hi' : e i = f := (hp _ (e1 i) (e2 i)).resolve_left hi
    refine ⟨i, fun p => ?_⟩
    rw [e5, Finset.sum_eq_single i, hi']
    · intro j _ hj
      have : e j = 0 := by
        have h := e3 i j (Ne.symm hj)
        rw [hi', e2] at h; exact h
      rw [this, map_zero, LinearMap.zero_apply, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∀ y, f * y = y → T f 1 * T y y = T y 1 * T y 1 ∧ (T f 1 = 0 → T y y = 0) := by
    intro y hy
    obtain ⟨a, ha⟩ := h1 y hy
    have e1 := ha Polynomial.X
    have e2 := ha (Polynomial.X * Polynomial.X)
    rw [← mul_one Polynomial.X, ev_X_mul, ev_one, mul_comm y f, hy] at e1
    rw [ev_X_mul, ← mul_one Polynomial.X, ev_X_mul, ev_one, mul_comm y f, hy, hT.mul_one_apply]
      at e2
    simp only [mul_one, Polynomial.eval_X, Polynomial.eval_mul] at e1 e2
    rw [e1, e2]
    exact ⟨by ring, fun h => by rw [h, mul_zero]⟩
  -- the projection onto the Peirce space
  let P : Module.End k J := (2 : k) • (mulLeft k f * mulLeft k f) - mulLeft k f
  have hP : ∀ w, f * P w = P w := fun w => (mem_range_proj_one (k := k) hff _).1 ⟨w, rfl⟩
  have hP1 : ∀ y w, f * y = y → T y w = T y (P w) := by
    intro y w hy
    have e : ∀ v, T y (f * v) = T y v := fun v => by rw [← hT.assoc, mul_comm y f, hy]
    change _ = T y ((2 : k) • (f * (f * w)) - f * w)
    rw [map_sub, map_smul, e, e, smul_eq_mul]; ring
  have h3 : ∀ y w, f * y = y → f * w = w → T f 1 * T y w = T y 1 * T w 1 ∧
      (T f 1 = 0 → T y w = 0) := by
    intro y w hy hw
    have a1 := h2 (y + w) (by rw [mul_add, hy, hw])
    have a2 := h2 y hy
    have a3 := h2 w hw
    simp only [map_add, LinearMap.add_apply, hT.symm w y] at a1
    constructor
    · linear_combination (1 / 2 : k) * (a1.1 - a2.1 - a3.1)
    · intro h
      linear_combination (1 / 2 : k) * (a1.2 h - a2.2 h - a3.2 h)
  have hc : T f 1 ≠ 0 := fun h => hf0 <| hT.nondeg f fun w => by
    rw [hP1 f w hff]; exact (h3 f _ hff (hP w)).2 h
  refine ⟨hc, fun y hy => ⟨T y 1 / T f 1, ?_⟩⟩
  rw [← sub_eq_zero]
  refine hT.nondeg _ fun w => ?_
  have a1 := (h3 y _ hy (hP w)).1
  have a2 := (h3 f _ hff (hP w)).1
  have a3 : T f (P w) = T (P w) 1 := mul_left_cancel₀ hc a2
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hP1 y w hy,
    hP1 f w hff, a3, sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hc, ← a1, mul_comm]

include hT in
/-- For a primitive idempotent `f` there is a natural number `D` with `Tr L_f = 1 + D/2`, and
`T(f) = 1` or `(n+2) T(f) = 6 + 2D`. -/
lemma TraceData.prim_cases {f : J} (hf : Prim f) :
    ∃ D : ℕ, trace k J (mulLeft k f) = 1 + D / 2 ∧
      (T f 1 = 1 ∨ ((n : k) + 2) * T f 1 = 6 + 2 * D) := by
  have hff := hf.1
  have hL := (hT.prim_line hf).2
  have h1 := trace_idem k (proj_one k hff)
  have h2 := trace_idem k (proj_half k hff)
  have hr : LinearMap.range ((2 : k) • (mulLeft k f * mulLeft k f) - mulLeft k f) =
      Submodule.span k {f} := by
    ext y
    rw [mem_range_proj_one hff, Submodule.mem_span_singleton]
    constructor
    · intro hy; obtain ⟨a, ha⟩ := hL y hy; exact ⟨a, ha.symm⟩
    · rintro ⟨a, rfl⟩; rw [mul_smul_comm, hff]
  rw [hr, finrank_span_singleton hf.2.1, map_sub, map_smul, smul_eq_mul, Nat.cast_one] at h1
  set D := finrank k (LinearMap.range ((4 : k) • mulLeft k f -
    (4 : k) • (mulLeft k f * mulLeft k f)))
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  have h3 := hT.tr f f
  rw [hff, ← hT.mul_one_apply f f, hff] at h3
  refine ⟨D, by linear_combination (1 / 2 : k) * h2 + h1, ?_⟩
  set c := T f 1
  set t := trace k J (mulLeft k f)
  have ht : t = 1 + D / 2 := by linear_combination (1 / 2 : k) * h2 + h1
  have h4 : (c - 1) * (((n : k) + 2) * c - (6 + 2 * D)) = 0 := by
    rw [ht] at h3 h1
    linear_combination h3 - 2 * h1
  rcases mul_eq_zero.1 h4 with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

/-- `f` is a primitive idempotent of the second kind, with `(n+2) T(f) = 6 + 2D`. -/
def Second (T : LinearMap.BilinForm k J) (n : ℕ) (f : J) : Prop :=
  f * f = f ∧ ∃ D : ℕ, trace k J (mulLeft k f) = 1 + D / 2 ∧ ((n : k) + 2) * T f 1 = 6 + 2 * D

omit [IsAlgClosed k] in
include hT in
/-- Two idempotents of the second kind are not orthogonal: `4 Tr(L_f L_g)` would be negative. -/
lemma TraceData.second_orth {f g : J} (hf : Second T n f) (hg : Second T n g)
    (h : f * g = 0) : False := by
  obtain ⟨hff, D, t1, c1⟩ := hf
  obtain ⟨hgg, D', t2, c2⟩ := hg
  obtain ⟨m, hm⟩ := trace_orth (k := k) hff hgg h
  have h1 := hT.tr f g
  rw [h, ← hT.mul_one_apply f g, h, map_zero, LinearMap.zero_apply,
    show mulLeft k (0 : J) = 0 from map_zero (LinearMap.mul k J), map_zero, hm, t1, t2] at h1
  have h2 : (((n + 2) * m + 12 + 2 * D + 2 * D' : ℕ) : k) = 0 := by
    push_cast
    linear_combination ((n : k) + 2) * h1 + (2 + D' - ((n : k) + 2) * T g 1) * c1 +
      (2 + D - 6 - 2 * D) * c2
  have h3 := Nat.cast_eq_zero.1 h2
  omega

include hT in
/-- The trace of an idempotent `f` is a natural number, or it differs by a natural number from the
trace of an idempotent `g` of the second kind with `f g = g`. -/
lemma TraceData.idem_cases {f : J} (hf : f * f = f) : (∃ N : ℕ, T f 1 = N) ∨
    ∃ g, Second T n g ∧ f * g = g ∧ ∃ N : ℕ, T f 1 = N + T g 1 := by
  let S : J → Submodule k J := fun f => LinearMap.ker (mulLeft k f - 1)
  have hS : ∀ f y, y ∈ S f ↔ f * y = y := fun f y => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  induction hd : finrank k (S f) using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    by_cases h0 : f = 0
    · exact Or.inl ⟨0, by rw [h0, map_zero, LinearMap.zero_apply, Nat.cast_zero]⟩
    by_cases hp : Prim f
    · obtain ⟨D, h1, h2 | h2⟩ := hT.prim_cases hp
      · exact Or.inl ⟨1, by rw [h2, Nat.cast_one]⟩
      · exact Or.inr ⟨f, ⟨hf, D, h1, h2⟩, hf, 0, by rw [Nat.cast_zero, zero_add]⟩
    · obtain ⟨g, hg, hfg, hg0, hgf⟩ : ∃ g, g * g = g ∧ f * g = g ∧ g ≠ 0 ∧ g ≠ f := by
        by_contra h
        push Not at h
        exact hp ⟨hf, h0, fun g h1 h2 => or_iff_not_imp_left.2 fun h3 => h g h1 h2 h3⟩
      -- `f = g + h`
      set h := f - g with hh
      have hgh : g * h = 0 := by rw [hh, mul_sub, hg, mul_comm, hfg, sub_self]
      have hhh : h * h = h := by
        rw [hh, sub_mul, mul_sub, mul_sub, hf, hg, hfg, mul_comm g f, hfg]; abel
      have hhg : h * g = 0 := by rw [mul_comm, hgh]
      have hfh : f * h = h := by rw [hh, mul_sub, hf, hfg]
      have hh0 : h ≠ 0 := fun e => hgf (sub_eq_zero.1 e).symm
      have hfe : f = g + h := by rw [hh]; abel
      have hlt : ∀ {a b : J}, a * a = a → b * b = b → a * b = 0 → b ≠ 0 → f = a + b →
          finrank k (S a) < finrank k (S f) := by
        intro a b ha hb hab hb0 hfab
        refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun y hy => ?_) fun e => ?_)
        · have hy' := (hS a y).1 hy
          rw [hS, hfab, add_mul, hy', mul_comm b, mul_eq_zero_of_mem k ha hy' hab, add_zero]
        · have h1 : b ∈ S f := by rw [hS, hfab, add_mul, hab, hb, zero_add]
          rw [← e, hS, hab] at h1
          exact hb0 h1.symm
      have hT2 : T f 1 = T g 1 + T h 1 := by rw [hfe, map_add, LinearMap.add_apply]
      have hmem : ∀ {a b v : J}, a * a = a → a * b = 0 → f = a + b → a * v = v → f * v = v := by
        intro a b v ha hab hfab hv
        rw [hfab, add_mul, hv, mul_comm b, mul_eq_zero_of_mem k ha hv hab, add_zero]
      have ig := ih _ (by rw [← hd]; exact hlt hg hhh hgh hh0 hfe) hg rfl
      have ie := ih _ (by rw [← hd]; exact hlt hhh hg hhg hg0 (by rw [hfe, add_comm])) hhh rfl
      rcases ig with ⟨N, hN⟩ | ⟨a, ha, hga, N, hN⟩ <;>
        rcases ie with ⟨M, hM⟩ | ⟨b, hb, hhb, M, hM⟩
      · exact Or.inl ⟨N + M, by rw [hT2, hN, hM, Nat.cast_add]⟩
      · exact Or.inr ⟨b, hb, hmem hhh hhg (by rw [hfe, add_comm]) hhb, N + M, by
          rw [hT2, hN, hM, Nat.cast_add]; ring⟩
      · exact Or.inr ⟨a, ha, hmem hg hgh hfe hga, N + M, by
          rw [hT2, hN, hM, Nat.cast_add]; ring⟩
      · refine (hT.second_orth ha hb ?_).elim
        have h1 : g * b = 0 := by
          rw [mul_comm]; exact mul_eq_zero_of_mem k hhh hhb hhg
        exact mul_eq_zero_of_mem k hg hga h1

include hT in
/-- The trace `T(f, 1)` of every idempotent `f` is a natural number. -/
lemma TraceData.idem_nat {f : J} (hf : f * f = f) : ∃ N : ℕ, T f 1 = N := by
  rcases hT.idem_cases hf with h | ⟨g, hg, hfg, N, hN⟩
  · exact h
  have hc : f * (1 - f) = 0 := by rw [mul_sub, hf, mul_one, sub_self]
  have hcc : (1 - f) * (1 - f) = 1 - f := by
    rw [sub_mul, one_mul, hc, sub_zero]
  have h1 : T (1 - f) 1 = 3 - T f 1 := by rw [map_sub, LinearMap.sub_apply, hT.one]
  rcases hT.idem_cases hcc with ⟨M, hM⟩ | ⟨g', hg', hfg', -, -⟩
  · obtain ⟨-, D, -, h2⟩ := hg
    rw [h1] at hM
    have h3 : (((n + 2) * 3 : ℕ) : k) = (((n + 2) * (N + M) + 6 + 2 * D : ℕ) : k) := by
      push_cast
      linear_combination h2 + ((n : k) + 2) * (hM + hN)
    have h4 := Nat.cast_injective h3
    have h5 : N + M < 3 := by
      by_contra h
      have : (n + 2) * 3 ≤ (n + 2) * (N + M) := Nat.mul_le_mul_left _ (not_lt.1 h)
      omega
    refine ⟨3 - M, ?_⟩
    rw [Nat.cast_sub (by omega)]
    linear_combination -hM
  · refine (hT.second_orth hg hg' ?_).elim
    have h2 : f * g' = 0 := by
      have h3 := mul_eq_zero_of_mem k hcc hfg' (by rw [mul_comm, hc] : (1 - f) * f = 0)
      rwa [mul_comm] at h3
    exact mul_eq_zero_of_mem k hf hfg h2

include hT in
/-- For every `x` in `J` there are scalars `a, b, c` with `T(p(x)) = p(a) + p(b) + p(c)` for all
polynomials `p`. -/
theorem TraceData.three_roots (x : J) :
    ∃ a b c : k, ∀ p : Polynomial k, T (ev 1 x p) 1 = p.eval a + p.eval b + p.eval c := by
  obtain ⟨S, e, e1, -, -, e4, e5⟩ := hT.spectral (one_mul 1) (one_mul x)
  choose N hN using fun i => hT.idem_nat (e1 i)
  let s : Multiset k := ∑ i, N i • {(i : k)}
  have hs : ∀ p : Polynomial k, (s.map p.eval).sum = T (ev 1 x p) 1 := fun p => by
    have h1 : (Multiset.mapAddMonoidHom p.eval) s = ∑ i, N i • {p.eval (i : k)} := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_nsmul]; rfl
    change ((Multiset.mapAddMonoidHom p.eval) s).sum = _
    rw [h1, e5, Multiset.sum_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Multiset.sum_nsmul, Multiset.sum_singleton, hN, nsmul_eq_mul, mul_comm]
  have h3 : Multiset.card s = 3 := by
    have h := hs 1
    simp only [Polynomial.eval_one, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
      mul_one, ev_one, hT.one] at h
    exact_mod_cast h
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.1 h3
  refine ⟨a, b, c, fun p => ?_⟩
  rw [← hs, habc]
  simp [add_assoc]

include hT in
/-- `T(x², x²) = ½ T(x, x)²` for the elements with `T(x) = 0`. -/
theorem TraceData.sq_sq {x : J} (hx : T x 1 = 0) : T (x * x) (x * x) = 2⁻¹ * T x x ^ 2 := by
  obtain ⟨a, b, c, h⟩ := hT.three_roots x
  have e1 := h Polynomial.X
  have e2 := h (Polynomial.X * Polynomial.X)
  have e4 := h (Polynomial.X * Polynomial.X * (Polynomial.X * Polynomial.X))
  have h1 : (1 : J) * 1 = 1 := one_mul 1
  have hx1 : (1 : J) * x = x := one_mul x
  have x1 : ev 1 x (Polynomial.X : Polynomial k) = x := by
    rw [← mul_one Polynomial.X, ev_X_mul, ev_one, mul_one]
  simp only [← ev_mul h1 hx1, x1] at e1 e2 e4
  rw [hx] at e1
  rw [hT.mul_one_apply] at e2 e4
  simp only [Polynomial.eval_X, Polynomial.eval_mul] at e1 e2 e4
  rw [e2, e4]
  have hc : c = -a - b := by linear_combination -e1
  rw [hc]; ring

end JordanTrace
end EiconalAlgebra
