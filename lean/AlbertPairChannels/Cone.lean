/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 2.1 and the start of Section 5: the symmetric cone `Ω` of the Albert algebra, square roots,
the Jordan inverse, the exponential and the logarithm.

A function of one real variable is applied to an element by means of a diagonal form; the result
does not depend on the diagonal form, since on finitely many numbers the function is a polynomial
(`fc_of`). The operator exponentials are those of the algebra `J →L[ℝ] J`:
`P(exp_J x) = exp(2 L_x)` (`P_expJ`).
-/
import AlbertPairChannels.Frames
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

/-! ### Functions of an element -/

lemma L_map_eq (g : F4) (x : J) : L (g x) = g.1.toLinearMap * L x * (g⁻¹).1.toLinearMap :=
  LinearMap.ext fun y => by
    change g x * y = g (x * g⁻¹ y)
    rw [F4.map_mul, F4.apply_inv]

lemma P_map_eq (g : F4) (x : J) : P (g x) = g.1.toLinearMap * P x * (g⁻¹).1.toLinearMap :=
  LinearMap.ext fun y => by
    change P (g x) y = g (P x (g⁻¹ y))
    rw [← F4.P_map, F4.apply_inv]

/-- A polynomial of an operator that is carried by an automorphism. -/
lemma aeval_conj (g : F4) (A B : Module.End ℝ J) (h : ∀ y, B (g y) = g (A y))
    (p : Polynomial ℝ) (y : J) : Polynomial.aeval B p (g y) = g (Polynomial.aeval A p y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq,
      F4.map_add]
  | monomial n r =>
    have h1 : ∀ (n : ℕ) y, (B ^ n) (g y) = g ((A ^ n) y) := by
      intro n
      induction n with
      | zero => exact fun y => rfl
      | succ n ih =>
        intro y
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, h, ih]
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
      Module.End.mul_apply, h1, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      F4.map_smul]

/-- An operator that is diagonal in the entries of the matrix: the factor is `a k` on the diagonal
entry `k` and `b k` on the entry opposite to `k`. -/
def IsScale (A : Module.End ℝ J) (a b : Fin 3 → ℝ) : Prop :=
  ∀ y k, (A y).dg k = a k * y.dg k ∧ (A y).en k = b k • y.en k

lemma isScale_L (d : Fin 3 → ℝ) :
    IsScale (L (diag d)) d fun k => (d (k + 1) + d (k + 2)) / 2 := fun y k =>
  ⟨dg_diag_mul d y k, en_diag_mul d y k⟩

lemma isScale_P (d : Fin 3 → ℝ) :
    IsScale (P (diag d)) (fun k => d k ^ 2) fun k => d (k + 1) * d (k + 2) := fun y k =>
  ⟨dg_P_diag d y k, en_P_diag d y k⟩

lemma IsScale.ext {A B : Module.End ℝ J} {a b : Fin 3 → ℝ} (hA : IsScale A a b)
    (hB : IsScale B a b) : A = B := LinearMap.ext fun y => J.ext
  (fun k => (hA y k).1.trans (hB y k).1.symm) fun k => (hA y k).2.trans (hB y k).2.symm

lemma IsScale.mul {A B : Module.End ℝ J} {a b a' b' : Fin 3 → ℝ} (hA : IsScale A a b)
    (hB : IsScale B a' b') : IsScale (A * B) (a * a') (b * b') := fun y k => by
  rw [Module.End.mul_apply, (hA _ k).1, (hB _ k).1, (hA _ k).2, (hB _ k).2, smul_smul, ← mul_assoc]
  exact ⟨rfl, rfl⟩

lemma IsScale.smul {A : Module.End ℝ J} {a b : Fin 3 → ℝ} (hA : IsScale A a b) (r : ℝ) :
    IsScale (r • A) (r • a) (r • b) := fun y k => by
  rw [LinearMap.smul_apply, J.dg_smul, J.en_smul, (hA _ k).1, (hA _ k).2, smul_smul, ← mul_assoc]
  exact ⟨rfl, rfl⟩

lemma IsScale.aeval {A : Module.End ℝ J} {a b : Fin 3 → ℝ} (hA : IsScale A a b)
    (p : Polynomial ℝ) :
    IsScale (Polynomial.aeval A p) (fun k => p.eval (a k)) fun k => p.eval (b k) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro y k
    rw [map_add, LinearMap.add_apply, J.dg_add, J.en_add, (hp y k).1, (hq y k).1, (hp y k).2,
      (hq y k).2]
    simp only [Polynomial.eval_add, add_mul, add_smul, and_self]
  | monomial n r =>
    have h1 : ∀ n, IsScale (A ^ n) (fun k => a k ^ n) fun k => b k ^ n := fun n => by
      induction n with
      | zero => intro y k; simp
      | succ n ih =>
        intro y k
        have h2 := (ih.mul hA) y k
        rw [pow_succ, h2.1, h2.2]
        simp only [Pi.mul_apply, pow_succ, and_self]
    intro y k
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, J.dg_smul,
      J.en_smul, (h1 n y k).1, (h1 n y k).2]
    simp only [Polynomial.eval_monomial, smul_smul, ← mul_assoc, and_self]

lemma IsScale.apply_one {A : Module.End ℝ J} {a b : Fin 3 → ℝ} (hA : IsScale A a b) :
    A 1 = diag a := J.ext (fun k => by rw [(hA 1 k).1, dg_one, mul_one, dg_diag])
  fun k => by rw [(hA 1 k).2, en_one, smul_zero, en_diag]

/-- On a finite set every function is given by a polynomial. -/
lemma exists_interp (f : ℝ → ℝ) (s : Finset ℝ) :
    ∃ p : Polynomial ℝ, ∀ x ∈ s, p.eval x = f x :=
  ⟨Lagrange.interpolate s id f, fun _ hx =>
    Lagrange.eval_interpolate_at_node f (Function.injective_id.injOn) hx⟩

/-- The value `f(x)` of a real function `f` at an element `x`: in a diagonal form of `x` the
function is applied to the diagonal entries. -/
noncomputable def fc (f : ℝ → ℝ) (x : J) : J :=
  (exists_diag x).choose⁻¹ (diag (f ∘ (exists_diag x).choose_spec.choose))

/-- The value `f(x)` can be computed in every diagonal form of `x`. -/
theorem fc_of (f : ℝ → ℝ) {g : F4} {x : J} {d : Fin 3 → ℝ} (h : g x = diag d) :
    g (fc f x) = diag (f ∘ d) := by
  set g' := (exists_diag x).choose with hg'
  set d' := (exists_diag x).choose_spec.choose with hd'
  have h' : g' x = diag d' := (exists_diag x).choose_spec.choose_spec
  obtain ⟨p, hp⟩ := exists_interp f (univ.image d ∪ univ.image d')
  have h1 : ∀ i, p.eval (d i) = f (d i) := fun i => hp _ (by simp)
  have h2 : ∀ i, p.eval (d' i) = f (d' i) := fun i => hp _ (by simp)
  have key : ∀ (g : F4) (d : Fin 3 → ℝ), g x = diag d → (∀ i, p.eval (d i) = f (d i)) →
      g (Polynomial.aeval (L x) p 1) = diag (f ∘ d) := by
    intro g d h h1
    rw [← aeval_conj g (L x) (L (diag d)) (fun y => by
      rw [L_apply, L_apply, F4.map_mul, h]), F4.map_one, ((isScale_L d).aeval p).apply_one]
    congr 1
    funext i; exact h1 i
  have h3 : fc f x = Polynomial.aeval (L x) p 1 := by
    refine F4.injective g' ?_
    rw [key g' d' h' h2]
    exact F4.apply_inv _ _
  rw [h3, key g d h h1]

lemma fc_diag (f : ℝ → ℝ) (d : Fin 3 → ℝ) : fc f (diag d) = diag (f ∘ d) :=
  fc_of (g := 1) f rfl

lemma fc_map (f : ℝ → ℝ) (g : F4) (x : J) : fc f (g x) = g (fc f x) := by
  obtain ⟨h, d, hd⟩ := exists_diag x
  refine F4.injective (h * g⁻¹) ?_
  rw [fc_of (g := h * g⁻¹) f (show (h * g⁻¹) (g x) = diag d by
    rw [F4.mul_apply, F4.inv_apply, hd]), F4.mul_apply, F4.inv_apply, fc_of f hd]

/-! ### The symmetric cone -/

/-- The symmetric cone `Ω` of `J`: the elements with a positive definite operator `L_x`. It is the
set of the squares of the invertible elements (`mem_Om_iff_square`) and the interior of the set of
the squares (`Om_eq_interior`). -/
def Om : Set J := {x | ∀ y : J, y ≠ 0 → 0 < ⟪x * y, y⟫}

lemma mem_Om_map (g : F4) {x : J} : g x ∈ Om ↔ x ∈ Om := by
  have key : ∀ (g : F4) x, x ∈ Om → g x ∈ Om := fun g x hx y hy => by
    have h := hx (g⁻¹ y) fun h => hy (by rw [← F4.apply_inv g y, h, F4.map_zero])
    rwa [← F4.inner_map g, F4.map_mul, F4.apply_inv] at h
  exact ⟨fun h => by simpa using key g⁻¹ _ h, key g x⟩

/-- The trace form in the entries. -/
lemma inner_eq_sum (x y : J) :
    ⟪x, y⟫ = ∑ k, x.dg k * y.dg k + 2 * ∑ k, inn (x.en k) (y.en k) := by
  rw [inner_eq, tr_mul_eq]

theorem diag_mem_Om {d : Fin 3 → ℝ} : diag d ∈ Om ↔ ∀ i, 0 < d i := by
  constructor
  · intro h i
    have h1 := h (E i) (E_ne_zero i)
    rw [inner_eq_sum] at h1
    simpa [dg_diag_mul, dg_E, en_diag_mul, inn_zero_left] using h1
  · intro h y hy
    rw [inner_eq_sum]
    simp only [dg_diag_mul, en_diag_mul, inn_smul_left, inn_self]
    have h1 : ∀ k, 0 ≤ d k * y.dg k * y.dg k := fun k => by
      rw [mul_assoc]; exact mul_nonneg (h k).le (mul_self_nonneg _)
    have h2 : ∀ k, 0 ≤ (d (k + 1) + d (k + 2)) / 2 * Oct.normSq (y.en k) := fun k =>
      mul_nonneg (by linarith [h (k + 1), h (k + 2)]) (normSq_nonneg' _)
    have h3 := sum_nonneg fun k (_ : k ∈ univ) => h1 k
    have h4 := sum_nonneg fun k (_ : k ∈ univ) => h2 k
    rcases h3.lt_or_eq with h5 | h5
    · linarith
    rcases h4.lt_or_eq with h6 | h6
    · linarith
    exfalso
    refine hy (J.ext (fun k => ?_) fun k => ?_)
    · have := (sum_eq_zero_iff_of_nonneg fun k _ => h1 k).1 h5.symm k (mem_univ k)
      rw [mul_assoc] at this
      have := (mul_eq_zero.1 this).resolve_left (h k).ne'
      rw [mul_self_eq_zero.1 this, dg_zero]
    · have := (sum_eq_zero_iff_of_nonneg fun k _ => h2 k).1 h6.symm k (mem_univ k)
      have := (mul_eq_zero.1 this).resolve_left (by linarith [h (k + 1), h (k + 2)])
      rw [normSq_eq_zero' this, en_zero]

lemma mem_Om_of {g : F4} {x : J} {d : Fin 3 → ℝ} (h : g x = diag d) :
    x ∈ Om ↔ ∀ i, 0 < d i := by rw [← mem_Om_map g, h, diag_mem_Om]

lemma one_mem_Om : (1 : J) ∈ Om := by rw [← diag_one, diag_mem_Om]; simp

lemma add_mem_Om {x y : J} (hx : x ∈ Om) (hy : y ∈ Om) : x + y ∈ Om := fun z hz => by
  rw [add_mul, inner_add_left]; exact add_pos (hx z hz) (hy z hz)

lemma smul_mem_Om {x : J} (hx : x ∈ Om) {r : ℝ} (hr : 0 < r) : r • x ∈ Om := fun z hz => by
  rw [smul_mul_assoc, real_inner_smul_left]; exact mul_pos hr (hx z hz)

lemma sum_mem_Om {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → J}
    (h : ∀ i ∈ s, f i ∈ Om) : ∑ i ∈ s, f i ∈ Om := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => rw [sum_singleton]; exact h a (mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [sum_cons]
    exact add_mem_Om (h a (mem_cons_self a s)) (ih fun i hi => h i (mem_cons_of_mem hi))

/-- `Ω` consists of the squares of the invertible elements. -/
theorem mem_Om_iff_square {x : J} : x ∈ Om ↔ ∃ y, nrm y ≠ 0 ∧ x = y * y := by
  constructor
  · intro hx
    obtain ⟨g, d, hd⟩ := exists_diag x
    have hp := (mem_Om_of hd).1 hx
    refine ⟨g⁻¹ (diag fun i => √(d i)), ?_, F4.injective g ?_⟩
    · rw [F4.nrm_map, nrm_diag]
      exact prod_ne_zero_iff.2 fun i _ => (Real.sqrt_pos.2 (hp i)).ne'
    · rw [hd, F4.map_mul, F4.apply_inv, diag_mul_diag]
      congr 1
      funext i; exact (Real.mul_self_sqrt (hp i).le).symm
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨g, d, hd⟩ := exists_diag y
    rw [mem_Om_of (g := g) (d := d * d) (by rw [F4.map_mul, hd, diag_mul_diag])]
    rw [← F4.nrm_map g, hd, nrm_diag] at hy
    exact fun i => mul_self_pos.2 (prod_ne_zero_iff.1 hy i (mem_univ i))

lemma nrm_pos {x : J} (hx : x ∈ Om) : 0 < nrm x := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  rw [← F4.nrm_map g, hd, nrm_diag]
  exact prod_pos fun i _ => (mem_Om_of hd).1 hx i

lemma tr_pos {x : J} (hx : x ∈ Om) : 0 < tr x := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  rw [← F4.tr_map g, hd, tr_diag]
  exact sum_pos (fun i _ => (mem_Om_of hd).1 hx i) univ_nonempty

/-! ### Square roots and the inverse -/

/-- The square root `x^{1/2}` of a positive element. -/
noncomputable def sqrtJ : J → J := fc Real.sqrt

/-- The Jordan inverse `x⁻¹ = N(x)⁻¹ x#`. -/
noncomputable def invJ (x : J) : J := (nrm x)⁻¹ • sharp x

lemma sqrtJ_map (g : F4) (x : J) : sqrtJ (g x) = g (sqrtJ x) := fc_map _ g x

lemma invJ_map (g : F4) (x : J) : invJ (g x) = g (invJ x) := by
  rw [invJ, F4.nrm_map, F4.sharp_map, invJ, F4.map_smul]

lemma sqrtJ_mem {x : J} (hx : x ∈ Om) : sqrtJ x ∈ Om := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  exact (mem_Om_of (fc_of _ hd)).2 fun i => Real.sqrt_pos.2 ((mem_Om_of hd).1 hx i)

lemma sqrtJ_mul_self {x : J} (hx : x ∈ Om) : sqrtJ x * sqrtJ x = x := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  refine F4.injective g ?_
  rw [F4.map_mul, sqrtJ, fc_of _ hd, diag_mul_diag, hd]
  congr 1
  funext i; exact Real.mul_self_sqrt ((mem_Om_of hd).1 hx i).le

lemma sqrtJ_sq {x : J} (hx : x ∈ Om) : sqrtJ (x * x) = x := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  refine F4.injective g ?_
  rw [sqrtJ, fc_of (d := d * d) _ (by rw [F4.map_mul, hd, diag_mul_diag]), hd]
  congr 1
  funext i; exact Real.sqrt_mul_self ((mem_Om_of hd).1 hx i).le

/-- The square root in `Ω` is unique. -/
theorem sqrtJ_unique {x y : J} (hy : y ∈ Om) (h : y * y = x) : sqrtJ x = y := by
  rw [← h, sqrtJ_sq hy]

lemma invJ_diag {d : Fin 3 → ℝ} (h : ∀ i, d i ≠ 0) : invJ (diag d) = diag fun i => (d i)⁻¹ := by
  rw [invJ, sharp_diag, nrm_diag, Fin.prod_univ_three]
  refine J.ext (fun i => ?_) fun i => by simp
  rw [J.dg_smul, dg_diag, dg_diag]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases i
  · change (d 0 * d 1 * d 2)⁻¹ * (d 1 * d 2) = (d 0)⁻¹; field_simp
  · change (d 0 * d 1 * d 2)⁻¹ * (d 2 * d 0) = (d 1)⁻¹; field_simp
  · change (d 0 * d 1 * d 2)⁻¹ * (d 0 * d 1) = (d 2)⁻¹; field_simp

lemma invJ_of {g : F4} {x : J} {d : Fin 3 → ℝ} (h : g x = diag d) (hx : nrm x ≠ 0) :
    g (invJ x) = diag fun i => (d i)⁻¹ := by
  rw [← F4.nrm_map g, h, nrm_diag] at hx
  rw [← invJ_map, h, invJ_diag fun i => prod_ne_zero_iff.1 hx i (mem_univ i)]

lemma invJ_mem {x : J} (hx : x ∈ Om) : invJ x ∈ Om := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  exact (mem_Om_of (invJ_of hd (nrm_pos hx).ne')).2 fun i => inv_pos.2 ((mem_Om_of hd).1 hx i)

/-- `P(x⁻¹) P(x) = I` for an invertible element. -/
lemma P_invJ_mul {x : J} (hx : nrm x ≠ 0) : P (invJ x) * P x = 1 := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  have h0 : ∀ i, d i ≠ 0 := by
    rw [← F4.nrm_map g, hd, nrm_diag] at hx
    exact fun i => prod_ne_zero_iff.1 hx i (mem_univ i)
  refine LinearMap.ext fun y => F4.injective g ?_
  change g (P (invJ x) (P x y)) = g y
  rw [← F4.P_map, ← F4.P_map, invJ_of hd hx, hd]
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [dg_P_diag, dg_P_diag]
    have := h0 k
    field_simp
  · rw [en_P_diag, en_P_diag, smul_smul]
    have h1 := h0 (k + 1)
    have h2 := h0 (k + 2)
    rw [show (d (k + 1))⁻¹ * (d (k + 2))⁻¹ * (d (k + 1) * d (k + 2)) = 1 by field_simp, one_smul]

lemma P_mul_invJ {x : J} (hx : nrm x ≠ 0) : P x * P (invJ x) = 1 := by
  exact (mul_eq_one_comm (a := P (invJ x))).1 (P_invJ_mul hx)

lemma invJ_invJ {x : J} (hx : x ∈ Om) : invJ (invJ x) = x := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  refine F4.injective g ?_
  rw [invJ_of (invJ_of hd (nrm_pos hx).ne') (nrm_pos (invJ_mem hx)).ne', hd]
  congr 1
  funext i; exact inv_inv _

lemma sqrtJ_invJ {x : J} (hx : x ∈ Om) : sqrtJ (invJ x) = invJ (sqrtJ x) := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  refine F4.injective g ?_
  rw [sqrtJ, fc_of _ (invJ_of hd (nrm_pos hx).ne'),
    invJ_of (fc_of _ hd) (nrm_pos (sqrtJ_mem hx)).ne']
  congr 1
  funext i; exact Real.sqrt_inv _

lemma nrm_invJ {x : J} (hx : x ∈ Om) : nrm (invJ x) = (nrm x)⁻¹ := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  rw [← F4.nrm_map g, invJ_of hd (nrm_pos hx).ne', ← F4.nrm_map g x, hd, nrm_diag, nrm_diag,
    prod_inv_distrib]

/-- `P(x^{1/2})² = P(x)`. -/
lemma P_sqrtJ_mul {x : J} (hx : x ∈ Om) : P (sqrtJ x) * P (sqrtJ x) = P x := by
  have h := fundamental (sqrtJ x) 1
  rw [P_apply_one, sqrtJ_mul_self hx, P_one] at h
  exact h.symm

/-- `P(x^{1/2}) e = x`. -/
lemma P_sqrtJ_one {x : J} (hx : x ∈ Om) : P (sqrtJ x) 1 = x := by
  rw [P_apply_one, sqrtJ_mul_self hx]

/-- `P(x)` is positive definite for `x` in `Ω`. -/
lemma P_posDef {x : J} (hx : x ∈ Om) {y : J} (hy : y ≠ 0) : 0 < ⟪P x y, y⟫ := by
  have h1 : P x y = P (sqrtJ x) (P (sqrtJ x) y) := by rw [← P_sqrtJ_mul hx]; rfl
  rw [h1, inner_P, real_inner_self_eq_norm_sq]
  refine pow_pos (norm_pos_iff.2 fun h => hy ?_) 2
  have h2 := LinearMap.congr_fun (P_invJ_mul (nrm_pos (sqrtJ_mem hx)).ne') y
  rw [Module.End.mul_apply, h, map_zero] at h2
  exact h2.symm

/-- `P(x) Ω ⊆ Ω` for an invertible `x`. -/
theorem P_mem_Om {x y : J} (hx : nrm x ≠ 0) (hy : y ∈ Om) : P x y ∈ Om := by
  obtain ⟨g, d, hd⟩ := exists_diag (P x y)
  rw [mem_Om_of hd]
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (by rw [← zero_smul ℝ (1 : J), nrm_smul]; ring)
  -- `P(P(x) y) = P(x) P(y) P(x)` is positive definite
  have h1 : ∀ z, z ≠ 0 → 0 < ⟪P (diag d) z, z⟫ := fun z hz => by
    have h2 : g⁻¹ z ≠ 0 := fun h => hz (by rw [← F4.apply_inv g z, h, F4.map_zero])
    have h3 : P x (g⁻¹ z) ≠ 0 := fun h => h2 (by
      have h4 := LinearMap.congr_fun (P_invJ_mul hx) (g⁻¹ z)
      rw [Module.End.mul_apply, h, map_zero] at h4
      exact h4.symm)
    have h4 := P_posDef hy h3
    have h5 : P x (P y (P x (g⁻¹ z))) = P (P x y) (g⁻¹ z) := by rw [fundamental]; rfl
    rw [← inner_P, h5, ← F4.inner_map g, ← F4.P_map, F4.apply_inv, hd] at h4
    exact h4
  have h2 : ∀ k, 0 < d (k + 1) * d (k + 2) := fun k => by
    have h3 := h1 (cell k 1) fun h => by
      have := congrArg (fun x : J => x.en k) h
      simp only [en_cell_self, en_zero] at this
      have := congrArg Oct.normSq this
      simp [Oct.normSq] at this
    rw [inner_eq_sum] at h3
    simp only [dg_P_diag, en_P_diag, dg_cell, en_cell, mul_zero, sum_const_zero, zero_add,
      inn_smul_left, inn_self] at h3
    rw [sum_eq_single k (fun j _ hj => by simp [hj, Oct.normSq]) (by simp)] at h3
    simpa [Oct.normSq] using h3
  have h3 : 0 < d 0 + d 1 + d 2 := by
    rw [← Fin.sum_univ_three, ← tr_diag, ← hd, F4.tr_map, ← inner_one_right, inner_P, P_apply_one]
    have h4 := hy x hx0
    rw [inner_mul_right]; exact h4
  have h0 : 0 < d 1 * d 2 := h2 0
  have h1' : 0 < d 2 * d 0 := h2 1
  have h2' : 0 < d 0 * d 1 := h2 2
  have h4 : 0 < d 0 := by
    by_contra h
    nlinarith [not_lt.1 h]
  intro i
  fin_cases i
  · exact h4
  · exact pos_of_mul_pos_right h2' h4.le
  · exact pos_of_mul_pos_left h1' h4.le

end AlbertPairChannels
