/-
"The Triple Coincidence at c = 26", Section 6: the Peirce decomposition at an idempotent, the
multiplication rules of a frame, and the triple products of two elements of `V_{1/2}(p)` and `p`.

The Peirce rules and the formula for these triple products are proved for every commutative Jordan
algebra over a field with `2 ≠ 0`, from the linearized Jordan identity. The Albert algebra is an
instance; its dimensions and frames are in `Frame.lean`.
-/
import Mathlib.Algebra.Jordan.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

namespace TripleCoincidence

variable {k A : Type*} [Field k] [NonUnitalNonAssocCommRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

/-- The Jordan triple product `{x, y, z} = (x ∘ y) ∘ z + x ∘ (y ∘ z) - y ∘ (x ∘ z)`. -/
def triple (x y z : A) : A := x * y * z + x * (y * z) - y * (x * z)

variable (k) in
/-- The Peirce space `V_a(p) = {x : p ∘ x = a x}`. -/
def peirceSpace (p : A) (a : k) : Submodule k A where
  carrier := {x | p * x = a • x}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [mul_add, hx, hy, smul_add]
  zero_mem' := by simp
  smul_mem' r x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [mul_smul_comm, hx, smul_comm]

omit [IsScalarTower k A A] in
lemma mem_peirceSpace {p x : A} {a : k} : x ∈ peirceSpace k p a ↔ p * x = a • x := Iff.rfl

variable [IsCommJordan A]

omit [IsScalarTower k A A] [SMulCommClass k A A] in
include k in
/-- The linearized Jordan identity, applied to an element. -/
lemma jordan_lin (h2 : (2 : k) ≠ 0) (a b c x : A) :
    a * (b * c * x) - b * c * (a * x) + (b * (c * a * x) - c * a * (b * x)) +
      (c * (a * b * x) - a * b * (c * x)) = 0 := by
  have h := congrArg (fun f : AddMonoid.End A => f x)
    (two_nsmul_lie_lmul_lmul_add_add_eq_zero a b c)
  have h3 : (2 : k) • (a * (b * c * x) - b * c * (a * x) + (b * (c * a * x) - c * a * (b * x)) +
      (c * (a * b * x) - a * b * (c * x))) = 0 := by
    rw [two_smul, ← two_nsmul]; exact h
  exact (smul_eq_zero.1 h3).resolve_left h2

omit [IsScalarTower k A A] [SMulCommClass k A A] in
/-- `2 L_p³ - 3 L_p² + L_p = 0` for an idempotent `p`. -/
lemma idem_cubic (h2 : (2 : k) ≠ 0) {p : A} (hp : p * p = p) (x : A) :
    (2 : k) • (p * (p * (p * x))) - (3 : k) • (p * (p * x)) + p * x = 0 := by
  have h := jordan_lin h2 x p p p
  simp only [hp, mul_comm _ p] at h
  linear_combination (norm := module) h

omit [IsScalarTower k A A] in
/-- **Section 6.4**, equation (6): the Peirce decomposition `A = V₁(p) ⊕ V_{1/2}(p) ⊕ V₀(p)`. Every
`x` is the sum of its three components. -/
theorem peirce_decomposition (h2 : (2 : k) ≠ 0) {p : A} (hp : p * p = p) (x : A) :
    (2 : k) • (p * (p * x)) - p * x ∈ peirceSpace k p 1 ∧
      (4 : k) • (p * x - p * (p * x)) ∈ peirceSpace k p (2⁻¹) ∧
      x - (3 : k) • (p * x) + (2 : k) • (p * (p * x)) ∈ peirceSpace k p 0 ∧
      x = ((2 : k) • (p * (p * x)) - p * x) + (4 : k) • (p * x - p * (p * x)) +
        (x - (3 : k) • (p * x) + (2 : k) • (p * (p * x))) := by
  have h := idem_cubic h2 hp x
  refine ⟨?_, ?_, ?_, by module⟩
  · rw [mem_peirceSpace, mul_sub, mul_smul_comm]
    linear_combination (norm := module) h
  · rw [mem_peirceSpace, mul_smul_comm, mul_sub, smul_smul]
    have h4 : (2 : k)⁻¹ * 4 = 2 := by
      rw [show (4 : k) = 2 * 2 by norm_num, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    rw [h4]
    linear_combination (norm := module) (-2 : k) • h
  · rw [mem_peirceSpace, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, zero_smul]
    linear_combination (norm := module) h

omit [IsScalarTower k A A] [IsCommJordan A] in
/-- The three Peirce spaces are independent. -/
theorem peirce_unique (h2 : (2 : k) ≠ 0) {p a b c : A} (ha : a ∈ peirceSpace k p 1)
    (hb : b ∈ peirceSpace k p (2⁻¹)) (hc : c ∈ peirceSpace k p 0) (h : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [mem_peirceSpace] at ha hb hc
  rw [one_smul] at ha
  rw [zero_smul] at hc
  have e1 : a + (2 : k)⁻¹ • b = 0 := by
    have := congrArg (p * ·) h
    simpa [mul_add, ha, hb, hc] using this
  have e2 : a + (2 : k)⁻¹ • (2 : k)⁻¹ • b = 0 := by
    have := congrArg (p * ·) e1
    simpa only [mul_add, ha, mul_smul_comm, hb, mul_zero] using this
  have e3 : ((2 : k)⁻¹ * 2⁻¹) • b = 0 := by
    have h4 : (2 : k)⁻¹ - 2⁻¹ * 2⁻¹ = 2⁻¹ * 2⁻¹ := by field_simp; norm_num
    rw [← h4, sub_smul, mul_smul]
    linear_combination (norm := module) e1 - e2
  have hb0 : b = 0 := (smul_eq_zero.1 e3).resolve_left (mul_ne_zero (inv_ne_zero h2)
    (inv_ne_zero h2))
  have ha0 : a = 0 := by simpa [hb0] using e1
  exact ⟨ha0, hb0, by simpa [ha0, hb0] using h⟩

/-- `L_p` maps `u ∘ v` to `V₁(p)` for `u, v ∈ V_{1/2}(p)`. -/
lemma half_mul_half (h2 : (2 : k) ≠ 0) {p u v : A} (hp : p * p = p)
    (hu : u ∈ peirceSpace k p (2⁻¹)) (hv : v ∈ peirceSpace k p (2⁻¹)) :
    p * (p * (u * v)) = p * (u * v) := by
  rw [mem_peirceSpace] at hu hv
  have h := jordan_lin h2 u v p p
  have hu' : u * p = (2 : k)⁻¹ • u := by rw [mul_comm, hu]
  have hv' : v * p = (2 : k)⁻¹ • v := by rw [mul_comm, hv]
  simp only [hu, hu', hv', hp, mul_smul_comm, smul_mul_assoc, mul_comm v u, mul_comm (u * v) p] at h
  rw [← sub_eq_zero]
  linear_combination (norm := module) h

/-- The Peirce rule `V_{1/2} ∘ V_{1/2} ⊆ V₁ ⊕ V₀`. -/
theorem half_mul_half_mem (h2 : (2 : k) ≠ 0) {p u v : A} (hp : p * p = p)
    (hu : u ∈ peirceSpace k p (2⁻¹)) (hv : v ∈ peirceSpace k p (2⁻¹)) :
    p * (u * v) ∈ peirceSpace k p 1 ∧ u * v - p * (u * v) ∈ peirceSpace k p 0 := by
  have h := half_mul_half h2 hp hu hv
  rw [mem_peirceSpace, mem_peirceSpace, mul_sub, h, one_smul, zero_smul, sub_self]
  exact ⟨rfl, rfl⟩

/-- **Section 6.7, the triple products**: for an idempotent `p` and `u, v ∈ V_{1/2}(p)`,
`u ∘ v = {u, v, p} + {u, p, v}` with `{u, v, p} = p ∘ (u ∘ v) ∈ V₁(p)` and
`{u, p, v} = u ∘ v - p ∘ (u ∘ v) ∈ V₀(p)`. -/
theorem holographic (h2 : (2 : k) ≠ 0) {p u v : A} (hp : p * p = p)
    (hu : u ∈ peirceSpace k p (2⁻¹)) (hv : v ∈ peirceSpace k p (2⁻¹)) :
    u * v = triple u v p + triple u p v ∧
      triple u v p = p * (u * v) ∧ triple u p v = u * v - p * (u * v) ∧
      triple u v p ∈ peirceSpace k p 1 ∧ triple u p v ∈ peirceSpace k p 0 := by
  have hu1 : p * u = (2 : k)⁻¹ • u := hu
  have hv1 : p * v = (2 : k)⁻¹ • v := hv
  have h3 : (2 : k)⁻¹ • (u * v) + (2 : k)⁻¹ • (u * v) = u * v := by
    rw [← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
  have e1 : triple u v p = p * (u * v) := by
    rw [triple, mul_comm v p, mul_comm u p, hu1, hv1, mul_smul_comm, mul_smul_comm, mul_comm v u,
      mul_comm _ p, add_sub_cancel_right]
  have e2 : triple u p v = u * v - p * (u * v) := by
    rw [triple, mul_comm u p, hu1, hv1, mul_smul_comm, smul_mul_assoc, h3]
  obtain ⟨h4, h5⟩ := half_mul_half_mem h2 hp hu hv
  exact ⟨by rw [e1, e2]; abel, e1, e2, e1 ▸ h4, e2 ▸ h5⟩

end TripleCoincidence
