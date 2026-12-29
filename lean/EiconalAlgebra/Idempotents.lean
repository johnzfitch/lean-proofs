/-
"Eiconal Algebras in Dimension Twenty-Six", Theorem 6.1 (f) and the last row of the table in
Section 10: the Peirce dimensions of the primitive idempotents of `J` over an algebraically closed
field.

Apart from `0` and `e`, the idempotents of `J` are `⅓(e + w)` and `e - ⅓(e + w)` with `w` an
idempotent vector of `V`. The Peirce dimensions of `⅓(e + w)` are `1`, `dim V_½(w)` and
`1 + dim V_{-1}(w)`, and they follow from `Tr L_w`. For `ρ = 0`, `n = 26` they are `(1, 16, 10)`;
for `ρ ≠ 0` they are `(1, 0, 26)` or `(1, 24, 2)`.
-/
import EiconalAlgebra.Peirce
import EiconalAlgebra.TraceVector
import EiconalAlgebra.BaseChange

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra
open TensorProduct

section General

variable (K : Type*) {A B : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

/-- A primitive idempotent: a nonzero idempotent that is not the sum of two nonzero orthogonal
idempotents. -/
def IsPrimitive (p : A) : Prop :=
  p ≠ 0 ∧ p * p = p ∧ ∀ q r : A, q * q = q → r * r = r → q * r = 0 → q + r = p → q = 0 ∨ r = 0

/-- The Peirce space `{x : p∘x = c x}` of an element `p`. -/
def peirce (p : A) (c : K) : Submodule K A := Module.End.eigenspace (LinearMap.mulLeft K p) c

variable {K}

omit [IsScalarTower K A A] in
lemma mem_peirce {p x : A} {c : K} : x ∈ peirce K p c ↔ p * x = c • x :=
  Module.End.mem_eigenspace_iff

/-- The Peirce dimensions of `p`: those of the `1`-, the `½`- and the `0`-space, in this order. -/
noncomputable def peirceDims (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [SMulCommClass K A A] [IsScalarTower K A A] (p : A) : ℕ × ℕ × ℕ :=
  (finrank K (peirce K p (1 : K)), finrank K (peirce K p (2⁻¹ : K)),
    finrank K (peirce K p (0 : K)))

variable [NonUnitalNonAssocRing B] [Module K B] [SMulCommClass K B B] [IsScalarTower K B B]

/-- An isomorphism of algebras preserves Peirce dimensions. -/
lemma JordanEquiv.peirceDims_eq (e : JordanEquiv K A B) (p : A) :
    peirceDims K (e.toLinearEquiv p) = peirceDims K p := by
  have h : ∀ c : K, finrank K (peirce K (e.toLinearEquiv p) c) = finrank K (peirce K p c) := by
    intro c
    have h1 : peirce K (e.toLinearEquiv p) c = (peirce K p c).map e.toLinearEquiv.toLinearMap := by
      ext x
      rw [Submodule.mem_map]
      constructor
      · intro hx
        refine ⟨e.toLinearEquiv.symm x, ?_, by simp⟩
        rw [mem_peirce] at hx ⊢
        apply e.toLinearEquiv.injective
        rw [e.map_mul, map_smul, LinearEquiv.apply_symm_apply, hx]
      · rintro ⟨y, hy, rfl⟩
        rw [mem_peirce] at hy ⊢
        rw [LinearEquiv.coe_coe, ← e.map_mul, hy, map_smul]
    rw [h1]
    exact LinearEquiv.finrank_map_eq e.toLinearEquiv _
  simp only [peirceDims, h]

omit [SMulCommClass K A A] [IsScalarTower K A A] [SMulCommClass K B B] [IsScalarTower K B B] in
/-- An isomorphism of algebras preserves primitive idempotents. -/
lemma JordanEquiv.isPrimitive (e : JordanEquiv K A B) {p : A} (hp : IsPrimitive p) :
    IsPrimitive (e.toLinearEquiv p) := by
  refine ⟨fun h => hp.1 (by simpa using h), by rw [← e.map_mul, hp.2.1], fun q r hq hr hqr h => ?_⟩
  have h1 := hp.2.2 (e.symm.toLinearEquiv q) (e.symm.toLinearEquiv r)
    (by rw [← e.symm.map_mul, hq]) (by rw [← e.symm.map_mul, hr])
    (by rw [← e.symm.map_mul, hqr, map_zero])
    (by rw [← map_add, h]; exact e.toLinearEquiv.symm_apply_apply p)
  exact h1.imp (fun h => by simpa using h) (fun h => by simpa using h)

omit [SMulCommClass K A A] [IsScalarTower K A A] [SMulCommClass K B B] [IsScalarTower K B B] in
lemma JordanEquiv.isPrimitive_iff (e : JordanEquiv K A B) {p : A} :
    IsPrimitive (e.toLinearEquiv p) ↔ IsPrimitive p := by
  refine ⟨fun h => ?_, e.isPrimitive⟩
  have := e.symm.isPrimitive h
  rwa [show e.symm.toLinearEquiv (e.toLinearEquiv p) = p from
    e.toLinearEquiv.symm_apply_apply p] at this

end General

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  {E : EiconalAlgebra k V}

/-- The idempotent `⅓(e + w)` of `J`. -/
def idemOf (E : EiconalAlgebra k V) (w : V) : E.J := ⟨3⁻¹, (3⁻¹ : k) • w⟩

/-- The idempotents of `J` are `0`, `e`, and `⅓(e + w)`, `e - ⅓(e + w)` for idempotent vectors
`w`. -/
theorem idem_cases {p : E.J} (hp : p * p = p) :
    p = 0 ∨ p = 1 ∨ ∃ w, IsIdem E w ∧ (p = idemOf E w ∨ p = 1 - idemOf E w) := by
  obtain ⟨a, x⟩ := p
  have h1 : a * a + 3⁻¹ * E.B x x = a := congrArg J.re hp
  have h2 : a • x + a • x + E.mul x x = x := congrArg J.im hp
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, mul_zero, add_zero] at h1
    have h3 : a * (a - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · left; ext <;> simp [h4]
    · right; left; ext <;> simp [sub_eq_zero.1 h4]
  · have h3 : E.mul x x = (1 - 2 * a) • x := by linear_combination (norm := module) h2
    have h4 := E.eiconal x
    rw [h3, map_smul, h3, smul_smul] at h4
    have h5 := smul_left_injective k hx h4
    have h6 : (3 * a - 1) * (3 * a - 2) = 0 := by
      linear_combination 2 * h5 + h1
    right; right
    rcases mul_eq_zero.1 h6 with h7 | h7
    · refine ⟨(3 : k) • x, ⟨smul_ne_zero (by norm_num) hx, ?_⟩, .inl ?_⟩
      · rw [map_smul, map_smul, LinearMap.smul_apply, h3]
        linear_combination (norm := module) (-6 : k) • h7 • x
      · ext
        · change a = 3⁻¹; linear_combination (1 / 3 : k) * h7
        · change x = (3⁻¹ : k) • (3 : k) • x; module
    · refine ⟨(-3 : k) • x, ⟨smul_ne_zero (by norm_num) hx, ?_⟩, .inr ?_⟩
      · rw [map_smul, map_smul, LinearMap.smul_apply, h3]
        linear_combination (norm := module) (-6 : k) • h7 • x
      · ext
        · change a = 1 - 3⁻¹; linear_combination (1 / 3 : k) * h7
        · change x = 0 - (3⁻¹ : k) • (-3 : k) • x; module

section Idem

variable {w : V} (hw : IsIdem E w)

omit [CharZero k] in
lemma idemOf_mul (z : E.J) : idemOf E w * z = ⟨3⁻¹ * z.re + 9⁻¹ * E.B w z.im,
    (3⁻¹ : k) • (z.im + z.re • w + E.mul w z.im)⟩ := by
  ext
  · simp only [idemOf, J.mul_re, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show (9 : k)⁻¹ = 3⁻¹ * 3⁻¹ by rw [← mul_inv]; norm_num]
    ring
  · simp only [idemOf, J.mul_im, map_smul, LinearMap.smul_apply]; module

omit [CharZero k] in
/-- The Peirce spaces of `e - p` are those of `p` in the opposite order. -/
lemma peirce_one_sub (p : E.J) (c : k) : peirce k (1 - p) c = peirce k p (1 - c) := by
  ext x
  rw [mem_peirce, mem_peirce, sub_mul, one_mul, sub_smul, one_smul]
  constructor
  · intro h; linear_combination (norm := module) -h
  · intro h; linear_combination (norm := module) -h

include hw

lemma IsIdem.idemOf_sq : idemOf E w * idemOf E w = idemOf E w := hw.idempotent.1

omit hw in
lemma idemOf_ne_zero : idemOf E w ≠ 0 := fun h =>
  inv_ne_zero (three_ne (k := k)) (congrArg J.re h)

/-- The `1`-space of `⅓(e + w)` is the line spanned by it. -/
theorem IsIdem.mem_peirce_one {z : E.J} :
    z ∈ peirce k (idemOf E w) (1 : k) ↔ z ∈ Submodule.span k {idemOf E w} := by
  rw [mem_peirce, one_smul, Submodule.mem_span_singleton]
  constructor
  · intro h
    rw [idemOf_mul] at h
    have h1 : 3⁻¹ * z.re + 9⁻¹ * E.B w z.im = z.re := congrArg J.re h
    have h2 : (3⁻¹ : k) • (z.im + z.re • w + E.mul w z.im) = z.im := congrArg J.im h
    have h3 : z.im - z.re • w = 0 := by
      refine hw.eigen (a := 2) ?_ (by norm_num) (by norm_num) (by norm_num)
      rw [map_sub, map_smul, hw.2]
      linear_combination (norm := module) (3 : k) • h2
    refine ⟨3 * z.re, ?_⟩
    ext
    · change 3 * z.re * 3⁻¹ = z.re; ring
    · change (3 * z.re) • (3⁻¹ : k) • w = z.im
      linear_combination (norm := module) -h3
  · rintro ⟨t, rfl⟩
    rw [mul_smul_comm, hw.idemOf_sq]

/-- The `1`-space of `⅓(e + w)` has dimension one. -/
theorem IsIdem.finrank_peirce_one : finrank k (peirce k (idemOf E w) (1 : k)) = 1 := by
  rw [show peirce k (idemOf E w) (1 : k) = Submodule.span k {idemOf E w} from
    Submodule.ext fun z => hw.mem_peirce_one]
  exact finrank_span_singleton idemOf_ne_zero

/-- The `½`-space of `⅓(e + w)` is `V_½(w)`. -/
theorem IsIdem.finrank_peirce_half :
    finrank k (peirce k (idemOf E w) (2⁻¹ : k)) = finrank k (half E w) := by
  have h : peirce k (idemOf E w) (2⁻¹ : k) = (half E w).map (J.ofV E) := by
    ext z
    rw [mem_peirce, idemOf_mul, Submodule.mem_map]
    constructor
    · intro h
      have h1 : 3⁻¹ * z.re + 9⁻¹ * E.B w z.im = 2⁻¹ * z.re := congrArg J.re h
      have h2 : (3⁻¹ : k) • (z.im + z.re • w + E.mul w z.im) = (2⁻¹ : k) • z.im := congrArg J.im h
      have h3 : E.mul w z.im = (2⁻¹ : k) • z.im - z.re • w := by
        linear_combination (norm := module) (3 : k) • h2
      have h4 : E.B w z.im = E.B w (E.mul w z.im) := by
        conv_lhs => rw [← hw.2]
        rw [E.mul_adj]
      rw [h3, map_sub, map_smul, map_smul, hw.form, smul_eq_mul, smul_eq_mul] at h4
      have h5 : z.re = 0 := by linear_combination (-(2 / 3) : k) * h1 + (4 / 27 : k) * h4
      refine ⟨z.im, ?_, ?_⟩
      · rw [mem_half, h3, h5, zero_smul, sub_zero]
      · ext
        · exact h5.symm
        · rfl
    · rintro ⟨v, hv, rfl⟩
      ext
      · simp [hw.form_half hv]
      · simp only [J.ofV_im, J.ofV_re, J.smul_im, mem_half.1 hv]; module
  rw [h]
  exact (Submodule.equivMapOfInjective _ J.ofV_injective (half E w)).finrank_eq.symm

/-- The `0`-space of `⅓(e + w)` is the sum of a line and `V_{-1}(w)`. -/
noncomputable def IsIdem.peirceZeroEquiv :
    (k × neg E w) ≃ₗ[k] peirce k (idemOf E w) (0 : k) where
  toFun p := ⟨⟨p.1, (p.2 : V) - (p.1 / 2) • w⟩, by
    have h1 := hw.form_neg p.2.2
    rw [mem_peirce, idemOf_mul, zero_smul]
    ext
    · simp only [map_sub, map_smul, h1, hw.form, smul_eq_mul, J.zero_re]
      field_simp
      ring
    · simp only [map_sub, map_smul, mem_neg.1 p.2.2, hw.2, J.zero_im]; module⟩
  map_add' p q := by
    refine Subtype.ext ?_
    ext
    · rfl
    · change ((p.2 : V) + q.2) - ((p.1 + q.1) / 2) • w =
        ((p.2 : V) - (p.1 / 2) • w) + ((q.2 : V) - (q.1 / 2) • w)
      module
  map_smul' a p := by
    refine Subtype.ext ?_
    ext
    · rfl
    · change (a • (p.2 : V)) - ((a * p.1) / 2) • w = a • ((p.2 : V) - (p.1 / 2) • w)
      module
  invFun z := (z.1.re, ⟨z.1.im + (z.1.re / 2) • w, by
    have h := mem_peirce.1 z.2
    rw [idemOf_mul, zero_smul] at h
    have h2 : (3⁻¹ : k) • (z.1.im + z.1.re • w + E.mul w z.1.im) = 0 := congrArg J.im h
    rw [mem_neg, map_add, map_smul, hw.2]
    linear_combination (norm := module) (3 : k) • h2⟩)
  left_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change ((p.2 : V) - (p.1 / 2) • w) + (p.1 / 2) • w = p.2
    abel
  right_inv z := by
    refine Subtype.ext ?_
    ext
    · rfl
    · change (z.1.im + (z.1.re / 2) • w) - (z.1.re / 2) • w = z.1.im
      abel

variable [FiniteDimensional k V]

/-- The Peirce dimensions of `⅓(e + w)` are `1`, `dim V_½(w)` and `1 + dim V_{-1}(w)`. -/
theorem IsIdem.peirceDims_eq :
    peirceDims k (idemOf E w) = (1, finrank k (half E w), 1 + finrank k (neg E w)) := by
  rw [peirceDims, hw.finrank_peirce_one, hw.finrank_peirce_half,
    ← hw.peirceZeroEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]

omit [FiniteDimensional k V] in
/-- `⅓(e + w)` is a primitive idempotent. -/
theorem IsIdem.isPrimitive : IsPrimitive (idemOf E w) := by
  refine ⟨idemOf_ne_zero, hw.idemOf_sq, fun q r hq hr hqr h => ?_⟩
  have h1 : q ∈ peirce k (idemOf E w) (1 : k) := by
    rw [mem_peirce, one_smul, ← h, add_mul, hq, mul_comm r q, hqr, add_zero]
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hw.mem_peirce_one.1 h1)
  have h2 : (t * (t - 1)) • idemOf E w = 0 := by
    have h3 := hq
    rw [← ht, smul_mul_assoc, mul_smul_comm, hw.idemOf_sq] at h3
    linear_combination (norm := module) h3
  rcases mul_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right idemOf_ne_zero) with h3 | h3
  · left; rw [← ht, h3, zero_smul]
  · right
    rw [← ht, sub_eq_zero.1 h3, one_smul] at h
    exact add_eq_left.1 h

/-- If `V_{-1}(w) ≠ 0` over an algebraically closed field, `e - ⅓(e + w)` is not primitive. -/
theorem IsIdem.not_isPrimitive_one_sub [IsAlgClosed k] (hB : E.B.Nondegenerate)
    (hd : 0 < finrank k (neg E w)) : ¬ IsPrimitive (1 - idemOf E w) := by
  intro h
  obtain ⟨z, hz, hzz⟩ := Good.exists_ne (fun x hx h => hw.neg_nondeg hB hx h) hd
  obtain ⟨y, hy, hyy⟩ := exists_form_eq hz hzz (9 / 2)
  let f := frameOf hw hy hyy
  have h1 : idemOf E f.b * idemOf E f.c = 0 := by
    have h2 : E.B f.b f.c = -3 := f.rot.form_ab
    have h3 : E.mul f.b f.c = f.a := f.rot.mul_ab
    have h4 := f.sum
    rw [idemOf_mul]
    ext
    · simp only [idemOf, map_smul, h2, smul_eq_mul, J.zero_re]; norm_num
    · simp only [idemOf, map_smul, h3, J.zero_im]
      linear_combination (norm := module) (9⁻¹ : k) • h4
  have h2 : idemOf E f.b + idemOf E f.c = 1 - idemOf E w := by
    have h4 : w + f.b + f.c = 0 := f.sum
    ext
    · simp only [idemOf, J.add_re, J.sub_re, J.one_re]; norm_num
    · simp only [idemOf, J.add_im, J.sub_im, J.one_im]
      linear_combination (norm := module) (3⁻¹ : k) • h4
  rcases h.2.2 _ _ f.hb.idemOf_sq f.hc.idemOf_sq h1 h2 with h3 | h3
  · exact idemOf_ne_zero h3
  · exact idemOf_ne_zero h3

end Idem

/-! ### The Peirce dimensions on the two branches -/

section Branches

variable [FiniteDimensional k V] (hB : E.B.Nondegenerate)

include hB

/-- For `ρ ≠ 0` an idempotent vector `w` has `B(ρ,w) = -(n-2)` or `B(ρ,w) = (n-2)/2`. -/
theorem IsIdem.form_rho_cases (hn : 3 ≤ finrank k V) (hr : E.rho hB ≠ 0) {w : V}
    (hw : IsIdem E w) : E.B (E.rho hB) w = -((finrank k V : k) - 2) ∨
      E.B (E.rho hB) w = ((finrank k V : k) - 2) / 2 := by
  have h2 := cast_sub_two_ne hn (k := k)
  have h1 := congrArg (E.B w) (mul_formula hB hn hr w w)
  rw [hw.2] at h1
  simp only [map_smul, map_add, hw.form, smul_eq_mul, E.symm w (E.rho hB)] at h1
  have h3 : (E.B (E.rho hB) w + ((finrank k V : k) - 2)) *
      (2 * E.B (E.rho hB) w - ((finrank k V : k) - 2)) ^ 2 = 0 := by
    field_simp at h1
    linear_combination (1 / 6 : k) * h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · left; linear_combination h4
  · right; linear_combination (1 / 2 : k) * (pow_eq_zero_iff two_ne_zero).1 h4

/-- Theorem 6.1 (f), first half: for `ρ = 0` and `n = 26`, over an algebraically closed field `J`
has a primitive idempotent, and all primitive idempotents have Peirce dimensions `(1, 16, 10)`. -/
theorem peirce_of_rho_zero [IsAlgClosed k] (hn : finrank k V = 26) (h0 : E.rho hB = 0) :
    (∃ p : E.J, IsPrimitive p) ∧ ∀ p : E.J, IsPrimitive p → peirceDims k p = (1, 16, 10) := by
  obtain ⟨w, hw⟩ := exists_isIdem_of_pos hB (by omega)
  refine ⟨⟨_, hw.isPrimitive⟩, fun p hp => ?_⟩
  rcases idem_cases hp.2.1 with rfl | rfl | ⟨w, hw, rfl | rfl⟩
  · exact absurd rfl hp.1
  · have h1 := hp.2.2 (idemOf E w) (1 - idemOf E w) hw.idemOf_sq
      (by rw [mul_sub, sub_mul, sub_mul, hw.idemOf_sq, one_mul, mul_one, one_mul]; abel)
      (by rw [mul_sub, mul_one, hw.idemOf_sq, sub_self]) (by abel)
    rcases h1 with h1 | h1
    · exact absurd h1 idemOf_ne_zero
    · have := congrArg J.re h1
      simp only [idemOf, J.sub_re, J.one_re, J.zero_re] at this
      norm_num at this
  · have h1 := hw.finrank_half_rho hB h0
    have h2 := hw.finrank_neg_rho hB h0
    rw [hw.peirceDims_eq, show finrank k (half E w) = 16 by omega,
      show finrank k (neg E w) = 9 by omega]
  · have h2 := hw.finrank_neg_rho hB h0
    exact absurd hp (hw.not_isPrimitive_one_sub hB (by omega))

/-- For `ρ ≠ 0` and `n = 26` the spaces `V_½(w)` and `V_{-1}(w)` have dimensions `0, 25` or
`24, 1`. -/
theorem IsIdem.finrank_of_rho_ne (hn : finrank k V = 26) (hr : E.rho hB ≠ 0) {w : V}
    (hw : IsIdem E w) : (finrank k (half E w) = 0 ∧ finrank k (neg E w) = 25) ∨
      (finrank k (half E w) = 24 ∧ finrank k (neg E w) = 1) := by
  have h1 := hw.finrank_half
  have h2 := hw.finrank_neg
  rw [← form_rho hB, hn] at h1 h2
  have h3 := hw.form_rho_cases hB (by omega) hr
  rw [hn] at h3
  have key : ∀ {a b : ℕ}, (a : k) = (b : k) → a = b := fun h => Nat.cast_injective h
  rcases h3 with h3 | h3
  · left
    rw [h3] at h1 h2
    exact ⟨key (by rw [h1]; norm_num), key (by rw [h2]; norm_num)⟩
  · right
    rw [h3] at h1 h2
    exact ⟨key (by rw [h1]; norm_num), key (by rw [h2]; norm_num)⟩

/-- Theorem 6.1 (f), second half: for `ρ ≠ 0` and `n = 26`, over an algebraically closed field the
Peirce dimensions of a primitive idempotent of `J` are `(1, 0, 26)` or `(1, 24, 2)`. Both occur. -/
theorem peirce_of_rho_ne [IsAlgClosed k] (hn : finrank k V = 26) (hr : E.rho hB ≠ 0) :
    (∀ p : E.J, IsPrimitive p → peirceDims k p = (1, 0, 26) ∨ peirceDims k p = (1, 24, 2)) ∧
      (∃ p : E.J, IsPrimitive p ∧ peirceDims k p = (1, 0, 26)) ∧
      ∃ p : E.J, IsPrimitive p ∧ peirceDims k p = (1, 24, 2) := by
  have hdims : ∀ {w}, IsIdem E w → peirceDims k (idemOf E w) = (1, 0, 26) ∨
      peirceDims k (idemOf E w) = (1, 24, 2) := by
    intro w hw
    rw [hw.peirceDims_eq]
    rcases hw.finrank_of_rho_ne hB hn hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]
    · right; rw [h1, h2]
  -- the idempotent vector `-(6/(n-2)) ρ`
  have h2 := cast_sub_two_ne (V := V) (by omega) (k := k)
  have h24 : (finrank k V : k) - 2 = 24 := by rw [hn]; norm_num
  have hrr := form_rho_rho hB (by omega) hr
  let w : V := (-(1 / 4) : k) • E.rho hB
  have hw : IsIdem E w := by
    refine ⟨smul_ne_zero (by norm_num) hr, ?_⟩
    simp only [w, map_smul, LinearMap.smul_apply, rho_mul_rho hB (by omega) hr, h24]
    module
  have hρw : E.B (E.rho hB) w = -24 := by
    simp only [w, map_smul, hrr, h24, smul_eq_mul]; norm_num
  have hwd : finrank k (half E w) = 0 ∧ finrank k (neg E w) = 25 := by
    rcases hw.finrank_of_rho_ne hB hn hr with h | ⟨h3, -⟩
    · exact h
    · have h1 := hw.finrank_half
      rw [← form_rho hB, h24, hρw, h3] at h1
      norm_num at h1
  refine ⟨fun p hp => ?_, ⟨_, hw.isPrimitive, ?_⟩, ?_⟩
  · rcases idem_cases hp.2.1 with rfl | rfl | ⟨v, hv, rfl | rfl⟩
    · exact absurd rfl hp.1
    · have h1 := hp.2.2 (idemOf E w) (1 - idemOf E w) hw.idemOf_sq
        (by rw [mul_sub, sub_mul, sub_mul, hw.idemOf_sq, one_mul, mul_one, one_mul]; abel)
        (by rw [mul_sub, mul_one, hw.idemOf_sq, sub_self]) (by abel)
      rcases h1 with h1 | h1
      · exact absurd h1 idemOf_ne_zero
      · have := congrArg J.re h1
        simp only [idemOf, J.sub_re, J.one_re, J.zero_re] at this
        norm_num at this
    · exact hdims hv
    · refine absurd hp (hv.not_isPrimitive_one_sub hB ?_)
      rcases hv.finrank_of_rho_ne hB hn hr with h | h <;> omega
  · rw [hw.peirceDims_eq, hwd.1, hwd.2]
  · obtain ⟨z, hz, hzz⟩ := Good.exists_ne (fun x hx h => hw.neg_nondeg hB hx h)
      (by omega : 0 < finrank k (neg E w))
    obtain ⟨y, hy, hyy⟩ := exists_form_eq hz hzz (9 / 2)
    let f := frameOf hw hy hyy
    refine ⟨_, f.hb.isPrimitive, ?_⟩
    have hρy : E.B (E.rho hB) y = 0 := by
      have h3 := hw.form_neg hy
      simp only [w, map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_left (by norm_num)
    have h3 : E.B (E.rho hB) f.b = 12 := by
      change E.B (E.rho hB) (-((2⁻¹ : k) • w) + y) = 12
      rw [map_add, map_neg, map_smul, hρw, hρy, smul_eq_mul]
      norm_num
    rw [f.hb.peirceDims_eq]
    rcases f.hb.finrank_of_rho_ne hB hn hr with ⟨h4, -⟩ | ⟨h4, h5⟩
    · have h1 := f.hb.finrank_half
      rw [← form_rho hB, h24, h3, h4] at h1
      norm_num at h1
    · rw [h4, h5]

/-- For `n = 26`, over every field: if some idempotent of `J` has a `½`-space of dimension 16, then
`ρ = 0`. -/
theorem rho_zero_of_peirce (hn : finrank k V = 26) {p : E.J} (hp : p * p = p)
    (h : finrank k (peirce k p (2⁻¹ : k)) = 16) : E.rho hB = 0 := by
  by_contra hr
  have key : ∀ {w}, IsIdem E w → finrank k (half E w) ≠ 16 := by
    intro w hw h1
    rcases hw.finrank_of_rho_ne hB hn hr with h | h <;> omega
  have hz : ∀ (q : E.J) (c : k), (∀ x : E.J, q * x = c • x) → c ≠ 2⁻¹ →
      finrank k (peirce k q (2⁻¹ : k)) = 0 := by
    intro q c hq hc
    have : peirce k q (2⁻¹ : k) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [mem_peirce, hq, ← sub_eq_zero, ← sub_smul] at hx
      exact (smul_eq_zero.1 hx).resolve_left (sub_ne_zero.2 hc)
    rw [this, finrank_bot]
  rcases idem_cases hp with rfl | rfl | ⟨w, hw, rfl | rfl⟩
  · rw [hz 0 0 (fun x => by rw [zero_mul, zero_smul]) (by norm_num)] at h; omega
  · rw [hz 1 1 (fun x => by rw [one_mul, one_smul]) (by norm_num)] at h; omega
  · rw [hw.finrank_peirce_half] at h
    exact key hw h
  · rw [peirce_one_sub, show (1 : k) - 2⁻¹ = 2⁻¹ by norm_num, hw.finrank_peirce_half] at h
    exact key hw h

end Branches

end EiconalAlgebra
