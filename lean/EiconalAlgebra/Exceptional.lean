/-
"Eiconal Algebras in Dimension Twenty-Six": if `ρ = 0` and `n ≥ 17` then `J` is exceptional. This is
the half of Theorems 5.1 and 6.1 (c) for which the paper quotes the theorem of Albert that
`H₃(𝕆)` is not special.

Suppose `J` embeds in an associative algebra by `φ`. A frame gives orthogonal idempotents
`e_a, e_b, e_c`, and for `x` in `V₁₂` the element `φ(x)` splits as `e_a φ(x) e_b + e_b φ(x) e_a`.
The products `e_a φ(x) e_b · e_b φ(y) e_c = 2 e_a φ(x⋆y) e_c` turn the associative law into the
identity `[L_x L_{x'}, L_u L_{u'}] = 0` on `V₂₃`, for `x, x'` in `V₁₂` and `u, u'` in `V₃₁`. With a
unit vector in each component this makes `V₂₃` a composition algebra that is associative, and such
an algebra has dimension at most four. Here `dim V₂₃ = (n-2)/3 ≥ 5`.
-/
import EiconalAlgebra.Peirce
import EiconalAlgebra.Special
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace EiconalAlgebra

open Module (finrank)
open MetricAlgebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  {E : EiconalAlgebra k V}

/-! ### The associative side -/

section Assoc

variable {A : Type*} [Ring A] [Algebra k A]

omit [CharZero k] in
/-- An idempotent `e` with `ex + xe = 0` satisfies `ex = xe = 0`. -/
lemma idem_anticomm [CharZero k] {e x : A} (he : e * e = e) (h : e * x + x * e = 0) :
    e * x = 0 ∧ x * e = 0 := by
  have h1 : e * x = -(x * e) := eq_neg_of_add_eq_zero_left h
  have h2 : e * x * e = -(x * e) := by rw [h1, neg_mul, mul_assoc, he]
  have h3 : e * x = -(e * x * e) := by
    conv_lhs => rw [← he, mul_assoc, h1, mul_neg, ← mul_assoc]
  have h4 : x * e = 0 := by
    have h5 : (2 : k) • (x * e) = 0 := by
      have : x * e = -(x * e) := by
        rw [h2, neg_neg, h1] at h3; exact h3.symm
      rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  exact ⟨by rw [h1, h4, neg_zero], h4⟩

variable (φ : E.J →ₗ[k] A) (hφ : ∀ x y, (2 : k) • φ (x * y) = φ x * φ y + φ y * φ x)

/-- The image of the idempotent `⅓(e + w)`. -/
def ep (φ : E.J →ₗ[k] A) (w : V) : A := φ ⟨3⁻¹, (3⁻¹ : k) • w⟩

/-- The image of a vector of `V`. -/
def ps (φ : E.J →ₗ[k] A) (x : V) : A := φ (J.ofV E x)

/-- The element `e_p φ(x) e_q`. -/
def slot (φ : E.J →ₗ[k] A) (p x q : V) : A := ep φ p * ps φ x * ep φ q

include hφ

lemma ep_idem {w : V} (hw : IsIdem E w) : ep φ w * ep φ w = ep φ w := by
  have h := hφ ⟨3⁻¹, (3⁻¹ : k) • w⟩ ⟨3⁻¹, (3⁻¹ : k) • w⟩
  rw [hw.idempotent.1, ← two_smul k] at h
  exact (smul_right_injective A (two_ne (k := k)) h).symm

lemma ep_half {w x : V} (hw : IsIdem E w) (hx : x ∈ half E w) :
    ep φ w * ps φ x + ps φ x * ep φ w = ps φ x := by
  rw [ep, ps, ← hφ, ← map_smul]
  congr 1
  ext
  · simp [hw.form_half hx]
  · simp only [J.smul_im, J.mul_im, J.ofV_im, J.ofV_re, map_smul, LinearMap.smul_apply,
      mem_half.1 hx]
    module

lemma ep_neg {w x : V} (hw : IsIdem E w) (hx : x ∈ neg E w) :
    ep φ w * ps φ x = 0 ∧ ps φ x * ep φ w = 0 := by
  refine idem_anticomm (k := k) (ep_idem φ hφ hw) ?_
  rw [ep, ps, ← hφ, ← map_smul, ← map_zero φ]
  congr 1
  ext
  · simp [hw.form_neg hx]
  · simp only [J.smul_im, J.mul_im, J.ofV_im, J.ofV_re, map_smul, LinearMap.smul_apply,
      mem_neg.1 hx, J.zero_im]
    module

/-- `e_a φ(x) e_a = 0` for `x` in `V_½(a)`. -/
lemma ep_sandwich {w x : V} (hw : IsIdem E w) (hx : x ∈ half E w) :
    ep φ w * ps φ x * ep φ w = 0 := by
  have h1 := ep_half φ hφ hw hx
  have h2 := ep_idem φ hφ hw
  have h3 := congrArg (ep φ w * ·) h1
  simp only [mul_add, ← mul_assoc, h2] at h3
  simpa using h3

/-- The idempotents of a frame are orthogonal. -/
lemma ep_orth (f : Frame E) : ep φ f.a * ep φ f.b = 0 := by
  refine (idem_anticomm (k := k) (ep_idem φ hφ f.ha) ?_).1
  rw [ep, ep, ← hφ, ← map_smul, ← map_zero φ]
  congr 1
  ext
  · simp only [J.smul_re, J.mul_re, map_smul, LinearMap.smul_apply, f.form_ab, smul_eq_mul,
      J.zero_re]
    norm_num
  · simp only [J.smul_im, J.mul_im, map_smul, LinearMap.smul_apply, f.mul_ab, J.zero_im, f.c_eq]
    module

/-- The splitting `φ(x) = e_a φ(x) e_b + e_b φ(x) e_a` for `x` in `V₁₂`. -/
lemma split_U (f : Frame E) {x : V} (hx : x ∈ f.U) :
    ps φ x = ep φ f.a * ps φ x * ep φ f.b + ep φ f.b * ps φ x * ep φ f.a := by
  have h1 := ep_half φ hφ f.ha hx.1
  have h2 := ep_half φ hφ f.hb hx.2
  have h3 := ep_orth φ hφ f
  have h4 : ep φ f.b * ep φ f.a = 0 := ep_orth φ hφ f.swap
  have e1 : ep φ f.a * ps φ x = ep φ f.a * ps φ x * ep φ f.b := by
    conv_lhs => rw [← h2, mul_add, ← mul_assoc, h3, zero_mul, zero_add, ← mul_assoc]
  have e2 : ps φ x * ep φ f.a = ep φ f.b * ps φ x * ep φ f.a := by
    conv_lhs => rw [← h2, add_mul, mul_assoc (ps φ x), h4, mul_zero, add_zero]
  rw [← e1, ← e2, h1]

/-- The product rule `e_a φ(x) e_b · e_b φ(y) e_c = 2 e_a φ(x⋆y) e_c` for `x` in `V₁₂` and `y` in
`V₂₃`. -/
lemma slot_mul (f : Frame E) {x y : V} (hx : x ∈ f.U) (hy : y ∈ f.rot.U) :
    slot φ f.a x f.b * slot φ f.b y f.c = (2 : k) • slot φ f.a (E.mul x y) f.c := by
  unfold slot
  have h1 := ep_half φ hφ f.hb hx.2
  have h2 := ep_idem φ hφ f.hb
  have h3 := ep_orth φ hφ f
  have h4 : ep φ f.a * ps φ y = 0 := (ep_neg φ hφ f.ha (f.rot.U_le_neg hy)).1
  have h5 : (2 : k) • ps φ (E.mul x y) = ps φ x * ps φ y + ps φ y * ps φ x := by
    rw [ps, ps, ps, ← hφ, J.ofV_mul, f.form_U_rot hx hy, mul_zero, zero_smul, zero_add]
  have e1 : ep φ f.a * ps φ x * ep φ f.b = ep φ f.a * ps φ x := by
    conv_rhs => rw [← h1, mul_add, ← mul_assoc, h3, zero_mul, zero_add, ← mul_assoc]
  rw [← smul_mul_assoc, ← mul_smul_comm, h5, mul_add, ← mul_assoc (ep φ f.a) (ps φ y), h4,
    zero_mul, add_zero]
  calc ep φ f.a * ps φ x * ep φ f.b * (ep φ f.b * ps φ y * ep φ f.c)
      = ep φ f.a * ps φ x * (ep φ f.b * ep φ f.b) * ps φ y * ep φ f.c := by
        simp only [mul_assoc]
    _ = ep φ f.a * (ps φ x * ps φ y) * ep φ f.c := by
        rw [h2, e1]; simp only [mul_assoc]

/-- One half of the identity `[L_x L_{x'}, L_{u'} L_u] = 0` on `V₂₃`. -/
lemma slot_assoc (f : Frame E) {x x' u u' y : V} (hx : x ∈ f.U) (hx' : x' ∈ f.U)
    (hu : u ∈ f.rot.rot.U) (hu' : u' ∈ f.rot.rot.U) (hy : y ∈ f.rot.U) :
    slot φ f.b (E.mul x (E.mul x' (E.mul u' (E.mul u y)))) f.c =
      slot φ f.b (E.mul u' (E.mul u (E.mul x (E.mul x' y)))) f.c := by
  -- memberships
  have t1 : ∀ {p q}, p ∈ f.U → q ∈ f.rot.U → E.mul p q ∈ f.rot.rot.U := fun h h' => f.mul_mem h h'
  have t2 : ∀ {p q}, p ∈ f.U → q ∈ f.rot.rot.U → E.mul p q ∈ f.rot.U :=
    fun h h' => f.mul_mem' h h'
  have t3 : ∀ {p q}, p ∈ f.rot.rot.U → q ∈ f.rot.U → E.mul p q ∈ f.U := fun {p q} h h' => by
    rw [E.comm]; exact f.rot.mul_mem h' h
  have t4 : ∀ {p q}, p ∈ f.rot.rot.U → q ∈ f.U → E.mul p q ∈ f.rot.U :=
    fun h h' => f.rot.rot.mul_mem h h'
  -- the three product rules used
  have r1 : ∀ {p q}, p ∈ f.U → q ∈ f.rot.U →
      slot φ f.a p f.b * slot φ f.b q f.c = (2 : k) • slot φ f.a (E.mul p q) f.c :=
    fun h h' => slot_mul φ hφ f h h'
  have r2 : ∀ {p q}, p ∈ f.U → q ∈ f.rot.rot.U →
      slot φ f.b p f.a * slot φ f.a q f.c = (2 : k) • slot φ f.b (E.mul p q) f.c :=
    fun h h' => slot_mul φ hφ f.swap ⟨h.2, h.1⟩ ⟨h'.2, h'.1⟩
  have r3 : ∀ {p q}, p ∈ f.rot.U → q ∈ f.rot.rot.U →
      slot φ f.b p f.c * slot φ f.c q f.a = (2 : k) • slot φ f.b (E.mul p q) f.a :=
    fun h h' => slot_mul φ hφ f.rot h h'
  -- the product of five factors, evaluated in two ways
  have hL : slot φ f.b x f.a * (slot φ f.a x' f.b * slot φ f.b y f.c) * slot φ f.c u f.a *
      slot φ f.a u' f.c =
        (16 : k) • slot φ f.b (E.mul u' (E.mul u (E.mul x (E.mul x' y)))) f.c := by
    have m1 := t1 hx' hy
    have m2 := t2 hx m1
    have m3 := t3 hu m2
    have q1 := r3 m2 hu
    have q2 := r2 m3 hu'
    rw [E.comm _ u] at q1
    rw [E.comm _ u'] at q2
    simp only [r1 hx' hy, r2 hx m1, q1, q2, mul_smul_comm, smul_mul_assoc, smul_smul]
    norm_num
  have hR : slot φ f.b x f.a * (slot φ f.a x' f.b * ((slot φ f.b y f.c * slot φ f.c u f.a) *
      slot φ f.a u' f.c)) =
        (16 : k) • slot φ f.b (E.mul x (E.mul x' (E.mul u' (E.mul u y)))) f.c := by
    have m1 := t3 hu hy
    have m2 := t4 hu' m1
    have m3 := t1 hx' m2
    have q1 := r3 hy hu
    have q2 := r2 m1 hu'
    rw [E.comm y u] at q1
    rw [E.comm _ u'] at q2
    simp only [q1, q2, r1 hx' m2, r2 hx m3, mul_smul_comm, smul_mul_assoc, smul_smul]
    norm_num
  have h16 : (16 : k) ≠ 0 := by norm_num
  refine smul_right_injective A h16 ?_
  change (16 : k) • _ = (16 : k) • _
  rw [← hL, ← hR]
  simp only [mul_assoc]

/-- If `J` is special then `L_x L_{x'}` commutes with `L_{u'} L_u` on `V₂₃`, for `x, x'` in `V₁₂`
and `u, u'` in `V₃₁`. -/
lemma special_comm (hinj : Function.Injective φ) (f : Frame E) {x x' u u' y : V} (hx : x ∈ f.U)
    (hx' : x' ∈ f.U) (hu : u ∈ f.rot.rot.U) (hu' : u' ∈ f.rot.rot.U) (hy : y ∈ f.rot.U) :
    E.mul x (E.mul x' (E.mul u' (E.mul u y))) =
      E.mul u' (E.mul u (E.mul x (E.mul x' y))) := by
  have h1 := slot_assoc φ hφ f hx hx' hu hu' hy
  -- the same with the second and the third vector of the frame exchanged
  have h2 := slot_assoc φ hφ f.rot.rot.swap (x := u') (x' := u) (u := x') (u' := x) (y := y)
    ⟨hu'.2, hu'.1⟩ ⟨hu.2, hu.1⟩ ⟨hx'.2, hx'.1⟩ ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩
  have t1 : ∀ {p q}, p ∈ f.U → q ∈ f.rot.U → E.mul p q ∈ f.rot.rot.U := fun h h' => f.mul_mem h h'
  have t2 : ∀ {p q}, p ∈ f.U → q ∈ f.rot.rot.U → E.mul p q ∈ f.rot.U :=
    fun h h' => f.mul_mem' h h'
  have t3 : ∀ {p q}, p ∈ f.rot.rot.U → q ∈ f.rot.U → E.mul p q ∈ f.U := fun {p q} h h' => by
    rw [E.comm]; exact f.rot.mul_mem h' h
  have t4 : ∀ {p q}, p ∈ f.rot.rot.U → q ∈ f.U → E.mul p q ∈ f.rot.U :=
    fun h h' => f.rot.rot.mul_mem h h'
  refine J.ofV_injective (E := E) (hinj ?_)
  change ps φ _ = ps φ _
  rw [split_U φ hφ f.rot (t2 hx (t1 hx' (t4 hu' (t3 hu hy)))),
    split_U φ hφ f.rot (t4 hu' (t3 hu (t2 hx (t1 hx' hy))))]
  exact congrArg₂ (· + ·) h1 h2.symm

end Assoc

/-! ### The composition algebra on `V₂₃` -/

section Composition

variable [FiniteDimensional k V]

/-- If `L_x L_{x'}` commutes with `L_{u'} L_u` on `V₂₃` for all `x, x'` in `V₁₂` and `u, u'` in
`V₃₁`, then the components of the frame have dimension at most four. -/
theorem frame_comm_absurd [IsAlgClosed k] (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0)
    (f : Frame E) (hd : 5 ≤ finrank k f.U)
    (hcomm : ∀ x ∈ f.U, ∀ x' ∈ f.U, ∀ u ∈ f.rot.rot.U, ∀ u' ∈ f.rot.rot.U, ∀ y ∈ f.rot.U,
      E.mul x (E.mul x' (E.mul u' (E.mul u y))) = E.mul u' (E.mul u (E.mul x (E.mul x' y)))) :
    False := by
  have d1 := f.finrank_U hB h0
  have d2 := f.rot.finrank_U hB h0
  have d3 := f.rot.rot.finrank_U hB h0
  have g1 : Good E f.U := fun x hx h => f.U_nondeg hB hx h
  have g2 : Good E f.rot.U := fun x hx h => f.rot.U_nondeg hB hx h
  have g3 : Good E f.rot.rot.U := fun x hx h => f.rot.rot.U_nondeg hB hx h
  -- unit vectors in the three components
  obtain ⟨z1, hz1, hz1'⟩ := g1.exists_ne (by omega)
  obtain ⟨z2, hz2, hz2'⟩ := g2.exists_ne (by omega)
  obtain ⟨z3, hz3, hz3'⟩ := g3.exists_ne (by omega)
  obtain ⟨x0, hx0, bx0⟩ := exists_form_eq hz1 hz1' 8
  obtain ⟨y0, hy0, by0⟩ := exists_form_eq hz2 hz2' 8
  obtain ⟨u0, hu0, bu0⟩ := exists_form_eq hz3 hz3' 8
  -- the products of the components
  have t1 : ∀ {p q}, p ∈ f.U → q ∈ f.rot.U → E.mul p q ∈ f.rot.rot.U := fun h h' => f.mul_mem h h'
  have t2 : ∀ {p q}, p ∈ f.U → q ∈ f.rot.rot.U → E.mul p q ∈ f.rot.U :=
    fun h h' => f.mul_mem' h h'
  have t3 : ∀ {p q}, p ∈ f.rot.rot.U → q ∈ f.rot.U → E.mul p q ∈ f.U := fun {p q} h h' => by
    rw [E.comm]; exact f.rot.mul_mem h' h
  have t4 : ∀ {p q}, p ∈ f.rot.rot.U → q ∈ f.U → E.mul p q ∈ f.rot.U :=
    fun h h' => f.rot.rot.mul_mem h h'
  have t5 : ∀ {p q}, p ∈ f.rot.U → q ∈ f.rot.rot.U → E.mul p q ∈ f.U :=
    fun h h' => f.rot.mul_mem h h'
  have t6 : ∀ {p q}, p ∈ f.rot.U → q ∈ f.U → E.mul p q ∈ f.rot.rot.U :=
    fun h h' => f.rot.mul_mem' h h'
  have x0sq : ∀ {v}, v ∈ half E f.c → E.mul x0 (E.mul x0 v) = v := fun hv => by
    rw [f.comp hx0 hv, bx0, inv_mul_cancel₀ (by norm_num), one_smul]
  have y0sq : ∀ {v}, v ∈ half E f.a → E.mul y0 (E.mul y0 v) = v := fun hv => by
    rw [f.rot.comp hy0 hv, by0, inv_mul_cancel₀ (by norm_num), one_smul]
  have u0sq : ∀ {v}, v ∈ half E f.b → E.mul u0 (E.mul u0 v) = v := fun hv => by
    rw [f.rot.rot.comp hu0 hv, bu0, inv_mul_cancel₀ (by norm_num), one_smul]
  -- the two families of operators on `V₂₃`
  let X : V → V := fun y => E.mul y0 (E.mul x0 y)
  let U : V → V := fun y => E.mul y0 (E.mul u0 y)
  let P : V → V → V := fun y v => E.mul x0 (E.mul (X y) v)
  let R : V → V → V := fun y v => E.mul u0 (E.mul (U y) v)
  have hX : ∀ {y}, y ∈ f.rot.U → X y ∈ f.U := fun hy => t5 hy0 (t1 hx0 hy)
  have hU : ∀ {y}, y ∈ f.rot.U → U y ∈ f.rot.rot.U := fun hy => t6 hy0 (t3 hu0 hy)
  have hP : ∀ {y v}, y ∈ f.rot.U → v ∈ f.rot.U → P y v ∈ f.rot.U :=
    fun hy hv => t2 hx0 (t1 (hX hy) hv)
  have hR : ∀ {y v}, y ∈ f.rot.U → v ∈ f.rot.U → R y v ∈ f.rot.U :=
    fun hy hv => t4 hu0 (t3 (hU hy) hv)
  have P0 : ∀ {y}, y ∈ f.rot.U → P y y0 = y := fun {y} hy => by
    change E.mul x0 (E.mul (E.mul y0 (E.mul x0 y)) y0) = y
    rw [E.comm _ y0, y0sq (t1 hx0 hy).2, x0sq hy.2]
  have R0 : ∀ {y}, y ∈ f.rot.U → R y y0 = y := fun {y} hy => by
    change E.mul u0 (E.mul (E.mul y0 (E.mul u0 y)) y0) = y
    rw [E.comm _ y0, y0sq (t3 hu0 hy).1, u0sq hy.1]
  have PR : ∀ {y z v}, y ∈ f.rot.U → z ∈ f.rot.U → v ∈ f.rot.U → P y (R z v) = R z (P y v) :=
    fun hy hz hv => hcomm _ hx0 _ (hX hy) _ (hU hz) _ hu0 _ hv
  have Passoc : ∀ {y z v}, y ∈ f.rot.U → z ∈ f.rot.U → v ∈ f.rot.U →
      P (P y z) v = P y (P z v) := fun {y z v} hy hz hv => by
    have e1 : P (P y z) v = R v (P y z) := by
      conv_lhs => rw [← R0 hv]
      rw [PR (hP hy hz) hv hy0, P0 (hP hy hz)]
    have e2 : P z v = R v z := by
      conv_lhs => rw [← R0 hv]
      rw [PR hz hv hy0, P0 hz]
    rw [e1, e2, PR hy hv hz]
  -- the operators for `y ⊥ y0`
  have Xform : ∀ {y z}, y ∈ f.rot.U → z ∈ f.rot.U → E.B (X y) (X z) = E.B y z := by
    intro y z hy hz
    change E.B (E.mul y0 (E.mul x0 y)) (E.mul y0 (E.mul x0 z)) = _
    rw [E.mul_adj, y0sq (t1 hx0 hz).2, E.mul_adj, x0sq hz.2]
  have Xanti : ∀ {y v}, y ∈ f.rot.U → E.B y0 y = 0 → v ∈ half E f.c →
      E.mul x0 (E.mul (X y) v) = -E.mul (X y) (E.mul x0 v) := by
    intro y v hy hy' hv
    have e1 : E.B x0 (X y) = 0 := by
      change E.B x0 (E.mul y0 (E.mul x0 y)) = 0
      rw [← E.mul_adj, E.comm y0 x0, E.mul_adj, x0sq hy.2, hy']
    have e2 := f.comp' hx0 (hX hy) hv
    rw [e1, mul_zero, zero_smul] at e2
    exact eq_neg_of_add_eq_zero_left e2
  have Panti : ∀ {y z v}, y ∈ f.rot.U → z ∈ f.rot.U → E.B y0 y = 0 → E.B y0 z = 0 →
      v ∈ f.rot.U → P y (P z v) + P z (P y v) = -((4⁻¹ * E.B y z) • v) := by
    intro y z v hy hz hy' hz' hv
    have e : ∀ {y z}, y ∈ f.rot.U → z ∈ f.rot.U → E.B y0 y = 0 →
        P y (P z v) = -E.mul (X y) (E.mul (X z) v) := by
      intro y z hy hz hy'
      change E.mul x0 (E.mul (X y) (E.mul x0 (E.mul (X z) v))) = _
      rw [Xanti hy hy' (t2 hx0 (t1 (hX hz) hv)).2, x0sq (t1 (hX hz) hv).1]
    rw [e hy hz hy', e hz hy hz', ← neg_add, f.comp' (hX hy) (hX hz) hv.2, Xform hy hz]
  have Pskew : ∀ {y v w}, y ∈ f.rot.U → E.B y0 y = 0 → w ∈ f.rot.U →
      E.B (P y v) w = -E.B v (P y w) := by
    intro y v w hy hy' hw
    change E.B (E.mul x0 (E.mul (X y) v)) w = -E.B v (E.mul x0 (E.mul (X y) w))
    rw [E.mul_adj, E.mul_adj, Xanti hy hy' hw.2, map_neg, neg_neg]
  -- orthogonal vectors `y0, i, j, ij, l`
  have b0 : E.B y0 y0 ≠ 0 := by rw [by0]; norm_num
  let S1 := f.rot.U ⊓ LinearMap.ker (E.B y0)
  have s1 : Good E S1 := g2.inf_ker hy0 b0
  have n1 : finrank k f.rot.U ≤ finrank k S1 + 1 := finrank_inf_ker (E := E) f.rot.U y0
  obtain ⟨i, hi, bi⟩ := s1.exists_ne (by omega)
  let S2 := S1 ⊓ LinearMap.ker (E.B i)
  have s2 : Good E S2 := s1.inf_ker hi bi
  have n2 : finrank k S1 ≤ finrank k S2 + 1 := finrank_inf_ker (E := E) S1 i
  obtain ⟨j, hj, bj⟩ := s2.exists_ne (by omega)
  have hiS : i ∈ f.rot.U := hi.1
  have hjS : j ∈ f.rot.U := hj.1.1
  have hi0 : E.B y0 i = 0 := hi.2
  have hj0 : E.B y0 j = 0 := hj.1.2
  have hij : E.B i j = 0 := hj.2
  have n3 := finrank_inf_ker (E := E) S2 j
  have n4 := finrank_inf_ker (E := E) (S2 ⊓ LinearMap.ker (E.B j)) (P i j)
  have n5 : 0 < finrank k (S2 ⊓ LinearMap.ker (E.B j) ⊓ LinearMap.ker (E.B (P i j)) :
      Submodule k V) := by omega
  obtain ⟨⟨l, hl⟩, hl0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 n5
  have hlS : l ∈ f.rot.U := hl.1.1.1.1
  have l0 : E.B y0 l = 0 := hl.1.1.1.2
  have li : E.B i l = 0 := hl.1.1.2
  have lj : E.B j l = 0 := hl.1.2
  have lij : E.B (P i j) l = 0 := hl.2
  have hPij : P i j ∈ f.rot.U := hP hiS hjS
  have ij0 : E.B y0 (P i j) = 0 := by
    rw [E.symm, Pskew hiS hi0 hy0, P0 hiS, E.symm, hij, neg_zero]
  -- `P i (P i v) = -⅛ B(i,i) v`
  have Psq : ∀ {y v}, y ∈ f.rot.U → E.B y0 y = 0 → v ∈ f.rot.U →
      P y (P y v) = -((8⁻¹ * E.B y y) • v) := by
    intro y v hy hy' hv
    have h := Panti hy hy hy' hy' hv
    refine smul_right_injective V (two_ne (k := k)) ?_
    linear_combination (norm := module) h
  have bij : E.B (P i j) (P i j) ≠ 0 := by
    rw [Pskew hiS hi0 hPij, Psq hiS hi0 hjS, map_neg, map_smul, neg_neg, smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) bi) bj
  have anti : ∀ {y z v}, y ∈ f.rot.U → z ∈ f.rot.U → E.B y0 y = 0 → E.B y0 z = 0 →
      E.B y z = 0 → v ∈ f.rot.U → P y (P z v) = -P z (P y v) := by
    intro y z v hy hz hy' hz' hyz hv
    have h := Panti hy hz hy' hz' hv
    rw [hyz, mul_zero, zero_smul, neg_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have Pneg : ∀ y v, P y (-v) = -P y v := fun y v => by
    change E.mul x0 (E.mul (X y) (-v)) = -E.mul x0 (E.mul (X y) v)
    rw [map_neg, map_neg]
  -- `P l` commutes and anticommutes with `P (P i j) = P i ∘ P j`
  have c1 : ∀ {v}, v ∈ f.rot.U → P l (P (P i j) v) = 0 := by
    intro v hv
    have e1 : P l (P (P i j) v) = P (P i j) (P l v) := by
      rw [Passoc hiS hjS hv, Passoc hiS hjS (hP hlS hv),
        anti hlS hiS l0 hi0 (by rw [E.symm, li]) (hP hjS hv),
        anti hlS hjS l0 hj0 (by rw [E.symm, lj]) hv, Pneg, neg_neg]
    have e2 := anti hlS hPij l0 ij0 (by rw [E.symm, lij]) hv
    rw [← e1] at e2
    have e3 : (2 : k) • P l (P (P i j) v) = 0 := by
      rw [two_smul]; nth_rewrite 1 [e2]; exact neg_add_cancel _
    exact (smul_eq_zero.1 e3).resolve_left two_ne_zero
  have c2 := c1 (hP hPij hy0)
  rw [Psq hPij ij0 hy0, Pneg] at c2
  have c3 : P l ((8⁻¹ * E.B (P i j) (P i j)) • y0) = (8⁻¹ * E.B (P i j) (P i j)) • l := by
    change E.mul x0 (E.mul (X l) (_ • y0)) = _
    rw [map_smul, map_smul]
    exact congrArg _ (P0 hlS)
  rw [c3, neg_eq_zero] at c2
  have c4 := (smul_eq_zero.1 c2).resolve_left (mul_ne_zero (by norm_num) bij)
  exact hl0 (Subtype.ext c4)

end Composition

/-! ### The theorem -/

universe u v

/-- If `ρ = 0` and `n ≥ 17` then `J` is exceptional, over every field of characteristic zero. -/
theorem isExceptional_of_rho {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]
    [CharZero k] [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)
    (h0 : E.rho hB = 0) (hn : 17 ≤ finrank k V) : IsExceptional k E.J := by
  intro hs
  -- pass to the algebraic closure
  let K := AlgebraicClosure k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hBK := baseChange_nondegenerate K hB
  have h0K := baseChange_rho_eq_zero K hB h0
  have hnK : finrank K (TensorProduct k K V) = finrank k V := finrank_baseChange K
  obtain ⟨f⟩ := exists_frame hBK h0K (by omega)
  have hd := f.finrank_U hBK h0K
  obtain ⟨A, _, _, φ, h1, h2⟩ := hs.baseChange K
  exact frame_comm_absurd hBK h0K f (by omega) fun x hx x' hx' u hu u' hu' y hy =>
    special_comm φ h2 h1 f hx hx' hu hu' hy

end EiconalAlgebra
