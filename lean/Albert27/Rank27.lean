/-
"Albert 27", Appendix (Proposition B.1): the rank-27 Heisenberg algebra with a background charge
along the unit element.

The rank-27 space is `J = ke ⊕ V` with the form `3ab + q(x,y)`, and `ê = r e` with `3r² = 1`. The
state (40) is written with the modes of the Fock space of `Fock.lean`. It is the state of the
three tensors `t27`, `β27`, `μ27`, so Proposition B.1 is a case of `primary_iff`. The field is any
field of characteristic 0 that contains `r`, and `26` is the dimension of `V`. The comparison with
the harmonic projection of the norm is over `ℝ`.
-/
import Albert27.CubicPrimary
import Albert27.CartanCubic

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

noncomputable section

section Generic

variable {k V ι : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  (E : EiconalAlgebra k V) (b : Basis ι k V) {r : k} (hr : 3 * r ^ 2 = 1)

/-! ### The orthonormal basis of `J` -/

/-- The coordinates `(s, x)` of `s ê + x`. -/
def coord27 (hr : 3 * r ^ 2 = 1) : (k × V) ≃ₗ[k] E.J where
  toFun p := ⟨p.1 * r, p.2⟩
  invFun z := (3 * r * z.re, z.im)
  map_add' p p' := by ext <;> simp [add_mul]
  map_smul' a p := by ext <;> simp [mul_assoc]
  left_inv p := by
    ext
    · linear_combination p.1 * hr
    · rfl
  right_inv z := by
    ext
    · linear_combination z.re * hr
    · rfl

/-- The vector `ê = r e`, of length 1. -/
def radial (r : k) : E.J := ⟨r, 0⟩

/-- The basis `ê, e_1, …, e_n` of `J`. -/
def basis27 (hr : 3 * r ^ 2 = 1) : Basis (Unit ⊕ ι) k E.J :=
  ((Basis.singleton Unit k).prod b).map (coord27 E hr)

variable {E b}

omit [CharZero k] in
@[simp] lemma basis27_inl (u : Unit) : basis27 E b hr (Sum.inl u) = radial E r := by
  ext <;> simp [basis27, coord27, radial]

omit [CharZero k] in
@[simp] lemma basis27_inr (i : ι) : basis27 E b hr (Sum.inr i) = J.ofV E (b i) := by
  ext <;> simp [basis27, coord27]

variable [DecidableEq ι] (hb : ∀ i j, E.B (b i) (b j) = if i = j then 1 else 0)

omit [CharZero k] in
include hb in
/-- The basis is orthonormal for `q_J(ae + x, be + y) = 3ab + q(x,y)`. -/
lemma onb27 (i j : Unit ⊕ ι) : E.traceForm (basis27 E b hr i) (basis27 E b hr j) =
    if i = j then 1 else 0 := by
  rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
  · simp only [basis27_inl, radial, traceForm_apply, map_zero, ite_true]
    linear_combination hr
  · simp [radial]
  · simp [radial]
  · simp [hb]

/-! ### The state (40) and its tensors -/

variable [Fintype ι]

variable (E b) in
/-- The state (40),
`Ψ = A (a^s_{-1})³ + B a^s_{-1} Σ (a^i_{-1})² + D Σ d_{ijl} a^i_{-1}a^j_{-1}a^l_{-1} +
P a^s_{-2}a^s_{-1} + F a^s_{-3} + G Σ a^i_{-2}a^i_{-1}`, applied to the vacuum. The coefficient `P`
is the `E` of the paper. -/
def psi (hr : 3 * r ^ 2 = 1) (A B D P F G : k) : Fock (Unit ⊕ ι) k :=
  let a : ℤ → E.J →ₗ[k] Module.End k (Fock (Unit ⊕ ι) k) := mode (basis27 E b hr)
  A • a (-1) (radial E r) (a (-1) (radial E r) (a (-1) (radial E r) 1)) +
    B • a (-1) (radial E r) (∑ i, a (-1) (J.ofV E (b i)) (a (-1) (J.ofV E (b i)) 1)) +
    D • ∑ i, ∑ j, ∑ l, E.c (b i) (b j) (b l) •
      a (-1) (J.ofV E (b i)) (a (-1) (J.ofV E (b j)) (a (-1) (J.ofV E (b l)) 1)) +
    P • a (-2) (radial E r) (a (-1) (radial E r) 1) + F • a (-3) (radial E r) 1 +
    G • ∑ i, a (-2) (J.ofV E (b i)) (a (-1) (J.ofV E (b i)) 1)

variable (E r) in
/-- The cubic tensor of `A s³ + B s q(x,x) + D d(x,x,x)`, times 6; `s = 3 r a` for `ae + x`. -/
def t27 (A B D : k) : E.J →ₗ[k] E.J →ₗ[k] E.J →ₗ[k] k where
  toFun x := LinearMap.mk₂ k (fun y z =>
      6 * A * ((3 * r * x.re) * (3 * r * y.re) * (3 * r * z.re)) +
      2 * B * (3 * r * x.re * E.B y.im z.im + 3 * r * y.re * E.B x.im z.im +
        3 * r * z.re * E.B x.im y.im) + 6 * D * E.c x.im y.im z.im)
    (fun _ _ _ => by simp [MetricAlgebra.c]; ring) (fun _ _ _ => by simp [MetricAlgebra.c]; ring)
    (fun _ _ _ => by simp [MetricAlgebra.c]; ring) (fun _ _ _ => by simp [MetricAlgebra.c]; ring)
  map_add' _ _ := by ext; simp [MetricAlgebra.c]; ring
  map_smul' _ _ := by ext; simp [MetricAlgebra.c]; ring

variable (E r) in
/-- The bilinear tensor. -/
def β27 (P G : k) : E.J →ₗ[k] E.J →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y => 2 * P * ((3 * r * x.re) * (3 * r * y.re)) + 2 * G * E.B x.im y.im)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

variable (E r) in
/-- The linear tensor. -/
def μ27 (F : k) : E.J →ₗ[k] k where
  toFun x := 3 * F * (3 * r * x.re)
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

omit [CharZero k] in
lemma t27_apply (A B D : k) (x y z : E.J) : t27 E r A B D x y z =
    6 * A * ((3 * r * x.re) * (3 * r * y.re) * (3 * r * z.re)) +
      2 * B * (3 * r * x.re * E.B y.im z.im + 3 * r * y.re * E.B x.im z.im +
        3 * r * z.re * E.B x.im y.im) + 6 * D * E.c x.im y.im z.im := rfl

omit [CharZero k] in
lemma β27_apply (P G : k) (x y : E.J) : β27 E r P G x y =
    2 * P * ((3 * r * x.re) * (3 * r * y.re)) + 2 * G * E.B x.im y.im := rfl

omit [CharZero k] in
lemma μ27_apply (F : k) (x : E.J) : μ27 E r F x = 3 * F * (3 * r * x.re) := rfl

omit [CharZero k] in
lemma t27_symm (A B D : k) (x y z : E.J) :
    t27 E r A B D x y z = t27 E r A B D y x z ∧ t27 E r A B D x y z = t27 E r A B D x z y := by
  simp only [t27_apply]
  constructor
  · rw [E.c_swap x.im, E.symm x.im y.im]; ring
  · rw [E.c_swap' x.im, E.symm y.im z.im]; ring

include hb

/-- The state (40) is the state of the three tensors. -/
lemma psi_eq (A B D P F G : k) : psi E b hr A B D P F G =
    state (basis27 E b hr) (t27 E r A B D) (β27 E r P G) (μ27 E r F) := by
  have hs : 3 * r * r = 1 := by linear_combination hr
  have ho := onb27 (E := E) hr hb
  have hc : ∀ x y p, mode (basis27 E b hr) (-1) x (mode (basis27 E b hr) (-1) y p) =
      mode (basis27 E b hr) (-1) y (mode (basis27 E b hr) (-1) x p) := fun x y p => by
    rw [mode_comm ho, ite_eq_right (by norm_num), zero_smul, add_zero]
  set a := mode (basis27 E b hr) with ha
  set S : Fock (Unit ⊕ ι) k := a (-1) (radial E r)
    (∑ i, a (-1) (J.ofV E (b i)) (a (-1) (J.ofV E (b i)) 1)) with hS
  -- the values of the tensors on the basis
  have t0 : t27 E r A B D (radial E r) (radial E r) (radial E r) = 6 * A := by
    simp [t27_apply, radial, hs, MetricAlgebra.c]
  have t1 : ∀ i, t27 E r A B D (radial E r) (radial E r) (J.ofV E (b i)) = 0 := fun i => by
    simp [t27_apply, radial, MetricAlgebra.c]
  have t2 : ∀ i, t27 E r A B D (radial E r) (J.ofV E (b i)) (radial E r) = 0 := fun i => by
    simp [t27_apply, radial, MetricAlgebra.c]
  have t3 : ∀ i, t27 E r A B D (J.ofV E (b i)) (radial E r) (radial E r) = 0 := fun i => by
    simp [t27_apply, radial, MetricAlgebra.c]
  have t4 : ∀ i j, t27 E r A B D (radial E r) (J.ofV E (b i)) (J.ofV E (b j)) =
      if i = j then 2 * B else 0 := fun i j => by
    simp [t27_apply, radial, MetricAlgebra.c, hs, hb]
  have t5 : ∀ i j, t27 E r A B D (J.ofV E (b i)) (radial E r) (J.ofV E (b j)) =
      if i = j then 2 * B else 0 := fun i j => by
    simp [t27_apply, radial, MetricAlgebra.c, hs, hb]
  have t6 : ∀ i j, t27 E r A B D (J.ofV E (b i)) (J.ofV E (b j)) (radial E r) =
      if i = j then 2 * B else 0 := fun i j => by
    simp [t27_apply, radial, MetricAlgebra.c, hs, hb]
  have t7 : ∀ i j l, t27 E r A B D (J.ofV E (b i)) (J.ofV E (b j)) (J.ofV E (b l)) =
      6 * D * E.c (b i) (b j) (b l) := fun i j l => by simp [t27_apply]
  have b0 : β27 E r P G (radial E r) (radial E r) = 2 * P := by simp [β27_apply, radial, hs]
  have b1 : ∀ i, β27 E r P G (radial E r) (J.ofV E (b i)) = 0 := fun i => by
    simp [β27_apply, radial]
  have b2 : ∀ i, β27 E r P G (J.ofV E (b i)) (radial E r) = 0 := fun i => by
    simp [β27_apply, radial]
  have b3 : ∀ i j, β27 E r P G (J.ofV E (b i)) (J.ofV E (b j)) = if i = j then 2 * G else 0 :=
    fun i j => by simp [β27_apply, hb]
  have m0 : μ27 E r F (radial E r) = 3 * F := by simp [μ27_apply, radial, hs]
  have m1 : ∀ i, μ27 E r F (J.ofV E (b i)) = 0 := fun i => by simp [μ27_apply]
  have s1 : ∑ i, a (-1) (radial E r) (a (-1) (J.ofV E (b i)) (a (-1) (J.ofV E (b i)) 1)) = S := by
    rw [hS, map_sum]
  have s2 : ∑ i, a (-1) (J.ofV E (b i)) (a (-1) (radial E r) (a (-1) (J.ofV E (b i)) 1)) = S := by
    rw [← s1]; exact Finset.sum_congr rfl fun i _ => hc _ _ _
  have s3 : ∑ i, a (-1) (J.ofV E (b i)) (a (-1) (J.ofV E (b i)) (a (-1) (radial E r) 1)) = S := by
    rw [← s2]; exact Finset.sum_congr rfl fun i _ => by rw [hc (J.ofV E (b i)) (radial E r)]
  have e1 : cubSt (basis27 E b hr) (t27 E r A B D) =
      (6 * A) • a (-1) (radial E r) (a (-1) (radial E r) (a (-1) (radial E r) 1)) +
        (6 * B) • S + (6 * D) • ∑ i, ∑ j, ∑ l, E.c (b i) (b j) (b l) •
          a (-1) (J.ofV E (b i)) (a (-1) (J.ofV E (b j)) (a (-1) (J.ofV E (b l)) 1)) := by
    simp only [cubSt, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, basis27_inl,
      basis27_inr, t0, t1, t2, t3, t4, t5, t6, t7, zero_smul, Finset.sum_const_zero, ite_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_zero, zero_add, Finset.sum_add_distrib,
      ← Finset.smul_sum, mul_smul (6 * D)]
    rw [← ha, s1, s2, s3]
    module
  have e2 : quadSt (basis27 E b hr) (-2) (β27 E r P G) =
      (2 * P) • a (-2) (radial E r) (a (-1) (radial E r) 1) +
        (2 * G) • ∑ i, a (-2) (J.ofV E (b i)) (a (-1) (J.ofV E (b i)) 1) := by
    simp only [quadSt, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, basis27_inl,
      basis27_inr, b0, b1, b2, b3, zero_smul, Finset.sum_const_zero, ite_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_zero, zero_add, ← Finset.smul_sum]
    rfl
  have e3 : linSt (basis27 E b hr) (-3) (μ27 E r F) = (3 * F) • a (-3) (radial E r) 1 := by
    simp only [linSt, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, basis27_inl,
      basis27_inr, m0, m1, zero_smul, Finset.sum_const_zero, add_zero]
    rfl
  rw [state, e1, e2, e3]
  simp only [psi, smul_add, smul_smul]
  rw [← ha, ← hS, show (6 : k)⁻¹ * (6 * A) = A by field_simp,
    show (6 : k)⁻¹ * (6 * B) = B by field_simp, show (6 : k)⁻¹ * (6 * D) = D by field_simp,
    show (2 : k)⁻¹ * (2 * P) = P by field_simp, show (2 : k)⁻¹ * (2 * G) = G by field_simp,
    show (3 : k)⁻¹ * (3 * F) = F by field_simp]
  abel

/-- **Proposition B.1**, the system (41). The state (40) is a primary of weight three for the
conformal vector `ω_η = ω + η ∂a_ê` if and only if `E = 3ηA`, `F = 2η²A`, `G = ηB` and
`(3 - 12η²)A + 26 B = 0`; here 26 is `dim V` for any `V ≠ 0` whose multiplications have trace 0. The
coefficient `D` is free. -/
theorem psi_primary_iff [Nontrivial V] (h0 : ∀ x, LinearMap.trace k V (E.L x) = 0)
    (η A B D P F G : k) :
    (vir (basis27 E b hr) 0 (psi E b hr A B D P F G) = (3 : k) • psi E b hr A B D P F G) ∧
    ((∀ n : ℤ, 1 ≤ n → virB (basis27 E b hr) (radial E r) η n (psi E b hr A B D P F G) = 0) ↔
      P = 3 * η * A ∧ F = 2 * η ^ 2 * A ∧ G = η * B ∧
        (3 - 12 * η ^ 2) * A + (finrank k V : k) * B = 0) := by
  have hs : 3 * r * r = 1 := by linear_combination hr
  have ho := onb27 (E := E) hr hb
  have := Module.Finite.of_basis b
  have hcard : (finrank k V : k) = Fintype.card ι := by rw [Module.finrank_eq_card_basis b]
  rw [psi_eq hr hb]
  refine ⟨vir_zero_state ho _ _ _, ?_⟩
  rw [primary_iff ho (fun x y z => (t27_symm A B D x y z).1)
    (fun x y z => (t27_symm A B D x y z).2)]
  have hcontr : ∀ x, contr (basis27 E b hr) (t27 E r A B D) x =
      (6 * A + 2 * (finrank k V : k) * B) * (3 * r * x.re) := fun x => by
    have h1 : ∑ i, E.c (b i) (b i) x.im = 0 := by
      have := LinearMap.congr_fun (contr_cTri hb h0) x.im
      rwa [contr, LinearMap.sum_apply] at this
    rw [contr, LinearMap.sum_apply]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.card_singleton, Nat.cast_one,
      one_mul, basis27_inl, basis27_inr, t27_apply, radial, J.ofV_re, J.ofV_im, hb, ite_true,
      map_zero, LinearMap.zero_apply, MetricAlgebra.c, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    have h2 : ∑ i, E.B (E.mul (b i) (b i)) x.im = 0 := h1
    rw [h2, hs, hcard]
    ring
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv (b.ext_elem fun i => h.elim i)
  constructor
  · rintro ⟨h1, h2, h3⟩
    have q1 := h1 (radial E r) (radial E r)
    have q2 := h1 (J.ofV E (b i)) (J.ofV E (b i))
    have q3 := h2 (radial E r)
    have q4 := h3 (radial E r)
    rw [hcontr] at q4
    simp only [t27_apply, β27_apply, μ27_apply, radial, J.ofV_re, J.ofV_im, hs, hb, ite_true,
      map_zero, LinearMap.zero_apply, MetricAlgebra.c, mul_zero, add_zero, zero_add,
      mul_one] at q1 q2 q3 q4
    have e1 : P = 3 * η * A := by linear_combination (1 / 4 : k) * q1
    have e2 : F = 2 * η ^ 2 * A := by linear_combination (1 / 3 : k) * q3 + (2 / 3 * η : k) * e1
    refine ⟨e1, e2, by linear_combination (1 / 4 : k) * q2, ?_⟩
    linear_combination q4 + 6 * η * e1 - 3 * e2
  · rintro ⟨rfl, rfl, rfl, h⟩
    refine ⟨fun x y => ?_, fun x => ?_, fun x => ?_⟩
    · simp only [t27_apply, β27_apply, radial, hs, map_zero, LinearMap.zero_apply,
        MetricAlgebra.c, mul_zero, add_zero, one_mul]
      rw [E.symm y.im x.im]
      ring
    · simp only [μ27_apply, β27_apply, radial, hs, map_zero, mul_zero, add_zero, mul_one]
      ring
    · rw [hcontr]
      simp only [μ27_apply, β27_apply, radial, hs, map_zero, LinearMap.zero_apply, mul_zero,
        add_zero, one_mul]
      linear_combination (3 * r * x.re) * h

/-- Equation (39): the state `ω_η = ω + η ∂a_ê` has weight 2, `L^η_1 ω_η = 0` and
`L^η_2 ω_η = (c/2)|0⟩` with `c = 27 - 12η²`. Here `27` is `dim V + 1`, and the modes of `ω_η` are
`L^η_n = L_n - η(n+1)a_n(ê)`. -/
theorem central_charge (η : k) :
    let ω := conformalVector (basis27 E b hr) + η • mode (basis27 E b hr) (-2) (radial E r) 1
    virB (basis27 E b hr) (radial E r) η 0 ω = (2 : k) • ω ∧
      virB (basis27 E b hr) (radial E r) η 1 ω = 0 ∧
      virB (basis27 E b hr) (radial E r) η 2 ω =
        (((finrank k V : k) + 1 - 12 * η ^ 2) / 2) • 1 := by
  have hs : E.traceForm (radial E r) (radial E r) = 1 := by
    simp only [radial, traceForm_apply, map_zero, add_zero]; linear_combination hr
  have ho := onb27 (E := E) hr hb
  have hcard : (Fintype.card (Unit ⊕ ι) : k) = (finrank k V : k) + 1 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_unit]; push_cast; ring
  have v1 : ∀ n : ℤ, 0 ≤ n → vir (basis27 E b hr) n (mode (basis27 E b hr) (-2) (radial E r) 1) =
      (2 : k) • mode (basis27 E b hr) (-2 + n) (radial E r) 1 := fun n hn => by
    rw [vir_comm ho, vir_vac (by omega), map_zero, zero_sub]; push_cast; module
  have m1 : ∀ n : ℤ, 0 < n → mode (basis27 E b hr) n (radial E r)
      (mode (basis27 E b hr) (-2) (radial E r) 1) = if n = 2 then (2 : k) • 1 else 0 :=
    fun n hn => by
      rw [mode_comm ho, mode_vac _ hn.le, map_zero, zero_add, hs, mul_one]
      by_cases h : n = 2
      · subst h; simp
      · rw [ite_eq_right (by omega), ite_eq_right h, zero_smul]
  intro ω
  refine ⟨?_, ?_, ?_⟩
  · rw [virB_apply, mode_zero, smul_zero, sub_zero, map_add, map_smul, v1 0 le_rfl,
      vir_conformalVector ho le_rfl, ite_eq_left rfl, add_zero, smul_add, smul_comm η]
  · rw [virB_apply, map_add, map_smul, v1 1 (by norm_num), vir_conformalVector ho (by norm_num),
      map_add, map_smul, m1 1 one_pos, mode_conformalVector ho one_pos, ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_right (by norm_num),
      show (-2 : ℤ) + 1 = -1 by norm_num]
    push_cast; module
  · rw [virB_apply, map_add, map_smul, v1 2 (by norm_num), vir_conformalVector ho (by norm_num),
      map_add, map_smul, m1 2 two_pos, mode_conformalVector ho two_pos, ite_eq_right (by norm_num),
      ite_eq_left rfl, ite_eq_right (by norm_num), ite_eq_left rfl, hcard,
      show (-2 : ℤ) + 2 = 0 by norm_num, mode_zero]
    push_cast; module

end Generic

end

end Albert27
