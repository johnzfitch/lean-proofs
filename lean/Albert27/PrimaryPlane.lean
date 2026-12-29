/-
"Albert 27", Proposition 11.1 and the consequences (i)-(iii) of Proposition B.1: the invariant
primary states of the rank-27 Heisenberg algebra with a background charge.

`E` is one of the four carriers over `ℝ` and `K` is a field that contains `ℝ`. The group `Aut E`
acts on `K ⊗ J` and fixes the unit. The invariant states of weight three are the states (40), a
space of dimension 6; this is proved as in `InvariantStates.lean`, by the restriction of the three
tensors to the line `K e` and to `K ⊗ V`. With `psi_primary_iff` the invariant primary states form
a plane for every background charge.
-/
import Albert27.InvariantStates
import Albert27.Rank27
import Albert27.Reconstruction

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open TensorProduct

noncomputable section

/-! ### The harmonic projection and the arithmetic of the consequences -/

section Harmonic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ V} (hb : IsONB E b)

/-- The second derivative at 0 of a polynomial of degree 3. -/
lemma iteratedDeriv_poly (c₀ c₁ c₂ c₃ : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => c₀ + t * c₁ + t ^ 2 * c₂ + t ^ 3 * c₃) 0 = 2 * c₂ := by
  have h1 : deriv (fun t : ℝ => c₀ + t * c₁ + t ^ 2 * c₂ + t ^ 3 * c₃) =
      fun t => c₁ + 2 * t * c₂ + 3 * t ^ 2 * c₃ := by
    funext t
    have h1 := (((hasDerivAt_id t).mul_const c₁).const_add c₀).fun_add
      (((hasDerivAt_id t).fun_pow 2).mul_const c₂)
    have h2 := h1.fun_add (((hasDerivAt_id t).fun_pow 3).mul_const c₃)
    exact (h2.congr_deriv (by simp)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c₂).const_add c₁
  have h2 := h1.fun_add ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul 3).mul_const c₃)
  exact (h2.congr_deriv (by simp)).deriv

variable {r : ℝ} (hr : 3 * r ^ 2 = 1)

include hE hb

/-- The formulas before (39): `ΔN = -24a` and `Δ[a(3a² + q(x,x))] = 58a` for the Laplacian of
`q_J` on the space `J` of dimension 27, written for all dimensions `n` of `V`. -/
theorem laplacians (z : E.J) :
    lap (basis27 E b hr) E.norm z = (2 - (finrank ℝ V : ℝ)) * z.re ∧
      lap (basis27 E b hr) (fun z : E.J => z.re * (3 * z.re ^ 2 + E.B z.im z.im)) z =
        (6 + 2 * (finrank ℝ V : ℝ)) * z.re := by
  have h1 : ∑ i, E.c z.im (b i) (b i) = 0 := hE.tensor_trace hb z.im
  have := hE.finite
  have hcard : (Fintype.card ι : ℝ) = finrank ℝ V := by rw [Module.finrank_eq_card_basis b]
  have hb1 : ∀ i, E.B (b i) (b i) = 1 := fun i => by rw [hb, ite_eq_left rfl]
  have p1 : ∀ i, iteratedDeriv 2 (fun t : ℝ => E.norm (z + t • J.ofV E (b i))) 0 =
      2 * (-(z.re / 2) + E.c z.im (b i) (b i)) := fun i => by
    rw [← iteratedDeriv_poly (E.norm z) (-z.re * E.B z.im (b i) + E.c z.im z.im (b i)) _
      (E.C (b i))]
    congr 1
    funext t
    simp only [EiconalAlgebra.norm, J.add_re, J.add_im, J.smul_re, J.smul_im, J.ofV_re, J.ofV_im,
      E.C_add_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hb1,
      E.symm (b i) z.im]
    ring
  have p2 : iteratedDeriv 2 (fun t : ℝ => E.norm (z + t • radial E r)) 0 =
      2 * (3 * z.re * r ^ 2) := by
    rw [← iteratedDeriv_poly (E.norm z) (3 * z.re ^ 2 * r - r / 2 * E.B z.im z.im) _ (r ^ 3)]
    congr 1
    funext t
    simp only [EiconalAlgebra.norm, radial, J.add_re, J.add_im, J.smul_re, J.smul_im, smul_zero,
      add_zero]
    ring
  have p3 : ∀ i, iteratedDeriv 2 (fun t : ℝ => (z + t • J.ofV E (b i)).re *
      (3 * (z + t • J.ofV E (b i)).re ^ 2 + E.B (z + t • J.ofV E (b i)).im
        (z + t • J.ofV E (b i)).im)) 0 = 2 * z.re := fun i => by
    rw [← iteratedDeriv_poly (z.re * (3 * z.re ^ 2 + E.B z.im z.im))
      (2 * z.re * E.B z.im (b i)) _ 0]
    congr 1
    funext t
    simp only [J.add_re, J.add_im, J.smul_re, J.smul_im, J.ofV_re, J.ofV_im, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hb1, E.symm (b i) z.im]
    ring
  have p4 : iteratedDeriv 2 (fun t : ℝ => (z + t • radial E r).re *
      (3 * (z + t • radial E r).re ^ 2 + E.B (z + t • radial E r).im (z + t • radial E r).im)) 0 =
        2 * (9 * z.re * r ^ 2) := by
    rw [← iteratedDeriv_poly (z.re * (3 * z.re ^ 2 + E.B z.im z.im))
      (9 * z.re ^ 2 * r + r * E.B z.im z.im) _ (3 * r ^ 3)]
    congr 1
    funext t
    simp only [radial, J.add_re, J.add_im, J.smul_re, J.smul_im, smul_zero, add_zero]
    ring
  constructor
  · simp only [lap, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, basis27_inl,
      basis27_inr, p1, p2]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
    linear_combination 2 * z.re * hr
  · simp only [lap, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, basis27_inl,
      basis27_inr, p3, p4]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    linear_combination 6 * z.re * hr

/-- The harmonic projection of Appendix B: for `dim V = 26` the polynomial `N + t a(3a² +
q(x,x))` is harmonic exactly for `t = 12/29`. In the coordinates `u = s ê + x` it is `A s³ + B s
q(x,x) + N(x)` with `B/A = -3/26`, and for `ê = e/√3` the values of `A` and `B` are those of the
paper. -/
theorem harmonic_projection (hn : finrank ℝ V = 26) (t : ℝ) :
    ((∀ z, lap (basis27 E b hr)
        (fun z => E.norm z + t * (z.re * (3 * z.re ^ 2 + E.B z.im z.im))) z = 0) ↔ t = 12 / 29) ∧
      ∃ A B : ℝ, (∀ (s : ℝ) (x : V), E.norm (s • radial E r + J.ofV E x) + 12 / 29 *
        ((s • radial E r + J.ofV E x).re * (3 * (s • radial E r + J.ofV E x).re ^ 2 +
          E.B (s • radial E r + J.ofV E x).im (s • radial E r + J.ofV E x).im)) =
            A * s ^ 3 + B * (s * E.B x x) + E.C x) ∧ B / A = -3 / 26 ∧
        (r = 1 / √3 → A = 65 / (87 * √3) ∧ B = -5 / (58 * √3)) := by
  have h3 : √(3 : ℝ) ≠ 0 := by positivity
  have h3' : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  constructor
  · have key : ∀ z : E.J, lap (basis27 E b hr)
        (fun z => E.norm z + t * (z.re * (3 * z.re ^ 2 + E.B z.im z.im))) z =
          (2 - (finrank ℝ V : ℝ)) * z.re + t * ((6 + 2 * (finrank ℝ V : ℝ)) * z.re) := fun z => by
      obtain ⟨l1, l2⟩ := laplacians hE hb hr z
      rw [← l1, ← l2]
      simp only [lap, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp : ∀ u : E.J, ContDiffAt ℝ 2 (fun t : ℝ => E.norm (z + t • u)) 0 ∧
          ContDiffAt ℝ 2 (fun t : ℝ => (z + t • u).re *
            (3 * (z + t • u).re ^ 2 + E.B (z + t • u).im (z + t • u).im)) 0 := fun u => by
        simp only [EiconalAlgebra.norm, J.add_re, J.add_im, J.smul_re, J.smul_im, E.C_add_smul,
          map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        constructor <;> fun_prop
      rw [iteratedDeriv_fun_add (hp _).1 (contDiffAt_const.mul (hp _).2),
        iteratedDeriv_const_mul_field]
    simp only [key, hn]
    constructor
    · intro h
      have := h 1
      rw [J.one_re] at this
      push_cast at this
      linarith
    · rintro rfl z
      push_cast
      ring
  · refine ⟨r ^ 3 + 36 / 29 * r ^ 3, -(r / 2) + 12 / 29 * r, fun s x => ?_, ?_, ?_⟩
    · simp only [EiconalAlgebra.norm, radial, J.add_re, J.add_im, J.smul_re, J.smul_im, J.ofV_re,
        J.ofV_im, smul_zero, zero_add, add_zero]
      ring
    · have h0 : r ^ 3 + 36 / 29 * r ^ 3 ≠ 0 := fun h =>
        pow_ne_zero 3 hr0 (by linear_combination (29 / 65 : ℝ) * h)
      rw [div_eq_div_iff h0 (by norm_num)]
      linear_combination ((65 : ℝ) / 29 * r) * hr
    · rintro rfl
      constructor
      · field_simp
        rw [h3']; norm_num
      · field_simp
        norm_num

omit hE hb in
include hr in
/-- The consequences (i)-(iii) of Proposition B.1. The condition is `(3 - 12η²)A + 26B = 0`, and
`c = 27 - 12η²`. (i) For `η = 0`, that is `c = 27`, it is `B/A = -3/26`. (ii) For `c = 26` it is
`B/A = -1/13`. (iii) The determinant is `r³ s³ - (r/2) s q(x,x) + N(x)`, so `B/A = -3/2`, and the
condition is `η² = -3`, that is `c = 63`; no real `η` satisfies it. -/
theorem nogo_consequences :
    (∀ s : ℝ, ∀ x : V, E.norm (s • radial E r + J.ofV E x) =
      r ^ 3 * s ^ 3 + -(r / 2) * (s * E.B x x) + E.C x) ∧ -(r / 2) / r ^ 3 = -3 / 2 ∧
    ∀ (K : Type*) [Field K] [CharZero K] (η A B : K), A ≠ 0 →
      (η = 0 → (27 - 12 * η ^ 2 = 27 ∧ ((3 - 12 * η ^ 2) * A + 26 * B = 0 ↔ B / A = -3 / 26))) ∧
      (27 - 12 * η ^ 2 = 26 → (η ^ 2 = 1 / 12 ∧
        ((3 - 12 * η ^ 2) * A + 26 * B = 0 ↔ B / A = -1 / 13))) ∧
      (B / A = -3 / 2 → ((3 - 12 * η ^ 2) * A + 26 * B = 0 ↔ η ^ 2 = -3) ∧
        (η ^ 2 = -3 ↔ 27 - 12 * η ^ 2 = 63)) := by
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  refine ⟨fun s x => ?_, ?_, fun K _ _ η A B hA => ⟨?_, fun h => ?_, fun h => ⟨?_, ?_⟩⟩⟩
  · simp only [EiconalAlgebra.norm, radial, J.add_re, J.add_im, J.smul_re, J.smul_im, J.ofV_re,
      J.ofV_im, smul_zero, zero_add, add_zero]
    ring
  · rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination r * hr
  · rintro rfl
    refine ⟨by norm_num, ?_⟩
    rw [div_eq_div_iff hA (by norm_num)]
    constructor <;> intro h <;> linear_combination h
  · have h1 : η ^ 2 = 1 / 12 := by linear_combination (-1 / 12 : K) * h
    refine ⟨h1, ?_⟩
    rw [h1, div_eq_div_iff hA (by norm_num)]
    constructor <;> intro h <;> [linear_combination (1 / 2 : K) * h; linear_combination 2 * h]
  · rw [div_eq_div_iff hA (by norm_num)] at h
    constructor
    · intro h1
      have h2 : A * (η ^ 2 + 3) = 0 := by linear_combination (-1 / 12 : K) * h1 + (13 / 12 : K) * h
      linear_combination (mul_eq_zero.1 h2).resolve_left hA
    · intro h1
      rw [h1]; linear_combination 13 * h
  · constructor <;> intro h <;> [linear_combination -12 * h; linear_combination (-1 / 12 : K) * h]

end Harmonic

/-! ### The invariant states of the rank-27 algebra -/

section States

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
  (K : Type*) [Field K] [CharZero K] [Algebra ℝ K] {r : K} (hr : 3 * r ^ 2 = 1)

/-- The orthonormal basis `ê, e_1, …, e_n` of `K ⊗ J`. -/
abbrev basisK : Basis (Unit ⊕ ι) K (E.baseChange K).J :=
  basis27 (E.baseChange K) (b.baseChange K) hr

/-- The states of weight three of the Heisenberg algebra of `K ⊗ J` that are fixed by `Aut E`. An
automorphism `g` acts on `K ⊗ J` by `ae + x ↦ ae + gx`. -/
def invStates27 (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) (K : Type*) [Field K] [CharZero K]
    [Algebra ℝ K] {r : K} (hr : 3 * r ^ 2 = 1) : Submodule K (Fock (Unit ⊕ ι) K) where
  carrier := {p | vir (basisK (E := E) b K hr) 0 p = (3 : K) • p ∧ ∀ g ∈ Aut E,
    fockMap (basisK (E := E) b K hr) (extend (E := E.baseChange K) (ext K g)).toLinearMap p = p}
  add_mem' {p r} hp hr := ⟨by rw [map_add, hp.1, hr.1, smul_add], fun g hg => by
    rw [map_add, hp.2 g hg, hr.2 g hg]⟩
  zero_mem' := ⟨by rw [map_zero, smul_zero], fun _ _ => map_zero _⟩
  smul_mem' a p hp := ⟨by rw [map_smul, hp.1, smul_comm], fun g hg => by
    rw [map_smul, hp.2 g hg]⟩

/-- The invariant states that are primary for `ω_η`. -/
def primary27 (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) (K : Type*) [Field K] [CharZero K]
    [Algebra ℝ K] {r : K} (hr : 3 * r ^ 2 = 1) (η : K) : Submodule K (Fock (Unit ⊕ ι) K) where
  carrier := {p | p ∈ invStates27 E b K hr ∧ ∀ n : ℤ, 1 ≤ n →
    virB (basisK (E := E) b K hr) (radial (E.baseChange K) r) η n p = 0}
  add_mem' {p r} hp hr := ⟨Submodule.add_mem _ hp.1 hr.1, fun n hn => by
    rw [map_add, hp.2 n hn, hr.2 n hn, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => map_zero _⟩
  smul_mem' a p hp := ⟨Submodule.smul_mem _ a hp.1, fun n hn => by
    rw [map_smul, hp.2 n hn, smul_zero]⟩

variable {b K} (hb : IsONB E b)

include hE in
omit [Fintype ι] [DecidableEq ι] [CharZero K] in
lemma extend_isom {g : V ≃ₗ[ℝ] V} (hg : g ∈ Aut E) (x y : (E.baseChange K).J) :
    (E.baseChange K).traceForm (extend (E := E.baseChange K) (ext K g) x)
      (extend (E := E.baseChange K) (ext K g) y) = (E.baseChange K).traceForm x y := by
  have := hE.finite
  rw [traceForm_apply, traceForm_apply, extend_apply, extend_apply, Aut.form (ext_mem_Aut hg)]

variable (b) in
/-- The state (40) depends linearly on its coefficients. -/
def psiL (E : EiconalAlgebra ℝ V) (hr : 3 * r ^ 2 = 1) :
    (Fin 6 → K) →ₗ[K] Fock (Unit ⊕ ι) K where
  toFun c := psi (E.baseChange K) (b.baseChange K) hr (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  map_add' c c' := by simp only [psi, Pi.add_apply]; module
  map_smul' a c := by simp only [psi, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module

omit [DecidableEq ι] [CharZero K] in
lemma psiL_apply (c : Fin 6 → K) : psiL b E hr c =
    psi (E.baseChange K) (b.baseChange K) hr (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := rfl

include hE hb

/-- The six states in (40) are linearly independent. -/
lemma psiL_injective : Function.Injective (psiL (K := K) b E hr) := by
  have hb' := baseChange_onb (K := K) hb
  have ho := onb27 (E := E.baseChange K) hr hb'
  have hs : 3 * r * r = 1 := by linear_combination hr
  obtain ⟨w, hw⟩ : ∃ w, IsIdem E w := by
    have := hE.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    obtain ⟨w, -, hw, -⟩ := hE.exists_idem hx
    exact ⟨w, hw⟩
  have hBw : (E.baseChange K).B (incl K w) (incl K w) = 6 := by
    rw [baseChange_B_incl, hw.form, map_ofNat]
  have hcw : (E.baseChange K).c (incl K w) (incl K w) (incl K w) = 6 := by
    rw [baseChange_c_incl, MetricAlgebra.c, hw.2, hw.form, map_ofNat]
  refine (injective_iff_map_eq_zero _).2 fun c h => ?_
  rw [psiL_apply, psi_eq hr hb'] at h
  obtain ⟨h1, h2, h3⟩ := tens_state ho
    (fun x y z => (t27_symm (E := E.baseChange K) (r := r) (c 0) (c 1) (c 2) x y z).1)
    (fun x y z => (t27_symm (E := E.baseChange K) (r := r) (c 0) (c 1) (c 2) x y z).2)
    (β27 (E.baseChange K) r (c 3) (c 5)) (μ27 (E.baseChange K) r (c 4))
  rw [h] at h1 h2 h3
  have z1 : ∀ x y z, t27 (E.baseChange K) r (c 0) (c 1) (c 2) x y z = 0 := fun x y z => by
    rw [← h1, tensT_apply]; simp only [map_zero]
  have z2 : ∀ x y, β27 (E.baseChange K) r (c 3) (c 5) x y = 0 := fun x y => by
    rw [← h2, tensB_apply]; simp only [map_zero]
  have z3 : ∀ x, μ27 (E.baseChange K) r (c 4) x = 0 := fun x => by
    rw [← h3, tensL_apply]; simp only [map_zero]
  have q0 := z1 (radial _ r) (radial _ r) (radial _ r)
  have q1 := z1 (radial _ r) (J.ofV _ (incl K w)) (J.ofV _ (incl K w))
  have q2 := z1 (J.ofV _ (incl K w)) (J.ofV _ (incl K w)) (J.ofV _ (incl K w))
  have q3 := z2 (radial _ r) (radial _ r)
  have q5 := z2 (J.ofV _ (incl K w)) (J.ofV _ (incl K w))
  have q4 := z3 (radial _ r)
  rw [t27_apply] at q0 q1 q2
  rw [β27_apply] at q3 q5
  rw [μ27_apply] at q4
  simp only [J.ofV_re, J.ofV_im, hcw, hBw] at q2 q5
  simp only [radial, J.ofV_re, J.ofV_im, MetricAlgebra.c, map_zero, LinearMap.zero_apply, hBw, hs,
    mul_zero, add_zero, mul_one, one_mul] at q0 q1 q3 q4
  funext i
  fin_cases i
  · change c 0 = 0; linear_combination (1 / 6 : K) * q0
  · change c 1 = 0; linear_combination (1 / 12 : K) * q1
  · change c 2 = 0; linear_combination (1 / 36 : K) * q2
  · change c 3 = 0; linear_combination (1 / 2 : K) * q3
  · change c 4 = 0; linear_combination (1 / 3 : K) * q4
  · change c 5 = 0; linear_combination (1 / 12 : K) * q5

/-- The invariant states of weight three are the states (40): "the ansatz is exhaustive". -/
theorem invStates27_eq : invStates27 E b K hr = LinearMap.range (psiL b E hr) := by
  have hb' := baseChange_onb (K := K) hb
  have ho := onb27 (E := E.baseChange K) hr hb'
  have hs : 3 * r * r = 1 := by linear_combination hr
  have hrad : ∀ g : V ≃ₗ[ℝ] V, extend (E := E.baseChange K) (ext K g) (radial _ r) = radial _ r :=
    fun g => by rw [extend_apply]; ext <;> simp [radial]
  have hvec : ∀ (g : V ≃ₗ[ℝ] V) x, extend (E := E.baseChange K) (ext K g) (J.ofV _ x) =
      J.ofV _ (ext K g x) := fun g x => by rw [extend_apply]; rfl
  ext p
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨h3, hg⟩
    have ht := fun g hg' => (fockMap_eq_iff ho (g := extend (E := E.baseChange K) (ext K g))
      (extend_isom hE hg') h3).1 (hg g hg')
    set T := tensT (basisK (E := E) b K hr) p with hT
    set β := tensB (basisK (E := E) b K hr) p with hβ
    set μ := tensL (basisK (E := E) b K hr) p with hμ
    have hT1 : ∀ x y z, T x y z = T y x z := fun x y z => (tensT_symm ho p x y z).1
    have hT2 : ∀ x y z, T x y z = T x z y := fun x y z => (tensT_symm ho p x y z).2
    -- the restrictions of the tensors
    obtain ⟨c₃, hc3⟩ := inv_trilinear_ext hE
      ((T.compl₁₂ (J.ofV _) (J.ofV _)).compr₂ (LinearMap.lcomp K K (J.ofV (E.baseChange K))))
      (fun x y z => hT1 _ _ _) (fun x y z => hT2 _ _ _) fun g hg' x y z => by
        change T (J.ofV _ _) (J.ofV _ _) (J.ofV _ _) = T (J.ofV _ _) (J.ofV _ _) (J.ofV _ _)
        rw [← hvec, ← hvec, ← hvec, (ht g hg').1]
    obtain ⟨c₂, hc2⟩ := inv_bilinear_ext hE
      ((T (radial _ r)).compl₁₂ (J.ofV (E.baseChange K)) (J.ofV _)) fun g hg' x y => by
        change T _ (J.ofV _ _) (J.ofV _ _) = T _ (J.ofV _ _) (J.ofV _ _)
        rw [← hvec, ← hvec]
        conv_lhs => rw [← hrad g]
        rw [(ht g hg').1]
    have hc1 := inv_linear_ext hE (T (radial _ r) (radial _ r) ∘ₗ J.ofV (E.baseChange K))
      fun g hg' x => by
        change T _ _ (J.ofV _ _) = T _ _ (J.ofV _ _)
        rw [← hvec]
        conv_lhs => rw [← hrad g]
        rw [(ht g hg').1]
    obtain ⟨d₂, hd2⟩ := inv_bilinear_ext hE
      (β.compl₁₂ (J.ofV (E.baseChange K)) (J.ofV _)) fun g hg' x y => by
        change β (J.ofV _ _) (J.ofV _ _) = β (J.ofV _ _) (J.ofV _ _)
        rw [← hvec, ← hvec, (ht g hg').2.1]
    have hd1 := inv_linear_ext hE (β (radial _ r) ∘ₗ J.ofV (E.baseChange K)) fun g hg' x => by
      change β _ (J.ofV _ _) = β _ (J.ofV _ _)
      rw [← hvec]
      conv_lhs => rw [← hrad g]
      rw [(ht g hg').2.1]
    have hd1' := inv_linear_ext hE (β.flip (radial _ r) ∘ₗ J.ofV (E.baseChange K))
      fun g hg' x => by
        change β (J.ofV _ _) _ = β (J.ofV _ _) _
        rw [← hvec]
        conv_lhs => rw [← hrad g]
        rw [(ht g hg').2.1]
    have he1 := inv_linear_ext hE (μ ∘ₗ J.ofV (E.baseChange K)) fun g hg' x => by
      change μ (J.ofV _ _) = μ (J.ofV _ _)
      rw [← hvec, (ht g hg').2.2]
    have f3 : ∀ x y z, T (J.ofV _ x) (J.ofV _ y) (J.ofV _ z) = c₃ * (E.baseChange K).c x y z :=
      fun x y z => LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hc3 x) y) z
    have f2 : ∀ x y, T (radial _ r) (J.ofV _ x) (J.ofV _ y) = c₂ * (E.baseChange K).B x y :=
      fun x y => LinearMap.congr_fun (LinearMap.congr_fun hc2 x) y
    have f1 : ∀ x, T (radial _ r) (radial _ r) (J.ofV _ x) = 0 := fun x =>
      LinearMap.congr_fun hc1 x
    have g2 : ∀ x y, β (J.ofV _ x) (J.ofV _ y) = d₂ * (E.baseChange K).B x y :=
      fun x y => LinearMap.congr_fun (LinearMap.congr_fun hd2 x) y
    have g1 : ∀ x, β (radial _ r) (J.ofV _ x) = 0 := fun x => LinearMap.congr_fun hd1 x
    have g1' : ∀ x, β (J.ofV _ x) (radial _ r) = 0 := fun x => LinearMap.congr_fun hd1' x
    have m1 : ∀ x, μ (J.ofV _ x) = 0 := fun x => LinearMap.congr_fun he1 x
    refine ⟨![T (radial _ r) (radial _ r) (radial _ r) / 6, c₂ / 2, c₃ / 6,
      β (radial _ r) (radial _ r) / 2, μ (radial _ r) / 3, d₂ / 2], ?_⟩
    rw [psiL_apply, psi_eq hr hb', eq_state ho h3, ← hT, ← hβ, ← hμ]
    -- the tensors agree on the basis
    have e1 : t27 (E.baseChange K) r (T (radial _ r) (radial _ r) (radial _ r) / 6) (c₂ / 2)
        (c₃ / 6) = T := by
      refine (basisK (E := E) b K hr).ext fun i => (basisK (E := E) b K hr).ext fun j =>
        (basisK (E := E) b K hr).ext fun l => ?_
      rw [t27_apply]
      rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;> rcases l with ⟨⟩ | l <;>
        simp only [basis27_inl, basis27_inr]
      · simp only [radial, map_zero, MetricAlgebra.c, hs]; ring
      · rw [f1]; simp [radial, MetricAlgebra.c]
      · rw [hT2 (radial _ r) (J.ofV _ _) (radial _ r), f1]; simp [radial, MetricAlgebra.c]
      · rw [f2]; simp only [radial, J.ofV_re, J.ofV_im, map_zero, LinearMap.zero_apply,
          MetricAlgebra.c, hs]; ring
      · rw [hT1 (J.ofV _ _) (radial _ r), hT2 (radial _ r) (J.ofV _ _), f1]
        simp [radial, MetricAlgebra.c]
      · rw [hT1 (J.ofV _ _) (radial _ r), f2]
        simp only [radial, J.ofV_re, J.ofV_im, map_zero, LinearMap.zero_apply,
          MetricAlgebra.c, hs]; ring
      · rw [hT2 (J.ofV _ _) (J.ofV _ _) (radial _ r), hT1 (J.ofV _ _) (radial _ r), f2]
        simp only [radial, J.ofV_re, J.ofV_im, map_zero,
          MetricAlgebra.c, hs]; ring
      · rw [f3]; simp only [J.ofV_re, J.ofV_im]; ring
    have e2 : β27 (E.baseChange K) r (β (radial _ r) (radial _ r) / 2) (d₂ / 2) = β := by
      refine (basisK (E := E) b K hr).ext fun i => (basisK (E := E) b K hr).ext fun j => ?_
      rw [β27_apply]
      rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;> simp only [basis27_inl, basis27_inr]
      · simp only [radial, map_zero, hs]; ring
      · rw [g1]; simp [radial]
      · rw [g1']; simp [radial]
      · rw [g2]; simp only [J.ofV_re, J.ofV_im]; ring
    have e3 : μ27 (E.baseChange K) r (μ (radial _ r) / 3) = μ := by
      refine (basisK (E := E) b K hr).ext fun i => ?_
      rw [μ27_apply]
      rcases i with ⟨⟩ | i <;> simp only [basis27_inl, basis27_inr]
      · simp only [radial, hs]; ring
      · rw [m1]; simp
    change state (basisK (E := E) b K hr) (t27 (E.baseChange K) r
      (T (radial _ r) (radial _ r) (radial _ r) / 6) (c₂ / 2) (c₃ / 6)) (β27 (E.baseChange K) r
        (β (radial _ r) (radial _ r) / 2) (d₂ / 2))
          (μ27 (E.baseChange K) r (μ (radial _ r) / 3)) = _
    rw [e1, e2, e3]
  · rintro ⟨c, rfl⟩
    rw [psiL_apply, psi_eq hr hb']
    refine ⟨vir_zero_state ho _ _ _, fun g hg => ?_⟩
    refine (fockMap_eq_iff ho (g := extend (E := E.baseChange K) (ext K g)) (extend_isom hE hg)
      (vir_zero_state ho _ _ _)).2 ?_
    obtain ⟨e1, e2, e3⟩ := tens_state ho
      (fun x y z => (t27_symm (E := E.baseChange K) (r := r) (c 0) (c 1) (c 2) x y z).1)
      (fun x y z => (t27_symm (E := E.baseChange K) (r := r) (c 0) (c 1) (c 2) x y z).2)
      (β27 (E.baseChange K) r (c 3) (c 5)) (μ27 (E.baseChange K) r (c 4))
    rw [e1, e2, e3]
    have hA := ext_mem_Aut (K := K) hg
    refine ⟨fun x y z => ?_, fun x y => ?_, fun x => ?_⟩
    · simp only [t27_apply, extend_apply, Aut.form hA, Aut.tensor hA]
    · simp only [β27_apply, extend_apply, Aut.form hA]
    · simp only [μ27_apply, extend_apply]

/-- **Proposition 11.1**. In the rank-27 Heisenberg algebra with the background charge `η` along the
unit the invariant states of weight three form a space of dimension 6 and the invariant primary
states a plane, for every `η`. The plane consists of the states (40) with free `D` and with
`A = 26 t`, `B = -(3 - 12η²) t`, `E = 3ηA`, `F = 2η²A`, `G = ηB`. For `c = 27 - 12η² = 26` the
ratio is `B/A = -1/13`. For real `η` no primary state has a cubic symbol proportional to the
determinant `r³ s³ - (r/2) s q(x,x) + N(x)`. The paper takes `dim V = 26` and `K = ℂ`. -/
theorem IsCarrier.primary_plane (hn : finrank ℝ V = 26) (η : K) :
    finrank K (invStates27 E b K hr) = 6 ∧ finrank K (primary27 E b K hr η) = 2 ∧
      (∀ p, p ∈ primary27 E b K hr η ↔ ∃ t D : K, p = psi (E.baseChange K) (b.baseChange K) hr
        (26 * t) (-(3 - 12 * η ^ 2) * t) D (78 * η * t) (52 * η ^ 2 * t)
          (-η * (3 - 12 * η ^ 2) * t)) ∧
      (27 - 12 * η ^ 2 = 26 → ∀ A B D P F G : K,
        psi (E.baseChange K) (b.baseChange K) hr A B D P F G ∈ primary27 E b K hr η →
          B = -1 / 13 * A) ∧
      ∀ η₀ : ℝ, η = algebraMap ℝ K η₀ → ∀ s D P F G : K, s ≠ 0 →
        psi (E.baseChange K) (b.baseChange K) hr (s * r ^ 3) (s * -(r / 2)) D P F G ∉
          primary27 E b K hr η := by
  have hb' := baseChange_onb (K := K) hb
  have := hE.finite
  have hV := hE.nontrivial
  have hinj := psiL_injective hE hr hb
  have hinv := invStates27_eq hE hr hb
  have hd : finrank K (K ⊗[ℝ] V) = 26 := by rw [Module.finrank_baseChange, hn]
  have : Nontrivial (K ⊗[ℝ] V) := Module.nontrivial_of_finrank_pos (R := K) (by rw [hd]; norm_num)
  have hprim : ∀ A B D P F G : K,
      psi (E.baseChange K) (b.baseChange K) hr A B D P F G ∈ primary27 E b K hr η ↔
        P = 3 * η * A ∧ F = 2 * η ^ 2 * A ∧ G = η * B ∧ (3 - 12 * η ^ 2) * A + 26 * B = 0 :=
    fun A B D P F G => by
      have h := (psi_primary_iff hr hb' (baseChange_trace_zero hE K) η A B D P F G).2
      rw [hd] at h
      refine Iff.trans ⟨fun h1 => h1.2, fun h1 => ⟨?_, h1⟩⟩ h
      rw [hinv]
      exact ⟨![A, B, D, P, F, G], rfl⟩
  have hmem : ∀ p, p ∈ primary27 E b K hr η ↔ ∃ t D : K, p = psi (E.baseChange K) (b.baseChange K)
      hr (26 * t) (-(3 - 12 * η ^ 2) * t) D (78 * η * t) (52 * η ^ 2 * t)
        (-η * (3 - 12 * η ^ 2) * t) := fun p => by
    constructor
    · intro hp
      have h1 := hp.1
      rw [hinv] at h1
      obtain ⟨c, rfl⟩ := h1
      obtain ⟨h1, h2, h3, h4⟩ := (hprim _ _ _ _ _ _).1 hp
      refine ⟨c 0 / 26, c 2, ?_⟩
      have h5 : c 1 = -(3 - 12 * η ^ 2) * (c 0 / 26) := by linear_combination (1 / 26 : K) * h4
      rw [psiL_apply, h1, h2, h3, h5]
      congr 1 <;> ring
    · rintro ⟨t, D, rfl⟩
      exact (hprim _ _ _ _ _ _).2 ⟨by ring, by ring, by ring, by ring⟩
  refine ⟨?_, ?_, hmem, fun hc A B D P F G h => ?_, fun η₀ hη s D P F G hs h => ?_⟩
  · rw [hinv, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  · let L : (Fin 2 → K) →ₗ[K] (Fin 6 → K) :=
      { toFun := fun c => ![26 * c 0, -(3 - 12 * η ^ 2) * c 0, c 1, 78 * η * c 0,
          52 * η ^ 2 * c 0, -η * (3 - 12 * η ^ 2) * c 0]
        map_add' := fun c c' => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun a c => by ext i; fin_cases i <;> simp <;> ring }
    have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun c h => by
      have h0 : 26 * c 0 = 0 := congrFun h 0
      have h1 : c 1 = 0 := congrFun h 2
      funext i
      fin_cases i
      · exact (mul_eq_zero.1 h0).resolve_left (by norm_num)
      · exact h1
    have hr' : primary27 E b K hr η = LinearMap.range (psiL b E hr ∘ₗ L) := by
      ext p
      rw [hmem, LinearMap.mem_range]
      exact ⟨fun ⟨t, D, h⟩ => ⟨![t, D], h.symm⟩, fun ⟨c, h⟩ => ⟨c 0, c 1, h.symm⟩⟩
    have hc : Function.Injective (psiL b E hr ∘ₗ L) := by
      rw [LinearMap.coe_comp]; exact hinj.comp hL
    rw [hr', LinearMap.finrank_range_of_inj hc, Module.finrank_fin_fun]
  · obtain ⟨-, -, -, h4⟩ := (hprim _ _ _ _ _ _).1 h
    linear_combination (1 / 26 : K) * h4 - (1 / 26 : K) * A * hc
  · obtain ⟨-, -, -, h4⟩ := (hprim _ _ _ _ _ _).1 h
    have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
    have h5 : s * r * (η ^ 2 + 3) = 0 := by
      linear_combination (-1 / 4 : K) * h4 + (s * r * (3 - 12 * η ^ 2) / 12) * hr
    have h6 := (mul_eq_zero.1 h5).resolve_left (mul_ne_zero hs hr0)
    rw [hη, ← map_pow, ← map_ofNat (algebraMap ℝ K) 3, ← map_add, map_eq_zero] at h6
    nlinarith [sq_nonneg η₀]

end States

end

end Albert27
