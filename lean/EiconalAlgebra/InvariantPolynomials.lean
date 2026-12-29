/-
"Eiconal Algebras in Dimension Twenty-Six", Proposition 9.1, the algebra of invariant polynomials:
for `ρ = 0` and `n ≥ 3` the polynomials on `V` that are invariant under `Der(J)` form the polynomial
algebra `k[B, C]`.

The paper quotes the Chevalley restriction theorem for the Jordan algebra. Here the restriction to
the plane of a frame `a, b, c` over an algebraically closed field is done by hand, with the Lie
algebra only.

* An invariant polynomial that vanishes on the plane is zero: its derivatives in all directions, of
  every order, vanish on the plane, since `δ_{a,u}` maps the vector `s a + t b` of the plane to a
  multiple of `u`, for `u` in `V₁₂`.
* The restriction of an invariant polynomial to the plane is symmetric in `a, b, c`. For `u` in
  `V₁₂` with `B(u,u) = 18` the derivation `δ_{a,u}` rotates the plane of `a - b` and `u`, and the
  vectors `s c + t (a - b)` and `s c - t (a - b)` lie, up to sign, on one curve along which a
  homogeneous invariant polynomial of degree `d` is a constant multiple of `T^d`.
* A symmetric polynomial on the plane is a polynomial in `B` and `C`, by the theorem on symmetric
  polynomials.

The result descends to the ground field with a linear projection of the algebraic closure onto it.
-/
import EiconalAlgebra.InvariantForms
import EiconalAlgebra.VectorFields
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.TensorProduct.Free

namespace EiconalAlgebra

open Module (Basis finrank)
open MetricAlgebra
open MvPolynomial (C X eval aeval homogeneousComponent)
open TensorProduct

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  {E : EiconalAlgebra k V}

/-! ### The derivations `δ_{a,u}` of a frame -/

namespace Frame

variable (f : Frame E) {u : V} (hu : u ∈ f.U)

include hu

/-- `δ_{a,u} (s a + t b) = (9/4)(t - s) u` for `u` in `V₁₂`. -/
lemma delta_plane (s t : k) : E.delta f.a u (s • f.a + t • f.b) = (9 / 4 * (t - s)) • u := by
  have h1 := f.mem_U.1 hu
  have h2 : E.mul u f.c = -u := by rw [E.comm]; exact mem_neg.1 (f.U_le_neg hu)
  rw [map_add, map_smul, map_smul, f.ha.delta_half hu.1, delta_apply, E.comm u f.b, h1.2, map_smul,
    h1.1, f.mul_ab, h2, E.symm u f.b, f.hb.form_half hu.2, f.form_ab]
  module

/-- `δ_{a,u} (a - b) = -(9/2) u`. -/
lemma delta_sub : E.delta f.a u (f.a - f.b) = -((9 / 2 : k) • u) := by
  have h := f.delta_plane hu 1 (-1)
  rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at h
  rw [h]; module

/-- `δ_{a,u} c = 0`. -/
lemma delta_c : E.delta f.a u f.c = 0 := by
  have h := f.delta_plane hu (-1) (-1)
  rw [f.c_eq, sub_eq_add_neg, ← neg_one_smul k f.a, ← neg_one_smul k f.b, h]; module

/-- `δ_{a,u} u = ¼ B(u,u) (a - b)`. -/
lemma delta_u : E.delta f.a u u = (4⁻¹ * E.B u u) • (f.a - f.b) := by
  have h1 := f.mem_U.1 hu
  have h2 : E.mul f.a f.c = f.b := by
    have := f.rot.rot.mul_ab
    rwa [E.comm] at this
  rw [delta_apply, f.hc.neg_mul_neg (f.U_le_neg hu) (f.U_le_neg hu), h1.1, map_smul,
    f.hc.neg_mul_neg (f.U_le_neg hu) (f.U_le_neg hu), map_neg, map_smul, h2, f.ha.form_half hu.1,
    f.c_eq]
  module

end Frame

/-! ### Polynomials that vanish on the plane of a frame -/

/-- The polynomial `p` is invariant under the derivations `δ_{x,y}`. -/
def DeltaInv [Fintype ι] (E : EiconalAlgebra k V) (b : Basis ι k V) (p : MvPolynomial ι k) : Prop :=
  ∀ x y, lieDer b (E.delta x y) p = 0

section Plane

variable (b : Basis ι k V)

/-- The polynomial `p` vanishes on the plane spanned by the vectors of the frame. -/
def PlaneZero (f : Frame E) (p : MvPolynomial ι k) : Prop :=
  ∀ s t : k, ev b (s • f.a + t • f.b) p = 0

variable {b} {f : Frame E}

omit [CharZero k] in
lemma PlaneZero.rot {p : MvPolynomial ι k} (h : PlaneZero b f p) : PlaneZero b f.rot p := by
  intro s t
  have h1 := h (-t) (s - t)
  rwa [show (-t) • f.a + (s - t) • f.b = s • f.rot.a + t • f.rot.b by
    change _ = s • f.b + t • f.c
    rw [f.c_eq]; module] at h1

variable [Fintype ι]

/-- If `p` and `δ_{a,u} p` vanish on the plane, so does the derivative of `p` in the direction of
`u`, for `u` in `V₁₂`. -/
lemma PlaneZero.dirDer_U {p : MvPolynomial ι k} {u : V} (hu : u ∈ f.U)
    (h : PlaneZero b f (lieDer b (E.delta f.a u) p)) : PlaneZero b f (dirDer b u p) := by
  intro s t
  have h1 := ev_line b (p := dirDer b u p) (x := s • f.a + t • f.b) (y := f.b) (s - t) (fun r => by
    have h2 := h s (t + r)
    rw [ev_lieDer, f.delta_plane hu, dirDer_smul, map_smul, smul_eq_mul, mul_assoc] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_left (by norm_num)
    rw [show s • f.a + t • f.b + r • f.b = s • f.a + (t + r) • f.b by module]
    linear_combination h3) 0
  rwa [zero_smul, add_zero] at h1

/-- If `p` and all `δ_{x,y} p` vanish on the plane, so do all derivatives of `p`. -/
lemma PlaneZero.dirDer {p : MvPolynomial ι k} (h0 : PlaneZero b f p)
    (h : ∀ x y, PlaneZero b f (lieDer b (E.delta x y) p)) (v : V) :
    PlaneZero b f (dirDer b v p) := by
  have ha : PlaneZero b f (EiconalAlgebra.dirDer b f.a p) := fun s t => by
    refine ev_dirDer_line b fun r => ?_
    rw [show s • f.a + t • f.b + r • f.a = (s + r) • f.a + t • f.b by module]
    exact h0 _ _
  have hb : PlaneZero b f (EiconalAlgebra.dirDer b f.b p) := fun s t => by
    refine ev_dirDer_line b fun r => ?_
    rw [show s • f.a + t • f.b + r • f.b = s • f.a + (t + r) • f.b by module]
    exact h0 _ _
  obtain ⟨s', t', u, hu, w, hw, z, hz, rfl⟩ := f.decomp v
  have h1 : PlaneZero b f (EiconalAlgebra.dirDer b u p) := PlaneZero.dirDer_U hu (h _ _)
  have h2 : PlaneZero b f (EiconalAlgebra.dirDer b w p) :=
    (PlaneZero.dirDer_U (f := f.rot) hw (h _ _).rot).rot.rot
  have h3 : PlaneZero b f (EiconalAlgebra.dirDer b z p) :=
    (PlaneZero.dirDer_U (f := f.rot.rot) hz (h _ _).rot.rot).rot
  intro s t
  rw [show s' • f.a + t' • (f.b - f.c) + u + w + z = (s' + t') • f.a + (2 * t') • f.b + u + w + z by
    rw [f.c_eq]; module]
  simp only [dirDer_add, dirDer_smul, map_add, map_smul, ha s t, hb s t, h1 s t, h2 s t, h3 s t,
    smul_zero, add_zero]

/-- An invariant polynomial that vanishes on the plane of a frame is zero. -/
theorem eq_zero_of_planeZero {p : MvPolynomial ι k} (hp : DeltaInv E b p)
    (h : PlaneZero b f p) : p = 0 := by
  have key : ∀ (x : V) (n : ℕ) (W : Submodule k (MvPolynomial ι k)),
      (∀ q ∈ W, PlaneZero b f q) → (∀ q ∈ W, ∀ y z, lieDer b (E.delta y z) q ∈ W) →
      ∀ q ∈ W, ev b 0 ((EiconalAlgebra.dirDer b x)^[n] q) = 0 := by
    intro x n
    induction n with
    | zero =>
      intro W h1 _ q hq
      have := h1 q hq 0 0
      rwa [zero_smul, zero_smul, zero_add] at this
    | succ n ih =>
      intro W h1 h2 q hq
      rw [Function.iterate_succ_apply]
      refine ih (Submodule.span k {r | ∃ q ∈ W, ∃ v, EiconalAlgebra.dirDer b v q = r}) ?_ ?_ _
        (Submodule.subset_span ⟨q, hq, x, rfl⟩)
      · intro r hr
        induction hr using Submodule.span_induction with
        | mem r hr =>
          obtain ⟨q, hq, v, rfl⟩ := hr
          exact (h1 q hq).dirDer (fun y z => h1 _ (h2 q hq y z)) v
        | zero => exact fun s t => map_zero _
        | add r r' _ _ hr hr' => exact fun s t => by rw [map_add, hr s t, hr' s t, add_zero]
        | smul a r _ hr => exact fun s t => by rw [map_smul, hr s t, smul_zero]
      · intro r hr y z
        induction hr using Submodule.span_induction with
        | mem r hr =>
          obtain ⟨q, hq, v, rfl⟩ := hr
          rw [lieDer_dirDer]
          exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, h2 q hq y z, v, rfl⟩)
            (Submodule.subset_span ⟨q, hq, _, rfl⟩)
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add r r' _ _ hr hr' => rw [map_add]; exact Submodule.add_mem _ hr hr'
        | smul a r _ hr => rw [Derivation.map_smul]; exact Submodule.smul_mem _ _ hr
  refine eq_zero_of_iterate b fun x n => key x n (Submodule.span k {p}) ?_ ?_ p
    (Submodule.mem_span_singleton_self p)
  · intro q hq s t
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hq
    rw [map_smul, h s t, smul_zero]
  · intro q hq y z
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hq
    rw [Derivation.map_smul, hp y z, smul_zero]
    exact Submodule.zero_mem _

/-! ### The restriction to the plane is symmetric -/

/-- A homogeneous invariant polynomial takes the same value at `s c + t (a - b)` and at
`s c - t (a - b)`. -/
lemma DeltaInv.symm_homogeneous {p : MvPolynomial ι k} {d : ℕ} (hp : DeltaInv E b p)
    (hd : p.IsHomogeneous d) {i : k} (hi : i * i = -1) {u : V} (hu : u ∈ f.U) (huu : E.B u u = 18)
    (s t : k) : ev b (s • f.c + t • (f.a - f.b)) p = ev b (s • f.c - t • (f.a - f.b)) p := by
  obtain ⟨y, hy⟩ : ∃ y, y = s • f.c := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (t / 2) • (f.a - f.b + i • u) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (t / 2) • (f.a - f.b - i • u) := ⟨_, rfl⟩
  have ey : E.delta f.a u y = 0 := by rw [hy, map_smul, f.delta_c hu, smul_zero]
  have ez : E.delta f.a u z = (9 / 2 * i) • z := by
    rw [hz, map_smul, map_add, map_smul, f.delta_sub hu, f.delta_u hu, huu]
    linear_combination (norm := module) (-(t / 2) * (9 / 2) * hi) • u
  have ew : E.delta f.a u w = -((9 / 2 * i) • w) := by
    rw [hw, map_smul, map_sub, map_smul, f.delta_sub hu, f.delta_u hu, huu]
    linear_combination (norm := module) (-(t / 2) * (9 / 2) * hi) • u
  have key : Polynomial.X * Polynomial.derivative (curve b w y z p) =
      (d : Polynomial k) * curve b w y z p := by
    refine Polynomial.funext fun r => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_X, curve_derivative, Polynomial.eval_mul, curve_eval,
      Polynomial.eval_natCast, ← ev_dirDer_self b hd]
    have h1 := congrArg (ev b (w + r • y + r ^ 2 • z)) (hp f.a u)
    rw [ev_lieDer, map_zero] at h1
    have h2 : r • (y + (2 * r) • z) = (w + r • y + r ^ 2 • z) +
        (2 / 9 * -i) • E.delta f.a u (w + r • y + r ^ 2 • z) := by
      rw [map_add, map_add, map_smul, map_smul, ey, ez, ew]
      linear_combination (norm := module) hi • (r ^ 2 • z - w)
    generalize E.delta f.a u (w + r • y + r ^ 2 • z) = v at h1 h2
    generalize w + r • y + r ^ 2 • z = x at h1 h2
    have h3 := congrArg (fun v => ev b x (EiconalAlgebra.dirDer b v p)) h2
    simp only [dirDer_smul, dirDer_add, map_smul, map_add, smul_eq_mul] at h3 ⊢
    linear_combination h3 + (2 / 9 * -i) * h1
  have h1 : curve b w y z p = Polynomial.C ((curve b w y z p).coeff d) * Polynomial.X ^ d := by
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have h2 := congrArg (fun q => Polynomial.coeff q n) key
    simp only [Polynomial.coeff_natCast_mul] at h2
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
      have h3 : (n : k) * (curve b w y z p).coeff n = d * (curve b w y z p).coeff n := by
        rw [← h2]
        cases n with
        | zero => simp
        | succ n => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
      have h4 : ((n : k) - d) * (curve b w y z p).coeff n = 0 := by linear_combination h3
      exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (Nat.cast_injective.ne h))
  have e1 : ev b (s • f.c + t • (f.a - f.b)) p = (curve b w y z p).coeff d := by
    have h2 := curve_eval b w y z 1 p
    rw [h1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      mul_one] at h2
    rw [h2]
    refine congrArg (fun v => ev b v p) ?_
    rw [hw, hy, hz]; module
  have e2 : (-1) ^ d * ev b (s • f.c - t • (f.a - f.b)) p =
      (-1) ^ d * (curve b w y z p).coeff d := by
    have h2 := curve_eval b w y z (-1) p
    rw [h1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h2
    rw [← ev_smul b hd, mul_comm, h2]
    refine congrArg (fun v => ev b v p) ?_
    rw [hw, hy, hz]; module
  rw [e1, mul_left_cancel₀ (pow_ne_zero d (neg_ne_zero.2 one_ne_zero)) e2]

omit [CharZero k] in
lemma DeltaInv.component {p : MvPolynomial ι k} (hp : DeltaInv E b p) (d : ℕ) :
    DeltaInv E b (homogeneousComponent d p) := fun x y => lieDer_component b _ (hp x y) d

/-- The value of `p` at `r₀ a + r₁ b + r₂ c`. -/
noncomputable def planeVal (b : Basis ι k V) (f : Frame E) (p : MvPolynomial ι k) (r₀ r₁ r₂ : k) :
    k := ev b (r₀ • f.a + r₁ • f.b + r₂ • f.c) p

variable [IsAlgClosed k] [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0)
  (hn : 3 ≤ finrank k V)

include h0 hn

lemma DeltaInv.symm_plane {p : MvPolynomial ι k} (hp : DeltaInv E b p) (f : Frame E) (s t : k) :
    ev b (s • f.c + t • (f.a - f.b)) p = ev b (s • f.c - t • (f.a - f.b)) p := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 2) (by norm_num)
  have h1 := f.finrank_U hB h0
  obtain ⟨z, hz, hzz⟩ := Good.exists_ne (E := E) (S := f.U) (fun x hx h => f.U_nondeg hB hx h)
    (by omega)
  obtain ⟨u, hu, huu⟩ := exists_form_eq hz hzz 18
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ => (hp.component d).symm_homogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous d p) (by rw [← sq, hi]) hu huu s t

/-- The restriction of an invariant polynomial to the plane does not change if the first two vectors
of the frame are exchanged. -/
lemma DeltaInv.planeVal_swap {p : MvPolynomial ι k} (hp : DeltaInv E b p) (f : Frame E)
    (x y z : k) : planeVal b f p x y z = planeVal b f p y x z := by
  have h := hp.symm_plane hB h0 hn f (z - (x + y) / 2) ((x - y) / 2)
  rw [planeVal, planeVal, show x • f.a + y • f.b + z • f.c =
      (z - (x + y) / 2) • f.c + ((x - y) / 2) • (f.a - f.b) by rw [f.c_eq]; module, h,
    show (z - (x + y) / 2) • f.c - ((x - y) / 2) • (f.a - f.b) = y • f.a + x • f.b + z • f.c by
      rw [f.c_eq]; module]

lemma DeltaInv.planeVal_swap' {p : MvPolynomial ι k} (hp : DeltaInv E b p) (f : Frame E)
    (x y z : k) : planeVal b f p x y z = planeVal b f p x z y := by
  have h := hp.planeVal_swap hB h0 hn f.rot y z x
  have e : ∀ y z, planeVal b f.rot p y z x = planeVal b f p x y z := fun y z => by
    rw [planeVal, planeVal]
    refine congrArg (fun v => ev b v p) ?_
    change y • f.b + z • f.c + x • f.a = x • f.a + y • f.b + z • f.c
    abel
  rwa [e, e] at h

omit h0 hn [IsAlgClosed k] [FiniteDimensional k V] [CharZero k] in
omit [Fintype ι] in
/-- The restriction of a polynomial to the plane, as a polynomial in the three coefficients. -/
lemma exists_restrict (f : Frame E) (p : MvPolynomial ι k) :
    ∃ q : MvPolynomial (Fin 3) k, ∀ r, eval r q = planeVal b f p (r 0) (r 1) (r 2) := by
  refine ⟨aeval (fun i => C (b.repr f.a i) * X 0 + C (b.repr f.b i) * X 1 + C (b.repr f.c i) * X 2)
    p, fun r => ?_⟩
  rw [planeVal]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, ev_X, MvPolynomial.aeval_X]
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring

/-- The restriction of an invariant polynomial to the plane is a polynomial in the elementary
symmetric functions of the coefficients. -/
lemma DeltaInv.exists_esymm {p : MvPolynomial ι k} (hp : DeltaInv E b p) (f : Frame E) :
    ∃ g : MvPolynomial (Fin 3) k, ∀ x y z, planeVal b f p x y z =
      eval ![x + y + z, x * y + x * z + y * z, x * y * z] g := by
  obtain ⟨q, hq⟩ := exists_restrict (b := b) f p
  have h1 : q.IsSymmetric := by
    intro σ
    refine MvPolynomial.funext fun r => ?_
    rw [MvPolynomial.eval_rename, hq, hq]
    have key : ∀ i j l : Fin 3, i ≠ j → j ≠ l → i ≠ l →
        planeVal b f p (r i) (r j) (r l) = planeVal b f p (r 0) (r 1) (r 2) := by
      have s1 := hp.planeVal_swap hB h0 hn f
      have s2 := hp.planeVal_swap' hB h0 hn f
      intro i j l
      fin_cases i <;> fin_cases j <;> fin_cases l <;> intro h1 h2 h3 <;>
        first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact absurd rfl h3
        | rfl
        | exact s1 _ _ _
        | exact s2 _ _ _
        | exact (s1 _ _ _).trans (s2 _ _ _)
        | exact (s2 _ _ _).trans (s1 _ _ _)
        | exact (s1 _ _ _).trans ((s2 _ _ _).trans (s1 _ _ _))
    exact key _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide))
  obtain ⟨g, hg⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin 3) k (n := 3) (by simp) ⟨q, h1⟩
  have h2 := congrArg Subtype.val hg
  rw [MvPolynomial.esymmAlgHom_apply] at h2
  refine ⟨g, fun x y z => ?_⟩
  have h3 := hq ![x, y, z]
  rw [← show _ = q from h2] at h3
  refine h3.symm.trans ?_
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe,
    RingHom.coe_coe, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun v => aeval v g) (funext fun i => ?_)
  have e2 : (Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  have e3 : (Finset.powersetCard 3 (Finset.univ : Finset (Fin 3))) = {{0, 1, 2}} := by decide
  fin_cases i
  · simp [Fin.sum_univ_three]
  · simp only [MvPolynomial.esymm, Fin.mk_one, Nat.reduceAdd, e2]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [add_assoc]
  · simp [MvPolynomial.esymm, e3, mul_assoc]

end Plane

/-! ### The polynomials `B` and `C` -/

section Forms

variable (E) (b : Basis ι k V) [Fintype ι]

/-- The quadratic form `B(x,x)` as a polynomial in the coordinates of the basis `b`. -/
noncomputable def formPoly : MvPolynomial ι k :=
  ∑ i, ∑ j, C (E.B (b i) (b j)) * (X i * X j)

/-- The cubic form `C(x) = ⅓ c(x,x,x)` as a polynomial in the coordinates of the basis `b`. -/
noncomputable def cubicPoly : MvPolynomial ι k :=
  C 3⁻¹ * ∑ i, ∑ j, ∑ l, C (E.c (b i) (b j) (b l)) * (X i * X j * X l)

omit [CharZero k] in
@[simp] lemma ev_formPoly (x : V) : ev b x (formPoly E b) = E.B x x := by
  have h : E.B x x = E.B (∑ i, b.repr x i • b i) (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
  rw [h, formPoly]
  simp only [map_sum, map_smul, map_mul, ev_X, ev_C, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [E.symm]; ring

omit [CharZero k] in
@[simp] lemma ev_cubicPoly (x : V) : ev b x (cubicPoly E b) = E.C x := by
  have h : E.C x = 3⁻¹ * E.B (E.mul (∑ i, b.repr x i • b i) (∑ i, b.repr x i • b i))
    (∑ i, b.repr x i • b i) := by rw [b.sum_repr, C_def]
  rw [h, cubicPoly, map_mul, ev_C]
  congr 1
  simp only [map_sum, map_smul, map_mul, ev_X, ev_C, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, c]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  have h1 : E.c (b i) (b j) (b l) = E.c (b l) (b j) (b i) := by
    rw [E.c_swap, E.c_rot, E.c_swap, E.c_swap', E.c_swap]
  simp only [c] at h1
  rw [h1]; ring

lemma ev_dirDer_formPoly (x v : V) : ev b x (dirDer b v (formPoly E b)) = 2 * E.B x v := by
  have h1 : curve b x v 0 (formPoly E b) = Polynomial.C (E.B x x) +
      Polynomial.C (2 * E.B x v) * Polynomial.X + Polynomial.C (E.B v v) * Polynomial.X ^ 2 := by
    refine Polynomial.funext fun r => ?_
    rw [curve_eval, ev_formPoly]
    simp [E.symm v x]
    ring
  have h2 := curve_derivative b x v 0 0 (formPoly E b)
  rw [h1] at h2
  simpa using h2.symm

lemma ev_dirDer_cubicPoly (x v : V) :
    ev b x (dirDer b v (cubicPoly E b)) = E.B (E.mul x x) v := by
  have h1 : curve b x v 0 (cubicPoly E b) = Polynomial.C (E.C x) +
      Polynomial.C (E.B (E.mul x x) v) * Polynomial.X +
      Polynomial.C (E.c x v v) * Polynomial.X ^ 2 +
      Polynomial.C (E.C v) * Polynomial.X ^ 3 := by
    refine Polynomial.funext fun r => ?_
    rw [curve_eval, ev_cubicPoly, smul_zero, add_zero, MetricAlgebra.C_add_smul]
    simp [c]
    ring
  have h2 := curve_derivative b x v 0 0 (cubicPoly E b)
  rw [h1] at h2
  simpa using h2.symm

end Forms

/-! ### The algebra of invariant polynomials -/

section Invariant

variable (E) (b : Basis ι k V) [Fintype ι]

omit [CharZero k] in
/-- The algebra of the polynomials on `V` that are invariant under `ker D_c`, which is `Der(J)`
restricted to `V` by Theorem 7.1; see `mem_invPoly_iff`. An operator `A` acts on polynomials by the
derivative along `x ↦ A x`. -/
noncomputable def invPoly : Subalgebra k (MvPolynomial ι k) where
  carrier := {p | ∀ A ∈ E.kerDefect, lieDer b A p = 0}
  mul_mem' hp hq A hA := by
    rw [Derivation.leibniz, hp A hA, hq A hA, smul_zero, smul_zero, add_zero]
  add_mem' hp hq A hA := by rw [map_add, hp A hA, hq A hA, add_zero]
  algebraMap_mem' a A _ := MvPolynomial.derivation_C _ a

variable {E}

lemma formPoly_mem : formPoly E b ∈ invPoly E b := by
  intro A hA
  refine eq_of_ev b fun x => ?_
  rw [ev_lieDer, ev_dirDer_formPoly, map_zero]
  have h := mem_so.1 hA.1 x x
  rw [E.symm (A x) x] at h
  linear_combination h

variable [FiniteDimensional k V] (hB : E.B.Nondegenerate)

include hB

omit [FiniteDimensional k V] in
lemma cubicPoly_mem : cubicPoly E b ∈ invPoly E b := by
  intro A hA
  refine eq_of_ev b fun x => ?_
  rw [ev_lieDer, ev_dirDer_cubicPoly, map_zero]
  have h1 := mem_so.1 hA.1 (E.mul x x) x
  rw [(Dc_eq_zero_iff _ hB hA.1).1 hA.2, E.comm (A x) x, map_add, LinearMap.add_apply,
    E.mul_adj x (A x) x, E.symm (A x)] at h1
  linear_combination (1 / 3 : k) * h1

omit [FiniteDimensional k V] in
lemma deltaInv_of_mem {p : MvPolynomial ι k} (hp : p ∈ invPoly E b) : DeltaInv E b p :=
  fun x y => hp _ (delta_mem_kerDefect hB x y)

omit [FiniteDimensional k V] in
lemma aeval_mem_invPoly (G : MvPolynomial (Fin 2) k) :
    aeval ![formPoly E b, cubicPoly E b] G ∈ invPoly E b := by
  have h : aeval ![formPoly E b, cubicPoly E b] G ∈
      (aeval (R := k) ![formPoly E b, cubicPoly E b]).range := ⟨G, rfl⟩
  rw [← Algebra.adjoin_range_eq_range_aeval] at h
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact formPoly_mem b
  · exact cubicPoly_mem b hB

/-- The invariance in `invPoly` is invariance under the derivations of `J`, which map `V` to
itself. -/
theorem mem_invPoly_iff (h2 : 2 ≤ finrank k V) (p : MvPolynomial ι k) :
    p ∈ invPoly E b ↔ ∀ D ∈ Der k E.J, lieDer b (J.imL E ∘ₗ D ∘ₗ J.ofV E) p = 0 := by
  refine ⟨fun h D hD => h _ (derEquiv hB h2 ⟨D, hD⟩).2, fun h A hA => ?_⟩
  have h1 := h _ (extend_mem_Der hB hA)
  have h2 : J.imL E ∘ₗ (J.ofV E ∘ₗ A ∘ₗ J.imL E) ∘ₗ J.ofV E = A := by ext x; simp
  rwa [h2] at h1

section Closed

variable [IsAlgClosed k] (h0 : E.rho hB = 0) (hn : 3 ≤ finrank k V)

include h0 hn

omit [CharZero k] [FiniteDimensional k V] [IsAlgClosed k] hB h0 hn in
lemma ev_aeval (x : V) (G : MvPolynomial (Fin 2) k) :
    ev b x (aeval ![formPoly E b, cubicPoly E b] G) = eval ![E.B x x, E.C x] G := by
  rw [MvPolynomial.comp_aeval_apply, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe]
  refine congrArg (fun v => aeval v G) (funext fun i => ?_)
  fin_cases i <;> simp

omit [Fintype ι] [FiniteDimensional k V] [IsAlgClosed k] hB h0 hn in
/-- `B` and `C` on the plane of a frame. -/
lemma form_plane (f : Frame E) (x y z : k) (h : x + y + z = 0) :
    E.B (x • f.a + y • f.b + z • f.c) (x • f.a + y • f.b + z • f.c) =
        -18 * (x * y + x * z + y * z) ∧
      E.C (x • f.a + y • f.b + z • f.c) = 27 * (x * y * z) := by
  have h1 := f.form_ab
  have h2 : E.B f.b f.c = -3 := f.rot.form_ab
  have h3 : E.B f.c f.a = -3 := f.rot.rot.form_ab
  have m2 : E.mul f.b f.c = f.a := f.rot.mul_ab
  have m3 : E.mul f.c f.a = f.b := f.rot.rot.mul_ab
  obtain rfl : z = -x - y := by linear_combination h
  constructor
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2,
      h3, E.symm f.b f.a, E.symm f.c f.b, E.symm f.a f.c, f.ha.form, f.hb.form, f.hc.form]
    ring
  · simp only [C_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      f.mul_ab, m2, m3, f.ha.2, f.hb.2, f.hc.2, E.comm f.b f.a, E.comm f.c f.b, E.comm f.a f.c,
      h1, h2, h3, E.symm f.b f.a, E.symm f.c f.b, E.symm f.a f.c, f.ha.form, f.hb.form, f.hc.form]
    ring

/-- Over an algebraically closed field every polynomial invariant under the `δ_{x,y}` is a
polynomial in `B` and `C`. -/
theorem exists_of_deltaInv {p : MvPolynomial ι k} (hp : DeltaInv E b p) :
    ∃ G : MvPolynomial (Fin 2) k, p = aeval ![formPoly E b, cubicPoly E b] G := by
  obtain ⟨f⟩ := exists_frame hB h0 (by omega)
  obtain ⟨g, hg⟩ := hp.exists_esymm hB h0 hn f
  refine ⟨aeval ![0, MvPolynomial.C (-(1 / 18) : k) * X 0, MvPolynomial.C (1 / 27 : k) * X 1] g,
    sub_eq_zero.1 ?_⟩
  refine eq_zero_of_planeZero (b := b) (f := f) (fun x y => ?_) fun s t => ?_
  · rw [map_sub, hp x y, deltaInv_of_mem b hB (aeval_mem_invPoly b hB _) x y, sub_zero]
  · have e : s • f.a + t • f.b = (s - (s + t) / 3) • f.a + (t - (s + t) / 3) • f.b +
        (-((s + t) / 3)) • f.c := by rw [f.c_eq]; module
    have h3 : (s - (s + t) / 3) + (t - (s + t) / 3) + (-((s + t) / 3)) = 0 := by ring
    have h1 := hg (s - (s + t) / 3) (t - (s + t) / 3) (-((s + t) / 3))
    obtain ⟨h4, h5⟩ := form_plane (E := E) f _ _ _ h3
    rw [planeVal, ← e] at h1
    rw [← e] at h4 h5
    rw [map_sub, h1, ev_aeval, h4, h5, sub_eq_zero, ← MvPolynomial.coe_aeval_eq_eval,
      ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe,
      MvPolynomial.comp_aeval_apply]
    refine congrArg (fun v => aeval v g) (funext fun i => ?_)
    fin_cases i
    · simpa using h3
    · simp
    · simp

/-- Over an algebraically closed field there is no relation between `B` and `C`. -/
theorem eq_zero_of_aeval {G : MvPolynomial (Fin 2) k}
    (hG : aeval ![formPoly E b, cubicPoly E b] G = 0) : G = 0 := by
  obtain ⟨f⟩ := exists_frame hB h0 (by omega)
  refine MvPolynomial.funext fun y => ?_
  obtain ⟨r, hr⟩ : ∃ r : k, r ^ 3 - y 0 / 18 * r - y 1 / 27 = 0 := by
    have hd : (Polynomial.X ^ 3 - Polynomial.C (y 0 / 18) * Polynomial.X -
        Polynomial.C (y 1 / 27) : Polynomial k).degree = 3 := by compute_degree!
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ (by rw [hd]; norm_num)
    exact ⟨r, by simpa [Polynomial.IsRoot] using hr⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (y 0 / 18 * 4 - 3 * r ^ 2) (n := 2) (by norm_num)
  obtain ⟨h1, h2⟩ := form_plane (E := E) f r ((s - r) / 2) (-(s + r) / 2) (by ring)
  have h3 := congrArg (ev b (r • f.a + ((s - r) / 2) • f.b + (-(s + r) / 2) • f.c)) hG
  rw [ev_aeval, h1, h2, map_zero] at h3
  rw [map_zero, ← h3]
  refine congrArg (fun v => eval v G) (funext fun i => ?_)
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    linear_combination (-9 / 2 : k) * hs
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (27 / 4 * r) * hs - 27 * hr

end Closed

/-! ### Descent to the ground field -/

section Descent

variable (K : Type*) [Field K] [Algebra k K]

omit [CharZero k] [FiniteDimensional k V] hB [Fintype ι] in
lemma ev_map (x : V) (p : MvPolynomial ι k) :
    ev (Algebra.TensorProduct.basis K b) (1 ⊗ₜ x) (MvPolynomial.map (algebraMap k K) p) =
      algebraMap k K (ev b x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.map_X, ev_X, ev_X]
    simp

omit [CharZero k] [FiniteDimensional k V] hB in
lemma lieDer_map (A : Module.End k V) (p : MvPolynomial ι k) :
    lieDer (Algebra.TensorProduct.basis K b) (A.baseChange K)
      (MvPolynomial.map (algebraMap k K) p) = MvPolynomial.map (algebraMap k K) (lieDer b A p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz, hp, lieDer_X, lieDer_X]
    simp

omit [FiniteDimensional k V] hB in
lemma deltaInv_map {p : MvPolynomial ι k} (hp : DeltaInv E b p) :
    DeltaInv (E.baseChange K) (Algebra.TensorProduct.basis K b)
      (MvPolynomial.map (algebraMap k K) p) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  intro x y
  induction x with
  | add x x' hx hx' => rw [delta_add_left, lieDer_add, hx, hx', add_zero]
  | tmul a x =>
  induction y with
  | add x x' hx hx' => rw [delta_add_right, lieDer_add, hx, hx', add_zero]
  | tmul c y => rw [baseChange_delta, lieDer_smul, lieDer_map, hp x y, map_zero, smul_zero]

omit [FiniteDimensional k V] hB in
lemma formPoly_map : formPoly (E.baseChange K) (Algebra.TensorProduct.basis K b) =
    MvPolynomial.map (algebraMap k K) (formPoly E b) := by
  simp [formPoly]

omit [FiniteDimensional k V] hB in
lemma cubicPoly_map : cubicPoly (E.baseChange K) (Algebra.TensorProduct.basis K b) =
    MvPolynomial.map (algebraMap k K) (cubicPoly E b) := by
  have h3 : (3 : K)⁻¹ = algebraMap k K 3⁻¹ := by rw [map_inv₀, map_ofNat]
  rw [cubicPoly, cubicPoly, h3]
  simp only [c, Algebra.TensorProduct.basis_apply, baseChange_mul_tmul, baseChange_B_tmul, mul_one,
    map_mul, map_sum, MvPolynomial.map_C, MvPolynomial.map_X]

omit [CharZero k] [Fintype ι] [FiniteDimensional k V] hB in
/-- A polynomial over `k` that is a polynomial in `f₀, f₁` over an extension of `k` is one over
`k`. -/
lemma exists_descent {f : Fin 2 → MvPolynomial ι k} {p : MvPolynomial ι k}
    (h : ∃ G : MvPolynomial (Fin 2) K, MvPolynomial.map (algebraMap k K) p =
      aeval (fun i => MvPolynomial.map (algebraMap k K) (f i)) G) :
    ∃ G : MvPolynomial (Fin 2) k, p = aeval f G := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k K)
    (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
  have h1 : ∀ x : k, π (algebraMap k K x) = x := fun x => LinearMap.congr_fun hπ x
  refine ⟨∑ m ∈ G.support, MvPolynomial.monomial m (π (G.coeff m)), ?_⟩
  ext n
  have h2 := congrArg (fun q : MvPolynomial ι K => π (q.coeff n)) hG
  simp only [MvPolynomial.coeff_map, h1] at h2
  rw [h2, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.coeff_sum, map_sum, map_sum,
    MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_C_mul]
  have h3 : ∏ i, MvPolynomial.map (algebraMap k K) (f i) ^ m i =
      MvPolynomial.map (algebraMap k K) (∏ i, f i ^ m i) := by simp
  rw [h3, MvPolynomial.coeff_map, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end Descent

variable (h0 : E.rho hB = 0) (hn : 3 ≤ finrank k V)

include h0 hn

/-- Proposition 9.1, the algebra of invariant polynomials: if `ρ = 0` and `n ≥ 3`, the algebra of
the polynomials on `V` invariant under `Der(J)` is generated by `B` and `C`. -/
theorem invPoly_eq_adjoin : invPoly E b = Algebra.adjoin k {formPoly E b, cubicPoly E b} := by
  have hr : Set.range ![formPoly E b, cubicPoly E b] = {formPoly E b, cubicPoly E b} := by
    simp [Matrix.range_cons, Set.pair_comm]
  rw [← hr, Algebra.adjoin_range_eq_range_aeval]
  refine le_antisymm (fun p hp => ?_) ?_
  · let K := AlgebraicClosure k
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    obtain ⟨G, hG⟩ := exists_of_deltaInv (Algebra.TensorProduct.basis K b)
      (baseChange_nondegenerate K hB) (baseChange_rho_eq_zero K hB h0)
      (by rw [finrank_baseChange]; exact hn) (deltaInv_map b K (deltaInv_of_mem b hB hp))
    obtain ⟨G', hG'⟩ := exists_descent (f := ![formPoly E b, cubicPoly E b]) K ⟨G, by
      rw [hG, formPoly_map, cubicPoly_map]
      refine congrArg (fun v => aeval v G) (funext fun i => ?_)
      fin_cases i <;> rfl⟩
    exact ⟨G', hG'.symm⟩
  · rintro _ ⟨G, rfl⟩
    exact aeval_mem_invPoly b hB G

/-- Proposition 9.1: if `ρ = 0` and `n ≥ 3`, the polynomials `B` and `C` are algebraically
independent. So the algebra of invariant polynomials is the polynomial algebra `k[B, C]`. -/
theorem algebraicIndependent_form_cubic :
    AlgebraicIndependent k ![formPoly E b, cubicPoly E b] := by
  rw [algebraicIndependent_iff]
  intro G hG
  let K := AlgebraicClosure k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h1 := eq_zero_of_aeval (Algebra.TensorProduct.basis K b)
    (baseChange_nondegenerate K hB) (baseChange_rho_eq_zero K hB h0)
    (by rw [finrank_baseChange]; exact hn) (G := MvPolynomial.map (algebraMap k K) G) (by
      have h2 := congrArg (MvPolynomial.map (σ := ι) (algebraMap k K)) hG
      rw [map_zero, MvPolynomial.map_aeval] at h2
      rw [formPoly_map, cubicPoly_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← h2]
      refine congrArg₂ (fun φ v => MvPolynomial.eval₂ φ v G) ?_ (funext fun i => ?_)
      · ext x; simp
      · fin_cases i <;> rfl)
  exact MvPolynomial.map_injective _ (algebraMap k K).injective (by rw [h1, map_zero])

end Invariant

end EiconalAlgebra
