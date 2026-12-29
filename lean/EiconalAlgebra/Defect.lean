/-
"Eiconal Algebras in Dimension Twenty-Six", Section 7: the cubic defect `D_c` (Definition 7.1),
derivations of `J`, and Theorem 7.1.

The paper shows that a derivation of `J` preserves the trace-zero space with an automorphism over
the dual numbers and the generic minimal polynomial. The proof here is direct. Write
`D x = α(x) e + A x` for `x` in `V`. Applying `D` to `x∘x` and to `x∘(x⋆x)` and using (10) gives
`3 α(x) x⋆x + B(x, A x) x = 0`. If `α ≠ 0`, then `x⋆x` is a multiple of `x` when `α(x) ≠ 0`, and
(E) turns this into `B(x, x) = ⅔ γ(x)²` for a linear form `γ`, which is impossible when `B` is
nondegenerate and `dim V ≥ 2`. So `α = 0`, and then `A` is skew and a derivation of `⋆`.
-/
import EiconalAlgebra.Curvature

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-! ### Derivations of a nonassociative algebra -/

/-- The Lie algebra of derivations of a nonassociative algebra: the linear maps `D` with
`D(x y) = D(x) y + x D(y)`. -/
def Der (k A : Type*) [Field k] [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A]
    [SMulCommClass k A A] : LieSubalgebra k (Module.End k A) where
  carrier := {D | ∀ x y, D (x * y) = D x * y + x * D y}
  add_mem' {D D'} h h' x y := by
    simp only [LinearMap.add_apply, h x y, h' x y, add_mul, mul_add]; abel
  zero_mem' x y := by simp
  smul_mem' a D h x y := by
    simp only [LinearMap.smul_apply, h x y, smul_add, smul_mul_assoc, mul_smul_comm]
  lie_mem' {D D'} h h' x y := by
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, h x y, h' x y, map_add,
      h _ _, h' _ _, sub_mul, mul_sub]
    abel

lemma mem_Der {A : Type*} [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A]
    [SMulCommClass k A A] {D : Module.End k A} :
    D ∈ Der k A ↔ ∀ x y, D (x * y) = D x * y + x * D y := Iff.rfl

/-- In a commutative Jordan algebra the commutator of two multiplications is a derivation. -/
theorem lie_mulLeft_mem_Der {A : Type*} [NonAssocCommRing A] [Module k A] [IsScalarTower k A A]
    [SMulCommClass k A A] [IsCommJordan A] [NeZero (6 : k)] (a b : A) :
    ⁅LinearMap.mulLeft k a, LinearMap.mulLeft k b⁆ ∈ Der k A := by
  have key : ∀ a b c d : A, a * ((b * c) * d) + b * ((c * a) * d) + c * ((a * b) * d) =
      (b * c) * (a * d) + (c * a) * (b * d) + (a * b) * (c * d) := by
    intro a b c d
    have h := DFunLike.congr_fun (two_nsmul_lie_lmul_lmul_add_add_eq_zero a b c) d
    have h' : (2 : k) • (a * ((b * c) * d) - (b * c) * (a * d) + (b * ((c * a) * d) -
        (c * a) * (b * d)) + (c * ((a * b) * d) - (a * b) * (c * d))) = (2 : k) • (0 : A) := by
      rw [smul_zero, ofNat_smul_eq_nsmul k 2]
      exact h
    have h2 := smul_right_injective A two_ne h'
    rw [← sub_eq_zero, ← h2]; abel
  intro c d
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply]
  have h1 := key a c d b
  have h2 := key b c d a
  have e1 : (c * d) * (a * b) + (d * a) * (c * b) + (a * c) * (d * b) =
      (c * d) * (b * a) + (d * b) * (c * a) + (b * c) * (d * a) := by
    rw [mul_comm (d * a) (c * b), mul_comm (a * c) (d * b), mul_comm a b, mul_comm c b,
      mul_comm a c]; abel
  rw [← h1, ← h2, mul_comm (c * d) b, mul_comm d a, mul_comm (a * d) b, mul_comm d (_ * b),
    mul_comm (a * c) b, mul_comm (c * d) a, mul_comm d b, mul_comm (b * d) a, mul_comm d (_ * a),
    mul_comm (b * c) a] at e1
  rw [sub_mul, mul_sub]
  linear_combination (norm := module) (1 : k) • e1

variable (E : EiconalAlgebra k V)

/-! ### The cubic defect -/

namespace MetricAlgebra

variable (E : MetricAlgebra k V)

/-- Trilinear forms on `V`. `Sym³ V*` is the space of the symmetric ones. -/
abbrev Tri (_ : MetricAlgebra k V) : Type _ := V →ₗ[k] V →ₗ[k] V →ₗ[k] k

/-- The cubic tensor `c` as a trilinear form. -/
def cTri : E.Tri := E.mul.compr₂ E.B

lemma cTri_apply (x y z : V) : E.cTri x y z = E.c x y z := rfl

/-- Definition 7.1: `(D_c A)(x,y,z) = c(Ax,y,z) + c(x,Ay,z) + c(x,y,Az)`. The formula makes sense
for every operator `A`; the paper uses it on `so(V, B)`, see `DcSo`. -/
def Dc : Module.End k V →ₗ[k] E.Tri where
  toFun A := E.cTri ∘ₗ A + (E.cTri.flip ∘ₗ A).flip + E.cTri.compr₂ (LinearMap.dualMap A)
  map_add' A A' := by ext x y z; simp; ring
  map_smul' a A := by ext x y z; simp

lemma Dc_apply (A : Module.End k V) (x y z : V) :
    E.Dc A x y z = E.c (A x) y z + E.c x (A y) z + E.c x y (A z) := rfl

lemma Dc_swap (A : Module.End k V) (x y z : V) : E.Dc A x y z = E.Dc A y x z := by
  rw [Dc_apply, Dc_apply, E.c_swap (A x), E.c_swap x (A y), E.c_swap x y]; ring

lemma Dc_swap' (A : Module.End k V) (x y z : V) : E.Dc A x y z = E.Dc A x z y := by
  rw [Dc_apply, Dc_apply, E.c_swap' (A x), E.c_swap' x (A y), E.c_swap' x y]; ring

/-- Equation (16): for skew `A`,
`(D_c A)(x,y,z) = B(Ax⋆y + x⋆Ay - A(x⋆y), z)`. -/
lemma Dc_skew {A : Module.End k V} (hA : A ∈ E.so) (x y z : V) :
    E.Dc A x y z = E.B (E.mul (A x) y + E.mul x (A y) - A (E.mul x y)) z := by
  rw [Dc_apply, c, c, c, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    mem_so.1 hA (E.mul x y) z]
  ring

/-- `D_c` on `so(V, B)`. -/
def DcSo : E.so →ₗ[k] E.Tri := E.Dc ∘ₗ soVal

lemma DcSo_apply (A : E.so) : E.DcSo A = E.Dc (A : Module.End k V) := rfl

/-- `D_c A = 0` for skew `A` if and only if `A` is a derivation of `⋆`. -/
lemma Dc_eq_zero_iff (hB : E.B.Nondegenerate) {A : Module.End k V} (hA : A ∈ E.so) :
    E.Dc A = 0 ↔ ∀ x y, A (E.mul x y) = E.mul (A x) y + E.mul x (A y) := by
  constructor
  · intro h x y
    refine (sub_eq_zero.1 (eq_zero hB fun z => ?_)).symm
    rw [← Dc_skew E hA, h]; rfl
  · intro h
    ext x y z
    rw [Dc_skew E hA, h, sub_self]; simp

/-- `ker D_c`, as a Lie subalgebra of `End V`: the operators `A` in `so(V, B)` with `D_c A = 0`. -/
def kerDefect : LieSubalgebra k (Module.End k V) where
  carrier := {A | A ∈ E.so ∧ E.Dc A = 0}
  add_mem' h h' := ⟨add_mem h.1 h'.1, by rw [map_add, h.2, h'.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, map_zero _⟩
  smul_mem' a A h := ⟨E.so.smul_mem a h.1, by rw [map_smul, h.2, smul_zero]⟩
  lie_mem' {A A'} h h' := by
    refine ⟨E.so.lie_mem h.1 h'.1, ?_⟩
    have h2 : ∀ x y z, E.c (A x) y z + E.c x (A y) z + E.c x y (A z) = 0 := fun x y z => by
      rw [← Dc_apply, h.2]; rfl
    have h3 : ∀ x y z, E.c (A' x) y z + E.c x (A' y) z + E.c x y (A' z) = 0 := fun x y z => by
      rw [← Dc_apply, h'.2]; rfl
    have hs : ∀ x y z w, E.c (x - y) z w = E.c x z w - E.c y z w := fun x y z w => by simp [c]
    have hs' : ∀ x y z w, E.c z (x - y) w = E.c z x w - E.c z y w := fun x y z w => by simp [c]
    have hs'' : ∀ x y z w, E.c z w (x - y) = E.c z w x - E.c z w y := fun x y z w => by simp [c]
    ext x y z
    rw [Dc_apply]
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, hs, hs', hs'',
      LinearMap.zero_apply]
    linear_combination h2 (A' x) y z + h2 x (A' y) z + h2 x y (A' z) - h3 (A x) y z -
      h3 x (A y) z - h3 x y (A z)

variable {E} in
lemma mem_kerDefect {A : Module.End k V} : A ∈ E.kerDefect ↔ A ∈ E.so ∧ E.Dc A = 0 := Iff.rfl

/-- `ker D_c` inside `so(V, B)`; it has the elements of `kerDefect`. -/
def kerSo : Submodule k E.so := LinearMap.ker E.DcSo

lemma mem_kerSo (A : E.so) : A ∈ E.kerSo ↔ (A : Module.End k V) ∈ E.kerDefect :=
  ⟨fun h => ⟨A.2, h⟩, fun h => h.2⟩

/-- The two descriptions of `ker D_c` are the same space. -/
def kerSoEquiv : E.kerSo ≃ₗ[k] E.kerDefect where
  toFun A := ⟨A.1, (E.mem_kerSo A.1).1 A.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun A := ⟨⟨A.1, A.2.1⟩, A.2.2⟩

theorem finrank_kerSo : finrank k E.kerSo = finrank k E.kerDefect := E.kerSoEquiv.finrank_eq

/-- An element of `ker D_c` kills the metric trace vector. -/
lemma kerDefect_rho [FiniteDimensional k V] [CharZero k] (hB : E.B.Nondegenerate)
    {A : Module.End k V} (hA : A ∈ E.kerDefect) : A (E.rho hB) = 0 := by
  refine eq_zero hB fun y => ?_
  rw [mem_so.1 hA.1, form_rho, neg_eq_zero]
  have h : E.L (A y) = ⁅A, E.L y⁆ := by
    ext z
    rw [Ring.lie_def]
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    rw [(Dc_eq_zero_iff E hB hA.1).1 hA.2]; abel
  rw [h, LinearMap.trace_lie]

end MetricAlgebra

open MetricAlgebra

/-! ### Theorem 7.1 -/

/-- If `B(x,x) = r γ(x)²` for a linear form `γ` and `dim V ≥ 2`, then `B` is degenerate. This is
the rank argument of Lemma 4.1. -/
lemma MetricAlgebra.rank_one_absurd {E : MetricAlgebra k V} [FiniteDimensional k V] [CharZero k]
    (hB : E.B.Nondegenerate)
    (h2 : 2 ≤ finrank k V) (γ : V →ₗ[k] k) (r : k) (h : ∀ x, E.B x x = r * γ x ^ 2) : False := by
  have hk : 0 < finrank k (LinearMap.ker γ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker γ
    have h3 : finrank k (LinearMap.range γ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range γ)
    omega
  obtain ⟨⟨y, hy⟩, hy0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 hk
  apply hy0
  have hy' : γ y = 0 := hy
  have : y = 0 := by
    refine eq_zero hB fun z => ?_
    have e1 := h (y + z)
    have e2 := h y
    have e3 := h z
    simp only [map_add, LinearMap.add_apply, hy', E.symm z y] at e1 e2 e3
    linear_combination (1 / 2 : k) * (e1 - e2 - e3)
  exact Subtype.ext this

namespace J

variable {E}

/-- The two components of `J` as linear maps. -/
def reL (E : EiconalAlgebra k V) : E.J →ₗ[k] k where
  toFun z := z.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The component in `V`. -/
def imL (E : EiconalAlgebra k V) : E.J →ₗ[k] V where
  toFun z := z.im
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma reL_apply (z : E.J) : reL E z = z.re := rfl
@[simp] lemma imL_apply (z : E.J) : imL E z = z.im := rfl

lemma der_one {D : Module.End k E.J} (hD : D ∈ Der k E.J) : D 1 = 0 := by
  have h := hD 1 1
  rw [mul_one, mul_one, one_mul] at h
  simpa using h.symm

lemma der_apply {D : Module.End k E.J} (hD : D ∈ Der k E.J) (z : E.J) :
    D z = D (ofV E z.im) := by
  conv_lhs => rw [eq_add z, map_add, map_smul, der_one hD, smul_zero, zero_add]

end J

section Main

variable {E} [CharZero k]

/-- The identity `3 α(x) x⋆x + B(x, A x) x = 0` for a derivation `D x = α(x) e + A x`. -/
lemma der_identity {D : Module.End k E.J} (hD : D ∈ Der k E.J) (x : V) :
    (3 * (D (J.ofV E x)).re) • E.mul x x + E.B x (D (J.ofV E x)).im • x = 0 := by
  have h1 := hD (J.ofV E x) (J.ofV E x)
  have h2 := hD (J.ofV E x) (J.ofV E (E.mul x x))
  rw [J.ofV_mul, map_add, map_smul, J.der_one hD, smul_zero, zero_add] at h1 h2
  rw [E.eiconal, map_smul, map_smul, h1] at h2
  have h3 := congrArg J.im h1
  have h4 := congrArg J.im h2
  have h5 := congrArg J.re h1
  simp only [J.mul_im, J.mul_re, J.add_im, J.add_re, J.ofV_im, J.ofV_re, J.smul_im, zero_smul,
    add_zero, zero_add, zero_mul, mul_zero, map_add, map_smul] at h3 h4 h5
  have h6 := E.linE x (D (J.ofV E x)).im
  rw [E.comm (D (J.ofV E x)).im x, E.symm (D (J.ofV E x)).im x] at h4
  linear_combination (norm := module) -h6 - h4

/-- A derivation of `J` maps `V` into `V` when `B` is nondegenerate and `dim V ≥ 2`. -/
theorem der_re [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V)
    {D : Module.End k E.J} (hD : D ∈ Der k E.J) (x : V) : (D (J.ofV E x)).re = 0 := by
  let α : V →ₗ[k] k := J.reL E ∘ₗ D ∘ₗ J.ofV E
  let A : Module.End k V := J.imL E ∘ₗ D ∘ₗ J.ofV E
  have hs : ∀ x, (3 * α x) • E.mul x x + E.B x (A x) • x = 0 := der_identity hD
  change α x = 0
  by_contra hx
  have hq : ∀ x, E.B x (A x) ^ 2 = 3 / 2 * α x ^ 2 * E.B x x := by
    intro x
    by_cases h0 : x = 0
    · simp [h0]
    by_cases ha : α x = 0
    · have h := hs x
      rw [ha, mul_zero, zero_smul, zero_add] at h
      rw [(smul_eq_zero.1 h).resolve_right h0, ha]; ring
    · have h : E.mul x x = (-(E.B x (A x)) / (3 * α x)) • x := by
        have h3 : (3 * α x) ≠ 0 := mul_ne_zero three_ne ha
        refine smul_right_injective V h3 ?_
        simp only [smul_smul, mul_div_cancel₀ _ h3]
        linear_combination (norm := module) hs x
      have h4 := E.eiconal x
      rw [h, map_smul, h, smul_smul] at h4
      have h5 := smul_left_injective k h0 h4
      field_simp at h5
      linear_combination h5 / 6
  let u := (α x)⁻¹ • x
  have hu : α u = 1 := by simp [u, hx]
  let γ : V →ₗ[k] k := E.B u ∘ₗ A + E.B.flip (A u) - E.B u (A u) • α
  refine rank_one_absurd (E := E.toMetricAlgebra) hB h2 γ (2 / 3) fun y => ?_
  have hγ : γ y = E.B u (A y) + E.B y (A u) - E.B u (A u) * α y := rfl
  have e0 := hq u
  -- the component of `y` in `ker α`
  let v := y - α y • u
  have hv : α v = 0 := by simp [v, hu]
  have hy : y = α y • u + v := by simp [v]
  have hBv : E.B v (A v) = 0 := by
    have := hq v
    rw [hv] at this
    simpa using this
  have e1 := hq (u + v)
  have e2 := hq (u - v)
  have hvu : E.B v u = E.B u v := E.symm _ _
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hv, hBv, hu, hvu]
    at e0 e1 e2
  rw [hγ]
  generalize α y = a at *
  rw [hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvu]
  linear_combination (-(2 / 3) * a ^ 2 + 2 / 3) * e0 - (a / 3 + 1 / 3) * e1 +
    (a / 3 - 1 / 3) * e2

/-- The restriction of a derivation of `J` to `V` lies in `ker D_c`. -/
lemma der_im_mem [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V)
    {D : Module.End k E.J} (hD : D ∈ Der k E.J) :
    J.imL E ∘ₗ D ∘ₗ J.ofV E ∈ E.kerDefect := by
  have hre := der_re hB h2 hD
  let A : Module.End k V := J.imL E ∘ₗ D ∘ₗ J.ofV E
  have hDA : ∀ x, D (J.ofV E x) = J.ofV E (A x) := fun x => by
    ext
    · exact hre x
    · rfl
  have hself : ∀ x, E.B x (A x) = 0 := by
    intro x
    have h := der_identity hD x
    rw [hre x, mul_zero, zero_smul, zero_add] at h
    rcases smul_eq_zero.1 h with h | h
    · exact h
    · rw [h]; simp
  have hA : A ∈ E.so := by
    rw [mem_so]
    intro x y
    have h := hself (x + y)
    simp only [map_add, LinearMap.add_apply, hself] at h
    rw [E.symm]
    linear_combination h
  refine ⟨hA, (Dc_eq_zero_iff _ hB hA).2 fun x y => ?_⟩
  have h := hD (J.ofV E x) (J.ofV E y)
  rw [J.ofV_mul, map_add, map_smul, J.der_one hD, smul_zero, zero_add, hDA, hDA, hDA] at h
  have h' := congrArg J.im h
  simpa using h'

omit [CharZero k] in
/-- An element of `ker D_c`, extended by `e ↦ 0`, is a derivation of `J`. -/
lemma extend_mem_Der (hB : E.B.Nondegenerate) {A : Module.End k V} (hA : A ∈ E.kerDefect) :
    J.ofV E ∘ₗ A ∘ₗ J.imL E ∈ Der k E.J := by
  intro z w
  have h1 := (Dc_eq_zero_iff _ hB hA.1).1 hA.2 z.im w.im
  have h2 := mem_so.1 hA.1 z.im w.im
  ext
  · simp [h2]
  · simp [h1]; module

/-- Theorem 7.1 (Defect kernel): restriction to `V` is an isomorphism of Lie algebras from
`Der(J)` onto `ker D_c`. -/
noncomputable def derEquiv [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h2 : 2 ≤ finrank k V) : Der k E.J ≃ₗ⁅k⁆ E.kerDefect where
  toFun D := ⟨J.imL E ∘ₗ (D : Module.End k E.J) ∘ₗ J.ofV E, der_im_mem hB h2 D.2⟩
  map_add' D D' := by apply Subtype.ext; ext; simp
  map_smul' a D := by apply Subtype.ext; ext; simp
  map_lie' {D D'} := by
    apply Subtype.ext
    ext x
    have h : ∀ (D : Der k E.J) x, (D : Module.End k E.J) (J.ofV E x) =
        J.ofV E ((D : Module.End k E.J) (J.ofV E x)).im := fun D x => by
      ext
      · exact der_re hB h2 D.2 x
      · rfl
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.comp_apply,
      LinearMap.sub_apply, Module.End.mul_apply, map_sub, J.imL_apply]
    rw [← h, ← h]
  invFun A := ⟨J.ofV E ∘ₗ (A : Module.End k V) ∘ₗ J.imL E, extend_mem_Der hB A.2⟩
  left_inv D := by
    apply Subtype.ext
    ext z
    · rw [J.der_apply D.2 z]; exact (der_re hB h2 D.2 z.im).symm
    · rw [J.der_apply D.2 z]; rfl
  right_inv A := by apply Subtype.ext; ext x; rfl

/-- The formula for `derEquiv`: `D(0, x) = (0, (derEquiv D) x)`. -/
theorem derEquiv_apply [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V)
    (D : Der k E.J) (x : V) : (D : Module.End k E.J) (J.ofV E x) =
      J.ofV E ((derEquiv hB h2 D : Module.End k V) x) := by
  ext
  · exact der_re hB h2 D.2 x
  · rfl

/-- `dim Der(J) = dim ker D_c`. -/
theorem finrank_Der [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V) :
    finrank k (Der k E.J) = finrank k E.kerDefect :=
  (derEquiv hB h2).toLinearEquiv.finrank_eq

/-- `δ_{x,y}` lies in `ker D_c`: it is the restriction of the inner derivation `[L_X, L_Y]`. This
is the inclusion `im R_* ⊆ Der(J)` of Theorem 8.1 (iii), in every dimension. -/
theorem delta_mem_kerDefect (hB : E.B.Nondegenerate) (x y : V) :
    E.delta x y ∈ E.kerDefect := by
  refine ⟨E.delta_mem x y, (Dc_eq_zero_iff _ hB (E.delta_mem x y)).2 fun z w => ?_⟩
  have hD := lie_mulLeft_mem_Der (k := k) (J.ofV E x) (J.ofV E y)
  have h := hD (J.ofV E z) (J.ofV E w)
  rw [J.ofV_mul, map_add, map_smul, J.der_one hD, smul_zero, zero_add,
    (lie_mulLeft E x y).2, (lie_mulLeft E x y).2, (lie_mulLeft E x y).2] at h
  simpa using congrArg J.im h

/-- `D_c R_* = 0`. -/
theorem Dc_Rstar [FiniteDimensional k V] (hB : E.B.Nondegenerate) (A : E.so) :
    (Rstar hB A : Module.End k V) ∈ E.kerDefect := by
  have h : E.DcSo ∘ₗ Rstar hB = 0 := so_ext hB fun x y => by
    rw [LinearMap.comp_apply, Rstar_wedge]
    exact (delta_mem_kerDefect hB x y).2
  exact ⟨(Rstar hB A).2, LinearMap.congr_fun h A⟩

end Main

end EiconalAlgebra
