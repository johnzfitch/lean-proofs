/-
"Eiconal Algebras in Dimension Twenty-Six", Proposition 10.14 (Converse to the defect identity): for
`n ≥ 3` the relation (D) together with `D_c R_* = 0` is equivalent to (E).

It holds for every nondegenerate `B` over every field of characteristic zero (`defect_converse`).
For all `n` the contracted identity (26) and `D_c R_* = 0` give (E) (`eiconal_of_contraction`); for
`n ≥ 3` identity (26) is the same as (D). For `n = 1` and `n = 2` the condition (D) is weaker, and
the converse is false (`defect_converse_fails_one`, `defect_converse_fails_two` in
`EiconalAlgebra.ConverseSmall`). All statements are about a commutative product `⋆` on `V` for which
`B` is associative, that is, about a cubic form `c`.

Proof. The pair symmetry of the curvature turns `D_c R_* = 0` into `δ_{x,x⋆x} = 0`, and this says
that `ke ⊕ V` with the product (4) is a Jordan algebra. Identity (26) becomes a trace identity on
this algebra. Over the algebraic closure, `EiconalAlgebra.JordanTrace` finds three eigenvalues for
every element, and for the elements of `V` this is `B(x⋆x,x⋆x) = ⅙ B(x,x)²`, which is (E).
-/
import EiconalAlgebra.Projectors
import EiconalAlgebra.JordanTrace
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace EiconalAlgebra

open TensorProduct
open LinearMap (trace mulLeft)
open Module (Basis finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MetricAlgebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-! ### The curvature operators are derivations -/

/-- If every `δ_{x,y}` preserves the cubic tensor, then `δ_{x,x⋆x} = 0`. By the pair symmetry
`B(δ_{x,x⋆x} z, w) = B(δ_{z,w} x, x⋆x)`, and the right side is a third of the derivative of
`c(x,x,x)` along `δ_{z,w}`. No condition on the signature of `B` is needed. -/
theorem delta_sq [CharZero k] {A : MetricAlgebra k V} (hB : A.B.Nondegenerate)
    (h : ∀ x y, A.delta x y ∈ A.kerDefect) (x : V) : A.delta x (A.mul x x) = 0 := by
  refine LinearMap.ext fun z => eq_of_form hB fun w => ?_
  rw [LinearMap.zero_apply, map_zero, LinearMap.zero_apply,
    ← (A.curvature_symmetries x (A.mul x x) z w).2.2.1]
  have h1 : A.Dc (A.delta z w) x x x = 0 := by rw [(h z w).2]; rfl
  have h2 : A.c (A.delta z w x) x x = A.B (A.delta z w x) (A.mul x x) := A.assoc_form _ _ _
  rw [Dc_apply, A.c_rot x x, A.c_rot x (A.delta z w x), h2] at h1
  linear_combination h1 / 3

/-- The polarized form `δ_{x,y⋆z} + δ_{y,z⋆x} + δ_{z,x⋆y} = 0`. -/
theorem delta_polar [CharZero k] {A : MetricAlgebra k V} (hB : A.B.Nondegenerate)
    (h : ∀ x y, A.delta x y ∈ A.kerDefect) (x y z u : V) :
    A.delta x (A.mul y z) u + A.delta y (A.mul z x) u + A.delta z (A.mul x y) u = 0 := by
  have key : ∀ x, A.delta x (A.mul x x) u = 0 := fun x => by rw [delta_sq hB h]; rfl
  have h1 := key (x + y + z)
  have h2 := key (x + y)
  have h3 := key (y + z)
  have h4 := key (x + z)
  have h5 := key x
  have h6 := key y
  have h7 := key z
  have hl : ∀ a b c, A.delta (a + b) c u = A.delta a c u + A.delta b c u := fun a b c => by
    simp only [delta_apply, map_add, LinearMap.add_apply]; module
  have hr : ∀ a b c, A.delta c (a + b) u = A.delta c a u + A.delta c b u := fun a b c => by
    simp only [delta_apply, map_add, LinearMap.add_apply]; module
  simp only [map_add, LinearMap.add_apply, hl, hr, A.comm y x, A.comm z x, A.comm z y]
    at h1 h2 h3 h4
  rw [A.comm z x]
  have h8 : (2 : k) • (A.delta x (A.mul y z) u + A.delta y (A.mul x z) u +
      A.delta z (A.mul x y) u) = (2 : k) • (0 : V) := by
    linear_combination (norm := module) h1 - h2 - h3 - h4 + h5 + h6 + h7
  exact smul_right_injective V (two_ne_zero (α := k)) h8

/-! ### The unitization of a metric algebra -/

/-- The unitization `ke ⊕ V` of a metric algebra, with the product (4). Axiom (E) is not assumed,
so this need not be a Jordan algebra. For an eiconal algebra it is `EiconalAlgebra.J`. -/
@[ext] structure Uni (A : MetricAlgebra k V) where
  /-- the coefficient of `e` -/
  re : k
  /-- the component in `V` -/
  im : V

namespace Uni

variable {A : MetricAlgebra k V}

/-- The unitization as the product `k × V`. -/
def toProd (A : MetricAlgebra k V) : A.Uni ≃ k × V where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩

instance : AddCommGroup A.Uni := (toProd A).addCommGroup
instance : SMul k A.Uni := ⟨fun a z => ⟨a * z.re, a • z.im⟩⟩
instance : Mul A.Uni :=
  ⟨fun z w => ⟨z.re * w.re + 3⁻¹ * A.B z.im w.im, z.re • w.im + w.re • z.im + A.mul z.im w.im⟩⟩
instance : One A.Uni := ⟨⟨1, 0⟩⟩

@[simp] lemma add_re (z w : A.Uni) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : A.Uni) : (z + w).im = z.im + w.im := rfl
@[simp] lemma zero_re : (0 : A.Uni).re = 0 := rfl
@[simp] lemma zero_im : (0 : A.Uni).im = 0 := rfl
@[simp] lemma smul_re (a : k) (z : A.Uni) : (a • z).re = a * z.re := rfl
@[simp] lemma smul_im (a : k) (z : A.Uni) : (a • z).im = a • z.im := rfl
@[simp] lemma one_re : (1 : A.Uni).re = 1 := rfl
@[simp] lemma one_im : (1 : A.Uni).im = 0 := rfl
@[simp] lemma mul_re (z w : A.Uni) : (z * w).re = z.re * w.re + 3⁻¹ * A.B z.im w.im := rfl
@[simp] lemma mul_im (z w : A.Uni) :
    (z * w).im = z.re • w.im + w.re • z.im + A.mul z.im w.im := rfl

instance : Module k A.Uni where
  one_smul z := by ext <;> simp
  mul_smul a b z := by ext <;> simp [mul_assoc, mul_smul]
  smul_zero a := by ext <;> simp
  smul_add a z w := by ext <;> simp [mul_add]
  add_smul a b z := by ext <;> simp [add_mul, add_smul]
  zero_smul z := by ext <;> simp

/-- The unitization as the vector space `k × V`. -/
def linProd (A : MetricAlgebra k V) : A.Uni ≃ₗ[k] k × V :=
  { toProd A with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

instance [FiniteDimensional k V] : FiniteDimensional k A.Uni :=
  Module.Finite.equiv (linProd A).symm

instance : NonAssocCommRing A.Uni :=
  { (inferInstance : AddCommGroup A.Uni), (inferInstance : Mul A.Uni),
    (inferInstance : One A.Uni) with
    left_distrib := fun x y z => by
      ext
      · simp; ring
      · simp; module
    right_distrib := fun x y z => by
      ext
      · simp; ring
      · simp; module
    zero_mul := fun x => by ext <;> simp
    mul_zero := fun x => by ext <;> simp
    one_mul := fun x => by ext <;> simp
    mul_one := fun x => by ext <;> simp
    mul_comm := fun x y => by
      ext
      · simp only [mul_re]; rw [A.symm, mul_comm x.re]
      · simp only [mul_im]; rw [A.comm]; module }

instance : IsScalarTower k A.Uni A.Uni where
  smul_assoc a x y := by
    ext
    · simp; ring
    · simp; module

instance : SMulCommClass k A.Uni A.Uni where
  smul_comm a x y := by
    ext
    · simp; ring
    · simp; module

/-- The inclusion `V → ke ⊕ V`. -/
def ofV (A : MetricAlgebra k V) (x : V) : A.Uni := ⟨0, x⟩

@[simp] lemma ofV_re (x : V) : (ofV A x).1 = 0 := rfl
@[simp] lemma ofV_im (x : V) : (ofV A x).2 = x := rfl

lemma eq_add (z : A.Uni) : z = z.re • 1 + ofV A z.im := by ext <;> simp

/-- If `δ_{x,x⋆x} = 0` for all `x`, then the unitization is a Jordan algebra. -/
theorem isCommJordan (h : ∀ x u, A.delta x (A.mul x x) u = 0) : IsCommJordan A.Uni where
  lmul_comm_rmul_rmul z w := by
    have h2 : z * z = (z.re ^ 2 + 3⁻¹ * A.B z.im z.im) • 1 + (2 * z.re) • ofV A z.im +
        ofV A (A.mul z.im z.im) := by
      ext
      · simp; ring
      · simp; module
    have h1 : z = z.re • 1 + ofV A z.im := eq_add z
    generalize z.re = a at h1 h2
    generalize z.im = x at h1 h2
    rw [h2, h1]
    have c1 : ofV A x * w * ofV A (A.mul x x) = ofV A x * (w * ofV A (A.mul x x)) := by
      have h3 : A.B x (A.mul (A.mul x x) w.im) = A.B (A.mul x x) (A.mul x w.im) := by
        rw [← A.mul_adj, A.comm (A.mul x x) x, A.comm x (A.mul x x), A.assoc_form]
      have h4 := h x w.im
      rw [delta_apply] at h4
      rw [mul_comm w, mul_comm]
      ext
      · simp [h3, A.symm x (A.mul x x)]
      · simp only [mul_im, ofV_im, ofV_re, mul_re, zero_smul, zero_add, zero_mul, map_add,
          map_smul, A.comm (A.mul x x) x]
        linear_combination (norm := module) -h4
    have c2 : ofV A x * w * ofV A x = ofV A x * (w * ofV A x) := by
      rw [mul_comm w, mul_comm]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, c1, c2]

/-- The form `T(ae + x, be + y) = 3ab + B(x,y)`. -/
def form (A : MetricAlgebra k V) : LinearMap.BilinForm k A.Uni :=
  LinearMap.mk₂ k (fun z w => 3 * z.re * w.re + A.B z.im w.im)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

lemma form_apply (z w : A.Uni) : form A z w = 3 * z.re * w.re + A.B z.im w.im := rfl

variable [FiniteDimensional k V]

/-- The trace of an operator on `ke ⊕ V` from its diagonal blocks. -/
lemma trace_eq (S : Module.End k A.Uni) (S' : Module.End k V) (h : ∀ x, (S (ofV A x)).im = S' x) :
    trace k A.Uni S = (S 1).re + trace k V S' := by
  let l := linProd A
  let i : k →ₗ[k] A.Uni := l.symm.toLinearMap ∘ₗ LinearMap.inl k k V
  let j : V →ₗ[k] A.Uni := l.symm.toLinearMap ∘ₗ LinearMap.inr k k V
  let p : A.Uni →ₗ[k] k := LinearMap.fst k k V ∘ₗ l.toLinearMap
  let q : A.Uni →ₗ[k] V := LinearMap.snd k k V ∘ₗ l.toLinearMap
  have h1 : (S ∘ₗ i) ∘ₗ p + (S ∘ₗ j) ∘ₗ q = S := by
    refine LinearMap.ext fun z => ?_
    change S (i z.re) + S (j z.im) = S z
    rw [← map_add]
    congr 1
    ext
    · exact add_zero _
    · exact zero_add _
  have h2 : p ∘ₗ S ∘ₗ i = (S 1).re • LinearMap.id := by
    refine LinearMap.ext_ring ?_
    change (S 1).re = (S 1).re * 1
    rw [mul_one]
  have h3 : q ∘ₗ S ∘ₗ j = S' := LinearMap.ext h
  conv_lhs => rw [← h1, map_add, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' q (S ∘ₗ j),
    h2, h3, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

lemma trace_mulLeft (z : A.Uni) : trace k A.Uni (mulLeft k z) =
    z.re * (finrank k V + 1) + trace k V (A.L z.im) := by
  rw [trace_eq (mulLeft k z) (z.re • (1 : Module.End k V) + A.L z.im) fun x => by simp]
  simp only [LinearMap.mulLeft_apply, mul_one, map_add, map_smul, LinearMap.trace_one, smul_eq_mul]
  ring

lemma trace_mulLeft_mul (z w : A.Uni) : trace k A.Uni (mulLeft k z * mulLeft k w) =
    z.re * w.re * (finrank k V + 1) + z.re * trace k V (A.L w.im) + w.re * trace k V (A.L z.im) +
      2 * 3⁻¹ * A.B z.im w.im + trace k V (A.L z.im * A.L w.im) := by
  rw [trace_eq (mulLeft k z * mulLeft k w) ((z.re * w.re) • (1 : Module.End k V) + z.re • A.L w.im +
    w.re • A.L z.im + (3⁻¹ : k) • (A.B w.im).smulRight z.im + A.L z.im * A.L w.im) fun x => by
      simp; module]
  simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, mul_one, map_add, map_smul,
    LinearMap.trace_one, smul_eq_mul, LinearMap.trace_smulRight, mul_re, A.symm w.im]
  ring

/-- The contracted identity (26), in the form
`2 Tr(L_x L_y) + Tr(L_{x⋆y}) = ((n+2)/6) B(x,y)`, gives the trace identity on the unitization. -/
theorem traceData [CharZero k] (hB : A.B.Nondegenerate)
    (h : ∀ x y, 2 * trace k V (A.L x * A.L y) + trace k V (A.L (A.mul x y)) =
      ((finrank k V : k) + 2) / 6 * A.B x y) :
    JordanTrace.TraceData (form A) (finrank k V) where
  symm z w := by rw [form_apply, form_apply, A.symm z.im]; ring
  assoc u v w := by
    have h3 : (3 : k) ≠ 0 := by norm_num
    simp only [form_apply, mul_re, mul_im, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, A.assoc_form]
    field_simp
    ring
  nondeg z hz := by
    have h1 := hz 1
    have h2 : z.im = 0 := MetricAlgebra.eq_zero hB fun y => by
      simpa [form_apply] using hz (ofV A y)
    ext
    · simpa [form_apply] using h1
    · exact h2
  one := by simp [form_apply]
  tr z w := by
    have h1 := h z.im w.im
    rw [trace_mulLeft, trace_mulLeft, trace_mulLeft, trace_mulLeft_mul]
    simp only [form_apply, mul_re, mul_im, map_add, map_smul, smul_eq_mul, one_re, one_im,
      map_zero, mul_one, add_zero]
    linear_combination 2 * h1

end Uni

/-! ### Extension of scalars -/

section BaseChange

variable (A : MetricAlgebra k V) (K : Type*) [Field K] [Algebra k K]

/-- Extension of scalars of a metric algebra. -/
noncomputable def baseChange : MetricAlgebra K (K ⊗[k] V) where
  B := LinearMap.BilinForm.baseChange K A.B
  mul := LinearMap.BilinMap.baseChange K A.mul
  symm x y := (LinearMap.BilinForm.IsSymm.baseChange (A := K) (B₂ := A.B)
    ⟨fun x y => A.symm x y⟩).eq x y
  comm := LinearMap.BilinMap.baseChange_isSymm A.comm
  assoc_form x y z := by
    induction x with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul a x =>
    induction y with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul b y =>
    induction z with
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul c z => simp [A.assoc_form, mul_assoc]

lemma baseChange_B (a b : K) (x y : V) :
    (A.baseChange K).B (a ⊗ₜ x) (b ⊗ₜ y) = algebraMap k K (A.B x y) * (a * b) := by
  rw [← Algebra.smul_def]; rfl

lemma baseChange_mul (a b : K) (x y : V) :
    (A.baseChange K).mul (a ⊗ₜ x) (b ⊗ₜ y) = (a * b) ⊗ₜ A.mul x y := rfl

variable {A} in
lemma baseChange_nondeg [FiniteDimensional k V] (hB : A.B.Nondegenerate) :
    (A.baseChange K).B.Nondegenerate := by
  let b := Module.finBasis k V
  have key : ∀ x, (∀ y, (A.baseChange K).B x y = 0) → x = 0 := by
    intro x hx
    rw [← (Algebra.TensorProduct.basis K b).sum_repr x] at hx ⊢
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := hx (1 ⊗ₜ A.B.dualBasis hB b j)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Algebra.TensorProduct.basis_apply, baseChange_B,
      LinearMap.BilinForm.apply_dualBasis_right hB A.isSymm] at h
    simp only [mul_one, smul_eq_mul, apply_ite (algebraMap k K), map_one, map_zero, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h, zero_smul]
  exact ⟨key, fun y hy => key y fun x => by rw [(A.baseChange K).symm]; exact hy x⟩

lemma baseChange_L (a : K) (x : V) :
    (A.baseChange K).L (a ⊗ₜ x) = a • (A.L x).baseChange K := by
  ext y
  simp [smul_tmul', baseChange_mul]

lemma baseChange_trace [CharZero k] [FiniteDimensional k V] {A : MetricAlgebra k V}
    (h : ∀ x y, 2 * trace k V (A.L x * A.L y) + trace k V (A.L (A.mul x y)) =
      ((finrank k V : k) + 2) / 6 * A.B x y) (x y : K ⊗[k] V) :
    2 * trace K _ ((A.baseChange K).L x * (A.baseChange K).L y) +
      trace K _ ((A.baseChange K).L ((A.baseChange K).mul x y)) =
      ((finrank K (K ⊗[k] V) : K) + 2) / 6 * (A.baseChange K).B x y := by
  induction x with
  | add x x' hx hx' =>
    simp only [L, map_add, LinearMap.add_apply, add_mul, mul_add] at hx hx' ⊢
    linear_combination hx + hx'
  | tmul a x =>
  induction y with
  | add y y' hy hy' =>
    simp only [L, map_add, mul_add] at hy hy' ⊢
    linear_combination hy + hy'
  | tmul b y =>
    have h1 := congrArg (algebraMap k K) (h x y)
    rw [baseChange_mul, baseChange_L, baseChange_L, baseChange_L, smul_mul_smul_comm, map_smul,
      map_smul, ← LinearMap.baseChange_mul, LinearMap.trace_baseChange, LinearMap.trace_baseChange,
      baseChange_B, Module.finrank_baseChange, smul_eq_mul, smul_eq_mul]
    simp only [map_add, map_mul, map_div₀, map_ofNat, map_natCast] at h1
    linear_combination (a * b) * h1

lemma baseChange_delta {A : MetricAlgebra k V} [CharZero k]
    (h : ∀ x y z u, A.delta x (A.mul y z) u + A.delta y (A.mul z x) u +
      A.delta z (A.mul x y) u = 0) (x y z u : K ⊗[k] V) :
    (A.baseChange K).delta x ((A.baseChange K).mul y z) u +
      (A.baseChange K).delta y ((A.baseChange K).mul z x) u +
      (A.baseChange K).delta z ((A.baseChange K).mul x y) u = 0 := by
  induction x with
  | add x x' hx hx' =>
    simp only [delta_apply, map_add, LinearMap.add_apply] at hx hx' ⊢
    linear_combination (norm := module) hx + hx'
  | tmul a x =>
  induction y with
  | add x x' hx hx' =>
    simp only [delta_apply, map_add, LinearMap.add_apply] at hx hx' ⊢
    linear_combination (norm := module) hx + hx'
  | tmul b y =>
  induction z with
  | add x x' hx hx' =>
    simp only [delta_apply, map_add, LinearMap.add_apply] at hx hx' ⊢
    linear_combination (norm := module) hx + hx'
  | tmul c z =>
  induction u with
  | add x x' hx hx' =>
    simp only [delta_apply, map_add] at hx hx' ⊢
    linear_combination (norm := module) hx + hx'
  | tmul d u =>
    have h3 : algebraMap k K 3⁻¹ = (3 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
    have t : ∀ (a : K) (v : V), a ⊗ₜ[k] v = a • ((1 : K) ⊗ₜ[k] v) := fun a v => by
      rw [smul_tmul', smul_eq_mul, mul_one]
    have t' : ∀ (a : K) (r : k) (v : V), a ⊗ₜ[k] (r • v) =
        (algebraMap k K r * a) • ((1 : K) ⊗ₜ[k] v) := fun a r v => by
      rw [tmul_smul, ← algebraMap_smul K, t, smul_smul]
    have e : ∀ (a b c d : K) (x y z u : V),
        (A.baseChange K).delta (a ⊗ₜ x) ((A.baseChange K).mul (b ⊗ₜ y) (c ⊗ₜ z)) (d ⊗ₜ u) =
          (a * b * c * d) ⊗ₜ A.delta x (A.mul y z) u := fun a b c d x y z u => by
      simp only [delta_apply, baseChange_mul, baseChange_B, smul_sub, smul_smul, tmul_add,
        tmul_sub, t', map_mul, h3]
      rw [t (a * (b * c * d)), t (b * c * (a * d)), t a x, t (b * c),
        t (a * b * c * d) (A.mul x _), t (a * b * c * d) (A.mul (A.mul y z) _)]
      module
    rw [e, e, e, show b * c * a * d = a * b * c * d by ring,
      show c * a * b * d = a * b * c * d by ring, ← tmul_add, ← tmul_add, h, tmul_zero]

end BaseChange

end MetricAlgebra

/-! ### The converse -/

open MetricAlgebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

variable [CharZero k] [FiniteDimensional k V] {A : MetricAlgebra k V} (hB : A.B.Nondegenerate)

include hB in
/-- The converse to the defect identity in the contracted form, the main part of the proof of
Proposition 10.14. Let `⋆` be commutative with `B` associative and nondegenerate, over any field of
characteristic zero. If `L_ρ + 2M = ((n+2)/6) I`, which is (26), and every `δ_{x,y}` preserves the
cubic tensor, which is `D_c R_* = 0`, then `x⋆(x⋆x) = ⅙ B(x,x) x`. There is no condition on
`n = dim V`. -/
theorem MetricAlgebra.eiconal_of_contraction
    (h1 : A.L (A.rho hB) + (2 : k) • A.Mop hB =
      (((finrank k V : k) + 2) / 6) • (1 : Module.End k V))
    (h2 : ∀ x y, A.delta x y ∈ A.kerDefect) (x : V) :
    A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x := by
  have t1 : ∀ x y, 2 * trace k V (A.L x * A.L y) + trace k V (A.L (A.mul x y)) =
      ((finrank k V : k) + 2) / 6 * A.B x y := fun x y => by
    have h3 := congrArg (fun S : Module.End k V => A.B (S x) y) h1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul,
      smul_eq_mul] at h3
    rw [trace_mul_L hB, gram_eq_sum hB (Module.finBasis k V), sum_c_c, ← form_rho hB, ← h3,
      L, A.assoc_form]
    ring
  let K := AlgebraicClosure k
  have hK := baseChange_nondeg K hB
  have d1 : ∀ x u, (A.baseChange K).delta x ((A.baseChange K).mul x x) u = 0 := fun x u => by
    have h3 := baseChange_delta K (delta_polar hB h2) x x x u
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have h4 : (3 : K) • (A.baseChange K).delta x ((A.baseChange K).mul x x) u = 0 := by
      linear_combination (norm := module) h3
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  have hJ : IsCommJordan (A.baseChange K).Uni := Uni.isCommJordan d1
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hT := Uni.traceData hK (baseChange_trace K t1)
  have key : ∀ x, A.B (A.mul x x) (A.mul x x) = 6⁻¹ * A.B x x ^ 2 := fun x => by
    have h3 := hT.sq_sq (x := Uni.ofV _ (1 ⊗ₜ x)) (by simp [Uni.form_apply])
    simp only [Uni.form_apply, Uni.mul_re, Uni.mul_im, Uni.ofV_re, Uni.ofV_im,
      mul_zero, zero_add, zero_smul, baseChange_mul, baseChange_B, mul_one] at h3
    refine (algebraMap k K).injective ?_
    rw [map_mul, map_pow, map_inv₀, map_ofNat]
    linear_combination h3
  exact (A.eiconal_iff hB).2 (fun x g hg => by
    rw [hg.unique hB (A.hasGradient_C x)]; exact key x) x

/-- Proposition 10.14 (Converse to the defect identity). Let `⋆` be commutative with `B` associative
and nondegenerate, over any field of characteristic zero, and `dim V ≥ 3`. The defect identity (D)
and `D_c R_* = 0` hold together if and only if `x⋆(x⋆x) = ⅙ B(x,x) x`, which is (E). This is false
for `dim V = 1` and `dim V = 2`, see `defect_converse_fails_one` and `defect_converse_fails_two`. -/
theorem MetricAlgebra.defect_converse (hn : 3 ≤ finrank k V) :
    (DstarD hB = (((finrank k V : k) + 10) / 2) • (1 : Module.End k A.so) -
        (12 : k) • Rstar hB - (3 / 2 : k) • antiComm (A.L (A.rho hB)) (A.mul_adj (A.rho hB)) ∧
      A.DcSo ∘ₗ Rstar hB = 0) ↔
    ∀ x, A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x := by
  constructor
  · rintro ⟨hD, hR⟩
    refine eiconal_of_contraction hB ((defect_identity_iff_contraction hB hn).1 hD) fun x y =>
      ⟨A.delta_mem x y, ?_⟩
    have h := LinearMap.congr_fun hR (A.wedgeSo x y)
    rw [LinearMap.comp_apply, Rstar_wedge] at h
    exact h
  · intro h
    let E : EiconalAlgebra k V := { A with eiconal := h }
    exact ⟨defect_identity (E := E) hB, LinearMap.ext fun X => (Dc_Rstar (E := E) hB X).2⟩

end EiconalAlgebra
