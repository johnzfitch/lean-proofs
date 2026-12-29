/-
"Eiconal Algebras in Dimension Twenty-Six", the spin branch: Remark 2.1, the second model of
Example 5.1, and Remark 7.1.

`J_spin(W, q) = k1 ⊕ W` with `u∘v = q(u,v) 1` is a commutative Jordan algebra, and it is simple when
`q` is nondegenerate and `dim W ≥ 2`. For `dim W = 1` it can be `k × k`, which is not simple. The
eiconal algebra of the second model of Example 5.1 is written down on `k × W`, and its unitization
is `k ⊕ J_spin(W, q)`.
-/
import EiconalAlgebra.Unitization
import EiconalAlgebra.Contraction
import EiconalAlgebra.Defect
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Lattice

namespace EiconalAlgebra

open LinearMap (trace)
open Module (finrank)

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]

/-! ### Isomorphisms of algebras that need not be associative -/

/-- An isomorphism of `k`-algebras that need not be associative: a linear equivalence that
respects the products. -/
structure JordanEquiv (k A B : Type*) [Field k] [NonUnitalNonAssocRing A] [Module k A]
    [NonUnitalNonAssocRing B] [Module k B] extends A ≃ₗ[k] B where
  /-- the equivalence respects products -/
  map_mul' : ∀ x y, toFun (x * y) = toFun x * toFun y

namespace JordanEquiv

variable {A B C : Type*} [NonUnitalNonAssocRing A] [Module k A] [NonUnitalNonAssocRing B]
  [Module k B] [NonUnitalNonAssocRing C] [Module k C]

lemma map_mul (e : JordanEquiv k A B) (x y : A) :
    e.toLinearEquiv (x * y) = e.toLinearEquiv x * e.toLinearEquiv y := e.map_mul' x y

/-- The inverse isomorphism. -/
def symm (e : JordanEquiv k A B) : JordanEquiv k B A :=
  { e.toLinearEquiv.symm with
    map_mul' := fun x y => by
      apply e.toLinearEquiv.injective
      change e.toLinearEquiv (e.toLinearEquiv.symm (x * y)) =
        e.toLinearEquiv (e.toLinearEquiv.symm x * e.toLinearEquiv.symm y)
      rw [e.map_mul]; simp }

/-- The composition of two isomorphisms. -/
def trans (e : JordanEquiv k A B) (f : JordanEquiv k B C) : JordanEquiv k A C :=
  { e.toLinearEquiv.trans f.toLinearEquiv with
    map_mul' := fun x y => by
      change f.toLinearEquiv (e.toLinearEquiv (x * y)) = _
      rw [e.map_mul, f.map_mul]; rfl }

/-- The underlying isomorphism of rings. -/
def toRingEquiv (e : JordanEquiv k A B) : A ≃+* B :=
  { e.toLinearEquiv with map_mul' := e.map_mul' }

end JordanEquiv

/-! ### The Jordan algebra of a quadratic form -/

/-- The symmetric bilinear form `q(u,v)` of a quadratic form `Q`, with `q(u,u) = Q u`. -/
def qform (Q : QuadraticForm k W) : LinearMap.BilinForm k W := (2⁻¹ : k) • Q.polarBilin

lemma qform_symm (Q : QuadraticForm k W) (u v : W) : qform Q u v = qform Q v u := by
  simp [qform, QuadraticMap.polar_comm Q u v]

lemma qform_self [NeZero (6 : k)] (Q : QuadraticForm k W) (u : W) : qform Q u u = Q u := by
  have := two_ne (k := k)
  simp only [qform, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_self, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- The quadratic form of a symmetric bilinear form has that form as its bilinear form. -/
lemma qform_toQuadraticMap [NeZero (6 : k)] (q : LinearMap.BilinForm k W)
    (hq : ∀ u v, q u v = q v u) : qform (LinearMap.BilinMap.toQuadraticMap q) = q := by
  have := two_ne (k := k)
  ext u v
  simp only [qform, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply,
    LinearMap.BilinMap.polar_toQuadraticMap, smul_eq_mul, hq v u]
  field_simp
  ring

/-- `J_spin(W, q) = k1 ⊕ W`, the Jordan algebra of a quadratic form (Remark 2.1). The element
`a 1 + u` is `⟨a, u⟩`. -/
@[ext] structure JSpin (Q : QuadraticForm k W) where
  /-- the coefficient of `1` -/
  re : k
  /-- the component in `W` -/
  im : W

namespace JSpin

variable {Q : QuadraticForm k W}

/-- `J_spin(W, q)` as the product `k × W`. -/
def toProd (Q : QuadraticForm k W) : JSpin Q ≃ k × W where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩

instance : AddCommGroup (JSpin Q) := (toProd Q).addCommGroup
instance : SMul k (JSpin Q) := ⟨fun a z => ⟨a * z.re, a • z.im⟩⟩

@[simp] lemma add_re (z w : JSpin Q) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : JSpin Q) : (z + w).im = z.im + w.im := rfl
@[simp] lemma sub_re (z w : JSpin Q) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : JSpin Q) : (z - w).im = z.im - w.im := rfl
@[simp] lemma zero_re : (0 : JSpin Q).re = 0 := rfl
@[simp] lemma zero_im : (0 : JSpin Q).im = 0 := rfl
@[simp] lemma smul_re (a : k) (z : JSpin Q) : (a • z).re = a * z.re := rfl
@[simp] lemma smul_im (a : k) (z : JSpin Q) : (a • z).im = a • z.im := rfl

instance : Module k (JSpin Q) where
  one_smul z := by ext <;> simp
  mul_smul a b z := by ext <;> simp [mul_assoc, mul_smul]
  smul_zero a := by ext <;> simp
  smul_add a z w := by ext <;> simp [mul_add]
  add_smul a b z := by ext <;> simp [add_mul, add_smul]
  zero_smul z := by ext <;> simp

/-- The product `(a1 + u)∘(b1 + v) = (ab + q(u,v)) 1 + a v + b u`. -/
instance : Mul (JSpin Q) :=
  ⟨fun z w => ⟨z.re * w.re + qform Q z.im w.im, z.re • w.im + w.re • z.im⟩⟩

instance : One (JSpin Q) := ⟨⟨1, 0⟩⟩

@[simp] lemma one_re : (1 : JSpin Q).re = 1 := rfl
@[simp] lemma one_im : (1 : JSpin Q).im = 0 := rfl
@[simp] lemma mul_re (z w : JSpin Q) : (z * w).re = z.re * w.re + qform Q z.im w.im := rfl
@[simp] lemma mul_im (z w : JSpin Q) : (z * w).im = z.re • w.im + w.re • z.im := rfl

instance : NonAssocCommRing (JSpin Q) :=
  { (inferInstance : AddCommGroup (JSpin Q)), (inferInstance : Mul (JSpin Q)),
    (inferInstance : One (JSpin Q)) with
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
      · simp only [mul_re]; rw [qform_symm, mul_comm x.re]
      · simp only [mul_im]; module }

instance : IsScalarTower k (JSpin Q) (JSpin Q) where
  smul_assoc a x y := by
    ext
    · simp; ring
    · simp; module

instance : SMulCommClass k (JSpin Q) (JSpin Q) where
  smul_comm a x y := by
    ext
    · simp; ring
    · simp; module

/-- `J_spin(W, q)` as the vector space `k × W`. -/
def linProd (Q : QuadraticForm k W) : JSpin Q ≃ₗ[k] k × W :=
  { toProd Q with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

instance [FiniteDimensional k W] : FiniteDimensional k (JSpin Q) :=
  Module.Finite.equiv (linProd Q).symm

/-- `dim J_spin(W, q) = 1 + dim W` (Remark 2.1). -/
theorem finrank_eq [FiniteDimensional k W] : finrank k (JSpin Q) = 1 + finrank k W := by
  rw [(linProd Q).finrank_eq, Module.finrank_prod, Module.finrank_self]

instance : Nontrivial (JSpin Q) :=
  ⟨⟨1, 0, fun h => one_ne_zero (congrArg JSpin.re h : (1 : k) = 0)⟩⟩

/-- `J_spin(W, q)` is a commutative Jordan algebra. -/
instance : IsCommJordan (JSpin Q) where
  lmul_comm_rmul_rmul z w := by
    ext
    · simp only [mul_re, mul_im, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, qform_symm Q w.im z.im]
      ring
    · simp only [mul_re, mul_im, map_add, map_smul, smul_eq_mul, qform_symm Q w.im z.im]
      module

end JSpin

/-- Every element of `J_spin(W, q)` satisfies `z² - 2a z + (a² - q(u,u)) 1 = 0`: the degree is at
most two. -/
theorem JSpin.quadratic {Q : QuadraticForm k W} (z : JSpin Q) :
    z * z - (2 * z.re) • z + (z.re ^ 2 - qform Q z.im z.im) • 1 = 0 := by
  ext
  · simp; ring
  · simp; module

/-- Remark 2.1: for `dim W ≥ 2` and a nondegenerate form `J_spin(W, q)` is simple. -/
theorem JSpin.isSimpleRing {Q : QuadraticForm k W} [FiniteDimensional k W]
    (hq : (qform Q).Nondegenerate) (h2 : 2 ≤ finrank k W) : IsSimpleRing (JSpin Q) := by
  refine ⟨⟨fun I => ?_⟩⟩
  have hs : ∀ (a : k) (z : JSpin Q), z ∈ I → a • z ∈ I := fun a z hz => by
    have h := I.mul_mem_left (a • 1) z hz
    rwa [smul_mul_assoc, one_mul] at h
  have h1 : (1 : JSpin Q) ∈ I → I = ⊤ := fun h => by
    rw [eq_top_iff]
    intro z _
    simpa using I.mul_mem_left z 1 h
  -- a nonzero vector of `W` in `I` puts `1` in `I`
  have hW : ∀ u : W, u ≠ 0 → (⟨0, u⟩ : JSpin Q) ∈ I → I = ⊤ := by
    intro u hu h
    have : ∃ v, qform Q u v ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hu (hq.1 u h0)
    obtain ⟨v, hv⟩ := this
    apply h1
    have h3 := hs (qform Q u v)⁻¹ _ (I.mul_mem_right _ (⟨0, v⟩ : JSpin Q) h)
    convert h3 using 1
    ext <;> simp [hv]
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    have : ∃ z ∈ I, z ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (eq_bot_iff.2 fun z hz => (TwoSidedIdeal.mem_bot _).2 (h z hz))
    obtain ⟨z, hz, hz0⟩ := this
    by_cases ha : z.re = 0
    · refine hW z.im (fun h => hz0 (by ext <;> simp [ha, h])) ?_
      convert hz using 1
      ext <;> simp [ha]
    · -- a vector orthogonal to `z.im`
      have hk : LinearMap.ker (qform Q z.im) ≠ ⊥ := by
        intro h
        have h4 := LinearMap.finrank_range_add_finrank_ker (qform Q z.im)
        rw [h, finrank_bot] at h4
        have h5 := (LinearMap.range (qform Q z.im)).finrank_le
        rw [Module.finrank_self] at h5
        omega
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
      rw [LinearMap.mem_ker] at hw
      refine hW w hw0 ?_
      have h3 := hs (z.re)⁻¹ _ (I.mul_mem_right _ (⟨0, w⟩ : JSpin Q) hz)
      convert h3 using 1
      ext <;> simp [hw, ha]

/-- For `dim W = 1` and `q(w,w) = 1` the algebra `J_spin(W, q)` is isomorphic to `k × k`. -/
def JSpin.lineEquivSq (k : Type*) [Field k] [NeZero (6 : k)] :
    JordanEquiv k (JSpin (QuadraticMap.sq (R := k))) (k × k) where
  toFun z := (z.re + z.im, z.re - z.im)
  map_add' z w := by
    ext
    · simp; ring
    · simp; ring
  map_smul' a z := by ext <;> simp [mul_add, mul_sub]
  invFun p := ⟨2⁻¹ * (p.1 + p.2), 2⁻¹ * (p.1 - p.2)⟩
  left_inv z := by
    have := two_ne (k := k)
    ext
    · change 2⁻¹ * ((z.re + z.im) + (z.re - z.im)) = z.re
      field_simp; ring
    · change 2⁻¹ * ((z.re + z.im) - (z.re - z.im)) = z.im
      field_simp; ring
  right_inv p := by
    have := two_ne (k := k)
    ext
    · change 2⁻¹ * (p.1 + p.2) + 2⁻¹ * (p.1 - p.2) = p.1
      field_simp; ring
    · change 2⁻¹ * (p.1 + p.2) - 2⁻¹ * (p.1 - p.2) = p.2
      field_simp; ring
  map_mul' z w := by
    have := two_ne (k := k)
    have h : qform (QuadraticMap.sq (R := k)) z.im w.im = z.im * w.im := by
      simp only [qform, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar, QuadraticMap.sq_apply, smul_eq_mul]
      field_simp; ring
    ext
    · change (z * w).re + (z * w).im = (z.re + z.im) * (w.re + w.im)
      rw [mul_re, mul_im, h, smul_eq_mul, smul_eq_mul]; ring
    · change (z * w).re - (z * w).im = (z.re - z.im) * (w.re - w.im)
      rw [mul_re, mul_im, h, smul_eq_mul, smul_eq_mul]; ring

/-- The condition `dim W ≥ 2` in Remark 2.1 is needed: for `W = k` and `q(x,x) = x²` the form is
nondegenerate and `J_spin(W, q)` is not simple. -/
theorem JSpin.not_isSimpleRing_line (k : Type*) [Field k] [NeZero (6 : k)] :
    (qform (QuadraticMap.sq (R := k))).Nondegenerate ∧
      ¬ IsSimpleRing (JSpin (QuadraticMap.sq (R := k))) := by
  have h2 := two_ne (k := k)
  constructor
  · have h : ∀ x : k, qform (QuadraticMap.sq (R := k)) x x = x * x := fun x => by
      rw [qform_self]; rfl
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact mul_self_eq_zero.1 ((h x).symm.trans (hx x))
    · exact mul_self_eq_zero.1 ((h x).symm.trans (hx x))
  · intro hs
    let e := lineEquivSq k
    let I : TwoSidedIdeal (JSpin (QuadraticMap.sq (R := k))) :=
      TwoSidedIdeal.mk' {z | (e.toLinearEquiv z).1 = 0} (by simp)
        (fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq, map_add, Prod.fst_add] at *; rw [hx, hy, add_zero])
        (fun {x} hx => by
          simp only [Set.mem_ofPred_eq, map_neg, Prod.fst_neg] at *; rw [hx, neg_zero])
        (fun {x y} hy => by
          simp only [Set.mem_ofPred_eq, e.map_mul, Prod.fst_mul] at *; rw [hy, mul_zero])
        (fun {x y} hx => by
          simp only [Set.mem_ofPred_eq, e.map_mul, Prod.fst_mul] at *; rw [hx, zero_mul])
    have hm : ∀ z, z ∈ I ↔ (e.toLinearEquiv z).1 = 0 := fun z =>
      TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
    rcases eq_bot_or_eq_top I with h | h
    · have h3 : e.toLinearEquiv.symm (0, 1) ∈ I := (hm _).2 (by simp)
      rw [h, TwoSidedIdeal.mem_bot, LinearEquiv.map_eq_zero_iff] at h3
      exact one_ne_zero (congrArg Prod.snd h3)
    · have h3 : e.toLinearEquiv.symm (1, 0) ∈ I := h ▸ TwoSidedIdeal.mem_top _
      rw [hm] at h3
      simp at h3

/-! ### The second model of Example 5.1 -/

section Model

variable [CharZero k] (Q : QuadraticForm k W)

/-- The eiconal algebra of the spin branch, Example 5.1: `V = k ⊕ W` with
`B((a,u),(b,v)) = 6ab + 2q(u,v)` and `(a,u)⋆(b,v) = (-ab + ⅓ q(u,v), av + bu)`. -/
def spinModel : EiconalAlgebra k (k × W) where
  B := LinearMap.mk₂ k (fun x y => 6 * x.1 * y.1 + 2 * qform Q x.2 y.2)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
  mul := LinearMap.mk₂ k
    (fun x y => (-(x.1 * y.1) + 3⁻¹ * qform Q x.2 y.2, x.1 • y.2 + y.1 • x.2))
    (fun _ _ _ => by
      ext
      · simp; ring
      · simp; module)
    (fun _ _ _ => by
      ext
      · simp; ring
      · simp; module)
    (fun _ _ _ => by
      ext
      · simp; ring
      · simp; module)
    (fun _ _ _ => by
      ext
      · simp; ring
      · simp; module)
  symm x y := by
    simp only [LinearMap.mk₂_apply]; rw [qform_symm]; ring
  comm x y := by
    simp only [LinearMap.mk₂_apply]; rw [qform_symm]
    ext
    · simp only; ring
    · simp only; module
  assoc_form x y z := by
    simp only [LinearMap.mk₂_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    ring
  eiconal x := by
    simp only [LinearMap.mk₂_apply, map_add, map_smul, smul_eq_mul]
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]; ring
    · simp only [Prod.smul_snd]; module

@[simp] lemma spinModel_B (x y : k × W) :
    (spinModel Q).B x y = 6 * x.1 * y.1 + 2 * qform Q x.2 y.2 := rfl

@[simp] lemma spinModel_mul (x y : k × W) : (spinModel Q).mul x y =
    (-(x.1 * y.1) + 3⁻¹ * qform Q x.2 y.2, x.1 • y.2 + y.1 • x.2) := rfl

/-- The form of the spin model is nondegenerate when `q` is. -/
theorem spinModel_nondegenerate (hq : (qform Q).Nondegenerate) :
    (spinModel Q).B.Nondegenerate := by
  have key : ∀ x, (∀ y, (spinModel Q).B x y = 0) → x = 0 := by
    intro x hx
    ext
    · simpa using hx (1, 0)
    · simp only [Prod.snd_zero]
      refine hq.1 _ fun v => ?_
      simpa using hx (0, v)
  exact ⟨key, fun y hy => key y fun x => by rw [(spinModel Q).symm]; exact hy x⟩

/-- Example 5.1: the unitization of the spin model is `k ⊕ J_spin(W, q)`. The isomorphism is
`λe + (a, u) ↦ (λ - 2a, (λ + a) 1 + u)`. -/
def spinEquiv : JordanEquiv k (spinModel Q).J (k × JSpin Q) where
  toFun z := (z.re - 2 * z.im.1, ⟨z.re + z.im.1, z.im.2⟩)
  map_add' z w := by
    ext
    · simp; ring
    · simp; ring
    · simp
  map_smul' a z := by
    ext
    · simp; ring
    · simp; ring
    · simp
  invFun p := ⟨3⁻¹ * (p.1 + 2 * p.2.re), (3⁻¹ * (p.2.re - p.1), p.2.im)⟩
  left_inv z := by
    ext
    · simp only; ring
    · simp only; ring
    · rfl
  right_inv p := by
    ext
    · simp only; ring
    · simp only; ring
    · rfl
  map_mul' z w := by
    ext
    · simp only [J.mul_re, J.mul_im, spinModel_B, spinModel_mul, Prod.fst_add, Prod.smul_fst,
        Prod.fst_mul, smul_eq_mul]
      ring
    · simp only [J.mul_re, J.mul_im, spinModel_B, spinModel_mul, Prod.fst_add, Prod.smul_fst,
        Prod.snd_mul, JSpin.mul_re, smul_eq_mul]
      ring
    · simp only [J.mul_im, spinModel_mul, Prod.snd_add, Prod.smul_snd, Prod.snd_mul,
        JSpin.mul_im]
      module

omit [CharZero k] in
/-- The trace of `(b, w) ↦ (αb + φ(w), bv + βw)` on `k × W`. -/
lemma trace_block [FiniteDimensional k W] (α β : k) (φ : W →ₗ[k] k) (v : W)
    (T : Module.End k (k × W)) (hT : ∀ b w, T (b, w) = (α * b + φ w, b • v + β • w)) :
    trace k (k × W) T = α + β * finrank k W := by
  have h : T = LinearMap.prodMap (α • LinearMap.id) (β • LinearMap.id) +
      (LinearMap.inl k k W) ∘ₗ (φ ∘ₗ LinearMap.snd k k W) +
      (LinearMap.inr k k W) ∘ₗ (LinearMap.toSpanSingleton k W v ∘ₗ LinearMap.fst k k W) := by
    ext <;> simp [hT]
  have h1 : (φ ∘ₗ LinearMap.snd k k W) ∘ₗ LinearMap.inl k k W = 0 := by ext; simp
  have h2 : (LinearMap.toSpanSingleton k W v ∘ₗ LinearMap.fst k k W) ∘ₗ
      LinearMap.inr k k W = 0 := by ext; simp
  rw [h, map_add, map_add, LinearMap.trace_prodMap', LinearMap.trace_comp_comm', h1,
    LinearMap.trace_comp_comm' _ (LinearMap.inr k k W), h2]
  simp

variable [FiniteDimensional k W]

/-- In the spin model `Tr L_{(a,u)} = -a + (dim W) a`. For `dim W = 25` this is `24a`. -/
theorem spinModel_trace (x : k × W) :
    trace k _ ((spinModel Q).L x) = ((finrank k W : k) - 1) * x.1 := by
  rw [trace_block (-x.1) x.1 ((3⁻¹ : k) • qform Q x.2) x.2]
  · ring
  · intro b w
    simp only [spinModel_mul, LinearMap.smul_apply, smul_eq_mul]
    ext
    · simp
    · simp only; module

/-- The metric trace vector of the spin model is `((n-2)/6, 0)`, with `n = dim W + 1`. -/
theorem spinModel_rho (hq : (qform Q).Nondegenerate) :
    (spinModel Q).rho (spinModel_nondegenerate Q hq) = (((finrank k W : k) - 1) / 6, 0) := by
  refine MetricAlgebra.eq_of_form (spinModel_nondegenerate Q hq) fun x => ?_
  rw [MetricAlgebra.form_rho, spinModel_trace, spinModel_B]
  simp only [map_zero, LinearMap.zero_apply]
  ring

omit [CharZero k] in
/-- Remark 7.1: on `k ⊕ J_spin(W, q)` the trace of the multiplication by `(z₁, a1 + u)` is
`z₁ + (1 + dim W) a`. The generic trace of `J_spin` is `2a`, so for `dim W = 25` this is
`z₁ + 13 Tr_spin(z₂)`. -/
theorem trace_mulLeft (z : k × JSpin Q) :
    trace k _ (LinearMap.mulLeft k z) = z.1 + (1 + finrank k W : k) * z.2.re := by
  have h : LinearMap.mulLeft k z =
      LinearMap.prodMap (LinearMap.mulLeft k z.1) (LinearMap.mulLeft k z.2) := by
    ext <;> simp
  rw [h, LinearMap.trace_prodMap']
  congr 1
  · have : LinearMap.mulLeft k z.1 = z.1 • LinearMap.id := by ext; simp
    rw [this, map_smul, LinearMap.trace_id, Module.finrank_self]; simp
  · rw [← LinearMap.trace_conj' _ (JSpin.linProd Q),
      trace_block z.2.re z.2.re (qform Q z.2.im) z.2.im]
    · ring
    · intro b w
      change ((z.2 * (⟨b, w⟩ : JSpin Q)).re, (z.2 * (⟨b, w⟩ : JSpin Q)).im) = _
      rw [JSpin.mul_re, JSpin.mul_im, add_comm (z.2.re • w)]

omit [FiniteDimensional k W] in
/-- Remark 7.1: the generic trace of `J`, carried to `k ⊕ J_spin(W, q)`, is
`z₁ + Tr_spin(z₂) = z₁ + 2a`. -/
theorem tr_spinEquiv (z : (spinModel Q).J) : (spinModel Q).tr z =
    ((spinEquiv Q).toLinearEquiv z).1 + 2 * ((spinEquiv Q).toLinearEquiv z).2.re := by
  change 3 * z.re = z.re - 2 * z.im.1 + 2 * (z.re + z.im.1)
  ring

end Model

end EiconalAlgebra
