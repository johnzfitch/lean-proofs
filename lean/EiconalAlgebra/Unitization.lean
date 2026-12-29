/-
"Eiconal Algebras in Dimension Twenty-Six", Sections 2 and 3: the unitization `J = ke ⊕ V` of an
eiconal algebra, the Jordan identity, and Theorem 3.1.

The paper takes the Jordan identity from Springer's cubic construction. Here it is read off the
linearized identity (10), which says that `L_{x⋆x} = -2 L_x² + ⅓ B(x,·) x + ⅙ B(x,x)`: from this
`[L_x, L_{x∘x}] = 0` on `J` follows directly. The converse half of Theorem 3.1 starts from the
cubic norm structures of Definition 2.2, with nothing taken from the literature.
-/
import EiconalAlgebra.Basic
import Mathlib.Algebra.Jordan.Basic
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace EiconalAlgebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (E : EiconalAlgebra k V)

/-! ### The algebra `J = ke ⊕ V` -/

/-- The unitization `J = ke ⊕ V`. The element `a e + x` is `⟨a, x⟩`. -/
@[ext] structure J (E : EiconalAlgebra k V) where
  /-- the coefficient of `e` -/
  re : k
  /-- the component in `V` -/
  im : V

namespace J

variable {E}

/-- `J` as the product `k × V`. -/
def toProd (E : EiconalAlgebra k V) : E.J ≃ k × V where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩

instance : AddCommGroup E.J := (toProd E).addCommGroup
instance : SMul k E.J := ⟨fun a z => ⟨a * z.re, a • z.im⟩⟩

@[simp] lemma add_re (z w : E.J) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : E.J) : (z + w).im = z.im + w.im := rfl
@[simp] lemma sub_re (z w : E.J) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : E.J) : (z - w).im = z.im - w.im := rfl
@[simp] lemma neg_re (z : E.J) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : E.J) : (-z).im = -z.im := rfl
@[simp] lemma zero_re : (0 : E.J).re = 0 := rfl
@[simp] lemma zero_im : (0 : E.J).im = 0 := rfl
@[simp] lemma smul_re (a : k) (z : E.J) : (a • z).re = a * z.re := rfl
@[simp] lemma smul_im (a : k) (z : E.J) : (a • z).im = a • z.im := rfl

instance : Module k E.J where
  one_smul z := by ext <;> simp
  mul_smul a b z := by ext <;> simp [mul_assoc, mul_smul]
  smul_zero a := by ext <;> simp
  smul_add a z w := by ext <;> simp [mul_add]
  add_smul a b z := by ext <;> simp [add_mul, add_smul]
  zero_smul z := by ext <;> simp

/-- The product (4): `(ae + x)∘(be + y) = (ab + ⅓ B(x,y)) e + a y + b x + x⋆y`. -/
instance : Mul E.J :=
  ⟨fun z w => ⟨z.re * w.re + 3⁻¹ * E.B z.im w.im, z.re • w.im + w.re • z.im + E.mul z.im w.im⟩⟩

instance : One E.J := ⟨⟨1, 0⟩⟩

@[simp] lemma one_re : (1 : E.J).re = 1 := rfl
@[simp] lemma one_im : (1 : E.J).im = 0 := rfl
@[simp] lemma mul_re (z w : E.J) : (z * w).re = z.re * w.re + 3⁻¹ * E.B z.im w.im := rfl
@[simp] lemma mul_im (z w : E.J) :
    (z * w).im = z.re • w.im + w.re • z.im + E.mul z.im w.im := rfl

instance : NonAssocCommRing E.J :=
  { (inferInstance : AddCommGroup E.J), (inferInstance : Mul E.J), (inferInstance : One E.J) with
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
      · simp only [mul_re]; rw [E.symm, mul_comm x.re]
      · simp only [mul_im]; rw [E.comm]; module }

instance : IsScalarTower k E.J E.J where
  smul_assoc a x y := by
    ext
    · simp; ring
    · simp; module

instance : SMulCommClass k E.J E.J where
  smul_comm a x y := by
    ext
    · simp; ring
    · simp; module

/-- `J` as the vector space `k × V`. -/
def linProd (E : EiconalAlgebra k V) : E.J ≃ₗ[k] k × V :=
  { toProd E with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

instance [FiniteDimensional k V] : FiniteDimensional k E.J :=
  Module.Finite.equiv (linProd E).symm

theorem finrank_eq [FiniteDimensional k V] :
    Module.finrank k E.J = Module.finrank k V + 1 := by
  rw [(linProd E).finrank_eq, Module.finrank_prod, Module.finrank_self, add_comm]

instance : Nontrivial E.J := ⟨⟨1, 0, fun h => one_ne_zero (congrArg J.re h : (1 : k) = 0)⟩⟩

/-- The inclusion `V → J`. -/
def ofV (E : EiconalAlgebra k V) : V →ₗ[k] E.J where
  toFun x := ⟨0, x⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] lemma ofV_re (x : V) : (ofV E x).re = 0 := rfl
@[simp] lemma ofV_im (x : V) : (ofV E x).im = x := rfl

lemma ofV_injective : Function.Injective (ofV E) := fun _ _ h => congrArg J.im h

lemma eq_add (z : E.J) : z = z.re • 1 + ofV E z.im := by ext <;> simp

/-- The traceless product and the Jordan product: `x∘y = ⅓ B(x,y) e + x⋆y`. -/
lemma ofV_mul (x y : V) :
    ofV E x * ofV E y = (3⁻¹ * E.B x y) • (1 : E.J) + ofV E (E.mul x y) := by
  ext <;> simp

/-! ### The Jordan identity -/

/-- `L_{x⋆x} = -2 L_x² + ⅓ B(x,·) x + ⅙ B(x,x)`, as an identity of vectors. -/
lemma sq_mul [NeZero (6 : k)] (x y : V) : E.mul (E.mul x x) y =
    (3 : k)⁻¹ • E.B x y • x + (6⁻¹ * E.B x x) • y - (2 : k) • E.mul x (E.mul x y) := by
  rw [E.comm, ← E.linE x y]; module

/-- The operators of multiplication by `x` and by `x⋆x` commute on `J`: this is the Jordan
identity for elements of `V`. -/
lemma commute_sq [NeZero (6 : k)] (x : V) (w : E.J) :
    ofV E x * (ofV E (E.mul x x) * w) = ofV E (E.mul x x) * (ofV E x * w) := by
  have h1 : E.B x (E.mul (E.mul x x) w.im) = E.B (E.mul x x) (E.mul x w.im) := by
    rw [E.symm x, E.comm (E.mul x x), ← E.symm (E.mul x w.im), E.comm x w.im, E.assoc_form,
      E.assoc_form, E.comm x (E.mul x x), E.comm x]
  ext
  · simp [h1, E.symm x (E.mul x x)]
  · have h2 := sq_mul (E := E) x w.im
    have h3 := sq_mul (E := E) x (E.mul x w.im)
    have h4 : E.B x (E.mul x w.im) = E.B (E.mul x x) w.im := by rw [← E.mul_adj]
    simp only [mul_im, ofV_im, ofV_re, mul_re, zero_smul, zero_add, zero_mul, map_add, map_smul,
      h2, h3, h4, map_sub, E.comm (E.mul x x) x]
    module

/-- The Jordan identity: `J` is a commutative Jordan algebra (part of Theorem 3.1). -/
instance isCommJordan [NeZero (6 : k)] : IsCommJordan E.J where
  lmul_comm_rmul_rmul z w := by
    have h2 : z * z = (z.re ^ 2 + 3⁻¹ * E.B z.im z.im) • 1 + (2 * z.re) • ofV E z.im +
        ofV E (E.mul z.im z.im) := by
      ext
      · simp; ring
      · simp; module
    have h1 : z = z.re • 1 + ofV E z.im := eq_add z
    generalize z.re = a at h1 h2
    generalize z.im = x at h1 h2
    rw [h2, h1]
    have c1 : ofV E x * w * ofV E (E.mul x x) = ofV E x * (w * ofV E (E.mul x x)) := by
      rw [mul_comm w, commute_sq, mul_comm]
    have c2 : ofV E x * w * ofV E x = ofV E x * (w * ofV E x) := by
      rw [mul_comm w, mul_comm]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, c1, c2]

end J

/-! ### Generic trace, norm and adjoint -/

/-- `Tr(ae + x) = 3a`. -/
def tr : E.J →ₗ[k] k where
  toFun z := 3 * z.re
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp [mul_left_comm]

/-- `N(ae + x) = a³ - (a/2) B(x,x) + C(x)`, equation (5). -/
def norm (z : E.J) : k := z.re ^ 3 - z.re / 2 * E.B z.im z.im + E.C z.im

/-- `S(ae + x) = 3a² - ½ B(x,x)`. -/
def quadTrace (z : E.J) : k := 3 * z.re ^ 2 - 2⁻¹ * E.B z.im z.im

/-- `T(ae + x, be + y) = 3ab + B(x,y)`, equation (6). -/
def traceForm : LinearMap.BilinForm k E.J :=
  LinearMap.mk₂ k (fun z w => 3 * z.re * w.re + E.B z.im w.im)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

/-- `(ae + x)^# = (a² - ⅙ B(x,x)) e + x⋆x - a x`, equation (7). -/
def sharp (z : E.J) : E.J := ⟨z.re ^ 2 - 6⁻¹ * E.B z.im z.im, E.mul z.im z.im - z.re • z.im⟩

@[simp] lemma tr_apply (z : E.J) : E.tr z = 3 * z.re := rfl
@[simp] lemma traceForm_apply (z w : E.J) :
    E.traceForm z w = 3 * z.re * w.re + E.B z.im w.im := rfl

lemma traceForm_symm (z w : E.J) : E.traceForm z w = E.traceForm w z := by
  simp [E.symm z.im]; ring

/-- `T(z, w) = Tr(z ∘ w)`. -/
lemma traceForm_eq_tr [NeZero (6 : k)] (z w : E.J) : E.traceForm z w = E.tr (z * w) := by
  have := three_ne (k := k)
  simp; field_simp

/-- The bilinear trace is associative: `T(u∘v, w) = T(u, v∘w)`. -/
theorem traceForm_assoc [NeZero (6 : k)] (u v w : E.J) :
    E.traceForm (u * v) w = E.traceForm u (v * w) := by
  have := three_ne (k := k)
  simp only [traceForm_apply, J.mul_re, J.mul_im, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, E.assoc_form]
  field_simp
  ring

theorem traceForm_nondegenerate [NeZero (6 : k)] (hB : E.B.Nondegenerate) :
    E.traceForm.Nondegenerate := by
  have key : ∀ z : E.J, (∀ w, E.traceForm z w = 0) → z = 0 := by
    intro z hz
    have h1 := hz 1
    have h2 : z.im = 0 := MetricAlgebra.eq_zero hB fun y => by simpa using hz (J.ofV E y)
    ext
    · simpa [three_ne (k := k)] using h1
    · simpa using h2
  exact ⟨key, fun z hz => key z fun w => by rw [traceForm_symm]; exact hz w⟩

/-- The Cayley-Hamilton identity `z³ - Tr(z) z² + S(z) z - N(z) e = 0`. -/
theorem cayley_hamilton [NeZero (6 : k)] (z : E.J) :
    z * (z * z) - E.tr z • (z * z) + E.quadTrace z • z - E.norm z • 1 = 0 := by
  have h2 := two_ne (k := k)
  have h3 := three_ne (k := k)
  have h6 := six_ne (k := k)
  have hc : E.B z.im (E.mul z.im z.im) = 3 * E.C z.im := by
    rw [MetricAlgebra.C_def, E.symm]; field_simp
  ext
  · simp only [norm, quadTrace, J.add_re, J.sub_re, J.smul_re, J.mul_re, J.mul_im, tr_apply,
      J.one_re, map_add, map_smul, smul_eq_mul, J.zero_re, hc]
    field_simp; ring
  · simp only [norm, quadTrace, J.add_im, J.sub_im, J.smul_im, J.mul_re, J.mul_im, tr_apply,
      J.one_im, map_add, map_smul, J.zero_im, E.eiconal]
    match_scalars <;> field_simp <;> ring

end EiconalAlgebra
