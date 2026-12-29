# Eiconal Algebras in Dimension Twenty-Six: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`eiconal-algebras`](https://github.com/johnzfitch/eiconal-algebras). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Definition 3.1 (Eiconal algebra)

A symmetric bilinear form `B` on `V` and a commutative product `⋆` with (M) `B(x ⋆ y, z) = B(x, y ⋆ z)` and (E) `x ⋆ (x ⋆ x) = ⅙ B(x,x) x`. Equations (2) and (3): `c(x,y,z) = B(x ⋆ y, z)`, `C(x) = ⅓ c(x,x,x)`, and `x ⋆ x` is the `B`-gradient of `C`.

```lean
-- Basic.lean
structure EiconalAlgebra.MetricAlgebra (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  /-- the symmetric bilinear form -/
  B : LinearMap.BilinForm k V
  /-- the product `x ⋆ y` -/
  mul : V →ₗ[k] V →ₗ[k] V
  symm : ∀ x y, B x y = B y x
  comm : ∀ x y, mul x y = mul y x
  assoc_form : ∀ x y z, B (mul x y) z = B x (mul y z)

structure EiconalAlgebra (k V : Type*) [Field k] [AddCommGroup V] [Module k V] extends
    EiconalAlgebra.MetricAlgebra k V where
  eiconal : ∀ x, mul x (mul x x) = (6⁻¹ * B x x) • x

abbrev L (x : V) : Module.End k V := E.mul x

def c (x y z : V) : k := E.B (E.mul x y) z

def C (x : V) : k := 3⁻¹ * E.c x x x

def HasGradient (B : LinearMap.BilinForm k V) (F : V → k) (x g : V) : Prop :=
  ∀ y, ∃ p : Polynomial k, (∀ t, p.eval t = F (x + t • y)) ∧ p.coeff 1 = B g y
```

## Definition 2.1 (Albert algebra)

An Albert algebra over `k` is a central simple exceptional Jordan algebra; exceptional means not special. The paper adds that it has dimension 27 and becomes `H₃(𝕆)` after a field extension. `IsAlbert` does not ask that the algebra is central. For `J = ke ⊕ V` of dimension 27 this follows (`IsAlbert.central`), and the field extension is `isAlbert_iff_herm3`. In general the dimension 27 needs a central algebra: `exists_albert_dim_54`.

```lean
-- Special.lean
def IsSpecial (k : Type u) (J : Type v) [Field k] [NonUnitalNonAssocRing J] [Module k J] : Prop :=
  ∃ (A : Type (max u v)) (_ : Ring A) (_ : Algebra k A) (φ : J →ₗ[k] A),
    Function.Injective φ ∧ ∀ x y, (2 : k) • φ (x * y) = φ x * φ y + φ y * φ x

def IsExceptional (k : Type u) (J : Type v) [Field k] [NonUnitalNonAssocRing J] [Module k J] :
    Prop := ¬ IsSpecial k J

structure IsAlbert (k : Type u) (J : Type v) [Field k] [NonAssocCommRing J] [IsCommJordan J]
    [Module k J] : Prop where
  /-- an Albert algebra is simple -/
  simple : IsSimpleRing J
  /-- an Albert algebra is not special -/
  exceptional : IsExceptional k J
```

```lean
-- Central.lean
-- assumes [CharZero k]; [FiniteDimensional k V]
theorem central_of_rho (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0) (hn : 3 ≤ finrank k V)
    (T : E.J → E.J) (h1 : ∀ x y, T (x * y) = x * T y) : ∃ a : k, ∀ x, T x = a • x

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem IsAlbert.central (hB : E.B.Nondegenerate) (hn : finrank k V = 26) (h : IsAlbert k E.J)
    (T : E.J → E.J) (h1 : ∀ x y, T (x * y) = x * T y) : ∃ a : k, ∀ x, T x = a • x

theorem special_of_nonunital {k J A : Type*} [Field k] [NonUnitalNonAssocRing J] [Module k J]
    [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] (φ : J →ₗ[k] A)
    (h1 : Function.Injective φ) (h2 : ∀ x y, (2 : k) • φ (x * y) = φ x * φ y + φ y * φ x) :
    IsSpecial k J
```

```lean
-- SpinFactor.lean
structure JordanEquiv (k A B : Type*) [Field k] [NonUnitalNonAssocRing A] [Module k A]
    [NonUnitalNonAssocRing B] [Module k B] extends A ≃ₗ[k] B where
  /-- the equivalence respects products -/
  map_mul' : ∀ x y, toFun (x * y) = toFun x * toFun y
```

```lean
-- AlbertModel.lean
def Herm3 : Submodule k (Matrix (Fin 3) (Fin 3) (Oct k)) where
  carrier := {M | M.IsHermitian}
  add_mem' h h' := Matrix.IsHermitian.add h h'
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' a M h := by
    refine Matrix.ext fun i j => ?_
    have h1 : star (M j i) = M i j := congrFun (congrFun h i) j
    change star (a • M j i) = a • M i j
    rw [Oct.star_smul', h1]
```

```lean
-- Coordinates.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate;
--   hn : Module.finrank k V = 26
theorem isAlbert_iff_herm3 (K : Type w) [Field K] [Algebra k K] [IsAlgClosed K] :
    IsAlbert k E.J ↔ Nonempty (JordanEquiv K (K ⊗[k] E.J) (Herm3 K))

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate;
--   hn : Module.finrank k V = 26
theorem isAlbert_baseChange (ha : IsAlbert k E.J) (K : Type w) [Field K] [CharZero K]
    [Algebra k K] : IsAlbert K (E.baseChange K).J
```

```lean
-- Remarks.lean
-- assumes [CharZero k]; [FiniteDimensional k V]
theorem isAlbert_restrictScalars (hB : E.B.Nondegenerate) (hn : finrank k V = 26)
    (ha : IsAlbert k E.J) (K : Type w) [Field K] [CharZero K] [Algebra k K]
    [Module k (E.baseChange K).J] [IsScalarTower k K (E.baseChange K).J] :
    IsAlbert k (E.baseChange K).J ∧ finrank k (E.baseChange K).J = finrank k K * 27

theorem exists_albert_dim_54 :
    IsAlbert ℝ ((albertModel ℝ).baseChange ℂ).J ∧
      finrank ℝ ((albertModel ℝ).baseChange ℂ).J = 54
```

```lean
-- SplitOctonions.lean
def zornMul {k : Type*} [Field k] (x y : Fin 8 → k) : Fin 8 → k := ![
      x 0 * y 0 + (x 1 * y 4 + x 2 * y 5 + x 3 * y 6),
      x 0 * y 1 + y 7 * x 1 - (x 5 * y 6 - x 6 * y 5),
      x 0 * y 2 + y 7 * x 2 - (x 6 * y 4 - x 4 * y 6),
      x 0 * y 3 + y 7 * x 3 - (x 4 * y 5 - x 5 * y 4),
      y 0 * x 4 + x 7 * y 4 + (x 2 * y 3 - x 3 * y 2),
      y 0 * x 5 + x 7 * y 5 + (x 3 * y 1 - x 1 * y 3),
      y 0 * x 6 + x 7 * y 6 + (x 1 * y 2 - x 2 * y 1),
      x 7 * y 7 + (x 4 * y 1 + x 5 * y 2 + x 6 * y 3)]

theorem oct_split (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ θ : Oct k ≃ₗ[k] (Fin 8 → k), ∀ x y, θ (x * y) = zornMul (θ x) (θ y)
```

## Definition 2.2 (Cubic norm data)

A cubic norm structure `(J, N, #, e)`: `N(e) = 1`, `e × x = T(x) e - x`, `N(x; y) = T(x^#, y)`, `(x^#)^# = N(x) x`; and Springer's product (1).

```lean
-- CubicNorm.lean
structure CubicData (k J : Type*) [Field k] [AddCommGroup J] [Module k J] where
  /-- the symmetric trilinear form with `N(x) = n(x, x, x)` -/
  n : J →ₗ[k] J →ₗ[k] J →ₗ[k] k
  /-- the bilinear map `x × y = (x + y)^# - x^# - y^#` -/
  cross : J →ₗ[k] J →ₗ[k] J
  /-- the base point -/
  e : J
  n_swap : ∀ x y z, n x y z = n y x z
  n_swap' : ∀ x y z, n x y z = n x z y
  cross_comm : ∀ x y, cross x y = cross y x

def norm (x : J) : k := D.n x x x

def dnorm (x y : J) : k := 3 * D.n x x y

def sharp (x : J) : J := (2 : k)⁻¹ • D.cross x x

def tr : J →ₗ[k] k := (3 : k) • D.n D.e D.e

def S (x y : J) : k := 6 * D.n x y D.e

def T : LinearMap.BilinForm k J :=
  LinearMap.mk₂ k (fun x y => D.tr x * D.tr y - D.S x y)
    (fun _ _ _ => by simp [S]; ring) (fun _ _ _ => by simp [S]; ring)
    (fun _ _ _ => by simp [S]; ring) (fun _ _ _ => by simp [S]; ring)

def prod (x y : J) : J :=
  (2 : k)⁻¹ • (D.cross x y + D.tr x • y + D.tr y • x - D.S x y • D.e)

structure CubicNorm (k J : Type*) [Field k] [AddCommGroup J] [Module k J] extends
    CubicData k J where
  norm_e : toCubicData.norm e = 1
  e_cross : ∀ x, cross e x = toCubicData.tr x • e - x
  dnorm_eq : ∀ x y, toCubicData.dnorm x y = toCubicData.T (toCubicData.sharp x) y
  sharp_sharp : ∀ x, toCubicData.sharp (toCubicData.sharp x) = toCubicData.norm x • x
```

## Remark 2.1 (Notation for the two branches)

`J_spin(W, q) = k1 ⊕ W` with `u ∘ v = q(u,v) 1`; it has dimension `1 + dim W` and, for `dim W ≥ 2`, is simple of degree 2. For `dim W = 1` it can be `k × k`.

```lean
-- SpinFactor.lean
def qform (Q : QuadraticForm k W) : LinearMap.BilinForm k W := (2⁻¹ : k) • Q.polarBilin

@[ext] structure JSpin (Q : QuadraticForm k W) where
  /-- the coefficient of `1` -/
  re : k
  /-- the component in `W` -/
  im : W

theorem JSpin.quadratic {Q : QuadraticForm k W} (z : JSpin Q) :
    z * z - (2 * z.re) • z + (z.re ^ 2 - qform Q z.im z.im) • 1 = 0

theorem JSpin.isSimpleRing {Q : QuadraticForm k W} [FiniteDimensional k W]
    (hq : (qform Q).Nondegenerate) (h2 : 2 ≤ finrank k W) : IsSimpleRing (JSpin Q)

-- assumes [NeZero (6 : k)]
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

-- assumes [NeZero (6 : k)]
theorem JSpin.not_isSimpleRing_line (k : Type*) [Field k] [NeZero (6 : k)] :
    (qform (QuadraticMap.sq (R := k))).Nondegenerate ∧
      ¬ IsSimpleRing (JSpin (QuadraticMap.sq (R := k)))
```

```lean
-- Remarks.lean
theorem JSpin.genericDegree_eq_two [Nontrivial W] (Q : QuadraticForm k W) :
    genericDegree k (JSpin Q) = 2
```

## Theorem 3.1 (Unitization)

For a nondegenerate eiconal algebra over a field with `6 ≠ 0`, `J = ke ⊕ V` with the product (4) is a unital cubic Jordan algebra with norm (5), bilinear trace (6) and adjoint (7). Conversely the trace-zero space of a cubic Jordan algebra with nondegenerate `T`, with the product (8), is a nondegenerate eiconal algebra, and the two assignments are mutually inverse.

```lean
-- Unitization.lean
@[ext] structure J (E : EiconalAlgebra k V) where
  /-- the coefficient of `e` -/
  re : k
  /-- the component in `V` -/
  im : V

def tr : E.J →ₗ[k] k where
  toFun z := 3 * z.re
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp [mul_left_comm]

def norm (z : E.J) : k := z.re ^ 3 - z.re / 2 * E.B z.im z.im + E.C z.im

def quadTrace (z : E.J) : k := 3 * z.re ^ 2 - 2⁻¹ * E.B z.im z.im

def traceForm : LinearMap.BilinForm k E.J :=
  LinearMap.mk₂ k (fun z w => 3 * z.re * w.re + E.B z.im w.im)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

def sharp (z : E.J) : E.J := ⟨z.re ^ 2 - 6⁻¹ * E.B z.im z.im, E.mul z.im z.im - z.re • z.im⟩

-- assumes [NeZero (6 : k)]
theorem cayley_hamilton [NeZero (6 : k)] (z : E.J) :
    z * (z * z) - E.tr z • (z * z) + E.quadTrace z • z - E.norm z • 1 = 0
```

```lean
-- CubicNorm.lean
-- assumes [NeZero (6 : k)]
def cubicNorm : CubicNorm k E.J where
  toCubicData := E.cubicData
  norm_e := by
    rw [cubicData_norm]; change E.norm 1 = 1
    simp [norm, MetricAlgebra.C_def]
  e_cross z := by
    rw [cubicData_tr]
    change E.cross 1 z = E.tr z • 1 - z
    ext
    · simp; ring
    · simp
  dnorm_eq z w := by
    rw [cubicData_sharp, cubicData_T]
    have h2 := two_ne (k := k)
    have h3 := three_ne (k := k)
    have h6 := six_ne (k := k)
    change 3 * E.normTri z z w = _
    rw [normTri_apply]
    simp only [sharp, traceForm_apply, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    field_simp; ring
  sharp_sharp z := by rw [cubicData_sharp, cubicData_sharp, cubicData_norm, sharp_sharp]

-- assumes [NeZero (6 : k)]
theorem unitization {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (E : EiconalAlgebra k V) [NeZero (6 : k)] (hB : E.B.Nondegenerate) :
    (∀ (a b : k) (x y : V), (⟨a, x⟩ * ⟨b, y⟩ : E.J) =
        ⟨a * b + 3⁻¹ * E.B x y, a • y + b • x + E.mul x y⟩) ∧
      (∀ z : E.J, 1 * z = z) ∧ (∀ z w : E.J, z * w = w * z) ∧
      (∀ z w : E.J, z * w * (z * z) = z * (w * (z * z))) ∧
      E.cubicNorm.e = 1 ∧ (∀ z w : E.J, E.cubicNorm.prod z w = z * w) ∧
      (∀ (a : k) (x : V), E.cubicNorm.norm ⟨a, x⟩ = a ^ 3 - a / 2 * E.B x x + E.C x) ∧
      (∀ (a b : k) (x y : V), E.cubicNorm.T ⟨a, x⟩ ⟨b, y⟩ = 3 * a * b + E.B x y) ∧
      (∀ (a : k) (x : V), E.cubicNorm.sharp ⟨a, x⟩ =
        ⟨a ^ 2 - 6⁻¹ * E.B x x, E.mul x x - a • x⟩) ∧
      E.cubicNorm.T.Nondegenerate

-- assumes [NeZero (6 : k)]
def toEiconal : EiconalAlgebra k D.V₀ where
  B := D.T.restrict D.V₀
  mul := D.starMul
  symm x y := D.T_symm x y
  comm x y := by ext; rw [starMul_coe, starMul_coe, D.prod_comm, D.T_symm]
  assoc_form x y z := by
    change D.T (D.starMul x y : J) z = D.T x (D.starMul y z : J)
    rw [starMul_coe, starMul_coe, map_sub, map_sub, LinearMap.sub_apply, map_smul, map_smul,
      LinearMap.smul_apply, D.T_e_coe, D.T_symm x D.e, D.T_e_coe, D.T_assoc, smul_zero, smul_zero]
  eiconal x := by
    have h2 := two_ne (k := k)
    have h3 := three_ne (k := k)
    have h6 := six_ne (k := k)
    have hx : D.tr (x : J) = 0 := x.2
    have hT : D.T (x : J) x = - D.S (x : J) x := by rw [CubicData.T_apply, hx]; ring
    have hN : D.T (x : J) (D.sharp x) = 3 * D.norm (x : J) := by
      rw [D.T_symm, ← D.dnorm_eq]; rfl
    have hs : (D.starMul x x : J) = D.sharp x - (6⁻¹ * D.S (x : J) x) • D.e := by
      rw [starMul_coe, D.prod_self, hx, hT]
      match_scalars <;> field_simp
      ring
    ext
    rw [starMul_coe, hs, D.prod_comm, D.prod_sub_left, D.prod_smul_left, D.prod_comm D.e,
      D.prod_e, D.prod_comm _ (x : J), D.prod_sharp, map_sub, map_smul, hN, D.T_e, hx]
    change _ = (6⁻¹ * D.T (x : J) x) • (x : J)
    rw [hT]
    match_scalars <;> field_simp
    ring

-- assumes [NeZero (6 : k)]
theorem trace_zero_space {k J : Type*} [Field k] [AddCommGroup J] [Module k J] [NeZero (6 : k)]
    (D : CubicNorm k J) (hT : D.T.Nondegenerate) :
    D.toEiconal.B.Nondegenerate ∧ (∀ x y : D.V₀, D.toEiconal.B x y = D.T (x : J) y) ∧
      (∀ x y : D.V₀, (D.toEiconal.mul x y : J) = D.prod x y - (3⁻¹ * D.toEiconal.B x y) • D.e) ∧
      ∃ φ : D.toEiconal.J ≃ₗ[k] J, (∀ z, φ z = z.re • D.e + (z.im : J)) ∧ φ 1 = D.e ∧
        (∀ z w, φ (z * w) = D.prod (φ z) (φ w)) ∧ (∀ z, D.norm (φ z) = D.toEiconal.norm z) ∧
        ∀ z, φ (D.toEiconal.sharp z) = D.sharp (φ z)

-- assumes [NeZero (6 : k)]
def traceZeroEquiv {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (E : EiconalAlgebra k V) [NeZero (6 : k)] : V ≃ₗ[k] E.cubicNorm.V₀ where
  toFun x := ⟨J.ofV E x, by
    rw [LinearMap.mem_ker]; exact (E.cubicData_tr _).trans (by simp)⟩
  map_add' x y := by ext1; simp
  map_smul' a x := by ext1; simp
  invFun z := (z : E.J).im
  left_inv x := rfl
  right_inv z := by
    have h : E.tr (z : E.J) = 0 := (E.cubicData_tr _).symm.trans z.2
    have h' : (z : E.J).re = 0 := by simpa [three_ne (k := k)] using h
    ext
    · simp [h']
    · simp

-- assumes [NeZero (6 : k)]
theorem traceZeroEquiv_form {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (E : EiconalAlgebra k V) [NeZero (6 : k)] (x y : V) :
    E.cubicNorm.toEiconal.B (E.traceZeroEquiv x) (E.traceZeroEquiv y) = E.B x y

-- assumes [NeZero (6 : k)]
theorem traceZeroEquiv_mul {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (E : EiconalAlgebra k V) [NeZero (6 : k)] (x y : V) :
    E.traceZeroEquiv (E.mul x y) =
      E.cubicNorm.toEiconal.mul (E.traceZeroEquiv x) (E.traceZeroEquiv y)
```

## Corollary 3.2 (Polarized eiconal identity)

`x⋆(y⋆z) + y⋆(z⋆x) + z⋆(x⋆y) = ⅙ (B(x,y) z + B(y,z) x + B(z,x) y)`.

```lean
-- Basic.lean
-- assumes [NeZero (6 : k)]
theorem polarized [NeZero (6 : k)] (x y z : V) :
    E.mul x (E.mul y z) + E.mul y (E.mul z x) + E.mul z (E.mul x y) =
      (6 : k)⁻¹ • (E.B x y • z + E.B y z • x + E.B z x • y)
```

## Corollary 3.3 (Eiconal form)

`∇C(x) = x ⋆ x` and `B(∇C(x), ∇C(x)) = ⅙ B(x,x)²` in an eiconal algebra; conversely a cubic form with this equation defines an eiconal algebra by (3).

```lean
-- Basic.lean
theorem eiconal_equation [CharZero k] (x : V) :
    HasGradient E.B E.C x (E.mul x x) ∧
      E.B (E.mul x x) (E.mul x x) = 6⁻¹ * E.B x x ^ 2

theorem MetricAlgebra.eiconal_iff [CharZero k] (A : MetricAlgebra k V) (hB : A.B.Nondegenerate) :
    (∀ x, A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x) ↔
      ∀ x g, HasGradient A.B A.C x g → A.B g g = 6⁻¹ * A.B x x ^ 2

-- assumes [CharZero k];
--   h : ∀ (x g : V), HasGradient B (fun x ↦ 3⁻¹ * ((c x) x) x) x g → (B g) g = 6⁻¹ * (B x) x ^ 2
noncomputable def ofCubic [FiniteDimensional k V] (B : LinearMap.BilinForm k V)
    (hB : B.Nondegenerate) (hs : ∀ x y, B x y = B y x) (c : V →ₗ[k] V →ₗ[k] V →ₗ[k] k)
    (h12 : ∀ x y z, c x y z = c y x z) (h23 : ∀ x y z, c x y z = c x z y) : MetricAlgebra k V :=
  have key : ∀ x y z, B ((c.compr₂ (B.toDual hB).symm.toLinearMap) x y) z = c x y z :=
    fun x y z => LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) (c x y) z
  { B := B
    mul := c.compr₂ (B.toDual hB).symm.toLinearMap
    symm := hs
    comm := fun x y => by
      rw [← sub_eq_zero]
      exact hB.1 _ fun z => by rw [map_sub, LinearMap.sub_apply, key, key, h12, sub_self]
    assoc_form := fun x y z => by rw [key, hs, key, h12, h23, h12, h23, h12] }
```

## Lemma 4.1 (Degree exactly three)

If `dim V ≥ 2` then `J` has generic degree 3, and `N`, `Tr`, `S`, `T` are its generic norm, trace, quadratic trace and trace form.

```lean
-- Degree.lean
def pw {A : Type*} [NonAssocRing A] (z : A) : ℕ → A
  | 0 => 1
  | n + 1 => z * pw z n

noncomputable def elementDegree (k : Type*) {A : Type*} [Field k] [NonAssocRing A] [Module k A]
    (z : A) : ℕ := finrank k (Submodule.span k (Set.range (pw z)))

noncomputable def genericDegree (k A : Type*) [Field k] [NonAssocRing A] [Module k A] : ℕ :=
  sSup (Set.range (elementDegree k (A := A)))

-- assumes [CharZero k]
theorem genericDegree_eq_three [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h2 : 2 ≤ finrank k V) : genericDegree k E.J = 3

-- assumes [CharZero k]
theorem generic_invariants_unique [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h2 : 2 ≤ finrank k V) (t : E.J →ₗ[k] k) (s : QuadraticForm k E.J)
    (n : E.J →ₗ[k] E.J →ₗ[k] E.J →ₗ[k] k) (hn : ∀ x y z, n x y z = n y x z)
    (hn' : ∀ x y z, n x y z = n x z y)
    (h : ∀ z : E.J, z * (z * z) - t z • (z * z) + s z • z - n z z z • 1 = 0) :
    t = E.tr ∧ (∀ z, s z = E.quadTrace z) ∧ ∀ z, n z z z = E.norm z
```

## Remark 4.1

For `dim V = 1`, `μ² = s/6`; for `s = 6`, `μ = 1` the norm is `(a-b)²(a+2b)` and `J ≅ k × k`.

```lean
-- Degree.lean
-- assumes [CharZero k]
theorem one_dim (E : EiconalAlgebra k V) {v : V} (hv : v ≠ 0) {μ : k} (h : E.mul v v = μ • v) :
    μ ^ 2 = E.B v v / 6

def line (k : Type*) [Field k] [CharZero k] : EiconalAlgebra k k where
  B := (6 : k) • LinearMap.mul k k
  mul := LinearMap.mul k k
  symm x y := by simp [mul_comm]
  comm x y := by simp [mul_comm]
  assoc_form x y z := by simp [mul_assoc]
  eiconal x := by simp; ring

-- assumes [CharZero k]
theorem line_norm (a b : k) : (line k).norm ⟨a, b⟩ = a ^ 3 - 3 * a * b ^ 2 + 2 * b ^ 3 ∧
    (line k).norm ⟨a, b⟩ = (a - b) ^ 2 * (a + 2 * b)

def lineEquiv (k : Type*) [Field k] [CharZero k] : (line k).J ≃ₗ[k] k × k where
  toFun z := (z.re + 2 * z.im, z.re - z.im)
  map_add' z w := by ext <;> simp <;> ring
  map_smul' a z := by ext <;> simp <;> ring
  invFun p := ⟨(p.1 + 2 * p.2) / 3, (p.1 - p.2) / 3⟩
  left_inv z := by ext <;> simp only <;> ring
  right_inv p := by ext <;> simp only <;> ring

-- assumes [CharZero k]
theorem lineEquiv_mul (z w : (line k).J) :
    lineEquiv k (z * w) = lineEquiv k z * lineEquiv k w
```

## Proposition 4.2 (Separability)

`J` is separable, hence semisimple, and stays so under every scalar extension.

```lean
-- BaseChange.lean
-- assumes [CharZero k]
noncomputable def baseChange : EiconalAlgebra K (K ⊗[k] V) where
  B := LinearMap.BilinForm.baseChange K E.B
  mul := LinearMap.BilinMap.baseChange K E.mul
  symm x y := (LinearMap.BilinForm.IsSymm.baseChange (A := K) (B₂ := E.B)
    ⟨fun x y => E.symm x y⟩).eq x y
  comm := LinearMap.BilinMap.baseChange_isSymm E.comm
  assoc_form x y z := by
    induction x with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul a x =>
    induction y with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul b y =>
    induction z with
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul c z => simp [E.assoc_form, mul_assoc]
  eiconal x := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have key : ∀ x y z : K ⊗[k] V,
        LinearMap.BilinMap.baseChange K E.mul x (LinearMap.BilinMap.baseChange K E.mul y z) +
          LinearMap.BilinMap.baseChange K E.mul y (LinearMap.BilinMap.baseChange K E.mul z x) +
          LinearMap.BilinMap.baseChange K E.mul z (LinearMap.BilinMap.baseChange K E.mul x y) =
        (6 : K)⁻¹ • (LinearMap.BilinForm.baseChange K E.B x y • z +
          LinearMap.BilinForm.baseChange K E.B y z • x +
          LinearMap.BilinForm.baseChange K E.B z x • y) := by
      intro x y z
      induction x with
      | add x x' hx hx' =>
        simp only [map_add, LinearMap.add_apply]
        linear_combination (norm := module) hx + hx'
      | tmul a x =>
      induction y with
      | add x x' hx hx' =>
        simp only [map_add, LinearMap.add_apply]
        linear_combination (norm := module) hx + hx'
      | tmul b y =>
      induction z with
      | add x x' hx hx' =>
        simp only [map_add, LinearMap.add_apply]
        linear_combination (norm := module) hx + hx'
      | tmul c z =>
        simp only [LinearMap.BilinMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul]
        rw [show b * (c * a) = a * (b * c) by ring, show c * (a * b) = a * (b * c) by ring,
          ← tmul_add, ← tmul_add, E.polarized x y z]
        have h6 : (6 : K)⁻¹ = algebraMap k K (6⁻¹) := by rw [map_inv₀, map_ofNat]
        simp only [tmul_smul, tmul_add, smul_add, smul_tmul', h6, smul_eq_mul,
          algebraMap_smul, smul_mul_assoc, ← mul_assoc]
        rw [show b * c * a = a * b * c by ring, show c * a * b = a * b * c by ring]
    have h := key x x x
    refine smul_right_injective _ (three_ne (k := K)) ?_
    linear_combination (norm := module) h

-- assumes [CharZero k]
noncomputable def baseChangeRing : K ⊗[k] E.J ≃+* (E.baseChange K).J :=
  { E.baseChangeJ K with
    map_mul' := E.baseChangeJ_mul K }
```

```lean
-- Semisimple.lean
-- assumes [CharZero k]
theorem semisimple [FiniteDimensional k V] (hB : E.B.Nondegenerate) :
    ∃ s : Set (TwoSidedIdeal E.J), s.Finite ∧ sSupIndep s ∧ sSup s = ⊤ ∧
      ∀ I ∈ s, IsAtom I

-- assumes [CharZero k]
theorem minimal_ideal_simple [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    {I : TwoSidedIdeal E.J} (hI : IsAtom I) : (∃ x ∈ I, ∃ y ∈ I, x * y ≠ 0) ∧
      ∀ K : AddSubgroup E.J, (∀ x ∈ K, x ∈ I) → (∀ x ∈ K, ∀ y ∈ I, x * y ∈ K) →
        (∀ x ∈ K, x = 0) ∨ ∀ x ∈ I, x ∈ K

-- assumes [CharZero k]
theorem separable [FiniteDimensional k V] (hB : E.B.Nondegenerate) (K : Type*) [Field K]
    [Algebra k K] : ∃ s : Set (TwoSidedIdeal (K ⊗[k] E.J)), s.Finite ∧ sSupIndep s ∧
      sSup s = ⊤ ∧ ∀ I ∈ s, IsAtom I
```

## Theorem 5.1 (Dichotomy)

For `dim V = 26`, `J` is either an Albert algebra over `k` or `k ⊕ J_spin(W, q)` with `(W, q)` nondegenerate of dimension 25; the two are mutually exclusive, and both occur.

```lean
-- Dichotomy.lean
def IsSpinBranch (k : Type u) (J : Type w) [Field k] [NonUnitalNonAssocRing J] [Module k J]
    (d : ℕ) : Prop :=
  ∃ (W : Type v) (_ : AddCommGroup W) (_ : Module k W) (Q : QuadraticForm k W),
    (qform Q).Nondegenerate ∧ finrank k W = d ∧ Nonempty (JordanEquiv k J (k × JSpin Q))

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem dichotomy (hn : finrank k V = 26) :
    Xor (IsAlbert k E.J) (IsSpinBranch.{u, v} k E.J 25)
```

```lean
-- AlbertModel.lean
-- assumes [CharZero k]
theorem both_branches_occur :
    ((albertModel k).B.Nondegenerate ∧ finrank k (k × k × Oct k × Oct k × Oct k) = 26 ∧
      IsAlbert k (albertModel k).J) ∧
    ((spinModel (sumSquares k 25)).B.Nondegenerate ∧ finrank k (k × (Fin 25 → k)) = 26 ∧
      IsSpinBranch.{u, u} k (spinModel (sumSquares k 25)).J 25)
```

## Example 5.1 (Both branches are realized)

`J = H₃(𝕆)` with the octonions of the definite norm, and `J = k ⊕ J_spin(25)` with the sum of 25 squares and the product (14).

```lean
-- Octonions.lean
def Oct : Type u := ℍ[k] × ℍ[k]
```

```lean
-- AlbertModel.lean
def Herm3 : Submodule k (Matrix (Fin 3) (Fin 3) (Oct k)) where
  carrier := {M | M.IsHermitian}
  add_mem' h h' := Matrix.IsHermitian.add h h'
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' a M h := by
    refine Matrix.ext fun i j => ?_
    have h1 : star (M j i) = M i j := congrFun (congrFun h i) j
    change star (a • M j i) = a • M i j
    rw [Oct.star_smul', h1]

-- assumes [CharZero k]
def albertModel : EiconalAlgebra k (k × k × Oct k × Oct k × Oct k) := hermModel (compEight k)

-- assumes [CharZero k]
noncomputable def albertModelEquiv : JordanEquiv k (albertModel k).J (Herm3 k) where
  toFun z := Herm3.of (z.re + z.im.1) (z.re + z.im.2.1) (z.re - z.im.1 - z.im.2.1)
    z.im.2.2.1 z.im.2.2.2.1 z.im.2.2.2.2
  map_add' z w := by
    rw [Herm3.of_add]
    congr 1 <;> simp only [J.add_re, J.add_im, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' a z := by
    rw [RingHom.id_apply, Herm3.smul_of]
    congr 1 <;> simp only [J.smul_re, J.smul_im, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring
  invFun X := Herm3.toJ X
  left_inv z := by
    simp only [Herm3.toJ, Herm3.of_00, Herm3.of_11, Herm3.of_22, Herm3.of_12, Herm3.of_20,
      Herm3.of_01, Herm3.form_smul_one]
    refine J.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only; ring
    · simp only; ring
    · simp only; ring
  right_inv X := by
    have h2 : NeZero (2 : k) := ⟨two_ne⟩
    refine Herm3.ext6 ?_ ?_ ?_ rfl rfl rfl
    · rw [Herm3.diag X 0, Herm3.of_00]
      congr 1; simp only [Herm3.toJ]; ring
    · rw [Herm3.diag X 1, Herm3.of_11]
      congr 1; simp only [Herm3.toJ]; ring
    · rw [Herm3.diag X 2, Herm3.of_22]
      congr 1; simp only [Herm3.toJ]; ring
  map_mul' z w := by
    have h2 : NeZero (2 : k) := ⟨two_ne⟩
    rw [Herm3.of_mul_of]
    have hB : ∀ x y, (albertModel k).B x y = hermForm (compEight k) x y := fun x y => rfl
    have hm : ∀ x y, (albertModel k).mul x y = hermMul (compEight k) x y := fun x y => rfl
    have hn : ∀ x y, (compEight k).n x y = Oct.form k x y := fun x y => rfl
    congr 1 <;> simp only [J.mul_re, J.mul_im, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, hB, hm, hermMul_apply, compEight_P]
    · rw [hermForm_apply]; simp only [hn]; ring
    · rw [hermForm_apply]; simp only [hn]; ring
    · rw [hermForm_apply]; simp only [hn]; ring
    all_goals module

-- assumes [CharZero k]
theorem albert_branch_occurs :
    (albertModel k).B.Nondegenerate ∧ finrank k (k × k × Oct k × Oct k × Oct k) = 26 ∧
      IsAlbert k (albertModel k).J ∧ Nonempty (JordanEquiv k (albertModel k).J (Herm3 k))
```

```lean
-- SpinFactor.lean
-- assumes [CharZero k]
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

-- assumes [CharZero k]
theorem spinModel_nondegenerate (hq : (qform Q).Nondegenerate) :
    (spinModel Q).B.Nondegenerate

-- assumes [CharZero k]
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
```

```lean
-- Dichotomy.lean
def sumSquares (k : Type u) [Field k] (d : ℕ) : QuadraticForm k (Fin d → k) :=
  QuadraticMap.weightedSumSquares k fun _ => (1 : k)

theorem spin_branch_occurs (k : Type u) [Field k] [CharZero k] :
    (spinModel (sumSquares k 25)).B.Nondegenerate ∧ finrank k (k × (Fin 25 → k)) = 26 ∧
      IsSpinBranch.{u, u} k (spinModel (sumSquares k 25)).J 25
```

## Remark 5.1 (What the cubic axioms cannot see)

Over `ℝ` the unitizations of the two models of Example 5.1 have dimension 27 and degree 3, satisfy the identities of a cubic norm structure, are formally real and have isometric trace forms, but only one is Albert.

```lean
-- Remarks.lean
-- assumes [CharZero k]
theorem traceForms_isometric :
    ∃ φ : (albertModel k).J ≃ₗ[k] (spinModel (sumSquares k 25)).J, φ 1 = 1 ∧
      ∀ z w, (spinModel (sumSquares k 25)).traceForm (φ z) (φ w) =
        (albertModel k).traceForm z w

theorem traceForm_pos (hB : ∀ x, x ≠ 0 → 0 < E.B x x) {z : E.J} (hz : z ≠ 0) :
    0 < E.traceForm z z

theorem formally_real (hB : ∀ x, x ≠ 0 → 0 < E.B x x) {ι : Type*} (s : Finset ι) (z : ι → E.J)
    (h : ∑ i ∈ s, z i * z i = 0) : ∀ i ∈ s, z i = 0

theorem hostile_control :
    (finrank ℝ (albertModel ℝ).J = 27 ∧ finrank ℝ (spinModel (sumSquares ℝ 25)).J = 27) ∧
    (genericDegree ℝ (albertModel ℝ).J = 3 ∧
      genericDegree ℝ (spinModel (sumSquares ℝ 25)).J = 3) ∧
    ((∀ (s : Finset ℕ) (z : ℕ → (albertModel ℝ).J), ∑ i ∈ s, z i * z i = 0 → ∀ i ∈ s, z i = 0) ∧
      ∀ (s : Finset ℕ) (z : ℕ → (spinModel (sumSquares ℝ 25)).J),
        ∑ i ∈ s, z i * z i = 0 → ∀ i ∈ s, z i = 0) ∧
    (∃ φ : (albertModel ℝ).J ≃ₗ[ℝ] (spinModel (sumSquares ℝ 25)).J, φ 1 = 1 ∧
      ∀ z w, (spinModel (sumSquares ℝ 25)).traceForm (φ z) (φ w) =
        (albertModel ℝ).traceForm z w) ∧
    (∀ z, z ≠ 0 → 0 < (albertModel ℝ).traceForm z z) ∧
    IsAlbert ℝ (albertModel ℝ).J ∧ ¬ IsAlbert ℝ (spinModel (sumSquares ℝ 25)).J
```

## Theorem 6.1 (Six ways to recognize the Albert algebra)

For `dim V = 26` the following are equivalent: (a) `J` is Albert; (b) `J` is simple; (c) `J` is exceptional; (d) `dim Der(J) = 52`; (e) `dim (Sym² V*)^{Der(J)} = 1`; (f) over a splitting field some primitive idempotent has Peirce dimensions `(1, 16, 10)`; (g) `Tr L_x = 0` for all `x`. Each fails on `k ⊕ J_spin(25)`, with the values of Table 1.

```lean
-- Defect.lean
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
```

```lean
-- InvariantForms.lean
def invSym2 : Submodule k (LinearMap.BilinForm k V) where
  carrier := {Q | (∀ x y, Q x y = Q y x) ∧
    ∀ A ∈ E.kerDefect, ∀ x y, Q (A x) y + Q x (A y) = 0}
  add_mem' {Q R} hQ hR := ⟨fun x y => by
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
        hQ.1, hR.1],
    fun A hA x y => by
      have h1 := hQ.2 A hA x y
      have h2 := hR.2 A hA x y
      simp only [LinearMap.add_apply]
      linear_combination h1 + h2⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => add_zero 0⟩
  smul_mem' a Q hQ := ⟨fun x y => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        hQ.1],
    fun A hA x y => by
      have h1 := hQ.2 A hA x y
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linear_combination a * h1⟩

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem mem_invSym2_iff (h2 : 2 ≤ finrank k V) (Q : LinearMap.BilinForm k V) :
    Q ∈ invSym2 E ↔ (∀ x y, Q x y = Q y x) ∧ ∀ D ∈ Der k E.J, ∀ x y,
      Q (D (J.ofV E x)).im y + Q x (D (J.ofV E y)).im = 0
```

```lean
-- Idempotents.lean
def IsPrimitive (p : A) : Prop :=
  p ≠ 0 ∧ p * p = p ∧ ∀ q r : A, q * q = q → r * r = r → q * r = 0 → q + r = p → q = 0 ∨ r = 0

-- assumes [SMulCommClass K A A]
def peirce (p : A) (c : K) : Submodule K A := Module.End.eigenspace (LinearMap.mulLeft K p) c

noncomputable def peirceDims (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [SMulCommClass K A A] [IsScalarTower K A A] (p : A) : ℕ × ℕ × ℕ :=
  (finrank K (peirce K p (1 : K)), finrank K (peirce K p (2⁻¹ : K)),
    finrank K (peirce K p (0 : K)))
```

```lean
-- Dichotomy.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem recognition [IsAlgClosed K] (hn : finrank k V = 26) :
    [IsAlbert k E.J, IsSimpleRing E.J, IsExceptional k E.J, finrank k (Der k E.J) = 52,
      finrank k (invSym2 E) = 1,
      ∃ p : K ⊗[k] E.J, IsPrimitive p ∧ peirceDims K p = (1, 16, 10),
      ∀ x, trace k V (E.L x) = 0].TFAE

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem recognition_spin [IsAlgClosed K] (hn : finrank k V = 26)
    (hs : IsSpinBranch.{u, v} k E.J 25) :
    ¬ IsSimpleRing E.J ∧ IsSpecial k E.J ∧ finrank k (Der k E.J) = 300 ∧
      finrank k (invSym2 E) = 2 ∧
      ((∀ p : K ⊗[k] E.J, IsPrimitive p →
          peirceDims K p = (1, 0, 26) ∨ peirceDims K p = (1, 24, 2)) ∧
        (∃ p : K ⊗[k] E.J, IsPrimitive p ∧ peirceDims K p = (1, 0, 26)) ∧
        ∃ p : K ⊗[k] E.J, IsPrimitive p ∧ peirceDims K p = (1, 24, 2)) ∧
      ∃ x, trace k V (E.L x) ≠ 0
```

```lean
-- SpinFactor.lean
-- assumes [CharZero k]; [FiniteDimensional k W]
theorem spinModel_trace (x : k × W) :
    trace k _ ((spinModel Q).L x) = ((finrank k W : k) - 1) * x.1
```

## Remark 6.1 (A test by an s-identity)

`J` is an Albert algebra if and only if Glennie's `G₈` has a nonzero value on `J`. The identity holds in all special Jordan algebras, and its value at three hermitian matrices over the octonions with trace zero is not zero. In the notation of the paper the value is `-2((𝐢𝐣)ℓ)[12]`. The unit `(𝐢𝐣)ℓ` is `e₇` here, and the places 1, 2, 3 are 0, 1, 2.

```lean
-- Glennie.lean
def triple (x y z : J) : J := 2 • ((x * y) * z + (z * y) * x - (x * z) * y)

def quadU (x z : J) : J := 2 • (x * (x * z)) - (x * x) * z

def glennieH (x y z : J) : J :=
  triple (quadU x (quadU y z)) z (2 • (x * y)) - quadU x (quadU y (quadU z (2 • (x * y))))

def glennie (x y z : J) : J := glennieH x y z - glennieH y x z

-- assumes [NeZero (2 : k)]
theorem IsSpecial.glennie {k : Type u} {J : Type v} [Field k] [NeZero (2 : k)]
    [NonUnitalNonAssocRing J] [Module k J] (h : IsSpecial k J) (x y z : J) :
    glennie x y z = 0

def oct (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : k) : Oct k := (⟨a₀, a₁, a₂, a₃⟩, ⟨a₄, a₅, a₆, a₇⟩)

def gx : Herm3 k := of 0 0 0 0 0 (oct 0 0 0 0 1 0 0 0)

def gy : Herm3 k := of 0 0 0 0 (oct 0 0 1 0 0 0 0 0) (oct 0 1 0 0 0 0 0 0)

def gz : Herm3 k := of 0 0 0 (oct 0 0 1 0 0 0 0 0) (oct 1 0 0 0 0 0 0 0) 0

-- assumes [NeZero (2 : k)]
theorem Herm3.glennie_value : glennie (gx k) (gy k) (gz k) =
    of 0 0 0 0 0 (oct 0 0 0 0 0 0 0 (-2))

-- assumes [NeZero (2 : k)]
theorem Herm3.glennie_ne_zero : glennie (gx k) (gy k) (gz k) ≠ 0

theorem Herm3.glennie_traceless : ((gx k).1 0 0 + (gx k).1 1 1 + (gx k).1 2 2 = 0) ∧
    ((gy k).1 0 0 + (gy k).1 1 1 + (gy k).1 2 2 = 0) ∧
    ((gz k).1 0 0 + (gz k).1 1 1 + (gz k).1 2 2 = 0)

-- assumes [NeZero (2 : k)]
theorem herm3_isExceptional (k : Type u) [Field k] [NeZero (2 : k)] :
    IsExceptional k (Herm3 k)

theorem isAlbert_of_glennie {k : Type u} {V : Type v} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)
    (hn : finrank k V = 26) {x y z : E.J} (h : glennie x y z ≠ 0) : IsAlbert k E.J
```

```lean
-- GlennieCriterion.lean
theorem isAlbert_iff_glennie {k : Type u} {V : Type v} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)
    (hn : finrank k V = 26) : IsAlbert k E.J ↔ ∃ x y z : E.J, glennie x y z ≠ 0
```

## Definition 7.1 (Cubic defect) and Theorem 7.1 (Defect kernel)

`(D_c A)(x,y,z) = c(Ax,y,z) + c(x,Ay,z) + c(x,y,Az)` for `A` in `so(V, B)`. For `dim V ≥ 2`, restriction to `V` is an isomorphism `Der(J) → ker D_c`.

```lean
-- Curvature.lean
abbrev so : LieSubalgebra k (Module.End k V) := skewAdjointLieSubalgebra E.B
```

```lean
-- Defect.lean
def cTri : E.Tri := E.mul.compr₂ E.B

def Dc : Module.End k V →ₗ[k] E.Tri where
  toFun A := E.cTri ∘ₗ A + (E.cTri.flip ∘ₗ A).flip + E.cTri.compr₂ (LinearMap.dualMap A)
  map_add' A A' := by ext x y z; simp; ring
  map_smul' a A := by ext x y z; simp

def DcSo : E.so →ₗ[k] E.Tri := E.Dc ∘ₗ soVal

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

-- assumes [CharZero k]
theorem der_re [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V)
    {D : Module.End k E.J} (hD : D ∈ Der k E.J) (x : V) : (D (J.ofV E x)).re = 0

-- assumes [CharZero k]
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

-- assumes [CharZero k]
theorem derEquiv_apply [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V)
    (D : Der k E.J) (x : V) : (D : Module.End k E.J) (J.ofV E x) =
      J.ofV E ((derEquiv hB h2 D : Module.End k V) x)

-- assumes [CharZero k]
theorem finrank_Der [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V) :
    finrank k (Der k E.J) = finrank k E.kerDefect
```

## Remark 7.1 (A trace that is not the trace)

On `k ⊕ J_spin(25)`, `Tr L_{(z₁,z₂)} = z₁ + 13 Tr_spin(z₂)` while `Tr(z) = z₁ + Tr_spin(z₂)`. The first is not a multiple of the second.

```lean
-- SpinFactor.lean
-- assumes [FiniteDimensional k W]
theorem trace_mulLeft (z : k × JSpin Q) :
    trace k _ (LinearMap.mulLeft k z) = z.1 + (1 + finrank k W : k) * z.2.re

-- assumes [CharZero k]
theorem tr_spinEquiv (z : (spinModel Q).J) : (spinModel Q).tr z =
    ((spinEquiv Q).toLinearEquiv z).1 + 2 * ((spinEquiv Q).toLinearEquiv z).2.re
```

```lean
-- Remarks.lean
theorem trace_not_proportional {k W : Type*} [Field k] [CharZero k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (Q : QuadraticForm k W) (hW : finrank k W = 25) :
    ¬ ∃ c : k, ∀ z : k × JSpin Q,
      trace k _ (LinearMap.mulLeft k z) = c * (z.1 + 2 * z.2.re)
```

## Corollary 7.2 (Central constructor)

For `dim V = 26`: if `dim ker D_c = 52` then `J` is an Albert algebra, if it is 300 then `J ≅ k ⊕ J_spin(25)`, and no other value occurs.

```lean
-- Dichotomy.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem central_constructor (hn : finrank k V = 26) :
    (finrank k E.kerDefect = 52 → IsAlbert k E.J) ∧
      (finrank k E.kerDefect = 300 → IsSpinBranch.{u, v} k E.J 25) ∧
      (finrank k E.kerDefect = 52 ∨ finrank k E.kerDefect = 300)
```

## Definition 8.1 and Theorem 8.1 (Jordan curvature)

`δ_{x,y} = [L_x, L_y] + ⅓ x∧y` and `R_*(x∧y) = δ_{x,y}`. (i) `[L_X, L_Y] e = 0` and `[L_X, L_Y]|_V = δ_{x,y}`. (ii) `R_*` is self-adjoint and `B(δ_{x,y} z, w)` has the symmetries of a curvature tensor. (iii) `im R_* = Der(J) = ker D_c`.

```lean
-- Curvature.lean
def wedge (x y : V) : Module.End k V := (E.B y).smulRight x - (E.B x).smulRight y

def wedgeSo (x y : V) : E.so := ⟨E.wedge x y, E.wedge_mem x y⟩

def delta (x y : V) : Module.End k V := ⁅E.L x, E.L y⁆ + (3⁻¹ : k) • E.wedge x y

noncomputable def pair : LinearMap.BilinForm k E.so :=
  LinearMap.mk₂ k (fun A A' => -(2⁻¹) * trace k V ((A : Module.End k V) * A'))
    (fun _ _ _ => by simp [add_mul]; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def Rstar : Module.End k E.so :=
  (RstarEnd hB).restrict (p := E.so.toSubmodule) (q := E.so.toSubmodule)
    fun _ hA => RstarEnd_mem hB hA

-- assumes [CharZero k]
theorem lie_mulLeft (E : EiconalAlgebra k V) (x y : V) :
    ⁅LinearMap.mulLeft k (J.ofV E x), LinearMap.mulLeft k (J.ofV E y)⁆ (1 : E.J) = 0 ∧
    ∀ z : V, ⁅LinearMap.mulLeft k (J.ofV E x), LinearMap.mulLeft k (J.ofV E y)⁆ (J.ofV E z) =
      J.ofV E (E.delta x y z)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem curvature_operator :
    (∀ x y, Rstar hB (E.wedgeSo x y) = E.deltaSo x y) ∧
      (∀ T : Module.End k E.so, (∀ x y, T (E.wedgeSo x y) = E.deltaSo x y) → T = Rstar hB) ∧
      (∀ A A', E.pair (Rstar hB A) A' = E.pair A (Rstar hB A')) ∧
      ∀ x y z w, E.B (E.delta y x z) w = -E.B (E.delta x y z) w ∧
        E.B (E.delta x y w) z = -E.B (E.delta x y z) w ∧
        E.B (E.delta z w x) y = E.B (E.delta x y z) w ∧
        E.B (E.delta x y z) w + E.B (E.delta y z x) w + E.B (E.delta z x y) w = 0
```

```lean
-- Defect.lean
def kerSo : Submodule k E.so := LinearMap.ker E.DcSo
```

```lean
-- Projection.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem range_Rstar (h2 : 2 ≤ finrank k V) : LinearMap.range (Rstar hB) = E.kerSo
```

## Corollary 8.2 (Curvature rank selector)

For `dim V = 26`, `J` is an Albert algebra if and only if `rank R_* = 52`; the only other value is 300. The last sentence of Corollary 11.6 is the same statement.

```lean
-- Dichotomy.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem curvature_rank (hn : finrank k V = 26) :
    (IsAlbert k E.J ↔ finrank k (LinearMap.range (Rstar hB)) = 52) ∧
      (finrank k (LinearMap.range (Rstar hB)) = 52 ∨
        finrank k (LinearMap.range (Rstar hB)) = 300)
```

## Equation (24) (The modules on the spin branch)

On the spin branch `V ≅ 1 ⊕ 25`, `Sym²V = 2·1 ⊕ 25 ⊕ 324` and `Λ²V = Λ²(25) ⊕ 25 = 300 ⊕ 25` as modules over `𝔰𝔬₂₅ = Der(J)`. Here `W = ρ^⊥` is the 25, `mixed ε` is the space of the tensors `ρ ⊗ w + ε w ⊗ ρ`, `altPerp` is `Λ²W`, `symPerpZero` is `Sym²₀W`, `rhoSq` is `k ρ²` and `perpForm` is the line of the tensor of `B` on `W`. The three modules 25 are isomorphic. The first three theorems hold for every `n ≥ 6`.

```lean
-- SecondTensors.lean
noncomputable def act (X : Module.End k V) : Module.End k (V ⊗[k] V) :=
  TensorProduct.map X LinearMap.id + TensorProduct.map LinearMap.id X

def altSq (L : LieSubalgebra k (Module.End k V)) : LieSubmodule k L (V ⊗[k] V) where
  carrier := {t | comm k V V t = -t}
  add_mem' {s t} hs ht := by
    change comm k V V (s + t) = -(s + t)
    rw [map_add, show comm k V V s = -s from hs, show comm k V V t = -t from ht]; abel
  zero_mem' := by change comm k V V 0 = -0; simp
  smul_mem' a t ht := by
    change comm k V V (a • t) = -(a • t)
    rw [map_smul, show comm k V V t = -t from ht, smul_neg]
  lie_mem {X t} ht := by
    change comm k V V ⁅X, t⁆ = -⁅X, t⁆
    rw [lie_eq_act, ← act_comm, show comm k V V t = -t from ht, map_neg]

def symSq (L : LieSubalgebra k (Module.End k V)) : LieSubmodule k L (V ⊗[k] V) where
  carrier := {t | comm k V V t = t}
  add_mem' {s t} hs ht := by
    change comm k V V (s + t) = s + t
    rw [map_add, show comm k V V s = s from hs, show comm k V V t = t from ht]
  zero_mem' := by change comm k V V 0 = 0; simp
  smul_mem' a t ht := by
    change comm k V V (a • t) = a • t
    rw [map_smul, show comm k V V t = t from ht]
  lie_mem {X t} ht := by
    change comm k V V ⁅X, t⁆ = ⁅X, t⁆
    rw [lie_eq_act, ← act_comm, show comm k V V t = t from ht]

-- assumes [FiniteDimensional k V]; hB : A.B.Nondegenerate
noncomputable def tensorEnd : V ⊗[k] V ≃ₗ[k] Module.End k V :=
  (TensorProduct.congr (A.B.toDual hB) (LinearEquiv.refl k V)).trans (dualTensorHomEquiv k V V)
```

```lean
-- SpinModules.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
def rhoLine : LieSubmodule k E.kerDefect V where
  toSubmodule := Submodule.span k {E.rho hB}
  lie_mem {X x} hx := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    change (X : Module.End k V) (a • E.rho hB) ∈ _
    rw [map_smul, kerDefect_rho _ hB X.2, smul_zero]
    exact Submodule.zero_mem _

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
def rhoPerpLie : LieSubmodule k E.kerDefect V where
  toSubmodule := rhoPerp hB
  lie_mem {X x} hx := kerDefect_mapsTo hB X x hx

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
def perpTensors : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := LinearMap.range (TensorProduct.mapIncl (rhoPerp hB) (rhoPerp hB))
  lie_mem {X t} ht := by
    obtain ⟨s, rfl⟩ := ht
    change ⁅X, _⁆ ∈ LinearMap.range _
    rw [lie_eq_act]
    induction s using TensorProduct.inductionOn with
    | tmul x y =>
      refine Submodule.add_mem _ ?_ ?_
      · exact ⟨⟨_, kerDefect_mapsTo hB X x x.2⟩ ⊗ₜ y, rfl⟩
      · exact ⟨x ⊗ₜ ⟨_, kerDefect_mapsTo hB X y y.2⟩, rfl⟩
    | add s t hs ht => rw [map_add, map_add]; exact Submodule.add_mem _ hs ht

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
def altPerp : LieSubmodule k E.kerDefect (V ⊗[k] V) := altSq E.kerDefect ⊓ perpTensors hB

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def symPerpZero : LieSubmodule k E.kerDefect (V ⊗[k] V) :=
  symSq E.kerDefect ⊓ perpTensors hB ⊓
    { LinearMap.ker (con E.toMetricAlgebra) with
      lie_mem := fun {X t} _ => by
        change con E.toMetricAlgebra ⁅X, t⁆ = 0
        rw [lie_eq_act]; exact con_act X.2.1 t }

-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def mixMap (ε : k) : V →ₗ[k] V ⊗[k] V :=
  TensorProduct.mk k V V (E.rho hB) + ε • (TensorProduct.mk k V V).flip (E.rho hB)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def mixed (ε : k) : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := (rhoPerp hB).map (mixMap hB ε)
  lie_mem {X t} ht := by
    obtain ⟨w, hw, rfl⟩ := ht
    refine ⟨(X : Module.End k V) w, kerDefect_mapsTo hB X w hw, ?_⟩
    rw [lie_eq_act, act_mixMap]

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
def rhoSq : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := Submodule.span k {E.rho hB ⊗ₜ[k] E.rho hB}
  lie_mem {X t} ht := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht
    change ⁅X, a • (E.rho hB ⊗ₜ[k] E.rho hB)⁆ ∈ Submodule.span k _
    rw [lie_eq_act, map_smul, act_tmul, kerDefect_rho _ hB X.2, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, smul_zero]
    exact Submodule.zero_mem _

-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def perpFormTensor : V ⊗[k] V := (tensorEnd hB).symm (toPerp hB)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
def perpForm : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := Submodule.span k {perpFormTensor hB}
  lie_mem {X t} ht := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht
    change ⁅X, a • perpFormTensor hB⁆ ∈ Submodule.span k _
    rw [lie_eq_act, map_smul, act_perpFormTensor, smul_zero]
    exact Submodule.zero_mem _

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def symParts : Fin 4 → LieSubmodule k E.kerDefect (V ⊗[k] V) :=
  ![rhoSq hB, perpForm hB, mixed hB 1, symPerpZero hB]

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def mixedEquiv (h0 : E.B (E.rho hB) (E.rho hB) ≠ 0) (ε : k) :
    rhoPerpLie hB ≃ₗ⁅k, E.kerDefect⁆ mixed hB ε where
  toFun w := ⟨mixMap hB ε w, w, w.2, rfl⟩
  map_add' x y := Subtype.ext (map_add (mixMap hB ε) (x : V) (y : V))
  map_smul' a x := Subtype.ext (map_smul (mixMap hB ε) a (x : V))
  map_lie' {X x} := Subtype.ext (by
    change mixMap hB ε ((X : Module.End k V) (x : V)) = ⁅X, mixMap hB ε (x : V)⁆
    rw [lie_eq_act, act_mixMap])
  invFun t := ⟨mixPart hB t, mixPart_mem hB h0 t⟩
  left_inv w := Subtype.ext (parts_mixMap hB h0 ε w.2).2.1
  right_inv t := by
    obtain ⟨_, w, hw, rfl⟩ := t
    exact Subtype.ext (congrArg (mixMap hB ε) (parts_mixMap hB h0 ε hw).2.1)

-- assumes [CharZero k]; [FiniteDimensional k V]; hn : 6 ≤ Module.finrank k V; hr : E.rho hB ≠ 0
theorem spin_vector :
    IsCompl (rhoLine hB) (rhoPerpLie hB) ∧
    (finrank k (rhoLine hB) = 1 ∧ finrank k (rhoPerpLie hB) = finrank k V - 1) ∧
    (∀ (X : E.kerDefect), ∀ x ∈ rhoLine hB, ⁅X, x⁆ = 0) ∧
    LieModule.IsIrreducible k E.kerDefect (rhoPerpLie hB)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate;
--   hn : 6 ≤ Module.finrank k V; hr : E.rho hB ≠ 0
theorem spin_altSq :
    (Disjoint (mixed hB (-1)) (altPerp hB) ∧ mixed hB (-1) ⊔ altPerp hB = altSq E.kerDefect) ∧
    (finrank k (mixed hB (-1)) = finrank k V - 1 ∧
      finrank k (altPerp hB) = (finrank k V - 1) * (finrank k V - 2) / 2) ∧
    (LieModule.IsIrreducible k E.kerDefect (mixed hB (-1)) ∧
      LieModule.IsIrreducible k E.kerDefect (altPerp hB)) ∧
    ¬ Nonempty (mixed hB (-1) ≃ₗ⁅k, E.kerDefect⁆ altPerp hB)

-- assumes [CharZero k]; [FiniteDimensional k V]; hn : 6 ≤ Module.finrank k V; hr : E.rho hB ≠ 0
theorem spin_symSq :
    (iSupIndep (symParts hB) ∧ ⨆ i, symParts hB i = symSq E.kerDefect) ∧
    (finrank k (rhoSq hB) = 1 ∧ finrank k (perpForm hB) = 1 ∧
      finrank k (mixed hB 1) = finrank k V - 1 ∧
      finrank k (symPerpZero hB) = finrank k V * (finrank k V - 1) / 2 - 1) ∧
    (∀ X : E.kerDefect, (∀ t ∈ rhoSq hB, ⁅X, t⁆ = 0) ∧ ∀ t ∈ perpForm hB, ⁅X, t⁆ = 0) ∧
    LieModule.IsIrreducible k E.kerDefect (mixed hB 1) ∧
    LieModule.IsIrreducible k E.kerDefect (symPerpZero hB)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem spin_decomposition (hn : finrank k V = 26) (hr : E.rho hB ≠ 0) :
    (IsCompl (rhoLine hB) (rhoPerpLie hB) ∧ finrank k (rhoLine hB) = 1 ∧
      finrank k (rhoPerpLie hB) = 25 ∧ (∀ X : E.kerDefect, ∀ x ∈ rhoLine hB, ⁅X, x⁆ = 0) ∧
      LieModule.IsIrreducible k E.kerDefect (rhoPerpLie hB)) ∧
    ((iSupIndep (symParts hB) ∧ ⨆ i, symParts hB i = symSq E.kerDefect) ∧
      (finrank k (rhoSq hB) = 1 ∧ finrank k (perpForm hB) = 1 ∧ finrank k (mixed hB 1) = 25 ∧
        finrank k (symPerpZero hB) = 324) ∧
      (∀ X : E.kerDefect, (∀ t ∈ rhoSq hB, ⁅X, t⁆ = 0) ∧ ∀ t ∈ perpForm hB, ⁅X, t⁆ = 0) ∧
      LieModule.IsIrreducible k E.kerDefect (mixed hB 1) ∧
      LieModule.IsIrreducible k E.kerDefect (symPerpZero hB)) ∧
    ((Disjoint (mixed hB (-1)) (altPerp hB) ∧ mixed hB (-1) ⊔ altPerp hB = altSq E.kerDefect) ∧
      (finrank k (altSq E.kerDefect) = 325 ∧ finrank k (mixed hB (-1)) = 25 ∧
        finrank k (altPerp hB) = 300) ∧
      LieModule.IsIrreducible k E.kerDefect (mixed hB (-1)) ∧
      LieModule.IsIrreducible k E.kerDefect (altPerp hB) ∧
      ¬ Nonempty (mixed hB (-1) ≃ₗ⁅k, E.kerDefect⁆ altPerp hB)) ∧
    Nonempty (rhoPerpLie hB ≃ₗ⁅k, E.kerDefect⁆ mixed hB 1) ∧
    Nonempty (rhoPerpLie hB ≃ₗ⁅k, E.kerDefect⁆ mixed hB (-1))
```

## Proposition 9.1 (Invariant forms on V)

On the Albert branch `dim (Sym² V*)^{f₄} = dim (Sym³ V*)^{f₄} = 1`, and the algebra of the `f₄`-invariant polynomials on `V` is the polynomial algebra `k[B, C]`; on the spin branch `dim (Sym² V*)^{so₂₅} = 2`. The theorems with `rho_zero` in the name, `invPoly_eq_adjoin` and `algebraicIndependent_form_cubic` have the hypotheses `ρ = 0` and `n ≥ 3`, those with `rho_ne` have `ρ ≠ 0` and `n ≥ 3`.

```lean
-- InvariantForms.lean
def invSym3 : Submodule k E.Tri where
  carrier := {F | (∀ x y z, F x y z = F y x z) ∧ (∀ x y z, F x y z = F x z y) ∧
    ∀ A ∈ E.kerDefect, ∀ x y z, F (A x) y z + F x (A y) z + F x y (A z) = 0}
  add_mem' {Q R} hQ hR := ⟨fun x y z => by
      simp only [LinearMap.add_apply]; rw [hQ.1, hR.1],
    fun x y z => by simp only [LinearMap.add_apply]; rw [hQ.2.1, hR.2.1],
    fun A hA x y z => by
      have h1 := hQ.2.2 A hA x y z
      have h2 := hR.2.2 A hA x y z
      simp only [LinearMap.add_apply]
      linear_combination h1 + h2⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩
  smul_mem' a Q hQ := ⟨fun x y z => by simp only [LinearMap.smul_apply]; rw [hQ.1],
    fun x y z => by simp only [LinearMap.smul_apply]; rw [hQ.2.1],
    fun A hA x y z => by
      have h1 := hQ.2.2 A hA x y z
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linear_combination a * h1⟩

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate; h0 : E.rho hB = 0;
--   hn : 3 ≤ Module.finrank k V
theorem finrank_invSym2_rho_zero : finrank k (invSym2 E) = 1

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate; h0 : E.rho hB = 0;
--   hn : 3 ≤ Module.finrank k V
theorem finrank_invSym3_rho_zero : finrank k (invSym3 E) = 1

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate;
--   hn : 3 ≤ Module.finrank k V; hr : E.rho hB ≠ 0
theorem finrank_invSym2_rho_ne : finrank k (invSym2 E) = 2
```

```lean
-- VectorFields.lean
noncomputable def ev (x : V) : MvPolynomial ι k →ₐ[k] k :=
  aeval fun i => b.repr x i

noncomputable def lieDer (A : Module.End k V) :
    Derivation k (MvPolynomial ι k) (MvPolynomial ι k) :=
  mkDerivation k fun i => ∑ j, C (b.repr (A (b j)) i) * X j

theorem ev_lieDer (A : Module.End k V) (x : V) (p : MvPolynomial ι k) :
    ev b x (lieDer b A p) = ev b x (dirDer b (A x) p)
```

```lean
-- InvariantPolynomials.lean
noncomputable def formPoly : MvPolynomial ι k :=
  ∑ i, ∑ j, C (E.B (b i) (b j)) * (X i * X j)

@[simp] lemma ev_formPoly (x : V) : ev b x (formPoly E b) = E.B x x

noncomputable def cubicPoly : MvPolynomial ι k :=
  C 3⁻¹ * ∑ i, ∑ j, ∑ l, C (E.c (b i) (b j) (b l)) * (X i * X j * X l)

@[simp] lemma ev_cubicPoly (x : V) : ev b x (cubicPoly E b) = E.C x

noncomputable def invPoly : Subalgebra k (MvPolynomial ι k) where
  carrier := {p | ∀ A ∈ E.kerDefect, lieDer b A p = 0}
  mul_mem' hp hq A hA := by
    rw [Derivation.leibniz, hp A hA, hq A hA, smul_zero, smul_zero, add_zero]
  add_mem' hp hq A hA := by rw [map_add, hp A hA, hq A hA, add_zero]
  algebraMap_mem' a A _ := MvPolynomial.derivation_C _ a

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem mem_invPoly_iff (h2 : 2 ≤ finrank k V) (p : MvPolynomial ι k) :
    p ∈ invPoly E b ↔ ∀ D ∈ Der k E.J, lieDer b (J.imL E ∘ₗ D ∘ₗ J.ofV E) p = 0

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate; h0 : E.rho hB = 0;
--   hn : 3 ≤ Module.finrank k V
theorem invPoly_eq_adjoin : invPoly E b = Algebra.adjoin k {formPoly E b, cubicPoly E b}

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate; h0 : E.rho hB = 0;
--   hn : 3 ≤ Module.finrank k V
theorem algebraicIndependent_form_cubic :
    AlgebraicIndependent k ![formPoly E b, cubicPoly E b]
```

```lean
-- Dichotomy.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem invariant_forms (hn : finrank k V = 26) :
    (IsAlbert k E.J → finrank k (invSym2 E) = 1 ∧ finrank k (invSym3 E) = 1) ∧
      (IsSpinBranch.{u, v} k E.J 25 → finrank k (invSym2 E) = 2)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem invariant_polynomials {ι : Type*} [Fintype ι] (b : Basis ι k V) (hn : finrank k V = 26)
    (ha : IsAlbert k E.J) :
    invPoly E b = Algebra.adjoin k {formPoly E b, cubicPoly E b} ∧
      AlgebraicIndependent k ![formPoly E b, cubicPoly E b]
```

## Definition 10.1 (Metric trace vector)

`ρ = ∑ e_i ⋆ e^i`, equivalently `B(ρ, x) = Tr L_x`; `M = ∑ L_{e_i} L_{e^i}`; `‖c‖² = ∑ c_{ijk} c^{ijk}`.

```lean
-- Contraction.lean
-- assumes [FiniteDimensional k V]
noncomputable def rho (hB : E.B.Nondegenerate) : V :=
  (E.B.toDual hB).symm (trace k V ∘ₗ E.mul)

-- assumes [FiniteDimensional k V]
noncomputable def Mop (hB : E.B.Nondegenerate) : Module.End k V :=
  ∑ i, E.L (Module.finBasis k V i) * E.L (E.B.dualBasis hB (Module.finBasis k V) i)

-- assumes [FiniteDimensional k V]
noncomputable def gram (hB : E.B.Nondegenerate) (x y : V) : k :=
  ∑ j, ∑ l, E.c x (Module.finBasis k V j) (Module.finBasis k V l) *
    E.c y (E.B.dualBasis hB (Module.finBasis k V) j) (E.B.dualBasis hB (Module.finBasis k V) l)

-- assumes [FiniteDimensional k V]
noncomputable def normSq (hB : E.B.Nondegenerate) : k :=
  ∑ i, ∑ j, ∑ l, E.c (Module.finBasis k V i) (Module.finBasis k V j) (Module.finBasis k V l) *
    E.c (E.B.dualBasis hB (Module.finBasis k V) i) (E.B.dualBasis hB (Module.finBasis k V) j)
      (E.B.dualBasis hB (Module.finBasis k V) l)

-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem definition_ten_one {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V) :
    E.rho hB = ∑ i, E.mul (b i) (E.B.dualBasis hB b i) ∧
      (∀ x, E.B (E.rho hB) x = trace k V (E.L x)) ∧
      E.Mop hB = ∑ i, E.L (b i) * E.L (E.B.dualBasis hB b i) ∧
      E.normSq hB = ∑ i, ∑ j, ∑ l, E.c (b i) (b j) (b l) *
        E.c (E.B.dualBasis hB b i) (E.B.dualBasis hB b j) (E.B.dualBasis hB b l)
```

## Lemma 10.1 (Contraction)

`L_ρ + 2M = ((n+2)/6) I`, so `Tr M = n(n+2)/12 - ½ B(ρ,ρ)`.

```lean
-- Contraction.lean
-- assumes [FiniteDimensional k V]; [CharZero k]; hB : E.B.Nondegenerate
theorem contraction : E.L (E.rho hB) + (2 : k) • E.Mop hB =
    (((finrank k V : k) + 2) / 6) • (1 : Module.End k V)

-- assumes [FiniteDimensional k V]; [CharZero k]; hB : E.B.Nondegenerate
theorem trace_Mop : trace k V (E.Mop hB) =
    (finrank k V : k) * (finrank k V + 2) / 12 - 2⁻¹ * E.B (E.rho hB) (E.rho hB)
```

## Lemma 10.2 (Gram form)

`Tr(L_a L_b) = G(a, b)`, and `‖c‖² = Tr M = n(n+2)/12 - ½ B(ρ,ρ)`.

```lean
-- Contraction.lean
-- assumes [FiniteDimensional k V]; [CharZero k]; hB : E.B.Nondegenerate
theorem gram_form : (∀ x y, trace k V (E.L x * E.L y) = E.gram hB x y) ∧
    E.normSq hB = trace k V (E.Mop hB) ∧
    E.normSq hB = (finrank k V : k) * (finrank k V + 2) / 12 -
      2⁻¹ * E.B (E.rho hB) (E.rho hB)
```

## Proposition 10.3 (Curvature trace)

`Tr R_* = ½ (B(ρ,ρ) - Tr M) + n(n-1)/6 = n(n-2)/8 + ¾ B(ρ,ρ)`.

```lean
-- Curvature.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem trace_Rstar : trace k E.so (Rstar hB) =
      2⁻¹ * (E.B (E.rho hB) (E.rho hB) - trace k V (E.Mop hB)) +
        (finrank k V : k) * (finrank k V - 1) / 6 ∧
    trace k E.so (Rstar hB) =
      (finrank k V : k) * (finrank k V - 2) / 8 + 3 / 4 * E.B (E.rho hB) (E.rho hB)
```

## Proposition 10.4 (Defect identity and defect trace)

(D): `D_c* D_c = ((n+10)/2) I - 12 R_* - (3/2) {L_ρ, ·}`, and (30): `Tr(D_c* D_c) = 3(n+1) ‖c‖² - 6 B(ρ,ρ) = n(n+1)(n+2)/4 - (3(n+5)/2) B(ρ,ρ)`. The proof goes through (32), which holds for every commutative `B`-associative product.

```lean
-- DefectIdentity.lean
def antiComm (S : Module.End k V) (hS : ∀ x y, E.B (S x) y = E.B x (S y)) :
    Module.End k E.so :=
  (LinearMap.mulLeft k S + LinearMap.mulRight k S).restrict (p := E.so.toSubmodule)
    (q := E.so.toSubmodule) fun A hA => antiComm_mem hS ⟨A, hA⟩

-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate; [CharZero k]
noncomputable def Dstar : E.Tri →ₗ[k] E.so :=
  (E.pair.toDual (pair_nondegenerate hB)).symm.toLinearMap ∘ₗ (triPair hB).compl₂ E.DcSo

-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate; [CharZero k]
noncomputable def DstarD : Module.End k E.so := Dstar hB ∘ₗ E.DcSo

-- assumes [FiniteDimensional k V]; [CharZero k]; hB : E.B.Nondegenerate
theorem DstarD_spec {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V) (A A' : E.so) :
    E.pair (DstarD hB A) A' = ∑ i, ∑ j, ∑ l, E.DcSo A (b i) (b j) (b l) *
      E.DcSo A' (E.B.dualBasis hB b i) (E.B.dualBasis hB b j) (E.B.dualBasis hB b l)

-- assumes [FiniteDimensional k V]; [CharZero k]
theorem defect_identity_general (A : MetricAlgebra k V) (hA : A.B.Nondegenerate) :
    DstarD hA = (4 : k) • (1 : Module.End k A.so) - (12 : k) • Rstar hA +
      (3 : k) • antiComm (A.Mop hA) (Mop_adj hA)

-- assumes [FiniteDimensional k V]; [CharZero k]; hB : E.B.Nondegenerate
theorem defect_identity : DstarD hB =
    (((finrank k V : k) + 10) / 2) • (1 : Module.End k E.so) - (12 : k) • Rstar hB -
      (3 / 2 : k) • antiComm (E.L (E.rho hB)) (E.mul_adj (E.rho hB))

-- assumes [FiniteDimensional k V]; [CharZero k]; hB : E.B.Nondegenerate
theorem trace_DstarD : trace k E.so (DstarD hB) =
      3 * ((finrank k V : k) + 1) * E.normSq hB - 6 * E.B (E.rho hB) (E.rho hB) ∧
    trace k E.so (DstarD hB) =
      (finrank k V : k) * (finrank k V + 1) * (finrank k V + 2) / 4 -
        3 * ((finrank k V : k) + 5) / 2 * E.B (E.rho hB) (E.rho hB)
```

## The text after Proposition 10.4

For `n ≥ 3` the map `S ↦ {S, ·}` is injective, so (D) is equivalent to (26), and it is weaker than (E). The example is `x ⋆ y = t (½(xy + yx) - ¼ Tr(xy) I)` on the symmetric `4×4` matrices with trace zero.

```lean
-- Projectors.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem antiComm_injective (hn : 3 ≤ finrank k V) (S : Module.End k V)
    (hS : ∀ x y, A.B (S x) y = A.B x (S y)) (h : antiComm S hS = 0) : S = 0

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem defect_identity_iff_contraction (hn : 3 ≤ finrank k V) :
    DstarD hB = (((finrank k V : k) + 10) / 2) • (1 : Module.End k A.so) - (12 : k) • Rstar hB -
      (3 / 2 : k) • antiComm (A.L (A.rho hB)) (A.mul_adj (A.rho hB)) ↔
    A.L (A.rho hB) + (2 : k) • A.Mop hB =
      (((finrank k V : k) + 2) / 6) • (1 : Module.End k V)
```

```lean
-- SymMatrices.lean
def SymZero : Submodule k (Matrix (Fin 4) (Fin 4) k) where
  carrier := {x | x.transpose = x ∧ x.trace = 0}
  add_mem' hx hy := ⟨by rw [Matrix.transpose_add, hx.1, hy.1],
    by rw [Matrix.trace_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨Matrix.transpose_zero, Matrix.trace_zero _ _⟩
  smul_mem' a x hx := ⟨by rw [Matrix.transpose_smul, hx.1],
    by rw [Matrix.trace_smul, hx.2, smul_zero]⟩

def jprod (x y : Matrix (Fin 4) (Fin 4) k) : Matrix (Fin 4) (Fin 4) k :=
  (2⁻¹ : k) • (x * y + y * x) - (4⁻¹ * (x * y).trace) • (1 : Matrix (Fin 4) (Fin 4) k)

-- assumes [CharZero k]
def alg (t : k) : MetricAlgebra k (SymZero k) where
  B := LinearMap.mk₂ k (fun x y => ((x : Matrix (Fin 4) (Fin 4) k) * y).trace)
    (fun x x' y => by rw [Submodule.coe_add, add_mul, Matrix.trace_add])
    (fun a x y => by rw [Submodule.coe_smul, Matrix.smul_mul, Matrix.trace_smul])
    (fun x y y' => by rw [Submodule.coe_add, mul_add, Matrix.trace_add])
    (fun a x y => by rw [Submodule.coe_smul, Matrix.mul_smul, Matrix.trace_smul])
  mul := LinearMap.mk₂ k (fun x y => t • ⟨jprod (x : Matrix (Fin 4) (Fin 4) k) y,
      jprod_mem x.2 y.2⟩)
    (fun x x' y => by
      ext1
      simp only [Submodule.coe_add, Submodule.coe_smul, jprod, add_mul, mul_add, Matrix.trace_add]
      module)
    (fun a x y => by
      ext1
      simp only [Submodule.coe_smul, jprod, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul]
      module)
    (fun x y y' => by
      ext1
      simp only [Submodule.coe_add, Submodule.coe_smul, jprod, add_mul, mul_add, Matrix.trace_add]
      module)
    (fun a x y => by
      ext1
      simp only [Submodule.coe_smul, jprod, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul]
      module)
  symm x y := by
    rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, Matrix.trace_mul_comm]
  comm x y := by
    ext1
    rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, Submodule.coe_smul, Submodule.coe_smul]
    simp only [jprod]
    rw [Matrix.trace_mul_comm x.1 y.1, add_comm (x.1 * y.1)]
  assoc_form x y z := by
    have hx : (x : Matrix (Fin 4) (Fin 4) k).trace = 0 := x.2.2
    have hz : (z : Matrix (Fin 4) (Fin 4) k).trace = 0 := z.2.2
    simp only [LinearMap.mk₂_apply, Submodule.coe_smul, jprod, Matrix.smul_mul, Matrix.mul_smul,
      sub_mul, mul_sub, add_mul, mul_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
      one_mul, mul_one, hx, hz, smul_zero, sub_zero, ← mul_assoc]
    rw [Matrix.trace_mul_cycle x.1 z.1 y.1]
```

```lean
-- WeakIdentity.lean
-- assumes [CharZero k]
theorem SymZero.defect_identity_weaker (t : k) :
    finrank k (SymZero k) = 9 ∧ (alg t).rho (nondegenerate t) = 0 ∧
      (alg t).Mop (nondegenerate t) = (t ^ 2) • (1 : Module.End k _) ∧
      (DstarD (nondegenerate t) = (((finrank k (SymZero k) : k) + 10) / 2) •
          (1 : Module.End k (alg t).so) - (12 : k) • Rstar (nondegenerate t) -
          (3 / 2 : k) • antiComm ((alg t).L ((alg t).rho (nondegenerate t)))
            ((alg t).mul_adj ((alg t).rho (nondegenerate t))) ↔ t ^ 2 = 11 / 12) ∧
      ¬ ∀ x, (alg t).mul x ((alg t).mul x x) = (6⁻¹ * (alg t).B x x) • x
```

## Remark 10.1 (Why the coefficients are what they are)

`c` splits into its `B`-harmonic part `h` and its trace part `c_tr = (B ⊗ ρ + cyclic)/(n+2)`, with `‖c_tr‖² = 3B(ρ,ρ)/(n+2)`, and `Tr(D_c* D_c) = 3(n+1) ‖h‖² + (n-1) ‖c_tr‖²`. The quadratic Casimir operator of `𝔰𝔬(n)`, normalized by the form (20) so that it is `n - 1` on `V`, acts by `d(d+n-2)` on harmonic tensors of degree `d`.

```lean
-- Projectors.lean
-- assumes [FiniteDimensional k V]
noncomputable def MetricAlgebra.tracePart (A : MetricAlgebra k V) (hB : A.B.Nondegenerate) :
    MetricAlgebra k V where
  B := A.B
  mul := ((finrank k V : k) + 2)⁻¹ • LinearMap.mk₂ k
    (fun x y => A.B x y • A.rho hB + A.B (A.rho hB) x • y + A.B (A.rho hB) y • x)
    (fun x x' y => by simp only [map_add, LinearMap.add_apply]; module)
    (fun a x y => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; module)
    (fun x y y' => by simp only [map_add]; module)
    (fun a x y => by simp only [map_smul, smul_eq_mul]; module)
  symm := A.symm
  comm x y := by
    simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, A.symm x y]
    module
  assoc_form x y z := by
    simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, map_add, map_smul, LinearMap.add_apply,
      smul_eq_mul, A.symm x (A.rho hB)]
    ring

-- assumes [FiniteDimensional k V]
noncomputable def MetricAlgebra.harmonicPart (A : MetricAlgebra k V) (hB : A.B.Nondegenerate) :
    MetricAlgebra k V where
  B := A.B
  mul := A.mul - (A.tracePart hB).mul
  symm := A.symm
  comm x y := by
    simp only [LinearMap.sub_apply]
    rw [A.comm x y, (A.tracePart hB).comm x y]
  assoc_form x y z := by
    have h := (A.tracePart hB).assoc_form x y z
    change A.B ((A.tracePart hB).mul x y) z = A.B x ((A.tracePart hB).mul y z) at h
    simp only [LinearMap.sub_apply, map_sub, A.assoc_form, h]

-- assumes [FiniteDimensional k V]; hB : A.B.Nondegenerate
lemma tracePart_c (x y z : V) : (A.tracePart hB).c x y z = ((finrank k V : k) + 2)⁻¹ *
    (A.B x y * A.B (A.rho hB) z + A.B (A.rho hB) x * A.B y z + A.B (A.rho hB) y * A.B x z)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem defect_trace_split :
    (∀ x y z, A.c x y z = (A.harmonicPart hB).c x y z + (A.tracePart hB).c x y z) ∧
    (A.harmonicPart hB).rho hB = 0 ∧
    (A.tracePart hB).normSq hB =
      3 * A.B (A.rho hB) (A.rho hB) / ((finrank k V : k) + 2) ∧
    trace k A.so (DstarD hB) = 3 * ((finrank k V : k) + 1) * (A.harmonicPart hB).normSq hB +
      ((finrank k V : k) - 1) * (A.tracePart hB).normSq hB ∧
    trace k A.so (DstarD (E := A.harmonicPart hB) hB) =
      3 * ((finrank k V : k) + 1) * (A.harmonicPart hB).normSq hB ∧
    trace k A.so (DstarD (E := A.tracePart hB) hB) =
      ((finrank k V : k) - 1) * (A.tracePart hB).normSq hB
```

```lean
-- Casimir.lean
abbrev Ten (k V : Type*) [Field k] [AddCommGroup V] [Module k V] (d : ℕ) : Type _ :=
  MultilinearMap k (fun _ : Fin d => V) k

def tensorAct (d : ℕ) : Module.End k V →ₗ[k] Module.End k (Ten k V d) :=
  -∑ s, (MultilinearMap.compLinearMapMultilinear (R := k) (ι := Fin d) (M₁ := fun _ => V)
    (M₁' := fun _ => V) (M₂ := k)).toLinearMap (fun _ => LinearMap.id) s

def tensorRep (A : MetricAlgebra k V) (d : ℕ) : A.so →ₗ⁅k⁆ Module.End k (Ten k V d) :=
  { tensorAct d ∘ₗ soVal with
    map_lie' := fun {X Y} => tensorAct_lie (X : Module.End k V) (Y : Module.End k V) }

def vectorRep (A : MetricAlgebra k V) : A.so →ₗ⁅k⁆ Module.End k V := A.so.incl

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
noncomputable def casimir (π : A.so →ₗ⁅k⁆ Module.End k M) : Module.End k M :=
  -∑ a, π (Module.finBasis k A.so a) *
    π (A.pair.dualBasis (MetricAlgebra.pair_nondegenerate hB) (Module.finBasis k A.so) a)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem casimir_eq_wedge {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V)
    (π : A.so →ₗ⁅k⁆ Module.End k M) : casimir hB π = -((2⁻¹ : k) • ∑ i, ∑ j,
      π (A.wedgeSo (b i) (b j)) * π (A.wedgeSo (A.B.dualBasis hB b i) (A.B.dualBasis hB b j)))

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem casimir_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Basis κ k A.so)
    (π : A.so →ₗ⁅k⁆ Module.End k M) : casimir hB π =
      -∑ a, π (X a) * π (A.pair.dualBasis (MetricAlgebra.pair_nondegenerate hB) X a)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem casimir_vector : casimir hB (vectorRep A) =
    ((finrank k V : k) - 1) • (1 : Module.End k V)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem casimir_tensor (t : Ten k V d) (v : Fin d → V) :
    casimir hB (tensorRep A d) t v = d * ((finrank k V : k) - 1) * t v +
      ∑ s, ∑ r, if r = s then 0 else t (update (update v s (v r)) r (v s)) -
        A.B (v s) (v r) * ∑ i, t (update (update v s (b i)) r (A.B.dualBasis hB b i))

-- assumes [FiniteDimensional k V]; hB : A.B.Nondegenerate
structure IsHarmonic (t : Ten k V d) : Prop where
  /-- `t` is symmetric -/
  symm : ∀ (σ : Equiv.Perm (Fin d)) (v : Fin d → V), t (v ∘ σ) = t v
  /-- all contractions of `t` with `B` vanish -/
  traceFree : ∀ (v : Fin d → V) (s r : Fin d), s ≠ r → ∑ i, t (update (update v s
    (Module.finBasis k V i)) r (A.B.dualBasis hB (Module.finBasis k V) i)) = 0

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem casimir_harmonic {t : Ten k V d} (ht : IsHarmonic A hB t) :
    casimir hB (tensorRep A d) t = ((d : k) * (d + finrank k V - 2)) • t

def cubicTen (A : MetricAlgebra k V) : Ten k V 3 :=
  MultilinearMap.mk' (fun v => A.c (v 0) (v 1) (v 2))
    (fun v i x y => by fin_cases i <;> simp [c])
    (fun v i a x => by fin_cases i <;> simp [c])

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem casimir_cubic_eq : casimir hB (tensorRep A 3) (cubicTen A) =
    (3 * ((finrank k V : k) + 1)) • cubicTen A -
      (2 * ((finrank k V : k) + 2)) • cubicTen (A.tracePart hB)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem harmonicPart_isHarmonic : IsHarmonic A hB (cubicTen (A.harmonicPart hB))

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem casimir_defect :
    casimir hB (tensorRep A 3) (cubicTen (A.harmonicPart hB)) =
      (3 * ((finrank k V : k) + 1)) • cubicTen (A.harmonicPart hB) ∧
    casimir hB (tensorRep A 3) (cubicTen (A.tracePart hB)) =
      ((finrank k V : k) - 1) • cubicTen (A.tracePart hB) ∧
    trace k A.so (DstarD hB) = ∑ i, ∑ j, ∑ l, A.c (b i) (b j) (b l) *
      casimir hB (tensorRep A 3) (cubicTen A)
        ![A.B.dualBasis hB b i, A.B.dualBasis hB b j, A.B.dualBasis hB b l]
```

## Theorem 10.5 (Spectral constants)

`dim V = 26`. Albert branch: `ρ = 0`, `‖c‖² = 182/3`, `Tr R_* = 78`, `Tr(D_c* D_c) = 4914`, `R_* = (3/2) Π₅₂`, `D_c* D_c = 18 Π₂₇₃`, `I = (1/18) D_c* D_c + (2/3) R_*`. Spin branch: `B(ρ,ρ) = 96`, `‖c‖² = 38/3`, `Tr R_* = 150`, `Tr(D_c* D_c) = 450`, `R_* = ½ Π₃₀₀`, `D_c* D_c = 18 Π₂₅`, `I = (1/18) D_c* D_c + 2 R_*`.

```lean
-- Projection.lean
structure IsOrthProj (E : MetricAlgebra k V) (P : Module.End k E.so) (S : Submodule k E.so) :
    Prop where
  /-- the values of `P` lie in `S` -/
  mem : ∀ A, P A ∈ S
  /-- `P` is the identity on `S` -/
  fix : ∀ A ∈ S, P A = A
  /-- `A - P A` is orthogonal to `S` -/
  orth : ∀ A, ∀ X ∈ S, E.pair (A - P A) X = 0
```

```lean
-- Spectral.lean
noncomputable def derPerp (E : EiconalAlgebra k V) : Submodule k E.so :=
  E.pair.orthogonal E.kerSo
```

```lean
-- Dichotomy.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem spectral_albert (hn : finrank k V = 26) (ha : IsAlbert k E.J) :
    E.rho hB = 0 ∧ E.normSq hB = 182 / 3 ∧ trace k E.so (Rstar hB) = 78 ∧
      trace k E.so (DstarD hB) = 4914 ∧
      (∃ P P' : Module.End k E.so, IsOrthProj E.toMetricAlgebra P E.kerSo ∧
        IsOrthProj E.toMetricAlgebra P' (derPerp E) ∧ finrank k E.kerSo = 52 ∧
        finrank k (derPerp E) = 273 ∧ Rstar hB = (3 / 2 : k) • P ∧ DstarD hB = (18 : k) • P') ∧
      (1 : Module.End k E.so) = (1 / 18 : k) • DstarD hB + (2 / 3 : k) • Rstar hB

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem spectral_spin (hn : finrank k V = 26) (hs : IsSpinBranch.{u, v} k E.J 25) :
    E.B (E.rho hB) (E.rho hB) = 96 ∧ E.normSq hB = 38 / 3 ∧ trace k E.so (Rstar hB) = 150 ∧
      trace k E.so (DstarD hB) = 450 ∧
      (∃ P P' : Module.End k E.so, IsOrthProj E.toMetricAlgebra P E.kerSo ∧
        IsOrthProj E.toMetricAlgebra P' (derPerp E) ∧ finrank k E.kerSo = 300 ∧
        finrank k (derPerp E) = 25 ∧ Rstar hB = (1 / 2 : k) • P ∧ DstarD hB = (18 : k) • P') ∧
      (1 : Module.End k E.so) = (1 / 18 : k) • DstarD hB + (2 : k) • Rstar hB
```

## Corollary 10.6 (A universal defect coefficient)

For every nondegenerate eiconal algebra of dimension 26, `D_c* D_c = 18 (I - Π_{Der J})`; the curvature coefficient is `3/2` on the Albert branch and `1/2` on the other, and decides the branch.

```lean
-- Projection.lean
noncomputable def projDer (E : EiconalAlgebra k V) : Module.End k E.so :=
  orthProj E.toMetricAlgebra E.kerSo
```

```lean
-- Spectral.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem universal_defect (hn : finrank k V = 26) :
    IsOrthProj E.toMetricAlgebra (projDer E) E.kerSo ∧
      DstarD hB = (18 : k) • (1 - projDer E) ∧
      projDer E = 1 - (1 / 18 : k) • DstarD hB
```

```lean
-- Dichotomy.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem curvature_coefficient (hn : finrank k V = 26) :
    (IsAlbert k E.J ↔ Rstar hB = (3 / 2 : k) • projDer E) ∧
      (IsSpinBranch.{u, v} k E.J 25 ↔ Rstar hB = (1 / 2 : k) • projDer E)
```

## Remark 10.2 (Normalizing the defect)

With `D̂_c = ⅓ D_c`, `D̂_c* D̂_c = (1/9) D_c* D_c = 2 Π₂₇₃` and `I = ½ D̂_c* D̂_c + (2/3) R_*`.

```lean
-- Spectral.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem normalized_defect (hn : finrank k V = 26) (h0 : E.rho hB = 0) :
    (∀ A A' : E.so, triPair hB ((3⁻¹ : k) • E.DcSo A) ((3⁻¹ : k) • E.DcSo A') =
      E.pair (((1 / 9 : k) • DstarD hB) A) A') ∧
    (1 / 9 : k) • DstarD hB = (2 : k) • (1 - projDer E) ∧
    (1 : Module.End k E.so) = (1 / 2 : k) • ((1 / 9 : k) • DstarD hB) +
      (2 / 3 : k) • Rstar hB
```

## Theorem 10.7 (The trace vector decides)

`n ≥ 3`. (i) If `ρ = 0` then `J` is simple, also over `k̄`, `Der(J)` acts irreducibly on `V`, also over `k̄`, `R_* = ((n+10)/24) Π_{Der J}` and `dim Der(J) = 3n(n-2)/(n+10) = 3n - 36 + 360/(n+10)`. (ii) If `ρ ≠ 0` then `B(ρ,ρ) = (n-2)²/6`, `J ≅ k ⊕ J_spin(W, q)` with `W = ρ^⊥`, `q = ½ B|_W`, `Der(J) = so(W)` and `R_* = ½ Π_{Der J}`. In both cases `D_c* D_c = ((n+10)/2)(I - Π_{Der J})`. The cases exclude each other.

```lean
-- TraceVector.lean
-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate
def rhoPerp : Submodule k V := E.B.orthogonal (Submodule.span k {E.rho hB})

-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate
def rhoPerpForm : QuadraticForm k (rhoPerp hB) :=
  LinearMap.BilinMap.toQuadraticMap ((2⁻¹ : k) • E.B.restrict (rhoPerp hB))
```

```lean
-- Dichotomy.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem tracevector_zero (hn : 3 ≤ finrank k V) (h0 : E.rho hB = 0) :
    IsSimpleRing E.J ∧
      (∀ (K : Type w) [Field K] [Algebra k K], IsSimpleRing (K ⊗[k] E.J)) ∧
      LieModule.IsIrreducible k E.kerDefect V ∧
      (∀ (K : Type w) [Field K] [Algebra k K] (U : Submodule K (K ⊗[k] V)),
        (∀ A ∈ E.kerDefect, ∀ u ∈ U, A.baseChange K u ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      IsOrthProj E.toMetricAlgebra (projDer E) E.kerSo ∧
      Rstar hB = (((finrank k V : k) + 10) / 24) • projDer E ∧
      (finrank k (Der k E.J) : ℚ) =
        3 * finrank k V * ((finrank k V : ℚ) - 2) / ((finrank k V : ℚ) + 10) ∧
      (finrank k (Der k E.J) : ℚ) =
        3 * finrank k V - 36 + 360 / ((finrank k V : ℚ) + 10)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem tracevector_ne (hn : 3 ≤ finrank k V) (hr : E.rho hB ≠ 0) :
    E.B (E.rho hB) (E.rho hB) = ((finrank k V : k) - 2) ^ 2 / 6 ∧
      Nonempty (JordanEquiv k E.J (k × JSpin (rhoPerpForm hB))) ∧
      (∀ u v : rhoPerp hB, qform (rhoPerpForm hB) u v = 2⁻¹ * E.B (u : V) (v : V)) ∧
      (qform (rhoPerpForm hB)).Nondegenerate ∧ finrank k (rhoPerp hB) = finrank k V - 1 ∧
      Nonempty (E.kerDefect ≃ₗ⁅k⁆ skewAdjointLieSubalgebra (E.B.restrict (rhoPerp hB))) ∧
      IsOrthProj E.toMetricAlgebra (projDer E) E.kerSo ∧
      Rstar hB = (1 / 2 : k) • projDer E

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem tracevector_exclusive (hn : 3 ≤ finrank k V) :
    (IsSimpleRing E.J ↔ E.rho hB = 0) ∧
      (IsSpinBranch.{u, v} k E.J (finrank k V - 1) ↔ E.rho hB ≠ 0)
```

```lean
-- Projection.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem DstarD_eq (h2 : 2 ≤ finrank k V) :
    DstarD hB = (((finrank k V : k) + 10) / 2) • (1 - projDer E)
```

## Remark 10.3 (Which dimensions)

In case (i) `360/(n+10)` is an integer, which leaves fourteen values of `n`. Only `5, 8, 14, 26` are possible, by Theorem 10.10. The four values occur, with `dim Der(J) = 3, 8, 21, 52` and defect coefficient `15/2, 9, 12, 18`. For `n = 2` the vector `ρ` is zero, but `J ⊗ k̄ ≅ k̄³` is not simple.

```lean
-- Projection.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem dimensions_rho_zero (h0 : E.rho hB = 0) (hn : 3 ≤ finrank k V) :
    finrank k V ∈ ({5, 8, 10, 14, 20, 26, 30, 35, 50, 62, 80, 110, 170, 350} : Finset ℕ)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem four_rows (h0 : E.rho hB = 0) :
    (finrank k V = 5 → finrank k (Der k E.J) = 3 ∧
      DstarD hB = (15 / 2 : k) • (1 - projDer E)) ∧
    (finrank k V = 8 → finrank k (Der k E.J) = 8 ∧ DstarD hB = (9 : k) • (1 - projDer E)) ∧
    (finrank k V = 14 → finrank k (Der k E.J) = 21 ∧ DstarD hB = (12 : k) • (1 - projDer E)) ∧
    (finrank k V = 26 → finrank k (Der k E.J) = 52 ∧ DstarD hB = (18 : k) • (1 - projDer E))
```

```lean
-- Dimensions.lean
-- assumes [CharZero k]; [FiniteDimensional k V]
theorem dimensions_of_isSimpleRing (hB : E.B.Nondegenerate) (hn : 3 ≤ finrank k V)
    (hs : IsSimpleRing E.J) : finrank k V ∈ ({5, 8, 14, 26} : Finset ℕ)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem dimension_two (hB : E.B.Nondegenerate) (hn : finrank k V = 2) (K : Type w) [Field K]
    [Algebra k K] [IsAlgClosed K] :
    E.rho hB = 0 ∧ Nonempty (JordanEquiv K (K ⊗[k] E.J) (K × K × K)) ∧
      ¬ IsSimpleRing (K ⊗[k] E.J)
```

```lean
-- HermitianModel.lean
structure SymComp (k C : Type*) [Field k] [AddCommGroup C] [Module k C] where
  /-- the bilinear form of the norm, with `n x x` the norm of `x` -/
  n : LinearMap.BilinForm k C
  /-- the product -/
  P : C →ₗ[k] C →ₗ[k] C
  symm : ∀ x y, n x y = n y x
  cyc : ∀ x y z, n (P x y) z = n x (P y z)
  left : ∀ x y, P (P x y) x = n x x • y
  right : ∀ x y, P x (P y x) = n x x • y

-- assumes [CharZero k]
def hermModel : EiconalAlgebra k (k × k × C × C × C) where
  B := hermForm S
  mul := hermMul S
  symm x y := by
    rw [hermForm_apply, hermForm_apply, S.symm x.2.2.1, S.symm x.2.2.2.1, S.symm x.2.2.2.2]; ring
  comm x y := by
    have h : hermForm S x y = hermForm S y x := by
      rw [hermForm_apply, hermForm_apply, S.symm x.2.2.1, S.symm x.2.2.2.1, S.symm x.2.2.2.2]
      ring
    rw [hermMul_apply, hermMul_apply, h, S.symm x.2.2.1, S.symm x.2.2.2.1, S.symm x.2.2.2.2]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simp only; ring
    · simp only; ring
    all_goals simp only; module
  assoc_form x y z := by
    obtain ⟨a, b, x1, x2, x3⟩ := x
    obtain ⟨a', b', y1, y2, y3⟩ := y
    obtain ⟨a'', b'', z1, z2, z3⟩ := z
    have h1 := S.cyc x2 y3 z1
    have h2 := S.rot y2 x3 z1
    have h3 := S.cyc x3 y1 z2
    have h4 := S.rot y3 x1 z2
    have h5 := S.cyc x1 y2 z3
    have h6 := S.rot y1 x2 z3
    simp only [hermMul_apply, hermForm_apply, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination h1 + h2 + h3 + h4 + h5 + h6
  eiconal x := by
    obtain ⟨a, b, x1, x2, x3⟩ := x
    have h1 : S.n x2 (S.P x3 x1) = S.n x1 (S.P x2 x3) := by rw [← S.cyc, S.symm]
    have h2 : S.n x3 (S.P x1 x2) = S.n x1 (S.P x2 x3) := by rw [← S.cyc, S.rot]
    simp only [hermMul_apply, hermForm_apply, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, S.left, S.right, h1, h2]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simp only [Prod.smul_fst, smul_eq_mul]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    all_goals simp only [Prod.smul_fst, Prod.smul_snd]; module
```

```lean
-- Octonions.lean
def compOne : SymComp k k where
  n := LinearMap.mul k k
  P := LinearMap.mul k k
  symm x y := by simp only [LinearMap.mul_apply']; ring
  cyc x y z := by simp only [LinearMap.mul_apply']; ring
  left x y := by simp only [LinearMap.mul_apply', smul_eq_mul]; ring
  right x y := by simp only [LinearMap.mul_apply', smul_eq_mul]; ring

def compTwo : SymComp k (k × k) where
  n := LinearMap.mk₂ k (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  P := LinearMap.mk₂ k (fun x y => (x.1 * y.1 - x.2 * y.2, -(x.1 * y.2 + x.2 * y.1)))
    (fun x x' y => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun a x y => by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
    (fun x y y' => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun a x y => by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
  symm x y := by simp only [LinearMap.mk₂_apply]; ring
  cyc x y z := by simp only [LinearMap.mk₂_apply]; ring
  left x y := by
    ext <;> simp only [LinearMap.mk₂_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  right x y := by
    ext <;> simp only [LinearMap.mk₂_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

def compFour : SymComp k ℍ[k] where
  n := quatForm k
  P := LinearMap.mk₂ k (fun x y => star (x * y))
    (fun x x' y => by rw [add_mul, star_add])
    (fun a x y => by rw [smul_mul_assoc, Quaternion.star_smul])
    (fun x y y' => by rw [mul_add, star_add])
    (fun a x y => by rw [mul_smul_comm, Quaternion.star_smul])
  symm := quatForm_symm
  cyc x y z := by
    simp only [LinearMap.mk₂_apply]
    rw [quatForm_star, quatForm_mul_right, star_mul]
  left x y := by
    simp only [LinearMap.mk₂_apply]
    rw [star_mul, star_star, ← mul_assoc, quat_star_self, smul_mul_assoc, one_mul]
  right x y := by
    simp only [LinearMap.mk₂_apply]
    rw [star_mul, star_star, mul_assoc, quat_self_star, mul_smul_comm, mul_one]

def compEight : SymComp k (Oct k) where
  n := Oct.form k
  P := LinearMap.mk₂ k (fun x y => star (x * y))
    (fun x x' y => by rw [add_mul, star_add])
    (fun a x y => by rw [Oct.smul_mul, Oct.star_smul'])
    (fun x y y' => by rw [mul_add, star_add])
    (fun a x y => by rw [Oct.mul_smul, Oct.star_smul'])
  symm := Oct.form_symm
  cyc := Oct.form_cyc
  left x y := by
    simp only [LinearMap.mk₂_apply]
    rw [star_mul, star_star, Oct.star_mul_mul]
  right x y := by
    simp only [LinearMap.mk₂_apply]
    rw [star_mul, star_star, Oct.mul_mul_star]
```

```lean
-- AlbertModel.lean
-- assumes [CharZero k]
theorem four_rows_occur :
    ((hermModel (compOne k)).rho (hermModel_nondegenerate _ compOne_nondegenerate) = 0 ∧
      finrank k (k × k × k × k × k) = 5 ∧ finrank k (Der k (hermModel (compOne k)).J) = 3) ∧
    ((hermModel (compTwo k)).rho (hermModel_nondegenerate _ compTwo_nondegenerate) = 0 ∧
      finrank k (k × k × (k × k) × (k × k) × (k × k)) = 8 ∧
      finrank k (Der k (hermModel (compTwo k)).J) = 8) ∧
    ((hermModel (compFour k)).rho (hermModel_nondegenerate _ quatForm_nondegenerate) = 0 ∧
      finrank k (k × k × ℍ[k] × ℍ[k] × ℍ[k]) = 14 ∧
      finrank k (Der k (hermModel (compFour k)).J) = 21) ∧
    ((hermModel (compEight k)).rho (hermModel_nondegenerate _ Oct.form_nondegenerate) = 0 ∧
      finrank k (k × k × Oct k × Oct k × Oct k) = 26 ∧
      finrank k (Der k (hermModel (compEight k)).J) = 52)
```

## Remark 10.4 (A second proof of the dichotomy), by another proof

For `n = 26`, `J` is an Albert algebra if and only if `ρ = 0`, and `J ≅ k ⊕ J_spin(W, q)` if and only if `ρ ≠ 0`. The remark goes through `𝔣₄`. Here `ρ = 0` gives that `J` is simple, by Theorem 10.7, and exceptional, by a computation with a frame.

```lean
-- Dichotomy.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem isAlbert_iff_rho (hn : finrank k V = 26) : IsAlbert k E.J ↔ E.rho hB = 0

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem isSpinBranch_iff_rho (hn : finrank k V = 26) :
    IsSpinBranch.{u, v} k E.J 25 ↔ E.rho hB ≠ 0
```

## Lemma 10.8 (Idempotent vectors)

Let `w ≠ 0`, `w ⋆ w = w`. Then `B(w,w) = 6` and `V = kw ⊕ V_½(w) ⊕ V_{-1}(w)` is an orthogonal sum. (36): for `y, y'` in `V_{-1}(w)` and `x` in `V_½(w)`, `y ⋆ y' = -⅙ B(y,y') w`, `y ⋆ x` is in `V_½(w)`, and `y⋆(y'⋆x) + y'⋆(y⋆x) = ¼ B(y,y') x`. If `ρ = 0` then `dim V_½(w) = ⅔(n-2)` and `dim V_{-1}(w) = ⅓(n+1)`. The element `⅓(e + w)` is an idempotent of `J`.

```lean
-- Peirce.lean
def IsIdem (E : EiconalAlgebra k V) (w : V) : Prop := w ≠ 0 ∧ E.mul w w = w

def half (E : EiconalAlgebra k V) (w : V) : Submodule k V := Module.End.eigenspace (E.L w) 2⁻¹

def neg (E : EiconalAlgebra k V) (w : V) : Submodule k V := Module.End.eigenspace (E.L w) (-1)

theorem IsIdem.idempotent [CharZero k] {w : V} (hw : IsIdem E w) :
    (⟨3⁻¹, (3⁻¹ : k) • w⟩ : E.J) * ⟨3⁻¹, (3⁻¹ : k) • w⟩ = ⟨3⁻¹, (3⁻¹ : k) • w⟩ ∧
      E.tr ⟨3⁻¹, (3⁻¹ : k) • w⟩ = 1

-- assumes [CharZero k]; hw : E.IsIdem w
lemma IsIdem.form : E.B w w = 6

-- assumes [CharZero k]; hw : E.IsIdem w
lemma IsIdem.decomp (x : V) : ∃ u ∈ half E w, ∃ v ∈ neg E w,
    x = (E.B w x / 6) • w + u + v

-- assumes [CharZero k]; hw : E.IsIdem w
lemma IsIdem.form_half {v : V} (hv : v ∈ half E w) : E.B w v = 0

-- assumes [CharZero k]; hw : E.IsIdem w
lemma IsIdem.form_neg {v : V} (hv : v ∈ neg E w) : E.B w v = 0

-- assumes [CharZero k]
lemma form_half_neg {u v : V} (hu : u ∈ half E w) (hv : v ∈ neg E w) : E.B u v = 0

-- assumes [CharZero k]; hw : E.IsIdem w
lemma IsIdem.neg_mul_neg {x y : V} (hx : x ∈ neg E w) (hy : y ∈ neg E w) :
    E.mul x y = -((6⁻¹ * E.B x y) • w)

-- assumes [CharZero k]; hw : E.IsIdem w
lemma IsIdem.half_mul_neg {x y : V} (hx : x ∈ half E w) (hy : y ∈ neg E w) :
    E.mul x y ∈ half E w

-- assumes [CharZero k]; [FiniteDimensional k V]; hw : E.IsIdem w; hB : E.B.Nondegenerate
theorem IsIdem.finrank_half_rho (h0 : E.rho hB = 0) :
    3 * finrank k (half E w) + 4 = 2 * finrank k V

-- assumes [CharZero k]; [FiniteDimensional k V]; hw : E.IsIdem w; hB : E.B.Nondegenerate
theorem IsIdem.finrank_neg_rho (h0 : E.rho hB = 0) :
    3 * finrank k (neg E w) = finrank k V + 1
```

```lean
-- Dimensions.lean
-- assumes [CharZero k]
lemma IsIdem.clifford {w x y y' : V} (hw : IsIdem E w) (hx : x ∈ half E w) (hy : y ∈ neg E w)
    (hy' : y' ∈ neg E w) :
    E.mul y (E.mul y' x) + E.mul y' (E.mul y x) = (4⁻¹ * E.B y y') • x
```

## Lemma 10.9 (Frames)

Let `k` be algebraically closed and `V ≠ 0`. Then there is a `w ≠ 0` with `w ⋆ w = w`. If `ρ = 0` then there is a frame: three nonzero vectors with `w_i ⋆ w_i = w_i` and sum zero.

```lean
-- Peirce.lean
structure Frame (E : EiconalAlgebra k V) where
  /-- the first vector -/
  a : V
  /-- the second vector -/
  b : V
  /-- the third vector -/
  c : V
  ha : IsIdem E a
  hb : IsIdem E b
  hc : IsIdem E c
  sum : a + b + c = 0

-- assumes [CharZero k]; [FiniteDimensional k V]; [IsAlgClosed k]; hB : E.B.Nondegenerate
theorem exists_isIdem_of_pos (hn : 0 < finrank k V) : ∃ w, IsIdem E w

-- assumes [CharZero k]; [FiniteDimensional k V]; [IsAlgClosed k]; hB : E.B.Nondegenerate;
--   h0 : E.rho hB = 0
theorem IsIdem.exists_frame {w : V} (hw : IsIdem E w) : ∃ f : Frame E, f.a = w

-- assumes [CharZero k]; [FiniteDimensional k V]; [IsAlgClosed k]; hB : E.B.Nondegenerate;
--   h0 : E.rho hB = 0
theorem exists_frame (hn : 0 < finrank k V) : Nonempty (Frame E)
```

## Theorem 10.10 (The four dimensions)

`k` of characteristic zero, `n ≥ 3` and `ρ = 0`. Then `n` is `5`, `8`, `14` or `26`. The first statement below is the second step of the proof.

```lean
-- Dimensions.lean
-- assumes [FiniteDimensional K M]
theorem two_pow_dvd_finrank {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] (m : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
      (T : ℕ → Module.End K M), (∀ i < 2 * m, T i * T i = 1) →
      (∀ i < 2 * m, ∀ j < 2 * m, i ≠ j → T i * T j = -(T j * T i)) → 2 ^ m ∣ finrank K M

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem dimensions (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0) (hn : 3 ≤ finrank k V) :
    finrank k V ∈ ({5, 8, 14, 26} : Finset ℕ)
```

## Lemma 10.11 (Components of a frame)

For a frame `w₁, w₂, w₃` and a cyclic permutation `(i,j,l)`: `w_i ⋆ w_j = w_l`, `B(w_i,w_j) = -3`; with `V_i = V_½(w_j) ∩ V_½(w_l)`, `V = (kw₁ + kw₂) ⊕ V₁ ⊕ V₂ ⊕ V₃` is an orthogonal sum, `w_i` acts on `V_i` as `-1`, and `V_i ⋆ V_j ⊆ V_l`. (37): `x ⋆ x' = -⅙ B(x,x') w_i`, `x⋆(x⋆y) = ⅛ B(x,x) y` and `B(x⋆y, x⋆y) = ⅛ B(x,x) B(y,y)` for `x, x'` in `V_i` and `y` in `V_j ⊕ V_l`. If `ρ = 0` then `dim V_i = ⅓(n-2)`.

For `(a, b, c) = (w₁, w₂, w₃)`, `f.U` is `V₃`, `f.rot.U` is `V₁` and `f.rot.rot.U` is `V₂`. The statements are for one position; `f.rot` gives the other two. The first formula of (37) is `IsIdem.neg_mul_neg` with `U_le_neg`; the third is not stated separately.

```lean
-- Peirce.lean, in `namespace Frame`
-- assumes [CharZero k]
lemma mul_ab : E.mul f.a f.b = f.c

-- assumes [CharZero k]
lemma form_ab : E.B f.a f.b = -3

-- assumes [CharZero k]
lemma U_le_neg : f.U ≤ neg E f.c

-- assumes [CharZero k]
lemma mul_mem {x y : V} (hx : x ∈ f.U) (hy : y ∈ f.rot.U) : E.mul x y ∈ f.rot.rot.U

-- assumes [CharZero k]
lemma half_eq : half E f.a = f.U ⊔ f.rot.rot.U

-- assumes [CharZero k]
lemma neg_decomp {v : V} (hv : v ∈ neg E f.a) :
    ∃ y ∈ f.rot.U, v = (E.B f.b v / 9) • (f.b - f.c) + y

-- assumes [CharZero k]; hw : E.IsIdem w
lemma decomp (x : V) : ∃ s t : k, ∃ u ∈ f.U, ∃ v ∈ f.rot.U, ∃ w ∈ f.rot.rot.U,
    x = s • f.a + t • (f.b - f.c) + u + v + w

-- assumes [CharZero k]
theorem finrank_U [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0) :
    3 * finrank k f.U + 2 = finrank k V

-- assumes [CharZero k]
lemma form_U_rot {x y : V} (hx : x ∈ f.U) (hy : y ∈ f.rot.U) : E.B x y = 0

-- assumes [CharZero k]
lemma form_U_rot' {x y : V} (hx : x ∈ f.U) (hy : y ∈ f.rot.rot.U) : E.B x y = 0

-- assumes [CharZero k]
lemma comp {x y : V} (hx : x ∈ f.U) (hy : y ∈ half E f.c) :
    E.mul x (E.mul x y) = (8⁻¹ * E.B x x) • y
```

```lean
-- Peirce.lean
def rot : Frame E := ⟨f.b, f.c, f.a, f.hb, f.hc, f.ha, by rw [← f.sum]; abel⟩

def U : Submodule k V := half E f.a ⊓ half E f.b
```

## Lemma 10.12 (Doubling)

Over an algebraically closed field, a composition algebra of dimension 8 is isomorphic to `𝕆`, by an isomorphism that preserves the forms. The octonions `Oct` are printed at Example 5.1.

```lean
-- Hurwitz.lean
structure CompAlg (k C : Type*) [Field k] [AddCommGroup C] [Module k C] where
  /-- the bilinear form of the norm, with `n x x` the norm of `x` -/
  n : LinearMap.BilinForm k C
  /-- the product -/
  m : C →ₗ[k] C →ₗ[k] C
  /-- the identity -/
  o : C
  symm : ∀ x y, n x y = n y x
  one_mul : ∀ x, m o x = x
  mul_one : ∀ x, m x o = x
  norm_one : n o o = 1
  comp : ∀ x y, n (m x y) (m x y) = n x x * n y y

theorem CompAlg.exists_oct {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [CharZero k]
    [FiniteDimensional k C] [IsAlgClosed k] (A : CompAlg k C) (hn : A.n.Nondegenerate)
    (hd : finrank k C = 8) : ∃ θ : Oct k ≃ₗ[k] C,
    (∀ x y, θ (x * y) = A.m (θ x) (θ y)) ∧ ∀ x y, A.n (θ x) (θ y) = Oct.form k x y
```

## Theorem 10.13 (Octonion coordinates)

Let `k` be algebraically closed, `dim V = 26` and `ρ = 0`; let `u₂` in `V₂` and `u₃` in `V₃` have `B(u,u) = 2`. (i) `V₁` with `xy = 8 (u₃⋆x)⋆(u₂⋆y)`, `1 = 2 u₂⋆u₃`, `(x|y) = ½ B(x,y)` is a composition algebra isomorphic to `𝕆`. (ii) The matrix with the diagonal `α_i` and the entries `x_i` goes to `⅓ ∑ α_i (e + w_i) + x̄₁ + 2 u₃⋆x₂ + 2 u₂⋆x₃`, and this is an isomorphism of `H₃(V₁)` onto `J`. So `J ≅ H₃(𝕆)`.

`Coord` has three maps from `𝕆` to `V₁`, `V₂`, `V₃` with (40), and `map` is the map of (ii) on the matrices of trace zero. That every frame has such maps is `exists_coord`. The formulas `x̄`, `2 u₃⋆x`, `2 u₂⋆x` for them are in its proof.

```lean
-- Coordinates.lean, in `namespace Frame`, the last two in `namespace Frame.Coord`
-- assumes [CharZero k]
theorem exists_coord [IsAlgClosed k] [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h0 : E.rho hB = 0) (hn : finrank k V = 26) : Nonempty f.Coord

-- assumes [CharZero k]
theorem map_form (x y : k × k × Oct k × Oct k × Oct k) :
    E.B (G.map x) (G.map y) = (albertModel k).B x y

-- assumes [CharZero k]
theorem map_mul (x y : k × k × Oct k × Oct k × Oct k) :
    G.map ((albertModel k).mul x y) = E.mul (G.map x) (G.map y)
```

```lean
-- Coordinates.lean
-- assumes [CharZero k]; h₂ : u₂ ∈ f.rot.rot.U; h₃ : u₃ ∈ f.U; b₂ : (E.B u₂) u₂ = 2;
--   b₃ : (E.B u₃) u₃ = 2
def compAlg : CompAlg k f.rot.U where
  n := (2⁻¹ : k) • E.B.restrict f.rot.U
  m := LinearMap.mk₂ k (fun x y => ⟨(8 : k) • E.mul (E.mul u₃ x) (E.mul u₂ y),
      f.rot.U.smul_mem _ (f.mul_mem₂₃ (f.mul_mem h₃ x.2) (f.mul_mem₁₂ h₂ y.2))⟩)
    (fun x x' y => by ext1; simp)
    (fun a x y => by ext1; simp [smul_comm a])
    (fun x y y' => by ext1; simp)
    (fun a x y => by ext1; simp [smul_comm a])
  o := ⟨(2 : k) • E.mul u₂ u₃, f.rot.U.smul_mem _ (f.mul_mem₂₃ h₂ h₃)⟩
  symm x y := by
    change 2⁻¹ * E.B (x : V) y = 2⁻¹ * E.B (y : V) x
    rw [E.symm]
  one_mul x := by
    ext1
    change (8 : k) • E.mul (E.mul u₃ ((2 : k) • E.mul u₂ u₃)) (E.mul u₂ x) = x
    rw [map_smul, E.comm u₂ u₃, f.u₃_sq h₃ b₃ h₂.1, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, f.u₂_sq h₂ b₂ x.2.1]
    module
  mul_one x := by
    ext1
    change (8 : k) • E.mul (E.mul u₃ x) (E.mul u₂ ((2 : k) • E.mul u₂ u₃)) = x
    rw [map_smul, f.u₂_sq h₂ b₂ h₃.2, map_smul, map_smul, E.comm _ u₃, f.u₃_sq h₃ b₃ x.2.2]
    module
  norm_one := by
    change 2⁻¹ * E.B ((2 : k) • E.mul u₂ u₃) ((2 : k) • E.mul u₂ u₃) = 1
    rw [map_smul, map_smul, LinearMap.smul_apply, E.mul_adj, f.u₂_sq h₂ b₂ h₃.2, map_smul, b₃]
    norm_num
  comp x y := by
    have hp := f.mul_mem h₃ x.2
    have hq := f.mul_mem₁₂ h₂ y.2
    change 2⁻¹ * E.B ((8 : k) • E.mul (E.mul u₃ x) (E.mul u₂ y))
      ((8 : k) • E.mul (E.mul u₃ x) (E.mul u₂ y)) =
        (2⁻¹ * E.B (x : V) x) * (2⁻¹ * E.B (y : V) y)
    rw [map_smul, map_smul, LinearMap.smul_apply, E.mul_adj, f.comp₃₁ hp hq.2, map_smul,
      E.mul_adj u₃, f.u₃_sq h₃ b₃ x.2.2, E.mul_adj u₂, f.u₂_sq h₂ b₂ y.2.1, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring

structure Coord where
  /-- the coordinates of `V₂₃` -/
  g₁ : Oct k →ₗ[k] V
  /-- the coordinates of `V₃₁` -/
  g₂ : Oct k →ₗ[k] V
  /-- the coordinates of `V₁₂` -/
  g₃ : Oct k →ₗ[k] V
  mem₁ : ∀ x, g₁ x ∈ f.rot.U
  mem₂ : ∀ x, g₂ x ∈ f.rot.rot.U
  mem₃ : ∀ x, g₃ x ∈ f.U
  form₁ : ∀ x y, E.B (g₁ x) (g₁ y) = 2 * Oct.form k x y
  form₂ : ∀ x y, E.B (g₂ x) (g₂ y) = 2 * Oct.form k x y
  form₃ : ∀ x y, E.B (g₃ x) (g₃ y) = 2 * Oct.form k x y
  mul₁ : ∀ x y, E.mul (g₂ x) (g₃ y) = (2⁻¹ : k) • g₁ (star (x * y))
  mul₂ : ∀ x y, E.mul (g₃ x) (g₁ y) = (2⁻¹ : k) • g₂ (star (x * y))
  mul₃ : ∀ x y, E.mul (g₁ x) (g₂ y) = (2⁻¹ : k) • g₃ (star (x * y))

-- assumes [CharZero k]
def map : (k × k × Oct k × Oct k × Oct k) →ₗ[k] V where
  toFun x := (3⁻¹ * x.1) • f.a + (3⁻¹ * x.2.1) • f.b - (3⁻¹ * (x.1 + x.2.1)) • f.c +
    G.g₁ x.2.2.1 + G.g₂ x.2.2.2.1 + G.g₃ x.2.2.2.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]; module
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; module

-- assumes [CharZero k]
theorem exists_coordinates [IsAlgClosed k] [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h0 : E.rho hB = 0) (hn : finrank k V = 26) :
    ∃ G : (k × k × Oct k × Oct k × Oct k) ≃ₗ[k] V,
      (∀ x y, E.B (G x) (G y) = (albertModel k).B x y) ∧
      ∀ x y, G ((albertModel k).mul x y) = E.mul (G x) (G y)

-- assumes [CharZero k]
theorem herm3_of_rho_zero [IsAlgClosed k] [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h0 : E.rho hB = 0) (hn : finrank k V = 26) : Nonempty (JordanEquiv k E.J (Herm3 k))
```

## The text after Theorem 10.13

For `n = 26` and `ρ = 0`, `J` is an Albert algebra, and with Theorem 10.7 (ii) this proves Theorem 5.1 without a classification. The paper quotes that `H₃(𝕆)` is exceptional; here this is proved, for `n ≥ 17`. `isAlbert_iff_rho` is printed at Remark 10.4, `dichotomy` at Theorem 5.1 and `isAlbert_iff_herm3` at Definition 2.1. The last sentence, on `n = 5, 8, 14`, is not proved.

```lean
-- Exceptional.lean
theorem isExceptional_of_rho {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]
    [CharZero k] [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)
    (h0 : E.rho hB = 0) (hn : 17 ≤ finrank k V) : IsExceptional k E.J
```

## Proposition 10.14 (Converse to the defect identity) and the text after it

Let `B` be nondegenerate over a field of characteristic zero, `n ≥ 3`, and `⋆` commutative with (M). Then (E) holds if and only if the defect identity (D) and `D_c R_* = 0` hold. For `n = 1` and `n = 2` this fails. Not in the paper: for `n = 2` the two conditions give `B(ρ,ρ) = 0`, and then (E) holds if and only if `ρ = 0`; so the converse holds for `n = 2` if `B(x,x) = 0` only for `x = 0`.

```lean
-- Converse.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem MetricAlgebra.eiconal_of_contraction
    (h1 : A.L (A.rho hB) + (2 : k) • A.Mop hB =
      (((finrank k V : k) + 2) / 6) • (1 : Module.End k V))
    (h2 : ∀ x y, A.delta x y ∈ A.kerDefect) (x : V) :
    A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem MetricAlgebra.defect_converse (hn : 3 ≤ finrank k V) :
    (DstarD hB = (((finrank k V : k) + 10) / 2) • (1 : Module.End k A.so) -
        (12 : k) • Rstar hB - (3 / 2 : k) • antiComm (A.L (A.rho hB)) (A.mul_adj (A.rho hB)) ∧
      A.DcSo ∘ₗ Rstar hB = 0) ↔
    ∀ x, A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x
```

```lean
-- ConverseSmall.lean
theorem defect_converse_fails_one [CharZero k] :
    ∃ (A : MetricAlgebra k k) (hA : A.B.Nondegenerate),
      DstarD hA = (((finrank k k : k) + 10) / 2) • (1 : Module.End k A.so) -
        (12 : k) • Rstar hA - (3 / 2 : k) • antiComm (A.L (A.rho hA)) (A.mul_adj (A.rho hA)) ∧
      A.DcSo ∘ₗ Rstar hA = 0 ∧ ¬ ∀ x, A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x

theorem defect_converse_fails_two [CharZero k] :
    ∃ (A : MetricAlgebra k (k × k)) (hA : A.B.Nondegenerate),
      DstarD hA = (((finrank k (k × k) : k) + 10) / 2) • (1 : Module.End k A.so) -
        (12 : k) • Rstar hA - (3 / 2 : k) • antiComm (A.L (A.rho hA)) (A.mul_adj (A.rho hA)) ∧
      A.DcSo ∘ₗ Rstar hA = 0 ∧ ¬ ∀ x, A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x
```

```lean
-- ConverseTwo.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem MetricAlgebra.defect_converse_two (hn : finrank k V = 2)
    (hD : DstarD hB = (((finrank k V : k) + 10) / 2) • (1 : Module.End k A.so) -
      (12 : k) • Rstar hB - (3 / 2 : k) • antiComm (A.L (A.rho hB)) (A.mul_adj (A.rho hB)))
    (hR : A.DcSo ∘ₗ Rstar hB = 0) :
    A.B (A.rho hB) (A.rho hB) = 0 ∧
      ((∀ x, A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x) ↔ A.rho hB = 0)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem MetricAlgebra.defect_converse_anisotropic (hn : finrank k V = 2)
    (ha : ∀ x, A.B x x = 0 → x = 0) :
    (DstarD hB = (((finrank k V : k) + 10) / 2) • (1 : Module.End k A.so) -
        (12 : k) • Rstar hB - (3 / 2 : k) • antiComm (A.L (A.rho hB)) (A.mul_adj (A.rho hB)) ∧
      A.DcSo ∘ₗ Rstar hB = 0) ↔
    ∀ x, A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x
```

## Theorem 11.2 (The 52-plane constructor), the last clause

If `x ⋆₀ (x ⋆₀ x) = r₀ B(x,x) x` and `t² r₀ = 1/6` then `(V, B, t ⋆₀)` is an eiconal algebra and `ke ⊕ V` is Albert; the two choices of `t` differ by a sign and give isomorphic algebras via `ae + x ↦ ae - x`. The identity with `r₀` is a hypothesis here.

```lean
-- Constructors.lean
-- assumes [CharZero k]; h : ∀ (x : V), (A.mul x) ((A.mul x) x) = (r₀ * (A.B x) x) • x
def fiftyTwo {t : k} (ht : t ^ 2 * r₀ = 1 / 6) : EiconalAlgebra k V :=
  A.rescaleEiconal 1 t h (by rw [ht]; ring)

-- assumes [CharZero k]; h : ∀ (x : V), (A.mul x) ((A.mul x) x) = (r₀ * (A.B x) x) • x
theorem fiftyTwo_spec {t : k} (ht : t ^ 2 * r₀ = 1 / 6) :
    (∀ x y, (fiftyTwo A h ht).B x y = A.B x y) ∧
      (∀ x y, (fiftyTwo A h ht).mul x y = t • A.mul x y) ∧
      ∀ x, (fiftyTwo A h ht).C x = t * A.C x

theorem fiftyTwo_choices [IsAlgClosed k] (hr : r₀ ≠ 0) : ∃ t : k, t ^ 2 * r₀ = 1 / 6 ∧
    ∀ t', t' ^ 2 * r₀ = 1 / 6 → t' = t ∨ t' = -t

-- assumes [CharZero k]; h : ∀ (x : V), (A.mul x) ((A.mul x) x) = (r₀ * (A.B x) x) • x
theorem fiftyTwo_neg {t : k} (ht : t ^ 2 * r₀ = 1 / 6) (ht' : (-t) ^ 2 * r₀ = 1 / 6) :
    ∃ φ : JordanEquiv k (fiftyTwo A h ht).J (fiftyTwo A h ht').J,
      ∀ z, φ.toLinearEquiv z = ⟨z.re, -z.im⟩

-- assumes [CharZero k]; h : ∀ (x : V), (A.mul x) ((A.mul x) x) = (r₀ * (A.B x) x) • x
theorem fiftyTwo_isAlbert [FiniteDimensional k V] {t : k} (ht : t ^ 2 * r₀ = 1 / 6)
    (hB : A.B.Nondegenerate) (hn : finrank k V = 26)
    (hirr : ∀ U : Submodule k V, (∀ X ∈ A.kerDefect, ∀ u ∈ U, X u ∈ U) → U = ⊥ ∨ U = ⊤) :
    (fiftyTwo A h ht).B.Nondegenerate ∧ IsAlbert k (fiftyTwo A h ht).J
```

## Corollary 11.3 (Projector), the meaning of (41)

The image of a projector `P` on `Λ²V` is closed under the bracket if and only if `(I - P)[P X, P Y] = 0` for all `X`, `Y`. That a projector of rank 52 with an irreducible image constructs an Albert algebra is proved in the library `F4Rigidity`, over an algebraically closed field (`projector`).

```lean
-- Projectors.lean
theorem bracket_closed_iff (P : Module.End k A.so) (hP : P * P = P) :
    (∀ X ∈ LinearMap.range P, ∀ Y ∈ LinearMap.range P, ⁅X, Y⁆ ∈ LinearMap.range P) ↔
      ∀ X Y, (1 - P) ⁅P X, P Y⁆ = 0
```

## Corollary 11.4 (Embedded 273), the dimension

The orthogonal complement of a 273-dimensional subspace of `Λ²V` has dimension 52. That it constructs an Albert algebra, if it is closed under the bracket and irreducible, is proved in the library `F4Rigidity`, over an algebraically closed field (`embedded`).

```lean
-- Projectors.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem finrank_orthogonal_273 (hn : finrank k V = 26) (W : Submodule k A.so)
    (hW : finrank k W = 273) : finrank k (A.pair.orthogonal W) = 52
```

## Corollaries 11.5 and 11.6 (Two-level operator, Curvature), the projectors

If `(K - α)(K - β) = 0` then `(K - β)/(α - β)` is the projector onto the `α`-eigenspace; if `R² = κR` then `κ⁻¹R` is a projector with the image of `R`. That `K` and `R` construct an Albert algebra is proved in the library `F4Rigidity`, over an algebraically closed field (`two_level`, `curvature`).

```lean
-- Projectors.lean
theorem two_level_projector (K : Module.End k W) {α β : k} (hαβ : α ≠ β)
    (hK : (K - α • (1 : Module.End k W)) * (K - β • (1 : Module.End k W)) = 0) :
    ((α - β)⁻¹ • (K - β • (1 : Module.End k W))) * ((α - β)⁻¹ • (K - β • (1 : Module.End k W))) =
      (α - β)⁻¹ • (K - β • (1 : Module.End k W)) ∧
    LinearMap.range ((α - β)⁻¹ • (K - β • (1 : Module.End k W))) = Module.End.eigenspace K α

theorem curvature_projector (R : Module.End k W) {κ : k} (hκ : κ ≠ 0) (hR : R * R = κ • R) :
    (κ⁻¹ • R) * (κ⁻¹ • R) = κ⁻¹ • R ∧
      LinearMap.range (κ⁻¹ • R) = LinearMap.range R
```

## Corollary 11.7 (Defect only), the projector and the last sentence

If `D_c* D_c` has the eigenvalues `0` and `λ`, then `I - λ⁻¹ D_c* D_c` is the projection onto `ker D_c`. For `tC` the scalar 18 becomes `18t²`. That the defect alone constructs an Albert algebra is proved in the library `F4Rigidity`, over an algebraically closed field (`defect_only`).

```lean
-- Projectors.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
theorem defect_projector {l : k} (hl : l ≠ 0) (h : DstarD hB * DstarD hB = l • DstarD hB)
    (hd : finrank k (LinearMap.ker (DstarD hB)) = finrank k A.kerSo) :
    IsOrthProj A (1 - l⁻¹ • DstarD hB) A.kerSo

def MetricAlgebra.scaleMul (A : MetricAlgebra k V) (t : k) : MetricAlgebra k V where
  B := A.B
  mul := t • A.mul
  symm := A.symm
  comm x y := by simp only [LinearMap.smul_apply, A.comm x y]
  assoc_form x y z := by simp only [LinearMap.smul_apply, map_smul, A.assoc_form]

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : A.B.Nondegenerate
noncomputable def MetricAlgebra.DstarDscaled (t : k) : Module.End k A.so :=
  DstarD (E := A.scaleMul t) hB

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem defect_scaled {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate) (hn : finrank k V = 26)
    (t : k) : (∀ x, (E.scaleMul t).C x = t * E.C x) ∧
      DstarDscaled hB t = (18 * t ^ 2) • (1 - projDer E)
```

## Remark 11.1 (When irreducibility is needed), condition (42)

Over `ℝ` with `B` positive definite, `dim (Sym² V*)^𝔥 = 1` implies that `𝔥` acts irreducibly on `V`. The first sentence of the remark is `central_constructor`.

```lean
-- Constructors.lean
def symInvariants (𝔥 : Set (Module.End ℝ V)) : Submodule ℝ (LinearMap.BilinForm ℝ V) where
  carrier := {Q | (∀ x y, Q x y = Q y x) ∧ ∀ A ∈ 𝔥, ∀ x y, Q (A x) y + Q x (A y) = 0}
  add_mem' {Q R} hQ hR := ⟨fun x y => by
      simp only [LinearMap.add_apply]; rw [hQ.1, hR.1],
    fun A hA x y => by
      simp only [LinearMap.add_apply]
      linear_combination hQ.2 A hA x y + hR.2 A hA x y⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => add_zero 0⟩
  smul_mem' a Q hQ := ⟨fun x y => by
      simp only [LinearMap.smul_apply]; rw [hQ.1],
    fun A hA x y => by
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linear_combination a * hQ.2 A hA x y⟩

theorem irreducible_of_symInvariants [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V)
    (𝔥 : Set (Module.End ℝ V)) (hB : B ∈ symInvariants 𝔥) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (h1 : finrank ℝ (symInvariants 𝔥) = 1) (U : Submodule ℝ V)
    (hU : ∀ A ∈ 𝔥, ∀ u ∈ U, A u ∈ U) : U = ⊥ ∨ U = ⊤
```

## Theorem 12.1 (Bare cubic on a 26-space), the cube root and two steps before it

The stabilizer of `C ≠ 0` contains no nonzero scalar, and a nonzero invariant symmetric form `B₀` of an irreducible Lie algebra is nondegenerate. If `x ⋆₀ (x ⋆₀ x) = r₀ B₀(x,x) x` with `r₀ ≠ 0` and `λ³ = 6 r₀`, then `(V, λB₀, λ⁻¹⋆₀)` is an eiconal algebra with the same cubic `C` and the norm (44); it is Albert if the stabilizer of `C` preserves `B₀` and is irreducible; another cube root gives an isomorphic algebra through (45). The identity with `r₀` is a hypothesis here.

```lean
-- Constructors.lean
-- assumes [CharZero k]
theorem smul_one_mem_ker_Dc_iff (hC : A.cTri ≠ 0) (a : k) :
    a • (1 : Module.End k V) ∈ LinearMap.ker A.Dc ↔ a = 0

theorem nondegenerate_of_irreducible {B : LinearMap.BilinForm k V} (hs : ∀ x y, B x y = B y x)
    (h0 : B ≠ 0) (𝔥 : Set (Module.End k V)) (hinv : ∀ X ∈ 𝔥, ∀ x y, B (X x) y + B x (X y) = 0)
    (hirr : ∀ U : Submodule k V, (∀ X ∈ 𝔥, ∀ u ∈ U, X u ∈ U) → U = ⊥ ∨ U = ⊤) :
    B.Nondegenerate

-- assumes [CharZero k]; h : ∀ (x : V), (A.mul x) ((A.mul x) x) = (r₀ * (A.B x) x) • x
def bareCubic (hr : r₀ ≠ 0) {l : k} (hl : l ^ 3 = 6 * r₀) : EiconalAlgebra k V :=
  A.rescaleEiconal l l⁻¹ h (by
    have h6 := six_ne (k := k)
    have h0 : l ≠ 0 := fun h0 => by
      rw [h0, zero_pow three_ne_zero] at hl
      exact mul_ne_zero h6 hr hl.symm
    field_simp
    linear_combination -hl)

-- assumes [CharZero k]
theorem bareCubic_spec (hr : r₀ ≠ 0) {l : k} (hl : l ^ 3 = 6 * r₀) :
    (∀ x y, (bareCubic A h hr hl).B x y = l * A.B x y) ∧
      (∀ x y, (bareCubic A h hr hl).mul x y = l⁻¹ • A.mul x y) ∧
      (∀ x, (bareCubic A h hr hl).C x = A.C x) ∧
      ∀ z : (bareCubic A h hr hl).J, (bareCubic A h hr hl).norm z =
        z.re ^ 3 - z.re / 2 * (l * A.B z.im z.im) + A.C z.im

theorem bareCubic_root [IsAlgClosed k] (r₀ : k) : ∃ l : k, l ^ 3 = 6 * r₀

-- assumes [CharZero k]; h : ∀ (x : V), (A.mul x) ((A.mul x) x) = (r₀ * (A.B x) x) • x
theorem bareCubic_independent (hr : r₀ ≠ 0) {l l' : k} (hl : l ^ 3 = 6 * r₀)
    (hl' : l' ^ 3 = 6 * r₀) : (l' / l) ^ 3 = 1 ∧
      ∃ φ : JordanEquiv k (bareCubic A h hr hl).J (bareCubic A h hr hl').J,
        ∀ z, φ.toLinearEquiv z = ⟨z.re, (l' / l) • z.im⟩

-- assumes [CharZero k]; h : ∀ (x : V), (A.mul x) ((A.mul x) x) = (r₀ * (A.B x) x) • x
theorem bareCubic_isAlbert [FiniteDimensional k V] (hr : r₀ ≠ 0) {l : k} (hl : l ^ 3 = 6 * r₀)
    (hB0 : A.B ≠ 0) (hn : finrank k V = 26)
    (hinv : ∀ X ∈ LinearMap.ker A.Dc, ∀ x y, A.B (X x) y + A.B x (X y) = 0)
    (hirr : ∀ U : Submodule k V,
      (∀ X ∈ LinearMap.ker A.Dc, ∀ u ∈ U, X u ∈ U) → U = ⊥ ∨ U = ⊤) :
    (bareCubic A h hr hl).B.Nondegenerate ∧ IsAlbert k (bareCubic A h hr hl).J
```

## Remark 12.1 (The factor in each direction)

`φ_ν(ae + x) = ae + νx` is an isomorphism from `J(B, ⋆)` to `J(μB, μ⁻¹⋆)`, `μ³ = 1`, if and only if `ν = μ`.

```lean
-- Constructors.lean
def scaleMap (E F : EiconalAlgebra k V) (ν : k) (hν : ν ≠ 0) : E.J ≃ₗ[k] F.J where
  toFun z := ⟨z.re, ν • z.im⟩
  map_add' z w := by ext <;> simp
  map_smul' a z := by
    ext
    · simp
    · simp [smul_comm a ν]
  invFun z := ⟨z.re, ν⁻¹ • z.im⟩
  left_inv z := by ext <;> simp [smul_smul, inv_mul_cancel₀ hν]
  right_inv z := by ext <;> simp [smul_smul, mul_inv_cancel₀ hν]

-- assumes [CharZero k]
def twist (μ : k) (hμ : μ ^ 3 = 1) : EiconalAlgebra k V :=
  E.rescaleEiconal μ μ⁻¹ E.eiconal (by
    have h0 : μ ≠ 0 := fun h0 => by simp [h0] at hμ
    field_simp
    exact hμ.symm)

-- assumes [CharZero k]
theorem direction (hB : E.B.Nondegenerate) [Nontrivial V] (μ : k) (hμ : μ ^ 3 = 1) (ν : k)
    (hν : ν ≠ 0) : (∀ z w : E.J, scaleMap E (twist E μ hμ) ν hν (z * w) =
      scaleMap E (twist E μ hμ) ν hν z * scaleMap E (twist E μ hμ) ν hν w) ↔ ν = μ
```

## Corollary 13.2 (From 78 to 52 dimensions), the count

`78 - 52 = 26 = dim V`, where 78 is the dimension of the infinitesimal stabilizer of the norm, which is `{L_x : x ∈ V} ⊕ Der(J)`.

```lean
-- Constructors.lean
-- assumes [CharZero k]
def normStab : Submodule k (Module.End k E.J) where
  carrier := {X | ∀ z, E.cubicNorm.dnorm z (X z) = 0}
  add_mem' {X Y} hX hY z := by
    have h1 := hX z
    have h2 := hY z
    simp only [CubicData.dnorm, LinearMap.add_apply, map_add] at h1 h2 ⊢
    linear_combination h1 + h2
  zero_mem' z := by simp [CubicData.dnorm]
  smul_mem' a X hX z := by
    have h1 := hX z
    simp only [CubicData.dnorm, LinearMap.smul_apply, map_smul, smul_eq_mul] at h1 ⊢
    linear_combination a * h1

def mulV : V →ₗ[k] Module.End k E.J := LinearMap.mul k E.J ∘ₗ J.ofV E

-- assumes [CharZero k]
theorem normStab_eq [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V) :
    normStab E = LinearMap.range (mulV E) ⊔ (Der k E.J).toSubmodule ∧
      Disjoint (LinearMap.range (mulV E)) (Der k E.J).toSubmodule ∧
      Function.Injective (mulV E)

-- assumes [CharZero k]
theorem finrank_normStab [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h2 : 2 ≤ finrank k V) :
    finrank k (normStab E) = finrank k V + finrank k (Der k E.J)

-- assumes [CharZero k]
theorem basepoint [FiniteDimensional k V] (hB : E.B.Nondegenerate) (hn : finrank k V = 26)
    (ha : IsAlbert k E.J) :
    finrank k (normStab E) = 78 ∧ finrank k (Der k E.J) = 52 ∧
      (∀ X, X ∈ Der k E.J ↔ X ∈ normStab E ∧ X 1 = 0) ∧
      finrank k (normStab E) - finrank k (Der k E.J) = finrank k V
```

## Corollary 13.2, the second sentence (isotopy)

Unbased cubic data on a 27-space recovers the Albert product on it up to isotopy; based cubic data recovers the product itself. An isotope of `J` has the product `x∘(u∘y) + y∘(u∘x) - u∘(x∘y)` for an invertible `u`. Over an algebraically closed field all Albert algebras of dimension 27 are isomorphic.

```lean
-- Isotopy.lean
def isotopeMul {J : Type*} [NonUnitalNonAssocRing J] (u x y : J) : J :=
  x * (u * y) + y * (u * x) - u * (x * y)

def IsJordanInvertible {J : Type*} [NonAssocRing J] (u : J) : Prop :=
  ∃ v, u * v = 1 ∧ (u * u) * v = u

def IsIsotopic (k J J' : Type*) [Field k] [NonAssocRing J] [Module k J] [NonUnitalNonAssocRing J']
    [Module k J'] : Prop :=
  ∃ u : J, IsJordanInvertible u ∧ ∃ g : J ≃ₗ[k] J', ∀ x y, g (isotopeMul u x y) = g x * g y

-- assumes [CharZero k]
theorem isInvertible_iff (hB : E.B.Nondegenerate) (u : E.J) :
    IsJordanInvertible u ↔ E.norm u ≠ 0

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem recovery (hB : E.B.Nondegenerate) (hB' : E'.B.Nondegenerate) (hn : 2 ≤ finrank k V) :
    (Nonempty (JordanEquiv k E.J E'.J) ↔
      ∃ f : E.J ≃ₗ[k] E'.J, (∀ x, E'.norm (f x) = E.norm x) ∧ f 1 = 1) ∧
    (IsIsotopic k E.J E'.J ↔
      ∃ (f : E.J ≃ₗ[k] E'.J) (ν : k), ν ≠ 0 ∧ ∀ x, E'.norm (f x) = ν * E.norm x)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem recovery_albert [FiniteDimensional k V'] (hB : E.B.Nondegenerate)
    (hB' : E'.B.Nondegenerate) (hn : finrank k V = 26) (_ : finrank k V' = 26)
    (_ : IsAlbert k E.J) (_ : IsAlbert k E'.J) :
    (Nonempty (JordanEquiv k E.J E'.J) ↔
      ∃ f : E.J ≃ₗ[k] E'.J, (∀ x, E'.norm (f x) = E.norm x) ∧ f 1 = 1) ∧
    (IsIsotopic k E.J E'.J ↔
      ∃ (f : E.J ≃ₗ[k] E'.J) (ν : k), ν ≠ 0 ∧ ∀ x, E'.norm (f x) = ν * E.norm x)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem albert_unique_of_isAlgClosed [IsAlgClosed k] [FiniteDimensional k V']
    (hB : E.B.Nondegenerate) (hB' : E'.B.Nondegenerate) (hn : finrank k V = 26)
    (hn' : finrank k V' = 26) (h : IsAlbert k E.J) (h' : IsAlbert k E'.J) :
    Nonempty (JordanEquiv k E.J E'.J)
```

## Theorem 13.1 (Bare cubic on a 27-space), (iii) for the norm of an Albert algebra, and one sentence of Step 4 of the proof

Let `N` be the norm of an Albert algebra `J` of dimension 27. Any `e` with `N(e) ≠ 0` picks a unital Albert algebra in the isotopy class of `J`, with identity `e` and norm `N/N(e)`. Over an algebraically closed field the linear bijections that preserve `N` act transitively on each level set `N = c`, `c ≠ 0`. That a cubic form with an irreducible stabilizer of dimension 78 is the norm of an Albert algebra is proved in the library `BareCubic`, over an algebraically closed field (`bare_cubic_27`).

```lean
-- AlbertIsotopes.lean
-- assumes [CharZero k]
theorem finrank_normStab_of_similar (f : E.J ≃ₗ[k] E'.J) {ν : k} (hν : ν ≠ 0)
    (h : ∀ x, E'.norm (f x) = ν * E.norm x) :
    finrank k (normStab E') = finrank k (normStab E)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem isAlbert_of_similar [FiniteDimensional k V'] (hB : E.B.Nondegenerate)
    (hB' : E'.B.Nondegenerate) (hn : finrank k V = 26) (ha : IsAlbert k E.J)
    (f : E.J ≃ₗ[k] E'.J) {ν : k} (hν : ν ≠ 0) (h : ∀ x, E'.norm (f x) = ν * E.norm x) :
    IsAlbert k E'.J

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem basepoint_isAlbert (hB : E.B.Nondegenerate) (hn : finrank k V = 26) (ha : IsAlbert k E.J)
    {e : E.J} (he : E.norm e ≠ 0) :
    ∃ D : CubicNorm k E.J, ((∀ x, D.norm x = E.norm x / E.norm e) ∧ D.e = e) ∧
      (∀ D' : CubicNorm k E.J, (∀ x, D'.norm x = E.norm x / E.norm e) → D'.e = e →
        ∀ x y, D'.prod x y = D.prod x y) ∧
      (D.unitizationEquiv 1 = e ∧ ∀ z w, D.unitizationEquiv (z * w) =
        D.prod (D.unitizationEquiv z) (D.unitizationEquiv w)) ∧
      IsAlbert k D.toEiconal.J ∧ IsIsotopic k E.J D.toEiconal.J

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem exists_isometry [IsAlgClosed k] (hB : E.B.Nondegenerate) (hn : finrank k V = 26)
    (ha : IsAlbert k E.J) {e e' : E.J} (he : E.norm e ≠ 0) (h : E.norm e' = E.norm e) :
    ∃ f : E.J ≃ₗ[k] E.J, (∀ x, E.norm (f x) = E.norm x) ∧ f e = e'
```
