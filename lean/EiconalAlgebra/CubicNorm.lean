/-
"Eiconal Algebras in Dimension Twenty-Six", Definition 2.2 and Theorem 3.1.

A cubic norm structure is given by the full polarization `n(x, y, z)` of the cubic form
`N(x) = n(x, x, x)`, by the polarization `x × y` of the adjoint `x^# = ½ x × x`, and by a base
point `e`. The file proves both halves of Theorem 3.1: the unitization of an eiconal algebra is a
cubic norm structure whose Springer product (1) is the product (4), and the trace-zero space of a
cubic norm structure with nondegenerate bilinear trace is a nondegenerate eiconal algebra. The two
constructions are inverse to each other. That the Springer product is Jordan is a consequence
(`CubicNorm.jordan`), not an input.
-/
import EiconalAlgebra.Unitization

namespace EiconalAlgebra

/-! ### Definition 2.2 -/

/-- The data of a cubic norm structure: a cubic form, a quadratic map and a base point, the first
two given by their polarizations. -/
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

namespace CubicData

variable {k J : Type*} [Field k] [AddCommGroup J] [Module k J] (D : CubicData k J)

/-- The cubic form `N`. -/
def norm (x : J) : k := D.n x x x

/-- `N(x; y)`, the coefficient of `t` in `N(x + t y)`; see `norm_add_smul`. -/
def dnorm (x y : J) : k := 3 * D.n x x y

/-- The adjoint `x^#`. -/
def sharp (x : J) : J := (2 : k)⁻¹ • D.cross x x

/-- The linear trace `Tr(x) = N(e; x)`. -/
def tr : J →ₗ[k] k := (3 : k) • D.n D.e D.e

/-- The polarized quadratic trace `S(x, y) = N(x, y, e)`; `S(x, x) = 2 S(x)`. -/
def S (x y : J) : k := 6 * D.n x y D.e

/-- The bilinear trace `T(x, y) = Tr(x) Tr(y) - S(x, y)`. -/
def T : LinearMap.BilinForm k J :=
  LinearMap.mk₂ k (fun x y => D.tr x * D.tr y - D.S x y)
    (fun _ _ _ => by simp [S]; ring) (fun _ _ _ => by simp [S]; ring)
    (fun _ _ _ => by simp [S]; ring) (fun _ _ _ => by simp [S]; ring)

/-- The Springer product (1): `x∘y = ½ (x×y + Tr(x) y + Tr(y) x - S(x,y) e)`. -/
def prod (x y : J) : J :=
  (2 : k)⁻¹ • (D.cross x y + D.tr x • y + D.tr y • x - D.S x y • D.e)

lemma tr_apply (x : J) : D.tr x = 3 * D.n D.e D.e x := rfl
lemma T_apply (x y : J) : D.T x y = D.tr x * D.tr y - D.S x y := rfl

/-- `N(x + t y) = N(x) + t N(x; y) + t² N(y; x) + t³ N(y)`. -/
theorem norm_add_smul (x y : J) (t : k) :
    D.norm (x + t • y) = D.norm x + t * D.dnorm x y + t ^ 2 * D.dnorm y x + t ^ 3 * D.norm y := by
  have h1 : D.n x y x = D.n x x y := D.n_swap' _ _ _
  have h2 : D.n y x x = D.n x x y := by rw [D.n_swap, h1]
  have h3 : D.n x y y = D.n y y x := by rw [D.n_swap, D.n_swap']
  have h4 : D.n y x y = D.n y y x := D.n_swap' _ _ _
  simp only [norm, dnorm, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h1, h2, h3, h4]
  ring

lemma cross_eq [NeZero (6 : k)] (x y : J) :
    D.cross x y = D.sharp (x + y) - D.sharp x - D.sharp y := by
  have := two_ne (k := k)
  simp only [sharp, map_add, LinearMap.add_apply, D.cross_comm y x]
  match_scalars <;> field_simp <;> ring

end CubicData

/-- Definition 2.2: a cubic norm structure `(J, N, #, e)`. The three identities are
`e × x = Tr(x) e - x`, `N(x; y) = T(x^#, y)` and `(x^#)^# = N(x) x`, with `N(e) = 1`. They are
asked for over `k` only; the paper asks for them in all scalar extensions, which is the same here
because `6 ≠ 0`. -/
structure CubicNorm (k J : Type*) [Field k] [AddCommGroup J] [Module k J] extends
    CubicData k J where
  norm_e : toCubicData.norm e = 1
  e_cross : ∀ x, cross e x = toCubicData.tr x • e - x
  dnorm_eq : ∀ x y, toCubicData.dnorm x y = toCubicData.T (toCubicData.sharp x) y
  sharp_sharp : ∀ x, toCubicData.sharp (toCubicData.sharp x) = toCubicData.norm x • x

/-! ### The unitization is a cubic norm structure -/

section Forward

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (E : EiconalAlgebra k V)

/-- `z × w = (2ab - ⅓ B(x,y)) e + 2 x⋆y - a y - b x`. -/
def cross : E.J →ₗ[k] E.J →ₗ[k] E.J :=
  LinearMap.mk₂ k (fun z w => ⟨2 * z.re * w.re - 3⁻¹ * E.B z.im w.im,
      (2 : k) • E.mul z.im w.im - z.re • w.im - w.re • z.im⟩)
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

@[simp] lemma cross_re (z w : E.J) :
    (E.cross z w).re = 2 * z.re * w.re - 3⁻¹ * E.B z.im w.im := rfl
@[simp] lemma cross_im (z w : E.J) :
    (E.cross z w).im = (2 : k) • E.mul z.im w.im - z.re • w.im - w.re • z.im := rfl

/-- The full polarization of the norm (5), `n(z, w, v) = ⅙ T(z × w, v)`. -/
def normTri : E.J →ₗ[k] E.J →ₗ[k] E.J →ₗ[k] k := (6 : k)⁻¹ • E.cross.compr₂ E.traceForm

lemma normTri_apply (z w v : E.J) :
    E.normTri z w v = 6⁻¹ * (3 * (2 * z.re * w.re - 3⁻¹ * E.B z.im w.im) * v.re +
      (2 * E.B (E.mul z.im w.im) v.im - z.re * E.B w.im v.im - w.re * E.B z.im v.im)) := by
  simp [normTri]

variable [NeZero (6 : k)]

/-- The cubic data of the unitization. -/
def cubicData : CubicData k E.J where
  n := E.normTri
  cross := E.cross
  e := 1
  n_swap z w v := by
    simp only [normTri_apply, E.symm w.im z.im, E.comm w.im z.im]; ring
  n_swap' z w v := by
    have h3 := three_ne (k := k)
    have : E.B (E.mul z.im v.im) w.im = E.B (E.mul z.im w.im) v.im := E.c_swap' _ _ _
    simp only [normTri_apply, E.symm v.im w.im, this]
    field_simp; ring
  cross_comm z w := by
    ext
    · simp [E.symm z.im w.im]; ring
    · simp [E.comm z.im w.im]; module

lemma cubicData_norm (z : E.J) : E.cubicData.norm z = E.norm z := by
  have h2 := two_ne (k := k)
  have h3 := three_ne (k := k)
  have h6 := six_ne (k := k)
  change E.normTri z z z = _
  rw [normTri_apply, norm, MetricAlgebra.C_def]
  field_simp; ring

lemma cubicData_tr (z : E.J) : E.cubicData.tr z = E.tr z := by
  have h6 := six_ne (k := k)
  rw [CubicData.tr_apply]
  change 3 * E.normTri 1 1 z = _
  simp only [normTri_apply, J.one_re, J.one_im, map_zero, LinearMap.zero_apply, tr_apply]
  field_simp; ring

lemma cubicData_S (z w : E.J) : E.cubicData.S z w = 6 * z.re * w.re - E.B z.im w.im := by
  have h3 := three_ne (k := k)
  have h6 := six_ne (k := k)
  change 6 * E.normTri z w 1 = _
  rw [normTri_apply]
  simp; field_simp; ring

lemma cubicData_T (z w : E.J) : E.cubicData.T z w = E.traceForm z w := by
  rw [CubicData.T_apply, cubicData_tr, cubicData_tr, cubicData_S]; simp; ring

lemma cubicData_sharp (z : E.J) : E.cubicData.sharp z = E.sharp z := by
  have h2 := two_ne (k := k)
  have h3 := three_ne (k := k)
  have h6 := six_ne (k := k)
  change (2 : k)⁻¹ • E.cross z z = _
  ext
  · simp [sharp]; field_simp; ring
  · simp only [J.smul_im, cross_im, sharp]; match_scalars <;> field_simp; ring

/-- The adjoint identity `z^## = N(z) z`. -/
theorem sharp_sharp (z : E.J) : E.sharp (E.sharp z) = E.norm z • z := by
  have h2 := two_ne (k := k)
  have h3 := three_ne (k := k)
  have h6 := six_ne (k := k)
  have hc : E.B z.im (E.mul z.im z.im) = 3 * E.C z.im := by
    rw [MetricAlgebra.C_def, E.symm]; field_simp
  have hc' : E.B (E.mul z.im z.im) z.im = 3 * E.C z.im := by rw [E.symm, hc]
  ext
  · simp only [sharp, norm, J.smul_re, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hc, hc', E.form_sq_sq]
    field_simp; ring
  · simp only [sharp, norm, J.smul_im, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, E.sq_mul_sq, E.comm (E.mul z.im z.im) z.im, E.eiconal]
    match_scalars <;> field_simp <;> ring

/-- Theorem 3.1, first half: the unitization of an eiconal algebra is a cubic norm structure.
Its norm, traces and adjoint are the displayed ones (`cubicData_norm`, `cubicData_tr`,
`cubicData_T`, `cubicData_sharp`). -/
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

/-- Theorem 3.1, first half: the Springer product (1) of this structure is the product (4). -/
theorem cubicNorm_prod (z w : E.J) : E.cubicNorm.prod z w = z * w := by
  have h2 := two_ne (k := k)
  have h3 := three_ne (k := k)
  change (2 : k)⁻¹ • (E.cross z w + E.cubicData.tr z • w + E.cubicData.tr w • z -
    E.cubicData.S z w • 1) = _
  rw [cubicData_tr, cubicData_tr, cubicData_S]
  ext
  · simp; field_simp; ring
  · simp only [J.smul_im, J.add_im, J.sub_im, cross_im, J.mul_im, tr_apply, J.one_im]
    match_scalars <;> field_simp <;> ring

end Forward

/-! ### The trace-zero space of a cubic norm structure -/

namespace CubicNorm

variable {k J : Type*} [Field k] [AddCommGroup J] [Module k J] (D : CubicNorm k J)
  [NeZero (6 : k)]

omit [NeZero (6 : k)] in
lemma tr_e : D.tr D.e = 3 := by
  have := D.norm_e
  rw [CubicData.tr_apply, show D.n D.e D.e D.e = 1 from this, mul_one]

omit [NeZero (6 : k)] in
lemma S_comm (x y : J) : D.S x y = D.S y x := by rw [CubicData.S, D.n_swap, CubicData.S]

omit [NeZero (6 : k)] in
lemma T_symm (x y : J) : D.T x y = D.T y x := by
  rw [CubicData.T_apply, CubicData.T_apply, D.S_comm, mul_comm]

omit [NeZero (6 : k)] in
lemma S_e (x : J) : D.S x D.e = 2 * D.tr x := by
  rw [CubicData.S, CubicData.tr_apply, D.n_swap', D.n_swap, D.n_swap' D.e, D.n_swap' D.e]; ring

omit [NeZero (6 : k)] in
/-- `T(x, e) = Tr(x)`. -/
lemma T_e (x : J) : D.T x D.e = D.tr x := by rw [CubicData.T_apply, D.tr_e, D.S_e]; ring

/-- The polarized form of `N(x; y) = T(x^#, y)`. -/
lemma T_cross (x y z : J) : D.T (D.cross x y) z = 6 * D.n x y z := by
  have h2 := two_ne (k := k)
  have h1 := D.dnorm_eq (x + y) z
  have h3 := D.dnorm_eq x z
  have h4 := D.dnorm_eq y z
  simp only [CubicData.dnorm, CubicData.sharp, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, D.n_swap y x, D.cross_comm y x] at h1 h3 h4
  have h5 : 2 * (2⁻¹ * D.T (D.cross x y) z) = D.T (D.cross x y) z := by field_simp
  rw [← h5]
  linear_combination h3 + h4 - h1

/-- `T(x∘y, z)` is symmetric in the three variables. -/
lemma T_prod (x y z : J) : D.T (D.prod x y) z = 2⁻¹ * (6 * D.n x y z + D.tr x * D.T y z +
    D.tr y * D.T x z + D.tr z * D.T x y - D.tr x * D.tr y * D.tr z) := by
  have h : D.T D.e z = D.tr z := by rw [D.T_symm, D.T_e]
  have h' : D.S x y = D.tr x * D.tr y - D.T x y := by rw [CubicData.T_apply]; ring
  simp only [CubicData.prod, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, T_cross, h, h']
  ring

/-- The bilinear trace is associative for the Springer product. -/
theorem T_assoc (x y z : J) : D.T (D.prod x y) z = D.T x (D.prod y z) := by
  rw [D.T_symm x, D.T_prod, D.T_prod, D.n_swap' y z x, D.n_swap y x z, D.T_symm z x, D.T_symm y x]
  ring

omit [NeZero (6 : k)] in
lemma prod_comm (x y : J) : D.prod x y = D.prod y x := by
  simp only [CubicData.prod, D.cross_comm x y, D.S_comm x y]; module

/-- `e` is the identity of the Springer product. -/
lemma prod_e (x : J) : D.prod x D.e = x := by
  have h2 := two_ne (k := k)
  simp only [CubicData.prod, D.S_e, D.tr_e, D.cross_comm x, D.e_cross]
  match_scalars <;> field_simp <;> ring

/-- `Tr(x∘y) = T(x, y)`. -/
lemma tr_prod (x y : J) : D.tr (D.prod x y) = D.T x y := by
  rw [← D.T_e, D.T_assoc, D.prod_e]

omit [NeZero (6 : k)] in
lemma prod_add_left (x x' y : J) : D.prod (x + x') y = D.prod x y + D.prod x' y := by
  simp only [CubicData.prod, CubicData.S, map_add, LinearMap.add_apply]; module

omit [NeZero (6 : k)] in
lemma prod_smul_left (a : k) (x y : J) : D.prod (a • x) y = a • D.prod x y := by
  simp only [CubicData.prod, CubicData.S, map_smul, LinearMap.smul_apply, smul_eq_mul]; module

omit [NeZero (6 : k)] in
lemma prod_sub_left (x x' y : J) : D.prod (x - x') y = D.prod x y - D.prod x' y := by
  rw [sub_eq_add_neg, ← neg_one_smul k x', D.prod_add_left, D.prod_smul_left]; module

/-- `S(x) = ½ S(x, x) = Tr(x^#)`. -/
lemma tr_sharp (x : J) : D.tr (D.sharp x) = 2⁻¹ * D.S x x := by
  have h2 := two_ne (k := k)
  rw [← D.T_e, ← D.dnorm_eq, CubicData.dnorm, CubicData.S]; field_simp; ring

/-- `x^# × x` from the linearization of `x^## = N(x) x` at `x` in the direction `e`. -/
lemma cross_sharp (x : J) : D.cross x (D.sharp x) =
    (D.tr x * (2⁻¹ * D.S x x) - D.norm x) • D.e - D.tr x • D.sharp x -
      (2⁻¹ * D.S x x) • x := by
  have h2 := two_ne (k := k)
  have h3 := three_ne (k := k)
  have h6 := six_ne (k := k)
  have hs : ∀ t : k, D.sharp (x + t • D.e) =
      D.sharp x + t • (D.tr x • D.e - x) + t ^ 2 • D.e := by
    intro t
    simp only [CubicData.sharp, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      D.cross_comm x D.e, D.e_cross, D.tr_e]
    match_scalars <;> field_simp <;> ring
  have hd : D.dnorm x D.e = 2⁻¹ * D.S x x := by
    rw [CubicData.dnorm, CubicData.S]; field_simp; ring
  have hn : D.dnorm D.e x = D.tr x := rfl
  have key : ∀ t : k, D.sharp (D.sharp x + t • (D.tr x • D.e - x) + t ^ 2 • D.e) =
      (D.norm x + t * (2⁻¹ * D.S x x) + t ^ 2 * D.tr x + t ^ 3) • (x + t • D.e) := by
    intro t
    rw [← hs, D.sharp_sharp, D.norm_add_smul, hd, hn, D.norm_e, mul_one]
  have k1 := key 1
  have k2 := key (-1)
  have k3 := key 2
  have k4 := key (-2)
  have ht := D.tr_sharp x
  generalize D.sharp x = u at *
  generalize 2⁻¹ * D.S x x = s at *
  simp only [CubicData.sharp, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, D.cross_comm u D.e, D.cross_comm u x,
    D.cross_comm x D.e, D.e_cross, D.tr_e, ht] at k1 k2 k3 k4
  have : (12 : k) • D.cross x u = (12 : k) • ((D.tr x * s - D.norm x) • D.e -
      D.tr x • u - s • x) := by
    linear_combination (norm := skip) (-8 : k) • (k1 - k2) + (k3 - k4)
    match_scalars <;> field_simp <;> ring
  have h12 : (12 : k) ≠ 0 := by
    rw [show (12 : k) = 2 * 6 by norm_num]; exact mul_ne_zero h2 h6
  exact smul_right_injective J h12 this

/-- `x∘x^# = N(x) e`. -/
theorem prod_sharp (x : J) : D.prod x (D.sharp x) = D.norm x • D.e := by
  have h2 := two_ne (k := k)
  have h1 : D.S x (D.sharp x) = D.tr x * (2⁻¹ * D.S x x) - 3 * D.norm x := by
    have h3 := D.dnorm_eq x x
    rw [D.T_symm, CubicData.T_apply, D.tr_sharp] at h3
    rw [show D.dnorm x x = 3 * D.norm x from rfl] at h3
    linear_combination h3
  rw [CubicData.prod, D.cross_sharp, h1, D.tr_sharp]
  match_scalars <;> field_simp <;> ring

/-- `x∘x = x^# + Tr(x) x - S(x) e`. -/
lemma prod_self (x : J) :
    D.prod x x = D.sharp x + D.tr x • x - (2⁻¹ * D.S x x) • D.e := by
  have h2 := two_ne (k := k)
  rw [CubicData.prod, CubicData.sharp]
  match_scalars <;> field_simp
  ring

/-- The Cayley-Hamilton identity of a cubic norm structure,
`x³ - Tr(x) x² + S(x) x - N(x) e = 0`. -/
theorem cayley_hamilton (x : J) : D.prod x (D.prod x x) - D.tr x • D.prod x x +
    (2⁻¹ * D.S x x) • x - D.norm x • D.e = 0 := by
  have h : D.prod x (D.prod x x) =
      D.norm x • D.e + D.tr x • D.prod x x - (2⁻¹ * D.S x x) • x := by
    conv_lhs => rw [D.prod_self, D.prod_comm]
    rw [sub_eq_add_neg, ← neg_smul, D.prod_add_left, D.prod_add_left, D.prod_smul_left,
      D.prod_smul_left, D.prod_comm _ x, D.prod_comm D.e, D.prod_e, D.prod_sharp]
    module
  rw [h]; module

/-- The trace-zero space. -/
abbrev V₀ : Submodule k J := LinearMap.ker D.tr

/-- The product (8) on the trace-zero space: `x ⋆ y = x∘y - ⅓ T(x,y) e`. -/
def starMul : D.V₀ →ₗ[k] D.V₀ →ₗ[k] D.V₀ :=
  LinearMap.mk₂ k (fun x y => ⟨D.prod x y - (3⁻¹ * D.T x y) • D.e, by
      have := three_ne (k := k)
      rw [LinearMap.mem_ker, map_sub, map_smul, D.tr_prod, D.tr_e, smul_eq_mul]
      field_simp; ring⟩)
    (fun x x' y => by
      ext; simp only [Submodule.coe_add, D.prod_add_left, map_add, LinearMap.add_apply]; module)
    (fun a x y => by
      ext; simp only [Submodule.coe_smul, D.prod_smul_left, map_smul, LinearMap.smul_apply,
        smul_eq_mul]; module)
    (fun x y y' => by
      ext; simp only [Submodule.coe_add, D.prod_comm (x : J), D.prod_add_left, map_add]; module)
    (fun a x y => by
      ext; simp only [Submodule.coe_smul, D.prod_comm (x : J), D.prod_smul_left, map_smul,
        smul_eq_mul]; module)

lemma starMul_coe (x y : D.V₀) :
    (D.starMul x y : J) = D.prod x y - (3⁻¹ * D.T x y) • D.e := rfl

omit [NeZero (6 : k)] in
lemma T_e_coe (x : D.V₀) : D.T D.e (x : J) = 0 := by rw [D.T_symm, D.T_e]; exact x.2

/-- Theorem 3.1, second half: the trace-zero space of a cubic norm structure, with `B = T` and the
product (8), is an eiconal algebra. -/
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

lemma toEiconal_B (x y : D.V₀) : D.toEiconal.B x y = D.T (x : J) y := rfl

lemma toEiconal_mul (x y : D.V₀) :
    (D.toEiconal.mul x y : J) = D.prod x y - (3⁻¹ * D.toEiconal.B x y) • D.e := rfl

lemma e_smul_add (x : J) : D.tr (x - (3⁻¹ * D.tr x) • D.e) = 0 := by
  have h3 := three_ne (k := k)
  rw [map_sub, map_smul, D.tr_e, smul_eq_mul]; field_simp; ring

/-- Theorem 3.1, second half: if `T` is nondegenerate, so is the eiconal algebra. -/
theorem toEiconal_nondegenerate (hT : D.T.Nondegenerate) : D.toEiconal.B.Nondegenerate := by
  have key : ∀ x : D.V₀, (∀ y, D.toEiconal.B x y = 0) → x = 0 := by
    intro x hx
    ext
    refine hT.1 _ fun y => ?_
    have h1 := hx ⟨y - (3⁻¹ * D.tr y) • D.e, D.e_smul_add y⟩
    rw [toEiconal_B] at h1
    simp only [map_sub, map_smul] at h1
    rw [D.T_symm x D.e, D.T_e_coe, smul_zero, sub_zero] at h1
    exact h1
  exact ⟨key, fun y hy => key y fun x => by rw [D.toEiconal.symm]; exact hy x⟩

/-- Theorem 3.1, the constructions are inverse: `ae + x ↦ a e + x` from the unitization of the
trace-zero space back to `J`. -/
def unitizationEquiv : D.toEiconal.J ≃ₗ[k] J where
  toFun z := z.re • D.e + z.im
  map_add' z w := by simp; module
  map_smul' a z := by simp; module
  invFun x := ⟨3⁻¹ * D.tr x, ⟨x - (3⁻¹ * D.tr x) • D.e, D.e_smul_add x⟩⟩
  left_inv z := by
    have h3 := three_ne (k := k)
    have h : D.tr (z.im : J) = 0 := z.im.2
    ext
    · simp only [map_add, map_smul, D.tr_e, h, smul_eq_mul]; field_simp; ring
    · simp only [map_add, map_smul, D.tr_e, h, smul_eq_mul]; match_scalars <;> field_simp; ring
  right_inv x := by simp

lemma unitizationEquiv_apply (z : D.toEiconal.J) :
    D.unitizationEquiv z = z.re • D.e + (z.im : J) := rfl

theorem unitizationEquiv_one : D.unitizationEquiv 1 = D.e := by simp [unitizationEquiv_apply]

/-- The map `unitizationEquiv` carries the product (4) to the Springer product (1). -/
theorem unitizationEquiv_mul (z w : D.toEiconal.J) :
    D.unitizationEquiv (z * w) = D.prod (D.unitizationEquiv z) (D.unitizationEquiv w) := by
  simp only [unitizationEquiv_apply, EiconalAlgebra.J.mul_re, EiconalAlgebra.J.mul_im,
    Submodule.coe_add, Submodule.coe_smul, toEiconal_mul, D.prod_add_left, D.prod_smul_left,
    D.prod_comm _ (_ + _), D.prod_comm D.e,
    D.prod_e]
  rw [D.prod_comm (w.im : J)]
  module

/-- The map `unitizationEquiv` carries the norm (5) to `N`. -/
theorem unitizationEquiv_norm (z : D.toEiconal.J) :
    D.norm (D.unitizationEquiv z) = D.toEiconal.norm z := by
  have h2 := two_ne (k := k)
  have h3 := three_ne (k := k)
  have h : D.tr (z.im : J) = 0 := z.im.2
  have h1 : D.toEiconal.B z.im z.im = - D.S (z.im : J) z.im := by
    rw [toEiconal_B, CubicData.T_apply, h]; ring
  have h4 : D.toEiconal.C z.im = D.norm (z.im : J) := by
    rw [MetricAlgebra.C_def, toEiconal_B, toEiconal_mul, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, D.T_e_coe, D.prod_self, h, map_sub, map_add, map_smul, map_smul,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      D.T_e_coe, ← D.dnorm_eq, CubicData.dnorm, CubicData.norm]
    simp; field_simp
  rw [unitizationEquiv_apply, add_comm, D.norm_add_smul, D.norm_e, norm, h1, h4]
  have h5 : D.dnorm D.e (z.im : J) = 0 := h
  have h6 : D.dnorm (z.im : J) D.e = 2⁻¹ * D.S (z.im : J) z.im := by
    rw [CubicData.dnorm, CubicData.S]; field_simp; ring
  rw [h5, h6]; field_simp; ring

/-- The map `unitizationEquiv` carries the adjoint (7) to `#`. -/
theorem unitizationEquiv_sharp (z : D.toEiconal.J) :
    D.unitizationEquiv (D.toEiconal.sharp z) = D.sharp (D.unitizationEquiv z) := by
  have h2 := two_ne (k := k)
  have h3 := three_ne (k := k)
  have h6 := six_ne (k := k)
  have h : D.tr (z.im : J) = 0 := z.im.2
  have h1 : D.toEiconal.B z.im z.im = - D.S (z.im : J) z.im := by
    rw [toEiconal_B, CubicData.T_apply, h]; ring
  simp only [unitizationEquiv_apply, sharp, CubicData.sharp, Submodule.coe_sub,
    Submodule.coe_smul, toEiconal_mul, h1, D.prod_self, h, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, D.cross_comm (z.im : J) D.e, D.e_cross, D.tr_e]
  match_scalars <;> field_simp <;> ring

/-- Springer's theorem for nondegenerate `T`: the product (1) satisfies the Jordan identity
`(x∘y)∘x² = x∘(y∘x²)`. -/
theorem jordan (x y : J) :
    D.prod (D.prod x y) (D.prod x x) = D.prod x (D.prod y (D.prod x x)) := by
  obtain ⟨z, rfl⟩ := D.unitizationEquiv.surjective x
  obtain ⟨w, rfl⟩ := D.unitizationEquiv.surjective y
  simp only [← unitizationEquiv_mul]
  rw [IsCommJordan.lmul_comm_rmul_rmul]

end CubicNorm

/-- Theorem 3.1, the constructions are inverse in the other order: `V` is the trace-zero space of
its unitization. -/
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

theorem traceZeroEquiv_form {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (E : EiconalAlgebra k V) [NeZero (6 : k)] (x y : V) :
    E.cubicNorm.toEiconal.B (E.traceZeroEquiv x) (E.traceZeroEquiv y) = E.B x y := by
  rw [CubicNorm.toEiconal_B]
  refine (E.cubicData_T _ _).trans ?_
  change E.traceForm (J.ofV E x) (J.ofV E y) = _
  simp

theorem traceZeroEquiv_mul {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (E : EiconalAlgebra k V) [NeZero (6 : k)] (x y : V) :
    E.traceZeroEquiv (E.mul x y) =
      E.cubicNorm.toEiconal.mul (E.traceZeroEquiv x) (E.traceZeroEquiv y) := by
  apply Subtype.ext
  rw [CubicNorm.toEiconal_mul, traceZeroEquiv_form, cubicNorm_prod]
  change J.ofV E (E.mul x y) = J.ofV E x * J.ofV E y - (3⁻¹ * E.B x y) • (1 : E.J)
  rw [J.ofV_mul]; module

/-- Theorem 3.1 (Unitization), first half. For a nondegenerate eiconal algebra over a field with
`6 ≠ 0`, the product (4) on `J = ke ⊕ V` is commutative with identity `e` and satisfies the Jordan
identity; it is the Springer product (1) of the cubic norm structure `E.cubicNorm`, whose norm,
bilinear trace and adjoint are (5), (6) and (7), and the bilinear trace is nondegenerate. -/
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
      E.cubicNorm.T.Nondegenerate := by
  refine ⟨fun _ _ _ _ => rfl, one_mul, mul_comm, IsCommJordan.lmul_comm_rmul_rmul, rfl,
    E.cubicNorm_prod, fun a x => E.cubicData_norm _, fun a b x y => E.cubicData_T _ _,
    fun a x => E.cubicData_sharp _, ?_⟩
  have hT : E.cubicNorm.T = E.traceForm := by ext z w; exact E.cubicData_T z w
  rw [hT]
  exact E.traceForm_nondegenerate hB

/-- Theorem 3.1 (Unitization), second half. For a cubic norm structure `D` on `J` with nondegenerate
bilinear trace `T`, the space `V = ker Tr` with `B = T|_V` and the product (8) is a nondegenerate
eiconal algebra, and its unitization is `J`: the map `ae + x ↦ a e + x` is an isomorphism that
carries the identity, the product (4), the norm (5) and the adjoint (7) to those of `J`. That the
constructions are inverse in the other order is `traceZeroEquiv`, with `traceZeroEquiv_form` and
`traceZeroEquiv_mul`. -/
theorem trace_zero_space {k J : Type*} [Field k] [AddCommGroup J] [Module k J] [NeZero (6 : k)]
    (D : CubicNorm k J) (hT : D.T.Nondegenerate) :
    D.toEiconal.B.Nondegenerate ∧ (∀ x y : D.V₀, D.toEiconal.B x y = D.T (x : J) y) ∧
      (∀ x y : D.V₀, (D.toEiconal.mul x y : J) = D.prod x y - (3⁻¹ * D.toEiconal.B x y) • D.e) ∧
      ∃ φ : D.toEiconal.J ≃ₗ[k] J, (∀ z, φ z = z.re • D.e + (z.im : J)) ∧ φ 1 = D.e ∧
        (∀ z w, φ (z * w) = D.prod (φ z) (φ w)) ∧ (∀ z, D.norm (φ z) = D.toEiconal.norm z) ∧
        ∀ z, φ (D.toEiconal.sharp z) = D.sharp (φ z) :=
  ⟨D.toEiconal_nondegenerate hT, fun _ _ => rfl, fun x y => D.toEiconal_mul x y,
    D.unitizationEquiv, D.unitizationEquiv_apply, D.unitizationEquiv_one, D.unitizationEquiv_mul,
    D.unitizationEquiv_norm, D.unitizationEquiv_sharp⟩

end EiconalAlgebra
