/-
"Rotation Maps and Copying", Section 2 and the start of Section 3: head vectors split into chunks,
the determinant, the 3-form `φ` on `ℝ⁷` and the Hadamard form.

The file also proves the facts about `φ` that the later files use: `φ` is `⟨x × y, z⟩` for a cross
product on `ℝ⁷`, with the two identities of the octonion cross product. `octMul_norm` shows that
the product built from it on `ℝ ⊕ ℝ⁷` multiplies lengths, so it is the octonion product.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Star

namespace RotationsNotOrientation

open Matrix

/-! ### Trilinear forms -/

/-- Trilinear forms on a real vector space `V`. -/
abbrev Tri (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ

/-- A function that is linear in each of its three arguments, as a trilinear form. -/
def Tri.of {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → V → V → ℝ)
    (a₁ : ∀ x x' y z, f (x + x') y z = f x y z + f x' y z)
    (s₁ : ∀ (r : ℝ) x y z, f (r • x) y z = r * f x y z)
    (a₂ : ∀ x y y' z, f x (y + y') z = f x y z + f x y' z)
    (s₂ : ∀ (r : ℝ) x y z, f x (r • y) z = r * f x y z)
    (a₃ : ∀ x y z z', f x y (z + z') = f x y z + f x y z')
    (s₃ : ∀ (r : ℝ) x y z, f x y (r • z) = r * f x y z) : Tri V where
  toFun x := LinearMap.mk₂ ℝ (f x) (a₂ x) (fun r y z => s₂ r x y z) (a₃ x) fun r y z => s₃ r x y z
  map_add' x x' := by ext y z; simp [a₁]
  map_smul' r x := by ext y z; simp [s₁]

@[simp] lemma Tri.of_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → V → V → ℝ)
    (a₁ s₁ a₂ s₂ a₃ s₃) (x y z : V) : Tri.of f a₁ s₁ a₂ s₂ a₃ s₃ x y z = f x y z := rfl

/-! ### The three forms -/

/-- `det(x, y, z)` on one chunk of three coordinates. -/
def det3 (x y z : Fin 3 → ℝ) : ℝ := (Matrix.of ![x, y, z]).det

/-- `φ = ∑_{r ∈ ℤ₇} e^{r, r+1, r+3}` on one chunk of seven coordinates. Addition in `Fin 7` is
addition modulo `7`, and `e^{i,j,k}(x, y, z)` is the determinant of the coordinates `i, j, k`. -/
def phi (x y z : Fin 7 → ℝ) : ℝ :=
  ∑ r : Fin 7, !![x r, x (r + 1), x (r + 3); y r, y (r + 1), y (r + 3);
    z r, z (r + 1), z (r + 3)].det

/-- The Hadamard form `∑_m x_m y_m z_m`. -/
def had {ι : Type*} [Fintype ι] (x y z : ι → ℝ) : ℝ := ∑ i, x i * y i * z i

lemma det3_eq (x y z : Fin 3 → ℝ) : det3 x y z =
    x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 + x 1 * y 2 * z 0 +
      x 2 * y 0 * z 1 - x 2 * y 1 * z 0 := by
  simp [det3, Matrix.det_fin_three]

lemma phi_eq (x y z : Fin 7 → ℝ) : phi x y z =
    (x 0 * y 1 * z 3 - x 0 * y 3 * z 1 - x 1 * y 0 * z 3 + x 1 * y 3 * z 0 +
      x 3 * y 0 * z 1 - x 3 * y 1 * z 0) +
    (x 1 * y 2 * z 4 - x 1 * y 4 * z 2 - x 2 * y 1 * z 4 + x 2 * y 4 * z 1 +
      x 4 * y 1 * z 2 - x 4 * y 2 * z 1) +
    (x 2 * y 3 * z 5 - x 2 * y 5 * z 3 - x 3 * y 2 * z 5 + x 3 * y 5 * z 2 +
      x 5 * y 2 * z 3 - x 5 * y 3 * z 2) +
    (x 3 * y 4 * z 6 - x 3 * y 6 * z 4 - x 4 * y 3 * z 6 + x 4 * y 6 * z 3 +
      x 6 * y 3 * z 4 - x 6 * y 4 * z 3) +
    (x 4 * y 5 * z 0 - x 4 * y 0 * z 5 - x 5 * y 4 * z 0 + x 5 * y 0 * z 4 +
      x 0 * y 4 * z 5 - x 0 * y 5 * z 4) +
    (x 5 * y 6 * z 1 - x 5 * y 1 * z 6 - x 6 * y 5 * z 1 + x 6 * y 1 * z 5 +
      x 1 * y 5 * z 6 - x 1 * y 6 * z 5) +
    (x 6 * y 0 * z 2 - x 6 * y 2 * z 0 - x 0 * y 6 * z 2 + x 0 * y 2 * z 6 +
      x 2 * y 6 * z 0 - x 2 * y 0 * z 6) := by
  simp [phi, Fin.sum_univ_seven, Matrix.det_fin_three]
  ring

/-- `det` as a trilinear form on `ℝ³`. -/
def det3T : Tri (Fin 3 → ℝ) :=
  Tri.of det3 (by intros; simp [det3_eq]; ring) (by intros; simp [det3_eq]; ring)
    (by intros; simp [det3_eq]; ring) (by intros; simp [det3_eq]; ring)
    (by intros; simp [det3_eq]; ring) (by intros; simp [det3_eq]; ring)

/-- `φ` as a trilinear form on `ℝ⁷`. -/
def phiT : Tri (Fin 7 → ℝ) :=
  Tri.of phi (by intros; simp [phi_eq]; ring) (by intros; simp [phi_eq]; ring)
    (by intros; simp [phi_eq]; ring) (by intros; simp [phi_eq]; ring)
    (by intros; simp [phi_eq]; ring) (by intros; simp [phi_eq]; ring)

/-- The Hadamard form of width `d` as a trilinear form. -/
def hadForm (d : ℕ) : Tri (Fin d → ℝ) :=
  Tri.of had (by intros; simp [had, add_mul, Finset.sum_add_distrib])
    (by intros; simp [had, Finset.mul_sum, mul_assoc])
    (by intros; simp [had, mul_add, add_mul, Finset.sum_add_distrib])
    (by intros; simp only [had, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    (by intros; simp [had, mul_add, Finset.sum_add_distrib])
    (by intros; simp only [had, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring)

@[simp] lemma det3T_apply (x y z) : det3T x y z = det3 x y z := rfl
@[simp] lemma phiT_apply (x y z) : phiT x y z = phi x y z := rfl
@[simp] lemma hadForm_apply {d : ℕ} (x y z : Fin d → ℝ) : hadForm d x y z = had x y z := rfl

/-! ### Chunks -/

/-- `V = V_1 ⊕ ... ⊕ V_m` with every chunk `V_c = ℝⁿ`; the head width is `m n`. -/
abbrev Chunked (m n : ℕ) := Fin m → Fin n → ℝ

/-- The head form of a form on one chunk: the sum over the chunks. -/
def chunkSum {n : ℕ} (T₀ : Tri (Fin n → ℝ)) (m : ℕ) : Tri (Chunked m n) :=
  Tri.of (fun x y z => ∑ c, T₀ (x c) (y c) (z c))
    (by intros; simp [Finset.sum_add_distrib]) (by intros; simp [Finset.mul_sum])
    (by intros; simp [Finset.sum_add_distrib]) (by intros; simp [Finset.mul_sum])
    (by intros; simp [Finset.sum_add_distrib]) (by intros; simp [Finset.mul_sum])

@[simp] lemma chunkSum_apply {n : ℕ} (T₀ : Tri (Fin n → ℝ)) {m : ℕ} (x y z : Chunked m n) :
    chunkSum T₀ m x y z = ∑ c, T₀ (x c) (y c) (z c) := rfl

/-- The determinant head form `∑_c det_c`, of width `3 m`. -/
abbrev detForm (m : ℕ) : Tri (Chunked m 3) := chunkSum det3T m

/-- The head form `∑_c φ_c`, of width `7 m`. -/
abbrev phiForm (m : ℕ) : Tri (Chunked m 7) := chunkSum phiT m

/-- The vector with `u` in chunk `a` and zeros in the other chunks. -/
def single {m n : ℕ} (a : Fin m) (u : Fin n → ℝ) : Chunked m n := Pi.single a u

lemma single_same {m n : ℕ} (a : Fin m) (u : Fin n → ℝ) : single a u a = u := by
  simp [single]

lemma single_ne {m n : ℕ} {a b : Fin m} (h : b ≠ a) (u : Fin n → ℝ) : single a u b = 0 := by
  simp [single, h]

lemma sum_single {m n : ℕ} (x : Chunked m n) : ∑ a, single a (x a) = x :=
  Finset.univ_sum_single x

/-- The linear map `u ↦ single a u`. -/
def singleL {m : ℕ} (n : ℕ) (a : Fin m) : (Fin n → ℝ) →ₗ[ℝ] Chunked m n :=
  LinearMap.single ℝ (fun _ => Fin n → ℝ) a

@[simp] lemma singleL_apply {m n : ℕ} (a : Fin m) (u : Fin n → ℝ) : singleL n a u = single a u :=
  rfl

/-! ### Symmetry of the forms (Section 2) -/

/-- All forms of the paper are cyclic: `T(x, y, z) = T(y, z, x)`. The determinant. -/
lemma detForm_cyclic {m : ℕ} (x y z : Chunked m 3) : detForm m x y z = detForm m y z x := by
  simp only [chunkSum_apply, det3T_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [det3_eq, det3_eq]; ring

/-- `φ` is cyclic. -/
lemma phiForm_cyclic {m : ℕ} (x y z : Chunked m 7) : phiForm m x y z = phiForm m y z x := by
  simp only [chunkSum_apply, phiT_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [phi_eq, phi_eq]; ring

/-- The Hadamard form does not change under any permutation of its arguments. -/
lemma had_symm {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    had x y z = had y x z ∧ had x y z = had x z y :=
  ⟨Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring⟩

/-- The trace form `tr(XYZ)` is cyclic. -/
lemma trace_cyclic (X Y Z : Matrix (Fin 2) (Fin 2) ℝ) : (X * Y * Z).trace = (Y * Z * X).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- The determinant is alternating. -/
lemma det3_alternating (x y : Fin 3 → ℝ) : det3 x x y = 0 ∧ det3 x y y = 0 ∧ det3 x y x = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [det3_eq] <;> ring

/-- `φ` is alternating. -/
lemma phi_alternating (x y : Fin 7 → ℝ) : phi x x y = 0 ∧ phi x y y = 0 ∧ phi x y x = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [phi_eq] <;> ring

/-- If `det(y, x, z) = 0` for all `z` and `x ≠ 0`, then `y` is a multiple of `x`. -/
lemma parallel_of_det3 {x y : Fin 3 → ℝ} (hx : x ≠ 0) (h : ∀ z, det3 y x z = 0) :
    ∃ r : ℝ, y = r • x := by
  have h0 := h (Pi.single 0 1)
  have h1 := h (Pi.single 1 1)
  have h2 := h (Pi.single 2 1)
  simp [det3_eq] at h0 h1 h2
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  simp only [Pi.zero_apply] at hi
  refine ⟨y i / x i, ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-! ### The cross product on `ℝ⁷` -/

/-- The cross product on `ℝ⁷` with `φ(x, y, z) = ⟨x × y, z⟩`. -/
def cross7 (x y : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![x 1 * y 3 - x 3 * y 1 + x 4 * y 5 - x 5 * y 4 + x 2 * y 6 - x 6 * y 2,
    x 3 * y 0 - x 0 * y 3 + x 2 * y 4 - x 4 * y 2 + x 5 * y 6 - x 6 * y 5,
    x 4 * y 1 - x 1 * y 4 + x 3 * y 5 - x 5 * y 3 + x 6 * y 0 - x 0 * y 6,
    x 0 * y 1 - x 1 * y 0 + x 5 * y 2 - x 2 * y 5 + x 4 * y 6 - x 6 * y 4,
    x 1 * y 2 - x 2 * y 1 + x 6 * y 3 - x 3 * y 6 + x 5 * y 0 - x 0 * y 5,
    x 2 * y 3 - x 3 * y 2 + x 0 * y 4 - x 4 * y 0 + x 6 * y 1 - x 1 * y 6,
    x 3 * y 4 - x 4 * y 3 + x 1 * y 5 - x 5 * y 1 + x 0 * y 2 - x 2 * y 0]

/-- `φ(x, y, z) = ⟨x × y, z⟩`, as in Section 2. -/
theorem phi_eq_cross7 (x y z : Fin 7 → ℝ) : phi x y z = cross7 x y ⬝ᵥ z := by
  rw [phi_eq]; simp [cross7, dotProduct, Fin.sum_univ_seven]; ring

/-- `|x × y|² = |x|² |y|² - ⟨x, y⟩²`. -/
lemma cross7_dot_self (x y : Fin 7 → ℝ) :
    cross7 x y ⬝ᵥ cross7 x y = (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2 := by
  simp [cross7, dotProduct, Fin.sum_univ_seven]; ring

/-- `x × (x × y) = -|x|² y + ⟨x, y⟩ x`. -/
lemma cross7_cross7 (x y : Fin 7 → ℝ) :
    cross7 x (cross7 x y) = (x ⬝ᵥ y) • x - (x ⬝ᵥ x) • y := by
  ext i; fin_cases i <;> simp [cross7, dotProduct, Fin.sum_univ_seven] <;> ring

@[simp] lemma cross7_zero_left (y : Fin 7 → ℝ) : cross7 0 y = 0 := by
  ext i; fin_cases i <;> simp [cross7]

@[simp] lemma cross7_zero_right (x : Fin 7 → ℝ) : cross7 x 0 = 0 := by
  ext i; fin_cases i <;> simp [cross7]

/-- If `φ(y, x, z) = 0` for all `z` and `x ≠ 0`, then `y` is a multiple of `x`. -/
lemma parallel_of_phi {x y : Fin 7 → ℝ} (hx : x ≠ 0) (h : ∀ z, phi y x z = 0) :
    ∃ r : ℝ, y = r • x := by
  have h1 : cross7 x y = 0 := by
    refine dotProduct_self_eq_zero.1 ?_
    have := h (cross7 x y)
    rw [phi_eq] at this
    rw [← phi_eq_cross7, phi_eq]
    linarith
  have h2 := cross7_cross7 x y
  rw [h1, cross7_zero_right, eq_comm, sub_eq_zero] at h2
  have h3 : x ⬝ᵥ x ≠ 0 := by rwa [Ne, dotProduct_self_eq_zero]
  refine ⟨(x ⬝ᵥ y) / (x ⬝ᵥ x), ?_⟩
  rw [div_eq_inv_mul, mul_smul, h2, smul_smul, inv_mul_cancel₀ h3, one_smul]

/-- The product `(a, x)(b, y) = (a b - ⟨x, y⟩, a y + b x + x × y)` on `ℝ ⊕ ℝ⁷`. -/
def octMul (p q : ℝ × (Fin 7 → ℝ)) : ℝ × (Fin 7 → ℝ) :=
  (p.1 * q.1 - p.2 ⬝ᵥ q.2, p.1 • q.2 + q.1 • p.2 + cross7 p.2 q.2)

/-- The squared length on `ℝ ⊕ ℝ⁷`. -/
def octNorm (p : ℝ × (Fin 7 → ℝ)) : ℝ := p.1 ^ 2 + p.2 ⬝ᵥ p.2

/-- The product `octMul` has the unit `(1, 0)` and multiplies lengths, `|p q| = |p| |q|`. So it is
the octonion product, and `×` is the octonion cross product of Section 2: for imaginary `x`, `y`
it is the imaginary part of `x y`. -/
theorem octMul_norm (p q : ℝ × (Fin 7 → ℝ)) :
    octNorm (octMul p q) = octNorm p * octNorm q ∧ octMul (1, 0) p = p ∧ octMul p (1, 0) = p ∧
      (octMul (0, p.2) (0, q.2)).2 = cross7 p.2 q.2 := by
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := cross7_dot_self x y
    have h2 : cross7 x y ⬝ᵥ x = 0 := by rw [← phi_eq_cross7, (phi_alternating x y).2.2]
    have h3 : cross7 x y ⬝ᵥ y = 0 := by rw [← phi_eq_cross7, (phi_alternating x y).2.1]
    simp only [octNorm, octMul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm x (cross7 x y), dotProduct_comm y (cross7 x y),
      dotProduct_comm y x, h1, h2, h3]
    ring
  · simp [octMul]
  · simp [octMul]
  · simp [octMul]

/-! ### The groups acting on the chunks -/

/-- `G₂`, as the paper uses it: the stabilizer of `φ` in `GL(7, ℝ)`. -/
def G2 : Subgroup (GL (Fin 7) ℝ) where
  carrier := {g | ∀ x y z, phi (g.1 *ᵥ x) (g.1 *ᵥ y) (g.1 *ᵥ z) = phi x y z}
  mul_mem' {g h} hg hh x y z := by
    simp only [Set.mem_ofPred_eq] at hg hh
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec, hg, hh]
  one_mem' x y z := by simp
  inv_mem' {g} hg x y z := by
    simp only [Set.mem_ofPred_eq] at hg
    have h (v : Fin 7 → ℝ) : g.1 *ᵥ (g⁻¹.1 *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← hg, h, h, h]

lemma mem_G2 {g : GL (Fin 7) ℝ} :
    g ∈ G2 ↔ ∀ x y z, phi (g.1 *ᵥ x) (g.1 *ᵥ y) (g.1 *ᵥ z) = phi x y z := Iff.rfl

/-- `φ(x, ·, ·) = 0` only for `x = 0`. -/
lemma eq_zero_of_phi {x : Fin 7 → ℝ} (h : ∀ y z, phi x y z = 0) : x = 0 := by
  have h0 := h (Pi.single 1 1) (Pi.single 3 1)
  have h1 := h (Pi.single 3 1) (Pi.single 0 1)
  have h2 := h (Pi.single 3 1) (Pi.single 5 1)
  have h3 := h (Pi.single 0 1) (Pi.single 1 1)
  have h4 := h (Pi.single 1 1) (Pi.single 2 1)
  have h5 := h (Pi.single 2 1) (Pi.single 3 1)
  have h6 := h (Pi.single 0 1) (Pi.single 2 1)
  simp [phi_eq] at h0 h1 h2 h3 h4 h5 h6
  ext i; fin_cases i <;> simpa

/-- A matrix that preserves `φ` is invertible, so it is an element of `G₂`. -/
lemma exists_G2 {M : Matrix (Fin 7) (Fin 7) ℝ}
    (h : ∀ x y z, phi (M *ᵥ x) (M *ᵥ y) (M *ᵥ z) = phi x y z) : ∃ g ∈ G2, g.1 = M := by
  have h1 : Function.Injective M.mulVec := by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro x hx
    rw [Matrix.mulVecLin_apply] at hx
    exact eq_zero_of_phi fun y z => by rw [← h, hx]; simp [phi_eq]
  obtain ⟨g, rfl⟩ := Matrix.mulVec_injective_iff_isUnit.1 h1
  exact ⟨g, h, rfl⟩

/-- Matrices `g_c` acting chunkwise. -/
def act {m n : ℕ} (g : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Chunked m n) : Chunked m n :=
  fun c => g c *ᵥ x c

@[simp] lemma act_apply {m n : ℕ} (g : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Chunked m n)
    (c : Fin m) : act g x c = g c *ᵥ x c := rfl

/-- `det(Ax, Ay, Az) = det A · det(x, y, z)`. -/
lemma det3_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (x y z : Fin 3 → ℝ) :
    det3 (A *ᵥ x) (A *ᵥ y) (A *ᵥ z) = A.det * det3 x y z := by
  simp only [det3_eq, Matrix.det_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

end RotationsNotOrientation
