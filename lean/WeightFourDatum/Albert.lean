/-
"The Weight-Four Datum", Section 2.1: the Albert algebra `H₃(𝕆)`, its trace form
`T(x, y) = tr(x ∘ y)`, and the cubic identity
`x ∘ (x ∘ x) = tr(x) x ∘ x - ½ (tr(x)² - T(x, x)) x + N(x) 1`.

An element is given by its diagonal `d₀, d₁, d₂` and by the entries `o₀, o₁, o₂` in the places
`(1,2)`, `(2,0)`, `(0,1)`, rows and columns being counted from 0. `toMatrix_mul` says that the
product defined here is `½ (XY + YX)` for hermitian octonion matrices, and `range_toMatrix` that
all hermitian matrices occur. The Jordan product is written `x * y`.
-/
import WeightFourDatum.Octonions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace WeightFourDatum

/-! ### Indices modulo three -/

section Fin3

variable (i : Fin 3)

@[simp] lemma add_one_one : i + 1 + 1 = i + 2 := by revert i; decide
@[simp] lemma add_one_two : i + 1 + 2 = i := by revert i; decide
@[simp] lemma add_two_one : i + 2 + 1 = i := by revert i; decide
@[simp] lemma add_two_two : i + 2 + 2 = i + 1 := by revert i; decide

lemma sum_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    ∑ j, f j = f i + f (i + 1) + f (i + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    abel
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    abel

end Fin3

noncomputable section

/-! ### The algebra -/

/-- The Albert algebra `H₃(𝕆)`: the diagonal, and the entries in the places `(1,2)`, `(2,0)`,
`(0,1)` of a hermitian `3 × 3` octonion matrix. -/
def Albert : Type := (Fin 3 → ℝ) × (Fin 3 → Oct)

namespace Albert

instance : AddCommGroup Albert := inferInstanceAs (AddCommGroup ((Fin 3 → ℝ) × (Fin 3 → Oct)))
instance : Module ℝ Albert := inferInstanceAs (Module ℝ ((Fin 3 → ℝ) × (Fin 3 → Oct)))
instance : FiniteDimensional ℝ Albert :=
  inferInstanceAs (FiniteDimensional ℝ ((Fin 3 → ℝ) × (Fin 3 → Oct)))

/-- The element with given diagonal and given off-diagonal entries. -/
def mk (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : Albert := (d, o)

/-- The diagonal entries. -/
def d (x : Albert) : Fin 3 → ℝ := x.1

/-- The off-diagonal entries: `o i` stands in the place `(i + 1, i + 2)`, indices modulo 3. -/
def o (x : Albert) : Fin 3 → Oct := x.2

@[simp] lemma mk_d (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : (mk d o).d = d := rfl
@[simp] lemma mk_o (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : (mk d o).o = o := rfl

@[ext] lemma ext {x y : Albert} (h1 : ∀ i, x.d i = y.d i) (h2 : ∀ i, x.o i = y.o i) : x = y :=
  Prod.ext (funext h1) (funext h2)

@[simp] lemma add_d (x y : Albert) (i : Fin 3) : (x + y).d i = x.d i + y.d i := rfl
@[simp] lemma add_o (x y : Albert) (i : Fin 3) : (x + y).o i = x.o i + y.o i := rfl
@[simp] lemma sub_d (x y : Albert) (i : Fin 3) : (x - y).d i = x.d i - y.d i := rfl
@[simp] lemma sub_o (x y : Albert) (i : Fin 3) : (x - y).o i = x.o i - y.o i := rfl
@[simp] lemma neg_d (x : Albert) (i : Fin 3) : (-x).d i = -x.d i := rfl
@[simp] lemma neg_o (x : Albert) (i : Fin 3) : (-x).o i = -x.o i := rfl
@[simp] lemma smul_d (r : ℝ) (x : Albert) (i : Fin 3) : (r • x).d i = r * x.d i := rfl
@[simp] lemma smul_o (r : ℝ) (x : Albert) (i : Fin 3) : (r • x).o i = r • x.o i := rfl
@[simp] lemma zero_d (i : Fin 3) : (0 : Albert).d i = 0 := rfl
@[simp] lemma zero_o (i : Fin 3) : (0 : Albert).o i = 0 := rfl

/-- The Jordan product `x ∘ y = ½ (xy + yx)`; see `toMatrix_mul`. -/
instance : Mul Albert := ⟨fun x y => mk
  (fun i => x.d i * y.d i + inner ℝ (x.o (i + 1)) (y.o (i + 1)) +
    inner ℝ (x.o (i + 2)) (y.o (i + 2)))
  (fun i => (2⁻¹ : ℝ) • ((x.d (i + 1) + x.d (i + 2)) • y.o i + (y.d (i + 1) + y.d (i + 2)) • x.o i +
    star (x.o (i + 1) * y.o (i + 2) + y.o (i + 1) * x.o (i + 2))))⟩

/-- The unit matrix. -/
instance : One Albert := ⟨mk (fun _ => 1) (fun _ => 0)⟩

lemma mul_d (x y : Albert) (i : Fin 3) : (x * y).d i = x.d i * y.d i +
    inner ℝ (x.o (i + 1)) (y.o (i + 1)) + inner ℝ (x.o (i + 2)) (y.o (i + 2)) := rfl

lemma mul_o (x y : Albert) (i : Fin 3) : (x * y).o i =
    (2⁻¹ : ℝ) • ((x.d (i + 1) + x.d (i + 2)) • y.o i + (y.d (i + 1) + y.d (i + 2)) • x.o i +
      star (x.o (i + 1) * y.o (i + 2) + y.o (i + 1) * x.o (i + 2))) := rfl

@[simp] lemma one_d (i : Fin 3) : (1 : Albert).d i = 1 := rfl
@[simp] lemma one_o (i : Fin 3) : (1 : Albert).o i = 0 := rfl

private lemma mul_comm' (x y : Albert) : x * y = y * x := by
  ext1 i
  · simp only [mul_d, real_inner_comm, mul_comm]
  · simp only [mul_o]
    rw [add_comm (x.o (i + 1) * _), add_comm ((x.d (i + 1) + x.d (i + 2)) • y.o i)]

private lemma add_mul' (x y z : Albert) : (x + y) * z = x * z + y * z := by
  ext1 i
  · simp only [mul_d, add_d, add_o, inner_add_left]; ring
  · simp only [mul_o, add_d, add_o, add_mul, mul_add, star_add]; module

private lemma smul_mul' (r : ℝ) (x y : Albert) : (r • x) * y = r • (x * y) := by
  ext1 i
  · simp only [mul_d, smul_d, smul_o, real_inner_smul_left]; ring
  · simp only [mul_o, smul_d, smul_o, smul_mul_assoc, mul_smul_comm, star_add, star_smul,
      star_trivial]; module

instance : NonAssocCommRing Albert :=
  { (inferInstance : AddCommGroup Albert), (inferInstance : Mul Albert),
    (inferInstance : One Albert) with
    left_distrib := fun x y z => by rw [mul_comm', add_mul', mul_comm' y, mul_comm' z]
    right_distrib := add_mul'
    zero_mul := fun x => by
      have := smul_mul' 0 0 x
      rwa [zero_smul, zero_smul] at this
    mul_zero := fun x => by
      have := smul_mul' 0 0 x
      rwa [zero_smul, zero_smul, mul_comm'] at this
    one_mul := fun x => by
      ext1 i
      · simp [mul_d]
      · simp only [mul_o, one_d, one_o, zero_mul, mul_zero, smul_zero, add_zero, star_zero]; module
    mul_one := fun x => by
      ext1 i
      · simp [mul_d]
      · simp only [mul_o, one_d, one_o, zero_mul, mul_zero, smul_zero, add_zero, star_zero]; module
    mul_comm := mul_comm' }

instance : IsScalarTower ℝ Albert Albert := ⟨smul_mul'⟩

instance : SMulCommClass ℝ Albert Albert := ⟨fun r x y => by
  change r • (x * y) = x * (r • y)
  rw [mul_comm x (r • y), smul_mul', mul_comm x y]⟩

/-! ### Trace and trace form -/

/-- The trace of a hermitian matrix. -/
def tr : Albert →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x.d i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum]

lemma tr_apply (x : Albert) : tr x = ∑ i, x.d i := rfl

lemma tr_one : tr 1 = 3 := by simp [tr_apply]

/-- The trace form `T(x, y) = tr(x ∘ y)`, in coordinates. -/
def ip (x y : Albert) : ℝ := ∑ i, (x.d i * y.d i + 2 * inner ℝ (x.o i) (y.o i))

/-- The trace form as an inner product. -/
@[instance_reducible] def core : InnerProductSpace.Core ℝ Albert where
  inner := ip
  conj_inner_symm x y := by
    change ip y x = ip x y
    simp only [ip, real_inner_comm, mul_comm (y.d _)]
  re_inner_nonneg x := by
    change 0 ≤ ip x x
    exact Finset.sum_nonneg fun i _ => add_nonneg (mul_self_nonneg _)
      (mul_nonneg zero_le_two real_inner_self_nonneg)
  add_left x y z := by
    change ip (x + y) z = ip x z + ip y z
    simp only [ip, ← Finset.sum_add_distrib, add_d, add_o, inner_add_left]
    exact Finset.sum_congr rfl fun i _ => by ring
  smul_left x y r := by
    change ip (r • x) y = r * ip x y
    simp only [ip, Finset.mul_sum, smul_d, smul_o, real_inner_smul_left]
    exact Finset.sum_congr rfl fun i _ => by ring
  definite x h := by
    change ip x x = 0 at h
    have h0 : ∀ i ∈ Finset.univ, 0 ≤ x.d i * x.d i + 2 * inner ℝ (x.o i) (x.o i) :=
      fun i _ => add_nonneg (mul_self_nonneg _) (mul_nonneg zero_le_two real_inner_self_nonneg)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h
    ext1 i
    · have := h1 i (Finset.mem_univ i)
      have h2 : 0 ≤ inner ℝ (x.o i) (x.o i) := real_inner_self_nonneg
      exact mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _))
    · have := h1 i (Finset.mem_univ i)
      have h2 := mul_self_nonneg (x.d i)
      exact inner_self_eq_zero.1 (le_antisymm (by linarith) (real_inner_self_nonneg (x := x.o i)))

instance : NormedAddCommGroup Albert :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ Albert _ _ _ core
instance : InnerProductSpace ℝ Albert := InnerProductSpace.ofCore core.toCore

lemma inner_def (x y : Albert) :
    (inner ℝ x y : ℝ) = ∑ i, (x.d i * y.d i + 2 * inner ℝ (x.o i) (y.o i)) := rfl

end Albert

/-- The inner product is the trace form `T(x, y) = tr(x ∘ y)`. -/
theorem Albert.inner_eq_tr (x y : Albert) : (inner ℝ x y : ℝ) = tr (x * y) := by
  simp only [inner_def, tr_apply, mul_d, Fin.sum_univ_three]
  simp only [Fin.isValue, zero_add, show (1 + 1 : Fin 3) = 2 from rfl,
    show (1 + 2 : Fin 3) = 0 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl]
  ring

namespace Albert

lemma inner_one (x : Albert) : (inner ℝ 1 x : ℝ) = tr x := by rw [inner_eq_tr, one_mul]

end Albert

/-- The trace form is associative: `T(x ∘ y, z) = T(y, x ∘ z)`. -/
theorem Albert.inner_mul (x y z : Albert) : (inner ℝ (x * y) z : ℝ) = inner ℝ y (x * z) := by
  have h : ∀ i, (inner ℝ (star (x.o (i + 1) * y.o (i + 2))) (z.o i) : ℝ) =
      inner ℝ (star (z.o i * x.o (i + 1))) (y.o (i + 2)) := fun i => by
    rw [Oct.inner_cyc, real_inner_comm, Oct.inner_cyc, real_inner_comm]
  have h' : ∀ i, (inner ℝ (star (y.o (i + 1) * x.o (i + 2))) (z.o i) : ℝ) =
      inner ℝ (star (x.o (i + 2) * z.o i)) (y.o (i + 1)) := fun i => by
    rw [Oct.inner_cyc, real_inner_comm]
  simp only [inner_def, mul_d, mul_o, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, star_add, h, h', Fin.sum_univ_three, RCLike.conj_to_real]
  simp only [Fin.isValue, zero_add, show (1 + 1 : Fin 3) = 2 from rfl,
    show (1 + 2 : Fin 3) = 0 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl, real_inner_comm (x.o _) (y.o _),
    real_inner_comm (star (_ * _)) (y.o _)]
  ring

namespace Albert

/-! ### The cubic identity -/

/-- The cubic norm, `N(x) = ⅓ T(x, x ∘ x) - ½ tr(x) T(x, x) + ⅙ tr(x)³`. -/
def norm3 (x : Albert) : ℝ :=
  3⁻¹ * inner ℝ x (x * x) - 2⁻¹ * tr x * inner ℝ x x + 6⁻¹ * tr x ^ 3

end Albert

/-- The cubic norm is the determinant `d₀d₁d₂ - ∑ dᵢ|oᵢ|² + 2 Re(o₀o₁o₂)`. -/
theorem Albert.norm3_eq (x : Albert) : norm3 x = x.d 0 * x.d 1 * x.d 2 -
    ∑ i, x.d i * inner ℝ (x.o i) (x.o i) + 2 * inner ℝ (star (x.o 0 * x.o 1)) (x.o 2) := by
  have h1 : (inner ℝ (star (x.o 1 * x.o 2)) (x.o 0) : ℝ) =
      inner ℝ (star (x.o 0 * x.o 1)) (x.o 2) := by rw [real_inner_comm, ← Oct.inner_cyc]
  have h2 : (inner ℝ (star (x.o 2 * x.o 0)) (x.o 1) : ℝ) =
      inner ℝ (star (x.o 0 * x.o 1)) (x.o 2) := by
    rw [← h1, real_inner_comm, ← Oct.inner_cyc]
  simp only [norm3, inner_def, mul_d, mul_o, tr_apply, inner_smul_right,
    inner_add_right, star_add, Fin.sum_univ_three]
  simp only [Fin.isValue, zero_add, show (1 + 1 : Fin 3) = 2 from rfl,
    show (1 + 2 : Fin 3) = 0 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl, real_inner_comm (star (_ * _)) (x.o _), h1, h2]
  ring

/-- `x ∘ (x ∘ x) = tr(x) x ∘ x - ½ (tr(x)² - T(x, x)) x + N(x) 1`. -/
theorem Albert.cubic (x : Albert) : x * (x * x) = tr x • (x * x) -
    (2⁻¹ * (tr x ^ 2 - inner ℝ x x)) • x + norm3 x • (1 : Albert) := by
  have hc : ∀ i, (inner ℝ (x.o (i + 1)) (star (x.o (i + 2) * x.o i)) : ℝ) =
      inner ℝ (star (x.o i * x.o (i + 1))) (x.o (i + 2)) := fun i => by
    rw [real_inner_comm, Oct.inner_cyc, real_inner_comm]
  have hc' : ∀ i, (inner ℝ (x.o (i + 2)) (star (x.o i * x.o (i + 1))) : ℝ) =
      inner ℝ (star (x.o i * x.o (i + 1))) (x.o (i + 2)) := fun i => real_inner_comm _ _
  have hN : ∀ i, norm3 x = x.d i * x.d (i + 1) * x.d (i + 2) -
      (x.d i * inner ℝ (x.o i) (x.o i) + x.d (i + 1) * inner ℝ (x.o (i + 1)) (x.o (i + 1)) +
        x.d (i + 2) * inner ℝ (x.o (i + 2)) (x.o (i + 2))) +
      2 * inner ℝ (star (x.o i * x.o (i + 1))) (x.o (i + 2)) := fun i => by
    rw [norm3_eq, sum_three i]
    fin_cases i
    · rfl
    · simp only [Fin.isValue, Fin.mk_one, show (1 + 1 : Fin 3) = 2 from rfl,
        show (1 + 2 : Fin 3) = 0 from rfl]
      rw [Oct.inner_cyc, real_inner_comm (star _)]; ring
    · simp only [Fin.isValue, Fin.reduceFinMk, show (2 + 1 : Fin 3) = 0 from rfl,
        show (2 + 2 : Fin 3) = 1 from rfl]
      rw [Oct.inner_cyc (x.o 2), real_inner_comm (star _)]; ring
  ext1 i
  · simp only [mul_d, mul_o, add_d, sub_d, smul_d, one_d, tr_apply, inner_def, hN i, sum_three i,
      inner_smul_right, inner_add_right, star_add, add_one_one, add_one_two, add_two_one,
      add_two_two, hc, hc']
    ring
  · have h1 : star (x.o (i + 1) * star (x.o i * x.o (i + 1))) =
        (inner ℝ (x.o (i + 1)) (x.o (i + 1)) : ℝ) • x.o i := by
      rw [star_mul, star_star, Oct.mul_mul_star]
    have h2 : star (star (x.o (i + 2) * x.o i) * x.o (i + 2)) =
        (inner ℝ (x.o (i + 2)) (x.o (i + 2)) : ℝ) • x.o i := by
      rw [star_mul, star_star, Oct.star_mul_mul]
    simp only [mul_d, mul_o, add_o, sub_o, smul_o, one_o, tr_apply, inner_def, sum_three i,
      add_one_one, add_one_two, add_two_one, add_two_two, mul_smul_comm, smul_mul_assoc, mul_add,
      add_mul, star_add, StarModule.star_smul, star_trivial, h1, h2, smul_zero, add_zero]
    module

end

end WeightFourDatum
