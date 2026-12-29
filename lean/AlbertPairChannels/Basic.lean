/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", Section
2.1: the Albert algebra `J = H₃(𝕆)` with the product `x ∘ y = (xy + yx) / 2`.

The matrices of octonions and their Jordan product are those of `RotationSeparation`. Here `J` is
a type with the Jordan product as multiplication, so `x * y` stands for `x ∘ y`. An element is
given by its diagonal `dg x = (a₁, a₂, a₃)` and by its three entries `en x 0 = a`, `en x 1 = b`,
`en x 2 = c`, placed as in Definition 2.1.
-/
import RotationSeparation.Constructions
import RotationSeparation.Stabilizer
import RotationSeparation.FixedPoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Jordan.Basic

namespace AlbertPairChannels

open RotationSeparation Finset

/-- The Albert algebra: the hermitian `3 × 3` matrices of octonions. -/
def J : Type := H3 .O

noncomputable instance : AddCommGroup J := inferInstanceAs (AddCommGroup (H3 .O))
noncomputable instance : Module ℝ J := inferInstanceAs (Module ℝ (H3 .O))

namespace J

/-- The matrix of an element of `J`. -/
def mat (x : J) : Matrix (Fin 3) (Fin 3) Oct := Subtype.val (p := fun y => y ∈ H3 .O) x

/-- The matrix with the diagonal `d` and the entries `o 0 = a`, `o 1 = b`, `o 2 = c` at the places
`(2,3)`, `(3,1)`, `(1,2)`. -/
noncomputable def mk (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : J := lO d o

/-- The diagonal. -/
def dg (x : J) : Fin 3 → ℝ := RotationSeparation.dg x.mat

/-- The entry opposite to `k`. -/
def en (x : J) (k : Fin 3) : Oct := RotationSeparation.en x k

lemma mat_mk (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : (mk d o).mat =
    !![ofR (d 0), o 2, star (o 1); star (o 2), ofR (d 1), o 0; o 1, star (o 0), ofR (d 2)] := rfl

@[simp] lemma dg_mk (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : (mk d o).dg = d := dg_lO d o
@[simp] lemma en_mk (d : Fin 3 → ℝ) (o : Fin 3 → Oct) (k : Fin 3) : (mk d o).en k = o k :=
  en_lO d o k
lemma mk_eta (x : J) : mk x.dg x.en = x := lO_eq x

lemma ext {x y : J} (h1 : ∀ k, x.dg k = y.dg k) (h2 : ∀ k, x.en k = y.en k) : x = y :=
  ext_lO (funext h1) h2

@[simp] lemma dg_add (x y : J) (i : Fin 3) : (x + y).dg i = x.dg i + y.dg i :=
  RotationSeparation.dg_add _ _ i
@[simp] lemma dg_smul (r : ℝ) (x : J) (i : Fin 3) : (r • x).dg i = r * x.dg i :=
  RotationSeparation.dg_smul _ _ i
@[simp] lemma en_add (x y : J) (k : Fin 3) : (x + y).en k = x.en k + y.en k := rfl
@[simp] lemma en_smul (r : ℝ) (x : J) (k : Fin 3) : (r • x).en k = r • x.en k := rfl

/-- The diagonal as a linear map. -/
noncomputable def dgL (i : Fin 3) : J →ₗ[ℝ] ℝ where
  toFun x := x.dg i
  map_add' x y := dg_add x y i
  map_smul' r x := dg_smul r x i

/-- The entry as a linear map. -/
noncomputable def enL (k : Fin 3) : J →ₗ[ℝ] Oct where
  toFun x := x.en k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma dgL_apply (i : Fin 3) (x : J) : dgL i x = x.dg i := rfl
@[simp] lemma enL_apply (k : Fin 3) (x : J) : enL k x = x.en k := rfl
@[simp] lemma dg_zero (i : Fin 3) : (0 : J).dg i = 0 := (dgL i).map_zero
@[simp] lemma en_zero (k : Fin 3) : (0 : J).en k = 0 := (enL k).map_zero
@[simp] lemma dg_neg (x : J) (i : Fin 3) : (-x).dg i = -x.dg i := (dgL i).map_neg x
@[simp] lemma en_neg (x : J) (k : Fin 3) : (-x).en k = -x.en k := (enL k).map_neg x
@[simp] lemma dg_sub (x y : J) (i : Fin 3) : (x - y).dg i = x.dg i - y.dg i := (dgL i).map_sub x y
@[simp] lemma en_sub (x y : J) (k : Fin 3) : (x - y).en k = x.en k - y.en k := (enL k).map_sub x y

/-! ### The Jordan product -/

/-- The product of `J` is the Jordan product `x ∘ y = (xy + yx) / 2`. -/
noncomputable instance : Mul J := ⟨fun x y => Jm x y⟩

/-- `x ∘ y = (xy + yx) / 2` in terms of matrices. -/
theorem mat_mul (x y : J) : (x * y).mat = (1 / 2 : ℝ) • (x.mat * y.mat + y.mat * x.mat) := rfl

end J

open J

lemma inn_add_left (a b c : Oct) : inn (a + b) c = inn a c + inn b c := by
  rw [inn_comm, inn_add_right, inn_comm a, inn_comm b]

namespace J

lemma dg_mul (x y : J) (k : Fin 3) : (x * y).dg k =
    x.dg k * y.dg k + inn (x.en (k + 1)) (y.en (k + 1)) + inn (x.en (k + 2)) (y.en (k + 2)) := by
  have h : ∀ z : J, (z * z).dg k =
      z.dg k ^ 2 + inn (z.en (k + 1)) (z.en (k + 1)) + inn (z.en (k + 2)) (z.en (k + 2)) :=
    fun z => by
      have := congrFun (congrArg dg (Jm_self_lO z.dg z.en)) k
      rw [inn_self, inn_self]
      refine Eq.trans ?_ (this.trans ?_)
      · exact congrArg (fun w : J => (w * w).dg k) (mk_eta z).symm
      · exact congrFun (dg_mk _ _) k
  have h2 : x * y = (1 / 2 : ℝ) • ((x + y) * (x + y) + (-1 : ℝ) • (x * x) + (-1 : ℝ) • (y * y)) :=
    Jm_polar x y
  rw [h2, dg_smul, dg_add, dg_add, dg_smul, dg_smul, h, h, h]
  simp only [dg_add, en_add, inn_add_left, inn_add_right]
  rw [inn_comm (y.en (k + 1)) (x.en (k + 1)), inn_comm (y.en (k + 2)) (x.en (k + 2))]
  ring

lemma en_mul (x y : J) (k : Fin 3) : (x * y).en k = (1 / 2 : ℝ) •
    ((x.dg (k + 1) + x.dg (k + 2)) • y.en k + (y.dg (k + 1) + y.dg (k + 2)) • x.en k +
      star (x.en (k + 1) * y.en (k + 2)) + star (y.en (k + 1) * x.en (k + 2))) := by
  have h : ∀ z : J, (z * z).en k =
      (z.dg (k + 1) + z.dg (k + 2)) • z.en k + star (z.en (k + 1) * z.en (k + 2)) :=
    fun z => by
      refine Eq.trans (congrArg (fun w : J => (w * w).en k) (mk_eta z).symm) ?_
      exact (congrArg (fun w : J => w.en k) (Jm_self_lO z.dg z.en)).trans (en_mk _ _ k)
  have h2 : x * y = (1 / 2 : ℝ) • ((x + y) * (x + y) + (-1 : ℝ) • (x * x) + (-1 : ℝ) • (y * y)) :=
    Jm_polar x y
  rw [h2, en_smul, en_add, en_add, en_smul, en_smul, h, h, h]
  simp only [dg_add, en_add, mul_add, add_mul, star_add]
  congr 1
  module

lemma mul_comm' (x y : J) : x * y = y * x := Jm_comm x y

/-- The unit `e`. -/
noncomputable instance : One J := ⟨mk (fun _ => 1) 0⟩

@[simp] lemma dg_one (i : Fin 3) : (1 : J).dg i = 1 := congrFun (dg_mk _ _) i
@[simp] lemma en_one (k : Fin 3) : (1 : J).en k = 0 := en_mk _ _ k

end J

lemma inn_zero_left (a : Oct) : inn 0 a = 0 := by
  have := inn_smul_left 0 0 a; simpa using this

lemma inn_zero_right (a : Oct) : inn a 0 = 0 := by rw [inn_comm, inn_zero_left]

noncomputable instance : NonAssocCommRing J where
  mul := (· * ·)
  one := 1
  left_distrib x y z := by
    refine J.ext (fun k => ?_) fun k => ?_
    · simp only [dg_mul, J.dg_add, J.en_add, inn_add_right]; ring
    · simp only [en_mul, J.dg_add, J.en_add, mul_add, add_mul, star_add]; module
  right_distrib x y z := by
    refine J.ext (fun k => ?_) fun k => ?_
    · simp only [dg_mul, J.dg_add, J.en_add, inn_add_left]; ring
    · simp only [en_mul, J.dg_add, J.en_add, mul_add, add_mul, star_add]; module
  zero_mul x := by
    refine J.ext (fun k => ?_) fun k => ?_
    · simp only [dg_mul, J.dg_zero, J.en_zero, inn_zero_left]; ring
    · simp only [en_mul, J.dg_zero, J.en_zero, zero_mul, mul_zero, star_zero, smul_zero]; module
  mul_zero x := by
    refine J.ext (fun k => ?_) fun k => ?_
    · simp only [dg_mul, J.dg_zero, J.en_zero, inn_zero_right]; ring
    · simp only [en_mul, J.dg_zero, J.en_zero, zero_mul, mul_zero, star_zero, smul_zero]; module
  one_mul x := by
    refine J.ext (fun k => ?_) fun k => ?_
    · simp only [dg_mul, J.dg_one, J.en_one, inn_zero_left]; ring
    · simp only [en_mul, J.dg_one, J.en_one, zero_mul, mul_zero, star_zero, smul_zero]; module
  mul_one x := by
    refine J.ext (fun k => ?_) fun k => ?_
    · simp only [dg_mul, J.dg_one, J.en_one, inn_zero_right]; ring
    · simp only [en_mul, J.dg_one, J.en_one, zero_mul, mul_zero, star_zero, smul_zero]; module
  mul_comm := J.mul_comm'

instance : IsScalarTower ℝ J J where
  smul_assoc r x y := by
    change (r • x) * y = r • (x * y)
    refine J.ext (fun k => ?_) fun k => ?_
    · simp only [dg_mul, J.dg_smul, J.en_smul, inn_smul_left]; ring
    · simp only [en_mul, J.dg_smul, J.en_smul, smul_mul_oct, mul_smul_oct, oct_star_smul]; module

instance : SMulCommClass ℝ J J where
  smul_comm r x y := by
    change r • (x * y) = x * (r • y)
    rw [mul_comm x (r • y), smul_mul_assoc, mul_comm y x]

end AlbertPairChannels
