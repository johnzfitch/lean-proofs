/-
"Beyond the Communication Map", Table 3: the carriers `Herm(d, ℂ)` and `Herm(d, ℍ)`.

The Hermitian `d × d` matrices over a real algebra `A` with a positive involution, in which every
selfadjoint element is a real number, form a simple Euclidean Jordan algebra with
`x ∘ y = ½(xy + yx)` and the trace `∑ re x_ii`. The matrices `E_ii` are a Jordan frame, and `J_ij`
is isomorphic to `A`, so the Peirce constant is `a = dim_ℝ A`. For `A = ℂ` and `A = ℍ` this is `2`
and `4`, and Proposition 4.4 gives the laws `Beta(1, d - 1)` and `Beta(2, 2d - 2)` of the table.
-/
import CommunicationTransport.SimpleNull
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

namespace CommunicationTransport

open Matrix Finset MeasureTheory ProbabilityTheory Jordan

/-- The coefficients: a real algebra `A` with an involution and a trace `re` that is positive
definite on `ā b`, in which the selfadjoint elements are the real numbers. Examples are `ℂ` and
`ℍ`. -/
class HermCoeff (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] where
  /-- The real part. -/
  re : A →ₗ[ℝ] ℝ
  star_smul' : ∀ (t : ℝ) (a : A), star (t • a) = t • star a
  re_one : re 1 = 1
  re_mul_comm : ∀ a b : A, re (a * b) = re (b * a)
  re_star_mul_self_pos : ∀ a : A, a ≠ 0 → 0 < re (star a * a)
  selfadjoint : ∀ a : A, star a = a → a = re a • (1 : A)

noncomputable instance : HermCoeff ℂ where
  re := Complex.reLm
  star_smul' t a := by simp
  re_one := by simp
  re_mul_comm a b := by rw [mul_comm]
  re_star_mul_self_pos a ha := by
    have h : Complex.reLm (star a * a) = Complex.normSq a := by
      simp [Complex.normSq_apply]
    rw [h]; exact Complex.normSq_pos.2 ha
  selfadjoint a ha := by
    rw [Complex.star_def, Complex.conj_eq_iff_real] at ha
    obtain ⟨r, rfl⟩ := ha
    simp

open scoped Quaternion in
noncomputable instance : HermCoeff ℍ[ℝ] where
  re := QuaternionAlgebra.reₗ _ _ _
  star_smul' t a := by ext <;> simp
  re_one := rfl
  re_mul_comm a b := by
    change (a * b).re = (b * a).re
    simp only [Quaternion.re_mul]; ring
  re_star_mul_self_pos a ha := by
    change 0 < (star a * a).re
    rw [Quaternion.star_mul_self]
    exact lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.2 ha).symm
  selfadjoint a ha := by
    change a = a.re • 1
    have h1 := congrArg QuaternionAlgebra.imI ha
    have h2 := congrArg QuaternionAlgebra.imJ ha
    have h3 := congrArg QuaternionAlgebra.imK ha
    simp only [Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] at h1 h2 h3
    ext
    · simp
    · simp; linarith
    · simp; linarith
    · simp; linarith

variable {n A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [HermCoeff A]

/-- The space of the Hermitian matrices over `A`. -/
def Herm (n A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] [HermCoeff A] :
    Submodule ℝ (Matrix n n A) where
  carrier := {X | Xᴴ = X}
  add_mem' := by intro X Y (hX : Xᴴ = X) (hY : Yᴴ = Y); simp [hX, hY]
  zero_mem' := by simp
  smul_mem' := by
    intro t X (hX : Xᴴ = X)
    change (t • X)ᴴ = t • X
    conv_rhs => rw [← hX]
    ext i j
    simp [HermCoeff.star_smul']

variable [Fintype n] [DecidableEq n]

namespace Herm

omit [DecidableEq n] in
lemma jmul_mem {X Y : Matrix n n A} (hX : X ∈ Herm n A) (hY : Y ∈ Herm n A) :
    (1 / 2 : ℝ) • (X * Y + Y * X) ∈ Herm n A := by
  refine (Herm n A).smul_mem _ ?_
  change (X * Y + Y * X)ᴴ = _
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, show Xᴴ = X from hX,
    show Yᴴ = Y from hY, add_comm]

/-- The Jordan algebra `Herm(d, A)`, with the product `x ∘ y = ½(xy + yx)` and the unit `I`. -/
noncomputable instance : NonAssocCommRing (Herm n A) :=
  { (inferInstance : AddCommGroup (Herm n A)) with
    mul := fun x y => ⟨(1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1), jmul_mem x.2 y.2⟩
    one := ⟨1, conjTranspose_one⟩
    left_distrib := fun x y z => Subtype.ext (by
      change (1 / 2 : ℝ) • (x.1 * (y.1 + z.1) + (y.1 + z.1) * x.1) =
        (1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1) + (1 / 2 : ℝ) • (x.1 * z.1 + z.1 * x.1)
      rw [Matrix.mul_add, Matrix.add_mul]; module)
    right_distrib := fun x y z => Subtype.ext (by
      change (1 / 2 : ℝ) • ((x.1 + y.1) * z.1 + z.1 * (x.1 + y.1)) =
        (1 / 2 : ℝ) • (x.1 * z.1 + z.1 * x.1) + (1 / 2 : ℝ) • (y.1 * z.1 + z.1 * y.1)
      rw [Matrix.mul_add, Matrix.add_mul]; module)
    zero_mul := fun x => Subtype.ext (by
      change (1 / 2 : ℝ) • (0 * x.1 + x.1 * 0) = 0; simp)
    mul_zero := fun x => Subtype.ext (by
      change (1 / 2 : ℝ) • (x.1 * 0 + 0 * x.1) = 0; simp)
    one_mul := fun x => Subtype.ext (by
      change (1 / 2 : ℝ) • (1 * x.1 + x.1 * 1) = x.1; rw [Matrix.one_mul, Matrix.mul_one]; module)
    mul_one := fun x => Subtype.ext (by
      change (1 / 2 : ℝ) • (x.1 * 1 + 1 * x.1) = x.1; rw [Matrix.one_mul, Matrix.mul_one]; module)
    mul_comm := fun x y => Subtype.ext (by
      change (1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1) = (1 / 2 : ℝ) • (y.1 * x.1 + x.1 * y.1)
      rw [add_comm]) }

lemma coe_mul (x y : Herm n A) :
    ((x * y : Herm n A) : Matrix n n A) = (1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1) := rfl

@[simp] lemma coe_one : ((1 : Herm n A) : Matrix n n A) = 1 := rfl

instance : IsScalarTower ℝ (Herm n A) (Herm n A) := ⟨fun c x y => Subtype.ext (by
  simp only [smul_eq_mul, coe_mul, Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul]
  module)⟩

instance : SMulCommClass ℝ (Herm n A) (Herm n A) := ⟨fun c x y => Subtype.ext (by
  simp only [smul_eq_mul, coe_mul, Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul]
  module)⟩

instance : IsCommJordan (Herm n A) := ⟨fun x y => Subtype.ext (by
  simp only [coe_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]
  module)⟩

omit [Fintype n] [DecidableEq n] in
instance [Finite n] [FiniteDimensional ℝ A] : FiniteDimensional ℝ (Herm n A) :=
  FiniteDimensional.finiteDimensional_submodule _

end Herm

/-- The trace `∑ re x_ii` on all matrices. -/
def Herm.reTrace (n A : Type*) [Fintype n] [Ring A] [StarRing A] [Algebra ℝ A] [HermCoeff A] :
    Matrix n n A →ₗ[ℝ] ℝ where
  toFun X := ∑ i, HermCoeff.re (X i i)
  map_add' X Y := by simp [sum_add_distrib]
  map_smul' t X := by simp [mul_sum]

omit [DecidableEq n] in
lemma Herm.reTrace_mul_comm (X Y : Matrix n n A) : reTrace n A (X * Y) = reTrace n A (Y * X) := by
  change ∑ i, HermCoeff.re ((X * Y) i i) = ∑ i, HermCoeff.re ((Y * X) i i)
  simp only [Matrix.mul_apply, map_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => HermCoeff.re_mul_comm _ _

/-- The trace of the Jordan algebra. -/
def Herm.tr : Herm n A →ₗ[ℝ] ℝ := (reTrace n A).comp (Herm n A).subtype

lemma Herm.tr_mul (x y : Herm n A) : tr (x * y) = reTrace n A (x.1 * y.1) := by
  change reTrace n A ((1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1)) = _
  rw [map_smul, map_add, reTrace_mul_comm y.1, smul_eq_mul]; ring

lemma Herm.tr_assoc (x y z : Herm n A) : tr (x * y * z) = tr (x * (y * z)) := by
  have h : reTrace n A (x.1 * (z.1 * y.1)) = reTrace n A (y.1 * (x.1 * z.1)) := by
    rw [← Matrix.mul_assoc, reTrace_mul_comm]
  rw [tr_mul, tr_mul, coe_mul, coe_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, map_smul, Matrix.add_mul, Matrix.mul_add,
    map_add, Matrix.mul_assoc, h]

lemma Herm.re_star_mul_self_nonneg (a : A) : 0 ≤ HermCoeff.re (star a * a) := by
  by_cases h : a = 0
  · simp [h]
  · exact (HermCoeff.re_star_mul_self_pos a h).le

lemma Herm.tr_mul_self_pos (x : Herm n A) (hx : x ≠ 0) : 0 < tr (x * x) := by
  have h1 : tr (x * x) = ∑ i, ∑ j, HermCoeff.re (star (x.1 j i) * x.1 j i) := by
    rw [tr_mul]
    nth_rw 1 [← show x.1ᴴ = x.1 from x.2]
    change ∑ i, HermCoeff.re ((x.1ᴴ * x.1) i i) = _
    simp [Matrix.mul_apply]
  obtain ⟨i, j, hij⟩ : ∃ i j, x.1 i j ≠ 0 := by
    by_contra! h
    exact hx (Subtype.ext (Matrix.ext h))
  rw [h1]
  exact sum_pos' (fun i _ => sum_nonneg fun j _ => re_star_mul_self_nonneg _) ⟨j, mem_univ j,
    sum_pos' (fun j _ => re_star_mul_self_nonneg _)
      ⟨i, mem_univ i, HermCoeff.re_star_mul_self_pos _ hij⟩⟩

/-! ### The frame `E_ii` and the Peirce spaces -/

/-- The diagonal unit `E_ii`. -/
def Herm.unit (i : n) : Herm n A := ⟨single i i 1, by
  change (single i i 1)ᴴ = single i i 1
  rw [conjTranspose_single, star_one]⟩

/-- The Hermitian matrix `a E_ij + ā E_ji`. -/
def Herm.edge (i j : n) (a : A) : Herm n A := ⟨single i j a + single j i (star a), by
  change (single i j a + single j i (star a))ᴴ = _
  rw [conjTranspose_add, conjTranspose_single, conjTranspose_single, star_star, add_comm]⟩

lemma Herm.unit_mul_apply (i : n) (x : Herm n A) (a b : n) : (unit i * x : Herm n A).1 a b =
    (1 / 2 : ℝ) • ((if a = i then x.1 a b else 0) + if b = i then x.1 a b else 0) := by
  have h1 : ((single i i 1 : Matrix n n A) * x.1) a b = if a = i then x.1 a b else 0 := by
    by_cases h : a = i
    · subst h; simp
    · rw [single_mul_apply_of_ne _ _ _ _ _ h, ite_eq_right h]
  have h2 : (x.1 * (single i i 1 : Matrix n n A)) a b = if b = i then x.1 a b else 0 := by
    by_cases h : b = i
    · subst h; simp
    · rw [mul_single_apply_of_ne _ _ _ _ _ h, ite_eq_right h]
  rw [coe_mul, Matrix.smul_apply, Matrix.add_apply]
  exact congrArg _ (congrArg₂ _ h1 h2)

omit [Fintype n] in
lemma Herm.unit_apply (i a b : n) :
    (unit i : Herm n A).1 a b = if a = i then (if b = i then 1 else 0) else 0 := by
  change single i i (1 : A) a b = _
  rw [single_apply]
  by_cases h1 : a = i <;> by_cases h2 : b = i <;> simp [h1, h2, Ne.symm]

omit [Fintype n] in
lemma Herm.edge_apply {i j : n} (hij : i ≠ j) (x : A) (a b : n) : (edge i j x : Herm n A).1 a b =
    if a = i then (if b = j then x else 0) else if a = j then (if b = i then star x else 0) else 0
    := by
  change single i j x a b + single j i (star x) a b = _
  rw [single_apply, single_apply]
  by_cases h1 : i = a
  · subst h1; simp [hij.symm, eq_comm]
  · by_cases h2 : j = a
    · subst h2; simp [hij, hij.symm, eq_comm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

omit [Fintype n] [DecidableEq n] in
lemma Herm.apply_self (x : Herm n A) (i : n) : x.1 i i = HermCoeff.re (x.1 i i) • (1 : A) :=
  HermCoeff.selfadjoint _ (congrFun (congrFun x.2 i) i)

/-- The matrices `E_ii` are a Jordan frame of `Herm(d, A)`. -/
theorem Herm.jordanFrame_unit : JordanFrame tr (unit (n := n) (A := A)) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_, fun i x hx => ?_, fun i => ?_⟩
  · ext a b
    rw [unit_mul_apply, unit_apply]
    by_cases h1 : a = i <;> by_cases h2 : b = i <;> simp [h1, h2]
    module
  · ext a b
    rw [unit_mul_apply, unit_apply]
    by_cases h1 : a = i <;> by_cases h2 : b = i <;>
      simp [h1, h2, hij]
  · refine Subtype.ext ?_
    ext a b
    have h : (∑ i, unit i : Herm n A).1 a b = ∑ i, (unit i : Herm n A).1 a b := by
      rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
    rw [h, coe_one, one_apply]
    simp only [unit_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · refine ⟨HermCoeff.re (x.1 i i), Subtype.ext ?_⟩
    ext a b
    have h := congrArg (fun y : Herm n A => y.1 a b) hx
    simp only [unit_mul_apply] at h
    rw [Submodule.coe_smul, Matrix.smul_apply, unit_apply]
    by_cases h1 : a = i <;> by_cases h2 : b = i
    · subst h1; subst h2; simpa using apply_self x b
    · rw [ite_eq_left h1, ite_eq_right h2, add_zero] at h
      rw [ite_eq_left h1, ite_eq_right h2, smul_zero]
      have h3 : (1 / 2 : ℝ) • x.1 a b = 0 := by linear_combination (norm := module) -h
      exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
    · rw [ite_eq_right h1, ite_eq_left h2, zero_add] at h
      rw [ite_eq_right h1, smul_zero]
      have h3 : (1 / 2 : ℝ) • x.1 a b = 0 := by linear_combination (norm := module) -h
      exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
    · simp only [h1, h2, ite_false, add_zero, smul_zero] at h
      simp [h1, ← h]
  · change ∑ j, HermCoeff.re ((unit i : Herm n A).1 j j) = 1
    simp only [unit_apply]
    rw [sum_eq_single_of_mem i (mem_univ i) fun j _ hj => by simp [hj]]
    simp [HermCoeff.re_one]

/-- `4 E_ii ∘ (E_jj ∘ x) = x_ij E_ij + x_ji E_ji`. -/
lemma Herm.projection_edge {i j : n} (hij : i ≠ j) (x : Herm n A) :
    (4 : ℝ) • (unit i * (unit j * x)) = edge i j (x.1 i j) := by
  have hx : star (x.1 i j) = x.1 j i := congrFun (congrFun x.2 j) i
  ext a b
  rw [Submodule.coe_smul, Matrix.smul_apply, unit_mul_apply, unit_mul_apply, edge_apply hij, hx]
  by_cases h1 : a = i <;> by_cases h2 : b = i <;> by_cases h3 : a = j <;> by_cases h4 : b = j <;>
    simp_all [smul_smul] <;> norm_num

/-- `J_ij` is isomorphic to `A` by `x ↦ x_ij`, so the Peirce constant is `dim_ℝ A`. -/
theorem Herm.finrank_peirceSpace_unit {i j : n} (hij : i ≠ j) :
    Module.finrank ℝ (peirceSpace (unit i : Herm n A) (unit j)) = Module.finrank ℝ A := by
  have hF := jordanFrame_unit (n := n) (A := A)
  let f : peirceSpace (unit i : Herm n A) (unit j) →ₗ[ℝ] A :=
    { toFun := fun x => x.1.1 i j
      map_add' := fun x y => rfl
      map_smul' := fun t x => rfl }
  refine (LinearEquiv.ofBijective f ⟨?_, fun a => ?_⟩).finrank_eq
  · refine (injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext ?_
    have h1 := projection_edge hij x.1
    rw [x.2.2, mul_smul_comm, x.2.1, show x.1.1 i j = 0 from hx] at h1
    have h2 : x.1 = edge i j (0 : A) := by rw [← h1]; module
    rw [h2]
    ext a b
    rw [edge_apply hij]
    simp
  · have h1 := projection_mem (hF.idem i) (hF.idem j) (hF.orth i j hij) (edge i j a)
    rw [projection_edge hij, edge_apply hij, ite_eq_left rfl, ite_eq_left rfl] at h1
    exact ⟨⟨edge i j a, h1⟩, by change (edge i j a : Herm n A).1 i j = a; simp [edge_apply hij]⟩

/-- `Herm(d, A)` is simple. -/
theorem Herm.simple (I : Submodule ℝ (Herm n A)) (hI : ∀ x, ∀ y ∈ I, x * y ∈ I) :
    I = ⊥ ∨ I = ⊤ := by
  refine or_iff_not_imp_left.2 fun hbot => ?_
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨i, j, hij⟩ : ∃ i j, x.1 i j ≠ 0 := by
    by_contra! h
    exact hx0 (Subtype.ext (Matrix.ext h))
  have hF := jordanFrame_unit (n := n) (A := A)
  -- an element of `J_ij` in `I` gives `E_ii ∈ I`, since its square is a multiple of `E_ii + E_jj`
  have hedge : ∀ i j : n, i ≠ j → ∀ u ∈ peirceSpace (unit i : Herm n A) (unit j), u ≠ 0 → u ∈ I →
      unit i ∈ I := by
    intro i j hij u hu hu0 huI
    have h1 := sq_peirceSpace tr_assoc (hF.idem i) (hF.idem j) (hF.orth i j hij) (hF.prim i)
      (hF.prim j) (hF.trace i) (hF.trace j) hu
    have h2 : unit i * (u * u) = (tr (u * u) / 2) • unit i := by
      conv_lhs => rw [h1]
      rw [mul_smul_comm, mul_add, hF.idem, hF.orth i j hij, add_zero]
    have h3 := I.smul_mem (tr (u * u) / 2)⁻¹ (hI (unit i) _ (hI u u huI))
    rwa [h2, smul_smul, inv_mul_cancel₀ (by have := tr_mul_self_pos u hu0; positivity),
      one_smul] at h3
  obtain ⟨a, ha⟩ : ∃ a, unit a ∈ I := by
    by_cases h : i = j
    · subst h
      refine ⟨i, ?_⟩
      have h0 : unit i * P (unit i) x = P (unit i) x := by
        rw [P_apply, hF.idem, mul_sub, mul_smul_comm, idem_cubic (hF.idem i)]; module
      obtain ⟨t, ht⟩ := hF.prim i _ h0
      have h1 : (P (unit i) x).1 i i = x.1 i i := by
        rw [P_apply, hF.idem, Submodule.coe_sub, Submodule.coe_smul, Matrix.sub_apply,
          Matrix.smul_apply, unit_mul_apply, unit_mul_apply]
        simp only [ite_true]
        module
      have h2 : P (unit i) x ∈ I := by
        rw [P_apply]
        exact I.sub_mem (I.smul_mem _ (hI _ _ (hI _ _ hx))) (hI _ _ hx)
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [ht, zero_smul] at h1
        exact hij h1.symm
      rw [ht] at h2
      simpa [smul_smul, inv_mul_cancel₀ ht0] using I.smul_mem t⁻¹ h2
    · refine ⟨i, hedge i j h _ (projection_mem (hF.idem i) (hF.idem j) (hF.orth i j h) x) ?_
        (I.smul_mem _ (hI _ _ (hI _ _ hx)))⟩
      rw [projection_edge h]
      intro h1
      have h2 : (edge i j (x.1 i j) : Herm n A).1 i j = 0 := by rw [h1]; rfl
      rw [edge_apply h, ite_eq_left rfl, ite_eq_left rfl] at h2
      exact hij h2
  have hall : ∀ c, unit c ∈ I := by
    intro c
    by_cases h : c = a
    · rw [h]; exact ha
    have h1 := projection_mem (hF.idem c) (hF.idem a) (hF.orth c a h) (edge c a (1 : A))
    rw [projection_edge h, edge_apply h, ite_eq_left rfl, ite_eq_left rfl] at h1
    refine hedge c a h _ h1 ?_ ?_
    · intro h2
      have h3 : (edge c a (1 : A) : Herm n A).1 c a = 0 := by rw [h2]; rfl
      rw [edge_apply h, ite_eq_left rfl, ite_eq_left rfl] at h3
      have h4 := HermCoeff.re_one (A := A)
      rw [h3, map_zero] at h4
      exact zero_ne_one h4
    · have h2 : (edge c a (1 : A) : Herm n A) = (2 : ℝ) • (edge c a (1 : A) * unit a) := by
        rw [mul_comm, h1.2]; module
      rw [h2]; exact I.smul_mem _ (hI _ _ ha)
  have h1 : (1 : Herm n A) ∈ I := by
    rw [← hF.sum]; exact I.sum_mem fun c _ => hall c
  refine (Submodule.eq_top_iff').2 fun y => ?_
  rw [← mul_one y]
  exact hI _ _ h1


/-! ### The Beta law -/

/-- An idempotent `c ≠ 0` for which `J_1(c)` is a line is primitive. -/
lemma isPrimIdem_of_line {J : Type*} [NonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J]
    [SMulCommClass ℝ J J] {c : J} (hc : c * c = c) (hc0 : c ≠ 0)
    (h : ∀ x, c * x = x → ∃ t : ℝ, x = t • c) : IsPrimIdem c := by
  refine ⟨hc, hc0, fun a b ha hb hab hsum => ?_⟩
  obtain ⟨t, ht⟩ := h a (by rw [← hsum, add_mul, ha, mul_comm b a, hab, add_zero])
  have h1 : (t * (t - 1)) • c = 0 := by
    have h2 := ha
    rw [ht, smul_mul_assoc, mul_smul_comm, hc] at h2
    linear_combination (norm := module) h2
  rcases mul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hc0) with h4 | h4
  · left; rw [ht, h4, zero_smul]
  · right
    have h5 : a = c := by rw [ht, sub_eq_zero.1 h4, one_smul]
    rw [h5] at hsum
    exact add_eq_left.1 hsum

/-- Proposition 4.4, the Beta law, on `Herm(d, A)` with `d ≥ 2`: `⟨c, k c'⟩ ∼ Beta(a/2, a(d-1)/2)`
with `a = dim_ℝ A`, for `c = E_ii`, an idempotent `c'` of trace one and `k` with the law of Haar
measure on `Aut(Herm(d, A))°`. -/
theorem beta_law_herm [FiniteDimensional ℝ A] [Nontrivial n] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {b : Module.Basis κ ℝ (Herm n A)} (hb : IsOrthonormalBasis Herm.tr b)
    [MeasurableSpace (AutComponent Herm.tr b)] [BorelSpace (AutComponent Herm.tr b)]
    {μ : Measure (AutComponent Herm.tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (i : n)
    {c' : Herm n A} (hc' : c' * c' = c') (htc' : Herm.tr c' = 1) :
    μ.map (fun k => Herm.tr (Herm.unit i * act k c')) =
      betaMeasure ((Module.finrank ℝ A : ℝ) / 2)
        (Module.finrank ℝ A * ((Fintype.card n : ℝ) - 1) / 2) := by
  have : Nontrivial A := ⟨1, 0, fun h => by
    have h1 := HermCoeff.re_one (A := A)
    rw [h, map_zero] at h1
    exact zero_ne_one h1⟩
  exact beta_law_aut Herm.tr_assoc Herm.tr_mul_self_pos hb Herm.jordanFrame_unit
    Module.finrank_pos Fintype.one_lt_card (i := i)
    (fun j hj => Herm.finrank_peirceSpace_unit hj.symm) hc' htc'

/-- Table 3, the row `Herm(d, ℂ)`: Peirce constant `2` and the law `Beta(1, d - 1)`. -/
theorem beta_law_complex [Nontrivial n] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {b : Module.Basis κ ℝ (Herm n ℂ)} (hb : IsOrthonormalBasis Herm.tr b)
    [MeasurableSpace (AutComponent Herm.tr b)] [BorelSpace (AutComponent Herm.tr b)]
    {μ : Measure (AutComponent Herm.tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (i : n)
    {c' : Herm n ℂ} (hc' : c' * c' = c') (htc' : Herm.tr c' = 1) :
    μ.map (fun k => Herm.tr (Herm.unit i * act k c')) =
      betaMeasure 1 ((Fintype.card n : ℝ) - 1) := by
  rw [beta_law_herm hb i hc' htc', Complex.finrank_real_complex]
  congr 1 <;> push_cast <;> ring

open scoped Quaternion in
/-- Table 3, the row `Herm(d, ℍ)`: Peirce constant `4` and the law `Beta(2, 2d - 2)`. -/
theorem beta_law_quaternion [Nontrivial n] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {b : Module.Basis κ ℝ (Herm n ℍ[ℝ])} (hb : IsOrthonormalBasis Herm.tr b)
    [MeasurableSpace (AutComponent Herm.tr b)] [BorelSpace (AutComponent Herm.tr b)]
    {μ : Measure (AutComponent Herm.tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (i : n)
    {c' : Herm n ℍ[ℝ]} (hc' : c' * c' = c') (htc' : Herm.tr c' = 1) :
    μ.map (fun k => Herm.tr (Herm.unit i * act k c')) =
      betaMeasure 2 (2 * (Fintype.card n : ℝ) - 2) := by
  rw [beta_law_herm hb i hc' htc', Quaternion.finrank_eq_four]
  congr 1 <;> push_cast <;> ring

/-- The primitive idempotents of `Herm(d, A)` are the idempotents of trace one, so the element `c'`
of the laws above is any primitive idempotent. -/
theorem Herm.isPrimIdem_iff [FiniteDimensional ℝ A] {c : Herm n A} :
    IsPrimIdem c ↔ c * c = c ∧ Herm.tr c = 1 := by
  have hF := Herm.jordanFrame_unit (n := n) (A := A)
  have hunit : ∀ i, IsPrimIdem (Herm.unit i : Herm n A) := fun i => by
    refine isPrimIdem_of_line (hF.idem i) (fun h => ?_) (hF.prim i)
    have h1 := hF.trace i
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have h1 : ∀ c : Herm n A, IsPrimIdem c → Herm.tr c = 1 := by
    intro c hc
    obtain ⟨i⟩ : Nonempty n := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hc.2.1 (Subtype.ext (Matrix.ext fun i => isEmptyElim i))
    rw [tr_eq_of_primitive Herm.tr_assoc Herm.tr_mul_self_pos Herm.simple hc (hunit i), hF.trace]
  -- a nonzero idempotent is a sum of at least one primitive idempotent
  have h2 : ∀ a : Herm n A, a * a = a → a ≠ 0 → 1 ≤ Herm.tr a := by
    intro a ha ha0
    obtain ⟨s, hs, hsum⟩ := exists_primitive_sum ha
    have h3 : s.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      exact ha0 (by rw [← hsum, sum_empty])
    rw [← hsum, map_sum, sum_congr rfl fun c hc => h1 c (hs.prim c hc), sum_const, nsmul_eq_mul,
      mul_one]
    exact_mod_cast h3.card_pos
  refine ⟨fun hc => ⟨hc.1, h1 c hc⟩, fun ⟨hc, htc⟩ => ⟨hc, ?_, fun a b ha hb hab hsum => ?_⟩⟩
  · rintro rfl
    rw [map_zero] at htc
    exact zero_ne_one htc
  · by_contra! h
    have h3 := h2 a ha h.1
    have h4 := h2 b hb h.2
    rw [← hsum, map_add] at htc
    linarith

end CommunicationTransport
