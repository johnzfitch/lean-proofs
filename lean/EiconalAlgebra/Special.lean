/-
"Eiconal Algebras in Dimension Twenty-Six", Definition 2.1: special and exceptional Jordan algebras,
Albert algebras, and the fact, used in Theorem 6.1 (c), that `J_spin(W, q)` and `k ⊕ J_spin(W, q)`
are special.

An algebra is special if it embeds in an associative algebra `A` with the product
`½(ab + ba)`. The definition below asks for `A` in the universe of `k` and `J`; `IsSpecial.of_map`
shows that an embedding into an algebra of any universe is enough.
-/
import EiconalAlgebra.SpinFactor
import EiconalAlgebra.BaseChange
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.RingTheory.Flat.Basic

namespace EiconalAlgebra

open TensorProduct

universe u v w

/-- A Jordan algebra is special if it embeds in an associative algebra `A` with the product
`½(ab + ba)`. -/
def IsSpecial (k : Type u) (J : Type v) [Field k] [NonUnitalNonAssocRing J] [Module k J] : Prop :=
  ∃ (A : Type (max u v)) (_ : Ring A) (_ : Algebra k A) (φ : J →ₗ[k] A),
    Function.Injective φ ∧ ∀ x y, (2 : k) • φ (x * y) = φ x * φ y + φ y * φ x

/-- An exceptional Jordan algebra is one that is not special. -/
def IsExceptional (k : Type u) (J : Type v) [Field k] [NonUnitalNonAssocRing J] [Module k J] :
    Prop := ¬ IsSpecial k J

/-- Definition 2.1 without the condition that the algebra is central: a simple exceptional Jordan
algebra. For `J = ke ⊕ V` of dimension 27 the condition follows (`IsAlbert.central`). -/
structure IsAlbert (k : Type u) (J : Type v) [Field k] [NonAssocCommRing J] [IsCommJordan J]
    [Module k J] : Prop where
  /-- an Albert algebra is simple -/
  simple : IsSimpleRing J
  /-- an Albert algebra is not special -/
  exceptional : IsExceptional k J

variable {k : Type u} [Field k]

/-- An embedding into an associative algebra of any universe makes an algebra special. -/
theorem IsSpecial.of_map {J : Type v} [NonUnitalNonAssocRing J] [Module k J] {A : Type w}
    [Ring A] [Algebra k A] (φ : J →ₗ[k] A) (h1 : Function.Injective φ)
    (h2 : ∀ x y, (2 : k) • φ (x * y) = φ x * φ y + φ y * φ x) : IsSpecial k J := by
  -- the quotient of the free algebra by the kernel of the map to `A`
  let Φ : FreeAlgebra k J →ₐ[k] A := FreeAlgebra.lift k φ
  let r : FreeAlgebra k J → FreeAlgebra k J → Prop := fun a b => Φ a = Φ b
  let π : FreeAlgebra k J →ₐ[k] RingQuot r := RingQuot.mkAlgHom k r
  have hι : ∀ x, Φ (FreeAlgebra.ι k x) = φ x := fun x => FreeAlgebra.lift_ι_apply _ _
  have hπ : ∀ a b, Φ a = Φ b → π a = π b := fun a b h => RingQuot.mkAlgHom_rel k h
  refine ⟨RingQuot r, inferInstance, inferInstance,
    { toFun := fun x => π (FreeAlgebra.ι k x)
      map_add' := fun x y => by
        rw [← map_add]; exact hπ _ _ (by rw [map_add, hι, hι, hι, map_add])
      map_smul' := fun a x => by
        rw [RingHom.id_apply, ← map_smul]; exact hπ _ _ (by rw [map_smul, hι, hι, map_smul]) },
    fun x y hxy => ?_, fun x y => ?_⟩
  · have h : RingQuot.liftAlgHom k ⟨Φ, fun a b h => h⟩ (π (FreeAlgebra.ι k x)) =
        RingQuot.liftAlgHom k ⟨Φ, fun a b h => h⟩ (π (FreeAlgebra.ι k y)) := congrArg _ hxy
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, RingQuot.liftAlgHom_mkAlgHom_apply, hι, hι] at h
    exact h1 h
  · change (2 : k) • π (FreeAlgebra.ι k (x * y)) = π (FreeAlgebra.ι k x) * π (FreeAlgebra.ι k y) +
      π (FreeAlgebra.ι k y) * π (FreeAlgebra.ι k x)
    rw [← map_smul, ← map_mul, ← map_mul, ← map_add]
    exact hπ _ _ (by rw [map_smul, map_add, map_mul, map_mul, hι, hι, hι, h2])

/-- An algebra that embeds in a special algebra is special. -/
theorem IsSpecial.of_injective {J : Type v} [NonUnitalNonAssocRing J] [Module k J] {J' : Type w}
    [NonUnitalNonAssocRing J'] [Module k J'] (h : IsSpecial k J') (f : J →ₗ[k] J')
    (hf : Function.Injective f) (hm : ∀ x y, f (x * y) = f x * f y) : IsSpecial k J := by
  obtain ⟨A, _, _, φ, h1, h2⟩ := h
  exact .of_map (φ ∘ₗ f) (h1.comp hf) fun x y => by
    simp only [LinearMap.comp_apply, hm, h2]

/-- Being special does not change under isomorphism. -/
theorem JordanEquiv.isSpecial_iff {J : Type v} [NonUnitalNonAssocRing J] [Module k J]
    {J' : Type w} [NonUnitalNonAssocRing J'] [Module k J'] (e : JordanEquiv k J J') :
    IsSpecial k J ↔ IsSpecial k J' :=
  ⟨fun h => h.of_injective e.symm.toLinearEquiv.toLinearMap e.symm.toLinearEquiv.injective
      e.symm.map_mul,
    fun h => h.of_injective e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective e.map_mul⟩

/-- Being special is preserved by extension of scalars, for the unitization of an eiconal
algebra. -/
theorem IsSpecial.baseChange [CharZero k] {V : Type v} [AddCommGroup V] [Module k V]
    {E : EiconalAlgebra k V} (h : IsSpecial k E.J) (K : Type w) [Field K] [Algebra k K] :
    IsSpecial K (E.baseChange K).J := by
  obtain ⟨A, _, _, φ, h1, h2⟩ := h
  have key : ∀ x y : K ⊗[k] E.J, (2 : K) • φ.baseChange K (x * y) =
      φ.baseChange K x * φ.baseChange K y + φ.baseChange K y * φ.baseChange K x := by
    intro x y
    induction x with
    | add x x' hx hx' => simp only [add_mul, mul_add, map_add, smul_add, hx, hx']; abel
    | tmul a x =>
    induction y with
    | add y y' hy hy' => simp only [add_mul, mul_add, map_add, smul_add, hy, hy']; abel
    | tmul b y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_comm b a, ← tmul_add, ← h2, tmul_smul,
        ← algebraMap_smul K (2 : k), map_ofNat]
  refine IsSpecial.of_map (φ.baseChange K ∘ₗ (E.baseChangeJ K).symm.toLinearMap) ?_ ?_
  · have h3 : Function.Injective (φ.baseChange K) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := K) φ h1
    exact h3.comp (E.baseChangeJ K).symm.injective
  · intro x y
    have hm : (E.baseChangeJ K).symm (x * y) =
        (E.baseChangeJ K).symm x * (E.baseChangeJ K).symm y := by
      apply (E.baseChangeJ K).injective
      rw [baseChangeJ_mul]; simp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hm, key]

/-! ### The spin factors are special -/

section Spin

variable {W : Type v} [AddCommGroup W] [Module k W] [NeZero (6 : k)] (Q : QuadraticForm k W)

lemma clifford_nontrivial : Nontrivial (CliffordAlgebra Q) := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne
  exact (CliffordAlgebra.equivExterior Q).toEquiv.nontrivial

/-- The map `a1 + u ↦ a + u` from `J_spin(W, q)` to the Clifford algebra of `q`. -/
def cliffordMap : JSpin Q →ₗ[k] CliffordAlgebra Q where
  toFun z := algebraMap k _ z.re + CliffordAlgebra.ι Q z.im
  map_add' z w := by simp only [JSpin.add_re, JSpin.add_im, map_add]; abel
  map_smul' a z := by
    simp only [JSpin.smul_re, JSpin.smul_im, map_mul, map_smul, RingHom.id_apply, mul_add,
      Algebra.smul_def]

omit [NeZero (6 : k)] in
lemma cliffordMap_apply (z : JSpin Q) :
    cliffordMap Q z = algebraMap k _ z.re + CliffordAlgebra.ι Q z.im := rfl

lemma cliffordMap_injective : Function.Injective (cliffordMap Q) := by
  have := clifford_nontrivial Q
  have hinj := (algebraMap k (CliffordAlgebra Q)).injective
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h1 : z.im = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff k z.im).1 fun d => ?_
    have h2 := congrArg (CliffordAlgebra.contractLeft (Q := Q) d) hz
    rw [cliffordMap_apply, map_add, CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_ι, zero_add, map_zero] at h2
    exact hinj (h2.trans (map_zero _).symm)
  have h2 : z.re = 0 := by
    rw [cliffordMap_apply, h1, map_zero, add_zero] at hz
    exact hinj (hz.trans (map_zero _).symm)
  exact JSpin.ext h2 h1

lemma cliffordMap_mul (z w : JSpin Q) : (2 : k) • cliffordMap Q (z * w) =
    cliffordMap Q z * cliffordMap Q w + cliffordMap Q w * cliffordMap Q z := by
  have h2 := two_ne (k := k)
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) z.im w.im
  have h3 : QuadraticMap.polar Q z.im w.im = 2 * qform Q z.im w.im := by
    simp only [qform, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, smul_eq_mul]
    field_simp
  rw [h3] at h
  simp only [cliffordMap_apply, JSpin.mul_re, JSpin.mul_im, map_add, map_smul, mul_add, add_mul,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h ⊢
  linear_combination (norm := module) -h

/-- `J_spin(W, q)` is special: it is a subspace of the Clifford algebra of `q`. -/
theorem isSpecial_jspin : IsSpecial k (JSpin Q) :=
  .of_map (cliffordMap Q) (cliffordMap_injective Q) (cliffordMap_mul Q)

/-- `k ⊕ J_spin(W, q)` is special. -/
theorem isSpecial_spinBranch : IsSpecial k (k × JSpin Q) := by
  refine .of_map (A := k × CliffordAlgebra Q) (LinearMap.prodMap LinearMap.id (cliffordMap Q))
    (Function.injective_id.prodMap (cliffordMap_injective Q)) fun x y => ?_
  ext
  · simp only [LinearMap.prodMap_apply, LinearMap.id_apply, Prod.fst_mul, Prod.smul_fst,
      Prod.fst_add, smul_eq_mul]
    ring
  · exact cliffordMap_mul Q x.2 y.2

end Spin

end EiconalAlgebra
