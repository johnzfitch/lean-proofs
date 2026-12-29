/-
"Eiconal Algebras in Dimension Twenty-Six", Proposition 4.2 (Separability), and the simplicity of
`J` when the metric trace vector vanishes.

The paper takes semisimplicity from the literature on separable Jordan algebras. Here it is read off
the trace form: the orthogonal complement `I^⊥` of an ideal `I` is an ideal because `T` is
associative, and `I ∩ I^⊥` consists of elements `z` with `z∘z = 0`. Such a `z` has trace zero by
(E), so `I ∩ I^⊥` is orthogonal to `J`, hence zero, and `J = I ⊕ I^⊥`. The same holds after every
extension of scalars.

If `ρ = 0` and `dim V ≥ 3`, let `f` be the component of `e` in an ideal `I`. Its component in `V` is
a vector `v` with `δ_{x,v} = 0` for all `x`, and the contraction of `δ` gives `v = 0`. So `J` is
simple.
-/
import EiconalAlgebra.BaseChange
import EiconalAlgebra.Curvature
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.RingTheory.Artinian.Module

namespace EiconalAlgebra

open Module (finrank)
open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  {E : EiconalAlgebra k V}

/-! ### Ideals of `J` -/

omit [CharZero k] in
/-- An ideal of `J` is a linear subspace. -/
def idealSub (I : TwoSidedIdeal E.J) : Submodule k E.J where
  carrier := {z | z ∈ I}
  add_mem' := I.add_mem
  zero_mem' := I.zero_mem
  smul_mem' a z hz := by
    have h := I.mul_mem_left (a • 1) z hz
    rwa [smul_mul_assoc, one_mul] at h

omit [CharZero k] in
lemma mem_idealSub {I : TwoSidedIdeal E.J} {z : E.J} : z ∈ idealSub I ↔ z ∈ I := Iff.rfl

omit [CharZero k] in
lemma idealSub_strictMono : StrictMono (idealSub (E := E)) := by
  intro I I' h
  exact ⟨fun z hz => h.1 hz, fun h' => h.2 fun z hz => h' hz⟩

/-- The orthogonal complement of an ideal for the bilinear trace, as an ideal. -/
def perpIdeal (I : TwoSidedIdeal E.J) : TwoSidedIdeal E.J :=
  TwoSidedIdeal.mk' {z | ∀ w ∈ I, E.traceForm z w = 0}
    (fun w _ => by simp)
    (fun {x y} hx hy w hw => by rw [map_add, LinearMap.add_apply, hx w hw, hy w hw, add_zero])
    (fun {x} hx w hw => by rw [map_neg, LinearMap.neg_apply, hx w hw, neg_zero])
    (fun {x y} hy w hw => by
      rw [mul_comm, traceForm_assoc]; exact hy _ (I.mul_mem_left _ _ hw))
    (fun {x y} hx w hw => by
      rw [traceForm_assoc]; exact hx _ (I.mul_mem_left _ _ hw))

lemma mem_perpIdeal {I : TwoSidedIdeal E.J} {z : E.J} :
    z ∈ perpIdeal I ↔ ∀ w ∈ I, E.traceForm z w = 0 := by
  rw [perpIdeal, TwoSidedIdeal.mem_mk']; rfl

/-- An element of `J` with `z∘z = 0` has trace zero. -/
lemma re_eq_zero_of_sq (z : E.J) (h : z * z = 0) : z.re = 0 := by
  have h1 := congrArg J.re h
  have h2 := congrArg J.im h
  simp only [J.mul_re, J.zero_re, J.mul_im, J.zero_im] at h1 h2
  have h3 : E.mul z.im z.im = (-2 * z.re) • z.im := by linear_combination (norm := module) h2
  have h4 := E.eiconal z.im
  rw [h3, map_smul, h3, smul_smul] at h4
  by_cases hx : z.im = 0
  · rw [hx] at h1; simpa using h1
  · have h5 := smul_left_injective k hx h4
    have h6 : z.re ^ 2 = 0 := by linear_combination (2 / 9 : k) * h5 + (1 / 9 : k) * h1
    exact pow_eq_zero_iff two_ne_zero |>.1 h6

lemma inf_perpIdeal (hB : E.B.Nondegenerate) (I : TwoSidedIdeal E.J) : I ⊓ perpIdeal I = ⊥ := by
  have hT := E.traceForm_nondegenerate hB
  rw [eq_bot_iff]
  intro z hz
  rw [TwoSidedIdeal.mem_inf] at hz
  have hsq : ∀ w : E.J, w ∈ I → w ∈ perpIdeal I → w * w = 0 := fun w h1 h2 =>
    hT.1 _ fun u => by
      rw [traceForm_assoc]; exact mem_perpIdeal.1 h2 _ (I.mul_mem_right _ _ h1)
  rw [TwoSidedIdeal.mem_bot]
  refine hT.1 _ fun u => ?_
  rw [traceForm_eq_tr, tr_apply, re_eq_zero_of_sq _
    (hsq _ (I.mul_mem_right _ _ hz.1) ((perpIdeal I).mul_mem_right _ _ hz.2)), mul_zero]

lemma mul_eq_zero_of_perp (hB : E.B.Nondegenerate) {I : TwoSidedIdeal E.J} {x y : E.J}
    (hx : x ∈ I) (hy : y ∈ perpIdeal I) : x * y = 0 := by
  have h : x * y ∈ I ⊓ perpIdeal I :=
    (TwoSidedIdeal.mem_inf _).2 ⟨I.mul_mem_right _ _ hx, (perpIdeal I).mul_mem_left _ _ hy⟩
  rwa [inf_perpIdeal hB, TwoSidedIdeal.mem_bot] at h

/-- `J = I ⊕ I^⊥` for every ideal `I`. -/
theorem isCompl_perpIdeal [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (I : TwoSidedIdeal E.J) : IsCompl I (perpIdeal I) := by
  refine ⟨disjoint_iff.2 (inf_perpIdeal hB I), codisjoint_iff.2 ?_⟩
  have hr : E.traceForm.IsRefl := fun x y h => by rw [traceForm_symm, h]
  have ho : E.traceForm.orthogonal (idealSub I) = idealSub (perpIdeal I) := by
    ext z
    rw [mem_idealSub, mem_perpIdeal, LinearMap.BilinForm.mem_orthogonal_iff]
    refine forall₂_congr fun w _ => ?_
    change E.traceForm w z = 0 ↔ _
    rw [traceForm_symm]
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hr (W := idealSub I)).2 (by
    rw [ho, Submodule.disjoint_def]
    intro z h1 h2
    have : z ∈ I ⊓ perpIdeal I := (TwoSidedIdeal.mem_inf _).2 ⟨h1, h2⟩
    rwa [inf_perpIdeal hB, TwoSidedIdeal.mem_bot] at this)
  rw [ho] at hc
  rw [eq_top_iff]
  intro z _
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := z))
  exact TwoSidedIdeal.mem_sup.2 ⟨x, hx, y, hy, rfl⟩

/-! ### Proposition 4.2 -/

/-- The lattice of two-sided ideals of a ring that need not be associative is modular. -/
instance isModularLattice_ideals (R : Type*) [NonUnitalNonAssocRing R] :
    IsModularLattice (TwoSidedIdeal R) where
  sup_inf_le_assoc_of_le {x} y {z} hxz a ha := by
    obtain ⟨h1, h2⟩ := (TwoSidedIdeal.mem_inf _).1 ha
    obtain ⟨b, hb, c, hc, rfl⟩ := TwoSidedIdeal.mem_sup.1 h1
    refine TwoSidedIdeal.mem_sup.2 ⟨b, hb, c, (TwoSidedIdeal.mem_inf _).2 ⟨hc, ?_⟩, rfl⟩
    simpa using z.sub_mem h2 (hxz hb)

/-- In a complemented modular lattice with ascending chain condition the top element is the
supremum of a finite independent set of atoms. -/
lemma exists_atoms (α : Type*) [CompleteLattice α] [IsModularLattice α] [WellFoundedGT α]
    [ComplementedLattice α] :
    ∃ s : Set α, s.Finite ∧ sSupIndep s ∧ sSup s = ⊤ ∧ ∀ I ∈ s, IsAtom I := by
  have : IsCompactlyGenerated α := IsCompactlyGenerated.of_wellFoundedGT
  obtain ⟨s, h1, h2, h3⟩ := exists_sSupIndep_of_sSup_atoms_eq_top (sSup_atoms_eq_top (α := α))
  exact ⟨s, WellFoundedGT.finite_of_sSupIndep h1, h1, h2, h3⟩

instance [FiniteDimensional k V] : WellFoundedGT (TwoSidedIdeal E.J) :=
  idealSub_strictMono.wellFoundedGT

/-- Proposition 4.2 (Separability), semisimplicity: every ideal of `J` has a complementary
ideal. -/
theorem complementedLattice_ideals [FiniteDimensional k V] (hB : E.B.Nondegenerate) :
    ComplementedLattice (TwoSidedIdeal E.J) := ⟨fun I => ⟨_, isCompl_perpIdeal hB I⟩⟩

/-- Proposition 4.2 (Separability), semisimplicity: `J` is the direct sum of finitely many minimal
ideals. By `minimal_ideal_simple` these are simple algebras. -/
theorem semisimple [FiniteDimensional k V] (hB : E.B.Nondegenerate) :
    ∃ s : Set (TwoSidedIdeal E.J), s.Finite ∧ sSupIndep s ∧ sSup s = ⊤ ∧
      ∀ I ∈ s, IsAtom I := by
  have := complementedLattice_ideals hB
  exact exists_atoms _

/-- A minimal ideal `I` of `J` is a simple algebra: `I∘I ≠ 0`, and an additive subgroup `K` of `I`
with `K∘I ⊆ K` is `0` or `I`. -/
theorem minimal_ideal_simple [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    {I : TwoSidedIdeal E.J} (hI : IsAtom I) : (∃ x ∈ I, ∃ y ∈ I, x * y ≠ 0) ∧
      ∀ K : AddSubgroup E.J, (∀ x ∈ K, x ∈ I) → (∀ x ∈ K, ∀ y ∈ I, x * y ∈ K) →
        (∀ x ∈ K, x = 0) ∨ ∀ x ∈ I, x ∈ K := by
  have hc := isCompl_perpIdeal hB I
  have hdec : ∀ z : E.J, ∃ x ∈ I, ∃ y ∈ perpIdeal I, x + y = z := fun z =>
    TwoSidedIdeal.mem_sup.1 (hc.sup_eq_top ▸ TwoSidedIdeal.mem_top _)
  constructor
  · by_contra h
    push Not at h
    apply hI.1
    rw [eq_bot_iff]
    intro x hx
    rw [TwoSidedIdeal.mem_bot]
    obtain ⟨f, hf, f', hf', he⟩ := hdec 1
    rw [← mul_one x, ← he, mul_add, h x hx f hf, mul_eq_zero_of_perp hB hx hf', add_zero]
  · intro K h1 h2
    have hm : ∀ x ∈ K, ∀ z : E.J, x * z ∈ K := by
      intro x hx z
      obtain ⟨a, ha, b, hb, rfl⟩ := hdec z
      rw [mul_add, mul_eq_zero_of_perp hB (h1 x hx) hb, add_zero]
      exact h2 x hx a ha
    let K' : TwoSidedIdeal E.J := TwoSidedIdeal.mk' K K.zero_mem (fun ha hb => K.add_mem ha hb)
      (fun ha => K.neg_mem ha) (fun {x y} hy => by rw [mul_comm]; exact hm y hy x)
      (fun {x y} hx => hm x hx y)
    have hK : ∀ x, x ∈ K' ↔ x ∈ K := fun x => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
    rcases hI.le_iff.1 (show K' ≤ I from fun x hx => h1 x ((hK x).1 hx)) with h | h
    · left
      intro x hx
      have := (hK x).2 hx
      rwa [h, TwoSidedIdeal.mem_bot] at this
    · right
      intro x hx
      exact (hK x).1 (h ▸ hx)

/-- Proposition 4.2 (Separability), scalar extensions: for every field extension `K` of `k` the
algebra `K ⊗ J` is semisimple, that is, a direct sum of finitely many minimal ideals. -/
theorem separable [FiniteDimensional k V] (hB : E.B.Nondegenerate) (K : Type*) [Field K]
    [Algebra k K] : ∃ s : Set (TwoSidedIdeal (K ⊗[k] E.J)), s.Finite ∧ sSupIndep s ∧
      sSup s = ⊤ ∧ ∀ I ∈ s, IsAtom I := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hc := complementedLattice_ideals (baseChange_nondegenerate K hB)
  let φ := (E.baseChangeRing K).mapTwoSidedIdeal
  have := φ.complementedLattice_iff.2 hc
  have : WellFoundedGT (TwoSidedIdeal (K ⊗[k] E.J)) := φ.strictMono.wellFoundedGT
  exact exists_atoms _

/-! ### Simplicity when `ρ = 0` -/

/-- If `ρ = 0` and `n ≥ 3`, a vector `v` with `δ_{x,v} = 0` for all `x` is zero. -/
lemma eq_zero_of_delta [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0)
    (hn : 3 ≤ finrank k V) {v : V} (hv : ∀ x, E.delta x v = 0) : v = 0 := by
  classical
  have h := ricci hB (Module.finBasis k V) v
  simp only [hv, LinearMap.zero_apply, Finset.sum_const_zero, h0, map_zero, smul_zero,
    sub_zero] at h
  have hn' : ((finrank k V : k) - 2) / 4 ≠ 0 := by
    have : ((finrank k V - 2 : ℕ) : k) ≠ 0 := by
      rw [Nat.cast_ne_zero]; omega
    rw [Nat.cast_sub (by omega)] at this
    exact div_ne_zero (by simpa using this) four_ne
  exact (smul_eq_zero.1 (neg_eq_zero.1 h.symm)).resolve_left hn'

/-- The case `ρ = 0` of Theorem 10.7: if `n ≥ 3` and `ρ = 0` then `J` is simple. -/
theorem isSimpleRing_of_rho [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0)
    (hn : 3 ≤ finrank k V) : IsSimpleRing E.J := by
  refine ⟨⟨fun I => ?_⟩⟩
  have hc := isCompl_perpIdeal hB I
  obtain ⟨f, hf, f', hf', he⟩ := TwoSidedIdeal.mem_sup.1
    (hc.sup_eq_top ▸ TwoSidedIdeal.mem_top _ (x := (1 : E.J)))
  -- multiplication by `f` commutes with every multiplication
  have hcomm : ∀ x z : E.J, f * (x * z) = x * (f * z) := by
    intro x z
    rw [← sub_eq_zero, ← TwoSidedIdeal.mem_bot, ← inf_perpIdeal hB I, TwoSidedIdeal.mem_inf]
    refine ⟨I.sub_mem (I.mul_mem_right _ _ hf) (I.mul_mem_left _ _ (I.mul_mem_right _ _ hf)), ?_⟩
    have e : f * (x * z) - x * (f * z) = x * (f' * z) - f' * (x * z) := by
      have e1 : f' = 1 - f := by rw [← he]; abel
      rw [e1, sub_mul, sub_mul, one_mul, one_mul, mul_sub]; abel
    rw [e]
    exact (perpIdeal I).sub_mem ((perpIdeal I).mul_mem_left _ _ ((perpIdeal I).mul_mem_right _ _
      hf')) ((perpIdeal I).mul_mem_right _ _ hf')
  have hfim : f.im = 0 := by
    refine eq_zero_of_delta hB h0 hn fun x => ?_
    ext z
    refine J.ofV_injective (E := E) ?_
    rw [← (lie_mulLeft E x f.im).2 z, Ring.lie_def]
    have e : J.ofV E f.im = f - f.re • 1 := by
      conv_rhs => rw [J.eq_add f]
      simp
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      LinearMap.zero_apply, map_zero, e, sub_mul, smul_mul_assoc, one_mul, mul_sub,
      mul_smul_comm, hcomm]
    abel
  have hfe : f = f.re • 1 := by
    conv_lhs => rw [J.eq_add f, hfim]
    simp
  by_cases ha : f.re = 0
  · left
    rw [eq_bot_iff]
    intro z hz
    rw [ha, zero_smul] at hfe
    rw [hfe, zero_add] at he
    rw [TwoSidedIdeal.mem_bot, ← mul_one z, ← he]
    exact mul_eq_zero_of_perp hB hz hf'
  · right
    rw [eq_top_iff]
    intro z _
    have h1 : (1 : E.J) ∈ I := by
      have := (idealSub I).smul_mem (f.re)⁻¹ (mem_idealSub.2 hf)
      rw [hfe, J.smul_re, J.one_re, mul_one, smul_smul, inv_mul_cancel₀ ha, one_smul] at this
      exact this
    simpa using I.mul_mem_left z 1 h1

end EiconalAlgebra
