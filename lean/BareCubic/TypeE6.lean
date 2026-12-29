/-
Theorem 13.1 (i) of "Eiconal Algebras in Dimension Twenty-Six": the Lie algebra is of type `E₆`.

`splitE6 k` is the stabilizer of the sum of the 45 monomials of `SplitCubic.lean`. It contains
operators `h_i, e_i, f_i`, `i = 1, …, 6`, with `[h_i, h_j] = 0`, `[h_j, e_i] = A_ij e_i`,
`[h_j, f_i] = -A_ij f_i` and `[e_i, f_j] = δ_ij h_i` for the Cartan matrix `A = CartanMatrix.E 6` of
Mathlib. The `e_i` and their brackets give 36 operators, and the `f_i` and their brackets give 36
more. With the six `h_i` these are 78 linearly independent operators, and
`dim splitE6 k = 78`. So the `e_i` and `f_i` generate the Lie algebra, and it is of type `E₆`:
the span of the `h_i` is a Cartan subalgebra and the root system has a base with this Cartan matrix.
The generators and their relations are over every field of characteristic zero.
-/
import BareCubic.RootVectors
import Mathlib.Algebra.Lie.Basis.Base

namespace BareCubic

open Module LieAlgebra LieAlgebra.IsKilling EiconalAlgebra F4Rigidity

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Type `E₆` -/

/-- `L` is of type `E₆`: it is simple, and for some Cartan subalgebra the root system has a base
with Mathlib's Cartan matrix `CartanMatrix.E 6`. -/
def IsTypeE6 (k L : Type*) [Field k] [IsAlgClosed k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] : Prop :=
  ∃ _ : IsSimple k L, ∃ (H : LieSubalgebra k L) (_ : H.IsCartanSubalgebra)
    (b : (rootSystem H).Base) (e : Fin 6 ≃ b.support),
    ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.E 6 i j

/-- Two Lie algebras of type `E₆` are isomorphic. -/
theorem IsTypeE6.nonempty_equiv {k L L' : Type*} [Field k] [IsAlgClosed k] [CharZero k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] [LieRing L'] [LieAlgebra k L'] [FiniteDimensional k L']
    (h : IsTypeE6 k L) (h' : IsTypeE6 k L') : Nonempty (L ≃ₗ⁅k⁆ L') := by
  classical
  obtain ⟨_, H, _, b, e, he⟩ := h
  obtain ⟨_, H', _, b', e', he'⟩ := h'
  have E := RootPairing.Base.equivOfCartanMatrixEq b b' (e.symm.trans e') (by
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp [he, he'])
  exact ⟨equivOfRootSystemEquiv E⟩

/-! ### The generators of `splitE6 k` -/

section LieAlg

variable {k : Type*} [Field k] [CharZero k]

/-- The generator `h_i` as an element of the Lie algebra. -/
def genH (i : Fin 6) : splitE6 k := ⟨op k (tabH i), tabH_mem i⟩
/-- The generator `e_i` as an element of the Lie algebra. -/
def genE (i : Fin 6) : splitE6 k := ⟨op k (tabE i), tabE_mem i⟩
/-- The generator `f_i` as an element of the Lie algebra. -/
def genF (i : Fin 6) : splitE6 k := ⟨op k (tabF i), tabF_mem i⟩

/-- The `e_i` and `f_i` generate the Lie algebra. -/
lemma lieSpan_gen : LieSubalgebra.lieSpan k (splitE6 k)
    (Set.range (genE (k := k)) ∪ Set.range (genF (k := k))) = ⊤ := by
  set S := LieSubalgebra.lieSpan k (splitE6 k)
    (Set.range (genE (k := k)) ∪ Set.range (genF (k := k))) with hS
  have hE : ∀ i, genE i ∈ S := fun i => LieSubalgebra.subset_lieSpan (.inl ⟨i, rfl⟩)
  have hF : ∀ i, genF i ∈ S := fun i => LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩)
  have hP : ∀ n (hn : n < 36), ∃ y ∈ S, (y : Module.End k (Fin 27 → k)) =
      op k (tabP ⟨n, hn⟩) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h6 : n < 6
      · exact ⟨genE ⟨n, h6⟩, hE _, by rw [start_P ⟨n, hn⟩ h6]; rfl⟩
      · obtain ⟨h1, h2⟩ := rel_P ⟨n, hn⟩ (not_lt.1 h6)
        obtain ⟨y, hy, hy'⟩ := ih _ h1 (tabPar ⟨n, hn⟩).2.isLt
        refine ⟨⁅genE (tabPar ⟨n, hn⟩).1, y⁆, S.lie_mem (hE _) hy, ?_⟩
        rw [LieSubalgebra.coe_bracket, hy']
        exact (lie_op h2).trans (one_smul _ _)
  have hQ : ∀ n (hn : n < 36), ∃ y ∈ S, (y : Module.End k (Fin 27 → k)) =
      op k (tabQ ⟨n, hn⟩) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h6 : n < 6
      · exact ⟨genF ⟨n, h6⟩, hF _, by rw [start_Q ⟨n, hn⟩ h6]; rfl⟩
      · obtain ⟨h1, h2⟩ := rel_Q ⟨n, hn⟩ (not_lt.1 h6)
        obtain ⟨y, hy, hy'⟩ := ih _ h1 (tabPar ⟨n, hn⟩).2.isLt
        refine ⟨⁅genF (tabPar ⟨n, hn⟩).1, y⁆, S.lie_mem (hF _) hy, ?_⟩
        rw [LieSubalgebra.coe_bracket, hy']
        exact (lie_op h2).trans (one_smul _ _)
  have hall : ∀ n, ∃ y : S, ((y : splitE6 k) : Module.End k (Fin 27 → k)) = op k (tab n) := by
    rintro (i | n | n)
    · exact ⟨⟨⁅genE i, genF i⁆, S.lie_mem (hE i) (hF i)⟩, lie_E_F i⟩
    · obtain ⟨y, hy, h⟩ := hP n n.isLt
      exact ⟨⟨y, hy⟩, h⟩
    · obtain ⟨y, hy, h⟩ := hQ n n.isLt
      exact ⟨⟨y, hy⟩, h⟩
  choose y hy using hall
  have h1 : LinearIndependent k y := by
    refine LinearIndependent.of_comp
      ((splitE6 k).toSubmodule.subtype ∘ₗ S.toSubmodule.subtype) ?_
    have h2 : ((splitE6 k).toSubmodule.subtype ∘ₗ S.toSubmodule.subtype) ∘ y =
        fun n => op k (tab n) := funext hy
    rw [h2]
    exact linearIndependent_tab k
  have h2 := h1.fintype_card_le_finrank
  have h3 : S.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm
    (Submodule.finrank_le _) (by
      rw [finrank_splitE6]
      exact le_trans (by decide) h2))
  exact (LieSubalgebra.toSubmodule_eq_top _).1 h3

variable (k) in
/-- The generators `h_i, e_i, f_i` satisfy the relations for the Cartan matrix `E₆`. -/
noncomputable def basisE6 : LieAlgebra.Basis (Fin 6)
    (LieSubalgebra.lieSpan k (splitE6 k) (Set.range (genH (k := k)))) where
  A := CartanMatrix.E 6
  h := genH
  e := genE
  f := genF
  cartan_eq_lieSpan := rfl
  span_ef := lieSpan_gen
  linInd := by
    refine LinearIndependent.of_comp (splitE6 k).toSubmodule.subtype ?_
    exact (linearIndependent_tab k).comp Sum.inl Sum.inl_injective
  nondegen := Matrix.nondegenerate_of_det_ne_zero (by
    rw [CartanMatrix.E₆_det]
    norm_num)
  sl2 i := by
    have hd : ∀ i, CartanMatrix.E 6 i i = 2 := by decide
    refine ⟨fun h => ?_, Subtype.ext (lie_E_F i), Subtype.ext ?_, Subtype.ext ?_⟩
    · have h1 := (linearIndependent_tab k).ne_zero (Sum.inl i)
      exact h1 (congrArg Subtype.val h)
    · refine (lie_op (rel_he i i)).trans ?_
      rw [hd]
      exact ofNat_zsmul _ _
    · refine (lie_op (rel_hf i i)).trans ?_
      rw [hd, neg_smul]
      exact congrArg _ (ofNat_zsmul _ _)
  lie_h_h i j := Subtype.ext (by
    refine (lie_op (rel_hh i j)).trans ?_
    rw [zero_smul]
    rfl)
  lie_h_e i j := Subtype.ext (lie_op (rel_he i j))
  lie_h_f i j := Subtype.ext (lie_op (rel_hf i j))
  lie_e_f_ne i j hij := Subtype.ext (by
    refine (lie_op (rel_ef_ne i j hij)).trans ?_
    rw [zero_smul]
    rfl)

end LieAlg

/-! ### The type of `e6 k` -/

section Transport

variable {k L L' : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LieRing L'] [LieAlgebra k L']

/-- Simplicity is carried along by an isomorphism. -/
lemma isSimple_of_equiv [IsSimple k L] (f : L ≃ₗ⁅k⁆ L') : IsSimple k L' where
  eq_bot_or_eq_top I := by
    rcases IsSimple.eq_bot_or_eq_top (I.comap f.toLieHom) with h | h
    · refine Or.inl ((LieSubmodule.eq_bot_iff _).2 fun x hx => ?_)
      have h1 : f.symm x ∈ I.comap f.toLieHom := LieIdeal.mem_comap.2 (by
        change f (f.symm x) ∈ I
        rwa [LieEquiv.apply_symm_apply])
      rw [h, LieSubmodule.mem_bot] at h1
      rw [← f.apply_symm_apply x, h1, map_zero]
    · refine Or.inr (eq_top_iff.2 fun x _ => ?_)
      have h1 : f.symm x ∈ I.comap f.toLieHom := by rw [h]; trivial
      have h2 : f (f.symm x) ∈ I := LieIdeal.mem_comap.1 h1
      rwa [LieEquiv.apply_symm_apply] at h2
  non_abelian h := IsSimple.non_abelian k (L := L) ⟨fun x y => f.injective (by
    change f ⁅x, y⁆ = f 0
    rw [LieEquiv.map_lie, map_zero]
    exact trivial_lie_zero L' L' _ _)⟩

/-- A family of generators with the relations for a Cartan matrix is carried along by an
isomorphism. -/
noncomputable def mapBasis {ι : Type*} [Finite ι] {H : LieSubalgebra k L}
    (b : LieAlgebra.Basis ι H) (f : L ≃ₗ⁅k⁆ L') :
    LieAlgebra.Basis ι (LieSubalgebra.lieSpan k L' (Set.range fun i => f (b.h i))) where
  A := b.A
  h i := f (b.h i)
  e i := f (b.e i)
  f i := f (b.f i)
  cartan_eq_lieSpan := rfl
  span_ef := by
    have h1 : (Set.range (fun i => f (b.e i)) ∪ Set.range fun i => f (b.f i)) =
        f.toLieHom '' (Set.range b.e ∪ Set.range b.f) := by
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
      rfl
    rw [h1, ← LieSubalgebra.map_lieSpan, b.span_ef, ← LieHom.range_eq_map]
    exact (LieHom.range_eq_top _).2 f.surjective
  linInd := b.linInd.map' f.toLinearEquiv.toLinearMap f.toLinearEquiv.ker
  nondegen := b.nondegen
  sl2 i := ⟨fun h => (b.sl2 i).h_ne_zero (f.injective (h.trans (map_zero f).symm)), by
      rw [← LieEquiv.map_lie, (b.sl2 i).lie_e_f], by
      rw [← LieEquiv.map_lie, (b.sl2 i).lie_h_e_nsmul, map_nsmul], by
      rw [← LieEquiv.map_lie, (b.sl2 i).lie_h_f_nsmul, map_neg, map_nsmul]⟩
  lie_h_h i j := by rw [← LieEquiv.map_lie, b.lie_h_h, map_zero]
  lie_h_e i j := by rw [← LieEquiv.map_lie, b.lie_h_e, map_zsmul]
  lie_h_f i j := by rw [← LieEquiv.map_lie, b.lie_h_f, map_zsmul]
  lie_e_f_ne i j hij := by rw [← LieEquiv.map_lie, b.lie_e_f_ne i j hij, map_zero]

variable [IsAlgClosed k] [CharZero k]

/-- A simple Lie algebra with generators that satisfy the relations for the Cartan matrix `E₆` is of
type `E₆`. -/
theorem isTypeE6_of_basis [FiniteDimensional k L] [IsSimple k L] {H : LieSubalgebra k L}
    (b : LieAlgebra.Basis (Fin 6) H) (hA : b.A = CartanMatrix.E 6) : IsTypeE6 k L := by
  have hH := b.isCartanSubalgebra
  refine ⟨inferInstance, H, hH, b.base, b.baseSupportEquiv, fun i j => ?_⟩
  rw [b.cartanMatrix_base_eq, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, hA]

/-- A simple Lie algebra that is isomorphic to `splitE6 k` is of type `E₆`. -/
theorem isTypeE6_of_equiv [FiniteDimensional k L] [IsSimple k L] (f : splitE6 k ≃ₗ⁅k⁆ L) :
    IsTypeE6 k L :=
  isTypeE6_of_basis (mapBasis (basisE6 k) f) rfl

variable (k) in
/-- The stabilizer `e6 k` of the norm of `H₃(𝕆)` is of type `E₆`. -/
theorem isTypeE6_e6 : IsTypeE6 k (e6 k) := by
  have := e6_isSimple k
  obtain ⟨f⟩ := nonempty_splitE6_equiv k
  exact isTypeE6_of_equiv f

/-- Being of type `E₆` is carried along by an isomorphism. -/
theorem isTypeE6_of_equiv_e6 [FiniteDimensional k L] (f : e6 k ≃ₗ⁅k⁆ L) : IsTypeE6 k L := by
  have := e6_isSimple k
  have := isSimple_of_equiv f
  obtain ⟨g⟩ := nonempty_splitE6_equiv k
  exact isTypeE6_of_equiv (g.trans f)

end Transport

end BareCubic
